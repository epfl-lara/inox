/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.SetLaws
public import Inox.FinMaps
public import Inox.Maps
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.Proofs.Canonical.Maps
import all Cpc.Proofs.TypePreservation.Predicates
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The laws of maps and sets

`mapLawsAt ts` are formulas about the maps (arrays) of the terms `ts` that hold in every model
(`mapLawsAt_hold`), for all valid key and value sorts (`A ≠ .None ∧ A ≠ .RegLan ∧ B ≠ .None ∧
B ≠ .RegLan`):

- read-over-write at the same key: `select (store m k v) k = v`;
- read-over-write at an arbitrary key: `k1 ≠ k2 → select (store m k1 v) k2 = select m k2` and
  `k1 = k2 → select (store m k1 v) k2 = v`;
- map congruence: `a = b → select a k = select b k` and `k1 = k2 → select m k1 = select m k2`;
- map extensionality via `map_diff`: `select a (map_diff a b) = select b (map_diff a b) → a = b`,
  whenever `mapBase a = mapBase b` (for all valid sorts, including arbitrary datatypes) or the key
  sort satisfies `KeyExt` (finite or infinitely many canonical values: `Bool`, `BitVec`, `Char`,
  `Int`, `Real`, `USort`, `FunType`, `Seq`, `Set`, `Map`, and non-recursive finite datatypes).

`allLaws ts` combines `setLawsAt` and `mapLawsAt` over `withAllLaws 2 ts`, so `trustOk` discharges
both set and map reasoning.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Bridge.SetMaps

/-- The key and value sorts of a map term `a`, if both are valid (`≠ .None` and `≠ .RegLan`). -/
def mapSort1 (a : SmtTerm) : Option (SmtType × SmtType) :=
  match __smtx_typeof a with
  | .Map A B =>
    if A ≠ .None ∧ A ≠ .RegLan ∧ B ≠ .None ∧ B ≠ .RegLan then some (A, B) else none
  | _ => none

/-- The shared key and value sorts of two map terms `a` and `b`, if both are valid. -/
def mapSort (a b : SmtTerm) : Option (SmtType × SmtType) :=
  match __smtx_typeof a with
  | .Map A B =>
    if __smtx_typeof b = .Map A B ∧ A ≠ .None ∧ A ≠ .RegLan ∧ B ≠ .None ∧ B ≠ .RegLan then
      some (A, B)
    else none
  | _ => none

/-- The underlying map term beneath a chain of `store` operations. -/
def mapBase : SmtTerm → SmtTerm
  | .store m _ _ => mapBase m
  | m => m

theorem mapSort1_spec {a : SmtTerm} {A B : SmtType} (h : mapSort1 a = some (A, B)) :
    __smtx_typeof a = .Map A B ∧ A ≠ .None ∧ A ≠ .RegLan ∧ B ≠ .None ∧ B ≠ .RegLan := by
  unfold mapSort1 at h
  split at h
  · next ha =>
    split at h
    · next hok => cases h; exact ⟨ha, hok⟩
    · cases h
  · cases h

theorem mapSort_spec {a b : SmtTerm} {A B : SmtType} (h : mapSort a b = some (A, B)) :
    __smtx_typeof a = .Map A B ∧ __smtx_typeof b = .Map A B ∧
      A ≠ .None ∧ A ≠ .RegLan ∧ B ≠ .None ∧ B ≠ .RegLan := by
  unfold mapSort at h
  split at h
  · next ha =>
    split at h
    · next hok => cases h; exact ⟨ha, hok⟩
    · cases h
  · cases h

theorem typeof_store_left {m k v : SmtTerm} {A B : SmtType}
    (ht : __smtx_typeof (.store m k v) = .Map A B) :
    __smtx_typeof m = .Map A B := by
  simp only [__smtx_typeof] at ht
  revert ht
  generalize __smtx_typeof m = Tm
  generalize __smtx_typeof k = Tk
  generalize __smtx_typeof v = Tv
  cases Tm <;> simp [__smtx_typeof_store, native_ite, native_Teq]
  rename_i A' B'
  split
  · split
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · intro h; cases h
  · intro h; cases h

theorem typeof_select_map {m k : SmtTerm} {A B : SmtType}
    (hm : __smtx_typeof m = .Map A B) (hk : __smtx_typeof k = A) :
    __smtx_typeof (.select m k) = B := by
  simp [__smtx_typeof, hm, hk, __smtx_typeof_select, native_ite, native_Teq]

theorem typeof_mapBase {A B : SmtType} (t : SmtTerm) (ht : __smtx_typeof t = .Map A B) :
    __smtx_typeof (mapBase t) = .Map A B := by
  fun_induction mapBase t with
  | case1 m k v ih => exact ih (typeof_store_left ht)
  | case2 m => exact ht

/-! ## Extensionality key sorts for `map_diff` -/

/-- A sort has infinitely many distinct canonical values in the domain `uc`. -/
def InfCanon (uc : SmtUSortDom) (T : SmtType) : Prop :=
  ∀ ks : List SmtValue, ∃ v : SmtValue,
    v ∉ ks ∧ __smtx_typeof_value v = T ∧ __smtx_value_canonical uc v = true

/-- A sort is either finite (forcing canonical map defaults to be the sort default) or has
infinitely many canonical values (forcing maps that agree on all canonical keys to share their
default value). -/
def KeyExt (uc : SmtUSortDom) (T : SmtType) : Prop :=
  __smtx_is_finite_type uc T = true ∨ InfCanon uc T

/-- A sort either has at most one value in `uc` or has a canonical value distinct from its
default. -/
def TwoOrUnit (uc : SmtUSortDom) (T : SmtType) : Prop :=
  __smtx_type_bounded uc true T = true ∨
    ∃ v : SmtValue, __smtx_typeof_value v = T ∧
      __smtx_value_canonical uc v = true ∧ v ≠ __smtx_type_default T

theorem infCanon_of_inj {uc : SmtUSortDom} {T : SmtType} {f : Nat → SmtValue}
    (hf : Function.Injective f)
    (ht : ∀ n, __smtx_typeof_value (f n) = T)
    (hc : ∀ n, __smtx_value_canonical uc (f n) = true) :
    InfCanon uc T := fun ks =>
  let ⟨n, hn⟩ := exists_inj_not_mem hf ks
  ⟨f n, hn, ht n, hc n⟩

/-- Sequence of `n` copies of `v` with element sort `T`. -/
def repeatSeq (T : SmtType) (v : SmtValue) : Nat → SmtSeq
  | 0 => .empty T
  | n + 1 => .cons v (repeatSeq T v n)

theorem repeatSeq_inj (T : SmtType) (v : SmtValue) : Function.Injective (repeatSeq T v)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [repeatSeq] at h
  | _ + 1, 0, h => by simp [repeatSeq] at h
  | m + 1, n + 1, h => by
    simp only [repeatSeq, SmtSeq.cons.injEq, true_and] at h
    rw [repeatSeq_inj T v h]

theorem typeof_repeatSeq {T : SmtType} {v : SmtValue} (hv : __smtx_typeof_value v = T) :
    ∀ n, __smtx_typeof_seq_value (repeatSeq T v n) = .Seq T
  | 0 => rfl
  | n + 1 => by
    simp [repeatSeq, __smtx_typeof_seq_value, typeof_repeatSeq hv n, hv, native_ite, native_Teq]

theorem canonical_repeatSeq {uc : SmtUSortDom} {T : SmtType} {v : SmtValue}
    (hv : __smtx_value_canonical uc v = true) :
    ∀ n, __smtx_seq_canonical uc (repeatSeq T v n) = true
  | 0 => rfl
  | n + 1 => by
    simp [repeatSeq, __smtx_seq_canonical, canonical_repeatSeq hv n, hv, SmtEval.native_and]

theorem infCanon_seq {uc : SmtUSortDom} {T : SmtType} {v : SmtValue}
    (ht : __smtx_typeof_value v = T) (hc : __smtx_value_canonical uc v = true) :
    InfCanon uc (.Seq T) :=
  infCanon_of_inj (f := fun n => .Seq (repeatSeq T v n))
    (fun _ _ h => repeatSeq_inj T v (SmtValue.Seq.inj h))
    (fun n => by simp [__smtx_typeof_value, typeof_repeatSeq ht n])
    (fun n => by simp [__smtx_value_canonical, canonical_repeatSeq hc n])

theorem infCanon_set {uc : SmtUSortDom} {T : SmtType} (h : InfCanon uc T) :
    InfCanon uc (.Set T) := fun ks => by
  let es := ks.flatMap valueKeys
  obtain ⟨v, hv, hvt, hvc⟩ := h es
  let m := setOf T [v]
  have hmem : .Set m ∉ ks := fun hin => by
    have hsub : v ∈ mapKeys m := by
      by_contra hnm
      have hl := lookup_not_key hnm
      rw [setOf_default, setOf_lookup uc T [v] v (by simpa using hvc)] at hl
      simp at hl
    exact hv (List.mem_flatMap.mpr ⟨.Set m, hin, by simpa [valueKeys] using hsub⟩)
  refine ⟨.Set m, hmem, ?_, setOf_value_canonical uc T [v] (by simpa using hvc)⟩
  simp only [__smtx_typeof_value, __smtx_map_to_set_type]
  rw [show __smtx_typeof_map_value m = .Map T .Bool from setOf_typeof T [v] (by simpa using hvt)]

theorem infCanon_map_of_keys {uc : SmtUSortDom} {A B : SmtType} {d v : SmtValue}
    (hA : InfCanon uc A)
    (hd : __smtx_map_canonical uc (.default A d) = true)
    (hdt : __smtx_typeof_value d = B)
    (hvt : __smtx_typeof_value v = B)
    (hvc : __smtx_value_canonical uc v = true)
    (hne : v ≠ d) :
    InfCanon uc (.Map A B) := fun ks => by
  let es := ks.flatMap valueKeys
  obtain ⟨k, hk, hkt, hkc⟩ := hA es
  let m := mapOf A d [(k, v)]
  have hEC : EntriesCanonical uc [(k, v)] := by simpa [EntriesCanonical] using ⟨hkc, hvc⟩
  have hmem : .Map m ∉ ks := fun hin => by
    have hsub : k ∈ mapKeys m := by
      by_contra hnm
      have hl := lookup_not_key hnm
      rw [mapOf_default, mapOf_lookup uc A d hd [(k, v)] k hEC] at hl
      exact hne (by simpa [lookupE] using hl)
    exact hk (List.mem_flatMap.mpr ⟨.Map m, hin, by simpa [valueKeys] using hsub⟩)
  refine ⟨.Map m, hmem, ?_, mapOf_value_canonical uc A d hd [(k, v)] hEC⟩
  exact mapOf_typeof A B d hdt [(k, v)] (by simpa using ⟨hkt, hvt⟩)

theorem infCanon_map_of_vals {uc : SmtUSortDom} {A B : SmtType} {k d : SmtValue}
    (hkt : __smtx_typeof_value k = A)
    (hkc : __smtx_value_canonical uc k = true)
    (hd : __smtx_map_canonical uc (.default A d) = true)
    (hdt : __smtx_typeof_value d = B)
    (hB : InfCanon uc B) :
    InfCanon uc (.Map A B) := fun ks => by
  let vs := ks.filterMap fun | .Map m => some (__smtx_map_lookup m k) | _ => none
  obtain ⟨v, hv, hvt, hvc⟩ := hB vs
  let m := mapOf A d [(k, v)]
  have hEC : EntriesCanonical uc [(k, v)] := by simpa [EntriesCanonical] using ⟨hkc, hvc⟩
  have hmem : .Map m ∉ ks := fun hin => by
    have hl : __smtx_map_lookup m k = v := by
      rw [mapOf_lookup uc A d hd [(k, v)] k hEC]; simp [lookupE]
    exact hv (List.mem_filterMap.mpr ⟨.Map m, hin, by simp [hl]⟩)
  refine ⟨.Map m, hmem, ?_, mapOf_value_canonical uc A d hd [(k, v)] hEC⟩
  exact mapOf_typeof A B d hdt [(k, v)] (by simpa using ⟨hkt, hvt⟩)

theorem keyExt_usort {uc : SmtUSortDom} (n : native_Nat) :
    KeyExt uc (.USort n) := by
  by_cases hfin : native_usort_finite uc n = true
  · exact .inl (by simp [__smtx_is_finite_type, __smtx_type_bounded, native_ite, hfin])
  · right
    have hInf : ¬ (uc n).Finite := by simpa [native_usort_finite] using hfin
    intro ks
    let ids : List ModelId := ks.filterMap fun
      | .UValue m r => if m = n then some r else none
      | _ => none
    have ⟨r, hr, hnr⟩ : ∃ r ∈ uc n, r ∉ ids := by
      by_contra h
      push Not at h
      exact hInf ((List.finite_toSet ids).subset h)
    refine ⟨.UValue n r, ?_, rfl, by simp [__smtx_value_canonical, native_usort_mem, hr]⟩
    intro hmem
    exact hnr (List.mem_filterMap.mpr ⟨.UValue n r, hmem, by simp⟩)

theorem twoOrUnit_usort {uc : SmtUSortDom} (huc : usort_dom_wf uc) (n : native_Nat) :
    TwoOrUnit uc (.USort n) := by
  by_cases hunit : uc n = {0}
  · exact .inl (by simp [__smtx_type_bounded, native_usort_unit, native_ite, hunit])
  · right
    have h0 : (0 : ModelId) ∈ uc n := (huc n).1
    have ⟨r, hr, hne⟩ : ∃ r ∈ uc n, r ≠ 0 := by
      by_contra h
      push Not at h
      apply hunit
      ext x
      constructor
      · intro hx; exact h x hx
      · intro hx; rw [Set.mem_singleton_iff.mp hx]; exact h0
    exact ⟨.UValue n r, rfl, by simp [__smtx_value_canonical, native_usort_mem, hr],
      by simp [__smtx_type_default, native_id_zero, hne]⟩

/-- Sorts whose SMT-LIB default value is typed and canonical in every well-formed model. -/
def defSort : SmtType → Bool
  | .Bool | .Int | .Real | .BitVec _ | .Char | .Seq _ | .Set _ | .USort _ | .FunType _ _ => true
  | .Map _ B => defSort B
  | _ => false

theorem defSort_default : ∀ {T : SmtType}, defSort T = true →
    __smtx_typeof_value (__smtx_type_default T) = T ∧
      ∀ uc, usort_dom_wf uc → __smtx_value_canonical uc (__smtx_type_default T) = true
  | .Bool, _ => by simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  | .Int, _ => by simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  | .Real, _ => by simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  | .BitVec w, _ => by
    refine ⟨?_, fun _ _ => ?_⟩
    · simp [__smtx_type_default, __smtx_typeof_value, native_ite, SmtEval.native_and, native_zleq,
        native_zeq, native_mod_total, native_nat_to_int, native_int_to_nat]
    · simp [__smtx_type_default, __smtx_value_canonical, native_ite, native_zleq, native_zeq,
        native_mod_total, native_nat_to_int]
  | .Char, _ => by
    refine ⟨?_, fun _ _ => ?_⟩
    · simp [__smtx_type_default, __smtx_typeof_value, native_ite]
    · simp [__smtx_type_default, __smtx_value_canonical]
  | .Seq T, _ => by
    simp [__smtx_type_default, __smtx_typeof_value, __smtx_typeof_seq_value,
      __smtx_value_canonical, __smtx_seq_canonical]
  | .Set T, _ => by
    refine ⟨by simp [__smtx_type_default, __smtx_typeof_value, __smtx_typeof_map_value,
      __smtx_map_to_set_type], fun _ _ => ?_⟩
    simp [__smtx_type_default, __smtx_value_canonical, __smtx_map_canonical,
      __smtx_map_default_canonical, __smtx_map_get_default, SmtEval.native_and, native_veq,
      native_ite, __smtx_typeof_value]
  | .USort n, _ => by
    refine ⟨by simp [__smtx_type_default, __smtx_typeof_value], fun uc huc => ?_⟩
    simp [__smtx_type_default, __smtx_value_canonical, native_usort_mem, native_id_zero, (huc n).1]
  | .FunType _ _, _ => by
    simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  | .Map _ B, h => by
    obtain ⟨hB1, hB2⟩ := defSort_default (by simpa [defSort] using h)
    have hne : __smtx_type_default B ≠ .NotValue := fun e => by
      rw [e] at hB1; simp [__smtx_typeof_value] at hB1; cases B <;> simp_all [defSort]
    have hv : native_veq (__smtx_type_default B) .NotValue = false := by simp [native_veq, hne]
    refine ⟨?_, fun uc huc => ?_⟩
    · rw [__smtx_type_default]
      simp only [native_ite, hv, Bool.false_eq_true, ↓reduceIte]
      simp [__smtx_typeof_value, __smtx_typeof_map_value, hB1]
    · rw [__smtx_type_default]
      simp only [native_ite, hv, Bool.false_eq_true, ↓reduceIte]
      simp [__smtx_value_canonical, __smtx_map_canonical, __smtx_map_default_canonical,
        SmtEval.native_and, native_ite, native_veq, hB1, hB2 uc huc]

theorem default_map_canonical {uc : SmtUSortDom} (huc : usort_dom_wf uc) (A : SmtType)
    {B : SmtType} (hB : defSort B = true) :
    __smtx_map_canonical uc (.default A (__smtx_type_default B)) = true := by
  obtain ⟨hB1, hB2⟩ := defSort_default hB
  simp [__smtx_map_canonical, __smtx_map_default_canonical, SmtEval.native_and, native_ite,
    native_veq, hB1, hB2 uc huc]

/-- Sorts that have at most one value in every model. -/
def unitSort : SmtType → Bool
  | .BitVec 0 => true
  | .Map _ B => unitSort B
  | _ => false

theorem unitSort_defSort : ∀ {T : SmtType}, unitSort T = true → defSort T = true
  | .BitVec _, _ => rfl
  | .Map _ B, h => unitSort_defSort (T := B) (by simpa [unitSort] using h)
  | .None, h | .Bool, h | .Int, h | .Real, h | .RegLan, h
  | .Set _, h | .Seq _, h | .Char, h | .TypeRef _, h | .USort _, h | .FunType _ _, h
  | .Datatype _ _, h | .DtcAppType _ _, h => by simp [unitSort] at h

theorem unitSort_bounded {uc : SmtUSortDom} : ∀ {T : SmtType},
    unitSort T = true → __smtx_type_bounded uc true T = true
  | .BitVec 0, _ => by
    simp [__smtx_type_bounded, native_or, native_not, native_nateq]
  | .Map _ B, h => by
    simp only [__smtx_type_bounded, native_or]
    rw [unitSort_bounded (by simpa [unitSort] using h)]
    rfl
  | .None, h | .Bool, h | .Int, h | .Real, h | .RegLan, h | .BitVec (_ + 1), h
  | .Set _, h | .Seq _, h | .Char, h | .TypeRef _, h | .USort _, h | .FunType _ _, h
  | .Datatype _ _, h | .DtcAppType _ _, h => by simp [unitSort] at h

/-- Sorts that satisfy `TwoOrUnit` in every well-formed model. -/
def twoOrUnitOk : SmtType → Bool
  | .Bool | .Char | .Int | .Real | .BitVec _ | .USort _ | .FunType _ _ => true
  | .Seq T | .Set T => defSort T
  | .Map A B => unitSort B || (defSort A && twoOrUnitOk B)
  | _ => false

theorem twoOrUnitOk_defSort : ∀ {T : SmtType}, twoOrUnitOk T = true → defSort T = true
  | .Bool, _ | .Char, _ | .Int, _ | .Real, _ | .BitVec _, _ | .USort _, _ | .FunType _ _, _ => rfl
  | .Seq _, _ | .Set _, _ => rfl
  | .Map _ B, h => by
    simp only [twoOrUnitOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hU | ⟨_, hB⟩
    · exact unitSort_defSort hU
    · exact twoOrUnitOk_defSort (T := B) hB
  | .None, h | .RegLan, h | .TypeRef _, h | .Datatype _ _, h | .DtcAppType _ _, h => by
    simp [twoOrUnitOk] at h

theorem twoOrUnitOk_sound {uc : SmtUSortDom} (huc : usort_dom_wf uc) :
    ∀ {T : SmtType}, twoOrUnitOk T = true → TwoOrUnit uc T
  | .Bool, _ => .inr ⟨.Boolean true, rfl, rfl, by simp [__smtx_type_default]⟩
  | .Char, _ => .inr ⟨.Char 97, by simp [__smtx_typeof_value, native_ite]; decide,
      by simp [__smtx_value_canonical]; decide, by simp [__smtx_type_default]⟩
  | .Int, _ => .inr ⟨.Numeral 1, rfl, rfl, by simp [__smtx_type_default]⟩
  | .Real, _ => .inr ⟨.Real 1, rfl, rfl, by simp [__smtx_type_default, native_mk_real]⟩
  | .FunType T1 T2, _ => .inr ⟨.Fun 1 T1 T2, rfl, rfl,
      by simp [__smtx_type_default, native_default_fun_id]⟩
  | .USort n, _ => twoOrUnit_usort huc n
  | .BitVec 0, _ => .inl (by
      simp [__smtx_type_bounded, native_or, native_not, native_nateq])
  | .BitVec (w + 1), _ => by
    have hpow : (1 : Int) < 2 ^ (w + 1) := by
      have : (2 : Nat) ≤ 2 ^ (w + 1) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have : (1 : Nat) < 2 ^ (w + 1) := by omega
      exact_mod_cast this
    have hm : (1 : Int) % 2 ^ (w + 1) = 1 := Int.emod_eq_of_lt (by omega) hpow
    refine .inr ⟨.Binary (native_nat_to_int (w + 1)) 1, binary_typeof (by omega) hpow, ?_, ?_⟩
    · simp only [__smtx_value_canonical, native_ite, native_zleq, native_zeq, native_mod_total,
        nat_pow2_eq, hm]
      simp [native_nat_to_int]
    · simp [__smtx_type_default]
  | .Seq T, h => by
    obtain ⟨hT1, hT2⟩ := defSort_default (by simpa [twoOrUnitOk] using h)
    refine .inr ⟨.Seq (.cons (__smtx_type_default T) (.empty T)), ?_, ?_, ?_⟩
    · simp [__smtx_typeof_value, __smtx_typeof_seq_value, hT1, native_ite, native_Teq]
    · simp [__smtx_value_canonical, __smtx_seq_canonical, hT2 uc huc, SmtEval.native_and]
    · simp [__smtx_type_default]
  | .Set T, h => by
    obtain ⟨hT1, hT2⟩ := defSort_default (by simpa [twoOrUnitOk] using h)
    let x := __smtx_type_default T
    let m := setOf T [x]
    refine .inr ⟨.Set m, ?_, setOf_value_canonical uc T [x] (by simpa using hT2 uc huc), ?_⟩
    · simp only [__smtx_typeof_value, __smtx_map_to_set_type]
      rw [show __smtx_typeof_map_value m = .Map T .Bool from setOf_typeof T [x] (by simpa using hT1)]
    · intro heq
      simp only [__smtx_type_default] at heq
      have hl := congrArg (fun mp => __smtx_map_lookup mp x) (SmtValue.Set.inj heq)
      rw [setOf_lookup uc T [x] x (by simpa using hT2 uc huc)] at hl
      simp [__smtx_map_lookup] at hl
  | .Map A B, h => by
    simp only [twoOrUnitOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hU | ⟨hA, hB⟩
    · left
      simp [__smtx_type_bounded, native_or, unitSort_bounded (uc := uc) hU]
    · rcases twoOrUnitOk_sound huc hB with hBunit | ⟨v, hvT, hvC, hvNe⟩
      · left; simp [__smtx_type_bounded, native_or, hBunit]
      · right
        obtain ⟨hA1, hA2⟩ := defSort_default hA
        have hBd := twoOrUnitOk_defSort (T := B) hB
        obtain ⟨hB1, -⟩ := defSort_default hBd
        let k := __smtx_type_default A
        let d := __smtx_type_default B
        have hdM := default_map_canonical huc A hBd
        have hEC : EntriesCanonical uc [(k, v)] := by
          simpa [EntriesCanonical] using ⟨hA2 uc huc, hvC⟩
        have hne : __smtx_type_default B ≠ .NotValue := fun e => by
          rw [e] at hB1; simp [__smtx_typeof_value] at hB1; cases B <;> simp_all [defSort]
        let m := mapOf A d [(k, v)]
        refine ⟨.Map m, ?_, mapOf_value_canonical uc A d hdM [(k, v)] hEC, ?_⟩
        · exact mapOf_typeof A B d hB1 [(k, v)] (by simpa using ⟨hA1, hvT⟩)
        · intro heq
          have hdv : native_veq (__smtx_type_default B) .NotValue = false := by
            simp [native_veq, hne]
          rw [__smtx_type_default] at heq
          simp only [native_ite, hdv, Bool.false_eq_true, ↓reduceIte] at heq
          have hl := congrArg (fun mp => __smtx_map_lookup mp k) (SmtValue.Map.inj heq)
          rw [mapOf_lookup uc A d hdM [(k, v)] k hEC] at hl
          exact hvNe (by simpa [lookupE, __smtx_map_lookup] using hl)
  | .None, h | .RegLan, h | .TypeRef _, h | .Datatype _ _, h | .DtcAppType _ _, h => by
    simp [twoOrUnitOk] at h

mutual
/-- Non-recursive finite sorts (including enums, records, and tuples of finite fields). -/
def finField : SmtType → Bool
  | .Bool | .BitVec _ | .Char => true
  | .Set T => finField T
  | .Map A B => unitSort B || (finField A && finField B)
  | .Datatype s dd => finDtDecl s dd
  | _ => false

def finCons : SmtDatatypeCons → Bool
  | .unit => true
  | .cons T c => finField T && finCons c

def finDt : SmtDatatype → Bool
  | .null => true
  | .sum c d => finCons c && finDt d

def finDtDecl (s : native_String) : SmtDatatypeDecl → Bool
  | .nil => false
  | .cons s' d dd => (native_streq s s' && finDt d) || finDtDecl s dd
end

private theorem dd_has_dt_step_mono {uc : SmtUSortDom} {s : native_String} :
    ∀ (dds B : SmtDatatypeDecl),
      __smtx_dd_has_dt s B = true →
      __smtx_dd_has_dt s (__smtx_datatype_decl_bounded_step uc false dds B) = true
  | .nil, B, hB => by simpa [__smtx_datatype_decl_bounded_step] using hB
  | .cons sF dF ddR, B, hB => by
    simp only [__smtx_datatype_decl_bounded_step]
    by_cases hC : (native_and (native_not (__smtx_dd_has_dt sF B))
        (__smtx_datatype_bounded uc false dF B)) = true
    · rw [native_ite, ite_eq_left hC]
      exact dd_has_dt_step_mono ddR _ (by simp [__smtx_dd_has_dt, native_or, hB])
    · rw [native_ite, ite_eq_right hC]
      exact dd_has_dt_step_mono ddR B hB

private theorem dd_has_dt_decl_mono {uc : SmtUSortDom} {s : native_String} :
    ∀ (ddC dd B : SmtDatatypeDecl),
      __smtx_dd_has_dt s B = true →
      __smtx_dd_has_dt s (__smtx_datatype_decl_bounded uc false ddC dd B) = true
  | .nil, _, B, hB => by simpa [__smtx_datatype_decl_bounded] using hB
  | .cons _ _ ddC, dd, B, hB => by
    simp only [__smtx_datatype_decl_bounded]
    exact dd_has_dt_decl_mono ddC dd _ (dd_has_dt_step_mono dd B hB)

mutual
theorem finField_bounded {uc : SmtUSortDom} {B : SmtDatatypeDecl} :
    ∀ {T : SmtType}, finField T = true → __smtx_field_type_bounded uc false T B = true
  | .Bool, _ => by simp [__smtx_field_type_bounded, __smtx_type_bounded, native_not]
  | .BitVec _, _ => by simp [__smtx_field_type_bounded, __smtx_type_bounded, native_or, native_not]
  | .Char, _ => by simp [__smtx_field_type_bounded, __smtx_type_bounded, native_not]
  | .Set T, h => by
    have hT := finField_bounded (uc := uc) (B := B) (by simpa [finField] using h)
    cases T <;> simp_all [finField, __smtx_field_type_bounded, __smtx_type_bounded,
      SmtEval.native_and, native_not]
  | .Map A T, h => by
    simp only [finField, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hU | ⟨hA, hT⟩
    · simp [__smtx_field_type_bounded, __smtx_type_bounded, native_or,
        unitSort_bounded (uc := uc) hU]
    · have hAb : __smtx_type_bounded uc false A = true := by
        have := finField_bounded (uc := uc) (B := B) hA
        cases A <;> simp_all [finField, __smtx_field_type_bounded]
      have hTb : __smtx_type_bounded uc false T = true := by
        have := finField_bounded (uc := uc) (B := B) hT
        cases T <;> simp_all [finField, __smtx_field_type_bounded]
      simp [__smtx_field_type_bounded, __smtx_type_bounded, native_or, SmtEval.native_and,
        native_not, hAb, hTb]
  | .Datatype s dd, h => by
    simp only [finField] at h
    simp only [__smtx_field_type_bounded, __smtx_type_bounded]
    cases dd with
    | nil => simp [finDtDecl] at h
    | cons s0 d0 ddC =>
      simp only [__smtx_datatype_decl_bounded]
      exact dd_has_dt_decl_mono ddC (.cons s0 d0 ddC) _
        (finDtDecl_step (uc := uc) (s := s) (.cons s0 d0 ddC) .nil h)
  | .None, h | .Int, h | .Real, h | .RegLan, h | .Seq _, h | .TypeRef _, h | .USort _, h
  | .FunType _ _, h | .DtcAppType _ _, h => by simp [finField] at h
termination_by T => (sizeOf T, 0)

theorem finCons_bounded {uc : SmtUSortDom} {B : SmtDatatypeDecl} :
    ∀ {c : SmtDatatypeCons}, finCons c = true → __smtx_datatype_cons_bounded uc false c B = true
  | .unit, _ => by simp [__smtx_datatype_cons_bounded]
  | .cons T c, h => by
    simp only [finCons, Bool.and_eq_true] at h
    simp [__smtx_datatype_cons_bounded, SmtEval.native_and,
      finField_bounded (uc := uc) (B := B) h.1, finCons_bounded (uc := uc) (B := B) h.2]
termination_by c => (sizeOf c, 0)

theorem finDt_bounded {uc : SmtUSortDom} {B : SmtDatatypeDecl} :
    ∀ {d : SmtDatatype}, finDt d = true → __smtx_datatype_bounded uc false d B = true
  | .null, _ => by simp [__smtx_datatype_bounded, native_not]
  | .sum c .null, h => by
    simp only [finDt, Bool.and_true] at h
    simp only [__smtx_datatype_bounded]
    exact finCons_bounded (uc := uc) (B := B) h
  | .sum c (.sum c2 d2), h => by
    simp only [finDt, Bool.and_eq_true] at h
    have hrest : finDt (.sum c2 d2) = true := by simp [finDt, h.2]
    simp [__smtx_datatype_bounded, SmtEval.native_and, native_not,
      finCons_bounded (uc := uc) (B := B) h.1, finDt_bounded (uc := uc) (B := B) hrest]
termination_by d => (sizeOf d, 0)

theorem finDtDecl_step {uc : SmtUSortDom} {s : native_String} :
    ∀ (dds B : SmtDatatypeDecl), finDtDecl s dds = true →
      __smtx_dd_has_dt s (__smtx_datatype_decl_bounded_step uc false dds B) = true
  | .nil, _, h => by simp [finDtDecl] at h
  | .cons sF dF ddR, B, h => by
    simp only [finDtDecl, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [__smtx_datatype_decl_bounded_step]
    rcases h with ⟨hs, hd⟩ | hR
    · have hsEq : s = sF := by simpa [native_streq] using hs
      by_cases hHas : __smtx_dd_has_dt sF B = true
      · rw [native_ite, ite_eq_right (by simp [SmtEval.native_and, native_not, hHas])]
        exact dd_has_dt_step_mono ddR B (hsEq ▸ hHas)
      · have hDb := finDt_bounded (uc := uc) (B := B) hd
        have hCond : (native_and (native_not (__smtx_dd_has_dt sF B))
            (__smtx_datatype_bounded uc false dF B)) = true := by
          cases hb : __smtx_dd_has_dt sF B <;> simp_all [SmtEval.native_and, native_not]
        rw [native_ite, ite_eq_left hCond]
        exact dd_has_dt_step_mono ddR _ (by simp [__smtx_dd_has_dt, native_or, hs])
    · by_cases hC : (native_and (native_not (__smtx_dd_has_dt sF B))
          (__smtx_datatype_bounded uc false dF B)) = true
      · rw [native_ite, ite_eq_left hC]
        exact finDtDecl_step ddR _ hR
      · rw [native_ite, ite_eq_right hC]
        exact finDtDecl_step ddR B hR
termination_by dds => (sizeOf dds, 0)
end

/-- Sorts that have a canonical value distinct from `__smtx_type_default T` in every model. -/
def twoCanonOk : SmtType → Bool
  | .Bool | .Char | .Int | .Real | .FunType _ _ => true
  | .BitVec n => n != 0
  | .Seq T | .Set T => defSort T
  | .Map A B => defSort A && twoCanonOk B
  | _ => false

theorem twoCanonOk_defSort : ∀ {T : SmtType}, twoCanonOk T = true → defSort T = true
  | .Bool, _ | .Char, _ | .Int, _ | .Real, _ | .FunType _ _, _ => rfl
  | .BitVec _, _ => rfl
  | .Seq _, _ | .Set _, _ => rfl
  | .Map _ B, h => by
    simp only [twoCanonOk, Bool.and_eq_true] at h
    exact twoCanonOk_defSort (T := B) h.2
  | .None, h | .RegLan, h | .TypeRef _, h | .USort _, h | .Datatype _ _, h
  | .DtcAppType _ _, h => by simp [twoCanonOk] at h

theorem twoCanonOk_sound {uc : SmtUSortDom} (huc : usort_dom_wf uc) :
    ∀ {T : SmtType}, twoCanonOk T = true →
      ∃ v : SmtValue, __smtx_typeof_value v = T ∧
        __smtx_value_canonical uc v = true ∧ v ≠ __smtx_type_default T
  | .Bool, _ => ⟨.Boolean true, rfl, rfl, by simp [__smtx_type_default]⟩
  | .Char, _ => ⟨.Char 97, by simp [__smtx_typeof_value, native_ite]; decide,
      by simp [__smtx_value_canonical]; decide, by simp [__smtx_type_default]⟩
  | .Int, _ => ⟨.Numeral 1, rfl, rfl, by simp [__smtx_type_default]⟩
  | .Real, _ => ⟨.Real 1, rfl, rfl, by simp [__smtx_type_default, native_mk_real]⟩
  | .FunType T1 T2, _ => ⟨.Fun 1 T1 T2, rfl, rfl,
      by simp [__smtx_type_default, native_default_fun_id]⟩
  | .BitVec w, h => by
    have hw : w ≠ 0 := by simpa [twoCanonOk] using h
    have hpow : (1 : Int) < 2 ^ w := by
      have : (2 : Nat) ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hw)
      have : (1 : Nat) < 2 ^ w := by omega
      exact_mod_cast this
    have hm : (1 : Int) % 2 ^ w = 1 := Int.emod_eq_of_lt (by omega) hpow
    refine ⟨.Binary (native_nat_to_int w) 1, binary_typeof (by omega) hpow, ?_, ?_⟩
    · simp [__smtx_value_canonical, native_ite, native_zleq, native_zeq, native_mod_total,
        nat_pow2_eq', native_nat_to_int, hm]
    · simp [__smtx_type_default]
  | .Seq T, h => by
    obtain ⟨hT1, hT2⟩ := defSort_default (by simpa [twoCanonOk] using h)
    refine ⟨.Seq (.cons (__smtx_type_default T) (.empty T)), ?_, ?_, ?_⟩
    · simp [__smtx_typeof_value, __smtx_typeof_seq_value, hT1, native_ite, native_Teq]
    · simp [__smtx_value_canonical, __smtx_seq_canonical, hT2 uc huc, SmtEval.native_and]
    · simp [__smtx_type_default]
  | .Set T, h => by
    obtain ⟨hT1, hT2⟩ := defSort_default (by simpa [twoCanonOk] using h)
    let x := __smtx_type_default T
    let m := setOf T [x]
    refine ⟨.Set m, ?_, setOf_value_canonical uc T [x] (by simpa using hT2 uc huc), ?_⟩
    · simp only [__smtx_typeof_value, __smtx_map_to_set_type]
      rw [show __smtx_typeof_map_value m = .Map T .Bool from setOf_typeof T [x] (by simpa using hT1)]
    · intro heq
      simp only [__smtx_type_default] at heq
      have hl := congrArg (fun mp => __smtx_map_lookup mp x) (SmtValue.Set.inj heq)
      rw [setOf_lookup uc T [x] x (by simpa using hT2 uc huc)] at hl
      simp [__smtx_map_lookup] at hl
  | .Map A B, h => by
    simp only [twoCanonOk, Bool.and_eq_true] at h
    obtain ⟨hA1, hA2⟩ := defSort_default h.1
    have hBd := twoCanonOk_defSort (T := B) h.2
    obtain ⟨hB1, -⟩ := defSort_default hBd
    obtain ⟨v, hvT, hvC, hvNe⟩ := twoCanonOk_sound huc h.2
    let k := __smtx_type_default A
    let d := __smtx_type_default B
    have hdM := default_map_canonical huc A hBd
    have hEC : EntriesCanonical uc [(k, v)] := by simpa [EntriesCanonical] using ⟨hA2 uc huc, hvC⟩
    have hne : __smtx_type_default B ≠ .NotValue := fun e => by
      rw [e] at hB1; simp [__smtx_typeof_value] at hB1; cases B <;> simp_all [defSort]
    let m := mapOf A d [(k, v)]
    refine ⟨.Map m, ?_, mapOf_value_canonical uc A d hdM [(k, v)] hEC, ?_⟩
    · exact mapOf_typeof A B d hB1 [(k, v)] (by simpa using ⟨hA1, hvT⟩)
    · intro heq
      have hdv : native_veq (__smtx_type_default B) .NotValue = false := by
        simp [native_veq, hne]
      rw [__smtx_type_default] at heq
      simp only [native_ite, hdv, Bool.false_eq_true, ↓reduceIte] at heq
      have hl := congrArg (fun mp => __smtx_map_lookup mp k) (SmtValue.Map.inj heq)
      rw [mapOf_lookup uc A d hdM [(k, v)] k hEC] at hl
      exact hvNe (by simpa [lookupE, __smtx_map_lookup] using hl)
  | .None, h | .RegLan, h | .TypeRef _, h | .USort _, h | .Datatype _ _, h
  | .DtcAppType _ _, h => by simp [twoCanonOk] at h

/-- Sorts that are definitely infinite in every well-formed model. -/
def infKeyOk : SmtType → Bool
  | .Int | .Real | .FunType _ _ => true
  | .Seq T => defSort T
  | .Set T => infKeyOk T
  | .Map A B => (infKeyOk A && twoCanonOk B) || (defSort A && infKeyOk B)
  | _ => false

theorem infKeyOk_defSort : ∀ {T : SmtType}, infKeyOk T = true → defSort T = true
  | .Int, _ | .Real, _ | .FunType _ _, _ | .Seq _, _ | .Set _, _ => rfl
  | .Map _ B, h => by
    simp only [infKeyOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, hB⟩ | ⟨_, hB⟩
    · exact twoCanonOk_defSort (T := B) hB
    · exact infKeyOk_defSort (T := B) hB
  | .None, h | .Bool, h | .RegLan, h | .BitVec _, h | .Char, h | .TypeRef _, h
  | .USort _, h | .Datatype _ _, h | .DtcAppType _ _, h => by simp [infKeyOk] at h

theorem infKeyOk_sound {uc : SmtUSortDom} (huc : usort_dom_wf uc) :
    ∀ {T : SmtType}, infKeyOk T = true → InfCanon uc T
  | .Int, _ => infCanon_of_inj (outsideValue_inj (.inl rfl))
      (outsideValue_typed (.inl rfl)) (outsideValue_canonical (.inl rfl) uc)
  | .Real, _ => infCanon_of_inj (outsideValue_inj (.inr (.inl rfl)))
      (outsideValue_typed (.inr (.inl rfl))) (outsideValue_canonical (.inr (.inl rfl)) uc)
  | .FunType T1 T2, _ => infCanon_of_inj
      (f := fun n : Nat => SmtValue.Fun (n : ModelId) T1 T2)
      (fun _ _ h => by exact_mod_cast (SmtValue.Fun.inj h).1)
      (fun _ => rfl) (fun _ => rfl)
  | .Seq T, h => by
    obtain ⟨hT1, hT2⟩ := defSort_default (by simpa [infKeyOk] using h)
    exact infCanon_seq hT1 (hT2 uc huc)
  | .Set T, h => infCanon_set (infKeyOk_sound huc (by simpa [infKeyOk] using h))
  | .Map A B, h => by
    simp only [infKeyOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hBd := twoCanonOk_defSort (T := B) hB
      obtain ⟨hB1, -⟩ := defSort_default hBd
      obtain ⟨v, hvT, hvC, hvNe⟩ := twoCanonOk_sound huc hB
      exact infCanon_map_of_keys (infKeyOk_sound huc hA) (default_map_canonical huc A hBd)
        hB1 hvT hvC hvNe
    · obtain ⟨hA1, hA2⟩ := defSort_default hA
      have hBd := infKeyOk_defSort (T := B) hB
      exact infCanon_map_of_vals hA1 (hA2 uc huc) (default_map_canonical huc A hBd)
        (defSort_default hBd).1 (infKeyOk_sound huc hB)
  | .None, h | .Bool, h | .RegLan, h | .BitVec _, h | .Char, h | .TypeRef _, h
  | .USort _, h | .Datatype _ _, h | .DtcAppType _ _, h => by simp [infKeyOk] at h

/-- Computes whether `T` satisfies `KeyExt` in every well-formed model. -/
def keyExtOk : SmtType → Bool
  | .Bool | .BitVec _ | .Char | .Int | .Real | .USort _ | .FunType _ _ => true
  | .Seq T => defSort T
  | .Set T => keyExtOk T
  | .Map A B =>
    unitSort B ||
    (finField A && finField B) ||
    (defSort A && infKeyOk B) ||
    (keyExtOk A && keyExtOk B && defSort A && twoOrUnitOk B)
  | .Datatype s dd => finDtDecl s dd
  | _ => false

theorem keyExtOk_sound {uc : SmtUSortDom} (huc : usort_dom_wf uc) :
    ∀ {T : SmtType}, keyExtOk T = true → KeyExt uc T
  | .Bool, _ => .inl (by simp [__smtx_is_finite_type, __smtx_type_bounded, native_not])
  | .BitVec _, _ => .inl (by
      simp [__smtx_is_finite_type, __smtx_type_bounded, native_not, native_or])
  | .Char, _ => .inl (by simp [__smtx_is_finite_type, __smtx_type_bounded, native_not])
  | .Int, _ => .inr (infCanon_of_inj (outsideValue_inj (.inl rfl))
      (outsideValue_typed (.inl rfl)) (outsideValue_canonical (.inl rfl) uc))
  | .Real, _ => .inr (infCanon_of_inj (outsideValue_inj (.inr (.inl rfl)))
      (outsideValue_typed (.inr (.inl rfl))) (outsideValue_canonical (.inr (.inl rfl)) uc))
  | .USort n, _ => keyExt_usort n
  | .FunType T1 T2, _ => .inr (infCanon_of_inj
      (f := fun n : Nat => SmtValue.Fun (n : ModelId) T1 T2)
      (fun _ _ h => by exact_mod_cast (SmtValue.Fun.inj h).1)
      (fun _ => rfl) (fun _ => rfl))
  | .Seq T, h => by
    obtain ⟨hT1, hT2⟩ := defSort_default (by simpa [keyExtOk] using h)
    exact .inr (infCanon_seq hT1 (hT2 uc huc))
  | .Set T, h => by
    rcases keyExtOk_sound huc (by simpa [keyExtOk] using h) with hfin | hinf
    · left
      simp only [__smtx_is_finite_type] at hfin ⊢
      simp [__smtx_type_bounded, SmtEval.native_and, native_not, hfin]
    · exact .inr (infCanon_set hinf)
  | .Map A B, h => by
    simp only [keyExtOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((hU | ⟨hAf, hBf⟩) | ⟨hAd, hBi⟩) | ⟨⟨⟨hA, hB⟩, hAd⟩, hBu⟩
    · left
      simp [__smtx_is_finite_type, __smtx_type_bounded, native_or,
        unitSort_bounded (uc := uc) hU]
    · left
      have hAb : __smtx_type_bounded uc false A = true := by
        have := finField_bounded (uc := uc) (B := .nil) hAf
        cases A <;> simp_all [finField, __smtx_field_type_bounded]
      have hBb : __smtx_type_bounded uc false B = true := by
        have := finField_bounded (uc := uc) (B := .nil) hBf
        cases B <;> simp_all [finField, __smtx_field_type_bounded]
      simp [__smtx_is_finite_type, __smtx_type_bounded, native_or, SmtEval.native_and,
        native_not, hAb, hBb]
    · obtain ⟨hA1, hA2⟩ := defSort_default hAd
      have hBd := infKeyOk_defSort (T := B) hBi
      exact .inr (infCanon_map_of_vals hA1 (hA2 uc huc) (default_map_canonical huc A hBd)
        (defSort_default hBd).1 (infKeyOk_sound huc hBi))
    · rcases twoOrUnitOk_sound huc hBu with hUnit | ⟨v, hvT, hvC, hvNe⟩
      · left; simp [__smtx_is_finite_type, __smtx_type_bounded, native_or, hUnit]
      · have hBd := twoOrUnitOk_defSort (T := B) hBu
        rcases keyExtOk_sound huc hA with hAfin | hAinf
        · rcases keyExtOk_sound huc hB with hBfin | hBinf
          · left
            simp only [__smtx_is_finite_type] at hAfin hBfin ⊢
            simp [__smtx_type_bounded, native_or, SmtEval.native_and, native_not, hAfin, hBfin]
          · obtain ⟨hA1, hA2⟩ := defSort_default hAd
            exact .inr (infCanon_map_of_vals hA1 (hA2 uc huc) (default_map_canonical huc A hBd)
              (defSort_default hBd).1 hBinf)
        · exact .inr (infCanon_map_of_keys hAinf (default_map_canonical huc A hBd)
            (defSort_default hBd).1 hvT hvC hvNe)
  | .Datatype s dd, h => by
    left
    have := finField_bounded (uc := uc) (B := .nil) (T := .Datatype s dd)
      (by simpa [finField, keyExtOk] using h)
    simpa [__smtx_is_finite_type, __smtx_field_type_bounded] using this
  | .None, h | .RegLan, h | .TypeRef _, h | .DtcAppType _ _, h => by simp [keyExtOk] at h

/-! ## Extensionality of maps from `KeyExt` or a shared base map -/

theorem map_default_eq_of_lookup_eq {uc : SmtUSortDom} {A B : SmtType} {m1 m2 : SmtMap}
    (hExt : KeyExt uc A)
    (hm1Ty : __smtx_typeof_map_value m1 = .Map A B)
    (hm2Ty : __smtx_typeof_map_value m2 = .Map A B)
    (hm1Can : __smtx_map_canonical uc m1 = true)
    (hm2Can : __smtx_map_canonical uc m2 = true)
    (hlook : ∀ v, __smtx_typeof_value v = A → __smtx_value_canonical uc v = true →
      __smtx_map_lookup m1 v = __smtx_map_lookup m2 v) :
    __smtx_map_get_default m1 = __smtx_map_get_default m2 := by
  rcases hExt with hfin | hinf
  · obtain ⟨-, hd1Ty, -, -⟩ := map_entries_inv uc A B m1 hm1Ty hm1Can
    obtain ⟨-, hd2Ty, -, -⟩ := map_entries_inv uc A B m2 hm2Ty hm2Can
    have hdl1 := map_default_leaf_canonical hm1Can
    have hdl2 := map_default_leaf_canonical hm2Can
    rw [map_default_leaf_eq_default_of_type hm1Ty] at hdl1
    rw [map_default_leaf_eq_default_of_type hm2Ty] at hdl2
    simp only [__smtx_map_canonical, __smtx_map_default_canonical, SmtEval.native_and, native_ite,
      hfin, ↓reduceIte, Bool.and_eq_true] at hdl1 hdl2
    have h1 := Smtm.eq_of_native_veq_true hdl1.1
    have h2 := Smtm.eq_of_native_veq_true hdl2.1
    rw [hd1Ty] at h1
    rw [hd2Ty] at h2
    exact h1.trans h2.symm
  · obtain ⟨v, hv, hvTy, hvCan⟩ := hinf (mapKeys m1 ++ mapKeys m2)
    have h1 : v ∉ mapKeys m1 := fun h => hv (List.mem_append_left _ h)
    have h2 : v ∉ mapKeys m2 := fun h => hv (List.mem_append_right _ h)
    rw [← lookup_not_key h1, ← lookup_not_key h2]
    exact hlook v hvTy hvCan

theorem map_diff_selects_of_ext {M : SmtModel} (huc : usort_dom_wf M.usortDom)
    {m1 m2 : SmtMap} {A B : SmtType}
    (hm1Ty : __smtx_typeof_map_value m1 = .Map A B)
    (hm2Ty : __smtx_typeof_map_value m2 = .Map A B)
    (hm1Can : __smtx_map_canonical M.usortDom m1 = true)
    (hm2Can : __smtx_map_canonical M.usortDom m2 = true)
    (hBNeRegLan : B ≠ .RegLan)
    (hExt : __smtx_map_get_default m1 = __smtx_map_get_default m2 ∨ KeyExt M.usortDom A)
    (hNe : __smtx_model_eval_eq (.Map m1) (.Map m2) = .Boolean false) :
    __smtx_model_eval_eq
        (__smtx_map_lookup m1 (native_eval_map_diff M m1 m2))
        (__smtx_map_lookup m2 (native_eval_map_diff M m1 m2)) =
      .Boolean false := by
  classical
  change __smtx_model_eval_eq
      (__smtx_map_lookup m1 (native_eval_map_diff M m1 m2))
      (__smtx_map_lookup m2 (native_eval_map_diff M m1 m2)) = .Boolean false
  rw [hm1Ty, hm2Ty]
  simp [native_ite, native_Teq, SmtEval.native_and]
  by_cases hDiff :
      ∃ i : SmtValue,
        __smtx_typeof_value i = A ∧
          __smtx_value_canonical M.usortDom i = true ∧
            native_veq (__smtx_map_lookup m1 i) (__smtx_map_lookup m2 i) = false
  · have hSpec := Classical.choose_spec hDiff
    have hFalse := model_eval_eq_false_of_native_veq_false_non_reglan
      (Smtm.map_lookup_typed hm1Ty hSpec.1)
      (Smtm.map_lookup_typed hm2Ty hSpec.1)
      hBNeRegLan hSpec.2.2
    simpa [hDiff] using hFalse
  · exfalso
    have hAgree : ∀ v, __smtx_typeof_value v = A → __smtx_value_canonical M.usortDom v = true →
        __smtx_map_lookup m1 v = __smtx_map_lookup m2 v := by
      intro v hvTy hvCan
      cases hVeq : native_veq (__smtx_map_lookup m1 v) (__smtx_map_lookup m2 v)
      · exact False.elim (hDiff ⟨v, hvTy, hvCan, hVeq⟩)
      · exact Smtm.eq_of_native_veq_true hVeq
    have hDef : __smtx_map_get_default m1 = __smtx_map_get_default m2 :=
      hExt.elim id fun hK =>
        map_default_eq_of_lookup_eq hK hm1Ty hm2Ty hm1Can hm2Can hAgree
    have hLeafEq := map_default_leaf_eq_of_get_default_eq hm1Ty hm2Ty hDef
    have hLookupEq : ∀ v : SmtValue, __smtx_map_lookup m1 v = __smtx_map_lookup m2 v := fun v => by
      by_cases hv : __smtx_typeof_value v = A ∧ __smtx_value_canonical M.usortDom v = true
      · exact hAgree v hv.1 hv.2
      · calc
          __smtx_map_lookup m1 v = __smtx_map_get_default m1 :=
            map_lookup_eq_default_of_not_typed_canonical huc hm1Ty hm1Can hv
          _ = __smtx_map_get_default m2 := hDef
          _ = __smtx_map_lookup m2 v :=
            (map_lookup_eq_default_of_not_typed_canonical huc hm2Ty hm2Can hv).symm
    have hEq : m1 = m2 := Smtm.map_ext_of_lookup_eq hm1Can hm2Can hLeafEq hLookupEq
    subst m2
    simp [__smtx_model_eval_eq, native_veq] at hNe

/-! ## Individual map laws -/

section
variable (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)

include hty hw

/-- The value of a term of a map sort is a canonical map of that sort. -/
theorem map_val {m : SmtTerm} {A B : SmtType} (hm : __smtx_typeof m = .Map A B) :
    ∃ mv, __smtx_model_eval M m = .Map mv ∧
      __smtx_typeof_map_value mv = .Map A B ∧
      __smtx_map_canonical M.usortDom mv = true := by
  obtain ⟨h1, h2⟩ := hty.1 M m hw (by rw [hm]; simp)
  rw [hm] at h1
  obtain ⟨mv, hmv⟩ := map_value_canonical h1
  rw [hmv] at h1 h2
  exact ⟨mv, hmv, by simpa [__smtx_typeof_value] using h1,
    by simpa [__smtx_value_canonical] using h2⟩

theorem eval_mapBase_default {A B : SmtType} (t : SmtTerm) :
    ∀ {mt mb : SmtMap},
      __smtx_typeof t = .Map A B →
      __smtx_model_eval M t = .Map mt →
      __smtx_model_eval M (mapBase t) = .Map mb →
      __smtx_map_get_default mt = __smtx_map_get_default mb := by
  fun_induction mapBase t with
  | case1 m k v ih =>
    intro mt mb ht hmt hmb
    have hmTy := typeof_store_left ht
    obtain ⟨mm, hmm, -, -⟩ := map_val hty hw hmTy
    have hupd : mt = __smtx_map_update_aux (__smtx_map_get_default mm) mm
        (__smtx_model_eval M k) (__smtx_model_eval M v) := by
      simp only [__smtx_model_eval, hmm, __smtx_model_eval_store, __smtx_map_store] at hmt
      exact SmtValue.Map.inj hmt.symm
    rw [hupd, map_update_aux_get_default]
    exact ih hmTy hmm hmb
  | case2 m =>
    intro mt mb _ hmt hmb
    exact congrArg __smtx_map_get_default (SmtValue.Map.inj (hmt.symm.trans hmb))

omit hty hw in
theorem eval_select_store {m k1 k2 v : SmtTerm} {mv : SmtMap}
    (hm : __smtx_model_eval M m = .Map mv) :
    __smtx_model_eval M (.select (.store m k1 v) k2) =
      __smtx_map_lookup
        (__smtx_map_update_aux (__smtx_map_get_default mv) mv
          (__smtx_model_eval M k1) (__smtx_model_eval M v))
        (__smtx_model_eval M k2) := by
  simp only [__smtx_model_eval, hm, __smtx_model_eval_store, __smtx_map_store,
    __smtx_model_eval_select, __smtx_map_select]

/-- Read-over-write at the same key: `select (store m k v) k = v`. -/
theorem row_same_law {m k v : SmtTerm} {A B : SmtType}
    (hm : __smtx_typeof m = .Map A B) (hBN : B ≠ .None) (hBR : B ≠ .RegLan)
    (hv : __smtx_typeof v = B) :
    __smtx_model_eval M (.eq (.select (.store m k v) k) v) = .Boolean true := by
  obtain ⟨mv, hmv, -, hmc⟩ := map_val hty hw hm
  obtain ⟨htv, -⟩ := hty.1 M v hw (by rw [hv]; exact hBN)
  rw [hv] at htv
  simp only [__smtx_model_eval, hmv, __smtx_model_eval_store, __smtx_map_store,
    __smtx_model_eval_select, __smtx_map_select]
  rw [map_lookup_update_aux_same hmc, eval_eq_veq_left (by rw [htv]; exact hBR)]
  simp [native_veq]

/-- Read-over-write at distinct keys: `k1 ≠ k2 → select (store m k1 v) k2 = select m k2`. -/
theorem row_diff_law {m k1 k2 v : SmtTerm} {A B : SmtType}
    (hm : __smtx_typeof m = .Map A B) (hAN : A ≠ .None) (hAR : A ≠ .RegLan)
    (hBN : B ≠ .None) (hBR : B ≠ .RegLan)
    (hk1 : __smtx_typeof k1 = A) (hk2 : __smtx_typeof k2 = A) :
    __smtx_model_eval M
      (.imp (.not (.eq k1 k2)) (.eq (.select (.store m k1 v) k2) (.select m k2))) =
      .Boolean true := by
  obtain ⟨mv, hmv, -, hmc⟩ := map_val hty hw hm
  obtain ⟨htk1, -⟩ := hty.1 M k1 hw (by rw [hk1]; exact hAN)
  rw [hk1] at htk1
  have hsel := typeof_select_map hm hk2
  obtain ⟨htsk2, -⟩ := hty.1 M (.select m k2) hw (by rw [hsel]; exact hBN)
  rw [hsel] at htsk2
  have hselEq : __smtx_typeof_value (__smtx_map_lookup mv (__smtx_model_eval M k2)) = B := by
    simpa only [__smtx_model_eval, hmv, __smtx_model_eval_select, __smtx_map_select] using htsk2
  have he12 : __smtx_model_eval M (.not (.eq k1 k2)) =
      .Boolean (!native_veq (__smtx_model_eval M k1) (__smtx_model_eval M k2)) := by
    simp only [__smtx_model_eval]
    rw [eval_eq_veq_left (by rw [htk1]; exact hAR)]
    cases native_veq (__smtx_model_eval M k1) (__smtx_model_eval M k2) <;> rfl
  have hval := eval_select_store (M := M) (k1 := k1) (k2 := k2) (v := v) hmv
  have hbase : __smtx_model_eval M (.select m k2) =
      __smtx_map_lookup mv (__smtx_model_eval M k2) := by
    simp only [__smtx_model_eval, hmv, __smtx_model_eval_select, __smtx_map_select]
  obtain ⟨c, hc⟩ := eval_eqT (M := M) (.select (.store m k1 v) k2) (.select m k2)
  refine imp_holds he12 hc fun h => ?_
  have hfalse : native_veq (__smtx_model_eval M k1) (__smtx_model_eval M k2) = false := by
    simpa using h
  have hred : __smtx_model_eval M (.select (.store m k1 v) k2) =
      __smtx_map_lookup mv (__smtx_model_eval M k2) := by
    rw [hval]
    exact map_lookup_update_aux_other (uc := M.usortDom) (m := mv)
      (i := __smtx_model_eval M k1) (j := __smtx_model_eval M k2)
      (e := __smtx_model_eval M v) hmc hfalse
  change __smtx_model_eval_eq (__smtx_model_eval M (.select (.store m k1 v) k2))
      (__smtx_model_eval M (.select m k2)) = .Boolean c at hc
  rw [hred, hbase, eval_eq_veq_left (by rw [hselEq]; exact hBR)] at hc
  simpa [native_veq] using hc.symm

/-- Read-over-write at equal keys: `k1 = k2 → select (store m k1 v) k2 = v`. -/
theorem row_eq_law {m k1 k2 v : SmtTerm} {A B : SmtType}
    (hm : __smtx_typeof m = .Map A B) (hAN : A ≠ .None) (hAR : A ≠ .RegLan)
    (hBN : B ≠ .None) (hBR : B ≠ .RegLan)
    (hk1 : __smtx_typeof k1 = A) (hv : __smtx_typeof v = B) :
    __smtx_model_eval M (.imp (.eq k1 k2) (.eq (.select (.store m k1 v) k2) v)) =
      .Boolean true := by
  obtain ⟨mv, hmv, -, hmc⟩ := map_val hty hw hm
  obtain ⟨htk1, -⟩ := hty.1 M k1 hw (by rw [hk1]; exact hAN)
  rw [hk1] at htk1
  obtain ⟨htv, -⟩ := hty.1 M v hw (by rw [hv]; exact hBN)
  rw [hv] at htv
  have he12 : __smtx_model_eval M (.eq k1 k2) =
      .Boolean (native_veq (__smtx_model_eval M k1) (__smtx_model_eval M k2)) := by
    simp only [__smtx_model_eval]
    exact eval_eq_veq_left (by rw [htk1]; exact hAR)
  obtain ⟨c, hc⟩ := eval_eqT (M := M) (.select (.store m k1 v) k2) v
  refine imp_holds he12 hc fun h => ?_
  have h12 := Smtm.eq_of_native_veq_true h
  have hred : __smtx_model_eval M (.select (.store m k1 v) k2) = __smtx_model_eval M v := by
    rw [eval_select_store hmv, ← h12]
    exact map_lookup_update_aux_same hmc
  change __smtx_model_eval_eq (__smtx_model_eval M (.select (.store m k1 v) k2))
      (__smtx_model_eval M v) = .Boolean c at hc
  rw [hred, eval_eq_veq_left (by rw [htv]; exact hBR)] at hc
  simpa [native_veq] using hc.symm

/-- Map congruence: `a = b → select a k = select b k`. -/
theorem map_cong_law {a b k : SmtTerm} {A B : SmtType}
    (ha : __smtx_typeof a = .Map A B) (hb : __smtx_typeof b = .Map A B)
    (hBN : B ≠ .None) (hBR : B ≠ .RegLan) (hk : __smtx_typeof k = A) :
    __smtx_model_eval M (.imp (.eq a b) (.eq (.select a k) (.select b k))) = .Boolean true := by
  obtain ⟨m1, h1, -, -⟩ := map_val hty hw ha
  obtain ⟨m2, h2, -, -⟩ := map_val hty hw hb
  have hsel := typeof_select_map ha hk
  obtain ⟨htsk, -⟩ := hty.1 M (.select a k) hw (by rw [hsel]; exact hBN)
  rw [hsel] at htsk
  have hselEq : __smtx_typeof_value (__smtx_map_lookup m1 (__smtx_model_eval M k)) = B := by
    simpa only [__smtx_model_eval, h1, __smtx_model_eval_select, __smtx_map_select] using htsk
  have heL : __smtx_model_eval M (.eq a b) = .Boolean (decide (m1 = m2)) := by
    simp only [__smtx_model_eval, h1, h2, __smtx_model_eval_eq, native_veq, SmtValue.Map.injEq]
  obtain ⟨c, hc⟩ := eval_eqT (M := M) (.select a k) (.select b k)
  refine imp_holds heL hc fun h => ?_
  have hm := of_decide_eq_true h
  simp only [__smtx_model_eval, h1, h2, hm, __smtx_model_eval_select, __smtx_map_select] at hc
  rw [eval_eq_veq_left (by rw [hm] at hselEq; rw [hselEq]; exact hBR)] at hc
  simpa [native_veq] using hc.symm

/-- Key congruence for map selection: `k1 = k2 → select m k1 = select m k2`. -/
theorem map_select_key_cong_law {m k1 k2 : SmtTerm} {A B : SmtType}
    (hm : __smtx_typeof m = .Map A B) (hAN : A ≠ .None) (hAR : A ≠ .RegLan)
    (hBN : B ≠ .None) (hBR : B ≠ .RegLan) (hk1 : __smtx_typeof k1 = A) :
    __smtx_model_eval M (.imp (.eq k1 k2) (.eq (.select m k1) (.select m k2))) =
      .Boolean true := by
  obtain ⟨mv, hmv, -, -⟩ := map_val hty hw hm
  obtain ⟨htk1, -⟩ := hty.1 M k1 hw (by rw [hk1]; exact hAN)
  rw [hk1] at htk1
  have hsel := typeof_select_map hm hk1
  obtain ⟨htsk1, -⟩ := hty.1 M (.select m k1) hw (by rw [hsel]; exact hBN)
  rw [hsel] at htsk1
  have hselEq : __smtx_typeof_value (__smtx_map_lookup mv (__smtx_model_eval M k1)) = B := by
    simpa only [__smtx_model_eval, hmv, __smtx_model_eval_select, __smtx_map_select] using htsk1
  have heL : __smtx_model_eval M (.eq k1 k2) =
      .Boolean (native_veq (__smtx_model_eval M k1) (__smtx_model_eval M k2)) := by
    simp only [__smtx_model_eval]
    exact eval_eq_veq_left (by rw [htk1]; exact hAR)
  obtain ⟨c, hc⟩ := eval_eqT (M := M) (.select m k1) (.select m k2)
  refine imp_holds heL hc fun h => ?_
  have h12 := Smtm.eq_of_native_veq_true h
  simp only [__smtx_model_eval, hmv, __smtx_model_eval_select, __smtx_map_select, ← h12] at hc
  rw [eval_eq_veq_left (by rw [hselEq]; exact hBR)] at hc
  simpa [native_veq] using hc.symm

/-- Map extensionality via `map_diff`. -/
theorem map_diff_law {a b : SmtTerm} {A B : SmtType}
    (ha : __smtx_typeof a = .Map A B) (hb : __smtx_typeof b = .Map A B)
    (hBN : B ≠ .None) (hBR : B ≠ .RegLan)
    (hd : __smtx_typeof (.map_diff a b) = A)
    (hExt : mapBase a = mapBase b ∨ KeyExt M.usortDom A) :
    __smtx_model_eval M (.imp (.eq (.select a (.map_diff a b)) (.select b (.map_diff a b)))
      (.eq a b)) = .Boolean true := by
  obtain ⟨m1, h1, t1, c1⟩ := map_val hty hw ha
  obtain ⟨m2, h2, t2, c2⟩ := map_val hty hw hb
  have hdTy := typeof_select_map ha hd
  obtain ⟨ht1, -⟩ := hty.1 M (.select a (.map_diff a b)) hw (by rw [hdTy]; exact hBN)
  rw [hdTy] at ht1
  have hsel1Ty : __smtx_typeof_value
      (__smtx_map_lookup m1 (__smtx_model_eval M (.map_diff a b))) = B := by
    have ev1 : __smtx_model_eval M (.select a (.map_diff a b)) =
        __smtx_map_lookup m1 (__smtx_model_eval M (.map_diff a b)) := by
      rw [__smtx_model_eval.eq_def]
      simp only [h1, __smtx_model_eval_select, __smtx_map_select]
    rwa [ev1] at ht1
  have heL : __smtx_model_eval M (.eq (.select a (.map_diff a b)) (.select b (.map_diff a b))) =
      .Boolean (native_veq (__smtx_map_lookup m1 (__smtx_model_eval M (.map_diff a b)))
        (__smtx_map_lookup m2 (__smtx_model_eval M (.map_diff a b)))) := by
    have ev1 : __smtx_model_eval M (.select a (.map_diff a b)) =
        __smtx_map_lookup m1 (__smtx_model_eval M (.map_diff a b)) := by
      rw [__smtx_model_eval.eq_def]
      simp only [h1, __smtx_model_eval_select, __smtx_map_select]
    have ev2 : __smtx_model_eval M (.select b (.map_diff a b)) =
        __smtx_map_lookup m2 (__smtx_model_eval M (.map_diff a b)) := by
      rw [__smtx_model_eval.eq_def]
      simp only [h2, __smtx_model_eval_select, __smtx_map_select]
    change __smtx_model_eval_eq (__smtx_model_eval M (.select a (.map_diff a b)))
      (__smtx_model_eval M (.select b (.map_diff a b))) = _
    rw [ev1, ev2]
    exact eval_eq_veq_left (by rw [hsel1Ty]; exact hBR)
  have heR : __smtx_model_eval M (.eq a b) = .Boolean (decide (m1 = m2)) := by
    simp only [__smtx_model_eval, h1, h2, __smtx_model_eval_eq, native_veq, SmtValue.Map.injEq]
  have hD : __smtx_map_get_default m1 = __smtx_map_get_default m2 ∨ KeyExt M.usortDom A := by
    rcases hExt with hbase | hK
    · left
      obtain ⟨mb, hmb, -, -⟩ := map_val hty hw (typeof_mapBase a ha)
      exact (eval_mapBase_default hty hw a ha h1 hmb).trans
        (eval_mapBase_default hty hw b hb h2 (hbase ▸ hmb)).symm
    · exact .inr hK
  refine imp_holds heL heR fun h => ?_
  by_contra hne
  have hNe : __smtx_model_eval_eq (.Map m1) (.Map m2) = .Boolean false := by
    simpa [__smtx_model_eval_eq, native_veq] using hne
  have hf : __smtx_model_eval_eq
      (__smtx_map_lookup m1 (__smtx_model_eval M (.map_diff a b)))
      (__smtx_map_lookup m2 (__smtx_model_eval M (.map_diff a b))) = .Boolean false := by
    have := map_diff_selects_of_ext hw.2.2.2 t1 t2 c1 c2 hBR hD hNe
    simp only [__smtx_model_eval, h1, h2, __smtx_map_diff]
    exact this
  rw [eval_eq_veq_left (by rw [hsel1Ty]; exact hBR), h] at hf
  cases hf

end

/-! ## Collecting map terms and emitting laws -/

/-- Map equalities in `ts`, with shared key and value sorts. -/
def mapPairs (ts : List SmtTerm) : List (SmtTerm × SmtTerm × SmtType × SmtType) :=
  dedupBy (fun p q => p.1 == q.1 && p.2.1 == q.2.1 &&
      native_Teq p.2.2.1 q.2.2.1 && native_Teq p.2.2.2 q.2.2.2) <|
    ts.flatMap fun
      | .eq a b => (mapSort a b).toList.map fun (A, B) => (a, b, A, B)
      | _ => []

/-- Well-typed `store` terms in `ts`. -/
def mapStores (ts : List SmtTerm) : List (SmtTerm × SmtTerm × SmtTerm × SmtType × SmtType) :=
  dedupBy (fun p q => p.1 == q.1 && p.2.1 == q.2.1 && p.2.2.1 == q.2.2.1 &&
      native_Teq p.2.2.2.1 q.2.2.2.1 && native_Teq p.2.2.2.2 q.2.2.2.2) <|
    ts.flatMap fun
      | .store m k v => (mapSort1 m).toList.filterMap fun (A, B) =>
          if __smtx_typeof k = A ∧ __smtx_typeof v = B then some (m, k, v, A, B) else none
      | _ => []

/-- Well-typed `select` terms in `ts`. -/
def mapSelects (ts : List SmtTerm) : List (SmtTerm × SmtTerm × SmtType × SmtType) :=
  dedupBy (fun p q => p.1 == q.1 && p.2.1 == q.2.1 &&
      native_Teq p.2.2.1 q.2.2.1 && native_Teq p.2.2.2 q.2.2.2) <|
    ts.flatMap fun
      | .select m k => (mapSort1 m).toList.filterMap fun (A, B) =>
          if __smtx_typeof k = A then some (m, k, A, B) else none
      | _ => []

theorem mapPairs_spec {ts : List SmtTerm} {a b : SmtTerm} {A B : SmtType}
    (h : (a, b, A, B) ∈ mapPairs ts) :
    __smtx_typeof a = .Map A B ∧ __smtx_typeof b = .Map A B ∧
      A ≠ .None ∧ A ≠ .RegLan ∧ B ≠ .None ∧ B ≠ .RegLan := by
  obtain ⟨t, -, h⟩ := List.mem_flatMap.mp (mem_of_mem_dedupBy h)
  split at h
  · obtain ⟨⟨A', B'⟩, hAB, e⟩ := List.mem_map.mp h
    cases e
    exact mapSort_spec (Option.mem_toList.mp hAB)
  · cases h

theorem mapStores_spec {ts : List SmtTerm} {m k v : SmtTerm} {A B : SmtType}
    (h : (m, k, v, A, B) ∈ mapStores ts) :
    __smtx_typeof m = .Map A B ∧ __smtx_typeof k = A ∧ __smtx_typeof v = B ∧
      A ≠ .None ∧ A ≠ .RegLan ∧ B ≠ .None ∧ B ≠ .RegLan := by
  obtain ⟨t, -, h⟩ := List.mem_flatMap.mp (mem_of_mem_dedupBy h)
  split at h
  · next m' k' v' =>
    obtain ⟨⟨A', B'⟩, hAB, h⟩ := List.mem_filterMap.mp h
    by_cases hkv : __smtx_typeof k' = A' ∧ __smtx_typeof v' = B'
    · simp only [ite_eq_left hkv, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hm, hok⟩ := mapSort1_spec (Option.mem_toList.mp hAB)
      exact ⟨hm, hkv.1, hkv.2, hok⟩
    · simp only [ite_eq_right hkv, reduceCtorEq] at h
  · cases h

theorem mapSelects_spec {ts : List SmtTerm} {m k : SmtTerm} {A B : SmtType}
    (h : (m, k, A, B) ∈ mapSelects ts) :
    __smtx_typeof m = .Map A B ∧ __smtx_typeof k = A ∧
      A ≠ .None ∧ A ≠ .RegLan ∧ B ≠ .None ∧ B ≠ .RegLan := by
  obtain ⟨t, -, h⟩ := List.mem_flatMap.mp (mem_of_mem_dedupBy h)
  split at h
  · next m' k' =>
    obtain ⟨⟨A', B'⟩, hAB, h⟩ := List.mem_filterMap.mp h
    by_cases hk : __smtx_typeof k' = A'
    · simp only [ite_eq_left hk, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hm, hok⟩ := mapSort1_spec (Option.mem_toList.mp hAB)
      exact ⟨hm, hk, hok⟩
    · simp only [ite_eq_right hk, reduceCtorEq] at h
  · cases h

/-- The laws of the maps of the terms `ts`. -/
def mapLawsAt (ts : List SmtTerm) : List SmtTerm :=
  let ps := mapPairs ts
  let stores := mapStores ts
  let sels := mapSelects ts
  let eqs := termEqs ts
  let ks := (setElems ts ++ ps.map fun p => SmtTerm.map_diff p.1 p.2.1).eraseDups
  let ds := ps.filterMap fun (a, b, A, _) =>
    let d := SmtTerm.map_diff a b
    if __smtx_typeof d = A then some (a, b, d, A) else none
  stores.flatMap (fun (m, k1, v, A, _) =>
    .eq (.select (.store m k1 v) k1) v ::
    ds.flatMap fun (a, b, d, A') =>
      if (mapBase a == mapBase m || mapBase b == mapBase m) && native_Teq A A' then
        [.imp (.not (.eq k1 d)) (.eq (.select (.store m k1 v) d) (.select m d)),
         .imp (.eq k1 d) (.eq (.select (.store m k1 v) d) v)]
      else []) ++
  sels.flatMap (fun (m, k2, A, _) =>
    (match m with
      | .store m0 k1 v =>
        match mapSort1 m0 with
        | some (A0, B0) =>
          if native_Teq A0 A && decide (__smtx_typeof k1 = A) && decide (__smtx_typeof v = B0) then
            [.imp (.not (.eq k1 k2)) (.eq (.select (.store m0 k1 v) k2) (.select m0 k2)),
             .imp (.eq k1 k2) (.eq (.select (.store m0 k1 v) k2) v)]
          else []
        | none => []
      | _ => []) ++
    eqs.flatMap fun (u, v) =>
      (if u == k2 && decide (__smtx_typeof v = A) then
        [.imp (.eq u v) (.eq (.select m u) (.select m v))] else []) ++
      (if v == k2 && decide (__smtx_typeof u = A) then
        [.imp (.eq u v) (.eq (.select m u) (.select m v))] else [])) ++
  ps.flatMap fun (a, b, A, _) =>
    let d := SmtTerm.map_diff a b
    (if decide (__smtx_typeof d = A) && (mapBase a == mapBase b || keyExtOk A) then
      [.imp (.eq (.select a d) (.select b d)) (.eq a b)]
     else []) ++
    (ks.filter fun k => decide (__smtx_typeof k = A)).map fun k =>
      .imp (.eq a b) (.eq (.select a k) (.select b k))

/-- Every law of the maps of `ts` holds in every model. -/
theorem mapLawsAt_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (ts : List SmtTerm) :
    ∀ c ∈ mapLawsAt ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨⟨m, k1, v, A, B⟩, hst, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨hm, hk1, hv, hAN, hAR, hBN, hBR⟩ := mapStores_spec hst
      rcases List.mem_cons.mp hc with rfl | hc
      · exact row_same_law hty hw hm hBN hBR hv
      · obtain ⟨⟨a, b, d, A'⟩, hd, hc⟩ := List.mem_flatMap.mp hc
        have hdTy : __smtx_typeof d = A' := by
          obtain ⟨⟨pa, pb, pA, _⟩, -, hd'⟩ := List.mem_filterMap.mp hd
          by_cases hdt : __smtx_typeof (SmtTerm.map_diff pa pb) = pA
          · simp only [ite_eq_left hdt, Option.some.injEq, Prod.mk.injEq] at hd'
            obtain ⟨-, -, rfl, rfl⟩ := hd'
            exact hdt
          · simp only [ite_eq_right hdt, reduceCtorEq] at hd'
        by_cases hcond :
            ((mapBase a == mapBase m || mapBase b == mapBase m) && native_Teq A A') = true
        · simp only [ite_eq_left hcond] at hc
          have hAA' : A = A' := by
            have := (Bool.and_eq_true _ _).mp hcond
            simpa [native_Teq] using this.2
          subst hAA'
          rcases List.mem_cons.mp hc with rfl | hc
          · exact row_diff_law hty hw hm hAN hAR hBN hBR hk1 hdTy
          · rw [List.mem_singleton.mp hc]
            exact row_eq_law hty hw hm hAN hAR hBN hBR hk1 hv
        · simp only [ite_eq_right hcond, List.not_mem_nil] at hc
    · obtain ⟨⟨m, k2, A, B⟩, hs, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨hm, hk2, hAN, hAR, hBN, hBR⟩ := mapSelects_spec hs
      rcases List.mem_append.mp hc with hc | hc
      · split at hc
        · next m0 k1 v =>
          split at hc
          · next A0 B0 hm0 =>
            obtain ⟨hm0Ty, hA0N, hA0R, hB0N, hB0R⟩ := mapSort1_spec hm0
            split at hc
            · next hcond =>
              simp only [Bool.and_eq_true, native_Teq, decide_eq_true_eq] at hcond
              have hAeq : A0 = A := hcond.1.1
              subst hAeq
              rcases List.mem_cons.mp hc with rfl | hc
              · exact row_diff_law hty hw hm0Ty hA0N hA0R hB0N hB0R hcond.1.2 hk2
              · rw [List.mem_singleton.mp hc]
                exact row_eq_law hty hw hm0Ty hA0N hA0R hB0N hB0R hcond.1.2 hcond.2
            · cases hc
          · cases hc
        · cases hc
      · obtain ⟨⟨u, v⟩, -, hc⟩ := List.mem_flatMap.mp hc
        rcases List.mem_append.mp hc with hc | hc
        · split at hc
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rw [List.mem_singleton.mp hc]
            exact map_select_key_cong_law hty hw hm hAN hAR hBN hBR (hcond.1 ▸ hk2)
          · cases hc
        · split at hc
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            rw [List.mem_singleton.mp hc]
            exact map_select_key_cong_law hty hw hm hAN hAR hBN hBR hcond.2
          · cases hc
  · obtain ⟨⟨a, b, A, B⟩, hp, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨ha, hb, _, _, hBN, hBR⟩ := mapPairs_spec hp
    rcases List.mem_append.mp hc with hc | hc
    · split at hc
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rw [List.mem_singleton.mp hc]
        have hExt : mapBase a = mapBase b ∨ KeyExt M.usortDom A :=
          hcond.2.imp id (keyExtOk_sound hw.2.2.2)
        exact map_diff_law hty hw ha hb hBN hBR hcond.1 hExt
      · cases hc
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      exact map_cong_law hty hw ha hb hBN hBR (of_decide_eq_true (List.mem_filter.mp hk).2)

/-! ## Combining set and map laws -/

/-- Both set and map laws for the terms `ts`. -/
def allLawsAt (ts : List SmtTerm) : List SmtTerm := setLawsAt ts ++ mapLawsAt ts

/-- The terms `ts` with those of their set and map laws, `n` times. -/
def withAllLaws : Nat → List SmtTerm → List SmtTerm
  | 0, ts => ts
  | n + 1, ts => withAllLaws n (ts ++ (allLawsAt ts).flatMap subterms).eraseDups

/-- The laws of sets and maps of the terms `ts`, and of those that these laws compare. -/
def allLaws (ts : List SmtTerm) : List SmtTerm := allLawsAt (withAllLaws 2 ts)

/-- Every law of sets and maps of `ts` holds in every model. -/
theorem allLawsAt_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (ts : List SmtTerm) :
    ∀ c ∈ allLawsAt ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact setLawsAt_hold hty hw ts c hc
  · exact mapLawsAt_hold hty hw ts c hc

/-- The laws of sets and maps hold in every model. -/
theorem allLaws_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (ts : List SmtTerm) :
    ∀ c ∈ allLaws ts, __smtx_model_eval M c = .Boolean true :=
  allLawsAt_hold hty hw _

end Inox.Certify
