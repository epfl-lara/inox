/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Maps
import all Cpc.Proofs.Canonical.Maps
import all Cpc.Proofs.TypePreservation.Predicates
import all Cpc.Proofs.TypePreservation.Helpers
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder

@[expose] public section


/-!
# The maps of Logos over keys of a finite sort

A canonical map of Logos whose keys are of a finite sort has the default of the sort of its values
as its default (`__smtx_map_default_canonical`). The map of a map of the semantics over such keys
is then its table: the default of the sort of the values, with an entry for every key, of the value
that the map of the semantics gives it (`tableOf`). The keys of the Booleans and of the bit-vectors
are listed by `keysOf`, which only the proofs use: the checker never builds a table. A table gives
each key its value (`tableOf_lookup`), two tables are equal exactly when they give each key the same
value (`tableOf_ext`, `tableOf_inj`), and every canonical map over such keys is the table of its own
lookups (`map_eq_tableOf`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm

/-- The sorts of keys whose values the bridge lists: the Booleans and the bit-vectors. -/
def finKey : SmtType → Bool
  | .Bool => true
  | .BitVec _ => true
  | _ => false

/-- The values of a sort of `finKey`. -/
def keysOf : SmtType → List SmtValue
  | .Bool => [.Boolean false, .Boolean true]
  | .BitVec w => (List.range (2 ^ w)).map fun i : Nat => .Binary (native_nat_to_int w) (Int.ofNat i)
  | _ => []

theorem nat_pow2_eq (w : Nat) : native_int_pow2 (native_nat_to_int w) = 2 ^ w := by
  have h : ¬ ((w : Int) < 0) := by omega
  simp [native_int_pow2, native_zexp_total, native_nat_to_int, h]

theorem nat_pow2_eq' (w : Nat) : native_int_pow2 (w : Int) = 2 ^ w := nat_pow2_eq w

theorem binary_typeof {w : Nat} {i : Int} (h0 : 0 ≤ i) (h1 : i < 2 ^ w) :
    __smtx_typeof_value (.Binary (native_nat_to_int w) i) = .BitVec w := by
  have hm : i % 2 ^ w = i := Int.emod_eq_of_lt h0 h1
  simp [__smtx_typeof_value, native_ite, native_and, native_zleq, native_zeq, native_mod_total,
    nat_pow2_eq', hm, native_nat_to_int, native_int_to_nat]

/-- Every value of a sort of `finKey` is listed. -/
theorem mem_keysOf {T : SmtType} (hT : finKey T = true) {x : SmtValue}
    (hx : __smtx_typeof_value x = T) : x ∈ keysOf T := by
  cases T with
  | Bool =>
    obtain ⟨b, rfl⟩ := bool_value_canonical hx
    cases b <;> simp [keysOf]
  | BitVec w =>
    obtain ⟨n, rfl⟩ := bitvec_value_canonical hx
    have hr := bitvec_payload_range_of_canonical (w := native_nat_to_int w) (n := n)
      (by simp [native_zleq, native_nat_to_int]) (bitvec_payload_canonical hx)
    rw [nat_pow2_eq] at hr
    simp only [keysOf, List.mem_map, List.mem_range, SmtValue.Binary.injEq, true_and]
    obtain ⟨h1, h2⟩ := hr
    have h3 : n.toNat < 2 ^ w := by
      have : (n.toNat : Int) < ((2 ^ w : Nat) : Int) := by
        rw [Int.toNat_of_nonneg h1]; push_cast; exact h2
      exact_mod_cast this
    exact ⟨n.toNat, h3, by simp [Int.toNat_of_nonneg h1]⟩
  | _ => simp [finKey] at hT

/-- The listed values are of their sort, and canonical. -/
theorem keysOf_typed {T : SmtType} {x : SmtValue} (hx : x ∈ keysOf T) :
    __smtx_typeof_value x = T ∧ ∀ uc, __smtx_value_canonical uc x = true := by
  cases T with
  | Bool =>
    simp only [keysOf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [__smtx_typeof_value, __smtx_value_canonical]
  | BitVec w =>
    simp only [keysOf, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have h1 : (Int.ofNat i : Int) < 2 ^ w := by
      have : ((i : Nat) : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast hi
      simpa using this
    have h0 : (0 : Int) ≤ Int.ofNat i := Int.natCast_nonneg i
    refine ⟨binary_typeof h0 h1, fun uc => ?_⟩
    have hm : ((i : Nat) : Int) % 2 ^ w = i := Int.emod_eq_of_lt h0 h1
    simp [__smtx_value_canonical, native_ite, native_zleq, native_zeq, native_mod_total, nat_pow2_eq',
      native_nat_to_int]
    exact hm.symm
  | _ => simp [keysOf] at hx

theorem lookupE_of_not_mem' {d x : SmtValue} : ∀ {ps : List (SmtValue × SmtValue)},
    (∀ p ∈ ps, p.1 ≠ x) → lookupE d x ps = d
  | [], _ => rfl
  | p :: ps, h => by
    simp only [lookupE, h p (.head _), ↓reduceIte]
    exact lookupE_of_not_mem' fun q hq => h q (.tail _ hq)

theorem lookupE_mem (d x : SmtValue) : ∀ ps : List (SmtValue × SmtValue),
    lookupE d x ps = d ∨ ∃ p ∈ ps, lookupE d x ps = p.2
  | [] => .inl rfl
  | p :: ps => by
    simp only [lookupE]
    split
    · exact .inr ⟨p, .head _, rfl⟩
    · rcases lookupE_mem d x ps with h | ⟨q, hq, h⟩
      · exact .inl h
      · exact .inr ⟨q, .tail _ hq, h⟩

/-- The map of the entries of the keys `ks`, each with its value under `f`. -/
def tableEs (ks : List SmtValue) (f : SmtValue → SmtValue) : List (SmtValue × SmtValue) :=
  ks.map fun k => (k, f k)

theorem lookupE_tableEs (z x : SmtValue) (f : SmtValue → SmtValue) : ∀ ks : List SmtValue,
    lookupE z x (tableEs ks f) = if x ∈ ks then f x else z
  | [] => by simp [tableEs, lookupE]
  | k :: ks => by
    simp only [tableEs, List.map_cons, lookupE] at *
    have ih := lookupE_tableEs z x f ks
    simp only [tableEs] at ih
    by_cases hk : k = x
    · subst hk; simp
    · simp only [hk, ↓reduceIte, ih, List.mem_cons]
      by_cases hx : x ∈ ks
      · simp [hx]
      · simp [hx, Ne.symm hk]

/-- The table of the values `f` at the keys of the sort `T`, with the default `z`. -/
noncomputable def tableOf (T : SmtType) (z : SmtValue) (f : SmtValue → SmtValue) : SmtMap :=
  mapOf T z (tableEs (keysOf T) f)

/-- The default of a map over keys of a sort of `finKey` is canonical where it is the default of
its sort. -/
theorem default_fin_canonical (uc : SmtUSortDom) {T : SmtType} (hT : finKey T = true) {z : SmtValue}
    (hz : z = __smtx_type_default (__smtx_typeof_value z)) (hzc : __smtx_value_canonical uc z = true) :
    __smtx_map_canonical uc (.default T z) = true := by
  have hfin : __smtx_is_finite_type uc T = true := by
    cases T with
    | Bool => simp [__smtx_is_finite_type, __smtx_type_bounded, native_not]
    | BitVec w => simp [__smtx_is_finite_type, __smtx_type_bounded, native_not, native_or]
    | _ => simp [finKey] at hT
  simp only [__smtx_map_canonical, __smtx_map_default_canonical, native_and, native_ite, hfin,
    ↓reduceIte, hzc, Bool.and_true]
  simp [native_veq, ← hz]

theorem tableEs_canonical (uc : SmtUSortDom) {T : SmtType} {f : SmtValue → SmtValue}
    (hf : ∀ k ∈ keysOf T, __smtx_value_canonical uc (f k) = true) :
    EntriesCanonical uc (tableEs (keysOf T) f) := by
  intro e he
  simp only [tableEs, List.mem_map] at he
  obtain ⟨k, hk, rfl⟩ := he
  exact ⟨(keysOf_typed hk).2 uc, hf k hk⟩

/-- A table gives each key of its sort its value, and every other value the default. -/
theorem tableOf_lookup (uc : SmtUSortDom) {T : SmtType} {z : SmtValue} {f : SmtValue → SmtValue}
    (hz : __smtx_map_canonical uc (.default T z) = true)
    (hf : ∀ k ∈ keysOf T, __smtx_value_canonical uc (f k) = true) (x : SmtValue) :
    __smtx_map_lookup (tableOf T z f) x = if x ∈ keysOf T then f x else z := by
  rw [tableOf, mapOf_lookup uc T z hz _ x (tableEs_canonical uc hf), lookupE_tableEs]

theorem tableOf_canonical (uc : SmtUSortDom) {T : SmtType} {z : SmtValue} {f : SmtValue → SmtValue}
    (hz : __smtx_map_canonical uc (.default T z) = true)
    (hf : ∀ k ∈ keysOf T, __smtx_value_canonical uc (f k) = true) :
    __smtx_value_canonical uc (.Map (tableOf T z f)) = true :=
  mapOf_value_canonical uc T z hz _ (tableEs_canonical uc hf)

theorem tableOf_typeof {T B : SmtType} {z : SmtValue} {f : SmtValue → SmtValue}
    (hz : __smtx_typeof_value z = B) (hf : ∀ k ∈ keysOf T, __smtx_typeof_value (f k) = B) :
    __smtx_typeof_value (.Map (tableOf T z f)) = .Map T B := by
  simp only [__smtx_typeof_value, tableOf]
  refine mapOf_typeof T B z hz _ fun e he => ?_
  simp only [tableEs, List.mem_map] at he
  obtain ⟨k, hk, rfl⟩ := he
  exact ⟨(keysOf_typed hk).1, hf k hk⟩

/-- Tables are equal where they give each key the same value. -/
theorem tableOf_ext {T : SmtType} {z : SmtValue} {f g : SmtValue → SmtValue}
    (h : ∀ k ∈ keysOf T, f k = g k) : tableOf T z f = tableOf T z g := by
  simp only [tableOf, tableEs]
  congr 1
  exact List.map_congr_left fun k hk => by rw [h k hk]

/-- Tables are equal only where they give each key the same value. -/
theorem tableOf_inj (uc : SmtUSortDom) {T : SmtType} {z : SmtValue} {f g : SmtValue → SmtValue}
    (hz : __smtx_map_canonical uc (.default T z) = true)
    (hf : ∀ k ∈ keysOf T, __smtx_value_canonical uc (f k) = true)
    (hg : ∀ k ∈ keysOf T, __smtx_value_canonical uc (g k) = true)
    (h : tableOf T z f = tableOf T z g) : ∀ k ∈ keysOf T, f k = g k := by
  intro k hk
  have := congrArg (fun m => __smtx_map_lookup m k) h
  simp only [tableOf_lookup uc hz hf, tableOf_lookup uc hz hg, hk, ↓reduceIte] at this
  exact this

/-- Selecting a key of a table. -/
theorem select_tableOf (uc : SmtUSortDom) {T : SmtType} {z : SmtValue} {f : SmtValue → SmtValue}
    (hz : __smtx_map_canonical uc (.default T z) = true)
    (hf : ∀ k ∈ keysOf T, __smtx_value_canonical uc (f k) = true) {x : SmtValue}
    (hx : x ∈ keysOf T) : __smtx_model_eval_select (.Map (tableOf T z f)) x = f x := by
  simp only [__smtx_model_eval_select, __smtx_map_select]
  rw [tableOf_lookup uc hz hf]; simp [hx]

/-- Storing a value at a key of a table gives the table of the updated values. -/
theorem store_tableOf (uc : SmtUSortDom) {T : SmtType} {z : SmtValue} {f : SmtValue → SmtValue}
    (hz : __smtx_map_canonical uc (.default T z) = true)
    (hf : ∀ k ∈ keysOf T, __smtx_value_canonical uc (f k) = true) {x v : SmtValue}
    (hx : x ∈ keysOf T) (hv : __smtx_value_canonical uc v = true) :
    __smtx_model_eval_store (.Map (tableOf T z f)) x v =
      .Map (tableOf T z fun k => if k = x then v else f k) := by
  rw [tableOf, store_eq, SmtValue.Map.injEq]
  have hf' : ∀ k ∈ keysOf T, __smtx_value_canonical uc (if k = x then v else f k) = true := by
    intro k hk; split <;> simp_all
  have hc : EntriesCanonical uc ((x, v) :: tableEs (keysOf T) f) := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨(keysOf_typed hx).2 uc, hv⟩
    · exact tableEs_canonical uc hf e he
  apply mapOf_ext uc T z hz hc (tableEs_canonical uc hf')
  intro y
  simp only [lookupE, lookupE_tableEs]
  by_cases hy : x = y
  · subst hy; simp [hx]
  · simp only [hy, ↓reduceIte, Ne.symm hy]

/-- A canonical map whose keys are of a sort of `finKey` is the table of its own lookups. -/
theorem map_eq_tableOf (uc : SmtUSortDom) {A B : SmtType} (hA : finKey A = true) {m : SmtMap}
    (ht : __smtx_typeof_value (.Map m) = .Map A B)
    (hc : __smtx_value_canonical uc (.Map m) = true) :
    m = tableOf A (__smtx_map_get_default m) (fun k => __smtx_map_lookup m k) := by
  obtain ⟨hm, hdc, _, hks⟩ := map_inv uc ht hc
  have hkc : EntriesCanonical uc (entries m) := fun e he => ⟨(hks e he).2.2.1, (hks e he).2.2.2.1⟩
  simp only [__smtx_typeof_value] at ht
  simp only [__smtx_value_canonical] at hc
  obtain ⟨_, _, hlook, _⟩ := map_entries_inv uc A B m ht hc
  have hf : ∀ k ∈ keysOf A, __smtx_value_canonical uc (__smtx_map_lookup m k) = true := by
    intro k _
    rw [hlook k]
    rcases lookupE_mem (__smtx_map_get_default m) k (entries m) with h | ⟨e, he, h⟩
    · rw [h]; simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at hdc; exact hdc.2
    · rw [h]; exact (hks e he).2.2.2.1
  conv => lhs; rw [hm]
  apply mapOf_ext uc A _ hdc hkc (tableEs_canonical uc hf)
  intro x
  rw [lookupE_tableEs]
  split
  · exact (hlook x).symm
  · rename_i hx
    apply lookupE_of_not_mem'
    intro e he hex
    exact hx (hex ▸ mem_keysOf hA (hks e he).1)

end Inox.Bridge

namespace Inox.Bridge
open Eo SmtEval Smtm

/-- Sorts without datatypes, whose default is typed and canonical in every model
(`simpleSort_default`): the values of the maps over keys of a sort of `finKey` are of these. -/
def simpleSort : SmtType → Bool
  | .Int | .Bool | .Real | .BitVec _ => true
  | .Seq T => simpleSort T
  | .Set T => simpleSort T
  | .Map A B => simpleSort A && simpleSort B
  | _ => false

theorem simpleSort_default : ∀ {T : SmtType}, simpleSort T = true →
    __smtx_typeof_value (__smtx_type_default T) = T ∧
      ∀ uc, __smtx_value_canonical uc (__smtx_type_default T) = true
  | .Int, _ => by simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  | .Bool, _ => by simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  | .Real, _ => by simp [__smtx_type_default, __smtx_typeof_value, __smtx_value_canonical]
  | .BitVec w, _ => by
    refine ⟨?_, fun uc => ?_⟩
    · simp [__smtx_type_default, __smtx_typeof_value, native_ite, native_and, native_zleq,
        native_zeq, native_mod_total, native_nat_to_int, native_int_to_nat]
    · simp [__smtx_type_default, __smtx_value_canonical, native_ite, native_zleq, native_zeq,
        native_mod_total, native_nat_to_int]
  | .Seq T, _ => by
    simp [__smtx_type_default, __smtx_typeof_value, __smtx_typeof_seq_value, __smtx_value_canonical,
      __smtx_seq_canonical]
  | .Set T, _ => by
    refine ⟨by simp [__smtx_type_default, __smtx_typeof_value, __smtx_typeof_map_value,
      __smtx_map_to_set_type], fun uc => ?_⟩
    simp [__smtx_type_default, __smtx_value_canonical, __smtx_map_canonical,
      __smtx_map_default_canonical, __smtx_map_get_default, native_and, native_veq, native_ite,
      __smtx_typeof_value]
  | .Map A B, h => by
    simp only [simpleSort, Bool.and_eq_true] at h
    obtain ⟨hB1, hB2⟩ := simpleSort_default h.2
    have hne : __smtx_type_default B ≠ .NotValue := fun e => by
      rw [e] at hB1; simp [__smtx_typeof_value] at hB1; cases B <;> simp_all [simpleSort]
    have hv : native_veq (__smtx_type_default B) SmtValue.NotValue = false := by
      simp [native_veq, hne]
    refine ⟨?_, fun uc => ?_⟩
    · rw [__smtx_type_default]
      simp only [native_ite, hv, Bool.false_eq_true, ↓reduceIte]
      simp [__smtx_typeof_value, __smtx_typeof_map_value, hB1]
    · rw [__smtx_type_default]
      simp only [native_ite, hv, Bool.false_eq_true, ↓reduceIte]
      simp [__smtx_value_canonical, __smtx_map_canonical, __smtx_map_default_canonical, native_and,
        native_ite, native_veq, hB1, hB2 uc]

end Inox.Bridge
