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
theorem finKey_finite (uc : SmtUSortDom) {T : SmtType} (hT : finKey T = true) :
    __smtx_is_finite_type uc T = true := by
  cases T with
  | Bool => simp [__smtx_is_finite_type, __smtx_type_bounded, native_not]
  | BitVec w => simp [__smtx_is_finite_type, __smtx_type_bounded, native_not, native_or]
  | _ => simp [finKey] at hT

theorem default_fin_canonical (uc : SmtUSortDom) {T : SmtType} (hT : finKey T = true) {z : SmtValue}
    (hz : z = __smtx_type_default (__smtx_typeof_value z)) (hzc : __smtx_value_canonical uc z = true) :
    __smtx_map_canonical uc (.default T z) = true := by
  have hfin := finKey_finite uc hT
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

/-- The map of a map of the semantics of keys of the sort `T`, with the default `d` and the entries
`es`: its table where the sort is of `finKey`, else the map of its entries. -/
noncomputable def mapV (T : SmtType) (d : SmtValue) (es : List (SmtValue × SmtValue)) : SmtMap :=
  if finKey T then tableOf T (__smtx_type_default (__smtx_typeof_value d)) (fun k => lookupE d k es)
  else mapOf T d es

theorem mapV_inf {T : SmtType} (h : finKey T = false) (d : SmtValue)
    (es : List (SmtValue × SmtValue)) : mapV T d es = mapOf T d es := by
  simp [mapV, h]

theorem mapV_fin {T : SmtType} (h : finKey T = true) (d : SmtValue)
    (es : List (SmtValue × SmtValue)) :
    mapV T d es = tableOf T (__smtx_type_default (__smtx_typeof_value d)) (fun k => lookupE d k es) := by
  simp [mapV, h]

theorem finKey_of_infSort {T : SmtType} (h : infSort T = true) : finKey T = false := by
  cases T <;> simp_all [infSort, finKey]


/-- A canonical map over keys of a sort of `finKey` is the map `mapV` of its default and entries. -/
theorem mapV_of_canonical (uc : SmtUSortDom) {A B : SmtType} (hA : finKey A = true) {m : SmtMap}
    (ht : __smtx_typeof_value (.Map m) = .Map A B)
    (hc : __smtx_value_canonical uc (.Map m) = true) :
    mapV A (__smtx_map_get_default m) (entries m) = m := by
  obtain ⟨_, hdc, _, _⟩ := map_inv uc ht hc
  have hz : __smtx_type_default (__smtx_typeof_value (__smtx_map_get_default m)) =
      __smtx_map_get_default m := by
    simp only [__smtx_map_canonical, __smtx_map_default_canonical, native_and, native_ite,
      finKey_finite uc hA, ↓reduceIte, Bool.and_eq_true, native_veq, decide_eq_true_eq] at hdc
    exact hdc.1.symm
  have ht' := ht
  have hc' := hc
  simp only [__smtx_typeof_value] at ht'
  simp only [__smtx_value_canonical] at hc'
  obtain ⟨_, _, hlook, _⟩ := map_entries_inv uc A B m ht' hc'
  rw [mapV_fin hA, hz]
  conv => rhs; rw [map_eq_tableOf uc hA ht hc]
  exact tableOf_ext fun k _ => (hlook k).symm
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

/-- The default of the sort of a value of a `simpleSort` is a canonical default of the maps over
keys of a sort of `finKey`. -/
theorem default_table_canonical (uc : SmtUSortDom) {T B : SmtType} (hT : finKey T = true)
    (hB : simpleSort B = true) :
    __smtx_map_canonical uc (.default T (__smtx_type_default B)) = true := by
  obtain ⟨h1, h2⟩ := simpleSort_default hB
  exact default_fin_canonical uc hT (by rw [h1]) (h2 uc)

theorem lookupE_ok {P : SmtValue → Prop} {d x : SmtValue} {es : List (SmtValue × SmtValue)}
    (hd : P d) (hes : ∀ e ∈ es, P e.2) : P (lookupE d x es) := by
  rcases lookupE_mem d x es with h | ⟨e, he, h⟩
  · rw [h]; exact hd
  · rw [h]; exact hes e he

/-- The table of a map over keys of a sort of `finKey`, whose values are of a `simpleSort`, is of
its sort, and canonical. -/
theorem mapV_fin_ok (uc : SmtUSortDom) {T B : SmtType} (hT : finKey T = true) (hB : simpleSort B = true)
    {d : SmtValue} {es : List (SmtValue × SmtValue)} (hd : __smtx_typeof_value d = B)
    (hdc : __smtx_value_canonical uc d = true)
    (hes : ∀ e ∈ es, __smtx_typeof_value e.2 = B ∧ __smtx_value_canonical uc e.2 = true) :
    __smtx_typeof_value (.Map (mapV T d es)) = .Map T B ∧
      __smtx_value_canonical uc (.Map (mapV T d es)) = true := by
  rw [mapV_fin hT, hd]
  obtain ⟨h1, _⟩ := simpleSort_default hB
  exact ⟨tableOf_typeof h1 fun k _ => lookupE_ok (P := fun v => __smtx_typeof_value v = B) hd
      fun e he => (hes e he).1,
    tableOf_canonical uc (default_table_canonical uc hT hB) fun k _ =>
      lookupE_ok (P := fun v => __smtx_value_canonical uc v = true) hdc fun e he => (hes e he).2⟩

/-! ## The values of a canonical table -/

/-- The map `m` has an entry of the key `i` with the value `e`. -/
def MEnt : SmtMap → SmtValue → SmtValue → Prop
  | .cons j e1 m, i, e => (j = i ∧ e1 = e) ∨ MEnt m i e
  | .default _ _, _, _ => False

/-- The values of the entries of a canonical map are canonical. -/
theorem ment_canonical (uc : SmtUSortDom) : ∀ {m : SmtMap} {i e : SmtValue},
    __smtx_map_canonical uc m = true → MEnt m i e → __smtx_value_canonical uc e = true
  | .cons j e1 m, i, e, hc, h => by
    simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at hc
    simp only [MEnt] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact hc.1.1.1.2
    · exact ment_canonical uc hc.1.1.2 h
  | .default _ _, _, _, _, h => by simp only [MEnt] at h

/-- The leaf of the default of a canonical map is canonical. -/
theorem leaf_canonical (uc : SmtUSortDom) : ∀ {m : SmtMap},
    __smtx_map_canonical uc m = true → __smtx_map_canonical uc (smt_map_default_leaf m) = true
  | .cons _ _ m, hc => by
    simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at hc
    simpa only [smt_map_default_leaf] using leaf_canonical uc (m := m) hc.1.1.2
  | .default _ _, hc => hc

/-- An update gives its key its value, unless it is the default. -/
theorem ment_update_new (ed : SmtValue) : ∀ (m : SmtMap) (i e : SmtValue), e ≠ ed →
    MEnt (__smtx_map_update_aux ed m i e) i e
  | .cons j e1 m, i, e, h => by
    have ih := ment_update_new ed m i e h
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, native_ite, native_veq,
      decide_eq_true_eq, Ne.symm h, ↓reduceIte]
    split
    · simp [MEnt]
    · split
      · simp [MEnt]
      · exact .inr ih
  | .default _ _, i, e, h => by
    simp [__smtx_map_update_aux, __smtx_map_update_aux_no_default, native_ite, native_veq,
      Ne.symm h, MEnt]

/-- An update keeps the entries of the other keys. -/
theorem ment_update_old (ed : SmtValue) : ∀ (m : SmtMap) (i e2 j e1 : SmtValue), j ≠ i →
    MEnt m j e1 → MEnt (__smtx_map_update_aux ed m i e2) j e1
  | .cons k e3 m, i, e2, j, e1, hji, h => by
    have ih := ment_update_old ed m i e2 j e1 hji
    simp only [MEnt] at h
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, native_ite, native_veq,
      decide_eq_true_eq]
    split
    · rename_i hk
      subst hk
      rcases h with ⟨rfl, -⟩ | h
      · exact absurd rfl hji
      · split
        · exact h
        · exact .inr h
    · split
      · split
        · exact h
        · exact .inr h
      · rcases h with h | h
        · exact .inl h
        · exact .inr (ih h)
  | .default _ _, _, _, _, _, _, h => by simp only [MEnt] at h

/-- The map of entries of distinct keys has an entry of each of them whose value is not the
default. -/
theorem ment_mapOf (A : SmtType) (d : SmtValue) : ∀ (es : List (SmtValue × SmtValue)),
    (es.map Prod.fst).Nodup → ∀ p ∈ es, p.2 ≠ d → MEnt (mapOf A d es) p.1 p.2
  | [], _, _, hp, _ => absurd hp List.not_mem_nil
  | q :: es, hn, p, hp, hd => by
    rw [mapOf]
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ment_update_new d _ _ _ hd
    · exact ment_update_old d _ _ _ _ _ (fun h => hn.1 (h ▸ List.mem_map_of_mem hp))
        (ment_mapOf A d es hn.2 p hp hd)

theorem keysOf_nodup (T : SmtType) : (keysOf T).Nodup := by
  cases T with
  | Bool => simp [keysOf]
  | BitVec w =>
    simp only [keysOf]
    refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    simp only [SmtValue.Binary.injEq, true_and] at h
    exact Int.ofNat.inj h
  | _ => simp [keysOf]

/-- A canonical table has a canonical default and canonical values at every key. -/
theorem tableOf_values_canonical (uc : SmtUSortDom) {T : SmtType} {z : SmtValue}
    {f : SmtValue → SmtValue} (hc : __smtx_map_canonical uc (tableOf T z f) = true) :
    __smtx_map_canonical uc (.default T z) = true ∧
      ∀ k ∈ keysOf T, __smtx_value_canonical uc (f k) = true := by
  have hl : __smtx_map_canonical uc (.default T z) = true := by
    have := leaf_canonical uc hc
    rwa [tableOf, mapOf_leaf] at this
  refine ⟨hl, fun k hk => ?_⟩
  by_cases hz : f k = z
  · rw [hz]
    simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at hl
    exact hl.2
  · refine ment_canonical uc hc (ment_mapOf T z _ ?_ (k, f k) ?_ hz)
    · simpa [tableEs, List.map_map, Function.comp_def] using keysOf_nodup T
    · simpa [tableEs] using hk

/-- The store of a key in the map of entries is the map of the entries with that of the key first,
where the map is canonical if its keys are of a finite sort. -/
theorem store_mapV (uc : SmtUSortDom) {T : SmtType} {d x v : SmtValue}
    {es : List (SmtValue × SmtValue)}
    (hc : finKey T = true → __smtx_value_canonical uc (.Map (mapV T d es)) = true)
    (hx : finKey T = true → x ∈ keysOf T) (hv : finKey T = true → __smtx_value_canonical uc v = true) :
    __smtx_model_eval_store (.Map (mapV T d es)) x v = .Map (mapV T d ((x, v) :: es)) := by
  cases hT : finKey T
  · rw [mapV_inf hT, mapV_inf hT, store_eq]
  have hc := hc hT
  rw [mapV_fin hT] at hc ⊢
  simp only [__smtx_value_canonical] at hc
  obtain ⟨hz, hf⟩ := tableOf_values_canonical uc hc
  rw [store_tableOf uc hz hf (hx hT) (hv hT), mapV_fin hT]
  congr 1
  apply tableOf_ext
  intro k _
  simp only [lookupE]
  by_cases hk : k = x
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-- A store keeps the map of entries canonical if its keys are of a finite sort. -/
theorem mapV_cons_canonical (uc : SmtUSortDom) {T : SmtType} {d x v : SmtValue}
    {es : List (SmtValue × SmtValue)}
    (hc : finKey T = true → __smtx_value_canonical uc (.Map (mapV T d es)) = true)
    (hv : finKey T = true → __smtx_value_canonical uc v = true) :
    finKey T = true → __smtx_value_canonical uc (.Map (mapV T d ((x, v) :: es))) = true := by
  intro hT
  have hc := hc hT
  rw [mapV_fin hT] at hc ⊢
  simp only [__smtx_value_canonical] at hc ⊢
  obtain ⟨hz, hf⟩ := tableOf_values_canonical uc hc
  refine tableOf_canonical uc hz fun k hk => ?_
  simp only [lookupE]
  split
  · exact hv hT
  · exact hf k hk

/-- The leaf of the map of entries is of the sort of its keys. -/
theorem mapV_leaf (T : SmtType) (d : SmtValue) (es : List (SmtValue × SmtValue)) :
    ∃ z, smt_map_default_leaf (mapV T d es) = .default T z := by
  cases hT : finKey T
  · exact ⟨d, by rw [mapV_inf hT, mapOf_leaf]⟩
  · exact ⟨_, by rw [mapV_fin hT, tableOf, mapOf_leaf]⟩

end Inox.Bridge
