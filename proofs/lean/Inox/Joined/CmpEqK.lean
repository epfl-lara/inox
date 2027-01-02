/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CmpEq
public import Inox.NormalFormK
public import Inox.ValueCount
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
# The equality compares values by their key-aware normal forms

The semantics compares two maps whose keys are Booleans or bit-vectors key by key once their keys
cover the type, whatever their defaults. The normal form `canonK` keeps of such a map only the value
that it gives each key of the type (`NormalFormK`). At the types of `CmpTyK`, which are those of
`CmpTy` whose maps may also have such keys, the equality of the semantics compares two values
without closures by `canonK` (`value_eq_cmpK`): no comparison sees the default of a map whose keys
cover their type, and so, as the operations on maps only look up keys, no evaluation does.

The values must hold no closures: a closure in the default of a map is seen by `contains_function`,
and so by the operations on sets, even where the default is never looked up.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.KeyCount (keyCard finKey)
open Classical

/-! ## Counting the classes of keys -/

section Keys
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- The classes of the keys of entries. -/
noncomputable def keySet (es : List MapEntry) : Finset Int := (es.map fun e => eqKey (entryKey e)).toFinset

omit hO in
theorem mem_keySet {κ : Int} {es : List MapEntry} : κ ∈ keySet es ↔ clsE κ es ≠ [] := by
  simp [keySet, clsE, List.filter_eq_nil_iff]

omit hO in
/-- Entries with the same classes of keys have the same classes of keys. -/
theorem keySet_eq {xs xs' : List MapEntry} (h : ∀ κ, clsE κ xs = [] ↔ clsE κ xs' = []) :
    keySet xs = keySet xs' := by
  ext κ; rw [mem_keySet, mem_keySet]; exact not_congr (h κ)

omit hO in
theorem append_entries_eq : ∀ {xs ys : List MapEntry}, append_entries xs ys = xs ++ ys
  | [], _ => by simp [append_entries]
  | _ :: xs, _ => by simp [append_entries, append_entries_eq (xs := xs)]

/-- At keys that the equality compares by their normal forms, the count of the distinct keys of
entries is that of their classes of keys, outside of those of the values seen. -/
theorem distinct_keys_cls {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKc : FoKeys P K) : ∀ {es : List MapEntry} {acc : List Value},
    (∀ e ∈ es, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    (∀ x ∈ acc, valTy (pCs P) (pSs P) K x = true) →
    distinct_keys O P n acc es = .Ok ((keySet es \ (acc.map eqKey).toFinset).card : Int)
  | [], _, _, _ => by rw [distinct_keys]; simp [keySet]
  | .MapEntry k v :: es, acc, he, ha => by
    have hk : valTy (pCs P) (pSs P) K k = true := he _ List.mem_cons_self
    have he' : ∀ e ∈ es, valTy (pCs P) (pSs P) K (entryKey e) = true :=
      fun e h => he e (List.mem_cons_of_mem _ h)
    have hcls : keySet (.MapEntry k v :: es) = insert (eqKey k) (keySet es) := by
      simp [keySet, entryKey]
    rw [distinct_keys, set_contains_fo hO hK hKc ha hk]
    dsimp only
    by_cases hin : ∃ x ∈ acc, canonD x = canonD k
    · simp only [hin, decide_true, dite_true]
      rw [distinct_keys_cls hK hKc he' ha, hcls,
        Finset.insert_sdiff_of_mem]
      obtain ⟨x, hx, hxk⟩ := hin
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨x, hx, eqKey_eq_iff.mpr hxk⟩
    · simp only [hin, decide_false, Bool.false_eq_true, dite_false]
      rw [distinct_keys_cls hK hKc he' (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hk) (ha x))]
      dsimp only
      have hnot : eqKey k ∉ (acc.map eqKey).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        exact fun x hx hxk => hin ⟨x, hx, eqKey_eq_iff.mp hxk⟩
      rw [hcls, List.map_cons, List.toFinset_cons, Finset.insert_sdiff_of_notMem _ hnot, Finset.sdiff_insert]
      have hc : ∀ (a : Int) (X : Finset Int), (insert a X).card = (X.erase a).card + 1 := fun a X => by
        rw [← Finset.card_insert_of_notMem (Finset.notMem_erase a X)]; simp
      rw [hc]; push_cast; rfl

end Keys

/-- Booleans, bit-vectors and characters, which hold no maps, are of `KeyTy`. -/
theorem keyTy_of_finTag {cs : List Constructor} {ss : List ADTSort} : ∀ {K : Ty},
    finTag (erase K) = true → KeyTy cs ss K
  | .BooleanType, _ | .BVType _ _, _ | .CharType, _ | .FPType _ _, _ | .RoundingModeType, _ =>
    .of_step trivial
  | .RefinementType _ T _, h => KeyTy.refine_iff.mpr (keyTy_of_finTag (K := T) (by simpa only [erase] using h))
  | .IntegerType, h | .UnitType, h | .RealType, h | .StringType, h
  | .TypeParameter _, h | .FunctionType _ _, h
  | .TupleType _, h | .SetType _, h | .MapType _ _, h | .ADTType _ _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erase, finTag] at h

/-! ## Types of values compared by their key-aware normal forms -/

/-- `CmpStep`, where the keys of maps may also be Booleans or bit-vectors (`finTag`). -/
def CmpStepK (cs : List Constructor) (ss : List ADTSort) (S : Ty → Prop) : Ty → Prop
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .FunctionType _ _ => True
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .SetType T => S T
  | .MapType K W => foTy ss (foSorts cs ss) K = true ∧ KeyTyInf cs ss K ∧
      (keyInfB cs ss K = true ∨ finTag (erase K) = true) ∧ S W
  | .ADTType s tps => sortEq ss s = false ∧
    ∀ c Fs, ctorTys cs ss s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | .RefinementType _ T _ => S T
  | _ => False

/-- Types whose values without closures the semantics compares with any value of the type by their
key-aware normal forms (`canonK`): those of `CmpTy`, whose maps may also have keys of Booleans or
bit-vectors. The greatest such set of types. -/
def CmpTyK (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Prop :=
  ∃ S : Ty → Prop, S T ∧ ∀ U, S U → CmpStepK cs ss S U

section Ty
variable {cs : List Constructor} {ss : List ADTSort}

theorem cmpStepK_mono {S S' : Ty → Prop} (h : ∀ T, S T → S' T) : ∀ {T : Ty},
    CmpStepK cs ss S T → CmpStepK cs ss S' T := by
  intro T hT
  cases T <;> simp only [CmpStepK] at hT ⊢
  case TupleType Ts => exact fun U hU => h _ (hT U hU)
  case SetType U => exact h _ hT
  case MapType K W => exact ⟨hT.1, hT.2.1, hT.2.2.1, h _ hT.2.2.2⟩
  case ADTType s tps => exact ⟨hT.1, fun c Fs hF F hm => h _ (hT.2 c Fs hF F hm)⟩
  case RefinementType x U p => exact h _ hT

theorem CmpTyK.step {T : Ty} : CmpTyK cs ss T → CmpStepK cs ss (CmpTyK cs ss) T :=
  fun ⟨S, hT, hS⟩ => cmpStepK_mono (fun _ hU => ⟨S, hU, hS⟩) (hS T hT)

theorem cmpTyK_of_step {T : Ty} (h : CmpStepK cs ss (CmpTyK cs ss) T) : CmpTyK cs ss T := by
  refine ⟨fun U => U = T ∨ CmpTyK cs ss U, .inl rfl, fun U hU => ?_⟩
  rcases hU with rfl | hU
  · exact cmpStepK_mono (fun _ => .inr) h
  · exact cmpStepK_mono (fun _ => .inr) hU.step

/-- The types of `CmpTy` are of `CmpTyK`. -/
theorem cmpTyK_of_cmpTy {T : Ty} (h : CmpTy cs ss T) : CmpTyK cs ss T := by
  refine ⟨CmpTy cs ss, h, fun U hU => ?_⟩
  have hs := hU.step
  cases U <;> simp only [CmpStep] at hs <;> simp only [CmpStepK]
  case MapType K W =>
    exact ⟨hs.1, .of_keyTy hs.2.1.mapK, .inl (keyInfB_of_countless cs ss hs.2.1.countless), hs.2.2⟩
  all_goals exact hs

/-- The types of `CmpTyInf`, whose maps may have keys of infinite datatypes, are of `CmpTyK`. -/
theorem cmpTyK_of_cmpTyInf {T : Ty} (h : CmpTyInf cs ss T) : CmpTyK cs ss T := by
  refine ⟨CmpTyInf cs ss, h, fun U hU => ?_⟩
  have hs := hU.step
  cases U <;> simp only [CmpStepInf] at hs <;> simp only [CmpStepK]
  case MapType K W => exact ⟨hs.1, hs.2.1.mapK, .inl hs.2.1.keysInf, hs.2.2⟩
  all_goals exact hs

/-- First-order types of `KeyTyK` are of `CmpTyK`. -/
theorem cmpTyK_of_fk {T : Ty} (h : foTy ss (foSorts cs ss) T = true) (hK : KeyTyK cs ss T) :
    CmpTyK cs ss T := by
  refine ⟨fun U => foTy ss (foSorts cs ss) U = true ∧ KeyTyK cs ss U, ⟨h, hK⟩,
    fun U ⟨hU, hKU⟩ => ?_⟩
  cases U <;> simp only [CmpStepK]
  case TupleType Ts =>
    exact fun T hT => ⟨mem_foTys (by simpa only [foTy] using hU) T hT, hKU.tuple T hT⟩
  case SetType U => exact ⟨by simpa only [foTy] using hU, keyTyK_of_keyTy hKU.set⟩
  case MapType K W =>
    simp only [foTy, Bool.and_eq_true] at hU
    exact ⟨hU.1, .of_keyTy hKU.mapK, hKU.keys.imp_left (keyInfB_of_countless cs ss), hU.2,
      hKU.mapV⟩
  case ADTType s tps =>
    refine ⟨?_, fun c Fs hF F hm => ⟨mem_foTys (ctorTys_foTys hF hU) F hm, hKU.ctorTys hF F hm⟩⟩
    simp only [foTy, Bool.and_eq_true, Bool.not_eq_true'] at hU; exact hU.1.1
  case RefinementType x U p => exact ⟨by simpa only [foTy] using hU, hKU.refine⟩
  all_goals simp [foTy] at hU

end Ty

/-- `CmpTyK` for the constructors and sorts of the program. -/
abbrev CmpPK (P : Program) (T : Ty) : Prop := CmpTyK (pCs P) (pSs P) T

/-! ## Keys of maps over Booleans or bit-vectors -/

/-- The typed values of a type of `finTag` are among its keys. -/
theorem mem_tagKeys_valTy {cs : List Constructor} {ss : List ADTSort} : ∀ {K : Ty} {v : Value},
    finTag (erase K) = true → valTy cs ss K v = true → v ∈ tagKeys (erase K)
  | .RefinementType _ T _, v, h, hv => by
    simp only [erase] at h ⊢; rw [valTy_refine] at hv; exact mem_tagKeys_valTy h hv
  | .BooleanType, v, _, hv => by
    cases v <;> simp [valTy, baseV] at hv
    rename_i b; cases b <;> simp [tagKeys, erase]
  | .BVType s w, v, _, hv => by
    cases v <;> simp [valTy, baseV] at hv
    rename_i s' w' x
    obtain ⟨⟨rfl, rfl⟩, hr⟩ := hv
    simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [erase, tagKeys, List.mem_map, List.mem_range, Value.BVV.injEq, true_and]
    have h3 : x < (2 : Int) ^ w.toNat := Inox.ValueCount.pow2_toNat w ▸ hr.2.2
    refine ⟨x.toNat, ?_, by simp; omega⟩
    have h4 : ((x.toNat : Nat) : Int) < ((2 ^ w.toNat : Nat) : Int) := by push_cast; omega
    exact_mod_cast h4
  | .CharType, v, _, hv => by
    cases v <;> simp [valTy, baseV] at hv
    rename_i c
    simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [erase, tagKeys, List.mem_map, List.mem_range, Value.CharV.injEq]
    refine ⟨c.toNat, ?_, by simp; omega⟩
    omega
  | .FPType e m, v, h, hv => by
    have hes : 1 ≤ e ∧ 2 ≤ m := by simpa [erase, finTag] using h
    simp only [erase, tagKeys]
    refine (KeyCount.mem_fpKeys hes.1 hes.2).mpr ?_
    cases v <;> simp [valTy, baseV] at hv
    obtain ⟨⟨rfl, rfl⟩, hr⟩ := hv
    simp only [value_in_range, fp_bits_ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [prim_has_type, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, trivial⟩, ⟨hr.1.2.1, hr.1.2.2⟩, hr.2.symm⟩
  | .RoundingModeType, v, _, hv => by
    cases v <;> simp [valTy, baseV] at hv
    rename_i r; cases r <;> simp [tagKeys, erase]
  | .IntegerType, _, h, _ | .UnitType, _, h, _ | .RealType, _, h, _
  | .StringType, _, h, _
  | .TypeParameter _, _, h, _ | .FunctionType _ _, _, h, _ | .TupleType _, _, h, _
  | .SetType _, _, h, _ | .MapType _ _, _, h, _ | .ADTType _ _, _, h, _ | .BagType _, _, h, _
  | .PropType, _, h, _ | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by
    simp [erase, finTag] at h

/-- The keys of a type of `finTag` are distinct, of distinct classes, as many as the program counts. -/
theorem tagKeys_card {A : Ty} (h : finTag A = true) :
    ((tagKeys A).map eqKey).toFinset.card = keyCard A ∧ KeyCount.finKey A = true := by
  have hinj : ∀ a ∈ tagKeys A, ∀ b ∈ tagKeys A, eqKey a = eqKey b → a = b := fun a ha b hb he => by
    have := eqKey_eq_iff.mp he; rwa [(tagKeys_canon ha).2.1, (tagKeys_canon hb).2.1] at this
  have hnd : ((tagKeys A).map eqKey).Nodup := by
    refine List.Nodup.map_on hinj ?_
    cases A <;> simp [finTag] at h
    · simp [tagKeys]
    · simp only [tagKeys]
      refine List.Nodup.map (fun i j hij => ?_) List.nodup_range
      injection hij with h3; exact Int.ofNat.inj h3
    · simp only [tagKeys]
      refine List.Nodup.map (fun i j hij => ?_) List.nodup_range
      injection hij with _ _ h3; exact Int.ofNat.inj h3
    · exact KeyCount.fpKeys_nodup h.1 h.2
    · simp [tagKeys]
  rw [List.toFinset_card_of_nodup hnd, List.length_map]
  cases A <;> simp [finTag] at h
  · simp [tagKeys, keyCard, KeyCount.finKey]
  · simp [tagKeys, keyCard, KeyCount.finKey]
  · rename_i s w
    simp only [tagKeys, List.length_map, List.length_range, keyCard, KeyCount.finKey, and_true]
    rw [Inox.ValueCount.pow2_toNat]; push_cast; rfl
  · exact ⟨KeyCount.length_fpKeys h.1 h.2, by simp [KeyCount.finKey, h.1, h.2]⟩
  · simp [tagKeys, keyCard, KeyCount.finKey]

section Cover
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Maps over Booleans or bit-vectors cover their type of keys exactly when their keys hold each key
of the type. -/
theorem keys_cover_fin {K k : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hf : finTag (erase K) = true) (hkK : erase k = erase K)
    {xs ys : List MapEntry}
    (hx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (hy : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true) :
    keys_cover O P n k xs ys =
      .Ok (decide (∀ τ ∈ tagKeys (erase K), eqKey τ ∈ keySet (xs ++ ys))) := by
  have hm : ∀ e ∈ append_entries xs ys, valTy (pCs P) (pSs P) K (entryKey e) = true := fun e he => by
    rw [append_entries_eq] at he; exact (List.mem_append.mp he).elim (hx e) (hy e)
  have hd := distinct_keys_cls hO (n := n) hK (keyTy_of_finTag hf) (acc := []) hm (by simp)
  simp only [List.map_nil, List.toFinset_nil, Finset.sdiff_empty, append_entries_eq] at hd
  obtain ⟨hcard, hfk⟩ := tagKeys_card hf
  have hsub : keySet (xs ++ ys) ⊆ ((tagKeys (erase K)).map eqKey).toFinset := fun κ hκ => by
    simp only [keySet, List.mem_toFinset, List.mem_map] at hκ ⊢
    obtain ⟨e, he, rfl⟩ := hκ
    exact ⟨entryKey e, mem_tagKeys_valTy hf ((List.mem_append.mp he).elim (hx e) (hy e)), rfl⟩
  have hle := Finset.card_le_card hsub
  have hiff : (∀ τ ∈ tagKeys (erase K), eqKey τ ∈ keySet (xs ++ ys)) ↔
      keyCard (erase K) ≤ ((keySet (xs ++ ys)).card : Int) := by
    rw [← hcard]
    constructor
    · intro h
      have : ((tagKeys (erase K)).map eqKey).toFinset ⊆ keySet (xs ++ ys) := fun κ hκ => by
        simp only [List.mem_toFinset, List.mem_map] at hκ
        obtain ⟨τ, hτ, rfl⟩ := hκ; exact h τ hτ
      exact_mod_cast Finset.card_le_card this
    · intro h τ hτ
      have heq := Finset.eq_of_subset_of_card_le hsub (by exact_mod_cast h)
      rw [heq]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨τ, hτ, rfl⟩
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keys_cover]
  rw [hkK, KeyCount.bounded_count_finKey hfk (by omega)]
  dsimp only
  rw [append_entries_eq, hd]
  dsimp only
  rw [KeyCount.bounded_count_finKey hfk (by omega)]
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hiff]
  unfold Semantics.min
  split <;> omega

end Cover

theorem lookupK_mem (κ : Int) (xs : List MapEntry) (d : Value) :
    lookupK κ xs d = d ∨ ∃ x ∈ xs, lookupK κ xs d = entryVal x := by
  unfold lookupK
  cases h : (clsE κ xs).head? with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x, (List.mem_filter.mp (List.mem_of_mem_head? h)).1, rfl⟩

/-! ## Comparisons by a normal form -/

section ByForm
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} (f : Value → Value)
include hO

theorem set_contains_f {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, O.value_eq P n x v = .Ok (decide (f x = f v))) →
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, f x = f v))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    rw [hO.set_contains]; dsimp only
    rw [h x List.mem_cons_self]
    by_cases hx : f x = f v
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      rw [set_contains_f fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [hx]

theorem subset_f {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (f y = f x))) →
    O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, f y = f x))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]; dsimp only
    rw [set_contains_f hO f (h x List.mem_cons_self)]
    by_cases hx : ∃ y ∈ ys, f y = f x
    · simp only [hx, decide_true, dite_true]
      rw [subset_f fun z hz => h z (List.mem_cons_of_mem _ hz)]
      simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      simp [hx]

theorem values_eq_f : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (f x = f y))) xs ys →
    O.values_eq P n xs ys = .Ok (decide (xs.map f = ys.map f))
  | [], [], .nil => by rw [hO.values_eq]; simp
  | x :: xs, y :: ys, .cons h t => by
    rw [hO.values_eq]; dsimp only; rw [h]
    by_cases hc : f x = f y
    · simp only [hc, decide_true, dite_true]; rw [values_eq_f t]; simp [hc]
    · simp [hc]

end ByForm

/-! ## The equality decides comparisons with values without closures -/

section Eq
variable {O : Oracle} {P : Program} {n : Int}
variable (hO : O.SoundRest)
include hO

theorem ve_cmpK_step {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s → CmpPK P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonK a = canonK b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 → CmpPK P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonK a = canonK b))
  | .RefinementType _ U _, a, b, hs, hT, ha, hb, hc => by
    rw [valTy_refine] at ha hb
    exact ve_cmpK_step IH U a b hs hT.step ha hb hc
  | .IntegerType, a, b, _, _, ha, hb, _ | .BooleanType, a, b, _, _, ha, hb, _
  | .UnitType, a, b, _, _, ha, hb, _ | .CharType, a, b, _, _, ha, hb, _
  | .RealType, a, b, _, _, ha, hb, _ | .StringType, a, b, _, _, ha, hb, _
  | .BVType _ _, a, b, _, _, ha, hb, _ | .FPType _ _, a, b, _, _, ha, hb, _
  | .RoundingModeType, a, b, _, _, ha, hb, _ | .TypeParameter _, a, b, _, _, ha, hb, _ => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq]; simp [canonK]
  | .FunctionType _ _, a, b, _, _, ha, hb, hc => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb
    rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | .TupleType Ts, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i ys
    replace hT := hT.step
    simp only [CmpStepK] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [cfV_tuple, cfV_tuple] at hc
    rw [hO.value_eq]; dsimp only
    rw [values_eq_f hO canonK (forall2_vals (P := P) (valTys_iff.mp ha) (valTys_iff.mp hb)
      fun T hm x hx y hy hvx hvy => IH T x y
        (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
        (hT T hm) hvx hvy (hc.imp (fun h => h x hx) (fun h => h y hy)))]
    simp [canonK, canonKs_eq_map]
  | .ADTType sn tps, a, b, hs, hT, ha, hb, hc => by
    replace hT := hT.step
    simp only [CmpStepK] at hT
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    rw [cfV_adt, cfV_adt] at hc
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq]; dsimp only
        rw [sort_equality_none_of_cmp hF hT.1]; dsimp only
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl]
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [values_eq_f hO canonK (forall2_vals (P := P) (valTys_iff.mp ha.2) (valTys_iff.mp hb.2)
            fun T hm x hx y hy hvx hvy => IH T x y
              (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
              (hT.2 _ _ hF T hm) hvx hvy (hc.imp (fun h => h x hx) (fun h => h y hy)))]
          simp [canonK, canonKs_eq_map]
        · rw [dite_eq_right hcd]; simp [canonK, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := valAll_iff.mp ha.1
    replace hb := valAll_iff.mp hb.1
    replace hT := hT.step
    simp only [CmpStepK] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [cfV_set, cfV_set] at hc
    have hxy : ∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonK y = canonK x)) ∧
        O.value_eq P n x y = .Ok (decide (canonK x = canonK y)) := fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      have hc := hc.imp (fun h => h x hx) (fun h => h y hy)
      exact ⟨IH U y x (by omega) hT (hb y hy) (ha x hx) hc.symm,
        IH U x y (by omega) hT (ha x hx) (hb y hy) hc⟩
    rw [hO.value_eq]; dsimp only
    rw [subset_f hO canonK fun x hx y hy => (hxy x hx y hy).1]
    dsimp only
    by_cases h1 : ∀ x ∈ xs, ∃ y ∈ ys, canonK y = canonK x
    · rw [dite_eq_left (decide_eq_true h1)]
      rw [subset_f hO canonK fun y hy x hx => (hxy x hx y hy).2]
      congr 1; rw [decide_eq_decide, canonK_set_eq]
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
      congr 1; rw [eq_comm, decide_eq_false_iff_not, canonK_set_eq]; simp [h1]
  | .MapType K V, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    have hkK : erase k = erase K := by
      have h := ha.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hkK' : erase k' = erase K := by
      have h := hb.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    replace ha := ha.1.1
    replace hb := hb.1.1
    replace hT := hT.step
    simp only [CmpStepK] at hT
    obtain ⟨hKf, hKc, hKk, hT2⟩ := hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have kx := fun x hx => (ha.1 x hx).1
    have ky := fun y hy => (hb.1 y hy).1
    have nx : ∀ x ∈ xs, noFin (entryKey x) = true := fun x hx => noFin_of_keyTyInf hKc (kx x hx)
    have ny : ∀ y ∈ ys, noFin (entryKey y) = true := fun y hy => noFin_of_keyTyInf hKc (ky y hy)
    rw [cfV_map fun x hx => cfV_of_noClo (fo_no_closure hKf (kx x hx)),
      cfV_map fun y hy => cfV_of_noClo (fo_no_closure hKf (ky y hy))] at hc
    have cl : ∀ κ, cfV (lookupK κ xs d) ∨ cfV (lookupK κ ys e) := fun κ =>
      hc.imp (fun h => h.2 κ) (fun h => h.2 κ)
    have lx := look_ok (P := P) (V := V) (es := xs) (δ := d) (s := s) (by omega) (by omega)
      (fun x hx => (ha.1 x hx).2) ha.2
    have ly := look_ok (P := P) (V := V) (es := ys) (δ := e) (s := s) (by omega) (by omega)
      (fun x hx => (hb.1 x hx).2) hb.2
    have hB : ∀ κ, O.value_eq P n (lookupK κ xs d) (lookupK κ ys e) =
        .Ok (decide (canonK (lookupK κ xs d) = canonK (lookupK κ ys e))) := fun κ =>
      IH V _ _ (max_lt (lx κ).1 (ly κ).1) hT2 (lx κ).2 (ly κ).2 (cl κ)
    rw [hO.value_eq]; dsimp only
    rw [IH V d e (by omega) hT2 ha.2 hb.2 (hc.imp And.left And.left)]
    dsimp only
    have hse := fun (ks : List MapEntry) hk =>
      se_of_keysInf hO hKf hKc (B := fun κ => decide (canonK (lookupK κ xs d) = canonK (lookupK κ ys e)))
        kx ky (ks := ks) hk fun k _ => hB _
    rw [hse xs kx, hse ys ky]
    dsimp only
    -- the entries of both maps: their lookups agree at each class of keys of either
    have hall : ((xs.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
          canonK (lookupK (eqKey (entryKey k)) ys e))) = true ∧
        (ys.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
          canonK (lookupK (eqKey (entryKey k)) ys e))) = true) ↔
        ∀ κ, κ ∈ keySet (xs ++ ys) → canonK (lookupK κ xs d) = canonK (lookupK κ ys e) := by
      simp only [List.all_eq_true, decide_eq_true_eq, keySet, List.mem_toFinset, List.mem_map,
        List.mem_append]
      constructor
      · rintro ⟨h1, h2⟩ κ ⟨x, hx, rfl⟩
        exact hx.elim (h1 x) (h2 x)
      · intro h
        exact ⟨fun x hx => h _ ⟨x, .inl hx, rfl⟩, fun y hy => h _ ⟨y, .inr hy, rfl⟩⟩
    have hout : ∀ κ, κ ∉ keySet (xs ++ ys) → lookupK κ xs d = d ∧ lookupK κ ys e = e := by
      intro κ hκ
      simp only [keySet, List.mem_toFinset, List.mem_map, List.mem_append, not_exists, not_and]
        at hκ
      refine ⟨lookupK_nil ?_ d, lookupK_nil ?_ e⟩ <;>
        simp only [clsE, List.filter_eq_nil_iff, decide_eq_true_eq] <;> intro x hx hk
      · exact hκ x (.inl hx) hk
      · exact hκ x (.inr hx) hk
    -- the result of the comparison of the entries
    have hent : ∀ (Q : Prop) [Decidable Q],
        (Q ↔ ∀ κ, κ ∈ keySet (xs ++ ys) → canonK (lookupK κ xs d) = canonK (lookupK κ ys e)) →
        (if _h : (xs.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
          canonK (lookupK (eqKey (entryKey k)) ys e))) = true then
          Result.Ok (ys.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
            canonK (lookupK (eqKey (entryKey k)) ys e)))
        else Result.Ok false) = Result.Ok (decide Q) := by
      intro Q _ hQ
      by_cases h1 : (xs.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
          canonK (lookupK (eqKey (entryKey k)) ys e))) = true
      · rw [dite_eq_left h1]; congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hQ, ← hall]; exact ⟨fun h => ⟨h1, h⟩, And.right⟩
      · rw [dite_eq_right h1]; congr 1
        rw [eq_comm, decide_eq_false_iff_not, hQ, ← hall]; exact fun h => h1 h.1
    rcases hKk with hcl | hfin
    · -- keys that the program counts as infinite, of infinite datatypes too: the defaults are
      -- compared
      have hfk : finTag (erase k) = false := by
        rw [hkK]; cases h : finTag (erase K)
        · rfl
        · rw [keyInfB_of_finTag _ _ h] at hcl; cases hcl
      have hfk' : finTag (erase k') = false := by rw [hkK', ← hkK]; exact hfk
      have hk : keysInf P k = true := by
        rw [keysInf_erase hkK]; exact FoKeysInf.keysInf_self (P := P) (V := .UnitType) (KeyTyInf.map hcl hKc .unit)
      have hiff := canonK_map_iff (t := t) (t' := t') hfk hfk' nx ny (d := d) (e := e)
      by_cases hd : canonK d = canonK e
      · rw [dite_eq_left (decide_eq_true hd)]
        refine hent _ (hiff.trans ⟨fun h κ _ => h.2 κ, fun h => ⟨hd, fun κ => ?_⟩⟩)
        by_cases hκ : κ ∈ keySet (xs ++ ys)
        · exact h κ hκ
        · rw [(hout κ hκ).1, (hout κ hκ).2, hd]
      · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd), keys_cover_keysInf hk]
        simp only [Bool.false_eq_true, dite_false]
        congr 1; rw [eq_comm, decide_eq_false_iff_not, hiff]
        exact fun h => hd h.1
    · -- keys of Booleans or bit-vectors: their lookups at each key of the type are compared
      have hfk : finTag (erase k) = true := by rw [hkK]; exact hfin
      have hiff := canonK_map_iff_fin (t := t) (t' := t') hfk (hkK'.trans hkK.symm) nx ny
        (d := d) (e := e)
      rw [hkK] at hiff
      have hcov := keys_cover_fin hO (n := n) hKf hfin hkK kx ky
      have hin : ∀ κ ∈ keySet (xs ++ ys), ∃ τ ∈ tagKeys (erase K), eqKey τ = κ := by
        intro κ hκ
        simp only [keySet, List.mem_toFinset, List.mem_map] at hκ
        obtain ⟨x, hx, rfl⟩ := hκ
        exact ⟨entryKey x, mem_tagKeys_valTy hfin ((List.mem_append.mp hx).elim (kx x) (ky x)), rfl⟩
      by_cases hd : canonK d = canonK e
      · rw [dite_eq_left (decide_eq_true hd)]
        refine hent _ (hiff.trans ⟨fun h κ hκ => ?_, fun h τ _ => ?_⟩)
        · obtain ⟨τ, hτ, rfl⟩ := hin κ hκ; exact h τ hτ
        · by_cases hκ : eqKey τ ∈ keySet (xs ++ ys)
          · exact h _ hκ
          · rw [(hout _ hκ).1, (hout _ hκ).2, hd]
      · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd), hcov]
        dsimp only
        by_cases hc : ∀ τ ∈ tagKeys (erase K), eqKey τ ∈ keySet (xs ++ ys)
        · rw [dite_eq_left (decide_eq_true hc)]
          refine hent _ (hiff.trans ⟨fun h κ hκ => ?_, fun h τ hτ => h _ (hc τ hτ)⟩)
          obtain ⟨τ, hτ, rfl⟩ := hin κ hκ; exact h τ hτ
        · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hc)]
          congr 1; rw [eq_comm, decide_eq_false_iff_not, hiff]
          intro h
          push Not at hc
          obtain ⟨τ, hτ, hn⟩ := hc
          have := h τ hτ
          rw [(hout _ hn).1, (hout _ hn).2] at this
          exact hd this
  | .BagType _, _, _, _, hT, _, _, _ | .PropType, _, _, _, hT, _, _, _
  | .PiType _ _, _, _, _, hT, _, _, _ | .SigmaType _ _, _, _, _, hT, _, _, _ => by
    have := hT.step; simp [CmpStepK] at this

/-- At the types of `CmpTyK`, the semantics compares two values, one of which holds no closures, by
their key-aware normal forms: it never sees the defaults of maps over Booleans or bit-vectors whose
keys cover their type. -/
theorem value_eq_cmpK {T : Ty} {a b : Value} (hT : CmpPK P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (hc : cfV a ∨ cfV b) :
    O.value_eq P n a b = .Ok (decide (canonK a = canonK b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s → CmpPK P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonK a = canonK b)) from
    h _ T a b (Nat.lt_succ_self _) hT ha hb hc
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_cmpK_step hO ih

/-- At the types of `CmpTyInf` (including maps over infinite ADTs such as `List`), the semantics
compares two values by their normal forms if one has no closures in its normal form: the types of
`CmpTyInf` are of `CmpTyK` (`value_eq_cmpK`), and their values have no maps over Booleans or
bit-vectors, whose key-aware normal forms are their normal forms. -/
theorem value_eq_cmp_keysInf {T : Ty} {a b : Value} (hT : CmpPInf P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (hc : cfV a ∨ cfV b) :
    O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := by
  have hK := keyTyInf_of_cmpTyInf hT
  rw [value_eq_cmpK hO (cmpTyK_of_cmpTyInf hT) ha hb hc, canonK_eq_canonD (noFin_of_keyTyInf hK ha),
    canonK_eq_canonD (noFin_of_keyTyInf hK hb)]

/-- At any map type with first-order `FoKeysInf` keys (finite OR infinite!) and `CmpPInf` values
(which may contain closures), where one map has no closures in its normal form, `O.value_eq`
agrees with `mapEqC`. -/
theorem value_eq_cmp_map_all {K V k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hKf : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeysInf P K)
    (hT2 : CmpPInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true)
    (hc : cfV (.MapV k t xs d) ∨ cfV (.MapV k' t' ys e)) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEqC P k xs d ys e)) := by
  simp only [valTy, Bool.and_eq_true] at ha hb
  replace ha := ha.1.1
  replace hb := hb.1.1
  rw [valMap_iff] at ha hb
  have kx := fun x hx => (ha.1 x hx).1
  have ky := fun y hy => (hb.1 y hy).1
  rw [cfV_map fun x hx => cfV_of_noClo (fo_no_closure hKf (kx x hx)),
    cfV_map fun y hy => cfV_of_noClo (fo_no_closure hKf (ky y hy))] at hc
  let s := max (sizeOf (Value.MapV k t xs d)) (sizeOf (Value.MapV k' t' ys e))
  have hsx : sizeOf xs < s := by
    simp only [s, Value.MapV.sizeOf_spec]; omega
  have hsy : sizeOf ys < s := by
    simp only [s, Value.MapV.sizeOf_spec]; omega
  have hsd : sizeOf d < s := by
    simp only [s, Value.MapV.sizeOf_spec]; omega
  have hse_sz : sizeOf e < s := by
    simp only [s, Value.MapV.sizeOf_spec]; omega
  have lx := look_ok (P := P) (V := V) (es := xs) (δ := d) (s := s) hsx hsd
    (fun x hx => (ha.1 x hx).2) ha.2
  have ly := look_ok (P := P) (V := V) (es := ys) (δ := e) (s := s) hsy hse_sz
    (fun x hx => (hb.1 x hx).2) hb.2
  have hB : ∀ κ, O.value_eq P n (lookupK κ xs d) (lookupK κ ys e) =
      .Ok (decide (canonD (lookupK κ xs d) = canonD (lookupK κ ys e))) := fun κ =>
    value_eq_cmp_keysInf hO hT2 (lx κ).2 (ly κ).2 (hc.imp (fun h => h.2 κ) (fun h => h.2 κ))
  have hse := fun (ks : List MapEntry) hk =>
    se_of_keysInf hO hKf hKc
      (B := fun κ => decide (canonD (lookupK κ xs d) = canonD (lookupK κ ys e)))
      kx ky (ks := ks) hk fun k _ => hB _
  have hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y))) := fun x hx y hy =>
    value_eq_canonD_keysInf hO hKf hKc
      ((List.mem_append.mp hx).elim (kx x) (ky x)) ((List.mem_append.mp hy).elim (kx y) (ky y))
  have hEntries : ∀ (hdef : canonD d = canonD e ∨ keysCoverC P k xs ys = true),
      (match O.same_entries P n xs xs d ys e with
       | .Ok l => if _ : l = true then O.same_entries P n ys xs d ys e else .Ok false
       | .Stuck => .Stuck
       | .OutOfFuel => .OutOfFuel) =
        .Ok (decide (mapEqC P k xs d ys e)) := by
    intro hdef
    rw [hse xs kx, hse ys ky]; dsimp only
    by_cases h1 : (xs.all fun k => decide (canonD (lookupK (eqKey (entryKey k)) xs d) =
        canonD (lookupK (eqKey (entryKey k)) ys e))) = true
    · rw [dite_eq_left h1]
      congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [mapEqC, mapEntriesEqC, lookupC_canonDE, List.all_eq_true, decide_eq_true_eq] at h1 ⊢
      exact ⟨fun h2 => ⟨hdef, h1, fun y hy => (h2 y hy).symm⟩, fun h y hy => (h.2.2 y hy).symm⟩
    · rw [dite_eq_right h1]
      congr 1; rw [eq_comm, decide_eq_false_iff_not]
      simp only [mapEqC, mapEntriesEqC, lookupC_canonDE, List.all_eq_true, decide_eq_true_eq] at h1 ⊢
      exact fun h => h1 h.2.1
  rw [hO.value_eq]; dsimp only
  rw [value_eq_cmp_keysInf hO hT2 ha.2 hb.2 (hc.imp And.left And.left)]; dsimp only
  by_cases hd : canonD d = canonD e
  · rw [dite_eq_left (decide_eq_true hd)]
    exact hEntries (.inl hd)
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd)]
    rw [keys_cover_c hO hks]; dsimp only
    by_cases hcov : keysCoverC P k xs ys = true
    · rw [dite_eq_left hcov]
      exact hEntries (.inr hcov)
    · rw [dite_eq_right hcov]
      congr 1; rw [eq_comm, decide_eq_false_iff_not]
      exact fun h => h.1.elim hd hcov

theorem value_eq_cmp_map_cover {K V k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = true)
    (hKf : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeysInf P K)
    (hT2 : CmpPInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true)
    (hc : cfV (.MapV k t xs d) ∨ cfV (.MapV k' t' ys e)) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEntriesEqC d e xs ys)) := by
  rw [value_eq_cmp_map_all hO hKf hKc hT2 ha hb hc,
    decide_eq_decide.mpr (mapEqC_iff_entries_of_cover hcov)]

theorem value_eq_cmp_map_uncovered {K V k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = false)
    (hKf : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeysInf P K)
    (hT2 : CmpPInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true)
    (hc : cfV (.MapV k t xs d) ∨ cfV (.MapV k' t' ys e)) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e))) := by
  rw [value_eq_cmp_map_all hO hKf hKc hT2 ha hb hc,
    decide_eq_decide.mpr (mapEqC_iff_canonD_of_uncovered hcov)]


end Eq

/-! ## Maps by the classes of keys of their types -/

section MapCls

/-- The classes of keys that the key-aware normal form of a map over keys of the stored type `k`
sees: all of them, or those of the keys of `k` where `k` is of Booleans or bit-vectors. -/
def KeyClsK (k : Ty) (κ : Int) : Prop :=
  finTag (erase k) = true → ∃ τ ∈ tagKeys (erase k), eqKey τ = κ

/-- Maps whose keys hold no maps over Booleans or bit-vectors have the same key-aware normal form
exactly when their lookups agree in each class of keys that it sees, and their defaults agree unless
their keys are of Booleans or bit-vectors. -/
theorem canonK_map_seen {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (he : erase k' = erase k)
    (hx : ∀ x ∈ xs, noFin (entryKey x) = true) (hy : ∀ y ∈ ys, noFin (entryKey y) = true) :
    canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e) ↔
      (finTag (erase k) = false → canonK d = canonK e) ∧
        ∀ κ, KeyClsK k κ → canonK (lookupK κ xs d) = canonK (lookupK κ ys e) := by
  cases hf : finTag (erase k) with
  | false =>
    rw [canonK_map_iff hf (by rw [he]; exact hf) hx hy]
    simp only [KeyClsK, hf, Bool.false_eq_true, false_implies, forall_const]
  | true =>
    rw [canonK_map_iff_fin hf he hx hy]
    constructor
    · intro h
      refine ⟨fun h' => (nomatch h'), fun κ hκ => ?_⟩
      obtain ⟨τ, hτ, rfl⟩ := hκ hf
      exact h τ hτ
    · intro h τ hτ
      exact h.2 _ fun _ => ⟨τ, hτ, rfl⟩

/-- The class of a key of the type of keys of a map is seen by its key-aware normal form. -/
theorem keyClsK_of {cs : List Constructor} {ss : List ADTSort} {K k : Ty} {v : Value}
    (hk : erase k = erase K) (hv : valTy cs ss K v = true) : KeyClsK k (eqKey v) := fun hf =>
  ⟨v, by rw [hk] at hf ⊢; exact mem_tagKeys_valTy hf hv, rfl⟩

/-- Putting entries of keys of the same normal form, with values of the same key-aware normal
form, into maps of the same key-aware normal form keeps it. -/
theorem canonK_map_put {k t k' t' : Ty} {xs ys r r' : List MapEntry} {d e : Value} {x y : MapEntry}
    (he : erase k' = erase k)
    (hx : ∀ z ∈ xs, noFin (entryKey z) = true) (hy : ∀ z ∈ ys, noFin (entryKey z) = true)
    (hx' : ∀ z ∈ x :: r, noFin (entryKey z) = true) (hy' : ∀ z ∈ y :: r', noFin (entryKey z) = true)
    (h : canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e))
    (hk : canonD (entryKey x) = canonD (entryKey y)) (hv : canonK (entryVal x) = canonK (entryVal y))
    (hr : ∀ κ, clsE κ r = if κ = eqKey (entryKey x) then [] else clsE κ xs)
    (hr' : ∀ κ, clsE κ r' = if κ = eqKey (entryKey y) then [] else clsE κ ys) :
    canonK (.MapV k t (x :: r) d) = canonK (.MapV k' t' (y :: r') e) := by
  obtain ⟨hd, hl⟩ := (canonK_map_seen he hx hy).mp h
  refine (canonK_map_seen he hx' hy').mpr ⟨hd, fun κ hκ => ?_⟩
  rw [lookupK_cons, lookupK_cons, ← eqKey_eq_iff.mpr hk]
  split
  · exact hv
  · rename_i hne
    have hne' : κ ≠ eqKey (entryKey x) := fun h => hne h.symm
    have := hl κ hκ
    unfold lookupK at this ⊢
    rwa [hr κ, hr' κ, ← eqKey_eq_iff.mpr hk, ite_eq_right hne', ite_eq_right hne']

/-- Merges of maps of the same key-aware normal forms, under masks of the same classes of keys, give
maps of the same key-aware normal form. -/
theorem canonK_map_take {k1 t1 k1' t1' k t k' t' : Ty} {δ δ' d d' : Value}
    {xs xs' ys ys' r r' : List MapEntry} {ks ks' : List Value}
    (he1 : erase k1 = erase k) (he1' : erase k1' = erase k) (he : erase k' = erase k)
    (hnx : ∀ z ∈ xs, noFin (entryKey z) = true) (hnx' : ∀ z ∈ xs', noFin (entryKey z) = true)
    (hny : ∀ z ∈ ys, noFin (entryKey z) = true) (hny' : ∀ z ∈ ys', noFin (entryKey z) = true)
    (hnr : ∀ z ∈ r, noFin (entryKey z) = true) (hnr' : ∀ z ∈ r', noFin (entryKey z) = true)
    (hx : canonK (.MapV k1 t1 xs d) = canonK (.MapV k1' t1' xs' d'))
    (hy : canonK (.MapV k t ys δ) = canonK (.MapV k' t' ys' δ')) (hk : ClassEq ks ks')
    (hr : ∀ κ, clsE κ r = takeK κ xs d (clsE κ (withoutC ks ys)) (cls κ ks))
    (hr' : ∀ κ, clsE κ r' = takeK κ xs' d' (clsE κ (withoutC ks' ys')) (cls κ ks')) :
    canonK (.MapV k t r δ) = canonK (.MapV k' t' r' δ') := by
  obtain ⟨-, hl1⟩ := (canonK_map_seen (by rw [he1', he1]) hnx hnx').mp hx
  obtain ⟨hd, hl⟩ := (canonK_map_seen he hny hny').mp hy
  refine (canonK_map_seen he hnr hnr').mpr ⟨hd, fun κ hκ => ?_⟩
  have hyκ := hl κ hκ
  have hxκ := hl1 κ (by unfold KeyClsK at hκ ⊢; rwa [he1])
  unfold lookupK at hyκ ⊢
  rw [hr κ, hr' κ, head_takeK, head_takeK, clsE_without, clsE_without]
  by_cases h : cls κ ks = []
  · simpa only [ite_eq_left h, ite_eq_left ((hk κ).mp h)] using hyκ
  · simpa only [ite_eq_right h, ite_eq_right (fun h' => h ((hk κ).mpr h')), Option.getD_some]
      using hxκ

end MapCls

end Inox.Joined
