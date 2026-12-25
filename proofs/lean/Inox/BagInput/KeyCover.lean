/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeyTyped
public import Inox.Joined.Stored
public import Inox.Joined.TypeOfBridge
import all Inox.Semantics

@[expose] public section

/-!
# Keys that cover their type hold every key

Where the program finds that the keys of two maps cover their type (`keys_cover`), every value of the
type is equal to one of these keys, and the keys of two other maps that hold each of them cover it
too (`cover_typed`): the program counts the type as finite, and the values of the type that are
pairwise not equal are no more than its count (`ValueCount.typed_count`). The values that Inox
types as those of a type (`valTy`) are values of the type for the count (`valTy_typed`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Joined Inox.Encoded.Counts
open Inox.ValueCount (SortsInhabited typed_count)
open Inox.Bags (CountN EntriesOf covers covers_count)

section
variable {ss : List ADTSort} {cs : List Constructor}

mutual
/-- The values of the shape of a type that the program counts as finite are values of the type. -/
theorem valTy_typed : ∀ {T : Ty} {v : Value}, erase T = T → valTy cs ss T v = true →
    ∀ {j m : Int}, count_upto ss cs j 1 T = some m → ValueCount.Typed ss cs T v
  | .TupleType Ts, v, he, h, j, m, hm => by
    cases v <;> try (simp [valTy, baseV] at h; done)
    next xs =>
    simp only [valTy] at h
    simp only [erase, Ty.TupleType.injEq] at he
    exact .tuple (valTys_typed he h (by rw [← count_tuple]; exact hm))
  | .ADTType s tps, v, he, h, j, m, hm => by
    cases v <;> try (simp [valTy, baseV] at h; done)
    next c t xs =>
    simp only [valTy, Bool.and_eq_true] at h
    obtain ⟨n, tparams, inv, hs, hcs⟩ := count_adt hm
    obtain ⟨-, h⟩ := h
    split at h
    · next Fs hF =>
      unfold ctorTys at hF
      rw [hs] at hF
      split at hF
      · next c' s' fs _ tps' _ _ hc hs' =>
        cases hs'
        split at hF
        · next hb =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          obtain ⟨rfl, -⟩ := hb
          have e : erase_all (subst_types (zip_params tparams tps) (param_types fs)) = erase_all Fs := by
            cases hF; rw [subst_types_map, ctxL_zip]
          obtain ⟨_, hfm⟩ := count_ctors_mem hcs (lookup_ctor_mem' hc)
          rw [e] at hfm
          exact .adt hc hs (by rw [e]; exact valTys_typed (erase_all_erase_all _) h hfm)
        · cases hF
      · cases hF
    · cases h
  | .SetType T, v, he, h, j, m, hm => by
    cases v <;> try (simp [valTy, baseV] at h; done)
    next t xs =>
    simp only [valTy, Bool.and_eq_true] at h
    simp only [erase, Ty.SetType.injEq] at he
    obtain ⟨_, hu⟩ := count_set hm
    exact .set (valAll_typed he h.1 hu)
  | .MapType K V, v, he, h, j, m, hm => by
    cases v <;> try (simp [valTy, baseV] at h; done)
    next k t es d =>
    simp only [valTy, Bool.and_eq_true] at h
    simp only [erase, Ty.MapType.injEq] at he
    obtain ⟨⟨⟨hes, hd⟩, hs⟩, -⟩ := h
    obtain ⟨⟨_, hk⟩, ⟨_, hv⟩⟩ := count_map hm
    have := valMap_typed he.1 he.2 hes hk hv
    exact .map (fun c => by rw [(storedOk_iff.mp hs).1, he.1]) (fun x y hx => (this x y hx).1)
      (fun x y hx => (this x y hx).2) (valTy_typed he.2 hd hv)
  | .BooleanType, v, _, h, _, _, _ | .UnitType, v, _, h, _, _, _ | .CharType, v, _, h, _, _, _
  | .RoundingModeType, v, _, h, _, _, _ | .BVType _ _, v, _, h, _, _, _
  | .FPType _ _, v, _, h, _, _, _ => by
    refine .prim rfl ?_
    cases v <;> simp_all [valTy, baseV, value_in_range, fp_bits_ok]
  | .IntegerType, _, _, _, _, _, hm | .RealType, _, _, _, _, _, hm | .StringType, _, _, _, _, _, hm
  | .TypeParameter _, _, _, _, _, _, hm | .BagType _, _, _, _, _, _, hm
  | .FunctionType _ _, _, _, _, _, _, hm | .PropType, _, _, _, _, _, hm
  | .PiType _ _, _, _, _, _, _, hm | .SigmaType _ _, _, _, _, _, _, hm
  | .RefinementType _ _ _, _, _, _, _, _, hm => by
    rw [count_upto.eq_def] at hm; cases hm
termination_by T v => (sizeOf v, sizeOf T)

theorem valTys_typed : ∀ {Ts : List Ty} {vs : List Value}, erase_all Ts = Ts → valTys cs ss Ts vs = true →
    ∀ {j m : Int}, count_product ss cs j 1 Ts = some m → ValueCount.TypedL ss cs Ts vs
  | [], [], _, _, _, _, _ => .nil
  | T :: Ts, v :: vs, he, h, j, m, hm => by
    simp only [valTys, Bool.and_eq_true] at h
    simp only [erase_all, List.cons.injEq] at he
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := count_cons hm
    exact .cons (valTy_typed he.1 h.1 h1) (valTys_typed he.2 h.2 h2)
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => by simp [valTys] at h
termination_by Ts vs => (sizeOf vs, sizeOf Ts)

theorem valAll_typed {T : Ty} (he : erase T = T) : ∀ {xs : List Value}, valAll cs ss T xs = true →
    ∀ {j m : Int}, count_upto ss cs j 1 T = some m → ∀ x ∈ xs, ValueCount.Typed ss cs T x
  | [], _, _, _, _, _, hx => by cases hx
  | v :: vs, h, j, m, hm, x, hx => by
    simp only [valAll, Bool.and_eq_true] at h
    have h1 := valTy_typed he h.1 hm
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact valAll_typed he h.2 hm x hx
termination_by xs => (sizeOf xs, sizeOf T)

theorem valMap_typed {K V : Ty} (hK : erase K = K) (hV : erase V = V) : ∀ {es : List MapEntry},
    valMap cs ss K V es = true → ∀ {j m n : Int}, count_upto ss cs j 1 K = some m →
    count_upto ss cs j 1 V = some n → ∀ x y, MapEntry.MapEntry x y ∈ es →
      ValueCount.Typed ss cs K x ∧ ValueCount.Typed ss cs V y
  | [], _, _, _, _, _, _, _, _, hx => by cases hx
  | .MapEntry a b :: es, h, j, m, n, hm, hn, x, y, hx => by
    simp only [valMap, Bool.and_eq_true] at h
    have h1 := valTy_typed hK h.1.1 hm
    have h2 := valTy_typed hV h.1.2 hn
    rcases List.mem_cons.mp hx with e | hx
    · cases e; exact ⟨h1, h2⟩
    · exact valMap_typed hK hV h.2 hm hn x y hx
termination_by es => (sizeOf es, sizeOf K + sizeOf V)
end
end

section
variable {O : Oracle} {P : Program} {G : Value → Prop} {E : Value → Value → Prop}

open Classical in
/-- Where the program counts the type of the keys as `n` values, and `n` bounds the number of the values of `G`
that are pairwise not equal, keys of `G` that cover the type hold every value of `G`, and so do the keys of
two other maps that hold each of them. -/
theorem cover_of (hO : O.Sound) (hE : Bags.KeyEq O P G fun a b => decide (E a b)) {t : Ty} {n : Int}
    (hn : CountN P t n)
    (hb : ∀ L : List Value, (∀ x ∈ L, G x) → L.Pairwise (fun a b => ¬ E a b) → (L.length : Int) ≤ n)
    {fuel : Int} {xs ys : List MapEntry} (hxs : ∀ k v, MapEntry.MapEntry k v ∈ xs ++ ys → G k)
    (hc : keys_cover O P fuel t xs ys = .Ok true) :
    (∀ k, G k → ∃ k0 v0, MapEntry.MapEntry k0 v0 ∈ xs ++ ys ∧ E k0 k) ∧
      ∀ zs ws : List MapEntry, (∀ k v, MapEntry.MapEntry k v ∈ zs ++ ws → G k) →
        (∀ k v, MapEntry.MapEntry k v ∈ xs ++ ys → ∃ k0 v0, MapEntry.MapEntry k0 v0 ∈ zs ++ ws ∧ E k0 k) →
        ∃ fuel', keys_cover O P fuel' t zs ws = .Ok true := by
  have eo : ∀ {as bs : List MapEntry}, (∀ k v, MapEntry.MapEntry k v ∈ as ++ bs → G k) →
      EntriesOf G (fun _ => True) as ∧ EntriesOf G (fun _ => True) bs := fun h =>
    ⟨fun k v hm => ⟨h k v (List.mem_append_left _ hm), trivial⟩,
      fun k v hm => ⟨h k v (List.mem_append_right _ hm), trivial⟩⟩
  have hQ : Inox.Quotient.EquivOn G fun a b => decide (E a b) := hE.equivOn
  have h1 : covers O P t xs ys = true := decide_eq_true ⟨fuel, hc⟩
  rw [covers_count hO hE (eo hxs).1 (eo hxs).2 hn, decide_eq_true_eq] at h1
  have hk : ∀ x ∈ map_keys (xs ++ ys), G x := fun x hx => by
    obtain ⟨v, hv⟩ := Inox.Quotient.mem_map_keys.1 hx; exact hxs x v hv
  refine ⟨fun k hkG => ?_, fun zs ws hzs hsub => ?_⟩
  · by_contra hno
    have hd := (Inox.Quotient.reps_distinct (e := fun a b => decide (E a b)) (acc := []) (L := map_keys (xs ++ ys))).2
    have := hb (Inox.Quotient.reps (fun a b => decide (E a b)) [] (map_keys (xs ++ ys)) ++ [k]) (fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hk x (Inox.Quotient.mem_reps hx)
        · cases List.mem_singleton.1 hx; exact hkG)
      (List.pairwise_append.2 ⟨hd.imp fun h => by simpa using h, List.pairwise_singleton _ _,
        fun a ha b hb e => by
        cases List.mem_singleton.1 hb
        obtain ⟨v, hv⟩ := Inox.Quotient.mem_map_keys.1 (Inox.Quotient.mem_reps ha)
        exact hno ⟨a, v, hv, e⟩⟩)
    simp only [Inox.Quotient.countB, List.length_append, List.length_singleton] at h1 this
    omega
  · have h2 : covers O P t zs ws = true := by
      rw [covers_count hO hE (eo hzs).1 (eo hzs).2 hn, decide_eq_true_eq]
      refine Int.le_trans h1 (Inox.Quotient.countB_le (CV := fun _ => True) hQ (fun k v h => ⟨hxs k v h, trivial⟩)
        (fun k v h => ⟨hzs k v h, trivial⟩) fun x ⟨v, hv⟩ => ?_)
      obtain ⟨k0, v0, hm, e⟩ := hsub x v hv
      exact ⟨k0, ⟨v0, hm⟩, by rw [hQ.symm x k0 (hxs x v hv) (hzs k0 v0 hm)]; simpa using e⟩
    exact of_decide_eq_true h2

/-- `cover_of` where the values of `G` are values of a type `u` that a program `cs`, `ss` whose sorts have constructors
counts as `P` counts the type of the keys. -/
theorem cover_typed (hO : O.Sound) {fs : List FunDef} {is : List Interpretation} {fe : FunctionEquality}
    {ft : FunctionTypes} {cs cs' : List Constructor} {ss ss' : List ADTSort}
    (hE : Bags.KeyEq O (.Program fs cs ss is fe ft) G fun a b => @decide (E a b) (Classical.propDecidable _))
    (hS : SortsInhabited ss' cs') {t u : Ty}
    (hct : ∀ c, bounded_count ss cs c (erase t) = bounded_count ss' cs' c u)
    (hEq : ∀ f a b, G a → G b → O.value_eq (.Program fs cs' ss' is fe ft) f a b =
      O.value_eq (.Program fs cs ss is fe ft) f a b)
    (hG : ∀ v, G v → ∀ {j m : Int}, count_upto ss' cs' j 1 u = some m → ValueCount.Typed ss' cs' u v)
    {fuel : Int} {xs ys : List MapEntry} (hxs : ∀ k v, MapEntry.MapEntry k v ∈ xs ++ ys → G k)
    (hc : keys_cover O (.Program fs cs ss is fe ft) fuel t xs ys = .Ok true) :
    (∀ k, G k → ∃ k0 v0, MapEntry.MapEntry k0 v0 ∈ xs ++ ys ∧ E k0 k) ∧
      ∀ zs ws : List MapEntry, (∀ k v, MapEntry.MapEntry k v ∈ zs ++ ws → G k) →
        (∀ k v, MapEntry.MapEntry k v ∈ xs ++ ys → ∃ k0 v0, MapEntry.MapEntry k0 v0 ∈ zs ++ ws ∧ E k0 k) →
        ∃ fuel', keys_cover O (.Program fs cs ss is fe ft) fuel' t zs ws = .Ok true := by
  cases h1 : bounded_count ss cs 1 (erase t) with
  | none => simp [keys_cover, h1] at hc
  | some m =>
    rw [hct] at h1
    obtain ⟨n, -, hcn, -, hb⟩ := typed_count (fs := fs) (is := is) (fe := fe) (ft := ft) hO hS h1
    obtain ⟨j, m', hj⟩ : ∃ j m', count_upto ss' cs' j 1 u = some m' := by
      by_contra hno
      rw [bounded_count_none fun k => by
        cases hk : count_upto ss' cs' k 1 u with
        | none => rfl
        | some m' => exact absurd ⟨k, m', hk⟩ hno] at h1
      cases h1
    refine cover_of hO hE (n := n) (fun c hc => by rw [hct]; exact hcn c hc)
      (fun L hL hp => hb L (fun x hx => hG x (hL x hx) hj) ?_) hxs hc
    refine hp.imp_of_mem fun {a b} ha hb' hne ⟨f, hf⟩ => hne ?_
    rw [hEq f a b (hL a ha) (hL b hb')] at hf
    simpa using ((hE.eq a b (hL a ha) (hL b hb')).ok hf).symm
end

end Inox.BagInput
