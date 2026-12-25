/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
public import Inox.Quotient.MapCount
import all Inox.Semantics

@[expose] public section


/-!
# The equality of values is an equivalence

`O.value_eq` compares two values of a kind without functions (`foKind`) in the program of the input:
it gives a Boolean, with any fuel, and the same one, and it is reflexive, symmetric and transitive
(`rel_keyEq`), where it is so on the elements of bags and on the values of type parameters. Two sets
are equal when they have the same elements, two maps when they give each key equal values, and two
bags when they give each element the same multiplicity.
-/

namespace Inox.Bags
open Inox.Semantics

open Classical in
/-- Whether two values are equal in the program, with some fuel. -/
noncomputable def veq (O : Oracle) (P : Program) (a b : Value) : Bool :=
  decide (∃ fuel, O.value_eq P fuel a b = .Ok true)

section
variable {O : Oracle} {P : Program} {K : Value → Prop} {E : Value → Value → Bool}

theorem Ends.result {α : Type} {f : Int → Result α} {r r' : α} (h : Ends f r) (e : r = r') :
    Ends f r' := e ▸ h

open Classical in
/-- Whether a computation that has its result from some fuel on has `true`. -/
theorem Ends.exists_true {f : Int → Result Bool} {r : Bool} (h : Ends f r) :
    decide (∃ n, f n = .Ok true) = r := by
  cases r
  · simp only [decide_eq_false_iff_not, not_exists]
    exact fun n e => by simpa using h.ok e
  · obtain ⟨N, hN⟩ := h.ev
    simpa using ⟨N, hN N (Int.le_refl _)⟩

/-- `veq` is the result that the comparison has from some fuel on. -/
theorem veq_of_ends {a b : Value} {r : Bool} (h : Ends (fun fuel => O.value_eq P fuel a b) r) :
    veq O P a b = r := h.exists_true

theorem KeyEq.veq_eq (hE : KeyEq O P K E) {a b : Value} (ha : K a) (hb : K b) : veq O P a b = E a b :=
  veq_of_ends (hE.eq a b ha hb)

open Classical in
/-- An equality of the program that decides an equivalence. -/
theorem KeyEq.of (r : Value → Value → Prop)
    (h : ∀ a b, K a → K b → Ends (fun fuel => O.value_eq P fuel a b) (decide (r a b)))
    (refl : ∀ a, K a → r a a) (symm : ∀ a b, K a → K b → r a b → r b a)
    (trans : ∀ a b c, K a → K b → K c → r a b → r b c → r a c) : KeyEq O P K (veq O P) := by
  have e : ∀ {a b}, K a → K b → (veq O P a b = true ↔ r a b) := fun {a b} ha hb => by
    simp only [veq, decide_eq_true_eq]
    constructor
    · rintro ⟨n, hn⟩
      simpa using ((h a b ha hb).ok hn).symm
    · intro hr
      obtain ⟨N, hN⟩ := (h a b ha hb).ev
      exact ⟨N, by simpa [hr] using hN N (Int.le_refl _)⟩
  exact {
    eq := fun a b ha hb => (h a b ha hb).result (by rw [Bool.eq_iff_iff, e ha hb, decide_eq_true_eq])
    refl := fun a ha => (e ha ha).2 (refl a ha)
    symm := fun a b ha hb hab => (e hb ha).2 (symm a b ha hb ((e ha hb).1 hab))
    trans := fun a b c ha hb hc hab hbc =>
      (e ha hc).2 (trans a b c ha hb hc ((e ha hb).1 hab) ((e hb hc).1 hbc)) }

open Classical in
/-- `KeyEq.of`, for an equality that never runs out of fuel. -/
theorem KeyEq.ofFuel (r : Value → Value → Prop)
    (h : ∀ fuel a b, K a → K b → O.value_eq P fuel a b = .Ok (decide (r a b)))
    (refl : ∀ a, K a → r a a) (symm : ∀ a b, K a → K b → r a b → r b a)
    (trans : ∀ a b c, K a → K b → K c → r a b → r b c → r a c) : KeyEq O P K (veq O P) :=
  .of r (fun a b ha hb => .const fun fuel => h fuel a b ha hb) refl symm trans

/-- Any equality that the program decides as an equivalence is `veq`. -/
theorem KeyEq.veq (hE : KeyEq O P K E) : KeyEq O P K (veq O P) :=
  .of (fun a b => E a b = true) (fun a b ha hb => (hE.eq a b ha hb).result (by simp))
    hE.refl hE.symm hE.trans

theorem KeyEq.sub {K' : Value → Prop} (hE : KeyEq O P K E) (h : ∀ v, K' v → K v) :
    KeyEq O P K' E where
  eq a b ha hb := hE.eq a b (h a ha) (h b hb)
  refl a ha := hE.refl a (h a ha)
  symm a b ha hb := hE.symm a b (h a ha) (h b hb)
  trans a b c ha hb hc := hE.trans a b c (h a ha) (h b hb) (h c hc)

variable (hO : O.Sound) (hE : KeyEq O P K E)
include hO hE

/-! ## Sets -/

/-- Two sets are equal when each has the elements of the other. -/
theorem set_value_ends_all {xs ys : List Value} (hx : ∀ x ∈ xs, K x) (hy : ∀ y ∈ ys, K y) (t u : Ty) :
    Ends (fun fuel => O.value_eq P fuel (.SetV t xs) (.SetV u ys))
      ((xs.all fun x => ys.any (E · x)) && (ys.all fun y => xs.any (E · y))) := by
  refine (Ends.bind (subset_ends hO hE hy hx) (g := fun a fuel =>
    if _h : a = true then O.subset P fuel ys xs else .Ok false) ?_).congr fun fuel => by
      rw [hO.value_eq]; cases h : O.subset P fuel xs ys <;> simp [h]
  cases c : (xs.all fun x => ys.any (E · x))
  · exact .const fun _ => by simp
  · exact (subset_ends hO hE hx hy).result (by simp)

open Classical in
/-- Two sets are equal when they have the same elements. -/
theorem set_value_ends {xs ys : List Value} (hx : ∀ x ∈ xs, K x) (hy : ∀ y ∈ ys, K y) (t u : Ty) :
    Ends (fun fuel => O.value_eq P fuel (.SetV t xs) (.SetV u ys))
      (decide (∀ w, K w → xs.any (E · w) = ys.any (E · w))) := by
  have half : ∀ {xs ys : List Value}, (∀ x ∈ xs, K x) → (∀ y ∈ ys, K y) →
      ((xs.all fun x => ys.any (E · x)) = true ↔
        ∀ w, K w → xs.any (E · w) = true → ys.any (E · w) = true) := by
    intro xs ys hx hy
    simp only [List.all_eq_true, List.any_eq_true]
    constructor
    · rintro h w hw ⟨x, hm, e⟩
      obtain ⟨y, hm', e'⟩ := h x hm
      exact ⟨y, hm', hE.trans y x w (hy y hm') (hx x hm) hw e' e⟩
    · exact fun h x hm => h x (hx x hm) ⟨x, hm, hE.refl x (hx x hm)⟩
  have key : (∀ w, K w → xs.any (E · w) = ys.any (E · w)) ↔
      (xs.all fun x => ys.any (E · x)) = true ∧ (ys.all fun y => xs.any (E · y)) = true := by
    rw [half hx hy, half hy hx]
    constructor
    · exact fun h => ⟨fun w hw e => h w hw ▸ e, fun w hw e => (h w hw).symm ▸ e⟩
    · exact fun h w hw => Bool.eq_iff_iff.2 ⟨h.1 w hw, h.2 w hw⟩
  refine (set_value_ends_all hO hE hx hy t u).result ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, key, Bool.and_eq_true]

omit hO in
theorem any_congr {xs : List Value} (hx : ∀ x ∈ xs, K x) {v w : Value} (hv : K v) (hw : K w)
    (h : E v w = true) : xs.any (E · v) = xs.any (E · w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [ih fun y hy => hx y (by simp [hy]), keyEq_iff hE hv hw (hx x (by simp)) h]

/-! ## Maps -/

end

/-- The key of an entry. -/
def ekey : MapEntry → Value
  | .MapEntry k _ => k

/-- The value of a key in the entries of a map with the default `d`. -/
def mget (E : Value → Value → Bool) : List MapEntry → Value → Value → Value
  | [], _, d => d
  | .MapEntry x v :: rest, k, d => if E x k = true then v else mget E rest k d

section
variable {O : Oracle} {P : Program} {K K' : Value → Prop} {E E' : Value → Value → Bool}
  (hO : O.Sound) (hE : KeyEq O P K E) (hE' : KeyEq O P K' E')

/-- The keys and the values of the entries are of `K` and `K'`. -/
def EntriesOf (K K' : Value → Prop) (xs : List MapEntry) : Prop :=
  ∀ k v, MapEntry.MapEntry k v ∈ xs → K k ∧ K' v

theorem EntriesOf.tail {e : MapEntry} {xs : List MapEntry} (h : EntriesOf K K' (e :: xs)) :
    EntriesOf K K' xs := fun k v hm => h k v (List.mem_cons_of_mem _ hm)

theorem mget_of {k d : Value} (hd : K' d) : ∀ {xs : List MapEntry}, EntriesOf K K' xs →
    K' (mget E xs k d)
  | [], _ => hd
  | .MapEntry x v :: xs, h => by
    simp only [mget]
    split
    · exact (h x v (by simp)).2
    · exact mget_of hd h.tail

include hO hE in
theorem map_get_ends {k d : Value} (hk : K k) : ∀ {xs : List MapEntry}, EntriesOf K K' xs →
    Ends (fun fuel => O.map_get P fuel xs k d) (mget E xs k d)
  | [], _ => .const fun _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: xs, h => by
    refine (Ends.bind (hE.eq x k (h x v (by simp)).1 hk) (g := fun a fuel =>
      if _h : a = true then .Ok v else O.map_get P fuel xs k d) ?_).congr fun fuel => by
        rw [hO.map_get]; cases h : O.value_eq P fuel x k <;> simp [h]
    cases c : E x k
    · simpa [mget, c] using map_get_ends hk h.tail
    · exact .const fun _ => by simp [mget, c]

include hE in
theorem mget_congr {k l d : Value} (hk : K k) (hl : K l) (h : E k l = true) :
    ∀ {xs : List MapEntry}, EntriesOf K K' xs → mget E xs k d = mget E xs l d
  | [], _ => rfl
  | .MapEntry x v :: xs, hx => by
    simp only [mget, keyEq_iff hE hk hl (hx x v (by simp)).1 h, mget_congr hk hl h hx.tail]

theorem mget_default {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → E x k = false) → mget E xs k d = d
  | [], _ => rfl
  | .MapEntry x v :: xs, h => by
    simp only [mget, h x v (by simp), Bool.false_eq_true, ite_false]
    exact mget_default fun y w hm => h y w (by simp [hm])

include hO hE hE' in
theorem same_entries_ends {d u : Value} (hd : K' d) (hu : K' u) {xs ys : List MapEntry}
    (hx : EntriesOf K K' xs) (hy : EntriesOf K K' ys) : ∀ {ks : List MapEntry}, EntriesOf K K' ks →
      Ends (fun fuel => O.same_entries P fuel ks xs d ys u) (ks.all fun e =>
        E' (mget E xs (ekey e) d) (mget E ys (ekey e) u))
  | [], _ => .const fun _ => by rw [hO.same_entries]; rfl
  | .MapEntry k v :: ks, h => by
    have hk := (h k v (by simp)).1
    have ih := same_entries_ends hd hu hx hy h.tail
    have e3 := hE'.eq _ _ (mget_of (k := k) (E := E) hd hx) (mget_of (k := k) (E := E) hu hy)
    have ha := map_get_ends hO hE (K' := K') (d := d) hk hx
    have hb := map_get_ends hO hE (K' := K') (d := u) hk hy
    refine ⟨fun fuel => ?_, ?_⟩
    · rw [hO.same_entries]
      rcases ha.le fuel with e | e <;> simp only [e]
      · exact .inl trivial
      rcases hb.le fuel with e | e <;> simp only [e]
      · exact .inl trivial
      rcases e3.le fuel with e | e <;> simp only [e]
      · exact .inl trivial
      rcases ih.le fuel with e | e <;> simp only [e]
      · exact .inl trivial
      · simp [ekey]
    · obtain ⟨N1, h1⟩ := ha.ev
      obtain ⟨N2, h2⟩ := hb.ev
      obtain ⟨N3, h3⟩ := e3.ev
      obtain ⟨N4, h4⟩ := ih.ev
      refine ⟨max (max N1 N2) (max N3 N4), fun m hm => ?_⟩
      simp only []
      rw [hO.same_entries]
      simp only [h1 m (by omega), h2 m (by omega), h3 m (by omega), h4 m (by omega), List.all_cons,
        ekey]

include hO hE in
/-- The count of the distinct keys of entries has a result. -/
theorem distinct_keys_ends : ∀ {es : List MapEntry} {acc : List Value}, EntriesOf K K' es →
    (∀ x ∈ acc, K x) → ∃ r, Ends (fun fuel => distinct_keys O P fuel acc es) r
  | [], _, _, _ => ⟨0, .const fun _ => by rw [distinct_keys]⟩
  | .MapEntry k v :: es, acc, h, ha => by
    have hk := (h k v (by simp)).1
    have h1 := contains_ends hO hE hk ha
    cases hb : acc.any (E · k)
    · obtain ⟨r, hr⟩ := distinct_keys_ends (es := es) (acc := k :: acc) h.tail
        fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hk) (ha x)
      rw [hb] at h1
      refine ⟨r + 1, fun n => ?_, ?_⟩
      · rw [distinct_keys]
        rcases h1.le n with e | e <;> simp only [e]
        · exact .inl trivial
        rcases hr.le n with e | e <;> simp [e]
      · obtain ⟨N1, a1⟩ := h1.ev
        obtain ⟨N2, a2⟩ := hr.ev
        refine ⟨max N1 N2, fun m hm => ?_⟩
        simp only []
        rw [distinct_keys]
        simp [a1 m (by omega), a2 m (by omega)]
    · obtain ⟨r, hr⟩ := distinct_keys_ends (es := es) (acc := acc) h.tail ha
      rw [hb] at h1
      refine ⟨r, fun n => ?_, ?_⟩
      · rw [distinct_keys]
        rcases h1.le n with e | e <;> simp only [e]
        · exact .inl trivial
        simpa using hr.le n
      · obtain ⟨N1, a1⟩ := h1.ev
        obtain ⟨N2, a2⟩ := hr.ev
        refine ⟨max N1 N2, fun m hm => ?_⟩
        simp only []
        rw [distinct_keys]
        simp [a1 m (by omega), a2 m (by omega)]

open Classical in
/-- Whether the keys of two maps cover the type `t`, with some fuel. -/
noncomputable def covers (O : Oracle) (P : Program) (t : Ty) (xs ys : List MapEntry) : Bool :=
  decide (∃ fuel, keys_cover O P fuel t xs ys = .Ok true)

theorem entriesOf_append {xs ys : List MapEntry} (hx : EntriesOf K K' xs) (hy : EntriesOf K K' ys) :
    EntriesOf K K' (append_entries xs ys) := fun k v hm =>
  (mem_append_entries.1 hm).elim (hx k v) (hy k v)

include hO hE in
theorem keys_cover_ends {xs ys : List MapEntry} (hx : EntriesOf K K' xs) (hy : EntriesOf K K' ys)
    (t : Ty) : Ends (fun fuel => keys_cover O P fuel t xs ys) (covers O P t xs ys) := by
  suffices h : ∃ r, Ends (fun fuel => keys_cover O P fuel t xs ys) r by
    obtain ⟨r, hr⟩ := h
    exact hr.result hr.exists_true.symm
  obtain ⟨r, hr⟩ := distinct_keys_ends hO hE (entriesOf_append hx hy) (acc := []) fun _ h => by cases h
  cases P with
  | Program fs cs ss is fe ft =>
  cases hc : bounded_count ss cs 1 (erase t) with
  | none => exact ⟨false, .const fun _ => by simp only [keys_cover, hc]⟩
  | some c =>
    cases hc2 : bounded_count ss cs (r + 1) (erase t) with
    | none =>
      refine ⟨false, fun n => ?_, ?_⟩
      · rcases hr.le n with e | e <;> simp [keys_cover, hc, e, hc2]
      · obtain ⟨N, hN⟩ := hr.ev
        exact ⟨N, fun m hm => by have := hN m hm; simp only [] at this; simp [keys_cover, hc, this, hc2]⟩
    | some c2 =>
      refine ⟨decide (c2 ≤ r), fun n => ?_, ?_⟩
      · rcases hr.le n with e | e <;> simp [keys_cover, hc, e, hc2]
      · obtain ⟨N, hN⟩ := hr.ev
        exact ⟨N, fun m hm => by have := hN m hm; simp only [] at this; simp [keys_cover, hc, this, hc2]⟩

include hO hE hE' in
/-- Two maps are equal when their defaults are equal, or their keys cover the type of the keys, and they
give each key of each equal values. -/
theorem map_value_ends_all {xs ys : List MapEntry} {d u : Value} (hd : K' d) (hu : K' u)
    (hx : EntriesOf K K' xs) (hy : EntriesOf K K' ys) (t t' s s' : Ty) :
    Ends (fun fuel => O.value_eq P fuel (.MapV t t' xs d) (.MapV s s' ys u))
      ((E' d u || covers O P t xs ys) &&
        ((xs.all fun e => E' (mget E xs (ekey e) d) (mget E ys (ekey e) u)) &&
          (ys.all fun e => E' (mget E xs (ekey e) d) (mget E ys (ekey e) u)))) := by
  have e1 := hE'.eq d u hd hu
  have e0 := keys_cover_ends hO hE hx hy t
  have e2 := same_entries_ends hO hE hE' hd hu hx hy hx
  have e3 := same_entries_ends hO hE hE' hd hu hx hy hy
  generalize (xs.all fun e => E' (mget E xs (ekey e) d) (mget E ys (ekey e) u)) = A at e2
  generalize (ys.all fun e => E' (mget E xs (ekey e) d) (mget E ys (ekey e) u)) = B at e3
  generalize covers O P t xs ys = C at e0
  generalize E' d u = D at e1
  refine ⟨fun fuel => ?_, ?_⟩
  · rw [hO.value_eq]
    rcases e1.le fuel with e | e <;> simp only [e]
    · exact .inl trivial
    cases D
    · rcases e0.le fuel with e | e <;> simp only [Bool.false_eq_true, dite_false, e]
      · exact .inl trivial
      cases C
      · simp
      · rcases e2.le fuel with e | e <;> simp only [dite_true, e]
        · exact .inl trivial
        cases A
        · simp
        · simpa using e3.le fuel
    · rcases e2.le fuel with e | e <;> simp only [dite_true, e]
      · exact .inl trivial
      cases A
      · simp
      · simpa using e3.le fuel
  · obtain ⟨N0, h0⟩ := e0.ev
    obtain ⟨N1, h1⟩ := e1.ev
    obtain ⟨N2, h2⟩ := e2.ev
    obtain ⟨N3, h3⟩ := e3.ev
    refine ⟨max (max N0 N1) (max N2 N3), fun m hm => ?_⟩
    simp only []
    rw [hO.value_eq]
    simp only [h0 m (by omega), h1 m (by omega), h2 m (by omega), h3 m (by omega)]
    cases D <;> cases C <;> cases A <;> simp
end

section
variable {O : Oracle} {P : Program} {K K' : Value → Prop} {E : Value → Value → Bool}
  (hO : O.Sound) (hE : KeyEq O P K E)

/-! ### Maps whose keys may cover their type, as `Inox.Quotient.MapCount` compares them -/

theorem mget_mapGetB {k d : Value} : ∀ xs : List MapEntry, mget E xs k d = Inox.Quotient.mapGetB E k d xs
  | [] => rfl
  | .MapEntry x v :: xs => by simp only [mget, Inox.Quotient.mapGetB, mget_mapGetB xs]

theorem all_sameEntriesB {xs ys : List MapEntry} {d u : Value} : ∀ zs : List MapEntry,
    (zs.all fun e => E (mget E xs (ekey e) d) (mget E ys (ekey e) u)) =
      Inox.Quotient.sameEntriesB E xs d ys u zs
  | [] => rfl
  | .MapEntry k w :: zs => by
    rw [List.all_cons, all_sameEntriesB zs]
    simp only [ekey, Inox.Quotient.sameEntriesB, mget_mapGetB]

include hO hE in
/-- The count of the distinct keys of entries is the number of classes of their keys that `acc` has
none of. -/
theorem distinct_keys_reps : ∀ {es : List MapEntry} {acc : List Value}, EntriesOf K K' es →
    (∀ x ∈ acc, K x) →
      Ends (fun fuel => distinct_keys O P fuel acc es) ((Inox.Quotient.reps E acc (map_keys es)).length : Int)
  | [], _, _, _ => .const fun _ => by rw [distinct_keys]; simp [map_keys, Inox.Quotient.reps]
  | .MapEntry k v :: es, acc, h, ha => by
    have hk := (h k v (by simp)).1
    have h1 := contains_ends hO hE hk ha
    simp only [map_keys, Inox.Quotient.reps]
    cases hb : acc.any (E · k)
    · have hr := distinct_keys_reps (es := es) (acc := k :: acc) h.tail
        fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hk) (ha x)
      rw [hb] at h1
      simp only [Bool.false_eq_true, ite_false, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int]
      refine ⟨fun n => ?_, ?_⟩
      · rw [distinct_keys]
        rcases h1.le n with e | e <;> simp only [e]
        · exact .inl trivial
        rcases hr.le n with e | e <;> simp [e]
      · obtain ⟨N1, a1⟩ := h1.ev
        obtain ⟨N2, a2⟩ := hr.ev
        refine ⟨max N1 N2, fun m hm => ?_⟩
        simp only []
        rw [distinct_keys]
        simp [a1 m (by omega), a2 m (by omega)]
    · have hr := distinct_keys_reps (es := es) (acc := acc) h.tail ha
      rw [hb] at h1
      simp only [ite_true]
      refine ⟨fun n => ?_, ?_⟩
      · rw [distinct_keys]
        rcases h1.le n with e | e <;> simp only [e]
        · exact .inl trivial
        simpa using hr.le n
      · obtain ⟨N1, a1⟩ := h1.ev
        obtain ⟨N2, a2⟩ := hr.ev
        refine ⟨max N1 N2, fun m hm => ?_⟩
        simp only []
        rw [distinct_keys]
        simp [a1 m (by omega), a2 m (by omega)]

theorem append_entries_eq : ∀ xs ys : List MapEntry, append_entries xs ys = xs ++ ys
  | [], _ => by rw [append_entries]; rfl
  | x :: xs, ys => by rw [append_entries, append_entries_eq xs ys]; rfl

/-- The keys of maps never cover a type that the program counts as infinite. -/
theorem covers_inf {t : Ty} (h : keysInf P t = true) (xs ys : List MapEntry) : covers O P t xs ys = false := by
  simp [covers, keys_cover_keysInf h]

/-- The program counts the values of `t` as `n`, capped at the bound it is asked for. -/
def CountN (P : Program) (t : Ty) (n : Int) : Prop :=
  match P with
  | .Program _ cs ss _ _ _ => ∀ c, 0 < c → bounded_count ss cs c (erase t) = some (Semantics.min n c)

include hO hE in
/-- The keys of two maps cover a type that the program counts as `n` values when they have at least
`n` classes. -/
theorem covers_count {xs ys : List MapEntry} (hx : EntriesOf K K' xs) (hy : EntriesOf K K' ys) {t : Ty}
    {n : Int} (hc : CountN P t n) :
    covers O P t xs ys = decide (n ≤ Inox.Quotient.countB E (xs ++ ys)) := by
  have hd := distinct_keys_reps (K' := K') hO hE (entriesOf_append hx hy) (acc := []) fun _ h => by cases h
  rw [append_entries_eq] at hd
  show covers O P t xs ys = decide (n ≤ ((Inox.Quotient.reps E [] (map_keys (xs ++ ys))).length : Int))
  have hr0 : (0 : Int) ≤ ((Inox.Quotient.reps E [] (map_keys (xs ++ ys))).length : Int) := by omega
  generalize ((Inox.Quotient.reps E [] (map_keys (xs ++ ys))).length : Int) = r at hd hr0
  have key : Ends (fun fuel => keys_cover O P fuel t xs ys) (decide (n ≤ r)) := by
    cases P with
    | Program fs cs ss is fe ft =>
    simp only [CountN] at hc
    have c1 := hc 1 (by omega)
    have c2 := hc (r + 1) (by omega)
    have dm : decide (Semantics.min n (r + 1) ≤ r) = decide (n ≤ r) := by
      simp only [Semantics.min]; split <;> simp; omega
    refine ⟨fun m => ?_, ?_⟩
    · rcases hd.le m with e | e <;> simp [keys_cover, c1, e, append_entries_eq, c2, dm]
    · obtain ⟨N, hN⟩ := hd.ev
      exact ⟨N, fun m hm => by
        have := hN m hm; simp only [] at this
        simp [keys_cover, c1, this, append_entries_eq, c2, dm]⟩
  exact key.exists_true
end

section
variable {O : Oracle} {P : Program} {K K' : Value → Prop} {E E' : Value → Value → Bool}
  {fuel : Int} (hO : O.Sound) (hE : KeyEq O P K E) (hT : KeyAll O P K E) (hE' : KeyEq O P K' E')
  (hT' : KeyAll O P K' E')

/-! ### Comparisons with any fuel, where the elements are compared with any fuel -/

include hO hT in
theorem contains_eq {v : Value} (hv : K v) : ∀ {xs : List Value}, (∀ x ∈ xs, K x) →
    O.set_contains P fuel xs v = .Ok (xs.any (E · v))
  | [], _ => by rw [hO.set_contains]; rfl
  | x :: xs, h => by
    rw [hO.set_contains]
    simp only [hT fuel x v (h x (by simp)) hv, contains_eq hv (xs := xs) (fun y hy => h y (by simp [hy])),
      List.any_cons]
    cases E x v <;> simp

include hO hT in
theorem subset_eq {ys : List Value} (hy : ∀ y ∈ ys, K y) : ∀ {xs : List Value}, (∀ x ∈ xs, K x) →
    O.subset P fuel xs ys = .Ok (xs.all fun x => ys.any (E · x))
  | [], _ => by rw [hO.subset]; rfl
  | x :: xs, h => by
    rw [hO.subset]
    simp only [contains_eq hO hT (h x (by simp)) hy, subset_eq hy (xs := xs) (fun y hy => h y (by simp [hy])),
      List.all_cons]
    cases ys.any (E · x) <;> simp

open Classical in
include hO hE hT in
/-- `set_value_ends`, where the elements are compared with any fuel. -/
theorem set_value_eq {xs ys : List Value} (hx : ∀ x ∈ xs, K x) (hy : ∀ y ∈ ys, K y) (t u : Ty) :
    O.value_eq P fuel (.SetV t xs) (.SetV u ys) =
      .Ok (decide (∀ w, K w → xs.any (E · w) = ys.any (E · w))) := by
  rw [hO.value_eq]
  simp only [subset_eq hO hT hy hx, subset_eq hO hT hx hy]
  have half : ∀ {xs ys : List Value}, (∀ x ∈ xs, K x) → (∀ y ∈ ys, K y) →
      ((xs.all fun x => ys.any (E · x)) = true ↔
        ∀ w, K w → xs.any (E · w) = true → ys.any (E · w) = true) := by
    intro xs ys hx hy
    simp only [List.all_eq_true, List.any_eq_true]
    constructor
    · rintro h w hw ⟨x, hm, e⟩
      obtain ⟨y, hm', e'⟩ := h x hm
      exact ⟨y, hm', hE.trans y x w (hy y hm') (hx x hm) hw e' e⟩
    · exact fun h x hm => h x (hx x hm) ⟨x, hm, hE.refl x (hx x hm)⟩
  have key : (∀ w, K w → xs.any (E · w) = ys.any (E · w)) ↔
      (xs.all fun x => ys.any (E · x)) = true ∧ (ys.all fun y => xs.any (E · y)) = true := by
    rw [half hx hy, half hy hx]
    constructor
    · exact fun h => ⟨fun w hw e => h w hw ▸ e, fun w hw e => (h w hw).symm ▸ e⟩
    · exact fun h w hw => Bool.eq_iff_iff.2 ⟨h.1 w hw, h.2 w hw⟩
  simp only [key]
  generalize (xs.all fun x => ys.any (E · x)) = a, (ys.all fun y => xs.any (E · y)) = b
  cases a <;> cases b <;> simp

include hO hT in
theorem map_get_eq {k d : Value} (hk : K k) : ∀ {xs : List MapEntry}, EntriesOf K K' xs →
    O.map_get P fuel xs k d = .Ok (mget E xs k d)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: xs, h => by
    rw [hO.map_get]
    simp only [hT fuel x k (h x v (by simp)).1 hk, map_get_eq hk h.tail, mget]
    cases E x k <;> simp

include hO hT hT' in
theorem same_entries_eq {d u : Value} (hd : K' d) (hu : K' u) {xs ys : List MapEntry}
    (hx : EntriesOf K K' xs) (hy : EntriesOf K K' ys) : ∀ {ks : List MapEntry}, EntriesOf K K' ks →
      O.same_entries P fuel ks xs d ys u = .Ok (ks.all fun e =>
        E' (mget E xs (ekey e) d) (mget E ys (ekey e) u))
  | [], _ => by rw [hO.same_entries]; rfl
  | .MapEntry k v :: ks, h => by
    have hk := (h k v (by simp)).1
    rw [hO.same_entries]
    simp only [map_get_eq hO hT hk hx, map_get_eq hO hT hk hy,
      hT' fuel _ _ (mget_of hd hx) (mget_of hu hy), same_entries_eq hd hu hx hy h.tail,
      List.all_cons, ekey]

include hO hT in
theorem distinct_keys_eq : ∀ {es : List MapEntry} {acc : List Value}, EntriesOf K K' es →
    (∀ x ∈ acc, K x) → ∃ r, distinct_keys O P fuel acc es = .Ok r
  | [], _, _, _ => ⟨0, by rw [distinct_keys]⟩
  | .MapEntry k v :: es, acc, h, ha => by
    have hk := (h k v (by simp)).1
    rw [distinct_keys, contains_eq hO hT hk ha]
    cases acc.any (E · k)
    · obtain ⟨r, hr⟩ := distinct_keys_eq (es := es) (acc := k :: acc) h.tail
        fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hk) (ha x)
      exact ⟨r + 1, by simp [hr]⟩
    · obtain ⟨r, hr⟩ := distinct_keys_eq (es := es) (acc := acc) h.tail ha
      exact ⟨r, by simp [hr]⟩

include hO hT in
theorem keys_cover_total {xs ys : List MapEntry} (hx : EntriesOf K K' xs) (hy : EntriesOf K K' ys)
    (t : Ty) : ∃ r, keys_cover O P fuel t xs ys = .Ok r := by
  obtain ⟨r, hr⟩ := distinct_keys_eq hO hT (fuel := fuel) (entriesOf_append hx hy) (acc := [])
    fun _ h => by cases h
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keys_cover, hr]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

include hO hT hT' in
/-- Maps have a comparison with any fuel, where the keys and the values are compared with any fuel. -/
theorem map_value_eq {xs ys : List MapEntry} {d u : Value} (hd : K' d) (hu : K' u)
    (hx : EntriesOf K K' xs) (hy : EntriesOf K K' ys) (t t' s s' : Ty) :
    ∃ r, O.value_eq P fuel (.MapV t t' xs d) (.MapV s s' ys u) = .Ok r := by
  obtain ⟨c, hc⟩ := keys_cover_total (fuel := fuel) hO hT hx hy t
  rw [hO.value_eq]
  simp only [hT' fuel d u hd hu, hc, same_entries_eq hO hT hT' hd hu hx hy hx,
    same_entries_eq hO hT hT' hd hu hx hy hy]
  generalize (xs.all fun e => E' (mget E xs (ekey e) d) (mget E ys (ekey e) u)) = A
  cases E' d u <;> cases c <;> cases A <;> simp
end

end Inox.Bags

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- The values of a sort with an equality that relate are compared by an equivalence. -/
theorem QuotEqs.keyEq (hO : O.Sound) {D : Kind → Value → Value → Prop} (hq : QuotEqs O Ps P S D)
    {s : Id} (hs : S.eqs s ≠ none) : KeyEq O Ps (Dom (D (.adt s))) (veq O Ps) := by
  have mono : ∀ a b n m, n ≤ m → Inox.Bridge.Le (O.value_eq Ps n a b) (O.value_eq Ps m a b) :=
    fun a b _ _ h => Inox.Bridge.value_eq_mono_all hO h a b
  have ends : ∀ a b, Dom (D (.adt s)) a → Dom (D (.adt s)) b →
      Ends (fun fuel => O.value_eq Ps fuel a b) (veq O Ps a b) := fun a b ⟨a', ha⟩ ⟨b', hb⟩ =>
    let ⟨_, hr⟩ := hq.total s hs a a' b b' ha hb
    let e := Ends.of_mono (mono a b) hr
    e.result (veq_of_ends e).symm
  have ev : ∀ a b, Dom (D (.adt s)) a → Dom (D (.adt s)) b → veq O Ps a b = true →
      Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) true := fun a b ha hb h =>
    (h ▸ ends a b ha hb).ev
  exact {
    eq := ends
    refl := fun a ⟨a', ha⟩ => veq_of_ends (Ends.of_mono (mono a a) (hq.refl s hs a a' ha))
    symm := fun a b ⟨a', ha⟩ ⟨b', hb⟩ h => veq_of_ends (Ends.of_mono (mono b a)
      (hq.symm s hs a a' b b' ha hb (ev a b ⟨_, ha⟩ ⟨_, hb⟩ h)))
    trans := fun a b c ⟨a', ha⟩ ⟨b', hb⟩ ⟨c', hc⟩ h h' => veq_of_ends (Ends.of_mono (mono a c)
      (hq.trans s hs a a' b b' c c' ha hb hc (ev a b ⟨_, ha⟩ ⟨_, hb⟩ h)
        (ev b c ⟨_, hb⟩ ⟨_, hc⟩ h'))) }

theorem Each.left {R : α → α → Prop} {xs xs' : List α} (h : Each R xs xs') :
    ∀ x ∈ xs, ∃ x' ∈ xs', R x x' := by
  induction h with
  | nil => intro _ h; cases h
  | @cons a a' xs xs' h _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a', by simp, h⟩
    · obtain ⟨x', h1, h2⟩ := ih x hx
      exact ⟨x', by simp [h1], h2⟩

open Classical in
theorem prim_value_eq (hO : O.Sound) {c : Inox.Prim.PrimC} {a b : Value} (ha : c.has a = true)
    (hb : c.has b = true) {fuel : Int} : O.value_eq Ps fuel a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases c <;> cases a <;> simp only [Inox.Prim.PrimC.has, Bool.false_eq_true] at ha <;>
    cases b <;> simp only [Inox.Prim.PrimC.has, Bool.false_eq_true] at hb <;> simp

theorem _root_.Inox.Bags.KeyEq.equivOn {P : Program} {K : Value → Prop} {E : Value → Value → Bool} (h : KeyEq O P K E) :
    Inox.Quotient.EquivOn K E where
  refl := h.refl
  symm x y hx hy := Bool.eq_iff_iff.2 ⟨h.symm x y hx hy, h.symm y x hy hx⟩
  eucl x y z hx hy hz hxy := Bool.eq_iff_iff.2 ⟨fun hxz => h.trans y x z hy hx hz (h.symm x y hx hy hxy) hxz,
    fun hyz => h.trans x y z hx hy hz hxy hyz⟩

/-- A type of keys of a kind is counted as infinite, or as `n` values, no fewer than the values of the
kind that are pairwise not equal. -/
theorem keyCount (hKM : KeyMaps O Ps P N R E T0 S) {k : Kind} (hk : Fo S k) {t : Ty}
    (ht : S.keyTy (fun i T => T = T0 i) k (erase t)) :
    keysInf Ps t = true ∨ ∃ n, CountN Ps t n ∧
      Inox.Quotient.Bound (Dom (Rel O P N R E T0 S k)) (veq O Ps) (some n) := by
  obtain ⟨_, h⟩ := hKM k hk _ _ ht ht
  rcases h with h | h
  · exact .inl (by rwa [keysInf_erase (erase_erase t)] at h)
  · right
    cases Ps with
    | Program fs cs ss is fe ft =>
    obtain ⟨n, hc, hb⟩ := h
    refine ⟨n, fun c hc0 => by simpa only [erase_erase] using hc c hc0, fun n' e L hL hp => ?_⟩
    cases e
    exact hb L hL (hp.imp fun h => by simpa [veq] using h)

/-- Two types of keys of a kind are counted alike. -/
theorem keyCount_same (hKM : KeyMaps O Ps P N R E T0 S) {k : Kind} (hk : Fo S k) {t s : Ty}
    (ht : S.keyTy (fun i T => T = T0 i) k (erase t)) (hs : S.keyTy (fun i T => T = T0 i) k (erase s)) :
    keysInf Ps t = keysInf Ps s ∧ ∀ n, CountN Ps t n → CountN Ps s n := by
  obtain ⟨hsc, _⟩ := hKM k hk _ _ ht hs
  cases Ps with
  | Program fs cs ss is fe ft =>
  simp only [sameCount, erase_erase] at hsc
  exact ⟨by simp only [keysInf, hsc], fun n h c hc => by rw [← hsc]; exact h c hc⟩

open Classical in
/-- `rel_keyEq`, for values of a size below `n`. -/
theorem rel_keyEq_size (hO : O.Sound) (hR : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (R i)) (E i))
    (hq : QuotEqs O Ps P S (Rel O P N R E T0 S)) (hKM : KeyMaps O Ps P N R E T0 S)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps) {A : Id → Bool} (hA : S.fo A) :
    ∀ (n : Nat) (k : Kind), foKind A k = true → elemsFo S.foElem k = true →
      KeyEq O Ps (fun v => (∃ v', Rel O P N R E T0 S k v v') ∧ sizeOf v < n) (veq O Ps) := by
  -- values of constructors, whose fields are of a kind given by the constructor
  have ctors : ∀ {n : Nat} {C : Id → Option (List Kind)} {J : Value → Prop},
      (∀ c ks, C c = some ks → sort_equality Ps c = none ∧ KeyEq O Ps (fun v =>
        (∃ v', Rel O P N R E T0 S (.tuple ks) v v') ∧ sizeOf v < n) (veq O Ps)) →
      (∀ v, J v → ∃ c ks tps vs, v = .ADTV c tps vs ∧ C c = some ks ∧
        (∃ v', Rel O P N R E T0 S (.tuple ks) (.TupleV vs) v') ∧ sizeOf (Value.TupleV vs) < n) →
      KeyEq O Ps J (veq O Ps) := by
    intro n C J hC hJ
    refine .of (fun
      | .ADTV c _ vs, .ADTV d _ ws => c = d ∧ veq O Ps (.TupleV vs) (.TupleV ws) = true
      | _, _ => False) ?_ ?_ ?_ ?_
    · intro a b ha hb
      obtain ⟨c, ks, tps, vs, rfl, hc, hv⟩ := hJ a ha
      obtain ⟨d, ls, tps', ws, rfl, hd, hw⟩ := hJ b hb
      by_cases e : c = d
      · subst e
        cases hc.symm.trans hd
        refine ((hC c ks hc).2.eq _ _ hv hw).congr (fun fuel => ?_) |>.result (by simp)
        rw [hO.value_eq, hO.value_eq]
        simp [(hC c ks hc).1]
      · exact .const fun fuel => by rw [hO.value_eq]; simp [(hC c ks hc).1, e]
    · intro a ha
      obtain ⟨c, ks, tps, vs, rfl, hc, hv⟩ := hJ a ha
      exact ⟨rfl, (hC c ks hc).2.refl _ hv⟩
    · intro a b ha hb h
      obtain ⟨c, ks, tps, vs, rfl, hc, hv⟩ := hJ a ha
      obtain ⟨d, ls, tps', ws, rfl, hd, hw⟩ := hJ b hb
      obtain ⟨rfl, h⟩ := h
      cases hc.symm.trans hd
      exact ⟨rfl, (hC c ks hc).2.symm _ _ hv hw h⟩
    · intro a b c ha hb hc h h'
      obtain ⟨c1, ks, tps, vs, rfl, hc1, hv⟩ := hJ a ha
      obtain ⟨c2, ls, tps', ws, rfl, hc2, hw⟩ := hJ b hb
      obtain ⟨c3, ls', tps', us, rfl, hc3, hu⟩ := hJ c hc
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, h'⟩ := h'
      cases hc1.symm.trans hc2
      cases hc1.symm.trans hc3
      exact ⟨rfl, (hC _ ks hc1).2.trans _ _ _ hv hw hu h h'⟩
  -- values that are equal only to themselves
  have same : ∀ {J : Value → Prop}, (∀ fuel a b, J a → J b →
      O.value_eq Ps fuel a b = .Ok (decide (a = b))) → KeyEq O Ps J (veq O Ps) := fun h =>
    .ofFuel (· = ·) (fun fuel a b ha hb => by rw [h fuel a b ha hb]) (fun _ _ => rfl)
      (fun _ _ _ _ h => h.symm) fun _ _ _ _ _ _ h h' => h.trans h'
  intro n
  induction n with
  | zero =>
    intro k _ _
    exact .ofFuel (fun _ _ => False) (fun _ _ _ h => absurd h.2 (Nat.not_lt_zero _))
      (fun _ h => absurd h.2 (Nat.not_lt_zero _)) (fun _ _ h => absurd h.2 (Nat.not_lt_zero _))
      (fun _ _ _ h => absurd h.2 (Nat.not_lt_zero _))
  | succ n ih =>
  intro k hk hF
  cases k with
  | fn | prop => simp [foKind] at hk
  | param i =>
    exact .ofFuel (fun _ _ => False) (fun _ _ _ ⟨⟨_, h⟩, _⟩ => nomatch h) (fun _ ⟨⟨_, h⟩, _⟩ => nomatch h)
      (fun _ _ ⟨⟨_, h⟩, _⟩ => nomatch h) fun _ _ _ ⟨⟨_, h⟩, _⟩ => nomatch h
  | elem i => exact (hR i hF).veq.sub fun v ⟨⟨_, h⟩, _⟩ => by cases h with | elem _ _ _ h => exact ⟨_, h⟩
  | int =>
    refine same fun fuel a b ⟨⟨_, h⟩, _⟩ ⟨⟨_, h'⟩, _⟩ => ?_
    cases h; cases h'
    rw [hO.value_eq]
  | other a =>
    refine same fun fuel a b ⟨⟨_, h⟩, _⟩ ⟨⟨_, h'⟩, _⟩ => ?_
    cases h; cases h'
    rw [hO.value_eq]
  | bool =>
    refine same fun fuel a b ⟨⟨_, h⟩, _⟩ ⟨⟨_, h'⟩, _⟩ => ?_
    cases h; cases h'
    rw [hO.value_eq]
  | prim c =>
    refine same fun fuel a b ⟨⟨_, h⟩, _⟩ ⟨⟨_, h'⟩, _⟩ => ?_
    cases h with
    | prim _ _ h =>
    cases h' with
    | prim _ _ h' =>
    exact prim_value_eq hO h h'
  | bag i =>
    have inv : ∀ v, ((∃ v', Rel O P N R E T0 S (.bag i) v v') ∧ sizeOf v < n + 1) →
        ∃ t xs, v = .BagV t xs ∧ Canon (E i) (Dom (R i)) xs := fun v ⟨⟨_, h⟩, _⟩ => by
      cases h with
      | bag _ t xs _ _ h => exact ⟨t, xs, rfl, h⟩
    refine .of (fun
      | .BagV _ xs, .BagV _ ys => ∀ w, Dom (R i) w → mult (E i) xs w = mult (E i) ys w
      | _, _ => False) ?_ ?_ ?_ ?_
    · intro a b ha hb
      obtain ⟨t, xs, rfl, hx⟩ := inv a ha
      obtain ⟨u, ys, rfl, hy⟩ := inv b hb
      exact (bag_value_ends hO (hR i hF) hx hy _ _).result (decide_eq_decide.2 Iff.rfl)
    · intro a ha
      obtain ⟨t, xs, rfl, hx⟩ := inv a ha
      exact fun _ _ => rfl
    · intro a b ha hb h
      obtain ⟨t, xs, rfl, hx⟩ := inv a ha
      obtain ⟨u, ys, rfl, hy⟩ := inv b hb
      exact fun w hw => (h w hw).symm
    · intro a b c ha hb hc h h'
      obtain ⟨t, xs, rfl, hx⟩ := inv a ha
      obtain ⟨u, ys, rfl, hy⟩ := inv b hb
      obtain ⟨u', zs, rfl, hz⟩ := inv c hc
      exact fun w hw => (h w hw).trans (h' w hw)
  | set k =>
    have hE := ih k (by simpa only [foKind] using hk) (by simpa only [elemsFo] using hF)
    have inv : ∀ v, ((∃ v', Rel O P N R E T0 S (.set k) v v') ∧ sizeOf v < n + 1) →
        ∃ t xs, v = .SetV t xs ∧ ∀ x ∈ xs, (∃ x', Rel O P N R E T0 S k x x') ∧ sizeOf x < n :=
      fun v ⟨⟨_, h⟩, hn⟩ => by
        obtain ⟨t, t', xs, xs', rfl, rfl, h, _⟩ := rel_set_inv h
        refine ⟨t, xs, rfl, fun x hx => ?_⟩
        obtain ⟨x', _, h⟩ := Each.left h x hx
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hn
        exact ⟨⟨x', h⟩, by omega⟩
    refine .of (fun
      | .SetV _ xs, .SetV _ ys => ∀ w, ((∃ w', Rel O P N R E T0 S k w w') ∧ sizeOf w < n) →
        xs.any (veq O Ps · w) = ys.any (veq O Ps · w)
      | _, _ => False) ?_ ?_ ?_ ?_
    · intro a b ha hb
      obtain ⟨t, xs, rfl, hx⟩ := inv a ha
      obtain ⟨u, ys, rfl, hy⟩ := inv b hb
      exact (set_value_ends hO hE hx hy _ _).result (decide_eq_decide.2 Iff.rfl)
    · intro a ha
      obtain ⟨t, xs, rfl, hx⟩ := inv a ha
      exact fun _ _ => rfl
    · intro a b ha hb h
      obtain ⟨t, xs, rfl, hx⟩ := inv a ha
      obtain ⟨u, ys, rfl, hy⟩ := inv b hb
      exact fun w hw => (h w hw).symm
    · intro a b c ha hb hc h h'
      obtain ⟨t, xs, rfl, hx⟩ := inv a ha
      obtain ⟨u, ys, rfl, hy⟩ := inv b hb
      obtain ⟨u', zs, rfl, hz⟩ := inv c hc
      exact fun w hw => (h w hw).trans (h' w hw)
  | map k l =>
    simp only [foKind, Bool.and_eq_true] at hk
    simp only [elemsFo, Bool.and_eq_true] at hF
    have hE := ih k hk.1 hF.1
    have hE' := ih l hk.2 hF.2
    have hfo : Fo S k := ⟨_, hA, hk.1, hF.1⟩
    have eK := hE.equivOn
    have eV := hE'.equivOn
    have inv : ∀ v, ((∃ v', Rel O P N R E T0 S (.map k l) v v') ∧ sizeOf v < n + 1) →
        ∃ t t' xs d, v = .MapV t t' xs d ∧ EntriesOf
          (fun x => (∃ x', Rel O P N R E T0 S k x x') ∧ sizeOf x < n)
          (fun x => (∃ x', Rel O P N R E T0 S l x x') ∧ sizeOf x < n) xs ∧
          ((∃ d', Rel O P N R E T0 S l d d') ∧ sizeOf d < n) ∧
          S.keyTy (fun i T => T = T0 i) k (erase t) := fun v ⟨⟨_, h⟩, hn⟩ => by
      obtain ⟨t, t', u, u', xs, xs', d, d', rfl, rfl, h', hd, _⟩ := rel_map_inv h
      simp only [Value.MapV.sizeOf_spec] at hn
      refine ⟨t, u, xs, d, rfl, fun x w hx => ?_, ⟨⟨d', hd⟩, by omega⟩, rel_map_key h⟩
      obtain ⟨⟨x', w'⟩, _, h1, h2⟩ := Each.left h' _ hx
      have := List.sizeOf_lt_of_mem hx
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨⟨⟨x', h1⟩, by omega⟩, ⟨w', h2⟩, by omega⟩
    -- the count of the keys of maps whose keys are of a type of keys of `k`
    have cnt : ∀ {t : Ty}, S.keyTy (fun i T => T = T0 i) k (erase t) → ∃ M : Option Int,
        Inox.Quotient.Bound (fun x => (∃ x', Rel O P N R E T0 S k x x') ∧ sizeOf x < n) (veq O Ps) M ∧
        ∀ {s : Ty} {xs ys : List MapEntry}, S.keyTy (fun i T => T = T0 i) k (erase s) →
          EntriesOf (fun x => (∃ x', Rel O P N R E T0 S k x x') ∧ sizeOf x < n)
            (fun x => (∃ x', Rel O P N R E T0 S l x x') ∧ sizeOf x < n) xs →
          EntriesOf (fun x => (∃ x', Rel O P N R E T0 S k x x') ∧ sizeOf x < n)
            (fun x => (∃ x', Rel O P N R E T0 S l x x') ∧ sizeOf x < n) ys →
          covers O Ps s xs ys = Inox.Quotient.coverB (veq O Ps) M xs ys := fun {t} ht => by
      rcases keyCount hKM hfo ht with hi | ⟨m, hc, hb⟩
      · refine ⟨none, (fun _ e => by cases e), fun hs _ _ => ?_⟩
        rw [(keyCount_same hKM hfo ht hs).1] at hi
        simp [covers_inf hi, Inox.Quotient.coverB]
      · refine ⟨some m, fun n' e L hL hp => hb n' e L (fun x hx => (hL x hx).1) hp, fun hs hx hy => ?_⟩
        rw [covers_count hO hE hx hy ((keyCount_same hKM hfo ht hs).2 m hc)]
        simp [Inox.Quotient.coverB]
    refine .of (fun
      | .MapV t _ xs d, .MapV _ _ ys u => ((veq O Ps d u || covers O Ps t xs ys) &&
          (Inox.Quotient.sameEntriesB (veq O Ps) xs d ys u xs &&
            Inox.Quotient.sameEntriesB (veq O Ps) xs d ys u ys)) = true
      | _, _ => False) ?_ ?_ ?_ ?_
    · intro a b ha hb
      obtain ⟨t, t', xs, d, rfl, hx, hd, _⟩ := inv a ha
      obtain ⟨u, u', ys, e, rfl, hy, he, _⟩ := inv b hb
      have := map_value_ends_all hO hE hE' hd he hx hy t t' u u'
      rw [all_sameEntriesB, all_sameEntriesB] at this
      exact this.result (by simp)
    · intro a ha
      obtain ⟨t, t', xs, d, rfl, hx, hd, _⟩ := inv a ha
      have h := Inox.Quotient.mapEqC_refl (CK := fun x => (∃ x', Rel O P N R E T0 S k x x') ∧ sizeOf x < n)
        eV (N := none) hx hd
      simp only [Inox.Quotient.mapEqC, Bool.and_eq_true] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨.inl (hE'.refl _ hd), h.2⟩
    · intro a b ha hb h
      obtain ⟨t, t', xs, d, rfl, hx, hd, ht⟩ := inv a ha
      obtain ⟨u, u', ys, e, rfl, hy, he, hu⟩ := inv b hb
      obtain ⟨M, hB, hc⟩ := cnt ht
      have hs := Inox.Quotient.mapEqC_symm eK eV hB hx hy hd he
      simp only [Inox.Quotient.mapEqC] at hs
      simp only [] at h ⊢
      rw [hc ht hx hy] at h
      rw [hc hu hy hx, ← hs]
      exact h
    · intro a b c ha hb hc h h'
      obtain ⟨t, t', xs, d, rfl, hx, hd, ht⟩ := inv a ha
      obtain ⟨u, u', ys, e, rfl, hy, he, hu⟩ := inv b hb
      obtain ⟨s, s', zs, f, rfl, hz, hf, hs⟩ := inv c hc
      obtain ⟨M, hB, hcv⟩ := cnt ht
      simp only [] at h h' ⊢
      rw [hcv ht hx hy] at h
      rw [hcv hu hy hz] at h'
      rw [hcv ht hx hz]
      have hba : Inox.Quotient.mapEqC (veq O Ps) M ys e xs d = true := by
        rw [← Inox.Quotient.mapEqC_symm eK eV hB hx hy hd he]; exact h
      have := Inox.Quotient.mapEqC_eucl eK eV hB hy hx hz he hd hf hba
      simp only [Inox.Quotient.mapEqC] at this h'
      rw [← this]; exact h'
  | tuple ks =>
    cases ks with
    | nil =>
      refine same fun fuel a b ⟨⟨_, h⟩, _⟩ ⟨⟨_, h'⟩, _⟩ => ?_
      cases h; cases h'
      rw [hO.value_eq]
      simp only []
      rw [hO.values_eq]
      simp
    | cons k ks =>
      simp only [foKind, foKinds, Bool.and_eq_true] at hk
      simp only [elemsFo, elemsFos, Bool.and_eq_true] at hF
      have hE := ih k hk.1 hF.1
      have hE' := ih (.tuple ks) (by simpa only [foKind] using hk.2) (by simpa only [elemsFo] using hF.2)
      have inv : ∀ v, ((∃ v', Rel O P N R E T0 S (.tuple (k :: ks)) v v') ∧ sizeOf v < n + 1) →
          ∃ w ws, v = .TupleV (w :: ws) ∧ ((∃ w', Rel O P N R E T0 S k w w') ∧ sizeOf w < n) ∧
            (∃ v', Rel O P N R E T0 S (.tuple ks) (.TupleV ws) v') ∧
              sizeOf (Value.TupleV ws) < n := fun v ⟨⟨_, h⟩, hn⟩ => by
        cases h with
        | tupleCons h hr =>
          simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hn ⊢
          exact ⟨_, _, rfl, ⟨⟨_, h⟩, by omega⟩, ⟨_, hr⟩, by omega⟩
      refine .of (fun
        | .TupleV (v :: vs), .TupleV (w :: ws) =>
          veq O Ps v w = true ∧ veq O Ps (.TupleV vs) (.TupleV ws) = true
        | _, _ => False) ?_ ?_ ?_ ?_
      · intro a b ha hb
        obtain ⟨v, vs, rfl, hv, hvs⟩ := inv a ha
        obtain ⟨w, ws, rfl, hw, hws⟩ := inv b hb
        have rest : Ends (fun fuel => O.values_eq Ps fuel vs ws) (veq O Ps (.TupleV vs) (.TupleV ws)) :=
          (hE'.eq _ _ hvs hws).congr fun fuel => by rw [hO.value_eq (a := .TupleV vs)]
        refine (Ends.bind (hE.eq _ _ hv hw) (g := fun c fuel =>
          if _h : c = true then O.values_eq Ps fuel vs ws else .Ok false) ?_).congr fun fuel => by
            rw [hO.value_eq]; simp only []; rw [hO.values_eq Ps fuel (v :: vs)]
            cases h : O.value_eq Ps fuel v w <;> simp [h]
        by_cases c : veq O Ps v w = true
        · exact (rest.congr fun fuel => by simp [c]).result (by simp [c])
        · rw [Bool.not_eq_true] at c
          exact .const fun _ => by simp [c]
      · intro a ha
        obtain ⟨v, vs, rfl, hv, hvs⟩ := inv a ha
        exact ⟨hE.refl _ hv, hE'.refl _ hvs⟩
      · intro a b ha hb h
        obtain ⟨v, vs, rfl, hv, hvs⟩ := inv a ha
        obtain ⟨w, ws, rfl, hw, hws⟩ := inv b hb
        exact ⟨hE.symm _ _ hv hw h.1, hE'.symm _ _ hvs hws h.2⟩
      · intro a b c ha hb hc h h'
        obtain ⟨v, vs, rfl, hv, hvs⟩ := inv a ha
        obtain ⟨w, ws, rfl, hw, hws⟩ := inv b hb
        obtain ⟨u, us, rfl, hu, hus⟩ := inv c hc
        exact ⟨hE.trans _ _ _ hv hw hu h.1 h'.1, hE'.trans _ _ _ hvs hws hus h.2 h'.2⟩
  | adt s =>
    by_cases hs : S.eqs s ≠ none
    · exact (hq.keyEq hO hs).sub fun v h => h.1
    simp only [ne_eq, Decidable.not_not] at hs
    refine ctors (n := n) (C := fun c => match S.ctors c with
      | some (s', fs) => if s' = s then some (fs.map Prod.snd) else none
      | none => none) (fun c ks h => ?_) fun v ⟨⟨_, h⟩, hn⟩ => ?_
    · split at h
      · next s' fs hc =>
        split at h
        · next hs' =>
          subst hs'
          cases h
          exact ⟨(sort_equality_ctorQ (cS _ _ _ hc)).trans hs, ih _ (by
            simpa only [foKind] using (hA.1 _ _ _ hc (by simpa only [foKind] using hk)).1) (by
            simpa only [elemsFo] using (hA.1 _ _ _ hc (by simpa only [foKind] using hk)).2)⟩
        · cases h
      · cases h
    · cases h with
      | @adt c _ fs tps tps' vs vs' hc hr _ =>
        have := size_pos tps
        simp only [Value.ADTV.sizeOf_spec] at hn
        exact ⟨c, _, tps, vs, rfl, by simp [hc], ⟨_, hr⟩, by
          simp only [Value.TupleV.sizeOf_spec]; omega⟩
  | app s ks =>
    simp only [foKind, Bool.and_eq_true] at hk
    refine ctors (n := n) (C := fun c => match S.pctors c with
      | some (s', fs) => if s' = s then some ((substFields ks fs).map Prod.snd) else none
      | none => none) (fun c ls h => ?_) fun v ⟨⟨_, h⟩, hn⟩ => ?_
    · split at h
      · next s' fs hc =>
        split at h
        · next hs =>
          subst hs
          cases h
          exact ⟨sort_equality_ctor (pS _ _ _ hc), ih _ (by
            simp only [foKind, substFields_snd]
            exact foKinds_subst hk.2 _ (hA.2 _ _ _ hc hk.1).1) (by
            simp only [elemsFo, substFields_snd]
            exact elemsFos_subst (by simpa only [elemsFo] using hF) _ (hA.2 _ _ _ hc hk.1).2)⟩
        · cases h
      · cases h
    · cases h with
      | @app c _ fs _ tps tps' vs vs' hc hr _ _ =>
        have := size_pos tps
        simp only [Value.ADTV.sizeOf_spec] at hn
        exact ⟨c, _, tps, vs, rfl, by simp [hc], ⟨_, hr⟩, by
          simp only [Value.TupleV.sizeOf_spec]; omega⟩

open Classical in
/-- `rel_keyEq_size`, with any fuel, where the elements are compared with any fuel. -/
theorem rel_keyAll_size (hO : O.Sound) (hR : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (R i)) (E i))
    (hT : ∀ i, S.foElem i = true → KeyAll O Ps (Dom (R i)) (E i)) (h0 : ∀ s, S.eqs s = none)
    (hKM : KeyMaps O Ps P N R E T0 S)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps) {A : Id → Bool} (hA : S.fo A) :
    ∀ (n : Nat) (k : Kind), foKind A k = true → elemsFo S.foElem k = true →
      KeyAll O Ps (fun v => (∃ v', Rel O P N R E T0 S k v v') ∧ sizeOf v < n) (veq O Ps) := by
  have keq := rel_keyEq_size (P := P) (N := N) (T0 := T0) hO hR (.ofNone h0) hKM
    (fun c s fs h => (cS c s fs h).ofNoEq (h0 s)) pS hA
  -- values of constructors, whose fields are of a kind given by the constructor
  have ctors : ∀ {n : Nat} {C : Id → Option (List Kind)} {J : Value → Prop},
      (∀ c ks, C c = some ks → sort_equality Ps c = none ∧ KeyAll O Ps (fun v =>
        (∃ v', Rel O P N R E T0 S (.tuple ks) v v') ∧ sizeOf v < n) (veq O Ps)) →
      (∀ v, J v → ∃ c ks tps vs, v = .ADTV c tps vs ∧ C c = some ks ∧
        (∃ v', Rel O P N R E T0 S (.tuple ks) (.TupleV vs) v') ∧ sizeOf (Value.TupleV vs) < n) →
      ∀ fuel a b, J a → J b → ∃ r, O.value_eq Ps fuel a b = .Ok r := by
    intro n C J hC hJ fuel a b ha hb
    obtain ⟨c, ks, tps, vs, rfl, hc, hv⟩ := hJ a ha
    obtain ⟨d, ls, tps', ws, rfl, hd, hw⟩ := hJ b hb
    rw [hO.value_eq]
    simp only [(hC c ks hc).1]
    by_cases e : c = d
    · subst e
      cases hc.symm.trans hd
      have := (hC c ks hc).2 fuel _ _ hv hw
      rw [hO.value_eq] at this
      exact ⟨_, by simpa using this⟩
    · exact ⟨false, by simp [e]⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)
  | succ n ih =>
  intro k hk hF
  refine KeyAll.of (keq (n + 1) k hk hF) ?_
  cases k with
  | fn | prop => simp [foKind] at hk
  | param i => exact fun _ _ _ ⟨⟨_, h⟩, _⟩ => nomatch h
  | elem i =>
    intro fuel a b ⟨⟨_, ha⟩, _⟩ ⟨⟨_, hb⟩, _⟩
    cases ha with | elem _ _ _ ha => cases hb with | elem _ _ _ hb =>
    exact ⟨_, hT i hF fuel a b ⟨_, ha⟩ ⟨_, hb⟩⟩
  | int | other | bool =>
    intro fuel a b ⟨⟨_, h⟩, _⟩ ⟨⟨_, h'⟩, _⟩
    cases h; cases h'
    exact ⟨_, by rw [hO.value_eq]⟩
  | prim c =>
    intro fuel a b ⟨⟨_, h⟩, _⟩ ⟨⟨_, h'⟩, _⟩
    cases h with
    | prim _ _ h =>
    cases h' with
    | prim _ _ h' =>
    exact ⟨_, prim_value_eq hO h h'⟩
  | bag i =>
    intro fuel a b ⟨⟨_, ha⟩, _⟩ ⟨⟨_, hb⟩, _⟩
    cases ha with | bag _ t xs _ _ hx => cases hb with | bag _ u ys _ _ hy =>
    exact ⟨_, bag_value_eq hO (hR i hF) (hT i hF) hx hy _ _⟩
  | set k =>
    have hk' : foKind A k = true := by simpa only [foKind] using hk
    have hF' : elemsFo S.foElem k = true := by simpa only [elemsFo] using hF
    have inv : ∀ v, ((∃ v', Rel O P N R E T0 S (.set k) v v') ∧ sizeOf v < n + 1) →
        ∃ t xs, v = .SetV t xs ∧ ∀ x ∈ xs, (∃ x', Rel O P N R E T0 S k x x') ∧ sizeOf x < n :=
      fun v ⟨⟨_, h⟩, hn⟩ => by
        obtain ⟨t, t', xs, xs', rfl, rfl, h, _⟩ := rel_set_inv h
        refine ⟨t, xs, rfl, fun x hx => ?_⟩
        obtain ⟨x', _, h⟩ := Each.left h x hx
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hn
        exact ⟨⟨x', h⟩, by omega⟩
    intro fuel a b ha hb
    obtain ⟨t, xs, rfl, hx⟩ := inv a ha
    obtain ⟨u, ys, rfl, hy⟩ := inv b hb
    exact ⟨_, set_value_eq hO (keq n k hk' hF') (ih k hk' hF') hx hy _ _⟩
  | map k l =>
    simp only [foKind, Bool.and_eq_true] at hk
    simp only [elemsFo, Bool.and_eq_true] at hF
    have inv : ∀ v, ((∃ v', Rel O P N R E T0 S (.map k l) v v') ∧ sizeOf v < n + 1) →
        ∃ t t' xs d, v = .MapV t t' xs d ∧ EntriesOf
          (fun x => (∃ x', Rel O P N R E T0 S k x x') ∧ sizeOf x < n)
          (fun x => (∃ x', Rel O P N R E T0 S l x x') ∧ sizeOf x < n) xs ∧
          (∃ d', Rel O P N R E T0 S l d d') ∧ sizeOf d < n := fun v ⟨⟨_, h⟩, hn⟩ => by
      obtain ⟨t, t', u, u', xs, xs', d, d', rfl, rfl, h, hd, _⟩ := rel_map_inv h
      simp only [Value.MapV.sizeOf_spec] at hn
      refine ⟨t, u, xs, d, rfl, fun x w hx => ?_, ⟨d', hd⟩, by omega⟩
      obtain ⟨⟨x', w'⟩, _, h1, h2⟩ := Each.left h _ hx
      have := List.sizeOf_lt_of_mem hx
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨⟨⟨x', h1⟩, by omega⟩, ⟨w', h2⟩, by omega⟩
    intro fuel a b ha hb
    obtain ⟨t, t', xs, d, rfl, hx, hd⟩ := inv a ha
    obtain ⟨u, u', ys, e, rfl, hy, he⟩ := inv b hb
    exact map_value_eq hO (ih k hk.1 hF.1) (ih l hk.2 hF.2) hd he hx hy _ _ _ _
  | tuple ks =>
    cases ks with
    | nil =>
      intro fuel a b ⟨⟨_, h⟩, _⟩ ⟨⟨_, h'⟩, _⟩
      cases h; cases h'
      rw [hO.value_eq]
      simp only []
      rw [hO.values_eq]
      exact ⟨_, rfl⟩
    | cons k ks =>
      simp only [foKind, foKinds, Bool.and_eq_true] at hk
      simp only [elemsFo, elemsFos, Bool.and_eq_true] at hF
      have hT1 := ih k hk.1 hF.1
      have hT2 := ih (.tuple ks) (by simpa only [foKind] using hk.2) (by simpa only [elemsFo] using hF.2)
      intro fuel a b ⟨⟨_, h⟩, hn⟩ ⟨⟨_, h'⟩, hn'⟩
      cases h with
      | tupleCons hv hvs =>
      cases h' with
      | tupleCons hw hws =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hn hn'
      have := hT2 fuel _ _ ⟨⟨_, hvs⟩, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
        ⟨⟨_, hws⟩, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
      rw [hO.value_eq] at this ⊢
      simp only [] at this ⊢
      rw [hO.values_eq]
      simp only [hT1 fuel _ _ ⟨⟨_, hv⟩, by omega⟩ ⟨⟨_, hw⟩, by omega⟩, this]
      split <;> exact ⟨_, rfl⟩
  | adt s =>
    refine ctors (n := n) (C := fun c => match S.ctors c with
      | some (s', fs) => if s' = s then some (fs.map Prod.snd) else none
      | none => none) (fun c ks h => ?_) fun v ⟨⟨_, h⟩, hn⟩ => ?_
    · split at h
      · next s' fs hc =>
        split at h
        · next hs =>
          subst hs
          cases h
          exact ⟨sort_equality_ctor (cS _ _ _ hc), ih _ (by
            simpa only [foKind] using (hA.1 _ _ _ hc (by simpa only [foKind] using hk)).1) (by
            simpa only [elemsFo] using (hA.1 _ _ _ hc (by simpa only [foKind] using hk)).2)⟩
        · cases h
      · cases h
    · cases h with
      | @adt c _ fs tps tps' vs vs' hc hr _ =>
        have := size_pos tps
        simp only [Value.ADTV.sizeOf_spec] at hn
        exact ⟨c, _, tps, vs, rfl, by simp [hc], ⟨_, hr⟩, by
          simp only [Value.TupleV.sizeOf_spec]; omega⟩
  | app s ks =>
    simp only [foKind, Bool.and_eq_true] at hk
    refine ctors (n := n) (C := fun c => match S.pctors c with
      | some (s', fs) => if s' = s then some ((substFields ks fs).map Prod.snd) else none
      | none => none) (fun c ls h => ?_) fun v ⟨⟨_, h⟩, hn⟩ => ?_
    · split at h
      · next s' fs hc =>
        split at h
        · next hs =>
          subst hs
          cases h
          exact ⟨sort_equality_ctor (pS _ _ _ hc), ih _ (by
            simp only [foKind, substFields_snd]
            exact foKinds_subst hk.2 _ (hA.2 _ _ _ hc hk.1).1) (by
            simp only [elemsFo, substFields_snd]
            exact elemsFos_subst (by simpa only [elemsFo] using hF) _ (hA.2 _ _ _ hc hk.1).2)⟩
        · cases h
      · cases h
    · cases h with
      | @app c _ fs _ tps tps' vs vs' hc hr _ _ =>
        have := size_pos tps
        simp only [Value.ADTV.sizeOf_spec] at hn
        exact ⟨c, _, tps, vs, rfl, by simp [hc], ⟨_, hr⟩, by
          simp only [Value.TupleV.sizeOf_spec]; omega⟩

/-- The equality of the program of the input is an equivalence on the values of a kind without
functions that relate, given that of the elements and of the values of type parameters. -/
theorem rel_keyEq (hO : O.Sound) (hR : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (R i)) (E i))
    (hq : QuotEqs O Ps P S (Rel O P N R E T0 S)) (hKM : KeyMaps O Ps P N R E T0 S)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps) {A : Id → Bool} (hA : S.fo A)
    {k : Kind} (hk : foKind A k = true) (hF : elemsFo S.foElem k = true) :
    KeyEq O Ps (Dom (Rel O P N R E T0 S k)) (veq O Ps) := by
  have h := fun n => rel_keyEq_size (P := P) (N := N) (T0 := T0) hO hR hq hKM cS pS hA n k hk hF
  exact {
    eq := fun a b ha hb => (h (max (sizeOf a) (sizeOf b) + 1)).eq a b ⟨ha, by omega⟩
      ⟨hb, by omega⟩
    refl := fun a ha => (h (sizeOf a + 1)).refl a ⟨ha, by omega⟩
    symm := fun a b ha hb => (h (max (sizeOf a) (sizeOf b) + 1)).symm a b ⟨ha, by omega⟩
      ⟨hb, by omega⟩
    trans := fun a b c ha hb hc => (h (max (max (sizeOf a) (sizeOf b)) (sizeOf c) + 1)).trans a b c
      ⟨ha, by omega⟩ ⟨hb, by omega⟩ ⟨hc, by omega⟩ }

/-- `rel_keyEq`, with any fuel, where the elements are compared with any fuel. -/
theorem rel_keyAll (hO : O.Sound) (hR : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (R i)) (E i))
    (hT : ∀ i, S.foElem i = true → KeyAll O Ps (Dom (R i)) (E i)) (h0 : ∀ s, S.eqs s = none)
    (hKM : KeyMaps O Ps P N R E T0 S)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps) {A : Id → Bool} (hA : S.fo A)
    {k : Kind} (hk : foKind A k = true) (hF : elemsFo S.foElem k = true) :
    KeyAll O Ps (Dom (Rel O P N R E T0 S k)) (veq O Ps) := fun fuel a b ha hb =>
  rel_keyAll_size (P := P) (N := N) (T0 := T0) hO hR hT h0 hKM cS pS hA (max (sizeOf a) (sizeOf b) + 1) k hk hF
    fuel a b ⟨ha, by omega⟩ ⟨hb, by omega⟩

end

end Inox.Encoded
