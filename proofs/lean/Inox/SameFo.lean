/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Compare
public import Inox.BagStages
public import Inox.OkBack
import all Inox.Semantics

@[expose] public section


/-!
# Values without functions that relate are the same in both programs

`same_upto` compares two values at a depth: closures by their values at the arguments of the types
of their parameters, down to the depth, propositions by their truth, sets, bags and maps by their
contents, and the other values as `Equals` does. Values that relate (`Rel`) are the same in the
input, with its answers, where their encodings are the same in the encoded program, with any
answers consistent with determination (`SameUp`).

* The combinators of `same_upto` on lists give equal results on lists whose elements relate one by
  one, where the elements do (`subset_transport`, `entries_transport`).
* A bag of the input is the same as another where `Equals` says so, given that its elements are the
  same where `Equals` says they are (`bag_same`): the encoded program compares what the encoder makes
  of bags with the equality of the encoder, so both programs compare bags alike (`parts_sameUp`).
* Values of a kind without functions are the same where `Equals` says they are (`fo_same`), which
  gives the hypotheses on the elements of bags for the stages of `BagStages`.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

section Unfold
variable {O : Oracle} {qa : Question → Bool} {Q : Program} {d : Int}

theorem same_upto_nonpos (h : d ≤ 0) (a b : Value) : same_upto_with O qa Q d a b = true := by
  rw [same_upto_with.eq_def]
  simp only [h, dite_true]

theorem SameUp.nonpos {Ps P : Program} {a a' b b' : Value}
    (h : ∀ qa, O.ConsistentC qa → ∀ d, 0 < d →
      same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b') :
    SameUp O Ps P a a' b b' := fun qa hqa d => by
  by_cases hd : d ≤ 0
  · rw [same_upto_nonpos hd, same_upto_nonpos hd]
  · exact h qa hqa d (by omega)

theorem same_upto_tuple (hd : 0 < d) (xs ys : List Value) :
    same_upto_with O qa Q d (.TupleV xs) (.TupleV ys) = all_same_upto_with O qa Q d xs ys := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ d ≤ 0 by omega, dite_false]

theorem same_upto_set (hd : 0 < d) (t u : Ty) (xs ys : List Value) :
    same_upto_with O qa Q d (.SetV t xs) (.SetV u ys) =
      (same_subset_with O qa Q d xs ys && same_subset_with O qa Q d ys xs) := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ d ≤ 0 by omega, dite_false]

theorem same_upto_bag (hd : 0 < d) (t u : Ty) (xs ys : List BagEntry) :
    same_upto_with O qa Q d (.BagV t xs) (.BagV u ys) =
      (same_counts_with O qa Q d [] xs ys && same_counts_with O qa Q d [] ys xs) := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ d ≤ 0 by omega, dite_false]

theorem same_upto_map (hd : 0 < d) (t t' u u' : Ty) (xs ys : List MapEntry) (e e' : Value) :
    same_upto_with O qa Q d (.MapV t t' xs e) (.MapV u u' ys e') =
      ((same_upto_with O qa Q d e e' || covers O Q t xs ys) &&
        (same_entries_of_with O qa Q d [] xs ys e' && same_entries_of_with O qa Q d [] ys xs e)) := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ d ≤ 0 by omega, dite_false, covers]
  congr 2
  exact decide_eq_decide.2 ⟨fun ⟨f, h⟩ => ⟨f, by simpa using h⟩, fun ⟨f, h⟩ => ⟨f, by simpa using h⟩⟩

theorem same_upto_adt (hd : 0 < d) {c c' : Id} (hc : sort_equality Q c = none) (tps tps' : List Ty)
    (xs ys : List Value) :
    same_upto_with O qa Q d (.ADTV c tps xs) (.ADTV c' tps' ys) =
      (decide (c = c') && all_same_upto_with O qa Q d xs ys) := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ d ≤ 0 by omega, dite_false, hc]

open Classical in
theorem same_upto_eq_adt (hd : 0 < d) {c : Id} {f : Id} (hc : sort_equality Q c = some f)
    (tps : List Ty) (xs : List Value) (b : Value) :
    same_upto_with O qa Q d (.ADTV c tps xs) b =
      decide (∃ fuel : Int, O.value_eq Q fuel (.ADTV c tps xs) b = .Ok true) := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ d ≤ 0 by omega, dite_false, hc, decide_eq_true_eq]

/-- Values that `same_upto` compares as `Equals` does. -/
def LeafV : Value → Prop
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ => True
  | _ => False

open Classical in
theorem same_upto_leaf (hd : 0 < d) {a : Value} (ha : LeafV a) (b : Value) :
    same_upto_with O qa Q d a b = decide (∃ fuel : Int, O.value_eq Q fuel a b = .Ok true) := by
  rw [same_upto_with.eq_def]
  cases a <;> simp only [LeafV] at ha <;> simp [show ¬ d ≤ 0 by omega]

end Unfold

/-! ## The combinators on lists -/

section Transport
variable {O : Oracle} {qa1 qa2 : Question → Bool} {Q1 Q2 : Program} {d : Int}

theorem member_transport {Rk : Value → Value → Prop} {a a' : Value} :
    ∀ {xs xs' : List Value}, Each Rk xs xs' →
    (∀ x x', x ∈ xs → Rk x x' → same_upto_with O qa1 Q1 d a x = same_upto_with O qa2 Q2 d a' x') →
    same_member_with O qa1 Q1 d xs a = same_member_with O qa2 Q2 d xs' a'
  | _, _, .nil, _ => by simp only [same_member_with]
  | _, _, .cons h1 r, h => by
    simp only [same_member_with]
    rw [h _ _ (by simp) h1, member_transport r fun x x' hx => h x x' (by simp [hx])]

theorem subset_transport {Rk : Value → Value → Prop} :
    ∀ {xs xs' ys ys' : List Value}, Each Rk xs xs' → Each Rk ys ys' →
    (∀ x x' y y', x ∈ xs → y ∈ ys → Rk x x' → Rk y y' →
      same_upto_with O qa1 Q1 d x y = same_upto_with O qa2 Q2 d x' y') →
    same_subset_with O qa1 Q1 d xs ys = same_subset_with O qa2 Q2 d xs' ys'
  | _, _, _, _, .nil, _, _ => by simp only [same_subset_with]
  | _, _, _, _, .cons h1 r1, hy, h => by
    simp only [same_subset_with]
    rw [member_transport hy fun y y' hm hr => h _ _ y y' (by simp) hm h1 hr,
      subset_transport r1 hy fun x x' y y' hx => h x x' y y' (by simp [hx])]

section Maps
variable {Rk Rv : Value → Value → Prop} {Kp Vp : Value → Prop}
  (hK : ∀ a a' b b', Kp a → Kp b → Rk a a' → Rk b b' →
    same_upto_with O qa1 Q1 d a b = same_upto_with O qa2 Q2 d a' b')
  (hV : ∀ a a' b b', Vp a → Vp b → Rv a a' → Rv b b' →
    same_upto_with O qa1 Q1 d a b = same_upto_with O qa2 Q2 d a' b')
include hK

theorem key_transport {k k' : Value} (hk : Kp k) (hkr : Rk k k') :
    ∀ {seen seen' : List MapEntry}, Each (EntryRel Rk Rv) seen seen' → EntriesOf Kp Vp seen →
    same_key_with O qa1 Q1 d seen k = same_key_with O qa2 Q2 d seen' k'
  | _, _, .nil, _ => by simp only [same_key_with]
  | .MapEntry x w :: _, .MapEntry x' w' :: _, .cons h1 r, hs => by
    simp only [same_key_with]
    rw [hK _ _ _ _ hk (hs x w (by simp)).1 hkr h1.1, key_transport hk hkr r hs.tail]

include hV

theorem entry_transport {e e' k k' v v' : Value} (hk : Kp k) (hkr : Rk k k') (hv : Vp v)
    (hvr : Rv v v') (he : Vp e) (her : Rv e e') :
    ∀ {ys ys' : List MapEntry}, Each (EntryRel Rk Rv) ys ys' → EntriesOf Kp Vp ys →
    same_entry_with O qa1 Q1 d ys e k v = same_entry_with O qa2 Q2 d ys' e' k' v'
  | _, _, .nil, _ => by simp only [same_entry_with]; exact hV _ _ _ _ hv he hvr her
  | .MapEntry x w :: _, .MapEntry x' w' :: _, .cons h1 r, hs => by
    simp only [same_entry_with, hK _ _ _ _ hk (hs x w (by simp)).1 hkr h1.1,
      hV _ _ _ _ hv (hs x w (by simp)).2 hvr h1.2, entry_transport hk hkr hv hvr he her r hs.tail]

theorem entries_transport {e e' : Value} (he : Vp e) (her : Rv e e') {ys ys' : List MapEntry}
    (hy : Each (EntryRel Rk Rv) ys ys') (hys : EntriesOf Kp Vp ys) :
    ∀ {seen seen' xs xs' : List MapEntry}, Each (EntryRel Rk Rv) seen seen' → EntriesOf Kp Vp seen →
    Each (EntryRel Rk Rv) xs xs' → EntriesOf Kp Vp xs →
    same_entries_of_with O qa1 Q1 d seen xs ys e = same_entries_of_with O qa2 Q2 d seen' xs' ys' e'
  | _, _, _, _, _, _, .nil, _ => by simp only [same_entries_of_with]
  | _, _, .MapEntry x w :: _, .MapEntry x' w' :: _, hs, hss, .cons h1 r, hxs => by
    have hx := hxs x w (by simp)
    simp only [same_entries_of_with]
    rw [key_transport (Vp := Vp) hK hx.1 h1.1 hs hss,
      entry_transport hK hV hx.1 h1.1 hx.2 h1.2 he her hy hys,
      entries_transport he her hy hys (.cons h1 hs)
        (fun k v hm => by
          rcases List.mem_cons.1 hm with hm | hm
          · cases hm; exact hx
          · exact hss k v hm) r hxs.tail]

end Maps

end Transport

/-! ## Bags -/

section Bags
variable {O : Oracle} {qa : Question → Bool} {Q : Program} {d : Int} {K : Value → Prop}
  {E : Value → Value → Bool}

open Classical in
/-- A value whose answer is the same with any fuel is equal to another where that answer says so. -/
theorem exists_ok_const {a b : Value} {r : Bool} (h : ∀ fuel, O.value_eq Q fuel a b = .Ok r) :
    decide (∃ fuel : Int, O.value_eq Q fuel a b = .Ok true) = r := by
  cases r <;> simp [h]

/-- No entry of a canonical bag in which a value has no multiplicity has the value as key. -/
theorem mult_zero_key : ∀ {xs : List BagEntry}, Canon E K xs → ∀ {v : Value}, mult E xs v = 0 →
    ∀ {y : Value} {m : Int}, BagEntry.BagEntry y m ∈ xs → E y v = false
  | .BagEntry x n :: rest, ⟨_, hn, _, hrest⟩, v, h, y, m, hm => by
    by_cases c : E x v = true
    · simp only [mult, c, ite_true] at h; omega
    · simp only [mult, c, Bool.false_eq_true, ite_false] at h
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; simpa using c
      · exact mult_zero_key hrest h hm

variable (hE : KeyEq O Q K E)
  (hs : ∀ a b, K a → K b → same_upto_with O qa Q d a b = E a b)
include hE hs

theorem count_mult {v : Value} (hv : K v) : ∀ {ys : List BagEntry}, Canon E K ys →
    same_count_with O qa Q d ys v = mult E ys v
  | [], _ => by simp only [same_count_with, mult]
  | .BagEntry y m :: rest, ⟨hy, _, h0, hrest⟩ => by
    have e : E v y = E y v := by
      cases h1 : E v y <;> cases h2 : E y v <;> try rfl
      · exact absurd (hE.symm _ _ hy hv h2) (by simp [h1])
      · exact absurd (hE.symm _ _ hv hy h1) (by simp [h2])
    simp only [same_count_with, mult, hs v y hv hy, e, count_mult hv hrest]
    by_cases c : E y v = true
    · rw [mult_congr hE hrest hv hy (by rw [e]; exact c), h0]
      simp [c]
    · simp [c]

omit hE in
theorem element_false {x : Value} : ∀ {seen : List BagEntry},
    (∀ y m, BagEntry.BagEntry y m ∈ seen → K y ∧ E x y = false) → K x →
    same_element_with O qa Q d seen x = false
  | [], _, _ => by simp only [same_element_with]
  | .BagEntry y m :: seen, h, hx => by
    simp only [same_element_with, hs x y hx (h y m (by simp)).1, (h y m (by simp)).2,
      element_false (seen := seen) (fun y m hm => h y m (List.mem_cons_of_mem _ hm)) hx,
      Bool.false_or]

theorem counts_sub {ys : List BagEntry} (hys : Canon E K ys) : ∀ {seen xs : List BagEntry},
    Canon E K xs → (∀ y m, BagEntry.BagEntry y m ∈ seen → K y ∧
      ∀ x n, BagEntry.BagEntry x n ∈ xs → E x y = false) →
    same_counts_with O qa Q d seen xs ys = sub E xs ys
  | _, [], _, _ => by simp only [same_counts_with, sub]
  | seen, .BagEntry x k :: rest, ⟨hx, _, h0, hrest⟩, hseen => by
    have el := element_false hs (x := x) (seen := seen)
      (fun y m hm => ⟨(hseen y m hm).1, (hseen y m hm).2 x k (by simp)⟩) hx
    have ih := counts_sub hys (seen := .BagEntry x k :: seen) hrest (fun y m hm => by
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
        exact ⟨hx, fun x2 n2 h2 => mult_zero_key hrest h0 h2⟩
      · exact ⟨(hseen y m hm).1, fun x2 n2 h2 => (hseen y m hm).2 x2 n2 (List.mem_cons_of_mem _ h2)⟩)
    simp only [same_counts_with, sub, el, count_mult hE hs hx hrest, count_mult hE hs hx hys, h0,
      Int.add_zero, Bool.false_or, ih]

open Classical in
/-- Canonical bags of values that are the same where `E` says so are the same where `Equals` says
so. -/
theorem bag_same (hO : O.Sound) (hd : 0 < d) {xs ys : List BagEntry} (hxs : Canon E K xs)
    (hys : Canon E K ys) (t u : Ty) :
    same_upto_with O qa Q d (.BagV t xs) (.BagV u ys) =
      decide (∃ fuel : Int, O.value_eq Q fuel (.BagV t xs) (.BagV u ys) = .Ok true) := by
  rw [same_upto_bag hd, counts_sub hE hs hys hxs (by simp), counts_sub hE hs hxs hys (by simp),
    (bag_value_ends hO hE hxs hys t u).exists_true, ← bag_eq_sub hE hxs hys]

end Bags

/-! ## Maps and sets against `Equals` -/

section FoMaps
variable {O : Oracle} {qa : Question → Bool} {Q : Program} {d : Int} {K V : Value → Prop}
  {E E' : Value → Value → Bool}

theorem keyEq_comm (hE : KeyEq O Q K E) {a b : Value} (ha : K a) (hb : K b) : E a b = E b a := by
  cases h1 : E a b <;> cases h2 : E b a <;> try rfl
  · exact absurd (hE.symm _ _ hb ha h2) (by simp [h1])
  · exact absurd (hE.symm _ _ ha hb h1) (by simp [h2])

theorem veq_of_keyEq (hE : KeyEq O Q K E) {a b : Value} (ha : K a) (hb : K b) :
    veq O Q a b = E a b := hE.veq_eq ha hb

theorem mget_skip {k d : Value} : ∀ {pre : List MapEntry} (rest : List MapEntry),
    (∀ e ∈ pre, E (ekey e) k = false) → mget E (pre ++ rest) k d = mget E rest k d
  | [], _, _ => rfl
  | .MapEntry x v :: pre, rest, h => by
    have hx : E x k = false := h (.MapEntry x v) (by simp)
    simp only [List.cons_append, mget, hx]
    exact mget_skip rest fun e he => h e (List.mem_cons_of_mem _ he)

variable (hE : KeyEq O Q K E) (hE' : KeyEq O Q V E')
  (sK : ∀ a b, K a → K b → same_upto_with O qa Q d a b = E a b)
  (sV : ∀ a b, V a → V b → same_upto_with O qa Q d a b = E' a b)
include hE hE' sK sV

omit hE' in
theorem entry_mget {u k v : Value} (hk : K k) (hv : V v) (hu : V u) : ∀ {ys : List MapEntry},
    EntriesOf K V ys → same_entry_with O qa Q d ys u k v = E' v (mget E ys k u)
  | [], _ => by simp only [same_entry_with, mget]; exact sV _ _ hv hu
  | .MapEntry x w :: ys, h => by
    have hx := h x w (by simp)
    simp only [same_entry_with, mget, sK k x hk hx.1, keyEq_comm hE hk hx.1,
      sV v w hv hx.2, entry_mget hk hv hu h.tail]
    by_cases c : E x k = true <;> simp [c]

omit hE' sV in
theorem key_any {k : Value} (hk : K k) : ∀ {seen : List MapEntry}, EntriesOf K V seen →
    same_key_with O qa Q d seen k = seen.any fun e => E (ekey e) k
  | [], _ => by simp only [same_key_with, List.any_nil]
  | .MapEntry x w :: seen, h => by
    simp only [same_key_with, List.any_cons, ekey, sK k x hk (h x w (by simp)).1,
      keyEq_comm hE hk (h x w (by simp)).1, key_any hk h.tail]

omit hE' in
/-- The entries of a map are the same as those of another where each of its keys has equal values
in both. -/
theorem entries_all {L ys : List MapEntry} {dL u : Value} (hL : EntriesOf K V L)
    (hys : EntriesOf K V ys) (hu : V u) :
    ∀ {seen xs : List MapEntry}, seen.reverse ++ xs = L →
    (seen.all (fun e => E' (mget E L (ekey e) dL) (mget E ys (ekey e) u)) &&
      same_entries_of_with O qa Q d seen xs ys u) =
    (seen.all (fun e => E' (mget E L (ekey e) dL) (mget E ys (ekey e) u)) &&
      xs.all (fun e => E' (mget E L (ekey e) dL) (mget E ys (ekey e) u)))
  | _, [], _ => by simp only [same_entries_of_with, List.all_nil]
  | seen, .MapEntry k v :: rest, hl => by
    have hmem : ∀ e, e ∈ seen ∨ e ∈ MapEntry.MapEntry k v :: rest → e ∈ L := fun e he => by
      rw [← hl]; rcases he with he | he <;> simp [he]
    have hseen : EntriesOf K V seen := fun x w h => hL x w (hmem _ (.inl h))
    have hkv := hL k v (hmem _ (.inr (by simp)))
    have ih := entries_all hL hys hu (dL := dL) (seen := .MapEntry k v :: seen) (xs := rest)
      (by rw [← hl]; simp)
    have ek : ∀ k v, ekey (.MapEntry k v) = k := fun _ _ => rfl
    simp only [List.all_cons, ek] at ih
    simp only [same_entries_of_with, List.all_cons, ek, key_any hE sK hkv.1 hseen]
    by_cases c : (seen.any fun e => E (ekey e) k) = true
    · -- the key is that of an earlier entry, whose values are compared
      obtain ⟨⟨x, w⟩, hm, hx⟩ := List.any_eq_true.1 c
      have hxk := hseen x w hm
      have hx : E x k = true := hx
      have e1 : mget E L k dL = mget E L x dL := mget_congr hE hkv.1 hxk.1
        (by rw [keyEq_comm hE hkv.1 hxk.1]; exact hx) hL
      have e2 : mget E ys k u = mget E ys x u := mget_congr hE hkv.1 hxk.1
        (by rw [keyEq_comm hE hkv.1 hxk.1]; exact hx) hys
      have hs : (seen.all fun e => E' (mget E L (ekey e) dL) (mget E ys (ekey e) u)) = true →
          E' (mget E L k dL) (mget E ys k u) = true := fun h => by
        rw [e1, e2]; exact List.all_eq_true.1 h _ hm
      simp only [c, Bool.true_or, Bool.true_and]
      cases h : seen.all fun e => E' (mget E L (ekey e) dL) (mget E ys (ekey e) u)
      · simp
      · have := hs h
        simp only [this, h, Bool.true_and] at ih ⊢
        exact ih
    · simp only [Bool.not_eq_true] at c
      have hpre : ∀ e ∈ seen.reverse, E (ekey e) k = false := fun e he => by
        have := List.any_eq_false.1 c e (List.mem_reverse.1 he)
        simpa using this
      have ev : mget E L k dL = v := by
        rw [← hl, mget_skip _ hpre]
        simp [mget, hE.refl k hkv.1]
      rw [entry_mget hE sK sV hkv.1 hkv.2 hu hys, ← ev, c, Bool.false_or]
      generalize E' (mget E L k dL) (mget E ys k u) = b at ih ⊢
      cases b <;> simp_all

end FoMaps

/-! ## Values without functions against `Equals` -/

section Fo
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {qa : Question → Bool}

theorem values_eq_of_tuple (hO : O.Sound) {K : Value → Prop} (h : KeyEq O Ps K (veq O Ps))
    {xs ys : List Value} (hx : K (.TupleV xs)) (hy : K (.TupleV ys)) :
    Ends (fun fuel => O.values_eq Ps fuel xs ys) (veq O Ps (.TupleV xs) (.TupleV ys)) :=
  (h.eq _ _ hx hy).congr fun fuel => by rw [hO.value_eq (a := .TupleV xs)]

theorem veq_tuple_cons (hO : O.Sound) {K1 K2 : Value → Prop} (h1 : KeyEq O Ps K1 (veq O Ps))
    (h2 : KeyEq O Ps K2 (veq O Ps)) {x y : Value} {xs ys : List Value} (hx : K1 x) (hy : K1 y)
    (hxs : K2 (.TupleV xs)) (hys : K2 (.TupleV ys)) :
    veq O Ps (.TupleV (x :: xs)) (.TupleV (y :: ys)) =
      (veq O Ps x y && veq O Ps (.TupleV xs) (.TupleV ys)) := by
  have e2 := values_eq_of_tuple hO h2 hxs hys
  refine veq_of_ends ((Ends.bind (h1.eq x y hx hy) (g := fun c fuel =>
    if _h : c = true then O.values_eq Ps fuel xs ys else .Ok false) ?_).congr fun fuel => by
      rw [hO.value_eq]; simp only []; rw [hO.values_eq Ps fuel (x :: xs)]
      cases h : O.value_eq Ps fuel x y <;> simp [h])
  by_cases c : veq O Ps x y = true
  · exact (e2.congr fun fuel => by simp [c]).result (by simp [c])
  · rw [Bool.not_eq_true] at c
    exact .const fun _ => by simp [c]

open Classical in
/-- Equal constructors with fields that are equal where their tuples are. -/
theorem veq_adt (hO : O.Sound) {K : Value → Prop} (h : KeyEq O Ps K (veq O Ps)) {c c' : Id}
    (hc : sort_equality Ps c = none) {tps tps' : List Ty} {xs ys : List Value}
    (hxy : c = c' → K (.TupleV xs) ∧ K (.TupleV ys)) :
    veq O Ps (.ADTV c tps xs) (.ADTV c' tps' ys) =
      (decide (c = c') && veq O Ps (.TupleV xs) (.TupleV ys)) := by
  by_cases e : c = c'
  · subst e
    simp only [decide_true, Bool.true_and]
    exact veq_of_ends ((values_eq_of_tuple hO h (hxy rfl).1 (hxy rfl).2).congr fun fuel => by
      rw [hO.value_eq]; simp [hc])
  · exact veq_of_ends (.const fun fuel => by rw [hO.value_eq]; simp [hc, e])

open Classical in
theorem leaf_veq {K : Value → Prop} (h : KeyEq O Ps K (veq O Ps)) {a b : Value} (ha : K a)
    (hb : K b) : decide (∃ fuel : Int, O.value_eq Ps fuel a b = .Ok true) = veq O Ps a b :=
  (h.eq a b ha hb).exists_true

theorem leafV_prim {c : Inox.Prim.PrimC} {v : Value} (h : c.has v = true) : LeafV v := by
  cases c <;> cases v <;> simp only [Inox.Prim.PrimC.has, Bool.false_eq_true] at h <;> trivial

open Classical in
/-- `fo_same`, for values of a size below `n`. -/
theorem fo_same_size (hO : O.Sound) (hR : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (R i)) (E i))
    (hq : QuotEqs O Ps P S (Rel O P N R E T0 S)) (hKM : KeyMaps O Ps P N R E T0 S)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps) {A : Id → Bool}
    (hA : S.fo A)
    (elS : ∀ i, S.foElem i = true → ∀ a b, Dom (R i) a → Dom (R i) b → ∀ d, 0 < d →
      same_upto_with O qa Ps d a b = E i a b) :
    ∀ (n : Nat) {k : Kind}, FK S A k → ∀ {a b : Value}, sizeOf a < n → sizeOf b < n →
      Dom (Rel O P N R E T0 S k) a → Dom (Rel O P N R E T0 S k) b → ∀ d, 0 < d →
        same_upto_with O qa Ps d a b = veq O Ps a b := by
  have key := fun {k} (hk : FK S A k) => rel_keyEq (P := P) (N := N) (T0 := T0) hO hR hq hKM cS pS hA hk.1 hk.2
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
  intro k hk a b hna hnb ⟨a', ha⟩ ⟨b', hb⟩ d hd
  have hka := key hk
  -- the fields of values of constructors
  have fields : ∀ {ks : List Kind} {xs ys : List Value}, FK S A (.tuple ks) →
      sizeOf (Value.TupleV xs) < n + 1 → sizeOf (Value.TupleV ys) < n + 1 →
      Dom (Rel O P N R E T0 S (.tuple ks)) (.TupleV xs) →
      Dom (Rel O P N R E T0 S (.tuple ks)) (.TupleV ys) →
      all_same_upto_with O qa Ps d xs ys = veq O Ps (.TupleV xs) (.TupleV ys) := by
    intro ks
    induction ks with
    | nil =>
      intro xs ys _ _ _ ⟨_, rx⟩ ⟨_, ry⟩
      cases rx; cases ry
      simp only [all_same_upto_with]
      exact ((key (k := .tuple []) ⟨rfl, rfl⟩).refl _ ⟨_, .tupleNil⟩).symm
    | cons k0 ks ihk =>
      intro xs ys hks hx hy ⟨_, rx⟩ ⟨_, ry⟩
      cases rx with
      | tupleCons r1 r2 =>
      cases ry with
      | tupleCons r3 r4 =>
      replace hks := hks.cons
      simp only [all_same_upto_with]
      simp at hx hy
      rw [ih hks.1 (by omega) (by omega) ⟨_, r1⟩ ⟨_, r3⟩ d hd,
        ihk hks.2 (by simp; omega) (by simp; omega) ⟨_, r2⟩ ⟨_, r4⟩,
        veq_tuple_cons hO (key hks.1) (key (k := .tuple ks) hks.2) ⟨_, r1⟩ ⟨_, r3⟩ ⟨_, r2⟩ ⟨_, r4⟩]
  cases ha with
  | elem i _ _ h =>
    cases hb with
    | elem _ _ _ h' =>
      rw [elS i hk.elem a b ⟨_, h⟩ ⟨_, h'⟩ d hd, veq_of_keyEq (hR i hk.elem) ⟨_, h⟩ ⟨_, h'⟩]
  | other c m =>
    rw [same_upto_leaf hd (a := .GenericV c m) trivial, leaf_veq hka ⟨_, .other c m⟩ ⟨_, hb⟩]
  | int m =>
    rw [same_upto_leaf hd (a := .IntV m) trivial, leaf_veq hka ⟨_, .int m⟩ ⟨_, hb⟩]
  | bool c =>
    rw [same_upto_leaf hd (a := .BoolV c) trivial, leaf_veq hka ⟨_, .bool c⟩ ⟨_, hb⟩]
  | prim c _ h =>
    rw [same_upto_leaf hd (leafV_prim h), leaf_veq hka ⟨_, .prim c a h⟩ ⟨_, hb⟩]
  | bag i t xs c args hxs henc hc ht hto hfo =>
    cases hb with
    | bag _ u ys c' args' hys henc' hc' hu hto' =>
      rw [bag_same (hR i hfo) (fun x y hx hy => elS i hfo x y hx hy d hd) hO hd hxs hys,
        leaf_veq hka ⟨_, .bag i t xs c args hxs henc hc ht hto hfo⟩
          ⟨_, .bag i u ys c' args' hys henc' hc' hu hto' hfo⟩]
  | tupleNil =>
    cases hb
    rw [same_upto_tuple hd]
    simp only [all_same_upto_with]
    exact (hka.refl _ ⟨_, .tupleNil⟩).symm
  | tupleCons r1 r2 =>
    cases hb with
    | tupleCons r3 r4 =>
    rw [same_upto_tuple hd]
    exact fields hk hna hnb ⟨_, .tupleCons r1 r2⟩ ⟨_, .tupleCons r3 r4⟩
  | @adt c s fs tps tps' vs vs' h hr htps =>
    have hc := sort_equality_ctorQ (cS _ _ _ h)
    cases hq : S.eqs s with
    | some f =>
      rw [hq] at hc
      rw [same_upto_eq_adt hd hc]
      rfl
    | none =>
    rw [hq] at hc
    cases hb with
    | @adt c' _ fs' ups ups' ws ws' h' hr' hups =>
      have hfs := hk.adt hA h
      rw [same_upto_adt hd hc, veq_adt hO (key (k := .tuple (fs.map Prod.snd)) hfs) hc
        (fun e => by subst e; rw [h] at h'; cases h'; exact ⟨⟨_, hr⟩, ⟨_, hr'⟩⟩)]
      by_cases e : c = c'
      · subst e
        rw [h] at h'
        cases h'
        simp at hna hnb
        rw [fields hfs (by simp; omega) (by simp; omega) ⟨_, hr⟩ ⟨_, hr'⟩]
      · simp [e]
  | @app c s fs ks tps tps' vs vs' h hr htps hnb =>
    cases hb with
    | @app c' _ fs' _ ups ups' ws ws' h' hr' hups hnb' =>
      have hc := sort_equality_ctor (pS _ _ _ h)
      have hfs := hk.app hA h
      rw [same_upto_adt hd hc, veq_adt hO (key (k := .tuple ((substFields ks fs).map Prod.snd)) hfs) hc
        (fun e => by subst e; rw [h] at h'; cases h'; exact ⟨⟨_, hr⟩, ⟨_, hr'⟩⟩)]
      by_cases e : c = c'
      · subst e
        rw [h] at h'
        cases h'
        simp at hna hnb
        rw [fields hfs (by simp; omega) (by simp; omega) ⟨_, hr⟩ ⟨_, hr'⟩]
      · simp [e]
  | @set k0 t t' xs xs' hl h ht =>
    cases hb with
    | set u u' ys ys' hl' h' hu =>
      replace hk := hk.set
      have hk0 := key hk
      have mx := Each.left (each_iff.2 ⟨hl, h⟩)
      have my := Each.left (each_iff.2 ⟨hl', h'⟩)
      have dx : ∀ x ∈ xs, Dom (Rel O P N R E T0 S k0) x := fun x hx =>
        let ⟨x', _, r⟩ := mx x hx; ⟨x', r⟩
      have dy : ∀ y ∈ ys, Dom (Rel O P N R E T0 S k0) y := fun y hy =>
        let ⟨y', _, r⟩ := my y hy; ⟨y', r⟩
      have sub : ∀ (xs ys : List Value), (∀ x ∈ xs, Dom (Rel O P N R E T0 S k0) x ∧ sizeOf x < n) →
          (∀ y ∈ ys, Dom (Rel O P N R E T0 S k0) y ∧ sizeOf y < n) →
          same_subset_with O qa Ps d xs ys = xs.all fun x => ys.any (veq O Ps · x) := by
        intro xs ys hx hy
        induction xs with
        | nil => simp only [same_subset_with, List.all_nil]
        | cons x xs ihx =>
          simp only [same_subset_with, List.all_cons,
            ihx fun z hz => hx z (by simp [hz])]
          congr 1
          have hx0 := hx x (by simp)
          clear ihx
          induction ys with
          | nil => simp only [same_member_with, List.any_nil]
          | cons y ys ihy =>
            have hy0 := hy y (by simp)
            simp only [same_member_with, List.any_cons,
              ihy fun z hz => hy z (by simp [hz]),
              ih hk hx0.2 hy0.2 hx0.1 hy0.1 d hd, keyEq_comm hk0 hx0.1 hy0.1]
      have sx : ∀ x ∈ xs, Dom (Rel O P N R E T0 S k0) x ∧ sizeOf x < n := fun x hx =>
        ⟨dx x hx, by have := List.sizeOf_lt_of_mem hx; simp at hna; omega⟩
      have sy : ∀ y ∈ ys, Dom (Rel O P N R E T0 S k0) y ∧ sizeOf y < n := fun y hy =>
        ⟨dy y hy, by have := List.sizeOf_lt_of_mem hy; simp at hnb; omega⟩
      rw [same_upto_set hd, sub xs ys sx sy, sub ys xs sy sx]
      exact (veq_of_ends (set_value_ends_all hO hk0 dx dy t u)).symm
  | @map kk kv kt kt' vt vt' xs xs' d0 d0' hl hks hws hd0 hkt hvt =>
    cases hb with
    | map ut ut' wt wt' ys ys' e0 e0' hl' hks' hws' he0 hut hwt _ =>
      replace hk := hk.map
      have kK := key hk.1
      have kV := key hk.2
      have ents : ∀ {zs zs' : List MapEntry}, zs.length = zs'.length →
          (∀ k w k' w', (MapEntry.MapEntry k w, MapEntry.MapEntry k' w') ∈ zs.zip zs' →
            Rel O P N R E T0 S kk k k') →
          (∀ k w k' w', (MapEntry.MapEntry k w, MapEntry.MapEntry k' w') ∈ zs.zip zs' →
            Rel O P N R E T0 S kv w w') →
          EntriesOf (Dom (Rel O P N R E T0 S kk)) (Dom (Rel O P N R E T0 S kv)) zs := by
        intro zs zs' hl h1 h2 k w hm
        obtain ⟨⟨k', w'⟩, -, hr⟩ := Each.left (R := EntryRel (Rel O P N R E T0 S kk)
          (Rel O P N R E T0 S kv)) (each_iff.2 ⟨hl, fun
            | .MapEntry k w, .MapEntry k' w', hm => ⟨h1 k w k' w' hm, h2 k w k' w' hm⟩⟩) _ hm
        exact ⟨⟨_, hr.1⟩, ⟨_, hr.2⟩⟩
      have ex := ents hl hks hws
      have ey := ents hl' hks' hws'
      -- the keys and values of both maps, and their defaults, are smaller than the maps
      let Ks : Value → Prop := fun x => Dom (Rel O P N R E T0 S kk) x ∧ sizeOf x < n
      let Vs : Value → Prop := fun x => Dom (Rel O P N R E T0 S kv) x ∧ sizeOf x < n
      have sz : ∀ {zs : List MapEntry} {e : Value},
          sizeOf (Value.MapV kt vt zs e) < n + 1 ∨ sizeOf (Value.MapV ut wt zs e) < n + 1 →
          EntriesOf (Dom (Rel O P N R E T0 S kk)) (Dom (Rel O P N R E T0 S kv)) zs →
          EntriesOf Ks Vs zs := by
        intro zs e hz h k w hm
        have := List.sizeOf_lt_of_mem hm
        simp at this hz
        exact ⟨⟨(h k w hm).1, by omega⟩, ⟨(h k w hm).2, by omega⟩⟩
      have sx := sz (.inl hna) ex
      have sy := sz (.inr hnb) ey
      have vd : Vs d0 := ⟨⟨_, hd0⟩, by simp at hna; omega⟩
      have ve : Vs e0 := ⟨⟨_, he0⟩, by simp at hnb; omega⟩
      have kKs : KeyEq O Ps Ks (veq O Ps) := kK.sub fun _ h => h.1
      have kVs : KeyEq O Ps Vs (veq O Ps) := kV.sub fun _ h => h.1
      have sK : ∀ a b, Ks a → Ks b → same_upto_with O qa Ps d a b = veq O Ps a b :=
        fun a b ha hb => ih hk.1 ha.2 hb.2 ha.1 hb.1 d hd
      have sV : ∀ a b, Vs a → Vs b → same_upto_with O qa Ps d a b = veq O Ps a b :=
        fun a b ha hb => ih hk.2 ha.2 hb.2 ha.1 hb.1 d hd
      have a1 := entries_all kKs sK sV (L := xs) (dL := d0) sx sy ve (seen := []) (xs := xs) rfl
      have a2 := entries_all kKs sK sV (L := ys) (dL := e0) sy sx vd (seen := []) (xs := ys) rfl
      simp only [List.all_nil, Bool.true_and] at a1 a2
      rw [same_upto_map hd, a1, a2, sV _ _ vd ve]
      have sw : (ys.all fun e => veq O Ps (mget (veq O Ps) ys (ekey e) e0) (mget (veq O Ps) xs (ekey e) d0)) =
          (ys.all fun e => veq O Ps (mget (veq O Ps) xs (ekey e) d0) (mget (veq O Ps) ys (ekey e) e0)) := by
        exact congrArg (List.all ys) (funext fun _ => keyEq_comm kVs (mget_of ve sy) (mget_of vd sx))
      rw [sw]
      exact (veq_of_ends (map_value_ends_all hO kKs kVs vd ve sx sy kt vt ut wt)).symm
  | closure | const | prop => simp [FK, foKind] at hk

end Fo

/-! ## Values without functions in both programs -/

section FoBoth
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {eq b1 b2 : Id}

theorem foKinds_mem {A : Id → Bool} : ∀ {ks : List Kind}, foKinds A ks = true →
    ∀ k ∈ ks, foKind A k = true
  | [], _, _, h => by cases h
  | k :: ks, h, k', hk => by
    simp only [foKinds, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h.1
    · exact foKinds_mem h.2 k' hk

open Classical in
/-- Values that both programs compare as `Equals` does are the same in the input where their
encodings are. -/
theorem leaf_sameUp (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind} {a a' b b' : Value}
    (la : ∀ d, 0 < d → same_upto_with O O.answer Ps d a b =
      decide (∃ fuel : Int, O.value_eq Ps fuel a b = .Ok true))
    (la' : ∀ qa d, 0 < d → same_upto_with O qa P d a' b' =
      decide (∃ fuel : Int, O.value_eq P fuel a' b' = .Ok true))
    (ha : Rel O P N R E T0 S k a a') (hb : Rel O P N R E T0 S k b b')
    (ht : ∃ r, Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) r) :
    SameUp O Ps P a a' b b' := SameUp.nonpos fun qa _ d hd => by
  rw [la d hd, la' qa d hd, decide_eq_decide]
  obtain ⟨r, N0, hN0⟩ := ht
  obtain ⟨m, _, e⟩ := hB.value_eq a a' b b' _ ha hb (hN0 N0 (Int.le_refl _))
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨m, _, e⟩ := hB.value_eq a a' b b' _ ha hb h
    exact ⟨m, e m (Int.le_refl m)⟩
  · rintro ⟨n, h⟩
    have e1 := (Inox.Bridge.value_eq_mono_all hB.sound (Int.le_max_left n m) a' b').ok h
    rw [e (max n m) (Int.le_max_right n m)] at e1
    cases e1
    exact ⟨N0, hN0 N0 (Int.le_refl _)⟩

theorem all_sameUp {qa : Question → Bool} {d : Int} :
    ∀ {ks : List Kind} {vs vs' ws ws' : List Value},
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
    Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws') →
    (∀ k ∈ ks, ∀ a a' b b', a ∈ vs → b ∈ ws → Rel O P N R E T0 S k a a' →
      Rel O P N R E T0 S k b b' →
        same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b') →
    all_same_upto_with O O.answer Ps d vs ws = all_same_upto_with O qa P d vs' ws'
  | [], _, _, _, _, h1, h2, _ => by cases h1; cases h2; simp only [all_same_upto_with]
  | k :: ks, _, _, _, _, h1, h2, h => by
    cases h1 with
    | tupleCons a1 r1 =>
    cases h2 with
    | tupleCons a2 r2 =>
    simp only [all_same_upto_with]
    rw [h k (by simp) _ _ _ _ (by simp) (by simp) a1 a2,
      all_sameUp r1 r2 fun k hk a a' b b' ha hb =>
        h k (by simp [hk]) a a' b b' (by simp [ha]) (by simp [hb])]

/-- `fo_sameUp`, for values of a size below `n`. -/
theorem fo_sameUp_size (hB : EqBase O Ps P N R E T0 S eq b1 b2)
    (el : ∀ i, S.foElem i = true → ∀ a a' b b', R i a a' → R i b b' → SameUp O Ps P a a' b b')
    (elS : ∀ i, S.foElem i = true → ∀ a b, Dom (R i) a → Dom (R i) b → ∀ d, 0 < d →
      same_upto_with O O.answer Ps d a b = E i a b)
    {A : Id → Bool} (hA : S.fo A) :
    ∀ (n : Nat) {k : Kind}, FK S A k → ∀ {a a' b b' : Value}, sizeOf a < n →
      sizeOf b < n → Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
        SameUp O Ps P a a' b b' := by
  have hO := hB.sound
  have tot : ∀ {k : Kind}, FK S A k → ∀ {a a' b b' : Value}, Rel O P N R E T0 S k a a' →
      Rel O P N R E T0 S k b b' → ∃ r, Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) r :=
    fun hk _ _ _ _ ha hb => ⟨_, ((rel_keyEq hO hB.keyS hB.quot hB.keyMaps hB.ctorS hB.pctorS hA hk.1 hk.2).eq
      _ _ ⟨_, ha⟩ ⟨_, hb⟩).ev⟩
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ n ih =>
  intro k hk a a' b b' hna hnb ha hb
  have ha0 := ha
  -- values of constructors
  have adt : ∀ {C : Id → Option (List Kind)} {c c2 : Id} {ks ks' : List Kind}
      {tps tps' ups ups' : List Ty} {vs vs' ws ws' : List Value},
      sizeOf (Value.ADTV c tps vs) < n + 1 → sizeOf (Value.ADTV c2 ups ws) < n + 1 →
      C c = some ks → C c2 = some ks' → sort_equality Ps c = none → sort_equality P c = none →
      FK S A (.tuple ks) → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      Rel O P N R E T0 S (.tuple ks') (.TupleV ws) (.TupleV ws') →
      SameUp O Ps P (.ADTV c tps vs) (.ADTV c tps' vs') (.ADTV c2 ups ws) (.ADTV c2 ups' ws') := by
    intro C c c2 ks ks' tps tps' ups ups' vs vs' ws ws' hn hn' hc hc2 e1 e2 hks h1 h2
    refine SameUp.nonpos fun qa hqa d hd => ?_
    rw [same_upto_adt hd e1, same_upto_adt hd e2]
    by_cases hcd : c = c2
    · subst hcd
      rw [hc] at hc2
      cases hc2
      rw [all_sameUp h1 h2 fun k hk a a' b b' ha hb r1 r2 => ih (hks.mem k hk) (by
        have := List.sizeOf_lt_of_mem ha
        simp at hn
        omega) (by
        have := List.sizeOf_lt_of_mem hb
        simp at hn'
        omega) r1 r2 qa hqa d]
    · simp [hcd]
  cases ha with
  | elem i _ _ h => cases hb with | elem _ _ _ h' => exact el i hk.elem _ _ _ _ h h'
  | closure | const | prop => simp [FK, foKind] at hk
  | int m =>
    exact leaf_sameUp hB (fun d hd => same_upto_leaf hd (a := .IntV m) trivial _)
      (fun _ d hd => same_upto_leaf hd (a := .IntV m) trivial _) ha0 hb (tot hk ha0 hb)
  | bool c =>
    exact leaf_sameUp hB (fun d hd => same_upto_leaf hd (a := .BoolV c) trivial _)
      (fun _ d hd => same_upto_leaf hd (a := .BoolV c) trivial _) ha0 hb (tot hk ha0 hb)
  | other c m =>
    exact leaf_sameUp hB (fun d hd => same_upto_leaf hd (a := .GenericV c m) trivial _)
      (fun _ d hd => same_upto_leaf hd (a := .GenericV c m) trivial _) ha0 hb (tot hk ha0 hb)
  | prim c _ h =>
    exact leaf_sameUp hB (fun d hd => same_upto_leaf hd (leafV_prim h) _)
      (fun _ d hd => same_upto_leaf hd (leafV_prim h) _) ha0 hb (tot hk ha0 hb)
  | bag i t xs c args hxs henc hc ht hto hfo =>
    cases hb with
    | bag _ u ys c' args' hys henc' hc' hu hto' =>
      exact leaf_sameUp hB
        (fun d hd => bag_same (hB.keyS i hfo) (fun x y hx hy => elS i hfo x y hx hy d hd) hO hd hxs hys t u)
        (fun _ d hd => same_upto_eq_adt hd (sort_equality_bag hB.wrap) _ _ _) ha0
        (.bag i u ys c' args' hys henc' hc' hu hto' hfo)
        (tot hk ha0 (.bag i u ys c' args' hys henc' hc' hu hto' hfo))
  | tupleNil =>
    cases hb
    refine SameUp.nonpos fun qa _ d hd => ?_
    rw [same_upto_tuple hd, same_upto_tuple hd]
    simp only [all_same_upto_with]
  | tupleCons h1 h2 =>
    cases hb with
    | tupleCons h3 h4 =>
    refine SameUp.nonpos fun qa hqa d hd => ?_
    rw [same_upto_tuple hd, same_upto_tuple hd]
    refine all_sameUp (.tupleCons h1 h2) (.tupleCons h3 h4) fun k hk' a a' b b' ha hb r1 r2 =>
      ih (hk.mem k hk') ?_ ?_ r1 r2 qa hqa d
    · have := List.sizeOf_lt_of_mem ha
      simp at hna this ⊢
      omega
    · have := List.sizeOf_lt_of_mem hb
      simp at hnb this ⊢
      omega
  | @adt c s fs tps tps' vs vs' h hr htps =>
    have hcS := sort_equality_ctorQ (hB.ctorS _ _ _ h)
    have hcP := sort_equality_ctorQ (hB.ctor _ _ _ h)
    cases hq : S.eqs s with
    | some f =>
      rw [hq] at hcS hcP
      have hb0 := hb
      cases hb with
      | @adt d _ fs' ups ups' ws ws' h' hr' hups =>
      exact leaf_sameUp hB (fun d hd => same_upto_eq_adt hd hcS _ _ _)
        (fun _ d hd => same_upto_eq_adt hd hcP _ _ _) ha0 hb0
        (hB.quot.total s (by simp [hq]) _ _ _ _ ha0 hb0)
    | none =>
    rw [hq] at hcS hcP
    cases hb with
    | @adt d _ fs' ups ups' ws ws' h' hr' hups =>
    exact adt (C := fun c => (S.ctors c).map fun p => p.2.map Prod.snd) hna hnb (by simp [h])
      (by simp [h']) hcS hcP (hk.adt hA h) hr hr'
  | @app c s fs ks tps tps' vs vs' h hr htps hnb0 =>
    cases hb with
    | @app d _ fs' _ ups ups' ws ws' h' hr' hups hnb' =>
    exact adt (C := fun c => (S.pctors c).map fun p => (substFields ks p.2).map Prod.snd) hna hnb
      (by simp [h]) (by simp [h']) (sort_equality_ctor (hB.pctorS _ _ _ h))
      (sort_equality_ctor (hB.pctor _ _ _ h))
      (hk.app hA h) hr hr'
  | @set k0 t t' xs xs' hl h ht =>
    cases hb with
    | set u u' ys ys' hl' h' hu =>
    replace hk := hk.set
    refine SameUp.nonpos fun qa hqa d hd => ?_
    have e1 := each_iff.2 ⟨hl, h⟩
    have e2 := each_iff.2 ⟨hl', h'⟩
    rw [same_upto_set hd, same_upto_set hd,
      subset_transport e1 e2 fun x x' y y' hx hy r1 r2 => ih hk (by
        have := List.sizeOf_lt_of_mem hx
        simp at hna; omega) (by
        have := List.sizeOf_lt_of_mem hy
        simp at hnb; omega) r1 r2 qa hqa d,
      subset_transport e2 e1 fun x x' y y' hx hy r1 r2 => ih hk (by
        have := List.sizeOf_lt_of_mem hx
        simp at hnb; omega) (by
        have := List.sizeOf_lt_of_mem hy
        simp at hna; omega) r1 r2 qa hqa d]
  | @map kk kv kt kt' vt vt' xs xs' d0 d0' hl hks hws hd0 hkt hvt =>
    cases hb with
    | map ut ut' wt wt' ys ys' e0 e0' hl' hks' hws' he0 hut hwt _ =>
    replace hk := hk.map
    refine SameUp.nonpos fun qa hqa d hd => ?_
    let Kp : Value → Prop := fun x => sizeOf x < n
    have each : ∀ {zs zs' : List MapEntry}, zs.length = zs'.length →
        (∀ k w k' w', (MapEntry.MapEntry k w, MapEntry.MapEntry k' w') ∈ zs.zip zs' →
          Rel O P N R E T0 S kk k k') →
        (∀ k w k' w', (MapEntry.MapEntry k w, MapEntry.MapEntry k' w') ∈ zs.zip zs' →
          Rel O P N R E T0 S kv w w') →
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) zs zs' :=
      fun hl h1 h2 => each_iff.2 ⟨hl, fun
        | .MapEntry k w, .MapEntry k' w', hm => ⟨h1 k w k' w' hm, h2 k w k' w' hm⟩⟩
    have sz : ∀ {zs : List MapEntry} {t1 t2 : Ty} {e : Value},
        sizeOf (Value.MapV t1 t2 zs e) < n + 1 → EntriesOf Kp Kp zs := by
      intro zs t1 t2 e hz k w hm
      have := List.sizeOf_lt_of_mem hm
      simp at this hz
      exact ⟨by simp only [Kp]; omega, by simp only [Kp]; omega⟩
    have hK : ∀ a a' b b', Kp a → Kp b → Rel O P N R E T0 S kk a a' →
        Rel O P N R E T0 S kk b b' →
        same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b' :=
      fun a a' b b' ha hb r1 r2 => ih hk.1 ha hb r1 r2 qa hqa d
    have hV : ∀ a a' b b', Kp a → Kp b → Rel O P N R E T0 S kv a a' →
        Rel O P N R E T0 S kv b b' →
        same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b' :=
      fun a a' b b' ha hb r1 r2 => ih hk.2 ha hb r1 r2 qa hqa d
    have kd : Kp d0 := by simp only [Kp]; simp at hna; omega
    have ke : Kp e0 := by simp only [Kp]; simp at hnb; omega
    have hcv := rel_covers hB hkt (each hl hks hws) (each hl' hks' hws')
    rw [same_upto_map hd, same_upto_map hd, hcv, hV _ _ _ _ kd ke hd0 he0,
      entries_transport hK hV ke he0 (each hl' hks' hws') (sz hnb) .nil (fun _ _ h => by cases h)
        (each hl hks hws) (sz hna),
      entries_transport hK hV kd hd0 (each hl hks hws) (sz hna) .nil (fun _ _ h => by cases h)
        (each hl' hks' hws') (sz hnb)]

end FoBoth

/-! ## The elements of the stages of `BagStages` -/

section Stages
variable {O : Oracle} {Ps P : Program} {N : Names} {T0 : Nat → Ty} {S : Sig}
  {κ : Nat → Kind} {eq b1 b2 : Id}

open Classical in
/-- The elements of each stage are the same in the input where `Equals` says they are, and where
their encodings are the same. -/
theorem stage_same (hO : O.Sound)
    (ok : ∀ n, EqBase O Ps P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S eq b1 b2)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps) {A : Id → Bool}
    (hA : S.fo A) (hfo : ∀ i, S.foElem i = true → FK S A (κ i)) :
    ∀ n i, S.foElem i = true → ∀ a a' b b', stage O Ps P N T0 S κ n i a a' → stage O Ps P N T0 S κ n i b b' →
      (∀ d, 0 < d → same_upto_with O O.answer Ps d a b = veq O Ps a b) ∧
        SameUp O Ps P a a' b b' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact h.elim
  | succ n ih =>
    intro i hi a a' b b' ha hb
    have elS : ∀ i, S.foElem i = true → ∀ a b, Dom (stage O Ps P N T0 S κ n i) a →
        Dom (stage O Ps P N T0 S κ n i) b →
        ∀ d, 0 < d → same_upto_with O O.answer Ps d a b = veq O Ps a b :=
      fun i hi a b ⟨_, h1⟩ ⟨_, h2⟩ d hd => (ih i hi _ _ _ _ h1 h2).1 d hd
    have ha' : Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (κ i) a a' := ha
    have hb' : Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (κ i) b b' := hb
    exact ⟨fun d hd => fo_same_size hO (ok n).keyS (ok n).quot (ok n).keyMaps cS pS hA elS (sizeOf a + sizeOf b + 1)
        (hfo i hi) (by omega) (by omega) ⟨_, ha'⟩ ⟨_, hb'⟩ d hd,
      fo_sameUp_size (ok n) (fun i hi a a' b b' h1 h2 => (ih i hi _ _ _ _ h1 h2).2) elS hA
        (sizeOf a + sizeOf b + 1) (hfo i hi) (by omega) (by omega) ha' hb'⟩

end Stages

end Inox.Encoded
