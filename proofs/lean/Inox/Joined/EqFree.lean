/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameUptoWith
public import Inox.KeysInf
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
# Values that programs of the same datatypes compare alike

`eqFree`: values without closures, propositions, or data of sorts with an equality of their own. Programs of
the same constructors and sorts compare these alike, at each fuel (`value_eq_eqFree`), and have the same ones
of them the same up to each depth, with any answers (`same_upto_eqFree`), as neither reads functions,
interpretations or answers. The values of first-order types are such values (`eqFree_of_fo`), whatever the
types of the keys of their maps, so the callers need no check of these (`FoKeys`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

mutual
/-- Whether the value holds no closure, no proposition, and no data of a sort with an equality of its own. -/
def eqFree (P : Program) : Value → Bool
  | .TupleV xs | .SetV _ xs => eqFrees P xs
  | .BagV _ xs => eqFreeBag P xs
  | .MapV _ _ xs d => eqFreeM P xs && eqFree P d
  | .ADTV c _ xs => (sort_equality P c).isNone && eqFrees P xs
  | .ClosureV _ _ _ | .PropV _ _ => false
  | _ => true
/-- `eqFree` of each value. -/
def eqFrees (P : Program) : List Value → Bool
  | [] => true
  | x :: xs => eqFree P x && eqFrees P xs
/-- `eqFree` of the elements of a bag. -/
def eqFreeBag (P : Program) : List BagEntry → Bool
  | [] => true
  | .BagEntry x _ :: xs => eqFree P x && eqFreeBag P xs
/-- `eqFree` of the keys and values of a map. -/
def eqFreeM (P : Program) : List MapEntry → Bool
  | [] => true
  | .MapEntry k v :: xs => eqFree P k && eqFree P v && eqFreeM P xs
end

theorem eqFrees_iff {P : Program} : ∀ {xs : List Value}, eqFrees P xs = true ↔ ∀ x ∈ xs, eqFree P x = true
  | [] => by simp [eqFrees]
  | x :: xs => by simp [eqFrees, eqFrees_iff (xs := xs)]

theorem eqFreeBag_iff {P : Program} : ∀ {xs : List BagEntry},
    eqFreeBag P xs = true ↔ ∀ x k, .BagEntry x k ∈ xs → eqFree P x = true
  | [] => by simp [eqFreeBag]
  | .BagEntry x k :: xs => by
    simp only [eqFreeBag, Bool.and_eq_true, eqFreeBag_iff (xs := xs), List.mem_cons, BagEntry.BagEntry.injEq]
    exact ⟨fun h y m hm => hm.elim (fun e => e.1 ▸ h.1) (h.2 y m),
      fun h => ⟨h x k (.inl ⟨rfl, rfl⟩), fun y m hm => h y m (.inr hm)⟩⟩

theorem eqFreeBag_elems {P : Program} : ∀ {xs : List BagEntry}, (∀ x ∈ bag_elems xs, eqFree P x = true) →
    eqFreeBag P xs = true
  | [], _ => rfl
  | .BagEntry x k :: xs, h => by
    simp only [bag_elems, List.mem_cons] at h
    simp only [eqFreeBag, h x (.inl rfl), eqFreeBag_elems (xs := xs) fun y hy => h y (.inr hy), Bool.and_self]

theorem eqFreeM_iff {P : Program} : ∀ {xs : List MapEntry},
    eqFreeM P xs = true ↔ ∀ k v, .MapEntry k v ∈ xs → eqFree P k = true ∧ eqFree P v = true
  | [] => by simp [eqFreeM]
  | .MapEntry x w :: xs => by
    simp only [eqFreeM, Bool.and_eq_true, eqFreeM_iff (xs := xs), List.mem_cons, MapEntry.MapEntry.injEq]
    exact ⟨fun h k v hm => hm.elim (fun e => e.1 ▸ e.2 ▸ h.1) (h.2 k v),
      fun h => ⟨h x w (.inl ⟨rfl, rfl⟩), fun k v hm => h k v (.inr hm)⟩⟩

/-! ## Comparisons -/

section Lists
variable {O : Oracle} (hO : O.SoundRest) {P P' : Program} {n : Int} {S : Value → Prop}
  (hE : ∀ a b, S a → S b → O.value_eq P n a b = O.value_eq P' n a b)
include hO hE

theorem values_eq_alike : ∀ {xs ys : List Value}, (∀ x ∈ xs, S x) → (∀ y ∈ ys, S y) →
    O.values_eq P n xs ys = O.values_eq P' n xs ys
  | [], ys, _, _ => by rw [hO.values_eq, hO.values_eq P']
  | x :: xs, [], _, _ => by rw [hO.values_eq, hO.values_eq P']
  | x :: xs, y :: ys, hx, hy => by
    rw [hO.values_eq, hO.values_eq P']
    simp only [hE x y (hx x (.head _)) (hy y (.head _)),
      values_eq_alike (fun z hz => hx z (.tail _ hz)) (fun z hz => hy z (.tail _ hz))]

theorem set_contains_alike {v : Value} (hv : S v) : ∀ {xs : List Value}, (∀ x ∈ xs, S x) →
    O.set_contains P n xs v = O.set_contains P' n xs v
  | [], _ => by rw [hO.set_contains, hO.set_contains P']
  | x :: xs, hx => by
    rw [hO.set_contains, hO.set_contains P']
    simp only [hE x v (hx x (.head _)) hv, set_contains_alike hv fun z hz => hx z (.tail _ hz)]

theorem subset_alike {ys : List Value} (hy : ∀ y ∈ ys, S y) : ∀ {xs : List Value}, (∀ x ∈ xs, S x) →
    O.subset P n xs ys = O.subset P' n xs ys
  | [], _ => by rw [hO.subset, hO.subset P']
  | x :: xs, hx => by
    rw [hO.subset, hO.subset P']
    simp only [set_contains_alike hO hE (hx x (.head _)) hy, subset_alike hy fun z hz => hx z (.tail _ hz)]

theorem bag_get_alike {v : Value} (hv : S v) : ∀ {xs : List BagEntry}, (∀ x k, .BagEntry x k ∈ xs → S x) →
    O.bag_get P n xs v = O.bag_get P' n xs v
  | [], _ => by rw [hO.bag_get, hO.bag_get P']
  | .BagEntry x k :: xs, hx => by
    rw [hO.bag_get, hO.bag_get P']
    simp only [hE x v (hx x k (.head _)) hv, bag_get_alike hv fun z m hz => hx z m (.tail _ hz)]

theorem sub_bag_alike {ys : List BagEntry} (hy : ∀ x k, .BagEntry x k ∈ ys → S x) :
    ∀ {xs : List BagEntry}, (∀ x k, .BagEntry x k ∈ xs → S x) → O.sub_bag P n xs ys = O.sub_bag P' n xs ys
  | [], _ => by rw [hO.sub_bag, hO.sub_bag P']
  | .BagEntry x k :: xs, hx => by
    rw [hO.sub_bag, hO.sub_bag P']
    simp only [bag_get_alike hO hE (hx x k (.head _)) hy, sub_bag_alike hy fun z m hz => hx z m (.tail _ hz)]

theorem map_get_alike {k d : Value} (hk : S k) (hd : S d) : ∀ {xs : List MapEntry},
    (∀ x v, .MapEntry x v ∈ xs → S x ∧ S v) →
      O.map_get P n xs k d = O.map_get P' n xs k d ∧ ∀ a, O.map_get P' n xs k d = .Ok a → S a
  | [], _ => by
    rw [hO.map_get, hO.map_get P']
    exact ⟨rfl, fun a h => by cases h; exact hd⟩
  | .MapEntry x v :: xs, hx => by
    obtain ⟨h1, h2⟩ := map_get_alike hk hd (xs := xs) fun z m hz => hx z m (.tail _ hz)
    rw [hO.map_get, hO.map_get P']
    simp only [hE x k (hx x v (.head _)).1 hk, h1, true_and]
    intro a h
    split at h
    · split at h
      · cases h; exact (hx x v (.head _)).2
      · exact h2 a h
    · cases h
    · cases h

theorem same_entries_alike {xs ys : List MapEntry} {d e : Value} (hd : S d) (he : S e)
    (hx : ∀ x v, .MapEntry x v ∈ xs → S x ∧ S v) (hy : ∀ x v, .MapEntry x v ∈ ys → S x ∧ S v) :
    ∀ {ks : List MapEntry}, (∀ x v, .MapEntry x v ∈ ks → S x ∧ S v) →
      O.same_entries P n ks xs d ys e = O.same_entries P' n ks xs d ys e
  | [], _ => by rw [hO.same_entries, hO.same_entries P']
  | .MapEntry k v :: ks, hk => by
    obtain ⟨h1, h2⟩ := map_get_alike hO hE (hk k v (.head _)).1 hd hx
    obtain ⟨h3, h4⟩ := map_get_alike hO hE (hk k v (.head _)).1 he hy
    rw [hO.same_entries, hO.same_entries P']
    dsimp only
    rw [h1, h3, same_entries_alike hd he hx hy fun z m hz => hk z m (.tail _ hz)]
    cases h5 : O.map_get P' n xs k d with
    | Ok a =>
      cases h6 : O.map_get P' n ys k e with
      | Ok b => simp only [hE a b (h2 a h5) (h4 b h6)]
      | _ => rfl
    | _ => rfl

theorem distinct_keys_alike : ∀ {xs : List MapEntry} {acc : List Value},
    (∀ x v, .MapEntry x v ∈ xs → S x ∧ S v) → (∀ a ∈ acc, S a) →
      distinct_keys O P n acc xs = distinct_keys O P' n acc xs
  | [], _, _, _ => by rw [distinct_keys, distinct_keys]
  | .MapEntry k v :: xs, acc, hx, ha => by
    have hk := (hx k v (.head _)).1
    have hx' := fun z m hz => hx z m (.tail _ hz)
    rw [distinct_keys, distinct_keys]
    simp only [set_contains_alike hO hE hk ha, distinct_keys_alike hx' ha,
      distinct_keys_alike (acc := k :: acc) hx' fun a h => (List.mem_cons.mp h).elim (· ▸ hk) (ha a)]
end Lists

theorem keys_cover_alike {O : Oracle} (hO : O.SoundRest) {fs fs' : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is is' : List Interpretation} {eq eq' : FunctionEquality} {ft ft' : FunctionTypes}
    {n : Int} {S : Value → Prop} (hE : ∀ a b, S a → S b →
      O.value_eq (.Program fs cs ss is eq ft) n a b = O.value_eq (.Program fs' cs ss is' eq' ft') n a b)
    {t : Ty} {xs ys : List MapEntry} (hx : ∀ x v, .MapEntry x v ∈ xs → S x ∧ S v)
    (hy : ∀ x v, .MapEntry x v ∈ ys → S x ∧ S v) :
    keys_cover O (.Program fs cs ss is eq ft) n t xs ys =
      keys_cover O (.Program fs' cs ss is' eq' ft') n t xs ys := by
  simp only [keys_cover, distinct_keys_alike hO hE (xs := append_entries xs ys) (acc := [])
    (fun x v h => (mem_append_entries.mp h).elim (hx x v) (hy x v)) (fun _ h => by cases h)]

section Alike
variable {O : Oracle} {fs fs' : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is is' : List Interpretation} {eq eq' : FunctionEquality} {ft ft' : FunctionTypes}

/-- Programs of the same constructors and sorts compare the values of `eqFree` alike. -/
theorem value_eq_eqFree (hO : O.SoundRest) {n : Int} {a b : Value}
    (ha : eqFree (.Program fs cs ss is eq ft) a = true) (hb : eqFree (.Program fs cs ss is eq ft) b = true) :
    O.value_eq (.Program fs cs ss is eq ft) n a b = O.value_eq (.Program fs' cs ss is' eq' ft') n a b := by
  suffices h : ∀ s a b, (eqFree (.Program fs cs ss is eq ft) a = true ∧ sizeOf a < s) →
      (eqFree (.Program fs cs ss is eq ft) b = true ∧ sizeOf b < s) →
      O.value_eq (.Program fs cs ss is eq ft) n a b = O.value_eq (.Program fs' cs ss is' eq' ft') n a b from
    h (max (sizeOf a) (sizeOf b) + 1) a b ⟨ha, by omega⟩ ⟨hb, by omega⟩
  intro s
  induction s with
  | zero => intro a b h; omega
  | succ s ih =>
    intro a b ⟨ha, hsa⟩ ⟨hb, hsb⟩
    rw [hO.value_eq, hO.value_eq (.Program fs' cs ss is' eq' ft')]
    cases a <;> cases b <;> (try rfl)
    case TupleV xs ys =>
      simp only [eqFree, eqFrees_iff, Value.TupleV.sizeOf_spec] at ha hb hsa hsb
      exact values_eq_alike hO ih
        (fun x hx => ⟨ha x hx, by have := List.sizeOf_lt_of_mem hx; omega⟩)
        (fun x hx => ⟨hb x hx, by have := List.sizeOf_lt_of_mem hx; omega⟩)
    case SetV _ xs _ ys =>
      simp only [eqFree, eqFrees_iff, Value.SetV.sizeOf_spec] at ha hb hsa hsb
      have hx := fun x hx => And.intro (ha x hx) (show sizeOf x < s by have := List.sizeOf_lt_of_mem hx; omega)
      have hy := fun x hx => And.intro (hb x hx) (show sizeOf x < s by have := List.sizeOf_lt_of_mem hx; omega)
      simp only [subset_alike hO ih hy hx, subset_alike hO ih hx hy]
    case BagV _ xs _ ys =>
      simp only [eqFree, eqFreeBag_iff, Value.BagV.sizeOf_spec] at ha hb hsa hsb
      have hx := fun x k hx => And.intro (ha x k hx) (show sizeOf x < s by
        have := List.sizeOf_lt_of_mem hx; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega)
      have hy := fun x k hx => And.intro (hb x k hx) (show sizeOf x < s by
        have := List.sizeOf_lt_of_mem hx; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega)
      simp only [sub_bag_alike hO ih hy hx, sub_bag_alike hO ih hx hy]
    case MapV k _ xs d _ _ ys e =>
      simp only [eqFree, eqFreeM_iff, Bool.and_eq_true, Value.MapV.sizeOf_spec] at ha hb hsa hsb
      have hx := fun x v (hx : MapEntry.MapEntry x v ∈ xs) =>
        And.intro (And.intro (ha.1 x v hx).1 (show sizeOf x < s by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega))
        (And.intro (ha.1 x v hx).2 (show sizeOf v < s by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega))
      have hy := fun x v (hx : MapEntry.MapEntry x v ∈ ys) =>
        And.intro (And.intro (hb.1 x v hx).1 (show sizeOf x < s by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega))
        (And.intro (hb.1 x v hx).2 (show sizeOf v < s by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega))
      have hd := And.intro ha.2 (show sizeOf d < s by omega)
      have he := And.intro hb.2 (show sizeOf e < s by omega)
      simp only [ih d e hd he, same_entries_alike hO ih hd he hx hy hx, same_entries_alike hO ih hd he hx hy hy,
        keys_cover_alike hO ih hx hy]
    case ADTV c _ xs d _ ys =>
      simp only [eqFree, eqFrees_iff, Bool.and_eq_true, Option.isNone_iff_eq_none, Value.ADTV.sizeOf_spec]
        at ha hb hsa hsb
      have hc : sort_equality (.Program fs' cs ss is' eq' ft') c = none := ha.1
      simp only [ha.1, hc, values_eq_alike hO ih
        (fun x hx => ⟨ha.2 x hx, by have := List.sizeOf_lt_of_mem hx; omega⟩)
        (fun x hx => ⟨hb.2 x hx, by have := List.sizeOf_lt_of_mem hx; omega⟩)]
end Alike

/-! ## Values that are the same up to a depth -/

section SameLists
variable {O : Oracle} {qa qa' : Question → Bool} {P P' : Program} {n : Int} {S : Value → Prop}
  (hE : ∀ a b, S a → S b → same_upto_with O qa P n a b = same_upto_with O qa' P' n a b)
include hE

theorem all_same_alike : ∀ {xs ys : List Value}, (∀ x ∈ xs, S x) → (∀ y ∈ ys, S y) →
    all_same_upto_with O qa P n xs ys = all_same_upto_with O qa' P' n xs ys
  | [], _, _, _ => by rw [all_same_upto_with.eq_def, all_same_upto_with.eq_def]
  | _ :: _, [], _, _ => by rw [all_same_upto_with.eq_def, all_same_upto_with.eq_def]
  | x :: xs, y :: ys, hx, hy => by
    rw [all_same_upto_with.eq_def, all_same_upto_with.eq_def]
    simp only [hE x y (hx x (.head _)) (hy y (.head _)),
      all_same_alike (fun z hz => hx z (.tail _ hz)) (fun z hz => hy z (.tail _ hz))]

theorem same_member_alike {v : Value} (hv : S v) : ∀ {xs : List Value}, (∀ x ∈ xs, S x) →
    same_member_with O qa P n xs v = same_member_with O qa' P' n xs v
  | [], _ => by rw [same_member_with.eq_def, same_member_with.eq_def]
  | x :: xs, hx => by
    rw [same_member_with.eq_def, same_member_with.eq_def]
    simp only [hE v x hv (hx x (.head _)), same_member_alike hv fun z hz => hx z (.tail _ hz)]

theorem same_subset_alike {ys : List Value} (hy : ∀ y ∈ ys, S y) : ∀ {xs : List Value}, (∀ x ∈ xs, S x) →
    same_subset_with O qa P n xs ys = same_subset_with O qa' P' n xs ys
  | [], _ => by rw [same_subset_with.eq_def, same_subset_with.eq_def]
  | x :: xs, hx => by
    rw [same_subset_with.eq_def, same_subset_with.eq_def]
    simp only [same_member_alike hE (hx x (.head _)) hy, same_subset_alike hy fun z hz => hx z (.tail _ hz)]

theorem same_count_alike {v : Value} (hv : S v) : ∀ {xs : List BagEntry}, (∀ x k, .BagEntry x k ∈ xs → S x) →
    same_count_with O qa P n xs v = same_count_with O qa' P' n xs v
  | [], _ => by rw [same_count_with.eq_def, same_count_with.eq_def]
  | .BagEntry x k :: xs, hx => by
    rw [same_count_with.eq_def, same_count_with.eq_def]
    simp only [hE v x hv (hx x k (.head _)), same_count_alike hv fun z m hz => hx z m (.tail _ hz)]

theorem same_element_alike {v : Value} (hv : S v) : ∀ {xs : List BagEntry}, (∀ x k, .BagEntry x k ∈ xs → S x) →
    same_element_with O qa P n xs v = same_element_with O qa' P' n xs v
  | [], _ => by rw [same_element_with.eq_def, same_element_with.eq_def]
  | .BagEntry x k :: xs, hx => by
    rw [same_element_with.eq_def, same_element_with.eq_def]
    simp only [hE v x hv (hx x k (.head _)), same_element_alike hv fun z m hz => hx z m (.tail _ hz)]

theorem same_counts_alike {ys : List BagEntry} (hy : ∀ x k, .BagEntry x k ∈ ys → S x) :
    ∀ {xs seen : List BagEntry}, (∀ x k, .BagEntry x k ∈ xs → S x) → (∀ x k, .BagEntry x k ∈ seen → S x) →
      same_counts_with O qa P n seen xs ys = same_counts_with O qa' P' n seen xs ys
  | [], _, _, _ => by rw [same_counts_with.eq_def, same_counts_with.eq_def]
  | .BagEntry x k :: xs, seen, hx, hs => by
    have hx0 := hx x k (.head _)
    have hx' := fun z m hz => hx z m (.tail _ hz)
    rw [same_counts_with.eq_def, same_counts_with.eq_def]
    simp only [same_element_alike hE hx0 hs, same_count_alike hE hx0 hx', same_count_alike hE hx0 hy,
      same_counts_alike hy (seen := .BagEntry x k :: seen) hx' fun z m hz => (List.mem_cons.mp hz).elim
        (fun e => by cases e; exact hx0) (hs z m)]

theorem same_key_alike {k : Value} (hk : S k) : ∀ {xs : List MapEntry},
    (∀ x v, .MapEntry x v ∈ xs → S x ∧ S v) → same_key_with O qa P n xs k = same_key_with O qa' P' n xs k
  | [], _ => by rw [same_key_with.eq_def, same_key_with.eq_def]
  | .MapEntry x v :: xs, hx => by
    rw [same_key_with.eq_def, same_key_with.eq_def]
    simp only [hE k x hk (hx x v (.head _)).1, same_key_alike hk fun z m hz => hx z m (.tail _ hz)]

theorem same_entry_alike {k v e : Value} (hk : S k) (hv : S v) (he : S e) : ∀ {ys : List MapEntry},
    (∀ x v, .MapEntry x v ∈ ys → S x ∧ S v) →
      same_entry_with O qa P n ys e k v = same_entry_with O qa' P' n ys e k v
  | [], _ => by rw [same_entry_with.eq_def, same_entry_with.eq_def]; exact hE v e hv he
  | .MapEntry x w :: ys, hy => by
    rw [same_entry_with.eq_def, same_entry_with.eq_def]
    simp only [hE k x hk (hy x w (.head _)).1, hE v w hv (hy x w (.head _)).2,
      same_entry_alike hk hv he fun z m hz => hy z m (.tail _ hz)]

theorem same_entries_of_alike {ys : List MapEntry} {e : Value} (hy : ∀ x v, .MapEntry x v ∈ ys → S x ∧ S v)
    (he : S e) : ∀ {xs seen : List MapEntry}, (∀ x v, .MapEntry x v ∈ xs → S x ∧ S v) →
      (∀ x v, .MapEntry x v ∈ seen → S x ∧ S v) →
      same_entries_of_with O qa P n seen xs ys e = same_entries_of_with O qa' P' n seen xs ys e
  | [], _, _, _ => by rw [same_entries_of_with.eq_def, same_entries_of_with.eq_def]
  | .MapEntry k v :: xs, seen, hx, hs => by
    have hx0 := hx k v (.head _)
    rw [same_entries_of_with.eq_def, same_entries_of_with.eq_def]
    simp only [same_key_alike hE hx0.1 hs, same_entry_alike hE hx0.1 hx0.2 he hy,
      same_entries_of_alike hy he (seen := .MapEntry k v :: seen) (fun z m hz => hx z m (.tail _ hz))
        fun z m hz => (List.mem_cons.mp hz).elim (fun e => by cases e; exact hx0) (hs z m)]
end SameLists

section SameAlike
variable {O : Oracle} {fs fs' : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is is' : List Interpretation} {eq eq' : FunctionEquality} {ft ft' : FunctionTypes}

/-- Programs of the same constructors and sorts have the same values of `eqFree` the same up to each depth, with
any answers. -/
theorem same_upto_eqFree (hO : O.SoundRest) {qa qa' : Question → Bool} {n : Int} {a b : Value}
    (ha : eqFree (.Program fs cs ss is eq ft) a = true) (hb : eqFree (.Program fs cs ss is eq ft) b = true) :
    same_upto_with O qa (.Program fs cs ss is eq ft) n a b =
      same_upto_with O qa' (.Program fs' cs ss is' eq' ft') n a b := by
  suffices h : ∀ s a b, (eqFree (.Program fs cs ss is eq ft) a = true ∧ sizeOf a < s) →
      (eqFree (.Program fs cs ss is eq ft) b = true ∧ sizeOf b < s) →
      same_upto_with O qa (.Program fs cs ss is eq ft) n a b =
        same_upto_with O qa' (.Program fs' cs ss is' eq' ft') n a b from
    h (max (sizeOf a) (sizeOf b) + 1) a b ⟨ha, by omega⟩ ⟨hb, by omega⟩
  intro s
  induction s with
  | zero => intro a b h; omega
  | succ s ih =>
    intro a b ⟨ha, hsa⟩ ⟨hb, hsb⟩
    have hv := fun n => value_eq_eqFree hO (n := n) (fs' := fs') (is' := is') (eq' := eq') (ft' := ft') ha hb
    rw [same_upto_with.eq_def, same_upto_with.eq_def]
    by_cases hn : n ≤ 0
    · rw [dite_eq_left hn, dite_eq_left hn]
    rw [dite_eq_right hn, dite_eq_right hn]
    cases a <;> simp only [eqFree, Bool.false_eq_true] at ha <;>
      (try exact decide_eq_decide.mpr (exists_congr fun m => by rw [hv m]))
    case TupleV xs =>
      cases b <;> try rfl
      simp only [eqFree, eqFrees_iff, Value.TupleV.sizeOf_spec] at ha hb hsa hsb
      exact all_same_alike ih
        (fun x hx => ⟨ha x hx, by have := List.sizeOf_lt_of_mem hx; omega⟩)
        (fun x hx => ⟨hb x hx, by have := List.sizeOf_lt_of_mem hx; omega⟩)
    case SetV _ xs =>
      cases b <;> try rfl
      simp only [eqFree, eqFrees_iff, Value.SetV.sizeOf_spec] at ha hb hsa hsb
      have hx := fun x hx => And.intro (ha x hx) (show sizeOf x < s by have := List.sizeOf_lt_of_mem hx; omega)
      have hy := fun x hx => And.intro (hb x hx) (show sizeOf x < s by have := List.sizeOf_lt_of_mem hx; omega)
      simp only [same_subset_alike ih hy hx, same_subset_alike ih hx hy]
    case BagV _ xs =>
      cases b <;> try rfl
      simp only [eqFree, eqFreeBag_iff, Value.BagV.sizeOf_spec] at ha hb hsa hsb
      have hx := fun x k hx => And.intro (ha x k hx) (show sizeOf x < s by
        have := List.sizeOf_lt_of_mem hx; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega)
      have hy := fun x k hx => And.intro (hb x k hx) (show sizeOf x < s by
        have := List.sizeOf_lt_of_mem hx; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega)
      have h0 : ∀ x k, BagEntry.BagEntry x k ∈ ([] : List BagEntry) →
          (eqFree (.Program fs cs ss is eq ft) x = true ∧ sizeOf x < s) := fun _ _ h => by cases h
      simp only [same_counts_alike ih hy hx h0, same_counts_alike ih hx hy h0]
    case MapV k _ xs d =>
      cases b <;> try rfl
      rename_i ys e
      simp only [eqFree, eqFreeM_iff, Bool.and_eq_true, Value.MapV.sizeOf_spec] at ha hb hsa hsb
      have hx := fun x v (hx : MapEntry.MapEntry x v ∈ xs) =>
        And.intro (And.intro (ha.1 x v hx).1 (show sizeOf x < s by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega))
        (And.intro (ha.1 x v hx).2 (show sizeOf v < s by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega))
      have hy := fun x v (hx : MapEntry.MapEntry x v ∈ ys) =>
        And.intro (And.intro (hb.1 x v hx).1 (show sizeOf x < s by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega))
        (And.intro (hb.1 x v hx).2 (show sizeOf v < s by
          have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega))
      have hd := And.intro ha.2 (show sizeOf d < s by omega)
      have he := And.intro hb.2 (show sizeOf e < s by omega)
      have h0 : ∀ x v, MapEntry.MapEntry x v ∈ ([] : List MapEntry) →
          (eqFree (.Program fs cs ss is eq ft) x = true ∧ sizeOf x < s) ∧
            (eqFree (.Program fs cs ss is eq ft) v = true ∧ sizeOf v < s) := fun _ _ h => by cases h
      have hk := fun m => keys_cover_alike hO (n := m) (fs := fs) (fs' := fs') (cs := cs) (ss := ss) (is := is)
        (is' := is') (eq := eq) (eq' := eq') (ft := ft) (ft' := ft') (t := k)
        (S := fun v => eqFree (.Program fs cs ss is eq ft) v = true)
        (fun a b ha hb => value_eq_eqFree hO ha hb) ha.1 hb.1
      simp only [ih d e hd he, same_entries_of_alike ih hy he hx h0, same_entries_of_alike ih hx hd hy h0]
      exact congrArg (fun x => (_ || x) && _) (decide_eq_decide.mpr (exists_congr fun m => by rw [hk m]))
    case ADTV c _ xs =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
      have hc : sort_equality (.Program fs' cs ss is' eq' ft') c = none := ha.1
      simp only [ha.1, hc]
      cases b <;> try rfl
      simp only [eqFree, eqFrees_iff, Bool.and_eq_true, Value.ADTV.sizeOf_spec] at ha hb hsa hsb
      simp only [all_same_alike ih
        (fun x hx => ⟨ha.2 x hx, by have := List.sizeOf_lt_of_mem hx; omega⟩)
        (fun x hx => ⟨hb.2 x hx, by have := List.sizeOf_lt_of_mem hx; omega⟩)]
end SameAlike

/-! ## Values of first-order types -/

section Fo
variable {P : Program}

theorem eqFrees_of_fo {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T v = true → eqFree P v = true) :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
      foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → valTys (pCs P) (pSs P) Ts xs = true → eqFrees P xs = true
  | [], [], _, _, _ => rfl
  | U :: Us, x :: xs, hsz, hT, hv => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hv
    simp only [eqFrees, Bool.and_eq_true]
    exact ⟨IH U x (hsz x List.mem_cons_self) hT.1 hv.1,
      eqFrees_of_fo IH (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hT.2 hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem eqFree_step {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T v = true → eqFree P v = true) :
    ∀ T v, sizeOf v < s + 1 → foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T v = true → eqFree P v = true
  | .RefinementType _ U _, v, hs, hT, hv => by
    simp only [foTy] at hT; rw [valTy_refine] at hv
    exact eqFree_step IH U v hs hT hv
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec] at hs
    simp only [eqFree]
    exact eqFrees_of_fo IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT hv
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    split at hv
    · rename_i Fs hF
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true] at hv
      simp only [eqFree, sort_equality_none_of_fo hF hT, Option.isNone_none, Bool.true_and]
      exact eqFrees_of_fo IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (ctorTys_foTys hF hT) hv.2
    · simp at hv
  | .SetType U, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec] at hs
    simp only [eqFree]
    exact eqFrees_iff.mpr fun x hx => IH U x
      (by have := List.sizeOf_lt_of_mem hx; omega) hT (valAll_iff.mp hv.1 x hx)
  | .MapType K W, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    rename_i k t xs d
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec] at hs
    simp only [eqFree, Bool.and_eq_true]
    obtain ⟨⟨⟨h1, h3⟩, -⟩, -⟩ := hv
    refine ⟨eqFreeM_iff.mpr fun a b hm => ?_, IH W d (by omega) hT.2 h3⟩
    have hz := List.sizeOf_lt_of_mem hm
    simp only [MapEntry.MapEntry.sizeOf_spec] at hz
    have h2 := valMap_iff.mp h1 _ hm
    simp only [entryKey, entryVal] at h2
    exact ⟨IH K a (by omega) hT.1 h2.1, IH W b (by omega) hT.2 h2.2⟩
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv => by
    cases v <;> simp_all [valTy, baseV, eqFree]
  | .BagType _, _, _, hT, _ | .FunctionType _ _, _, _, hT, _ | .PropType, _, _, hT, _
  | .PiType _ _, _, _, hT, _ | .SigmaType _ _, _, _, hT, _ => by simp [foTy] at hT

/-- The values of first-order types hold no closures and no data with equalities of their own. -/
theorem eqFree_of_fo {T : Ty} {v : Value} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (hv : valTy (pCs P) (pSs P) T v = true) : eqFree P v = true := by
  suffices h : ∀ s T v, sizeOf v < s → foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T v = true → eqFree P v = true from h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact eqFree_step ih
end Fo

end Inox.Joined
