/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedEval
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
# Operations on collections whose elements compare

The operations on sets, bags and maps compare elements and keys. Where the comparisons of the values
of `p` have results (`Cmp`), the operations on collections of such elements, or of such keys, have
results too.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The comparisons of the values of `p` have results. -/
def Cmp (O : Oracle) (P : Program) (n : Int) (p : Value → Prop) : Prop :=
  ∀ x y, p x → p y → ∃ c, O.value_eq P n x y = .Ok c

section
variable {O : Oracle} {P : Program} {n : Int} {p : Value → Prop}

/-! ## Sets -/

theorem contains_val (hO : O.SoundRest) (hC : Cmp O P n p) {v : Value} (hv : p v) :
    ∀ {xs : List Value}, (∀ x ∈ xs, p x) → ∃ b, O.set_contains P n xs v = .Ok b
  | [], _ => ⟨_, by rw [hO.set_contains]⟩
  | x :: xs, h => by
    obtain ⟨c, hc⟩ := hC x v (h x (.head _)) hv
    obtain ⟨b, hb⟩ := contains_val hO hC hv (fun a ha => h a (.tail _ ha))
    rw [hO.set_contains]
    simp only [hc, hb]
    cases c <;> simp

theorem subset_val (hO : O.SoundRest) (hC : Cmp O P n p) {ys : List Value} (hy : ∀ y ∈ ys, p y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, p x) → ∃ b, O.subset P n xs ys = .Ok b
  | [], _ => ⟨_, by rw [hO.subset]⟩
  | x :: xs, h => by
    obtain ⟨c, hc⟩ := contains_val hO hC (h x (.head _)) hy
    obtain ⟨b, hb⟩ := subset_val hO hC hy (fun a ha => h a (.tail _ ha))
    rw [hO.subset]
    simp only [hc, hb]
    cases c <;> simp

theorem insert_val (hO : O.SoundRest) (hC : Cmp O P n p) {xs : List Value} {v : Value}
    (h : ∀ x ∈ xs, p x) (hv : p v) : ∃ ys, set_insert O P n xs v = .Ok ys := by
  obtain ⟨c, hc⟩ := contains_val hO hC hv fun x hx => h x (mem_without_functions.mp hx).1
  rw [set_insert]
  split
  · exact ⟨_, rfl⟩
  · rw [hc]; cases c <;> simp

theorem insert_all_val (hO : O.SoundRest) (hC : Cmp O P n p) : ∀ {vs xs : List Value},
    (∀ x ∈ xs, p x) → (∀ v ∈ vs, p v) → ∃ ys, set_insert_all O P n xs vs = .Ok ys
  | [], _, _, _ => ⟨_, by rw [set_insert_all]⟩
  | v :: vs, xs, h, hv => by
    obtain ⟨ys, hy⟩ := insert_val hO hC h (hv v (.head _))
    obtain ⟨zs, hz⟩ := insert_all_val hO hC (all_set_insert hy h (hv v (.head _)))
      (fun a ha => hv a (.tail _ ha))
    exact ⟨zs, by rw [set_insert_all]; simp only [hy, hz]⟩

theorem filter_val (hO : O.SoundRest) (hC : Cmp O P n p) {ys : List Value} {keep : Bool}
    (hy : ∀ y ∈ ys, p y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, p x) → ∃ zs, set_filter O P n xs ys keep = .Ok zs
  | [], _ => ⟨_, by rw [set_filter]⟩
  | x :: xs, h => by
    obtain ⟨c, hc⟩ := contains_val hO hC (h x (.head _)) hy
    obtain ⟨zs, hz⟩ := filter_val hO hC (keep := keep) hy (fun a ha => h a (.tail _ ha))
    rw [set_filter]
    simp only [hc, hz]
    split <;> exact ⟨_, rfl⟩

/-! ## Bags -/

/-- The elements of the entries are of `p`. -/
def EltsOf (p : Value → Prop) (xs : List BagEntry) : Prop := ∀ x k, BagEntry.BagEntry x k ∈ xs → p x

theorem EltsOf.tail {e : BagEntry} {xs : List BagEntry} (h : EltsOf p (e :: xs)) : EltsOf p xs :=
  fun x k hm => h x k (.tail _ hm)

theorem bag_get_val (hO : O.SoundRest) (hC : Cmp O P n p) {v : Value} (hv : p v) :
    ∀ {xs : List BagEntry}, EltsOf p xs → ∃ k, O.bag_get P n xs v = .Ok k
  | [], _ => ⟨_, by rw [hO.bag_get]⟩
  | .BagEntry x k :: xs, h => by
    obtain ⟨c, hc⟩ := hC x v (h x k (.head _)) hv
    obtain ⟨b, hb⟩ := bag_get_val hO hC hv h.tail
    rw [hO.bag_get]
    simp only [hc, hb]
    cases c <;> simp

theorem bag_remove_val (hC : Cmp O P n p) {v : Value} (hv : p v) :
    ∀ {xs : List BagEntry}, EltsOf p xs → ∃ ys, bag_remove O P n xs v = .Ok ys
  | [], _ => ⟨_, by rw [bag_remove]⟩
  | .BagEntry x k :: xs, h => by
    obtain ⟨c, hc⟩ := hC x v (h x k (.head _)) hv
    obtain ⟨b, hb⟩ := bag_remove_val hC hv h.tail
    rw [bag_remove]
    simp only [hc, hb]
    cases c <;> simp

theorem bag_set_val (hC : Cmp O P n p) {v : Value} (hv : p v) {k : Int} {xs : List BagEntry}
    (h : EltsOf p xs) : ∃ ys, bag_set O P n xs v k = .Ok ys := by
  obtain ⟨ys, hy⟩ := bag_remove_val hC hv h
  rw [bag_set]
  simp only [hy]
  split <;> exact ⟨_, rfl⟩

theorem bag_merge_val (hO : O.SoundRest) (hC : Cmp O P n p) {op : BagOp} {ys : List BagEntry}
    (hy : EltsOf p ys) : ∀ {xs acc : List BagEntry}, EltsOf p acc → EltsOf p xs →
      ∃ zs, bag_merge O P n op acc xs ys = .Ok zs
  | [], _, _, _ => ⟨_, by rw [bag_merge]⟩
  | .BagEntry x k :: xs, acc, ha, h => by
    have hx := h x k (.head _)
    obtain ⟨m, hm⟩ := bag_get_val hO hC hx hy
    obtain ⟨as, has⟩ := bag_set_val hC hx (k := bag_combine op k m) ha
    obtain ⟨zs, hz⟩ := bag_merge_val hO hC (op := op) hy (all_bag_set_elems has ha hx) h.tail
    exact ⟨zs, by rw [bag_merge]; simp only [hm, has, hz]⟩

theorem bag_add_all_val (hO : O.SoundRest) (hC : Cmp O P n p) :
    ∀ {xs acc : List BagEntry}, EltsOf p acc → EltsOf p xs →
      ∃ zs, bag_add_all O P n acc xs = .Ok zs
  | [], _, _, _ => ⟨_, by rw [bag_add_all]⟩
  | .BagEntry x k :: xs, acc, ha, h => by
    have hx := h x k (.head _)
    obtain ⟨m, hm⟩ := bag_get_val hO hC hx ha
    obtain ⟨as, has⟩ := bag_set_val hC hx (k := m + k) ha
    obtain ⟨zs, hz⟩ := bag_add_all_val hO hC (all_bag_set_elems has ha hx) h.tail
    exact ⟨zs, by rw [bag_add_all]; simp only [hm, has, hz]⟩

/-! ## Maps -/

/-- The keys of the entries are of `p`. -/
def KeysOf (p : Value → Prop) (xs : List MapEntry) : Prop := ∀ k w, MapEntry.MapEntry k w ∈ xs → p k

theorem KeysOf.tail {e : MapEntry} {xs : List MapEntry} (h : KeysOf p (e :: xs)) : KeysOf p xs :=
  fun x k hm => h x k (.tail _ hm)

theorem map_get_val (hO : O.SoundRest) (hC : Cmp O P n p) {k d : Value} (hk : p k) :
    ∀ {xs : List MapEntry}, KeysOf p xs → ∃ v, O.map_get P n xs k d = .Ok v
  | [], _ => ⟨_, by rw [hO.map_get]⟩
  | .MapEntry x w :: xs, h => by
    obtain ⟨c, hc⟩ := hC x k (h x w (.head _)) hk
    obtain ⟨b, hb⟩ := map_get_val hO hC (d := d) hk h.tail
    rw [hO.map_get]
    simp only [hc, hb]
    cases c <;> simp

theorem map_remove_val (hC : Cmp O P n p) {k : Value} (hk : p k) :
    ∀ {xs : List MapEntry}, KeysOf p xs → ∃ ys, map_remove O P n xs k = .Ok ys
  | [], _ => ⟨_, by rw [map_remove]⟩
  | .MapEntry x w :: xs, h => by
    obtain ⟨c, hc⟩ := hC x k (h x w (.head _)) hk
    obtain ⟨b, hb⟩ := map_remove_val hC hk h.tail
    rw [map_remove]
    simp only [hc, hb]
    cases c <;> simp

theorem map_put_val (hC : Cmp O P n p) {k v : Value} (hk : p k) {xs : List MapEntry}
    (h : KeysOf p xs) : ∃ ys, map_put O P n xs k v = .Ok ys := by
  obtain ⟨ys, hy⟩ := map_remove_val hC hk h
  exact ⟨_, by rw [map_put, hy]⟩

theorem map_without_val (hO : O.SoundRest) (hC : Cmp O P n p) {ks : List Value}
    (hk : ∀ k ∈ ks, p k) :
    ∀ {xs : List MapEntry}, KeysOf p xs → ∃ ys, map_without O P n xs ks = .Ok ys
  | [], _ => ⟨_, by rw [map_without]⟩
  | .MapEntry x w :: xs, h => by
    obtain ⟨c, hc⟩ := contains_val hO hC (h x w (.head _)) hk
    obtain ⟨b, hb⟩ := map_without_val hO hC hk h.tail
    rw [map_without]
    simp only [hc, hb]
    cases c <;> simp

theorem map_take_val (hO : O.SoundRest) (hC : Cmp O P n p) {xs : List MapEntry} {d : Value}
    (h : KeysOf p xs) : ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, p k) →
      KeysOf p acc → ∃ ys, map_take O P n acc ks xs d = .Ok ys
  | [], _, _, _ => ⟨_, by rw [map_take]⟩
  | k :: ks, acc, hk, ha => by
    have hk1 := hk k (.head _)
    obtain ⟨v, hv⟩ := map_get_val hO hC (d := d) hk1 h
    obtain ⟨as, has⟩ := map_put_val hC (v := v) hk1 ha
    obtain ⟨ys, hy⟩ := map_take_val hO hC (d := d) h (fun a ha => hk a (.tail _ ha))
      (all_map_put_kv (p := fun k _ => p k) has ha hk1)
    exact ⟨ys, by rw [map_take]; simp only [hv, has, hy]⟩

end

end Inox.Joined
