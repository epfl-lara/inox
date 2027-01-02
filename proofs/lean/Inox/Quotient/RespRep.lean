/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CheckEquiv
public import Inox.EquivSymm
public import Inox.QEquiv
public import Inox.Quotient.Equal
public import Inox.Quotient.Typed
import all Inox.Semantics

@[expose] public section


/-!
# Equivalent values are of the same shapes

The semantics identifies closures that are the same up to the names of their variables, with
equivalent values for those that they capture (`equiv_value`). Where equivalent values are
representations alike (`RespRep`), they are of the same shapes (`hasS_ev`), and the values that they
hold satisfy the same invariants (`pos_ev`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- Equivalent values are representations alike. -/
structure RespRep (P : Program) (Rep : Id → List Ty → Value → Prop) : Prop where
  rep : ∀ {f θ v w}, equiv_value v w = true → Rep f θ v → Rep f θ w
  /-- The representations are those of equivalences of the program. -/
  sort : ∀ {f θ v}, Rep f θ v → ∃ c, sort_equality P c = some f

theorem mem_zip_iff {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ xs.zip ys ↔ ∃ i : Nat, xs[i]? = some p.1 ∧ ys[i]? = some p.2 := by
  rw [List.mem_iff_getElem?]
  simp only [List.getElem?_zip_eq_some]

section
variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}

theorem values_at : ∀ {xs ys : List Value}, equiv_values xs ys = true → xs.length = ys.length ∧
    ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ equiv_value x y = true
  | [], [], _ => ⟨rfl, fun i y h => by simp at h⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [Equivalent.values_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := values_at h.2
    refine ⟨by simp [h1], fun i z hz => ?_⟩
    cases i with
    | zero => simp at hz; subst hz; exact ⟨x, rfl, h.1⟩
    | succ i => simpa using h2 i z (by simpa using hz)

theorem map_ev_mem : ∀ {xs ys : List MapEntry}, equiv_map xs ys = true →
    ∀ k v, MapEntry.MapEntry k v ∈ ys → ∃ k' v', MapEntry.MapEntry k' v' ∈ xs ∧
      equiv_value k' k = true ∧ equiv_value v' v = true
  | [], [], _, _, _, h => by cases h
  | [], .MapEntry _ _ :: _, h, _, _, _ => by simp at h
  | .MapEntry _ _ :: _, [], h, _, _, _ => by simp at h
  | .MapEntry a b :: xs, .MapEntry c d :: ys, h, k, v, hm => by
    simp only [Equivalent.map_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ⟨a, b, .head _, h.1.1, h.1.2⟩
    · obtain ⟨k', v', h1, h2⟩ := map_ev_mem h.2 k v hm
      exact ⟨k', v', .tail _ h1, h2⟩

theorem bag_ev_mem : ∀ {xs ys : List BagEntry}, equiv_bag xs ys = true →
    ∀ k n, BagEntry.BagEntry k n ∈ ys → ∃ k', BagEntry.BagEntry k' n ∈ xs ∧
      equiv_value k' k = true
  | [], [], _, _, _, h => by cases h
  | [], .BagEntry _ _ :: _, h, _, _, _ => by simp at h
  | .BagEntry _ _ :: _, [], h, _, _, _ => by simp at h
  | .BagEntry a n :: xs, .BagEntry c m :: ys, h, k, l, hm => by
    simp only [Equivalent.bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact ⟨a, h.1.1 ▸ .head _, h.1.2⟩
    · obtain ⟨k', h1, h2⟩ := bag_ev_mem h.2 k l hm
      exact ⟨k', .tail _ h1, h2⟩

section
variable (hR : O.Respects)
include hR

theorem eqB_ev {a a' b b' : Value} (ha : equiv_value a a' = true) (hb : equiv_value b b' = true) :
    eqB O P a b = eqB O P a' b' := by
  have e : ∀ n, O.value_eq P n a b = O.value_eq P n a' b' := fun n =>
    Equivalent.value_eq_eq hR ha hb
  have e' : (fun n => O.value_eq P n a b) = fun n => O.value_eq P n a' b' := funext e
  simp only [eqB, Veq]
  exact decide_eq_decide.2 (by rw [e'])

/-- Equivalent values compare alike with another. -/
theorem veq_ev {a a' b : Value} {r : Bool} (ha : equiv_value a a' = true) :
    Veq O P a b r ↔ Veq O P a' b r := by
  have e : (fun n => O.value_eq P n a b) = fun n => O.value_eq P n a' b := funext fun n =>
    Equivalent.value_eq_eq hR ha (Equivalent.eqv_refl b)
  simp only [Veq, e]

theorem veq_class {a a' b b' : Value} {r : Bool} (ha : Classes.Same a a')
    (hb : Classes.Same b b') : Veq O P a b r ↔ Veq O P a' b' r := by
  have l : ∀ {b}, Veq O P a b r ↔ Veq O P a' b r := fun {b} => by
    induction ha with
    | step h => exact veq_ev hR h
    | symm _ ih => exact ih.symm
    | trans _ _ i1 i2 => exact i1.trans i2
  refine l.trans ?_
  clear l
  induction hb with
  | step h =>
    have e : ∀ n, O.value_eq P n a' _ = O.value_eq P n a' _ := fun n =>
      Equivalent.value_eq_eq hR (Equivalent.eqv_refl a') h
    simp only [Veq, funext e]
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2

theorem mapGetB_ev {k d d' : Value} (hd : equiv_value d d' = true) :
    ∀ {xs ys : List MapEntry}, equiv_map xs ys = true →
      equiv_value (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k d' ys) = true
  | [], [], _ => hd
  | [], .MapEntry _ _ :: _, h => by simp at h
  | .MapEntry _ _ :: _, [], h => by simp at h
  | .MapEntry a b :: xs, .MapEntry c e :: ys, h => by
    simp only [Equivalent.map_cons, Bool.and_eq_true] at h
    simp only [mapGetB, eqB_ev hR h.1.1 (Equivalent.eqv_refl k)]
    split
    · exact h.1.2
    · exact mapGetB_ev hd h.2

omit hR in
theorem bag_elems_ev : ∀ {xs ys : List BagEntry}, equiv_bag xs ys = true →
    equiv_values (bag_elems xs) (bag_elems ys) = true
  | [], [], _ => by simp [bag_elems]
  | [], .BagEntry _ _ :: _, h => by simp at h
  | .BagEntry _ _ :: _, [], h => by simp at h
  | .BagEntry a n :: xs, .BagEntry c m :: ys, h => by
    simp only [Equivalent.bag_cons, Bool.and_eq_true] at h
    simp only [bag_elems, Equivalent.values_cons, Bool.and_eq_true]
    exact ⟨h.1.2, bag_elems_ev h.2⟩

theorem distinct_ev : ∀ {xs ys : List Value}, equiv_values xs ys = true →
    List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) xs →
      List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) ys
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hp => by
    simp only [Equivalent.values_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, distinct_ev h.2 h2⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨a, ha, e⟩ := (values_at h.2).2 i b hi
    obtain ⟨n, hn⟩ := h1 a (List.mem_of_getElem? ha)
    exact ⟨n, by rw [← Equivalent.value_eq_eq hR h.1 e]; exact hn⟩

/-- `distinct_ev`, of the elements that hold no function. -/
theorem free_distinct_ev : ∀ {xs ys : List Value}, equiv_values xs ys = true →
    List.Pairwise (fun a b => contains_function a = false → contains_function b = false →
      ∃ n, O.value_eq P n b a = .Ok false) xs →
    List.Pairwise (fun a b => contains_function a = false → contains_function b = false →
      ∃ n, O.value_eq P n b a = .Ok false) ys
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hp => by
    simp only [Equivalent.values_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    refine List.pairwise_cons.2 ⟨fun b hb f1 f2 => ?_, free_distinct_ev h.2 h2⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨a, ha, e⟩ := (values_at h.2).2 i b hi
    obtain ⟨n, hn⟩ := h1 a (List.mem_of_getElem? ha)
      ((Equivalent.contains_function_eqv h.1).trans f1) ((Equivalent.contains_function_eqv e).trans f2)
    exact ⟨n, by rw [← Equivalent.value_eq_eq hR e h.1]; exact hn⟩

omit hR in
mutual
/-- Equivalent values are of the same types. -/
theorem typed_ev {ss : List ADTSort} {cs : List Constructor} :
    ∀ {t : Ty} {v w : Value}, ValueCount.Typed ss cs t v → equiv_value v w = true →
      ValueCount.Typed ss cs t w
  | t, v, w, .prim ht hv, hw => by
    have e : w = v := by
      have h := (Equivalent.eqv_iff _ _).1 hw
      cases v <;> first | exact h | (exfalso; cases t <;> simp [prim_has_type] at hv)
    subst e; exact .prim ht hv
  | _, _, w, .tuple hl, hw => by
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    exact .tuple (typedL_ev hl h)
  | _, _, w, .set hx, hw => by
    obtain ⟨u, ys, rfl, -, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .set fun y hy => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨x, hx', e⟩ := (values_at h).2 i y hi
    exact typed_ev (hx x (List.mem_of_getElem? hx')) e
  | _, _, w, .map hc hk hv hd, hw => by
    obtain ⟨k2, t2, ys, e, rfl, ek, -, h, hd'⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .map (fun c => by rw [← ek]; exact hc c) (fun x y m => ?_) (fun x y m => ?_) (typed_ev hd hd')
    · obtain ⟨k', v', m', e1, -⟩ := map_ev_mem h x y m
      exact typed_ev (hk k' v' m') e1
    · obtain ⟨k', v', m', -, e2⟩ := map_ev_mem h x y m
      exact typed_ev (hv k' v' m') e2
  | _, _, w, .adt h1 h2 h3, hw => by
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    exact .adt h1 h2 (typedL_ev h3 h)
theorem typedL_ev {ss : List ADTSort} {cs : List Constructor} :
    ∀ {ts : List Ty} {vs ws : List Value}, ValueCount.TypedL ss cs ts vs → equiv_values vs ws = true →
      ValueCount.TypedL ss cs ts ws
  | _, _, [], .nil, _ => .nil
  | _, _, _ :: _, .nil, e => by simp at e
  | _, _, [], .cons _ _, e => by simp at e
  | _, _, _ :: _, .cons h hs, e => by
    simp only [Equivalent.values_cons, Bool.and_eq_true] at e
    exact .cons (typed_ev h e.1) (typedL_ev hs e.2)
end

/-- Equivalent values have the same shapes. -/
theorem hasS_ev (hs : RespRep P Rep) {F : Id → List Ty → Option (List Shape)} {S : Shape}
    {v w : Value} (h : HasS O P F Rep S v) (hw : equiv_value v w = true) :
    HasS O P F Rep S w := by
  induction h generalizing w with
  | @base k v hk hr =>
    have := (Equivalent.eqv_iff _ _).1 hw
    cases v <;> simp only [baseKind, reduceCtorEq] at hk <;>
      (simp only [Equivalent.Inv] at this; subst this; exact .base hk hr)
  | tuple hl _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    obtain ⟨h1, h2⟩ := values_at h
    refine .tuple (h1.symm.trans hl) fun p hp => ?_
    obtain ⟨i, a, b⟩ := mem_zip_iff.1 hp
    obtain ⟨x, c, e⟩ := h2 i _ a
    exact ih (x, p.2) (mem_zip_iff.2 ⟨i, c, b⟩) e
  | set _ ih =>
    obtain ⟨u, ws, rfl, -, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .set fun y hy => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨x, hx, e⟩ := (values_at h).2 i y hi
    exact ih x (List.mem_of_getElem? hx) e
  | bag _ hd ih =>
    obtain ⟨u, ws, rfl, -, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .bag (fun y n hy => ?_) (distinct_ev hR (bag_elems_ev h) hd)
    obtain ⟨x, hx, e⟩ := bag_ev_mem h y n hy
    exact ih x n hx e
  | map _ _ _ i1 hC tx ih1 ih2 ih3 =>
    obtain ⟨k2, t2, ys, e, rfl, ek, -, h, hd⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .map (fun k v hm => ?_) (fun k v hm => ?_) (ih3 hd) ((countIs_congr ek).1 i1) hC
      (fun k v hm => ?_)
    · obtain ⟨k', v', m, e1, e2⟩ := map_ev_mem h k v hm
      exact ih1 k' v' m e1
    · obtain ⟨k', v', m, e1, e2⟩ := map_ev_mem h k v hm
      exact ih2 k' v' m e2
    · obtain ⟨k', v', m, e1, -⟩ := map_ev_mem h k v hm
      exact (tx k' v' m).imp id fun t => typed_ev t e1
  | adt h0 h1 h2 hl _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    obtain ⟨h3, h4⟩ := values_at h
    refine .adt h0 h1 h2 (h3.symm.trans hl) fun p hp => ?_
    obtain ⟨i, a, b⟩ := mem_zip_iff.1 hp
    obtain ⟨x, c, e⟩ := h4 i _ a
    exact ih (x, p.2) (mem_zip_iff.2 ⟨i, c, b⟩) e
  | quot h0 h1 hx =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    match ws, h with
    | [y], h =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at h
      exact .quot h0 h1 (hs.rep h.1 hx)
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h

theorem hasS_class (hs : RespRep P Rep) {F : Id → List Ty → Option (List Shape)} {S : Shape}
    {v w : Value} (h : Classes.Same v w) : HasS O P F Rep S v ↔ HasS O P F Rep S w := by
  induction h with
  | step h => exact ⟨fun hv => hasS_ev hR hs hv h, fun hw => hasS_ev hR hs hw (Equivalent.eqv_symm h)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2

omit hR in
/-- The invariant is known of the fields that a value holds when it is of those of a value of the same
class. -/
theorem valid_class {c : Id} {θ : List Ty} {xs ys : List Value} (h : Classes.Sames xs ys) :
    Valid O P c θ xs ↔ Valid O P c θ ys := by
  induction h with
  | step h => exact ⟨fun hv => .equiv h hv, fun hv => .equiv (Equivalent.values_symm' h) hv⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2

theorem pos_ev {F : Id → List Ty → Option (List Shape)} {S : Shape} {v w : Value} (h : Pos O P F S v)
    (hw : equiv_value v w = true) : Pos O P F S w := by
  induction h generalizing w with
  | @base S v k hk =>
    have := (Equivalent.eqv_iff _ _).1 hw
    cases v <;> simp only [baseKind, reduceCtorEq] at hk <;>
      (simp only [Equivalent.Inv] at this; subst this; exact .base hk)
  | tuple _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .tuple fun p hp => ?_
    obtain ⟨i, a, b⟩ := mem_zip_iff.1 hp
    obtain ⟨x, c, e⟩ := (values_at h).2 i _ a
    exact ih (x, p.2) (mem_zip_iff.2 ⟨i, c, b⟩) e
  | set ht hd _ ih =>
    obtain ⟨u, ws, rfl, et, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .set (et ▸ ht) (free_distinct_ev hR h hd) fun y hy => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨x, hx, e⟩ := (values_at h).2 i y hi
    exact ih x (List.mem_of_getElem? hx) e
  | bag _ hp ih =>
    obtain ⟨u, ws, rfl, -, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .bag (fun y n hy => ?_) fun y n hy => ?_
    · obtain ⟨x, hx, e⟩ := bag_ev_mem h y n hy
      exact ih x n hx e
    · obtain ⟨x, hx, e⟩ := bag_ev_mem h y n hy
      exact hp x n hx
  | map _ _ _ ih1 ih2 ih3 =>
    obtain ⟨k2, t2, ys, e, rfl, -, -, h, hd⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .map (fun k v hm => ?_) (fun k v hm => ?_) (ih3 hd)
    · obtain ⟨k', v', m, e1, e2⟩ := map_ev_mem h k v hm
      exact ih1 k' v' m e1
    · obtain ⟨k', v', m, e1, e2⟩ := map_ev_mem h k v hm
      exact ih2 k' v' m e2
  | adt hv _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    refine .adt (.equiv h hv) fun ss hs p hp => ?_
    obtain ⟨i, a, b⟩ := mem_zip_iff.1 hp
    obtain ⟨x, c, e⟩ := (values_at h).2 i _ a
    exact ih ss hs (x, p.2) (mem_zip_iff.2 ⟨i, c, b⟩) e
  | quot h0 =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    exact .quot h0

end

end

end Inox.Quotient
