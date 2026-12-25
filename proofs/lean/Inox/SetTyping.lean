/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagTyping
public import Inox.SetOps
public import Inox.Typing
import all Inox.Semantics

@[expose] public section


/-!
# The typing of sets and maps whose elements and keys relate

The elements of a set and the keys of a map are distinct for the equality of the program. Where the
values of two programs relate, and the equality of the first is an equivalence that the second
agrees with, the elements of a set of the first program are distinct when those that they relate to
in the second are (`distinct_iff`).
-/

namespace Inox.SetOps

open Inox.Semantics Inox.Bags Inox.Typing

theorem Each.left' {α : Type} {R : α → α → Prop} {xs xs' : List α} (h : Each R xs xs') :
    ∀ x ∈ xs, ∃ x' ∈ xs', R x x' := by
  induction h with
  | nil => intro _ h; cases h
  | @cons a a' xs xs' h _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a', by simp, h⟩
    · obtain ⟨x', h1, h2⟩ := ih x hx
      exact ⟨x', by simp [h1], h2⟩

open Inox.Bridge in
/-- Whether values are distinct is the same with more fuel, where their equality is. -/
theorem _root_.Inox.Bridge.le_distinct_values {O : Oracle} (hO : O.Sound) {P : Program} {n m : Int}
    (hve : ∀ a b, VeLe O P n m a b) : ∀ {xs : List Value},
    Le (distinct_values O P n xs) (distinct_values O P m xs)
  | [] => by rw [distinct_values, distinct_values]; exact Le.refl _
  | x :: rest => by
    rw [distinct_values, distinct_values]
    by_cases hc : contains_function x = true
    · rw [dite_eq_left hc, dite_eq_left hc]; exact le_distinct_values hO hve
    · rw [dite_eq_right hc, dite_eq_right hc]
      le_step (le_set_contains' hO hve (xs := without_functions rest) (v := x))
      split
      · exact Le.refl _
      · exact le_distinct_values hO hve

section
variable {O : Oracle} (hO : O.Sound) {Ps P : Program} {R : Value → Value → Prop}
  {K : Value → Prop} {E : Value → Value → Bool}
include hO

/-- The equality of values with functions apart, whether the elements are distinct is decided, with
enough fuel. -/
theorem distinct_total (hE : KeyEq O Ps K E) : ∀ {xs : List Value}, (∀ x ∈ xs, K x) →
    ∃ N : Int, ∀ fuel, N ≤ fuel → ∃ r, distinct_values O Ps fuel xs = .Ok r
  | [], _ => ⟨0, fun _ _ => ⟨true, by rw [distinct_values]⟩⟩
  | x :: xs, hx => by
    obtain ⟨N1, h1⟩ := distinct_total hE fun y hy => hx y (List.mem_cons_of_mem _ hy)
    obtain ⟨N2, h2⟩ := (contains_ends hO hE (hx x (by simp)) (xs := without_functions xs) fun y hy =>
      hx y (List.mem_cons_of_mem _ (mem_without_functions.1 hy).1)).ev
    refine ⟨max N1 N2, fun fuel hf => ?_⟩
    obtain ⟨r, hr⟩ := h1 fuel (by omega)
    rw [distinct_values]
    split
    · exact ⟨r, hr⟩
    · simp only [h2 fuel (by omega)]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨r, hr⟩

theorem distinct_up {b : Prop} {fuel : Int} (he : EqUp O Ps P b fuel R) (hc : SameClosure R)
    {xs xs' : List Value} (h : Each R xs xs') {r : Bool}
    (hr : distinct_values O Ps fuel xs = .Ok r) :
    Up b fuel fun f => distinct_values O P f xs' = .Ok r := by
  induction h with
  | nil => rw [distinct_values] at hr; exact .pure fun f => by rw [distinct_values]; exact hr
  | @cons x x' xs xs' hx hxs ih =>
    rw [distinct_values] at hr
    split at hr
    · next hcl =>
      exact (ih hr).mono fun f e => by
        rw [distinct_values, dite_eq_left (by rw [← hc _ _ hx]; exact hcl)]; exact e
    · next hcl =>
      have hcl' : ¬ contains_function x' = true := by rw [← hc _ _ hx]; exact hcl
      split at hr
      · next c hcc =>
        have h1 := contains_up hO he hx (hxs.without hc) hcc
        split at hr
        · next hct =>
          exact h1.mono fun f e => by
            rw [distinct_values, dite_eq_right hcl']; simp only [e, hct]; exact hr
        · next hct =>
          exact (h1.and (ih hr)).mono fun f e => by
            rw [distinct_values, dite_eq_right hcl']; simp only [e.1, hct]; exact e.2
      · cases hr
      · cases hr

/-- Whether the elements of a set are distinct is the same for those that relate to them. -/
theorem distinct_iff {b : Prop} (hE : KeyEq O Ps K E) (hK : ∀ v v', R v v' → K v)
    (he : ∀ fuel, EqUp O Ps P b fuel R) (hc : SameClosure R) {xs xs' : List Value}
    (h : Each R xs xs') :
    (∃ fuel, distinct_values O Ps fuel xs = .Ok true) ↔
      ∃ fuel, distinct_values O P fuel xs' = .Ok true := by
  constructor
  · rintro ⟨fuel, hf⟩
    obtain ⟨m, _, hm⟩ := distinct_up hO (he fuel) hc h hf
    exact ⟨m, hm m (Int.le_refl _)⟩
  · rintro ⟨fuel, hf⟩
    have hx : ∀ x ∈ xs, K x := fun x hx =>
      let ⟨x', _, hr⟩ := h.left' x hx
      hK x x' hr
    obtain ⟨N, hN⟩ := distinct_total hO hE hx
    obtain ⟨r, hr⟩ := hN N (Int.le_refl _)
    obtain ⟨m, _, hm⟩ := distinct_up hO (he N) hc h hr
    have h1 := hm (max m fuel) (Int.le_max_left ..)
    have h2 := (Inox.Bridge.le_distinct_values hO (fun a b =>
      Inox.Bridge.value_eq_mono_all hO (Int.le_max_right m fuel) a b) (xs := xs')).ok hf
    rw [h1] at h2
    cases h2
    exact ⟨N, hr⟩

end

section
variable {O : Oracle} {P : Program} {env : Env} {A B : Ty}

theorem set_size {x : Value} {xs : List Value} (b : Ty) (h : x ∈ xs) :
    sizeOf x < sizeOf (Value.SetV b xs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Value.SetV.sizeOf_spec]
  omega

theorem map_size {k w d : Value} {xs : List MapEntry} (kt vt : Ty)
    (h : MapEntry.MapEntry k w ∈ xs) :
    sizeOf k < sizeOf (Value.MapV kt vt xs d) ∧ sizeOf w < sizeOf (Value.MapV kt vt xs d) := by
  have := List.sizeOf_lt_of_mem h
  simp only [MapEntry.MapEntry.sizeOf_spec, Value.MapV.sizeOf_spec] at this ⊢
  omega

theorem default_size (d : Value) (xs : List MapEntry) (kt vt : Ty) :
    sizeOf d < sizeOf (Value.MapV kt vt xs d) := by
  simp only [Value.MapV.sizeOf_spec]
  omega

theorem all_wf : ∀ {xs : List Value}, (∀ x ∈ xs, O.WF (.has_type P env x A)) →
    O.WF (.all_have_type P env xs A)
  | [], _ => by wf_leaf
  | x :: xs, hA => by
    have h1 := hA x List.mem_cons_self
    have h2 := all_wf fun y h => hA y (List.mem_cons_of_mem _ h)
    wf_of [h1, h2]

theorem set_wf {v : Value} (hA : ∀ x, sizeOf x < sizeOf v → O.WF (.has_type P env x A)) :
    O.WF (.has_type P env v (.SetType A)) := by
  cases v
  case SetV b xs =>
    have w := all_wf fun x h => hA x (set_size b h)
    wf_of [w]
  all_goals wf_leaf

theorem entries_wf : ∀ {xs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ xs →
      O.WF (.has_type P env k A) ∧ O.WF (.has_type P env w B)) →
    O.WF (.map_has_type P env xs A B)
  | [], _ => by wf_leaf
  | .MapEntry k w :: xs, h => by
    obtain ⟨h1, h2⟩ := h k w List.mem_cons_self
    have h3 := entries_wf fun k w hm => h k w (List.mem_cons_of_mem _ hm)
    wf_of [h1, h2, h3]

theorem map_wf {v : Value} (hA : ∀ x, sizeOf x < sizeOf v → O.WF (.has_type P env x A))
    (hB : ∀ x, sizeOf x < sizeOf v → O.WF (.has_type P env x B)) :
    O.WF (.has_type P env v (.MapType A B)) := by
  cases v
  case MapV kt vt xs d =>
    have w := entries_wf fun k w h => ⟨hA k (map_size kt vt h).1, hB w (map_size kt vt h).2⟩
    have wd := hB d (default_size ..)
    wf_of [w, wd]
  all_goals wf_leaf

theorem all_iff (hO : O.Sound) : ∀ {xs : List Value}, (∀ x ∈ xs, O.WF (.has_type P env x A)) →
    (O.all_have_type P env xs A = true ↔ ∀ x ∈ xs, O.has_type P env x A = true)
  | [], hA => by rw [hO.all_have_type _ _ _ _ (all_wf hA)]; simp
  | x :: xs, hA => by
    rw [hO.all_have_type _ _ _ _ (all_wf hA)]
    simp [all_iff hO fun y h => hA y (List.mem_cons_of_mem _ h)]

theorem entries_iff (hO : O.Sound) : ∀ {xs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ xs →
      O.WF (.has_type P env k A) ∧ O.WF (.has_type P env w B)) →
    (O.map_has_type P env xs A B = true ↔ ∀ k w, MapEntry.MapEntry k w ∈ xs →
      O.has_type P env k A = true ∧ O.has_type P env w B = true)
  | [], hw => by rw [hO.map_has_type _ _ _ _ _ (entries_wf hw)]; simp
  | .MapEntry k w :: xs, hw => by
    rw [hO.map_has_type _ _ _ _ _ (entries_wf hw)]
    simp only [Bool.and_eq_true, entries_iff hO fun k w hm => hw k w (List.mem_cons_of_mem _ hm),
      List.mem_cons, MapEntry.MapEntry.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩ k' w' (⟨rfl, rfl⟩ | hm)
      · exact ⟨h1, h2⟩
      · exact h k' w' hm
    · exact fun h => ⟨h k w (.inl ⟨rfl, rfl⟩), fun k' w' hm => h k' w' (.inr hm)⟩

/-- The values of a type of sets. -/
theorem set_iff (hO : O.Sound) {v : Value}
    (hA : ∀ x, sizeOf x < sizeOf v → O.WF (.has_type P env x A)) :
    O.has_type P env v (.SetType A) = true ↔ ∃ b xs, v = .SetV b xs ∧
      erase b = erase (O.resolve (env_types env) A) ∧ (∀ x ∈ xs, O.has_type P env x A = true) ∧
      ∃ fuel, distinct_values O P fuel xs = .Ok true := by
  rw [hO.has_type _ _ _ _ (set_wf hA)]
  constructor
  · intro h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq,
      all_iff hO fun x h => hA x (set_size _ h)] at h
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨b, xs, rfl, h⟩
    simpa only [Bool.and_eq_true, decide_eq_true_eq,
      all_iff hO fun x h => hA x (set_size _ h)] using h

/-- The sets of distinct values of a type are of the type of sets of it. -/
theorem set_det (hO : O.Sound) {b : Ty} {xs : List Value}
    (hb : erase b = erase (O.resolve (env_types env) A))
    (hx : ∀ x ∈ xs, O.Det (.has_type P env x A) true)
    (hd : ∃ fuel, distinct_values O P fuel xs = .Ok true) :
    O.Det (.has_type P env (.SetV b xs) (.SetType A)) true := by
  have hw := fun x h => (⟨_, hx x h⟩ : O.WF (.has_type P env x A))
  have w := all_wf hw
  have w' : O.WF (.has_type P env (.SetV b xs) (.SetType A)) := by wf_of [w]
  refine hO.det_true w' ?_
  simp only [Oracle.answer]
  rw [hO.has_type _ _ _ _ w']
  simp only [Bool.and_eq_true, decide_eq_true_eq, all_iff hO hw]
  exact ⟨hb, fun x h => hO.det (hx x h), hd⟩

/-- The values of a type of maps. -/
theorem map_iff (hO : O.Sound) {v : Value}
    (hA : ∀ x, sizeOf x < sizeOf v → O.WF (.has_type P env x A))
    (hB : ∀ x, sizeOf x < sizeOf v → O.WF (.has_type P env x B)) :
    O.has_type P env v (.MapType A B) = true ↔ ∃ kt vt xs d, v = .MapV kt vt xs d ∧
      erase kt = erase (O.resolve (env_types env) A) ∧
      erase vt = erase (O.resolve (env_types env) B) ∧ O.has_type P env d B = true ∧
      (∀ k w, MapEntry.MapEntry k w ∈ xs →
        O.has_type P env k A = true ∧ O.has_type P env w B = true) ∧
      ∃ fuel, distinct_values O P fuel (map_keys xs) = .Ok true := by
  rw [hO.has_type _ _ _ _ (map_wf hA hB)]
  constructor
  · intro h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, entries_iff hO fun k w h =>
      ⟨hA k (map_size _ _ h).1, hB w (map_size _ _ h).2⟩, and_assoc] at h
    exact ⟨_, _, _, _, rfl, h⟩
  · rintro ⟨kt, vt, xs, d, rfl, h⟩
    simpa only [Bool.and_eq_true, decide_eq_true_eq, entries_iff hO fun k w h =>
      ⟨hA k (map_size _ _ h).1, hB w (map_size _ _ h).2⟩, and_assoc] using h

/-- The maps of distinct keys of a type to values of another are of the type of maps. -/
theorem map_det (hO : O.Sound) {kt vt : Ty} {xs : List MapEntry} {d : Value}
    (hk : erase kt = erase (O.resolve (env_types env) A))
    (hv : erase vt = erase (O.resolve (env_types env) B)) (hd : O.Det (.has_type P env d B) true)
    (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs →
      O.Det (.has_type P env k A) true ∧ O.Det (.has_type P env w B) true)
    (hn : ∃ fuel, distinct_values O P fuel (map_keys xs) = .Ok true) :
    O.Det (.has_type P env (.MapV kt vt xs d) (.MapType A B)) true := by
  have hw := fun k w h => (⟨⟨_, (hx k w h).1⟩, ⟨_, (hx k w h).2⟩⟩ :
    O.WF (.has_type P env k A) ∧ O.WF (.has_type P env w B))
  have w := entries_wf hw
  have wd : O.WF (.has_type P env d B) := ⟨_, hd⟩
  have w' : O.WF (.has_type P env (.MapV kt vt xs d) (.MapType A B)) := by wf_of [w, wd]
  refine hO.det_true w' ?_
  simp only [Oracle.answer]
  rw [hO.has_type _ _ _ _ w']
  simp only [Bool.and_eq_true, decide_eq_true_eq, entries_iff hO hw, and_assoc]
  exact ⟨hk, hv, hO.det hd, fun k w h => ⟨hO.det (hx k w h).1, hO.det (hx k w h).2⟩, hn⟩

end

/-- Values that each relate to one are a list that relates to one. -/
theorem Each.exists {α : Type} {R : α → α → Prop} {Q : α → Prop} : ∀ {xs : List α},
    (∀ x ∈ xs, ∃ x', Q x' ∧ R x x') → ∃ xs', Each R xs xs' ∧ ∀ x' ∈ xs', Q x'
  | [], _ => ⟨[], .nil, by simp⟩
  | x :: xs, h => by
    obtain ⟨x', h1, h2⟩ := h x (by simp)
    obtain ⟨xs', h3, h4⟩ := Each.exists fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨x' :: xs', .cons h2 h3, by simpa using ⟨h1, h4⟩⟩

/-- The keys of entries that relate do. -/
theorem Each.keys {R R' : Value → Value → Prop} {xs xs' : List MapEntry}
    (h : Each (EntryRel R R') xs xs') : Each R (map_keys xs) (map_keys xs') := by
  induction h with
  | nil => simp only [map_keys]; exact .nil
  | @cons e e' _ _ h _ ih =>
    cases e
    cases e'
    simp only [map_keys]
    exact .cons h.1 ih

end Inox.SetOps
