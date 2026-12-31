/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CanonK
public import Inox.SetOps
public import Inox.MonoAll
public import Inox.PrimsDistinct
public import Inox.Lowered.Distinct
import all Inox.Semantics

@[expose] public section


/-!
# Operations on sets and maps of values that are lowered

The operations of the semantics on sets of the input (members, inclusion, insertion, the filters of
intersections and differences) give what the same operations of the lowered program give on sets of
the same elements, related member by member (`Pm`), and its operations on maps (lookups, updates,
merges) on maps of related lookups (`LookRel`), where the semantics compares elements and keys, and
what they are lowered to, by their normal forms.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

section Sets
variable {fuel : Int}

/-- The equality of the semantics compares values of the input that `R` relates, with enough fuel,
as it compares what they are related to in the lowered program, with any. The input may need fuel,
to call the equivalence of a quotient, while the lowered program has no equality of its own. -/
def EqOn (O : Oracle) (Ps P : Program) (R : Value → Value → Prop) : Prop :=
  ∀ {a a' b b' : Value}, R a a' → R b b' →
    ∃ r : Bool, (∃ n, O.value_eq Ps n a b = .Ok r) ∧ ∀ n, O.value_eq P n a' b' = .Ok r

section EqOn
variable {O : Oracle} {Ps P : Program} {R : Value → Value → Prop}

/-- A result that the input has at a fuel, the lowered program has at every fuel. -/
theorem EqOn.low (hq : EqOn O Ps P R) (hO : O.Sound) {a a' b b' : Value} (ha : R a a')
    (hb : R b b') {n : Int} {r : Bool} (h : O.value_eq Ps n a b = .Ok r) (m : Int) :
    O.value_eq P m a' b' = .Ok r := by
  obtain ⟨r', ⟨k, e⟩, e'⟩ := hq ha hb
  have h1 := (Inox.Bridge.value_eq_mono_all hO (Int.le_max_left n k) a b).ok h
  have h2 := (Inox.Bridge.value_eq_mono_all hO (Int.le_max_right n k) a b).ok e
  rw [h1] at h2; cases h2
  exact e' m

/-- A result that the lowered program has, the input has at some fuel. -/
theorem EqOn.src (hq : EqOn O Ps P R) {a a' b b' : Value} (ha : R a a') (hb : R b b') {m : Int}
    {r : Bool} (h : O.value_eq P m a' b' = .Ok r) : ∃ n, O.value_eq Ps n a b = .Ok r := by
  obtain ⟨r', e, e'⟩ := hq ha hb
  rw [e' m] at h; cases h
  exact e

end EqOn

/-- `R` relates values without closures, which sets keep without comparing them. -/
def NoClo (R : Value → Value → Prop) : Prop :=
  ∀ {a a' : Value}, R a a' → contains_function a = false ∧ contains_function a' = false

open Classical in
/-- Whether a value is in a list whose elements the equality compares with it. -/
theorem contains_ok {O : Oracle} (hO : O.Sound) {P : Program} {v : Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ∃ b, O.value_eq P fuel x v = .Ok b) →
      O.set_contains P fuel xs v = .Ok (decide (∃ x ∈ xs, O.value_eq P fuel x v = .Ok true))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := h x (.head _)
    rw [hO.set_contains]
    simp only [hb]
    cases b
    · simp only [Bool.false_eq_true, dite_false]
      rw [contains_ok hO (fun y hy => h y (.tail _ hy))]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨y, hy, he⟩; exact ⟨y, .tail _ hy, he⟩
      · rintro ⟨y, hy, he⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [hb] at he; cases he
        · exact ⟨y, hy, he⟩
    · simp only [dite_true]
      congr 1
      exact (decide_eq_true ⟨x, .head _, hb⟩).symm

/-- A value that is in a list is equal to one of its elements. -/
theorem contains_true {O : Oracle} (hO : O.Sound) {P : Program} {v : Value} :
    ∀ {xs : List Value}, O.set_contains P fuel xs v = .Ok true →
      ∃ x ∈ xs, O.value_eq P fuel x v = .Ok true
  | [], h => by rw [hO.set_contains] at h; simp at h
  | x :: xs, h => by
    rw [hO.set_contains] at h
    simp only [] at h
    split at h
    · next b hb =>
      by_cases hbt : b = true
      · subst hbt; exact ⟨x, .head _, hb⟩
      · simp only [hbt] at h
        obtain ⟨y, hy, he⟩ := contains_true hO h
        exact ⟨y, .tail _ hy, he⟩
    all_goals cases h

/-- A value that is not in a list differs from each of its elements. -/
theorem contains_false {O : Oracle} (hO : O.Sound) {P : Program} {v : Value} :
    ∀ {xs : List Value}, O.set_contains P fuel xs v = .Ok false →
      ∀ x ∈ xs, O.value_eq P fuel x v = .Ok false
  | [], _, _, hx => by cases hx
  | x :: xs, h, y, hy => by
    rw [hO.set_contains] at h
    simp only [] at h
    split at h
    · next b hb =>
      by_cases hbt : b = true
      · simp [hbt] at h
      · simp only [hbt] at h
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [hb, Bool.eq_false_iff.mpr hbt]
        · exact contains_false hO h y hy
    all_goals cases h

open Classical in
/-- Whether a value is in elements of a set is, where the input has a result, whether what it is
lowered to is in what they are lowered to, member by member. -/
theorem set_contains_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v')
    {xs xs' : List Value} (h : Pm R xs xs') {r : Bool}
    (hr : O.set_contains Ps fuel xs v = .Ok r) (n : Int) : O.set_contains P n xs' v' = .Ok r := by
  rw [contains_ok hO fun x' hx' =>
    let ⟨_, _, rx⟩ := h.2 x' hx'; let ⟨b, _, e⟩ := hq rx hv; ⟨b, e n⟩]
  congr 1
  cases r
  · refine decide_eq_false ?_
    rintro ⟨x', hx', he⟩
    obtain ⟨x, hx, rx⟩ := h.2 x' hx'
    rw [hq.low hO rx hv (contains_false hO hr x hx) n] at he; cases he
  · obtain ⟨x, hx, he⟩ := contains_true hO hr
    obtain ⟨x', hx', rx⟩ := h.1 x hx
    exact decide_eq_true ⟨x', hx', hq.low hO rx hv he n⟩

/-- Adding an element to the elements of a set, and what it is lowered to to theirs, member by
member. -/
theorem set_insert_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) (hn : NoClo R) {v v' : Value} (hv : R v v')
    {xs xs' ys : List Value} (hx : Pm R xs xs') (h : set_insert O Ps fuel xs v = .Ok ys)
    (n : Int) : ∃ ys', set_insert O P n xs' v' = .Ok ys' ∧ Pm R ys ys' := by
  unfold set_insert at h ⊢
  rw [dite_eq_right (by simp [(hn hv).1]),
    without_functions_eq fun x hx' => let ⟨_, _, r⟩ := hx.1 x hx'; (hn r).1] at h
  rw [dite_eq_right (by simp [(hn hv).2]),
    without_functions_eq fun x hx' => let ⟨_, _, r⟩ := hx.2 x hx'; (hn r).2]
  split at h
  · next b hb =>
    rw [set_contains_pm hO hq hv hx hb n]
    by_cases hbt : b = true
    · simp only [dite_eq_left hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, hx⟩
    · simp only [dite_eq_right hbt, Result.Ok.injEq] at h ⊢
      subst h
      exact ⟨_, rfl, pm_cons hv hx⟩
  all_goals cases h

/-- The list `zs` holds values of `L` and, for each value of `L`, that value or one that is
equal to it. -/
def SetOf (O : Oracle) (P : Program) (fuel : Int) (zs L : List Value) : Prop :=
  (∀ z ∈ zs, z ∈ L) ∧ ∀ v ∈ L, v ∈ zs ∨ ∃ z ∈ zs, O.value_eq P fuel z v = .Ok true

/-- Adding elements to the elements of a set keeps these and makes a set of all of them. -/
theorem insert_all_setOf {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ {vs xs zs : List Value}, set_insert_all O P fuel xs vs = .Ok zs →
      (∀ x ∈ xs, x ∈ zs) ∧ SetOf O P fuel zs (xs ++ vs)
  | [], xs, zs, h => by
    unfold set_insert_all at h
    cases h
    exact ⟨fun _ h => h, fun z hz => by simpa using hz, fun v hv => .inl (by simpa using hv)⟩
  | v :: vs, xs, zs, h => by
    simp only [set_insert_all] at h
    split at h
    · next ys hys =>
      obtain ⟨hsub, ⟨hzL, hL⟩⟩ := insert_all_setOf hO h
      have hy : (∀ x ∈ xs, x ∈ ys) ∧ (∀ y ∈ ys, y = v ∨ y ∈ xs) ∧
          (v ∈ ys ∨ ∃ y ∈ ys, O.value_eq P fuel y v = .Ok true) := by
        unfold set_insert at hys
        split at hys
        · cases hys
          exact ⟨fun _ h => .tail _ h, fun _ h => List.mem_cons.mp h, .inl (.head _)⟩
        split at hys
        · next b hb =>
          by_cases hbt : b = true
          · simp only [dite_eq_left hbt, Result.Ok.injEq] at hys
            subst hys hbt
            obtain ⟨y, hy, he⟩ := contains_true hO hb
            exact ⟨fun _ h => h, fun _ h => .inr h, .inr ⟨y, (mem_without_functions.mp hy).1, he⟩⟩
          · simp only [dite_eq_right hbt, Result.Ok.injEq] at hys
            subst hys
            exact ⟨fun _ h => .tail _ h, fun _ h => List.mem_cons.mp h, .inl (.head _)⟩
        all_goals cases hys
      obtain ⟨hxy, hyx, hv⟩ := hy
      refine ⟨fun x hx => hsub x (hxy x hx), fun z hz => ?_, fun u hu => ?_⟩
      · rcases List.mem_append.mp (hzL z hz) with hz | hz
        · rcases hyx z hz with rfl | hz
          · simp
          · simp [hz]
        · simp [hz]
      · simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact .inl (hsub u (hxy u hu))
        · rcases hv with hv | ⟨y, hy, he⟩
          · exact .inl (hsub u hv)
          · exact .inr ⟨y, hsub y hy, he⟩
        · exact hL u (by simp [hu])
    all_goals cases h

open Classical in
/-- Adding elements to the elements of a set, where the equality compares all of them, gives a
set. -/
theorem insert_all_ok {O : Oracle} (hO : O.Sound) {P : Program} {L : List Value}
    (hL : ∀ a ∈ L, ∀ b ∈ L, ∃ r, O.value_eq P fuel a b = .Ok r) :
    ∀ {vs xs : List Value}, (∀ v ∈ vs, v ∈ L) → (∀ x ∈ xs, x ∈ L) →
      ∃ zs, set_insert_all O P fuel xs vs = .Ok zs
  | [], xs, _, _ => ⟨xs, by unfold set_insert_all; rfl⟩
  | v :: vs, xs, hv, hx => by
    have hc := contains_ok hO (v := v) (xs := without_functions xs) (P := P)
      (fun x hm => hL x (hx x (mem_without_functions.mp hm).1) v (hv v (.head _)))
    have hy : ∃ ys, set_insert O P fuel xs v = .Ok ys ∧ ∀ y ∈ ys, y ∈ L := by
      unfold set_insert
      by_cases hcl : contains_function v = true
      · rw [dite_eq_left hcl]
        refine ⟨v :: xs, rfl, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv _ (.head _)
        · exact hx y hy
      rw [dite_eq_right hcl, hc]
      by_cases hin : ∃ x ∈ without_functions xs, O.value_eq P fuel x v = .Ok true
      · simp only [hin, decide_true, dite_true]
        exact ⟨xs, rfl, hx⟩
      · simp only [hin, decide_false, Bool.false_eq_true, dite_false]
        refine ⟨v :: xs, rfl, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv _ (.head _)
        · exact hx y hy
    obtain ⟨ys, hys, hyL⟩ := hy
    obtain ⟨zs, hzs⟩ := insert_all_ok hO hL (fun w hw => hv w (.tail _ hw)) hyL
    exact ⟨zs, by simp only [set_insert_all, hys, hzs]⟩

/-- Sets of values related member by member, where the equality of the input keeps to the
relation. -/
theorem pm_setOf {O : Oracle} {Ps P : Program} {R : Value → Value → Prop} {H : Value → Prop}
    (hq : EqOn O Ps P R)
    (hcl : ∀ {n : Int} {x y y' : Value}, H x →
      (O.value_eq Ps n x y = .Ok true ∨ O.value_eq Ps n y x = .Ok true) → R y y' → R x y')
    {L L' zs zs' : List Value} (hH : ∀ x ∈ L, H x) (hL : Pm R L L') (h1 : SetOf O Ps fuel zs L)
    {n : Int} (h2 : SetOf O P n zs' L') : Pm R zs zs' := by
  refine ⟨fun z hz => ?_, fun z' hz' => ?_⟩
  · obtain ⟨p', hp', r⟩ := hL.1 z (h1.1 z hz)
    rcases h2.2 p' hp' with hp | ⟨z', hz', he⟩
    · exact ⟨p', hp, r⟩
    · obtain ⟨y, hy, ry⟩ := hL.2 z' (h2.1 z' hz')
      obtain ⟨m, e1⟩ := hq.src ry r he
      exact ⟨z', hz', hcl (hH z (h1.1 z hz)) (.inr e1) ry⟩
  · obtain ⟨y, hy, ry⟩ := hL.2 z' (h2.1 z' hz')
    rcases h1.2 y hy with hy' | ⟨z, hz, he⟩
    · exact ⟨y, hy', ry⟩
    · exact ⟨z, hz, hcl (hH z (h1.1 z hz)) (.inl he) ry⟩

/-- The equality of the lowered program compares any values that values of the input are
related to. -/
theorem eq_of_pm {O : Oracle} {Ps P : Program} {R : Value → Value → Prop} (hq : EqOn O Ps P R)
    {L L' : List Value} (hL : ∀ x' ∈ L', ∃ x ∈ L, R x x') {n : Int} :
    ∀ a ∈ L', ∀ b ∈ L', ∃ r, O.value_eq P n a b = .Ok r := fun a ha b hb =>
  let ⟨_, _, ra⟩ := hL a ha
  let ⟨_, _, rb⟩ := hL b hb
  let ⟨r, _, e⟩ := hq ra rb
  ⟨r, e n⟩

/-- Keeping the elements of a set that are, or are not, in another. -/
theorem set_filter_eq {O : Oracle} (hO : O.Sound) {P : Program} {ys : List Value} {keep : Bool}
    {f : Value → Bool} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.set_contains P fuel ys x = .Ok (f x)) →
      set_filter O P fuel xs ys keep = .Ok (xs.filter fun x => f x == keep)
  | [], _ => by simp [set_filter]
  | x :: xs, h => by
    simp only [set_filter, h x (.head _), set_filter_eq hO (xs := xs) (fun y hy => h y (.tail _ hy))]
    by_cases hk : f x = keep
    · simp [hk]
    · simp [hk]

/-- What keeping the elements of a set that are, or are not, in another gives. -/
theorem set_filter_inv {O : Oracle} {P : Program} {ys : List Value} {keep : Bool} :
    ∀ {xs zs : List Value}, set_filter O P fuel xs ys keep = .Ok zs →
      (∀ x ∈ xs, ∃ b, O.set_contains P fuel ys x = .Ok b) ∧
        ∀ x, x ∈ zs ↔ x ∈ xs ∧ O.set_contains P fuel ys x = .Ok keep
  | [], zs, h => by simp only [set_filter] at h; cases h; simp
  | x :: xs, zs, h => by
    simp only [set_filter] at h
    split at h
    · next b hb =>
      split at h
      · next ws hws =>
        obtain ⟨h1, h2⟩ := set_filter_inv hws
        refine ⟨fun y hy => ?_, fun y => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨b, hb⟩
          · exact h1 y hy
        · by_cases hk : b = keep
          · simp only [hk, dite_true] at h
            cases h
            subst hk
            simp only [List.mem_cons, h2]
            constructor
            · rintro (rfl | h)
              · exact ⟨.inl rfl, hb⟩
              · exact ⟨.inr h.1, h.2⟩
            · rintro ⟨rfl | h, e⟩
              · exact .inl rfl
              · exact .inr ⟨h, e⟩
          · simp only [hk, dite_false] at h
            cases h
            simp only [List.mem_cons, h2]
            constructor
            · exact fun h => ⟨.inr h.1, h.2⟩
            · rintro ⟨rfl | h, e⟩
              · rw [hb] at e; cases e; exact absurd rfl hk
              · exact ⟨h, e⟩
      all_goals cases h
    all_goals cases h

open Classical in
/-- Keeping the elements of a set that are, or are not, in another, and those of what they are
lowered to, member by member. -/
theorem set_filter_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {keep : Bool}
    {xs xs' ys ys' zs : List Value} (hx : Pm R xs xs') (hy : Pm R ys ys')
    (h : set_filter O Ps fuel xs ys keep = .Ok zs) (n : Int) :
    ∃ zs', set_filter O P n xs' ys' keep = .Ok zs' ∧ Pm R zs zs' := by
  obtain ⟨h1, h2⟩ := set_filter_inv h
  have hc : ∀ {x x' b}, R x x' → O.set_contains Ps fuel ys x = .Ok b →
      O.set_contains P n ys' x' = .Ok b := fun r e => set_contains_pm hO hq r hy e n
  have hs : ∀ x' ∈ xs', O.set_contains P n ys' x' =
      .Ok (decide (O.set_contains P n ys' x' = .Ok true)) := fun x' hx' => by
    obtain ⟨x, hm, r⟩ := hx.2 x' hx'
    obtain ⟨b, e⟩ := h1 x hm
    rw [hc r e]; cases b <;> simp
  have hz := set_filter_eq hO (keep := keep) hs
  obtain ⟨-, h2'⟩ := set_filter_inv hz
  refine ⟨_, hz, fun x hm => ?_, fun x' hm => ?_⟩
  · obtain ⟨hm, e⟩ := (h2 x).mp hm
    obtain ⟨x', hm', r⟩ := hx.1 x hm
    exact ⟨x', (h2' x').mpr ⟨hm', hc r e⟩, r⟩
  · obtain ⟨hm', e'⟩ := (h2' x').mp hm
    obtain ⟨x, hm, r⟩ := hx.2 x' hm'
    obtain ⟨b, e⟩ := h1 x hm
    rw [hc r e] at e'
    exact ⟨x, (h2 x).mpr ⟨hm, e.trans e'⟩, r⟩

theorem pm_append {R : Value → Value → Prop} {xs xs' ys ys' : List Value} (hx : Pm R xs xs')
    (hy : Pm R ys ys') : Pm R (xs ++ ys) (xs' ++ ys') := by
  refine ⟨fun x hm => ?_, fun x' hm => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, hy, r⟩ := hx.1 x hm; exact ⟨y, List.mem_append.mpr (.inl hy), r⟩
    · obtain ⟨y, hy, r⟩ := hy.1 x hm; exact ⟨y, List.mem_append.mpr (.inr hy), r⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, hy, r⟩ := hx.2 x' hm; exact ⟨y, List.mem_append.mpr (.inl hy), r⟩
    · obtain ⟨y, hy, r⟩ := hy.2 x' hm; exact ⟨y, List.mem_append.mpr (.inr hy), r⟩

/-- Adding elements to the elements of a set, and what they are lowered to to theirs, member by
member. -/
theorem set_insert_all_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} {H : Value → Prop} (hq : EqOn O Ps P R)
    (hcl : ∀ {n : Int} {x y y' : Value}, H x →
      (O.value_eq Ps n x y = .Ok true ∨ O.value_eq Ps n y x = .Ok true) → R y y' → R x y')
    {xs xs' vs vs' zs : List Value} (hH : ∀ x ∈ xs ++ vs, H x) (hx : Pm R xs xs')
    (hv : Pm R vs vs') (h : set_insert_all O Ps fuel xs vs = .Ok zs)
    (n : Int) : ∃ zs', set_insert_all O P n xs' vs' = .Ok zs' ∧ Pm R zs zs' := by
  have hL := pm_append hx hv
  obtain ⟨zs', hzs'⟩ := insert_all_ok hO (eq_of_pm hq hL.2) (xs := xs') (vs := vs')
    (fun v hm => List.mem_append.mpr (.inr hm)) (fun x hm => List.mem_append.mpr (.inl hm))
  exact ⟨zs', hzs', pm_setOf hq hcl hH hL (insert_all_setOf hO h).2
    (insert_all_setOf hO hzs').2⟩

open Classical in
/-- Whether elements are all in a set, where the equality compares them with its elements. -/
theorem subset_ok {O : Oracle} (hO : O.Sound) {P : Program} {ys : List Value}
    {f : Value → Bool} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.set_contains P fuel ys x = .Ok (f x)) →
      O.subset P fuel xs ys = .Ok (xs.all f)
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]
    simp only [h x (.head _)]
    cases hfx : f x
    · simp [hfx]
    · simp only [dite_true]
      rw [subset_ok hO (fun y hy => h y (.tail _ hy))]
      simp [hfx]

/-- What a set whose elements are, or are not, all in another says of these elements. -/
theorem subset_inv {O : Oracle} (hO : O.Sound) {P : Program} {ys : List Value} :
    ∀ {xs : List Value} {r : Bool}, O.subset P fuel xs ys = .Ok r →
      if r then ∀ x ∈ xs, O.set_contains P fuel ys x = .Ok true
      else ∃ x ∈ xs, O.set_contains P fuel ys x = .Ok false
  | [], r, h => by rw [hO.subset] at h; cases h; simp
  | x :: xs, r, h => by
    rw [hO.subset] at h
    simp only [] at h
    split at h
    · next b hb =>
      cases b
      · simp only [Bool.false_eq_true, dite_false] at h
        cases h
        exact ⟨x, .head _, hb⟩
      · simp only [dite_true] at h
        have ih := subset_inv hO h
        cases r
        · obtain ⟨y, hy, e⟩ := ih
          exact ⟨y, .tail _ hy, e⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hb
          · exact ih y hy
    all_goals cases h

open Classical in
/-- Whether the elements of a set are all in another is, where the input has a result, whether what
they are lowered to are all in what those are lowered to, member by member. -/
theorem subset_pm {O : Oracle} (hO : O.Sound) {Ps P : Program}
    {R : Value → Value → Prop} (hq : EqOn O Ps P R) {xs xs' ys ys' : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys') {r : Bool} (h : O.subset Ps fuel xs ys = .Ok r) (n : Int) :
    O.subset P n xs' ys' = .Ok r := by
  have hc : ∀ {x x' b}, R x x' → O.set_contains Ps fuel ys x = .Ok b →
      O.set_contains P n ys' x' = .Ok b := fun r e => set_contains_pm hO hq r hy e n
  have hs : ∀ x' ∈ xs', ∃ b, O.set_contains P n ys' x' = .Ok b := fun x' hx' =>
    let ⟨_, _, rx⟩ := hx.2 x' hx'
    ⟨_, contains_ok hO fun y' hy' =>
      let ⟨_, _, ry⟩ := hy.2 y' hy'; let ⟨b, _, e⟩ := hq ry rx; ⟨b, e n⟩⟩
  have hf : ∀ x' ∈ xs', O.set_contains P n ys' x' =
      .Ok (decide (O.set_contains P n ys' x' = .Ok true)) := fun x' hx' => by
    obtain ⟨b, e⟩ := hs x' hx'
    rw [e]; cases b <;> simp
  rw [subset_ok hO hf]
  congr 1
  have hi := subset_inv hO h
  cases r
  · obtain ⟨x, hm, e⟩ := hi
    obtain ⟨x', hm', rx⟩ := hx.1 x hm
    refine List.all_eq_false.mpr ⟨x', hm', ?_⟩
    rw [hc rx e]; simp
  · refine List.all_eq_true.mpr fun x' hm' => ?_
    obtain ⟨x, hm, rx⟩ := hx.2 x' hm'
    exact decide_eq_true (hc rx (hi x hm))

/-- A set of `L` with more elements added is a set of `L` and of these. -/
theorem setOf_extend {O : Oracle} {P : Program} {xs ys L M : List Value} (h1 : SetOf O P fuel xs L)
    (hsub : ∀ x ∈ xs, x ∈ ys) (h2 : SetOf O P fuel ys (xs ++ M)) : SetOf O P fuel ys (M ++ L) := by
  refine ⟨fun y hy => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp (h2.1 y hy) with hy | hy
    · exact List.mem_append.mpr (.inr (h1.1 y hy))
    · exact List.mem_append.mpr (.inl hy)
  · rcases List.mem_append.mp hu with hu | hu
    · exact h2.2 u (List.mem_append.mpr (.inr hu))
    · rcases h1.2 u hu with hu | ⟨x, hx, he⟩
      · exact .inl (hsub u hu)
      · exact .inr ⟨x, hsub x hx, he⟩

end Sets

section Maps
open Classical
variable {O : Oracle} {Ps : Program} {fuel : Int}

/-- The entries of a map whose key is of the class of `a` (of the same `canonD`). -/
noncomputable def keyIs (a : Value) (e : MapEntry) : Bool := decide (canonD (entryKey e) = canonD a)

/-- The entries of a map whose key is not of the class of `a`. -/
noncomputable def keyOut (a : Value) (e : MapEntry) : Bool := !keyIs a e

/-- Where the semantics compares the keys of `xs` with `a` by their normal forms, the lookup of `a`
finds the value of the first entry of the class of `a`. -/
theorem map_get_m (hO : O.Sound) {a d : Value} : ∀ {xs : List MapEntry}, (∀ k ∈ entryKeys xs,
      O.value_eq Ps fuel k a = .Ok (decide (canonD k = canonD a))) →
      O.map_get Ps fuel xs a d = .Ok (mget xs d a)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry k b :: xs, h => by
    rw [hO.map_get]
    dsimp only
    rw [h k (by simp [map_keys])]
    by_cases hk : canonD k = canonD a
    · simp [hk, mget, keyCls, entryKey, clsVal, entryVal]
    · simp only [hk, decide_false, Bool.false_eq_true, dite_false]
      rw [map_get_m hO fun k' hm => h k' (by simp only [map_keys]; exact .tail _ hm)]
      simp [mget, keyCls, entryKey, hk]

/-- Where the semantics compares the keys of `xs` with `a` by their normal forms, the removal of
`a` removes the entries of the class of `a`. -/
theorem map_remove_eraseP {a : Value} :
    ∀ {xs : List MapEntry}, (∀ k ∈ entryKeys xs,
      O.value_eq Ps fuel k a = .Ok (decide (canonD k = canonD a))) →
      map_remove O Ps fuel xs a = .Ok (xs.filter (keyOut a))
  | [], _ => by simp [map_remove]
  | .MapEntry k b :: xs, h => by
    rw [map_remove]
    rw [h k (by simp [map_keys]), List.filter_cons,
      map_remove_eraseP fun k' hm => h k' (by simp only [map_keys]; exact .tail _ hm)]
    by_cases hk : canonD k = canonD a
    · simp [hk, keyOut, keyIs, entryKey]
    · simp [hk, keyOut, keyIs, entryKey]

/-- Where the semantics compares keys by their normal forms, putting `a` removes the entries of its
class and adds it in front. -/
theorem map_put_eraseP {a v : Value} {xs : List MapEntry}
    (h : ∀ k ∈ entryKeys xs, O.value_eq Ps fuel k a = .Ok (decide (canonD k = canonD a))) :
    map_put O Ps fuel xs a v = .Ok (.MapEntry a v :: xs.filter (keyOut a)) := by
  simp only [map_put, map_remove_eraseP h]

/-- The entries whose key has no element of its class in `ks`. -/
noncomputable def outOf (ks : List Value) (e : MapEntry) : Bool :=
  !decide (∃ x ∈ ks, canonD x = canonD (entryKey e))

/-- Where the semantics compares keys by their normal forms, `map_without` keeps the entries whose
key has no element of its class in `ks`. -/
theorem map_without_filter (hO : O.Sound) {ks : List Value} :
    ∀ {xs : List MapEntry}, (∀ k ∈ entryKeys xs, ∀ x ∈ ks,
      O.value_eq Ps fuel x k = .Ok (decide (canonD x = canonD k))) →
      map_without O Ps fuel xs ks = .Ok (xs.filter (outOf ks))
  | [], _ => by simp [map_without]
  | .MapEntry k b :: xs, h => by
    rw [map_without, set_contains_c hO.toSoundRest (h k (by simp [map_keys]))]
    dsimp only
    rw [map_without_filter hO fun k' hm => h k' (by simp only [map_keys]; exact .tail _ hm)]
    by_cases hk : ∃ x ∈ ks, canonD x = canonD k <;>
      simp [outOf, entryKey, hk]

theorem keyCls_eraseP (a v : Value) : ∀ xs : List MapEntry,
    keyCls v (xs.filter (keyOut a)) = if v = canonD a then [] else keyCls v xs
  | [] => by simp [keyCls]
  | e :: xs => by
    have ih := keyCls_eraseP a v xs
    simp only [keyCls] at ih ⊢
    rw [List.filter_cons]
    by_cases he : canonD (entryKey e) = canonD a
    · have : keyOut a e = false := by simp [keyOut, keyIs, he]
      simp only [this, Bool.false_eq_true, ite_false, ih]
      by_cases hv : v = canonD a
      · simp [hv]
      · have : ¬ canonD (entryKey e) = v := fun h => hv (h ▸ he)
        simp [hv, this]
    · have : keyOut a e = true := by simp [keyOut, keyIs, he]
      simp only [this, ite_true, List.filter_cons, ih]
      by_cases hv : v = canonD a
      · subst hv; simp [he]
      · simp only [hv, ite_false]

/-- Putting an entry gives its value to the lookups of its key and keeps the others. -/
theorem mget_put {a v d b : Value} {xs : List MapEntry} :
    mget (.MapEntry a v :: xs.filter (keyOut a)) d b =
      if canonD b = canonD a then v else mget xs d b := by
  have h := keyCls_eraseP a (canonD b) xs
  simp only [mget, keyCls, List.filter_cons, entryKey] at h ⊢
  rw [h]
  by_cases hb : canonD b = canonD a
  · simp [hb, clsVal, entryVal]
  · simp [hb, Ne.symm hb]

/-- Lookups in the entries whose key has no element of its class in `ks`. -/
theorem mget_outOf {ks : List Value} {xs : List MapEntry} {d b : Value} :
    mget (xs.filter (outOf ks)) d b =
      if ∃ x ∈ ks, canonD x = canonD b then d else mget xs d b := by
  have h : keyCls (canonD b) (xs.filter (outOf ks)) =
      if ∃ x ∈ ks, canonD x = canonD b then [] else keyCls (canonD b) xs := by
    simp only [keyCls, List.filter_filter]
    split
    · next hq =>
      rw [List.filter_eq_nil_iff]
      intro e _ he
      simp only [Bool.and_eq_true, decide_eq_true_eq, outOf, Bool.not_eq_true',
        decide_eq_false_iff_not] at he
      exact he.2 (he.1 ▸ hq)
    · next hq =>
      apply List.filter_congr
      intro e _
      by_cases he : canonD (entryKey e) = canonD b
      · simp [outOf, he, hq]
      · simp [he]
  rw [mget, h]
  split <;> rfl

/-- The keys of the entries of a map that a put adds to. -/
theorem entryKeys_put {a v b : Value} {xs : List MapEntry}
    (h : b ∈ entryKeys (.MapEntry a v :: xs.filter (keyOut a))) : b = a ∨ b ∈ entryKeys xs := by
  simp only [map_keys, List.mem_cons] at h
  exact h.imp_right fun h => (keys_sublist List.filter_sublist).subset h

/-- What a merge gives: the entries `zs`, of the default `d2`, give the keys of the classes of `ks`
the values that the entries `xs` with the default `d1` give them, and the others those of `ys`. -/
structure MergeC (ks : List Value) (xs : List MapEntry) (d1 : Value) (ys : List MapEntry)
    (d2 : Value) (zs : List MapEntry) : Prop where
  get (b : Value) : mget zs d2 b =
    if ∃ x ∈ ks, canonD x = canonD b then mget xs d1 b else mget ys d2 b
  key (b : Value) : b ∈ entryKeys zs → b ∈ ks ∨ b ∈ entryKeys ys
  val (a b : Value) : MapEntry.MapEntry a b ∈ zs →
    MapEntry.MapEntry a b ∈ ys ∨ b = d1 ∨ ∃ k, MapEntry.MapEntry k b ∈ xs

/-- Where the semantics compares the values of `Q` by their normal forms, `map_take` gives the keys
of `ks` the values of the entries it takes from. -/
theorem map_take_m (hO : O.Sound) {Q : Value → Prop}
    (hq : ∀ a b, Q a → Q b → O.value_eq Ps fuel a b = .Ok (decide (canonD a = canonD b)))
    {xs : List MapEntry} {d1 : Value} (hx : ∀ k ∈ entryKeys xs, Q k) (d2 : Value) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ x ∈ ks, Q x) → (∀ k ∈ entryKeys acc, Q k) →
      ∃ zs, map_take O Ps fuel acc ks xs d1 = .Ok zs ∧ MergeC ks xs d1 acc d2 zs
  | [], acc, _, _ => ⟨acc, by simp only [map_take], ⟨by simp, fun _ h => .inr h, fun _ _ h => .inl h⟩⟩
  | k :: ks, acc, hk, ha => by
    have hkQ := hk k (.head _)
    have ha' : ∀ b ∈ entryKeys (.MapEntry k (mget xs d1 k) :: acc.filter (keyOut k)), Q b :=
      fun b hb => (entryKeys_put hb).elim (fun h => h ▸ hkQ) (ha b)
    obtain ⟨zs, h, hz⟩ := map_take_m hO hq hx d2 (fun x hx' => hk x (.tail _ hx')) ha'
    refine ⟨zs, ?_, fun b => ?_, fun b hb => ?_, fun a b hb => ?_⟩
    · rw [map_take, map_get_m hO fun a h => hq _ _ (hx a h) hkQ]
      dsimp only
      rw [map_put_eraseP fun a h => hq _ _ (ha a h) hkQ]
      exact h
    · rw [hz.get, mget_put]
      by_cases h1 : ∃ x ∈ ks, canonD x = canonD b
      · simp [h1]
      · by_cases h2 : canonD k = canonD b
        · rw [ite_eq_right h1, ite_eq_left h2.symm, ite_eq_left ⟨k, .head _, h2⟩]
          exact mget_congr h2
        · rw [ite_eq_right h1, ite_eq_right (Ne.symm h2), ite_eq_right]
          rintro ⟨x, hx, e⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h2 e
          · exact h1 ⟨x, hx, e⟩
    · rcases hz.key b hb with h | h
      · exact .inl (.tail _ h)
      · exact (entryKeys_put h).imp (fun h => List.mem_cons.mpr (.inl h)) id
    · rcases hz.val a b hb with h | h
      · rcases List.mem_cons.mp h with h | h
        · cases h
          exact .inr ((mget_mem xs d1 _).imp id fun ⟨k, h, _⟩ => ⟨k, h⟩)
        · exact .inl (List.mem_of_mem_filter h)
      · exact .inr h

/-- Where the semantics compares the values of `Q` by their normal forms, it merges maps of such
keys. -/
theorem map_merge_m (hO : O.Sound) {Q : Value → Prop}
    (hq : ∀ a b, Q a → Q b → O.value_eq Ps fuel a b = .Ok (decide (canonD a = canonD b)))
    {ks : List Value} {xs ys : List MapEntry} {d1 : Value} (hk : ∀ x ∈ ks, Q x)
    (hx : ∀ k ∈ entryKeys xs, Q k) (hy : ∀ k ∈ entryKeys ys, Q k) (d2 : Value) :
    ∃ rest zs, map_without O Ps fuel ys ks = .Ok rest ∧
      map_take O Ps fuel rest ks xs d1 = .Ok zs ∧ MergeC ks xs d1 ys d2 zs := by
  have hs := keys_sublist (List.filter_sublist (p := outOf ks) (l := ys))
  obtain ⟨zs, h, hz⟩ := map_take_m hO hq hx d2 hk fun k h => hy k (hs.subset h)
  refine ⟨_, zs, map_without_filter hO fun k h x hx' => hq _ _ (hk x hx') (hy k h), h,
    fun b => ?_, fun b hb => (hz.key b hb).imp_right fun h => hs.subset h, fun a b hb =>
      (hz.val a b hb).imp_left fun h => (List.mem_filter.mp h).1⟩
  rw [hz.get, mget_outOf]
  split <;> rfl

section Rel
variable {Rk Rw : Value → Value → Prop}

theorem lookRel_nil {d d' : Value} (hd : Rw d d') : LookRel Rk Rw [] d [] d' :=
  ⟨hd, by simp [map_keys], by simp [map_keys], by simp⟩

/-- Putting related keys and values in maps of related lookups. -/
theorem lookRel_put (hk : KeepsD Rk) (hl : LeftD Rk) {xs xs' : List MapEntry}
    {d d' a a' v v' : Value} (fk : ∀ a ∈ entryKeys xs, FoV a) (h : LookRel Rk Rw xs d xs' d')
    (fa : FoV a) (ha : Rk a a') (hv : Rw v v') :
    LookRel Rk Rw (.MapEntry a v :: xs.filter (keyOut a)) d
      (.MapEntry a' v' :: xs'.filter (keyOut a')) d' := by
  refine ⟨h.1, fun b hb hn => ?_, fun b' hb => ?_, fun x y hm => ?_⟩
  · rw [mget_put] at hn ⊢
    by_cases hc : canonD b = canonD a
    · refine ⟨a', hl _ _ _ ha hc.symm, ?_⟩
      rw [mget_put, ite_eq_left hc, ite_eq_left rfl]; exact hv
    · rw [ite_eq_right hc] at hn ⊢
      have hm : b ∈ entryKeys xs := (entryKeys_put hb).resolve_left fun h => hc (h ▸ rfl)
      obtain ⟨b', r1, r2⟩ := h.2.1 b hm hn
      refine ⟨b', r1, ?_⟩
      rwa [mget_put, ite_eq_right fun h => hc ((hk _ _ _ _ (fk b hm) fa r1 ha).mpr h)]
  · have key : ∀ b, FoV b → Rk b b' → Rw (mget xs d b) (mget xs' d' b') ∨ b = a →
        Rw (mget (.MapEntry a v :: xs.filter (keyOut a)) d b)
          (mget (.MapEntry a' v' :: xs'.filter (keyOut a')) d' b') := fun b fb r hr => by
      rw [mget_put, mget_put]
      by_cases hc : canonD b = canonD a
      · rwa [ite_eq_left hc, ite_eq_left ((hk _ _ _ _ fb fa r ha).mp hc)]
      · rw [ite_eq_right hc, ite_eq_right fun h => hc ((hk _ _ _ _ fb fa r ha).mpr h)]
        exact hr.resolve_right fun h => hc (h ▸ rfl)
    rcases entryKeys_put hb with rfl | hb
    · exact ⟨a, fa, ha, key a fa ha (.inr rfl)⟩
    · obtain ⟨b, fb, r1, r2⟩ := h.2.2.1 b' hb
      exact ⟨b, fb, r1, key b fb r1 (.inl r2)⟩
  · rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ⟨v, hv⟩
    · exact h.2.2.2 x y (List.mem_of_mem_filter hm)

/-- Merging maps of related lookups by sets of related keys. -/
theorem lookRel_merge (hk : KeepsD Rk) (hl : LeftD Rk) (hw : LeftD Rw) {ks ks' : List Value}
    {xs xs' ys ys' zs zs' : List MapEntry} {d1 d1' d2 d2' : Value} (hks : Pm Rk ks ks')
    (hx : LookRel Rk Rw xs d1 xs' d1') (hy : LookRel Rk Rw ys d2 ys' d2')
    (fk : ∀ a ∈ ks, FoV a) (fx : ∀ a ∈ entryKeys xs, FoV a) (fy : ∀ a ∈ entryKeys ys, FoV a)
    (h : MergeC ks xs d1 ys d2 zs) (h' : MergeC ks' xs' d1' ys' d2' zs') :
    LookRel Rk Rw zs d2 zs' d2' := by
  have hin : ∀ {a a'}, FoV a → Rk a a' →
      ((∃ x ∈ ks, canonD x = canonD a) ↔ ∃ x ∈ ks', canonD x = canonD a') := by
    intro a a' fa r
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨x', hx', r'⟩ := hks.1 x hx
      exact ⟨x', hx', (hk _ _ _ _ (fk x hx) fa r' r).mp e⟩
    · rintro ⟨x', hx', e⟩
      obtain ⟨x, hx, r'⟩ := hks.2 x' hx'
      exact ⟨x, hx, (hk _ _ _ _ (fk x hx) fa r' r).mpr e⟩
  have key : ∀ {a a'}, FoV a → Rk a a' → Rw (mget zs d2 a) (mget zs' d2' a') := by
    intro a a' fa r
    rw [h.get, h'.get]
    by_cases hc : ∃ x ∈ ks, canonD x = canonD a
    · rw [ite_eq_left hc, ite_eq_left ((hin fa r).mp hc)]
      exact lookRel_get (A := .IntegerType) (B := .IntegerType) hk hw (.inr fx) hx fa r
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ((hin fa r).mpr h)]
      exact lookRel_get (A := .IntegerType) (B := .IntegerType) hk hw (.inr fy) hy fa r
  refine ⟨hy.1, fun a ha hn => ?_, fun a' ha => ?_, fun a b hm => ?_⟩
  · have fa := (h.key a ha).elim (fk a) (fy a)
    by_cases hc : ∃ x ∈ ks, canonD x = canonD a
    · obtain ⟨x, hx, e⟩ := hc
      obtain ⟨x', -, r⟩ := hks.1 x hx
      exact ⟨x', hl _ _ _ r e, key fa (hl _ _ _ r e)⟩
    · rw [h.get, ite_eq_right hc] at hn
      obtain ⟨a', r, -⟩ := hy.2.1 a
        ((h.key a ha).resolve_left fun h => hc ⟨a, h, rfl⟩) hn
      exact ⟨a', r, key fa r⟩
  · rcases h'.key a' ha with ha | ha
    · obtain ⟨a, ha, r⟩ := hks.2 a' ha
      exact ⟨a, fk a ha, r, key (fk a ha) r⟩
    · obtain ⟨a, fa, r, -⟩ := hy.2.2.1 a' ha
      exact ⟨a, fa, r, key fa r⟩
  · rcases h'.val a b hm with hm | rfl | ⟨k, hm⟩
    · exact hy.2.2.2 a b hm
    · exact ⟨_, hx.1⟩
    · exact hx.2.2.2 k b hm

/-- A key related to one of a table finds a related value in it. -/
theorem tabRel_get (hk : KeepsD Rk) {L : List Value} (hL : ∀ a ∈ L, IsPrim a = true)
    {xs xs' : List MapEntry} {d d' a a' : Value} (h : TabRel Rk Rw L xs d xs' d') (fa : FoV a)
    (ha : Rk a a') (haL : a' ∈ L) : Rw (mget xs d a) (mget xs' d' a') := by
  obtain ⟨a0, f0, r0, r⟩ := ((tabRel_iff hL).mp h).1 a' haL
  rwa [mget_congr ((hk _ _ _ _ f0 fa r0 ha).mpr rfl)] at r

/-- Putting related keys and values in a map and its table. -/
theorem tabRel_put (hk : KeepsD Rk) (hl : LeftD Rk) {L : List Value} (hL : ∀ a ∈ L, IsPrim a = true)
    {xs xs' : List MapEntry} {d d' a a' v v' : Value} (fk : ∀ a ∈ entryKeys xs, FoV a)
    (h : TabRel Rk Rw L xs d xs' d') (fa : FoV a) (ha : Rk a a') (haL : a' ∈ L) (hv : Rw v v') :
    TabRel Rk Rw L (.MapEntry a v :: xs.filter (keyOut a)) d
      (.MapEntry a' v' :: xs'.filter (keyOut a')) d' := by
  rw [tabRel_iff hL] at h ⊢
  refine ⟨fun b' hb => ?_, fun b hb hn => ?_, fun b' hb => ?_, h.2.2.2.1, fun c' w hm => ?_⟩
  rotate_right
  · rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ⟨v, hv⟩
    · exact h.2.2.2.2 _ _ (List.mem_of_mem_filter hm)
  · obtain ⟨b, fb, r1, r2⟩ := h.1 b' hb
    refine ⟨b, fb, r1, ?_⟩
    rw [mget_put, mget_put]
    by_cases hc : canonD b = canonD a
    · rwa [ite_eq_left hc, ite_eq_left ((hk _ _ _ _ fb fa r1 ha).mp hc)]
    · rwa [ite_eq_right hc, ite_eq_right fun h => hc ((hk _ _ _ _ fb fa r1 ha).mpr h)]
  · by_cases hc : canonD b = canonD a
    · refine ⟨a', haL, hl _ _ _ ha hc.symm, ?_⟩
      rw [mget_put, mget_put, ite_eq_left hc, ite_eq_left rfl]; exact hv
    · rw [mget_put, ite_eq_right hc] at hn
      have hm : b ∈ entryKeys xs := (entryKeys_put hb).resolve_left fun h => hc (h ▸ rfl)
      obtain ⟨b', hbL, r1, r2⟩ := h.2.1 b hm hn
      refine ⟨b', hbL, r1, ?_⟩
      rw [mget_put, ite_eq_right hc, mget_put,
        ite_eq_right fun h => hc ((hk _ _ _ _ (fk b hm) fa r1 ha).mpr h)]
      exact r2
  · rcases entryKeys_put hb with rfl | hb
    · exact haL
    · exact h.2.2.1 b' hb

/-- Merging maps and their tables by sets of related keys. -/
theorem tabRel_merge (hk : KeepsD Rk) (hl : LeftD Rk) {L : List Value} (hL : ∀ a ∈ L, IsPrim a = true)
    {ks ks' : List Value} {xs xs' ys ys' zs zs' : List MapEntry} {d1 d1' d2 d2' : Value}
    (hks : Pm Rk ks ks') (hkL : ∀ a' ∈ ks', a' ∈ L)
    (hx : ∀ a a', FoV a → Rk a a' → a' ∈ L → Rw (mget xs d1 a) (mget xs' d1' a'))
    (hxe : (∃ b, Rw b d1') ∧ ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → ∃ b, Rw b b')
    (hy : TabRel Rk Rw L ys d2 ys' d2') (fk : ∀ a ∈ ks, FoV a) (fy : ∀ a ∈ entryKeys ys, FoV a)
    (h : MergeC ks xs d1 ys d2 zs) (h' : MergeC ks' xs' d1' ys' d2' zs') :
    TabRel Rk Rw L zs d2 zs' d2' := by
  have hin : ∀ {a a'}, FoV a → Rk a a' →
      ((∃ x ∈ ks, canonD x = canonD a) ↔ ∃ x ∈ ks', canonD x = canonD a') := by
    intro a a' fa r
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨x', hx', r'⟩ := hks.1 x hx
      exact ⟨x', hx', (hk _ _ _ _ (fk x hx) fa r' r).mp e⟩
    · rintro ⟨x', hx', e⟩
      obtain ⟨x, hx, r'⟩ := hks.2 x' hx'
      exact ⟨x, hx, (hk _ _ _ _ (fk x hx) fa r' r).mpr e⟩
  have hy' := (tabRel_iff hL).mp hy
  rw [tabRel_iff hL]
  refine ⟨fun b' hb => ?_, fun a ha hn => ?_, fun b' hb => ?_, hy'.2.2.2.1, fun a b hm => ?_⟩
  rotate_right
  · rcases h'.val a b hm with hm | rfl | ⟨k, hm⟩
    · exact hy'.2.2.2.2 a b hm
    · exact hxe.1
    · exact hxe.2 k b hm
  · obtain ⟨b, fb, r1, -⟩ := hy'.1 b' hb
    refine ⟨b, fb, r1, ?_⟩
    rw [h.get, h'.get]
    by_cases hc : ∃ x ∈ ks, canonD x = canonD b
    · rw [ite_eq_left hc, ite_eq_left ((hin fb r1).mp hc)]
      exact hx _ _ fb r1 hb
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ((hin fb r1).mpr h)]
      exact tabRel_get hk hL hy fb r1 hb
  · by_cases hc : ∃ x ∈ ks, canonD x = canonD a
    · obtain ⟨x, hx1, e⟩ := hc
      obtain ⟨x', hx', r⟩ := hks.1 x hx1
      refine ⟨x', hkL x' hx', hl _ _ _ r e, ?_⟩
      rw [h.get, ite_eq_left ⟨x, hx1, e⟩, h'.get, ite_eq_left ⟨x', hx', rfl⟩, ← mget_congr e]
      exact hx _ _ (fk x hx1) r (hkL x' hx')
    · rw [h.get, ite_eq_right hc] at hn
      have hm := (h.key a ha).resolve_left fun h => hc ⟨a, h, rfl⟩
      obtain ⟨a', haL, r1, r2⟩ := hy'.2.1 a hm hn
      refine ⟨a', haL, r1, ?_⟩
      rw [h.get, ite_eq_right hc, h'.get, ite_eq_right fun h => hc ((hin (fy a hm) r1).mpr h)]
      exact r2
  · rcases h'.key b' hb with hb | hb
    · exact hkL b' hb
    · exact hy'.2.2.1 b' hb

end Rel

end Maps

/-! ## Values of a kind of elements -/

section Elements
variable {K : CMap} {C : Codes} {CT : DCodes} {E : Id → Bool} {O : Oracle} {Ps P : Program}
  {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}

/-- First-order values have no closures. -/
theorem foV_noClo {v : Value} (h : FoV v) : contains_function v = false := by
  induction h with
  | @prim v h => cases v <;> first | rfl | simp [IsPrim] at h
  | tuple _ ih | adt _ ih | set _ ih => simp only [contains_function]; exact any_no_closure_iff.mpr ih
  | map _ _ _ ihd ihk ihw =>
    simp only [contains_function, Bool.or_eq_false_iff]
    exact ⟨any_no_closure_map_iff.mpr fun k v hm => ⟨ihk k v hm, ihw k v hm⟩, ihd⟩

namespace Own

/-- Values of a kind of elements, and what they are lowered to, have no closures. -/
theorem vh_noClo (hE : ElCtors E K.kinds) {e : LK} (he : elK E e = true) :
    NoClo fun a b => VH K.kinds Cd K C e a b CT :=
  fun h => ⟨foV_noClo (has_foV hE.fo h.1 (elK_foK he)), foV_noClo (vk_foV hE he h.2)⟩

/-- A value of a kind of elements that the semantics finds equal to a value that is lowered is
lowered to the same. -/
theorem vh_close (hO : O.Sound) (hE : ElCtors E K.kinds) (hs : NoOwnEq E K.kinds Ps) {e : LK}
    (he : elK E e = true) {fuel : Int} {x y y' : Value} (hx : Has K.kinds Cd e x)
    (h : O.value_eq Ps fuel x y = .Ok true ∨ O.value_eq Ps fuel y x = .Ok true)
    (hy : VH K.kinds Cd K C e y y' CT) : VH K.kinds Cd K C e x y' CT := by
  have hc := eqC2_has (O := O) hO hE hs he hy.1 hx
  refine ⟨hx, vk_leftD e _ _ _ hy.2 ?_⟩
  rcases h with h | h
  · rw [hc.2] at h; exact (by simpa using h : canonD x = canonD y).symm
  · rw [hc.1] at h; simpa using h

end Own

theorem has_set_inv {A : Option Ty} {e : LK} {A' : Ty} {xs : List Value}
    (h : Has T Cd (.mset A e) (.SetV A' xs)) :
    (∀ x ∈ xs, Has T Cd e x) ∧ StoredAt A A' ∧ prims_distinct xs = true ∧ Cd.coll xs := by
  cases h with | mset h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩

namespace Own

/-- The elements of a set of the kind `.mset A e` that is lowered. -/
theorem set_vh {A : Option Ty} {e : LK} {A' : Ty} {xs xs' : List Value}
    (h : Has T Cd (.mset A e) (.SetV A' xs)) (r : Pm (fun x x' => VK K C e x x' CT) xs xs') :
    Pm (fun a b => VH T Cd K C e a b CT) xs xs' :=
  ⟨fun x hx => let ⟨x', hx', r⟩ := r.1 x hx; ⟨x', hx', (has_set_inv h).1 x hx, r⟩,
    fun x' hx' => let ⟨x, hx, r⟩ := r.2 x' hx'; ⟨x, hx, (has_set_inv h).1 x hx, r⟩⟩

theorem pm_has {e : LK} {xs xs' : List Value} (h : Pm (fun a b => VH T Cd K C e a b CT) xs xs') :
    ∀ x ∈ xs, Has T Cd e x := fun x hx => let ⟨_, _, r⟩ := h.1 x hx; r.1

theorem pm_vk {e : LK} {xs xs' : List Value} (h : Pm (fun a b => VH T Cd K C e a b CT) xs xs') :
    Pm (fun a b => VK K C e a b CT) xs xs' := pm_mono (fun _ _ h => h.2) h

end Own

/-- The components of a tuple of values of one kind are of that kind. -/
theorem has_tuple_all {e : LK} : ∀ {es : List Expr} {vs : List Value},
      Has T Cd (.tuple (es.map fun _ => e)) (.TupleV vs) → ∀ v ∈ vs, Has T Cd e v
  | [], [], _, _, hv => by cases hv
  | _ :: es, _ :: _, .tupleCons h hr, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h
    · exact has_tuple_all (es := es) hr v hv

namespace Own

/-- Values of the kinds of elements that are lowered, as arguments are, are lowered as the
elements of a set are. -/
theorem pw_of_vks {e : LK} : ∀ {es : List Expr} {vs vs' : List Value},
      Has T Cd (.tuple (es.map fun _ => e)) (.TupleV vs) →
      VKs K C (es.map fun _ => e) vs vs' CT → Pw (fun a b => VH T Cd K C e a b CT) vs vs'
  | [], [], [], _, _ => trivial
  | _ :: es, v :: vs, v' :: vs', .tupleCons h hr, h' => by
    simp only [List.map_cons, VKs] at h'
    exact ⟨⟨h, h'.1⟩, pw_of_vks (es := es) hr h'.2⟩
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | [], [], _ :: _, _, h => by simp [VKs] at h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

end Own

/-! ### Maps of the kinds that the semantics compares -/

section AtKinds
open Classical
variable (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  (hE : ElCtors E K.kinds) (hs : NoOwnEq E K.kinds Ps) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P)
  {A B : Option Ty} {kk w : LK} {A1 B1 A2 B2 : Ty} {xs xs' : List MapEntry} {d d' : Value}
  {fuel : Int}

theorem elK_of_key {k : LK} (h : k.key = true) : elK E k = true := by
  cases k <;> first | rfl | simp [LK.key] at h

theorem has_map_keys (h : Has T Cd (.mmap A B kk w) (.MapV A1 B1 xs d)) :
    ∀ a ∈ entryKeys xs, Has T Cd kk a := by
  cases h with
  | mmap hk _ _ _ _ _ => intro a ha; obtain ⟨b, hb⟩ := entryKeys_mem ha; exact hk a b hb

theorem has_mget (h : Has T Cd (.mmap A B kk w) (.MapV A1 B1 xs d)) (a : Value) :
    Has T Cd w (mget xs d a) := by
  cases h with
  | mmap _ hw hd _ _ _ =>
    rcases mget_mem xs d a with e | ⟨b, hb, _⟩
    · rw [e]; exact hd
    · exact hw _ _ hb

namespace Own

include hO hK hE hs hne hP in
/-- Related maps find related values at related keys. -/
theorem map_get_vk (hk : elK E kk = true)
    (hm : Has K.kinds Cd (.mmap A B kk w) (.MapV A1 B1 xs d))
    (rm : VK K C (.mmap A B kk w) (.MapV A1 B1 xs d) (.MapV A2 B2 xs' d') CT) {a a' : Value}
    (ha : VH K.kinds Cd K C kk a a' CT) :
    O.map_get Ps fuel xs a d = .Ok (mget xs d a) ∧
      O.map_get P fuel xs' a' d' = .Ok (mget xs' d' a') ∧
      VH K.kinds Cd K C w (mget xs d a) (mget xs' d' a') CT := by
  simp only [VK] at rm
  obtain ⟨-, rm⟩ := rm
  have hx := has_map_keys hm
  have fo := elK_foK hk
  have rg : VK K C w (mget xs d a) (mget xs' d' a') CT := by
    cases hL : tabAt A kk
    · exact lookRel_get (A := A1) (B := B1) (vk_keepsD hK hE.fo fo) (vk_leftD w)
        (.inr fun k h => has_foV hE.fo (hx k h) fo) ((mapLooks_none hL).mp rm)
        (has_foV hE.fo ha.1 fo) ha.2
    · exact tabRel_get (vk_keepsD hK hE.fo fo) (fun _ => tabAt_prim hL) ((mapLooks_some hL).mp rm)
        (has_foV hE.fo ha.1 fo) ha.2 (vk_tab_mem hL ha.2)
  refine ⟨map_get_m hO fun k hm => (eqC2_has hO hE hs hk (hx k hm) ha.1).1 fuel,
    map_get_m hO fun k hm => ?_, has_mget hm a, rg⟩
  obtain ⟨b, hb⟩ := mapLooks_keys rm k hm
  exact (eqC2_low hO hK hE hne hP hk hb ha.2).1 fuel

include hO hK hE hs hne hP in
/-- Related maps stay related where related keys are updated with related values. -/
theorem map_put_vk (hc : Cd.CollOk O Ps) (hk : elK E kk = true)
    (hm : Has K.kinds Cd (.mmap A B kk w) (.MapV A1 B1 xs d))
    (rm : VK K C (.mmap A B kk w) (.MapV A1 B1 xs d) (.MapV A2 B2 xs' d') CT) {a a' v v' : Value}
    (ha : VH K.kinds Cd K C kk a a' CT) (hv : VH K.kinds Cd K C w v v' CT) {ys : List MapEntry}
    (h : map_put O Ps fuel xs a v = .Ok ys) :
    Has K.kinds Cd (.mmap A B kk w) (.MapV A1 B1 ys d) ∧
      ∃ ys', map_put O P fuel xs' a' v' = .Ok ys' ∧
        VK K C (.mmap A B kk w) (.MapV A1 B1 ys d) (.MapV A2 B2 ys' d') CT := by
  simp only [VK] at rm ⊢
  obtain ⟨tm, rm⟩ := rm
  have hx := has_map_keys hm
  have fo := elK_foK hk
  have e := map_put_eraseP (O := O) (Ps := Ps) (fuel := fuel) (v := v)
    fun k hm => (eqC2_has hO hE hs hk (hx k hm) ha.1).1 fuel
  have hpd := h
  rw [e] at h
  cases h
  have rp : MapLooks (fun x x' => VK K C kk x x' CT) (fun x x' => VK K C w x x' CT) A kk
      (.MapEntry a v :: xs.filter (keyOut a)) d (.MapEntry a' v' :: xs'.filter (keyOut a')) d' := by
    cases hL : tabAt A kk
    · exact (mapLooks_none hL).mpr (lookRel_put (vk_keepsD hK hE.fo fo) (vk_leftD kk)
        (fun k h => has_foV hE.fo (hx k h) fo) ((mapLooks_none hL).mp rm) (has_foV hE.fo ha.1 fo)
        ha.2 hv.2)
    · exact (mapLooks_some hL).mpr (tabRel_put (vk_keepsD hK hE.fo fo) (vk_leftD kk)
        (fun _ => tabAt_prim hL) (fun k h => has_foV hE.fo (hx k h) fo) ((mapLooks_some hL).mp rm)
        (has_foV hE.fo ha.1 fo) ha.2
        (vk_tab_mem hL ha.2) hv.2)
  refine ⟨?_, _, map_put_eraseP fun k hm => ?_, ⟨tm, rp⟩⟩
  · cases hm with
    | mmap h1 h2 h3 hA hB hn hc0 =>
      refine .mmap (fun k b h => ?_) (fun k b h => ?_) h3 hA hB (map_put_pd hO.toSoundRest hn hpd)
        (hc.map_put hO hpd hc0) <;>
        rcases List.mem_cons.mp h with h | h
      · cases h; exact ha.1
      · exact h1 k b (List.mem_of_mem_filter h)
      · cases h; exact hv.1
      · exact h2 k b (List.mem_of_mem_filter h)
  · obtain ⟨b, hb⟩ := mapLooks_keys rm k hm
    exact (eqC2_low hO hK hE hne hP hk hb ha.2).1 fuel

include hO hK hE hs hne hP in
/-- The merges of related maps at related sets of keys are related. -/
theorem map_merge_vk (hc : Cd.CollOk O Ps) (hk : elK E kk = true) {A3 B3 : Option Ty} {A4 B4 A5 B5 : Ty}
    (hA3 : tabAt A3 kk = none)
    {ks ks' : List Value} {ys ys' : List MapEntry} {d2 d2' : Value}
    (hks : Pm (fun a b => VH K.kinds Cd K C kk a b CT) ks ks')
    (hx : Has K.kinds Cd (.mmap A3 B3 kk w) (.MapV A4 B4 xs d))
    (rx : VK K C (.mmap A3 B3 kk w) (.MapV A4 B4 xs d) (.MapV A5 B5 xs' d') CT)
    (hy : Has K.kinds Cd (.mmap A B kk w) (.MapV A1 B1 ys d2))
    (ry : VK K C (.mmap A B kk w) (.MapV A1 B1 ys d2) (.MapV A2 B2 ys' d2') CT)
    {rest zs : List MapEntry} (h1 : map_without O Ps fuel ys ks = .Ok rest)
    (h2 : map_take O Ps fuel rest ks xs d = .Ok zs) :
    Has K.kinds Cd (.mmap A B kk w) (.MapV A1 B1 zs d2) ∧
      ∃ rest' zs', map_without O P fuel ys' ks' = .Ok rest' ∧
        map_take O P fuel rest' ks' xs' d' = .Ok zs' ∧
        VK K C (.mmap A B kk w) (.MapV A1 B1 zs d2) (.MapV A2 B2 zs' d2') CT := by
  simp only [VK] at rx ry ⊢
  obtain ⟨-, rx⟩ := rx
  obtain ⟨ty, ry⟩ := ry
  have fo := elK_foK hk
  have ff : ∀ {k}, Has K.kinds Cd kk k → FoV k := fun h => has_foV hE.fo h fo
  have kx := has_map_keys hx
  have ky := has_map_keys hy
  obtain ⟨rest0, zs0, e1, e2, hz⟩ := map_merge_m hO (Q := Has K.kinds Cd kk) (Ps := Ps)
    (fuel := fuel) (fun a b ha hb => (eqC2_has hO hE hs hk ha hb).1 fuel) (pm_has hks) kx
    (d1 := d) ky d2
  rw [h1] at e1
  cases e1
  rw [h2] at e2
  cases e2
  obtain ⟨rest', zs', e1', e2', hz'⟩ := map_merge_m hO
    (Q := fun a' => ∃ a, VK K C kk a a' CT) (Ps := P) (fuel := fuel)
    (fun a b ⟨_, ha⟩ ⟨_, hb⟩ => (eqC2_low hO hK hE hne hP hk ha hb).1 fuel)
    (fun x h => let ⟨a, _, r⟩ := hks.2 x h; ⟨a, r.2⟩)
    (mapLooks_keys rx) (d1 := d') (mapLooks_keys ry) d2'
  have rx := (mapLooks_none hA3).mp rx
  have rz : MapLooks (fun x x' => VK K C kk x x' CT) (fun x x' => VK K C w x x' CT) A kk zs d2 zs'
      d2' := by
    cases hL : tabAt A kk
    · exact (mapLooks_none hL).mpr (lookRel_merge (vk_keepsD hK hE.fo fo) (vk_leftD kk)
        (vk_leftD w) (pm_vk hks) rx ((mapLooks_none hL).mp ry) (fun a h => ff (pm_has hks a h))
        (fun a h => ff (kx a h)) (fun a h => ff (ky a h)) hz hz')
    · exact (mapLooks_some hL).mpr (tabRel_merge (vk_keepsD hK hE.fo fo) (vk_leftD kk)
        (fun _ => tabAt_prim hL) (pm_vk hks) (fun a' h => let ⟨_, _, r⟩ := hks.2 a' h;
          vk_tab_mem hL r.2)
        (fun a a' fa r _ => lookRel_get (A := .IntegerType) (B := .IntegerType)
          (vk_keepsD hK hE.fo fo) (vk_leftD w) (.inr fun a h => ff (kx a h)) rx fa r)
        ⟨⟨_, rx.1⟩, rx.2.2.2⟩ ((mapLooks_some hL).mp ry) (fun a h => ff (pm_has hks a h))
        (fun a h => ff (ky a h)) hz hz')
  refine ⟨?_, rest', zs', e1', e2', ty, rz⟩
  cases hx with
  | mmap a1 a2 a3 _ _ _ =>
  cases hy with
  | mmap b1 b2 b3 hA hB hn hc0 =>
  refine .mmap (fun a b h => ?_) (fun a b h => ?_) b3 hA hB
    (map_take_pd hO.toSoundRest (map_without_pd hn h1) h2)
    (hc.map_take hO h2 (hc.map_without hO h1 hc0))
  · exact (hz.key a (mem_entryKeys h)).elim (pm_has hks a) (ky a)
  · rcases hz.val a b h with h | rfl | ⟨k, h⟩
    · exact b2 a b h
    · exact a3
    · exact a2 k b h

end Own

end AtKinds

end Elements

end Inox.Lowered
