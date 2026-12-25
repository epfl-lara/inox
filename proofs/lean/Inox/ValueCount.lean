/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ValueEq
public import Inox.Quotient.MapCount
public import Inox.CountBridge
public import Inox.KeyCountDepth
import all Inox.Semantics

@[expose] public section


/-!
# The values of a type are no more than its count

`count_upto ss cs k c t` counts the values of `t`, capped at `c`. Where it gives a count, the values
of `t` (`Typed`: in the range of their primitive type, and built of such values) that are pairwise
not equal (`veq`) are no more than the count, whatever the cap (`typed_count`):

* the count is the number `n` of values of the type, capped at the bound it is asked for
  (`CountAt`), and
* the equality of the program is an equivalence on these values (`KeyEq`), and no list of pairwise
  distinct ones is longer than `n` (`Coded`, through `Coded.length_le`).

This holds of the Booleans, the unit, the characters, the rounding modes, the bit vectors, the
floating-point numbers of every format (with their canonical NaN), and of the tuples, sets and maps
of such types and of the datatypes whose sorts have no equality. `count_upto` counts no other type,
and no datatype whose sort has an equality, nor a type that holds one. It holds in programs whose
sorts have constructors (`SortsInhabited`, checked by `sortsInhabitedB`), for the types of a depth
(`keyDepth`) at every depth from that on, where `keys_cover` counts the keys of maps alike
(`boundedCount_eq`). `keyBound_typed` and `keysInf_or_keyBound` give it as `Encoded.KeyBound`.

The bound is proved by numbering the classes of values (`Coded`): a code for each value, equal
exactly where the values are, among a list of codes no longer than the count.
-/

namespace Inox.ValueCount
open Inox.Semantics Inox.Bags

/-! ## The values of a type -/

/-- The primitive types whose values `prim_has_type` describes and `count_upto` counts. -/
def primTy : Ty → Bool
  | .BooleanType | .UnitType | .CharType | .RoundingModeType | .BVType _ _ | .FPType _ _ => true
  | _ => false

mutual
/-- `v` is a value of the type `t` of the program of sorts `ss` and constructors `cs`: in the
range of its primitive type, a tuple, set or map of such values, or a value of a constructor of
a sort without equality, with fields of the types of the fields of the constructor. The stored
types of sets and the type arguments of datatype values are free; the stored key type of a map is
counted as the key type by `keys_cover`. -/
inductive Typed (ss : List ADTSort) (cs : List Constructor) : Ty → Value → Prop
  | prim {t : Ty} {v : Value} : primTy t = true → prim_has_type v t = true → Typed ss cs t v
  | tuple {ts : List Ty} {vs : List Value} : TypedL ss cs ts vs →
      Typed ss cs (.TupleType ts) (.TupleV vs)
  | set {u st : Ty} {xs : List Value} : (∀ x ∈ xs, Typed ss cs u x) →
      Typed ss cs (.SetType u) (.SetV st xs)
  | map {u w kt wt : Ty} {xs : List MapEntry} {d : Value} :
      (∀ c, bounded_count ss cs c (erase kt) =
        bounded_count ss cs c u) →
      (∀ x y, MapEntry.MapEntry x y ∈ xs → Typed ss cs u x) →
      (∀ x y, MapEntry.MapEntry x y ∈ xs → Typed ss cs w y) → Typed ss cs w d →
      Typed ss cs (.MapType u w) (.MapV kt wt xs d)
  | adt {s : Id} {tps : List Ty} {c c' : Id} {vtps : List Ty} {vs : List Value} {fs : List Param}
      {n : Id} {tparams : List Id} {inv : Option Id} :
      lookup_ctor cs c = .Ok (.Constructor c' s fs) →
      lookup_sort ss s = .Ok (.Sort n tparams inv none) →
      TypedL ss cs (erase_all (subst_types (zip_params tparams tps) (param_types fs))) vs →
      Typed ss cs (.ADTType s tps) (.ADTV c vtps vs)

/-- The values of the list are of the types of the list. -/
inductive TypedL (ss : List ADTSort) (cs : List Constructor) : List Ty → List Value → Prop
  | nil : TypedL ss cs [] []
  | cons {t : Ty} {ts : List Ty} {v : Value} {vs : List Value} : Typed ss cs t v →
      TypedL ss cs ts vs → TypedL ss cs (t :: ts) (v :: vs)
end

/-! ## Codes of the classes of values -/

/-- A code of a class of values. -/
inductive Code : Type where
  | leaf (n : Nat) : Code
  | node (cs : List Code) : Code

/-- The values of `K` are numbered by codes, among `n` of them at most, that are the same exactly
where the values are equal by `E`. -/
def Coded (K : Value → Prop) (E : Value → Value → Bool) (n : Int) : Prop :=
  ∃ (R : List Code) (g : Value → Code), (R.length : Int) ≤ n ∧ (∀ x, K x → g x ∈ R) ∧
    ∀ x y, K x → K y → (g x = g y ↔ E x y = true)

open Classical in
/-- No list of pairwise distinct values of `K` is longer than the number of codes. -/
theorem Coded.length_le {K : Value → Prop} {E : Value → Value → Bool} {n : Int} (h : Coded K E n)
    {L : List Value} (hL : ∀ x ∈ L, K x) (hp : L.Pairwise (fun a b => E a b = false)) :
    (L.length : Int) ≤ n := by
  obtain ⟨R, g, hR, hg, he⟩ := h
  have hn : (L.map g).Nodup := by
    refine List.Pairwise.map _ (R := fun a b => a ∈ L ∧ b ∈ L ∧ E a b = false) (fun a b hab => ?_)
      (hp.imp_of_mem fun ha hb h => ⟨ha, hb, h⟩)
    obtain ⟨ha, hb, hne⟩ := hab
    intro e
    rw [(he a b (hL a ha) (hL b hb)).1 e] at hne
    cases hne
  have hs : L.map g ⊆ R := fun c hc => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
    exact hg v (hL v hv)
  have := List.Nodup.length_le_of_subset hn hs
  simp only [List.length_map] at this
  omega

theorem Coded.mono {K : Value → Prop} {E : Value → Value → Bool} {n n' : Int} (h : Coded K E n)
    (hn : n ≤ n') : Coded K E n' :=
  let ⟨R, g, hR, hg, he⟩ := h
  ⟨R, g, Int.le_trans hR hn, hg, he⟩

/-- The lists of `k` codes of `R`. -/
def vecs (R : List Code) : Nat → List (List Code)
  | 0 => [[]]
  | k + 1 => R.flatMap fun a => (vecs R k).map (a :: ·)

theorem sum_const {α : Type} (m : Nat) : ∀ (l : List α), (l.map fun _ => m).sum = l.length * m
  | [] => by simp
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_const m l, List.length_cons, Nat.succ_mul]; omega

theorem length_vecs (R : List Code) : ∀ k, (vecs R k).length = R.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [vecs, List.length_flatMap, List.length_map, length_vecs R k, sum_const,
      Nat.pow_succ, Nat.mul_comm]

theorem mem_vecs {R : List Code} : ∀ {k : Nat} {l : List Code}, l.length = k → (∀ a ∈ l, a ∈ R) →
    l ∈ vecs R k
  | 0, [], _, _ => by simp [vecs]
  | k + 1, a :: l, hl, h => by
    simp only [vecs, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a List.mem_cons_self, l, mem_vecs (by simpa using hl)
      (fun b hb => h b (List.mem_cons_of_mem _ hb)), rfl⟩

/-! ## Arithmetic of the counts -/

theorem min_eq_left {a b : Int} (h : a ≤ b) : Semantics.min a b = a := by
  unfold Semantics.min; split <;> omega

theorem min_eq_right {a b : Int} (h : b ≤ a) : Semantics.min a b = b := by
  unfold Semantics.min; split <;> omega

theorem min_le_right (a b : Int) : Semantics.min a b ≤ b := by
  unfold Semantics.min; split <;> omega

theorem min_le_left (a b : Int) : Semantics.min a b ≤ a := by
  unfold Semantics.min; split <;> omega

theorem le_min {a b c : Int} (ha : c ≤ a) (hb : c ≤ b) : c ≤ Semantics.min a b := by
  unfold Semantics.min; split <;> omega

theorem le_mul_one {a b : Int} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b := by
  have := Int.mul_le_mul_of_nonneg_left hb ha; simpa using this

theorem pow2_nonpos {w : Int} (h : w ≤ 0) : pow2 w = 1 := by unfold pow2; simp [h]

theorem pow2_succ {w : Int} (h : 0 < w) : pow2 w = 2 * pow2 (w - 1) := by
  conv => lhs; unfold pow2
  simp [show ¬ w ≤ 0 by omega]

theorem pow2_toNat (w : Int) : pow2 w = 2 ^ w.toNat := by
  induction h : w.toNat generalizing w with
  | zero => rw [pow2_nonpos (by omega)]; rfl
  | succ n ih => rw [pow2_succ (by omega), ih (w - 1) (by omega), Int.pow_succ, Int.mul_comm]

theorem pow2_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : pow2 (a + b) = pow2 a * pow2 b := by
  induction h : b.toNat generalizing b with
  | zero => rw [show b = 0 by omega, pow2_nonpos (Int.le_refl 0), Int.add_zero, Int.mul_one]
  | succ n ih =>
    rw [pow2_succ (by omega), pow2_succ (show 0 < b by omega), show a + b - 1 = a + (b - 1) by omega,
      ih (b := b - 1) (by omega) (by omega), ← Int.mul_assoc, Int.mul_comm 2, Int.mul_assoc]

theorem pow2_mono {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  by_cases ha : a ≤ 0
  · rw [pow2_nonpos ha]; exact KeyCount.pow2_pos b
  · rw [show b = a + (b - a) by omega, pow2_add (by omega) (by omega)]
    have := KeyCount.pow2_pos a
    have : 1 ≤ pow2 (b - a) := KeyCount.pow2_pos (b - a)
    exact le_mul_one (by omega) this

theorem le_pow2 (w : Int) : w < pow2 w := by
  induction h : w.toNat generalizing w with
  | zero => rw [pow2_nonpos (by omega)]; omega
  | succ n ih =>
    have := ih (w - 1) (by omega)
    rw [pow2_succ (by omega)]; omega

theorem one_le_pow {b : Int} (hb : 1 ≤ b) : ∀ n : Nat, 1 ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    have := one_le_pow hb n
    have := Int.mul_le_mul this hb (by omega) (by omega)
    simpa using this

theorem pow_upto_eq : ∀ (e : Int) (acc b c : Int), 0 ≤ acc → 1 ≤ b →
    pow_upto acc b e c = Semantics.min (acc * b ^ e.toNat) c := by
  intro e
  induction h : e.toNat generalizing e with
  | zero =>
    intro acc b c ha hb
    have he : e ≤ 0 := by omega
    rw [pow_upto]
    simp only [he, dite_true, Int.pow_zero, Int.mul_one]
    unfold Semantics.min; split <;> split <;> omega
  | succ n ih =>
    intro acc b c ha hb
    have he : ¬ e ≤ 0 := by omega
    rw [pow_upto]
    simp only [he, dite_false]
    by_cases hc : c ≤ acc
    · simp only [hc, dite_true]
      have : 1 ≤ b ^ (n + 1) := one_le_pow hb _
      have : acc ≤ acc * b ^ (n + 1) := le_mul_one ha this
      exact (min_eq_right (by omega)).symm
    · simp only [hc, dite_false]
      by_cases hb1 : b ≤ 1
      · simp only [hb1, dite_true]
        have : b = 1 := by omega
        subst this
        simp only [Int.one_pow, Int.mul_one]; exact (min_eq_left (by omega)).symm
      · simp only [hb1, dite_false]
        rw [ih (e - 1) (by omega) (acc * b) b c (Int.mul_nonneg ha (by omega)) hb, Int.pow_succ,
          Int.mul_assoc, Int.mul_comm b]

theorem min_mul_min {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    Semantics.min (Semantics.min a c * Semantics.min b c) c = Semantics.min (a * b) c := by
  by_cases hac : a ≤ c <;> by_cases hbc : b ≤ c
  · rw [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right (by omega : c ≤ b)]
    by_cases a0 : a = 0
    · subst a0; simp
    · have h1 : c ≤ a * c := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (by omega : 0 ≤ c); simpa using this
      have h2 : a * c ≤ a * b := Int.mul_le_mul_of_nonneg_left (by omega) ha
      rw [min_eq_right h1, min_eq_right (by omega)]
  · rw [min_eq_right (by omega : c ≤ a), min_eq_left hbc]
    by_cases b0 : b = 0
    · subst b0; simp
    · have h1 : c ≤ c * b := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (by omega : 0 ≤ c); simpa using this
      have h2 : c * b ≤ a * b := Int.mul_le_mul_of_nonneg_right (by omega) hb
      rw [min_eq_right h1, min_eq_right (by omega)]
  · rw [min_eq_right (by omega : c ≤ a), min_eq_right (by omega : c ≤ b)]
    have h1 : c ≤ c * c := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (by omega : 0 ≤ c); simpa using this
    have h2 : c * c ≤ a * b := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    rw [min_eq_right h1, min_eq_right (by omega)]

theorem min_add_min {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    Semantics.min (Semantics.min a c + Semantics.min b c) c = Semantics.min (a + b) c := by
  unfold Semantics.min; (repeat' split) <;> omega

/-! ## Programs whose sorts have constructors -/

/-- Each sort of the program has a constructor. Without it the bound fails: where `Empty` has no
constructor, `count_upto` counts `Map[Bool, Empty]` as 1 value at the cap 1 (`pow_upto` caps before
it multiplies by 0) and none above, so `keys_cover` never finds that the keys of two maps of type
`Map[Map[Bool, Empty], Bool]` cover their type, and the two maps without entries are not equal,
while `count_upto` counts one value. -/
def SortsInhabited (ss : List ADTSort) (cs : List Constructor) : Prop :=
  ∀ s n tps inv eq, lookup_sort ss s = .Ok (.Sort n tps inv eq) → ∃ c fs, Constructor.Constructor c s fs ∈ cs

/-- Whether each sort of the program has a constructor. -/
def sortsInhabitedB (ss : List ADTSort) (cs : List Constructor) : Bool :=
  ss.all fun
    | .Sort t _ _ _ => cs.any fun
      | .Constructor _ s _ => decide (s = t)

theorem lookup_sort_mem {s : Id} {x : ADTSort} : ∀ {ss : List ADTSort}, lookup_sort ss s = .Ok x →
    x ∈ ss ∧ ∃ n tps inv eq, x = .Sort n tps inv eq ∧ s = n
  | [], h => by simp [lookup_sort] at h
  | .Sort t tps inv eq :: rest, h => by
    by_cases e : s = t
    · simp only [lookup_sort, e, dite_true, Result.Ok.injEq] at h
      subst h; exact ⟨List.mem_cons_self, _, _, _, _, rfl, e⟩
    · simp only [lookup_sort, e, dite_false] at h
      obtain ⟨hm, hx⟩ := lookup_sort_mem h
      exact ⟨List.mem_cons_of_mem _ hm, hx⟩

theorem sortsInhabitedB_sound {ss : List ADTSort} {cs : List Constructor}
    (h : sortsInhabitedB ss cs = true) : SortsInhabited ss cs := by
  intro s n tps inv eq hl
  obtain ⟨hm, n', tps', inv', eq', e, rfl⟩ := lookup_sort_mem hl
  cases e
  have := List.all_eq_true.1 h _ hm
  simp only [List.any_eq_true, decide_eq_true_eq] at this
  obtain ⟨c, hc, hs⟩ := this
  cases c with
  | Constructor c s' fs =>
    simp only [] at hs
    subst hs
    exact ⟨c, fs, hc⟩

/-! ## Counts that only depend on their cap through it -/

/-- The count of `t` at the depth `k` is `n`, capped at the bound it is asked for. -/
def CountAt (ss : List ADTSort) (cs : List Constructor) (k : Int) (t : Ty) (n : Int) : Prop :=
  ∀ c, 0 < c → count_upto ss cs k c t = some (Semantics.min n c)

/-- What the count of a type gives: its number of values, capped at any bound, an equivalence of
its values, and the codes of its classes. -/
def Good (O : Oracle) (P : Program) (ss : List ADTSort) (cs : List Constructor) (k : Int) (t : Ty) :
    Prop :=
  ∃ n, 1 ≤ n ∧ CountAt ss cs k t n ∧ KeyEq O P (Typed ss cs t) (veq O P) ∧
    Coded (Typed ss cs t) (veq O P) n

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}

local notation "PP" => Program.Program fs cs ss is fe ft

/-! ## Primitive types -/

open Classical in
theorem prim_eq (hO : O.Sound) {t : Ty} (ht : primTy t = true) {a b : Value}
    (ha : prim_has_type a t = true) (hb : prim_has_type b t = true) (P : Program) (fuel : Int) :
    O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases t <;> simp only [primTy, Bool.false_eq_true] at ht <;> cases a <;>
    simp [prim_has_type] at ha <;> cases b <;> simp [prim_has_type] at hb <;> simp

theorem typed_prim {t : Ty} (ht : primTy t = true) {v : Value} (h : Typed ss cs t v) :
    prim_has_type v t = true := by
  cases h with
  | prim _ h => exact h
  | _ => simp [primTy] at ht

open Classical in
/-- The values of a primitive type are equal only to themselves. -/
theorem prim_keyEq (hO : O.Sound) {t : Ty} (ht : primTy t = true) :
    KeyEq O PP (Typed ss cs t) (veq O PP) ∧
      ∀ a b, Typed ss cs t a → Typed ss cs t b → veq O PP a b = decide (a = b) := by
  have h := fun fuel a b (ha : Typed ss cs t a) (hb : Typed ss cs t b) =>
    prim_eq hO ht (typed_prim ht ha) (typed_prim ht hb) PP fuel
  exact ⟨.ofFuel (· = ·) h (fun _ _ => rfl) (fun _ _ _ _ h => h.symm) fun _ _ _ _ _ _ h h' => h.trans h',
    fun a b ha hb => veq_of_ends (.const fun fuel => h fuel a b ha hb)⟩

open Classical in
theorem good_fin (hO : O.Sound) (k : Int) {t : Ty} (hf : KeyCount.finKey t = true)
    (hp : primTy t = true) : Good O PP ss cs k t := by
  obtain ⟨hE, hveq⟩ := prim_keyEq (ss := ss) (cs := cs) (fs := fs) (is := is) (fe := fe) (ft := ft) hO hp
  have hpos := KeyCount.keyCard_pos hf
  refine ⟨KeyCount.keyCard t, hpos, fun c hc => KeyCount.count_upto_finKey hf hc, hE,
    (List.range (KeyCount.keyCard t).toNat).map Code.leaf, fun v => .leaf (KeyCount.keyCode t v).toNat,
    by simp; omega, fun x hx => ?_, fun x y hx hy => ?_⟩
  · have := KeyCount.keyCode_lt (KeyCount.keyHas_of_prim (typed_prim hp hx)) hf
    simp only [List.mem_map, List.mem_range, Code.leaf.injEq]
    exact ⟨_, by omega, rfl⟩
  · have c1 := KeyCount.keyCode_lt (KeyCount.keyHas_of_prim (typed_prim hp hx)) hf
    have c2 := KeyCount.keyCode_lt (KeyCount.keyHas_of_prim (typed_prim hp hy)) hf
    rw [hveq x y hx hy, decide_eq_true_iff, Code.leaf.injEq]
    constructor
    · intro e
      exact KeyCount.keyCode_inj (KeyCount.keyHas_of_prim (typed_prim hp hx))
        (KeyCount.keyHas_of_prim (typed_prim hp hy)) hf (by omega)
    · rintro rfl; rfl

/-! ## Floating-point numbers -/


/-- The code of a floating-point number of the format `e`, `s`: below `2 ^ e - 1` times `2 ^ s`,
the numbers that are not infinite nor NaN, then the two infinities and the NaN. -/
def fpCode (e s x : Int) : Int :=
  if s ≤ 0 then x else
  if x / pow2 (s - 1) % pow2 e ≠ pow2 e - 1 then
    (if x / pow2 (s - 1) < pow2 e then x / pow2 (s - 1) else x / pow2 (s - 1) - 1) * pow2 (s - 1) +
      x % pow2 (s - 1)
  else if x % pow2 (s - 1) = 0 then
    (2 * pow2 e - 2) * pow2 (s - 1) + (if x / pow2 (s - 1) < pow2 e then 0 else 1)
  else (2 * pow2 e - 2) * pow2 (s - 1) + 2

/-- The number of floating-point numbers of a format, bounded by its count. -/
def fpCard (e s : Int) : Int := (pow2 e - 1) * pow2 s + 3

theorem div_mod_unique {B q q' f f' : Int} (hB : 0 < B) (hf : 0 ≤ f) (hf' : f < B) (hg : 0 ≤ f')
    (hg' : f' < B) (h : q * B + f = q' * B + f') : q = q' ∧ f = f' := by
  have e1 : (f + q * B) / B = q := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hf hf', Int.zero_add]
  have e2 : (f' + q' * B) / B = q' := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hg hg', Int.zero_add]
  have : q = q' := by rw [← e1, ← e2, Int.add_comm f, Int.add_comm f', h]
  subst this
  exact ⟨rfl, by omega⟩

/-- The facts on the digits of a floating-point number of a format with `s ≥ 1`. -/
theorem fp_digits {e s x : Int} (hs : 0 < s) (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) :
    0 < pow2 e ∧ 0 < pow2 (s - 1) ∧ 0 ≤ x / pow2 (s - 1) ∧ x / pow2 (s - 1) < 2 * pow2 e ∧
      0 ≤ x % pow2 (s - 1) ∧ x % pow2 (s - 1) < pow2 (s - 1) ∧
      x / pow2 (s - 1) * pow2 (s - 1) + x % pow2 (s - 1) = x ∧ pow2 s = 2 * pow2 (s - 1) := by
  have hA : 0 < pow2 e := KeyCount.pow2_pos e
  have hB : 0 < pow2 (s - 1) := KeyCount.pow2_pos (s - 1)
  have h2 : pow2 s = 2 * pow2 (s - 1) := pow2_succ hs
  have hlt : x < 2 * pow2 e * pow2 (s - 1) := by
    by_cases he : 0 ≤ e
    · rw [pow2_add he (by omega), h2] at hx'
      rw [Int.mul_comm 2 (pow2 e), Int.mul_assoc]; exact hx'
    · have : pow2 (e + s) ≤ pow2 s := pow2_mono (by omega)
      rw [pow2_nonpos (show e ≤ 0 by omega)]; omega
  refine ⟨hA, hB, Int.ediv_nonneg hx (by omega), Int.ediv_lt_of_lt_mul hB hlt,
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hB, Int.ediv_mul_add_emod x _, h2⟩

/-- The quotient by `A` of a number below `2 * A` that is `A - 1` modulo `A`. -/
theorem mod_top {A q : Int} (hA : 0 < A) (hq : 0 ≤ q) (hq' : q < 2 * A) :
    q % A = A - 1 ↔ q = A - 1 ∨ q = 2 * A - 1 := by
  have e := Int.mul_ediv_add_emod q A
  have h0 : 0 ≤ q / A := Int.ediv_nonneg hq (by omega)
  have h1 : q / A < 2 := Int.ediv_lt_of_lt_mul hA (by omega)
  have hr := Int.emod_nonneg q (by omega : A ≠ 0)
  have hr' := Int.emod_lt_of_pos q hA
  have : q / A = 0 ∨ q / A = 1 := by omega
  rcases this with h | h <;> rw [h] at e <;> simp at e <;> omega

theorem fpCode_lt {e s x : Int} (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) :
    0 ≤ fpCode e s x ∧ fpCode e s x < fpCard e s := by
  unfold fpCode fpCard
  by_cases hs : s ≤ 0
  · simp only [hs, ite_true]
    have := pow2_mono (show e + s ≤ e by omega)
    rw [pow2_nonpos hs]; omega
  simp only [hs, ite_false]
  obtain ⟨hA, hB, hq, hq', hf, hf', _, h2⟩ := fp_digits (by omega : 0 < s) hx hx'
  generalize pow2 e = A at *
  generalize pow2 (s - 1) = B at *
  generalize x / B = q at *
  generalize x % B = f at *
  rw [h2]
  have top : (2 * A - 2) * B = (A - 1) * (2 * B) := by
    rw [show 2 * A - 2 = (A - 1) * 2 by omega, Int.mul_assoc]
  have hX : 0 ≤ (2 * A - 2) * B := by rw [top]; exact Int.mul_nonneg (by omega) (by omega)
  split
  · next hm =>
    have : q ≠ A - 1 ∧ q ≠ 2 * A - 1 := by
      constructor <;> intro h <;> exact hm ((mod_top hA hq hq').2 (by omega))
    generalize hq'' : (if q < A then q else q - 1) = r
    have hr : 0 ≤ r ∧ r ≤ 2 * A - 3 := by
      rw [← hq'']; split <;> omega
    have l1 : r * B + B ≤ (2 * A - 2) * B := by
      have := Int.mul_le_mul_of_nonneg_right (show r + 1 ≤ 2 * A - 2 by omega) (by omega : 0 ≤ B)
      rw [Int.add_mul, Int.one_mul] at this; exact this
    have l0 : 0 ≤ r * B := Int.mul_nonneg hr.1 (by omega)
    rw [← top]; omega
  · split
    · split <;> rw [← top] <;> omega
    · rw [← top]; omega

theorem fpCode_inj {e s x y : Int} (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) (cx : x = fp_canonical e s x)
    (hy : 0 ≤ y) (hy' : y < pow2 (e + s)) (cy : y = fp_canonical e s y)
    (h : fpCode e s x = fpCode e s y) : x = y := by
  unfold fpCode at h
  by_cases hs : s ≤ 0
  · simpa [hs] using h
  simp only [hs, ite_false] at h
  have nanx : x / pow2 (s - 1) % pow2 e = pow2 e - 1 → x % pow2 (s - 1) ≠ 0 →
      x = fp_nan_bits e s := fun h1 h2 => by
    rw [cx]; unfold fp_canonical; simp [fp_nan, fp_exp, fp_max_exp, fp_frac, h1, h2]
  have nany : y / pow2 (s - 1) % pow2 e = pow2 e - 1 → y % pow2 (s - 1) ≠ 0 →
      y = fp_nan_bits e s := fun h1 h2 => by
    rw [cy]; unfold fp_canonical; simp [fp_nan, fp_exp, fp_max_exp, fp_frac, h1, h2]
  obtain ⟨hA, hB, hq, hq', hf, hf', ex, _⟩ := fp_digits (by omega : 0 < s) hx hx'
  obtain ⟨_, _, hr, hr', hg, hg', ey, _⟩ := fp_digits (by omega : 0 < s) hy hy'
  generalize fp_nan_bits e s = N at *
  generalize pow2 e = A at *
  generalize pow2 (s - 1) = B at *
  generalize x / B = q at *
  generalize x % B = f at *
  generalize y / B = q2 at *
  generalize y % B = f2 at *
  have hX : ∀ r, r ≤ 2 * A - 3 → r * B + B ≤ (2 * A - 2) * B := fun r hr => by
    have := Int.mul_le_mul_of_nonneg_right (show r + 1 ≤ 2 * A - 2 by omega) (by omega : 0 ≤ B)
    rw [Int.add_mul, Int.one_mul] at this; exact this
  have mt1 := mod_top hA hq hq'
  have mt2 := mod_top hA hr hr'
  -- the first category: neither infinite nor NaN
  have cat1 : ∀ {q f : Int}, 0 ≤ q → q < 2 * A → ¬ q % A = A - 1 →
      0 ≤ (if q < A then q else q - 1) ∧ (if q < A then q else q - 1) ≤ 2 * A - 3 := by
    intro q f h0 h1 hm
    have := mod_top (q := q) hA h0 h1
    split <;> refine ⟨by omega, Classical.byContradiction fun hc => hm (this.2 (by omega))⟩
  have l0 : ∀ r, 0 ≤ r → 0 ≤ r * B := fun r h => Int.mul_nonneg h (by omega)
  by_cases m1 : q % A = A - 1 <;> by_cases m2 : q2 % A = A - 1 <;>
    simp only [m1, m2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h
  · by_cases z1 : f = 0 <;> by_cases z2 : f2 = 0 <;> simp only [z1, z2, ite_true, ite_false] at h
    · subst z1; subst z2
      rcases mt1.1 m1 with e1 | e1 <;> rcases mt2.1 m2 with e2 | e2 <;> subst e1 <;> subst e2 <;>
        omega
    · split at h <;> omega
    · split at h <;> omega
    · rw [nanx m1 z1, nany m2 z2]
  · obtain ⟨c1, c2⟩ := cat1 (f := f2) hr hr' m2
    generalize (if q2 < A then q2 else q2 - 1) = r at h c1 c2
    have := hX _ c2; have := l0 _ c1
    split at h <;> (try split at h) <;> omega
  · obtain ⟨c1, c2⟩ := cat1 (f := f) hq hq' m1
    generalize (if q < A then q else q - 1) = r at h c1 c2
    have := hX _ c2; have := l0 _ c1
    split at h <;> (try split at h) <;> omega
  · obtain ⟨e1, e2⟩ := div_mod_unique hB hf hf' hg hg' h
    have hqq : q = q2 := by
      split at e1 <;> split at e1
      · exact e1
      · exact absurd (mt1.2 (by omega)) m1
      · exact absurd (mt2.2 (by omega)) m2
      · omega
    rw [← ex, ← ey, e2, hqq]

open Classical in
theorem good_fp (hO : O.Sound) (k e s : Int) : Good O PP ss cs k (.FPType e s) := by
  have hp : primTy (.FPType e s) = true := rfl
  obtain ⟨hE, hveq⟩ := prim_keyEq (ss := ss) (cs := cs) (fs := fs) (is := is) (fe := fe) (ft := ft) hO hp
  have hA := KeyCount.pow2_pos e
  have hS := KeyCount.pow2_pos s
  have hn : 1 ≤ fpCard e s := by unfold fpCard; have := Int.mul_nonneg (show 0 ≤ pow2 e - 1 by omega) (show 0 ≤ pow2 s by omega); omega
  have inv : ∀ v, Typed ss cs (.FPType e s) v → ∃ x, v = .FPV e s x ∧ 0 ≤ x ∧ x < pow2 (e + s) ∧
      x = fp_canonical e s x := fun v h => by
    have := typed_prim hp h
    cases v <;> simp only [prim_has_type, Bool.false_eq_true] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := this
    exact ⟨_, rfl, h1, h2, h3⟩
  refine ⟨fpCard e s, hn, fun c hc => ?_, hE, (List.range (fpCard e s).toNat).map Code.leaf,
    fun v => match v with | .FPV _ _ x => .leaf (fpCode e s x).toNat | _ => .leaf 0,
    by simp; omega, fun v hv => ?_, fun v w hv hw => ?_⟩
  · rw [count_upto, pow_upto_eq e 1 2 c (by omega) (by omega), ← pow2_toNat, Int.one_mul]
    unfold fpCard
    have pe : ∀ a, 0 ≤ a → pow_upto a 2 s c = Semantics.min (a * pow2 s) c := fun a ha => by
      rw [pow_upto_eq s a 2 c ha (by omega), ← pow2_toNat]
    by_cases hc' : pow2 e ≤ c
    · rw [min_eq_left hc', pe _ (by omega)]
      generalize (pow2 e - 1) * pow2 s = X
      congr 1; simp only [Semantics.min]; (repeat' split) <;> omega
    · rw [min_eq_right (by omega : c ≤ pow2 e), pe _ (by omega)]
      have l1 : c - 1 ≤ (c - 1) * pow2 s := le_mul_one (by omega) (by omega)
      have l2 : pow2 e - 1 ≤ (pow2 e - 1) * pow2 s := le_mul_one (by omega) (by omega)
      congr 1
      rw [min_eq_right (show c ≤ (pow2 e - 1) * pow2 s + 3 by omega)]
      simp only [Semantics.min]; (repeat' split) <;> omega
  · obtain ⟨x, rfl, h1, h2, _⟩ := inv v hv
    have := fpCode_lt h1 h2
    simp only [List.mem_map, List.mem_range, Code.leaf.injEq]
    exact ⟨_, by omega, rfl⟩
  · obtain ⟨x, rfl, h1, h2, h3⟩ := inv v hv
    obtain ⟨y, rfl, g1, g2, g3⟩ := inv w hw
    have c1 := fpCode_lt h1 h2
    have c2 := fpCode_lt g1 g2
    rw [hveq _ _ hv hw, decide_eq_true_iff, Code.leaf.injEq, Value.FPV.injEq]
    constructor
    · intro h
      exact ⟨rfl, rfl, fpCode_inj h1 h2 h3 g1 g2 g3 (by omega)⟩
    · rintro ⟨-, -, rfl⟩; rfl

/-! ## Tuples -/

theorem count_tuple {k c : Int} {ts : List Ty} :
    count_upto ss cs k c (.TupleType ts) = count_product ss cs k c ts := by
  rw [count_upto]

open Classical in
theorem good_tuple_nil (hO : O.Sound) (k : Int) : Good O PP ss cs k (.TupleType []) := by
  have inv : ∀ v, Typed ss cs (.TupleType []) v → v = .TupleV [] := fun v h => by
    cases h with
    | tuple h => cases h; rfl
    | prim hp _ => simp [primTy] at hp
  have h : ∀ fuel a b, Typed ss cs (.TupleType []) a → Typed ss cs (.TupleType []) b →
      O.value_eq PP fuel a b = .Ok true := fun fuel a b ha hb => by
    rw [inv a ha, inv b hb, hO.value_eq]; simp only []; rw [hO.values_eq]
  refine ⟨1, Int.le_refl 1, fun c hc => by rw [count_tuple, count_product], .ofFuel (fun _ _ => True)
    (fun fuel a b ha hb => (h fuel a b ha hb).trans (by simp)) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial),
    [.leaf 0], fun _ => .leaf 0, by simp, fun _ _ => by simp, fun x y hx hy => ?_⟩
  simp only [true_iff]
  exact veq_of_ends (.const fun fuel => h fuel x y hx hy)

theorem typed_tuple_cons {t : Ty} {ts : List Ty} {v : Value} (h : Typed ss cs (.TupleType (t :: ts)) v) :
    ∃ w ws, v = .TupleV (w :: ws) ∧ Typed ss cs t w ∧ Typed ss cs (.TupleType ts) (.TupleV ws) := by
  cases h with
  | tuple h =>
    cases h with
    | cons h hr => exact ⟨_, _, rfl, h, .tuple hr⟩
  | prim hp _ => simp [primTy] at hp

open Classical in
theorem good_tuple_cons (hO : O.Sound) {k : Int} {t : Ty} {ts : List Ty}
    (h1 : Good O PP ss cs k t) (h2 : Good O PP ss cs k (.TupleType ts)) :
    Good O PP ss cs k (.TupleType (t :: ts)) := by
  obtain ⟨n1, p1, c1, hE, R1, g1, l1, m1, i1⟩ := h1
  obtain ⟨n2, p2, c2, hE', R2, g2, l2, m2, i2⟩ := h2
  let r : Value → Value → Prop := fun
    | .TupleV (v :: vs), .TupleV (w :: ws) =>
      veq O PP v w = true ∧ veq O PP (.TupleV vs) (.TupleV ws) = true
    | _, _ => False
  have ends : ∀ a b, Typed ss cs (.TupleType (t :: ts)) a → Typed ss cs (.TupleType (t :: ts)) b →
      Ends (fun fuel => O.value_eq PP fuel a b) (decide (r a b)) := by
    intro a b ha hb
    obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
    obtain ⟨w, ws, rfl, hw, hws⟩ := typed_tuple_cons hb
    have rest : Ends (fun fuel => O.values_eq PP fuel vs ws) (veq O PP (.TupleV vs) (.TupleV ws)) :=
      (hE'.eq _ _ hvs hws).congr fun fuel => by rw [hO.value_eq (a := .TupleV vs)]
    refine (Ends.bind (hE.eq _ _ hv hw) (g := fun c fuel =>
      if _h : c = true then O.values_eq PP fuel vs ws else .Ok false) ?_).congr fun fuel => by
        rw [hO.value_eq]; simp only []; rw [hO.values_eq PP fuel (v :: vs)]
        cases h : O.value_eq PP fuel v w <;> simp [h]
    by_cases c : veq O PP v w = true
    · exact (rest.congr fun fuel => by simp [c]).result (by simp [r, c])
    · rw [Bool.not_eq_true] at c
      exact .const fun _ => by simp [r, c]
  have hK : KeyEq O PP (Typed ss cs (.TupleType (t :: ts))) (veq O PP) := by
    refine .of r ends ?_ ?_ ?_
    · intro a ha
      obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
      exact ⟨hE.refl _ hv, hE'.refl _ hvs⟩
    · intro a b ha hb h
      obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
      obtain ⟨w, ws, rfl, hw, hws⟩ := typed_tuple_cons hb
      exact ⟨hE.symm _ _ hv hw h.1, hE'.symm _ _ hvs hws h.2⟩
    · intro a b c ha hb hc h h'
      obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
      obtain ⟨w, ws, rfl, hw, hws⟩ := typed_tuple_cons hb
      obtain ⟨u, us, rfl, hu, hus⟩ := typed_tuple_cons hc
      exact ⟨hE.trans _ _ _ hv hw hu h.1 h'.1, hE'.trans _ _ _ hvs hws hus h.2 h'.2⟩
  refine ⟨n1 * n2, by have := Int.mul_le_mul p1 p2 (by omega) (by omega); simpa using this,
    fun c hc => ?_, hK, R1.flatMap (fun a => R2.map fun b => .node [a, b]),
    fun | .TupleV (v :: vs) => .node [g1 v, g2 (.TupleV vs)] | _ => .leaf 0, ?_, ?_, ?_⟩
  · rw [count_tuple, count_product, c1 c hc, ← count_tuple, c2 c hc]
    simp only [min_mul_min (by omega : 0 ≤ n1) (by omega : 0 ≤ n2) hc]
  · simp only [List.length_flatMap, List.length_map, sum_const]
    have : ((R1.length * R2.length : Nat) : Int) ≤ n1 * n2 := by
      rw [Int.natCast_mul]; exact Int.mul_le_mul l1 l2 (by omega) (by omega)
    exact this
  · intro a ha
    obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨g1 v, m1 v hv, g2 (.TupleV vs), m2 _ hvs, rfl⟩
  · intro a b ha hb
    have e := veq_of_ends (ends a b ha hb)
    obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
    obtain ⟨w, ws, rfl, hw, hws⟩ := typed_tuple_cons hb
    rw [e]
    simp only [decide_eq_true_eq, Code.node.injEq, List.cons.injEq, and_true, r]
    rw [i1 v w hv hw, i2 _ _ hvs hws]

/-! ## Sets -/

theorem typed_set {u : Ty} {v : Value} (h : Typed ss cs (.SetType u) v) :
    ∃ st xs, v = .SetV st xs ∧ ∀ x ∈ xs, Typed ss cs u x := by
  cases h with
  | set h => exact ⟨_, _, rfl, h⟩
  | prim hp _ => simp [primTy] at hp

theorem pow2_le_of_le {a : Nat} {n : Int} (h : (a : Int) ≤ n) : ((2 ^ a : Nat) : Int) ≤ pow2 n := by
  rw [pow2_toNat]
  have : 2 ^ a ≤ 2 ^ n.toNat := Nat.pow_le_pow_right (by decide) (by omega)
  have e : ((2 ^ n.toNat : Nat) : Int) = (2 : Int) ^ n.toNat := by simp
  omega

open Classical in
theorem good_set (hO : O.Sound) {k : Int} {u : Ty} (h1 : Good O PP ss cs k u) :
    Good O PP ss cs k (.SetType u) := by
  obtain ⟨n, p, cu, hE, R, g, l, m, i⟩ := h1
  let r : Value → Value → Prop := fun
    | .SetV _ xs, .SetV _ ys => ∀ w, Typed ss cs u w → xs.any (veq O PP · w) = ys.any (veq O PP · w)
    | _, _ => False
  have ends : ∀ a b, Typed ss cs (.SetType u) a → Typed ss cs (.SetType u) b →
      Ends (fun fuel => O.value_eq PP fuel a b) (decide (r a b)) := by
    intro a b ha hb
    obtain ⟨t, xs, rfl, hx⟩ := typed_set ha
    obtain ⟨t', ys, rfl, hy⟩ := typed_set hb
    exact (set_value_ends hO hE hx hy _ _).result (by simp [r])
  have hK : KeyEq O PP (Typed ss cs (.SetType u)) (veq O PP) := by
    refine .of r ends ?_ ?_ ?_
    · intro a ha
      obtain ⟨t, xs, rfl, hx⟩ := typed_set ha
      exact fun _ _ => rfl
    · intro a b ha hb h
      obtain ⟨t, xs, rfl, hx⟩ := typed_set ha
      obtain ⟨t', ys, rfl, hy⟩ := typed_set hb
      exact fun w hw => (h w hw).symm
    · intro a b c ha hb hc h h'
      obtain ⟨t, xs, rfl, hx⟩ := typed_set ha
      obtain ⟨t', ys, rfl, hy⟩ := typed_set hb
      obtain ⟨t'', zs, rfl, hz⟩ := typed_set hc
      exact fun w hw => (h w hw).trans (h' w hw)
  have hp : 1 ≤ pow2 n := KeyCount.pow2_pos n
  refine ⟨pow2 n, hp, fun c hc => ?_, hK, (vecs [.leaf 0, .leaf 1] R.length).map .node,
    fun | .SetV _ xs => .node (R.map fun q => .leaf (if ∃ x ∈ xs, g x = q then 1 else 0)) | _ => .leaf 0,
    ?_, ?_, ?_⟩
  · rw [count_upto, cu c hc]
    simp only []
    rw [pow_upto_eq _ 1 2 c (by omega) (by omega), ← pow2_toNat, Int.one_mul]
    by_cases hn : n ≤ c
    · rw [min_eq_left hn]
    · rw [min_eq_right (by omega : c ≤ n)]
      have h1 := le_pow2 c
      have h2 := pow2_mono (show c ≤ n by omega)
      rw [min_eq_right (by omega), min_eq_right (by omega)]
  · simp only [List.length_map, length_vecs, List.length_cons, List.length_nil]
    exact pow2_le_of_le l
  · intro a ha
    obtain ⟨t, xs, rfl, hx⟩ := typed_set ha
    refine List.mem_map.2 ⟨_, mem_vecs (by simp) fun q hq => ?_, rfl⟩
    obtain ⟨q', _, rfl⟩ := List.mem_map.1 hq
    split <;> simp
  · intro a b ha hb
    have e := veq_of_ends (ends a b ha hb)
    obtain ⟨t, xs, rfl, hx⟩ := typed_set ha
    obtain ⟨t', ys, rfl, hy⟩ := typed_set hb
    rw [e]
    simp only [decide_eq_true_eq, Code.node.injEq, List.map_inj_left, r]
    have bit : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        ((if P then 1 else 0 : Nat) = if Q then 1 else 0) ↔ (P ↔ Q) := by
      intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    simp only [Code.leaf.injEq, bit]
    have any_iff : ∀ {zs : List Value}, (∀ z ∈ zs, Typed ss cs u z) → ∀ w, Typed ss cs u w →
        (zs.any (veq O PP · w) = true ↔ ∃ z ∈ zs, g z = g w) := by
      intro zs hz w hw
      simp only [List.any_eq_true]
      exact ⟨fun ⟨z, hm, e⟩ => ⟨z, hm, (i z w (hz z hm) hw).2 e⟩,
        fun ⟨z, hm, e⟩ => ⟨z, hm, (i z w (hz z hm) hw).1 e⟩⟩
    constructor
    · intro h w hw
      rw [Bool.eq_iff_iff, any_iff hx w hw, any_iff hy w hw]
      exact h (g w) (m w hw)
    · intro h q _
      constructor
      · rintro ⟨x, hm, rfl⟩
        have := (any_iff hy x (hx x hm)).1 ((h x (hx x hm)) ▸ (any_iff hx x (hx x hm)).2 ⟨x, hm, rfl⟩)
        exact this
      · rintro ⟨y, hm, rfl⟩
        exact (any_iff hx y (hy y hm)).1 ((h y (hy y hm)).symm ▸ (any_iff hy y (hy y hm)).2 ⟨y, hm, rfl⟩)

/-! ## Maps -/

theorem pow_mono_base {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have := pow_mono_base ha h k
    have : 0 ≤ a ^ k := Int.pow_nonneg ha
    exact Int.mul_le_mul (by assumption) h ha (by omega)

theorem pow_mono_exp {a : Int} (ha : 1 ≤ a) {i j : Nat} (h : i ≤ j) : a ^ i ≤ a ^ j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Int.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · rw [e]; exact Int.le_refl _
    · have := ih (by omega)
      rw [Int.pow_succ]
      exact Int.le_trans this (le_mul_one (Int.pow_nonneg (by omega)) ha)

theorem lt_two_pow (k : Nat) : (k : Int) < 2 ^ k := by
  have := Nat.lt_two_pow_self (n := k)
  have e : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
  omega

/-- A power capped at `c` only depends on its base and exponent capped at `c`. -/
theorem min_pow_min {m n c : Int} (hm : 1 ≤ m) (hn : 1 ≤ n) (hc : 0 < c) :
    Semantics.min (Semantics.min m c ^ (Semantics.min n c).toNat) c = Semantics.min (m ^ n.toNat) c := by
  have big : ∀ {a : Int} {k : Nat}, 1 ≤ a → 1 ≤ k → a ≤ a ^ k := fun {a k} ha hk => by
    have := pow_mono_exp ha hk; rw [Int.pow_one] at this; exact this
  by_cases hnc : n ≤ c
  · rw [min_eq_left hnc]
    by_cases hmc : m ≤ c
    · rw [min_eq_left hmc]
    · rw [min_eq_right (by omega : c ≤ m)]
      have h1 := big (a := c) (k := n.toNat) (by omega) (by omega)
      have h2 := big (a := m) (k := n.toNat) hm (by omega)
      rw [min_eq_right h1, min_eq_right (by omega)]
  · rw [min_eq_right (by omega : c ≤ n)]
    have hcn : c.toNat ≤ n.toNat := by omega
    by_cases hmc : m ≤ c
    · rw [min_eq_left hmc]
      by_cases m1 : m = 1
      · subst m1; rw [Int.one_pow, Int.one_pow]
      · have h1 : (c.toNat : Int) < 2 ^ c.toNat := lt_two_pow _
        have h2 := pow_mono_base (by omega) (show (2 : Int) ≤ m by omega) c.toNat
        have h3 := pow_mono_exp hm hcn
        rw [min_eq_right (by omega), min_eq_right (by omega)]
    · rw [min_eq_right (by omega : c ≤ m)]
      have h1 := big (a := c) (k := c.toNat) (by omega) (by omega)
      have h2 := big (a := m) (k := n.toNat) hm (by omega)
      rw [min_eq_right h1, min_eq_right (by omega)]

theorem typed_map {u w : Ty} {v : Value} (h : Typed ss cs (.MapType u w) v) :
    ∃ kt wt xs d, v = .MapV kt wt xs d ∧ (∀ c, bounded_count ss cs c (erase kt) =
        bounded_count ss cs c u) ∧ EntriesOf (Typed ss cs u) (Typed ss cs w) xs ∧
      Typed ss cs w d := by
  cases h with
  | map e hk hw hd => exact ⟨_, _, _, _, rfl, e, fun x y hm => ⟨hk x y hm, hw x y hm⟩, hd⟩
  | prim hp _ => simp [primTy] at hp

open Classical in
/-- A list of pairwise distinct values of `K` to which every value of `K` is equal, where no such list
is longer than `n`. -/
theorem exists_max {K : Value → Prop} {E : Value → Value → Bool} {n : Int} (hB : ∀ L : List Value,
    (∀ x ∈ L, K x) → L.Pairwise (fun a b => E a b = false) → (L.length : Int) ≤ n) :
    ∃ L : List Value, (∀ x ∈ L, K x) ∧ L.Pairwise (fun a b => E a b = false) ∧
      ∀ x, K x → ∃ l ∈ L, E x l = true := by
  have key : ∀ j : Nat, ∀ L : List Value, (∀ x ∈ L, K x) → L.Pairwise (fun a b => E a b = false) →
      n - L.length ≤ j → ∃ L' : List Value, (∀ x ∈ L', K x) ∧ L'.Pairwise (fun a b => E a b = false) ∧
        ∀ x, K x → ∃ l ∈ L', E x l = true := by
    intro j
    induction j with
    | zero =>
      intro L hL hp hj
      refine ⟨L, hL, hp, fun x hx => Classical.byContradiction fun hn => ?_⟩
      have := hB (x :: L) (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) (hL y))
        (List.pairwise_cons.2 ⟨fun l hl => by
          cases h : E x l
          · rfl
          · exact absurd ⟨l, hl, h⟩ hn, hp⟩)
      simp only [List.length_cons] at this
      omega
    | succ j ih =>
      intro L hL hp hj
      by_cases hc : ∀ x, K x → ∃ l ∈ L, E x l = true
      · exact ⟨L, hL, hp, hc⟩
      · obtain ⟨x, hx⟩ := Classical.not_forall.1 hc
        obtain ⟨hx, hn⟩ := Classical.not_imp.1 hx
        refine ih (x :: L) (fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) (hL y))
          (List.pairwise_cons.2 ⟨fun l hl => by
            cases h : E x l
            · rfl
            · exact absurd ⟨l, hl, h⟩ hn, hp⟩) ?_
        simp only [List.length_cons]; omega
  exact key (n.toNat) [] (fun _ h => by cases h) List.Pairwise.nil (by simp; omega)

open Classical in
/-- Maps whose keys `keys_cover` counts as `count_upto` does at the depth. -/
theorem good_map (hO : O.Sound) {k : Int} {u w : Ty}
    (hk : ∀ c, bounded_count ss cs c u = count_upto ss cs k c u)
    (h1 : Good O PP ss cs k u) (h2 : Good O PP ss cs k w) :
    Good O PP ss cs k (.MapType u w) := by
  obtain ⟨n, p, cu, hE, RK, gK, lK, mK, iK⟩ := h1
  obtain ⟨m, q, cw, hE', RW, gW, lW, mW, iW⟩ := h2
  have eK := hE.equivOn
  have eV := hE'.equivOn
  have hB : Inox.Quotient.Bound (Typed ss cs u) (veq O PP) (some n) := fun n' e L hL hp => by
    cases e; exact Coded.length_le ⟨RK, gK, lK, mK, iK⟩ hL hp
  -- the keys of maps of type `u` cover it as `count_upto` counts them
  have cov : ∀ {kt : Ty} {xs ys : List MapEntry}, (∀ c, bounded_count ss cs c (erase kt) =
        bounded_count ss cs c u) →
      EntriesOf (Typed ss cs u) (Typed ss cs w) xs → EntriesOf (Typed ss cs u) (Typed ss cs w) ys →
      covers O PP kt xs ys = Inox.Quotient.coverB (veq O PP) (some n) xs ys := by
    intro kt xs ys e hx hy
    have hc : CountN PP kt n := fun c hc => by rw [e, hk]; exact cu c hc
    rw [covers_count hO hE hx hy hc]
    simp [Inox.Quotient.coverB]
  let r : Value → Value → Prop := fun
    | .MapV _ _ xs d, .MapV _ _ ys e => Inox.Quotient.mapEqC (veq O PP) (some n) xs d ys e = true
    | _, _ => False
  have ends : ∀ a b, Typed ss cs (.MapType u w) a → Typed ss cs (.MapType u w) b →
      Ends (fun fuel => O.value_eq PP fuel a b) (decide (r a b)) := by
    intro a b ha hb
    obtain ⟨kt, wt, xs, d, rfl, ek, hx, hd⟩ := typed_map ha
    obtain ⟨kt', wt', ys, e, rfl, ek', hy, he⟩ := typed_map hb
    have := map_value_ends_all hO hE hE' hd he hx hy kt wt kt' wt'
    rw [all_sameEntriesB, all_sameEntriesB, cov ek hx hy] at this
    exact this.result (by simp [r, Inox.Quotient.mapEqC])
  have hK : KeyEq O PP (Typed ss cs (.MapType u w)) (veq O PP) := by
    refine .of r ends ?_ ?_ ?_
    · intro a ha
      obtain ⟨kt, wt, xs, d, rfl, ek, hx, hd⟩ := typed_map ha
      exact Inox.Quotient.mapEqC_refl eV hx hd
    · intro a b ha hb h
      obtain ⟨kt, wt, xs, d, rfl, ek, hx, hd⟩ := typed_map ha
      obtain ⟨kt', wt', ys, e, rfl, ek', hy, he⟩ := typed_map hb
      show Inox.Quotient.mapEqC _ _ _ _ _ _ = true
      rw [← Inox.Quotient.mapEqC_symm eK eV hB hx hy hd he]; exact h
    · intro a b c ha hb hc h h'
      obtain ⟨kt, wt, xs, d, rfl, ek, hx, hd⟩ := typed_map ha
      obtain ⟨kt', wt', ys, e, rfl, ek', hy, he⟩ := typed_map hb
      obtain ⟨kt'', wt'', zs, f, rfl, ek'', hz, hf⟩ := typed_map hc
      show Inox.Quotient.mapEqC _ _ _ _ _ _ = true
      have hba : Inox.Quotient.mapEqC (veq O PP) (some n) ys e xs d = true := by
        rw [← Inox.Quotient.mapEqC_symm eK eV hB hx hy hd he]; exact h
      rw [← Inox.Quotient.mapEqC_eucl eK eV hB hy hx hz he hd hf hba]; exact h'
  -- a greatest list of pairwise distinct keys
  obtain ⟨L, hL, hLp, hLm⟩ := exists_max (K := Typed ss cs u) (E := veq O PP) (n := n)
    (fun L hL hp => Coded.length_le ⟨RK, gK, lK, mK, iK⟩ hL hp)
  have hLn : (L.length : Int) ≤ n := Coded.length_le ⟨RK, gK, lK, mK, iK⟩ hL hLp
  have veq_iff : ∀ {kt wt kt' wt' : Ty} {xs ys : List MapEntry} {d e : Value},
      Typed ss cs (.MapType u w) (.MapV kt wt xs d) → Typed ss cs (.MapType u w) (.MapV kt' wt' ys e) →
      (veq O PP (.MapV kt wt xs d) (.MapV kt' wt' ys e) = true ↔
        Inox.Quotient.mapEqC (veq O PP) (some n) xs d ys e = true) := fun ha hb => by
    rw [veq_of_ends (ends _ _ ha hb)]; simp [r]
  -- the values of two maps agree at every key where they agree at the keys of `L`
  have agree : ∀ {xs ys : List MapEntry} {d e : Value}, EntriesOf (Typed ss cs u) (Typed ss cs w) xs →
      EntriesOf (Typed ss cs u) (Typed ss cs w) ys →
      ((∀ l ∈ L, veq O PP (Inox.Quotient.mapGetB (veq O PP) l d xs)
          (Inox.Quotient.mapGetB (veq O PP) l e ys) = true) ↔
        ∀ x, Typed ss cs u x → veq O PP (Inox.Quotient.mapGetB (veq O PP) x d xs)
          (Inox.Quotient.mapGetB (veq O PP) x e ys) = true) := by
    intro xs ys d e hx hy
    refine ⟨fun h x hxt => ?_, fun h l hl => h l (hL l hl)⟩
    obtain ⟨l, hl, hxl⟩ := hLm x hxt
    rw [Inox.Quotient.mapGetB_congr eK hxt (hL l hl) hxl hx, Inox.Quotient.mapGetB_congr eK hxt (hL l hl) hxl hy]
    exact h l hl
  have keysT : ∀ {xs ys : List MapEntry}, EntriesOf (Typed ss cs u) (Typed ss cs w) xs →
      EntriesOf (Typed ss cs u) (Typed ss cs w) ys →
      ∀ x ∈ Inox.Quotient.reps (veq O PP) [] (map_keys (xs ++ ys)), Typed ss cs u x :=
    fun hx hy x hm => Inox.Quotient.keys_in (Inox.Quotient.mapIn_append hx hy) x (Inox.Quotient.mem_reps hm)
  -- with fewer than `n` classes of keys, the keys of no maps cover the count
  have noCov : (L.length : Int) < n → ∀ {xs ys : List MapEntry}, EntriesOf (Typed ss cs u) (Typed ss cs w) xs →
      EntriesOf (Typed ss cs u) (Typed ss cs w) ys → ¬ Inox.Quotient.Cov (veq O PP) (some n) xs ys := by
    rintro hlt xs ys hx hy ⟨n', e, hle⟩
    cases e
    have := Inox.Quotient.length_le_of_sub eK (keysT hx hy) hL Inox.Quotient.reps_distinct.2
      fun a ha => hLm a (keysT hx hy a ha)
    unfold Inox.Quotient.countB at hle
    omega
  -- with `n` classes of keys, maps that agree at every key and differ by their defaults cover it
  have yesCov : (L.length : Int) = n → ∀ {xs ys : List MapEntry} {d e : Value},
      EntriesOf (Typed ss cs u) (Typed ss cs w) xs → EntriesOf (Typed ss cs u) (Typed ss cs w) ys →
      Typed ss cs w d → Typed ss cs w e → veq O PP d e = false →
      (∀ l ∈ L, veq O PP (Inox.Quotient.mapGetB (veq O PP) l d xs)
          (Inox.Quotient.mapGetB (veq O PP) l e ys) = true) →
      Inox.Quotient.Cov (veq O PP) (some n) xs ys := by
    intro hn xs ys d e hx hy hd he hde h
    refine ⟨n, rfl, ?_⟩
    have : ∀ l ∈ L, ∃ x ∈ Inox.Quotient.reps (veq O PP) [] (map_keys (xs ++ ys)), veq O PP l x = true := by
      intro l hl
      have hlt := hL l hl
      have : ∃ x v, MapEntry.MapEntry x v ∈ xs ++ ys ∧ veq O PP x l = true := by
        refine Classical.byContradiction fun hn => ?_
        have none : ∀ (zs : List MapEntry), (∀ x v, MapEntry.MapEntry x v ∈ zs → MapEntry.MapEntry x v ∈ xs ++ ys) →
            ∀ x v, MapEntry.MapEntry x v ∈ zs → veq O PP x l = false := fun zs hz x v hm => by
          cases hb : veq O PP x l
          · rfl
          · exact absurd ⟨x, v, hz x v hm, hb⟩ hn
        have h1 := Inox.Quotient.mapGetB_none (e := veq O PP) (d := d)
          (none xs fun x v hm => List.mem_append_left _ hm)
        have h2 := Inox.Quotient.mapGetB_none (e := veq O PP) (d := e)
          (none ys fun x v hm => List.mem_append_right _ hm)
        have := h l hl
        rw [h1, h2, hde] at this
        cases this
      obtain ⟨x, v, hm, hxl⟩ := this
      have hxt := (Inox.Quotient.mapIn_append hx hy x v hm).1
      rcases Inox.Quotient.reps_cover eK (acc := []) (Inox.Quotient.keys_in (Inox.Quotient.mapIn_append hx hy))
        x (Inox.Quotient.mem_map_keys.2 ⟨v, hm⟩) with ⟨_, hn, _⟩ | ⟨r', hr, hrx⟩
      · cases hn
      · have hrt := keysT hx hy r' hr
        exact ⟨r', hr, hE.trans l x r' hlt hxt hrt (hE.symm x l hxt hlt hxl) (hE.symm r' x hrt hxt hrx)⟩
    have := Inox.Quotient.length_le_of_sub eK hL (keysT hx hy) hLp this
    unfold Inox.Quotient.countB
    omega
  have hcount : CountAt ss cs k (.MapType u w) (m ^ n.toNat) := fun c hc => by
    rw [count_upto, cu c hc, cw c hc]
    simp only []
    have : 1 ≤ Semantics.min m c := le_min q (by omega)
    rw [pow_upto_eq _ 1 _ c (by omega) this, Int.one_mul, min_pow_min q p hc]
  have hpos : 1 ≤ m ^ n.toNat := one_le_pow q _
  have getT : ∀ {xs : List MapEntry} {d : Value}, EntriesOf (Typed ss cs u) (Typed ss cs w) xs →
      Typed ss cs w d → ∀ l, Typed ss cs w (Inox.Quotient.mapGetB (veq O PP) l d xs) :=
    fun hx hd _ => Inox.Quotient.mapGetB_in hd hx
  have lenP : ∀ j : Nat, (j : Int) ≤ n → ((RW.length ^ j : Nat) : Int) ≤ m ^ n.toNat := fun j hj => by
    rw [Int.natCast_pow]
    exact Int.le_trans (pow_mono_base (by omega) lW j) (pow_mono_exp q (by omega))
  by_cases hA : (L.length : Int) = n
  · refine ⟨m ^ n.toNat, hpos, hcount, hK, (vecs RW L.length).map .node,
      fun | .MapV _ _ xs d => .node (L.map fun l => gW (Inox.Quotient.mapGetB (veq O PP) l d xs))
          | _ => .leaf 0, ?_, ?_, ?_⟩
    · simp only [List.length_map, length_vecs]; exact lenP _ (by omega)
    · intro a ha
      obtain ⟨kt, wt, xs, d, rfl, ek, hx, hd⟩ := typed_map ha
      exact List.mem_map.2 ⟨_, mem_vecs (by simp) fun c hc => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.1 hc; exact mW _ (getT hx hd l), rfl⟩
    · intro a b ha hb
      obtain ⟨kt, wt, xs, d, rfl, ek, hx, hd⟩ := typed_map ha
      obtain ⟨kt', wt', ys, e, rfl, ek', hy, he⟩ := typed_map hb
      rw [veq_iff ha hb, Inox.Quotient.mapEqC_iff eK hB hx hy, ← agree hx hy]
      simp only [Code.node.injEq, List.map_inj_left]
      constructor
      · intro h
        have h' : ∀ l ∈ L, veq O PP (Inox.Quotient.mapGetB (veq O PP) l d xs)
            (Inox.Quotient.mapGetB (veq O PP) l e ys) = true := fun l hl =>
          (iW _ _ (getT hx hd l) (getT hy he l)).1 (h l hl)
        refine ⟨?_, h'⟩
        cases hde : veq O PP d e
        · exact .inr (yesCov hA hx hy hd he hde h')
        · exact .inl rfl
      · rintro ⟨-, h⟩ l hl
        exact (iW _ _ (getT hx hd l) (getT hy he l)).2 (h l hl)
  · have hlt : (L.length : Int) < n := by omega
    refine ⟨m ^ n.toNat, hpos, hcount, hK, (vecs RW (L.length + 1)).map .node,
      fun | .MapV _ _ xs d => .node (gW d :: L.map fun l => gW (Inox.Quotient.mapGetB (veq O PP) l d xs))
          | _ => .leaf 0, ?_, ?_, ?_⟩
    · simp only [List.length_map, length_vecs]; exact lenP _ (by omega)
    · intro a ha
      obtain ⟨kt, wt, xs, d, rfl, ek, hx, hd⟩ := typed_map ha
      exact List.mem_map.2 ⟨_, mem_vecs (by simp) fun c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        · exact mW _ hd
        · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hc; exact mW _ (getT hx hd l), rfl⟩
    · intro a b ha hb
      obtain ⟨kt, wt, xs, d, rfl, ek, hx, hd⟩ := typed_map ha
      obtain ⟨kt', wt', ys, e, rfl, ek', hy, he⟩ := typed_map hb
      rw [veq_iff ha hb, Inox.Quotient.mapEqC_iff eK hB hx hy, ← agree hx hy]
      simp only [Code.node.injEq, List.cons.injEq, List.map_inj_left]
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨.inl ((iW _ _ hd he).1 h0), fun l hl => (iW _ _ (getT hx hd l) (getT hy he l)).1 (h l hl)⟩
      · rintro ⟨h0, h⟩
        refine ⟨(iW _ _ hd he).2 (h0.resolve_right (noCov hlt hx hy)), fun l hl =>
          (iW _ _ (getT hx hd l) (getT hy he l)).2 (h l hl)⟩

/-! ## Datatypes -/

theorem lookup_ctor_name' {c c' s : Id} {ps : List Param} :
    ∀ {xs : List Constructor}, lookup_ctor xs c = .Ok (.Constructor c' s ps) →
      c' = c ∧ Constructor.Constructor c' s ps ∈ xs
  | [], h => by simp [lookup_ctor] at h
  | .Constructor d s2 ps2 :: rest, h => by
    by_cases e : c = d
    · subst e
      simp only [lookup_ctor, ↓reduceDIte, Result.Ok.injEq, Constructor.Constructor.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, List.mem_cons_self⟩
    · simp only [lookup_ctor, e, ↓reduceDIte] at h
      obtain ⟨h1, h2⟩ := lookup_ctor_name' h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- The constructor of a value of a datatype. -/
def adtCtor : Value → Option Id
  | .ADTV c _ _ => some c
  | _ => none

/-- The fields of a value of a datatype. -/
def adtArgs : Value → List Value
  | .ADTV _ _ vs => vs
  | _ => []

/-- The values of the constructors of the sort `s` that `lookup_ctor` finds in `xs`, as in `cs`,
with fields of their types at the arguments `targs`. -/
def AdtIn (ss : List ADTSort) (cs : List Constructor) (s : Id) (targs : List Param)
    (xs : List Constructor) (v : Value) : Prop :=
  ∃ c vt vs ps, v = .ADTV c vt vs ∧ lookup_ctor xs c = .Ok (.Constructor c s ps) ∧
    lookup_ctor cs c = .Ok (.Constructor c s ps) ∧
    TypedL ss cs (erase_all (subst_types targs (param_types ps))) vs

theorem value_eq_adt (hO : O.Sound) {c d : Id} {vt wt : List Ty} {vs ws : List Value}
    (he : sort_equality PP c = none) (fuel : Int) :
    O.value_eq PP fuel (.ADTV c vt vs) (.ADTV d wt ws) =
      if c = d then O.value_eq PP fuel (.TupleV vs) (.TupleV ws) else .Ok false := by
  rw [hO.value_eq, hO.value_eq (a := .TupleV vs)]
  simp only [he, dite_eq_ite]

open Classical in
/-- Two values of constructors of a sort without equality are equal when their constructors are
the same and their fields are equal. -/
theorem veq_adt' (hO : O.Sound) {c d : Id} {vt wt : List Ty} {vs ws : List Value}
    (he : sort_equality PP c = none) :
    veq O PP (.ADTV c vt vs) (.ADTV d wt ws) =
      (decide (c = d) && veq O PP (.TupleV vs) (.TupleV ws)) := by
  by_cases e : c = d
  · subst e
    simp [veq, value_eq_adt hO he]
  · simp [veq, value_eq_adt hO he, e]

theorem sort_equality_of {c s n : Id} {ps : List Param} {tparams : List Id} {inv : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c s ps))
    (hs : lookup_sort ss s = .Ok (.Sort n tparams inv none)) : sort_equality PP c = none := by
  simp [sort_equality, hc, hs]

theorem count_ctors_not_le {k c : Int} {s : Id} {targs : List Param} {xs : List Constructor} {m : Int}
    (h : count_ctors ss cs k c s targs xs = some m) : ¬ k ≤ 0 := fun hk => by
  rw [count_ctors.eq_def] at h; simp [hk] at h

/-- Where the constructors are counted, so are the fields of each of the sort. -/
theorem count_ctors_fields {k c : Int} {s : Id} {targs : List Param} :
    ∀ {xs : List Constructor} {m : Int}, count_ctors ss cs k c s targs xs = some m →
      ∀ {d : Id} {ps : List Param}, Constructor.Constructor d s ps ∈ xs →
        ∃ m', count_product ss cs (k - 1) c (erase_all (subst_types targs (param_types ps))) = some m'
  | [], _, _, _, _, hm => by simp at hm
  | .Constructor d2 s2 ps2 :: rest, m, h, d, ps, hm => by
    have hk := count_ctors_not_le h
    rw [count_ctors.eq_def] at h
    simp only [hk, ↓reduceDIte] at h
    cases hr : count_ctors ss cs k c s targs rest with
    | none => simp [hr] at h
    | some m1 =>
      simp only [hr] at h
      rcases List.mem_cons.1 hm with e | hm
      · simp only [Constructor.Constructor.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        simp only [↓reduceDIte] at h
        cases hp : count_product ss cs (k - 1) c (erase_all (subst_types targs (param_types ps))) with
        | none => simp [hp] at h
        | some n => exact ⟨n, rfl⟩
      · exact count_ctors_fields hr hm

open Classical in
/-- The values of the constructors of `xs` of a sort without equality are no more than their count,
by induction over the constructors: a value of the first one has the code of its fields after `0`,
another one its code among the others after `1`. -/
theorem adt_coded (hO : O.Sound) {k c0 : Int} {s n0 : Id} {tparams : List Id} {inv : Option Id}
    {targs : List Param} (hs : lookup_sort ss s = .Ok (.Sort n0 tparams inv none)) :
    ∀ {xs : List Constructor} {m : Int}, (∀ d ps, Constructor.Constructor d s ps ∈ xs → ∀ c m,
        count_product ss cs (k - 1) c (erase_all (subst_types targs (param_types ps))) = some m →
          Good O PP ss cs (k - 1) (.TupleType (erase_all (subst_types targs (param_types ps))))) →
      count_ctors ss cs k c0 s targs xs = some m →
      ∃ n, 0 ≤ n ∧ ((∃ d ps, Constructor.Constructor d s ps ∈ xs) → 1 ≤ n) ∧
        (∀ c, 0 < c → count_ctors ss cs k c s targs xs = some (Semantics.min n c)) ∧
        Coded (AdtIn ss cs s targs xs) (veq O PP) n
  | [], m, _, h => by
    have hk := count_ctors_not_le h
    refine ⟨0, Int.le_refl 0, fun ⟨_, _, h⟩ => by simp at h, fun c hc => ?_, [], fun _ => .leaf 0,
      by simp, ?_, ?_⟩
    · rw [count_ctors.eq_def]; simp only [hk, ↓reduceDIte]
      unfold Semantics.min; split <;> rfl
    · rintro v ⟨_, _, _, _, _, hl, _⟩; simp [lookup_ctor] at hl
    · rintro a b ⟨_, _, _, _, _, hl, _⟩; simp [lookup_ctor] at hl
  | .Constructor d s2 ps :: rest, m, IH, h => by
    have hk := count_ctors_not_le h
    rw [count_ctors.eq_def] at h
    simp only [hk, ↓reduceDIte] at h
    cases hr : count_ctors ss cs k c0 s targs rest with
    | none => simp [hr] at h
    | some m1 =>
    simp only [hr] at h
    obtain ⟨n', p', inh', c', R', g', l', mem', iff'⟩ := adt_coded hO hs (fun d ps hm => IH d ps (List.mem_cons_of_mem _ hm)) hr
    -- A value of a constructor of the list is of the first one or of the others.
    have split : ∀ v, AdtIn ss cs s targs (.Constructor d s2 ps :: rest) v →
        (∃ vt vs, v = .ADTV d vt vs ∧ s2 = s ∧ lookup_ctor cs d = .Ok (.Constructor d s ps) ∧
          TypedL ss cs (erase_all (subst_types targs (param_types ps))) vs) ∨
        (adtCtor v ≠ some d ∧ AdtIn ss cs s targs rest v) := by
      rintro v ⟨c, vt, vs, ps', rfl, hl, hlc, ht⟩
      by_cases e : c = d
      · subst e
        simp only [lookup_ctor, ↓reduceDIte, Result.Ok.injEq, Constructor.Constructor.injEq] at hl
        obtain ⟨-, rfl, rfl⟩ := hl
        exact .inl ⟨vt, vs, rfl, rfl, hlc, ht⟩
      · simp only [lookup_ctor, e, ↓reduceDIte] at hl
        exact .inr ⟨by simp [adtCtor, e], c, vt, vs, ps', rfl, hl, hlc, ht⟩
    by_cases e : s2 = s
    · subst e
      simp only [↓reduceDIte] at h
      cases hp : count_product ss cs (k - 1) c0 (erase_all (subst_types targs (param_types ps))) with
      | none => simp [hp] at h
      | some m2 =>
      obtain ⟨n1, p1, c1, -, R1, g1, l1, mem1, iff1⟩ := IH _ _ List.mem_cons_self _ _ hp
      let g : Value → Code := fun v =>
        if adtCtor v = some d then .node [.leaf 0, g1 (.TupleV (adtArgs v))] else .node [.leaf 1, g' v]
      refine ⟨n1 + n', by omega, fun _ => by omega, fun c hc => ?_,
        R1.map (fun a => .node [.leaf 0, a]) ++ R'.map (fun a => .node [.leaf 1, a]), g, ?_, ?_, ?_⟩
      · rw [count_ctors.eq_def]
        simp only [hk, ↓reduceDIte, c' c hc]
        rw [← count_tuple, c1 c hc]
        simp only []
        rw [min_add_min (a := n1) (b := n') (by omega) (by omega) hc]
      · simp only [List.length_append, List.length_map]
        omega
      · intro v hv
        rcases split v hv with ⟨vt, vs, rfl, -, -, ht⟩ | ⟨hn, hv⟩
        · simp only [g, adtCtor, adtArgs, ↓reduceIte]
          exact List.mem_append_left _ (List.mem_map.2 ⟨_, mem1 _ (.tuple ht), rfl⟩)
        · simp only [g, hn, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_map.2 ⟨_, mem' _ hv, rfl⟩)
      · intro a b ha hb
        rcases split a ha with ⟨vt, vs, rfl, -, hla, ht⟩ | ⟨hna, ha'⟩ <;>
          rcases split b hb with ⟨wt, ws, rfl, -, -, hu⟩ | ⟨hnb, hb'⟩
        · simp only [g, adtCtor, adtArgs, ↓reduceIte, Code.node.injEq, List.cons.injEq, and_true,
            true_and, veq_adt' hO (sort_equality_of hla hs), decide_true, Bool.true_and]
          exact iff1 _ _ (.tuple ht) (.tuple hu)
        · obtain ⟨c, _, _, _, rfl, -, -, -⟩ := hb'
          have hcd : ¬ c = d := by simpa [adtCtor] using hnb
          simp [g, adtCtor, adtArgs, hcd, Ne.symm hcd, veq_adt' hO (sort_equality_of hla hs)]
        · obtain ⟨c, _, _, _, rfl, -, hlc, -⟩ := ha'
          have hcd : ¬ c = d := by simpa [adtCtor] using hna
          simp [g, adtCtor, adtArgs, hcd, veq_adt' hO (sort_equality_of hlc hs)]
        · simp only [g, hna, hnb, ↓reduceIte, Code.node.injEq, List.cons.injEq, true_and, and_true]
          exact iff' a b ha' hb'
    · simp only [e, ↓reduceDIte, Option.some.injEq] at h
      have sub : ∀ v, AdtIn ss cs s targs (.Constructor d s2 ps :: rest) v → AdtIn ss cs s targs rest v :=
        fun v hv => (split v hv).elim (fun ⟨_, _, _, e', _⟩ => absurd e' e) (·.2)
      refine ⟨n', p', fun ⟨d', ps', hm⟩ => ?_, fun c hc => ?_, R', g', l', fun v hv => mem' v (sub v hv),
        fun a b ha hb => iff' a b (sub a ha) (sub b hb)⟩
      · rcases List.mem_cons.1 hm with e' | hm
        · simp only [Constructor.Constructor.injEq] at e'
          exact absurd e'.2.1.symm e
        · exact inh' ⟨d', ps', hm⟩
      · rw [count_ctors.eq_def]
        simp only [hk, ↓reduceDIte, c' c hc, e]

/-- The datatypes whose sorts have no equality, given the counts of the types of the fields of
their constructors at the depth below. -/
theorem good_adt (hO : O.Sound) (hS : SortsInhabited ss cs) {k c0 m : Int} {s : Id} {tps : List Ty}
    (h : count_upto ss cs k c0 (.ADTType s tps) = some m)
    (IH : ∀ n0 tparams inv, lookup_sort ss s = .Ok (.Sort n0 tparams inv none) →
      ∀ d ps, Constructor.Constructor d s ps ∈ cs → ∀ c m,
        count_product ss cs (k - 1) c (erase_all (subst_types (zip_params tparams tps) (param_types ps))) = some m →
          Good O PP ss cs (k - 1) (.TupleType (erase_all (subst_types (zip_params tparams tps) (param_types ps))))) :
    Good O PP ss cs k (.ADTType s tps) := by
  obtain ⟨n0, tparams, inv, hs⟩ : ∃ n0 tparams inv,
      lookup_sort ss s = .Ok (.Sort n0 tparams inv none) := by
    rw [count_upto] at h
    split at h
    · exact ⟨_, _, _, by assumption⟩
    · simp at h
  have hcu : ∀ c, count_upto ss cs k c (.ADTType s tps) =
      count_ctors ss cs k c s (zip_params tparams tps) cs := fun c => by
    rw [count_upto]; simp only [hs]
  rw [hcu] at h
  replace IH := IH _ _ _ hs
  obtain ⟨n, -, inh, cnt, R, g, l, mem, iff⟩ := adt_coded hO hs IH h
  have typed_iff : ∀ v, Typed ss cs (.ADTType s tps) v ↔ AdtIn ss cs s (zip_params tparams tps) cs v := by
    intro v
    constructor
    · intro hv
      cases hv with
      | prim hp _ => simp [primTy] at hp
      | adt hl hsort ht =>
        obtain ⟨rfl, -⟩ := lookup_ctor_name' hl
        rw [hs] at hsort
        simp only [Result.Ok.injEq, ADTSort.Sort.injEq] at hsort
        obtain ⟨-, rfl, -⟩ := hsort
        exact ⟨_, _, _, _, rfl, hl, hl, ht⟩
    · rintro ⟨c, vt, vs, ps, rfl, hl, -, ht⟩
      exact .adt hl hs ht
  -- The fields of a value of the sort have an equality.
  have fields : ∀ a, Typed ss cs (.ADTType s tps) a → ∃ c vt vs ps, a = .ADTV c vt vs ∧
      lookup_ctor cs c = .Ok (.Constructor c s ps) ∧
      Typed ss cs (.TupleType (erase_all (subst_types (zip_params tparams tps) (param_types ps)))) (.TupleV vs) ∧
      KeyEq O PP (Typed ss cs (.TupleType (erase_all (subst_types (zip_params tparams tps) (param_types ps)))))
        (veq O PP) := by
    intro a ha
    obtain ⟨c, vt, vs, ps, rfl, hl, -, ht⟩ := (typed_iff a).1 ha
    obtain ⟨m', hm'⟩ := count_ctors_fields h (lookup_ctor_name' hl).2
    obtain ⟨-, -, -, hE, -⟩ := IH _ _ (lookup_ctor_name' hl).2 _ _ hm'
    exact ⟨c, vt, vs, ps, rfl, hl, .tuple ht, hE⟩
  let r : Value → Value → Prop := fun a b =>
    adtCtor a = adtCtor b ∧ veq O PP (.TupleV (adtArgs a)) (.TupleV (adtArgs b)) = true
  have hK : KeyEq O PP (Typed ss cs (.ADTType s tps)) (veq O PP) := by
    refine .of r ?_ ?_ ?_ ?_
    · intro a b ha hb
      obtain ⟨c, vt, vs, ps, rfl, hl, ht, hE⟩ := fields a ha
      obtain ⟨d, wt, ws, ps', rfl, hl', hu, -⟩ := fields b hb
      by_cases e : c = d
      · subst e
        rw [hl] at hl'
        simp only [Result.Ok.injEq, Constructor.Constructor.injEq, true_and] at hl'
        subst hl'
        refine ((hE.eq _ _ ht hu).congr fun fuel => ?_).result (by simp [r, adtCtor, adtArgs])
        rw [value_eq_adt hO (sort_equality_of hl hs)]; simp
      · exact .const fun fuel => by
          rw [value_eq_adt hO (sort_equality_of hl hs)]; simp [r, adtCtor, e]
    · intro a ha
      obtain ⟨c, vt, vs, ps, rfl, hl, ht, hE⟩ := fields a ha
      exact ⟨rfl, hE.refl _ ht⟩
    · intro a b ha hb hab
      obtain ⟨c, vt, vs, ps, rfl, hl, ht, hE⟩ := fields a ha
      obtain ⟨d, wt, ws, ps', rfl, hl', hu, -⟩ := fields b hb
      obtain ⟨e, h2⟩ := hab
      simp only [adtCtor, adtArgs, Option.some.injEq] at e h2
      subst e
      rw [hl] at hl'
      simp only [Result.Ok.injEq, Constructor.Constructor.injEq, true_and] at hl'
      subst hl'
      exact ⟨rfl, hE.symm _ _ ht hu h2⟩
    · intro a b c ha hb hc hab hbc
      obtain ⟨c1, vt, vs, ps, rfl, hl, ht, hE⟩ := fields a ha
      obtain ⟨c2, wt, ws, ps', rfl, hl', hu, -⟩ := fields b hb
      obtain ⟨c3, ut, us, ps'', rfl, hl'', hw, -⟩ := fields c hc
      obtain ⟨e, h2⟩ := hab
      obtain ⟨e', h3⟩ := hbc
      simp only [adtCtor, adtArgs, Option.some.injEq] at e e' h2 h3
      subst e e'
      rw [hl] at hl' hl''
      simp only [Result.Ok.injEq, Constructor.Constructor.injEq, true_and] at hl' hl''
      subst hl' hl''
      exact ⟨rfl, hE.trans _ _ _ ht hu hw h2 h3⟩
  obtain ⟨d, ps, hd⟩ := hS s n0 tparams inv none hs
  exact ⟨n, inh ⟨d, ps, hd⟩, fun c hc => by rw [hcu]; exact cnt c hc, hK, R, g, l,
    fun v hv => mem v ((typed_iff v).1 hv), fun a b ha hb => iff a b ((typed_iff a).1 ha) ((typed_iff b).1 hb)⟩


/-! ## Every type with a count -/

theorem count_ctors_pos {k c : Int} {s : Id} {targs : List Param} {xs : List Constructor} {m : Int}
    (h : count_ctors ss cs k c s targs xs = some m) : 0 < k := by
  rw [count_ctors.eq_def] at h
  split at h
  · cases h
  · omega

/-- The fields of the constructors of a sort of a known depth have depths below it. -/
theorem fields_depth {s : Id} {tps : List Ty} {tparams : List Id} {x y : Nat}
    (hx : sortDepths ss cs s = some x) (hy : keysDepth ss cs (sortDepths ss cs) tps = some y)
    {d : Id} {ps : List Param} (hm : Constructor.Constructor d s ps ∈ cs) :
    ∃ e, keysDepth ss cs (sortDepths ss cs)
      (erase_all (subst_types (zip_params tparams tps) (param_types ps))) = some e ∧ e + 1 ≤ x + y := by
  obtain ⟨m, hm', hml⟩ := sortDepths_ok ss cs s x hx
  obtain ⟨e, he, hel⟩ := ctorsDepth_mem hm' hm rfl
  obtain ⟨e', he', hel'⟩ := keysDepth_subst (zip_params_depth hy) _ he
  obtain ⟨e'', he'', hel''⟩ := keysDepth_erase _ he'
  exact ⟨e'', he'', by omega⟩

/-- Each type of a known depth that `count_upto` counts at a depth from it on meets `Good`. -/
theorem good_of_count (hO : O.Sound) (hS : SortsInhabited ss cs) (k : Int) :
    ∀ (t : Ty) {d : Nat}, keyDepth ss cs (sortDepths ss cs) t = some d → (d : Int) ≤ k →
      ∀ c0 m : Int, count_upto ss cs k c0 t = some m → Good O PP ss cs k t
  | .BooleanType, _, _, _, _, _, _ => good_fin hO k rfl rfl
  | .UnitType, _, _, _, _, _, _ => good_fin hO k rfl rfl
  | .CharType, _, _, _, _, _, _ => good_fin hO k rfl rfl
  | .RoundingModeType, _, _, _, _, _, _ => good_fin hO k rfl rfl
  | .BVType _ _, _, _, _, _, _, _ => good_fin hO k rfl rfl
  | .FPType e s, _, _, _, _, _, _ => good_fp hO k e s
  | .TupleType [], _, _, _, _, _, _ => good_tuple_nil hO k
  | .TupleType (t :: ts), _, hd, hk, c0, m, h => by
    simp only [keyDepth, keysDepth] at hd
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some hd
    rw [count_tuple, count_product] at h
    cases h1 : count_upto ss cs k c0 t with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      cases h2 : count_product ss cs k c0 ts with
      | none => rw [h2] at h; cases h
      | some n2 =>
        exact good_tuple_cons hO (good_of_count hO hS k t hx (by omega) c0 n1 h1)
          (good_of_count hO hS k (.TupleType ts) (d := y) (by simp only [keyDepth, hy]) (by omega) c0 n2
            (by rw [count_tuple]; exact h2))
  | .SetType u, _, hd, hk, c0, m, h => by
    simp only [keyDepth] at hd
    rw [count_upto] at h
    cases h1 : count_upto ss cs k c0 u with
    | none => rw [h1] at h; cases h
    | some n1 => exact good_set hO (good_of_count hO hS k u hd hk c0 n1 h1)
  | .MapType u w, _, hd, hk, c0, m, h => by
    simp only [keyDepth] at hd
    obtain ⟨x, y, hx, hy, rfl⟩ := omax_some hd
    rw [count_upto] at h
    cases h1 : count_upto ss cs k c0 u with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      cases h2 : count_upto ss cs k c0 w with
      | none => rw [h2] at h; cases h
      | some n2 =>
        exact good_map hO (fun c => by rw [bounded_count_eq, boundedCount_eq hx (k := k) (by omega)])
          (good_of_count hO hS k u hx (by omega) c0 n1 h1) (good_of_count hO hS k w hy (by omega) c0 n2 h2)
  | .ADTType s tps, _, hd, hk, c0, m, h => by
    have hk0 : 0 < k := by
      rw [count_upto] at h
      split at h
      · exact count_ctors_pos h
      · cases h
    have hn : ¬ noCount ss cs s = true := fun hn => by rw [count_noCount hn] at h; cases h
    simp only [keyDepth, hn, ↓reduceIte, Bool.false_eq_true] at hd
    cases hx : sortDepths ss cs s with
    | none => rw [hx] at hd; cases hd
    | some x =>
    cases hy : keysDepth ss cs (sortDepths ss cs) tps with
    | none => rw [hx, hy] at hd; cases hd
    | some y =>
    rw [hx, hy] at hd
    simp only [Option.some.injEq] at hd
    subst hd
    refine good_adt hO hS h fun n0 tparams inv _ d ps hm c m' h' => ?_
    obtain ⟨e, he, hel⟩ := fields_depth (tparams := tparams) hx hy hm
    exact good_of_count hO hS (k - 1) (.TupleType _) (d := e) (by simp only [keyDepth, he]) (by omega) c m'
      (by rw [count_tuple]; exact h')
  | .IntegerType, _, _, _, _, _, h | .RealType, _, _, _, _, _, h | .StringType, _, _, _, _, _, h
  | .TypeParameter _, _, _, _, _, _, h | .BagType _, _, _, _, _, _, h | .FunctionType _ _, _, _, _, _, _, h
  | .RefinementType _ _ _, _, _, _, _, _, h | .PropType, _, _, _, _, _, h | .PiType _ _, _, _, _, _, _, h
  | .SigmaType _ _, _, _, _, _, _, h => by simp [count_upto] at h
termination_by t => (k.toNat, sizeOf t)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

open Classical in
/-- **The values of a type that are pairwise not equal are no more than its count.** Where
`keys_cover` counts the type `t` (`bounded_count`), in a program whose sorts have constructors, it
counts `n` values capped at the bound it is asked for, the equality of the program is an
equivalence on the values of `t`, and no list of pairwise distinct ones is longer than `n`. -/
theorem typed_count (hO : O.Sound) (hS : SortsInhabited ss cs) {c0 m : Int} {t : Ty}
    (h : bounded_count ss cs c0 t = some m) :
    ∃ n, 1 ≤ n ∧ (∀ c, 0 < c → bounded_count ss cs c t = some (Semantics.min n c)) ∧
      KeyEq O PP (Typed ss cs t) (veq O PP) ∧
      ∀ L : List Value, (∀ x ∈ L, Typed ss cs t x) →
        L.Pairwise (fun a b => ¬ ∃ fuel, O.value_eq PP fuel a b = .Ok true) → (L.length : Int) ≤ n := by
  cases hd : keyDepth ss cs (sortDepths ss cs) t with
  | none => simp [bounded_count_eq, boundedCount, hd] at h
  | some d =>
    have hb : ∀ c, bounded_count ss cs c t = count_upto ss cs d c t := fun c => by
      rw [bounded_count_eq, boundedCount_eq hd (Int.le_refl _)]
    rw [hb] at h
    obtain ⟨n, hn, hc, hE, hC⟩ := good_of_count hO hS d t hd (Int.le_refl _) c0 m h
    exact ⟨n, hn, fun c h => by rw [hb]; exact hc c h, hE,
      fun L hL hp => hC.length_le hL (hp.imp fun h => by simpa [veq] using h)⟩

/-- The values of a type that are pairwise not equal are no more than its count, capped at the bound
it is asked for. -/
theorem typed_count_le (hO : O.Sound) (hS : SortsInhabited ss cs) {c m : Int} {t : Ty}
    (hc : 0 < c) (h : bounded_count ss cs c t = some m)
    {L : List Value} (hL : ∀ x ∈ L, Typed ss cs t x)
    (hp : L.Pairwise (fun a b => ¬ ∃ fuel, O.value_eq PP fuel a b = .Ok true)) :
    Semantics.min L.length c ≤ m := by
  obtain ⟨n, -, hcn, -, hb⟩ := typed_count hO hS h
  have := hb L hL hp
  rw [hcn c hc] at h
  cases h
  unfold Semantics.min; split <;> split <;> omega


/-- The bound in the form of `Encoded.KeyBound`, for values of a kind that are values of the erased
type of keys. -/
theorem keyBound_typed (hO : O.Sound) (hS : SortsInhabited ss cs) {K : Value → Prop} {t : Ty}
    (hK : ∀ v, K v → Typed ss cs (erase t) v) {c0 m : Int}
    (h : bounded_count ss cs c0 (erase t) = some m) : Encoded.KeyBound O PP K t := by
  obtain ⟨n, -, hc, -, hb⟩ := typed_count hO hS h
  exact ⟨n, hc, fun L hL hp => hb L (fun x hx => hK x (hL x hx)) hp⟩

/-- The program counts a type of keys as infinite, or as no fewer values than those of a kind that
are values of the erased type and pairwise not equal. -/
theorem keysInf_or_keyBound (hO : O.Sound) (hS : SortsInhabited ss cs) {K : Value → Prop} {t : Ty}
    (hK : ∀ v, K v → Typed ss cs (erase t) v) : keysInf PP t = true ∨ Encoded.KeyBound O PP K t := by
  cases h : bounded_count ss cs 1 (erase t) with
  | none => exact .inl (by simp [keysInf, h])
  | some m => exact .inr (keyBound_typed hO hS hK h)

end
end Inox.ValueCount
