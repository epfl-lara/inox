/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Reflect
import all Inox.FEval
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
# Expressions of the input that always have a value

A term of the query that a rule about function values reads may be the call of a function of the
input. The query says what such a call gives only where it gives a value. `classOf` checks that an
expression has one wherever its variables do: it is made of variables, literals, lambdas, tuples
and their components, lets, conditionals, arithmetic, comparisons, operations on strings, sets and
maps, constructors of datatypes without invariants with their tests and fields, and calls of
functions whose bodies are such expressions, up to a depth. An operation needs operands of its
types, and those on sets and maps compare values, which gets stuck on functions, so the check
follows the types of the values (`ValClass`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Lowered

/-- What the check knows of a value: it is an integer, a Boolean, a real, a string, a character, a
bit-vector, the value of the unit type or of an uninterpreted sort, a tuple of components of
classes, a set of elements of a class, a map of keys and values of classes, a value of a datatype, one
of the constructor `c` with fields of classes, or any value. -/
inductive ValClass where
  | int | bool | any
  | real | str | char | unit | gen
  | bv (s : Bool) (w : Int)
  | tuple (cs : List ValClass)
  | set (c : ValClass)
  | map (c d : ValClass)
  | adt
  | data (c : Id) (cs : List ValClass)
  deriving Inhabited

namespace ValClass

mutual
/-- Whether two classes are the same. -/
def eqB : ValClass → ValClass → Bool
  | .int, .int | .bool, .bool | .any, .any | .real, .real | .str, .str | .char, .char
  | .unit, .unit | .gen, .gen | .adt, .adt => true
  | .bv s w, .bv s' w' => s == s' && w == w'
  | .tuple cs, .tuple ds => eqBs cs ds
  | .data c cs, .data d ds => c == d && eqBs cs ds
  | .set c, .set d => eqB c d
  | .map c d, .map c' d' => eqB c c' && eqB d d'
  | _, _ => false
/-- `eqB` position by position. -/
def eqBs : List ValClass → List ValClass → Bool
  | [], [] => true
  | c :: cs, d :: ds => eqB c d && eqBs cs ds
  | _, _ => false
end

mutual
theorem eqB_iff : ∀ {c d : ValClass}, eqB c d = true ↔ c = d
  | .int, d | .bool, d | .any, d | .real, d | .str, d | .char, d | .unit, d | .gen, d
  | .adt, d | .bv _ _, d => by cases d <;> simp [eqB]
  | .tuple cs, d => by cases d <;> simp [eqB, eqBs_iff]
  | .data c cs, d => by cases d <;> simp [eqB, eqBs_iff]
  | .set c, d => by cases d <;> simp [eqB, eqB_iff]
  | .map c c', d => by cases d <;> simp [eqB, eqB_iff]
theorem eqBs_iff : ∀ {cs ds : List ValClass}, eqBs cs ds = true ↔ cs = ds
  | [], ds => by cases ds <;> simp [eqBs]
  | c :: cs, ds => by cases ds <;> simp [eqBs, eqB_iff, eqBs_iff]
end

instance : DecidableEq ValClass := fun _ _ => decidable_of_iff _ eqB_iff

mutual
/-- The value `v` is of the class. -/
def Is : ValClass → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .any, _ => True
  | .real, v => ∃ n d, v = .RealV n d ∧ d ≠ 0
  | .str, v => ∃ cs, v = .StringV cs
  | .char, v => ∃ c, v = .CharV c
  | .unit, v => v = .UnitV
  | .gen, v => ∃ a i, v = .GenericV a i
  | .bv s w, v => ∃ x, v = .BVV s w x
  | .tuple cs, v => ∃ vs, v = .TupleV vs ∧ AreAll cs vs
  | .adt, v => ∃ c tps vs, v = .ADTV c tps vs
  | .data c cs, v => ∃ tps vs, v = .ADTV c tps vs ∧ AreAll cs vs
  | .set c, v => ∃ A xs, v = .SetV A xs ∧ ∀ x ∈ xs, Is c x
  | .map c d, v => ∃ A B xs e, v = .MapV A B xs e ∧
      (∀ a b, MapEntry.MapEntry a b ∈ xs → Is c a ∧ Is d b) ∧ Is d e
/-- The values are of the classes, position by position. -/
def AreAll : List ValClass → List Value → Prop
  | [], [] => True
  | c :: cs, v :: vs => Is c v ∧ AreAll cs vs
  | _, _ => False
end

mutual
/-- The class of the values of a kind. -/
def ofKind : LK → ValClass
  | .int => .int
  | .bool => .bool
  | .tuple ks | .tupd _ ks => .tuple (ofKinds ks)
  | .real => .real
  | .str => .str
  | .char => .char
  | .unit => .unit
  | .wrap _ => .gen
  | .data _ => .adt
  | .bv s w => .bv s w
  | .sbv w => .bv true w
  | .mset _ e => .set (ofKind e)
  | .mmap _ _ k w => .map (ofKind k) (ofKind w)
  | _ => .any
/-- The class of the values of each kind. -/
def ofKinds : List LK → List ValClass
  | [] => []
  | k :: ks => ofKind k :: ofKinds ks
end

mutual
theorem is_ofKind {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {k : LK} {v : Value}, Has T Cd k v → (ofKind k).Is v
  | .tuple ks, v, h => by
    obtain ⟨vs, rfl⟩ : ∃ vs, v = .TupleV vs := by cases h <;> exact ⟨_, rfl⟩
    exact ⟨vs, rfl, are_ofKinds h⟩
  | .tupd _ ks, _, .tupd h => ⟨_, rfl, are_ofKinds h⟩
  | .mset _ _, _, .mset h _ _ _ => ⟨_, _, rfl, fun x hx => is_ofKind (h x hx)⟩
  | .mmap _ _ _ _, _, .mmap hk hw hd _ _ _ _ =>
    ⟨_, _, _, _, rfl, fun a b h => ⟨is_ofKind (hk a b h), is_ofKind (hw a b h)⟩, is_ofKind hd⟩
  | .int, _, .int _ | .bool, _, .bool _ | .str, _, .str _ | .char, _, .char _ | .bv _ _, _, .bv _
  | .sbv _, _, .sbv _ => ⟨_, rfl⟩
  | .real, _, .real h => ⟨_, _, rfl, by omega⟩
  | .unit, _, .unit => rfl
  | .wrap _, _, .wrap _ => ⟨_, _, rfl⟩
  | .data _, _, .data _ _ _ => ⟨_, _, _, rfl⟩
  | .prim, _, _ | .any, _, _ | .code _, _, _ | .fn _ _, _, _ | .fp _ _, _, _
  | .rm, _, _ | .truth, _, _ => trivial
theorem are_ofKinds {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → AreAll (ofKinds ks) vs
  | [], _, .tupleNil => trivial
  | _ :: _, _, .tupleCons h hr => ⟨is_ofKind h, are_ofKinds hr⟩
end

/-- The class of the component `i` of a tuple of components of the classes. -/
def nth : List ValClass → Int → Option ValClass
  | [], _ => none
  | c :: cs, i => if i = 1 then some c else nth cs (i - 1)

theorem nth_is : ∀ {cs : List ValClass} {vs : List Value} {i : Int} {c : ValClass},
    AreAll cs vs → nth cs i = some c → ∃ v, Inox.Semantics.nth vs i = .Ok v ∧ c.Is v
  | [], _, _, _, _, h => by simp [nth] at h
  | _ :: _, [], _, _, h, _ => h.elim
  | c :: cs, v :: vs, i, d, h, hn => by
    unfold nth at hn
    unfold Inox.Semantics.nth
    split at hn
    · next hi => cases hn; exact ⟨v, by simp [hi], h.1⟩
    · next hi => simpa [hi] using nth_is h.2 hn

/-- The class of the field `f` of a value of a constructor whose fields `fs` are of the classes. -/
def field : List Id → List ValClass → Id → Option ValClass
  | g :: gs, c :: cs, f => if g = f then some c else field gs cs f
  | _, _, _ => none

theorem field_is : ∀ {ps : List Param} {cs : List ValClass} {vs : List Value} {f : Id} {c : ValClass},
    AreAll cs vs → field (param_ids ps) cs f = some c → ∃ v, select_field ps vs f = .Ok v ∧ c.Is v
  | [], _, _, _, _, _, h => by simp [param_ids, field] at h
  | .Param _ _ :: _, [], _, _, _, _, h => by simp [param_ids, field] at h
  | .Param _ _ :: _, _ :: _, [], _, _, h, _ => h.elim
  | .Param g _ :: ps, c :: cs, v :: vs, f, d, h, hn => by
    simp only [param_ids, field] at hn
    unfold select_field
    split at hn
    · next hi => cases hn; exact ⟨v, by simp [hi], h.1⟩
    · next hi => simpa [hi] using field_is h.2 hn

theorem areAll_of {α : Type} {g : α → ValClass} : ∀ {as : List α} {vs : List Value},
    List.Forall₂ (fun a v => (g a).Is v) as vs → AreAll (as.map g) vs
  | [], [], .nil => trivial
  | _ :: _, _ :: _, .cons h hs => ⟨h, areAll_of hs⟩

/-! ### The operations on values of classes -/

/-- The classes of numbers. -/
def num : ValClass → Bool
  | .int | .real | .bv _ _ => true
  | _ => false

mutual
/-- The classes of values that the semantics compares, whatever they are. -/
def eqOk : ValClass → Bool
  | .any | .map _ _ | .adt | .data _ _ => false
  | .tuple cs => eqOks cs
  | .set c => eqOk c
  | _ => true
/-- `eqOk` of each class. -/
def eqOks : List ValClass → Bool
  | [] => true
  | c :: cs => eqOk c && eqOks cs
end

mutual
/-- The class of the values of a type without type parameters. -/
def ofTy : Ty → ValClass
  | .IntegerType => .int
  | .BooleanType => .bool
  | .RealType => .real
  | .StringType => .str
  | .CharType => .char
  | .UnitType => .unit
  | .BVType s w => .bv s w
  | .TupleType Ts => .tuple (ofTys Ts)
  | .SetType T => .set (ofTy T)
  | .MapType A B => .map (ofTy A) (ofTy B)
  | .RefinementType _ T _ => ofTy T
  | _ => .any
/-- `ofTy` of each type. -/
def ofTys : List Ty → List ValClass
  | [] => []
  | T :: Ts => ofTy T :: ofTys Ts
end

section Ops
variable {O : Oracle} {P : Program}

theorem real_is {n d : Int} (h : d ≠ 0) : ∃ v, Inox.Semantics.real n d = .Ok v ∧ ValClass.real.Is v :=
  ⟨_, Inox.Bridge.real_eq h, _, _, rfl, by simp⟩

/-- Sums, differences and products of numbers of a class are of the class. -/
theorem num_arith {c : ValClass} (hc : num c = true) {a b : Value} (ha : c.Is a) (hb : c.Is b) :
    (∃ v, arith_plus a b = .Ok v ∧ c.Is v) ∧ (∃ v, arith_minus a b = .Ok v ∧ c.Is v) ∧
      ∃ v, arith_times a b = .Ok v ∧ c.Is v := by
  cases c <;> simp only [num, Bool.false_eq_true] at hc
  · obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact ⟨⟨_, rfl, _, rfl⟩, ⟨_, rfl, _, rfl⟩, ⟨_, rfl, _, rfl⟩⟩
  · obtain ⟨n, d, rfl, hd⟩ := ha
    obtain ⟨m, e, rfl, he⟩ := hb
    exact ⟨real_is (Int.mul_ne_zero hd he), real_is (Int.mul_ne_zero hd he),
      real_is (Int.mul_ne_zero hd he)⟩
  · obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    refine ⟨⟨_, by simp only [arith_plus, same_bv, decide_true, Bool.and_self, ↓reduceDIte]; rfl, _, rfl⟩,
      ⟨_, by simp only [arith_minus, same_bv, decide_true, Bool.and_self, ↓reduceDIte]; rfl, _, rfl⟩,
      ⟨_, by simp only [arith_times, same_bv, decide_true, Bool.and_self, ↓reduceDIte]; rfl, _, rfl⟩⟩

theorem num_neg {c : ValClass} (hc : num c = true) {a : Value} (ha : c.Is a) :
    ∃ v, arith_neg a = .Ok v ∧ c.Is v := by
  cases c <;> simp only [num, Bool.false_eq_true] at hc
  · obtain ⟨i, rfl⟩ := ha
    exact ⟨_, rfl, _, rfl⟩
  · obtain ⟨n, d, rfl, hd⟩ := ha
    exact ⟨_, rfl, _, _, rfl, hd⟩
  · obtain ⟨x, rfl⟩ := ha
    exact ⟨_, rfl, _, rfl⟩

/-- Numbers of a class compare, and characters do. -/
theorem num_cmp {c : ValClass} (hc : num c = true ∨ c = .char) {a b : Value} (ha : c.Is a)
    (hb : c.Is b) : (∃ r, arith_lt a b = .Ok r) ∧ ∃ r, arith_le a b = .Ok r := by
  have lt : ∀ {a b : Value}, c.Is a → c.Is b → ∃ r, arith_lt a b = .Ok r := by
    intro a b ha hb
    cases c <;> simp only [num, Bool.false_eq_true, false_or, reduceCtorEq, or_false] at hc
    · obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      exact ⟨_, rfl⟩
    · obtain ⟨n, d, rfl, -⟩ := ha
      obtain ⟨m, e, rfl, -⟩ := hb
      exact ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      exact ⟨_, rfl⟩
    · obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨_, by simp only [arith_lt, same_bv, decide_true, Bool.and_self, ↓reduceDIte]; rfl⟩
  obtain ⟨r, hr⟩ := lt hb ha
  exact ⟨lt ha hb, _, by rw [arith_le, hr]⟩

theorem contains_ok (hO : O.Sound) {n : Int} {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ r, O.value_eq P n x v = .Ok r) → ∃ r, O.set_contains P n xs v = .Ok r
  | [], _ => ⟨_, by rw [hO.set_contains]⟩
  | x :: xs, h => by
    obtain ⟨r, hr⟩ := h x (.head _)
    obtain ⟨t, ht⟩ := contains_ok hO (xs := xs) fun y hy => h y (.tail _ hy)
    rw [hO.set_contains]
    simp only [hr, ht]
    split <;> exact ⟨_, rfl⟩

theorem subset_ok (hO : O.Sound) {n : Int} {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, ∃ r, O.value_eq P n y x = .Ok r) → ∃ r, O.subset P n xs ys = .Ok r
  | [], _ => ⟨_, by rw [hO.subset]⟩
  | x :: xs, h => by
    obtain ⟨r, hr⟩ := contains_ok hO (h x (.head _))
    obtain ⟨t, ht⟩ := subset_ok hO (xs := xs) fun y hy => h y (.tail _ hy)
    rw [hO.subset]
    simp only [hr, ht]
    split <;> exact ⟨_, rfl⟩

mutual
/-- The semantics compares the values of a class of `eqOk`. -/
theorem eqOk_val (hO : O.Sound) (n : Int) : ∀ {c : ValClass}, eqOk c = true → ∀ {a b : Value},
    c.Is a → c.Is b → ∃ r, O.value_eq P n a b = .Ok r
  | .int, _, _, _, ⟨_, ha⟩, ⟨_, hb⟩ | .bool, _, _, _, ⟨_, ha⟩, ⟨_, hb⟩
  | .str, _, _, _, ⟨_, ha⟩, ⟨_, hb⟩ | .char, _, _, _, ⟨_, ha⟩, ⟨_, hb⟩
  | .bv _ _, _, _, _, ⟨_, ha⟩, ⟨_, hb⟩ => by
    subst ha hb; exact ⟨_, by rw [hO.value_eq]⟩
  | .real, _, _, _, ⟨_, _, ha, _⟩, ⟨_, _, hb, _⟩ | .gen, _, _, _, ⟨_, _, ha⟩, ⟨_, _, hb⟩ => by
    subst ha hb; exact ⟨_, by rw [hO.value_eq]⟩
  | .unit, _, _, _, ha, hb => by
    cases ha; cases hb; exact ⟨_, by rw [hO.value_eq]⟩
  | .tuple cs, h, _, _, ⟨xs, ha, hxs⟩, ⟨ys, hb, hys⟩ => by
    subst ha hb
    obtain ⟨r, hr⟩ := eqOks_vals hO n (cs := cs) (by simpa only [eqOk] using h) hxs hys
    exact ⟨r, by rw [hO.value_eq]; exact hr⟩
  | .set c, h, _, _, ⟨_, xs, ha, hxs⟩, ⟨_, ys, hb, hys⟩ => by
    subst ha hb
    have ih : ∀ {a b : Value}, c.Is a → c.Is b → ∃ r, O.value_eq P n a b = .Ok r :=
      eqOk_val hO n (c := c) (by simpa only [eqOk] using h)
    obtain ⟨r, hr⟩ := subset_ok hO (P := P) (n := n) (xs := xs) (ys := ys)
      fun x hx y hy => ih (hys y hy) (hxs x hx)
    obtain ⟨t, ht⟩ := subset_ok hO (P := P) (n := n) (xs := ys) (ys := xs)
      fun x hx y hy => ih (hxs y hy) (hys x hx)
    rw [hO.value_eq]
    simp only [hr, ht]
    split <;> exact ⟨_, rfl⟩
theorem eqOks_vals (hO : O.Sound) (n : Int) : ∀ {cs : List ValClass}, eqOks cs = true →
    ∀ {xs ys : List Value}, AreAll cs xs → AreAll cs ys → ∃ r, O.values_eq P n xs ys = .Ok r
  | [], _, [], [], _, _ => ⟨_, by rw [hO.values_eq]⟩
  | c :: cs, h, x :: xs, y :: ys, hx, hy => by
    simp only [eqOks, Bool.and_eq_true] at h
    obtain ⟨r, hr⟩ := eqOk_val hO n h.1 hx.1 hy.1
    obtain ⟨t, ht⟩ := eqOks_vals hO n h.2 hx.2 hy.2
    rw [hO.values_eq]
    simp only [hr, ht]
    split <;> exact ⟨_, rfl⟩
end

section Collections
variable (hO : O.Sound) {n : Int} {c : ValClass} (hc : eqOk c = true)
include hO hc

theorem insert_is {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, c.Is x) (hv : c.Is v) :
    ∃ ys, set_insert O P n xs v = .Ok ys ∧ ∀ y ∈ ys, c.Is y := by
  have hi : ∀ y ∈ v :: xs, c.Is y := List.forall_mem_cons.mpr ⟨hv, hx⟩
  unfold set_insert
  split
  · exact ⟨_, rfl, hi⟩
  · obtain ⟨r, hr⟩ := contains_ok hO (P := P) (n := n) (v := v) (xs := without_functions xs)
      fun x hm => eqOk_val hO n hc (hx x (mem_without_functions.mp hm).1) hv
    simp only [hr]
    split
    · exact ⟨_, rfl, hx⟩
    · exact ⟨_, rfl, hi⟩

theorem insert_all_is : ∀ {vs xs : List Value}, (∀ x ∈ xs, c.Is x) → (∀ v ∈ vs, c.Is v) →
    ∃ ys, set_insert_all O P n xs vs = .Ok ys ∧ ∀ y ∈ ys, c.Is y
  | [], xs, hx, _ => ⟨xs, by rw [set_insert_all], hx⟩
  | v :: vs, xs, hx, hv => by
    obtain ⟨ys, hys, hy⟩ := insert_is hO hc (P := P) (n := n) hx (hv v (.head _))
    obtain ⟨zs, hzs, hz⟩ := insert_all_is (vs := vs) hy fun w hw => hv w (.tail _ hw)
    exact ⟨zs, by rw [set_insert_all, hys]; exact hzs, hz⟩

theorem filter_is {keep : Bool} {ys : List Value} (hy : ∀ y ∈ ys, c.Is y) : ∀ {xs : List Value},
    (∀ x ∈ xs, c.Is x) → ∃ zs, set_filter O P n xs ys keep = .Ok zs ∧ ∀ z ∈ zs, c.Is z
  | [], _ => ⟨[], by rw [set_filter], fun _ h => by cases h⟩
  | x :: xs, hx => by
    obtain ⟨r, hr⟩ := contains_ok hO (P := P) (n := n) (v := x) (xs := ys)
      fun y hm => eqOk_val hO n hc (hy y hm) (hx x (.head _))
    obtain ⟨zs, hzs, hz⟩ := filter_is (keep := keep) hy (xs := xs) fun w hw => hx w (.tail _ hw)
    rw [set_filter]
    simp only [hr, hzs]
    split
    · exact ⟨_, rfl, List.forall_mem_cons.mpr ⟨hx x (.head _), hz⟩⟩
    · exact ⟨_, rfl, hz⟩

/-- The entries of a map of keys of the class `c` and values of the class `d`. -/
def Entries (c d : ValClass) (xs : List MapEntry) : Prop :=
  ∀ a b, MapEntry.MapEntry a b ∈ xs → c.Is a ∧ d.Is b

omit hO hc in
theorem entries_cons {d : ValClass} {a b : Value} {xs : List MapEntry} :
    Entries c d (.MapEntry a b :: xs) ↔ (c.Is a ∧ d.Is b) ∧ Entries c d xs := by
  constructor
  · exact fun h => ⟨h a b (.head _), fun x y hm => h x y (.tail _ hm)⟩
  · rintro ⟨h, hr⟩ x y hm
    cases hm with
    | head => exact h
    | tail _ hm => exact hr x y hm

theorem put_is {d : ValClass} {k v : Value} (hk : c.Is k) (hv : d.Is v) {xs : List MapEntry}
    (hx : Entries c d xs) : ∃ ys, map_put O P n xs k v = .Ok ys ∧ Entries c d ys := by
  have rem : ∀ {xs : List MapEntry}, Entries c d xs →
      ∃ ys, map_remove O P n xs k = .Ok ys ∧ Entries c d ys := by
    intro xs
    induction xs with
    | nil => exact fun h => ⟨_, by rw [map_remove], h⟩
    | cons e xs ih =>
      obtain ⟨x, w⟩ := e
      intro h
      obtain ⟨h1, h2⟩ := entries_cons.mp h
      obtain ⟨r, hr⟩ := eqOk_val hO (P := P) n hc h1.1 hk
      obtain ⟨ys, hys, hy⟩ := ih h2
      rw [map_remove]
      simp only [hr, hys]
      split
      · exact ⟨_, rfl, hy⟩
      · exact ⟨_, rfl, entries_cons.mpr ⟨h1, hy⟩⟩
  obtain ⟨ys, hys, hy⟩ := rem hx
  exact ⟨_, by rw [map_put, hys], entries_cons.mpr ⟨⟨hk, hv⟩, hy⟩⟩

theorem get_is {d : ValClass} {k e : Value} (hk : c.Is k) (he : d.Is e) : ∀ {xs : List MapEntry},
    Entries c d xs → ∃ v, O.map_get P n xs k e = .Ok v ∧ d.Is v
  | [], _ => ⟨e, by rw [hO.map_get], he⟩
  | .MapEntry x w :: xs, h => by
    obtain ⟨h1, h2⟩ := entries_cons.mp h
    obtain ⟨r, hr⟩ := eqOk_val hO (P := P) n hc h1.1 hk
    obtain ⟨v, hv, hd⟩ := get_is hk he h2
    rw [hO.map_get]
    simp only [hr, hv]
    split
    · exact ⟨_, rfl, h1.2⟩
    · exact ⟨_, rfl, hd⟩

end Collections
end Ops

end ValClass

/-- `r` of the classes of two operands, where they are the same class, which `ok` accepts. -/
def sameClass (ok : ValClass → Bool) (r : ValClass → ValClass) (a b : Option ValClass) :
    Option ValClass :=
  match a, b with
  | some c, some d => if c = d ∧ ok c = true then some (r c) else none
  | _, _ => none

/-- `r` of a class of elements that the semantics compares, where the set `s` has such elements. -/
def setClass (r : ValClass → ValClass) (e s : Option ValClass) : Option ValClass :=
  match e, s with
  | some c, some (.set d) => if c = d ∧ c.eqOk = true then some (r c) else none
  | _, _ => none

/-- The class of the values of a map, where its keys are compared and `k` is of their class. -/
def mapClass (m k : Option ValClass) : Option (ValClass × ValClass) :=
  match m, k with
  | some (.map c d), some c' => if c' = c ∧ c.eqOk = true then some (c, d) else none
  | _, _ => none

/-- The class of the value that the expression `e` has wherever the variables of `Γ` have values of
their classes, where `F` gives the parameters and the bodies of functions and `K` the fields of
constructors of datatypes without invariants, in at most `n` steps of the check, if the check finds
that it has one. -/
def classOf (F : Id → Option (List Id × Expr)) (K : Id → Option (List Id)) : Nat → List (Id × ValClass) → Expr →
    Option ValClass
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .Variable x => Γ.lookup x
    | .IntegerLiteral _ => some .int
    | .BooleanLiteral _ => some .bool
    | .Lambda _ _ => some .any
    | .StringLiteral _ => some .str
    | .CharLiteral _ => some .char
    | .UnitLiteral => some .unit
    | .BVLiteral s w _ => some (.bv s w)
    | .FractionLiteral _ d => if d = 0 then none else some .real
    | .Let x a b => (classOf F K n Γ a).bind fun c => classOf F K n ((x, c) :: Γ) b
    | .Plus a b | .Minus a b | .Times a b =>
      sameClass ValClass.num id (classOf F K n Γ a) (classOf F K n Γ b)
    | .UMinus a => (classOf F K n Γ a).filter ValClass.num
    | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
      sameClass (fun c => c.num || decide (c = .char)) (fun _ => .bool) (classOf F K n Γ a)
        (classOf F K n Γ b)
    | .Equals a b => sameClass ValClass.eqOk (fun _ => .bool) (classOf F K n Γ a) (classOf F K n Γ b)
    | .Not a => if classOf F K n Γ a = some .bool then some .bool else none
    | .And es | .Or es =>
      if es.all (fun e => decide (classOf F K n Γ e = some .bool)) then some .bool else none
    | .IfExpr c a b =>
      if classOf F K n Γ c = some .bool then
        (classOf F K n Γ a).bind fun k => (classOf F K n Γ b).map fun k' => if k = k' then k else .any
      else none
    | .StringConcat a b =>
      if classOf F K n Γ a = some .str ∧ classOf F K n Γ b = some .str then some .str else none
    | .StringLength a => if classOf F K n Γ a = some .str then some .int else none
    | .SubString a b c =>
      if classOf F K n Γ a = some .str ∧ classOf F K n Γ b = some .int ∧ classOf F K n Γ c = some .int then
        some .str else none
    | .Tuple es =>
      if es.all (fun e => (classOf F K n Γ e).isSome) then
        some (.tuple (es.map fun e => (classOf F K n Γ e).getD .any))
      else none
    | .TupleSelect a i => match classOf F K n Γ a with
      | some (.tuple cs) => ValClass.nth cs i
      | _ => none
    | .FiniteSet es T =>
      if (ValClass.ofTy T).eqOk = true ∧
          es.all (fun e => decide (classOf F K n Γ e = some (ValClass.ofTy T))) = true then
        some (.set (ValClass.ofTy T)) else none
    | .SetAdd s e => setClass .set (classOf F K n Γ e) (classOf F K n Γ s)
    | .ElementOfSet e s => setClass (fun _ => .bool) (classOf F K n Γ e) (classOf F K n Γ s)
    | .SubsetOf a b => sameClass (fun | .set c => c.eqOk | _ => false) (fun _ => .bool)
        (classOf F K n Γ a) (classOf F K n Γ b)
    | .SetUnion a b | .SetIntersection a b | .SetDifference a b =>
      sameClass (fun | .set c => c.eqOk | _ => false) id (classOf F K n Γ a) (classOf F K n Γ b)
    | .FiniteMap [] d A _ => (classOf F K n Γ d).map (.map (ValClass.ofTy A))
    | .MapApply m k => (mapClass (classOf F K n Γ m) (classOf F K n Γ k)).map Prod.snd
    | .MapUpdated m k v => (mapClass (classOf F K n Γ m) (classOf F K n Γ k)).bind fun p =>
        if classOf F K n Γ v = some p.2 then some (.map p.1 p.2) else none
    | .ADT c _ es =>
      if (K c).isSome ∧ es.all (fun e => (classOf F K n Γ e).isSome) then
        some (.data c (es.map fun e => (classOf F K n Γ e).getD .any))
      else none
    | .IsConstructor a _ => match classOf F K n Γ a with
      | some .adt | some (.data _ _) => some .bool
      | _ => none
    | .ADTSelector a f => match classOf F K n Γ a with
      | some (.data c cs) => (K c).bind fun fs => ValClass.field fs cs f
      | _ => none
    | .FunctionInvocation f _ es => match F f with
      | some (ps, b) =>
        if es.all (fun e => (classOf F K n Γ e).isSome) ∧ ps.length = es.length then
          classOf F K n (ps.zip (es.map fun e => (classOf F K n Γ e).getD .any)) b
        else none
      | none => none
    | _ => none

variable {G : Graph} {O : Oracle} {P : Program}

/-- The variables of `Γ` have values of their classes. -/
def ClassEnv (Γ : List (Id × ValClass)) (env : Env) : Prop :=
  ∀ x c, Γ.lookup x = some c → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ c.Is v

/-- The expression has a value of the class `c`, with some fuel. -/
def HasClass (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) (c : ValClass) : Prop :=
  ∃ n v, feval G O P n env e = .Ok v ∧ c.Is v

theorem feval_list_le (hO : O.Sound) {n m : Int} (h : n ≤ m) {es : List Expr} {env : Env}
    {vs : List Value} (hvs : feval_list G O P n env es = .Ok vs) :
    feval_list G O P m env es = .Ok vs :=
  eval_tuple_inv ((feval_mono_all hO h (.Tuple es) env).ok (by rw [fevalA, hvs]))

theorem hasClass_both (hO : O.Sound) {env : Env} {a b : Expr} {c d : ValClass}
    (ha : HasClass G O P env a c) (hb : HasClass G O P env b d) :
    ∃ n va vb, feval G O P n env a = .Ok va ∧ c.Is va ∧ feval G O P n env b = .Ok vb ∧ d.Is vb := by
  obtain ⟨n, va, h1, h2⟩ := ha
  obtain ⟨m, vb, h3, h4⟩ := hb
  exact ⟨max n m, va, vb, (feval_mono_all hO (Int.le_max_left n m) a env).ok h1, h2,
    (feval_mono_all hO (Int.le_max_right n m) b env).ok h3, h4⟩

/-- Expressions that have values have them with the same fuel. -/
theorem hasClass_list (hO : O.Sound) {env : Env} {g : Expr → ValClass} : ∀ {es : List Expr},
    (∀ e ∈ es, HasClass G O P env e (g e)) →
      ∃ n vs, feval_list G O P n env es = .Ok vs ∧ List.Forall₂ (fun e v => (g e).Is v) es vs
  | [], _ => ⟨0, [], by rw [feval_listA], .nil⟩
  | e :: es, h => by
    obtain ⟨n, v, hv, hc⟩ := h e (.head _)
    obtain ⟨m, vs, hvs, hl⟩ := hasClass_list hO fun e' he' => h e' (.tail _ he')
    refine ⟨max n m, v :: vs, ?_, .cons hc hl⟩
    rw [feval_listA, (feval_mono_all hO (Int.le_max_left n m) e env).ok hv,
      feval_list_le hO (Int.le_max_right n m) hvs]

/-- Parameters bound to values of classes. -/
theorem classEnv_bind {g : Expr → ValClass} : ∀ {ps : List Id} {es : List Expr} {vs : List Value},
    List.Forall₂ (fun e v => (g e).Is v) es vs → ps.length = es.length →
      ∃ bs, bind_all ps vs = .Ok bs ∧ ClassEnv (ps.zip (es.map g)) (.Env [] bs)
  | [], _, _, .nil, _ => ⟨[], by simp [bind_all], fun _ _ h => by simp at h⟩
  | p :: ps, e :: es, v :: vs, .cons h hs, hl => by
    obtain ⟨bs, hbs, hE⟩ := classEnv_bind (ps := ps) hs (by simpa using hl)
    refine ⟨.Binding p v :: bs, by simp [bind_all, hbs], fun x c hx => ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at hx
    simp only [env_vars, lookup_var]
    by_cases hxp : x = p
    · subst hxp
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      exact ⟨v, by simp, hx ▸ h⟩
    · rw [beq_false_of_ne hxp] at hx
      obtain ⟨w, hw, hc⟩ := hE x c hx
      exact ⟨w, by simp only [env_vars] at hw; simp [hxp, hw], hc⟩

theorem feval_bool_ok {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval G O P n env e = .Ok (.BoolV b)) : feval_bool G O P n env e = .Ok b := by
  rw [feval_boolA, h]

/-- Conjunctions and disjunctions of Booleans have values. -/
theorem hasClass_junction (hO : O.Sound) {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, HasClass G O P env e .bool) →
      HasClass G O P env (.And es) .bool ∧ HasClass G O P env (.Or es) .bool
  | [], _ => ⟨⟨0, _, by rw [fevalA, feval_andA], ⟨true, rfl⟩⟩, ⟨0, _, by rw [fevalA, feval_orA], ⟨false, rfl⟩⟩⟩
  | e :: es, h => by
    obtain ⟨h1, h2⟩ := hasClass_junction hO fun e' he' => h e' (.tail _ he')
    constructor
    · obtain ⟨n, _, _, ha, ⟨a, rfl⟩, hb, ⟨b, rfl⟩⟩ := hasClass_both hO (h e (.head _)) h1
      rw [fevalA] at hb
      refine ⟨n, .BoolV (a && b), ?_, _, rfl⟩
      rw [fevalA, feval_andA, feval_bool_ok ha]
      cases a
      · simp
      · simpa using hb
    · obtain ⟨n, _, _, ha, ⟨a, rfl⟩, hb, ⟨b, rfl⟩⟩ := hasClass_both hO (h e (.head _)) h2
      rw [fevalA] at hb
      refine ⟨n, .BoolV (a || b), ?_, _, rfl⟩
      rw [fevalA, feval_orA, feval_bool_ok ha]
      cases a
      · simpa using hb
      · simp

theorem eq_some_getD {α : Type} {o : Option α} {d : α} (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o
  · cases h
  · rfl

theorem sameClass_spec {ok : ValClass → Bool} {r : ValClass → ValClass} {a b : Option ValClass}
    {c : ValClass} (h : sameClass ok r a b = some c) :
    ∃ d, a = some d ∧ b = some d ∧ ok d = true ∧ c = r d := by
  unfold sameClass at h
  split at h
  · split at h
    · next hc => cases h; exact ⟨_, rfl, hc.1 ▸ rfl, hc.2, rfl⟩
    · cases h
  · cases h

theorem setClass_spec {r : ValClass → ValClass} {e s : Option ValClass}
    {c : ValClass} (h : setClass r e s = some c) :
    ∃ d, e = some d ∧ s = some (.set d) ∧ d.eqOk = true ∧ c = r d := by
  unfold setClass at h
  split at h
  · split at h
    · next hc => cases h; exact ⟨_, rfl, hc.1 ▸ rfl, hc.2, rfl⟩
    · cases h
  · cases h

theorem mapClass_spec {m k : Option ValClass} {c d : ValClass} (h : mapClass m k = some (c, d)) :
    m = some (.map c d) ∧ k = some c ∧ c.eqOk = true := by
  unfold mapClass at h
  split at h
  · split at h
    · next hc => cases h; exact ⟨rfl, congrArg some hc.1, hc.2⟩
    · cases h
  · cases h

theorem setOk_spec {c : ValClass}
    (h : (match c with | .set d => d.eqOk | _ => false) = true) : ∃ d, c = .set d ∧ d.eqOk = true := by
  cases c <;> first | cases h | exact ⟨_, rfl, h⟩

/-- The functions that `F` gives, with their parameters and bodies, are those of `P`, of any type
parameters, which the graph `G` doesn't answer. -/
def DefinesAny (G : Graph) (P : Program) (F : Id → Option (List Id × Expr)) : Prop :=
  ∀ f ps b, F f = some (ps, b) → G f = none ∧ match P with
    | .Program fs _ _ _ _ _ => ∃ f0 tparams Ts U, lookup_fun fs f = .Ok (.FunDef f0 tparams ps Ts U b)

/-- The constructors that `K` gives, with their fields, are those of `P`, of datatypes without
invariants. -/
def HasCtors (P : Program) (K : Id → Option (List Id)) : Prop :=
  ∀ c fs, K c = some fs → match P with
    | .Program _ cs ss _ _ _ => ∃ c0 s ps s0 Ts eq, lookup_ctor cs c = .Ok (.Constructor c0 s ps) ∧
        lookup_sort ss s = .Ok (.Sort s0 Ts none eq) ∧ fs = param_ids ps

/-- A call has a value of the class that its body has values of, whatever the types of the type parameters. -/
theorem call_of_class (hO : O.Sound) {F : Id → Option (List Id × Expr)} (hF : DefinesAny G P F)
    {f : Id} {ps : List Id} {b : Expr} (hf : F f = some (ps, b)) {vs : List Value}
    {bs : List Binding} (hbs : bind_all ps vs = .Ok bs) {c : ValClass}
    (hv : ∀ tys, HasClass G O P (.Env tys bs) b c) (n : Int) (tps : List Ty)
    (tenv : List TypeBinding) : ∃ m v, n ≤ m ∧ fcall G O P m f tps tenv vs = .Ok v ∧ c.Is v := by
  obtain ⟨hG, hl⟩ := hF f ps b hf
  cases P with
  | Program fs _ _ _ _ _ =>
  obtain ⟨f0, tparams, Ts, U, hl⟩ := hl
  obtain ⟨k, v, hv, hc⟩ := hv (bind_types tparams tps tenv)
  refine ⟨max (max k n) 0 + 1, v, by omega, ?_, hc⟩
  rw [fcallA, dite_eq_right (by omega)]
  simp only [hG, hl, hbs]
  exact (feval_mono_all hO (by omega) b _).ok hv

/-- An expression that `classOf` accepts has a value of its class wherever its variables have ones
of theirs. -/
theorem classOf_val [G.Reads] (hO : O.Sound) {F : Id → Option (List Id × Expr)} (hF : DefinesAny G P F)
    {K : Id → Option (List Id)} (hK : HasCtors P K) :
    ∀ {n : Nat} {Γ : List (Id × ValClass)} {e : Expr} {c : ValClass}, classOf F K n Γ e = some c →
      ∀ {env : Env}, ClassEnv Γ env → HasClass G O P env e c
  | 0, _, _, _, h, _, _ => by simp [classOf] at h
  | n + 1, Γ, e, c, h, env, hE => by
    have ih : ∀ {Γ : List (Id × ValClass)} {e : Expr} {c : ValClass}, classOf F K n Γ e = some c →
      ∀ {env : Env}, ClassEnv Γ env → HasClass G O P env e c := fun h _ hE => classOf_val hO hF hK h hE
    have both : ∀ {a b : Expr} {ok : ValClass → Bool} {r : ValClass → ValClass} {c : ValClass},
        sameClass ok r (classOf F K n Γ a) (classOf F K n Γ b) = some c →
        ∃ d m va vb, ok d = true ∧ c = r d ∧ feval G O P m env a = .Ok va ∧ d.Is va ∧
          feval G O P m env b = .Ok vb ∧ d.Is vb := by
      intro a b ok r c h
      obtain ⟨d, ha, hb, hd, hc⟩ := sameClass_spec h
      obtain ⟨m, va, vb, h1, h2, h3, h4⟩ := hasClass_both hO (ih ha hE) (ih hb hE)
      exact ⟨d, m, va, vb, hd, hc, h1, h2, h3, h4⟩
    have cmp : ∀ {d : ValClass}, (d.num || decide (d = .char)) = true → d.num = true ∨ d = .char := by
      intro d h
      simpa using h
    unfold classOf at h
    split at h
    · obtain ⟨v, hv, hc⟩ := hE _ _ h
      exact ⟨0, v, by rw [fevalA]; exact hv, hc⟩
    · cases h; exact ⟨0, _, by rw [fevalA], _, rfl⟩
    · cases h; exact ⟨0, _, by rw [fevalA], _, rfl⟩
    · cases h; exact ⟨0, _, by rw [fevalA], trivial⟩
    · cases h; exact ⟨0, _, by rw [fevalA], _, rfl⟩
    · cases h; exact ⟨0, _, by rw [fevalA], _, rfl⟩
    · cases h; exact ⟨0, _, by rw [fevalA], rfl⟩
    · cases h; exact ⟨0, _, by rw [fevalA], _, rfl⟩
    · split at h
      · cases h
      · next hd =>
        cases h
        obtain ⟨v, hv, hc⟩ := ValClass.real_is hd
        exact ⟨0, v, by rw [fevalA]; exact hv, hc⟩
    · next x a b =>
      obtain ⟨ca, ha, hb⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n1, va, h1, hca⟩ := ih ha hE
      obtain ⟨n2, vb, h2, hcb⟩ := ih hb (env := env_bind env x va) fun y d hy => by
        cases env
        simp only [env_bind, env_vars, lookup_var]
        simp only [List.lookup_cons] at hy
        by_cases hyx : y = x
        · subst hyx
          simp only [beq_self_eq_true, Option.some.injEq] at hy
          exact ⟨va, by simp, hy ▸ hca⟩
        · rw [beq_false_of_ne hyx] at hy
          obtain ⟨w, hw, hc⟩ := hE y d hy
          exact ⟨w, by simp only [env_vars] at hw; simp [hyx, hw], hc⟩
      refine ⟨max n1 n2, vb, ?_, hcb⟩
      rw [fevalA, (feval_mono_all hO (Int.le_max_left n1 n2) a env).ok h1]
      exact (feval_mono_all hO (Int.le_max_right n1 n2) b _).ok h2
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨⟨v, hv, hc⟩, -, -⟩ := ValClass.num_arith hd h2 h4
      exact ⟨m, v, by rw [fevalA, h1, h3]; exact hv, hc⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨-, ⟨v, hv, hc⟩, -⟩ := ValClass.num_arith hd h2 h4
      exact ⟨m, v, by rw [fevalA, h1, h3]; exact hv, hc⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨-, -, ⟨v, hv, hc⟩⟩ := ValClass.num_arith hd h2 h4
      exact ⟨m, v, by rw [fevalA, h1, h3]; exact hv, hc⟩
    · obtain ⟨h, hd⟩ := Option.filter_eq_some_iff.mp h
      obtain ⟨m, va, h1, h2⟩ := ih h hE
      obtain ⟨v, hv, hc⟩ := ValClass.num_neg hd h2
      exact ⟨m, v, by rw [fevalA, h1]; exact hv, hc⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨⟨r, hr⟩, -⟩ := ValClass.num_cmp (cmp hd) h2 h4
      exact ⟨m, _, by rw [fevalA, h1, h3]; simp only [hr]; rfl, _, rfl⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨⟨r, hr⟩, -⟩ := ValClass.num_cmp (cmp hd) h4 h2
      exact ⟨m, _, by rw [fevalA, h1, h3]; simp only [hr]; rfl, _, rfl⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨-, r, hr⟩ := ValClass.num_cmp (cmp hd) h2 h4
      exact ⟨m, _, by rw [fevalA, h1, h3]; simp only [hr]; rfl, _, rfl⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨-, r, hr⟩ := ValClass.num_cmp (cmp hd) h4 h2
      exact ⟨m, _, by rw [fevalA, h1, h3]; simp only [hr]; rfl, _, rfl⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨r, hr⟩ := ValClass.eqOk_val hO (P := P) m hd h2 h4
      exact ⟨m, _, by rw [fevalA, h1, h3]; simp only [hr]; rfl, _, rfl⟩
    · split at h
      · next hc =>
        cases h
        obtain ⟨m, _, ha, ⟨i, rfl⟩⟩ := ih hc hE
        exact ⟨m, _, by rw [fevalA, feval_bool_ok ha], _, rfl⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        exact (hasClass_junction hO fun e he =>
          ih (of_decide_eq_true (List.all_eq_true.mp hc e he)) hE).1
      · cases h
    · split at h
      · next hc =>
        cases h
        exact (hasClass_junction hO fun e he =>
          ih (of_decide_eq_true (List.all_eq_true.mp hc e he)) hE).2
      · cases h
    · next q a b =>
      split at h
      swap
      · cases h
      next hc =>
      obtain ⟨ka, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨kb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨m0, _, hq, ⟨t, rfl⟩⟩ := ih hc hE
      obtain ⟨m, va, vb, h1, h2, h3, h4⟩ := hasClass_both hO (ih ha hE) (ih hb hE)
      have hq := feval_bool_ok ((feval_mono_all hO (Int.le_max_left m0 m) q env).ok hq)
      have h1 := (feval_mono_all hO (Int.le_max_right m0 m) a env).ok h1
      have h3 := (feval_mono_all hO (Int.le_max_right m0 m) b env).ok h3
      cases t
      · refine ⟨max m0 m, vb, by rw [fevalA, hq]; simpa using h3, ?_⟩
        split
        · next hk => exact hk ▸ h4
        · trivial
      · refine ⟨max m0 m, va, by rw [fevalA, hq]; simpa using h1, ?_⟩
        split
        · exact h2
        · trivial
    · split at h
      swap
      · cases h
      next hc =>
      cases h
      obtain ⟨m, _, _, h1, ⟨x, rfl⟩, h2, ⟨y, rfl⟩⟩ := hasClass_both hO (ih hc.1 hE) (ih hc.2 hE)
      exact ⟨m, _, by rw [fevalA, feval_stringA, feval_stringA, h1, h2], _, rfl⟩
    · split at h
      swap
      · cases h
      next hc =>
      cases h
      obtain ⟨m, _, h1, ⟨x, rfl⟩⟩ := ih hc hE
      exact ⟨m, _, by rw [fevalA, feval_stringA, h1], _, rfl⟩
    · next a b c =>
      split at h
      swap
      · cases h
      next hc =>
      cases h
      obtain ⟨m0, _, h0, ⟨x, rfl⟩⟩ := ih hc.1 hE
      obtain ⟨m, _, _, h1, ⟨i, rfl⟩, h2, ⟨j, rfl⟩⟩ := hasClass_both hO (ih hc.2.1 hE) (ih hc.2.2 hE)
      have h0 := (feval_mono_all hO (Int.le_max_left m0 m) a env).ok h0
      have h1 := (feval_mono_all hO (Int.le_max_right m0 m) b env).ok h1
      have h2 := (feval_mono_all hO (Int.le_max_right m0 m) c env).ok h2
      by_cases hij : i < 0 ∨ j ≤ i
      · exact ⟨max m0 m, .StringV [], by
          rw [fevalA, feval_stringA, feval_intA, feval_intA, h0, h1, h2]; simp [hij], _, rfl⟩
      · exact ⟨max m0 m, .StringV (take (j - i) (drop i x)), by
          rw [fevalA, feval_stringA, feval_intA, feval_intA, h0, h1, h2]; simp [hij], _, rfl⟩
    · split at h
      swap
      · cases h
      next hc =>
      cases h
      obtain ⟨m, vs, hvs, hcs⟩ := hasClass_list hO (g := fun e => (classOf F K n Γ e).getD .any)
        fun e he => ih (eq_some_getD (List.all_eq_true.mp hc e he)) hE
      exact ⟨m, _, by rw [fevalA, hvs], vs, rfl, ValClass.areAll_of hcs⟩
    · next a i =>
      split at h
      swap
      · cases h
      next cs hc =>
      obtain ⟨m, _, hv, vs, rfl, hcs⟩ := ih hc hE
      obtain ⟨v, hn, hcv⟩ := ValClass.nth_is hcs h
      exact ⟨m, v, by rw [fevalA, hv]; exact hn, hcv⟩
    · next es T =>
      split at h
      swap
      · cases h
      next hc =>
      cases h
      obtain ⟨m, vs, hvs, hcs⟩ := hasClass_list hO (g := fun _ => ValClass.ofTy T)
        fun e he => ih (of_decide_eq_true (List.all_eq_true.mp hc.2 e he)) hE
      have hv : ∀ v ∈ vs, (ValClass.ofTy T).Is v := by
        clear hvs hc
        induction hcs with
        | nil => exact fun _ h => by cases h
        | cons h _ ih => exact List.forall_mem_cons.mpr ⟨h, ih⟩
      obtain ⟨ys, hys, hy⟩ := ValClass.insert_all_is hO hc.1 (P := P) (n := m) (xs := [])
        (fun _ h => by cases h) hv
      exact ⟨m, _, by rw [fevalA, hvs]; simp only [hys]; rfl, _, ys, rfl, hy⟩
    · obtain ⟨d, he, hs, hd, rfl⟩ := setClass_spec h
      obtain ⟨m, v, _, h1, h2, h3, ⟨A, xs, rfl, h4⟩⟩ := hasClass_both hO (ih he hE) (ih hs hE)
      obtain ⟨ys, hys, hy⟩ := ValClass.insert_is hO hd (P := P) (n := m) h4 h2
      exact ⟨m, .SetV A ys, by rw [fevalA, feval_setA, h3, h1]; simp [set_elems, set_with, hys],
        A, ys, rfl, hy⟩
    · obtain ⟨d, he, hs, hd, rfl⟩ := setClass_spec h
      obtain ⟨m, v, _, h1, h2, h3, ⟨A, xs, rfl, h4⟩⟩ := hasClass_both hO (ih he hE) (ih hs hE)
      obtain ⟨r, hr⟩ := ValClass.contains_ok hO (P := P) (n := m) (v := v) (xs := xs)
        fun x hx => ValClass.eqOk_val hO m hd (h4 x hx) h2
      exact ⟨m, .BoolV r, by rw [fevalA, feval_setA, h1, h3]; simp [set_elems, hr], _, rfl⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨c, rfl, hc⟩ := setOk_spec hd
      obtain ⟨A, xs, rfl, hx⟩ := h2
      obtain ⟨B, ys, rfl, hy⟩ := h4
      obtain ⟨r, hr⟩ := ValClass.subset_ok hO (P := P) (n := m) (xs := xs) (ys := ys)
        fun x h y h' => ValClass.eqOk_val hO m hc (hy y h') (hx x h)
      exact ⟨m, .BoolV r, by rw [fevalA, feval_setA, feval_setA, h1, h3]; simp [set_elems, hr], _, rfl⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨c, rfl, hc⟩ := setOk_spec hd
      obtain ⟨A, xs, rfl, hx⟩ := h2
      obtain ⟨B, ys, rfl, hy⟩ := h4
      obtain ⟨zs, hzs, hz⟩ := ValClass.insert_all_is hO hc (P := P) (n := m) hx hy
      exact ⟨m, .SetV A zs, by
        rw [fevalA, feval_setA, feval_setA, h1, h3]; simp [set_elems, set_with, hzs], A, zs, rfl, hz⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨c, rfl, hc⟩ := setOk_spec hd
      obtain ⟨A, xs, rfl, hx⟩ := h2
      obtain ⟨B, ys, rfl, hy⟩ := h4
      obtain ⟨zs, hzs, hz⟩ := ValClass.filter_is hO hc (P := P) (n := m) (keep := true) hy hx
      exact ⟨m, .SetV A zs, by
        rw [fevalA, feval_setA, feval_setA, h1, h3]; simp [set_elems, set_with, hzs], A, zs, rfl, hz⟩
    · obtain ⟨d, m, va, vb, hd, rfl, h1, h2, h3, h4⟩ := both h
      obtain ⟨c, rfl, hc⟩ := setOk_spec hd
      obtain ⟨A, xs, rfl, hx⟩ := h2
      obtain ⟨B, ys, rfl, hy⟩ := h4
      obtain ⟨zs, hzs, hz⟩ := ValClass.filter_is hO hc (P := P) (n := m) (keep := false) hy hx
      exact ⟨m, .SetV A zs, by
        rw [fevalA, feval_setA, feval_setA, h1, h3]; simp [set_elems, set_with, hzs], A, zs, rfl, hz⟩
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨m, v, hv, hc⟩ := ih hc hE
      exact ⟨m, _, by rw [fevalA, feval_map_entriesA]; simp only [hv]; rfl, _, _, [], v, rfl,
        ⟨fun _ _ h => (by cases h), hc⟩⟩
    · obtain ⟨⟨c, d⟩, hmk, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hm, hk, hc⟩ := mapClass_spec hmk
      obtain ⟨m, _, k, h1, ⟨A, B, xs, e, rfl, hx, he⟩, h3, h4⟩ := hasClass_both hO (ih hm hE) (ih hk hE)
      obtain ⟨v, hv, hd⟩ := ValClass.get_is hO hc (P := P) (n := m) h4 he hx
      exact ⟨m, v, by rw [fevalA, h1, h3]; exact hv, hd⟩
    · next a b v =>
      obtain ⟨⟨c, d⟩, hmk, h'⟩ := Option.bind_eq_some_iff.mp h
      split at h'
      swap
      · cases h'
      next hv =>
      cases h'
      obtain ⟨hm, hk, hc⟩ := mapClass_spec hmk
      obtain ⟨m0, w, h5, h6⟩ := ih hv hE
      obtain ⟨m, _, k, h1, ⟨A, B, xs, e, rfl, hx, he⟩, h3, h4⟩ := hasClass_both hO (ih hm hE) (ih hk hE)
      have h5 := (feval_mono_all hO (Int.le_max_left m0 m) v env).ok h5
      have h1 := (feval_mono_all hO (Int.le_max_right m0 m) a env).ok h1
      have h3 := (feval_mono_all hO (Int.le_max_right m0 m) b env).ok h3
      obtain ⟨ys, hys, hy⟩ := ValClass.put_is hO hc (P := P) (n := max m0 m) h4 h6 hx
      exact ⟨max m0 m, .MapV A B ys e, by rw [fevalA, h1, h3, h5]; simp only [hys], A, B, ys, e, rfl,
        hy, he⟩
    · next c' tps es =>
      split at h
      swap
      · cases h
      next hc =>
      cases h
      obtain ⟨m, vs, hvs, hcs⟩ := hasClass_list hO (g := fun e => (classOf F K n Γ e).getD .any)
        fun e he => ih (eq_some_getD (List.all_eq_true.mp hc.2 e he)) hE
      obtain ⟨fs, hf⟩ := Option.isSome_iff_exists.mp hc.1
      cases P with
      | Program =>
      obtain ⟨_, _, _, _, _, _, h1, h2, -⟩ := hK _ _ hf
      exact ⟨m, _, by rw [fevalA, hvs]; simp only [fconstructA, h1, h2]; rfl, _, vs, rfl,
        ValClass.areAll_of hcs⟩
    · next a d =>
      split at h
      · next hc =>
        cases h
        obtain ⟨m, _, hv, c', tps, vs, rfl⟩ := ih hc hE
        exact ⟨m, _, by rw [fevalA, hv], _, rfl⟩
      · next hc =>
        cases h
        obtain ⟨m, _, hv, tps, vs, rfl, -⟩ := ih hc hE
        exact ⟨m, _, by rw [fevalA, hv], _, rfl⟩
      · cases h
    · next a f =>
      split at h
      swap
      · cases h
      next c' cs hc =>
      obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m, _, hv, tps, vs, rfl, hcs⟩ := ih hc hE
      cases P with
      | Program =>
      obtain ⟨_, _, _, _, _, _, h1, -, rfl⟩ := hK _ _ hf
      obtain ⟨v, hs, hcv⟩ := ValClass.field_is hcs h
      exact ⟨m, v, by rw [fevalA, hv]; simp only [Graph.Reads.sel, h1]; exact hs, hcv⟩
    · next f tps es =>
      split at h
      swap
      · cases h
      next ps b hf =>
      split at h
      swap
      · cases h
      next hc =>
      obtain ⟨m, vs, hvs, hcs⟩ := hasClass_list hO (g := fun e => (classOf F K n Γ e).getD .any)
        fun e he => ih (eq_some_getD (List.all_eq_true.mp hc.1 e he)) hE
      obtain ⟨bs, hbs, hE'⟩ := classEnv_bind hcs hc.2
      obtain ⟨k, v0, hk, hv, hcv⟩ := call_of_class hO hF hf hbs
        (fun tys => ih h (env := .Env tys bs) hE') m tps (env_types env)
      exact ⟨k, v0, by rw [fevalA, feval_list_le hO hk hvs]; exact hv, hcv⟩
    · cases h

end Inox.Joined
