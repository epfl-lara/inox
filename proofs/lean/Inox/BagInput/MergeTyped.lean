/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.ClosedTyping
public import Inox.Canon
public import Inox.ExprEq
public import Inox.Equivalent
public import Inox.BagInput.KeyCover
public import Inox.BagInput.PlainTy
public import Inox.Joined.SameUpto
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
# The interpretation of the function of merges is typed

The encoder of merges of maps declares an uninterpreted function of a set `mask` and two maps
`map1` and `map2` whose result `map` is refined by
`(forall ((x K)) (= (select map x) (ite (member x mask) (select map1 x) (select map2 x))))`, and
interprets it as the merge `(map.merge mask map1 map2)`. This file proves that this interpretation
is typed as `InputRead.InterpsTyped` asks (`mergeInterp_typed`): the closure that it is, at the
type of the function, is a function value of that type for `FunTyped`, and Inox types it so.

The keys and the values are of types whose typing and equality the shape of a value decides
(`keyTy`): integers, Booleans, the unit, characters, reals, strings, bit-vectors, floating-point
numbers, rounding modes, and type parameters that the environment doesn't bind, whose values are
integers. The type that the quantifier ranges over may be another such type, whose values are
of the type of the keys (`subKey`), such as a type parameter where the keys are integers.
-/

namespace Inox.BagInput.MergeTyped

open Inox.Semantics Inox.Joined Inox.Simplified
open Classical

variable {O : Oracle}

/-! ## Types decided by the shape of their values -/

/-- The types of keys and values whose typing and equality the shape of a value decides, in an
environment without type bindings: primitive types and type parameters. -/
def keyTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | _ => false

/-- The values of a type of `keyTy`, as Inox types them without type bindings. -/
def keyOk : Ty → Value → Bool
  | .TypeParameter a, .GenericV b _ => decide (a = b)
  | .TypeParameter _, _ => false
  | t, v => prim_has_type v t

/-- The values of the shape of the values of a type of `keyTy`, which the equality of the
semantics compares as values. -/
def kindOk : Ty → Value → Bool
  | .IntegerType, .IntV _ | .TypeParameter _, .GenericV _ _ | .BooleanType, .BoolV _
  | .UnitType, .UnitV | .CharType, .CharV _ | .RealType, .RealV _ _ | .StringType, .StringV _
  | .BVType _ _, .BVV _ _ _ | .FPType _ _, .FPV _ _ _ | .RoundingModeType, .RoundingModeV _ => true
  | _, _ => false

/-- The type `s` of the bound variable of the predicate has values of the shape of those of the
type `t` of the keys: both are of `keyTy`, of the same shape. -/
def subKey (s t : Ty) : Bool :=
  match s, t with
  | .IntegerType, .IntegerType | .TypeParameter _, .TypeParameter _
  | .BooleanType, .BooleanType | .UnitType, .UnitType | .CharType, .CharType
  | .RealType, .RealType | .StringType, .StringType | .BVType _ _, .BVType _ _
  | .FPType _ _, .FPType _ _ | .RoundingModeType, .RoundingModeType => true
  | _, _ => false

theorem keyOk_kind {t : Ty} {v : Value} (ht : keyTy t = true) (h : keyOk t v = true) :
    kindOk t v = true := by
  cases t <;> cases v <;> simp_all [keyTy, keyOk, kindOk, prim_has_type]

theorem ofTy_kind {cs : List Constructor} {ss : List ADTSort} {t : Ty} {v : Value}
    (ht : keyTy t = true) (h : OfTy cs ss t v) : kindOk t v = true := by
  cases h <;> simp_all [keyTy, kindOk]

set_option maxHeartbeats 1000000 in
theorem subKey_keyOk {s t : Ty} {v : Value} (h : subKey s t = true) (hv : keyOk s v = true) :
    kindOk t v = true := by
  cases s <;> cases t <;> cases v <;> simp_all [subKey, keyOk, kindOk, prim_has_type]

theorem subKey_keyTy {s t : Ty} (h : subKey s t = true) : keyTy s = true ∧ keyTy t = true := by
  cases s <;> cases t <;> simp_all [subKey, keyTy]

theorem declared_key {ss : List ADTSort} {t : Ty} (ht : keyTy t = true) : declared_type ss t = true := by
  cases t <;> simp_all [keyTy, declared_type]

theorem fo_type_key {ss : List ADTSort} {es : List Id} {t : Ty} (ht : keyTy t = true) :
    fo_type ss es t = true := by
  cases t <;> simp_all [keyTy, fo_type]

theorem erase_key {t : Ty} (ht : keyTy t = true) : erase t = t := by
  cases t <;> simp_all [keyTy, erase]

theorem contains_function_kind {t : Ty} {v : Value} (h : kindOk t v = true) : contains_function v = false := by
  cases t <;> cases v <;> simp_all [kindOk, contains_function]

theorem eqPrim_kind {t : Ty} {a b : Value} (ha : kindOk t a = true) (hb : kindOk t b = true) :
    eqPrim a = eqPrim b := by
  cases t <;> cases a <;> cases b <;> simp_all [kindOk, eqPrim]

/-- The equality of the semantics compares values of one shape as values. -/
theorem value_eq_kind (hO : O.Sound) {P : Program} {f : Int} {t : Ty} {a b : Value}
    (ha : kindOk t a = true) (hb : kindOk t b = true) :
    O.value_eq P f a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases t <;> cases a <;> cases b <;> simp_all [kindOk]

/-- The shape of a scalar, from 1; 0 for the other values. -/
def shape : Value → Nat
  | .IntV _ => 1 | .BoolV _ => 2 | .UnitV => 3 | .CharV _ => 4 | .RealV _ _ => 5
  | .StringV _ => 6 | .BVV _ _ _ => 7 | .FPV _ _ _ => 8 | .RoundingModeV _ => 9
  | .GenericV _ _ => 10 | _ => 0

/-- The shape of the values of a type of `keyTy`. -/
def tyShape : Ty → Nat
  | .IntegerType => 1 | .BooleanType => 2 | .UnitType => 3 | .CharType => 4 | .RealType => 5
  | .StringType => 6 | .BVType _ _ => 7 | .FPType _ _ => 8 | .RoundingModeType => 9
  | .TypeParameter _ => 10 | _ => 0

theorem shape_kind {t : Ty} {v : Value} (h : kindOk t v = true) :
    shape v = tyShape t ∧ 0 < shape v := by
  unfold kindOk at h; split at h <;> simp_all [shape, tyShape]

theorem subKey_shape {s t : Ty} (hs : keyTy s = true) (h : subKey s t = false) :
    tyShape s ≠ tyShape t := by
  cases s <;> simp only [keyTy, Bool.false_eq_true] at hs <;> cases t <;>
    simp_all [subKey, tyShape]

/-- The equality of the semantics is stuck at scalars of two shapes. -/
theorem value_eq_other (hO : O.Sound) {P : Program} {f : Int} {s t : Ty} {a b : Value}
    (hs : keyTy s = true) (h : subKey s t = false) (ha : kindOk t a = true) (hb : keyOk s b = true) :
    O.value_eq P f a b = .Stuck := by
  obtain ⟨ea, pa⟩ := shape_kind ha
  obtain ⟨eb, pb⟩ := shape_kind (keyOk_kind hs hb)
  have hne : shape a ≠ shape b := by rw [ea, eb]; exact (subKey_shape hs h).symm
  rw [hO.value_eq]
  cases a <;> simp only [shape, Nat.lt_irrefl] at pa <;> cases b <;> simp_all [shape]

/-- Inox types the values of a type of `keyTy` by their shape, without type bindings. -/
theorem det_key {P : Program} {vars : List Binding} {t : Ty} (ht : keyTy t = true) (v : Value) :
    O.Det (.has_type P (.Env [] vars) v t) (keyOk t v) :=
  Oracle.Det.step fun _ _ => by
    cases t <;> simp_all [keyTy, Oracle.rhsWith, keyOk, env_types, lookup_type]
    cases v <;> rfl

/-! ## Entries of maps whose keys an equivalence compares -/

/-- The key of an entry. -/
def ekey : MapEntry → Value
  | .MapEntry k _ => k

/-- The value of an entry. -/
def eval' : MapEntry → Value
  | .MapEntry _ v => v

section
variable (E : Value → Value → Prop)

/-- Some element of `ks` is equal to `x` by `E`. -/
def memE (ks : List Value) (x : Value) : Prop := ∃ k ∈ ks, E k x

/-- The value of the first entry whose key is equal to `x` by `E`, with the default `d`. -/
noncomputable def lookE (x d : Value) : List MapEntry → Value
  | [] => d
  | .MapEntry k v :: rest => if E k x then v else lookE x d rest

/-- The entries without those whose key is equal to `x` by `E`. -/
noncomputable def removeE (x : Value) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: rest => if E k x then removeE x rest else .MapEntry k v :: removeE x rest

/-- The entries without those whose keys are equal by `E` to some of `ks`. -/
noncomputable def withoutE (ks : List Value) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: rest => if memE E ks k then withoutE ks rest else .MapEntry k v :: withoutE ks rest

/-- The entries `acc` where each key of `ks` has its value in `xs`, with the default `d`. -/
noncomputable def takeE : List MapEntry → List Value → List MapEntry → Value → List MapEntry
  | acc, [], _, _ => acc
  | acc, k :: ks, xs, d => takeE (.MapEntry k (lookE E k d xs) :: removeE E k acc) ks xs d

/-- The entries of the merge of the set `ks` and the maps of the entries `xs` and `ys`. -/
noncomputable def mergeE (ks : List Value) (xs : List MapEntry) (d1 : Value) (ys : List MapEntry) :
    List MapEntry :=
  takeE E (withoutE E ks ys) ks xs d1

/-- The keys are pairwise distinct by `E`. -/
def DistinctE (xs : List Value) : Prop := xs.Pairwise fun a b => ¬ E a b
end

theorem map_keys_eq : ∀ es : List MapEntry, map_keys es = es.map ekey
  | [] => rfl
  | .MapEntry _ _ :: es => by simp [map_keys, ekey, map_keys_eq es]

section
variable {E : Value → Value → Prop} {D : Value → Prop}

/-- `E` is an equivalence on the values of `D`. -/
structure EquivOn (D : Value → Prop) (E : Value → Value → Prop) : Prop where
  refl : ∀ a, D a → E a a
  symm : ∀ a b, D a → D b → E a b → E b a
  trans : ∀ a b c, D a → D b → D c → E a b → E b c → E a c

/-- The keys of the entries are of `D`. -/
def KeysIn (D : Value → Prop) (es : List MapEntry) : Prop := ∀ e ∈ es, D (ekey e)

theorem keysIn_tail {D : Value → Prop} {e : MapEntry} {es : List MapEntry} (h : KeysIn D (e :: es)) :
    KeysIn D es := fun e' he => h e' (List.mem_cons_of_mem _ he)

theorem mem_removeE {x : Value} {e : MapEntry} : ∀ {es : List MapEntry}, e ∈ removeE E x es → e ∈ es
  | [], h => h
  | .MapEntry k v :: rest, h => by
    simp only [removeE] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_removeE h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_removeE h)

theorem mem_withoutE {ks : List Value} {e : MapEntry} :
    ∀ {es : List MapEntry}, e ∈ withoutE E ks es → e ∈ es ∧ ¬ memE E ks (ekey e)
  | [], h => by simp [withoutE] at h
  | .MapEntry k v :: rest, h => by
    simp only [withoutE] at h
    split at h
    · exact (mem_withoutE h).imp (List.mem_cons_of_mem _) id
    · next hk =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, by simpa [ekey] using hk⟩
      · exact (mem_withoutE h).imp (List.mem_cons_of_mem _) id

theorem mem_takeE {xs : List MapEntry} {d : Value} {e : MapEntry} :
    ∀ {acc : List MapEntry} {ks : List Value}, e ∈ takeE E acc ks xs d →
      e ∈ acc ∨ ∃ k ∈ ks, e = .MapEntry k (lookE E k d xs)
  | acc, [], h => .inl h
  | acc, k :: ks, h => by
    simp only [takeE] at h
    rcases mem_takeE h with h | ⟨k', hk', rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨k, List.mem_cons_self, rfl⟩
      · exact .inl (mem_removeE h)
    · exact .inr ⟨k', List.mem_cons_of_mem _ hk', rfl⟩

/-- The entries of the merge are those of the second map, or have a key of the set and a value
of the first map or its default. -/
theorem mem_mergeE {ks : List Value} {xs ys : List MapEntry} {d1 : Value} {e : MapEntry}
    (h : e ∈ mergeE E ks xs d1 ys) :
    e ∈ ys ∨ ∃ k ∈ ks, e = .MapEntry k (lookE E k d1 xs) := by
  rcases mem_takeE h with h | h
  · exact .inl (mem_withoutE h).1
  · exact .inr h

theorem lookE_cases (x d : Value) : ∀ es : List MapEntry,
    lookE E x d es = d ∨ ∃ k, MapEntry.MapEntry k (lookE E x d es) ∈ es
  | [] => .inl rfl
  | .MapEntry k v :: rest => by
    simp only [lookE]
    split
    · exact .inr ⟨k, List.mem_cons_self⟩
    · rcases lookE_cases x d rest with h | ⟨k', h⟩
      · exact .inl h
      · exact .inr ⟨k', List.mem_cons_of_mem _ h⟩

theorem lookE_of {Q : Value → Prop} {x d : Value} {es : List MapEntry} (hd : Q d)
    (h : ∀ e ∈ es, Q (eval' e)) : Q (lookE E x d es) := by
  rcases lookE_cases (E := E) x d es with e | ⟨k, he⟩
  · rw [e]; exact hd
  · exact h _ he

variable (hE : EquivOn D E)
include hE

/-- Equal keys have the same values. -/
theorem lookE_congr {a b d : Value} (ha : D a) (hb : D b) (hab : E a b) :
    ∀ {es : List MapEntry}, KeysIn D es → lookE E a d es = lookE E b d es
  | [], _ => rfl
  | .MapEntry k v :: rest, h => by
    have hk : D k := h _ List.mem_cons_self
    have e : E k a ↔ E k b := ⟨fun h1 => hE.trans _ _ _ hk ha hb h1 hab,
      fun h1 => hE.trans _ _ _ hk hb ha h1 (hE.symm _ _ ha hb hab)⟩
    simp only [lookE, e, lookE_congr ha hb hab (keysIn_tail h)]

theorem memE_congr {a b : Value} (ha : D a) (hb : D b) (hab : E a b) {ks : List Value}
    (h : ∀ k ∈ ks, D k) : memE E ks a ↔ memE E ks b :=
  ⟨fun ⟨k, hk, h1⟩ => ⟨k, hk, hE.trans _ _ _ (h k hk) ha hb h1 hab⟩,
    fun ⟨k, hk, h1⟩ => ⟨k, hk, hE.trans _ _ _ (h k hk) hb ha h1 (hE.symm _ _ ha hb hab)⟩⟩

theorem lookE_removeE {x k d : Value} (hx : D x) (hk : D k) (h : ¬ E k x) :
    ∀ {es : List MapEntry}, KeysIn D es → lookE E x d (removeE E k es) = lookE E x d es
  | [], _ => rfl
  | .MapEntry k' v :: rest, hs => by
    have hk' : D k' := hs _ List.mem_cons_self
    simp only [removeE]
    by_cases e : E k' k
    · have : ¬ E k' x := fun e' => h (hE.trans _ _ _ hk hk' hx (hE.symm _ _ hk' hk e) e')
      simp [e, lookE, this, lookE_removeE hx hk h (keysIn_tail hs)]
    · simp [e, lookE, lookE_removeE hx hk h (keysIn_tail hs)]

theorem lookE_withoutE {x d : Value} (hx : D x) {ks : List Value} (hks : ∀ k ∈ ks, D k)
    (hn : ¬ memE E ks x) :
    ∀ {es : List MapEntry}, KeysIn D es → lookE E x d (withoutE E ks es) = lookE E x d es
  | [], _ => rfl
  | .MapEntry k v :: rest, hs => by
    have hk : D k := hs _ List.mem_cons_self
    simp only [withoutE]
    by_cases hm : memE E ks k
    · have hkx : ¬ E k x := fun e => hn ((memE_congr hE hk hx e hks).mp hm)
      simp [hm, lookE, hkx, lookE_withoutE hx hks hn (keysIn_tail hs)]
    · simp [hm, lookE, lookE_withoutE hx hks hn (keysIn_tail hs)]

omit hE in
theorem keysIn_removeE {x : Value} {es : List MapEntry} (h : KeysIn D es) :
    KeysIn D (removeE E x es) := fun e he => h e (mem_removeE he)

omit hE in
theorem keysIn_withoutE {ks : List Value} {es : List MapEntry} (h : KeysIn D es) :
    KeysIn D (withoutE E ks es) := fun e he => h e (mem_withoutE he).1

omit hE in
theorem keysIn_takeE {xs : List MapEntry} {d : Value} :
    ∀ {acc : List MapEntry} {ks : List Value}, KeysIn D acc → (∀ k ∈ ks, D k) →
      KeysIn D (takeE E acc ks xs d)
  | _, [], h, _ => h
  | _, k :: ks, h, hks => by
    simp only [takeE]
    refine keysIn_takeE ?_ fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hks k List.mem_cons_self
    · exact h e (mem_removeE he)

theorem lookE_takeE {x d d' : Value} (hx : D x) {xs : List MapEntry} (hxs : KeysIn D xs) :
    ∀ {acc : List MapEntry} {ks : List Value}, KeysIn D acc → (∀ k ∈ ks, D k) →
      lookE E x d' (takeE E acc ks xs d) = if memE E ks x then lookE E x d xs else lookE E x d' acc
  | acc, [], _, _ => by simp [takeE, memE]
  | acc, k :: ks, hacc, hks => by
    have hk : D k := hks k List.mem_cons_self
    have hks' : ∀ k' ∈ ks, D k' := fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')
    have hacc' : KeysIn D (.MapEntry k (lookE E k d xs) :: removeE E k acc) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hk
      · exact keysIn_removeE hacc e he
    simp only [takeE, lookE_takeE hx hxs hacc' hks']
    have hm : memE E (k :: ks) x ↔ E k x ∨ memE E ks x := by simp [memE]
    by_cases h1 : memE E ks x
    · simp [h1, hm]
    · by_cases h2 : E k x
      · simp [h1, h2, hm, lookE, lookE_congr hE hk hx h2 hxs]
      · simp [h1, h2, hm, lookE, lookE_removeE hE hx hk h2 hacc]

/-- The value of a key in the merge: that in the first map where the key is in the set, else
that in the second. -/
theorem lookE_merge {x d1 d2 : Value} (hx : D x) {ks : List Value} (hks : ∀ k ∈ ks, D k)
    {xs ys : List MapEntry} (hxs : KeysIn D xs) (hys : KeysIn D ys) :
    lookE E x d2 (mergeE E ks xs d1 ys) =
      if memE E ks x then lookE E x d1 xs else lookE E x d2 ys := by
  unfold mergeE
  rw [lookE_takeE hE hx hxs (keysIn_withoutE hys) hks]
  by_cases hm : memE E ks x
  · simp [hm]
  · simp [hm, lookE_withoutE hE hx hks hm hys]

omit hE in
theorem keysIn_mergeE {ks : List Value} (hks : ∀ k ∈ ks, D k) {xs ys : List MapEntry} {d1 : Value}
    (hys : KeysIn D ys) : KeysIn D (mergeE E ks xs d1 ys) :=
  keysIn_takeE (keysIn_withoutE hys) hks

omit hE in
/-- The entries whose keys aren't equal to the one removed stay. -/
theorem mem_removeE_of {x : Value} {e : MapEntry} : ∀ {es : List MapEntry}, e ∈ es → ¬ E (ekey e) x →
    e ∈ removeE E x es
  | [], h, _ => by cases h
  | .MapEntry k v :: rest, h, hn => by
    simp only [removeE]
    rcases List.mem_cons.mp h with rfl | h
    · simp only [ekey] at hn; simp [hn]
    · split
      · exact mem_removeE_of h hn
      · exact List.mem_cons_of_mem _ (mem_removeE_of h hn)

omit hE in
/-- Each entry stays, or has a key equal to one of the set. -/
theorem mem_withoutE_or {ks : List Value} {e : MapEntry} : ∀ {es : List MapEntry}, e ∈ es →
    memE E ks (ekey e) ∨ e ∈ withoutE E ks es
  | [], h => by cases h
  | .MapEntry k v :: rest, h => by
    simp only [withoutE]
    rcases List.mem_cons.mp h with rfl | h
    · by_cases hm : memE E ks k
      · exact .inl hm
      · simp [hm]
    · rcases mem_withoutE_or (ks := ks) h with hm | hm
      · exact .inl hm
      · split
        · exact .inr hm
        · exact .inr (List.mem_cons_of_mem _ hm)

/-- A key equal to one of the entries or of the set is equal to one of the entries that `takeE`
gives. -/
theorem memE_takeE {xs : List MapEntry} {d : Value} :
    ∀ {acc : List MapEntry} {ks : List Value}, KeysIn D acc → (∀ k ∈ ks, D k) → ∀ a, D a →
      (memE E (acc.map ekey) a ∨ memE E ks a) → memE E ((takeE E acc ks xs d).map ekey) a
  | _, [], _, _, _, _, h => h.resolve_right fun ⟨_, h, _⟩ => by cases h
  | acc, k :: ks, hacc, hks, a, ha, h => by
    simp only [takeE]
    have hk : D k := hks k List.mem_cons_self
    refine memE_takeE (fun e he => ?_) (fun k' h' => hks k' (List.mem_cons_of_mem _ h')) a ha ?_
    · rcases List.mem_cons.mp he with rfl | he
      · exact hk
      · exact hacc e (mem_removeE he)
    · simp only [List.map_cons]
      rcases h with ⟨b, hb, eb⟩ | ⟨b, hb, eb⟩
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
        have hb' := hacc e' he'
        by_cases hkb : E (ekey e') k
        · exact .inl ⟨k, List.mem_cons_self,
            hE.trans _ _ _ hk hb' ha (hE.symm _ _ hb' hk hkb) eb⟩
        · exact .inl ⟨ekey e', List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e', mem_removeE_of he' hkb, rfl⟩),
            eb⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact .inl ⟨b, List.mem_cons_self, eb⟩
        · exact .inr ⟨b, hb, eb⟩

/-- Each key of the second map is equal to one of the merge. -/
theorem memE_mergeE {ks : List Value} (hks : ∀ k ∈ ks, D k) {xs ys : List MapEntry} {d1 : Value}
    (hys : KeysIn D ys) : ∀ y ∈ ys.map ekey, memE E ((mergeE E ks xs d1 ys).map ekey) y := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  refine memE_takeE hE (keysIn_withoutE hys) hks _ (hys e he) ?_
  rcases mem_withoutE_or (E := E) (ks := ks) he with hm | hm
  · exact .inr hm
  · exact .inl ⟨ekey e, List.mem_map.mpr ⟨e, hm, rfl⟩, hE.refl _ (hys e he)⟩

/-! ### Distinct keys -/

omit hE in
theorem distinct_removeE {x : Value} : ∀ {es : List MapEntry}, DistinctE E (es.map ekey) →
    DistinctE E ((removeE E x es).map ekey)
  | [], _ => by simp [removeE, DistinctE]
  | .MapEntry k v :: rest, h => by
    simp only [DistinctE, List.map_cons, List.pairwise_cons] at h
    simp only [removeE]
    split
    · exact distinct_removeE h.2
    · simp only [DistinctE, List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, distinct_removeE h.2⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact h.1 _ (List.mem_map_of_mem (mem_removeE he))

omit hE in
theorem distinct_withoutE {ks : List Value} : ∀ {es : List MapEntry}, DistinctE E (es.map ekey) →
    DistinctE E ((withoutE E ks es).map ekey)
  | [], _ => by simp [withoutE, DistinctE]
  | .MapEntry k v :: rest, h => by
    simp only [DistinctE, List.map_cons, List.pairwise_cons] at h
    simp only [withoutE]
    split
    · exact distinct_withoutE h.2
    · simp only [DistinctE, List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, distinct_withoutE h.2⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact h.1 _ (List.mem_map_of_mem (mem_withoutE he).1)

omit hE in
/-- No entry left by `removeE` has a key equal to `x`. -/
theorem not_mem_removeE {x : Value} : ∀ {es : List MapEntry}, ∀ e ∈ removeE E x es, ¬ E (ekey e) x
  | [] => by simp [removeE]
  | .MapEntry k v :: rest => by
    simp only [removeE]
    split
    · exact not_mem_removeE
    · next hkx =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hkx
      · exact not_mem_removeE e he

theorem distinct_takeE {xs : List MapEntry} {d : Value} :
    ∀ {acc : List MapEntry} {ks : List Value}, KeysIn D acc → (∀ k ∈ ks, D k) →
      DistinctE E (acc.map ekey) → DistinctE E ((takeE E acc ks xs d).map ekey)
  | _, [], _, _, h => h
  | acc, k :: ks, hacc, hks, h => by
    have hk : D k := hks k List.mem_cons_self
    simp only [takeE]
    refine distinct_takeE ?_ (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) ?_
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hk
      · exact hacc e (mem_removeE he)
    · simp only [DistinctE, List.map_cons, List.pairwise_cons, ekey]
      refine ⟨fun b hb hkb => ?_, distinct_removeE h⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      have he' := hacc e (mem_removeE he)
      exact not_mem_removeE e he (hE.symm _ _ hk he' hkb)

theorem distinct_mergeE {ks : List Value} (hks : ∀ k ∈ ks, D k) {xs ys : List MapEntry}
    {d1 : Value} (hys : KeysIn D ys) (h : DistinctE E (ys.map ekey)) :
    DistinctE E ((mergeE E ks xs d1 ys).map ekey) :=
  distinct_takeE hE (keysIn_withoutE hys) hks (distinct_withoutE h)

omit hE in
theorem nodup_of_distinct {xs : List Value} (hr : ∀ x ∈ xs, E x x) (h : DistinctE E xs) :
    xs.Nodup :=
  h.imp_of_mem fun ha _ hab e => hab (e ▸ hr _ ha)

omit hE in
theorem distinct_of_nodup {xs : List Value} (hp : ∀ a ∈ xs, ∀ b ∈ xs, E a b → a = b)
    (h : xs.Nodup) : DistinctE E xs :=
  h.imp_of_mem fun ha hb hab e => hab (hp _ ha _ hb e)

end


/-! ## What the function of merges asks of its keys and of its values -/

/-- Inox's typing of values of `t`, without type bindings, is decided by `ok`, whatever the
variables of the environment; `t` is its own erasure, without free variables, and the substitution
without parameters leaves it alone. -/
structure TyDet (O : Oracle) (P : Program) (t : Ty) (ok : Value → Bool) : Prop where
  erase : erase t = t
  subst : subst_type [] t = t
  free : ∀ z, occurs_free_type z t = false
  declared : declared_type (program_sorts P) t = true
  det : ∀ vars v, O.Det (.has_type P (.Env [] vars) v t) (ok v)

/-- What the merges ask of the type `K` of their keys, in the program `P` of the constructors `cs`
and the sorts `ss`: Inox decides its typing (`TyDet`), and its equality is the equivalence `E` on the
values of `D`, which holds its values as Inox types them (`ok`) and as `OfTy` does, at every fuel,
which the comparisons at every positive depth agree with. These values hold no functions, and `E`
compares those that `eqPrim` takes, which are all or none of them, as values. The type is
first-order, as Inox's typing of merges asks. -/
structure KeyEq (O : Oracle) (P : Program) (cs : List Constructor) (ss : List ADTSort) (K : Ty)
    (ok : Value → Bool) (D : Value → Prop) (E : Value → Value → Prop) : Prop
    extends TyDet O P K ok where
  fo : fo_type ss (fo_sorts cs ss) K = true
  dom_ok : ∀ v, ok v = true → D v
  dom_of : ∀ v, OfTy cs ss K v → D v
  equiv : EquivOn D E
  value_eq : ∀ f a b, D a → D b → O.value_eq P f a b = .Ok (decide (E a b))
  same : ∀ qa n a b, 0 < n → D a → D b → same_upto_with O qa P n a b = decide (E a b)
  noFun : ∀ a, D a → contains_function a = false
  prim : ∀ a b, D a → D b → eqPrim a = true → (E a b ↔ a = b)
  uniform : ∀ a b, D a → D b → eqPrim a = eqPrim b
  /-- Where the keys of two maps cover the type of keys, every key that Inox types is equal to one of theirs, and
  the keys of two other maps that hold each of theirs cover it too. -/
  cover : ∀ fuel kt xs ys, Inox.Semantics.erase kt = K → KeysIn (fun v => ok v = true) xs →
    KeysIn (fun v => ok v = true) ys → keys_cover O P fuel kt xs ys = .Ok true →
      (∀ k, ok k = true → memE E ((xs ++ ys).map ekey) k) ∧
      ∀ zs ws, KeysIn (fun v => ok v = true) zs → KeysIn (fun v => ok v = true) ws →
        (∀ x ∈ (xs ++ ys).map ekey, memE E ((zs ++ ws).map ekey) x) →
        ∃ fuel', keys_cover O P fuel' kt zs ws = .Ok true

/-- What the merges ask of the type `V` of their values: Inox decides its typing (`TyDet`), the
equality of the semantics holds of each of its values with itself, at every fuel, as the predicate
of the function of merges asks, and the comparisons at a depth are symmetric on them, as the
congruence of the merge asks. -/
structure ValEq (O : Oracle) (P : Program) (V : Ty) (ok : Value → Bool) : Prop
    extends TyDet O P V ok where
  refl : ∀ f v, ok v = true → O.value_eq P f v v = .Ok true
  same_symm : ∀ qa n a b, ok a = true → ok b = true →
    same_upto_with O qa P n a b = same_upto_with O qa P n b a

/-- The bound variable of the predicate, of the type `s`, may range over the keys, whose values
are of `D`: Inox decides the typing of `s`, and its values are of `D`, or the functions are
partial, whose quantifiers skip the values at which their bodies are stuck, as at values that the
equality of the semantics doesn't compare with the keys. -/
def BinderOk (O : Oracle) (P : Program) (s : Ty) (ok : Value → Bool) (D : Value → Prop) : Prop :=
  TyDet O P s ok ∧ ((∀ v, ok v = true → D v) ∨
    (partialFns P = true ∧ ∀ f k v, D k → ok v = true → O.value_eq P f k v = .Stuck))

/-- The types `K` of the keys, `V` of the values and `s` of the bound variable of the predicate of
the function of merges are as these ask. -/
def MergeOk (O : Oracle) (P : Program) (cs : List Constructor) (ss : List ADTSort) (K V s : Ty) :
    Prop :=
  ∃ (okK : Value → Bool) (D : Value → Prop) (E : Value → Value → Prop) (okV okS : Value → Bool),
    KeyEq O P cs ss K okK D E ∧ ValEq O P V okV ∧ BinderOk O P s okS D


/-! ## The operations of maps where an equivalence compares the keys -/

section
variable (hO : O.Sound) {P : Program} {f : Int} {cs : List Constructor} {ss : List ADTSort}
  {K : Ty} {okK : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O P cs ss K okK D E)
include hO hK

theorem set_containsE {v : Value} (hv : D v) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) → O.set_contains P f xs v = .Ok (decide (memE E xs v))
  | [], _ => by rw [hO.set_contains]; simp [memE]
  | x :: xs, h => by
    have ih := set_containsE hv fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [hO.set_contains]
    simp only [hK.value_eq f x v (h x List.mem_cons_self) hv, ih]
    by_cases hx : E x v
    · simp [hx, memE]
    · simp only [hx, decide_false]
      exact congrArg Result.Ok (decide_eq_decide.mpr (by simp [memE, hx]))

theorem map_getE {k d : Value} (hk : D k) :
    ∀ {xs : List MapEntry}, KeysIn D xs → O.map_get P f xs k d = .Ok (lookE E k d xs)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: xs, h => by
    have hx : D x := h _ List.mem_cons_self
    have ih := map_getE hk (d := d) (keysIn_tail h)
    rw [hO.map_get]
    simp only [hK.value_eq f x k hx hk, ih]
    by_cases hxk : E x k <;> simp [hxk, lookE]

omit hO in
theorem map_removeE {k : Value} (hk : D k) :
    ∀ {xs : List MapEntry}, KeysIn D xs → map_remove O P f xs k = .Ok (removeE E k xs)
  | [], _ => by simp [map_remove, removeE]
  | .MapEntry x v :: xs, h => by
    have hx : D x := h _ List.mem_cons_self
    have ih := map_removeE hk (keysIn_tail h)
    rw [map_remove]
    simp only [hK.value_eq f x k hx hk, ih]
    by_cases hxk : E x k <;> simp [hxk, removeE]

theorem map_withoutE {ks : List Value} (hks : ∀ x ∈ ks, D x) :
    ∀ {ys : List MapEntry}, KeysIn D ys → map_without O P f ys ks = .Ok (withoutE E ks ys)
  | [], _ => by simp [map_without, withoutE]
  | .MapEntry k v :: ys, h => by
    have hk : D k := h _ List.mem_cons_self
    have ih := map_withoutE hks (keysIn_tail h)
    rw [map_without]
    simp only [set_containsE hO hK hk hks, ih]
    by_cases hm : memE E ks k <;> simp [hm, withoutE]

theorem map_takeE {xs : List MapEntry} {d : Value} :
    ∀ {acc : List MapEntry} {ks : List Value}, KeysIn D acc → (∀ x ∈ ks, D x) →
      KeysIn D xs → map_take O P f acc ks xs d = .Ok (takeE E acc ks xs d)
  | acc, [], _, _, _ => by simp [map_take, takeE]
  | acc, k :: ks, hacc, hks, hxs => by
    have hk := hks k List.mem_cons_self
    rw [map_take, map_getE hO hK hk hxs]
    simp only [map_put, map_removeE hK hk hacc, takeE]
    refine map_takeE ?_ (fun x hx => hks x (List.mem_cons_of_mem _ hx)) hxs
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hk
    · exact keysIn_removeE hacc e he

theorem distinctE_eq : ∀ {xs : List Value}, (∀ x ∈ xs, D x) →
    distinct_values O P f xs = .Ok (decide (DistinctE E xs))
  | [], _ => by simp [distinct_values, DistinctE]
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, D y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [distinct_values, hK.noFun x hx, Inox.without_functions_eq fun y hy =>
      hK.noFun y (hxs y hy), set_containsE hO hK hx hxs, distinctE_eq hxs]
    have e : memE E xs x ↔ ∃ y ∈ xs, E x y :=
      ⟨fun ⟨y, hy, h1⟩ => ⟨y, hy, hK.equiv.symm _ _ (hxs y hy) hx h1⟩,
        fun ⟨y, hy, h1⟩ => ⟨y, hy, hK.equiv.symm _ _ hx (hxs y hy) h1⟩⟩
    by_cases hm : memE E xs x
    · have hn : ¬ DistinctE E (x :: xs) := by
        obtain ⟨y, hy, h1⟩ := e.mp hm
        simp only [DistinctE, List.pairwise_cons]
        exact fun h2 => h2.1 y hy h1
      simp [hm, hn]
    · have hd : DistinctE E (x :: xs) ↔ DistinctE E xs := by
        simp only [DistinctE, List.pairwise_cons]
        exact ⟨fun h => h.2, fun h => ⟨fun y hy h1 => hm (e.mpr ⟨y, hy, h1⟩), h⟩⟩
      simp [hm, hd]
end

/-! ## Types of sets and maps of keys of such types -/

/-- The sets of values of `K`, as Inox types them without type bindings. -/
noncomputable def setOkE (K : Ty) (okK : Value → Bool) (E : Value → Value → Prop) : Value → Bool
  | .SetV b xs => decide (erase b = K) && (xs.all okK && decide (DistinctE E xs))
  | _ => false

/-- The maps from values of `K` to values of `V`, as Inox types them without type bindings. -/
noncomputable def mapOkE (K V : Ty) (okK okV : Value → Bool) (E : Value → Value → Prop) :
    Value → Bool
  | .MapV kt vt es d => (decide (erase kt = K) && decide (erase vt = V)) &&
      (okV d && (es.all (fun e => okK (ekey e) && okV (eval' e)) &&
        decide (DistinctE E (es.map ekey))))
  | _ => false

section
variable {P : Program}

theorem det_allE {t : Ty} {ok : Value → Bool} (ht : TyDet O P t ok) {vars : List Binding} :
    ∀ xs : List Value, O.Det (.all_have_type P (.Env [] vars) xs t) (xs.all ok)
  | [] => Oracle.Det.step fun _ _ => rfl
  | x :: xs => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, hqa _ _ (ht.det vars x), hqa _ _ (det_allE ht xs), List.all_cons]

theorem det_entriesE {k w : Ty} {okK okV : Value → Bool} (hk : TyDet O P k okK)
    (hw : TyDet O P w okV) {vars : List Binding} :
    ∀ es : List MapEntry, O.Det (.map_has_type P (.Env [] vars) es k w)
      (es.all (fun e => okK (ekey e) && okV (eval' e)))
  | [] => Oracle.Det.step fun _ _ => rfl
  | .MapEntry a b :: es => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, hqa _ _ (hk.det vars a), hqa _ _ (hw.det vars b),
      hqa _ _ (det_entriesE hk hw es), List.all_cons, ekey, eval']

variable (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort} {K : Ty} {okK : Value → Bool}
  {D : Value → Prop} {E : Value → Value → Prop} (hK : KeyEq O P cs ss K okK D E)
include hO hK

theorem det_setE {vars : List Binding} (v : Value) :
    O.Det (.has_type P (.Env [] vars) v (.SetType K)) (setOkE K okK E v) :=
  Oracle.Det.step fun qa hqa => by
    cases v <;> simp only [Oracle.rhsWith, setOkE]
    rename_i b xs
    rw [hqa _ _ (det_allE hK.toTyDet xs)]
    simp only [env_types, Bridge.resolve_empty hO, hK.erase]
    cases hall : xs.all okK
    · simp
    · have hk : ∀ x ∈ xs, D x := fun x hx => hK.dom_ok x (List.all_eq_true.mp hall x hx)
      simp [distinctE_eq hO hK hk]

theorem det_mapE {V : Ty} {okV : Value → Bool} (hV : TyDet O P V okV) {vars : List Binding}
    (v : Value) : O.Det (.has_type P (.Env [] vars) v (.MapType K V)) (mapOkE K V okK okV E v) :=
  Oracle.Det.step fun qa hqa => by
    cases v <;> simp only [Oracle.rhsWith, mapOkE]
    rename_i kt vt es d
    rw [hqa _ _ (det_entriesE hK.toTyDet hV es), hqa _ _ (hV.det vars d)]
    simp only [env_types, Bridge.resolve_empty hO, hK.erase, hV.erase]
    cases hall : es.all (fun e => okK (ekey e) && okV (eval' e))
    · simp
    · have hks : ∀ x ∈ es.map ekey, D x := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := List.all_eq_true.mp hall e he
        simp only [Bool.and_eq_true] at this
        exact hK.dom_ok _ this.1
      simp [map_keys_eq, distinctE_eq hO hK hks]
end

theorem setOkE_spec {K : Ty} {okK : Value → Bool} {E : Value → Value → Prop} {base : Ty}
    {ks : List Value} (h : setOkE K okK E (.SetV base ks) = true) :
    erase base = K ∧ (∀ k ∈ ks, okK k = true) ∧ DistinctE E ks := by
  simp only [setOkE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mapOkE_spec {K V : Ty} {okK okV : Value → Bool} {E : Value → Value → Prop} {kt vt : Ty}
    {es : List MapEntry} {d : Value} (h : mapOkE K V okK okV E (.MapV kt vt es d) = true) :
    erase kt = K ∧ erase vt = V ∧ okV d = true ∧
      (∀ e ∈ es, okK (ekey e) = true ∧ okV (eval' e) = true) ∧ DistinctE E (es.map ekey) := by
  simp only [mapOkE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩

theorem setOkE_shape {K : Ty} {okK : Value → Bool} {E : Value → Value → Prop} {v : Value}
    (h : setOkE K okK E v = true) : ∃ base ks, v = .SetV base ks := by
  cases v <;> simp [setOkE] at h
  exact ⟨_, _, rfl⟩

theorem mapOkE_shape {K V : Ty} {okK okV : Value → Bool} {E : Value → Value → Prop} {v : Value}
    (h : mapOkE K V okK okV E v = true) : ∃ kt vt es d, v = .MapV kt vt es d := by
  cases v <;> simp [mapOkE] at h
  exact ⟨_, _, _, _, rfl⟩

/-- The merge of a set and maps of the types is a map of the types. -/
theorem mapOkE_merge {K V : Ty} {okK okV : Value → Bool} {D : Value → Prop}
    {E : Value → Value → Prop} (hE : EquivOn D E) (hD : ∀ v, okK v = true → D v)
    {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value} {xs ys : List MapEntry} {d1 d2 : Value}
    (hs : setOkE K okK E (.SetV base ks) = true) (h1 : mapOkE K V okK okV E (.MapV kt1 vt1 xs d1) = true)
    (h2 : mapOkE K V okK okV E (.MapV kt2 vt2 ys d2) = true) :
    mapOkE K V okK okV E (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2) = true := by
  obtain ⟨-, hks, -⟩ := setOkE_spec hs
  obtain ⟨-, -, hd1, hxs, -⟩ := mapOkE_spec h1
  obtain ⟨hk2, hv2, hd2, hys, hn⟩ := mapOkE_spec h2
  simp only [mapOkE, hk2, hv2, hd2, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  refine ⟨fun e he => ?_, distinct_mergeE hE (fun k hk => hD k (hks k hk))
    (fun e he => hD _ (hys e he).1) hn⟩
  rcases mem_mergeE he with he | ⟨x, hx, rfl⟩
  · exact hys e he
  · exact ⟨hks x hx, lookE_of (Q := fun v => okV v = true) hd1 fun e he => (hxs e he).2⟩

/-- The merge of a set and maps of the types, as `OfTy` types them, is a map of the types. -/
theorem ofTy_mergeE {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    {K V : Ty} {okK : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
    (hK : KeyEq O P cs ss K okK D E) {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value}
    {xs ys : List MapEntry} {d1 d2 : Value}
    (hs : OfTy cs ss (.SetType K) (.SetV base ks)) (h1 : OfTy cs ss (.MapType K V) (.MapV kt1 vt1 xs d1))
    (h2 : OfTy cs ss (.MapType K V) (.MapV kt2 vt2 ys d2)) :
    OfTy cs ss (.MapType K V) (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2) := by
  cases hs with | set hks _ _ =>
  cases h1 with | map _ hw1 hd1 _ _ _ =>
  cases h2 with | map hk2 hw2 hd2 hek hew hn =>
  have hmem : ∀ k' w', MapEntry.MapEntry k' w' ∈ mergeE E ks xs d1 ys →
      OfTy cs ss K k' ∧ OfTy cs ss V w' := by
    intro k' w' he
    rcases mem_mergeE he with he | ⟨x, hx, he⟩
    · exact ⟨hk2 _ _ he, hw2 _ _ he⟩
    · cases he
      refine ⟨hks _ hx, lookE_of hd1 fun e he => ?_⟩
      obtain ⟨a, b⟩ := e
      exact hw1 a b he
  refine .map (fun k' w' he => (hmem k' w' he).1) (fun k' w' he => (hmem k' w' he).2) hd2 hek hew ?_
  intro hp
  rw [map_keys_eq]
  have hD : ∀ e ∈ ys, D (ekey e) := fun ⟨a, b⟩ he => hK.dom_of _ (hk2 a b he)
  have hks' : ∀ k ∈ ks, D k := fun k hk => hK.dom_of _ (hks k hk)
  have hzD : KeysIn D (mergeE E ks xs d1 ys) := keysIn_mergeE hks' hD
  match hz : mergeE E ks xs d1 ys with
  | [] => simp
  | e0 :: rest =>
    have he0 : e0 ∈ mergeE E ks xs d1 ys := hz ▸ List.mem_cons_self
    have hp0 : eqPrim (ekey e0) = true := hp _ (by rw [hz]; obtain ⟨a, b⟩ := e0; simp [map_keys, ekey])
    have hd0 := hzD e0 he0
    have hpy : ∀ e ∈ ys, eqPrim (ekey e) = true := fun e he =>
      (hK.uniform _ _ (hD e he) hd0).trans hp0
    have hys : (ys.map ekey).Nodup := by
      have := hn fun x hx => by
        rw [map_keys_eq] at hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact hpy e he
      rwa [map_keys_eq] at this
    have hdy : DistinctE E (ys.map ekey) := distinct_of_nodup (fun a ha b hb hab => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
        exact (hK.prim _ _ (hD e he) (hD e' he') (hpy e he)).mp hab) hys
    rw [← hz]
    refine nodup_of_distinct (fun x hx => ?_) (distinct_mergeE hK.equiv hks' hD hdy)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hK.equiv.refl _ (keysIn_mergeE hks' hD e he)

/-! ## The evaluation of the merge and of its predicate -/

/-- The body of the interpretation: the merge of its parameters. -/
def mergeBody (m a b : Id) : Expr := .MapMerge (.Variable m) (.Variable a) (.Variable b)

/-- The equation of the predicate of the result of the function of merges, at `x`. -/
def mergeEq (x y m a b : Id) : Expr :=
  .Equals (.MapApply (.Variable y) (.Variable x))
    (.IfExpr (.ElementOfSet (.Variable x) (.Variable m)) (.MapApply (.Variable a) (.Variable x))
      (.MapApply (.Variable b) (.Variable x)))

/-- The predicate of the result `y` of the function of merges, of the parameters `m`, `a` and
`b`, with the bound variable `x` of the type `s`. -/
def mergePred (x : Id) (s : Ty) (y m a b : Id) : Expr := .Forall [.Param x s] (mergeEq x y m a b)

section
variable (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
  {K : Ty} {okK : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O P cs ss K okK D E)
include hO hK

/-- The merge of a set and two maps whose keys are of `D`. -/
theorem eval_mergeBody {qa : Question → Bool} {g : Bool} {fuel : Int} {tys : List TypeBinding}
    {m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) {base kt1 vt1 kt2 vt2 : Ty}
    {ks : List Value} {xs ys : List MapEntry} {d1 d2 : Value}
    (hks : ∀ k ∈ ks, D k) (hxs : KeysIn D xs) (hys : KeysIn D ys) :
    eval_with O qa P g fuel (.Env tys [.Binding m (.SetV base ks), .Binding a (.MapV kt1 vt1 xs d1),
      .Binding b (.MapV kt2 vt2 ys d2)]) (mergeBody m a b) =
      .Ok (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2) := by
  have hwo : KeysIn D (withoutE E ks ys) := keysIn_withoutE hys
  simp [mergeBody, eval_with, eval_set_with, env_vars, lookup_var, Ne.symm hma, Ne.symm hmb,
    Ne.symm hab, set_elems, map_withoutE hO hK hks hys, map_takeE hO hK hwo hks hxs, mergeE]

/-- The application of the interpretation to a set and two maps whose keys are of `D`. -/
theorem apply_merge {qa : Question → Bool} {fuel : Int} {ps : List Param} {m a b : Id}
    (hps : param_ids ps = [m, a, b]) (hma : m ≠ a)
    (hmb : m ≠ b) (hab : a ≠ b) {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value}
    {xs ys : List MapEntry} {d1 d2 : Value}
    (hks : ∀ k ∈ ks, D k) (hxs : KeysIn D xs) (hys : KeysIn D ys) :
    apply_with O qa P true fuel (.ClosureV ps (mergeBody m a b) (.Env [] []))
      [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2] =
      if fuel ≤ 0 then .OutOfFuel else .Ok (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2) := by
  rw [apply_with]
  split
  · simp
  · simp only [hps, bind_all, append_env]
    exact eval_mergeBody hO hK hma hmb hab hks hxs hys

/-- The equation of the predicate holds of the merge, at a value of `D`. -/
theorem eval_mergeEq {V : Ty} {okV : Value → Bool} (hV : ValEq O P V okV)
    {qa : Question → Bool} {g : Bool} {fuel : Int} {tys : List TypeBinding}
    {vars : List Binding} {x y m a b : Id} {base kt1 vt1 kt2 vt2 kt vt : Ty}
    {ks : List Value} {xs ys : List MapEntry} {d1 d2 vx : Value}
    (hx : lookup_var vars x = .Ok vx)
    (hy : lookup_var vars y = .Ok (.MapV kt vt (mergeE E ks xs d1 ys) d2))
    (hm : lookup_var vars m = .Ok (.SetV base ks)) (ha : lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1))
    (hb : lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2))
    (hvx : D vx) (hks : ∀ k ∈ ks, D k) (hxs : KeysIn D xs) (hys : KeysIn D ys)
    (hv1 : okV (lookE E vx d1 xs) = true) (hv2 : okV (lookE E vx d2 ys) = true) :
    eval_with O qa P g fuel (.Env tys vars) (mergeEq x y m a b) = .Ok (.BoolV true) := by
  have hzs : KeysIn D (mergeE E ks xs d1 ys) := keysIn_mergeE hks hys
  have he := lookE_merge hK.equiv (d1 := d1) (d2 := d2) hvx hks hxs hys
  by_cases hin : memE E ks vx
  · have e' : lookE E vx d2 (mergeE E ks xs d1 ys) = lookE E vx d1 xs := by simp [he, hin]
    simp [mergeEq, eval_with, eval_set_with, eval_bool_with, env_vars, hx, hy, hm, ha,
      set_elems, map_getE hO hK hvx hzs, map_getE hO hK hvx hxs,
      set_containsE hO hK hvx hks, hin, e', hV.refl _ _ hv1]
  · have e' : lookE E vx d2 (mergeE E ks xs d1 ys) = lookE E vx d2 ys := by simp [he, hin]
    simp [mergeEq, eval_with, eval_set_with, eval_bool_with, env_vars, hx, hy, hm, hb,
      set_elems, map_getE hO hK hvx hzs, map_getE hO hK hvx hys,
      set_containsE hO hK hvx hks, hin, e', hV.refl _ _ hv2]
end

theorem takeE_ne_nil {E : Value → Value → Prop} {xs : List MapEntry} {d : Value} :
    ∀ {ks : List Value} {acc : List MapEntry}, acc ≠ [] → takeE E acc ks xs d ≠ []
  | [], _, h => h
  | _ :: _, _, _ => by simp only [takeE]; exact takeE_ne_nil (by simp)

/-- The merge has no entries only where the set and the second map have none. -/
theorem mergeE_nil {E : Value → Value → Prop} {ks : List Value} {xs ys : List MapEntry} {d1 : Value}
    (h : mergeE E ks xs d1 ys = []) : ks = [] ∧ ys = [] := by
  unfold mergeE at h
  cases ks with
  | cons k ks => simp only [takeE] at h; exact absurd h (takeE_ne_nil (by simp))
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons e ys =>
      obtain ⟨k, v⟩ := e
      simp [takeE, withoutE, memE] at h

/-- The equation of the predicate, at a value that the equality doesn't compare with the keys,
holds of the merge of a set and maps without entries, and is stuck at the others. -/
theorem eval_mergeEq_other (hO : O.Sound) {P : Program} {D : Value → Prop} {E : Value → Value → Prop}
    {V : Ty} {okV : Value → Bool} (hV : ValEq O P V okV) {x y m a b : Id}
    {base kt1 vt1 kt2 vt2 kt vt : Ty} {ks : List Value} {xs ys : List MapEntry} {d1 d2 vx : Value}
    (hst : ∀ f k, D k → O.value_eq P f k vx = .Stuck)
    (hzs : KeysIn D (mergeE E ks xs d1 ys)) (hd : okV d2 = true) :
    (∀ qa g fuel tys vars, lookup_var vars x = .Ok vx →
      lookup_var vars y = .Ok (.MapV kt vt (mergeE E ks xs d1 ys) d2) →
      lookup_var vars m = .Ok (.SetV base ks) → lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1) →
      lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2) →
      eval_with O qa P g fuel (.Env tys vars) (mergeEq x y m a b) = .Ok (.BoolV true)) ∨
    ∀ qa g fuel tys vars, lookup_var vars x = .Ok vx →
      lookup_var vars y = .Ok (.MapV kt vt (mergeE E ks xs d1 ys) d2) →
      eval_with O qa P g fuel (.Env tys vars) (mergeEq x y m a b) = .Stuck := by
  match hz : mergeE E ks xs d1 ys with
  | [] =>
    obtain ⟨rfl, rfl⟩ := mergeE_nil hz
    refine .inl fun qa g fuel tys vars hx hy hm ha hb => ?_
    simp [mergeEq, eval_with, eval_set_with, eval_bool_with, env_vars, hx, hy, hm, hb, set_elems,
      hO.map_get, hO.set_contains, hV.refl _ _ hd]
  | .MapEntry k v :: rest =>
    have hk : D k := hzs (.MapEntry k v) (by rw [hz]; exact List.mem_cons_self)
    refine .inr fun qa g fuel tys vars hx hy => ?_
    simp [mergeEq, eval_with, env_vars, hx, hy, hO.map_get P fuel (.MapEntry k v :: rest),
      hst fuel k hk]

/-! ## The predicate holds of the merge -/

theorem occurs_free_mergePred {x z y m a b : Id} {s : Ty} (hs : occurs_free_type z s = false)
    (hzx : z ≠ x) (hz : z = y ∨ z = m ∨ z = a ∨ z = b) :
    occurs_free z (mergePred x s y m a b) = true := by
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp [mergePred, mergeEq, occurs_free, occurs_free_params, hs, mem_id, param_ids, hzx]

/-- The values `vs`, position by position, of the typings `oks`. -/
def okAll : List (Value → Bool) → List Value → Bool
  | [], [] => true
  | ok :: oks, v :: vs => ok v && okAll oks vs
  | _, _ => false

/-- The values of the parameters `[x : s]`, as Inox types them. -/
abbrev binderOk (ok : Value → Bool) : List Value → Bool := okAll [ok]

theorem det_params_list {P : Program} : ∀ {ps : List Param} {oks : List (Value → Bool)},
    List.Forall₂ (fun p ok => TyDet O P (Inox.Joined.paramTy p) ok) ps oks →
    ∀ {vars : List Binding} (vs : List Value),
      O.Det (.params_have_types P (.Env [] vars) vs ps) (okAll oks vs)
  | [], [], .nil, _, [] => Oracle.Det.step fun _ _ => rfl
  | [], [], .nil, _, _ :: _ => Oracle.Det.step fun _ _ => rfl
  | .Param _ _ :: _, _ :: _, .cons _ _, _, [] => Oracle.Det.step fun _ _ => rfl
  | .Param x t :: ps, ok :: oks, .cons h hs, vars, v :: vs => Oracle.Det.step fun qa hqa => by
    have h' : TyDet O P t ok := h
    simp only [Oracle.rhsWith, okAll, env_bind, hqa _ _ (h'.det vars v),
      hqa _ _ (det_params_list hs (vars := .Binding x v :: vars) vs)]

theorem det_haves_list {P : Program} : ∀ {ts : List Ty} {oks : List (Value → Bool)},
    List.Forall₂ (fun t ok => TyDet O P t ok) ts oks →
    ∀ {vars : List Binding} (vs : List Value),
      O.Det (.have_types P (.Env [] vars) vs ts) (okAll oks vs)
  | [], [], .nil, _, [] => Oracle.Det.step fun _ _ => rfl
  | [], [], .nil, _, _ :: _ => Oracle.Det.step fun _ _ => rfl
  | _ :: _, _ :: _, .cons _ _, _, [] => Oracle.Det.step fun _ _ => rfl
  | t :: ts, ok :: oks, .cons h hs, vars, v :: vs => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, okAll, hqa _ _ (h.det vars v), hqa _ _ (det_haves_list hs (vars := vars) vs)]

theorem det_binder {P : Program} {s : Ty} {ok : Value → Bool} (hs : TyDet O P s ok) {x : Id}
    {vars : List Binding} (vs : List Value) :
    O.Det (.params_have_types P (.Env [] vars) vs [.Param x s]) (binderOk ok vs) :=
  det_params_list (.cons (by exact hs) .nil) vs

section
variable (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
  {K V s : Ty} {okK okV okS : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O P cs ss K okK D E) (hV : ValEq O P V okV) (hs : BinderOk O P s okS D)
include hO hK hV hs

/-- The predicate holds of the merge of values of the types, at each value of the type of its
bound variable. -/
theorem det_prop_holds {x y m a b : Id} (hxy : x ≠ y) (hxm : x ≠ m) (hxa : x ≠ a)
    (hxb : x ≠ b) {vars : List Binding} {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value}
    {xs ys : List MapEntry} {d1 d2 : Value}
    (hm : lookup_var vars m = .Ok (.SetV base ks)) (ha : lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1))
    (hb : lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2))
    (hy : lookup_var vars y = .Ok (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2))
    (h0 : setOkE K okK E (.SetV base ks) = true) (h1 : mapOkE K V okK okV E (.MapV kt1 vt1 xs d1) = true)
    (h2 : mapOkE K V okK okV E (.MapV kt2 vt2 ys d2) = true) :
    O.Det (.prop_holds P (capture (.Env [] vars) (mergePred x s y m a b)) (mergePred x s y m a b))
      true := by
  obtain ⟨-, hks, -⟩ := setOkE_spec h0
  obtain ⟨-, -, hd1, hxs, -⟩ := mapOkE_spec h1
  obtain ⟨-, -, hd2, hys, -⟩ := mapOkE_spec h2
  have hks' : ∀ k ∈ ks, D k := fun k hk => hK.dom_ok _ (hks k hk)
  have hxs' : KeysIn D xs := fun e he => hK.dom_ok _ (hxs e he).1
  have hys' : KeysIn D ys := fun e he => hK.dom_ok _ (hys e he).1
  have hzs' : KeysIn D (mergeE E ks xs d1 ys) := keysIn_mergeE hks' hys'
  -- the variables of the predicate have their values in what it captures
  have hlk : ∀ z, z ≠ x → (z = y ∨ z = m ∨ z = a ∨ z = b) → ∀ w : Value,
      lookup_var (.Binding x w :: env_vars (capture (capture (.Env [] vars)
        (mergePred x s y m a b)) (mergePred x s y m a b))) z = lookup_var vars z := by
    intro z hzx hz w
    have hf := occurs_free_mergePred (hs.1.free z) hzx hz (y := y) (m := m) (a := a) (b := b)
    simp only [lookup_var, hzx, dite_false, capture, env_vars, Canon.lookup_sort_trim hf]
  apply Oracle.Det.step; intro qa hqa
  simp only [Oracle.rhsWith]
  refine decide_eq_true fun vs fuel r => ?_
  have hpw := hqa _ _ (det_binder hs.1 (x := x)
    (vars := env_vars (capture (.Env [] (env_vars (capture (.Env [] vars) (mergePred x s y m a b))))
      (.Forall [.Param x s] (.BooleanLiteral true)))) vs)
  simp only [mergePred, capture, env_vars] at hpw hlk ⊢
  rw [hpw]
  cases hp : binderOk okS vs
  · simp
  obtain ⟨vx, rfl, hvx⟩ : ∃ vx, vs = [vx] ∧ okS vx = true := by
    match vs, hp with
    | [vx], hp => exact ⟨vx, rfl, by simpa [okAll] using hp⟩
    | [], hp => simp [okAll] at hp
    | _ :: _ :: _, hp => simp [okAll] at hp
  simp only [param_ids, bind_all, append_env, Bool.not_true, Bool.false_or]
  have hev : (∀ qa n, eval_with O qa P true n (.Env [] (.Binding x vx :: sort_bindings
      (trim_vars (Expr.Forall [Param.Param x s] (mergeEq x y m a b)) []
        (sort_bindings (trim_vars (Expr.Forall [Param.Param x s] (mergeEq x y m a b)) [] vars)))))
      (mergeEq x y m a b) = .Ok (.BoolV true)) ∨ partialFns P = true ∧
      ∀ qa n, eval_with O qa P true n (.Env [] (.Binding x vx :: sort_bindings
      (trim_vars (Expr.Forall [Param.Param x s] (mergeEq x y m a b)) []
        (sort_bindings (trim_vars (Expr.Forall [Param.Param x s] (mergeEq x y m a b)) [] vars)))))
      (mergeEq x y m a b) = .Stuck := by
    have lx := fun w => (hlk y hxy.symm (by simp) w).trans hy
    have lm := fun w => (hlk m hxm.symm (by simp) w).trans hm
    have la := fun w => (hlk a hxa.symm (by simp) w).trans ha
    have lb := fun w => (hlk b hxb.symm (by simp) w).trans hb
    rcases hs.2 with hsD | ⟨hP, hst⟩
    · exact .inl fun qa n => eval_mergeEq hO hK hV (by simp [lookup_var]) (lx vx) (lm vx) (la vx)
        (lb vx) (hsD vx hvx) hks' hxs' hys'
        (lookE_of (Q := fun v => okV v = true) hd1 fun e he => (hxs e he).2)
        (lookE_of (Q := fun v => okV v = true) hd2 fun e he => (hys e he).2)
    · rcases eval_mergeEq_other hO (P := P) hV (vx := vx) (fun f k hk => hst f k vx hk hvx)
        hzs' hd2 with h | h
      · exact .inl fun qa n => h _ _ _ _ _ (by simp [lookup_var]) (lx vx) (lm vx) (la vx) (lb vx)
      · exact .inr ⟨hP, fun qa n => h _ _ _ _ _ (by simp [lookup_var]) (lx vx)⟩
  rcases hev with hev | ⟨hP, hev⟩
  · simp only [hev qa fuel]
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · by_cases hr : r = .BoolV true
      · subst hr; simp [value_holds_with]
      · simp [Ne.symm hr]
    · split
      · exact decide_eq_true ⟨0, by simp [hev]⟩
      · exact hqa _ _ (Oracle.Det.step fun qa' _ => by
          simp only [Oracle.rhsWith]
          exact decide_eq_true ⟨0, .BoolV true, by simp [hev, value_holds_with]⟩)
  · simp only [hev qa fuel]
    split
    · simp only [reduceCtorEq, decide_false, Bool.not_false, Bool.true_or, Bool.true_and]
      exact decide_eq_true ⟨0, by simp [hev]⟩
    · simp [partialFns] at hP

/-- The predicate holds of the merge of values of the types. -/
theorem det_holds {x y m a b : Id} (hxy : x ≠ y) (hxm : x ≠ m) (hxa : x ≠ a)
    (hxb : x ≠ b) {vars : List Binding} {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value}
    {xs ys : List MapEntry} {d1 d2 : Value}
    (hm : lookup_var vars m = .Ok (.SetV base ks)) (ha : lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1))
    (hb : lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2))
    (hy : lookup_var vars y = .Ok (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2))
    (h0 : setOkE K okK E (.SetV base ks) = true) (h1 : mapOkE K V okK okV E (.MapV kt1 vt1 xs d1) = true)
    (h2 : mapOkE K V okK okV E (.MapV kt2 vt2 ys d2) = true) :
    O.Det (.holds P (.Env [] vars) (mergePred x s y m a b)) true :=
  Oracle.Det.step fun qa hqa => by
    have hp := hqa _ _ (det_prop_holds hO hK hV hs hxy hxm hxa hxb hm ha hb hy h0 h1 h2)
    simp only [Oracle.rhsWith]
    refine decide_eq_true ⟨0, .PropV (mergePred x s y m a b) (capture (.Env [] vars)
      (mergePred x s y m a b)), ?_⟩
    simp only [mergePred] at hp ⊢
    simp [eval_with, value_holds_with, hp]

/-- The merge of values of the types is of the refined type of the result. -/
theorem det_refined {x y m a b : Id} (hxy : x ≠ y) (hxm : x ≠ m) (hxa : x ≠ a)
    (hxb : x ≠ b) (hym : y ≠ m) (hya : y ≠ a) (hyb : y ≠ b) {vars : List Binding}
    {base kt1 vt1 kt2 vt2 : Ty} {ks : List Value} {xs ys : List MapEntry} {d1 d2 : Value}
    (hm : lookup_var vars m = .Ok (.SetV base ks)) (ha : lookup_var vars a = .Ok (.MapV kt1 vt1 xs d1))
    (hb : lookup_var vars b = .Ok (.MapV kt2 vt2 ys d2))
    (h0 : setOkE K okK E (.SetV base ks) = true) (h1 : mapOkE K V okK okV E (.MapV kt1 vt1 xs d1) = true)
    (h2 : mapOkE K V okK okV E (.MapV kt2 vt2 ys d2) = true) :
    O.Det (.has_type P (.Env [] vars) (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2)
      (.RefinementType y (.MapType K V) (mergePred x s y m a b))) true :=
  Oracle.Det.step fun qa hqa => by
    have e1 := hqa _ _ (det_mapE hO hK hV.toTyDet (vars := vars)
      (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2))
    have e2 := hqa _ _ (det_holds hO hK hV hs hxy hxm hxa hxb (vars := .Binding y
      (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2) :: vars)
      (by simpa [lookup_var, Ne.symm hym] using hm) (by simpa [lookup_var, Ne.symm hya] using ha)
      (by simpa [lookup_var, Ne.symm hyb] using hb) (by simp [lookup_var]) h0 h1 h2)
    simp only [Oracle.rhsWith, env_bind, e1, e2,
      mapOkE_merge hK.equiv hK.dom_ok h0 h1 h2, Bool.and_self]
end

/-! ## The interpretation is a function value of its type -/

/-- The type of the function of merges, of the parameters `m`, `a` and `b`, of the result `y`, and
whose predicate binds `x` of the type `s`. -/
def mergeTy (K V s : Ty) (x y m a b : Id) : Ty :=
  .PiType [.Param m (.SetType K), .Param a (.MapType K V), .Param b (.MapType K V)]
    (.RefinementType y (.MapType K V) (mergePred x s y m a b))

/-- The parameters of the interpretation, `m`, `a` and `b`, of the types of those of the function. -/
def mergeParams (K V : Ty) (m a b : Id) : List Param :=
  [.Param m (.SetType K), .Param a (.MapType K V), .Param b (.MapType K V)]

theorem mergeTy_eq (K V s : Ty) (x y m a b : Id) : mergeTy K V s x y m a b =
    .PiType (mergeParams K V m a b) (.RefinementType y (.MapType K V) (mergePred x s y m a b)) := rfl

theorem interpClosure_merge {K V : Ty} (hK : erase K = K) (hV : erase V = V) (s : Ty) (x y m0 a0 b0 m a b : Id) :
    interpClosure (mergeTy K V s x y m0 a0 b0) [m, a, b] (mergeBody m a b) =
      .ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []) := by
  simp [interpClosure, mergeTy, interpParams, param_types, mergeParams, erase, hK, hV]

theorem param_ids_mergeParams (K V : Ty) (m a b : Id) : param_ids (mergeParams K V m a b) = [m, a, b] := by
  simp [mergeParams, param_ids]

/-- The type of functions of merges, without refinements. -/
def mergeFnTy (K V : Ty) : Ty :=
  .FunctionType [.SetType K, .MapType K V, .MapType K V] (.MapType K V)

theorem erase_mergeTy {K V s : Ty} (hK : erase K = K) (hV : erase V = V) {x y m a b : Id} :
    erase (mergeTy K V s x y m a b) = mergeFnTy K V := by
  simp [mergeTy, mergeFnTy, erase, erase_params, hK, hV]

/-- The oracle admits the merges of maps in `P`, at their type. -/
def MergeAdm (O : Oracle) (P : Program) (K V : Ty) : Prop :=
  ∀ m a b : Id, m ≠ a → m ≠ b → a ≠ b → O.admits P (mergeFnTy K V)
    (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) = true

/-- The interpretation type checks at the type of the function, whatever the lambdas `L`. -/
theorem admissible_merge {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {K V s : Ty}
    (hK : erase K = K) (hV : erase V = V) (hKs : subst_type [] K = K) (hVs : subst_type [] V = V)
    (hfo : fo_type ss (fo_sorts cs ss) K = true) (hKd : declared_type ss K = true)
    (hVd : declared_type ss V = true) {x y m0 a0 b0 : Id}
    {m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (L : List LambdaEntry) :
    admissible O (.Program fs cs ss is eq ft) L (mergeTy K V s x y m0 a0 b0)
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) = true := by
  simp only [admissible]
  refine decide_eq_true ⟨.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []), [], ?_⟩
  rw [Inox.Equivalent.eqv_refl]
  simp [instances_ok, value_checks, mergeTy, erase, erase_params, hK, hV,
    env_subst, subst_types, param_types, mergeParams, subst_type, hKs,
    hVs, type_of, mergeBody, zip_params, erase_all, append_params,
    ctx_type, erase_type, param_ids, Ne.symm hma, Ne.symm hmb, Ne.symm hab, pure_expr, reads_declared,
    program_sorts, declared_type, hKd, hVd, captured_typed, no_type_bindings, hfo]
  exact .inl ⟨⟨[], by simp [ctx_bound, ctx_covers, declared_params]⟩, by simp [is_type]⟩

/-- The values of the types of the parameters of the function of merges, position by position. -/
noncomputable abbrev mergeArgsOk (K V : Ty) (okK okV : Value → Bool) (E : Value → Value → Prop) :
    List Value → Bool :=
  okAll [setOkE K okK E, mapOkE K V okK okV E, mapOkE K V okK okV E]

/-- Arguments of the types of the parameters: a set and two maps of the types. -/
theorem mergeArgsOk_spec {K V : Ty} {okK okV : Value → Bool} {E : Value → Value → Prop}
    {vs : List Value} (h : mergeArgsOk K V okK okV E vs = true) :
    ∃ base ks kt1 vt1 xs d1 kt2 vt2 ys d2,
      vs = [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2] ∧
      setOkE K okK E (.SetV base ks) = true ∧ mapOkE K V okK okV E (.MapV kt1 vt1 xs d1) = true ∧
      mapOkE K V okK okV E (.MapV kt2 vt2 ys d2) = true := by
  match vs, h with
  | [v1, v2, v3], h =>
    simp only [mergeArgsOk, okAll, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨base, ks, e1⟩ := setOkE_shape h1
    obtain ⟨kt1, vt1, xs, d1, e2⟩ := mapOkE_shape h2
    obtain ⟨kt2, vt2, ys, d2, e3⟩ := mapOkE_shape h3
    subst e1 e2 e3
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, h1, h2, h3⟩
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp [mergeArgsOk, okAll] at h

section
variable (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
  {K V : Ty} {okK okV : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O P cs ss K okK D E) (hV : TyDet O P V okV)
include hO hK

/-- Inox decides the typing of sets of keys. -/
theorem tyDet_set : TyDet O P (.SetType K) (setOkE K okK E) where
  erase := by simp [erase, hK.erase]
  subst := by simp [subst_type, hK.subst]
  free z := by simp [occurs_free_type, hK.free z]
  declared := by simp [declared_type, hK.declared]
  det _ v := det_setE hO hK v

include hV

/-- Inox decides the typing of maps of keys. -/
theorem tyDet_map : TyDet O P (.MapType K V) (mapOkE K V okK okV E) where
  erase := by simp [erase, hK.erase, hV.erase]
  subst := by simp [subst_type, hK.subst, hV.subst]
  free z := by simp [occurs_free_type, hK.free z, hV.free z]
  declared := by simp [declared_type, hK.declared, hV.declared]
  det _ v := det_mapE hO hK hV v

theorem det_mergeParams {m a b : Id} {vars : List Binding} (vs : List Value) :
    O.Det (.params_have_types P (.Env [] vars) vs (mergeParams K V m a b))
      (mergeArgsOk K V okK okV E vs) :=
  det_params_list (.cons (tyDet_set hO hK) (.cons (tyDet_map hO hK hV) (.cons (tyDet_map hO hK hV) .nil))) vs

theorem det_mergeHaves {vars : List Binding} (vs : List Value) :
    O.Det (.have_types P (.Env [] vars) vs [.SetType K, .MapType K V, .MapType K V])
      (mergeArgsOk K V okK okV E vs) :=
  det_haves_list (.cons (tyDet_set hO hK) (.cons (tyDet_map hO hK hV) (.cons (tyDet_map hO hK hV) .nil))) vs

theorem erase_mergeParams (m a b : Id) :
    erase_params (O.resolve_params [] (mergeParams K V m a b)) =
      [.SetType K, .MapType K V, .MapType K V] := by
  simp [mergeParams, hO.resolve_params, Bridge.resolve_empty hO, erase_params, erase, hK.erase,
    hV.erase]

theorem erase_mergeParams_all (m a b : Id) :
    erase_all (O.resolve_all [] (param_types (mergeParams K V m a b))) =
      [.SetType K, .MapType K V, .MapType K V] := by
  simp [mergeParams, param_types, hO.resolve_all, Bridge.resolve_empty hO, erase_all, erase,
    hK.erase, hV.erase]
end


/-! ## The applications of the interpretation are typed -/

section
variable (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
  {K V s : Ty} {okK okV okS : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O P cs ss K okK D E) (hV : ValEq O P V okV) (hs : BinderOk O P s okS D)
include hO hK hV

omit hO hV in
theorem keys_of_ok {base kt vt : Ty} {ks : List Value} {es : List MapEntry} {d : Value}
    (h0 : setOkE K okK E (.SetV base ks) = true) (hm : mapOkE K V okK okV E (.MapV kt vt es d) = true) :
    (∀ k ∈ ks, D k) ∧ KeysIn D es :=
  ⟨fun k hk => hK.dom_ok _ ((setOkE_spec h0).2.1 k hk),
    fun e he => hK.dom_ok _ ((mapOkE_spec hm).2.2.2.1 e he).1⟩

/-- The applications of the interpretation to arguments of the types of the parameters have
values of the type of the result. -/
theorem det_pi_merge (hs : BinderOk O P s okS D) {x y m0 a0 b0 m a b : Id} (hma : m ≠ a)
    (hmb : m ≠ b) (hab : a ≠ b) (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0) (hxb : x ≠ b0)
    (hym : y ≠ m0) (hya : y ≠ a0) (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0) (hab0 : a0 ≠ b0) :
    O.Det (.pi_has_type P (.Env [] []) (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))
      (mergeParams K V m0 a0 b0) (.RefinementType y (.MapType K V) (mergePred x s y m0 a0 b0)))
      true :=
  Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith]
    refine decide_eq_true fun vs fuel r bs => ?_
    have e1 := hqa _ _ (det_mergeHaves hO hK hV.toTyDet (P := P) (vars := []) vs)
    have e2 := hqa _ _ (det_mergeParams hO hK hV.toTyDet (P := P) (m := m0) (a := a0) (b := b0)
      (vars := []) vs)
    simp only [env_vars, env_types, erase_mergeParams hO hK hV.toTyDet, Bridge.resolve_empty hO, erase,
      hK.erase, hV.erase, e1, e2]
    cases hp : mergeArgsOk K V okK okV E vs
    · simp
    obtain ⟨base, ks, kt1, vt1, xs, d1, kt2, vt2, ys, d2, rfl, h0, h1, h2⟩ := mergeArgsOk_spec hp
    obtain ⟨hks, hxs⟩ := keys_of_ok hK h0 h1
    obtain ⟨-, hys⟩ := keys_of_ok hK h0 h2
    rw [apply_merge hO hK (param_ids_mergeParams K V m a b) hma hmb hab hks hxs hys]
    by_cases hf : fuel ≤ 0
    · simp [hf]
    by_cases hr : r = .MapV kt2 vt2 (mergeE E ks xs d1 ys) d2
    · subst hr
      by_cases hbs : bs = [.Binding m0 (.SetV base ks), .Binding a0 (.MapV kt1 vt1 xs d1),
          .Binding b0 (.MapV kt2 vt2 ys d2)]
      · subst hbs
        have e3 := hqa _ _ (det_mapE hO hK hV.toTyDet (P := P) (vars := [])
          (.MapV kt2 vt2 (mergeE E ks xs d1 ys) d2))
        have e4 := hqa _ _ (det_refined hO hK hV hs hxy hxm hxa hxb hym hya hyb
          (vars := [.Binding m0 (.SetV base ks), .Binding a0 (.MapV kt1 vt1 xs d1),
            .Binding b0 (.MapV kt2 vt2 ys d2)])
          (by simp [lookup_var]) (by simp [lookup_var, Ne.symm hma0])
          (by simp [lookup_var, Ne.symm hmb0, Ne.symm hab0]) h0 h1 h2)
        simp [append_env, e3, e4, mapOkE_merge hK.equiv hK.dom_ok h0 h1 h2]
      · have : bind_all (param_ids (mergeParams K V m0 a0 b0))
            [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2] ≠ .Ok bs := by
          simp [mergeParams, param_ids, bind_all]
          exact fun h => hbs h.symm
        simp [this]
    · simp [hf, Ne.symm hr]

/-- The applications of the interpretation to arguments of the types of the parameters have
values. -/
theorem det_terminates_merge {m0 a0 b0 m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) :
    O.Det (.pi_terminates P (.Env [] []) (.ClosureV (mergeParams K V m a b) (mergeBody m a b)
      (.Env [] [])) (mergeParams K V m0 a0 b0)) true :=
  Oracle.Det.step fun qa hqa => by
    have e := fun vs => hqa _ _ (det_mergeParams hO hK hV.toTyDet (P := P) (m := m0) (a := a0)
      (b := b0) (vars := []) vs)
    obtain ⟨fs, cs', ss', is, eqs, ft⟩ := P
    cases ft
    · rfl
    simp only [Oracle.rhsWith]
    refine decide_eq_true fun vs => ?_
    rw [e vs]
    cases hp : mergeArgsOk K V okK okV E vs
    · simp
    obtain ⟨base, ks, kt1, vt1, xs, d1, kt2, vt2, ys, d2, rfl, h0, h1, h2⟩ := mergeArgsOk_spec hp
    obtain ⟨hks, hxs⟩ := keys_of_ok hK h0 h1
    obtain ⟨-, hys⟩ := keys_of_ok hK h0 h2
    simp only [Bool.not_true, Bool.false_or]
    exact decide_eq_true ⟨1, .MapV kt2 vt2 (mergeE E ks xs d1 ys) d2,
      by simp [apply_merge hO hK (fuel := 1) (param_ids_mergeParams K V m a b) hma hmb hab hks hxs hys]⟩
end

/-! ## The interpretation is congruent -/

section
variable (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
  {K : Ty} {okK : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O P cs ss K okK D E) {qa : Question → Bool} {n : Int}
include hK

omit hK in
theorem lookE_not_mem {x d : Value} : ∀ {es : List MapEntry}, ¬ memE E (es.map ekey) x →
    lookE E x d es = d
  | [], _ => rfl
  | .MapEntry k v :: rest, h => by
    have h1 : ¬ E k x := fun e => h ⟨k, by simp [ekey], e⟩
    have h2 : ¬ memE E (rest.map ekey) x := fun ⟨k', hk', e⟩ => h ⟨k', by simp [hk'], e⟩
    simp only [lookE, h1, ite_false]
    exact lookE_not_mem h2

omit hK in
theorem lookE_irrel {x d d' : Value} : ∀ {es : List MapEntry}, KeysIn D es →
    memE E (es.map ekey) x → lookE E x d es = lookE E x d' es
  | [], _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | .MapEntry k v :: rest, hs, h => by
    simp only [lookE]
    split
    · rfl
    · next hk =>
      refine lookE_irrel (keysIn_tail hs) ?_
      obtain ⟨k', hk', e⟩ := h
      simp only [List.map_cons, ekey, List.mem_cons] at hk'
      rcases hk' with rfl | hk'
      · exact absurd e hk
      · exact ⟨k', hk', e⟩

theorem same_member_E (hn : 0 < n) {v : Value} (hv : D v) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) →
      same_member_with O qa P n xs v = decide (memE E xs v)
  | [], _ => by simp [same_member_with, memE]
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    rw [same_member_with, hK.same qa n v x hn hv hx,
      same_member_E hn hv fun y hy => h y (List.mem_cons_of_mem _ hy)]
    have e : E v x ↔ E x v := ⟨hK.equiv.symm _ _ hv hx, hK.equiv.symm _ _ hx hv⟩
    by_cases h1 : E x v
    · simp [memE, e, h1]
    · simp only [e, h1, decide_false, Bool.false_or]
      exact decide_eq_decide.mpr (by simp [memE, h1])

theorem same_subset_E (hn : 0 < n) {ys : List Value} (hys : ∀ y ∈ ys, D y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) →
      same_subset_with O qa P n xs ys = decide (∀ x ∈ xs, memE E ys x)
  | [], _ => by simp [same_subset_with]
  | x :: xs, h => by
    rw [same_subset_with, same_member_E hK hn (h x List.mem_cons_self) hys,
      same_subset_E hn hys fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp

/-- Sets of keys are the same up to a positive depth where each element of one is equal to one of the
other. -/
theorem same_set_E (hn : 0 < n) {base base' : Ty} {xs ys : List Value}
    (hxs : ∀ x ∈ xs, D x) (hys : ∀ y ∈ ys, D y) :
    same_upto_with O qa P n (.SetV base xs) (.SetV base' ys) = true ↔
      (∀ x ∈ xs, memE E ys x) ∧ ∀ y ∈ ys, memE E xs y := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ n ≤ 0 by omega, ↓reduceDIte]
  simp only [same_subset_E hK hn hys hxs, same_subset_E hK hn hxs hys, Bool.and_eq_true,
    decide_eq_true_eq]

/-- Such sets have the same members. -/
theorem memE_of_same {xs ys : List Value} (hxs : ∀ x ∈ xs, D x) (hys : ∀ y ∈ ys, D y)
    (h : (∀ x ∈ xs, memE E ys x) ∧ ∀ y ∈ ys, memE E xs y) {z : Value} (hz : D z) :
    memE E xs z ↔ memE E ys z := by
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨y, hy, e'⟩ := h.1 x hx
    exact ⟨y, hy, hK.equiv.trans _ _ _ (hys y hy) (hxs x hx) hz e' e⟩
  · rintro ⟨y, hy, e⟩
    obtain ⟨x, hx, e'⟩ := h.2 y hy
    exact ⟨x, hx, hK.equiv.trans _ _ _ (hxs x hx) (hys y hy) hz e' e⟩

theorem same_key_E (hn : 0 < n) {k : Value} (hk : D k) :
    ∀ {seen : List MapEntry}, KeysIn D seen →
      same_key_with O qa P n seen k = decide (memE E (seen.map ekey) k)
  | [], _ => by simp [same_key_with, memE]
  | .MapEntry k2 v2 :: rest, h => by
    have h2 : D k2 := h _ List.mem_cons_self
    rw [same_key_with, hK.same qa n k k2 hn hk h2, same_key_E hn hk (keysIn_tail h)]
    have e : E k k2 ↔ E k2 k := ⟨hK.equiv.symm _ _ hk h2, hK.equiv.symm _ _ h2 hk⟩
    by_cases h1 : E k2 k
    · simp [memE, e, h1, ekey]
    · simp only [e, h1, decide_false, Bool.false_or]
      exact decide_eq_decide.mpr (by simp [memE, h1, ekey])

theorem same_entry_E (hn : 0 < n) {k v e : Value} (hk : D k) :
    ∀ {ys : List MapEntry}, KeysIn D ys →
      same_entry_with O qa P n ys e k v = same_upto_with O qa P n v (lookE E k e ys)
  | [], _ => by rw [same_entry_with]; rfl
  | .MapEntry k2 v2 :: rest, h => by
    have h2 : D k2 := h _ List.mem_cons_self
    rw [same_entry_with]
    simp only [hK.same qa n k k2 hn hk h2, same_entry_E hn hk (keysIn_tail h), lookE,
      decide_eq_true_eq]
    have e : E k k2 ↔ E k2 k := ⟨hK.equiv.symm _ _ hk h2, hK.equiv.symm _ _ h2 hk⟩
    by_cases hkk : E k2 k
    · simp [e, hkk]
    · simp [e, hkk]

/-- Entries are the same as those of `ys`, at a positive depth, at the keys that `seen` doesn't have. -/
theorem same_entries_E (hn : 0 < n) {ys : List MapEntry} {e : Value} (hys : KeysIn D ys) :
    ∀ {seen xs : List MapEntry}, KeysIn D seen → KeysIn D xs →
      (same_entries_of_with O qa P n seen xs ys e = true ↔
        ∀ k ∈ xs.map ekey, ¬ memE E (seen.map ekey) k →
          same_upto_with O qa P n (lookE E k e xs) (lookE E k e ys) = true)
  | seen, [], _, _ => by simp [same_entries_of_with]
  | seen, .MapEntry k v :: rest, hs, hx => by
    have h0 : D k := hx _ List.mem_cons_self
    have hr : KeysIn D rest := keysIn_tail hx
    have hs' : KeysIn D (.MapEntry k v :: seen) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact h0
      · exact hs e he
    rw [same_entries_of_with, Bool.and_eq_true, same_entries_E hn hys hs' hr,
      same_key_E hK hn h0 hs, same_entry_E hK hn h0 hys]
    have hmc : ∀ z, memE E (k :: seen.map ekey) z ↔
        E k z ∨ memE E (seen.map ekey) z := fun z => by simp [memE]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.map_cons, ekey, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ k' hk' hns
      by_cases hkk : E k k'
      · have hk'D : D k' := by
          rcases hk' with rfl | hk'
          · exact h0
          · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hk'; exact hr e' he'
        simp only [lookE, hkk, ite_true]
        have hns' : ¬ memE E (seen.map ekey) k := fun hm =>
          hns ((memE_congr hK.equiv h0 hk'D hkk (fun z hz => by
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp hz; exact hs e' he')).mp hm)
        have := h1.resolve_left hns'
        rwa [lookE_congr hK.equiv h0 hk'D hkk hys] at this
      · simp only [lookE, hkk, ite_false]
        rcases hk' with rfl | hk'
        · exact absurd (hK.equiv.refl _ h0) hkk
        exact h2 k' hk' (by rw [hmc]; exact fun h => h.elim hkk hns)
    · intro h
      refine ⟨?_, fun k' hk' hns => ?_⟩
      · by_cases hks : memE E (seen.map ekey) k
        · exact .inl hks
        · have := h k (.inl rfl) hks
          simp only [lookE, hK.equiv.refl _ h0, ite_true] at this
          exact .inr this
      · rw [hmc] at hns
        push Not at hns
        have := h k' (.inr hk') hns.2
        simpa [lookE, hns.1] using this

/-- Maps of keys are the same up to a positive depth where their defaults are, and their values at
the keys of each. -/
theorem same_map_E (hn : 0 < n) {kt vt kt' vt' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hxs : KeysIn D xs) (hys : KeysIn D ys) :
    same_upto_with O qa P n (.MapV kt vt xs d) (.MapV kt' vt' ys e) = true ↔
      (same_upto_with O qa P n d e = true ∨ ∃ fuel, keys_cover O P fuel kt xs ys = .Ok true) ∧
      (∀ k ∈ xs.map ekey, same_upto_with O qa P n (lookE E k d xs) (lookE E k e ys) = true) ∧
      (∀ k ∈ ys.map ekey, same_upto_with O qa P n (lookE E k e ys) (lookE E k d xs) = true) := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ n ≤ 0 by omega, ↓reduceDIte]
  have nil : KeysIn D [] := by simp [KeysIn]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, same_entries_E hK hn hys nil hxs,
    same_entries_E hK hn hxs nil hys, List.map_nil]
  have hnm : ∀ k, ¬ memE E ([] : List Value) k := fun k ⟨_, h, _⟩ => by cases h
  simp only [hnm, not_false_eq_true, forall_const]
  have kD : ∀ {zs : List MapEntry}, KeysIn D zs → ∀ k ∈ zs.map ekey, D k := fun h k hk => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hk; exact h e' he'
  have mm : ∀ {zs : List MapEntry} k, k ∈ zs.map ekey → KeysIn D zs → memE E (zs.map ekey) k :=
    fun k hk h => ⟨k, hk, hK.equiv.refl _ (kD h k hk)⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun k hk => ?_, fun k hk => ?_⟩
    · rw [lookE_irrel hxs (mm k hk hxs) (d' := e)]; exact h1 k hk
    · rw [lookE_irrel hys (mm k hk hys) (d' := d)]; exact h2 k hk
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, fun k hk => ?_, fun k hk => ?_⟩
    · rw [← lookE_irrel hxs (mm k hk hxs) (d := d)]; exact h1 k hk
    · rw [← lookE_irrel hys (mm k hk hys) (d := e)]; exact h2 k hk

/-- Where the comparisons at a depth are symmetric, maps that are the same have the same values at
every key. -/
theorem same_look_E (hn : 0 < n) {kt vt kt' vt' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hxs : KeysIn D xs) (hys : KeysIn D ys) {Q : Value → Prop} (hQd : Q d) (hQe : Q e)
    (hQx : ∀ z ∈ xs, Q (eval' z)) (hQy : ∀ z ∈ ys, Q (eval' z))
    (hsym : ∀ a b, Q a → Q b → same_upto_with O qa P n a b = same_upto_with O qa P n b a)
    (hkt : erase kt = K) (hxk : KeysIn (fun v => okK v = true) xs) (hyk : KeysIn (fun v => okK v = true) ys)
    (h : same_upto_with O qa P n (.MapV kt vt xs d) (.MapV kt' vt' ys e) = true) {k : Value}
    (hk : D k) (hko : okK k = true) : same_upto_with O qa P n (lookE E k d xs) (lookE E k e ys) = true := by
  obtain ⟨h0, h1, h2⟩ := (same_map_E hK hn hxs hys).mp h
  have kD : ∀ {zs : List MapEntry}, KeysIn D zs → ∀ k ∈ zs.map ekey, D k := fun h k hk => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hk; exact h e' he'
  by_cases hx : memE E (xs.map ekey) k
  · obtain ⟨k0, hk0, e0⟩ := hx
    have hk0D := kD hxs k0 hk0
    rw [← lookE_congr hK.equiv hk0D hk e0 hxs, ← lookE_congr hK.equiv hk0D hk e0 hys]
    exact h1 k0 hk0
  · by_cases hy : memE E (ys.map ekey) k
    · obtain ⟨k0, hk0, e0⟩ := hy
      have hk0D := kD hys k0 hk0
      rw [← lookE_congr hK.equiv hk0D hk e0 hxs, ← lookE_congr hK.equiv hk0D hk e0 hys,
        hsym _ _ (lookE_of hQd hQx) (lookE_of hQe hQy)]
      exact h2 k0 hk0
    · rw [lookE_not_mem hx, lookE_not_mem hy]
      refine h0.resolve_right fun ⟨fuel, hc⟩ => ?_
      obtain ⟨k0, hk0, e0⟩ := (hK.cover fuel kt xs ys hkt hxk hyk hc).1 k hko
      rw [List.map_append, List.mem_append] at hk0
      exact hk0.elim (fun h => hx ⟨k0, h, e0⟩) (fun h => hy ⟨k0, h, e0⟩)
end

section
variable (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
  {K V : Ty} {okK okV : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O P cs ss K okK D E) (hV : ValEq O P V okV)
include hO hK hV

/-- The interpretation is congruent: applied to arguments of the types of its parameters that are
the same at every depth, its results are the same at every depth. -/
theorem det_congruent_merge {m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) :
    O.Det (.congruent P (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))) true :=
  Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, env_types, erase_mergeParams_all hO hK hV.toTyDet]
    refine decide_eq_true fun vs ws => ?_
    rw [hqa _ _ (det_mergeHaves hO hK hV.toTyDet (P := P) (vars := []) vs),
      hqa _ _ (det_mergeHaves hO hK hV.toTyDet (P := P) (vars := []) ws)]
    cases hp : mergeArgsOk K V okK okV E vs
    · simp
    cases hq : mergeArgsOk K V okK okV E ws
    · simp
    obtain ⟨base, ks, kt1, vt1, xs, d1, kt2, vt2, ys, d2, rfl, h0, h1, h2⟩ := mergeArgsOk_spec hp
    obtain ⟨base', ks', kt1', vt1', xs', d1', kt2', vt2', ys', d2', rfl, h0', h1', h2'⟩ :=
      mergeArgsOk_spec hq
    by_cases hl : ∀ n, all_same_upto_with O qa P n
        [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2]
        [.SetV base' ks', .MapV kt1' vt1' xs' d1', .MapV kt2' vt2' ys' d2'] = true
    · obtain ⟨hks, hxs⟩ := keys_of_ok hK h0 h1
      obtain ⟨-, hys⟩ := keys_of_ok hK h0 h2
      obtain ⟨hks', hxs'⟩ := keys_of_ok hK h0' h1'
      obtain ⟨-, hys'⟩ := keys_of_ok hK h0' h2'
      obtain ⟨hkt1, -, od1, ox1, -⟩ := mapOkE_spec h1
      obtain ⟨hkt2, -, od2, oy1, -⟩ := mapOkE_spec h2
      obtain ⟨-, -, od1', ox1', -⟩ := mapOkE_spec h1'
      obtain ⟨-, -, od2', oy1', -⟩ := mapOkE_spec h2'
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      refine .inr (.inr ⟨1, .MapV kt2 vt2 (mergeE E ks xs d1 ys) d2,
        .MapV kt2' vt2' (mergeE E ks' xs' d1' ys') d2', ?_⟩)
      have hps : param_ids (mergeParams K V m a b) = [m, a, b] := by simp [mergeParams, param_ids]
      rw [apply_merge hO hK hps hma hmb hab hks hxs hys, apply_merge hO hK hps hma hmb hab hks' hxs' hys']
      simp only [show ¬ (1 : Int) ≤ 0 by omega, ite_false, decide_true, Bool.true_and,
        decide_eq_true_eq]
      intro n
      by_cases hn : n ≤ 0
      · rw [same_upto_with.eq_def]; simp [hn]
      have hn' : 0 < n := by omega
      have hln := hl n
      simp only [all_same_upto_with, Bool.and_true, Bool.and_eq_true] at hln
      obtain ⟨s0, s1, s2⟩ := hln
      have ek : ∀ z, D z → (memE E ks z ↔ memE E ks' z) := fun z hz =>
        memE_of_same hK hks hks' ((same_set_E hK hn' hks hks').mp s0) hz
      have Q := fun v => okV v = true
      have hsym : ∀ a b, okV a = true → okV b = true →
          same_upto_with O qa P n a b = same_upto_with O qa P n b a :=
        fun a b ha hb => hV.same_symm qa n a b ha hb
      have ex := fun k (hk : okK k = true) => same_look_E hK hn' hxs hxs' (Q := fun v => okV v = true) od1 od1'
        (fun z hz => (ox1 z hz).2) (fun z hz => (ox1' z hz).2) hsym hkt1 (fun z hz => (ox1 z hz).1)
        (fun z hz => (ox1' z hz).1) s1 (hK.dom_ok k hk) hk
      have ey := fun k (hk : okK k = true) => same_look_E hK hn' hys hys' (Q := fun v => okV v = true) od2 od2'
        (fun z hz => (oy1 z hz).2) (fun z hz => (oy1' z hz).2) hsym hkt2 (fun z hz => (oy1 z hz).1)
        (fun z hz => (oy1' z hz).1) s2 (hK.dom_ok k hk) hk
      have hz := keysIn_mergeE (E := E) hks hys (xs := xs) (d1 := d1)
      have hz' := keysIn_mergeE (E := E) hks' hys' (xs := xs') (d1 := d1')
      have kD : ∀ {zs : List MapEntry}, KeysIn D zs → ∀ k ∈ zs.map ekey, D k := fun h k hk => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hk; exact h e' he'
      have okz := keysIn_mergeE (D := fun v => okK v = true) (E := E) (setOkE_spec h0).2.1 (fun z hz => (oy1 z hz).1) (xs := xs) (d1 := d1)
      have okz' := keysIn_mergeE (D := fun v => okK v = true) (E := E) (setOkE_spec h0').2.1 (fun z hz => (oy1' z hz).1) (xs := xs') (d1 := d1')
      have kO : ∀ {zs : List MapEntry}, KeysIn (fun v => okK v = true) zs → ∀ k ∈ zs.map ekey, okK k = true :=
        fun h k hk => by obtain ⟨e', he', rfl⟩ := List.mem_map.mp hk; exact h e' he'
      have hlk : ∀ k, okK k = true → same_upto_with O qa P n (lookE E k d2 (mergeE E ks xs d1 ys))
          (lookE E k d2' (mergeE E ks' xs' d1' ys')) = true := by
        intro k hko
        have hk := hK.dom_ok k hko
        rw [lookE_merge hK.equiv hk hks hxs hys, lookE_merge hK.equiv hk hks' hxs' hys']
        by_cases hm : memE E ks k
        · simp only [hm, (ek k hk).mp hm, ite_true]; exact ex k hko
        · have hm' : ¬ memE E ks' k := fun h => hm ((ek k hk).mpr h)
          simp only [hm, hm', ite_false]; exact ey k hko
      have hokz : ∀ {ks xs ys d1}, (∀ k ∈ ks, D k) → KeysIn D ys → okV d1 = true →
          (∀ z ∈ xs, okV (eval' z) = true) → (∀ z ∈ ys, okV (eval' z) = true) →
          ∀ z ∈ mergeE E ks xs d1 ys, okV (eval' z) = true := by
        intro ks xs ys d1 _ _ hd hx hy z hz
        rcases mem_mergeE hz with hz | ⟨k, -, rfl⟩
        · exact hy z hz
        · exact lookE_of (Q := fun v => okV v = true) hd hx
      have hcov : ∀ x ∈ (ys ++ ys').map ekey,
          memE E ((mergeE E ks xs d1 ys ++ mergeE E ks' xs' d1' ys').map ekey) x := by
        intro x hx
        rw [List.map_append, List.mem_append] at hx
        rw [List.map_append]
        rcases hx with hx | hx
        · obtain ⟨k0, hk0, e0⟩ := memE_mergeE hK.equiv hks (xs := xs) (d1 := d1) hys x hx
          exact ⟨k0, List.mem_append_left _ hk0, e0⟩
        · obtain ⟨k0, hk0, e0⟩ := memE_mergeE hK.equiv hks' (xs := xs') (d1 := d1') hys' x hx
          exact ⟨k0, List.mem_append_right _ hk0, e0⟩
      refine (same_map_E hK hn' hz hz').mpr ⟨((same_map_E hK hn' hys hys').mp s2 |>.1).imp_right
          (fun ⟨f, hc⟩ => (hK.cover f kt2 ys ys' hkt2 (fun z hz => (oy1 z hz).1) (fun z hz => (oy1' z hz).1) hc).2 _ _
            okz okz' hcov),
        fun k hk => hlk k (kO okz k hk), fun k hk => ?_⟩
      rw [hsym _ _ (lookE_of (Q := fun v => okV v = true) od2' (hokz hks' hys' od1'
        (fun z hz => (ox1' z hz).2) (fun z hz => (oy1' z hz).2)))
        (lookE_of (Q := fun v => okV v = true) od2 (hokz hks hys od1 (fun z hz => (ox1 z hz).2)
        (fun z hz => (oy1 z hz).2)))]
      exact hlk k (kO okz' k hk)
    · simp [hl]
end

/-! ## The interpretation is typed -/

section
variable (hO : O.Sound) {fs : List FunDef} {is : List Interpretation} {eqs : FunctionEquality}
  {ft : FunctionTypes} {cs : List Constructor} {ss : List ADTSort}
  {K V s : Ty} {okK okV okS : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O (.Program fs cs ss is eqs ft) cs ss K okK D E)
  (hV : ValEq O (.Program fs cs ss is eqs ft) V okV)
  (hs : BinderOk O (.Program fs cs ss is eqs ft) s okS D)
include hO hK hV hs

/-- Inox types the interpretation at the type of the function, where the oracle admits it. -/
theorem det_has_type_merge (hadm : MergeAdm O (.Program fs cs ss is eqs ft) K V)
    {x y m0 a0 b0 m a b : Id} (hma : m ≠ a)
    (hmb : m ≠ b) (hab : a ≠ b) (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0) (hxb : x ≠ b0)
    (hym : y ≠ m0) (hya : y ≠ a0) (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0)
    (hab0 : a0 ≠ b0) :
    O.Det (.has_type (.Program fs cs ss is eqs ft) (.Env [] [])
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))
      (mergeTy K V s x y m0 a0 b0)) true :=
  Oracle.Det.step fun qa hqa => by
    have e1 := hqa _ _ (det_pi_merge hO hK hV hs hma hmb hab hxy hxm hxa hxb hym hya hyb
      hma0 hmb0 hab0)
    have e2 := hqa _ _ (det_terminates_merge hO hK hV (m0 := m0) (a0 := a0) (b0 := b0)
      hma hmb hab)
    have ea := admissible_merge (O := O) (fs := fs) (is := is) (eq := eqs) (ft := ft) (s := s)
      (x := x) (y := y) (m0 := m0) (a0 := a0) (b0 := b0) hK.erase hV.erase hK.subst hV.subst hK.fo
      hK.declared hV.declared hma hmb hab (O.lambdas (.Program fs cs ss is eqs ft))
    have ec := hqa _ _ (det_congruent_merge hO hK hV hma hmb hab)
    simp only [Oracle.rhsWith]
    simp only [env_types, Bridge.resolve_empty hO, admitted, ea, erase_mergeTy hK.erase hV.erase,
      hadm m a b hma hmb hab, Bool.or_true, Bool.and_true]
    rw [mergeTy_eq]
    simp [e1, e2, ec, erase_mergeParams hO hK hV.toTyDet, erase_mergeParams_all hO hK hV.toTyDet]
end


theorem ofTy_set_shape {cs : List Constructor} {ss : List ADTSort} {K : Ty} {v : Value}
    (h : OfTy cs ss (.SetType K) v) : ∃ base ks, v = .SetV base ks := by
  cases h; exact ⟨_, _, rfl⟩

theorem ofTy_map_shape {cs : List Constructor} {ss : List ADTSort} {K V : Ty} {v : Value}
    (h : OfTy cs ss (.MapType K V) v) : ∃ kt vt es d, v = .MapV kt vt es d := by
  cases h; exact ⟨_, _, _, _, rfl⟩

theorem ofTy_keys {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort} {K V : Ty}
    {okK : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop} (hK : KeyEq O P cs ss K okK D E)
    {base kt vt : Ty} {ks : List Value} {es : List MapEntry} {d : Value}
    (hs : OfTy cs ss (.SetType K) (.SetV base ks)) (hm : OfTy cs ss (.MapType K V) (.MapV kt vt es d)) :
    (∀ k ∈ ks, D k) ∧ KeysIn D es := by
  cases hs with | set h _ _ =>
  cases hm with | map hk _ _ _ _ _ =>
  exact ⟨fun k hk' => hK.dom_of _ (h k hk'), fun ⟨a, b⟩ he => hK.dom_of _ (hk a b he)⟩

section
variable (hO : O.Sound) {R : InputRead}
  {K V s : Ty} {okK okV okS : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O R.program R.ctors R.sorts K okK D E) (hV : ValEq O R.program V okV)
  (hs : BinderOk O R.program s okS D)
include hO hK hV hs

/-- The interpretation is a function value of the type of the function, as `FunTyped` asks. -/
theorem funTyped_merge (hadm : MergeAdm O R.program K V) {x y m0 a0 b0 m a b : Id}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0)
    (hxb : x ≠ b0) (hym : y ≠ m0) (hya : y ≠ a0) (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0)
    (hab0 : a0 ≠ b0) :
    FunTyped O R (mergeTy K V s x y m0 a0 b0)
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) := by
  refine ⟨?_, ?_⟩
  · have ea : admissible O R.program (O.lambdas R.program) (mergeTy K V s x y m0 a0 b0)
        (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) = true :=
      admissible_merge (fs := R.funs) (is := R.interps) hK.erase hV.erase hK.subst hV.subst
        hK.fo hK.declared hV.declared hma hmb hab _
    simp only [admitted, ea, erase_mergeTy hK.erase hV.erase, hadm m a b hma hmb hab, Bool.or_true,
      Bool.and_true]
  rw [mergeTy_eq]
  refine ⟨⟨_, _, _, rfl, ?_⟩, ?_⟩
  · simp only [env_types, erase_mergeParams_all hO hK hV.toTyDet, erase_mergeParams hO hK hV.toTyDet]
  intro vs hvs qa _ n r happ
  have hargs := args_ofTy hvs
  obtain ⟨v1, v2, v3, rfl, o1, o2, o3⟩ : ∃ v1 v2 v3, vs = [v1, v2, v3] ∧
      OfTy R.ctors R.sorts (.SetType K) v1 ∧ OfTy R.ctors R.sorts (.MapType K V) v2 ∧
      OfTy R.ctors R.sorts (.MapType K V) v3 := by
    simp only [mergeParams, param_types] at hargs
    match vs, hargs with
    | [v1, v2, v3], .cons o1 (.cons o2 (.cons o3 .nil)) => exact ⟨v1, v2, v3, rfl, o1, o2, o3⟩
  obtain ⟨base, ks, rfl⟩ := ofTy_set_shape o1
  obtain ⟨kt1, vt1, xs, d1, rfl⟩ := ofTy_map_shape o2
  obtain ⟨kt2, vt2, ys, d2, rfl⟩ := ofTy_map_shape o3
  obtain ⟨hks, hxs⟩ := ofTy_keys hK o1 o2
  obtain ⟨-, hys⟩ := ofTy_keys hK o1 o3
  rw [apply_merge hO hK (param_ids_mergeParams K V m a b) hma hmb hab hks hxs hys] at happ
  split at happ
  · cases happ
  cases happ
  refine ⟨ofTy_mergeE hK o1 o2 o3, fun hpt => ?_⟩
  have ep : O.params_have_types R.program (.Env [] []) _ (mergeParams K V m0 a0 b0) = _ :=
    hO.det (det_mergeParams hO hK hV.toTyDet (m := m0) (a := a0) (b := b0) (vars := [])
      [.SetV base ks, .MapV kt1 vt1 xs d1, .MapV kt2 vt2 ys d2])
  rw [ep] at hpt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e, h0, h1, h2⟩ := mergeArgsOk_spec hpt
  simp only [List.cons.injEq, Value.SetV.injEq, Value.MapV.injEq, and_true] at e
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩ := e
  refine ⟨[.Binding m0 (.SetV base ks), .Binding a0 (.MapV kt1 vt1 xs d1),
    .Binding b0 (.MapV kt2 vt2 ys d2)], by simp [mergeParams, param_ids, bind_all], ?_⟩
  exact hO.det (det_refined hO hK hV hs hxy hxm hxa hxb hym hya hyb
    (vars := append_env [.Binding m0 (.SetV base ks), .Binding a0 (.MapV kt1 vt1 xs d1),
      .Binding b0 (.MapV kt2 vt2 ys d2)] [])
    (by simp [append_env, lookup_var]) (by simp [append_env, lookup_var, Ne.symm hma0])
    (by simp [append_env, lookup_var, Ne.symm hmb0, Ne.symm hab0]) h0 h1 h2)

/-- The results of the merge are of the type of the result of the function, at all the arguments that
are of the types of its parameters as closures check them, where these are of the types as Inox
types them. -/
theorem refined_merge
    (hst : ∀ v, TCV O R.program (.SetType K) v → setOkE K okK E v = true)
    (hmt : ∀ v, TCV O R.program (.MapType K V) v → mapOkE K V okK okV E v = true)
    {x y m0 a0 b0 m a b : Id}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0)
    (hxb : x ≠ b0) (hym : y ≠ m0) (hya : y ≠ a0) (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0)
    (hab0 : a0 ≠ b0) :
    ResultsRefined O R (mergeTy K V s x y m0 a0 b0)
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) := by
  intro vs hvs n r happ
  have hargs := args_tcv hvs
  simp only [mergeTy, paramTys, param_types, erase_all, erase, hK.erase, hV.erase] at hargs
  cases hargs with | cons t1 hargs =>
  cases hargs with | cons t2 hargs =>
  cases hargs with | cons t3 hargs =>
  cases hargs
  have h0 := hst _ t1
  have h1 := hmt _ t2
  have h2 := hmt _ t3
  obtain ⟨base, ks, rfl⟩ := setOkE_shape h0
  obtain ⟨kt1, vt1, xs, d1, rfl⟩ := mapOkE_shape h1
  obtain ⟨kt2, vt2, ys, d2, rfl⟩ := mapOkE_shape h2
  obtain ⟨hks, hxs⟩ := keys_of_ok hK h0 h1
  obtain ⟨-, hys⟩ := keys_of_ok hK h0 h2
  rw [← apply_with_answer_eq, apply_merge hO hK (param_ids_mergeParams K V m a b) hma hmb hab hks
    hxs hys] at happ
  split at happ
  · cases happ
  cases happ
  intro bs hbs
  simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
  subst hbs
  exact hO.det (det_refined hO hK hV hs hxy hxm hxa hxb hym hya hyb
    (by simp [append_env, lookup_var]) (by simp [append_env, lookup_var, Ne.symm hma0])
    (by simp [append_env, lookup_var, Ne.symm hmb0, Ne.symm hab0]) h0 h1 h2)
end

/-! ## Keys and values of primitive types and type parameters -/

section
variable (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
include hO

/-- Values of one shape are the same up to any positive depth where they are equal. -/
theorem same_kind {qa : Question → Bool} {n : Int} (hn : 0 < n) {t : Ty} {a b : Value}
    (ha : kindOk t a = true) (hb : kindOk t b = true) :
    same_upto_with O qa P n a b = decide (a = b) := by
  rw [same_upto_with.eq_def]
  simp only [show ¬ n ≤ 0 by omega, ↓reduceDIte]
  have e := fun f => value_eq_kind hO (P := P) (f := f) ha hb
  cases t <;> cases a <;> simp only [kindOk, Bool.false_eq_true] at ha <;> simp [e]

omit hO in
theorem subst_type_key {t : Ty} (ht : keyTy t = true) : subst_type [] t = t := by
  cases t <;> simp_all [keyTy, subst_type, ctx_type]

omit hO in
theorem occurs_free_type_key {z : Id} {t : Ty} (ht : keyTy t = true) :
    occurs_free_type z t = false := by
  cases t <;> simp_all [keyTy, occurs_free_type]

omit hO in
/-- Inox decides the typing of values of primitive types and type parameters. -/
theorem tyDet_key {t : Ty} (ht : keyTy t = true) : TyDet O P t (keyOk t) where
  erase := erase_key ht
  subst := subst_type_key ht
  free _ := occurs_free_type_key ht
  declared := declared_key ht
  det _ v := det_key ht v

omit hO in
/-- A program counts a primitive type or a type parameter alike whatever its sorts and constructors. -/
theorem bounded_count_key {cs : List Constructor} {ss : List ADTSort} {K : Ty} (hK : keyTy K = true) (c : Int) :
    bounded_count ss cs c K = bounded_count [] [] c K := by
  cases K <;> simp only [keyTy, Bool.false_eq_true] at hK <;> simp [bounded_count, key_depth, count_upto]

omit hO in
theorem keysIn_entries {D : Value → Prop} {xs ys : List MapEntry} (hxs : KeysIn D xs) (hys : KeysIn D ys) :
    ∀ k v, MapEntry.MapEntry k v ∈ xs ++ ys → D k := fun _ _ h =>
  (List.mem_append.1 h).elim (hxs _) (hys _)

omit hO in
/-- `cover_typed` for the keys of entries. -/
theorem cover_entries {D : Value → Prop} {E : Value → Value → Prop} {xs ys : List MapEntry} {C : List MapEntry → List MapEntry → Prop}
    (h : (∀ k, D k → ∃ k0 v0, MapEntry.MapEntry k0 v0 ∈ xs ++ ys ∧ E k0 k) ∧
      ∀ zs ws : List MapEntry, (∀ k v, MapEntry.MapEntry k v ∈ zs ++ ws → D k) →
        (∀ k v, MapEntry.MapEntry k v ∈ xs ++ ys → ∃ k0 v0, MapEntry.MapEntry k0 v0 ∈ zs ++ ws ∧ E k0 k) → C zs ws) :
    (∀ k, D k → memE E ((xs ++ ys).map ekey) k) ∧ ∀ zs ws, KeysIn D zs → KeysIn D ws →
      (∀ x ∈ (xs ++ ys).map ekey, memE E ((zs ++ ws).map ekey) x) → C zs ws := by
  refine ⟨fun k hk => ?_, fun zs ws hzs hws hc => h.2 zs ws (keysIn_entries hzs hws) fun k v hm => ?_⟩
  · obtain ⟨k0, v0, hm, e⟩ := h.1 k hk
    exact ⟨k0, List.mem_map.2 ⟨_, hm, rfl⟩, e⟩
  · obtain ⟨k0, hk0, e⟩ := hc k (List.mem_map.2 ⟨_, hm, rfl⟩)
    obtain ⟨⟨k1, v1⟩, hm1, rfl⟩ := List.mem_map.1 hk0
    exact ⟨k1, v1, hm1, e⟩

/-- Keys of a primitive type or a type parameter: the equality of the semantics compares them as
values. -/
theorem keyEq_key {K : Ty} (hK : keyTy K = true) :
    KeyEq O P cs ss K (keyOk K) (fun v => kindOk K v = true) (· = ·) where
  toTyDet := tyDet_key hK
  fo := fo_type_key hK
  dom_ok _ h := keyOk_kind hK h
  dom_of _ h := ofTy_kind hK h
  equiv := ⟨fun _ _ => rfl, fun _ _ _ _ h => h.symm, fun _ _ _ _ _ _ h1 h2 => h1.trans h2⟩
  value_eq _ _ _ ha hb := value_eq_kind hO ha hb
  same _ _ _ _ hn ha hb := same_kind hO hn ha hb
  noFun _ ha := contains_function_kind ha
  prim _ _ _ _ _ := Iff.rfl
  uniform _ _ ha hb := eqPrim_kind ha hb
  cover fuel kt xs ys hkt hxs hys hc := by
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    have hv : ∀ {cs' ss'} f a b, keyOk K a = true → keyOk K b = true →
        O.value_eq (.Program fs cs' ss' is eqs ft) f a b = .Ok (decide (a = b)) := fun f a b ha hb =>
      value_eq_kind hO (keyOk_kind hK ha) (keyOk_kind hK hb)
    refine cover_entries (cover_typed (cs' := []) (ss' := []) (u := K) hO
      (.ofAll (hv · · ·) (by simp)
        (fun _ _ _ _ h => decide_eq_true (of_decide_eq_true h).symm) (by simp +contextual)) (by intro _ _ _ _ _ h; cases h)
      (fun c => ?_) (fun f a b ha hb => by rw [hv f a b ha hb, hv f a b ha hb])
      (fun v hv j m hm => ?_) (keysIn_entries hxs hys) hc)
    · rw [hkt]; exact bounded_count_key hK c
    · cases K <;> simp only [keyTy, Bool.false_eq_true] at hK <;> first
        | exact .prim rfl hv
        | (rw [count_upto.eq_def] at hm; cases hm)

/-- Values of a primitive type or a type parameter. -/
theorem valEq_key {V : Ty} (hV : keyTy V = true) : ValEq O P V (keyOk V) where
  toTyDet := tyDet_key hV
  refl f v hv := by
    rw [value_eq_kind hO (keyOk_kind hV hv) (keyOk_kind hV hv)]; simp
  same_symm qa n a b ha hb := by
    by_cases hn : 0 < n
    · rw [same_kind hO hn (keyOk_kind hV ha) (keyOk_kind hV hb),
        same_kind hO hn (keyOk_kind hV hb) (keyOk_kind hV ha)]
      exact decide_eq_decide.mpr eq_comm
    · rw [same_upto_with.eq_def, same_upto_with.eq_def]; simp [show n ≤ 0 by omega]

/-- The bound variable of the predicate over keys of a primitive type or a type parameter: of a
type of the same shape, or of another primitive type or type parameter where quantifiers skip stuck
instances. -/
theorem binderOk_key {s K : Ty} (hs : keyTy s = true)
    (h : subKey s K = true ∨ partialFns P = true) :
    BinderOk O P s (keyOk s) (fun v => kindOk K v = true) := by
  refine ⟨tyDet_key hs, ?_⟩
  cases hsk : subKey s K
  · exact .inr ⟨by simpa [hsk] using h, fun f k v hk hv => value_eq_other hO hs hsk hk hv⟩
  · exact .inl fun v hv => subKey_keyOk hsk hv
end

/-! ## Keys and values of plain first-order types

Keys and values of types of `plainTy` that are first-order (`FoTy`): tuples, sets and maps of such
types, datatypes of sorts without invariants and custom equalities whose fields are of such types,
with or without type parameters, the primitive types and type parameters. Their typing is
structural (`fixed_plain`), and the equality of the semantics compares them by their normal forms
(`value_eq_canonD`, `same_fo`). -/

section Plain

mutual
theorem subst_plain {ss : List ADTSort} {S : List Id} {bd : Id → Bool} :
    ∀ {T : Ty}, PlainTy.plainTy ss S bd T = true → subst_type [] T = T
  | .TypeParameter _, _ => by simp [subst_type, ctx_type]
  | .TupleType _, h => by
    simp only [PlainTy.plainTy] at h
    simp only [subst_type, subst_plains h]
  | .SetType _, h => by
    simp only [PlainTy.plainTy] at h
    simp only [subst_type, subst_plain h]
  | .BagType _, h => by
    simp only [PlainTy.plainTy] at h
    simp only [subst_type, subst_plain h]
  | .MapType _ _, h => by
    simp only [PlainTy.plainTy, Bool.and_eq_true] at h
    simp only [subst_type, subst_plain h.1, subst_plain h.2]
  | .ADTType _ _, h => by
    simp only [PlainTy.plainTy, Bool.and_eq_true] at h
    simp only [subst_type, subst_plains h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _ => rfl
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [PlainTy.plainTy, PlainTy.primTy] at h

theorem subst_plains {ss : List ADTSort} {S : List Id} {bd : Id → Bool} :
    ∀ {Ts : List Ty}, PlainTy.plainTys ss S bd Ts = true → subst_types [] Ts = Ts
  | [], _ => rfl
  | _ :: _, h => by
    simp only [PlainTy.plainTys, Bool.and_eq_true] at h
    simp only [subst_types, subst_plain h.1, subst_plains h.2]
end

mutual
theorem free_plain {ss : List ADTSort} {S : List Id} {bd : Id → Bool} (z : Id) :
    ∀ {T : Ty}, PlainTy.plainTy ss S bd T = true → occurs_free_type z T = false
  | .TypeParameter _, _ => rfl
  | .TupleType _, h => by
    simp only [PlainTy.plainTy] at h
    simp only [occurs_free_type, free_plains z h]
  | .SetType _, h => by
    simp only [PlainTy.plainTy] at h
    simp only [occurs_free_type, free_plain z h]
  | .BagType _, h => by
    simp only [PlainTy.plainTy] at h
    simp only [occurs_free_type, free_plain z h]
  | .MapType _ _, h => by
    simp only [PlainTy.plainTy, Bool.and_eq_true] at h
    simp only [occurs_free_type, free_plain z h.1, free_plain z h.2, Bool.or_false]
  | .ADTType _ _, h => by
    simp only [PlainTy.plainTy, Bool.and_eq_true] at h
    simp only [occurs_free_type, free_plains z h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _ => rfl
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [PlainTy.plainTy, PlainTy.primTy] at h

theorem free_plains {ss : List ADTSort} {S : List Id} {bd : Id → Bool} (z : Id) :
    ∀ {Ts : List Ty}, PlainTy.plainTys ss S bd Ts = true → occurs_free_types z Ts = false
  | [], _ => rfl
  | _ :: _, h => by
    simp only [PlainTy.plainTys, Bool.and_eq_true] at h
    simp only [occurs_free_types, free_plain z h.1, free_plains z h.2, Bool.or_false]
end

theorem same_arity_of_length : ∀ {xs : List Id} {ts : List Ty}, xs.length = ts.length →
    same_arity xs ts = true
  | [], [], _ => rfl
  | _ :: xs, _ :: ts, h => same_arity_of_length (xs := xs) (ts := ts) (by simpa using h)
  | [], _ :: _, h | _ :: _, [], h => by simp at h

mutual
/-- Plain types are declared. -/
theorem declared_plain {ss : List ADTSort} {S : List Id} {bd : Id → Bool} :
    ∀ {T : Ty}, PlainTy.plainTy ss S bd T = true → declared_type ss T = true
  | .TupleType _, h => by
    simp only [PlainTy.plainTy] at h
    simp only [declared_type, declared_plains h]
  | .SetType _, h | .BagType _, h => by
    simp only [PlainTy.plainTy] at h
    simp only [declared_type, declared_plain h]
  | .MapType _ _, h => by
    simp only [PlainTy.plainTy, Bool.and_eq_true] at h
    simp only [declared_type, declared_plain h.1, declared_plain h.2, Bool.and_self]
  | .ADTType _ _, h => by
    simp only [PlainTy.plainTy, Bool.and_eq_true] at h
    have hs := h.1.2
    simp only [PlainTy.sortArity] at hs
    simp only [declared_type, declared_plains h.2, Bool.and_true]
    split at hs
    · next hk => simp only [hk, same_arity_of_length (beq_iff_eq.mp hs)]
    · cases hs
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _ => rfl
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [PlainTy.plainTy, PlainTy.primTy] at h

theorem declared_plains {ss : List ADTSort} {S : List Id} {bd : Id → Bool} :
    ∀ {Ts : List Ty}, PlainTy.plainTys ss S bd Ts = true → declared_types ss Ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [PlainTy.plainTys, Bool.and_eq_true] at h
    simp only [declared_types, declared_plain h.1, declared_plains h.2, Bool.and_self]
end

set_option linter.unusedTactic false in
/-- Values of a type without refinements are primitive values alike, and those are their own normal
forms. -/
theorem eqPrim_valTy {cs : List Constructor} {ss : List ADTSort} {K : Ty} {a b : Value}
    (hK : ∀ x u p, K ≠ .RefinementType x u p) (ha : valTy cs ss K a = true)
    (hb : valTy cs ss K b = true) :
    eqPrim a = eqPrim b ∧ (eqPrim a = true → canonD a = a ∧ canonD b = b) := by
  cases K
  case RefinementType x u p => exact absurd rfl (hK x u p)
  all_goals (cases a <;> simp [valTy, baseV] at ha <;> cases b <;> simp [valTy, baseV] at hb <;>
    simp [eqPrim, canonD])

theorem plain_ne_refine {ss : List ADTSort} {S : List Id} {bd : Id → Bool} {K : Ty}
    (hK : PlainTy.plainTy ss S bd K = true) : ∀ x u p, K ≠ .RefinementType x u p := by
  rintro x u p rfl; simp [PlainTy.plainTy, PlainTy.primTy] at hK

set_option smartUnfolding false in
theorem same_upto_with_withAnswers (qa : Question → Bool) :
    same_upto_with (O.withAnswers qa) = same_upto_with O := by
  with_unfolding_all rfl

/-- The typing at a plain type, as Inox decides it in the empty environment. -/
noncomputable def plainOk (O : Oracle) (P : Program) (T : Ty) (v : Value) : Bool :=
  O.has_type P (.Env [] []) v T

variable (hO : O.Sound) {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
include hO

/-- Inox decides the typing of values of plain types. -/
theorem tyDet_plain {T : Ty} (hT : PlainTy.Plain (.Program fs cs ss is eqs ft) T) :
    TyDet O (.Program fs cs ss is eqs ft) T (plainOk O (.Program fs cs ss is eqs ft) T) where
  erase := PlainTy.erase_plain hT
  subst := subst_plain hT
  free z := free_plain z hT
  declared := declared_plain hT
  det vars v := PlainTy.fixed_plain hO hT (sizeOf v + 1) [] vars T v (Nat.lt_succ_self _)
    (Inox.Bridge.resolve_empty hO T)

/-- `same-upto` at a positive depth compares values of first-order types by their normal forms,
whatever the answers. -/
theorem same_plain {P : Program} {T : Ty} (hT : FoTy P T) (hTk : FoKeys P T) {qa : Question → Bool} {n : Int}
    (hn : 0 < n) {a b : Value} (ha : valTy (pCs P) (pSs P) T a = true)
    (hb : valTy (pCs P) (pSs P) T b = true) :
    same_upto_with O qa P n a b = decide (canonD a = canonD b) := by
  have e := same_fo (O := O.withAnswers qa) (P := P) (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    hn hT hTk ha hb
  simp only [sameR, ← same_upto_with_answer, Oracle.answer_withAnswers] at e
  rw [same_upto_with_withAnswers] at e
  exact Bool.eq_iff_iff.mpr (by simpa using e)

/-- Keys of a plain first-order type: the equality of the semantics compares them by their normal
forms. -/
theorem keyEq_plain {K : Ty} (hK : PlainTy.Plain (.Program fs cs ss is eqs ft) K)
    (hfo : FoTy (.Program fs cs ss is eqs ft) K) (hfk : FoKeys (.Program fs cs ss is eqs ft) K)
    (hS : ValueCount.SortsInhabited ss cs) :
    KeyEq O (.Program fs cs ss is eqs ft) cs ss K (plainOk O (.Program fs cs ss is eqs ft) K)
      (fun v => valTy cs ss K v = true) (fun a b => canonD a = canonD b) where
  toTyDet := tyDet_plain hO hK
  fo := by rw [fo_type_eq, fo_sorts_eq]; exact hfo
  dom_ok _ h := PlainTy.valTy_of_plain hO hK h
  dom_of _ h := PlainTy.valTy_of_ofTy_plain hK hfo h
  equiv := ⟨fun _ _ => rfl, fun _ _ _ _ h => h.symm, fun _ _ _ _ _ _ h1 h2 => h1.trans h2⟩
  value_eq _ _ _ ha hb := value_eq_canonD hO.toSoundRest hfo hfk ha hb
  same _ _ _ _ hn ha hb := same_plain hO hfo hfk hn ha hb
  noFun _ ha := fo_no_closure hfo ha
  prim a b ha hb hp := by
    obtain ⟨e1, e2⟩ := (eqPrim_valTy (plain_ne_refine hK) ha hb).2 hp
    rw [e1, e2]
  uniform _ _ ha hb := (eqPrim_valTy (plain_ne_refine hK) ha hb).1
  cover fuel kt xs ys hkt hxs hys hc := by
    have hD : ∀ {v}, plainOk O (.Program fs cs ss is eqs ft) K v = true → valTy cs ss K v = true :=
      fun h => PlainTy.valTy_of_plain hO hK h
    refine cover_entries (cover_typed (cs' := cs) (ss' := ss) (u := K) hO
      (.ofAll (fun f a b ha hb => value_eq_canonD hO.toSoundRest hfo hfk (hD ha) (hD hb)) (by simp)
        (fun _ _ _ _ h => decide_eq_true (of_decide_eq_true h).symm) (by simp +contextual)) hS (fun c => by rw [hkt]) (fun _ _ _ _ _ => rfl)
      (fun v hv j m hm => valTy_typed (PlainTy.erase_plain hK) (hD hv) hm) (keysIn_entries hxs hys) hc)

/-- Values of a plain first-order type. -/
theorem valEq_plain {V : Ty} (hV : PlainTy.Plain (.Program fs cs ss is eqs ft) V)
    (hfo : FoTy (.Program fs cs ss is eqs ft) V) (hfk : FoKeys (.Program fs cs ss is eqs ft) V) :
    ValEq O (.Program fs cs ss is eqs ft) V (plainOk O (.Program fs cs ss is eqs ft) V) where
  toTyDet := tyDet_plain hO hV
  refl _ v h := by
    have hv := PlainTy.valTy_of_plain hO hV h
    rw [value_eq_canonD hO.toSoundRest hfo hfk hv hv]; simp
  same_symm qa n a b ha hb := by
    have ha' := PlainTy.valTy_of_plain hO hV ha
    have hb' := PlainTy.valTy_of_plain hO hV hb
    by_cases hn : 0 < n
    · rw [same_plain hO hfo hfk hn ha' hb', same_plain hO hfo hfk hn hb' ha']
      exact decide_eq_decide.mpr eq_comm
    · rw [same_upto_with.eq_def, same_upto_with.eq_def]; simp [show n ≤ 0 by omega]
/-- The equality of the semantics is stuck at a value of a plain type that isn't primitive, nor a type
parameter, and a primitive value or a value of a type parameter. -/
theorem value_eq_plain_key {P : Program} {f : Int} {S : List Id} {bd : Id → Bool}
    {K s : Ty} {a b : Value} (hp : PlainTy.plainTy ss S bd K = true) (hK : keyTy K = false)
    (ha : valTy cs ss K a = true) (hs : keyTy s = true) (hb : keyOk s b = true) :
    O.value_eq P f a b = .Stuck := by
  have hsh := (shape_kind (keyOk_kind hs hb)).2
  rw [hO.value_eq]
  cases K <;> simp only [keyTy, PlainTy.plainTy, PlainTy.primTy, Bool.false_eq_true,
    Bool.true_eq_false] at hK hp <;> cases a <;> simp [valTy, baseV] at ha <;>
    cases b <;> simp_all [shape]

/-- The bound variable of the predicate over keys of a plain type that isn't primitive, nor a type
parameter, of a primitive type or a type parameter, where quantifiers skip stuck instances: the
equality of the semantics is stuck at its values and the keys. -/
theorem binderOk_plain {K s : Ty} (hK : PlainTy.Plain (.Program fs cs ss is eqs ft) K)
    (hk : keyTy K = false) (hs : keyTy s = true) (h : partialFns (.Program fs cs ss is eqs ft) = true) :
    BinderOk O (.Program fs cs ss is eqs ft) s (keyOk s) (fun v => valTy cs ss K v = true) :=
  ⟨tyDet_key hs, .inr ⟨h, fun _ _ _ ha hb => value_eq_plain_key hO hK hk ha hs hb⟩⟩

omit hO in
theorem fieldAt_tcv {tparams : List Id} {Ts : List Ty} {fields : List Param}
    (hF : ∀ p ∈ fields, erase (paramTy p) = paramTy p ∧
      PlainTy.plainTy ss (PlainTy.plainSorts cs ss) (fun _ => true)
        (Inox.Encoded.fieldAt tparams Ts (paramTy p)) = true) (p : Param) (hp : p ∈ fields) :
    erase (esubst (fun x => (tparams.zip Ts).lookup x) (paramTy p)) =
      Inox.Encoded.fieldAt tparams Ts (paramTy p) := by
  unfold esubst
  rw [(hF p hp).1]
  exact PlainTy.erase_plain (hF p hp).2

/-- **The values of type-checked closures of a type of `plainTy` are of the type**, as Inox types
them without type bindings: the type tells the shapes of the values, and `TCV` keeps the elements
of sets and bags and the keys of maps distinct, and the multiplicities of bags positive, as the
typing asks. -/
theorem plainOk_of_tcv {T : Ty} (hT : PlainTy.Plain (.Program fs cs ss is eqs ft) T) {v : Value}
    (h : TCV O (.Program fs cs ss is eqs ft) T v) :
    plainOk O (.Program fs cs ss is eqs ft) T v = true := by
  unfold plainOk
  have go : ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n →
      PlainTy.Plain (.Program fs cs ss is eqs ft) T → TCV O (.Program fs cs ss is eqs ft) T v →
      O.has_type (.Program fs cs ss is eqs ft) (.Env [] []) v T = true := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro v T hv hT h
      have wf : ∀ {A : Ty}, PlainTy.Plain (.Program fs cs ss is eqs ft) A → ∀ {m : Nat}
          (x : Value), sizeOf x < m → O.WF (.has_type (.Program fs cs ss is eqs ft) (.Env [] []) x A) :=
        fun hA m x hx => (PlainTy.fixed_plain hO hA m).nil_wf hO [] hx
      have r0 := Inox.Bridge.resolve_empty hO
      have prim : PlainTy.primTy T = true →
          O.has_type (.Program fs cs ss is eqs ft) (.Env [] []) v T = true := by
        intro hp
        rw [hO.has_type _ _ _ _ (wf hT v (Nat.lt_succ_self _))]
        have hb : baseV T v = true := by
          cases T <;> simp only [PlainTy.primTy, Bool.false_eq_true] at hp <;> cases h <;> assumption
        have e := PlainTy.prim_has_type_base hp v
        cases T <;> simp only [PlainTy.primTy, Bool.false_eq_true] at hp <;> exact e.trans hb
      cases T
      case TypeParameter a =>
        rw [hO.has_type _ _ _ _ (wf hT v (Nat.lt_succ_self _))]
        cases h with
        | base h => cases v <;> simp_all [baseV, env_types, lookup_type]
      case TupleType Ts =>
        cases h with
        | base h => simp [baseV] at h
        | @tuple Ts xs h =>
        have tup : ∀ (Ts : List Ty) (xs : List Value), sizeOf (Value.TupleV xs) < n + 1 →
            PlainTy.Plain (.Program fs cs ss is eqs ft) (.TupleType Ts) →
            TCVL O (.Program fs cs ss is eqs ft) Ts xs →
            O.has_type (.Program fs cs ss is eqs ft) (.Env [] []) (.TupleV xs) (.TupleType Ts) =
              true := by
          intro Ts
          induction Ts with
          | nil =>
            intro xs _ _ h
            cases h
            exact (Inox.Encoded.nil_typed hO _ _ _).2.2 rfl
          | cons A As ihs =>
            intro xs hv hT h
            cases h with
            | @cons _ _ u us h1 h2 =>
            simp only [PlainTy.Plain, PlainTy.plainTy, PlainTy.plainTys, Bool.and_eq_true] at hT
            have hA : PlainTy.Plain (.Program fs cs ss is eqs ft) A := hT.1
            have hAs : PlainTy.Plain (.Program fs cs ss is eqs ft) (.TupleType As) := by
              simpa only [PlainTy.Plain, PlainTy.plainTy] using hT.2
            have hs := Inox.Encoded.tuple_size (v := u) (vs := us)
            rw [Inox.Encoded.tuple_iff hO (wf hA) (wf hAs)]
            exact ⟨u, us, rfl, ih u A (by omega) hA h1, ihs us (by omega) hAs h2⟩
        exact tup Ts xs hv hT h
      case SetType A =>
        have hA : PlainTy.Plain (.Program fs cs ss is eqs ft) A := by
          simpa only [PlainTy.Plain, PlainTy.plainTy] using hT
        cases h with
        | base h => simp [baseV] at h
        | @set A t xs h hok hAk =>
        simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [Inox.SetOps.set_iff hO (wf hA)]
        refine ⟨t, xs, rfl, by simp only [env_types, r0]; exact hok.1, fun x hm => ?_, hAk.out⟩
        have := Inox.SetOps.set_size t hm
        exact ih x A (by omega) hA (tcve_iff.mp h x hm)
      case BagType A =>
        have hA : PlainTy.Plain (.Program fs cs ss is eqs ft) A := by
          simpa only [PlainTy.Plain, PlainTy.plainTy] using hT
        cases h with
        | base h => simp [baseV] at h
        | @bag A t xs h ht hAk =>
        obtain ⟨-, hpos, hd⟩ := hAk.out
        rw [Inox.Bags.bag_iff hO (wf hA)]
        refine ⟨t, xs, rfl, by simp only [env_types, r0]; exact ht, fun x k hm => ⟨hpos x k hm, ?_⟩,
          hd⟩
        have := Inox.Bags.bag_size t hm
        exact ih x A (by omega) hA (tcvba_iff.mp h x k hm)
      case MapType K V =>
        simp only [PlainTy.Plain, PlainTy.plainTy, Bool.and_eq_true] at hT
        have hK : PlainTy.Plain (.Program fs cs ss is eqs ft) K := hT.1
        have hV : PlainTy.Plain (.Program fs cs ss is eqs ft) V := hT.2
        cases h with
        | base h => simp [baseV] at h
        | @map K V k t xs d h hd hok hAk =>
        obtain ⟨hok, ht⟩ := hok
        simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [Inox.SetOps.map_iff hO (wf hK) (wf hV)]
        have hds := Inox.SetOps.default_size d xs k t
        refine ⟨k, t, xs, d, rfl, by simp only [env_types, r0]; exact hok.1,
          by simp only [env_types, r0]; exact ht, ih d V (by omega) hV hd, fun a b hm => ?_, hAk.out⟩
        have hs := Inox.SetOps.map_size (d := d) k t hm
        have hab := tcvm_iff.mp h a b hm
        exact ⟨ih a K (by omega) hK hab.1, ih b V (by omega) hV hab.2⟩
      case ADTType s Ts =>
        have w := wf hT v (Nat.lt_succ_self _)
        cases h with
        | base h => simp [baseV] at h
        | @adt s Ts c t xs Fs hF hfs _ hta =>
        subst t
        rw [hO.has_type _ _ _ _ w]
        have r0s := Inox.Bridge.resolve_all_empty hO Ts
        have hTs : erase_all Ts = Ts := by
          simp only [PlainTy.Plain, PlainTy.plainTy, Bool.and_eq_true] at hT
          exact PlainTy.erase_plains hT.2
        simp only [pCs, pSs, ctorTys] at hF
        split at hF
        · next c0 s2 fields s0 tparams inv eqf hc hs =>
          split at hF
          · next hcond =>
            simp only [Option.some.injEq] at hF
            subst hF
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, -⟩ := hcond
            obtain ⟨rfl, hl, hF⟩ := PlainTy.plain_fields (cs := cs) (ss := ss) hT hc hs
            have size : ∀ v ∈ xs, sizeOf v < n := fun v hv' => by
              have := List.sizeOf_lt_of_mem hv'
              simp at hv
              omega
            obtain ⟨β, dβ, hb⟩ := PlainTy.plain_params hO hl (fun p hp => (hF p hp).1)
              (fun p hp => PlainTy.fixed_plain hO (P := .Program fs cs ss is eqs ft)
                (T := Inox.Encoded.fieldAt tparams Ts (paramTy p)) (hF p hp).2 n) size r0s
            have eβ : O.params_have_types (.Program fs cs ss is eqs ft)
              (.Env (bind_types tparams Ts []) []) xs fields = β := hO.det dβ
            have key : ∀ (ps : List Param) (ys : List Value), (∀ p ∈ ps, p ∈ fields) →
                (∀ y ∈ ys, sizeOf y < n) →
                TCVL O (.Program fs cs ss is eqs ft) (erase_all
                  ((param_types ps).map (esubst fun x => (tparams.zip Ts).lookup x))) ys →
                List.Forall₂ (fun v p => O.has_type (.Program fs cs ss is eqs ft) (.Env [] []) v
                  (Inox.Encoded.fieldAt tparams Ts (paramTy p)) = true) ys ps := by
              intro ps
              induction ps with
              | nil => intro ys _ _ h; cases h; exact .nil
              | cons p ps ihp =>
                intro ys hps hys h
                obtain ⟨x, F⟩ := p
                simp only [param_types, List.map_cons, erase_all_cons] at h
                cases h with
                | @cons _ _ y ys h1 h2 =>
                have e := fieldAt_tcv hF _ (hps _ (.head _))
                simp only [paramTy] at e
                rw [e] at h1
                exact .cons (ih y _ (hys _ (.head _)) (hF _ (hps _ (.head _))).2 h1)
                  (ihp ys (fun q hq => hps q (.tail _ hq)) (fun z hz => hys z (.tail _ hz)) h2)
            simp only [env_types, r0s, hc, hs, decide_true, Bool.true_and, hTs, eβ,
              hb.2 (key fields xs (fun _ h => h) size hfs)]
          · cases hF
        · cases hF
      all_goals first
        | exact prim (by simpa only [PlainTy.Plain, PlainTy.plainTy] using hT)
  exact go (sizeOf v + 1) v T (Nat.lt_succ_self _) hT h
end Plain

theorem keyOk_of_tcv {O : Oracle} {P : Program} {t : Ty} {v : Value} (ht : keyTy t = true)
    (h : TCV O P t v) : keyOk t v = true := by
  cases h with
  | base h =>
    cases t <;> cases v <;>
      simp_all [keyTy, baseV, keyOk, prim_has_type, value_in_range, fp_bits_ok]
  | _ => simp [keyTy] at ht

/-- A set that closures check at the type of the keys is one of the type, where Inox types the
keys that closures check: `TCV` asks the elements to be distinct as the semantics compares them. -/
theorem setOkE_of_tcv (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
    {K : Ty} {okK : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
    (hK : KeyEq O P cs ss K okK D E) (hk : ∀ x, TCV O P K x → okK x = true) {v : Value}
    (h : TCV O P (.SetType K) v) : setOkE K okK E v = true := by
  cases h with
  | base h => simp [baseV] at h
  | @set _ t xs h hok hA =>
    have he := fun x hx => hk x (tcve_iff.mp h x hx)
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq, hK.erase] at hok
    have hA' : ∃ n, distinct_values O P n xs = .Ok true := hA.out
    obtain ⟨n, hd⟩ := hA'
    rw [distinctE_eq hO hK fun x hx => hK.dom_ok _ (he x hx)] at hd
    simp only [setOkE, hok.1, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    exact ⟨he, by simpa using hd⟩

/-- `setOkE_of_tcv` for maps, where Inox also types the values that closures check. -/
theorem mapOkE_of_tcv (hO : O.Sound) {P : Program} {cs : List Constructor} {ss : List ADTSort}
    {K V : Ty} {okK okV : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
    (hK : KeyEq O P cs ss K okK D E) (hV : ValEq O P V okV) (hk : ∀ x, TCV O P K x → okK x = true)
    (hv : ∀ x, TCV O P V x → okV x = true) {v : Value} (h : TCV O P (.MapType K V) v) :
    mapOkE K V okK okV E v = true := by
  cases h with
  | base h => simp [baseV] at h
  | @map _ _ k t xs d h hd hok hA =>
    have he : ∀ e ∈ xs, okK (ekey e) = true ∧ okV (eval' e) = true := fun ⟨a, b⟩ hm =>
      (tcvm_iff.mp h a b hm).imp (hk _) (hv _)
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq, hK.erase, hV.erase] at hok
    have hA' : ∃ n, distinct_values O P n (map_keys xs) = .Ok true := hA.out
    obtain ⟨n, hdi⟩ := hA'
    have hks : ∀ x ∈ xs.map ekey, D x := fun x hx => by
      obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hx
      exact hK.dom_ok _ (he e hm).1
    rw [map_keys_eq, distinctE_eq hO hK hks] at hdi
    simp only [mapOkE, hok.1.1, hok.2, hv d hd, decide_true, Bool.true_and, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq]
    exact ⟨he, by simpa using hdi⟩

/-! ## The check of the type of the function of merges -/

/-- The types of the keys of merges that the check takes: primitive types and type parameters, and,
of `wide`, the plain first-order types of the program (`PlainTy.plainTy`, `FoTy`). -/
def mergeKeyTy (wide : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (K : Ty) : Bool :=
  keyTy K || wide K && PlainTy.plainTy ss (PlainTy.plainSorts cs ss) (fun _ => true) K &&
    foTy ss (foSorts cs ss) K && foKeys cs ss K && ValueCount.sortsInhabitedB ss cs

/-- The types of the values of merges that the check takes: the same as those of keys. -/
def mergeValTy (wide : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (V : Ty) : Bool :=
  mergeKeyTy wide cs ss V

/-- The type of the bound variable of the predicate that the check takes: the type of the keys, or,
for keys of a primitive type or a type parameter, one of the same shape, or, where `skips`,
quantifiers skip stuck instances, a primitive type or a type parameter, whose values are stuck against
the keys. -/
def mergeBinderTy (skips : Bool) (s K : Ty) : Bool :=
  keyTy s && (subKey s K || skips) || tyBeq s K

/-- The bound variable of the predicate of the type of the keys. -/
theorem binderOk_self {P : Program} {cs : List Constructor} {ss : List ADTSort} {K : Ty}
    {okK : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
    (hK : KeyEq O P cs ss K okK D E) : BinderOk O P K okK D :=
  ⟨hK.toTyDet, .inl hK.dom_ok⟩

/-- Keys and values of the types that the check takes are as the merges ask, and Inox types those
that closures check. -/
theorem mergeTcv_of (hO : O.Sound) {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {wide : Ty → Bool}
    {K V s : Ty} (hK : mergeKeyTy wide cs ss K = true) (hV : mergeValTy wide cs ss V = true)
    (hs : mergeBinderTy (partialFns (.Program fs cs ss is eqs ft)) s K = true) :
    ∃ (okK : Value → Bool) (D : Value → Prop) (E : Value → Value → Prop) (okV okS : Value → Bool),
      KeyEq O (.Program fs cs ss is eqs ft) cs ss K okK D E ∧ ValEq O (.Program fs cs ss is eqs ft) V okV ∧
      BinderOk O (.Program fs cs ss is eqs ft) s okS D ∧
      (∀ x, TCV O (.Program fs cs ss is eqs ft) K x → okK x = true) ∧
      (∀ x, TCV O (.Program fs cs ss is eqs ft) V x → okV x = true) := by
  have hV' : ∃ okV, ValEq O (.Program fs cs ss is eqs ft) V okV ∧
      ∀ x, TCV O (.Program fs cs ss is eqs ft) V x → okV x = true := by
    simp only [mergeValTy, mergeKeyTy, Bool.or_eq_true, Bool.and_eq_true] at hV
    rcases hV with hV | ⟨⟨⟨⟨-, hp⟩, hfo⟩, hfk⟩, -⟩
    · exact ⟨_, valEq_key hO hV, fun _ h => keyOk_of_tcv hV h⟩
    · exact ⟨_, valEq_plain hO hp hfo (FoKeys.of_foKeys hfk), fun _ h => plainOk_of_tcv hO hp h⟩
  obtain ⟨okV, hV', htV⟩ := hV'
  simp only [mergeBinderTy, Bool.or_eq_true, Bool.and_eq_true] at hs
  cases hk : keyTy K
  · simp only [mergeKeyTy, hk, Bool.false_or, Bool.and_eq_true] at hK
    obtain ⟨⟨⟨⟨-, hp⟩, hfo⟩, hfk⟩, hS⟩ := hK
    have hKe := keyEq_plain hO (fs := fs) (is := is) (eqs := eqs) (ft := ft) hp hfo (FoKeys.of_foKeys hfk)
      (ValueCount.sortsInhabitedB_sound hS)
    rcases hs with ⟨hs1, hsk | hsk⟩ | hs
    · cases hk.symm.trans (subKey_keyTy hsk).2
    · exact ⟨_, _, _, _, _, hKe, hV', binderOk_plain hO hp hk hs1 hsk,
        fun _ h => plainOk_of_tcv hO hp h, htV⟩
    cases tyBeq_eq _ _ hs
    exact ⟨_, _, _, _, _, hKe, hV', binderOk_self hKe,
      fun _ h => plainOk_of_tcv hO hp h, htV⟩
  · have hKe := keyEq_key hO (P := .Program fs cs ss is eqs ft) (cs := cs) (ss := ss) hk
    rcases hs with ⟨hs1, hs2⟩ | hs
    · exact ⟨_, _, _, _, _, hKe, hV', binderOk_key hO hs1 hs2, fun _ h => keyOk_of_tcv hk h, htV⟩
    · cases tyBeq_eq _ _ hs
      exact ⟨_, _, _, _, _, hKe, hV', binderOk_self hKe, fun _ h => keyOk_of_tcv hk h, htV⟩

/-- Keys and values of the types that the check takes are as the merges ask. -/
theorem mergeOk_of (hO : O.Sound) {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {wide : Ty → Bool}
    {K V s : Ty} (hK : mergeKeyTy wide cs ss K = true) (hV : mergeValTy wide cs ss V = true)
    (hs : mergeBinderTy (partialFns (.Program fs cs ss is eqs ft)) s K = true) :
    MergeOk O (.Program fs cs ss is eqs ft) cs ss K V s := by
  obtain ⟨okK, D, E, okV, okS, h1, h2, h3, -⟩ := mergeTcv_of hO hK hV hs
  exact ⟨okK, D, E, okV, okS, h1, h2, h3⟩

/-- The type of the function of merges, of keys and values of the types that the check takes, whose
bound variable is of a type that it takes, where `skips`, quantifiers skip stuck instances, and whose
names are distinct: the check that `mergeInterp_typed` asks of the type of the uninterpreted
function. -/
def mergeTyOk (wide : Ty → Bool) (skips : Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  match T with
  | .PiType [.Param m (.SetType K), .Param a (.MapType _ V), .Param b _]
      (.RefinementType y _ (.Forall [.Param x s] _)) =>
    mergeKeyTy wide cs ss K && mergeValTy wide cs ss V && mergeBinderTy skips s K &&
      decide [x, y, m, a, b].Nodup && tyBeq T (mergeTy K V s x y m a b)
  | _ => false

theorem mergeTyOk_spec {wide : Ty → Bool} {skips : Bool} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : mergeTyOk wide skips cs ss T = true) :
    ∃ K V s x y m a b, T = mergeTy K V s x y m a b ∧ mergeKeyTy wide cs ss K = true ∧
      mergeValTy wide cs ss V = true ∧ mergeBinderTy skips s K = true ∧ [x, y, m, a, b].Nodup := by
  unfold mergeTyOk at h
  split at h
  · next m K a _ V b _ y _ x s _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hK, hV⟩, hs⟩, hn⟩, he⟩ := h
    exact ⟨K, V, s, x, y, m, a, b, tyBeq_eq _ _ he, hK, hV, hs, hn⟩
  · cases h

/-! ## The interpretation is typed -/

/-- The interpretation of the function of merges as the merge of its parameters `m`, `a` and
`b` is typed at the type `T` of the function, as `InputRead.InterpsTyped` asks of each
interpretation: where `T` passes `mergeTyOk`, the closure that the interpretation is at `T` is a
function value of `T` for `FunTyped`, and Inox types it so. -/
theorem mergeInterp_typed (hO : O.Sound) {R : InputRead} {wide : Ty → Bool}
    (hadm : ∀ K V, mergeKeyTy wide R.ctors R.sorts K = true → mergeValTy wide R.ctors R.sorts V = true →
      MergeAdm O R.program K V) {T : Ty}
    (hT : mergeTyOk wide (partialFns R.program) R.ctors R.sorts T = true) {m a b : Id} (hn : [m, a, b].Nodup) :
    FunTyped O R T (interpClosure T [m, a, b] (mergeBody m a b)) ∧
      O.has_type R.program (.Env [] []) (interpClosure T [m, a, b] (mergeBody m a b)) T = true := by
  obtain ⟨K, V, s, x, y, m0, a0, b0, rfl, hK, hV, hs, hn0⟩ := mergeTyOk_spec hT
  obtain ⟨okK, D, E, okV, okS, hK', hV', hs'⟩ := mergeOk_of hO hK hV hs
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hn hn0
  obtain ⟨⟨hma, hmb⟩, hab⟩ := hn
  obtain ⟨⟨hxy, hxm, hxa, hxb⟩, ⟨hym, hya, hyb⟩, ⟨hma0, hmb0⟩, hab0⟩ := hn0
  simp only [interpClosure_merge hK'.erase hV'.erase]
  exact ⟨funTyped_merge hO hK' hV' hs' (hadm _ _ hK hV) hma hmb hab hxy hxm hxa hxb hym hya hyb hma0 hmb0 hab0,
    hO.det (det_has_type_merge hO hK' hV' hs' (hadm _ _ hK hV) hma hmb hab hxy hxm hxa hxb hym hya
      hyb hma0 hmb0 hab0)⟩

/-- The results of the merge are of the type of the result of the function, at all the arguments that
are of the types of its parameters as closures check them: Inox types the keys and the values that
closures check (`mergeTcv_of`), and the sets and maps that closures check are of distinct keys
(`setOkE_of_tcv`, `mapOkE_of_tcv`). -/
theorem mergeInterp_refined (hO : O.Sound) {R : InputRead} {T : Ty} {wide : Ty → Bool}
    (hT : mergeTyOk wide (partialFns R.program) R.ctors R.sorts T = true) {m a b : Id}
    (hn : [m, a, b].Nodup) :
    ResultsRefined O R T (interpClosure T [m, a, b] (mergeBody m a b)) := by
  obtain ⟨K, V, s, x, y, m0, a0, b0, rfl, hK, hV, hs, hn0⟩ := mergeTyOk_spec hT
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hn hn0
  obtain ⟨⟨hma, hmb⟩, hab⟩ := hn
  obtain ⟨⟨hxy, hxm, hxa, hxb⟩, ⟨hym, hya, hyb⟩, ⟨hma0, hmb0⟩, hab0⟩ := hn0
  obtain ⟨_, _, _, _, _, hKe, hVe, hs', htK, htV⟩ := mergeTcv_of hO hK hV hs
  simp only [interpClosure_merge hKe.erase hVe.erase]
  exact refined_merge hO hKe hVe hs' (fun _ h => setOkE_of_tcv hO hKe htK h)
    (fun _ h => mapOkE_of_tcv hO hKe hVe htK htV h)
    hma hmb hab hxy hxm hxa hxb hym hya hyb hma0 hmb0 hab0

/-! ## Inputs whose uninterpreted functions are those of merges -/

/-- An interpretation that is the merge of its three distinct parameters. -/
def mergeInterpOk : Interpretation → Bool
  | .Interpretation _ _ ps _ _ (.MapMerge (.Variable m) (.Variable a) (.Variable b)) =>
    decide (ps = [m, a, b]) && decide [m, a, b].Nodup
  | _ => false

theorem mergeInterpOk_spec {f : Id} {tps : List Ty} {ps : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (h : mergeInterpOk (.Interpretation f tps ps pts r b) = true) :
    ∃ m a c, ps = [m, a, c] ∧ b = mergeBody m a c ∧ [m, a, c].Nodup := by
  unfold mergeInterpOk at h
  split at h
  · next m a c heq =>
    cases heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨m, a, c, h.1, rfl, h.2⟩
  · simp at h

/-- The interpretations `is` are merges, and the uninterpreted functions of `R` that they interpret are
of the type of a function of merges at the type arguments of each. -/
def mergesTypedCheck (wide : Ty → Bool) (R : InputRead) (is : List Interpretation) : Bool :=
  is.all fun i => mergeInterpOk i && match i with
    | .Interpretation f tps _ _ _ _ => R.unintTys.all fun (g, tparams, T) =>
      g != f || tparams.length != tps.length ||
        mergeTyOk wide (!R.total) R.ctors R.sorts (tyAt (tparams.zip tps) T)

/-- The interpretations `is` are merges that are typed (`mergesTypedCheck`), and the uninterpreted
functions of `R` have type parameters: then `is` is typed as `InputRead.InterpsTyped` asks, where the
contracts of `R` hold (`interpsTyped_of_merges`). -/
def mergesOnlyCheck (wide : Ty → Bool) (R : InputRead) (is : List Interpretation) : Bool :=
  R.unintTys.all (fun (_, tparams, _) => !tparams.isEmpty) && mergesTypedCheck wide R is

/-- `mergesOnlyCheck`, where the functions of the input have no contracts to hold. -/
def interpsTypedCheck (wide : Ty → Bool) (R : InputRead) (is : List Interpretation) : Bool :=
  R.contracts.isEmpty && mergesOnlyCheck wide R is

theorem partialFns_program (R : InputRead) : partialFns R.program = !R.total := by
  unfold InputRead.program; cases R.total <;> rfl

/-- The merges of `mergesTypedCheck` are of the types of the uninterpreted functions that they interpret,
whatever the interpretations of the input. -/
theorem mergesTyped_of_check (hO : O.Sound) {R : InputRead} {is : List Interpretation} {wide : Ty → Bool}
    (hadm : ∀ K V, mergeKeyTy wide R.ctors R.sorts K = true → mergeValTy wide R.ctors R.sorts V = true →
      MergeAdm O R.program K V)
    (h : mergesTypedCheck wide R is = true) {f : Id} {tparams : List Id} {T : Ty}
    (hf : (f, tparams, T) ∈ R.unintTys) {tps : List Ty} {ps : List Id} {pts : List Ty} {r : Ty}
    {b : Expr} (hb : Interpretation.Interpretation f tps ps pts r b ∈ is) (hl : tparams.length = tps.length) :
    let T' := tyAt (tparams.zip tps) T
    FunTyped O R T' (interpClosure T' ps b) ∧
      O.has_type R.program (.Env [] []) (interpClosure T' ps b) T' = true ∧
      ResultsRefined O R T' (interpClosure T' ps b) := by
  simp only [mergesTypedCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hm, hT⟩ := h _ hb
  obtain ⟨m, a, c, rfl, rfl, hn⟩ := mergeInterpOk_spec hm
  have hT := hT _ hf
  simp only [bne_self_eq_false, hl, Bool.false_or] at hT
  have hT1 : mergeTyOk wide (partialFns R.program) R.ctors R.sorts (tyAt (tparams.zip tps) T) = true := by
    rw [partialFns_program]; exact hT
  obtain ⟨h1, h2⟩ := mergeInterp_typed hO hadm hT1 hn
  exact ⟨h1, h2, mergeInterp_refined hO hT1 hn⟩

theorem interpsTyped_of_merges (hO : O.Sound) {R : InputRead} {is : List Interpretation} {wide : Ty → Bool}
    (hadm : ∀ K V, mergeKeyTy wide R.ctors R.sorts K = true → mergeValTy wide R.ctors R.sorts V = true →
      MergeAdm O { R with interps := is }.program K V)
    (h : mergesOnlyCheck wide R is = true) (hC : InputRead.ContractsHold O { R with interps := is }) :
    InputRead.InterpsTyped O { R with interps := is } := by
  simp only [mergesOnlyCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hu, hi⟩ := h
  refine ⟨hC, fun f T hf => ?_, fun f tparams T hf tps ps _ _ b hb hl =>
    have h := mergesTyped_of_check (R := { R with interps := is }) hO hadm hi hf hb hl
    ⟨h.1, h.2.1, fun _ => h.2.2⟩⟩
  have := hu _ hf
  simp at this

theorem interpsTyped_of_check (hO : O.Sound) {R : InputRead} {is : List Interpretation}
    {wide : Ty → Bool}
    (hadm : ∀ K V, mergeKeyTy wide R.ctors R.sorts K = true → mergeValTy wide R.ctors R.sorts V = true →
      MergeAdm O { R with interps := is }.program K V)
    (h : interpsTypedCheck wide R is = true) :
    InputRead.InterpsTyped O { R with interps := is } := by
  simp only [interpsTypedCheck, Bool.and_eq_true, List.isEmpty_iff] at h
  refine interpsTyped_of_merges hO hadm h.2 fun c hm => ?_
  have hm : c ∈ R.contracts := hm
  rw [h.1] at hm; cases hm

end Inox.BagInput.MergeTyped
