/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.MapCount
public import Inox.KeysInf
public import Inox.KeyCountDepth
public import Inox.CountBridge
public import Inox.CountsSame
public import Inox.ValueCount
public import Inox.Typing
import all Inox.Semantics

@[expose] public section


/-!
# The equality of values, in a program with quotients

A quotient is a sort with an equivalence (`sort_equality`), and the semantics compares two of
its values by calling the equivalence on their representations (`value_eq`). Without quotients,
the comparison of two values never runs out of fuel and is an equivalence on the values of each
type that has an equality. With them, it calls the program, and it is an equivalence only if the
equivalences of the quotients are.

`Laws O P Rep` states that they are: on the representations `Rep f tps` of the values of the
quotients whose equivalence is `f`, at the type arguments `tps`, `f` gives a Boolean with some
fuel, and is reflexive, symmetric and transitive. `Rep` is a parameter, so that the laws can be
stated on the representations of the values of the quotient's type (`Inox/Quotient/Laws.lean`),
or on any set that contains them.

Under the laws, the comparison is an equivalence on the values of each shape (`HasS`): the values
that are compared without functions and propositions, of the same kind position by position. A
comparison has a result from some fuel on, which more fuel doesn't change (`Ev`, from the
monotonicity of `Inox/MonoAll.lean`): `veq_total`. Its results are an equivalence: `veq_refl`,
`veq_symm` and `veq_eucl`, from which `veq_trans`. The fields of the values of a sort without an
equivalence have the shapes `F c tps` given for their constructor `c` and type arguments `tps`,
whatever they are, and two bags of a shape have distinct elements.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The sort of the constructor `c`. -/
def ctorSort : Program → Id → Option Id
  | .Program _ cs _ _ _ _, c =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s _) => some s
    | _ => none

/-- Two constructors of a sort have the equality of the sort. -/
theorem sort_equality_same {P : Program} {c d s : Id} (hc : ctorSort P c = some s)
    (hd : ctorSort P d = some s) : sort_equality P c = sort_equality P d := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [ctorSort] at hc hd
  simp only [sort_equality]
  split at hc
  · rename_i s1 _ h1
    split at hd
    · rename_i s2 _ h2
      cases hc; cases hd
      rw [h1, h2]
    · cases hd
  · cases hc

/-- The kinds of data, with the width and the sign of the bit-vectors and the format of the
floating-point numbers. `none` is of no value. -/
inductive Kind : Type where
  | int | bool | unit | char | real | str | rm | none
  | bv (signed : Bool) (w : Int)
  | fp (e s : Int)
  | generic (x : Id)
  deriving DecidableEq

/-- The kind of a value that is compared as data: values of different kinds are not
compared. -/
def baseKind : Value → Option Kind
  | .IntV _ => some .int
  | .BoolV _ => some .bool
  | .UnitV => some .unit
  | .CharV _ => some .char
  | .RealV _ _ => some .real
  | .StringV _ => some .str
  | .BVV s w _ => some (.bv s w)
  | .FPV e s _ => some (.fp e s)
  | .RoundingModeV _ => some .rm
  | .GenericV x _ => some (.generic x)
  | _ => none

/-- The characters and the bits of bit-vectors are in the ranges of their types. -/
def inRange : Value → Bool
  | .CharV c => decide (0 ≤ c) && decide (c < 65536)
  | .BVV _ w x => decide (0 ≤ x) && decide (x < pow2 w)
  | _ => true

/-- The shapes of the values that are compared: of a kind of data, tuples, sets, bags and maps of
values of shapes, and the values of a sort at type arguments. -/
inductive Shape : Type where
  | base (k : Kind)
  | tuple (ss : List Shape)
  | set (s : Shape)
  | bag (s : Shape)
  | map (kt : Ty) (k v : Shape)
  | adt (s : Id) (tps : List Ty)

mutual
/-- The type of the keys of a shape that every program counts alike, and whose values of the shape
are all values of the type: the Booleans, the unit, the characters, the rounding modes and the
bit-vectors, whose values of a base shape are in the range of their type (`inRange`), and the
tuples of these. -/
def finShape : Shape → Option Ty
  | .base .bool => some .BooleanType
  | .base .unit => some .UnitType
  | .base .char => some .CharType
  | .base .rm => some .RoundingModeType
  | .base (.bv s w) => some (.BVType s w)
  | .tuple ss => (finShapes ss).map .TupleType
  | _ => none
/-- The types of `finShape` of the shapes of the list, where all have one. -/
def finShapes : List Shape → Option (List Ty)
  | [] => some []
  | s :: ss => match finShape s, finShapes ss with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

mutual
theorem finShape_bitKey : ∀ {k : Shape} {t : Ty}, finShape k = some t → KeyCount.bitKey t = true
  | .tuple ss, t, h => by
    simp only [finShape] at h
    cases hs : finShapes ss with
    | none => rw [hs] at h; cases h
    | some ts =>
      rw [hs] at h; cases h; simp only [KeyCount.bitKey]; exact finShapes_bitKeys hs
  | .base k, t, h => by
    cases k <;> simp only [finShape, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl
  | .set _, _, h | .bag _, _, h | .map _ _ _, _, h | .adt _ _, _, h => by simp [finShape] at h

theorem finShapes_bitKeys : ∀ {ss : List Shape} {ts : List Ty}, finShapes ss = some ts →
    KeyCount.bitKeys ts = true
  | [], ts, h => by simp only [finShapes, Option.some.injEq] at h; subst h; rfl
  | s :: ss, ts, h => by
    simp only [finShapes] at h
    cases h1 : finShape s <;> cases h2 : finShapes ss <;> simp only [h1, h2, reduceCtorEq] at h
    simp only [Option.some.injEq] at h; subst h
    simp only [KeyCount.bitKeys, finShape_bitKey h1, finShapes_bitKeys h2, Bool.and_self]
end

theorem finShape_finKey {k : Shape} {t : Ty} (h : finShape k = some t) : KeyCount.finKey t = true :=
  KeyCount.finKey_of_bitKey (finShape_bitKey h)

/-- The values of the base shapes of `finShape` are values of its type. -/
theorem prim_of_finShape {k : Kind} {t : Ty} {x : Value} (h : finShape (.base k) = some t)
    (hx : baseKind x = some k) (hr : inRange x = true) : prim_has_type x t = true := by
  cases k <;> simp only [finShape, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    cases x <;> simp_all [baseKind, prim_has_type, inRange]

/-- The key types whose keys the comparison of maps counts exactly with every program, and whose
values are all of their shape: the Booleans, the unit, the characters, the rounding modes and the
bit-vectors (`KeyCount.bitKey`: floating-point numbers, of `KeyCount.finKey`, are left out). -/
def finTy (t : Ty) : Bool := KeyCount.bitKey (erase t)

/-- The key types that the checks accept: counted as infinite by every program (`infKey`), or
counted exactly (`finTy`). -/
def keyT (t : Ty) : Bool := infKey t || finTy t

theorem finTy_congr {t t' : Ty} (h : erase t = erase t') : finTy t = finTy t' := by
  simp only [finTy, h]

theorem keyT_of_infKey {t : Ty} (h : infKey t = true) : keyT t = true := by
  simp [keyT, h]

theorem keyT_congr {t t' : Ty} (h : erase t = erase t') : keyT t = keyT t' := by
  simp only [keyT, finTy_congr h, infKey_congr h]

/-- The number of keys of a shape, where every program counts them alike. -/
def keyN (k : Shape) : Option Int := (finShape k).map KeyCount.keyCard

/-- The key type `t` of a map whose keys are of shape `K`: one of `infKey`, which every program
counts as infinite, where the shape is not of `finShape`, or else of the type of the shape. -/
def keyOkS (K : Shape) (t : Ty) : Bool :=
  match finShape K, erase t with
  | none, _ => infKey t
  | some u, t => KeyCount.keyEq u t

/-- The keys of a map are of shape `k` and of type `kt` of `keyOkS`. -/
def KeysOk (k : Shape) (kt : Ty) : Prop := keyOkS k kt = true

/-- A key type of the count of the keys of shape `K`: the type of the shape where it is of
`finShape`, or else one that every program counts as infinite. -/
def keyTy (K : Shape) : Ty := (finShape K).getD .IntegerType

theorem keysOk_keyTy (K : Shape) : KeysOk K (keyTy K) := by
  unfold KeysOk keyOkS keyTy
  cases h : finShape K with
  | none => simp [infKey]
  | some u =>
    simp only [Option.getD_some, KeyCount.erase_finKey (finShape_finKey h)]
    exact KeyCount.keyEq_refl (finShape_finKey h)

theorem keyOkS_congr {K : Shape} {t t' : Ty} (h : erase t = erase t') : keyOkS K t = keyOkS K t' := by
  simp only [keyOkS, h, infKey_congr h]

theorem keysOk_congr {K : Shape} {t t' : Ty} (h : erase t = erase t') :
    KeysOk K t ↔ KeysOk K t' := by
  simp only [KeysOk, keyOkS_congr h]

/-- The program counts the type `kt` as `N` does: as infinite, or as `n` values, capped at the
bound it is asked for. -/
def CountIs (P : Program) (kt : Ty) : Option Int → Prop
  | none => keysInf P kt = true
  | some n => ∀ c, 0 < c → ∀ {fs cs ss is fe ft}, P = .Program fs cs ss is fe ft →
      bounded_count ss cs c (erase kt) = some (Semantics.min n c)

theorem countIs_of_keysOk {P : Program} {k : Shape} {kt : Ty}
    (h : KeysOk k kt) : CountIs P kt (keyN k) := by
  unfold KeysOk keyOkS at h
  unfold keyN
  cases hf : finShape k with
  | none => simp only [hf] at h; exact keysInf_of_infKey h
  | some u =>
    have hu : erase kt = u := by
      simp only [hf] at h; exact (KeyCount.keyEq_eq h).symm
    intro c hc _ _ _ _ _ _ _
    have hfk := finShape_finKey hf
    rw [hu]
    exact KeyCount.bounded_count_finKey hfk hc

theorem countIs_congr {P : Program} {t t' : Ty} (h : erase t = erase t') {N : Option Int} :
    CountIs P t N ↔ CountIs P t' N := by
  cases N with
  | none => simp only [CountIs, keysInf_erase (P := P) h]
  | some n => simp only [CountIs, h]

/-- Every program counts a type without sorts alike. -/
theorem countIs_free {Ps P : Program} {t : Ty} {N : Option Int}
    (ht : CountsSame.inS (fun _ => false) (erase t) = true) (h : CountIs Ps t N) : CountIs P t N := by
  have H : CountsSame.SameOn (fun _ => false) (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) := fun _ hs => by cases hs
  have C : CountsSame.Closed (fun _ => false) (CountsSame.progCtors Ps) := fun _ hs => by cases hs
  cases N with
  | none =>
    simp only [CountIs] at h ⊢
    rw [keysInf_erase (P := P) (erase_erase t).symm, CountsSame.keysInf_same H C ht,
      ← keysInf_erase (P := Ps) (erase_erase t).symm]
    exact h
  | some n =>
    intro c hc fs cs ss is fe ft hP
    subst hP
    cases Ps with
    | Program fs' cs' ss' is' fe' ft' =>
    simp only [CountsSame.progSorts, CountsSame.progCtors] at H C
    rw [CountsSame.bounded_count_same H C c ht]
    exact h c hc rfl

/-- A type has at most one count in a given program (`none` for infinite, `some n` for finite). -/
theorem countIs_unique {P : Program} {kt : Ty} {N1 N2 : Option Int}
    (h1 : CountIs P kt N1) (h2 : CountIs P kt N2) : N1 = N2 := by
  cases P with | Program fs cs ss is fe ft =>
  cases N1 with
  | none =>
    cases N2 with
    | none => rfl
    | some n2 =>
      simp only [CountIs, keysInf] at h1
      have := h2 1 (by omega) rfl
      rw [this] at h1; cases h1
  | some n1 =>
    cases N2 with
    | none =>
      simp only [CountIs, keysInf] at h2
      have := h1 1 (by omega) rfl
      rw [this] at h2; cases h2
    | some n2 =>
      let c : Int := max (max n1 n2) 1
      have hc : 0 < c := by omega
      have e1 := h1 c hc rfl
      have e2 := h2 c hc rfl
      rw [e1] at e2
      simp only [Option.some.injEq] at e2
      have m1 : Semantics.min n1 c = n1 := by unfold Semantics.min; split <;> omega
      have m2 : Semantics.min n2 c = n2 := by unfold Semantics.min; split <;> omega
      rw [m1, m2] at e2
      rw [e2]

/-- Transfer `CountIs` between any two programs related by an all-types `CountsSame.CountBisim`
(including renamed/monomorphized/recursive ADTs, tuples, sets, maps, and all primitives). -/
theorem countIs_of_bisim {Ps P : Program} {R : Ty → Ty → Prop}
    (H : CountsSame.CountBisim (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) R)
    {t t' : Ty} {N : Option Int} (hR : R (erase t) (erase t')) (h : CountIs Ps t N) :
    CountIs P t' N := by
  cases N with
  | none =>
    simp only [CountIs] at h ⊢
    rw [CountsSame.countBisim_keysInf H hR]
    exact h
  | some n =>
    intro c hc fs cs ss is fe ft hP
    subst hP
    cases Ps with | Program fs' cs' ss' is' fe' ft' =>
    simp only [CountsSame.progSorts, CountsSame.progCtors] at H
    rw [CountsSame.countBisim_bounded H (by omega) hR]
    exact h c hc rfl

/-- Transfer `CountIs` across sort renaming `ρ` when `CountsSame.SameOnBy` holds. -/
theorem countIs_of_sameOnBy {ρ : Id → Id} {S : Id → Bool} {Ps P : Program}
    (H : CountsSame.SameOnBy ρ S (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P))
    (C : CountsSame.Closed S (CountsSame.progCtors Ps))
    {t : Ty} {N : Option Int} (ht : CountsSame.inS S (erase t) = true) (h : CountIs Ps t N) :
    CountIs P (CountsSame.renameTy ρ t) N := by
  cases N with
  | none =>
    simp only [CountIs] at h ⊢
    rw [keysInf_erase (P := P) (t' := CountsSame.renameTy ρ (erase t))
        (by rw [CountsSame.renameTy_erase, erase_erase]),
      CountsSame.keysInf_sameBy H C ht,
      keysInf_erase (P := Ps) (erase_erase t)]
    exact h
  | some n =>
    intro c hc fs cs ss is fe ft hP
    subst hP
    cases Ps with | Program fs' cs' ss' is' fe' ft' =>
    simp only [CountsSame.progSorts, CountsSame.progCtors] at H C
    rw [← CountsSame.renameTy_erase, CountsSame.bounded_count_sameBy H C c ht]
    exact h c hc rfl

/-- Transfer `CountIs` between any two programs satisfying `CountsSame.sameCountsP`. -/
theorem countIs_of_sameCounts {Ps P : Program} (h : CountsSame.sameCountsP Ps P = true)
    {t : Ty} {N : Option Int} (ht : CountIs Ps t N) : CountIs P t N := by
  cases N with
  | none =>
    simp only [CountIs] at ht ⊢
    rw [CountsSame.sameCounts_keysInf h t]
    exact ht
  | some n =>
    intro c hc fs cs ss is fe ft hP
    subst hP
    cases Ps with | Program fs' cs' ss' is' fe' ft' =>
    have := CountsSame.sameCounts_keys h (erase t) c
    rw [this]
    exact ht c hc rfl

open Classical in
/-- The program-level count of a key type `kt` in `P`: `none` when `keysInf P kt = true`
(or uncounted), and `some n` when `bounded_count` counts `min n c` for all `c > 0`.
Covers all types uniformly (infinite, finite primitives, ADTs/enums, recursive ADTs, tuples,
sets, maps, type parameters, floating-point types). -/
noncomputable def progKeyN (P : Program) (kt : Ty) : Option Int :=
  match P with
  | .Program _ cs ss _ _ _ =>
    if (bounded_count ss cs 1 (erase kt)).isNone then none
    else if h : ∃ n : Int, ∀ c, 0 < c → bounded_count ss cs c (erase kt) = some (Semantics.min n c)
      then some h.choose
      else none

/-- Every type satisfies `CountIs P kt (progKeyN P kt)` in any program whose sorts are inhabited,
reusing `ValueCount.typed_count`. -/
theorem countIs_progKeyN {O : Oracle} {P : Program} (hO : O.Sound)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P)) (kt : Ty) :
    CountIs P kt (progKeyN P kt) := by
  cases P with | Program fs cs ss is fe ft =>
  simp only [CountsSame.progSorts, CountsSame.progCtors] at hS
  unfold progKeyN
  cases hb : bounded_count ss cs 1 (erase kt) with
  | none => simp [CountIs, keysInf, hb]
  | some m =>
    obtain ⟨n, -, hc, -, -⟩ := ValueCount.typed_count (fs := fs) (is := is) (fe := fe) (ft := ft) hO hS hb
    have hex : ∃ n : Int, ∀ c, 0 < c → bounded_count ss cs c (erase kt) = some (Semantics.min n c) :=
      ⟨n, hc⟩
    simp only [hb, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte]
    intro c hc0 _ _ _ _ _ _ hP
    cases hP
    exact hex.choose_spec c hc0

theorem progKeyN_eq_of_countIs {P : Program} {kt : Ty} {N : Option Int} (h : CountIs P kt N) :
    progKeyN P kt = N := by
  cases P with | Program fs cs ss is fe ft =>
  unfold progKeyN
  cases N with
  | none =>
    simp only [CountIs, keysInf] at h
    simp [h]
  | some n =>
    have hb : bounded_count ss cs 1 (erase kt) = some (Semantics.min n 1) := h 1 (by omega) rfl
    have hex : ∃ m : Int, ∀ c, 0 < c → bounded_count ss cs c (erase kt) = some (Semantics.min m c) :=
      ⟨n, fun c hc => h c hc rfl⟩
    simp only [hb, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte]
    exact countIs_unique
      (fun c hc _ _ _ _ _ _ hP => by cases hP; exact hex.choose_spec c hc) h

theorem progKeyN_of_keysOk {P : Program} {k : Shape} {kt : Ty} (h : KeysOk k kt) :
    progKeyN P kt = keyN k :=
  progKeyN_eq_of_countIs (countIs_of_keysOk h)

theorem progKeyN_congr {P : Program} {t t' : Ty} (h : erase t = erase t') :
    progKeyN P t = progKeyN P t' := by
  cases P with | Program fs cs ss is fe ft =>
  simp only [progKeyN]
  rw [h]

theorem progKeyN_of_bisim {O : Oracle} {Ps P : Program} {R : Ty → Ty → Prop}
    (hO : O.Sound) (hS : ValueCount.SortsInhabited (CountsSame.progSorts Ps) (CountsSame.progCtors Ps))
    (H : CountsSame.CountBisim (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) R)
    {t t' : Ty} (hR : R (erase t) (erase t')) : progKeyN P t' = progKeyN Ps t :=
  progKeyN_eq_of_countIs (countIs_of_bisim H hR (countIs_progKeyN hO hS t))

theorem progKeyN_of_sameOnBy {O : Oracle} {ρ : Id → Id} {S : Id → Bool} {Ps P : Program}
    (hO : O.Sound) (hS : ValueCount.SortsInhabited (CountsSame.progSorts Ps) (CountsSame.progCtors Ps))
    (H : CountsSame.SameOnBy ρ S (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P))
    (C : CountsSame.Closed S (CountsSame.progCtors Ps))
    {t : Ty} (ht : CountsSame.inS S (erase t) = true) :
    progKeyN P (CountsSame.renameTy ρ t) = progKeyN Ps t :=
  progKeyN_eq_of_countIs (countIs_of_sameOnBy H C ht (countIs_progKeyN hO hS t))

/-- Every key type is either infinite (`keysInf P kt = true`) or has a finite program-level count
`some n` with `Encoded.KeyBound`, reusing `ValueCount.keysInf_or_keyBound`. -/
theorem countIs_or_keysInf {O : Oracle} {P : Program} (hO : O.Sound)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {K : Value → Prop} {kt : Ty}
    (hK : ∀ v, K v → ValueCount.Typed (CountsSame.progSorts P) (CountsSame.progCtors P) (erase kt) v) :
    keysInf P kt = true ∨ (∃ n, CountIs P kt (some n) ∧ Encoded.KeyBound O P K kt) := by
  cases P with | Program fs cs ss is fe ft =>
  simp only [CountsSame.progSorts, CountsSame.progCtors] at hS hK
  cases hb : bounded_count ss cs 1 (erase kt) with
  | none => exact .inl (by simp [keysInf, hb])
  | some m =>
    obtain ⟨n, -, hc, -, hlen⟩ := ValueCount.typed_count hO hS hb
    exact .inr ⟨n, fun c hc0 _ _ _ _ _ _ hP => by cases hP; exact hc c hc0,
      ⟨n, hc, fun L hL hp => hlen L (fun x hx => hK x (hL x hx)) hp⟩⟩

/-- The program counts the erased type `kt` of the keys of maps as `progKeyN` says, and where the
count is finite, no list of pairwise distinct values of the type is longer. -/
def KeysCount (O : Oracle) (P : Program) (kt : Ty) : Prop :=
  CountIs P kt (progKeyN P kt) ∧ ∀ n, progKeyN P kt = some n → ∀ L : List Value,
    (∀ x ∈ L, ValueCount.Typed (CountsSame.progSorts P) (CountsSame.progCtors P) (erase kt) x) →
    L.Pairwise (fun a b => ¬ Ev (fun m => O.value_eq P m a b) true) → (L.length : Int) ≤ n

/-- A key of a map of the key type `kt` is a value of the type where the program counts finitely
many. -/
def KeyTyped (P : Program) (kt : Ty) (x : Value) : Prop :=
  progKeyN P kt = none ∨ ValueCount.Typed (CountsSame.progSorts P) (CountsSame.progCtors P) (erase kt) x

section
variable (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
  (Rep : Id → List Ty → Value → Prop)

/-- The value has the shape: of a kind of data; a tuple, set, bag or map of values of shapes, the
elements of a bag distinct, the keys of a map of the type of the shape up to refinements, which the
program counts as `KeysCount` says, and of the type where it counts finitely many; a value of a sort without an equivalence, whose constructor `c` has
the fields of shapes `F c tps`, or a value of a quotient of equivalence `f`, whose representation
is of `Rep f tps`. -/
inductive HasS : Shape → Value → Prop where
  | base {k : Kind} {v : Value} : baseKind v = some k → inRange v = true → HasS (.base k) v
  | tuple {ss : List Shape} {xs : List Value} : xs.length = ss.length →
      (∀ p ∈ xs.zip ss, HasS p.2 p.1) → HasS (.tuple ss) (.TupleV xs)
  | set {s : Shape} {b : Ty} {xs : List Value} : (∀ x ∈ xs, HasS s x) → HasS (.set s) (.SetV b xs)
  | bag {s : Shape} {b : Ty} {xs : List BagEntry} : (∀ x n, BagEntry.BagEntry x n ∈ xs → HasS s x) →
      List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) (bag_elems xs) →
      HasS (.bag s) (.BagV b xs)
  | map {kt : Ty} {k w : Shape} {kt' vt : Ty} {xs : List MapEntry} {d : Value} :
      (∀ x v, MapEntry.MapEntry x v ∈ xs → HasS k x) → (∀ x v, MapEntry.MapEntry x v ∈ xs → HasS w v) →
      HasS w d → CountIs P kt' (progKeyN P kt) → KeysCount O P kt →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → KeyTyped P kt x) → HasS (.map kt k w) (.MapV kt' vt xs d)
  | adt {s c : Id} {tps : List Ty} {ss : List Shape} {vs : List Value} : ctorSort P c = some s →
      sort_equality P c = none → F c tps = some ss → vs.length = ss.length →
      (∀ p ∈ vs.zip ss, HasS p.2 p.1) → HasS (.adt s tps) (.ADTV c tps vs)
  | quot {s c f : Id} {tps : List Ty} {x : Value} : ctorSort P c = some s →
      sort_equality P c = some f → Rep f tps x → HasS (.adt s tps) (.ADTV c tps [x])

/-- The equivalences of the quotients are equivalences on the representations of `Rep`: with
some fuel, `f` gives a Boolean on any two of them, `true` on a representation and itself, and is
symmetric and transitive. -/
structure Laws : Prop where
  total : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
    ∃ n b, call O P false n f tps [] [x, y] = .Ok (.BoolV b)
  refl : ∀ c f tps x, sort_equality P c = some f → Rep f tps x →
    ∃ n, call O P false n f tps [] [x, x] = .Ok (.BoolV true)
  symm : ∀ c f tps x y n, sort_equality P c = some f → Rep f tps x → Rep f tps y →
    call O P false n f tps [] [x, y] = .Ok (.BoolV true) →
      ∃ m, call O P false m f tps [] [y, x] = .Ok (.BoolV true)
  trans : ∀ c f tps x y z n n', sort_equality P c = some f → Rep f tps x → Rep f tps y →
    Rep f tps z → call O P false n f tps [] [x, y] = .Ok (.BoolV true) →
    call O P false n' f tps [] [y, z] = .Ok (.BoolV true) →
      ∃ m, call O P false m f tps [] [x, z] = .Ok (.BoolV true)

end

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

mutual
/-- The values of a shape of `finShape` are values of its type. -/
theorem keyHas_of_hasS : ∀ {K : Shape} {t : Ty} {x : Value}, finShape K = some t →
    HasS O P F Rep K x → KeyCount.keyHas x t = true
  | .tuple ss, t, x, h, hx => by
    simp only [finShape] at h
    cases hs : finShapes ss with
    | none => rw [hs] at h; cases h
    | some ts =>
      rw [hs] at h; cases h
      cases hx with
      | tuple hl hz => simp only [KeyCount.keyHas]; exact keyHasL_of_hasS hs hl hz
  | .base k, t, x, h, hx => by
    cases hx with
    | base hk hr =>
      have hp := prim_of_finShape h hk hr
      cases k <;> simp only [finShape, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
        simpa only [KeyCount.keyHas] using hp
  | .set _, _, _, h, _ | .bag _, _, _, h, _ | .map _ _ _, _, _, h, _ | .adt _ _, _, _, h, _ => by
    simp [finShape] at h

theorem keyHasL_of_hasS : ∀ {ss : List Shape} {ts : List Ty} {xs : List Value},
    finShapes ss = some ts → xs.length = ss.length → (∀ p ∈ xs.zip ss, HasS O P F Rep p.2 p.1) →
    KeyCount.keyHasL xs ts = true
  | [], ts, xs, h, hl, _ => by
    simp only [finShapes, Option.some.injEq] at h; subst h
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hl
  | s :: ss, ts, xs, h, hl, hz => by
    simp only [finShapes] at h
    cases h1 : finShape s <;> cases h2 : finShapes ss <;> simp only [h1, h2, reduceCtorEq] at h
    simp only [Option.some.injEq] at h; subst h
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [KeyCount.keyHasL, Bool.and_eq_true]
      exact ⟨keyHas_of_hasS h1 (hz (x, s) (by simp)),
        keyHasL_of_hasS h2 hl fun p hp => hz p (by simp [hp])⟩
end

end

/-- The comparison of `a` and `b` gives `r` from some fuel on. -/
def Veq (O : Oracle) (P : Program) (a b : Value) (r : Bool) : Prop :=
  Ev (fun n => O.value_eq P n a b) r


/-! The comparison of each kind of values, unfolded. -/

section Unfold
variable {O : Oracle} {P : Program} (hO : O.SoundRest)
include hO

open Classical in
theorem ve_base {a b : Value} {k : Kind} (ha : baseKind a = some k) (hb : baseKind b = some k)
    (n : Int) : O.value_eq P n a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases a <;> cases b <;> simp only [baseKind, Option.some.injEq, reduceCtorEq] at ha hb <;>
    first | rfl | (subst ha; cases hb)

theorem ve_tuple (xs ys : List Value) (n : Int) :
    O.value_eq P n (.TupleV xs) (.TupleV ys) = O.values_eq P n xs ys := by
  rw [hO.value_eq]

theorem ve_adt_none {c d : Id} {tps tps' : List Ty} {xs ys : List Value}
    (hc : sort_equality P c = none) (n : Int) :
    O.value_eq P n (.ADTV c tps xs) (.ADTV d tps' ys) =
      if c = d then O.values_eq P n xs ys else .Ok false := by
  rw [hO.value_eq]; simp only [hc]; split <;> rfl

theorem ve_adt_quot {c d f : Id} {tps tps' : List Ty} {x y : Value}
    (hc : sort_equality P c = some f) {r : Bool} {n : Int}
    (h : call O P false n f tps [] [x, y] = .Ok (.BoolV r)) :
    O.value_eq P n (.ADTV c tps [x]) (.ADTV d tps' [y]) = .Ok r := by
  rw [hO.value_eq]; simp only [hc, h]

theorem ve_adt_quot' {c d f : Id} {tps tps' : List Ty} {x y : Value}
    (hc : sort_equality P c = some f) {r : Bool} {n : Int}
    (h : O.value_eq P n (.ADTV c tps [x]) (.ADTV d tps' [y]) = .Ok r) :
    call O P false n f tps [] [x, y] = .Ok (.BoolV r) := by
  rw [hO.value_eq] at h; simp only [hc] at h
  split at h
  · rename_i v hv
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

/-- Two sets are compared by their classes of elements. -/
theorem veq_set (e : Value → Value → Bool) {b b' : Ty} {xs ys : List Value}
    (h : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, Veq O P x y (e x y)) :
    Veq O P (.SetV b xs) (.SetV b' ys) (setEqB e xs ys) := by
  have h1 := ev_subset hO e (xs := xs) (ys := ys) fun x hx y hy =>
    h y (List.mem_append_right _ hy) x (List.mem_append_left _ hx)
  have h2 := ev_subset hO e (xs := ys) (ys := xs) fun y hy x hx =>
    h x (List.mem_append_left _ hx) y (List.mem_append_right _ hy)
  obtain ⟨N, hN⟩ := h1.and h2
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨e1, e2⟩ := hN m hm
  dsimp only at e1 e2 ⊢
  rw [hO.value_eq]
  simp only [e1, setEqB]
  cases (xs.all fun x => ys.any fun y => e y x) <;> simp [e2]

/-- Two bags are compared by the multiplicities of their elements. -/
theorem veq_bag (e : Value → Value → Bool) {b b' : Ty} {xs ys : List BagEntry}
    (h : ∀ x ∈ bag_elems xs ++ bag_elems ys, ∀ y ∈ bag_elems xs ++ bag_elems ys,
      Veq O P x y (e x y)) :
    Veq O P (.BagV b xs) (.BagV b' ys) (bagEqB e xs ys) := by
  have h1 := ev_sub_bag hO e (xs := xs) (ys := ys) fun x n hx y k hy =>
    h y (List.mem_append_right _ (mem_bag_elems hy)) x (List.mem_append_left _ (mem_bag_elems hx))
  have h2 := ev_sub_bag hO e (xs := ys) (ys := xs) fun y k hy x n hx =>
    h x (List.mem_append_left _ (mem_bag_elems hx)) y (List.mem_append_right _ (mem_bag_elems hy))
  obtain ⟨N, hN⟩ := h1.and h2
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨e1, e2⟩ := hN m hm
  dsimp only at e1 e2 ⊢
  rw [hO.value_eq]
  simp only [e1, bagEqB]
  cases subBagB e ys xs <;> simp [e2]

omit hO in
theorem append_entries_eq : ∀ (xs ys : List MapEntry), append_entries xs ys = xs ++ ys
  | [], _ => by simp [append_entries]
  | _ :: xs, ys => by simp [append_entries, append_entries_eq xs ys]

/-- Counting the classes of the keys of `es` that `acc` has none of has a result where the
comparisons of the keys do. -/
theorem ev_distinct_keys (e : Value → Value → Bool) : ∀ {acc : List Value} {es : List MapEntry},
    (∀ x, (x ∈ acc ∨ ∃ w, MapEntry.MapEntry x w ∈ es) → ∀ k w, MapEntry.MapEntry k w ∈ es →
      Veq O P x k (e x k)) →
    Ev (fun n => distinct_keys O P n acc es) ((reps e acc (map_keys es)).length : Int)
  | acc, [], _ => ev_const fun m => by simp [distinct_keys, map_keys, reps]
  | acc, .MapEntry k w :: rest, h => by
    have h1 := ev_set_contains hO e (v := k) (xs := acc) fun x hx =>
      h x (.inl hx) k w List.mem_cons_self
    have h2 := ev_distinct_keys e (acc := acc) (es := rest) fun x hx k' w' hk =>
      h x (cmp_keys_tail (k := k) (w := w) hx) k' w' (List.mem_cons_of_mem _ hk)
    have h3 := ev_distinct_keys e (acc := k :: acc) (es := rest) fun x hx k' w' hk =>
      h x (cmp_keys_step (w := w) hx) k' w' (List.mem_cons_of_mem _ hk)
    cases hb : acc.any (fun x => e x k)
    · obtain ⟨N, hN⟩ := h1.and h3
      refine ⟨N, fun m hm => ?_⟩
      obtain ⟨e1, e3⟩ := hN m hm
      dsimp only at e1 e3 ⊢
      simp only [distinct_keys, e1, hb, e3, map_keys, reps, dite_false, Bool.false_eq_true,
        ite_false, List.length_cons, Result.Ok.injEq]
      omega
    · obtain ⟨N, hN⟩ := h1.and h2
      refine ⟨N, fun m hm => ?_⟩
      obtain ⟨e1, e2⟩ := hN m hm
      dsimp only at e1 e2 ⊢
      simp only [distinct_keys, e1, hb, e2, map_keys, reps, dite_true, ite_true]

omit hO in
theorem keys_veq {xs ys : List MapEntry} {e : Value → Value → Bool}
    (h : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → ∀ y w, MapEntry.MapEntry y w ∈ xs ++ ys →
      Veq O P x y (e x y)) :
    ∀ x, (x ∈ ([] : List Value) ∨ ∃ w, MapEntry.MapEntry x w ∈ append_entries xs ys) →
      ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → Veq O P x k (e x k) := by
  rintro x (hx | ⟨v, hv⟩) k w hk
  · cases hx
  · rw [append_entries_eq] at hv hk; exact h x v hv k w hk

/-- Whether the keys of two maps cover their type has a result where the comparisons of the keys
do. -/
theorem ev_keys_cover (e : Value → Value → Bool) {t : Ty} {xs ys : List MapEntry}
    (h : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → ∀ y w, MapEntry.MapEntry y w ∈ xs ++ ys →
      Veq O P x y (e x y)) :
    ∃ r, Ev (fun n => keys_cover O P n t xs ys) r := by
  cases P with
  | Program fs cs ss is fe ft =>
  rcases hc : bounded_count ss cs 1 (erase t) with _ | c
  · exact ⟨false, ev_const fun n => by simp only [keys_cover, hc]⟩
  · have hd := ev_distinct_keys hO e (P := .Program fs cs ss is fe ft) (acc := [])
      (es := append_entries xs ys) (keys_veq h)
    rcases hc2 : bounded_count ss cs
        (((reps e [] (map_keys (append_entries xs ys))).length : Int) + 1) (erase t) with _ | c2
    · exact ⟨false, Ev.step1 hd fun m e1 => by simp only [keys_cover, hc, e1, hc2]⟩
    · exact ⟨decide (c2 ≤ ((reps e [] (map_keys (append_entries xs ys))).length : Int)),
        Ev.step1 hd fun m e1 => by simp only [keys_cover, hc, e1, hc2]⟩

/-- Where the program counts the type of the keys as `N` does, whether the keys of two maps cover
it is `coverB`. -/
theorem ev_keys_cover_count (e : Value → Value → Bool) {t : Ty} {N : Option Int}
    (hN : CountIs P t N) {xs ys : List MapEntry}
    (h : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → ∀ y w, MapEntry.MapEntry y w ∈ xs ++ ys →
      Veq O P x y (e x y)) :
    Ev (fun n => keys_cover O P n t xs ys) (coverB e N xs ys) := by
  cases N with
  | none => exact ev_const fun n => keys_cover_keysInf hN xs ys
  | some c0 =>
    cases P with
    | Program fs cs ss is fe ft =>
    have hd := ev_distinct_keys hO e (P := .Program fs cs ss is fe ft) (acc := [])
      (es := append_entries xs ys) (keys_veq h)
    refine Ev.step1 hd fun m e1 => ?_
    have l0 : (0 : Int) ≤ ((reps e [] (map_keys (append_entries xs ys))).length : Int) := by omega
    have c1 := hN 1 (by omega) rfl
    have c2 := hN (((reps e [] (map_keys (append_entries xs ys))).length : Int) + 1) (by omega) rfl
    simp only [keys_cover, c1, e1, c2, coverB, countB, ← append_entries_eq, Semantics.min]
    split
    · simp
    · simp only [Result.Ok.injEq, decide_eq_decide]; omega

/-- Two maps compare as `(e d d' || rc) && …` where whether their keys cover the type is `rc`. -/
theorem veq_map_of (e : Value → Value → Bool) {kt vt kt' vt' : Ty} {xs ys : List MapEntry}
    {d d' : Value} {rc : Bool} (hc : Ev (fun n => keys_cover O P n kt xs ys) rc)
    (hk : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → ∀ y w, MapEntry.MapEntry y w ∈ xs ++ ys →
      Veq O P x y (e x y))
    (hv : ∀ a b, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a →
      MapVal (xs ++ ys) d b ∨ MapVal (xs ++ ys) d' b → Veq O P a b (e a b)) :
    Veq O P (.MapV kt vt xs d) (.MapV kt' vt' ys d')
      ((e d d' || rc) && (sameEntriesB e xs d ys d' xs && sameEntriesB e xs d ys d' ys)) := by
  have mx : ∀ {a}, MapVal xs d a → MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a := by
    rintro a (rfl | ⟨x, hx⟩)
    · exact .inl (.inl rfl)
    · exact .inl (.inr ⟨x, List.mem_append_left _ hx⟩)
  have my : ∀ {a}, MapVal ys d' a → MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a := by
    rintro a (rfl | ⟨x, hx⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨x, List.mem_append_right _ hx⟩)
  have h0 := hv d d' (.inl (.inl rfl)) (.inr (.inl rfl))
  have h1 := ev_same_entries hO e (ks := xs) (xs := xs) (ys := ys) (d := d) (d' := d')
    (fun k w hkw => ⟨fun x v hx => hk x v (List.mem_append_left _ hx) k w (List.mem_append_left _ hkw),
      fun x v hx => hk x v (List.mem_append_right _ hx) k w (List.mem_append_left _ hkw)⟩)
    fun a b ha hb => hv a b (mx ha) (my hb)
  have h2 := ev_same_entries hO e (ks := ys) (xs := xs) (ys := ys) (d := d) (d' := d')
    (fun k w hkw => ⟨fun x v hx => hk x v (List.mem_append_left _ hx) k w (List.mem_append_right _ hkw),
      fun x v hx => hk x v (List.mem_append_right _ hx) k w (List.mem_append_right _ hkw)⟩)
    fun a b ha hb => hv a b (mx ha) (my hb)
  obtain ⟨N, hN⟩ := h0.and h1
  obtain ⟨N', hN'⟩ := hc.and h2
  refine ⟨max N N', fun m hm => ?_⟩
  obtain ⟨e0, e1⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
  obtain ⟨ec, e2⟩ := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
  dsimp only at e0 e1 ec e2 ⊢
  rw [hO.value_eq]
  simp only [e0]
  cases e d d' <;> simp only [ec, e1, dite_true, dite_false, Bool.true_or, Bool.false_or,
    Bool.true_and, Bool.false_eq_true]
  · cases rc <;> simp only [dite_true, dite_false, Bool.false_and, Bool.true_and, Bool.false_eq_true]
    cases sameEntriesB e xs d ys d' xs <;> simp [e2]
  · cases sameEntriesB e xs d ys d' xs <;> simp [e2]

/-- Two maps are compared by their values at each key, and by their defaults unless their keys
cover the type of the keys, as the program counts it (`CountIs`). -/
theorem veq_map (e : Value → Value → Bool) {kt vt kt' vt' : Ty} {xs ys : List MapEntry}
    {d d' : Value} {N : Option Int} (hN : CountIs P kt N)
    (hk : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → ∀ y w, MapEntry.MapEntry y w ∈ xs ++ ys →
      Veq O P x y (e x y))
    (hv : ∀ a b, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a →
      MapVal (xs ++ ys) d b ∨ MapVal (xs ++ ys) d' b → Veq O P a b (e a b)) :
    Veq O P (.MapV kt vt xs d) (.MapV kt' vt' ys d') (mapEqC e N xs d ys d') :=
  veq_map_of hO e (ev_keys_cover_count hO e hN hk) hk hv

/-- Two maps compare with a Boolean from some fuel on where their keys and values do, whatever the
type of their keys. -/
theorem veq_map_total (e : Value → Value → Bool) {kt vt kt' vt' : Ty} {xs ys : List MapEntry}
    {d d' : Value}
    (hk : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → ∀ y w, MapEntry.MapEntry y w ∈ xs ++ ys →
      Veq O P x y (e x y))
    (hv : ∀ a b, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a →
      MapVal (xs ++ ys) d b ∨ MapVal (xs ++ ys) d' b → Veq O P a b (e a b)) :
    ∃ r, Veq O P (.MapV kt vt xs d) (.MapV kt' vt' ys d') r :=
  let ⟨_, hc⟩ := ev_keys_cover hO e (t := kt) hk
  ⟨_, veq_map_of hO e hc hk hv⟩

end Unfold


/-! Sizes of the values in values. -/

section Sizes

theorem size_tuple {x : Value} {xs : List Value} (h : x ∈ xs) : sizeOf x < sizeOf (Value.TupleV xs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Value.TupleV.sizeOf_spec]; omega

theorem size_set {x : Value} {b : Ty} {xs : List Value} (h : x ∈ xs) :
    sizeOf x < sizeOf (Value.SetV b xs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Value.SetV.sizeOf_spec]; omega

theorem size_bag {x : Value} {n : Int} {b : Ty} {xs : List BagEntry} (h : BagEntry.BagEntry x n ∈ xs) :
    sizeOf x < sizeOf (Value.BagV b xs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Value.BagV.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at this ⊢
  omega

theorem size_map_key {x v : Value} {kt vt : Ty} {xs : List MapEntry} {d : Value}
    (h : MapEntry.MapEntry x v ∈ xs) : sizeOf x < sizeOf (Value.MapV kt vt xs d) := by
  have := List.sizeOf_lt_of_mem h; simp only [Value.MapV.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at this ⊢
  omega

theorem size_map_val {x v : Value} {kt vt : Ty} {xs : List MapEntry} {d : Value}
    (h : MapEntry.MapEntry x v ∈ xs) : sizeOf v < sizeOf (Value.MapV kt vt xs d) := by
  have := List.sizeOf_lt_of_mem h; simp only [Value.MapV.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at this ⊢
  omega

theorem size_map_default {kt vt : Ty} {xs : List MapEntry} {d : Value} :
    sizeOf d < sizeOf (Value.MapV kt vt xs d) := by
  simp only [Value.MapV.sizeOf_spec]; omega

theorem size_adt {x : Value} {c : Id} {tps : List Ty} {xs : List Value} (h : x ∈ xs) :
    sizeOf x < sizeOf (Value.ADTV c tps xs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Value.ADTV.sizeOf_spec]; omega

end Sizes

/-! Lists of values whose positions have common shapes. -/

section Zips
variable {α β : Type} {R : β → α → Prop}

theorem zip_common : ∀ {us vs : List α} {ss : List β}, us.length = ss.length →
    vs.length = ss.length → (∀ p ∈ us.zip ss, R p.2 p.1) → (∀ p ∈ vs.zip ss, R p.2 p.1) →
      ∀ p ∈ us.zip vs, ∃ S, R S p.1 ∧ R S p.2
  | [], [], [], _, _, _, _, _, hp => by cases hp
  | u :: us, v :: vs, S :: ss, h1, h2, hu, hv, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨S, hu (u, S) List.mem_cons_self, hv (v, S) List.mem_cons_self⟩
    · exact zip_common (by simpa using h1) (by simpa using h2)
        (fun q hq => hu q (List.mem_cons_of_mem _ hq)) (fun q hq => hv q (List.mem_cons_of_mem _ hq)) p hp

theorem zip3_common : ∀ {us vs ws : List α} {ss : List β}, us.length = ss.length →
    vs.length = ss.length → ws.length = ss.length → (∀ p ∈ us.zip ss, R p.2 p.1) →
    (∀ p ∈ vs.zip ss, R p.2 p.1) → (∀ p ∈ ws.zip ss, R p.2 p.1) →
      ∀ p ∈ us.zip (vs.zip ws), ∃ S, R S p.1 ∧ R S p.2.1 ∧ R S p.2.2
  | [], [], [], [], _, _, _, _, _, _, _, hp => by cases hp
  | u :: us, v :: vs, w :: ws, S :: ss, h1, h2, h3, hu, hv, hw, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨S, hu (u, S) List.mem_cons_self, hv (v, S) List.mem_cons_self,
        hw (w, S) List.mem_cons_self⟩
    · exact zip3_common (by simpa using h1) (by simpa using h2) (by simpa using h3)
        (fun q hq => hu q (List.mem_cons_of_mem _ hq)) (fun q hq => hv q (List.mem_cons_of_mem _ hq))
        (fun q hq => hw q (List.mem_cons_of_mem _ hq)) p hp

end Zips

/-! The properties of the comparison of three values, from those of their components. -/

section Tri
variable {O : Oracle} {P : Program}

/-- What the comparison of `a` and `b`, and of each with `c`, satisfies: `a` and `b` are compared
with enough fuel, `a` is equal to itself, the comparison is symmetric, and a value equal to `a`
compares to `c` as `a` does. -/
def Tri (O : Oracle) (P : Program) (a b c : Value) : Prop :=
  (∃ r, Veq O P a b r) ∧ Veq O P a a true ∧ (∀ r, Veq O P a b r → Veq O P b a r) ∧
    (Veq O P a b true → ∀ r, Veq O P a c r → Veq O P b c r)

open Classical in
/-- The result of the comparison of `a` and `b` with enough fuel, `false` if it has none. -/
noncomputable def eqB (O : Oracle) (P : Program) (a b : Value) : Bool := decide (Veq O P a b true)

open Classical in
theorem eqB_of_veq {a b : Value} {r : Bool} (h : Veq O P a b r) : eqB O P a b = r := by
  unfold eqB
  cases r
  · exact decide_eq_false fun h' => Bool.noConfusion (Ev.unique h h')
  · exact decide_eq_true h

theorem Bound.mono {CK CK' : Value → Prop} {e : Value → Value → Bool} {N : Option Int}
    (h : Bound CK e N) (hm : ∀ x, CK' x → CK x) : Bound CK' e N :=
  fun n hn L hL hd => h n hn L (fun x hx => hm x (hL x hx)) hd

open Classical in
/-- No list of pairwise distinct keys of a type is longer than the count of the type. -/
theorem bound_keys {kt : Ty} (hC : KeysCount O P kt) : Bound (KeyTyped P kt) (eqB O P) (progKeyN P kt) := by
  intro n hn L hL hd
  refine hC.2 n hn L (fun x hx => (hL x hx).resolve_left (by rw [hn]; simp)) (hd.imp fun h h' => ?_)
  exact (decide_eq_false_iff_not.mp h) h'

theorem veq_eqB {a b : Value} (h : ∃ r, Veq O P a b r) : Veq O P a b (eqB O P a b) := by
  obtain ⟨r, hr⟩ := h; rw [eqB_of_veq hr]; exact hr

theorem Tri.veq {a b c : Value} (h : Tri O P a b c) : Veq O P a b (eqB O P a b) := veq_eqB h.1

theorem Tri.refl {a b c : Value} (h : Tri O P a b c) : eqB O P a a = true := eqB_of_veq h.2.1

theorem Tri.symm {a b c : Value} (h : Tri O P a b c) : eqB O P a b = eqB O P b a :=
  (eqB_of_veq (h.2.2.1 _ h.veq)).symm

theorem Tri.eucl {a b c : Value} (h : Tri O P a b c) (hac : ∃ r, Veq O P a c r)
    (hab : eqB O P a b = true) : eqB O P a c = eqB O P b c := by
  have := h.veq; rw [hab] at this
  exact (eqB_of_veq (h.2.2.2 this _ (veq_eqB hac))).symm

theorem tri_of {a b c : Value} {rab raa rba rac rbc : Bool} (h1 : Veq O P a b rab)
    (h2 : Veq O P a a raa) (h3 : Veq O P b a rba) (h4 : Veq O P a c rac) (h5 : Veq O P b c rbc)
    (hr : raa = true) (hs : rab = rba) (he : rab = true → rac = rbc) : Tri O P a b c := by
  refine ⟨⟨_, h1⟩, hr ▸ h2, fun r hr' => ?_, fun hab r hr' => ?_⟩
  · rw [← Ev.unique h1 hr', hs]; exact h3
  · rw [← Ev.unique h4 hr', he (Ev.unique h1 hab)]; exact h5

/-- An equivalence of the values of a set, of what the comparison satisfies on its triples. -/
theorem equivOn_of {C : Value → Prop} (h : ∀ a b c, C a → C b → C c → Tri O P a b c) :
    EquivOn C (eqB O P) where
  refl x hx := (h x x x hx hx hx).refl
  symm x y hx hy := (h x y x hx hy hx).symm
  eucl x y z hx hy hz hxy := (h x y z hx hy hz).eucl (h x z x hx hz hx).1 hxy

end Tri


/-! The comparison of three values of a shape, by induction on their sizes. -/

section Main
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

/-- What the comparison satisfies on the values of shapes smaller than `N`. -/
def TriBelow (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (N : Nat) : Prop :=
  ∀ T x y z, sizeOf x < N → sizeOf y < N → sizeOf z < N → HasS O P F Rep T x →
    HasS O P F Rep T y → HasS O P F Rep T z → Tri O P x y z

open Classical in
theorem tri_base (hO : O.SoundRest) {a b c : Value} {k : Kind} (ha : baseKind a = some k)
    (hb : baseKind b = some k) (hc : baseKind c = some k) : Tri O P a b c := by
  have v : ∀ {x y}, baseKind x = some k → baseKind y = some k → Veq O P x y (decide (x = y)) :=
    fun hx hy => ev_const fun m => ve_base hO hx hy m
  refine tri_of (v ha hb) (v ha ha) (v hb ha) (v ha hc) (v hb hc) (by simp) ?_ ?_
  · by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  · intro h; have : a = b := of_decide_eq_true h
    subst this; rfl

section Lists
variable (ih : TriBelow O P F Rep N)
include ih

omit ih in
theorem shapes_of {us : List Value} {ss : List Shape} (hu : us.length = ss.length)
    (hus : ∀ p ∈ us.zip ss, HasS O P F Rep p.2 p.1) :
    ∀ p ∈ us.zip us, ∃ S, HasS O P F Rep S p.1 ∧ HasS O P F Rep S p.2 :=
  zip_common hu hu hus hus

omit ih in
theorem mem_zip_self {us : List Value} {x : Value} (h : x ∈ us) : (x, x) ∈ us.zip us := by
  induction us with
  | nil => cases h
  | cons u us ihu =>
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ihu h)

theorem veq_values (hO : O.SoundRest) {us vs : List Value} {ss : List Shape}
    (hu : us.length = ss.length) (hv : vs.length = ss.length)
    (hus : ∀ p ∈ us.zip ss, HasS O P F Rep p.2 p.1) (hvs : ∀ p ∈ vs.zip ss, HasS O P F Rep p.2 p.1)
    (su : ∀ x ∈ us, sizeOf x < N) (sv : ∀ x ∈ vs, sizeOf x < N) :
    Ev (fun n => O.values_eq P n us vs) (listEqB (eqB O P) us vs) :=
  ev_values_eq hO (eqB O P) (hu.trans hv.symm) fun p hp => by
    obtain ⟨S, h1, h2⟩ := zip_common hu hv hus hvs p hp
    have m := List.of_mem_zip hp
    exact (ih S p.1 p.2 p.1 (su _ m.1) (sv _ m.2) (su _ m.1) h1 h2 h1).veq

theorem listEqB_refl' {us : List Value} {ss : List Shape} (hu : us.length = ss.length)
    (hus : ∀ p ∈ us.zip ss, HasS O P F Rep p.2 p.1) (su : ∀ x ∈ us, sizeOf x < N) :
    listEqB (eqB O P) us us = true :=
  listEqB_refl fun x hx => by
    obtain ⟨S, h1, -⟩ := shapes_of hu hus _ (mem_zip_self hx)
    exact (ih S x x x (su x hx) (su x hx) (su x hx) h1 h1 h1).refl

theorem listEqB_symm' {us vs : List Value} {ss : List Shape}
    (hu : us.length = ss.length) (hv : vs.length = ss.length)
    (hus : ∀ p ∈ us.zip ss, HasS O P F Rep p.2 p.1) (hvs : ∀ p ∈ vs.zip ss, HasS O P F Rep p.2 p.1)
    (su : ∀ x ∈ us, sizeOf x < N) (sv : ∀ x ∈ vs, sizeOf x < N) :
    listEqB (eqB O P) us vs = listEqB (eqB O P) vs us :=
  listEqB_symm fun p hp => by
    obtain ⟨S, h1, h2⟩ := zip_common hu hv hus hvs p hp
    have m := List.of_mem_zip hp
    exact (ih S p.1 p.2 p.1 (su _ m.1) (sv _ m.2) (su _ m.1) h1 h2 h1).symm

theorem listEqB_eucl' {us vs ws : List Value} {ss : List Shape}
    (hu : us.length = ss.length) (hv : vs.length = ss.length) (hw : ws.length = ss.length)
    (hus : ∀ p ∈ us.zip ss, HasS O P F Rep p.2 p.1) (hvs : ∀ p ∈ vs.zip ss, HasS O P F Rep p.2 p.1)
    (hws : ∀ p ∈ ws.zip ss, HasS O P F Rep p.2 p.1)
    (su : ∀ x ∈ us, sizeOf x < N) (sv : ∀ x ∈ vs, sizeOf x < N) (sw : ∀ x ∈ ws, sizeOf x < N)
    (h : listEqB (eqB O P) us vs = true) :
    listEqB (eqB O P) us ws = listEqB (eqB O P) vs ws :=
  listEqB_eucl (hu.trans hv.symm) (hv.trans hw.symm) (fun p hp hxy => by
    obtain ⟨S, h1, h2, h3⟩ := zip3_common hu hv hw hus hvs hws p hp
    have m := List.of_mem_zip hp
    have m' := List.of_mem_zip m.2
    exact (ih S p.1 p.2.1 p.2.2 (su _ m.1) (sv _ m'.1) (sw _ m'.2) h1 h2 h3).eucl
      (ih S p.1 p.2.2 p.1 (su _ m.1) (sw _ m'.2) (su _ m.1) h1 h3 h1).1 hxy) h

end Lists

section Cases
variable (ih : TriBelow O P F Rep N) (hO : O.Sound)
include ih hO

theorem tri_tuple {ss : List Shape} {xs ys zs : List Value}
    (hx : xs.length = ss.length) (hy : ys.length = ss.length) (hz : zs.length = ss.length)
    (hxs : ∀ p ∈ xs.zip ss, HasS O P F Rep p.2 p.1) (hys : ∀ p ∈ ys.zip ss, HasS O P F Rep p.2 p.1)
    (hzs : ∀ p ∈ zs.zip ss, HasS O P F Rep p.2 p.1)
    (sx : ∀ x ∈ xs, sizeOf x < N) (sy : ∀ x ∈ ys, sizeOf x < N) (sz : ∀ x ∈ zs, sizeOf x < N) :
    Tri O P (.TupleV xs) (.TupleV ys) (.TupleV zs) := by
  have hR := hO.toSoundRest
  have v : ∀ {us vs : List Value}, us.length = ss.length → vs.length = ss.length →
      (∀ p ∈ us.zip ss, HasS O P F Rep p.2 p.1) → (∀ p ∈ vs.zip ss, HasS O P F Rep p.2 p.1) →
      (∀ x ∈ us, sizeOf x < N) → (∀ x ∈ vs, sizeOf x < N) →
      Veq O P (.TupleV us) (.TupleV vs) (listEqB (eqB O P) us vs) := by
    intro us vs hu hv hus hvs su sv
    obtain ⟨M, hM⟩ := veq_values ih hR hu hv hus hvs su sv
    exact ⟨M, fun m hm => by dsimp only; rw [ve_tuple hR]; exact hM m hm⟩
  exact tri_of (v hx hy hxs hys sx sy) (v hx hx hxs hxs sx sx) (v hy hx hys hxs sy sx)
    (v hx hz hxs hzs sx sz) (v hy hz hys hzs sy sz) (listEqB_refl' ih hx hxs sx)
    (listEqB_symm' ih hx hy hxs hys sx sy) (listEqB_eucl' ih hx hy hz hxs hys hzs sx sy sz)

theorem tri_adt {s c1 c2 c3 : Id} {tps : List Ty} {ss1 ss2 ss3 : List Shape} {xs ys zs : List Value}
    (hs1 : ctorSort P c1 = some s) (hs2 : ctorSort P c2 = some s) (hs3 : ctorSort P c3 = some s)
    (he1 : sort_equality P c1 = none) (he2 : sort_equality P c2 = none)
    (hf1 : F c1 tps = some ss1) (hf2 : F c2 tps = some ss2) (hf3 : F c3 tps = some ss3)
    (hx : xs.length = ss1.length) (hy : ys.length = ss2.length) (hz : zs.length = ss3.length)
    (hxs : ∀ p ∈ xs.zip ss1, HasS O P F Rep p.2 p.1) (hys : ∀ p ∈ ys.zip ss2, HasS O P F Rep p.2 p.1)
    (hzs : ∀ p ∈ zs.zip ss3, HasS O P F Rep p.2 p.1)
    (sx : ∀ x ∈ xs, sizeOf x < N) (sy : ∀ x ∈ ys, sizeOf x < N) (sz : ∀ x ∈ zs, sizeOf x < N) :
    Tri O P (.ADTV c1 tps xs) (.ADTV c2 tps ys) (.ADTV c3 tps zs) := by
  have hR := hO.toSoundRest
  -- the comparison of two values of the sort: of their fields, if they have the same constructor
  have v : ∀ {d1 d2 : Id} {ts1 ts2 : List Shape} {us vs : List Value}, sort_equality P d1 = none →
      F d1 tps = some ts1 → F d2 tps = some ts2 → us.length = ts1.length → vs.length = ts2.length →
      (∀ p ∈ us.zip ts1, HasS O P F Rep p.2 p.1) → (∀ p ∈ vs.zip ts2, HasS O P F Rep p.2 p.1) →
      (∀ x ∈ us, sizeOf x < N) → (∀ x ∈ vs, sizeOf x < N) →
      Veq O P (.ADTV d1 tps us) (.ADTV d2 tps vs)
        (if d1 = d2 then listEqB (eqB O P) us vs else false) := by
    intro d1 d2 ts1 ts2 us vs he hf1 hf2 hu hv hus hvs su sv
    by_cases hd : d1 = d2
    · subst hd
      rw [hf1] at hf2; cases hf2
      obtain ⟨M, hM⟩ := veq_values ih hR hu hv hus hvs su sv
      exact ⟨M, fun m hm => by dsimp only; simp only [ve_adt_none hR he, ite_true]; exact hM m hm⟩
    · exact ev_const fun m => by simp only [ve_adt_none hR he, hd, ite_false]
  have he3 : sort_equality P c3 = none := (sort_equality_same hs3 hs1).trans he1
  refine tri_of (v he1 hf1 hf2 hx hy hxs hys sx sy) (v he1 hf1 hf1 hx hx hxs hxs sx sx)
    (v he2 hf2 hf1 hy hx hys hxs sy sx) (v he1 hf1 hf3 hx hz hxs hzs sx sz)
    (v he2 hf2 hf3 hy hz hys hzs sy sz) (by simp [listEqB_refl' ih hx hxs sx]) ?_ ?_
  · by_cases hd : c1 = c2
    · subst hd; rw [hf1] at hf2; cases hf2
      simp only [ite_true]; exact listEqB_symm' ih hx hy hxs hys sx sy
    · simp [hd, Ne.symm hd]
  · intro h
    by_cases hd : c1 = c2
    · subst hd; rw [hf1] at hf2; cases hf2
      simp only [ite_true] at h
      by_cases hd3 : c1 = c3
      · subst hd3; rw [hf1] at hf3; cases hf3
        simp only [ite_true]; exact listEqB_eucl' ih hx hy hz hxs hys hzs sx sy sz h
      · simp [hd3]
    · simp [hd] at h

omit ih in
theorem veq_quot_true {c d f : Id} {tps tps' : List Ty} {x y : Value}
    (hc : sort_equality P c = some f) :
    Veq O P (.ADTV c tps [x]) (.ADTV d tps' [y]) true ↔
      ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true) := by
  constructor
  · intro h; obtain ⟨n, hn⟩ := h.at; exact ⟨n, ve_adt_quot' hO.toSoundRest hc hn⟩
  · rintro ⟨n, hn⟩
    exact ev_of_mono (fun _ _ h => value_eq_mono_all hO h _ _) (ve_adt_quot hO.toSoundRest hc hn)

omit ih in
theorem veq_quot_total (hL : Laws O P Rep) {c d f : Id} {tps tps' : List Ty} {x y : Value}
    (hc : sort_equality P c = some f) (hx : Rep f tps x) (hy : Rep f tps y) :
    ∃ r, Veq O P (.ADTV c tps [x]) (.ADTV d tps' [y]) r := by
  obtain ⟨n, r, hn⟩ := hL.total c f tps x y hc hx hy
  exact ⟨r, ev_of_mono (fun _ _ h => value_eq_mono_all hO h _ _) (ve_adt_quot hO.toSoundRest hc hn)⟩

omit ih in
theorem tri_quot (hL : Laws O P Rep) {s c1 c2 c3 f1 f2 f3 : Id} {tps : List Ty} {x y z : Value}
    (hs1 : ctorSort P c1 = some s) (hs2 : ctorSort P c2 = some s) (hs3 : ctorSort P c3 = some s)
    (he1 : sort_equality P c1 = some f1) (he2 : sort_equality P c2 = some f2)
    (he3 : sort_equality P c3 = some f3)
    (hx : Rep f1 tps x) (hy : Rep f2 tps y) (hz : Rep f3 tps z) :
    Tri O P (.ADTV c1 tps [x]) (.ADTV c2 tps [y]) (.ADTV c3 tps [z]) := by
  have e2 := (sort_equality_same hs2 hs1).trans he1
  rw [he2] at e2; cases e2
  have e3 := (sort_equality_same hs3 hs1).trans he1
  rw [he3] at e3; cases e3
  obtain ⟨rab, hab⟩ := veq_quot_total hO hL (d := c2) (tps' := tps) he1 hx hy
  obtain ⟨rba, hba⟩ := veq_quot_total hO hL (d := c1) (tps' := tps) he2 hy hx
  obtain ⟨rac, hac⟩ := veq_quot_total hO hL (d := c3) (tps' := tps) he1 hx hz
  obtain ⟨rbc, hbc⟩ := veq_quot_total hO hL (d := c3) (tps' := tps) he2 hy hz
  have haa : Veq O P (.ADTV c1 tps [x]) (.ADTV c1 tps [x]) true :=
    (veq_quot_true hO he1).2 (hL.refl c1 _ tps x he1 hx)
  have sym : ∀ {u v : Value}, Rep f1 tps u → Rep f1 tps v →
      (∃ n, call O P false n f1 tps [] [u, v] = .Ok (.BoolV true)) →
      ∃ n, call O P false n f1 tps [] [v, u] = .Ok (.BoolV true) := by
    rintro u v hu hv ⟨n, hn⟩; exact hL.symm c1 f1 tps u v n he1 hu hv hn
  have tr : ∀ {u v w : Value}, Rep f1 tps u → Rep f1 tps v → Rep f1 tps w →
      (∃ n, call O P false n f1 tps [] [u, v] = .Ok (.BoolV true)) →
      (∃ n, call O P false n f1 tps [] [v, w] = .Ok (.BoolV true)) →
      ∃ n, call O P false n f1 tps [] [u, w] = .Ok (.BoolV true) := by
    rintro u v w hu hv hw ⟨n, hn⟩ ⟨n', hn'⟩; exact hL.trans c1 f1 tps u v w n n' he1 hu hv hw hn hn'
  refine tri_of hab haa hba hac hbc rfl ?_ ?_
  · cases rab <;> cases rba
    · rfl
    · exact absurd (Ev.unique hab ((veq_quot_true hO he1).2 (sym hy hx ((veq_quot_true hO he2).1 hba))))
        Bool.false_ne_true
    · exact absurd (Ev.unique hba ((veq_quot_true hO he2).2 (sym hx hy ((veq_quot_true hO he1).1 hab))))
        Bool.false_ne_true
    · rfl
  · intro hr; subst hr
    have hxy := (veq_quot_true hO he1).1 hab
    have hyx := sym hx hy hxy
    cases rac <;> cases rbc
    · rfl
    · exact absurd (Ev.unique hac ((veq_quot_true hO he1).2
        (tr hx hy hz hxy ((veq_quot_true hO he2).1 hbc)))) Bool.false_ne_true
    · exact absurd (Ev.unique hbc ((veq_quot_true hO he2).2
        (tr hy hx hz hyx ((veq_quot_true hO he1).1 hac)))) Bool.false_ne_true
    · rfl

theorem tri_set {S : Shape} {b1 b2 b3 : Ty} {xs ys zs : List Value}
    (hxs : ∀ x ∈ xs, HasS O P F Rep S x) (hys : ∀ x ∈ ys, HasS O P F Rep S x)
    (hzs : ∀ x ∈ zs, HasS O P F Rep S x)
    (sx : ∀ x ∈ xs, sizeOf x < N) (sy : ∀ x ∈ ys, sizeOf x < N) (sz : ∀ x ∈ zs, sizeOf x < N) :
    Tri O P (.SetV b1 xs) (.SetV b2 ys) (.SetV b3 zs) := by
  let C := fun x => HasS O P F Rep S x ∧ sizeOf x < N
  have hE : EquivOn C (eqB O P) :=
    equivOn_of fun a b c ha hb hc => ih S a b c ha.2 hb.2 hc.2 ha.1 hb.1 hc.1
  have cx : ∀ x ∈ xs, C x := fun x hx => ⟨hxs x hx, sx x hx⟩
  have cy : ∀ x ∈ ys, C x := fun x hx => ⟨hys x hx, sy x hx⟩
  have cz : ∀ x ∈ zs, C x := fun x hx => ⟨hzs x hx, sz x hx⟩
  have v : ∀ {c1 c2 : Ty} {us vs : List Value}, (∀ x ∈ us, C x) → (∀ x ∈ vs, C x) →
      Veq O P (.SetV c1 us) (.SetV c2 vs) (setEqB (eqB O P) us vs) := by
    intro c1 c2 us vs cu cv
    have c : ∀ x ∈ us ++ vs, C x := fun x hx => (List.mem_append.1 hx).elim (cu x) (cv x)
    exact veq_set hO.toSoundRest (eqB O P) fun x hx y hy =>
      (ih S x y x (c x hx).2 (c y hy).2 (c x hx).2 (c x hx).1 (c y hy).1 (c x hx).1).veq
  exact tri_of (v cx cy) (v cx cx) (v cy cx) (v cx cz) (v cy cz) (setEqB_refl hE cx)
    (setEqB_symm _ _) (setEqB_eucl hE cx cy cz)

omit ih hO in
theorem mem_bag_elems' {x : Value} : ∀ {xs : List BagEntry}, x ∈ bag_elems xs →
    ∃ n, BagEntry.BagEntry x n ∈ xs
  | .BagEntry y k :: rest, h => by
    rw [bag_elems] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨n, hn⟩ := mem_bag_elems' h; exact ⟨n, List.mem_cons_of_mem _ hn⟩

omit ih in
theorem bagDistinct_of {xs : List BagEntry}
    (h : List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) (bag_elems xs)) :
    BagDistinct (eqB O P) xs :=
  h.imp fun ⟨_, hn⟩ => eqB_of_veq (ev_of_mono (fun _ _ h => value_eq_mono_all hO h _ _) hn)

theorem tri_bag {S : Shape} {b1 b2 b3 : Ty} {xs ys zs : List BagEntry}
    (hxs : ∀ x n, BagEntry.BagEntry x n ∈ xs → HasS O P F Rep S x)
    (hys : ∀ x n, BagEntry.BagEntry x n ∈ ys → HasS O P F Rep S x)
    (hzs : ∀ x n, BagEntry.BagEntry x n ∈ zs → HasS O P F Rep S x)
    (dx : List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) (bag_elems xs))
    (dy : List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) (bag_elems ys))
    (dz : List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) (bag_elems zs))
    (sx : ∀ x n, BagEntry.BagEntry x n ∈ xs → sizeOf x < N)
    (sy : ∀ x n, BagEntry.BagEntry x n ∈ ys → sizeOf x < N)
    (sz : ∀ x n, BagEntry.BagEntry x n ∈ zs → sizeOf x < N) :
    Tri O P (.BagV b1 xs) (.BagV b2 ys) (.BagV b3 zs) := by
  let C := fun x => HasS O P F Rep S x ∧ sizeOf x < N
  have hE : EquivOn C (eqB O P) :=
    equivOn_of fun a b c ha hb hc => ih S a b c ha.2 hb.2 hc.2 ha.1 hb.1 hc.1
  have cx : BagIn C xs := fun x n hx => ⟨hxs x n hx, sx x n hx⟩
  have cy : BagIn C ys := fun x n hx => ⟨hys x n hx, sy x n hx⟩
  have cz : BagIn C zs := fun x n hx => ⟨hzs x n hx, sz x n hx⟩
  have v : ∀ {c1 c2 : Ty} {us vs : List BagEntry}, BagIn C us → BagIn C vs →
      Veq O P (.BagV c1 us) (.BagV c2 vs) (bagEqB (eqB O P) us vs) := by
    intro c1 c2 us vs cu cv
    have c : ∀ x ∈ bag_elems us ++ bag_elems vs, C x := fun x hx =>
      (List.mem_append.1 hx).elim (fun h => let ⟨n, hn⟩ := mem_bag_elems' h; cu x n hn)
        (fun h => let ⟨n, hn⟩ := mem_bag_elems' h; cv x n hn)
    exact veq_bag hO.toSoundRest (eqB O P) fun x hx y hy =>
      (ih S x y x (c x hx).2 (c y hy).2 (c x hx).2 (c x hx).1 (c y hy).1 (c x hx).1).veq
  have ex := bagDistinct_of hO dx
  have ey := bagDistinct_of hO dy
  have ez := bagDistinct_of hO dz
  exact tri_of (v cx cy) (v cx cx) (v cy cx) (v cx cz) (v cy cz) (bagEqB_refl hE cx ex)
    (bagEqB_symm _ _) (bagEqB_eucl hE cx cy cz ex ey ez)

theorem tri_map {kt : Ty} {K W : Shape} {kt1 vt1 kt2 vt2 kt3 vt3 : Ty} {xs ys zs : List MapEntry}
    {d1 d2 d3 : Value}
    (kx : ∀ x v, MapEntry.MapEntry x v ∈ xs → (HasS O P F Rep K x ∧ KeyTyped P kt x) ∧ sizeOf x < N)
    (ky : ∀ x v, MapEntry.MapEntry x v ∈ ys → (HasS O P F Rep K x ∧ KeyTyped P kt x) ∧ sizeOf x < N)
    (kz : ∀ x v, MapEntry.MapEntry x v ∈ zs → (HasS O P F Rep K x ∧ KeyTyped P kt x) ∧ sizeOf x < N)
    (wx : ∀ x v, MapEntry.MapEntry x v ∈ xs → HasS O P F Rep W v ∧ sizeOf v < N)
    (wy : ∀ x v, MapEntry.MapEntry x v ∈ ys → HasS O P F Rep W v ∧ sizeOf v < N)
    (wz : ∀ x v, MapEntry.MapEntry x v ∈ zs → HasS O P F Rep W v ∧ sizeOf v < N)
    (h1 : HasS O P F Rep W d1 ∧ sizeOf d1 < N) (h2 : HasS O P F Rep W d2 ∧ sizeOf d2 < N)
    (h3 : HasS O P F Rep W d3 ∧ sizeOf d3 < N) (hC : KeysCount O P kt) (c1 : CountIs P kt1 (progKeyN P kt))
    (c2 : CountIs P kt2 (progKeyN P kt)) :
    Tri O P (.MapV kt1 vt1 xs d1) (.MapV kt2 vt2 ys d2) (.MapV kt3 vt3 zs d3) := by
  let CK := fun x => (HasS O P F Rep K x ∧ KeyTyped P kt x) ∧ sizeOf x < N
  let CV := fun x => HasS O P F Rep W x ∧ sizeOf x < N
  have hK : EquivOn CK (eqB O P) :=
    equivOn_of fun a b c ha hb hc => ih K a b c ha.2 hb.2 hc.2 ha.1.1 hb.1.1 hc.1.1
  have hV : EquivOn CV (eqB O P) :=
    equivOn_of fun a b c ha hb hc => ih W a b c ha.2 hb.2 hc.2 ha.1 hb.1 hc.1
  have hB : Bound CK (eqB O P) (progKeyN P kt) :=
    (bound_keys hC).mono fun x hx => hx.1.2
  have mi : ∀ {us : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ us → CK x) →
      (∀ x v, MapEntry.MapEntry x v ∈ us → CV v) → MapIn CK CV us :=
    fun hk hv x v hm => ⟨hk x v hm, hv x v hm⟩
  have cx := mi kx wx
  have cy := mi ky wy
  have cz := mi kz wz
  have v : ∀ {a1 b1 a2 b2 : Ty} {us vs : List MapEntry} {e1 e2 : Value}, MapIn CK CV us →
      MapIn CK CV vs → CV e1 → CV e2 → CountIs P a1 (progKeyN P kt) →
      Veq O P (.MapV a1 b1 us e1) (.MapV a2 b2 vs e2)
        (mapEqC (eqB O P) (progKeyN P kt) us e1 vs e2) := by
    intro a1 b1 a2 b2 us vs e1 e2 cu cv ce1 ce2 ia
    have ck : ∀ x v, MapEntry.MapEntry x v ∈ us ++ vs → CK x := fun x v hm =>
      (List.mem_append.1 hm).elim (fun h => (cu x v h).1) (fun h => (cv x v h).1)
    have cw : ∀ a, MapVal (us ++ vs) e1 a ∨ MapVal (us ++ vs) e2 a → CV a := by
      rintro a ((rfl | ⟨x, hx⟩) | (rfl | ⟨x, hx⟩))
      · exact ce1
      · exact (List.mem_append.1 hx).elim (fun h => (cu x a h).2) (fun h => (cv x a h).2)
      · exact ce2
      · exact (List.mem_append.1 hx).elim (fun h => (cu x a h).2) (fun h => (cv x a h).2)
    exact veq_map hO.toSoundRest (eqB O P) ia
      (fun x _ hx y _ hy => (ih K x y x (ck x _ hx).2 (ck y _ hy).2 (ck x _ hx).2 (ck x _ hx).1.1
        (ck y _ hy).1.1 (ck x _ hx).1.1).veq)
      (fun a b ha hb => (ih W a b a (cw a ha).2 (cw b hb).2 (cw a ha).2 (cw a ha).1 (cw b hb).1
        (cw a ha).1).veq)
  exact tri_of (v cx cy h1 h2 c1) (v cx cx h1 h1 c1) (v cy cx h2 h1 c2) (v cx cz h1 h3 c1)
    (v cy cz h2 h3 c2)
    (mapEqC_refl hV cx h1) (mapEqC_symm hK hV hB cx cy h1 h2) (mapEqC_eucl hK hV hB cx cy cz h1 h2 h3)

end Cases

/-- Under the laws, the comparison satisfies `Tri` on all triples of values of a shape. -/
theorem tri_below (hO : O.Sound) (hL : Laws O P Rep) : ∀ N, TriBelow O P F Rep N
  | 0 => fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | N + 1 => fun T a b c sa sb sc ha hb hc => by
    have ih := tri_below hO hL N
    cases ha with
    | base hk =>
      cases hb with | base hk' =>
      cases hc with | base hk'' =>
      exact tri_base hO.toSoundRest hk hk' hk''
    | tuple hx hxs =>
      cases hb with | tuple hy hys =>
      cases hc with | tuple hz hzs =>
      exact tri_tuple ih hO hx hy hz hxs hys hzs
        (fun _ m => Nat.lt_of_lt_of_le (size_tuple m) (Nat.le_of_lt_succ sa))
        (fun _ m => Nat.lt_of_lt_of_le (size_tuple m) (Nat.le_of_lt_succ sb))
        (fun _ m => Nat.lt_of_lt_of_le (size_tuple m) (Nat.le_of_lt_succ sc))
    | set hxs =>
      cases hb with | set hys =>
      cases hc with | set hzs =>
      exact tri_set ih hO hxs hys hzs
        (fun _ m => Nat.lt_of_lt_of_le (size_set m) (Nat.le_of_lt_succ sa))
        (fun _ m => Nat.lt_of_lt_of_le (size_set m) (Nat.le_of_lt_succ sb))
        (fun _ m => Nat.lt_of_lt_of_le (size_set m) (Nat.le_of_lt_succ sc))
    | bag hxs dx =>
      cases hb with | bag hys dy =>
      cases hc with | bag hzs dz =>
      exact tri_bag ih hO hxs hys hzs dx dy dz
        (fun _ _ m => Nat.lt_of_lt_of_le (size_bag m) (Nat.le_of_lt_succ sa))
        (fun _ _ m => Nat.lt_of_lt_of_le (size_bag m) (Nat.le_of_lt_succ sb))
        (fun _ _ m => Nat.lt_of_lt_of_le (size_bag m) (Nat.le_of_lt_succ sc))
    | map kx wx hd1 i1 hC tx =>
      cases hb with | map ky wy hd2 i2 _ ty =>
      cases hc with | map kz wz hd3 _ _ tz =>
      exact tri_map ih hO
        (fun x v m => ⟨⟨kx x v m, tx x v m⟩, Nat.lt_of_lt_of_le (size_map_key m) (Nat.le_of_lt_succ sa)⟩)
        (fun x v m => ⟨⟨ky x v m, ty x v m⟩, Nat.lt_of_lt_of_le (size_map_key m) (Nat.le_of_lt_succ sb)⟩)
        (fun x v m => ⟨⟨kz x v m, tz x v m⟩, Nat.lt_of_lt_of_le (size_map_key m) (Nat.le_of_lt_succ sc)⟩)
        (fun x v m => ⟨wx x v m, Nat.lt_of_lt_of_le (size_map_val m) (Nat.le_of_lt_succ sa)⟩)
        (fun x v m => ⟨wy x v m, Nat.lt_of_lt_of_le (size_map_val m) (Nat.le_of_lt_succ sb)⟩)
        (fun x v m => ⟨wz x v m, Nat.lt_of_lt_of_le (size_map_val m) (Nat.le_of_lt_succ sc)⟩)
        ⟨hd1, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sa)⟩
        ⟨hd2, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sb)⟩
        ⟨hd3, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sc)⟩ hC i1 i2
    | adt hs1 he1 hf1 hx hxs =>
      cases hb with
      | adt hs2 he2 hf2 hy hys =>
        cases hc with
        | adt hs3 he3 hf3 hz hzs =>
          exact tri_adt ih hO hs1 hs2 hs3 he1 he2 hf1 hf2 hf3 hx hy hz hxs hys hzs
            (fun _ m => Nat.lt_of_lt_of_le (size_adt m) (Nat.le_of_lt_succ sa))
            (fun _ m => Nat.lt_of_lt_of_le (size_adt m) (Nat.le_of_lt_succ sb))
            (fun _ m => Nat.lt_of_lt_of_le (size_adt m) (Nat.le_of_lt_succ sc))
        | quot hs3 he3 _ =>
          have := (sort_equality_same hs3 hs1).trans he1; rw [he3] at this; cases this
      | quot hs2 he2 _ =>
        have := (sort_equality_same hs2 hs1).trans he1; rw [he2] at this; cases this
    | quot hs1 he1 hx =>
      cases hb with
      | adt hs2 he2 _ _ _ =>
        have := (sort_equality_same hs1 hs2).trans he2; rw [he1] at this; cases this
      | quot hs2 he2 hy =>
        cases hc with
        | adt hs3 he3 _ _ _ =>
          have := (sort_equality_same hs1 hs3).trans he3; rw [he1] at this; cases this
        | quot hs3 he3 hz =>
          exact tri_quot hO hL hs1 hs2 hs3 he1 he2 he3 hx hy hz

end Main

/-! The comparison of values of a shape, under the laws. -/

section Results
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {T : Shape} {a b c : Value} {r r' : Bool}

/-- A comparison has at most one result. -/
theorem veq_unique (h : Veq O P a b r) (h' : Veq O P a b r') : r = r' := Ev.unique h h'

/-- A comparison has a result with some fuel when it has it with any more fuel. -/
theorem veq_iff (hO : O.Sound) : Veq O P a b r ↔ ∃ n, O.value_eq P n a b = .Ok r :=
  ev_iff_mono fun _ _ h => value_eq_mono_all hO h _ _

/-- The result of a comparison doesn't depend on the fuel that finds it. -/
theorem value_eq_fuel_ok (hO : O.Sound) {n m : Int} (h : O.value_eq P n a b = .Ok r)
    (h' : O.value_eq P m a b = .Ok r') : r = r' :=
  veq_unique ((veq_iff hO).2 ⟨n, h⟩) ((veq_iff hO).2 ⟨m, h'⟩)

variable (hO : O.Sound) (hL : Laws O P Rep)
include hO hL

theorem tri_of_shape (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b)
    (hc : HasS O P F Rep T c) : Tri O P a b c :=
  tri_below hO hL (sizeOf a + sizeOf b + sizeOf c + 1) T a b c (by omega) (by omega) (by omega)
    ha hb hc

/-- Two values of a shape are compared with enough fuel. -/
theorem veq_total (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) : ∃ r, Veq O P a b r :=
  (tri_of_shape hO hL ha hb ha).1

theorem veq_refl (ha : HasS O P F Rep T a) : Veq O P a a true :=
  (tri_of_shape hO hL ha ha ha).2.1

omit hL in
/-- For **every** key type whose count is given by `CountIs P kt N` (infinite or finite,
including ADTs/enums, recursive ADTs, tuples, sets, maps, type parameters, floating-point types),
no list of pairwise distinct `ValueCount.Typed` keys is longer than `N`. -/
theorem bound_of_countIs_typed
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {CK : Value → Prop} {kt : Ty} {N : Option Int}
    (hN : CountIs P kt N)
    (hT : ∀ v, CK v → ValueCount.Typed (CountsSame.progSorts P) (CountsSame.progCtors P) (erase kt) v) :
    Bound CK (eqB O P) N := by
  cases P with | Program fs cs ss is fe ft =>
  simp only [CountsSame.progSorts, CountsSame.progCtors] at hS hT
  intro n hn L hL hd
  subst hn
  have hbc : bounded_count ss cs (max n 1) (erase kt) = some (Semantics.min n (max n 1)) :=
    hN (max n 1) (by omega) rfl
  have hm : Semantics.min n (max n 1) = n := by unfold Semantics.min; split <;> omega
  rw [hm] at hbc
  obtain ⟨n', -, hc', -, hb⟩ := ValueCount.typed_count hO hS hbc
  have heq : (some n' : Option Int) = some n :=
    countIs_unique (fun c hc _ _ _ _ _ _ hP => by cases hP; exact hc' c hc) hN
  cases heq
  exact hb L (fun x hx => hT x (hL x hx)) (hd.imp fun h => by
    rintro ⟨fuel, hf⟩
    have hv : Veq O (.Program fs cs ss is fe ft) _ _ true := (veq_iff hO).2 ⟨fuel, hf⟩
    rw [eqB_of_veq hv] at h; cases h)

omit hL in
/-- `mapEqC_iff` for **every** key type using program-level `CountIs` and `ValueCount.Typed`. -/
theorem mapEqC_iff_of_typed
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {CK CV : Value → Prop} {kt : Ty} {N : Option Int}
    (hK : EquivOn CK (eqB O P)) (hN : CountIs P kt N)
    (hT : ∀ v, CK v → ValueCount.Typed (CountsSame.progSorts P) (CountsSame.progCtors P) (erase kt) v)
    {xs ys : List MapEntry} {d d' : Value} (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) :
    mapEqC (eqB O P) N xs d ys d' = true ↔
      (eqB O P d d' = true ∨ Cov (eqB O P) N xs ys) ∧
        ∀ k, CK k → eqB O P (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k d' ys) = true :=
  mapEqC_iff hK (bound_of_countIs_typed hO hS hN hT) hxs hys

omit hL in
/-- Every key type is counted as `KeysCount` asks, where the oracle is sound and the sorts of the
program are inhabited: finite or infinite, datatypes, tuples, sets and maps included. -/
theorem keysCount_all
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P)) (kt : Ty) :
    KeysCount O P kt :=
  ⟨countIs_progKeyN hO hS kt, fun n hn L hL hd =>
    bound_of_countIs_typed hO hS (countIs_progKeyN hO hS kt) (CK := fun x =>
      ValueCount.Typed (CountsSame.progSorts P) (CountsSame.progCtors P) (erase kt) x)
      (fun _ h => h) n hn L hL (hd.imp fun h => by simp only [eqB, Veq]; exact decide_eq_false_iff_not.mpr h)⟩

theorem veq_symm (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) (h : Veq O P a b r) :
    Veq O P b a r :=
  (tri_of_shape hO hL ha hb ha).2.2.1 r h

/-- Equal values compare alike to any value of their shape. -/
theorem veq_eucl (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) (hc : HasS O P F Rep T c)
    (hab : Veq O P a b true) (h : Veq O P a c r) : Veq O P b c r :=
  (tri_of_shape hO hL ha hb hc).2.2.2 hab r h

theorem veq_trans (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) (hc : HasS O P F Rep T c)
    (hab : Veq O P a b true) (hbc : Veq O P b c true) : Veq O P a c true :=
  veq_eucl hO hL hb ha hc (veq_symm hO hL ha hb hab) hbc

/-- Equal values compare alike to any value of their shape, on either side. -/
theorem veq_congr_right (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b)
    (hc : HasS O P F Rep T c) (hab : Veq O P a b true) (h : Veq O P c a r) : Veq O P c b r :=
  veq_symm hO hL hb hc (veq_eucl hO hL ha hb hc hab (veq_symm hO hL hc ha h))

/-- The equality of the values of a shape, with enough fuel, as an equivalence. -/
def veqSetoid : Setoid {v : Value // HasS O P F Rep T v} where
  r x y := Veq O P x.1 y.1 true
  iseqv := ⟨fun x => veq_refl hO hL x.2, fun {x y} h => veq_symm hO hL x.2 y.2 h,
    fun {x y z} h h' => veq_trans hO hL x.2 y.2 z.2 h h'⟩

instance : Nonempty Value := ⟨.UnitV⟩

omit hO hL in
/-- A chosen value of the class of `a` among the values of the shape `T`: the same for all the
values of a class. -/
noncomputable def canon (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (T : Shape) (a : Value) : Value :=
  Classical.epsilon fun x => HasS O P F Rep T x ∧ Veq O P a x true

/-- The chosen value of the class of a value has its shape and is equal to it. -/
theorem canon_spec (ha : HasS O P F Rep T a) :
    HasS O P F Rep T (canon O P F Rep T a) ∧ Veq O P a (canon O P F Rep T a) true :=
  Classical.epsilon_spec (p := fun x => HasS O P F Rep T x ∧ Veq O P a x true)
    ⟨a, ha, veq_refl hO hL ha⟩

/-- Two values of a shape are equal exactly when their classes have the same chosen value. -/
theorem canon_eq_iff (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) :
    canon O P F Rep T a = canon O P F Rep T b ↔ Veq O P a b true := by
  constructor
  · intro h
    obtain ⟨hca, hac⟩ := canon_spec hO hL ha
    obtain ⟨-, hbc⟩ := canon_spec hO hL hb
    rw [← h] at hbc
    exact veq_congr_right hO hL hca hb ha (veq_symm hO hL hb hca hbc) hac
  · intro h
    unfold canon
    congr 1
    funext x
    apply propext
    constructor
    · rintro ⟨hx, hax⟩; exact ⟨hx, veq_eucl hO hL ha hb hx h hax⟩
    · rintro ⟨hx, hbx⟩; exact ⟨hx, veq_eucl hO hL hb ha hx (veq_symm hO hL ha hb h) hbx⟩

end Results

end Inox.Quotient
