/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Inox.Quotient.Collections
public import Inox.Quotient.Laws
public import Inox.Quotient.Typed
import all Inox.Semantics

@[expose] public section


/-!
# Equal operands give equal collections

`Alike S a b` says that `a` and `b` are values of the shape `S` that the program finds equal, whose
bags have positive multiplicities and whose sets hold their elements once and carry their type (`Pos`,
as those that evaluation builds). Sets, bags and maps are
alike when they hold alike values, whatever order they list them in (`alike_set`, `alike_bag`,
`alike_map`), so the operations on alike collections have alike results. For maps this is said of
any relation of their values (`MapR`), as a map may hold values that aren't compared, such as
functions.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The constructors of a program. -/
def ctors : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- The sorts of a program. -/
def sorts : Program → List ADTSort
  | .Program _ _ ss _ _ _ => ss

/-- The type arguments of a value, resolved in a type environment. -/
def tag (O : Oracle) (tys : List TypeBinding) (tps : List Ty) : List Ty :=
  erase_all (O.resolve_all tys tps)

/-- The invariant of the sort of `c`, if it has one, holds of the value of `c` at `θ` that holds
`xs`. -/
def InvHolds (O : Oracle) (P : Program) (c : Id) (θ : List Ty) (xs : List Value) : Prop :=
  ∀ k s fs n tparams inv eq, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
    lookup_sort (sorts P) s = .Ok (.Sort n tparams (some inv) eq) →
      ∃ tps tys m r, tag O tys tps = θ ∧ fcall noGraph O P m inv tps tys [.ADTV c θ xs] = .Ok r ∧
        (r = .BoolV true ∨ ∃ t e, r = .PropV t e)

/-- The invariant of the sort of `c`, if it has one, is known of the value of `c` at `θ` that holds
`xs`: an evaluation found that it holds, as the construction of the value asks, the value has a
type, which asks the same, or the invariant is known of an equivalent value. -/
inductive Valid (O : Oracle) (P : Program) (c : Id) (θ : List Ty) : List Value → Prop where
  | inv {xs : List Value} : InvHolds O P c θ xs → Valid O P c θ xs
  | typed {xs : List Value} {env : Env} {s : Id} {args : List Ty} :
      O.has_type P env (.ADTV c θ xs) (.ADTType s args) = true → Valid O P c θ xs
  | equiv {xs ys : List Value} : equiv_values xs ys = true → Valid O P c θ xs → Valid O P c θ ys

/-- The bags in `v` have positive multiplicities and its values of sorts without an equivalence
satisfy their invariants, but for those in the representations of quotients. The sets in a value of
the shape hold their elements once, but for those that hold functions, and carry the type of these. -/
inductive Pos (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape)) : Shape → Value → Prop where
  | base {S : Shape} {v : Value} {k : Kind} : baseKind v = some k → Pos O P F S v
  | tuple {ss : List Shape} {xs : List Value} : (∀ p ∈ xs.zip ss, Pos O P F p.2 p.1) →
      Pos O P F (.tuple ss) (.TupleV xs)
  | set {s : Shape} {b : Ty} {xs : List Value} : shapeT (erase b) = s →
      List.Pairwise (fun a b => contains_function a = false → contains_function b = false →
        ∃ n, O.value_eq P n b a = .Ok false) xs → (∀ x ∈ xs, Pos O P F s x) →
      Pos O P F (.set s) (.SetV b xs)
  | bag {s : Shape} {b : Ty} {xs : List BagEntry} : (∀ x n, BagEntry.BagEntry x n ∈ xs → Pos O P F s x) →
      BagPos xs → Pos O P F (.bag s) (.BagV b xs)
  | map {K W : Shape} {k v : Ty} {xs : List MapEntry} {d : Value} :
      (∀ x w, MapEntry.MapEntry x w ∈ xs → Pos O P F K x) →
      (∀ x w, MapEntry.MapEntry x w ∈ xs → Pos O P F W w) → Pos O P F W d →
      Pos O P F (.map K W) (.MapV k v xs d)
  | adt {S : Shape} {c : Id} {tps : List Ty} {xs : List Value} : Valid O P c tps xs →
      (∀ ss, F c tps = some ss → ∀ p ∈ xs.zip ss, Pos O P F p.2 p.1) → Pos O P F S (.ADTV c tps xs)
  | quot {S : Shape} {c f : Id} {tps : List Ty} {xs : List Value} : sort_equality P c = some f →
      Pos O P F S (.ADTV c tps xs)

section
variable (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
  (Rep : Id → List Ty → Value → Prop)

/-- A value of a shape, whose bags have positive multiplicities. -/
def Good (S : Shape) (v : Value) : Prop := HasS O P F Rep S v ∧ Pos O P F S v

/-- Two values of a shape that the program finds equal. -/
def Alike (S : Shape) (a b : Value) : Prop :=
  Good O P F Rep S a ∧ Good O P F Rep S b ∧ Veq O P a b true

/-- Two sets of values of `S` that have the same classes of elements. -/
def SetE (S : Shape) (xs ys : List Value) : Prop :=
  (∀ x ∈ xs, Good O P F Rep S x) ∧ (∀ y ∈ ys, Good O P F Rep S y) ∧
    ∀ w, HasS O P F Rep S w → memB (eqB O P) xs w = memB (eqB O P) ys w

/-- The entries of a bag of values of `S`. -/
def BagS (S : Shape) (xs : List BagEntry) : Prop :=
  BagIn (Good O P F Rep S) xs ∧ BagPos xs ∧ BagDistinct (eqB O P) xs

/-- Two bags of values of `S` that give each class the same multiplicity. -/
def BagE (S : Shape) (xs ys : List BagEntry) : Prop :=
  BagS O P F Rep S xs ∧ BagS O P F Rep S ys ∧
    ∀ w, HasS O P F Rep S w → bagGetB (eqB O P) w xs = bagGetB (eqB O P) w ys

/-- Two maps of keys of `K` that give each class of keys values that `R` relates, where `R` also
relates the value of each entry and each default to some value, and the defaults to each other
unless the keys of the maps cover the count of the keys of `K`. -/
structure MapR (K : Shape) (R : Value → Value → Prop) (xs : List MapEntry) (d : Value)
    (ys : List MapEntry) (d' : Value) : Prop where
  left : MapIn (Good O P F Rep K) (fun v => ∃ w, R v w) xs
  right : MapIn (Good O P F Rep K) (fun w => ∃ v, R v w) ys
  dflt : R d d' ∨ Cov (eqB O P) (keyN K) xs ys
  dl : ∃ w, R d w
  dr : ∃ v, R v d'
  get : ∀ k, HasS O P F Rep K k → R (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k d' ys)

end

section Keys
variable {C : Value → Prop} {e : Value → Value → Bool}

theorem key_mapRemB {k x v : Value} : ∀ {xs : List MapEntry}, MapEntry.MapEntry x v ∈ xs →
    e x k = false → MapEntry.MapEntry x v ∈ mapRemB e k xs
  | [], h, _ => by cases h
  | .MapEntry y w :: rest, h, hx => by
    rw [mapRemB]
    rcases List.mem_cons.1 h with he | h
    · cases he; rw [hx]; exact List.mem_cons_self
    · split
      · exact key_mapRemB h hx
      · exact List.mem_cons_of_mem _ (key_mapRemB h hx)

theorem key_withoutB {ks : List Value} {x v : Value} : ∀ {xs : List MapEntry},
    MapEntry.MapEntry x v ∈ xs → memB e ks x = false → MapEntry.MapEntry x v ∈ withoutB e ks xs
  | [], h, _ => by cases h
  | .MapEntry y w :: rest, h, hx => by
    rw [withoutB]
    rcases List.mem_cons.1 h with he | h
    · cases he; rw [hx]; exact List.mem_cons_self
    · split
      · exact key_withoutB h hx
      · exact List.mem_cons_of_mem _ (key_withoutB h hx)

/-- Each key of a map is equal to a key of the map with an entry put at a key. -/
theorem key_mapPutB (hE : EquivOn C e) {us : List MapEntry} {k w x : Value} (hx : C x)
    (hm : ∃ v, MapEntry.MapEntry x v ∈ us) :
    ∃ y, (∃ v, MapEntry.MapEntry y v ∈ mapPutB e us k w) ∧ e x y = true := by
  obtain ⟨v, hv⟩ := hm
  cases hb : e x k
  · exact ⟨x, ⟨v, List.mem_cons_of_mem _ (key_mapRemB hv hb)⟩, hE.refl x hx⟩
  · exact ⟨k, ⟨w, List.mem_cons_self⟩, hb⟩

/-- Each key of `acc` and each of `ks` is equal to a key of `takeB`. -/
theorem keys_takeB (hE : EquivOn C e) {xs : List MapEntry} {d : Value}
    (hx : MapIn C (fun _ => True) xs) : ∀ {ks : List Value} {acc : List MapEntry},
    MapIn C (fun _ => True) acc → (∀ k ∈ ks, C k) → ∀ x, C x →
      ((∃ v, MapEntry.MapEntry x v ∈ acc) ∨ x ∈ ks) →
        ∃ y, (∃ v, MapEntry.MapEntry y v ∈ takeB e xs d acc ks) ∧ e x y = true
  | [], acc, _, _, x, cx, hm => by
    rcases hm with hm | hm
    · exact ⟨x, hm, hE.refl x cx⟩
    · cases hm
  | k :: ks, acc, ha, hk, x, cx, hm => by
    have ck := hk k List.mem_cons_self
    have ha' : MapIn C (fun _ => True) (mapPutB e acc k (mapGetB e k d xs)) :=
      mapPutB_in ha ck trivial
    have hk' : ∀ k ∈ ks, C k := fun k h => hk k (List.mem_cons_of_mem _ h)
    have hin : MapIn C (fun _ => True) (takeB e xs d (mapPutB e acc k (mapGetB e k d xs)) ks) :=
      takeB_in hx trivial ha' hk'
    have ih := keys_takeB hE hx (d := d) (ks := ks) ha' hk'
    show ∃ y, (∃ v, MapEntry.MapEntry y v ∈ takeB e xs d (mapPutB e acc k (mapGetB e k d xs)) ks) ∧
      e x y = true
    rcases hm with hm | hm
    · obtain ⟨y, hy, hxy⟩ := key_mapPutB hE cx hm (w := mapGetB e k d xs)
      have cy : C y := let ⟨v, hv⟩ := hy; (ha' y v hv).1
      obtain ⟨z, hz, hyz⟩ := ih y cy (.inl hy)
      exact ⟨z, hz, hE.trans cx cy (let ⟨v, hv⟩ := hz; (hin z v hv).1) hxy hyz⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ih x cx (.inl ⟨_, List.mem_cons_self⟩)
      · exact ih x cx (.inr hm)

end Keys

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {S K W : Shape}
  (hO : O.Sound) (hL : Laws O P Rep)
include hO hL

/-- The comparisons of the values of a shape have results, those of an equivalence. -/
theorem cmp_shape (S : Shape) : Cmp O P (HasS O P F Rep S) (eqB O P) where
  ev _ _ ha hb := veq_eqB (veq_total hO hL ha hb)
  equiv := equivOn_of fun _ _ _ ha hb hc => tri_of_shape hO hL ha hb hc

theorem alike_eqB {a b : Value} (ha : Good O P F Rep S a) (hb : Good O P F Rep S b) :
    Alike O P F Rep S a b ↔ eqB O P a b = true :=
  ⟨fun h => eqB_of_veq h.2.2, fun h => ⟨ha, hb, by
    have := veq_eqB (veq_total hO hL ha.1 hb.1); rwa [h] at this⟩⟩

theorem alike_refl {a : Value} (ha : Good O P F Rep S a) : Alike O P F Rep S a a :=
  ⟨ha, ha, veq_refl hO hL ha.1⟩

theorem alike_trans {a b c : Value} (h : Alike O P F Rep S a b) (h' : Alike O P F Rep S b c) :
    Alike O P F Rep S a c :=
  ⟨h.1, h'.2.1, veq_trans hO hL h.1.1 h.2.1.1 h'.2.1.1 h.2.2 h'.2.2⟩

theorem alike_symm {a b : Value} (h : Alike O P F Rep S a b) : Alike O P F Rep S b a :=
  ⟨h.2.1, h.1, veq_symm hO hL h.1.1 h.2.1.1 h.2.2⟩

/-- Alike values compare alike. -/
theorem alike_veq {a a' b b' : Value} (ha : Alike O P F Rep S a a') (hb : Alike O P F Rep S b b')
    {r : Bool} (h : Veq O P a b r) : Veq O P a' b' r :=
  veq_congr_right hO hL hb.1.1 hb.2.1.1 ha.2.1.1 hb.2.2
    (veq_eucl hO hL ha.1.1 ha.2.1.1 hb.1.1 ha.2.2 h)

omit hL in
/-- Two values of a base shape are alike when they are the same. -/
theorem alike_base {k : Kind} {a b : Value} :
    Alike O P F Rep (.base k) a b ↔ baseKind a = some k ∧ inRange a = true ∧ b = a := by
  constructor
  · rintro ⟨⟨ha, -⟩, ⟨hb, -⟩, h⟩
    cases ha with | base ha ia =>
    cases hb with | base hb =>
    refine ⟨ha, ia, ?_⟩
    obtain ⟨n, hn⟩ := h.at
    rw [ve_base hO.toSoundRest ha hb] at hn
    simpa [eq_comm] using hn
  · rintro ⟨ha, ia, rfl⟩
    refine ⟨⟨.base ha ia, .base ha⟩, ⟨.base ha ia, .base ha⟩, ev_const fun m => ?_⟩
    rw [ve_base hO.toSoundRest ha ha]; simp

/-! ## Sets -/

/-- The set of type `t` of the elements `xs` carries the type of elements of the shape `S`, and holds
each that holds no function once. -/
def SetD (O : Oracle) (P : Program) (S : Shape) (t : Ty) (xs : List Value) : Prop :=
  shapeT (erase t) = S ∧ List.Pairwise (fun a b => contains_function a = false →
    contains_function b = false → eqB O P b a = false) xs

theorem alike_set {t t' : Ty} {xs ys : List Value} :
    Alike O P F Rep (.set S) (.SetV t xs) (.SetV t' ys) ↔
      SetE O P F Rep S xs ys ∧ SetD O P S t xs ∧ SetD O P S t' ys := by
  have hC := cmp_shape (F := F) hO hL S
  have key : (∀ x ∈ xs, HasS O P F Rep S x) → (∀ x ∈ ys, HasS O P F Rep S x) →
      (Veq O P (.SetV t xs) (.SetV t' ys) true ↔
        ∀ w, HasS O P F Rep S w → memB (eqB O P) xs w = memB (eqB O P) ys w) := by
    intro hx hy
    have h1 := veq_set hO.toSoundRest (eqB O P) (b := t) (b' := t') (xs := xs) (ys := ys)
      fun x hx' y hy' => hC.ev x y
        ((List.mem_append.1 hx').elim (hx x) (hy x)) ((List.mem_append.1 hy').elim (hx y) (hy y))
    rw [← setEqB_iff hC.equiv hx hy]
    exact ⟨fun h => veq_unique h1 h, fun h => by rwa [h] at h1⟩
  have dist : ∀ {zs : List Value}, (∀ x ∈ zs, HasS O P F Rep S x) →
      (List.Pairwise (fun a b => contains_function a = false → contains_function b = false →
          ∃ n, O.value_eq P n b a = .Ok false) zs ↔
        List.Pairwise (fun a b => contains_function a = false → contains_function b = false →
          eqB O P b a = false) zs) := by
    intro zs hz
    refine ⟨fun h => h.imp fun h h1 h2 => let ⟨_, hn⟩ := h h1 h2
      eqB_of_veq (ev_of_mono (fun _ _ h => value_eq_mono_all hO h _ _) hn), fun h => ?_⟩
    refine h.imp_of_mem fun {a b} ma mb hab h1 h2 => ?_
    have := hC.ev b a (hz b mb) (hz a ma)
    rw [hab h1 h2] at this; exact this.at
  constructor
  · rintro ⟨⟨hx, px⟩, ⟨hy, py⟩, h⟩
    cases hx with | set hx =>
    cases hy with | set hy =>
    cases px with
    | base hk => cases hk
    | set tx dx px =>
    cases py with
    | base hk => cases hk
    | set ty dy py =>
    exact ⟨⟨fun x m => ⟨hx x m, px x m⟩, fun x m => ⟨hy x m, py x m⟩, (key hx hy).1 h⟩,
      ⟨tx, (dist hx).1 dx⟩, ty, (dist hy).1 dy⟩
  · rintro ⟨⟨hx, hy, h⟩, ⟨tx, dx⟩, ty, dy⟩
    exact ⟨⟨.set fun x m => (hx x m).1, .set tx ((dist fun x m => (hx x m).1).2 dx) fun x m => (hx x m).2⟩,
      ⟨.set fun x m => (hy x m).1, .set ty ((dist fun x m => (hy x m).1).2 dy) fun x m => (hy x m).2⟩,
      (key (fun x m => (hx x m).1) fun x m => (hy x m).1).2 h⟩

omit hO hL in
theorem SetD.insert {t : Ty} {xs : List Value} {v : Value} (h : SetD O P S t xs) :
    SetD O P S t (insB (eqB O P) xs v) := by
  refine ⟨h.1, ?_⟩
  unfold insB
  split
  · next hf => exact List.pairwise_cons.2 ⟨fun _ _ h => (by rw [hf] at h; cases h), h.2⟩
  split
  · exact h.2
  · next hm =>
    refine List.pairwise_cons.2 ⟨fun x mx _ hxf => ?_, h.2⟩
    rw [Bool.eq_false_iff]
    intro he
    exact hm (List.any_eq_true.2 ⟨x, mem_without_functions.2 ⟨mx, hxf⟩, he⟩)

omit hO hL in
theorem SetD.insertAll {t : Ty} : ∀ {vs xs : List Value}, SetD O P S t xs →
    SetD O P S t (insAllB (eqB O P) xs vs)
  | [], _, h => h
  | _ :: vs, _, h => SetD.insertAll (vs := vs) h.insert

omit hO hL in
theorem SetD.filter {t : Ty} {xs ys : List Value} (h : SetD O P S t xs) (keep : Bool) :
    SetD O P S t (filterB (eqB O P) ys keep xs) := by
  have sub : ∀ zs : List Value, (filterB (eqB O P) ys keep zs).Sublist zs := by
    intro zs
    induction zs with
    | nil => exact .slnil
    | cons z zs ih =>
      rw [filterB]
      split
      · exact ih.cons_cons _
      · exact ih.cons _
  exact ⟨h.1, h.2.sublist (sub xs)⟩

omit hO hL in
theorem alike_set_inv {a b : Value} (h : Alike O P F Rep (.set S) a b) :
    ∃ t xs t' ys, a = .SetV t xs ∧ b = .SetV t' ys := by
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, -⟩ := h
  cases ha with | set _ => cases hb with | set _ => exact ⟨_, _, _, _, rfl, rfl⟩

omit hO hL in
theorem SetE.nil : SetE O P F Rep S [] [] :=
  ⟨nofun, nofun, fun _ _ => rfl⟩

/-- Alike elements are in both of two equal sets, or in none. -/
theorem SetE.mem {xs ys : List Value} (h : SetE O P F Rep S xs ys) {v w : Value}
    (hv : Alike O P F Rep S v w) : memB (eqB O P) ys w = memB (eqB O P) xs v := by
  rw [h.2.2 v hv.1.1]
  exact (memB_congr (cmp_shape hO hL S).equiv (fun y m => (h.2.1 y m).1) hv.1.1 hv.2.1.1
    (eqB_of_veq hv.2.2)).symm

theorem SetE.insert {xs ys : List Value} (h : SetE O P F Rep S xs ys) {v w : Value}
    (hv : Alike O P F Rep S v w) :
    SetE O P F Rep S (insB (eqB O P) xs v) (insB (eqB O P) ys w) := by
  have hE := (cmp_shape (F := F) hO hL S).equiv
  refine ⟨insB_in h.1 hv.1, insB_in h.2.1 hv.2.1, fun u hu => ?_⟩
  rw [memB_insB hE (fun x m => (h.1 x m).1) hv.1.1 hu,
    memB_insB hE (fun x m => (h.2.1 x m).1) hv.2.1.1 hu, h.2.2 u hu,
    hE.eucl v w u hv.1.1 hv.2.1.1 hu (eqB_of_veq hv.2.2)]

theorem SetE.insertAll {xs ys vs ws : List Value} (h : SetE O P F Rep S xs ys)
    (hv : SetE O P F Rep S vs ws) :
    SetE O P F Rep S (insAllB (eqB O P) xs vs) (insAllB (eqB O P) ys ws) := by
  have hE := (cmp_shape (F := F) hO hL S).equiv
  refine ⟨insAllB_in h.1 hv.1, insAllB_in h.2.1 hv.2.1, fun u hu => ?_⟩
  rw [memB_insAllB hE hu (fun x m => (h.1 x m).1) fun x m => (hv.1 x m).1,
    memB_insAllB hE hu (fun x m => (h.2.1 x m).1) fun x m => (hv.2.1 x m).1, h.2.2 u hu,
    hv.2.2 u hu]

theorem SetE.filter {xs ys vs ws : List Value} (h : SetE O P F Rep S xs ys)
    (hv : SetE O P F Rep S vs ws) (keep : Bool) :
    SetE O P F Rep S (filterB (eqB O P) vs keep xs) (filterB (eqB O P) ws keep ys) := by
  have hE := (cmp_shape (F := F) hO hL S).equiv
  refine ⟨filterB_in h.1, filterB_in h.2.1, fun u hu => ?_⟩
  rw [memB_filterB hE (fun x m => (hv.1 x m).1) hu fun x m => (h.1 x m).1,
    memB_filterB hE (fun x m => (hv.2.1 x m).1) hu fun x m => (h.2.1 x m).1, h.2.2 u hu,
    hv.2.2 u hu]

/-- Sets of alike elements, position by position, are equal. -/
theorem SetE.of_forall {xs ys : List Value} (h : List.Forall₂ (Alike O P F Rep S) xs ys) :
    SetE O P F Rep S xs ys := by
  have hE := (cmp_shape (F := F) hO hL S).equiv
  induction h with
  | nil => exact .nil
  | @cons x y xs ys hxy _ ih =>
    refine ⟨List.forall_mem_cons.2 ⟨hxy.1, ih.1⟩, List.forall_mem_cons.2 ⟨hxy.2.1, ih.2.1⟩,
      fun u hu => ?_⟩
    have := ih.2.2 u hu
    simp only [memB, List.any_cons] at this ⊢
    rw [this, hE.eucl x y u hxy.1.1 hxy.2.1.1 hu (eqB_of_veq hxy.2.2)]

/-- The inclusion of equal sets in equal sets. -/
theorem SetE.sub {xs ys vs ws : List Value} (h : SetE O P F Rep S xs ys)
    (hv : SetE O P F Rep S vs ws) :
    (xs.all fun x => vs.any fun y => eqB O P y x) = (ys.all fun x => ws.any fun y => eqB O P y x) := by
  have hE := (cmp_shape (F := F) hO hL S).equiv
  have half : ∀ {xs ys vs ws : List Value}, (∀ x ∈ xs, Good O P F Rep S x) →
      (∀ x ∈ ys, Good O P F Rep S x) → (∀ x ∈ ws, Good O P F Rep S x) →
      (∀ w, HasS O P F Rep S w → memB (eqB O P) xs w = memB (eqB O P) ys w) →
      (∀ w, HasS O P F Rep S w → memB (eqB O P) vs w = memB (eqB O P) ws w) →
      (xs.all fun x => memB (eqB O P) vs x) = true → (ys.all fun x => memB (eqB O P) ws x) = true := by
    intro xs ys vs ws hx hy hw h1 h2 hs
    rw [List.all_eq_true] at hs ⊢
    intro y my
    have hy1 := (hy y my).1
    have : memB (eqB O P) xs y = true := by
      rw [h1 y hy1]; exact List.any_eq_true.2 ⟨y, my, hE.refl y hy1⟩
    obtain ⟨x, mx, hxy⟩ := List.any_eq_true.1 this
    have hx1 := (hx x mx).1
    rw [← memB_congr hE (fun z m => (hw z m).1) hx1 hy1 hxy, ← h2 x hx1]
    exact hs x mx
  rw [Bool.eq_iff_iff]
  exact ⟨half h.1 h.2.1 hv.2.1 h.2.2 hv.2.2,
    half h.2.1 h.1 hv.1 (fun w hw => (h.2.2 w hw).symm) fun w hw => (hv.2.2 w hw).symm⟩

/-! ## Bags -/

theorem alike_bag {t t' : Ty} {xs ys : List BagEntry} :
    Alike O P F Rep (.bag S) (.BagV t xs) (.BagV t' ys) ↔ BagE O P F Rep S xs ys := by
  have hC := cmp_shape (F := F) hO hL S
  have key : BagS O P F Rep S xs → BagS O P F Rep S ys →
      (Veq O P (.BagV t xs) (.BagV t' ys) true ↔
        ∀ w, HasS O P F Rep S w → bagGetB (eqB O P) w xs = bagGetB (eqB O P) w ys) := by
    intro hx hy
    have m : ∀ {zs : List BagEntry}, BagS O P F Rep S zs → ∀ x ∈ bag_elems zs, HasS O P F Rep S x :=
      fun hz x hm => let ⟨n, hn⟩ := mem_bag_elems' hm; (hz.1 x n hn).1
    have h1 := veq_bag hO.toSoundRest (eqB O P) (b := t) (b' := t') (xs := xs) (ys := ys)
      fun x hx' y hy' => hC.ev x y
        ((List.mem_append.1 hx').elim (m hx x) (m hy x))
        ((List.mem_append.1 hy').elim (m hx y) (m hy y))
    rw [← bagEqB_iff hC.equiv (fun x n h => (hx.1 x n h).1) (fun x n h => (hy.1 x n h).1) hx.2.2
      hy.2.2]
    exact ⟨fun h => veq_unique h1 h, fun h => by rwa [h] at h1⟩
  have dist : ∀ {zs : List BagEntry}, BagS O P F Rep S zs →
      List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) (bag_elems zs) := by
    intro zs hz
    refine hz.2.2.imp_of_mem fun {a b} ma mb hab => ?_
    obtain ⟨n, hn⟩ := mem_bag_elems' ma
    obtain ⟨k, hk⟩ := mem_bag_elems' mb
    have := hC.ev a b (hz.1 a n hn).1 (hz.1 b k hk).1
    rw [hab] at this; exact this.at
  constructor
  · rintro ⟨⟨hx, px⟩, ⟨hy, py⟩, h⟩
    cases hx with | bag hx dx =>
    cases hy with | bag hy dy =>
    cases px with
    | base hk => cases hk
    | bag px qx =>
    cases py with
    | base hk => cases hk
    | bag py qy =>
    have sx : BagS O P F Rep S xs := ⟨fun x n m => ⟨hx x n m, px x n m⟩, qx, bagDistinct_of hO dx⟩
    have sy : BagS O P F Rep S ys := ⟨fun x n m => ⟨hy x n m, py x n m⟩, qy, bagDistinct_of hO dy⟩
    exact ⟨sx, sy, (key sx sy).1 h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨.bag (fun x n m => (hx.1 x n m).1) (dist hx), .bag (fun x n m => (hx.1 x n m).2) hx.2.1⟩,
      ⟨.bag (fun x n m => (hy.1 x n m).1) (dist hy), .bag (fun x n m => (hy.1 x n m).2) hy.2.1⟩,
      (key hx hy).2 h⟩

omit hO hL in
theorem alike_bag_inv {a b : Value} (h : Alike O P F Rep (.bag S) a b) :
    ∃ t xs t' ys, a = .BagV t xs ∧ b = .BagV t' ys := by
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, -⟩ := h
  cases ha with | bag _ _ => cases hb with | bag _ _ => exact ⟨_, _, _, _, rfl, rfl⟩

omit hO hL in
theorem BagE.nil : BagE O P F Rep S [] [] :=
  ⟨⟨nofun, nofun, .nil⟩, ⟨nofun, nofun, .nil⟩, fun _ _ => rfl⟩

/-- Alike elements have the same multiplicity in equal bags. -/
theorem BagE.get {xs ys : List BagEntry} (h : BagE O P F Rep S xs ys) {v w : Value}
    (hv : Alike O P F Rep S v w) : bagGetB (eqB O P) w ys = bagGetB (eqB O P) v xs := by
  rw [h.2.2 v hv.1.1]
  exact (bagGetB_congr (cmp_shape hO hL S).equiv hv.1.1 hv.2.1.1 (eqB_of_veq hv.2.2)
    fun y n m => (h.2.1.1 y n m).1).symm

theorem bagS_set {xs : List BagEntry} (h : BagS O P F Rep S xs) {v : Value}
    (hv : Good O P F Rep S v) (n : Int) : BagS O P F Rep S (bagSetB (eqB O P) xs v n) :=
  ⟨bagSetB_in h.1 hv, bagSetB_pos h.2.1, bagSetB_distinct (cmp_shape (F := F) hO hL S).equiv hv.1
    (fun x n m => (h.1 x n m).1) h.2.2⟩

theorem BagE.set {xs ys : List BagEntry} (h : BagE O P F Rep S xs ys) {v w : Value}
    (hv : Alike O P F Rep S v w) (n : Int) :
    BagE O P F Rep S (bagSetB (eqB O P) xs v n) (bagSetB (eqB O P) ys w n) := by
  have hE := (cmp_shape (F := F) hO hL S).equiv
  refine ⟨bagS_set hO hL h.1 hv.1 n, bagS_set hO hL h.2.1 hv.2.1 n, fun u hu => ?_⟩
  rw [bagGetB_bagSetB hE hv.1.1 hu (fun x n m => (h.1.1 x n m).1) h.1.2.2,
    bagGetB_bagSetB hE hv.2.1.1 hu (fun x n m => (h.2.1.1 x n m).1) h.2.1.2.2, h.2.2 u hu,
    hE.eucl v w u hv.1.1 hv.2.1.1 hu (eqB_of_veq hv.2.2)]

theorem bagS_merge {op : BagOp} {vs : List BagEntry} : ∀ {xs acc : List BagEntry},
    BagS O P F Rep S acc → BagIn (Good O P F Rep S) xs →
      BagS O P F Rep S (bagMergeB (eqB O P) op vs acc xs)
  | [], _, ha, _ => by rw [bagMergeB]; exact ha
  | .BagEntry x n :: xs, _, ha, hx => by
    rw [bagMergeB]
    exact bagS_merge (bagS_set hO hL ha (hx x n List.mem_cons_self) _)
      fun y k hy => hx y k (List.mem_cons_of_mem _ hy)

theorem bagS_add : ∀ {xs acc : List BagEntry},
    BagS O P F Rep S acc → BagIn (Good O P F Rep S) xs →
      BagS O P F Rep S (bagAddB (eqB O P) acc xs)
  | [], _, ha, _ => by rw [bagAddB]; exact ha
  | .BagEntry x n :: xs, _, ha, hx => by
    rw [bagAddB]
    exact bagS_add (bagS_set hO hL ha (hx x n List.mem_cons_self) _)
      fun y k hy => hx y k (List.mem_cons_of_mem _ hy)

theorem BagE.merge {op : BagOp} (hop : op ≠ .UnionOp) {xs ys vs ws : List BagEntry}
    (h : BagE O P F Rep S xs ys) (hv : BagE O P F Rep S vs ws) :
    BagE O P F Rep S (bagMergeB (eqB O P) op vs [] xs) (bagMergeB (eqB O P) op ws [] ys) := by
  have hE := (cmp_shape (F := F) hO hL S).equiv
  refine ⟨bagS_merge hO hL BagE.nil.1 h.1.1, bagS_merge hO hL BagE.nil.1 h.2.1.1, fun u hu => ?_⟩
  rw [bagGetB_merge hE hop (fun x n m => (h.1.1 x n m).1) (fun x n m => (hv.1.1 x n m).1) h.1.2.2
      hv.1.2.1 hu,
    bagGetB_merge hE hop (fun x n m => (h.2.1.1 x n m).1) (fun x n m => (hv.2.1.1 x n m).1)
      h.2.1.2.2 hv.2.1.2.1 hu, h.2.2 u hu, hv.2.2 u hu]

theorem BagE.add {xs ys vs ws : List BagEntry} (h : BagE O P F Rep S xs ys)
    (hv : BagE O P F Rep S vs ws) :
    BagE O P F Rep S (bagAddB (eqB O P) xs vs) (bagAddB (eqB O P) ys ws) := by
  have hE := (cmp_shape (F := F) hO hL S).equiv
  refine ⟨bagS_add hO hL h.1 hv.1.1, bagS_add hO hL h.2.1 hv.2.1.1, fun u hu => ?_⟩
  rw [bagGetB_add hE (fun x n m => (h.1.1 x n m).1) (fun x n m => (hv.1.1 x n m).1) h.1.2.2
      hv.1.2.2 h.1.2.1 hu,
    bagGetB_add hE (fun x n m => (h.2.1.1 x n m).1) (fun x n m => (hv.2.1.1 x n m).1)
      h.2.1.2.2 hv.2.1.2.2 h.2.1.2.1 hu, h.2.2 u hu, hv.2.2 u hu]

/-! ## Maps, of any relation of their values -/

variable {R : Value → Value → Prop}

omit hO hL in
theorem MapR.nil {d d' : Value} (hd : R d d') : MapR O P F Rep K R [] d [] d' :=
  ⟨nofun, nofun, .inl hd, ⟨_, hd⟩, ⟨_, hd⟩, fun _ _ => hd⟩

omit hO hL in
theorem MapR.keys_left {xs ys : List MapEntry} {d d' : Value}
    (h : MapR O P F Rep K R xs d ys d') : MapIn (HasS O P F Rep K) (fun v => ∃ w, R v w) xs :=
  fun x v m => ⟨(h.left x v m).1.1, (h.left x v m).2⟩

omit hO hL in
theorem MapR.keys_right {xs ys : List MapEntry} {d d' : Value}
    (h : MapR O P F Rep K R xs d ys d') : MapIn (HasS O P F Rep K) (fun w => ∃ v, R v w) ys :=
  fun x v m => ⟨(h.right x v m).1.1, (h.right x v m).2⟩

/-- Related maps have related values at alike keys. -/
theorem MapR.lookup {xs ys : List MapEntry} {d d' k k' : Value}
    (h : MapR O P F Rep K R xs d ys d') (hk : Alike O P F Rep K k k') :
    R (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k' d' ys) := by
  have hE := (cmp_shape (F := F) hO hL K).equiv
  rw [← mapGetB_congr hE hk.1.1 hk.2.1.1 (eqB_of_veq hk.2.2) h.keys_right]
  exact h.get k hk.1.1

theorem MapR.put {xs ys : List MapEntry} {d d' k k' v v' : Value}
    (h : MapR O P F Rep K R xs d ys d') (hk : Alike O P F Rep K k k') (hv : R v v') :
    MapR O P F Rep K R (mapPutB (eqB O P) xs k v) d (mapPutB (eqB O P) ys k' v') d' := by
  have hE := (cmp_shape (F := F) hO hL K).equiv
  have tx : MapIn (HasS O P F Rep K) (fun _ => True) xs := fun x w m => ⟨(h.keys_left x w m).1, trivial⟩
  have ty : MapIn (HasS O P F Rep K) (fun _ => True) ys := fun x w m => ⟨(h.keys_right x w m).1, trivial⟩
  refine ⟨mapPutB_in h.left hk.1 ⟨_, hv⟩, mapPutB_in h.right hk.2.1 ⟨_, hv⟩,
    h.dflt.imp id fun c => cov_mono hE tx ty (mapPutB_in tx hk.1.1 trivial)
      (mapPutB_in ty hk.2.1.1 trivial) (fun x hx => ?_) c, h.dl, h.dr, fun u hu => ?_⟩
  · rcases hx with hx | hx
    · have cx := let ⟨w, hw⟩ := hx; (tx x w hw).1
      obtain ⟨y, hy, hxy⟩ := key_mapPutB hE cx hx (w := v)
      exact ⟨y, .inl hy, hxy⟩
    · have cx := let ⟨w, hw⟩ := hx; (ty x w hw).1
      obtain ⟨y, hy, hxy⟩ := key_mapPutB hE cx hx (w := v')
      exact ⟨y, .inr hy, hxy⟩
  rw [mapGetB_mapPutB hE hk.1.1 hu h.keys_left, mapGetB_mapPutB hE hk.2.1.1 hu h.keys_right,
    hE.eucl k k' u hk.1.1 hk.2.1.1 hu (eqB_of_veq hk.2.2)]
  split
  · exact hv
  · exact h.get u hu

/-- The entries of `xs` at the keys `ks`, and those of `vs` at the others. -/
theorem MapR.merge {ks ks' : List Value} {xs ys vs ws : List MapEntry} {d d' c c' : Value}
    (hk : SetE O P F Rep K ks ks') (h : MapR O P F Rep K R xs d ys d')
    (hv : MapR O P F Rep K R vs c ws c') :
    MapR O P F Rep K R (takeB (eqB O P) xs d (withoutB (eqB O P) ks vs) ks) c
      (takeB (eqB O P) ys d' (withoutB (eqB O P) ks' ws) ks') c' := by
  have hE := (cmp_shape (F := F) hO hL K).equiv
  have k1 : ∀ k ∈ ks, HasS O P F Rep K k := fun k m => (hk.1 k m).1
  have k2 : ∀ k ∈ ks', HasS O P F Rep K k := fun k m => (hk.2.1 k m).1
  have t : ∀ {us : List MapEntry} {R' : Value → Prop}, MapIn (Good O P F Rep K) R' us →
      MapIn (HasS O P F Rep K) (fun _ => True) us := fun hu x w m => ⟨(hu x w m).1.1, trivial⟩
  have cov : ∀ {zs us : List MapEntry} {ls : List Value} {e : Value},
      MapIn (HasS O P F Rep K) (fun _ => True) zs → MapIn (HasS O P F Rep K) (fun _ => True) us →
      (∀ k ∈ ls, HasS O P F Rep K k) → ∀ x, (∃ v, MapEntry.MapEntry x v ∈ us) →
        ∃ y, (∃ v, MapEntry.MapEntry y v ∈ takeB (eqB O P) zs e (withoutB (eqB O P) ls us) ls) ∧
          eqB O P x y = true := by
    intro zs us ls e hz hu hl x ⟨v, hm⟩
    have cx := (hu x v hm).1
    have hw : MapIn (HasS O P F Rep K) (fun _ => True) (withoutB (eqB O P) ls us) :=
      fun y w m => hu y w (withoutB_sub _ m)
    cases hb : memB (eqB O P) ls x
    · exact keys_takeB hE hz hw hl x cx (.inl ⟨v, key_withoutB hm hb⟩)
    · obtain ⟨y, hy, hyx⟩ := List.any_eq_true.1 hb
      obtain ⟨z, hz', hyz⟩ := keys_takeB hE hz hw hl y (hl y hy) (.inr hy) (d := e)
      have cz := let ⟨v, hv⟩ := hz'; (takeB_in hz trivial hw hl z v hv).1
      exact ⟨z, hz', hE.trans cx (hl y hy) cz (by rw [hE.symm x y cx (hl y hy)]; exact hyx) hyz⟩
  refine ⟨takeB_in h.left h.dl (fun x v m => hv.left x v (withoutB_sub _ m)) hk.1,
    takeB_in h.right h.dr (fun x v m => hv.right x v (withoutB_sub _ m)) hk.2.1,
    hv.dflt.imp id fun cv => cov_mono hE (t hv.left) (t hv.right)
      (takeB_in (t h.left) trivial (fun x v m => t hv.left x v (withoutB_sub _ m)) k1)
      (takeB_in (t h.right) trivial (fun x v m => t hv.right x v (withoutB_sub _ m)) k2)
      (fun x hx => ?_) cv, hv.dl, hv.dr, fun u hu => ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨y, hy, hxy⟩ := cov (t h.left) (t hv.left) k1 x hx (e := d)
      exact ⟨y, .inl hy, hxy⟩
    · obtain ⟨y, hy, hxy⟩ := cov (t h.right) (t hv.right) k2 x hx (e := d')
      exact ⟨y, .inr hy, hxy⟩
  rw [mapGetB_takeB hE h.keys_left h.dl hu
      (fun x v m => hv.keys_left x v (withoutB_sub _ m)) k1,
    mapGetB_takeB hE h.keys_right h.dr hu
      (fun x v m => hv.keys_right x v (withoutB_sub _ m)) k2,
    mapGetB_withoutB hE k1 hu hv.keys_left, mapGetB_withoutB hE k2 hu hv.keys_right,
    hk.2.2 u hu]
  split
  · exact h.get u hu
  · exact hv.get u hu

/-- Two maps of comparable values are equal when they give each class of keys equal values, and
their defaults are equal or their keys cover the count of the keys. -/
theorem veq_map_iff {t u t' u' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (ht : KeyCnt P K t) (hx : MapIn (Good O P F Rep K) (Good O P F Rep W) xs)
    (hy : MapIn (Good O P F Rep K) (Good O P F Rep W) ys) (hd : Good O P F Rep W d)
    (hd' : Good O P F Rep W d') :
    Veq O P (.MapV t u xs d) (.MapV t' u' ys d') true ↔
      (eqB O P d d' = true ∨ Cov (eqB O P) (keyN K) xs ys) ∧ ∀ k, HasS O P F Rep K k →
        eqB O P (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k d' ys) = true := by
  have hK := cmp_shape (F := F) hO hL K
  have hW := cmp_shape (F := F) hO hL W
  have val : ∀ a, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a → HasS O P F Rep W a := by
    have m : ∀ a k, MapEntry.MapEntry k a ∈ xs ++ ys → HasS O P F Rep W a := fun a k h =>
      (List.mem_append.1 h).elim (fun h => (hx k a h).2.1) fun h => (hy k a h).2.1
    rintro a ((rfl | ⟨k, h⟩) | (rfl | ⟨k, h⟩))
    · exact hd.1
    · exact m a k h
    · exact hd'.1
    · exact m a k h
  have ky : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → HasS O P F Rep K x := fun x v h =>
    (List.mem_append.1 h).elim (fun h => (hx x v h).1.1) fun h => (hy x v h).1.1
  have h1 := veq_map hO.toSoundRest (eqB O P) ht.2 (kt := t) (vt := u)
    (kt' := t') (vt' := u') (xs := xs) (ys := ys) (d := d) (d' := d')
    (fun x v hx' y w hy' => hK.ev x y (ky x v hx') (ky y w hy'))
    fun a b ha hb => hW.ev a b (val a ha) (val b hb)
  rw [← mapEqC_iff (CV := HasS O P F Rep W) hK.equiv (bound_hasS hO hL)
    (fun x v m => ⟨(hx x v m).1.1, (hx x v m).2.1⟩) fun x v m => ⟨(hy x v m).1.1, (hy x v m).2.1⟩]
  exact ⟨fun h => veq_unique h1 h, fun h => by rwa [h] at h1⟩

/-- Two maps of comparable values with **any** key type counted by `CountIs P t N` (infinite or
finite, including ADTs/enums, recursive ADTs, tuples, sets, maps, type parameters, floating-point
types) are equal when they give each class of keys equal values, and their defaults are equal or
their keys cover `N`. -/
theorem veq_map_iff_typed
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {t u t' u' : Ty} {N : Option Int} {xs ys : List MapEntry} {d d' : Value}
    (hN : CountIs P t N)
    (hT : ∀ v, HasS O P F Rep K v →
      ValueCount.Typed (CountsSame.progSorts P) (CountsSame.progCtors P) (erase t) v)
    (hx : MapIn (Good O P F Rep K) (Good O P F Rep W) xs)
    (hy : MapIn (Good O P F Rep K) (Good O P F Rep W) ys) (hd : Good O P F Rep W d)
    (hd' : Good O P F Rep W d') :
    Veq O P (.MapV t u xs d) (.MapV t' u' ys d') true ↔
      (eqB O P d d' = true ∨ Cov (eqB O P) N xs ys) ∧ ∀ k, HasS O P F Rep K k →
        eqB O P (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k d' ys) = true := by
  have hK := cmp_shape (F := F) hO hL K
  have hW := cmp_shape (F := F) hO hL W
  have val : ∀ a, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a → HasS O P F Rep W a := by
    have m : ∀ a k, MapEntry.MapEntry k a ∈ xs ++ ys → HasS O P F Rep W a := fun a k h =>
      (List.mem_append.1 h).elim (fun h => (hx k a h).2.1) fun h => (hy k a h).2.1
    rintro a ((rfl | ⟨k, h⟩) | (rfl | ⟨k, h⟩))
    · exact hd.1
    · exact m a k h
    · exact hd'.1
    · exact m a k h
  have ky : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys → HasS O P F Rep K x := fun x v h =>
    (List.mem_append.1 h).elim (fun h => (hx x v h).1.1) fun h => (hy x v h).1.1
  have h1 := veq_map hO.toSoundRest (eqB O P) hN (kt := t) (vt := u)
    (kt' := t') (vt' := u') (xs := xs) (ys := ys) (d := d) (d' := d')
    (fun x v hx' y w hy' => hK.ev x y (ky x v hx') (ky y w hy'))
    fun a b ha hb => hW.ev a b (val a ha) (val b hb)
  rw [← mapEqC_iff_of_typed hO hS hK.equiv hN hT
    (fun x v m => ⟨(hx x v m).1.1, (hx x v m).2.1⟩) fun x v m => ⟨(hy x v m).1.1, (hy x v m).2.1⟩]
  exact ⟨fun h => veq_unique h1 h, fun h => by rwa [h] at h1⟩

/-- Maps of comparable values are alike when they give each class of keys alike values, and
alike defaults unless their keys cover the count of the keys. -/
theorem alike_map {t u t' u' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (ht : KeyCnt P K t) (ht' : KeyCnt P K t') :
    Alike O P F Rep (.map K W) (.MapV t u xs d) (.MapV t' u' ys d') ↔
      MapR O P F Rep K (Alike O P F Rep W) xs d ys d' := by
  constructor
  · rintro ⟨⟨hx, px⟩, ⟨hy, py⟩, h⟩
    cases hx with | map kx vx dx _ =>
    cases hy with | map ky vy dy _ =>
    cases px with
    | base hk => cases hk
    | map qx wx ex =>
    cases py with
    | base hk => cases hk
    | map qy wy ey =>
    have mx : MapIn (Good O P F Rep K) (Good O P F Rep W) xs :=
      fun x v m => ⟨⟨kx x v m, qx x v m⟩, vx x v m, wx x v m⟩
    have my : MapIn (Good O P F Rep K) (Good O P F Rep W) ys :=
      fun x v m => ⟨⟨ky x v m, qy x v m⟩, vy x v m, wy x v m⟩
    obtain ⟨h1, h2⟩ := (veq_map_iff hO hL ht mx my ⟨dx, ex⟩ ⟨dy, ey⟩).1 h
    exact ⟨fun x v m => ⟨(mx x v m).1, v, alike_refl hO hL (mx x v m).2⟩,
      fun x v m => ⟨(my x v m).1, v, alike_refl hO hL (my x v m).2⟩,
      h1.imp (alike_eqB hO hL ⟨dx, ex⟩ ⟨dy, ey⟩).2 id, ⟨d, alike_refl hO hL ⟨dx, ex⟩⟩,
      ⟨d', alike_refl hO hL ⟨dy, ey⟩⟩,
      fun k hk => (alike_eqB hO hL (mapGetB_in ⟨dx, ex⟩ mx) (mapGetB_in ⟨dy, ey⟩ my)).2 (h2 k hk)⟩
  · intro h
    have mx : MapIn (Good O P F Rep K) (Good O P F Rep W) xs :=
      fun x v m => let ⟨h1, _, h2⟩ := h.left x v m; ⟨h1, h2.1⟩
    have my : MapIn (Good O P F Rep K) (Good O P F Rep W) ys :=
      fun x v m => let ⟨h1, _, h2⟩ := h.right x v m; ⟨h1, h2.2.1⟩
    have dx := let ⟨_, hw⟩ := h.dl; hw.1
    have dy := let ⟨_, hw⟩ := h.dr; hw.2.1
    exact ⟨⟨.map (fun x v m => (mx x v m).1.1) (fun x v m => (mx x v m).2.1) dx.1 ht,
        .map (fun x v m => (mx x v m).1.2) (fun x v m => (mx x v m).2.2) dx.2⟩,
      ⟨.map (fun x v m => (my x v m).1.1) (fun x v m => (my x v m).2.1) dy.1 ht',
        .map (fun x v m => (my x v m).1.2) (fun x v m => (my x v m).2.2) dy.2⟩,
      (veq_map_iff hO hL ht mx my dx dy).2
        ⟨h.dflt.imp (fun hd => eqB_of_veq hd.2.2) id, fun k hk => eqB_of_veq (h.get k hk).2.2⟩⟩

omit hO hL in
theorem alike_map_inv {a b : Value} (h : Alike O P F Rep (.map K W) a b) :
    ∃ t u xs d t' u' ys d', a = .MapV t u xs d ∧ b = .MapV t' u' ys d' ∧
      KeyCnt P K t ∧ KeyCnt P K t' := by
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, -⟩ := h
  cases ha with
  | map _ _ _ i1 => cases hb with | map _ _ _ i2 => exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, i1, i2⟩

end

end Inox.Quotient
