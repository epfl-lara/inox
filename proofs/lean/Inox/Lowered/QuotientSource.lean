/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientReps
public import Inox.Lowered.LowersBoth
public import Inox.Lowered.EqHalts
public import Inox.Quotient.Contract
import all Inox.Semantics

@[expose] public section


/-!
# How the graphs read and construct the values of quotients

The input reads the representation of a value of a quotient by functions that its graph answers
with that of the chosen member of the class (`Inox.Quotient.readChosen`), which the lowered program
reads by the field of the lowered value (`read_chosen`). The lowered program constructs a value of a
quotient by a function that its graph answers with the lowering of its class (`absBy`), which is that
of all values whose representations are lowered to that in the argument (`abs_chosen`), since the equivalence
holds of representations that the input finds equal: these values are equal by `XEq`, so their least
members are the same. The equivalence may be a proposition, but the representations are compared by
`value_eq`. So the lowering reads an input with quotients as it needs to where the solver's assumption of
the quotients holds (`source_of_assumption`), and the quotients that the lowered program compares by
`value_eq` (`clSorts`) are not classified as propositions.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Inox.Quotient (Ev Veq Shape HasS Laws GLaws EqvH XEq BoolRep BoolOn leastX choiceX_least
  hasX_of_hasS_quot readRep readChosen selChosen QuotientAssumption AgreesX)

open Classical in
/-- A value that `p` holds of, the same one for the same `p`, and nothing where there is none. -/
noncomputable def someOf (p : Value → Prop) : Result Value :=
  if h : ∃ w, p w then .Ok h.choose else .Stuck

theorem someOf_ok {p : Value → Prop} {w : Value} (h : p w) : ∃ w', someOf p = .Ok w' ∧ p w' :=
  have h : ∃ w, p w := ⟨w, h⟩
  ⟨h.choose, by rw [someOf, dite_eq_left h], h.choose_spec⟩

theorem someOf_some {p : Value → Prop} {w : Value} (h : someOf p = .Ok w) : p w := by
  unfold someOf at h
  split at h
  · next h1 => cases h; exact h1.choose_spec
  · cases h

/-- The result `r`, which isn't stuck: it has no value where `r` has none. -/
def answered : Result Value → Result Value
  | .Ok v => .Ok v
  | _ => .OutOfFuel

theorem answered_ok {r : Result Value} {v : Value} (h : answered r = .Ok v) : r = .Ok v := by
  cases r <;> simp_all [answered]

theorem answered_ns (r : Result Value) : answered r ≠ .Stuck := by
  cases r <;> simp [answered]

theorem someOf_stuck {p : Value → Prop} (h : ∀ w, ¬ p w) : someOf p = .Stuck := by
  rw [someOf, dite_eq_right fun ⟨w, hw⟩ => h w hw]

/-- The value `w'` is the lowering of all the values that the input constructs with `c` at `tps`, of
the kind of `s`, of what is lowered to the representation `x'`, of the kind `k`. There is one, and
`w'` is one of the values `N` that the query has of the kind. -/
def AbsTo (K : CMap) (Cd : Vals) (C : Codes) (CT : DCodes) (N : LK → Value → Prop) (c : Id)
    (tps : List Ty) (s : Id) (k : LK) (x' w' : Value) : Prop :=
  N (.data s) w' ∧ (∃ x, Has K.kinds Cd k x ∧ Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT) ∧
    ∀ x, Has K.kinds Cd k x → Cd.data (.ADTV c tps [x]) → VK K C k x x' CT →
      VK K C (.data s) (.ADTV c tps [x]) w' CT

/-- The function that gives the class of a construction of the constructor that `c` is lowered to at
`tps`, that of a quotient with a representation of the kind `k`, on the graph of the lowered program:
the lowering of the values that the input constructs of what is lowered to the representation in the
argument (`AbsTo`). Where it constructs none, there is no answer, as of a call that doesn't end, and the function
never gets stuck (`absBy_ns`), unless it is to get stuck there (`st`, `LSig.partInv`). -/
noncomputable def absBy (st : Bool) (K : CMap) (Cd : Vals) (C : Codes) (CT : DCodes) (N : LK → Value → Prop)
    (c : Id) (tps : List Ty) (s : Id) (k : LK) : List Value → Result Value
  | [.ADTV d _ [x']] => if K c tps = some d then
      if st then someOf (AbsTo K Cd C CT N c tps s k x') else answered (someOf (AbsTo K Cd C CT N c tps s k x'))
    else .OutOfFuel
  | _ => .OutOfFuel

/-- The kinds without components whose lowering is tight: scalars whose equality is kept, and codes. -/
def scalarK : LK → Bool
  | .int | .bool | .real | .str | .bv _ _ | .char | .sbv _ | .wrap _ | .code _ => true
  | _ => false

mutual
/-- `v'` is a tight lowering of `v` where it is its own representative (`Own.VK`): each element of a
set and each entry of a map that `v'` has is a tight lowering of one that `v` has, so that it holds no
part that is not what a part of `v` is lowered to. -/
inductive TOwn (K : CMap) (C : Codes) (CT : DCodes) : LK → Value → Value → Prop
  | scalar {k : LK} {v v' : Value} : scalarK k = true → Own.VK K C k v v' CT → TOwn K C CT k v v'
  | tuple {ks : List LK} {vs vs' : List Value} : TOwns K C CT ks vs vs' →
      TOwn K C CT (.tuple ks) (.TupleV vs) (.TupleV vs')
  | set {A : Option Ty} {e : LK} {B B' : Ty} {xs xs' : List Value} :
      Own.VK K C (.mset A e) (.SetV B xs) (.SetV B' xs') CT → (f : Value → Value) →
      (∀ x' ∈ xs', f x' ∈ xs) → (∀ x' ∈ xs', TOwn K C CT e (f x') x') →
      TOwn K C CT (.mset A e) (.SetV B xs) (.SetV B' xs')
  | map {A B : Option Ty} {k w : LK} {A' B' A'' B'' : Ty} {xs xs' : List MapEntry} {d d' : Value} :
      Own.VK K C (.mmap A B k w) (.MapV A' B' xs d) (.MapV A'' B'' xs' d') CT →
      (fa fb : Value → Value → Value) →
      (∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → MapEntry.MapEntry (fa a' b') (fb a' b') ∈ xs) →
      (∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → TOwn K C CT k (fa a' b') a') →
      (∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → TOwn K C CT w (fb a' b') b') → TOwn K C CT w d d' →
      TOwn K C CT (.mmap A B k w) (.MapV A' B' xs d) (.MapV A'' B'' xs' d')
  | data {s c c' : Id} {tps : List Ty} {ks : List LK} {vs vs' : List Value} : K c tps = some c' →
      K.kinds c tps = some (s, ks) → TOwns K C CT ks vs vs' →
      TOwn K C CT (.data s) (.ADTV c tps vs) (.ADTV c' [] vs')
/-- `TOwn` of each value, at the kind at its position. -/
inductive TOwns (K : CMap) (C : Codes) (CT : DCodes) : List LK → List Value → List Value → Prop
  | nil : TOwns K C CT [] [] []
  | cons {k : LK} {ks : List LK} {v v' : Value} {vs vs' : List Value} : TOwn K C CT k v v' →
      TOwns K C CT ks vs vs' → TOwns K C CT (k :: ks) (v :: vs) (v' :: vs')
end

mutual
theorem TOwn.vk {K : CMap} {C : Codes} {CT : DCodes} : ∀ {k : LK} {v v' : Value}, TOwn K C CT k v v' →
    Own.VK K C k v v' CT
  | _, _, _, .scalar _ h => h
  | _, _, _, .tuple h => TOwns.vks h
  | _, _, _, .set h _ _ _ => h
  | _, _, _, .map h _ _ _ _ _ _ => h
  | _, _, _, .data hc hk h => Own.vk_data.mpr (.mk hc hk (Own.vks_rels.mp (TOwns.vks h)))
theorem TOwns.vks {K : CMap} {C : Codes} {CT : DCodes} : ∀ {ks : List LK} {vs vs' : List Value},
    TOwns K C CT ks vs vs' → Own.VKs K C ks vs vs' CT
  | _, _, _, .nil => trivial
  | _, _, _, .cons h hs => ⟨TOwn.vk h, TOwns.vks hs⟩
end

section
variable {O : Oracle} {Ps P : Program} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
  {E E' E'' : Id → Bool} {D : Id → List Ty} {σ : Id → Id} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {N : LK → Value → Prop}

mutual
theorem repKind_clK (hE : ∀ s, E s = true → E'' s = true) : ∀ {k : LK}, keysIn E' k = true →
    repKind E k = true → clK E' E'' k = true
  | .tuple ks, hm, h => repKinds_clKs hE (ks := ks) hm h
  | .int, _, _ | .bool, _, _ | .real, _, _ | .str, _, _ | .bv _ _, _, _ | .char, _, _
  | .sbv _, _, _ | .wrap _, _, _ => rfl
  | .data _, _, h => hE _ h
  | .mset _ e, hm, h => repKind_clK hE (k := e) hm h
  | .mmap _ _ k w, hm, h => by
    simp only [keysIn, repKind, clK, Bool.and_eq_true] at hm h ⊢
    exact ⟨⟨hm.1, any_countless_of_infKey h.2.1⟩, repKind_clK hE hm.2 h.1.2⟩
  | .prim, _, h | .any, _, h | .code _, _, h | .unit, _, h | .fn _ _, _, h
  | .fp _ _, _, h | .rm, _, h | .tupd _ _, _, h => by
    simp [repKind] at h
theorem repKinds_clKs (hE : ∀ s, E s = true → E'' s = true) : ∀ {ks : List LK},
    keysIns E' ks = true → repKinds E ks = true → clKs E' E'' ks = true
  | [], _, _ => rfl
  | k :: ks, hm, h => by
    simp only [keysIns, repKinds, clKs, Bool.and_eq_true] at hm h ⊢
    exact ⟨repKind_clK hE hm.1 h.1, repKinds_clKs hE hm.2 h.2⟩
end

/-- Values that `R` relates to some are related to some member by member. -/
theorem pm_ex {R : Value → Value → Prop} : ∀ {xs : List Value}, (∀ x ∈ xs, ∃ y, R x y) →
    ∃ ys, Pm R xs ys
  | [], _ => ⟨[], by simp [Pm]⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (.head _)
    obtain ⟨ys, h1, h2⟩ := pm_ex fun x hx => h x (.tail _ hx)
    refine ⟨y :: ys, fun a ha => ?_, fun b hb => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, .head _, hy⟩
      · exact (h1 a ha).imp fun _ h => ⟨.tail _ h.1, h.2⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨x, .head _, hy⟩
      · exact (h2 b hb).imp fun _ h => ⟨.tail _ h.1, h.2⟩

open Classical in
theorem mget_cons' {a v d b : Value} {xs : List MapEntry} :
    mget (.MapEntry a v :: xs) d b = if canonD b = canonD a then v else mget xs d b := by
  by_cases h : canonD b = canonD a
  · simp [mget, keyCls, entryKey, clsVal, entryVal, h]
  · simp [mget, keyCls, entryKey, h, Ne.symm h]

/-- Entries of related keys and values in front of maps of related lookups. -/
theorem lookRel_cons_all {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hl : LeftD Rk)
    {xs xs' : List MapEntry} {d d' a a' v v' : Value} (fk : ∀ a ∈ entryKeys xs, FoV a)
    (h : LookRel Rk Rw xs d xs' d') (fa : FoV a) (ha : Rk a a') (hv : Rw v v') :
    LookRel Rk Rw (.MapEntry a v :: xs) d (.MapEntry a' v' :: xs') d' := by
  refine ⟨h.1, fun b hb hn => ?_, fun b' hb => ?_, fun x y hm => ?_⟩
  · rw [mget_cons'] at hn ⊢
    by_cases hc : canonD b = canonD a
    · refine ⟨a', hl _ _ _ ha hc.symm, ?_⟩
      rw [mget_cons', ite_eq_left hc, ite_eq_left rfl]; exact hv
    · rw [ite_eq_right hc] at hn ⊢
      have hm : b ∈ entryKeys xs := by
        simp only [map_keys, List.mem_cons] at hb
        exact hb.resolve_left fun h => hc (h ▸ rfl)
      obtain ⟨b', r1, r2⟩ := h.2.1 b hm hn
      refine ⟨b', r1, ?_⟩
      rwa [mget_cons', ite_eq_right fun h => hc ((hk _ _ _ _ (fk b hm) fa r1 ha).mpr h)]
  · simp only [map_keys, List.mem_cons] at hb
    rcases hb with rfl | hb
    · refine ⟨a, fa, ha, ?_⟩
      rwa [mget_cons', mget_cons', ite_eq_left rfl, ite_eq_left rfl]
    · obtain ⟨b, fb, r1, r2⟩ := h.2.2.1 b' hb
      refine ⟨b, fb, r1, ?_⟩
      rw [mget_cons', mget_cons']
      by_cases hc : canonD b = canonD a
      · rwa [ite_eq_left hc, ite_eq_left ((hk _ _ _ _ fb fa r1 ha).mp hc)]
      · rwa [ite_eq_right hc, ite_eq_right fun h => hc ((hk _ _ _ _ fb fa r1 ha).mpr h)]
  · rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact ⟨v, hv⟩
    · exact h.2.2.2 x y hm

/-- Maps whose keys and values have related ones have maps of related lookups (`Rk`, `Rw`), whose
entries are related (`Pk`, `Pw`) to entries of the map. -/
theorem lowering_maps {Rk Rw Pk Pw : Value → Value → Prop} (hk : KeepsD Rk) (hl : LeftD Rk)
    {d d' : Value} (hd : Rw d d') : ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → FoV a) →
    (∀ a b, MapEntry.MapEntry a b ∈ xs → (∃ a', Rk a a' ∧ Pk a a') ∧ ∃ b', Rw b b' ∧ Pw b b') →
    ∃ xs', LookRel Rk Rw xs d xs' d' ∧ ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' →
      ∃ a b, MapEntry.MapEntry a b ∈ xs ∧ Pk a a' ∧ Pw b b'
  | [], _, _ => ⟨[], ⟨hd, by simp [map_keys], by simp [map_keys], by simp⟩, by simp⟩
  | .MapEntry a v :: xs, fk, h => by
    obtain ⟨⟨a', ha, pa⟩, v', hv, pv⟩ := h a v (.head _)
    obtain ⟨xs', hx, he⟩ := lowering_maps hk hl hd (fun a b m => fk a b (.tail _ m))
      fun a b m => h a b (.tail _ m)
    refine ⟨_, lookRel_cons_all hk hl (fun b hb => ?_) hx (fk a v (.head _)) ha hv, fun a1 b1 m => ?_⟩
    · rw [entryKeys_eq_map] at hb
      obtain ⟨⟨k, w⟩, hm, rfl⟩ := List.mem_map.mp hb
      exact fk k w (.tail _ hm)
    · rcases List.mem_cons.mp m with e | m
      · cases e; exact ⟨a, v, .head _, pa, pv⟩
      · obtain ⟨a0, b0, m0, r1, r2⟩ := he a1 b1 m
        exact ⟨a0, b0, .tail _ m0, r1, r2⟩

mutual
theorem repKind_foK : ∀ {k : LK}, repKind E k = true → foK E k = true
  | .tuple ks, h => repKinds_foKs (ks := ks) h
  | .int, _ | .bool, _ | .real, _ | .str, _ | .bv _ _, _ | .char, _ | .sbv _, _ | .wrap _, _ => rfl
  | .data _, h => h
  | .mset _ e, h => repKind_foK (k := e) h
  | .mmap _ _ k w, h => by
    simp only [repKind, foK, Bool.and_eq_true] at h ⊢; exact ⟨⟨repKind_foK h.1.1, any_countless_of_infKey h.2.1⟩, repKind_foK h.1.2⟩
  | .prim, h | .any, h | .code _, h | .unit, h | .fn _ _, h | .fp _ _, h | .rm, h
  | .tupd _ _, h => by
    simp [repKind] at h
theorem repKinds_foKs : ∀ {ks : List LK}, repKinds E ks = true → foKs E ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, foKs, Bool.and_eq_true] at h ⊢
    exact ⟨repKind_foK h.1, repKinds_foKs h.2⟩
end

/-- The kinds of the fields of the datatypes of `E` are first-order. -/
theorem BaseOk.fo {T : Id → List Ty → Option (Id × List LK)} (hE : BaseOk T E D) (hT : KindsFn T) :
    FoCtors E T :=
  ⟨hT, fun c s tps ks hc hs => repKinds_foKs (by rw [repKinds_all]; exact (hE c s tps ks hc hs).1)⟩

/-- The values of a kind of `E` have tight lowerings where they are their own representatives: the keys
of maps are lowered to keys of the same normal forms exactly when they have them. -/
theorem lowering_own (hE : BaseOk K.kinds E D) (hT : KindsFn K.kinds)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hI : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    {k : LK} {v : Value} (h : Has K.kinds Cd k v) :
    repKind E k = true → ∃ v', TOwn K C CT k v v' := by
  induction h with
  | int | bool => exact fun _ => ⟨_, .scalar rfl ⟨⟨_, rfl⟩, rfl⟩⟩
  | str h | bv h => exact fun _ => ⟨_, .scalar rfl ⟨⟨_, rfl, h⟩, rfl⟩⟩
  | real h => exact fun _ => ⟨_, .scalar rfl ⟨⟨_, _, rfl, h⟩, rfl⟩⟩
  | char h => exact fun _ => ⟨_, .scalar rfl ⟨_, rfl, rfl, by decide, h.1, by
      have : (2 : Int) ^ (16 : Int).toNat = 65536 := by decide
      omega⟩⟩
  | sbv h => exact fun _ => ⟨_, .scalar rfl ⟨_, rfl, rfl, h⟩⟩
  | wrap i => exact fun _ => ⟨_, .scalar rfl ⟨i, [], rfl, rfl⟩⟩
  | tupleNil => exact fun _ => ⟨.TupleV [], .tuple .nil⟩
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [repKind, repKinds, Bool.and_eq_true] at hk
    obtain ⟨v', h1⟩ := ih hk.1
    obtain ⟨t, h2⟩ := ihr hk.2
    cases h2 with
    | tuple h2 => exact ⟨.TupleV (v' :: _), .tuple (.cons h1 h2)⟩
    | scalar hs _ => simp [scalarK] at hs
  | @mset e A A' xs _ _ _ _ ih =>
    intro hk
    obtain ⟨xs', h⟩ := pm_ex fun x hx => ih x hx hk
    classical
    let f : Value → Value := fun x' => if h : ∃ x ∈ xs, TOwn K C CT e x x' then h.choose else x'
    have hf : ∀ x' ∈ xs', f x' ∈ xs ∧ TOwn K C CT e (f x') x' := fun x' hx' => by
      have h' : ∃ x ∈ xs, TOwn K C CT e x x' := h.2 x' hx'
      simp only [f, dite_eq_left h']
      exact h'.choose_spec
    exact ⟨.SetV A' xs', .set (pm_mono (fun _ _ h => h.vk) h) f (fun x' hx' => (hf x' hx').1)
      fun x' hx' => (hf x' hx').2⟩
  | @mmap k w A B A' B' xs d hk hw hd hA _ _ _ ihk ihw ihd =>
    intro hr
    simp only [repKind, Bool.and_eq_true] at hr
    obtain ⟨d', hd'⟩ := ihd hr.1.2
    obtain ⟨xs', h, he⟩ := lowering_maps (Rk := fun x x' => Own.VK K C k x x' CT)
      (Rw := fun x x' => Own.VK K C w x x' CT) (Pk := TOwn K C CT k) (Pw := TOwn K C CT w)
      (Own.vk_keepsD hI (hE.fo hT) (repKind_foK hr.1.1)) (Own.vk_leftD k) hd'.vk
      (fun a b m => has_foV (hE.fo hT) (hk a b m) (repKind_foK hr.1.1))
      fun a b m => let ⟨a', ha⟩ := ihk a b m hr.1.1; let ⟨b', hb⟩ := ihw a b m hr.1.2
        ⟨⟨a', ha.vk, ha⟩, b', hb.vk, hb⟩
    classical
    let P : Value → Value → Value × Value → Prop := fun a' b' p =>
      MapEntry.MapEntry p.1 p.2 ∈ xs ∧ TOwn K C CT k p.1 a' ∧ TOwn K C CT w p.2 b'
    let g : Value → Value → Value × Value := fun a' b' =>
      if h : ∃ p, P a' b' p then h.choose else (a', b')
    have hg : ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → P a' b' (g a' b') := fun a' b' m => by
      have h' : ∃ p, P a' b' p := let ⟨a, b, m, r1, r2⟩ := he a' b' m; ⟨(a, b), m, r1, r2⟩
      simp only [g, dite_eq_left h']
      exact h'.choose_spec
    have hn : tabAt A k = none := by
      obtain ⟨T, rfl, hT⟩ := (Option.any_eq_true _ _).mp hr.2.1
      have : finTag (erase T) = false := by
        simp only [infKey] at hT; split at hT <;> simp_all [finTag]
      simp [tabAt, tabAtB, this]
    exact ⟨.MapV A' B' xs' d', .map ⟨K.keyTag_stored hA, (mapLooks_none hn).mpr h⟩ (fun a' b' => (g a' b').1) (fun a' b' => (g a' b').2)
      (fun a' b' m => (hg a' b' m).1) (fun a' b' m => (hg a' b' m).2.1) (fun a' b' m => (hg a' b' m).2.2)
      hd'⟩
  | @data s c tps ks vs hc h hd ih =>
    intro hk
    obtain ⟨c', hc'⟩ := hK _ _ _ _ hc hk
    obtain ⟨t, h1⟩ := ih (repKind_tuple.trans (hE _ _ _ _ hc hk).1)
    cases h1 with
    | tuple h1 => exact ⟨.ADTV c' [] _, .data hc' hc h1⟩
    | scalar hs _ => simp [scalarK] at hs
  | _ => exact fun h => by simp [repKind] at h

/-- A value of a kind of `E` has a lowering, that of its representatives. -/
theorem lowering_ex (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hT : KindsFn K.kinds)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hI : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrep : C.rep = chosenRep O Ps F Rep) (hR : RepsOk O Ps P K.kinds Cd C.rep) {k : LK}
    {v : Value} (hk : repKind E k = true) (h : Has K.kinds Cd k v) :
    ∃ v', VK K C k v v' CT := by
  obtain ⟨w, hw⟩ := (chosen_ends hO hQ hS hL _).1 (Nat.lt_succ_self (sizeOf v)) hk h
  rw [← hrep] at hw
  obtain ⟨v', hv⟩ := (lowering_own (C := C) (CT := CT) hQ.eqOk hT hK hI (has_repV hR hw h)) hk
  exact ⟨v', vk_rep.mpr ⟨w, hw, hv.vk⟩⟩

/-- The values of the kinds `G` whose equality is kept have lowerings of `N` where they are their own
representatives: the query has values that they are lowered to. -/
def LowersTo (K : CMap) (Cd : Vals) (C : Codes) (CT : DCodes) (E : Id → Bool)
    (N : LK → Value → Prop) (G : LK → Prop) : Prop :=
  ∀ ⦃k : LK⦄ ⦃v : Value⦄, G k → repKind E k = true → Has K.kinds ⟨Cd.code, fun _ => True, fun _ => True⟩ k v →
    ∃ v', N k v' ∧ TOwn K C CT k v v'

/-- `v'` is a tight lowering of the representatives of `v`. -/
def TVK (K : CMap) (C : Codes) (CT : DCodes) (k : LK) (v v' : Value) : Prop :=
  ∃ w, RepV C.rep v w ∧ TOwn K C CT k w v'

theorem TVK.vk {K : CMap} {C : Codes} {CT : DCodes} {k : LK} {v v' : Value} (h : TVK K C CT k v v') :
    VK K C k v v' CT :=
  let ⟨w, h1, h2⟩ := h
  vk_rep.mpr ⟨w, h1, h2.vk⟩

/-- `lowering_ex` with a lowering of `N`. -/
theorem lowering_to (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep) {G : LK → Prop}
    (hN : LowersTo K Cd C CT E N G) (hrep : C.rep = chosenRep O Ps F Rep)
    (hR : RepsOk O Ps P K.kinds Cd C.rep) {k : LK} {v : Value} (hG : G k)
    (hk : repKind E k = true) (h : Has K.kinds Cd k v) : ∃ v', N k v' ∧ TVK K C CT k v v' := by
  obtain ⟨w, hw⟩ := (chosen_ends hO hQ hS hL _).1 (Nat.lt_succ_self (sizeOf v)) hk h
  rw [← hrep] at hw
  obtain ⟨v', hn, hv⟩ := hN hG hk (has_repV hR hw h)
  exact ⟨v', hn, w, hw, hv⟩

/-- The representation in a value of the kind of a quotient is one of the quotient. -/
theorem RepKinds.rep (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hQ : QuotKinds Ps K.kinds E D σ)
    {c s f : Id} {tps : List Ty} {ks : List LK} {x : Value} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, ks)) (h : Has K.kinds Cd (.data s) (.ADTV c tps [x])) :
    Rep f tps x := by
  have hs := hQ.quot hf hc
  have h := hS.shape hs h
  rw [(hQ.eqOk _ _ _ _ hc hs).2] at h
  cases h with
  | adt _ h1 => rw [hf] at h1; cases h1
  | quot _ h1 h2 => rw [hf] at h1; cases h1; exact h2

/-- **The equalities of the quotients return** on the values of the kinds of `E'`, under the laws of
their equivalences, which give Booleans there (`hB`): with `eqHalts_of`, so do the comparisons of the
values of the kinds that have such values inside. -/
theorem RepKinds.ownHalts (hS : RepKinds O Ps K.kinds Cd E D σ F Rep)
    (hQ : QuotKinds Ps K.kinds E D σ) (hL : GLaws O Ps Rep)
    (hB : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
      K.kinds c tps = some (s, ks) → E' s = true → ∀ y z, Rep f tps y → Rep f tps z →
        BoolOn O Ps f tps y z) : OwnHalts O Ps K.kinds Cd E' :=
  ownHalts_of_laws (Rep := BoolRep O Ps Rep) hL.bool (fun hc h1 h2 => by
    have hs := hQ.quot hc h1
    have e := (Inox.Quotient.sort_equality_same (hQ.sort h2) (hQ.sort h1)).trans hc
    exact ⟨hQ.inj hc e, (hQ.eqOk _ _ _ _ h1 hs).2.symm.trans (hQ.eqOk _ _ _ _ h2 hs).2⟩)
    fun hc _ h => by
      have h0 := h
      cases h with
      | data hk hv _ =>
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ((has_tuple_length hv).trans (hQ.one hc hk))
        exact ⟨x, rfl, hS.rep hQ hc hk h0, fun y z hy hz => hB hc hk (by assumption) y z hy hz⟩

open Classical in
/-- The graph of the lowered program answers the function that constructs the values of a quotient
as the input constructs them (`Source.abs`), where the equivalence of the quotient holds of
representations that the input finds equal, and these are of a kind that the lowered program compares
(`hm`). -/
theorem abs_chosen {st : Bool} (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    {G : LK → Prop} (hN : LowersTo K Cd C CT E N G) (hG : ∀ s, E s = true → G (.data s))
    (hrep : C.rep = chosenRep O Ps F Rep) (hR : RepsOk O Ps P K.kinds Cd C.rep)
    (hq : KeepsEq O Ps P K.kinds Cd K C CT E' E'')
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      Veq O Ps x y true → EqvH O Ps f tps x y)
    {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) (hm : clK E' E'' k = true) {x x' : Value}
    (hx : Has K.kinds Cd k x)
    (hd : Cd.data (.ADTV c tps [x])) (h : VK K C k x x' CT) :
    ∃ w', (∀ c' tps', K c tps = some c' → absBy st K Cd C CT N c tps s k [.ADTV c' tps' [x']] = .Ok w') ∧
      VK K C (.data s) (.ADTV c tps [x]) w' CT := by
  have hs := hQ.quot hf hc
  have hdat : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) →
      Has K.kinds Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  have h0 : ∃ w', N (.data s) w' ∧ ∀ y, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) → VK K C k y x' CT →
      VK K C (.data s) (.ADTV c tps [y]) w' CT := by
    obtain ⟨w', hn, hw⟩ := lowering_to hO hQ hS hL hN hrep hR (hG s hs) hs (hdat hx hd)
    replace hw := hw.vk
    refine ⟨w', hn, fun y hy hdy hyx => ?_⟩
    -- the representations are lowered alike, so they are equal, and the values are equal by `XEq`
    have rx := hS.rep hQ hf hc (hdat hx hd)
    have ry := hS.rep hQ hf hc (hdat hy hdy)
    obtain ⟨r, n0, h0⟩ := Inox.Quotient.veq_total hO hL.bool (hS.repB hf hc hs ry) (hS.repB hf hc hs rx)
    have e1 := h0 n0 (Int.le_refl _)
    have e2 := (hq.el hm).eq ⟨hy, hyx⟩ ⟨hx, h⟩ e1
    simp only [decide_true] at e2
    subst e2
    have hxy : XEq O Ps (.ADTV c tps [y]) (.ADTV c tps [x]) :=
      .quot hf (hcongr _ _ _ _ _ hf ry rx ⟨n0, h0⟩)
    have Hy := hasX_of_hasS_quot (hS.shape hs (hdat hy hdy)) hf
    have Hx := hasX_of_hasS_quot (hS.shape hs (hdat hx hd)) hf
    have el := (choiceX_least hO hL).eq _ _ _ _ Hy Hx hxy
    have ec : C.rep c tps [y] = C.rep c tps [x] := by
      obtain ⟨y1, f1, f2, -⟩ := chosen_spec hO hQ hS hL hs hf (hdat hy hdy)
      obtain ⟨x1, g1, g2, -⟩ := chosen_spec hO hQ hS hL hs hf (hdat hx hd)
      rw [f1, g1] at el; cases el
      rw [hrep, f2, g2]
    obtain ⟨u, ru, ou⟩ := hw
    cases ru with
    | leaf hl => simp [isLeaf] at hl
    | adt hu => exact ⟨_, .adt (ec ▸ hu), ou⟩
  obtain ⟨w', h1, h2⟩ := h0
  obtain ⟨w, h3, h4⟩ := someOf_ok (p := AbsTo K Cd C CT N c tps s k x') ⟨h1, ⟨x, hx, hd, h⟩, h2⟩
  exact ⟨w, fun c' tps' hc' => by rw [absBy, ite_eq_left hc', h3]; cases st <;> rfl, h4.2.2 x hx hd h⟩

/-- `XEq` of two values of a quotient is its equivalence of their representations. -/
theorem xeq_quot_inv {c d f : Id} {tps tps' : List Ty} {x y : Value} (hf : sort_equality Ps c = some f)
    (h : XEq O Ps (.ADTV c tps [x]) (.ADTV d tps' [y])) : EqvH O Ps f tps x y := by
  cases h with
  | base hk => simp [Inox.Quotient.baseKind] at hk
  | adt h0 _ _ => rw [hf] at h0; cases h0
  | quot h0 h1 => rw [hf] at h0; cases h0; exact h1

open Classical in
/-- **Two values of a quotient are lowered to the same value exactly where its equivalence holds
of their representations**, which may be a proposition: the lowered values are those of the least
members of the classes, of a kind that the lowered program compares (`hm`). -/
theorem quot_low (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hrep : C.rep = chosenRep O Ps F Rep) (hq : KeepsEq O Ps P K.kinds Cd K C CT E' E'')
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      Veq O Ps x y true → EqvH O Ps f tps x y)
    {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) (hm : clK E' E'' k = true) {x y v' w' : Value}
    (hx : Has K.kinds Cd (.data s) (.ADTV c tps [x])) (hy : Has K.kinds Cd (.data s) (.ADTV c tps [y]))
    (hv : VK K C (.data s) (.ADTV c tps [x]) v' CT) (hw : VK K C (.data s) (.ADTV c tps [y]) w' CT) :
    EqvH O Ps f tps x y ↔ canonD v' = canonD w' := by
  have hs := hQ.quot hf hc
  obtain ⟨x0, a1, a2, a3, -⟩ := chosen_spec hO hQ hS hL hs hf hx
  obtain ⟨y0, b1, b2, b3, -⟩ := chosen_spec hO hQ hS hL hs hf hy
  -- the lowered values are constructions of the lowerings of the least members
  have hlow : ∀ {z z0 u'}, chosenRep O Ps F Rep c tps [z] = [z0] →
      VK K C (.data s) (.ADTV c tps [z]) u' CT → ∃ c' tps' z', u' = .ADTV c' tps' [z'] ∧
        K c tps = some c' ∧ VK K C k z0 z' CT := by
    intro z z0 u' e h
    obtain ⟨c', tps', tps0, ks, vs', rfl, k1, k2, k3⟩ := vk_adt_iff.mp h
    obtain rfl : tps0 = tps := (hQ.eqOk _ _ _ _ k2 hs).2.symm.trans (hQ.eqOk _ _ _ _ hc hs).2
    rw [hc] at k2; cases k2
    rw [hrep, e] at k3
    match vs', k3 with
    | [z'], k3 => exact ⟨c', tps', z', rfl, k1, k3.1⟩
  obtain ⟨c1, t1, x0', rfl, k1, hx0⟩ := hlow a2 hv
  obtain ⟨c2, t2, y0', rfl, k2, hy0⟩ := hlow b2 hw
  rw [k1] at k2; cases k2
  have hx0k : Has K.kinds Cd k x0 := by
    cases a3 with | data h1 h2 _ => rw [hc] at h1; cases h1; cases h2 with | tupleCons h _ => exact h
  have hy0k : Has K.kinds Cd k y0 := by
    cases b3 with | data h1 h2 _ => rw [hc] at h1; cases h1; cases h2 with | tupleCons h _ => exact h
  have rx0 := hS.rep hQ hf hc a3
  have ry0 := hS.rep hQ hf hc b3
  have hel := hq.el hm
  have hcan : canonD (.ADTV c1 t1 [x0']) = canonD (.ADTV c1 t2 [y0']) ↔ canonD x0' = canonD y0' := by
    simp [canonD, canonDs]
  rw [hcan]
  have Hx := hasX_of_hasS_quot (hS.shape hs hx) hf
  have Hy := hasX_of_hasS_quot (hS.shape hs hy) hf
  have mx := ((choiceX_least hO hL).mem _ _ _ Hx).2
  have my := ((choiceX_least hO hL).mem _ _ _ Hy).2
  rw [a1] at mx
  rw [b1] at my
  have ex := xeq_quot_inv hf mx
  have ey := xeq_quot_inv hf my
  have rx := hS.rep hQ hf hc hx
  have ry := hS.rep hQ hf hc hy
  constructor
  · intro h
    have el := (choiceX_least hO hL).eq _ _ _ _ Hx Hy (.quot hf h)
    rw [a1, b1] at el
    cases el
    obtain ⟨n, hn⟩ := Inox.Quotient.veq_refl hO hL.bool (hS.repB hf hc hs rx0)
    have e := hel.eq ⟨hx0k, hx0⟩ ⟨hy0k, hy0⟩ (hn n (Int.le_refl _))
    exact of_decide_eq_true e.symm
  · intro h
    obtain ⟨r, n, hn⟩ := Inox.Quotient.veq_total hO hL.bool (hS.repB hf hc hs rx0) (hS.repB hf hc hs ry0)
    have e := hel.eq ⟨hx0k, hx0⟩ ⟨hy0k, hy0⟩ (hn n (Int.le_refl _))
    rw [h] at e
    simp only [decide_true] at e
    subst e
    have h0 := hcongr _ _ _ _ _ hf rx0 ry0 ⟨n, hn⟩
    exact hL.trans _ _ _ _ _ _ hf rx ry0 ry (hL.trans _ _ _ _ _ _ hf rx rx0 ry0 ex h0)
      (hL.symm _ _ _ _ _ hf ry ry0 ey)

/-- Values of a quotient whose representations are equivalent are lowered alike: the lowering is that
of the least member of the class. -/
theorem vk_of_eqvH (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hrep : C.rep = chosenRep O Ps F Rep) {c s f : Id} {tps : List Ty} {ks : List LK}
    (hf : sort_equality Ps c = some f) (hc : K.kinds c tps = some (s, ks)) {x y w' : Value}
    (hx : Has K.kinds Cd (.data s) (.ADTV c tps [x])) (hy : Has K.kinds Cd (.data s) (.ADTV c tps [y]))
    (h : EqvH O Ps f tps x y) (hv : VK K C (.data s) (.ADTV c tps [x]) w' CT) :
    VK K C (.data s) (.ADTV c tps [y]) w' CT := by
  have hs := hQ.quot hf hc
  have el := (choiceX_least hO hL).eq _ _ _ _ (hasX_of_hasS_quot (hS.shape hs hx) hf)
    (hasX_of_hasS_quot (hS.shape hs hy) hf) (.quot hf h)
  obtain ⟨x0, a1, a2, -⟩ := chosen_spec hO hQ hS hL hs hf hx
  obtain ⟨y0, b1, b2, -⟩ := chosen_spec hO hQ hS hL hs hf hy
  rw [a1, b1] at el; cases el
  have ec : C.rep c tps [y] = C.rep c tps [x] := by rw [hrep, a2, b2]
  obtain ⟨c', tps', tps0, ks', vs', e1, e2, e3, e4⟩ := vk_adt_iff.mp hv
  exact vk_adt_iff.mpr ⟨c', tps', tps0, ks', vs', e1, e2, e3, ec ▸ e4⟩

/-- What the class function answers is the lowering of a value that the input constructs of one that
is lowered to the argument. -/
theorem absBy_some {st : Bool} {c s : Id} {tps : List Ty} {k : LK} {vs : List Value} {w' : Value}
    (h : absBy st K Cd C CT N c tps s k vs = .Ok w') : N (.data s) w' ∧
      ∃ d tps' x x', vs = [.ADTV d tps' [x']] ∧ K c tps = some d ∧ Has K.kinds Cd k x ∧
      Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT ∧ VK K C (.data s) (.ADTV c tps [x]) w' CT := by
  unfold absBy at h
  split at h
  · next d tps' x' =>
    split at h
    · next hK =>
      obtain ⟨hn, ⟨x, hx, hd, hv⟩, h2⟩ := someOf_some (by cases st; exacts [answered_ok h, h])
      exact ⟨hn, d, tps', x, x', rfl, hK, hx, hd, hv, h2 x hx hd hv⟩
    · cases h
  · cases h

/-- The class function never gets stuck, unless it is to (`st`). -/
theorem absBy_ns {c s : Id} {tps : List Ty} {k : LK} (vs : List Value) :
    absBy false K Cd C CT N c tps s k vs ≠ .Stuck := by
  unfold absBy
  split
  · split
    · exact answered_ns _
    · simp
  · simp

/-- A class function that is to get stuck where the input constructs no value does so at the lowering of a value that
it constructs none of, where values of the kind of the representation with one lowering are the same. -/
theorem absBy_part {c s d : Id} {tps tps' : List Ty} {k : LK} {x x' : Value} (hK : K c tps = some d)
    (hinj : ∀ y, Has K.kinds Cd k y → VK K C k y x' CT → y = x) :
    Cd.data (.ADTV c tps [x]) ∨ absBy true K Cd C CT N c tps s k [.ADTV d tps' [x']] = .Stuck := by
  by_cases h : Cd.data (.ADTV c tps [x])
  · exact .inl h
  refine .inr ?_
  rw [absBy, ite_eq_left hK]
  exact someOf_stuck fun w ⟨_, ⟨y, hy, hd, hv⟩, _⟩ => h (hinj y hy hv ▸ hd)

theorem select_one {ps : List Param} {f : Id} {v : Value} (h : fieldNames ps = [f]) :
    select_field ps [v] f = .Ok v := by
  match ps, h with
  | [.Param g B], hn =>
    simp only [fieldNames, List.cons.injEq, and_true] at hn
    subst hn
    simp [select_field]
  | .Param _ _ :: .Param _ _ :: _, hn => simp [fieldNames] at hn

/-- The graph of the input answers the function that reads the field `sel` of the values of a
quotient as the lowered program reads the field `f'` of their lowerings (`Source.read`), where it reads
the members that `ch` chooses, the least ones of the classes of the values of the shapes of sorts. -/
theorem read_chosen (hO : O.Sound) (hQ : QuotKinds Ps K.kinds E D σ)
    (hS : RepKinds O Ps K.kinds Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hrep : C.rep = chosenRep O Ps F Rep) {ch : Value → Value} (hch : AgreesX O Ps F Rep ch)
    {s sel f' : Id} {k : LK}
    (hf : ∀ c tps ks, K.kinds c tps = some (s, ks) → ks = [k] ∧
      (∃ f ps, sort_equality Ps c = some f ∧ CtorIn c ps Ps ∧ fieldNames ps = [sel]) ∧
      ∀ c', K c tps = some c' → ∃ ps, CtorIn c' ps P ∧ fieldNames ps = [f'])
    {v v' : Value} (hv : Has K.kinds Cd (.data s) v) (h : VK K C (.data s) v v' CT) :
    ∃ r r', readChosen Ps ch sel [v] = .Ok r ∧ Has K.kinds Cd k r ∧
      VK K C k r r' CT ∧ selectOf P v' f' = .Ok r' := by
  obtain ⟨c, tps, vs, c', tps', tps0, ks, vs', rfl, rfl, hc0, hk0, hvs⟩ := vk_data_inv h
  have hH := hv
  cases hv with
  | @data s c tps ks vs hc hvs0 _ =>
  obtain ⟨rfl, ⟨f, qs, hq, hin, hns⟩, -⟩ := hf _ _ _ hc
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (has_tuple_length hvs0)
  obtain ⟨rfl, -, hsel⟩ := hf _ _ _ hk0
  have hcx := hch.1 _ _ _ (hasX_of_hasS_quot (hS.shape (hQ.quot hq hc) hH) hq)
  obtain ⟨r, e1, e2, e3, -⟩ := chosen_spec hO hQ hS hL (hQ.quot hq hc) hq hH
  have hread : ∀ z, readRep Ps sel (.ADTV c tps [z]) = .Ok z := by
    intro z
    cases Ps with
    | Program fns cs ss is eqm ft =>
    obtain ⟨s', hl⟩ := hin
    simp only [readRep, hq, hl]
    exact select_one hns
  obtain ⟨ps, hp, hn⟩ := hsel _ hc0
  rw [hrep, e2] at hvs
  cases e3 with
  | data hc2 h1 _ =>
  rw [hc] at hc2; cases hc2
  cases h1 with
  | tupleCons h1 _ =>
  match vs', hvs with
  | [r'], hvs =>
  refine ⟨r, r', by simp only [readChosen, hread, hcx, e1], h1, hvs.1, ?_⟩
  cases P with
  | Program fns cs ss is eqm ft =>
  obtain ⟨s', hl⟩ := hp
  simp only [selectOf, hl]
  exact select_one hn

/-- The constructors that the lowered input constructs: those of `LSig.builds`, and the quotients, whose
constructions are lowered to calls of `LSig.absf`. -/
def LSig.Builds (S : LSig) (c : Id) : Prop := S.builds c = true ∨ ∃ tps x, S.absf c tps = some x

/-- What the input constructs on the graph `Gs` with the constructors of `B`, of values of the kinds `T` of
the fields, is of the values that `Cd` doesn't tell from others by their kinds (`Source.good`). -/
def ConstructsOk (Gs : Graph) (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) (B : Id → Prop) : Prop :=
  ∀ {A : Asm} {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {w : Value} {s : Id}
    {ks : List LK}, B c → A.Le (asmC Gs O Ps) → fconstructA A Gs O Ps fuel env c tps vs = .Ok w →
      T c (erase_all (O.resolve_all (env_types env) tps)) = some (s, ks) →
        Has T Cd (.tuple ks) (.TupleV vs) → Cd.data w

/-- The signature `S` reads and constructs the quotients of `Ps` by functions that the graphs `Gs`
and `G` answer with the members `ch` of the classes and their lowerings by `C`: the graph `Gs` answers
no functions that are inlined nor invariants, and `G` answers what the others are lowered to alike
(`ans`). The constructors of the sorts with equivalences of their own are those of `S.quots`, and
those of the datatypes of `E` are lowered. -/
structure QuotSig (Gs G : Graph) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (E : Id → Bool) (ch : Value → Value)
    (N : LK → Value → Prop) : Prop where
  inl : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none
  inv : ∀ c x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq,
    Ps = .Program fns cs ss is eqm ft → lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
      lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → Gs i = none
  ans : ∀ f o g ks k hs, S.funs f o = some (g, ks, k) → Gs f = some hs →
    ∃ gg, G g = some gg ∧ ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.cmap C ks vs vs' CT →
        (∀ v, hs vs = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧ gg vs' = .Ok v') ∧
        (hs vs = .Stuck → gg vs' = .Stuck)
  quots : ∀ c, S.quots c = false → sort_equality Ps c = none
  ctors : ∀ c tps s ks, S.kinds c tps = some (s, ks) → E s = true →
    ∃ c', S.ctors c tps = some c'
  /-- the keys of the maps in the representations of the quotients are of kinds of elements -/
  keys : ∀ c tps s ks, S.kinds c tps = some (s, ks) → E s = true → keysIns S.eqSorts ks = true
  abs : ∀ c tps g s k, S.absf c tps = some (g, s, k) → (∃ f, sort_equality Ps c = some f) ∧
    S.kinds c tps = some (s, [k]) ∧ G g = some (absBy (S.partInv c) S.cmap Cd C CT N c tps s k)
  /-- the representations of the constructors whose class functions get stuck are determined by their lowerings -/
  part : ∀ c tps g s k, S.absf c tps = some (g, s, k) → S.partInv c = true → ∀ x y x', Has S.kinds Cd k x →
    Has S.kinds Cd k y → VK S.cmap C k x x' CT → VK S.cmap C k y x' CT → y = x
  /-- the values of these are constructed with enough fuel -/
  partOk : ∀ c tps g s k, S.absf c tps = some (g, s, k) → S.partInv c = true → PartOk Gs O Ps Cd c tps
  read : ∀ f s f' k, S.reads f s = some (f', k) → ∃ sel, Gs f = some (readChosen Ps ch sel) ∧
    ∀ c tps ks, S.kinds c tps = some (s, ks) → ks = [k] ∧
      (∃ f ps, sort_equality Ps c = some f ∧ CtorIn c ps Ps ∧ fieldNames ps = [sel]) ∧
      ∀ c', S.ctors c tps = some c' → ∃ ps, CtorIn c' ps P ∧ fieldNames ps = [f']
  selRead : ∀ f s f' k, S.selReads f s = some (f', k) → Gs.sel f = some (selChosen Ps ch f) ∧
    ∀ c tps ks, S.kinds c tps = some (s, ks) → ks = [k] ∧
      (∃ g ps, sort_equality Ps c = some g ∧ CtorIn c ps Ps ∧ fieldNames ps = [f]) ∧
      ∀ c', S.ctors c tps = some c' → ∃ ps, CtorIn c' ps P ∧ fieldNames ps = [f']
  /-- the signature lowers no uninterpreted functions without parameters -/
  uconst : ∀ f θ, S.uconst f θ = none

/-- The selection of the chosen member is its read, where the read has a value. -/
theorem selChosen_of_readChosen {P : Program} {ch : Value → Value} {sel : Id} {v r : Value}
    (h : readChosen P ch sel [v] = .Ok r) : selChosen P ch sel v = .Ok r := by
  simp only [readChosen] at h
  simp only [selChosen]
  split at h
  · exact h
  · next hv => exact (hv _ h).elim

/-- A program with quotients is read as the lowering needs it, with the least members of the classes
as their representatives, where the equivalences of the quotients are equivalences of their
representations (`hL`), and hold of those that the input finds equal (`hcongr`). The representations of
the quotients are of kinds whose values the lowered program compares (`hE`), as are the quotients of
`clSorts`, whose equivalences give Booleans (`hB`), and the values of the kinds of functions are
closures (`hcl`). -/
theorem source_chosen {Gs G : Graph} {S : LSig} {code : Int → Option (Value → Prop)}
    {ch : Value → Value} (hch : AgreesX O Ps F Rep ch) (hO : O.Sound) (hC : Ctors Ps P S)
    (hE : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, [k]) → clK S.eqSorts S.clSorts k = true)
    (hB : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, ks) → S.clSorts s = true → ∀ y z, Rep f tps y → Rep f tps z →
        BoolOn O Ps f tps y z)
    (hQ : QuotKinds Ps S.kinds E D σ) (hK : RepKinds O Ps S.kinds Cd E D σ F Rep)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env)
    (hCd : ConstructsOk Gs O Ps S.kinds Cd (LSig.Builds S))
    (hpre : ∀ {c f : Id} {tps : List Ty} {vs : List Value} {s : Id} {ks : List LK}, S.invSep = false →
      S.invFn c = some f → S.kinds c tps = some (s, ks) → Has S.kinds Cd (.tuple ks) (.TupleV vs) →
        Cd.data (.ADTV c tps vs))
    (hcall : S.invSep = true → InvSound Gs G O Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT) (hL : GLaws O Ps Rep)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      Veq O Ps x y true → EqvH O Ps f tps x y)
    {H : LK → Prop} (hN : LowersTo S.cmap Cd (repCodes code (chosenRep O Ps F Rep)) CT E N H)
    (hG : ∀ s, E s = true → H (.data s))
    (hS : QuotSig (O := O) Gs G Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT E ch N)
    (hcoll : Cd.CollOk O Ps)
    (hlem : ∀ f, S.lemmas f = none) (hhold : ∀ p, S.holdsP p = true → ∀ env, ∃ m, ftruth Gs O Ps m env p = .Ok true)
    (hqty : QTysOk G O Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT)
    (hip : ∀ c, S.invPred c = none) :
    Source Gs G O Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT := by
  have hR := repsOk_chosen (P := P) hO hQ hK hL hcongr hC.noEq hcl
  have hkeep : KeepsEq O Ps P S.kinds Cd S.cmap (repCodes code (chosenRep O Ps F Rep)) CT S.eqSorts
    S.clSorts := keepsEq_reps (K := S.cmap) hO hC.ctorInj hC.eqKinds hC.clKinds hC.noEq
    (LSig.keysInfIn_cmap hC.wrapInf) hR
    (hK.ownHalts hQ hL hB) hcoll
  refine ⟨hS.inl, hS.inv, hS.ans, fun f _ _ h => (by rw [hlem f] at h; cases h), hhold, hkeep,
    fun hb _ => hCd hb, hpre, hcall, fun c h tps vs => chosenRep_own (hS.quots c h) tps vs,
    fun c tps g s k h => ?_, fun c tps g s k h hp => ?_, hS.partOk, fun f s f' k h => ?_, fun f s f' k h => ?_, hqty,
    uconstsOk_none hS.uconst, invPOk_none hip⟩
  · obtain ⟨⟨f, hf⟩, hc, hg⟩ := hS.abs c tps g s k h
    exact ⟨hS.ctors _ _ _ _ hc (hQ.quot hf hc), hc, _, hg, fun x x' hx hd hv =>
      abs_chosen (K := S.cmap) hO hQ hK hL hN hG rfl hR hkeep hcongr hf hc (hE hf hc) hx hd hv⟩
  · obtain ⟨-, hc, hg⟩ := hS.abs c tps g s k h
    exact ⟨_, hg, fun x x' hx hv d tps' hd => by
      rw [hp]; exact absBy_part hd fun y hy hvy => hS.part c tps g s k h hp x y x' hx hy hv hvy⟩
  · obtain ⟨sel, hg, hf⟩ := hS.read f s f' k h
    exact ⟨_, hg, fun v v' hv h => read_chosen (K := S.cmap) hO hQ hK hL rfl hch hf hv h⟩
  · obtain ⟨hg, hf⟩ := hS.selRead f s f' k h
    refine ⟨_, hg, fun v v' hv h => ?_⟩
    obtain ⟨r, r', h1, h2⟩ := read_chosen (K := S.cmap) hO hQ hK hL rfl hch hf hv h
    exact ⟨r, r', selChosen_of_readChosen h1, h2⟩

/-- `source_chosen` of what the solver assumes of a program with quotients, for the graph
(`classGraph`) that reads the chosen members of the classes and answers the functions `A` and the
function values `Ans`, where the quotients of `clSorts` are not classified as propositions (`hP`). -/
theorem source_of_assumption {G : Graph} {S : LSig} {code : Int → Option (Value → Prop)}
    {A : Id → Option (List Ty)} {vars : List (Id × Ty)} {qs : List Expr} {Ans I : Value → Prop}
    {Pr : Id → Prop} {ch ch' : Value → Value} (hch : AgreesX O Ps F Rep ch)
    (hO : O.Sound) (hC : Ctors Ps P S)
    (hE : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, [k]) → clK S.eqSorts S.clSorts k = true)
    (hP : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, ks) → S.clSorts s = true → ¬ Pr f)
    (hQ : QuotKinds Ps S.kinds E D σ) (hK : RepKinds O Ps S.kinds Cd E D σ F Rep)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env)
    (hCd : ConstructsOk (Inox.Quotient.classGraph O Ps ch A Ans) O Ps S.kinds Cd (LSig.Builds S))
    (hpre : ∀ {c f : Id} {tps : List Ty} {vs : List Value} {s : Id} {ks : List LK}, S.invSep = false →
      S.invFn c = some f → S.kinds c tps = some (s, ks) → Has S.kinds Cd (.tuple ks) (.TupleV vs) →
        Cd.data (.ADTV c tps vs))
    (hcall : S.invSep = true → InvSound (Inox.Quotient.classGraph O Ps ch A Ans) G O Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT)
    (hA : QuotientAssumption Rep O Ps F A vars qs Ans I Pr ch')
    (hS : QuotSig (O := O) (Inox.Quotient.classGraph O Ps ch A Ans) G Ps P S
      (repCodes code (chosenRep O Ps F Rep)) Cd CT E ch N)
    {H : LK → Prop} (hN : LowersTo S.cmap Cd (repCodes code (chosenRep O Ps F Rep)) CT E N H)
    (hG : ∀ s, E s = true → H (.data s)) (hcoll : Cd.CollOk O Ps)
    (hlem : ∀ f, S.lemmas f = none) (hhold : ∀ p, S.holdsP p = true → ∀ env, ∃ m,
      ftruth (Inox.Quotient.classGraph O Ps ch A Ans) O Ps m env p = .Ok true)
    (hqty : QTysOk G O Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT)
    (hip : ∀ c, S.invPred c = none) :
    Source (Inox.Quotient.classGraph O Ps ch A Ans) G O Ps P S
      (repCodes code (chosenRep O Ps F Rep)) Cd CT :=
  source_chosen hch hO hC hE (fun hc hk hs y z hy hz => hA.bools _ _ _ y z hc (hP hc hk hs) hy hz) hQ hK
    hcl hCd hpre hcall hA.laws hA.equal hN hG hS hcoll hlem hhold hqty hip

end

end Inox.Lowered
