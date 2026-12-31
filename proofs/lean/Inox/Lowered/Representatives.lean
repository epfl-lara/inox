/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.RepK
public import Inox.Lowered.Transport
import all Inox.Semantics

@[expose] public section

/-!
# The lowering of quotients to representatives keeps the comparisons of values

The values of a quotient are lowered as chosen representatives of their classes (`Codes.rep`):
`RepV rep v w` says that `w` is `v` with every value of a quotient in it replaced by its
representative, those in the representative too, and `v` is lowered to what `w` would be without
quotients (`vk_rep`). Where the input compares two values of a quotient, the lowered program gives
the same answer for their representatives (`RepsOk.eq`), which the laws of the quotients give. Then
it does for all values with such values in them, in datatypes, tuples, sets and maps
(`value_eq_rep`), so the lowering keeps the operations of the semantics that compare values
(`keepsEq_reps`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)

/-- The codes `code` of the function values, where the values of quotients are lowered to the
representatives `rep`. -/
def repCodes (code : Int → Option (Value → Prop))
    (rep : Id → List Ty → List Value → List Value) : Codes where
  code := code
  rep := rep

/-- The representatives `rep` of the values of the quotients of `Ps`: the constructions of the other
datatypes are read as they are (`own`), those of quotients as constructions of the same kind
(`has`), which `P` compares as `Ps` compares the values (`eq`). The function values of the kinds of
codes are closures (`clo`). -/
structure RepsOk (O : Oracle) (Ps P : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) (rep : Id → List Ty → List Value → List Value) : Prop where
  own : ∀ {c : Id}, sort_equality Ps c = none → ∀ tps vs, rep c tps vs = vs
  has : ∀ {c s : Id} {tps : List Ty} {ks : List LK} {vs : List Value},
    sort_equality Ps c ≠ none → T c tps = some (s, ks) → Has T Cd (.data s) (.ADTV c tps vs) →
      Has T Cd (.tuple ks) (.TupleV (rep c tps vs))
  eq : ∀ {c s : Id} {tps : List Ty} {vs : List Value} {b x y : Value} {n : Int} {r : Bool},
    sort_equality Ps c ≠ none → Has T Cd (.data s) (.ADTV c tps vs) → Has T Cd (.data s) b →
      RepV rep (.ADTV c tps vs) x → RepV rep b y → O.value_eq Ps n (.ADTV c tps vs) b = .Ok r →
        O.value_eq P n x y = .Ok r
  clo : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env

section Lists
variable {rep : Id → List Ty → List Value → List Value} {D Dk Dw : Value → Prop}

theorem pw_of_repVs : ∀ {vs ws : List Value}, RepVs rep vs ws → (∀ v ∈ vs, D v) →
    Pw (fun v w => D v ∧ RepV rep v w) vs ws
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, hd =>
    ⟨⟨hd _ (.head _), h⟩, pw_of_repVs hs fun v hv => hd v (.tail _ hv)⟩

theorem pwe_of_repVE : ∀ {xs ys : List MapEntry}, RepVE rep xs ys →
    (∀ a b, MapEntry.MapEntry a b ∈ xs → Dk a ∧ Dw b) →
      PwE (fun v w => Dk v ∧ RepV rep v w) (fun v w => Dw v ∧ RepV rep v w) xs ys
  | _, _, .nil, _ => trivial
  | _, _, .cons ha hb hs, hd =>
    ⟨⟨(hd _ _ (.head _)).1, ha⟩, ⟨(hd _ _ (.head _)).2, hb⟩,
      pwe_of_repVE hs fun a b h => hd a b (.tail _ h)⟩

theorem repVE_of_pwe : ∀ {xs ys : List MapEntry},
    PwE (fun v w => Dk v ∧ RepV rep v w) (fun v w => Dw v ∧ RepV rep v w) xs ys →
      RepVE rep xs ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ xs → Dk a ∧ Dw b
  | [], [], _ => ⟨.nil, by simp⟩
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨ha, hb, hs⟩ =>
    let ⟨h1, h2⟩ := repVE_of_pwe hs
    ⟨.cons ha.2 hb.2 h1, fun a b h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨ha.1, hb.1⟩
      · exact h2 a b h⟩

theorem repVE_keys : ∀ {xs ys : List MapEntry}, RepVE rep xs ys →
    RepVs rep (map_keys xs) (map_keys ys)
  | _, _, .nil => .nil
  | _, _, .cons ha _ hs => .cons ha (repVE_keys hs)

theorem repV_eq_prim {v w : Value} (h : RepV rep v w) (hw : eq_prim w = true) : v = w := by
  cases h <;> simp_all [eq_prim]

/-- The representatives of values that are distinct where they are primitive are so too. -/
theorem repVs_distinct : ∀ {vs ws : List Value}, RepVs rep vs ws → prims_distinct vs = true →
    prims_distinct ws = true
  | _, _, .nil, h => h
  | _, _, .cons (v := v) (w := w) h hs, hd => by
    rw [prims_distinct_iff, List.pairwise_cons, ← prims_distinct_iff] at hd
    refine prims_distinct_cons (fun hw hm => ?_) (repVs_distinct hs hd.2)
    cases repV_eq_prim h hw
    obtain ⟨v', hv', r⟩ := (repVs_mem hs).2 _ hm
    cases repV_eq_prim r hw
    exact hd.1 _ hv' hw rfl

end Lists

section Keep
variable {O : Oracle} {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {K : CMap} {C : Codes} {CT : DCodes} {E F : Id → Bool}
  {rep : Id → List Ty → List Value → List Value}

mutual
/-- A value with its representatives is of the kind of the value. -/
theorem has_repV (hR : RepsOk O Ps P T Cd rep) : ∀ {v w : Value} {k : LK}, RepV rep v w →
    Has T Cd k v → Has T ⟨Cd.code, fun _ => True, fun _ => True⟩ k w
  | _, _, _, _, .any _ => .any _
  | _, _, _, .leaf hl, h => by
    cases h with
    | any => exact .any _
    | int n => exact .int n
    | prim h => exact .prim h
    | bool b => exact .bool b
    | code h => exact .code h
    | wrap i => exact .wrap i
    | bv h => exact .bv h
    | char h => exact .char h
    | unit => exact .unit
    | real h => exact .real h
    | sbv h => exact .sbv h
    | fn h => exact .fn h
    | fp h hc => exact .fp h hc
    | rm m => exact .rm m
    | str h => exact .str h
    | truth p env => exact .truth p env
    | _ => simp [isLeaf] at hl
  | _, _, _, .adt (c := c) hs, h => by
    have h0 := h
    cases h with
    | any => exact .any _
    | prim h => simp [IsPrim] at h
    | code h => obtain ⟨_, _, _, h⟩ := hR.clo h; cases h
    | fn h => obtain ⟨_, _, _, h⟩ := hR.clo h; cases h
    | data hc h _ =>
      refine .data hc (has_repVs hR hs ?_) trivial
      by_cases hq : sort_equality Ps c = none
      · rw [hR.own hq]; exact h
      · exact hR.has hq hc h0
  | _, _, _, .tuple hs, h => by
    cases h with
    | any => exact .any _
    | prim h => simp [IsPrim] at h
    | code h => obtain ⟨_, _, _, h⟩ := hR.clo h; cases h
    | fn h => obtain ⟨_, _, _, h⟩ := hR.clo h; cases h
    | tupleNil => exact has_repVs hR hs .tupleNil
    | tupleCons h hr => exact has_repVs hR hs (.tupleCons h hr)
    | tupd h => exact .tupd (has_repVs hR hs h)
  | _, _, _, .set (vs := vs) hs, h => by
    cases h with
    | any => exact .any _
    | prim h => simp [IsPrim] at h
    | code h => obtain ⟨_, _, _, h⟩ := hR.clo h; cases h
    | fn h => obtain ⟨_, _, _, h⟩ := hR.clo h; cases h
    | mset h hA hn => exact .mset (has_repVs_all hR hs h) hA (repVs_distinct hs hn) trivial
  | _, _, _, .map hs hd, h => by
    cases h with
    | any => exact .any _
    | prim h => simp [IsPrim] at h
    | code h => obtain ⟨_, _, _, h⟩ := hR.clo h; cases h
    | fn h => obtain ⟨_, _, _, h⟩ := hR.clo h; cases h
    | mmap hk hw h hA hB hn =>
      have := has_repVE hR hs fun a b hm => ⟨hk a b hm, hw a b hm⟩
      exact .mmap (fun a b hm => (this a b hm).1) (fun a b hm => (this a b hm).2) (has_repV hR hd h)
        hA hB (repVs_distinct (repVE_keys hs) hn) trivial
theorem has_repVs (hR : RepsOk O Ps P T Cd rep) : ∀ {vs ws : List Value} {ks : List LK},
    RepVs rep vs ws → Has T Cd (.tuple ks) (.TupleV vs) →
      Has T ⟨Cd.code, fun _ => True, fun _ => True⟩ (.tuple ks) (.TupleV ws)
  | _, _, _, .nil, h => by cases h; exact .tupleNil
  | _, _, _, .cons hv hs, h => by
    cases h with
    | tupleCons h1 h2 => exact .tupleCons (has_repV hR hv h1) (has_repVs hR hs h2)
theorem has_repVs_all (hR : RepsOk O Ps P T Cd rep) : ∀ {vs ws : List Value} {k : LK},
    RepVs rep vs ws → (∀ v ∈ vs, Has T Cd k v) → ∀ w ∈ ws, Has T ⟨Cd.code, fun _ => True, fun _ => True⟩ k w
  | _, _, _, .nil, _, _, hw => by cases hw
  | _, _, _, .cons hv _, h, _, .head _ => has_repV hR hv (h _ (.head _))
  | _, _, _, .cons _ hs, h, w, .tail _ hw => has_repVs_all hR hs (fun v hv => h v (.tail _ hv)) w hw
theorem has_repVE (hR : RepsOk O Ps P T Cd rep) : ∀ {xs ys : List MapEntry} {k w : LK},
    RepVE rep xs ys → (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k a ∧ Has T Cd w b) →
      ∀ a b, MapEntry.MapEntry a b ∈ ys → Has T ⟨Cd.code, fun _ => True, fun _ => True⟩ k a ∧
        Has T ⟨Cd.code, fun _ => True, fun _ => True⟩ w b
  | _, _, _, _, .nil, _, _, _, hm => by cases hm
  | _, _, _, _, .cons ha hb _, h, _, _, .head _ =>
    ⟨has_repV hR ha (h _ _ (.head _)).1, has_repV hR hb (h _ _ (.head _)).2⟩
  | _, _, _, _, .cons _ _ hs, h, a, b, .tail _ hm =>
    has_repVE hR hs (fun a b hm => h a b (.tail _ hm)) a b hm
end

/-! ## The comparisons are those of the representatives -/

theorem size_mem {vs : List Value} {v : Value} (h : v ∈ vs) : sizeOf v < sizeOf vs :=
  List.sizeOf_lt_of_mem h

theorem size_entry {xs : List MapEntry} {a b : Value} (h : MapEntry.MapEntry a b ∈ xs) :
    sizeOf a < sizeOf xs ∧ sizeOf b < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  simp only [MapEntry.MapEntry.sizeOf_spec] at this
  omega

/-- `P` compares the representatives of two values that are smaller than `N`, of a kind of `clK`, as
`Ps` compares the values. -/
def CmpAt (O : Oracle) (Ps P : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E F : Id → Bool) (rep : Id → List Ty → List Value → List Value) (n : Int) (N : Nat) : Prop :=
  ∀ {k : LK} {a b x y : Value} {r : Bool}, sizeOf a < N → sizeOf b < N → clK E F k = true →
    Has T Cd k a → Has T Cd k b → RepV rep a x → RepV rep b y → O.value_eq Ps n a b = .Ok r →
      O.value_eq P n x y = .Ok r

variable {n : Int} {N : Nat}

theorem CmpAt.eqTo (h : CmpAt O Ps P T Cd E F rep n N) {k : LK} (hk : clK E F k = true) :
    EqTo O Ps P n fun v w => (sizeOf v < N ∧ Has T Cd k v) ∧ RepV rep v w :=
  fun _ _ _ _ _ ⟨⟨h1, h2⟩, h3⟩ ⟨⟨g1, g2⟩, g3⟩ e => h h1 g1 hk h2 g2 h3 g3 e

theorem CmpAt.values (hO : O.Sound) (hN : CmpAt O Ps P T Cd E F rep n N) {r : Bool} :
    ∀ {ks : List LK} {xs xs' ys ys' : List Value}, clKs E F ks = true →
      (∀ x ∈ xs, sizeOf x < N) → (∀ y ∈ ys, sizeOf y < N) → Has T Cd (.tuple ks) (.TupleV xs) →
        Has T Cd (.tuple ks) (.TupleV ys) → RepVs rep xs xs' → RepVs rep ys ys' →
          O.values_eq Ps n xs ys = .Ok r → O.values_eq P n xs' ys' = .Ok r
  | [], _, _, _, _, _, _, _, .tupleNil, .tupleNil, .nil, .nil, h => by
    rw [hO.values_eq] at h ⊢; exact h
  | k :: ks, x :: xs, x' :: xs', y :: ys, y' :: ys', hk, sx, sy, .tupleCons h1 h2, .tupleCons g1 g2,
      .cons r1 r2, .cons q1 q2, h => by
    simp only [clKs, Bool.and_eq_true] at hk
    rw [hO.values_eq] at h ⊢
    dsimp only at h ⊢
    cases e : O.value_eq Ps n x y with
    | Ok s =>
      rw [e] at h
      rw [hN (sx x (.head _)) (sy y (.head _)) hk.1 h1 g1 r1 q1 e]
      cases s with
      | true =>
        exact CmpAt.values hO hN hk.2 (fun x hx => sx x (.tail _ hx)) (fun y hy => sy y (.tail _ hy))
          h2 g2 r2 q2 (by simpa using h)
      | false => exact h
    | Stuck | OutOfFuel => rw [e] at h; cases h

/-- `P` compares the representatives of values of the kinds of `clK` as `Ps` compares the values. -/
theorem value_eq_rep (hO : O.Sound) (hE : ElCtors E T) (hF : ClCtors E F T)
    (hne : ∀ c, sort_equality P c = none) (hR : RepsOk O Ps P T Cd rep) (n : Int) :
    ∀ N : Nat, CmpAt O Ps P T Cd E F rep n N
  | 0 => fun h => absurd h (Nat.not_lt_zero _)
  | N + 1 => by
    have ih : CmpAt O Ps P T Cd E F rep n N := value_eq_rep hO hE hF hne hR n N
    intro sa sb hk ha hb ra rb h
    cases ha with
    | any | prim | fn | tupd | truth => simp [clK] at hk
    | code ha => obtain ⟨_, _, _, rfl⟩ := hR.clo ha; rw [hO.value_eq] at h; cases h
    | int | bool | bv | char | unit | real | sbv | fp | rm | str | wrap =>
      cases repV_leaf ra rfl
      cases hb
      cases repV_leaf rb rfl
      rw [hO.value_eq] at h ⊢; exact h
    | tupleNil =>
      cases hb
      cases ra with
      | leaf h => simp [isLeaf] at h
      | tuple ra =>
      cases rb with
      | leaf h => simp [isLeaf] at h
      | tuple rb =>
      cases ra; cases rb
      rw [hO.value_eq] at h ⊢
      dsimp only at h ⊢
      rw [hO.values_eq] at h ⊢; exact h
    | tupleCons h1 h2 =>
      cases hb with
      | tupleCons g1 g2 =>
      cases ra with
      | leaf h => simp [isLeaf] at h
      | tuple ra =>
      cases rb with
      | leaf h => simp [isLeaf] at h
      | tuple rb =>
      rw [hO.value_eq] at h ⊢
      simp only [Value.TupleV.sizeOf_spec] at sa sb
      exact ih.values hO hk (fun v hv => by have := size_mem hv; omega)
        (fun v hv => by have := size_mem hv; omega) (.tupleCons h1 h2) (.tupleCons g1 g2) ra rb h
    | @data s c tps ks vs hc hvs hd =>
      by_cases hq : sort_equality Ps c = none
      swap
      · exact hR.eq hq (.data hc hvs hd) hb ra rb h
      cases hb with
      | @data _ c' tps' ks' us hc' hus hd' =>
      cases ra with
      | leaf h => simp [isLeaf] at h
      | adt ra =>
      cases rb with
      | leaf h => simp [isLeaf] at h
      | adt rb =>
      rw [hO.value_eq] at h ⊢
      dsimp only at h ⊢
      rw [hq] at h
      rw [hne]
      dsimp only at h ⊢
      split at h
      · next e =>
        subst e
        rw [dite_eq_left rfl]
        obtain rfl := hE.1 hc hc'
        cases hc.symm.trans hc'
        rw [hR.own hq] at ra rb
        simp only [Value.ADTV.sizeOf_spec] at sa sb
        exact ih.values hO (hF.2.2 _ _ _ _ hc hk) (fun v hv => by have := size_mem hv; omega)
          (fun v hv => by have := size_mem hv; omega) hvs hus ra rb h
      · next e => rw [dite_eq_right e]; exact h
    | @mset e A A' xs h1 _ _ =>
      cases hb with
      | @mset _ _ B' ys g1 _ _ =>
      cases ra with
      | leaf h => simp [isLeaf] at h
      | set ra =>
      cases rb with
      | leaf h => simp [isLeaf] at h
      | set rb =>
      simp only [Value.SetV.sizeOf_spec] at sa sb
      have hR := ih.eqTo (k := e) hk
      have hx := pw_of_repVs ra (D := fun v => sizeOf v < N ∧ Has T Cd e v) fun v hv =>
        ⟨by have := size_mem hv; omega, h1 v hv⟩
      have hy := pw_of_repVs rb (D := fun v => sizeOf v < N ∧ Has T Cd e v) fun v hv =>
        ⟨by have := size_mem hv; omega, g1 v hv⟩
      rw [hO.value_eq] at h ⊢
      dsimp only at h ⊢
      cases e1 : O.subset Ps n xs ys with
      | Ok s =>
        rw [e1] at h
        rw [subset_to hO hR hy hx e1]
        cases s with
        | true => exact subset_to hO hR hx hy (by simpa using h)
        | false => exact h
      | Stuck | OutOfFuel => rw [e1] at h; cases h
    | @mmap kk w A B A' B' xs d h1 h2 h3 hA _ _ _ =>
      cases hb with
      | @mmap _ _ _ _ _ _ ys e g1 g2 g3 _ _ _ =>
      cases ra with
      | leaf h => simp [isLeaf] at h
      | map ra rd =>
      cases rb with
      | leaf h => simp [isLeaf] at h
      | map rb re =>
      simp only [clK, Bool.and_eq_true] at hk
      simp only [Value.MapV.sizeOf_spec] at sa sb
      have hR := ih.eqTo (k := kk) (elK_clK hF.2.1 hk.1.1)
      have hW := ih.eqTo (k := w) hk.2
      obtain ⟨T0, hT0, hc0⟩ := (Option.any_eq_true _ _).mp hk.1.2
      have k1 := keysInf_of_erase (P := Ps) (hA T0 hT0) hc0
      have k2 := keysInf_of_erase (P := P) (hA T0 hT0) hc0
      have hx := pwe_of_repVE ra (Dk := fun v => sizeOf v < N ∧ Has T Cd kk v)
        (Dw := fun v => sizeOf v < N ∧ Has T Cd w v) fun a b hm => by
          have := size_entry hm
          exact ⟨⟨by omega, h1 a b hm⟩, by omega, h2 a b hm⟩
      have hy := pwe_of_repVE rb (Dk := fun v => sizeOf v < N ∧ Has T Cd kk v)
        (Dw := fun v => sizeOf v < N ∧ Has T Cd w v) fun a b hm => by
          have := size_entry hm
          exact ⟨⟨by omega, g1 a b hm⟩, by omega, g2 a b hm⟩
      have hd : (sizeOf d < N ∧ Has T Cd w d) ∧ RepV rep d _ := ⟨⟨by omega, h3⟩, rd⟩
      have he : (sizeOf e < N ∧ Has T Cd w e) ∧ RepV rep e _ := ⟨⟨by omega, g3⟩, re⟩
      rw [hO.value_eq] at h ⊢
      dsimp only at h ⊢
      cases e1 : O.value_eq Ps n d e with
      | Stuck | OutOfFuel => rw [e1] at h; cases h
      | Ok s =>
      rw [e1] at h
      rw [hW _ _ _ _ _ hd he e1]
      cases s with
      | false =>
        simp only [Bool.false_eq_true, dite_false, keys_cover_keysInf k1,
          keys_cover_keysInf k2] at h ⊢
        exact h
      | true =>
      simp only [dite_true] at h ⊢
      cases e2 : O.same_entries Ps n xs xs d ys e with
      | Stuck | OutOfFuel => rw [e2] at h; cases h
      | Ok s =>
      rw [e2] at h
      rw [same_entries_to hO hR hW hx hd hy he hx e2]
      cases s with
      | false => exact h
      | true => exact same_entries_to hO hR hW hx hd hy he hy (by simpa using h)

/-! ## The lowering keeps the comparisons -/

/-- The relation of values to their representatives, at a kind. -/
theorem eqTo_rep (hO : O.Sound) (hE : ElCtors E T) (hF : ClCtors E F T)
    (hne : ∀ c, sort_equality P c = none) (hR : RepsOk O Ps P T Cd rep) {k : LK}
    (hk : clK E F k = true) : EqTo O Ps P n fun v w => Has T Cd k v ∧ RepV rep v w := by
  intro a a' b b' r ⟨ha, ra⟩ ⟨hb, rb⟩ h
  exact value_eq_rep hO hE hF hne hR n (max (sizeOf a) (sizeOf b) + 1) (by omega) (by omega) hk
    ha hb ra rb h

/-- The entries of a map and those of its representatives, and the default. -/
theorem map_rep {A B : Option Ty} {kk w : LK} {A1 B1 : Ty} {xs : List MapEntry} {d u : Value}
    (h : Has T Cd (.mmap A B kk w) (.MapV A1 B1 xs d)) (r : RepV rep (.MapV A1 B1 xs d) u) :
    ∃ ys e, u = .MapV A1 B1 ys e ∧
      PwE (fun v w => Has T Cd kk v ∧ RepV rep v w) (fun v u => Has T Cd w v ∧ RepV rep v u) xs ys ∧
        Has T Cd w d ∧ RepV rep d e := by
  cases r with
  | leaf hl => simp [isLeaf] at hl
  | map r rd =>
    cases h with
    | mmap h1 h2 h3 _ _ _ =>
      exact ⟨_, _, rfl, pwe_of_repVE r fun a b hm => ⟨h1 a b hm, h2 a b hm⟩, h3, rd⟩

/-- The lowering of the values of quotients to their representatives keeps the comparisons of
values, where the input finds two values equal when they have the same representatives, and the
equalities of the quotients return (`hown`). -/
theorem keepsEq_reps (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hne : ∀ c, sort_equality P c = none)
    (hP : K.KeysInfIn P) (hR : RepsOk O Ps P K.kinds Cd C.rep) (hown : OwnHalts O Ps K.kinds Cd F)
    (hc : Cd.CollOk O Ps) : KeepsEq O Ps P K.kinds Cd K C CT E F := by
  have hs : ∀ {G : Id → Bool}, NoOwnEq G K.kinds P := fun c _ _ _ _ _ => hne c
  have hq : ∀ {k n}, clK E F k = true →
      EqTo O Ps P n fun v w => Has K.kinds Cd k v ∧ RepV C.rep v w := eqTo_rep hO hE hF hne hR
  have hH := eqHalts_of hO hE hF hown hR.clo
  refine ⟨fun {k} hk => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun hk ha hb => veq_ns hO (hH.el hk ha hb),
    fun hk ca cb ha hb => veq_ns hO (hH.free hk ca cb ha hb), hne, hc⟩
  · rintro n x x' y y' r ⟨hx, rx⟩ ⟨hy, ry⟩ h
    obtain ⟨u, ru, hu⟩ := vk_rep.mp rx
    obtain ⟨v, rv, hv⟩ := vk_rep.mp ry
    exact Own.cl_eq hO hK hE hF hs hk ⟨has_repV hR ru hx, hu⟩ ⟨has_repV hR rv hy, hv⟩
      (hq hk _ _ _ _ _ ⟨hx, ru⟩ ⟨hy, rv⟩ h)
  · rintro x x' y y' ⟨-, rx⟩ ⟨-, ry⟩
    obtain ⟨u, -, hu⟩ := vk_rep.mp rx
    obtain ⟨v, -, hv⟩ := vk_rep.mp ry
    exact (Own.eqC2_cl hO hK hF hne hP hk hu hv).1
  · rintro x x' y y' ⟨hx, rx⟩ ⟨hy, ry⟩ h
    obtain ⟨u, ru, hu⟩ := vk_rep.mp rx
    obtain ⟨v, rv, hv⟩ := vk_rep.mp ry
    exact ⟨hx, vk_rep.mpr ⟨u, ru,
      (Own.cl_right hK hE hF hk ⟨has_repV hR ru hx, hu⟩ ⟨has_repV hR rv hy, hv⟩ h).2⟩⟩
  · rintro x x' ⟨-, rx⟩
    obtain ⟨u, -, hu⟩ := vk_rep.mp rx
    exact foV_noClo (Own.cl_foV hF hk hu)
  · intro A B kk w A1 B1 A2 B2 xs xs' d d' a a' r fuel hk hm rm ha h
    obtain ⟨u, ru, hu⟩ := vk_rep.mp rm
    obtain ⟨ys, e, rfl, hx, hd⟩ := map_rep hm ru
    obtain ⟨v, rv, hv⟩ := vk_rep.mp ha.2
    obtain ⟨r1, g1, hr1, rr1⟩ := map_get_to hO (hq (elK_clK hF.2.1 hk)) ⟨ha.1, rv⟩ hd hx h
    obtain ⟨g2, g3, g4⟩ := Own.map_get_vk (Ps := P) (fuel := fuel) hO hK hE hs hne hP hk
      (has_repV hR ru hm) hu ⟨has_repV hR rv ha.1, hv⟩
    rw [g1] at g2
    cases g2
    exact ⟨_, g3, hr1, vk_rep.mpr ⟨_, rr1, g4.2⟩⟩
  · intro A B kk w A1 B1 A2 B2 xs xs' ys d d' a a' v v' fuel hk hm rm ha hv h
    obtain ⟨u, ru, hu⟩ := vk_rep.mp rm
    obtain ⟨zs, e, rfl, hx, hd⟩ := map_rep hm ru
    obtain ⟨a1, ra, ha1⟩ := vk_rep.mp ha.2
    obtain ⟨v1, rv, hv1⟩ := vk_rep.mp hv.2
    obtain ⟨ws, g1, hw⟩ := map_put_to (hq (elK_clK hF.2.1 hk)) ⟨ha.1, ra⟩
      (Rw := fun v u => Has K.kinds Cd w v ∧ RepV C.rep v u) ⟨hv.1, rv⟩ hx h
    obtain ⟨-, ys', g2, g3⟩ := Own.map_put_vk (Ps := P) hO hK hE hs hne hP (.true_ok fun _ => trivial) hk (has_repV hR ru hm) hu
      ⟨has_repV hR ra ha.1, ha1⟩ ⟨has_repV hR rv hv.1, hv1⟩ g1
    obtain ⟨r1, r2⟩ := repVE_of_pwe hw
    refine ⟨?_, ys', g2, vk_rep.mpr ⟨_, .map r1 hd.2, g3⟩⟩
    cases hm with
    | mmap _ _ h3 hA hB hn hx1 =>
      exact .mmap (fun a b h => (r2 a b h).1) (fun a b h => (r2 a b h).2) h3 hA hB
        (map_put_pd hO.toSoundRest hn h) (hc.map_put hO h hx1)
  · intro A B A3 B3 kk w A1 B1 A2 B2 A4 B4 A5 B5 ks ks' xs xs' ys ys' rest zs d d' d2 d2' fuel hk hA3 hks
      hx rx hy ry h1 h2
    obtain ⟨u, ru, hu⟩ := vk_rep.mp rx
    obtain ⟨us, e, rfl, px, hd⟩ := map_rep hx ru
    obtain ⟨v, rv, hv⟩ := vk_rep.mp ry
    obtain ⟨vs, e2, rfl, py, hd2⟩ := map_rep hy rv
    obtain ⟨ls, hls⟩ := repVs_of (rep := C.rep) fun k hm =>
      let ⟨_, _, r⟩ := hks.1 k hm; let ⟨w, r, _⟩ := vk_rep.mp r.2; ⟨w, r⟩
    have hkh := pm_has hks
    have pk := pw_of_repVs hls hkh
    obtain ⟨rest1, g1, pr⟩ := map_without_to hO (hq (elK_clK hF.2.1 hk)) pk py h1
    obtain ⟨zs1, g2, pz⟩ := map_take_to hO (hq (elK_clK hF.2.1 hk)) px hd pk pr h2
    have hls' : Pm (fun a b => Own.VH K.kinds ⟨Cd.code, fun _ => True, fun _ => True⟩ K C kk a b CT) ls ks' := by
      obtain ⟨m1, m2⟩ := repVs_mem hls
      refine ⟨fun l hl => ?_, fun k' hk' => ?_⟩
      · obtain ⟨k, hm, r⟩ := m2 l hl
        obtain ⟨k', hm', hr⟩ := hks.1 k hm
        obtain ⟨l', r', hr'⟩ := vk_rep.mp hr.2
        exact ⟨k', hm', has_repV hR r hr.1, repV_det r' r ▸ hr'⟩
      · obtain ⟨k, hm, hr⟩ := hks.2 k' hk'
        obtain ⟨l', r', hr'⟩ := vk_rep.mp hr.2
        obtain ⟨l, hl, r⟩ := m1 k hm
        exact ⟨l, hl, has_repV hR r hr.1, repV_det r' r ▸ hr'⟩
    obtain ⟨-, rest', zs', g3, g4, g5⟩ := Own.map_merge_vk (Ps := P) hO hK hE hs hne hP (.true_ok fun _ => trivial) hk hA3 hls'
      (has_repV hR ru hx) hu (has_repV hR rv hy) hv g1 g2
    obtain ⟨r1, r2⟩ := repVE_of_pwe pz
    refine ⟨?_, rest', zs', g3, g4, vk_rep.mpr ⟨_, .map r1 hd2.2, g5⟩⟩
    cases hy with
    | mmap _ _ h3 hA hB hn hy1 =>
      exact .mmap (fun a b h => (r2 a b h).1) (fun a b h => (r2 a b h).2) h3 hA hB
        (map_take_pd hO.toSoundRest (map_without_pd hn h1) h2) (hc.map_take hO h2 (hc.map_without hO h1 hy1))

end Keep

end Inox.Lowered
