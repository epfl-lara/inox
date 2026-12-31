/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CollOps
public import Inox.SetOps
import all Inox.Semantics

@[expose] public section


/-!
# Elements of sets that hold function values

`clK` are the kinds of elements that may hold function values, lowered to their codes. The
equality of the semantics has no answer on function values, and the lowered program compares their
codes. Where the semantics compares two values of such a kind, the lowered program gives the same
answer (`cl_eq`), and it compares all of what they are lowered to (`cl_low`). A value is also
lowered to what is equal to what it is lowered to (`cl_right`). So the operations on sets of the
lowered program give what those of the semantics give, where these give a result (`cl_elRel`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Classical

section
variable {O : Oracle} {Ps P : Program} {K : CMap} {C : Codes} {CT : DCodes} {E F : Id → Bool}
  {Cd : Vals}

/-! ## What values are lowered to, up to its normal form -/

/-- A value is also lowered to what others are lowered to where it is equal to what it is lowered
to. -/
def RightD (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (k : LK)
    (R : Value → Value → Prop) : Prop :=
  ∀ {x x' y y'}, Has T Cd k x → Has T Cd k y → R x x' → R y y' → canonD x' = canonD y' → R x y'

namespace Own

theorem rels_rightD {T : Id → List Ty → Option (Id × List LK)} {R : LK → Value → Value → Prop}
    (hR : ∀ k, clK E F k = true → RightD T Cd k (R k)) :
    ∀ {ks : List LK} {xs xs' ys ys' : List Value}, clKs E F ks = true →
      Has T Cd (.tuple ks) (.TupleV xs) → Has T Cd (.tuple ks) (.TupleV ys) →
      Rels R ks xs xs' → Rels R ks ys ys' → canonDs xs' = canonDs ys' → Rels R ks xs ys'
  | [], xs, xs', ys, ys', _, _, _, h, h', _ => by
    cases xs <;> cases xs' <;> simp only [Rels] at h
    cases ys <;> cases ys' <;> simp only [Rels] at h'
    trivial
  | k :: ks, xs, xs', ys, ys', hk, hx, hy, h, h', he => by
    cases xs <;> cases xs' <;> simp only [Rels] at h
    cases ys <;> cases ys' <;> simp only [Rels] at h'
    simp only [clKs, Bool.and_eq_true] at hk
    simp only [canonDs, List.cons.injEq] at he
    cases hx with | tupleCons a as =>
    cases hy with | tupleCons b bs =>
    exact ⟨hR k hk.1 a b h.1 h'.1 he.1, rels_rightD hR hk.2 as bs h.2 h'.2 he.2⟩

end Own

theorem canonD_inj_prim {x y : Value} (hx : IsPrim x = true) (hy : IsPrim y = true)
    (h : canonD x = canonD y) : x = y := by rwa [canonD_prim hx, canonD_prim hy] at h

namespace Own

theorem vkF_rightD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hF : ClCtors E F K.kinds) {R : LK → Value → Value → Prop}
    (hR : ∀ k, clK E F k = true → RightD K.kinds Cd k (R k)) (hl : ∀ k, LeftD (R k))
    (hr : ∀ k, foK E k = true → KeepsD (R k)) {k : LK} (hk : clK E F k = true) :
    RightD K.kinds Cd k (VKF K C CT R k) := by
  intro x x' y y' tx ty hx hy he
  cases k <;> simp only [clK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case int | bool =>
    obtain ⟨⟨i, rfl⟩, rfl⟩ := hx
    obtain ⟨⟨j, rfl⟩, rfl⟩ := hy
    rw [← canonD_inj_prim rfl rfl he]; exact ⟨⟨_, rfl⟩, rfl⟩
  case bv | str =>
    obtain ⟨⟨i, rfl, h⟩, rfl⟩ := hx
    obtain ⟨⟨j, rfl, -⟩, rfl⟩ := hy
    rw [← canonD_inj_prim rfl rfl he]; exact ⟨⟨_, rfl, h⟩, rfl⟩
  case real =>
    obtain ⟨⟨i, _, rfl, h⟩, rfl⟩ := hx
    obtain ⟨⟨j, _, rfl, -⟩, rfl⟩ := hy
    rw [← canonD_inj_prim rfl rfl he]; exact ⟨⟨_, _, rfl, h⟩, rfl⟩
  case char | sbv | fp =>
    obtain ⟨i, rfl, rfl, h⟩ := hx
    obtain ⟨j, rfl, rfl, -⟩ := hy
    rw [← canonD_inj_prim rfl rfl he]; exact ⟨_, rfl, rfl, h⟩
  case rm =>
    obtain ⟨i, rfl, rfl⟩ := hx
    obtain ⟨j, rfl, rfl⟩ := hy
    rw [← canonD_inj_prim rfl rfl he]; exact ⟨_, rfl, rfl⟩
  case unit => exact ⟨hx.1, hy.2⟩
  case wrap c =>
    obtain ⟨i, _, rfl, rfl⟩ := hx
    obtain ⟨j, tps, rfl, rfl⟩ := hy
    simp only [canonD, canonDs, Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq, true_and,
      and_true] at he
    subst he; exact ⟨i, tps, rfl, rfl⟩
  case code g =>
    cases (hx : CodeR _ _ _) with | mk hj hb =>
    cases (hy : CodeR _ _ _) with | mk hj' hb' =>
    simp only [canonD, Value.IntV.injEq] at he
    subst he; exact CodeR.mk hj hb
  case data s =>
    cases hx with | mk hc hks hs =>
    cases hy with | mk hc' hks' hs' =>
    simp only [canonD, Value.ADTV.injEq, true_and] at he
    obtain ⟨rfl, he⟩ := he
    obtain rfl := hK _ _ _ _ _ hc hc'
    obtain rfl := hE.1 hks hks'
    rw [hks] at hks'; cases hks'
    cases tx with | data h1 h2 =>
    cases ty with | data h3 h4 =>
    obtain rfl := hE.1 h1 hks
    obtain rfl := hE.1 h3 hks
    rw [hks] at h1 h3; cases h1; cases h3
    exact .mk hc hks (rels_rightD hR (hF.2.2 _ _ _ _ hks hk) h2 h4 hs hs' he)
  case tuple ks =>
    cases x <;> cases x' <;> try exact hx.elim
    cases y <;> cases y' <;> try exact hy.elim
    simp only [canonD, Value.TupleV.injEq] at he
    exact rels_rightD hR hk tx ty hx hy he
  case mset A e =>
    cases x <;> cases x' <;> try exact hx.elim
    cases y <;> cases y' <;> try exact hy.elim
    cases tx with | mset tx _ _ =>
    cases ty with | mset ty _ _ =>
    obtain ⟨h1, h2⟩ := canonD_set_eq.mp he
    refine ⟨fun a ha => ?_, fun b' hb' => ?_⟩
    · obtain ⟨a', ha', r⟩ := hx.1 a ha
      obtain ⟨b', hb', e⟩ := h1 a' ha'
      obtain ⟨b, hb, r'⟩ := hy.2 b' hb'
      exact ⟨b', hb', hR _ hk (tx a ha) (ty b hb) r r' e.symm⟩
    · obtain ⟨b, hb, r'⟩ := hy.2 b' hb'
      obtain ⟨a', ha', e⟩ := h2 b' hb'
      obtain ⟨a, ha, r⟩ := hx.2 a' ha'
      exact ⟨a, ha, hR _ hk (tx a ha) (ty b hb) r r' e⟩
  case mmap A B kk w =>
    cases x <;> cases x' <;> try exact hx.elim
    cases y <;> cases y' <;> try exact hy.elim
    rename_i xs d _ _ xs' d' _ _ ys e _ _ ys' e'
    replace hx := K.looks_inf hx hk.1.2
    have tg := hy.1
    replace hy := K.looks_inf hy hk.1.2
    cases tx with | mmap tk tw td _ _ _ =>
    cases ty with | mmap uk uw ud _ _ _ =>
    have fk : ∀ {a}, Has K.kinds Cd kk a → FoV a := fun h => has_foV hE.fo h (elK_foK hk.1.1)
    have fx : ∀ a ∈ entryKeys xs, FoV a := fun a ha =>
      let ⟨_, hm⟩ := entryKeys_mem ha; fk (tk _ _ hm)
    have fy : ∀ a ∈ entryKeys ys, FoV a := fun a ha =>
      let ⟨_, hm⟩ := entryKeys_mem ha; fk (uk _ _ hm)
    have gx : ∀ a, Has K.kinds Cd w (mget xs d a) := fun a => by
      rcases mget_mem xs d a with h | ⟨b, h, -⟩
      · rw [h]; exact td
      · exact tw _ _ h
    have gy : ∀ a, Has K.kinds Cd w (mget ys e a) := fun a => by
      rcases mget_mem ys e a with h | ⟨b, h, -⟩
      · rw [h]; exact ud
      · exact uw _ _ h
    have key : ∀ {a a'}, FoV a → R kk a a' → R w (mget xs d a) (mget ys' e' a') := fun fa r =>
      hR _ hk.2 (gx _) (gy _) (lookRel_get (hr _ (elK_foK hk.1.1)) (hl w) (A := A.getD .UnitType) (B := .UnitType) (.inr fx) hx fa r)
        (lookRel_get (hr _ (elK_foK hk.1.1)) (hl w) (A := .UnitType) (B := .UnitType) (.inr fy) hy fa r) (mget_canonD he _)
    refine ⟨tg, (mapLooks_none (tabAt_countless hk.1.2 _)).mpr
      ⟨hR _ hk.2 td ud hx.1 hy.1 (canonD_map_get.mp he).1, fun a ha hn => ?_, fun a' ha => ?_,
        hy.2.2.2⟩⟩
    · obtain ⟨a', r, -⟩ := hx.2.1 a ha hn
      exact ⟨a', r, key (fx a ha) r⟩
    · obtain ⟨a, fa, r, -⟩ := hy.2.2.1 a' ha
      exact ⟨a, fa, r, key fa r⟩

theorem vkn_rightD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hF : ClCtors E F K.kinds) : ∀ (n : Nat) (k : LK), clK E F k = true →
      RightD K.kinds Cd k (VKn K C CT n k)
  | 0, _, _ => fun _ _ h => h.elim
  | n + 1, _, hk => vkF_rightD hK hE hF (vkn_rightD hK hE hF n) (vkn_leftD n)
      (vkn_keepsD hK hE.fo n) hk

/-- A value is also lowered to what others are lowered to where the lowered program finds it equal
to what it is lowered to. -/
theorem cl_right (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hF : ClCtors E F K.kinds) {k : LK} (hk : clK E F k = true) {x x' y y' : Value}
    (hx : VH K.kinds Cd K C k x x' CT) (hy : VH K.kinds Cd K C k y y' CT)
    (he : canonD x' = canonD y') : VH K.kinds Cd K C k x y' CT := by
  obtain ⟨n, h1⟩ := vk_iff_vkw.mp hx.2
  obtain ⟨m, h2⟩ := vk_iff_vkw.mp hy.2
  exact ⟨hx.1, vk_iff_vkw.mpr ⟨max n m, vkn_rightD hK hE hF _ k hk hx.1 hy.1
    (vkn_le (Nat.le_max_left _ _) h1) (vkn_le (Nat.le_max_right _ _) h2) he⟩⟩

/-! ## The semantics and the lowered program give the same answers -/

end Own

/-- Where the semantics compares values that `R` relates to others, the answer is whether these
have the same normal form. -/
def EqD (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) (k : LK) (R : Value → Value → Prop) : Prop :=
  ∀ {n : Int} {x x' y y' r}, Has T Cd k x → Has T Cd k y → R x x' → R y y' →
    O.value_eq Ps n x y = .Ok r → r = decide (canonD x' = canonD y')

namespace Own

theorem rels_eqD (hO : O.Sound) {T : Id → List Ty → Option (Id × List LK)}
    {R : LK → Value → Value → Prop} (hR : ∀ k, clK E F k = true → EqD O Ps T Cd k (R k)) {n : Int} :
    ∀ {ks : List LK} {xs xs' ys ys' : List Value} {r : Bool}, clKs E F ks = true →
      Has T Cd (.tuple ks) (.TupleV xs) → Has T Cd (.tuple ks) (.TupleV ys) →
      Rels R ks xs xs' → Rels R ks ys ys' → O.values_eq Ps n xs ys = .Ok r →
      r = decide (canonDs xs' = canonDs ys')
  | [], xs, xs', ys, ys', r, _, _, _, h, h', he => by
    cases xs <;> cases xs' <;> simp only [Rels] at h
    cases ys <;> cases ys' <;> simp only [Rels] at h'
    rw [hO.values_eq] at he; cases he; simp
  | k :: ks, xs, xs', ys, ys', r, hk, hx, hy, h, h', he => by
    cases xs <;> cases xs' <;> simp only [Rels] at h
    cases ys <;> cases ys' <;> simp only [Rels] at h'
    simp only [clKs, Bool.and_eq_true] at hk
    cases hx with | tupleCons a as =>
    cases hy with | tupleCons b bs =>
    rw [hO.values_eq] at he
    dsimp only at he
    split at he
    · next q hq =>
      have hq := hR k hk.1 a b h.1 h'.1 hq
      by_cases hqt : q = true
      · rw [dite_eq_left hqt] at he
        have := rels_eqD hO hR hk.2 as bs h.2 h'.2 he
        rw [hqt, eq_comm, decide_eq_true_eq] at hq
        simp only [canonDs, List.cons.injEq, hq, true_and]; exact this
      · rw [dite_eq_right hqt] at he
        cases he
        rw [Bool.not_eq_true] at hqt
        rw [hqt, eq_comm, decide_eq_false_iff_not] at hq
        simp [canonDs, hq]
    all_goals cases he

end Own

/-- What the comparison of the entries of two maps says of the comparisons of their lookups. -/
theorem same_entries_inv (hO : O.Sound) {n : Int} {xs ys : List MapEntry} {d e : Value} :
    ∀ {ks : List MapEntry} {r : Bool},
      (∀ k ∈ entryKeys ks, (∀ a ∈ entryKeys xs, O.value_eq Ps n a k = .Ok (decide (canonD a = canonD k))) ∧
        ∀ a ∈ entryKeys ys, O.value_eq Ps n a k = .Ok (decide (canonD a = canonD k))) →
      O.same_entries Ps n ks xs d ys e = .Ok r →
      (r = true → ∀ k ∈ entryKeys ks, O.value_eq Ps n (mget xs d k) (mget ys e k) = .Ok true) ∧
        (r = false → ∃ k ∈ entryKeys ks, O.value_eq Ps n (mget xs d k) (mget ys e k) = .Ok false)
  | [], r, _, h => by rw [hO.same_entries] at h; cases h; simp [map_keys]
  | .MapEntry k w :: ks, r, hk, h => by
    obtain ⟨h1, h2⟩ := hk k (by simp [map_keys])
    rw [hO.same_entries] at h
    dsimp only at h
    rw [map_get_m hO h1, map_get_m hO h2] at h
    dsimp only at h
    split at h
    · next b hb =>
      split at h
      · next c hc =>
        obtain ⟨i1, i2⟩ := same_entries_inv hO
          (fun k' hm => hk k' (by simp only [map_keys]; exact .tail _ hm)) hc
        cases h
        simp only [map_keys, List.mem_cons, exists_eq_or_imp, forall_eq_or_imp, Bool.and_eq_true,
          Bool.and_eq_false_iff]
        exact ⟨fun ⟨hb', hc'⟩ => ⟨by rw [hb, hb'], i1 hc'⟩, fun h => h.imp (fun h => by rw [hb, h]) i2⟩
      all_goals cases h
    all_goals cases h

theorem set_eqD (hO : O.Sound) {T : Id → List Ty → Option (Id × List LK)} {k : LK}
    {R : Value → Value → Prop} (hR : EqD O Ps T Cd k R) {n : Int} {xs xs' ys ys' : List Value}
    (tx : ∀ x ∈ xs, Has T Cd k x) (ty : ∀ y ∈ ys, Has T Cd k y) (hx : Pm R xs xs') (hy : Pm R ys ys')
    {r : Bool} (h : O.subset Ps n xs ys = .Ok r) :
    r = decide (∀ x' ∈ xs', ∃ y' ∈ ys', canonD y' = canonD x') := by
  rcases subset_cases hO.toSoundRest h with ⟨rfl, hc⟩ | ⟨rfl, x, hxm, hc⟩
  · rw [eq_comm, decide_eq_true_eq]
    intro x' hx'
    obtain ⟨x, hxm, rx⟩ := hx.2 x' hx'
    obtain ⟨y, hym, e⟩ := (contains_inv hO.toSoundRest (hc x hxm)).1 rfl
    obtain ⟨y', hy', ry⟩ := hy.1 y hym
    exact ⟨y', hy', of_decide_eq_true (hR (ty y hym) (tx x hxm) ry rx e).symm⟩
  · rw [eq_comm, decide_eq_false_iff_not]
    intro h'
    obtain ⟨x', hx', rx⟩ := hx.1 x hxm
    obtain ⟨y', hy', e⟩ := h' x' hx'
    obtain ⟨y, hym, ry⟩ := hy.2 y' hy'
    have := hR (ty y hym) (tx x hxm) ry rx ((contains_inv hO.toSoundRest hc).2 rfl y hym)
    exact of_decide_eq_false this.symm e

namespace Own

theorem vkF_eqD (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hs : NoOwnEq F K.kinds Ps)
    {R : LK → Value → Value → Prop} (hR : ∀ k, clK E F k = true → EqD O Ps K.kinds Cd k (R k))
    (hl : ∀ k, LeftD (R k)) (hr : ∀ k, foK E k = true → KeepsD (R k)) {k : LK}
    (hk : clK E F k = true) : EqD O Ps K.kinds Cd k (VKF K C CT R k) := by
  intro n x x' y y' r tx ty hx hy he
  have hsE : NoOwnEq E K.kinds Ps := fun c s tps ks h h' => hs c s tps ks h (hF.2.1 s h')
  -- the kinds without components, that the semantics always compares
  have h0 : elK E k = true → r = decide (canonD x' = canonD y') := fun h => by
    rw [(eqC2_has hO hE hsE h tx ty).1 n] at he
    cases he
    exact decide_eq_decide.mpr (vkF_keepsD hK hE.fo hr hl (elK_foK h) _ _ _ _
      (has_foV hE.fo tx (elK_foK h)) (has_foV hE.fo ty (elK_foK h)) hx hy)
  cases k <;> simp only [clK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case code g =>
    cases (hx : CodeR _ _ _) with | mk hj hb =>
    rw [hO.value_eq] at he; cases he
  case data s =>
    cases hx with | mk hc hks hrs =>
    cases hy with | mk hc' hks' hrs' =>
    rw [hO.value_eq] at he
    dsimp only at he
    rw [hs _ _ _ _ hks hk] at he
    dsimp only at he
    simp only [canonD, Value.ADTV.injEq, true_and]
    split at he
    · next hcd =>
      subst hcd
      obtain rfl := hE.1 hks hks'
      rw [hc] at hc'; cases hc'
      rw [hks] at hks'; cases hks'
      cases tx with | data h1 h2 =>
      cases ty with | data h3 h4 =>
      obtain rfl := hE.1 h1 hks
      obtain rfl := hE.1 h3 hks
      rw [hks] at h1 h3; cases h1; cases h3
      simpa only [true_and] using rels_eqD hO hR (hF.2.2 _ _ _ _ hks hk) h2 h4 hrs hrs' he
    · next hcd =>
      cases he
      rw [eq_comm, decide_eq_false_iff_not]
      rintro ⟨rfl, -⟩
      exact hcd (hK _ _ _ _ _ hc hc')
  case tuple ks =>
    cases x <;> cases x' <;> try exact hx.elim
    cases y <;> cases y' <;> try exact hy.elim
    rw [hO.value_eq] at he
    simp only [canonD, Value.TupleV.injEq]
    exact rels_eqD hO hR hk tx ty hx hy he
  case mset A e =>
    cases x <;> cases x' <;> try exact hx.elim
    cases y <;> cases y' <;> try exact hy.elim
    cases tx with | mset tx _ _ =>
    cases ty with | mset ty _ _ =>
    rw [hO.value_eq] at he
    dsimp only at he
    split at he
    · next q hq =>
      have hq := set_eqD hO (hR _ hk) tx ty hx hy hq
      by_cases hqt : q = true
      · rw [dite_eq_left hqt] at he
        have he := set_eqD hO (hR _ hk) ty tx hy hx he
        rw [hqt, eq_comm, decide_eq_true_eq] at hq
        rw [he, decide_eq_decide, canonD_set_eq]
        exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
      · rw [dite_eq_right hqt] at he
        cases he
        rw [Bool.not_eq_true] at hqt
        rw [hqt, eq_comm, decide_eq_false_iff_not] at hq
        rw [eq_comm, decide_eq_false_iff_not, canonD_set_eq]
        exact fun h => hq h.1
    all_goals cases he
  case mmap A B kk w =>
    cases x <;> cases x' <;> try exact hx.elim
    cases y <;> cases y' <;> try exact hy.elim
    rename_i xs d _ _ xs' d' _ _ ys e _ _ ys' e'
    replace hx := K.looks_inf hx hk.1.2
    replace hy := K.looks_inf hy hk.1.2
    cases tx with | mmap tk tw td tA _ _ =>
    cases ty with | mmap uk uw ud _ _ _ =>
    obtain ⟨T0, hT0, hc0⟩ := (Option.any_eq_true _ _).mp hk.1.2
    have hKx := keysInf_of_erase (P := Ps) (tA T0 hT0) hc0
    have fk : ∀ {a}, Has K.kinds Cd kk a → FoV a := fun h => has_foV hE.fo h (elK_foK hk.1.1)
    have kx : ∀ a ∈ entryKeys xs, Has K.kinds Cd kk a := fun a ha =>
      let ⟨_, hm⟩ := entryKeys_mem ha; tk _ _ hm
    have ky : ∀ a ∈ entryKeys ys, Has K.kinds Cd kk a := fun a ha =>
      let ⟨_, hm⟩ := entryKeys_mem ha; uk _ _ hm
    have gx : ∀ a, Has K.kinds Cd w (mget xs d a) := fun a => by
      rcases mget_mem xs d a with h | ⟨b, h, -⟩
      · rw [h]; exact td
      · exact tw _ _ h
    have gy : ∀ a, Has K.kinds Cd w (mget ys e a) := fun a => by
      rcases mget_mem ys e a with h | ⟨b, h, -⟩
      · rw [h]; exact ud
      · exact uw _ _ h
    have lx : ∀ {a a'}, FoV a → R kk a a' → R w (mget xs d a) (mget xs' d' a') := fun fa r =>
      lookRel_get (hr _ (elK_foK hk.1.1)) (hl w) (A := .UnitType) (B := .UnitType)
        (.inr fun a h => fk (kx a h)) hx fa r
    have ly : ∀ {a a'}, FoV a → R kk a a' → R w (mget ys e a) (mget ys' e' a') := fun fa r =>
      lookRel_get (hr _ (elK_foK hk.1.1)) (hl w) (A := .UnitType) (B := .UnitType)
        (.inr fun a h => fk (ky a h)) hy fa r
    have hkk : ∀ {ks : List MapEntry}, (∀ a ∈ entryKeys ks, Has K.kinds Cd kk a) →
        ∀ k ∈ entryKeys ks,
          (∀ a ∈ entryKeys xs, O.value_eq Ps n a k = .Ok (decide (canonD a = canonD k))) ∧
          ∀ a ∈ entryKeys ys, O.value_eq Ps n a k = .Ok (decide (canonD a = canonD k)) :=
      fun h k hm => ⟨fun a ha => (eqC2_has hO hE hsE hk.1.1 (kx a ha) (h k hm)).1 n,
        fun a ha => (eqC2_has hO hE hsE hk.1.1 (ky a ha) (h k hm)).1 n⟩
    -- a key whose lookups differ
    have hne : ∀ {k}, Has K.kinds Cd kk k → k ∈ entryKeys xs ∨ k ∈ entryKeys ys →
        O.value_eq Ps n (mget xs d k) (mget ys e k) = .Ok false →
        canonD (.MapV .UnitType .UnitType xs' d') ≠ canonD (.MapV .UnitType .UnitType ys' e') := by
      intro k tk' hm h hc
      have fa := fk tk'
      have dn : ∀ {l : List MapEntry} {δ : Value}, canonD (mget l δ k) ≠ canonD δ →
          ∃ b ∈ entryKeys l, canonD b = canonD k := fun h => by
        by_contra h1; exact h (by rw [mget_none h1])
      have fin : ∀ {a'}, R kk k a' → False := fun ra =>
        of_decide_eq_false (hR _ hk.2 (gx k) (gy k) (lx fa ra) (ly fa ra) h).symm (mget_canonD hc _)
      by_cases h1 : canonD (mget xs d k) = canonD d
      · by_cases h2 : canonD (mget ys e k) = canonD e
        · exact of_decide_eq_false (hR _ hk.2 (gx k) (gy k) (hl _ _ _ _ hx.1 h1.symm)
            (hl _ _ _ _ hy.1 h2.symm) h).symm (canonD_map_get.mp hc).1
        · obtain ⟨b, hb, e⟩ := dn h2
          obtain ⟨b', rb, -⟩ := hy.2.1 b hb (by rwa [mget_congr e])
          exact fin (hl _ _ _ _ rb e)
      · obtain ⟨b, hb, e⟩ := dn h1
        obtain ⟨b', rb, -⟩ := hx.2.1 b hb (by rwa [mget_congr e])
        exact fin (hl _ _ _ _ rb e)
    have tys : ∀ {A B : Ty} {l : List MapEntry} {δ : Value},
        canonD (.MapV A B l δ) = canonD (.MapV .UnitType .UnitType l δ) :=
      canonD_map_get.mpr ⟨rfl, fun _ _ => rfl⟩
    rw [tys, tys (l := ys')]
    rw [hO.value_eq] at he
    dsimp only at he
    split at he
    · next q hq =>
      have hq' := hR _ hk.2 td ud hx.1 hy.1 hq
      by_cases hqt : q = true
      · subst hqt
        rw [dite_eq_left rfl] at he
        rw [eq_comm, decide_eq_true_eq] at hq'
        split at he
        · next b hb =>
          obtain ⟨i1, i2⟩ := same_entries_inv hO (hkk kx) hb
          by_cases hbt : b = true
          · rw [dite_eq_left hbt] at he
            obtain ⟨j1, j2⟩ := same_entries_inv hO (hkk ky) he
            cases r with
            | false =>
              obtain ⟨k, hm, h⟩ := j2 rfl
              rw [eq_comm, decide_eq_false_iff_not]; exact hne (ky k hm) (.inr hm) h
            | true =>
              rw [eq_comm, decide_eq_true_eq]
              refine canonD_map_get.mpr ⟨hq', fun a' ha' => ?_⟩
              obtain ⟨a, fa, ra⟩ : ∃ a, FoV a ∧ R kk a a' := by
                rcases ha' with h | h
                · obtain ⟨a, fa, ra, -⟩ := hx.2.2.1 a' h; exact ⟨a, fa, ra⟩
                · obtain ⟨a, fa, ra, -⟩ := hy.2.2.1 a' h; exact ⟨a, fa, ra⟩
              have h : O.value_eq Ps n (mget xs d a) (mget ys e a) = .Ok true := by
                by_cases h1 : ∃ k ∈ entryKeys xs, canonD k = canonD a
                · obtain ⟨k, hm, e⟩ := h1
                  rw [← mget_congr e, ← mget_congr e]; exact i1 hbt k hm
                by_cases h2 : ∃ k ∈ entryKeys ys, canonD k = canonD a
                · obtain ⟨k, hm, e⟩ := h2
                  rw [← mget_congr e, ← mget_congr e]; exact j1 rfl k hm
                rw [mget_none h1, mget_none h2]; exact hq
              exact of_decide_eq_true (hR _ hk.2 (gx a) (gy a) (lx fa ra) (ly fa ra) h).symm
          · rw [dite_eq_right hbt] at he
            cases he
            obtain ⟨k, hm, h⟩ := i2 (by simpa using hbt)
            rw [eq_comm, decide_eq_false_iff_not]; exact hne (kx k hm) (.inl hm) h
        all_goals cases he
      · rw [dite_eq_right hqt, keys_cover_keysInf hKx] at he
        dsimp only at he
        rw [dite_eq_right Bool.false_ne_true] at he
        cases he
        rw [Bool.not_eq_true] at hqt
        rw [hqt, eq_comm, decide_eq_false_iff_not] at hq'
        rw [eq_comm, decide_eq_false_iff_not]
        exact fun h => hq' (canonD_map_get.mp h).1
    all_goals cases he
  all_goals exact h0 rfl

theorem vkn_eqD (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hs : NoOwnEq F K.kinds Ps) :
    ∀ (n : Nat) (k : LK), clK E F k = true → EqD O Ps K.kinds Cd k (VKn K C CT n k)
  | 0, _, _ => fun _ _ h => h.elim
  | n + 1, _, hk => vkF_eqD hO hK hE hF hs (vkn_eqD hO hK hE hF hs n) (vkn_leftD n)
      (vkn_keepsD hK hE.fo n) hk

/-- Where the semantics compares two values of a kind of `clK`, the answer is whether what they are
lowered to have the same normal form. -/
theorem cl_eq (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hs : NoOwnEq F K.kinds Ps) {k : LK}
    (hk : clK E F k = true) {n : Int} {x x' y y' : Value} {r : Bool}
    (hx : VH K.kinds Cd K C k x x' CT) (hy : VH K.kinds Cd K C k y y' CT)
    (h : O.value_eq Ps n x y = .Ok r) : r = decide (canonD x' = canonD y') := by
  obtain ⟨m, h1⟩ := vk_iff_vkw.mp hx.2
  obtain ⟨m', h2⟩ := vk_iff_vkw.mp hy.2
  exact vkn_eqD hO hK hE hF hs (max m m') k hk hx.1 hy.1 (vkn_le (Nat.le_max_left _ _) h1)
    (vkn_le (Nat.le_max_right _ _) h2) h

end Own

/-! ## Operations on sets -/

/-- What the operations on sets need of the relation of the elements to what they are lowered to:
where the semantics compares two elements, the lowered program gives the same answer (`eq`), it
compares all of what they are lowered to (`low`), an element is lowered to all that is equal to what
it is lowered to (`right`), and that has no closure (`clo`). -/
structure ElRel (O : Oracle) (Ps P : Program) (R : Value → Value → Prop) : Prop where
  eq : ∀ {n : Int} {x x' y y' r}, R x x' → R y y' → O.value_eq Ps n x y = .Ok r →
    r = decide (canonD x' = canonD y')
  low : ∀ {x x' y y'}, R x x' → R y y' → EqC O P x' y'
  right : ∀ {x x' y y'}, R x x' → R y y' → canonD x' = canonD y' → R x y'
  clo : ∀ {x x'}, R x x' → contains_function x' = false

namespace Own

/-- Values of a kind of `clK` and what they are lowered to. -/
theorem cl_elRel (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hs : NoOwnEq F K.kinds Ps)
    (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {k : LK} (hk : clK E F k = true) :
    ElRel O Ps P fun x x' => VH K.kinds Cd K C k x x' CT where
  eq hx hy h := cl_eq hO hK hE hF hs hk hx hy h
  low hx hy := (eqC2_cl hO hK hF hne hP hk hx.2 hy.2).1
  right hx hy h := cl_right hK hE hF hk hx hy h
  clo hx := foV_noClo (cl_foV hF hk hx.2)

end Own

variable {R : Value → Value → Prop} {fuel : Int}

/-- Whether an element is in a set, and whether what it is lowered to is in what the set is lowered
to. -/
theorem ElRel.contains (hO : O.Sound) (hR : ElRel O Ps P R) {v v' : Value} (hv : R v v')
    {xs xs' : List Value} (hx : Pm R xs xs') {b : Bool} (h : O.set_contains Ps fuel xs v = .Ok b) :
    O.set_contains P fuel xs' v' = .Ok b := by
  rw [set_contains_c hO.toSoundRest fun x' hx' => let ⟨_, _, r⟩ := hx.2 x' hx'; hR.low r hv fuel]
  obtain ⟨h1, h2⟩ := contains_inv hO.toSoundRest h
  congr 1
  cases b with
  | true =>
    obtain ⟨x, hm, e⟩ := h1 rfl
    obtain ⟨x', hm', r⟩ := hx.1 x hm
    exact decide_eq_true ⟨x', hm', of_decide_eq_true (hR.eq r hv e).symm⟩
  | false =>
    refine decide_eq_false ?_
    rintro ⟨x', hm', e⟩
    obtain ⟨x, hm, r⟩ := hx.2 x' hm'
    exact of_decide_eq_false (hR.eq r hv (h2 rfl x hm)).symm e

/-- The inclusion of sets, and of what they are lowered to. -/
theorem ElRel.subset (hO : O.Sound) (hR : ElRel O Ps P R) {xs xs' ys ys' : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys') {b : Bool} (h : O.subset Ps fuel xs ys = .Ok b) :
    O.subset P fuel xs' ys' = .Ok b := by
  rw [subset_of_ok hO.toSoundRest fun x' hx' => ⟨_, set_contains_c hO.toSoundRest fun y' hy' =>
    let ⟨_, _, r⟩ := hy.2 y' hy'; let ⟨_, _, r'⟩ := hx.2 x' hx'; hR.low r r' fuel⟩]
  congr 1
  rcases subset_cases hO.toSoundRest h with ⟨rfl, hc⟩ | ⟨rfl, x, hm, hc⟩
  · refine decide_eq_true fun x' hm' => ?_
    obtain ⟨x, hm, r⟩ := hx.2 x' hm'
    exact hR.contains hO r hy (hc x hm)
  · obtain ⟨x', hm', r⟩ := hx.1 x hm
    refine decide_eq_false fun h' => ?_
    have := (h' x' hm').symm.trans (hR.contains hO r hy hc)
    simp at this

/-- Sets of values related member by member, whatever the order in which they are built. -/
theorem ElRel.setOf (hR : ElRel O Ps P R) {L L' zs zs' : List Value} {n m : Int} (hL : Pm R L L')
    (h1 : SetOf O Ps n zs L) (h2 : SetOf O P m zs' L') : Pm R zs zs' := by
  refine ⟨fun z hz => ?_, fun z' hz' => ?_⟩
  · obtain ⟨p', hp', r⟩ := hL.1 z (h1.1 z hz)
    rcases h2.2 p' hp' with hp | ⟨z', hz', he⟩
    · exact ⟨p', hp, r⟩
    · obtain ⟨y, hy, ry⟩ := hL.2 z' (h2.1 z' hz')
      rw [hR.low ry r m, Result.Ok.injEq, decide_eq_true_eq] at he
      exact ⟨z', hz', hR.right r ry he.symm⟩
  · obtain ⟨y, hy, ry⟩ := hL.2 z' (h2.1 z' hz')
    rcases h1.2 y hy with hy' | ⟨z, hz, he⟩
    · exact ⟨y, hy', ry⟩
    · obtain ⟨w', -, r⟩ := hL.1 z (h1.1 z hz)
      exact ⟨z, hz, hR.right r ry (of_decide_eq_true (hR.eq r ry he).symm)⟩

/-- The lowered program compares any values that values of the input are lowered to. -/
theorem ElRel.eqOk (hR : ElRel O Ps P R) {L L' : List Value} (hL : ∀ x' ∈ L', ∃ x ∈ L, R x x') :
    ∀ a ∈ L', ∀ b ∈ L', ∃ r, O.value_eq P fuel a b = .Ok r := fun a ha b hb =>
  let ⟨_, _, ra⟩ := hL a ha
  let ⟨_, _, rb⟩ := hL b hb
  ⟨_, hR.low ra rb fuel⟩

/-- Adding elements to a set, and what they are lowered to to what the set is lowered to. -/
theorem ElRel.insert_all (hO : O.Sound) (hR : ElRel O Ps P R) {xs xs' vs vs' zs : List Value}
    (hx : Pm R xs xs') (hv : Pm R vs vs') (h : set_insert_all O Ps fuel xs vs = .Ok zs) :
    ∃ zs', set_insert_all O P fuel xs' vs' = .Ok zs' ∧ Pm R zs zs' := by
  have hL := pm_append hx hv
  obtain ⟨zs', hzs'⟩ := insert_all_ok hO (hR.eqOk hL.2) (xs := xs') (vs := vs')
    (fun v hm => List.mem_append.mpr (.inr hm)) (fun x hm => List.mem_append.mpr (.inl hm))
  exact ⟨zs', hzs', hR.setOf hL (insert_all_setOf hO h).2 (insert_all_setOf hO hzs').2⟩

theorem set_insert_all_one {Q : Program} {xs : List Value} {v : Value} :
    set_insert_all O Q fuel xs [v] = set_insert O Q fuel xs v := by
  rw [set_insert_all]
  cases set_insert O Q fuel xs v <;> simp [set_insert_all]

/-- Adding an element to a set, and what it is lowered to to what the set is lowered to. -/
theorem ElRel.insert (hO : O.Sound) (hR : ElRel O Ps P R) {xs xs' zs : List Value} {v v' : Value}
    (hx : Pm R xs xs') (hv : R v v') (h : set_insert O Ps fuel xs v = .Ok zs) :
    ∃ zs', set_insert O P fuel xs' v' = .Ok zs' ∧ Pm R zs zs' := by
  rw [← set_insert_all_one] at h
  simpa only [set_insert_all_one] using hR.insert_all hO hx (pm_cons hv (xs := []) (xs' := []) ⟨by simp, by simp⟩) h

/-- Keeping the elements of a set that are, or are not, in another, and those of what they are
lowered to. -/
theorem ElRel.filter (hO : O.Sound) (hR : ElRel O Ps P R) {keep : Bool}
    {xs xs' ys ys' zs : List Value} (hx : Pm R xs xs') (hy : Pm R ys ys')
    (h : set_filter O Ps fuel xs ys keep = .Ok zs) :
    ∃ zs', set_filter O P fuel xs' ys' keep = .Ok zs' ∧ Pm R zs zs' := by
  obtain ⟨hok, rfl⟩ := (set_filter_iff (O := O)).mp h
  have hok' : ∀ x' ∈ xs', ∃ b, O.set_contains P fuel ys' x' = .Ok b := fun x' hm' =>
    let ⟨x, hm, r⟩ := hx.2 x' hm'
    let ⟨b, hb⟩ := hok x hm
    ⟨b, hR.contains hO r hy hb⟩
  refine ⟨_, (set_filter_iff (O := O)).mpr ⟨hok', rfl⟩, fun x hm => ?_, fun x' hm' => ?_⟩
  · obtain ⟨hm, hk⟩ := List.mem_filter.mp hm
    obtain ⟨x', hm', r⟩ := hx.1 x hm
    exact ⟨x', List.mem_filter.mpr ⟨hm', decide_eq_true
      (hR.contains hO r hy (of_decide_eq_true hk))⟩, r⟩
  · obtain ⟨hm', hk⟩ := List.mem_filter.mp hm'
    obtain ⟨x, hm, r⟩ := hx.2 x' hm'
    obtain ⟨b, hb⟩ := hok x hm
    have := hR.contains hO r hy hb
    rw [of_decide_eq_true hk] at this; cases this
    exact ⟨x, List.mem_filter.mpr ⟨hm, decide_eq_true hb⟩, r⟩

end

end Inox.Lowered
