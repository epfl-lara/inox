/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CanonK
import all Inox.Semantics

@[expose] public section


/-!
# The values of a normal form that a value is lowered to

What a value is lowered to is known up to the equality of the semantics only: where the value `x` is
lowered to `a`, and `b` has the normal form of `a`, then `x` is lowered to `b` without the entries of
its maps that no lookup needs (`vk_nrm`), which has the normal form of `b` (`canonD_nrm`). The entries
have to go, as the key of an entry whose value is the default may be one that no value is lowered to.
This holds at every kind.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Classical

/-- The entries `es` with the default `d` as the lookups of their keys find them: each key that finds
another value than the default, with this value. -/
noncomputable def nrmEs (es : List MapEntry) (d : Value) : List MapEntry :=
  ((entryKeys es).filter fun a => decide (canonD (mget es d a) ≠ canonD d)).map
    fun a => .MapEntry a (mget es d a)

mutual
/-- The value `v` without the entries of its maps that no lookup needs (`nrmEs`). -/
noncomputable def nrm : Value → Value
  | .TupleV xs => .TupleV (nrms xs)
  | .ADTV c tps xs => .ADTV c tps (nrms xs)
  | .SetV A xs => .SetV A (nrms xs)
  | .MapV A B es d => .MapV A B (nrmEs (nrmE es) (nrm d)) (nrm d)
  | v => v
/-- `nrm` of each value. -/
noncomputable def nrms : List Value → List Value
  | [] => []
  | v :: vs => nrm v :: nrms vs
/-- `nrm` of the key and of the value of each entry. -/
noncomputable def nrmE : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry a b :: es => .MapEntry (nrm a) (nrm b) :: nrmE es
end

theorem nrms_eq_map : ∀ xs : List Value, nrms xs = xs.map nrm
  | [] => rfl
  | _ :: xs => by simp [nrms, nrms_eq_map xs]

theorem mem_nrmEs {a b d : Value} {es : List MapEntry} : MapEntry.MapEntry a b ∈ nrmEs es d ↔
    a ∈ entryKeys es ∧ canonD (mget es d a) ≠ canonD d ∧ b = mget es d a := by
  simp only [nrmEs, List.mem_map, List.mem_filter, decide_eq_true_eq, MapEntry.MapEntry.injEq]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, rfl⟩; exact ⟨a, ⟨h1, h2⟩, rfl, rfl⟩

/-- The entries of `nrmEs` find what the entries find, up to the normal form. -/
theorem mget_nrmEs (es : List MapEntry) (d a : Value) :
    canonD (mget (nrmEs es d) d a) = canonD (mget es d a) := by
  rcases mget_mem (nrmEs es d) d a with h | ⟨b, hm, hb⟩
  · rw [h]
    by_contra hn
    obtain ⟨b, hbm, hb⟩ : ∃ b ∈ entryKeys es, canonD b = canonD a := by
      by_contra h1; exact hn (by rw [mget_none h1])
    have hm : MapEntry.MapEntry b (mget es d b) ∈ nrmEs es d :=
      mem_nrmEs.mpr ⟨hbm, by rw [mget_congr hb]; exact fun h => hn h.symm, rfl⟩
    -- the first entry of the key is found
    cases hc : keyCls (canonD a) (nrmEs es d) with
    | nil =>
      have := mem_keyCls.mpr ⟨hm, hb⟩
      rw [hc] at this; cases this
    | cons e l =>
      obtain ⟨b', w⟩ := e
      have hm' := mem_keyCls.mp (hc ▸ List.mem_cons_self : MapEntry.MapEntry b' w ∈
        keyCls (canonD a) (nrmEs es d))
      obtain ⟨-, h2, rfl⟩ := mem_nrmEs.mp hm'.1
      have : mget (nrmEs es d) d a = mget es d b' := by simp [mget, hc, clsVal, entryVal]
      exact h2 (by rw [← this, h])
  · obtain ⟨-, -, he⟩ := mem_nrmEs.mp hm
    rw [he, mget_congr hb]

/-- What the entries of `nrmE` find is `nrm` of what the entries find, where `nrm` keeps the normal
forms of the keys. -/
theorem mget_nrmE {d a : Value} : ∀ {es : List MapEntry}, (∀ k ∈ entryKeys es, canonD (nrm k) = canonD k) →
    mget (nrmE es) (nrm d) a = nrm (mget es d a) := by
  suffices h : ∀ {es : List MapEntry}, (∀ k ∈ entryKeys es, canonD (nrm k) = canonD k) →
      keyCls (canonD a) (nrmE es) = nrmE (keyCls (canonD a) es) by
    intro es hk
    rw [mget, mget, h hk]
    cases keyCls (canonD a) es with
    | nil => rfl
    | cons e _ => cases e; rfl
  intro es
  induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    obtain ⟨k, b⟩ := e
    intro hk
    have h1 := hk k (by simp [map_keys])
    have h2 := ih fun k' h' => hk k' (by simp only [map_keys, List.mem_cons]; exact .inr h')
    have e1 : ∀ k b, entryKey (.MapEntry k b) = k := fun _ _ => rfl
    simp only [keyCls] at h2 ⊢
    by_cases hb : canonD k = canonD a
    · simp only [nrmE, List.filter_cons, e1, h1, hb, decide_true, ↓reduceIte, h2]
    · simp only [nrmE, List.filter_cons, e1, h1, hb, decide_false, Bool.false_eq_true,
        ↓reduceIte, h2]

theorem entryKeys_nrmE : ∀ es : List MapEntry, entryKeys (nrmE es) = nrms (entryKeys es)
  | [] => rfl
  | .MapEntry a _ :: es => congrArg (nrm a :: ·) (entryKeys_nrmE es)

mutual
/-- `nrm` keeps the normal form. -/
theorem canonD_nrm : ∀ v : Value, canonD (nrm v) = canonD v
  | .TupleV xs => by simp only [nrm, canonD, canonDs_nrms xs]
  | .ADTV _ _ xs => by simp only [nrm, canonD, canonDs_nrms xs]
  | .SetV _ xs => by simp only [nrm, canonD, canonDs_nrms xs]
  | .MapV A B es d => by
    have hk := canonD_nrmK es
    rw [nrm]
    refine canonD_map_get.mpr ⟨canonD_nrm d, fun a _ => ?_⟩
    rw [mget_nrmEs, mget_nrmE hk]
    rcases mget_mem es d a with h | ⟨b, hm, -⟩
    · rw [h]; exact canonD_nrm d
    · exact canonD_nrmV es _ _ hm
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ | .ClosureV _ _ _ | .BagV _ _ | .PropV _ _ => by simp only [nrm]
theorem canonDs_nrms : ∀ xs : List Value, canonDs (nrms xs) = canonDs xs
  | [] => rfl
  | x :: xs => by simp only [nrms, canonDs, canonD_nrm x, canonDs_nrms xs]
theorem canonD_nrmK : ∀ es : List MapEntry, ∀ k ∈ entryKeys es, canonD (nrm k) = canonD k
  | [], _, h => by simp [map_keys] at h
  | .MapEntry a _ :: es, k, h => by
    rcases List.mem_cons.mp (by simpa only [map_keys] using h) with h | h
    · rw [h]; exact canonD_nrm a
    · exact canonD_nrmK es k h
theorem canonD_nrmV : ∀ es : List MapEntry, ∀ a b, MapEntry.MapEntry a b ∈ es →
    canonD (nrm b) = canonD b
  | [], _, _, h => by cases h
  | .MapEntry a0 b0 :: es, a, b, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [(MapEntry.MapEntry.inj h).2]; exact canonD_nrm b0
    · exact canonD_nrmV es a b h
end

/-! ## The key types of the maps of lowered values

`VK` says of a lowered map that its key type is one that `K` lowers the stored key type of its kind to
(`CMap.KeyTag`). The normal form doesn't keep key types, so a value of the normal form of a lowered
value is only lowered to where its own maps have such key types: `KeysK`, which holds where all of
them are `countless` (`AllKeysC`). -/

mutual
/-- All the maps of the value have a `countless` type of keys. -/
def AllKeysC : Value → Prop
  | .MapV A _ es d => countless (erase A) = true ∧ AllKeysCE es ∧ AllKeysC d
  | .TupleV vs | .ADTV _ _ vs | .SetV _ vs => AllKeysCl vs
  | _ => True
/-- `AllKeysC` of each value. -/
def AllKeysCl : List Value → Prop
  | [] => True
  | v :: vs => AllKeysC v ∧ AllKeysCl vs
/-- `AllKeysC` of the keys and the values of each entry. -/
def AllKeysCE : List MapEntry → Prop
  | [] => True
  | .MapEntry a b :: es => AllKeysC a ∧ AllKeysC b ∧ AllKeysCE es
end

mutual
/-- The maps of the value `v` of the kind `k` have the key types of `CMap.KeyTag`: at maps of a kind,
by the stored key type of the kind, at the fields of constructions of a datatype, by the kinds of the
fields of each constructor that is lowered to theirs, and at any kind, `countless` key types. -/
def KeysK (K : CMap) : LK → Value → Prop
  | .mmap A _ k w, .MapV A' _ es d => K.KeyTag A A' ∧ KeysKE K k w es ∧ KeysK K w d
  | .tuple ks, .TupleV vs => KeysKs K ks vs
  | .tupd _ ks, .ADTV _ _ vs => KeysKs K ks vs
  | .mset _ e, .SetV _ vs => KeysKl K e vs
  | .data s, .ADTV c' _ vs =>
    ∀ c tps ks, K c tps = some c' → K.kinds c tps = some (s, ks) → KeysKs K ks vs
  | .any, v => AllKeysC v
  | _, _ => True
/-- `KeysK` of each value, at the kind at its position. -/
def KeysKs (K : CMap) : List LK → List Value → Prop
  | k :: ks, v :: vs => KeysK K k v ∧ KeysKs K ks vs
  | _, _ => True
/-- `KeysK` of each value, at the kind `e`. -/
def KeysKl (K : CMap) (e : LK) : List Value → Prop
  | [] => True
  | v :: vs => KeysK K e v ∧ KeysKl K e vs
/-- `KeysK` of the keys of the entries at `k` and of their values at `w`. -/
def KeysKE (K : CMap) (k w : LK) : List MapEntry → Prop
  | [] => True
  | .MapEntry a b :: es => KeysK K k a ∧ KeysK K w b ∧ KeysKE K k w es
end

theorem allKeysCl_iff : ∀ {vs : List Value}, AllKeysCl vs ↔ ∀ v ∈ vs, AllKeysC v
  | [] => by simp [AllKeysCl]
  | v :: vs => by simp [AllKeysCl, allKeysCl_iff (vs := vs)]

theorem keysKl_iff {K : CMap} {e : LK} : ∀ {vs : List Value}, KeysKl K e vs ↔ ∀ v ∈ vs, KeysK K e v
  | [] => by simp [KeysKl]
  | v :: vs => by simp [KeysKl, keysKl_iff (vs := vs)]

theorem keysKE_iff {K : CMap} {k w : LK} : ∀ {es : List MapEntry},
    KeysKE K k w es ↔ ∀ a b, MapEntry.MapEntry a b ∈ es → KeysK K k a ∧ KeysK K w b
  | [] => by simp [KeysKE]
  | .MapEntry a b :: es => by
    simp only [KeysKE, keysKE_iff (es := es), List.mem_cons, MapEntry.MapEntry.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩ x y (⟨rfl, rfl⟩ | h)
      · exact ⟨h1, h2⟩
      · exact h3 x y h
    · intro h
      exact ⟨(h a b (.inl ⟨rfl, rfl⟩)).1, (h a b (.inl ⟨rfl, rfl⟩)).2, fun x y hm => h x y (.inr hm)⟩

mutual
/-- A value whose maps all have `countless` key types has the key types of every kind. -/
theorem keysK_allKeysC {K : CMap} : ∀ (k : LK) (v : Value), AllKeysC v → KeysK K k v
  | k, v, h => by
    cases k <;> cases v <;> simp only [KeysK, AllKeysC] at h ⊢
    all_goals first
      | trivial
      | exact keysKs_allKeysC _ _ h
      | exact keysKl_allKeysC _ _ h
      | exact fun _ _ _ _ _ => keysKs_allKeysC _ _ h
      | exact ⟨K.keyTag_countless _ h.1, keysKE_allKeysC _ _ _ h.2.1, keysK_allKeysC _ _ h.2.2⟩
theorem keysKs_allKeysC {K : CMap} : ∀ (ks : List LK) (vs : List Value), AllKeysCl vs → KeysKs K ks vs
  | k :: ks, v :: vs, h => ⟨keysK_allKeysC k v h.1, keysKs_allKeysC ks vs h.2⟩
  | [], _, _ => by simp [KeysKs]
  | _ :: _, [], _ => by simp [KeysKs]
theorem keysKl_allKeysC {K : CMap} (e : LK) : ∀ (vs : List Value), AllKeysCl vs → KeysKl K e vs
  | [], _ => trivial
  | v :: vs, h => by simp only [KeysKl]; exact ⟨keysK_allKeysC e v h.1, keysKl_allKeysC e vs h.2⟩
theorem keysKE_allKeysC {K : CMap} (k w : LK) : ∀ (es : List MapEntry), AllKeysCE es → KeysKE K k w es
  | [], _ => trivial
  | .MapEntry a b :: es, h => by
    simp only [KeysKE]; exact ⟨keysK_allKeysC k a h.1, keysK_allKeysC w b h.2.1, keysKE_allKeysC k w es h.2.2⟩
end

/-- What `R` relates to a value, it relates to `nrm` of each value of the same normal form of which
`Q` holds. -/
def RightN (Q : Value → Prop) (R : Value → Value → Prop) : Prop :=
  ∀ x a b, R x a → canonD a = canonD b → Q b → R x (nrm b)

theorem set_rightN {Q : Value → Prop} {R : Value → Value → Prop} (hR : RightN Q R) {A B : Ty}
    {xs as bs : List Value} (h : Pm R xs as) (he : canonD (.SetV A as) = canonD (.SetV B bs))
    (hq : ∀ b ∈ bs, Q b) : Pm R xs (nrms bs) := by
  obtain ⟨h1, h2⟩ := canonD_set_eq.mp he
  rw [nrms_eq_map]
  refine ⟨fun x hx => ?_, fun b' hb => ?_⟩
  · obtain ⟨a, ha, r⟩ := h.1 x hx
    obtain ⟨b, hb, e⟩ := h1 a ha
    exact ⟨_, List.mem_map_of_mem hb, hR _ _ _ r e.symm (hq b hb)⟩
  · obtain ⟨b, hb2, rfl⟩ := List.mem_map.mp hb
    obtain ⟨a, ha, e⟩ := h2 b hb2
    obtain ⟨x, hx, r⟩ := h.2 a ha
    exact ⟨x, hx, hR _ _ _ r e (hq b hb2)⟩

theorem map_rightN {Qk Qw : Value → Prop} {Rk Rw : Value → Value → Prop} (hk : RightN Qk Rk)
    (hw : RightN Qw Rw) {A B A' B' : Ty} {xs as bs : List MapEntry} {d da db : Value}
    (h : LookRel Rk Rw xs d as da) (he : canonD (.MapV A B as da) = canonD (.MapV A' B' bs db))
    (qe : ∀ a b, MapEntry.MapEntry a b ∈ bs → Qk a ∧ Qw b) (qd : Qw db) :
    LookRel Rk Rw xs d (nrmEs (nrmE bs) (nrm db)) (nrm db) := by
  have hd := (canonD_map_get.mp he).1
  have hK := canonD_nrmK bs
  have qm : ∀ a, Qw (mget bs db a) := fun a => by
    rcases mget_mem bs db a with h | ⟨k, h, hb⟩
    · rw [h]; exact qd
    · exact (qe _ _ h).2
  -- what a key finds among the entries is `nrm` of a value of the normal form of what it finds in `as`
  have hF : ∀ a, ∃ u, mget (nrmE bs) (nrm db) a = nrm u ∧ canonD (mget as da a) = canonD u ∧ Qw u :=
    fun a => ⟨_, mget_nrmE hK, mget_canonD he a, qm a⟩
  have hY : ∀ a, ∃ u, mget (nrmEs (nrmE bs) (nrm db)) (nrm db) a = nrm u ∧
      canonD (mget as da a) = canonD u ∧ Qw u := fun a => by
    obtain ⟨u, h1, h2, h3⟩ := hF a
    rcases mget_mem (nrmEs (nrmE bs) (nrm db)) (nrm db) a with h | ⟨b, hm, hb⟩
    · have := mget_nrmEs (nrmE bs) (nrm db) a
      rw [h, h1, canonD_nrm, canonD_nrm] at this
      exact ⟨db, h, h2.trans this.symm, qd⟩
    · obtain ⟨-, -, hb'⟩ := mem_nrmEs.mp hm
      exact ⟨u, by rw [hb', mget_congr hb, h1], h2, h3⟩
  have hC : ∀ {a' b'}, MapEntry.MapEntry a' b' ∈ nrmEs (nrmE bs) (nrm db) →
      ∃ a, FoV a ∧ Rk a a' ∧ Rw (mget xs d a) b' ∧
        Rw (mget xs d a) (mget (nrmEs (nrmE bs) (nrm db)) (nrm db) a') := by
    intro a' b' hm
    obtain ⟨hk', hn, rfl⟩ := mem_nrmEs.mp hm
    rw [entryKeys_nrmE, nrms_eq_map] at hk'
    obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨v, hv⟩ := entryKeys_mem hkm
    obtain ⟨u, h1, h2, q1⟩ := hF (nrm k)
    obtain ⟨u', h1', h2', q2⟩ := hY (nrm k)
    rw [mget_congr (canonD_nrm k)] at h2 h2'
    obtain ⟨c, hc, e⟩ : ∃ c ∈ entryKeys as, canonD c = canonD k := by
      by_contra h0
      rw [mget_none h0] at h2
      exact hn (by rw [h1, canonD_nrm, canonD_nrm, ← h2, hd])
    obtain ⟨a, fa, r1, r2⟩ := h.2.2.1 c hc
    rw [mget_congr e] at r2
    exact ⟨a, fa, hk _ _ _ r1 e (qe _ _ hv).1, by rw [h1]; exact hw _ _ _ r2 h2 q1,
      by rw [h1']; exact hw _ _ _ r2 h2' q2⟩
  refine ⟨hw _ _ _ h.1 hd qd, fun a ha hn => ?_, fun a' ha => ?_, fun a' b' hm => ?_⟩
  · -- the key of the lowered map that the lookup goes to stays as it is
    obtain ⟨a', r1, r2⟩ := h.2.1 a ha hn
    obtain ⟨u, h1, h2, q⟩ := hY a'
    exact ⟨a', r1, by rw [h1]; exact hw _ _ _ r2 h2 q⟩
  · obtain ⟨b', hm⟩ := entryKeys_mem ha
    obtain ⟨a, fa, r1, -, r2⟩ := hC hm
    exact ⟨a, fa, r1, r2⟩
  · obtain ⟨a, -, -, r, -⟩ := hC hm
    exact ⟨_, r⟩

theorem nrm_prim {v : Value} (h : IsPrim v = true) : nrm v = v := by
  cases v <;> simp_all [IsPrim, nrm]

theorem tab_rightN {Qw : Value → Prop} {Rk Rw : Value → Value → Prop} (hw : RightN Qw Rw)
    {A B A' B' : Ty} {L X : List Value} (hL : ∀ a ∈ L, IsPrim a = true)
    (hX : ∀ a ∈ X, IsPrim a = true) {xs as bs : List MapEntry} {d da db : Value} (h : TabRel Rk Rw L X xs d as da)
    (he : canonD (.MapV A B as da) = canonD (.MapV A' B' bs db))
    (qe : ∀ a b, MapEntry.MapEntry a b ∈ bs → Qw b) (qd : Qw db) :
    TabRel Rk Rw L X xs d (nrmEs (nrmE bs) (nrm db)) (nrm db) := by
  have hK := canonD_nrmK bs
  have qm : ∀ a, Qw (mget bs db a) := fun a => by
    rcases mget_mem bs db a with h | ⟨k, h, hb⟩
    · rw [h]; exact qd
    · exact qe _ _ h
  have hY : ∀ a, ∃ u, mget (nrmEs (nrmE bs) (nrm db)) (nrm db) a = nrm u ∧
      canonD (mget as da a) = canonD u ∧ Qw u := fun a => by
    have h1 := mget_nrmE (d := db) (a := a) hK
    rcases mget_mem (nrmEs (nrmE bs) (nrm db)) (nrm db) a with h | ⟨b, hm, hb⟩
    · have := mget_nrmEs (nrmE bs) (nrm db) a
      rw [h, h1, canonD_nrm, canonD_nrm] at this
      exact ⟨db, h, (mget_canonD he a).trans this.symm, qd⟩
    · obtain ⟨-, -, hb'⟩ := mem_nrmEs.mp hm
      exact ⟨_, by rw [hb', mget_congr hb, h1], mget_canonD he a, qm a⟩
  have hd := (canonD_map_get.mp he).1
  rw [tabRel_iff hL] at h ⊢
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, fun a' ha => ?_,
    (let ⟨u, r⟩ := h.2.2.2.1; ⟨u, hw _ _ _ r hd qd⟩),
    fun a' b' hm => ?_⟩
  · obtain ⟨a, fa, r1, r2⟩ := h.1 a' ha
    obtain ⟨u, h1, h2, q⟩ := hY a'
    exact ⟨a, fa, r1, by rw [h1]; exact hw _ _ _ r2 h2 q⟩
  · obtain ⟨a', hm, r1, r2⟩ := h.2.1 a ha hn
    obtain ⟨u, h1, h2, q⟩ := hY a'
    exact ⟨a', hm, r1, by rw [h1]; exact hw _ _ _ r2 h2 q⟩
  rotate_left
  · -- the values of the entries that stay are normal forms of those of `bs`
    obtain ⟨-, -, rfl⟩ := mem_nrmEs.mp hm
    obtain ⟨x, hx⟩ : ∃ x, Rw x (mget as da a') := by
      rcases mget_mem as da a' with e | ⟨c, hc, -⟩
      · rw [e]; exact h.2.2.2.1
      · exact h.2.2.2.2 _ _ hc
    exact ⟨x, by rw [mget_nrmE hK]; exact hw _ _ _ hx (mget_canonD he a') (qm a')⟩
  · -- the keys that stay are those of `bs` that find other values than the default, which are keys
    -- of `as`, among `L`
    obtain ⟨b', hm⟩ := entryKeys_mem ha
    obtain ⟨hk', hn, rfl⟩ := mem_nrmEs.mp hm
    rw [entryKeys_nrmE, nrms_eq_map] at hk'
    obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hk'
    have h1 := mget_nrmE (d := db) (a := nrm k) hK
    have h2 := mget_canonD he k
    obtain ⟨c, hc, e⟩ : ∃ c ∈ entryKeys as, canonD c = canonD k := by
      by_contra h0
      rw [mget_none h0] at h2
      exact hn (by
        rw [h1, canonD_nrm, canonD_nrm]
        rw [mget_congr (canonD_nrm k), ← h2, hd])
    have hcp : IsPrim c = true := (h.2.2.1 c hc).elim (hL c) (hX c)
    have hk : k = c := prim_of_canonD hcp (by rw [← e, canonD_prim hcp])
    subst hk
    rw [nrm_prim hcp]; exact h.2.2.1 _ hc

theorem mapLooks_rightN {Qk Qw : Value → Prop} {Rk Rw : Value → Value → Prop} (hk : RightN Qk Rk)
    (hw : RightN Qw Rw) {A B A' B' : Ty} {T : Option Ty} {k : LK} {xs as bs : List MapEntry}
    {d da db : Value} (h : MapLooks Rk Rw T k xs d as da)
    (he : canonD (.MapV A B as da) = canonD (.MapV A' B' bs db))
    (qe : ∀ a b, MapEntry.MapEntry a b ∈ bs → Qk a ∧ Qw b) (qd : Qw db) :
    MapLooks Rk Rw T k xs d (nrmEs (nrmE bs) (nrm db)) (nrm db) := by
  cases hL : tabAt T k
  · rw [mapLooks_none hL] at h ⊢; exact map_rightN hk hw h he qe qd
  · rw [mapLooks_some hL] at h ⊢
    exact tab_rightN hw (fun _ => tabAt_prim hL) (fun _ => LK.tabExtra_prim) h he (fun a b hm => (qe a b hm).2) qd

variable {K : CMap} {C : Codes} {CT : DCodes}

namespace Own

theorem rels_rightN {R : LK → Value → Value → Prop} (hR : ∀ k, RightN (KeysK K k) (R k)) :
    ∀ {ks : List LK} {xs as bs : List Value}, Rels R ks xs as → canonDs as = canonDs bs →
      KeysKs K ks bs → Rels R ks xs (nrms bs)
  | [], [], [], bs, _, h, _ => by cases bs <;> simp [canonDs] at h; trivial
  | k :: ks, x :: xs, a :: as, bs, hs, h, q => by
    cases bs with
    | nil => simp [canonDs] at h
    | cons b bs =>
      simp only [canonDs, List.cons.injEq] at h
      exact ⟨hR k _ _ _ hs.1 h.1 q.1, rels_rightN hR hs.2 h.2 q.2⟩
  | [], _ :: _, _, _, hs, _, _ | [], [], _ :: _, _, hs, _, _ | _ :: _, [], _, _, hs, _, _
  | _ :: _, _ :: _, [], _, hs, _, _ => hs.elim

end Own

namespace Own

mutual
theorem anyR_rightN {R : LK → Value → Value → Prop} (hR : ∀ k, RightN (KeysK K k) (R k)) :
    ∀ {x a b : Value}, AnyR K C R x a → canonD a = canonD b → AllKeysC b → AnyR K C R x (nrm b)
  | _, _, _, .prim hp, h, _ => by rw [canonD_prim_eq hp h, nrm_prim hp]; exact .prim hp
  | _, _, b, .adt h' hs, h, q => by
    cases b <;> simp only [canonD, Value.ADTV.injEq, reduceCtorEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    simp only [AllKeysC] at q
    rw [nrm]; exact .adt h' (anyRs_rightN hR hs h q)
  | _, _, b, .tuple hs, h, q => by
    cases b <;> simp only [canonD, Value.TupleV.injEq, reduceCtorEq] at h
    simp only [AllKeysC] at q
    rw [nrm]; exact .tuple (anyRs_rightN hR hs h q)
  | _, _, _, .code h' hb, h, _ => by rw [canonD_prim_eq rfl h, nrm_prim rfl]; exact .code h' hb
  | _, _, b, .prop p p' e e', h, _ => by
    cases b <;> simp only [canonD, reduceCtorEq] at h
    simp only [nrm]; exact .prop ..
  | _, _, _, .kind hk htf h', h, q => .kind hk htf (hR _ _ _ _ h' h (keysK_allKeysC _ _ q))
theorem anyRs_rightN {R : LK → Value → Value → Prop} (hR : ∀ k, RightN (KeysK K k) (R k)) :
    ∀ {xs as bs : List Value}, AnyRs K C R xs as → canonDs as = canonDs bs → AllKeysCl bs →
      AnyRs K C R xs (nrms bs)
  | _, _, bs, .nil, h, _ => by cases bs <;> simp [canonDs] at h; exact .nil
  | _, _, bs, .cons h' hs, h, q => by
    cases bs with
    | nil => simp [canonDs] at h
    | cons b bs =>
      simp only [canonDs, List.cons.injEq] at h
      rw [nrms]; exact .cons (anyR_rightN hR h' h.1 q.1) (anyRs_rightN hR hs h.2 q.2)
end

theorem vkF_rightN {R : LK → Value → Value → Prop} (hR : ∀ k, RightN (KeysK K k) (R k)) (k : LK) :
    RightN (KeysK K k) (VKF K C CT R k) := by
  intro x a b h he q
  cases k
  case any => simp only [KeysK] at q; exact anyR_rightN hR h he q
  case data s =>
    cases h with
    | mk hc hk hs =>
      cases b <;> simp only [canonD, Value.ADTV.injEq, reduceCtorEq, true_and] at he
      obtain ⟨rfl, he⟩ := he
      simp only [KeysK] at q
      rw [nrm]; exact .mk hc hk (rels_rightN hR hs he (q _ _ _ hc hk))
  case tuple ks =>
    cases x <;> cases a <;> try exact h.elim
    cases b <;> simp only [canonD, Value.TupleV.injEq, reduceCtorEq] at he
    simp only [KeysK] at q
    rw [nrm]; exact rels_rightN hR h he q
  case tupd c ks =>
    cases x <;> cases a <;> try exact h.elim
    cases b <;> simp only [canonD, Value.ADTV.injEq, reduceCtorEq, true_and] at he
    simp only [KeysK] at q
    rw [nrm]; exact ⟨he.1.symm.trans h.1, rels_rightN hR h.2 he.2 q⟩
  case mset A e =>
    cases x <;> cases a <;> try exact h.elim
    cases b <;> try (simp only [canonD, reduceCtorEq] at he; done)
    simp only [KeysK, keysKl_iff] at q
    rw [nrm]; exact set_rightN (hR e) h he q
  case mmap A B k w =>
    cases x <;> cases a <;> try exact h.elim
    cases b <;> try (simp only [canonD, reduceCtorEq] at he; done)
    simp only [KeysK, keysKE_iff] at q
    obtain ⟨t, qe, qd⟩ := q
    rw [nrm]; exact ⟨t, mapLooks_rightN (hR k) (hR w) h.2 he qe qd⟩
  case code g =>
    have h0 := h
    cases (h : CodeR _ _ _) with
    | mk hj hb => rw [canonD_prim_eq rfl he, nrm_prim rfl]; exact h0
  case fn g n =>
    have h0 := h
    obtain ⟨j, ps, h1, rfl, h2⟩ := h
    rw [canonD_clo_eq (ps := ps) he]; simp only [nrm]; exact h0
  case wrap w =>
    obtain ⟨i, tps, rfl, rfl⟩ := h
    cases b <;> simp only [canonD, canonDs, Value.ADTV.injEq, reduceCtorEq, true_and] at he
    obtain ⟨rfl, he⟩ := he
    rename_i tps' vs
    match vs, he with
    | [v], he =>
      simp only [canonDs, List.cons.injEq, and_true] at he
      obtain rfl := canonD_prim_eq (x := .IntV i) rfl (by simpa only [canonD] using he)
      exact ⟨i, tps', rfl, by simp only [nrm, nrms]⟩
    | [], he => simp [canonDs] at he
    | _ :: _ :: _, he => simp [canonDs] at he
  case unit =>
    obtain ⟨rfl, rfl⟩ := h
    cases b <;> simp only [canonD, canonDs, Value.TupleV.injEq, reduceCtorEq] at he
    rename_i vs
    cases vs <;> simp [canonDs] at he
    exact ⟨rfl, rfl⟩
  all_goals
    have h0 := h
    have hp : IsPrim a = true := by
      first
        | (obtain ⟨hx, rfl⟩ := h; exact hx)
        | (obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rfl)
        | (obtain ⟨⟨_, rfl, -⟩, rfl⟩ := h; rfl)
        | (obtain ⟨⟨_, _, rfl, -⟩, rfl⟩ := h; rfl)
        | (obtain ⟨_, _, rfl, -⟩ := h; rfl)
    rw [canonD_prim_eq hp he, nrm_prim hp]; exact h0

theorem vkn_rightN : ∀ (n : Nat) (k : LK), RightN (KeysK K k) (VKn K C CT n k)
  | 0, _ => fun _ _ _ h _ _ => h.elim
  | n + 1, k => vkF_rightN (vkn_rightN n) k

/-- **A value is lowered to each value of the normal form of one that it is lowered to** whose maps
have the key types of the kind (`KeysK`), but for the entries of maps that no lookup needs. -/
theorem vk_nrm {k : LK} {x a b : Value} (h : VK K C k x a CT) (he : canonD a = canonD b)
    (q : KeysK K k b) : VK K C k x (nrm b) CT :=
  let ⟨n, h⟩ := vk_iff_vkw.mp h
  vk_iff_vkw.mpr ⟨n, vkn_rightN n k x a b h he q⟩

/-- `vk_nrm` of each value. -/
theorem vks_nrms {ks : List LK} {xs as bs : List Value} (h : VKs K C ks xs as CT)
    (he : canonDs as = canonDs bs) (q : KeysKs K ks bs) : VKs K C ks xs (nrms bs) CT :=
  vks_rels.mpr (rels_rightN (R := fun k v v' => VK K C k v v' CT)
    (fun _ _ _ _ h he q => vk_nrm h he q) (vks_rels.mp h) he q)

end Own

end Inox.Lowered
