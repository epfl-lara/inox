/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds
public import Inox.NormalEq
import all Inox.Semantics

@[expose] public section


/-!
# The lowering keeps the equality of first-order values

First-order values of a kind have the same normal form (`canonD`) exactly when the values that they
are lowered to have the same normal form (`vk_canonD`), and the semantics compares both by their
normal forms (`eqC_has`, `eqC_low`): so the lowering keeps the equality of the semantics, at every
kind of values without function values.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Classical

theorem foV_tuple {vs : List Value} (h : FoV (.TupleV vs)) : ∀ x ∈ vs, FoV x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | tuple h => exact h

theorem foV_adt {c : Id} {tps : List Ty} {vs : List Value} (h : FoV (.ADTV c tps vs)) :
    ∀ x ∈ vs, FoV x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | adt h => exact h

theorem foV_set {A : Ty} {xs : List Value} (h : FoV (.SetV A xs)) : ∀ x ∈ xs, FoV x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | set h => exact h

theorem foV_map {A B : Ty} {es : List MapEntry} {d : Value} (h : FoV (.MapV A B es d)) :
    FoV d ∧ ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a ∧ FoV b := by
  cases h with
  | prim h => simp [IsPrim] at h
  | map hd hk hw => exact ⟨hd, fun a b h => ⟨hk a b h, hw a b h⟩⟩

theorem canonD_prim {v : Value} (h : IsPrim v = true) : canonD v = v := by
  cases v <;> simp_all [IsPrim, canonD]

/-! ## Normal forms of maps by the classes of their keys -/

/-- A lookup in normal forms finds the first entry of the class of the key. -/
theorem lookupC_cls (v d : Value) : ∀ es : List MapEntry,
    lookupC (canonDE es) v (canonD d) = canonD (clsVal d (keyCls v es))
  | [] => rfl
  | .MapEntry k b :: es => by
    simp only [canonDE, lookupC, lookupC_cls v d es]
    by_cases h : canonD k = v <;> simp [h, keyCls, entryKey, entryVal, clsVal]

/-- Maps have the same normal form exactly when their defaults and their lookups of each class of
keys have. -/
theorem canonD_map_cls {A B A' B' : Ty} {xs ys : List MapEntry} {d e : Value} :
    canonD (.MapV A B xs d) = canonD (.MapV A' B' ys e) ↔ canonD d = canonD e ∧
      ∀ v, canonD (clsVal d (keyCls v xs)) = canonD (clsVal e (keyCls v ys)) := by
  have hn : ∀ es δ, ((firstKeys (canonDE es)).filter fun e => entryVal e ≠ δ) =
      mapNF (canonDE es) δ := fun _ _ => rfl
  simp only [canonD, Value.MapV.injEq, true_and, hn, ← lookupC_cls]
  constructor
  · rintro ⟨hs, hd⟩
    rw [← hd] at hs ⊢
    exact ⟨rfl, sortE_mapNF_eq.mp hs⟩
  · rintro ⟨hd, h⟩
    rw [← hd] at h ⊢
    exact ⟨sortE_mapNF_eq.mpr h, rfl⟩

theorem keyCls_nil {v : Value} {es : List MapEntry}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → canonD a ≠ v) : keyCls v es = [] := by
  simp only [keyCls, List.filter_eq_nil_iff, decide_eq_true_eq]
  rintro ⟨a, b⟩ hm
  exact h a b hm

theorem mem_entryKeys {k w : Value} {xs : List MapEntry} (h : MapEntry.MapEntry k w ∈ xs) :
    k ∈ entryKeys xs := by
  rw [entryKeys_eq_map]; exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem entryKeys_mem {k : Value} {xs : List MapEntry} (h : k ∈ entryKeys xs) :
    ∃ w, MapEntry.MapEntry k w ∈ xs := by
  rw [entryKeys_eq_map] at h
  obtain ⟨⟨k', w⟩, hm, he⟩ := List.mem_map.mp h
  cases he
  exact ⟨w, hm⟩

theorem mget_congr {xs : List MapEntry} {d a b : Value} (h : canonD a = canonD b) :
    mget xs d a = mget xs d b := by simp [mget, h]

/-- A lookup of a key of no entry finds the default. -/
theorem mget_none {xs : List MapEntry} {d a : Value}
    (h : ¬ ∃ b ∈ entryKeys xs, canonD b = canonD a) : mget xs d a = d := by
  rw [mget, keyCls_nil fun b w hm hb => h ⟨b, mem_entryKeys hm, hb⟩]; rfl

/-- A lookup finds the default or the value of an entry. -/
theorem mget_mem (xs : List MapEntry) (d a : Value) :
    mget xs d a = d ∨ ∃ b, MapEntry.MapEntry b (mget xs d a) ∈ xs ∧ canonD b = canonD a := by
  simp only [mget, clsVal]
  cases hc : (keyCls (canonD a) xs).head? with
  | none => exact .inl rfl
  | some e =>
    obtain ⟨b, w⟩ := e
    have h := mem_keyCls.mp (List.mem_of_mem_head? hc)
    exact .inr ⟨b, h.1, h.2⟩

theorem foV_mget {xs : List MapEntry} {d : Value} {A B : Ty} (h : FoV (.MapV A B xs d))
    (a : Value) : FoV (mget xs d a) := by
  obtain ⟨hd, he⟩ := foV_map h
  rcases mget_mem xs d a with h | ⟨b, hm, -⟩
  · rwa [h]
  · exact (he _ _ hm).2

/-- `R` relates first-order values with the same normal form to values with the same normal form,
and back. -/
def KeepsD (R : Value → Value → Prop) : Prop :=
  ∀ a a' b b', FoV a → FoV b → R a a' → R b b' → (canonD a = canonD b ↔ canonD a' = canonD b')

/-- Sets related member by member have the same normal form exactly when those that they are related
to have. -/
theorem set_keepsD {R : Value → Value → Prop} (hR : KeepsD R) {A B A' B' : Ty}
    {xs xs' ys ys' : List Value} (fx : ∀ x ∈ xs, FoV x) (fy : ∀ y ∈ ys, FoV y) (hx : Pm R xs xs')
    (hy : Pm R ys ys') :
    canonD (.SetV A xs) = canonD (.SetV B ys) ↔ canonD (.SetV A' xs') = canonD (.SetV B' ys') := by
  rw [canonD_set_eq, canonD_set_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x' hm => ?_, fun y' hm => ?_⟩
    · obtain ⟨x, hx', r⟩ := hx.2 x' hm
      obtain ⟨y, hy', e⟩ := h1 x hx'
      obtain ⟨y', hy2, r'⟩ := hy.1 y hy'
      exact ⟨y', hy2, (hR _ _ _ _ (fy _ hy') (fx _ hx') r' r).mp e⟩
    · obtain ⟨y, hy', r⟩ := hy.2 y' hm
      obtain ⟨x, hx', e⟩ := h2 y hy'
      obtain ⟨x', hx2, r'⟩ := hx.1 x hx'
      exact ⟨x', hx2, (hR _ _ _ _ (fx _ hx') (fy _ hy') r' r).mp e⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hm => ?_, fun y hm => ?_⟩
    · obtain ⟨x', hx', r⟩ := hx.1 x hm
      obtain ⟨y', hy', e⟩ := h1 x' hx'
      obtain ⟨y, hy2, r'⟩ := hy.2 y' hy'
      exact ⟨y, hy2, (hR _ _ _ _ (fy _ hy2) (fx _ hm) r' r).mpr e⟩
    · obtain ⟨y', hy', r⟩ := hy.1 y hm
      obtain ⟨x', hx', e⟩ := h2 y' hy'
      obtain ⟨x, hx2, r'⟩ := hx.2 x' hx'
      exact ⟨x, hx2, (hR _ _ _ _ (fx _ hx2) (fy _ hm) r' r).mpr e⟩

/-- What `R` relates a value to, it relates each value of the same normal form to. -/
def LeftD (R : Value → Value → Prop) : Prop := ∀ x y x', R x x' → canonD x = canonD y → R y x'

/-- Related keys find related values in maps of related lookups. -/
theorem lookRel_get {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hl : LeftD Rw) {A B : Ty}
    {xs xs' : List MapEntry} {d d' : Value} (fx : FoV (.MapV A B xs d) ∨ ∀ a ∈ entryKeys xs, FoV a)
    (h : LookRel Rk Rw xs d xs' d') {a a' : Value} (fa : FoV a) (ha : Rk a a') :
    Rw (mget xs d a) (mget xs' d' a') := by
  have fk : ∀ b ∈ entryKeys xs, FoV b := by
    rcases fx with fx | fx
    · intro b hb
      obtain ⟨w, hm⟩ := entryKeys_mem hb
      exact ((foV_map fx).2 _ _ hm).1
    · exact fx
  by_cases h0 : canonD (mget xs d a) = canonD d
  swap
  · obtain ⟨b, hb, e⟩ : ∃ b ∈ entryKeys xs, canonD b = canonD a := by
      by_contra h1; exact h0 (by rw [mget_none h1])
    obtain ⟨b', r1, r2⟩ := h.2.1 b hb (by rwa [mget_congr e])
    rwa [mget_congr e, mget_congr ((hk _ _ _ _ (fk b hb) fa r1 ha).mp e)] at r2
  by_cases h2 : ∃ b' ∈ entryKeys xs', canonD b' = canonD a'
  · obtain ⟨b', hb, e⟩ := h2
    obtain ⟨b, fb, r1, r2⟩ := h.2.2.1 b' hb
    rwa [mget_congr e, mget_congr ((hk _ _ _ _ fb fa r1 ha).mpr e)] at r2
  rw [mget_none h2]
  exact hl _ _ _ h.1 h0.symm

/-- Maps have the same normal form exactly when their defaults and what the key of each of their
entries finds have. -/
theorem canonD_map_get {A B A' B' : Ty} {xs ys : List MapEntry} {d e : Value} :
    canonD (.MapV A B xs d) = canonD (.MapV A' B' ys e) ↔ canonD d = canonD e ∧
      ∀ a, a ∈ entryKeys xs ∨ a ∈ entryKeys ys → canonD (mget xs d a) = canonD (mget ys e a) := by
  rw [canonD_map_cls]
  refine and_congr_right fun hd => ⟨fun h a _ => h (canonD a), fun h v => ?_⟩
  by_cases h1 : ∃ a, (a ∈ entryKeys xs ∨ a ∈ entryKeys ys) ∧ canonD a = v
  · obtain ⟨a, ha, rfl⟩ := h1; exact h a ha
  · rw [keyCls_nil fun a b hm hv => h1 ⟨a, .inl (mem_entryKeys hm), hv⟩,
      keyCls_nil fun a b hm hv => h1 ⟨a, .inr (mem_entryKeys hm), hv⟩]
    exact hd

theorem mget_canonD {A B A' B' : Ty} {xs ys : List MapEntry} {d e : Value}
    (h : canonD (.MapV A B xs d) = canonD (.MapV A' B' ys e)) (a : Value) :
    canonD (mget xs d a) = canonD (mget ys e a) := (canonD_map_cls.mp h).2 (canonD a)

/-- Maps of related lookups have the same normal form exactly when those that they are related to
have. -/
theorem map_keepsD {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hw : KeepsD Rw) (hl : LeftD Rw)
    {A B A' B' A2 B2 A2' B2' : Ty} {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (fx : FoV (.MapV A B xs d)) (fy : FoV (.MapV A2 B2 ys e)) (hx : LookRel Rk Rw xs d xs' d')
    (hy : LookRel Rk Rw ys e ys' e') :
    canonD (.MapV A B xs d) = canonD (.MapV A2 B2 ys e) ↔
      canonD (.MapV A' B' xs' d') = canonD (.MapV A2' B2' ys' e') := by
  have hd := hw _ _ _ _ (foV_map fx).1 (foV_map fy).1 hx.1 hy.1
  have key : ∀ {a a' : Value}, FoV a → Rk a a' → (canonD (mget xs d a) = canonD (mget ys e a) ↔
      canonD (mget xs' d' a') = canonD (mget ys' e' a')) := fun fa ha =>
    hw _ _ _ _ (foV_mget fx _) (foV_mget fy _) (lookRel_get hk hl (.inl fx) hx fa ha)
      (lookRel_get hk hl (.inl fy) hy fa ha)
  constructor
  · intro h
    refine canonD_map_get.mpr ⟨hd.mp (canonD_map_get.mp h).1, fun a' ha => ?_⟩
    obtain ⟨a, fa, r⟩ : ∃ a, FoV a ∧ Rk a a' := by
      rcases ha with ha | ha
      · obtain ⟨a, fa, r, -⟩ := hx.2.2.1 a' ha; exact ⟨a, fa, r⟩
      · obtain ⟨a, fa, r, -⟩ := hy.2.2.1 a' ha; exact ⟨a, fa, r⟩
    exact (key fa r).mp (mget_canonD h a)
  · intro h
    refine canonD_map_get.mpr ⟨hd.mpr (canonD_map_get.mp h).1, fun a ha => ?_⟩
    have hde := hd.mpr (canonD_map_get.mp h).1
    have hn : ∀ {l : List MapEntry} {δ : Value}, canonD (mget l δ a) ≠ canonD δ →
        ∃ b ∈ entryKeys l, canonD b = canonD a := fun h => by
      by_contra h1; exact h (by rw [mget_none h1])
    by_cases h1 : canonD (mget xs d a) = canonD d
    · by_cases h2 : canonD (mget ys e a) = canonD e
      · rw [h1, h2, hde]
      · obtain ⟨b, hb, hba⟩ := hn h2
        obtain ⟨w, hm⟩ := entryKeys_mem hb
        obtain ⟨b', r, -⟩ := hy.2.1 b hb (by rwa [mget_congr hba])
        rw [← mget_congr hba, ← mget_congr hba]
        exact (key ((foV_map fy).2 _ _ hm).1 r).mpr (mget_canonD h b')
    · obtain ⟨b, hb, hba⟩ := hn h1
      obtain ⟨w, hm⟩ := entryKeys_mem hb
      obtain ⟨b', r, -⟩ := hx.2.1 b hb (by rwa [mget_congr hba])
      rw [← mget_congr hba, ← mget_congr hba]
      exact (key ((foV_map fx).2 _ _ hm).1 r).mpr (mget_canonD h b')

/-- What maps of related lookups are related to depends on their normal form only. -/
theorem map_leftD {Rk Rw : Value → Value → Prop} (hk : LeftD Rk) (hw : LeftD Rw) {A B A' B' : Ty}
    {xs ys xs' : List MapEntry} {d e d' : Value} (h : LookRel Rk Rw xs d xs' d')
    (he : canonD (.MapV A B xs d) = canonD (.MapV A' B' ys e)) : LookRel Rk Rw ys e xs' d' := by
  have hg := mget_canonD he
  have hd := (canonD_map_get.mp he).1
  refine ⟨hw _ _ _ h.1 hd, fun a ha hn => ?_, fun a' ha => ?_, h.2.2.2⟩
  · rw [← hg, ← hd] at hn
    obtain ⟨b, hb, e⟩ : ∃ b ∈ entryKeys xs, canonD b = canonD a := by
      by_contra h1; exact hn (by rw [mget_none h1])
    obtain ⟨b', r1, r2⟩ := h.2.1 b hb (by rwa [mget_congr e])
    exact ⟨b', hk _ _ _ r1 e, hw _ _ _ r2 (by rw [mget_congr e, hg])⟩
  · obtain ⟨a, fa, r1, r2⟩ := h.2.2.1 a' ha
    exact ⟨a, fa, r1, hw _ _ _ r2 (hg a)⟩

theorem tab_leftD {Rk Rw : Value → Value → Prop} (hk : LeftD Rk) (hw : LeftD Rw) {A B A' B' : Ty}
    {L X : List Value} {xs ys xs' : List MapEntry} {d e d' : Value} (h : TabRel Rk Rw L X xs d xs' d')
    (he : canonD (.MapV A B xs d) = canonD (.MapV A' B' ys e)) : TabRel Rk Rw L X ys e xs' d' := by
  have hg := mget_canonD he
  have hd := (canonD_map_get.mp he).1
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · obtain ⟨a, fa, r1, r2⟩ := h.1 a' ha
    exact ⟨a, fa, r1, hw _ _ _ r2 (hg a)⟩
  · rw [← hg, ← hd] at hn
    obtain ⟨b, hb, e⟩ : ∃ b ∈ entryKeys xs, canonD b = canonD a := by
      by_contra h1; exact hn (by rw [mget_none h1])
    obtain ⟨a', hm, r1, r2⟩ := h.2.1 b hb (by rwa [mget_congr e])
    exact ⟨a', hm, hk _ _ _ r1 e, hw _ _ _ r2 (by rw [mget_congr e]; exact hg a)⟩

theorem mapLooks_leftD {Rk Rw : Value → Value → Prop} (hk : LeftD Rk) (hw : LeftD Rw)
    {A B A' B' : Ty} {T : Option Ty} {k : LK} {xs ys xs' : List MapEntry} {d e d' : Value}
    (h : MapLooks Rk Rw T k xs d xs' d') (he : canonD (.MapV A B xs d) = canonD (.MapV A' B' ys e)) :
    MapLooks Rk Rw T k ys e xs' d' := by
  cases hL : tabAt T k
  · rw [mapLooks_none hL] at h ⊢; exact map_leftD hk hw h he
  · rw [mapLooks_some hL] at h ⊢; exact tab_leftD hk hw h he

theorem set_leftD {R : Value → Value → Prop} (hR : LeftD R) {A A' : Ty} {xs ys xs' : List Value}
    (h : Pm R xs xs') (he : canonD (.SetV A xs) = canonD (.SetV A' ys)) : Pm R ys xs' := by
  obtain ⟨h1, h2⟩ := canonD_set_eq.mp he
  refine ⟨fun y hy => ?_, fun x' hx' => ?_⟩
  · obtain ⟨x, hx, e⟩ := h2 y hy
    obtain ⟨x', hx', r⟩ := h.1 x hx
    exact ⟨x', hx', hR _ _ _ r e⟩
  · obtain ⟨x, hx, r⟩ := h.2 x' hx'
    obtain ⟨y, hy, e⟩ := h1 x hx
    exact ⟨y, hy, hR _ _ _ r e.symm⟩

/-! ## The lowering keeps normal forms -/

theorem rmCode_inj {m m' : RoundingMode} (h : rmCode m = rmCode m') : m = m' := by
  cases m <;> cases m' <;> simp_all [rmCode]

section Low
variable {K : CMap} {C : Codes} {CT CT' : DCodes} {E : Id → Bool}

namespace Own

theorem rels_leftD {R : LK → Value → Value → Prop} (hR : ∀ k, LeftD (R k)) : ∀ {ks : List LK}
    {xs ys xs' : List Value}, Rels R ks xs xs' → canonDs xs = canonDs ys → Rels R ks ys xs'
  | [], [], ys, [], _, h => by cases ys <;> simp [canonDs] at h; trivial
  | _ :: _, _ :: _, ys, _ :: _, hs, h => by
    cases ys with
    | nil => simp [canonDs] at h
    | cons y ys =>
      simp only [canonDs, List.cons.injEq] at h
      exact ⟨hR _ _ _ _ hs.1 h.1, rels_leftD hR hs.2 h.2⟩
  | [], [], _, _ :: _, hs, _ | [], _ :: _, _, _, hs, _ | _ :: _, [], _, _, hs, _
  | _ :: _, _ :: _, _, [], hs, _ => hs.elim

mutual
theorem anyR_leftD {R : LK → Value → Value → Prop} (hR : ∀ k, LeftD (R k)) :
    ∀ {x y x' : Value}, AnyR K C R x x' → canonD x = canonD y → AnyR K C R y x'
  | x, y, _, .prim hp, h => by
    rw [canonD_prim hp] at h
    cases y <;> simp only [canonD] at h <;> subst h <;> first | exact .prim hp | simp [IsPrim] at hp
  | _, y, _, .adt hc hs, h => by
    cases y <;> simp only [canonD, Value.ADTV.injEq, reduceCtorEq] at h
    obtain ⟨rfl, -, h⟩ := h
    exact .adt hc (anyRs_leftD hR hs h)
  | _, y, _, .tuple hs, h => by
    cases y <;> simp only [canonD, Value.TupleV.injEq, reduceCtorEq] at h
    exact .tuple (anyRs_leftD hR hs h)
  | _, y, _, .code hj hb, h => by
    cases y <;> simp only [canonD, reduceCtorEq] at h
    rw [← h]; exact .code hj hb
  | _, y, _, .prop p p' e e', h => by
    cases y <;> simp only [canonD, reduceCtorEq] at h
    rw [← h]; exact .prop p p' e e'
  | _, _, _, .kind hk htf h', h => .kind hk htf (hR _ _ _ _ h' h)
theorem anyRs_leftD {R : LK → Value → Value → Prop} (hR : ∀ k, LeftD (R k)) :
    ∀ {xs ys xs' : List Value}, AnyRs K C R xs xs' → canonDs xs = canonDs ys → AnyRs K C R ys xs'
  | _, ys, _, .nil, h => by cases ys <;> simp [canonDs] at h; exact .nil
  | _, ys, _, .cons h' hs, h => by
    cases ys with
    | nil => simp [canonDs] at h
    | cons y ys =>
      simp only [canonDs, List.cons.injEq] at h
      exact .cons (anyR_leftD hR h' h.1) (anyRs_leftD hR hs h.2)
end

end Own

theorem canonD_prim_eq {x y : Value} (hp : IsPrim x = true) (h : canonD x = canonD y) : y = x := by
  rw [canonD_prim hp] at h
  cases y <;> simp only [canonD] at h <;> subst h <;> first | rfl | simp [IsPrim] at hp

theorem canonD_clo_eq {ps : List Param} {b : Expr} {env : Env} {y : Value}
    (h : canonD (.ClosureV ps b env) = canonD y) : y = .ClosureV ps b env := by
  cases y <;> simp only [canonD, reduceCtorEq] at h
  exact h.symm

namespace Own

theorem vkF_leftD {R : LK → Value → Value → Prop} (hR : ∀ k, LeftD (R k)) (k : LK) :
    LeftD (VKF K C CT R k) := by
  intro x y x' h he
  cases k
  case any => exact anyR_leftD hR h he
  case data s =>
    cases h with
    | mk hc hk hs =>
      cases y <;> simp only [canonD, Value.ADTV.injEq, reduceCtorEq] at he
      obtain ⟨rfl, -, he⟩ := he
      exact .mk hc hk (rels_leftD hR hs he)
  case code g =>
    have h0 := h
    cases (h : CodeR _ _ _) with
    | mk hj hb => rw [canonD_clo_eq he]; exact h0
  case fn g n =>
    obtain ⟨j, ps, h1, h2⟩ := h
    cases h1 with
    | mk hj hb => rw [canonD_clo_eq he]; exact ⟨_, _, .mk hj hb, h2⟩
  case tuple ks =>
    cases x <;> cases x' <;> try exact h.elim
    cases y <;> simp only [canonD, Value.TupleV.injEq, reduceCtorEq] at he
    exact rels_leftD hR h he
  case tupd c ks =>
    cases x <;> cases x' <;> try exact h.elim
    cases y <;> simp only [canonD, Value.TupleV.injEq, reduceCtorEq] at he
    exact ⟨h.1, rels_leftD hR h.2 he⟩
  case mset A e =>
    cases x <;> cases x' <;> try exact h.elim
    cases y <;> try (simp only [canonD, reduceCtorEq] at he; done)
    exact set_leftD (hR e) h he
  case mmap A B k w =>
    cases x <;> cases x' <;> try exact h.elim
    cases y <;> try (simp only [canonD, reduceCtorEq] at he; done)
    exact ⟨h.1, mapLooks_leftD (hR k) (hR w) h.2 he⟩
  case truth =>
    obtain ⟨⟨p, env, rfl⟩, h2⟩ := h
    cases y <;> simp only [canonD, reduceCtorEq] at he
    cases he
    exact ⟨⟨_, _, rfl⟩, h2⟩
  all_goals
    have hp : IsPrim x = true := by
      first
        | exact h.1
        | (obtain ⟨⟨_, rfl⟩, -⟩ := h; rfl)
        | (obtain ⟨⟨_, rfl, -⟩, -⟩ := h; rfl)
        | (obtain ⟨⟨_, _, rfl, -⟩, -⟩ := h; rfl)
        | (obtain ⟨_, rfl, -⟩ := h; rfl)
        | (obtain ⟨_, _, rfl, -⟩ := h; rfl)
    rw [canonD_prim_eq hp he]; exact h

theorem vkn_leftD : ∀ (n : Nat) (k : LK), LeftD (VKn K C CT n k)
  | 0, _ => fun _ _ _ h _ => h.elim
  | n + 1, k => vkF_leftD (vkn_leftD n) k

/-- What a value is lowered to, each value of the same normal form is lowered to: the values that
the semantics finds equal to it. -/
theorem vk_leftD (k : LK) : LeftD fun x x' => VK K C k x x' CT := fun x y x' h he =>
  let ⟨n, h⟩ := vk_iff_vkw.mp h
  vk_iff_vkw.mpr ⟨n, vkn_leftD n k x y x' h he⟩

end Own

/-- The constructors of the datatypes of `E` have fields of first-order kinds. -/
def FoCtors (E : Id → Bool) (T : Id → List Ty → Option (Id × List LK)) : Prop :=
  KindsFn T ∧ ∀ c s tps ks, T c tps = some (s, ks) → E s = true → foKs E ks = true

namespace Own

theorem rels_canonDs {R : LK → Value → Value → Prop} (hR : ∀ k, foK E k = true → KeepsD (R k)) :
    ∀ {ks : List LK} {xs as ys bs : List Value}, foKs E ks = true → Rels R ks xs as →
      Rels R ks ys bs → (∀ x ∈ xs, FoV x) → (∀ y ∈ ys, FoV y) →
      (canonDs xs = canonDs ys ↔ canonDs as = canonDs bs)
  | [], xs, as, ys, bs, _, h1, h2, _, _ => by
    cases xs <;> cases as <;> simp only [Rels] at h1
    cases ys <;> cases bs <;> simp only [Rels] at h2
    simp
  | k :: ks, xs, as, ys, bs, hk, h1, h2, fx, fy => by
    cases xs <;> cases as <;> simp only [Rels] at h1
    cases ys <;> cases bs <;> simp only [Rels] at h2
    simp only [foKs, Bool.and_eq_true] at hk
    simp only [canonDs, List.cons.injEq]
    exact and_congr (hR _ hk.1 _ _ _ _ (fx _ (.head _)) (fy _ (.head _)) h1.1 h2.1)
      (rels_canonDs hR hk.2 h1.2 h2.2 (fun x hx => fx x (.tail _ hx)) fun y hy => fy y (.tail _ hy))

theorem vkF_keepsD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    {R : LK → Value → Value → Prop} (hR : ∀ k, foK E k = true → KeepsD (R k))
    (hl : ∀ k, LeftD (R k)) {k : LK} (hk : foK E k = true) : KeepsD (VKF K C CT R k) := by
  intro x a y b fx fy h1 h2
  cases k <;> simp only [foK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case int | prim | bool | bv | real | str => rw [h1.2, h2.2]
  case data s =>
    cases h1 with
    | mk hc hks hs =>
    cases h2 with
    | mk hc' hks' hs' =>
    simp only [canonD, Value.ADTV.injEq, true_and]
    constructor
    · rintro ⟨rfl, h⟩
      obtain rfl := hE.1 hks hks'
      rw [hks] at hks'; cases hks'
      exact ⟨Option.some.inj (hc.symm.trans hc'),
        (rels_canonDs hR (hE.2 _ _ _ _ hks hk) hs hs' (foV_adt fx) (foV_adt fy)).mp h⟩
    · rintro ⟨rfl, h⟩
      obtain rfl := hK _ _ _ _ _ hc hc'
      obtain rfl := hE.1 hks hks'
      rw [hks] at hks'; cases hks'
      exact ⟨rfl, (rels_canonDs hR (hE.2 _ _ _ _ hks hk) hs hs' (foV_adt fx) (foV_adt fy)).mpr h⟩
  case wrap c =>
    obtain ⟨i, _, rfl, rfl⟩ := h1
    obtain ⟨j, _, rfl, rfl⟩ := h2
    simp [canonD, canonDs]
  case char | sbv | fp =>
    obtain ⟨i, rfl, rfl, -⟩ := h1
    obtain ⟨j, rfl, rfl, -⟩ := h2
    simp [canonD]
  case unit =>
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    simp
  case rm =>
    obtain ⟨i, rfl, rfl⟩ := h1
    obtain ⟨j, rfl, rfl⟩ := h2
    simp only [canonD, Value.RoundingModeV.injEq, Value.BVV.injEq, true_and]
    exact ⟨fun h => by rw [h], rmCode_inj⟩
  case tuple ks =>
    cases x <;> cases a <;> try exact h1.elim
    cases y <;> cases b <;> try exact h2.elim
    simpa only [canonD, Value.TupleV.injEq] using
      rels_canonDs hR hk h1 h2 (foV_tuple fx) (foV_tuple fy)
  case tupd c ks =>
    cases x <;> cases a <;> try exact h1.elim
    cases y <;> cases b <;> try exact h2.elim
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    simpa only [canonD, Value.TupleV.injEq, Value.ADTV.injEq, true_and] using
      rels_canonDs hR hk h1 h2 (foV_tuple fx) (foV_tuple fy)
  case mset A e =>
    cases x <;> cases a <;> try exact h1.elim
    cases y <;> cases b <;> try exact h2.elim
    exact set_keepsD (hR e hk) (foV_set fx) (foV_set fy) h1 h2
  case mmap A B k w =>
    cases x <;> cases a <;> try exact h1.elim
    cases y <;> cases b <;> try exact h2.elim
    exact map_keepsD (hR k hk.1.1) (hR w hk.2) (hl w) fx fy (K.looks_inf h1 hk.1.2) (K.looks_inf h2 hk.1.2)

theorem vkn_keepsD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds) : ∀ (n : Nat) (k : LK), foK E k = true → KeepsD (VKn K C CT n k)
  | 0, _, _ => fun _ _ _ _ _ _ h _ => h.elim
  | n + 1, _, hk => vkF_keepsD hK hE (vkn_keepsD hK hE n) (vkn_leftD n) hk

/-- First-order values of a kind have the same normal form exactly when the values that they are
lowered to have: values that are lowered to one value, up to the order of the elements of sets and
of the entries of maps, are equal for the semantics, and equal values are lowered to equal ones. -/
theorem vk_canonD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    {k : LK} (hk : foK E k = true) {x a y b : Value} (h1 : VK K C k x a CT) (h2 : VK K C k y b CT')
    (fx : FoV x) (fy : FoV y) : canonD x = canonD y ↔ canonD a = canonD b := by
  obtain ⟨n, h1⟩ := vk_iff_vkw.mp (vk_all h1)
  obtain ⟨m, h2⟩ := vk_iff_vkw.mp (vk_all h2)
  exact vkn_keepsD hK hE (max n m) k hk _ _ _ _ fx fy (vkn_le (Nat.le_max_left _ _) h1)
    (vkn_le (Nat.le_max_right _ _) h2)

theorem vk_keepsD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    {k : LK} (hk : foK E k = true) : KeepsD fun a b => VK K C k a b CT :=
  fun _ _ _ _ fa fb h1 h2 => vk_canonD hK hE hk h1 h2 fa fb

/-! ## The semantics compares first-order values by their normal forms -/

end Own

mutual
theorem elK_foK : ∀ {k : LK}, elK E k = true → foK E k = true
  | .mset _ e, h => elK_foK (k := e) h
  | .mmap _ _ k w, h => by
    simp only [elK, foK, Bool.and_eq_true] at h ⊢; exact ⟨⟨elK_foK h.1.1, h.1.2⟩, elK_foK h.2⟩
  | .tuple ks, h => elKs_foKs (ks := ks) h
  | .data _, h => h
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ => rfl
  | .prim, h | .any, h | .code _, h | .fn _ _, h | .tupd _ _, h => by simp [elK] at h
theorem elKs_foKs : ∀ {ks : List LK}, elKs E ks = true → foKs E ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [elKs, foKs, Bool.and_eq_true] at h ⊢; exact ⟨elK_foK h.1, elKs_foKs h.2⟩
end

theorem ElCtors.fo {T : Id → List Ty → Option (Id × List LK)} (h : ElCtors E T) : FoCtors E T :=
  ⟨h.1, fun c s tps ks hc hs => elKs_foKs (h.2 c s tps ks hc hs)⟩

mutual
theorem elK_clK {F : Id → Bool} (hF : ∀ s, E s = true → F s = true) :
    ∀ {k : LK}, elK E k = true → clK E F k = true
  | .mset _ e, h => elK_clK hF (k := e) h
  | .mmap _ _ k w, h => by
    simp only [elK, clK, Bool.and_eq_true] at h ⊢; exact ⟨h.1, elK_clK hF h.2⟩
  | .tuple ks, h => elKs_clKs hF (ks := ks) h
  | .data _, h => hF _ h
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ => rfl
  | .prim, h | .any, h | .code _, h | .fn _ _, h | .tupd _ _, h => by simp [elK] at h
theorem elKs_clKs {F : Id → Bool} (hF : ∀ s, E s = true → F s = true) :
    ∀ {ks : List LK}, elKs E ks = true → clKs E F ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [elKs, clKs, Bool.and_eq_true] at h ⊢; exact ⟨elK_clK hF h.1, elKs_clKs hF h.2⟩
end

theorem ElCtors.cl {T : Id → List Ty → Option (Id × List LK)} (h : ElCtors E T) : ClCtors E E T :=
  ⟨h.1, fun _ h => h, fun c s tps ks hc hs => elKs_clKs (fun _ h => h) (h.2 c s tps ks hc hs)⟩

/-- The equality of the semantics compares `a` and `b` by their normal forms. -/
def EqC (O : Oracle) (P : Program) (a b : Value) : Prop :=
  ∀ n, O.value_eq P n a b = .Ok (decide (canonD a = canonD b))

variable {O : Oracle} {P : Program}

/-- `EqC` both ways. -/
def EqC2 (O : Oracle) (P : Program) (a b : Value) : Prop := EqC O P a b ∧ EqC O P b a

theorem eqC2_tuple_nil (hO : O.Sound) : EqC2 O P (.TupleV []) (.TupleV []) := by
  have : EqC O P (.TupleV []) (.TupleV []) := fun n => by
    rw [hO.value_eq]; dsimp only; rw [hO.values_eq]; simp
  exact ⟨this, this⟩

theorem eqC_tuple_cons (hO : O.Sound) {a b : Value} {vs ws : List Value} (h : EqC O P a b)
    (hs : EqC O P (.TupleV vs) (.TupleV ws)) : EqC O P (.TupleV (a :: vs)) (.TupleV (b :: ws)) := by
  intro n
  have h' := h n
  have hs' := hs n
  rw [hO.value_eq] at hs' ⊢
  dsimp only at hs' ⊢
  rw [hO.values_eq]
  dsimp only
  rw [h']
  by_cases hab : canonD a = canonD b
  · simp only [hab, decide_true, dite_true, hs']; simp [canonD, canonDs, hab]
  · simp [hab, canonD, canonDs]

theorem eqC2_tuple_cons (hO : O.Sound) {a b : Value} {vs ws : List Value} (h : EqC2 O P a b)
    (hs : EqC2 O P (.TupleV vs) (.TupleV ws)) :
    EqC2 O P (.TupleV (a :: vs)) (.TupleV (b :: ws)) :=
  ⟨eqC_tuple_cons hO h.1 hs.1, eqC_tuple_cons hO h.2 hs.2⟩

theorem eqC_adt (hO : O.Sound) {c d : Id} {tps tps' : List Ty} {vs ws : List Value}
    (hc : sort_equality P c = none) (hs : c = d → EqC O P (.TupleV vs) (.TupleV ws)) :
    EqC O P (.ADTV c tps vs) (.ADTV d tps' ws) := by
  intro n
  rw [hO.value_eq]
  dsimp only
  rw [hc]
  dsimp only
  by_cases hcd : c = d
  · subst hcd
    have h := hs rfl n
    rw [hO.value_eq] at h
    dsimp only at h
    rw [dite_eq_left rfl, h]
    simp [canonD]
  · rw [dite_eq_right hcd]; simp [canonD, hcd]

theorem eqC2_adt (hO : O.Sound) {c d : Id} {tps tps' : List Ty} {vs ws : List Value}
    (hc : sort_equality P c = none) (hd : sort_equality P d = none)
    (hs : c = d → EqC2 O P (.TupleV vs) (.TupleV ws)) :
    EqC2 O P (.ADTV c tps vs) (.ADTV d tps' ws) :=
  ⟨eqC_adt hO hc fun h => (hs h).1, eqC_adt hO hd fun h => (hs h.symm).2⟩

theorem eqC2_set (hO : O.Sound) {A B : Ty} {xs ys : List Value}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, EqC2 O P x y) : EqC2 O P (.SetV A xs) (.SetV B ys) :=
  ⟨fun n => value_eq_set_c hO.toSoundRest fun x hx y hy => ⟨(h x hx y hy).2 n, (h x hx y hy).1 n⟩,
    fun n => value_eq_set_c hO.toSoundRest fun y hy x hx => ⟨(h x hx y hy).1 n, (h x hx y hy).2 n⟩⟩

/-- The semantics compares maps by the type of keys of the first only. -/
theorem value_eq_map_right {O : Oracle} {P : Program} (hO : O.Sound) {k t k1 t1 k2 t2 : Ty} {xs ys : List MapEntry}
    {d e : Value} {n : Int} :
    O.value_eq P n (.MapV k t xs d) (.MapV k1 t1 ys e) =
      O.value_eq P n (.MapV k t xs d) (.MapV k2 t2 ys e) := by
  rw [hO.value_eq, hO.value_eq]

/-- Maps of types of keys that the program counts as infinite, whose keys, and whose values, the
semantics compares by their normal forms. -/
theorem eqC2_map (hO : O.Sound) {A B A' B' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hA : keysInf P A = true) (hA' : keysInf P A' = true)
    (hk : ∀ a b, a ∈ entryKeys xs ∨ a ∈ entryKeys ys → b ∈ entryKeys xs ∨ b ∈ entryKeys ys →
      EqC2 O P a b)
    (hv : ∀ a b, (a = d ∨ ∃ k, MapEntry.MapEntry k a ∈ xs) →
      (b = e ∨ ∃ k, MapEntry.MapEntry k b ∈ ys) → EqC2 O P a b) :
    EqC2 O P (.MapV A B xs d) (.MapV A' B' ys e) := by
  have ek : ∀ {l : List MapEntry} {x : MapEntry}, x ∈ l → entryKey x ∈ entryKeys l := by
    rintro l ⟨a, b⟩ h; exact mem_entryKeys h
  have ev : ∀ {l : List MapEntry} {a δ : Value}, (a = δ ∨ ∃ x ∈ l, a = entryVal x) →
      a = δ ∨ ∃ k, MapEntry.MapEntry k a ∈ l := by
    rintro l a δ (h | ⟨⟨k, b⟩, hm, rfl⟩)
    · exact .inl h
    · exact .inr ⟨k, hm⟩
  refine ⟨fun n => value_eq_map_c hO.toSoundRest hA (fun x hx y hy => ?_)
      (fun a b ha hb => (hv a b (ev ha) (ev hb)).1 n),
    fun n => value_eq_map_c hO.toSoundRest hA' (fun x hx y hy => ?_)
      (fun a b ha hb => (hv b a (ev hb) (ev ha)).2 n)⟩
  · exact (hk _ _ ((List.mem_append.mp hx).imp ek ek) ((List.mem_append.mp hy).imp ek ek)).1 n
  · exact (hk _ _ ((List.mem_append.mp hx).symm.imp ek ek)
      ((List.mem_append.mp hy).symm.imp ek ek)).1 n

theorem has_foV_fov {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hE : FoCtors E T) {k : LK} {v : Value} (h : Has T Cd k v) (hk : fovK E k = true) : FoV v := by
  induction h with
  | prim hp => exact .prim hp
  | tupleNil => exact .tuple (by simp)
  | tupleCons _ _ ih ihr =>
    simp only [fovK, fovKs, Bool.and_eq_true] at hk
    refine .tuple fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ih hk.1
    · exact foV_tuple (ihr hk.2) x hx
  | data hc _ _ ih => exact .adt (foV_tuple (ih (fovKs_of_foKs (hE.2 _ _ _ _ hc hk))))
  | mset _ _ _ _ ih => exact .set fun x hx => ih x hx hk
  | mmap _ _ _ _ _ _ _ ihk ihw ihd =>
    simp only [fovK, Bool.and_eq_true] at hk
    exact .map (ihd hk.2) (fun a b hm => ihk a b hm hk.1) fun a b hm => ihw a b hm hk.2
  | tupd _ ih => exact .tuple (foV_tuple (ih hk))
  | any | code | fn | truth => simp [fovK] at hk
  | _ => exact .prim rfl

theorem has_foV {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hE : FoCtors E T) {k : LK} {v : Value} (h : Has T Cd k v) (hk : foK E k = true) : FoV v :=
  has_foV_fov hE h (fovK_of_foK hk)

/-- The datatypes of `E` have no equality of their own in the program `P`. -/
def NoOwnEq (E : Id → Bool) (T : Id → List Ty → Option (Id × List LK)) (P : Program) : Prop :=
  ∀ c s tps ks, T c tps = some (s, ks) → E s = true → sort_equality P c = none

theorem eqC2_has_step (hO : O.Sound) {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} (hE : ElCtors E T) (hs : NoOwnEq E T P) : ∀ (n : Nat) {k : LK}
    {a b : Value}, sizeOf a < n → sizeOf b < n → elK E k = true → Has T Cd k a → Has T Cd k b →
      EqC2 O P a b
  | 0, _, _, _, h, _, _, _, _ => by omega
  | n + 1, k, a, b, na, nb, hk, ha, hb => by
    have ih : ∀ {k : LK} {a b : Value}, sizeOf a < n → sizeOf b < n → elK E k = true →
        Has T Cd k a → Has T Cd k b → EqC2 O P a b := fun na nb hk ha hb =>
      eqC2_has_step hO hE hs n na nb hk ha hb
    cases ha with
    | tupleNil => cases hb; exact eqC2_tuple_nil hO
    | tupleCons h hr =>
      simp only [elK, elKs, Bool.and_eq_true] at hk
      cases hb with
      | tupleCons h' hr' =>
        simp at na nb
        exact eqC2_tuple_cons hO (ih (by omega) (by omega) hk.1 h h')
          (ih (k := .tuple _) (by simp; omega) (by simp; omega) hk.2 hr hr')
    | @data _ _ tps _ _ hc h =>
      cases hb with
      | @data _ _ tps' _ _ hc' h' =>
        have p1 : 1 ≤ sizeOf tps := by cases tps <;> simp; omega
        have p2 : 1 ≤ sizeOf tps' := by cases tps' <;> simp; omega
        simp at na nb
        refine eqC2_adt hO (hs _ _ _ _ hc hk) (hs _ _ _ _ hc' hk) fun e => ?_
        subst e
        obtain rfl := hE.1 hc hc'
        rw [hc] at hc'; cases hc'
        exact ih (k := .tuple _) (by simp; omega) (by simp; omega) (hE.2 _ _ _ _ hc hk) h h'
    | @mset e _ _ _ h _ _ =>
      cases hb with
      | mset h' _ _ =>
        simp at na nb
        exact eqC2_set hO fun x hx y hy => by
          have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy
          exact ih (k := e) (by omega) (by omega) hk (h x hx) (h' y hy)
    | @mmap k w _ _ _ _ xs d h1 h2 h3 hA _ _ _ =>
      simp only [elK, Bool.and_eq_true] at hk
      cases hb with
      | @mmap _ _ _ _ _ _ ys e h1' h2' h3' hA' _ _ _ =>
        simp at na nb
        obtain ⟨T0, hT0, hc⟩ := (Option.any_eq_true _ _).mp hk.1.2
        refine eqC2_map hO (keysInf_of_erase (hA T0 hT0) hc) (keysInf_of_erase (hA' T0 hT0) hc)
          (fun a b ha hb => ?_) (fun a b ha hb => ?_)
        · have key : ∀ {a}, (a ∈ entryKeys xs ∨ a ∈ entryKeys ys) → sizeOf a < n ∧ Has T Cd k a := by
            rintro a (ha | ha)
            · obtain ⟨w, hm⟩ := entryKeys_mem ha
              have := List.sizeOf_lt_of_mem hm; simp at this
              exact ⟨by omega, h1 _ _ hm⟩
            · obtain ⟨w, hm⟩ := entryKeys_mem ha
              have := List.sizeOf_lt_of_mem hm; simp at this
              exact ⟨by omega, h1' _ _ hm⟩
          exact ih (key ha).1 (key hb).1 hk.1.1 (key ha).2 (key hb).2
        · have va : sizeOf a < n ∧ Has T Cd w a := by
            rcases ha with rfl | ⟨k, hm⟩
            · exact ⟨by omega, h3⟩
            · have := List.sizeOf_lt_of_mem hm; simp at this
              exact ⟨by omega, h2 _ _ hm⟩
          have vb : sizeOf b < n ∧ Has T Cd w b := by
            rcases hb with rfl | ⟨k, hm⟩
            · exact ⟨by omega, h3'⟩
            · have := List.sizeOf_lt_of_mem hm; simp at this
              exact ⟨by omega, h2' _ _ hm⟩
          exact ih va.1 vb.1 hk.2 va.2 vb.2
    | prim | any | code | fn | tupd | truth => simp [elK] at hk
    | _ => cases hb; constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]

/-- The semantics compares values of a kind of elements by their normal forms. -/
theorem eqC2_has (hO : O.Sound) {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} (hE : ElCtors E T) (hs : NoOwnEq E T P) {k : LK} {a b : Value}
    (hk : elK E k = true) (ha : Has T Cd k a) (hb : Has T Cd k b) : EqC2 O P a b :=
  eqC2_has_step hO hE hs (max (sizeOf a) (sizeOf b) + 1) (by omega) (by omega) hk ha hb

namespace Own

theorem rels_eqC2 (hO : O.Sound) {R : LK → Value → Value → Prop}
    (hR : ∀ k, clK E F k = true → ∀ {a a' b b'}, R k a a' → R k b b' → EqC2 O P a' b') :
    ∀ {ks : List LK} {xs as ys bs : List Value}, clKs E F ks = true → Rels R ks xs as →
      Rels R ks ys bs → EqC2 O P (.TupleV as) (.TupleV bs)
  | [], xs, as, ys, bs, _, h1, h2 => by
    cases xs <;> cases as <;> simp only [Rels] at h1
    cases ys <;> cases bs <;> simp only [Rels] at h2
    exact eqC2_tuple_nil hO
  | k :: ks, xs, as, ys, bs, hk, h1, h2 => by
    cases xs <;> cases as <;> simp only [Rels] at h1
    cases ys <;> cases bs <;> simp only [Rels] at h2
    simp only [clKs, Bool.and_eq_true] at hk
    exact eqC2_tuple_cons hO (hR _ hk.1 h1.1 h2.1) (rels_eqC2 hO hR hk.2 h1.2 h2.2)

theorem vkF_eqC2 (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ClCtors E F K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {R : LK → Value → Value → Prop}
    (hR : ∀ k, clK E F k = true → ∀ {a a' b b'}, R k a a' → R k b b' → EqC2 O P a' b') {k : LK}
    (hk : clK E F k = true) {a a' b b' : Value} (h1 : VKF K C CT R k a a')
    (h2 : VKF K C CT R k b b') : EqC2 O P a' b' := by
  cases k <;> simp only [clK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case int | bool =>
    obtain ⟨⟨i, rfl⟩, rfl⟩ := h1
    obtain ⟨⟨j, rfl⟩, rfl⟩ := h2
    constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]
  case bv | str =>
    obtain ⟨⟨i, rfl, -⟩, rfl⟩ := h1
    obtain ⟨⟨j, rfl, -⟩, rfl⟩ := h2
    constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]
  case real =>
    obtain ⟨⟨i, _, rfl, -⟩, rfl⟩ := h1
    obtain ⟨⟨j, _, rfl, -⟩, rfl⟩ := h2
    constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]
  case data s =>
    cases h1 with
    | mk hc hks hr =>
    cases h2 with
    | mk hc' hks' hr' =>
    refine eqC2_adt hO (hne _) (hne _) fun e => ?_
    subst e
    obtain rfl := hK _ _ _ _ _ hc hc'
    obtain rfl := hE.1 hks hks'
    rw [hks] at hks'; cases hks'
    exact rels_eqC2 hO hR (hE.2.2 _ _ _ _ hks hk) hr hr'
  case wrap c =>
    obtain ⟨i, _, rfl, rfl⟩ := h1
    obtain ⟨j, _, rfl, rfl⟩ := h2
    refine eqC2_adt hO (hne _) (hne _) fun _ => eqC2_tuple_cons hO ?_ (eqC2_tuple_nil hO)
    constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]
  case char | sbv | fp =>
    obtain ⟨i, rfl, rfl, -⟩ := h1
    obtain ⟨j, rfl, rfl, -⟩ := h2
    constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]
  case rm =>
    obtain ⟨i, rfl, rfl⟩ := h1
    obtain ⟨j, rfl, rfl⟩ := h2
    constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]
  case code g =>
    cases (h1 : CodeR _ _ _) with | mk _ _ =>
    cases (h2 : CodeR _ _ _) with | mk _ _ =>
    constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]
  case unit =>
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact eqC2_tuple_nil hO
  case tuple ks =>
    cases a <;> cases a' <;> try exact h1.elim
    cases b <;> cases b' <;> try exact h2.elim
    exact rels_eqC2 hO hR hk h1 h2
  case mset A e =>
    cases a <;> cases a' <;> try exact h1.elim
    cases b <;> cases b' <;> try exact h2.elim
    refine eqC2_set hO fun x hx y hy => ?_
    obtain ⟨_, _, r⟩ := h1.2 x hx
    obtain ⟨_, _, r'⟩ := h2.2 y hy
    exact hR _ hk r r'
  case mmap A B k w =>
    cases a <;> cases a' <;> try exact h1.elim
    rename_i xs d _ _ xs' d'
    cases b <;> cases b' <;> try exact h2.elim
    rename_i ys e _ _ ys' e'
    have l1 := K.looks_inf h1 hk.1.2
    have l2 := K.looks_inf h2 hk.1.2
    obtain ⟨t1, -⟩ := h1
    obtain ⟨t2, -⟩ := h2
    replace h1 := l1
    replace h2 := l2
    refine eqC2_map hO (CMap.keyTag_keysInf t1 hk.1.2 hP) (CMap.keyTag_keysInf t2 hk.1.2 hP)
      (fun a b ha hb => ?_) (fun a b ha hb => ?_)
    · have key : ∀ {a}, (a ∈ entryKeys xs' ∨ a ∈ entryKeys ys') → ∃ x, R k x a := by
        rintro a (ha | ha)
        · obtain ⟨x, -, r, -⟩ := h1.2.2.1 _ ha; exact ⟨x, r⟩
        · obtain ⟨x, -, r, -⟩ := h2.2.2.1 _ ha; exact ⟨x, r⟩
      obtain ⟨_, r⟩ := key ha
      obtain ⟨_, r'⟩ := key hb
      exact hR _ (elK_clK hE.2.1 hk.1.1) r r'
    · have va : ∃ x, R w x a := by
        rcases ha with rfl | ⟨k, hm⟩
        · exact ⟨_, h1.1⟩
        · exact h1.2.2.2 _ _ hm
      have vb : ∃ x, R w x b := by
        rcases hb with rfl | ⟨k, hm⟩
        · exact ⟨_, h2.1⟩
        · exact h2.2.2.2 _ _ hm
      obtain ⟨_, r⟩ := va
      obtain ⟨_, r'⟩ := vb
      exact hR _ hk.2 r r'

theorem vkn_eqC2 (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ClCtors E F K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) : ∀ (n : Nat) (k : LK), clK E F k = true →
      ∀ {a a' b b' : Value}, VKn K C CT n k a a' → VKn K C CT n k b b' → EqC2 O P a' b'
  | 0, _, _, _, _, _, _, h, _ => h.elim
  | n + 1, _, hk, _, _, _, _, h1, h2 => vkF_eqC2 hO hK hE hne hP (vkn_eqC2 hO hK hE hne hP n) hk h1 h2

/-- The semantics compares what values of a kind of `clK` are lowered to by their normal
forms. -/
theorem eqC2_cl (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ClCtors E F K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {k : LK} (hk : clK E F k = true)
    {a a' b b' : Value} (h1 : VK K C k a a' CT) (h2 : VK K C k b b' CT) : EqC2 O P a' b' := by
  obtain ⟨n, h1⟩ := vk_iff_vkw.mp h1
  obtain ⟨m, h2⟩ := vk_iff_vkw.mp h2
  exact vkn_eqC2 hO hK hE hne hP (max n m) k hk (vkn_le (Nat.le_max_left _ _) h1)
    (vkn_le (Nat.le_max_right _ _) h2)

/-- The semantics compares what values of a kind of elements are lowered to by their normal
forms. -/
theorem eqC2_low (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {k : LK} (hk : elK E k = true)
    {a a' b b' : Value} (h1 : VK K C k a a' CT) (h2 : VK K C k b b' CT) : EqC2 O P a' b' :=
  eqC2_cl hO hK hE.cl hne hP (elK_clK (fun _ h => h) hk) h1 h2

/-- The semantics compares bit-vectors by their normal forms. -/
theorem eqC2_bvv (hO : O.Sound) {s s' : Bool} {w w' x y : Int} :
    EqC2 O P (.BVV s w x) (.BVV s' w' y) := by
  constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]

/-- What a key of a kind of elements is lowered to, or a key of the tables of the kind that no key is
lowered to (`LK.tabExtra`). -/
def LowKey (K : CMap) (C : Codes) (CT : DCodes) (k : LK) (a' : Value) : Prop :=
  (∃ a, VK K C k a a' CT) ∨ a' ∈ k.tabExtra

/-- `eqC2_low`, where keys may also be keys of tables that no key is lowered to. -/
theorem eqC2_lowKey (hO : O.Sound) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {k : LK}
    (hk : elK E k = true) {a' b' : Value} (h1 : LowKey K C CT k a') (h2 : LowKey K C CT k b') :
    EqC2 O P a' b' := by
  have hx : ∀ {c'}, c' ∈ k.tabExtra → ∃ w i, c' = .BVV false w i := fun h => by
    cases k <;> simp only [LK.tabExtra, List.mem_map, List.not_mem_nil] at h <;>
      obtain ⟨i, -, rfl⟩ := h <;> exact ⟨_, i, rfl⟩
  have hv : ∀ {c c' d'}, d' ∈ k.tabExtra → VK K C k c c' CT → ∃ w i, c' = .BVV false w i :=
    fun hm h => by
      cases k <;> simp only [LK.tabExtra, List.mem_map, List.not_mem_nil] at hm
      · simp only [VK] at h
        obtain ⟨x, -, rfl, -⟩ := h
        exact ⟨_, _, rfl⟩
      · simp only [VK] at h
        obtain ⟨m, -, rfl⟩ := h
        exact ⟨_, _, rfl⟩
  rcases h1 with ⟨a, h1⟩ | h1 <;> rcases h2 with ⟨b, h2⟩ | h2
  · exact eqC2_low hO hK hE hne hP hk h1 h2
  · obtain ⟨_, _, rfl⟩ := hv h2 h1
    obtain ⟨_, _, rfl⟩ := hx h2
    exact eqC2_bvv hO
  · obtain ⟨_, _, rfl⟩ := hv h1 h2
    obtain ⟨_, _, rfl⟩ := hx h1
    exact eqC2_bvv hO
  · obtain ⟨_, _, rfl⟩ := hx h1
    obtain ⟨_, _, rfl⟩ := hx h2
    exact eqC2_bvv hO

theorem rels_foV {R : LK → Value → Value → Prop}
    (hR : ∀ k, clK E F k = true → ∀ {a a'}, R k a a' → FoV a') :
    ∀ {ks : List LK} {xs as : List Value}, clKs E F ks = true → Rels R ks xs as → ∀ a ∈ as, FoV a
  | [], xs, as, _, h => by cases xs <;> cases as <;> simp only [Rels] at h; simp
  | k :: ks, xs, as, hk, h => by
    cases xs <;> cases as <;> simp only [Rels] at h
    simp only [clKs, Bool.and_eq_true] at hk
    exact List.forall_mem_cons.2 ⟨hR _ hk.1 h.1, rels_foV hR hk.2 h.2⟩

theorem vkn_foV (hE : ClCtors E F K.kinds) : ∀ (n : Nat) (k : LK), clK E F k = true →
    ∀ {a a' : Value}, VKn K C CT n k a a' → FoV a'
  | 0, _, _, _, _, h => h.elim
  | n + 1, k, hk, a, a', h => by
    have hR := vkn_foV hE n
    simp only [VKn] at h
    cases k <;> simp only [clK, Bool.false_eq_true, Bool.and_eq_true] at hk
    case int | bool => obtain ⟨⟨i, rfl⟩, rfl⟩ := h; exact .prim rfl
    case bv | str => obtain ⟨⟨i, rfl, -⟩, rfl⟩ := h; exact .prim rfl
    case real => obtain ⟨⟨i, _, rfl, -⟩, rfl⟩ := h; exact .prim rfl
    case data s => cases h with | mk hc hks hr => exact .adt (rels_foV hR (hE.2.2 _ _ _ _ hks hk) hr)
    case wrap c =>
      obtain ⟨i, _, rfl, rfl⟩ := h
      exact .adt fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact .prim rfl
    case char | sbv | fp => obtain ⟨i, rfl, rfl, -⟩ := h; exact .prim rfl
    case rm => obtain ⟨i, rfl, rfl⟩ := h; exact .prim rfl
    case code g => cases (h : CodeR _ _ _) with | mk _ _ => exact .prim rfl
    case unit => obtain ⟨rfl, rfl⟩ := h; exact .tuple (by simp)
    case tuple ks =>
      cases a <;> cases a' <;> try exact h.elim
      exact .tuple (rels_foV hR hk h)
    case mset A e =>
      cases a <;> cases a' <;> try exact h.elim
      exact .set fun x hx => let ⟨_, _, r⟩ := h.2 x hx; hR _ hk r
    case mmap A B k w =>
      cases a <;> cases a' <;> try exact h.elim
      replace h := K.looks_inf h hk.1.2
      exact .map (hR _ hk.2 h.1)
        (fun k v hm => let ⟨_, _, r, _⟩ := h.2.2.1 k (by rw [entryKeys_eq_map]; exact List.mem_map.mpr ⟨_, hm, rfl⟩); hR _ (elK_clK hE.2.1 hk.1.1) r)
        (fun k v hm => let ⟨_, r⟩ := h.2.2.2 k v hm; hR _ hk.2 r)

/-- What values of a kind of `clK` are lowered to is first-order. -/
theorem cl_foV (hE : ClCtors E F K.kinds) {k : LK} (hk : clK E F k = true) {a a' : Value}
    (h : VK K C k a a' CT) : FoV a' :=
  let ⟨n, h⟩ := vk_iff_vkw.mp h
  vkn_foV hE n k hk h

/-- What values of a kind of elements are lowered to is first-order. -/
theorem vk_foV (hE : ElCtors E K.kinds) {k : LK} (hk : elK E k = true) {a a' : Value}
    (h : VK K C k a a' CT) : FoV a' :=
  cl_foV hE.cl (elK_clK (fun _ h => h) hk) h

end Own

end Low

end Inox.Lowered
