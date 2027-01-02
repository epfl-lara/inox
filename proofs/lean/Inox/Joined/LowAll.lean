/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LowKinds
public import Inox.TypedTerms.SetParts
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
# One lowering along types

`lowA` lowers a value of the input along its type: through the components of tuples, the elements
of sets, the entries of maps, the wrappers of type parameters, the codes of function values and the
fields of datatypes, which may be of any of these types, at the type arguments of the datatype. A
value of a type that has a kind (`kA`), and its normal form for the equality of the semantics, is
related by it to what it is lowered to (`lowA_vk`), which is a value of the type that `lowTy`
gives (`lowA_hasV`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)
open Inox.Encoded (IsPrim)

/-! ## Values that are lowered to one normal form -/

/-- What `R` relates `x` to, it relates to each value of the same normal form that it relates to
something. -/
def RightD (R : Value → Value → Prop) : Prop :=
  ∀ x x' y y', R x x' → R y y' → canonD x' = canonD y' → R x y'

theorem pm_rightD {R : Value → Value → Prop} (hR : RightD R) {A A' : Ty} {xs xs' ys ys' : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys') (he : canonD (.SetV A xs') = canonD (.SetV A' ys')) :
    Pm R xs ys' := by
  obtain ⟨h1, h2⟩ := canonD_set_eq.mp he
  refine ⟨fun x hm => ?_, fun y' hm => ?_⟩
  · obtain ⟨x', hx', r⟩ := hx.1 x hm
    obtain ⟨y', hy', e⟩ := h1 x' hx'
    obtain ⟨y, -, r'⟩ := hy.2 y' hy'
    exact ⟨y', hy', hR _ _ _ _ r r' e.symm⟩
  · obtain ⟨x', hx', e⟩ := h2 y' hm
    obtain ⟨x, hx2, r⟩ := hx.2 x' hx'
    obtain ⟨y, -, r'⟩ := hy.2 y' hm
    exact ⟨x, hx2, hR _ _ _ _ r r' e⟩

theorem lookRel_rightD {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (lk : LeftD Rk)
    (rk : RightD Rk) (lw : LeftD Rw) (rw' : RightD Rw) {A B A' B' : Ty}
    {xs xs' ys ys' : List MapEntry} {d d' e e' : Value} (hx : LookRel Rk Rw xs d xs' d')
    (hy : LookRel Rk Rw ys e ys' e')
    (he : canonD (.MapV A B xs' d') = canonD (.MapV A' B' ys' e')) : LookRel Rk Rw xs d ys' e' := by
  have hg := mget_canonD he
  have hR : ∀ a', ∃ b, Rw b (mget ys' e' a') := fun a' => by
    rcases mget_mem ys' e' a' with h | ⟨b, h, -⟩
    · exact ⟨e, by rw [h]; exact hy.1⟩
    · exact hy.2.2.2 _ _ h
  have hT : ∀ {v a'}, Rw v (mget xs' d' a') → Rw v (mget ys' e' a') := fun {v a'} h =>
    let ⟨_, h'⟩ := hR a'
    rw' _ _ _ _ h h' (hg a')
  refine ⟨rw' _ _ _ _ hx.1 hy.1 (canonD_map_get.mp he).1, fun a ha hn => ?_, fun a' ha => ?_,
    hy.2.2.2⟩
  · obtain ⟨a', r1, r2⟩ := hx.2.1 a ha hn
    exact ⟨a', r1, hT r2⟩
  · obtain ⟨a, fa, r1, -⟩ := hy.2.2.1 a' ha
    by_cases h0 : ∃ b' ∈ entryKeys xs', canonD b' = canonD a'
    · obtain ⟨b', hb, e1⟩ := h0
      obtain ⟨b, fb, r2, r3⟩ := hx.2.2.1 b' hb
      exact ⟨b, fb, rk _ _ _ _ r2 r1 e1, hT (by rwa [mget_congr e1] at r3)⟩
    · refine ⟨a, fa, r1, hT ?_⟩
      by_cases h1 : canonD (mget xs d a) = canonD d
      · rw [mget_none h0]; exact lw _ _ _ hx.1 h1.symm
      · obtain ⟨b, hb, e1⟩ : ∃ b ∈ entryKeys xs, canonD b = canonD a := by
          by_contra h2; exact h1 (by rw [mget_none h2])
        obtain ⟨b', r2, r3⟩ := hx.2.1 b hb (by rwa [mget_congr e1])
        rwa [mget_congr e1, mget_congr ((hk _ _ _ _ fa fa (lk _ _ _ r2 e1) r1).mp rfl)] at r3

/-- `lookRel_rightD` at tables. -/
theorem tab_rightD {Rk Rw : Value → Value → Prop} (rw' : RightD Rw) {L X : List Value}
    (hLp : ∀ a ∈ L, IsPrim a = true) {A B A' B' : Ty}
    {xs xs' ys ys' : List MapEntry} {d d' e e' : Value} (hx : TabRel Rk Rw L X xs d xs' d')
    (hy : TabRel Rk Rw L X ys e ys' e')
    (he : canonD (.MapV A B xs' d') = canonD (.MapV A' B' ys' e')) : TabRel Rk Rw L X xs d ys' e' := by
  have hg := mget_canonD he
  rw [tabRel_iff hLp] at hx hy ⊢
  have hR : ∀ a', ∃ b, Rw b (mget ys' e' a') := fun a' => by
    rcases mget_mem ys' e' a' with h | ⟨b, h, -⟩
    · rw [h]; exact hy.2.2.2.1
    · exact hy.2.2.2.2 _ _ h
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2⟩
  · obtain ⟨a, fa, r1, r2⟩ := hx.1 a' ha
    obtain ⟨_, h'⟩ := hR a'
    exact ⟨a, fa, r1, rw' _ _ _ _ r2 h' (hg a')⟩
  · obtain ⟨a', hm, r1, r2⟩ := hx.2.1 a ha hn
    obtain ⟨_, h'⟩ := hR a'
    exact ⟨a', hm, r1, rw' _ _ _ _ r2 h' (hg a')⟩

theorem mapLooks_rightD {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (lk : LeftD Rk)
    (rk : RightD Rk) (lw : LeftD Rw) (rw' : RightD Rw) {T : Option Ty} {k : LK} {A B A' B' : Ty}
    {xs xs' ys ys' : List MapEntry} {d d' e e' : Value} (hx : MapLooks Rk Rw T k xs d xs' d')
    (hy : MapLooks Rk Rw T k ys e ys' e')
    (he : canonD (.MapV A B xs' d') = canonD (.MapV A' B' ys' e')) :
    MapLooks Rk Rw T k xs d ys' e' := by
  cases hL : Lowered.tabAt T k
  · rw [mapLooks_none hL] at hx hy ⊢; exact lookRel_rightD hk lk rk lw rw' hx hy he
  · rw [mapLooks_some hL] at hx hy ⊢; exact tab_rightD rw' (fun _ => tabAt_prim hL) hx hy he

section RightD
variable {K : CMap} {C : Codes} {CT : DCodes} {E P : Id → Bool}

theorem rels_rightD {R : LK → Value → Value → Prop} (hR : ∀ k, keysFo E P k = true → RightD (R k)) :
    ∀ {ks : List LK} {xs xs' ys ys' : List Value}, keysFos E P ks = true → Own.Rels R ks xs xs' →
      Own.Rels R ks ys ys' → canonDs xs' = canonDs ys' → Own.Rels R ks xs ys'
  | [], [], [], [], [], _, _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, hk, hx, hy, h => by
    simp only [canonDs, List.cons.injEq] at h
    simp only [keysFos, Bool.and_eq_true] at hk
    exact ⟨hR _ hk.1 _ _ _ _ hx.1 hy.1 h.1, rels_rightD hR hk.2 hx.2 hy.2 h.2⟩
  | [], _ :: _, _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, h, _, _
  | _ :: _, [], _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, h, _, _ => h.elim
  | [], [], [], _ :: _, _, _, _, h, _ | [], [], [], [], _ :: _, _, _, h, _
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h, _ => h.elim

theorem vkn_rightD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hFn : KindsFn K.kinds)
    (hKeep : ∀ k, foK E k = true → KeepsD fun a b => Own.VK K C k a b CT)
    (hKeys : ∀ c s tps ks, K.kinds c tps = some (s, ks) → P s = true →
      keysFos E P ks = true) :
    ∀ (n : Nat) (k : LK), keysFo E P k = true → RightD (Own.VKn K C CT n k)
  | 0, _, _ => fun _ _ _ _ h _ _ => h.elim
  | n + 1, k, hf => by
    have ih := vkn_rightD hK hFn hKeep hKeys n
    intro x x' y y' hx hy he
    cases k
    case any => simp [keysFo] at hf
    case data s =>
      cases hx with
      | mk hc hk hs =>
        cases hy with
        | mk hc' hk' hs' =>
          simp only [canonD, Value.ADTV.injEq, true_and] at he
          obtain ⟨rfl, he⟩ := he
          obtain rfl := hK _ _ _ _ _ hc hc'
          obtain rfl := hFn hk hk'
          rw [hk] at hk'; cases hk'
          exact .mk hc hk (rels_rightD ih (hKeys _ _ _ _ hk hf) hs hs' he)
    case tuple ks =>
      cases x <;> cases x' <;> try exact hx.elim
      cases y <;> cases y' <;> try exact hy.elim
      simp only [canonD, Value.TupleV.injEq] at he
      exact rels_rightD ih hf hx hy he
    case tupd c ks =>
      cases x <;> cases x' <;> try exact hx.elim
      cases y <;> cases y' <;> try exact hy.elim
      simp only [canonD, Value.ADTV.injEq, true_and] at he
      exact ⟨hy.1, rels_rightD ih hf hx.2 hy.2 he.2⟩
    case mset A e =>
      cases x <;> cases x' <;> try exact hx.elim
      cases y <;> cases y' <;> try exact hy.elim
      exact pm_rightD (ih e hf) hx hy he
    case mmap A B k w =>
      cases x <;> cases x' <;> try exact hx.elim
      cases y <;> cases y' <;> try exact hy.elim
      simp only [keysFo, Bool.and_eq_true] at hf
      exact ⟨hy.1, mapLooks_rightD (fun _ _ _ _ fa fb h1 h2 => hKeep k hf.1.1 _ _ _ _ fa fb
        (Own.vk_iff_vkw.mpr ⟨n, h1⟩) (Own.vk_iff_vkw.mpr ⟨n, h2⟩)) (Own.vkn_leftD n k) (ih k hf.1.2)
        (Own.vkn_leftD n w) (ih w hf.2) hx.2 hy.2 he⟩
    case wrap w =>
      obtain ⟨i, tps, rfl, rfl⟩ := hx
      obtain ⟨i', tps', rfl, rfl⟩ := hy
      simp only [canonD, canonDs, Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq, true_and,
        and_true] at he
      subst he
      exact ⟨_, _, rfl, rfl⟩
    case fn g m =>
      have h0 := hx
      obtain ⟨j, ps, -, rfl, -⟩ := hx
      rw [canonD_clo_eq he]; exact h0
    case code g =>
      have h0 := hx
      cases (hx : Own.CodeR _ _ _) with
      | mk hj hb => rw [canonD_prim_eq rfl he]; exact h0
    case unit =>
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hy
      exact ⟨rfl, rfl⟩
    all_goals
      have hp : IsPrim x' = true := by
        first
          | (rw [hx.2]; exact hx.1)
          | (obtain ⟨⟨_, rfl⟩, rfl⟩ := hx; rfl)
          | (obtain ⟨_, _, rfl⟩ := hx; rfl)
          | (obtain ⟨⟨_, rfl, -⟩, rfl⟩ := hx; rfl)
          | (obtain ⟨⟨_, _, rfl, -⟩, rfl⟩ := hx; rfl)
          | (obtain ⟨_, _, rfl, -⟩ := hx; rfl)
      rw [canonD_prim_eq hp he]; exact hx

/-- Where no representatives are chosen, the values of kinds with an equality are lowered to equal
values where they are equal. -/
theorem vk_keepsD {E : Id → Bool} {K : CMap} {C : Codes} (hrp : C.Plain) {CT : DCodes}
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds) {k : LK} (hk : foK E k = true) :
    KeepsD fun a a' => VK K C k a a' CT := by
  simpa only [vk_own hrp] using Own.vk_keepsD hK hE hk

/-- At the kinds of maps with first-order keys, a value is lowered to each of the values of one normal
form that values of the kind are lowered to. -/
theorem vk_rightD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hFn : KindsFn K.kinds)
    (hKeep : ∀ k, foK E k = true → KeepsD fun a b => VK K C k a b CT)
    (hKeys : ∀ c s tps ks, K.kinds c tps = some (s, ks) → P s = true →
      keysFos E P ks = true) {k : LK}
    (hr : C.Plain) (hf : keysFo E P k = true) : RightD fun a b => VK K C k a b CT := by
  simp only [vk_own hr] at hKeep ⊢
  intro x x' y y' h1 h2 he
  obtain ⟨n, h1⟩ := Own.vk_iff_vkw.mp h1
  obtain ⟨m, h2⟩ := Own.vk_iff_vkw.mp h2
  exact Own.vk_iff_vkw.mpr ⟨max n m, vkn_rightD hK hFn hKeep hKeys _ k hf _ _ _ _
    (Own.vkn_le (Nat.le_max_left _ _) h1) (Own.vkn_le (Nat.le_max_right _ _) h2) he⟩

end RightD

theorem keyCls_filter {c : Value} {p : MapEntry → Bool} {es : List MapEntry}
    (h : ∀ e, canonD (entryKey e) = c → p e = true) : Lowered.keyCls c (es.filter p) = Lowered.keyCls c es := by
  simp only [Lowered.keyCls, List.filter_filter]
  refine List.filter_congr fun e _ => ?_
  by_cases he : canonD (entryKey e) = c
  · simp [he, h e he]
  · simp [he]

/-- The entries of keys that come earlier don't change the lookups. -/
theorem mget_dedupE (d a : Value) : ∀ es : List MapEntry, mget (dedupE es) d a = mget es d a := by
  have key : ∀ es : List MapEntry,
      (Lowered.keyCls (canonD a) (dedupE es)).head? = (Lowered.keyCls (canonD a) es).head? := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [dedupE, dedupTr] at ih ⊢
      by_cases he : canonD (entryKey e) = canonD a
      · simp [Lowered.keyCls, he]
      · have h1 : ∀ l : List MapEntry, Lowered.keyCls (canonD a) (e :: l) = Lowered.keyCls (canonD a) l := fun l => by
          simp [Lowered.keyCls, he]
        rw [h1, h1, keyCls_filter (fun e' h' => by simpa using fun h => he (h.symm.trans h')), ih]
  intro es
  simp only [mget, clsVal, key es]

/-- Dropping the entries of keys that come earlier keeps the lookups that `LookRel` relates. -/
theorem lookRel_dedup {Rk Rw : Value → Value → Prop} {es es' : List MapEntry} {d d' : Value}
    (h : LookRel Rk Rw es d es' d') : LookRel Rk Rw es d (dedupE es') d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun a ha hn => ?_, fun a' ha => ?_, fun a' b' hm => h4 a' b' (dedupTr_sub _ hm)⟩
  · obtain ⟨a', r1, r2⟩ := h2 a ha hn
    exact ⟨a', r1, by rwa [mget_dedupE]⟩
  · have ha' : a' ∈ entryKeys es' := by
      obtain ⟨w, hw⟩ := entryKeys_mem ha
      rw [entryKeys_eq_map]
      exact List.mem_map.mpr ⟨_, dedupTr_sub _ hw, rfl⟩
    obtain ⟨a, r0, r1, r2⟩ := h3 a' ha'
    exact ⟨a, r0, r1, by rwa [mget_dedupE]⟩

theorem tabRel_dedup {Rk Rw : Value → Value → Prop} {L X : List Value} (hLp : ∀ a ∈ L, IsPrim a = true)
    {es es' : List MapEntry} {d d' : Value}
    (h : TabRel Rk Rw L X es d es' d') : TabRel Rk Rw L X es d (dedupE es') d' := by
  rw [tabRel_iff hLp] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, fun a' ha => ?_, h4,
    fun a' b' hm => h5 a' b' (dedupTr_sub _ hm)⟩
  · obtain ⟨a, f, r1, r2⟩ := h1 a' ha
    exact ⟨a, f, r1, by rwa [mget_dedupE]⟩
  · obtain ⟨a', hm, r1, r2⟩ := h2 a ha hn
    exact ⟨a', hm, r1, by rwa [mget_dedupE]⟩
  · obtain ⟨w, hw⟩ := entryKeys_mem ha
    exact h3 a' (by rw [entryKeys_eq_map]; exact List.mem_map.mpr ⟨_, dedupTr_sub _ hw, rfl⟩)

section Main
variable [Inox.Bridge.FunTyping] {K : CMap} {C : Codes} {CT : DCodes}
  {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
  {Kc : Id → List Ty → Option Id} {τ τs : List (Id × Id)} {M : List (Ty × Id)}
  {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id} {D : List Data}

/-- A construction of a datatype, or its normal form, has fields of the types of the fields of its
constructor, or normal forms of such. -/
theorem rep_adt {s : Id} {tps : List Ty} {y : Value} (h : Rep cs ss (.ADTType s tps) y) :
    ∃ c t ys fs tparams inv eq, y = .ADTV c t ys ∧ (t = erase_all tps ∨ t = []) ∧
      lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s tparams inv eq) ∧ tparams.length = tps.length ∧
      List.Forall₂ (Rep cs ss) (fieldsAt cs ss s tps c) ys := by
  obtain ⟨v, h, hy⟩ := h
  cases h with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
    have key : ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
        List.Forall₂ (Rep cs ss) (fs.map paramTy) vs ∧
          List.Forall₂ (Rep cs ss) (fs.map paramTy) (canonDs vs) := by
      intro fs
      induction fs with
      | nil => intro vs h; cases h; exact ⟨.nil, .nil⟩
      | cons p fs ih =>
        intro vs h
        cases h with
        | cons h hs => exact ⟨.cons (rep_self h) (ih hs).1, .cons (rep_canon h) (ih hs).2⟩
    have hf : fieldsAt cs ss s tps c = (substParams (tparams.zip tps) fs).map paramTy := by
      simp only [fieldsAt, hc, hs]
    rcases hy with rfl | rfl
    · exact ⟨_, _, _, _, _, _, _, rfl, .inl he.symm, hc, hs, hl, hf ▸ (key hvs).1⟩
    · exact ⟨_, _, _, _, _, _, _, by simp only [canonD], .inr rfl, hc, hs, hl, hf ▸ (key hvs).2⟩

/-- The refinements around a type change neither its kind nor the lowering of its values. -/
theorem bareTy_spec : ∀ T : Ty, kA τ dom nm cg (bareTy T) = kA τ dom nm cg T ∧
    lowTy τs M (bareTy T) = lowTy τs M T ∧
    (∀ v, lowA cs ss cd Kc τ τs M (bareTy T) v = lowA cs ss cd Kc τ τs M T v) ∧
    ∀ y, Rep cs ss T y → Rep cs ss (bareTy T) y
  | .RefinementType _ T _ => by
    obtain ⟨h1, h2, h3, h4⟩ := bareTy_spec T
    exact ⟨by simpa only [bareTy, kA] using h1, by simpa only [bareTy, lowTy] using h2,
      fun v => by simpa only [bareTy, lowA] using h3 v, fun y h => h4 y (rep_refine h)⟩
  | .SigmaType ps U => ⟨kA_bareTy _, (lowTy_sigma τs M ps U).symm,
      fun v => (lowA_sigma cs ss cd Kc τ τs M ps U v).symm, fun _ ⟨x, h, hy⟩ => ⟨x, ofTy_bareTy.mpr h, hy⟩⟩
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ =>
    ⟨rfl, rfl, fun _ => rfl, fun _ h => h⟩

/-- The constructions of the datatypes of `dom` are related at the kinds of their datatypes where
their fields are at the kinds of the types of the fields. -/
def DataVK (cs : List Constructor) (ss : List ADTSort) (K : CMap) (C : Codes) (CT : DCodes)
    (Kc : Id → List Ty → Option Id) (τ : List (Id × Id)) (dom : Id → List Ty → Bool)
    (nm : Id → List Ty → Id) (cg : Ty → Option Id) : Prop :=
  ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
    ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks ∧
      ∀ t vs ws, (t = erase_all tps ∨ t = []) → VKs K C ks vs ws CT →
        VK K C (.data (nm s tps)) (.ADTV c t vs)
          (.ADTV ((Kc c (erase_all tps)).getD c) [] ws) CT

/-- The values of the types with first-order kinds, and their normal forms, are first-order. -/
theorem lowA_foV {E : Id → Bool} (hE : ∀ s tps, dom s tps = true → E (nm s tps) = true →
      ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
        ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks ∧ foKs E ks = true) :
    ∀ (n : Nat) (y : Value) (T : Ty), sizeOf y < n → Rep cs ss T y → ∀ {k : LK},
      kA τ dom nm cg T = some k → foK E k = true → FoV y
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, y, T, hsz, hy, k, hk, hf => by
    have hl : ∀ (ys : List Value) (Ts : List Ty) (ks : List LK), (∀ x ∈ ys, sizeOf x < n) →
        List.Forall₂ (Rep cs ss) Ts ys → kAs τ dom nm cg Ts = some ks → foKs E ks = true →
        ∀ x ∈ ys, FoV x := by
      intro ys Ts ks hs h
      induction h generalizing ks with
      | nil => simp
      | @cons T y Ts ys h _ ih =>
        intro h1 h2
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        simp only [foKs, Bool.and_eq_true] at h2
        refine List.forall_mem_cons.mpr ⟨lowA_foV hE n y T (hs _ (.head _)) h hk1 h2.1,
          ih _ (fun x hx => hs x (.tail _ hx)) hks h2.2⟩
    obtain ⟨h1, -, -, h4⟩ := bareTy_spec (cs := cs) (ss := ss) (cd := fun _ _ => 0) (Kc := fun _ _ => none)
      (τ := τ) (τs := []) (M := []) (dom := dom) (nm := nm) (cg := cg) T
    replace hy := h4 y hy
    rw [← h1] at hk
    have hne := fun x U p => bareTy_ne x U p T
    have hns := fun ps U => bareTy_ne_sigma ps U T
    clear h1 h4
    generalize bareTy T = T at hy hk hne hns
    cases T with
    | RefinementType x T p => exact absurd rfl (hne x T p)
    | SigmaType ps U => exact absurd rfl (hns ps U)
    | TupleType Ts =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨ys, rfl, hys⟩ := rep_tuple hy
      refine .tuple (hl ys Ts ks (fun x hx => ?_) hys hks hf)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | SetType A =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨A', ys, rfl, hys⟩ := rep_set hy
      refine .set fun x hx => lowA_foV hE n x A ?_ (hys x hx) hkk hf
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    | MapType A B =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next h1 h2 =>
      obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
      simp only [foK, Bool.and_eq_true] at hf
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
        have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      exact .map (lowA_foV hE n d B (by omega) hd h2 hf.2)
        (fun a b h => lowA_foV hE n a A (hs a b h).1 (hes a b h).1 h1 hf.1.1)
        (fun a b h => lowA_foV hE n b B (hs a b h).2 (hes a b h).2 h2 hf.2)
    | ADTType s tps =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      obtain ⟨c, t, ys, fs, _, _, _, rfl, -, hc, -, -, hys⟩ := rep_adt hy
      obtain ⟨ks, hks, hfo⟩ := hE s tps hd hf c fs hc
      refine .adt (hl ys _ ks (fun x hx => ?_) hys hks hfo)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega
    | FunctionType _ _ | «PiType» _ _ =>
      obtain ⟨h, -, rfl⟩ := Option.map_eq_some_iff.mp hk
      simp [foK] at hf
    | IntegerType | BooleanType | RealType | StringType | CharType | UnitType | RoundingModeType
    | BVType | FPType | TypeParameter =>
      have := rep_prim hy (fun x h => by cases h; rfl)
      cases this
      exact .prim rfl
    | _ => simp [kA] at hk

/-- Where the values of keys of maps are first-order and the lowering keeps their equality, a value of
a type with a kind, and its normal form, is related by the kind to what it is lowered to. -/
theorem lowA_vk [LowKeys K τs M] (hrp : C.Plain) {E P : Id → Bool} (hE : ∀ s tps, dom s tps = true → E (nm s tps) = true →
      ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
        ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks ∧ foKs E ks = true)
    (hKeep : ∀ k, foK E k = true → KeepsD fun a b => VK K C k a b CT)
    (hKeys : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      ∀ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks → keysFos E P ks = true)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hFn : KindsFn K.kinds)
    (hKeysK : ∀ c s tps ks, K.kinds c tps = some (s, ks) → P s = true →
      keysFos E P ks = true)
    (hD : DataVK cs ss K C CT Kc τ dom nm cg)
    (hC : ∀ F h ps b e, cg (erase F) = some h →
      VK K C (.code h) (.ClosureV ps b e) (.IntV (cd F (.ClosureV ps b e))) CT) :
    ∀ (n : Nat) (y : Value) (T : Ty), sizeOf y < n → Rep cs ss T y → ∀ {k : LK},
      kA τ dom nm cg T = some k → keysFo E P k = true →
        VK K C k y (lowA cs ss cd Kc τ τs M T y) CT
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, y, T, hsz, hy, k, hk, hf => by
    have hl : ∀ (ys : List Value) (Ts : List Ty) (ks : List LK), (∀ x ∈ ys, sizeOf x < n) →
        List.Forall₂ (Rep cs ss) Ts ys → kAs τ dom nm cg Ts = some ks → keysFos E P ks = true →
        VKs K C ks ys (lowAs cs ss cd Kc τ τs M Ts ys) CT := by
      intro ys Ts ks hs h
      induction h generalizing ks with
      | nil => intro h1 _; cases h1; simp only [lowAs, VKs]
      | @cons T y Ts ys h _ ih =>
        intro h1 h2
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        simp only [keysFos, Bool.and_eq_true] at h2
        simp only [lowAs, VKs]
        exact ⟨lowA_vk hrp hE hKeep hKeys hK hFn hKeysK hD hC n y T (hs _ (.head _)) h hk1 h2.1,
          ih _ (fun x hx => hs x (.tail _ hx)) hks h2.2⟩
    obtain ⟨h1, -, h3, h4⟩ := bareTy_spec (cs := cs) (ss := ss) (cd := cd) (Kc := Kc) (τ := τ) (τs := τs)
      (M := M) (dom := dom) (nm := nm) (cg := cg) T
    replace hy := h4 y hy
    rw [← h1] at hk
    rw [← h3]
    have hne := fun x U p => bareTy_ne x U p T
    have hns := fun ps U => bareTy_ne_sigma ps U T
    clear h1 h3 h4
    generalize bareTy T = T at hy hk hne hns
    cases T with
    | RefinementType x T p => exact absurd rfl (hne x T p)
    | SigmaType ps U => exact absurd rfl (hns ps U)
    | TupleType Ts =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨ys, rfl, hys⟩ := rep_tuple hy
      simp only [lowA, VK]
      refine hl ys Ts ks (fun x hx => ?_) hys hks hf
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | SetType A =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨A', ys, rfl, hys⟩ := rep_set hy
      simp only [lowA, VK, lowAl_eq]
      have h : ∀ x ∈ ys, VK K C k x (lowA cs ss cd Kc τ τs M A x) CT := fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hsz
        exact lowA_vk hrp hE hKeep hKeys hK hFn hKeysK hD hC n x A (by omega) (hys x hx) hkk hf
      refine ⟨fun x hx => ?_, fun z hz => ?_⟩
      · obtain ⟨z, hz, he⟩ := dedupTr_cover canonD
          (List.mem_map_of_mem (f := lowA cs ss cd Kc τ τs M A) hx)
        exact ⟨z, hz, by
          obtain ⟨x', hx', rfl⟩ := List.mem_map.mp (dedupTr_sub _ hz)
          exact vk_rightD hK hFn hKeep hKeysK (k := k) hrp hf _ _ _ _ (h x hx) (h x' hx') he.symm⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (dedupTr_sub _ hz)
        exact ⟨x, hx, h x hx⟩
    | MapType A B =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next h1 h2 =>
      obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
      simp only [keysFo, Bool.and_eq_true] at hf
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
        have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      simp only [lowA, lowAe_eq]
      refine (vk_mmap_plain hrp).mpr (.intro (LowKeys.keyTag A) ?_)
      have hlk := fun a b hm =>
        (⟨lowA_foV hE n a A (hs a b hm).1 (hes a b hm).1 h1 hf.1.1,
          lowA_vk hrp hE hKeep hKeys hK hFn hKeysK hD hC n a A (hs a b hm).1 (hes a b hm).1 h1 hf.1.2,
          lowA_vk hrp hE hKeep hKeys hK hFn hKeysK hD hC n b B (hs a b hm).2 (hes a b hm).2 h2 hf.2⟩ :
          FoV a ∧ VK K C _ a (lowA cs ss cd Kc τ τs M A a) CT ∧
            VK K C _ b (lowA cs ss cd Kc τ τs M B b) CT)
      have hld := lowA_vk hrp hE hKeep hKeys hK hFn hKeysK hD hC n d B (by omega) hd h2 hf.2
      cases hL : Lowered.tabAt (some (erase A)) _
      · exact (mapLooks_none hL).mpr (lookRel_dedup (lookRel_map (hKeep _ hf.1.1) hlk hld))
      · exact (mapLooks_some hL).mpr (tabRel_dedup (fun _ => tabAt_prim hL)
          (tabRel_map (hKeep _ hf.1.1) (fun _ => tabAt_prim hL)
            (fun a' ha => let ⟨a, hp, r⟩ := Own.vk_tab_pre hL ha; ⟨a, .prim hp, (vk_own hrp).mpr r⟩)
            (fun _ _ r => Own.vk_tab_mem hL ((vk_own hrp).mp r)) hlk hld))
    | ADTType s tps =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      obtain ⟨c, t, ys, fs, _, _, _, rfl, ht, hc, -, -, hys⟩ := rep_adt hy
      obtain ⟨ks, hks, hvk⟩ := hD s tps hd c fs hc
      simp only [lowA]
      refine hvk t ys _ ht (hl ys _ ks (fun x hx => ?_) hys hks (hKeys s tps hd c fs hc ks hks))
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega
    | FunctionType _ _ | «PiType» _ _ =>
      obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨x, hx, hy⟩ := hy
      cases hx
      obtain rfl : y = _ := by simpa only [canonD, or_self] using hy
      simp only [lowA]
      exact hC _ h _ _ _ hh
    | IntegerType | BooleanType =>
      cases hk; cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨⟨_, rfl⟩, by simp [lowA, lowerV]⟩
    | StringType =>
      cases hk
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | str h => exact ⟨⟨_, rfl, h⟩, by simp [lowA, lowerV]⟩
    | RealType =>
      cases hk
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | real h =>
        obtain ⟨q, rfl, rfl⟩ := h
        exact ⟨⟨_, _, rfl, rat_canon q⟩, by simp [lowA, lowerV]⟩
    | CharType =>
      cases hk
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | char h => exact ⟨_, rfl, by simp [lowA, lowerV], by decide, h⟩
    | RoundingModeType =>
      cases hk; cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨_, rfl, by simp [lowA, lowerV]⟩
    | UnitType =>
      cases hk; cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨rfl, by simp [lowA, lowerV]⟩
    | BVType s w =>
      simp only [kA] at hk
      split at hk <;> cases hk
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | bv h =>
        cases s
        · exact ⟨⟨_, rfl, h⟩, by simp [lowA, lowerV]⟩
        · exact ⟨_, rfl, by simp [lowA, lowerV], h⟩
    | FPType e s =>
      simp only [kA] at hk
      split at hk <;> cases hk
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | fp h hc => exact ⟨_, rfl, by simp [lowA, lowerV], h, hc⟩
    | TypeParameter a =>
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨_, [], rfl, by simp [lowA, hc]⟩
    | _ => simp [kA] at hk

/-! ## The types that values are lowered to -/

/-- The constructors of the datatypes of `dom` are matched with constructors of the datatypes of
the query, of fields of the types that the types of their fields are lowered to. -/
def DataTyA (cs : List Constructor) (ss : List ADTSort) (D : List Data)
    (Kc : Id → List Ty → Option Id) (τ τs : List (Id × Id)) (M : List (Ty × Id))
    (dom : Id → List Ty → Bool) : Prop :=
  ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
    ∃ d i fs', findCtor D ((Kc c (erase_all tps)).getD c) = some (d, i, fs') ∧
      d.name = lowData M s tps ∧
      fs'.map Prod.snd = lowTys τs M (fieldsAt cs ss s tps c) ∧
      fieldsEkOk D τ τs M (fieldsAt cs ss s tps c) = true

/-- The values of a type that has a kind, and their normal forms, are lowered to values of the type
that `lowTy` gives, where the type is of `fieldEkOk`: a map of it may be over finite keys, and is then
lowered to a map of the bridge over these keys. -/
theorem lowA_hasVF (hF : FoData D) (hD : DataTyA cs ss D Kc τ τs M dom)
    (hk : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks) :
    ∀ (n : Nat) (y : Value) (T : Ty), sizeOf y < n → Rep cs ss T y → ∀ {k : LK},
      kA τ dom nm cg T = some k → fieldEkOk D τ τs M T = true →
        HasV D (lowA cs ss cd Kc τ τs M T y) (lowTy τs M T)
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, y, T, hsz, hy, k, hkT, hok => by
    have hl : ∀ (ys : List Value) (Ts : List Ty) (ks : List LK), (∀ x ∈ ys, sizeOf x < n) →
        List.Forall₂ (Rep cs ss) Ts ys → kAs τ dom nm cg Ts = some ks → fieldsEkOk D τ τs M Ts = true →
        HasVs D (lowAs cs ss cd Kc τ τs M Ts ys) (lowTys τs M Ts) := by
      intro ys Ts ks hs h
      induction h generalizing ks with
      | nil => intro _ _; simp only [lowAs, lowTys, HasVs]
      | @cons T y Ts ys h _ ih =>
        intro h1 h2
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        simp only [fieldsEkOk, Bool.and_eq_true] at h2
        simp only [lowAs, lowTys, HasVs]
        exact ⟨lowA_hasVF hF hD hk n y T (hs _ (.head _)) h hk1 h2.1,
          ih _ (fun x hx => hs x (.tail _ hx)) hks h2.2⟩
    have hlE : ∀ (ys : List Value) (Ts : List Ty) (ks : List LK), (∀ x ∈ ys, sizeOf x < n) →
        List.Forall₂ (Rep cs ss) Ts ys → kAs τ dom nm cg Ts = some ks → ekTysOk D τ τs M Ts = true →
        HasVs D (lowAs cs ss cd Kc τ τs M Ts ys) (lowTys τs M Ts) :=
      fun ys Ts ks hs h h1 h2 => hl ys Ts ks hs h h1 (fieldsEkOk_of_ek h2)
    obtain ⟨h1, h2, h3, h4⟩ := bareTy_spec (cs := cs) (ss := ss) (cd := cd) (Kc := Kc) (τ := τ)
      (τs := τs) (M := M) (dom := dom) (nm := nm) (cg := cg) T
    have h5 : fieldEkOk D τ τs M (bareTy T) = true := by
      clear h1 h2 h3 h4 hy hkT
      revert hok
      fun_induction bareTy T with
      | case1 _ T _ ih => intro h; rw [fieldEkOk_refine] at h; exact ih h
      | case2 ps U => intro h; rwa [fieldEkOk_sigma] at h
      | case3 => exact id
    replace hy := h4 y hy
    rw [← h1] at hkT
    rw [← h3, ← h2]
    have hne := fun x U p => bareTy_ne x U p T
    have hns := fun ps U => bareTy_ne_sigma ps U T
    clear h1 h2 h3 h4 hok
    generalize bareTy T = T at hy hkT hne hns h5
    by_cases hmT : ∃ A B, T = .MapType A B
    · obtain ⟨A, B, rfl⟩ := hmT
      simp only [kA] at hkT
      split at hkT <;> cases hkT
      next h1 h2 =>
      obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
      obtain ⟨hA, hB, hff, hi⟩ := fieldEkOk_map h5
      simp only [Value.MapV.sizeOf_spec] at hsz
      simp only [lowA, lowTy, lowAe_eq, HasV]
      refine ⟨erase_frag (ek_frag hF hA), erase_frag (ek_frag hF hB), ek_frag hF hA,
        ek_frag hF hB, ⟨hi, ek_eq hF hA, ek_eq hF hB, hff⟩,
        lowA_hasVF hF hD hk n d B (by omega) hd h2 (fieldEkOk_of_ek hB),
        hasEs_iff.mpr fun en hen => ?_⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp (dedupTr_sub _ hen)
      have := List.sizeOf_lt_of_mem hab
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨lowA_hasVF hF hD hk n a A (by omega) (hes a b hab).1 h1 (fieldEkOk_of_ek hA),
        lowA_hasVF hF hD hk n b B (by omega) (hes a b hab).2 h2 (fieldEkOk_of_ek hB)⟩
    have h5 := ek_of_fieldEkOk (fun A B h => hmT ⟨A, B, h⟩) (fun x U p h => hne x U p h) h5
    have hfr := ek_frag hF h5
    have hok := h5
    cases T with
    | RefinementType x T p => exact absurd rfl (hne x T p)
    | SigmaType ps U => exact absurd rfl (hns ps U)
    | TupleType Ts =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hkT
      obtain ⟨ys, rfl, hys⟩ := rep_tuple hy
      simp only [ekTyOk, Bool.and_eq_true] at hok
      simp only [lowTy] at hfr
      simp only [lowA, lowTy, HasV]
      refine ⟨hfr, hlE ys Ts ks (fun x hx => ?_) hys hks hok.1⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | SetType A =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hkT
      obtain ⟨A', ys, rfl, hys⟩ := rep_set hy
      have hok : ekTyOk D τ τs M A = true := by simp only [ekTyOk, Bool.and_eq_true] at hok; exact hok.1
      simp only [lowA, lowTy, lowAl_eq, HasV]
      refine ⟨erase_frag (ek_frag hF hok), ⟨ek_frag hF hok, .inl (ek_eq hF hok)⟩,
        hasVall_iff.mpr fun z hz => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (dedupTr_sub _ hz)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.SetV.sizeOf_spec] at hsz
      exact lowA_hasVF hF hD hk n x A (by omega) (hys x hx) hkk (fieldEkOk_of_ek hok)
    | MapType A B => exact absurd ⟨A, B, rfl⟩ hmT
    | ADTType s tps =>
      simp only [kA] at hkT
      split at hkT <;> cases hkT
      next hd =>
      obtain ⟨c, t, ys, fs, _, _, _, rfl, ht, hc, -, -, hys⟩ := rep_adt hy
      obtain ⟨d, i, fs', hfc, hn, hfs, hfo⟩ := hD s tps hd c fs hc
      obtain ⟨ks, hks⟩ := hk s tps hd c fs hc
      simp only [lowA, lowTy, HasV]
      refine ⟨trivial, d, i, fs', hfc, hn, hfs ▸ hl ys _ ks (fun x hx => ?_) hys hks hfo⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega
    | FunctionType _ _ | «PiType» _ _ =>
      obtain ⟨x, hx, hy⟩ := hy
      cases hx
      obtain rfl : y = _ := by simpa only [canonD, or_self] using hy
      simp [lowA, lowTy, HasV]
    | IntegerType | BooleanType =>
      cases rep_prim hy (fun x h => by cases h; rfl)
      simp [lowA, lowerV, lowTy, HasV]
    | StringType =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | str h => simpa [lowA, lowerV, lowTy, HasV] using h
    | RealType =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | real h => simpa [lowA, lowerV, lowTy, HasV] using h
    | CharType =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | char h =>
        simp only [lowA, lowerV, lowTy, HasV]
        exact ⟨trivial, trivial, by decide, h⟩
    | RoundingModeType =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | rm m =>
        simp only [lowA, lowerV, lowTy, HasV]
        exact ⟨trivial, trivial, by decide, by cases m <;> decide, by cases m <;> decide⟩
    | UnitType =>
      cases rep_prim hy (fun x h => by cases h; rfl)
      simp only [lowA, lowerV, lowTy, HasV]
      exact ⟨⟨trivial, hok⟩, trivial⟩
    | BVType s w =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | bv h => simpa [lowA, lowerV, lowTy, HasV] using h
    | FPType e s =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | fp h hc hf =>
        simp only [ekTyOk, decide_eq_true_eq] at hok
        simp only [lowA, lowerV, lowTy, HasV]
        exact ⟨trivial, trivial, hok, h⟩
    | TypeParameter a =>
      simp only [ekTyOk] at hok
      split at hok
      · next c s hc hs =>
        simp only [Bool.and_eq_true] at hok
        cases rep_prim hy (fun x h => by cases h; rfl) with
        | tparam _ i =>
          simp only [lowA, hc, lowTy, hs]
          exact wrapOk_hasV hok.1.1 i
      · cases hok
    | _ => simp [kA] at hkT

/-- `lowA_hasVF` of a type of `ekTyOk`. -/
theorem lowA_hasV (hF : FoData D) (hD : DataTyA cs ss D Kc τ τs M dom)
    (hk : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks)
    (n : Nat) (y : Value) (T : Ty) (hsz : sizeOf y < n) (hy : Rep cs ss T y) {k : LK}
    (hkT : kA τ dom nm cg T = some k) (hok : ekTyOk D τ τs M T = true) :
    HasV D (lowA cs ss cd Kc τ τs M T y) (lowTy τs M T) :=
  lowA_hasVF hF hD hk n y T hsz hy hkT (fieldEkOk_of_ek hok)

/-- The constructions of the datatypes of `dom` are related at the kinds of their datatypes, where
`K` gives each constructor one of the query at the type arguments of its datatype. -/
theorem dataVK_of {K : CMap} {C : Codes} (hrp : C.Plain) {CT : DCodes} (hT : KindsA cs ss K.kinds τ dom nm cg)
    (hK : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      (K c (erase_all tps)).isSome = true) :
    DataVK cs ss K C CT K.name τ dom nm cg := by
  intro s tps hd c fs hc
  obtain ⟨ks, hks, hk⟩ := hT.fwd s tps hd c fs hc
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (hK s tps hd c fs hc)
  refine ⟨ks, hks, fun t vs ws _ h => vk_adt_iff.mpr ⟨c', [], _, ks, ws, ?_, hc', hk, by rw [hrp]; exact h⟩⟩
  simp only [hc', Option.getD_some]

end Main

end Inox.Joined
