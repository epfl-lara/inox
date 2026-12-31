/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CollOps
import all Inox.Semantics

@[expose] public section


/-!
# The equality of values without functions

The kinds of `fvK` are those of `elK` and of `foK` without primitive values nor any values, with the
kinds of function values: values of those kinds that contain no function are compared by the
semantics by their normal forms (`eqC2_fv`), and the lowering keeps their normal forms
(`Own.vk_canonD_fv`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Classical

mutual
/-- The kinds whose values without functions the lowering and the semantics compare by their normal
forms: those of `elK`, of the datatypes of `Q`, with tuples of the arguments of calls, and the kinds
of function values, of which no value is without functions, with maps of a known `countless` type
of keys. -/
def fvK (Q : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _ | .rm => true
  | .code _ | .fn _ _ => true
  | .data s => Q s
  | .mset _ e => fvK Q e
  | .mmap A _ k w => fvK Q k && A.any countless && fvK Q w
  | .tuple ks | .tupd _ ks => fvKs Q ks
  | .prim | .any | .truth => false
/-- `fvK` of each kind. -/
def fvKs (Q : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => fvK Q k && fvKs Q ks
end

/-- The constructors of the datatypes of `Q` have fields of kinds of `fvK`. -/
def FvCtors (Q : Id → Bool) (T : Id → List Ty → Option (Id × List LK)) : Prop :=
  KindsFn T ∧ ∀ c s tps ks, T c tps = some (s, ks) → Q s = true → fvKs Q ks = true

mutual
/-- The kinds of `fvK` without the kinds of function values: the values that the lowering lowers
values of those kinds to contain no functions (`Own.vk_noClo_nf`). The kinds of codes stay, whose
values are lowered to integers. -/
def nfK (Q : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _ | .rm => true
  | .code _ => true
  | .fn _ _ => false
  | .data s => Q s
  | .mset _ e => nfK Q e
  | .mmap A _ k w => nfK Q k && A.any countless && nfK Q w
  | .tuple ks | .tupd _ ks => nfKs Q ks
  | .prim | .any | .truth => false
/-- `nfK` of each kind. -/
def nfKs (Q : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => nfK Q k && nfKs Q ks
end

mutual
/-- The kinds of `nfK` are of `fvK`. -/
theorem nfK_fvK {Q : Id → Bool} : ∀ {k : LK}, nfK Q k = true → fvK Q k = true
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ | .code _, _ => rfl
  | .fn _ _, h | .prim, h | .any, h | .truth, h => by simp [nfK] at h
  | .data _, h => by simpa only [nfK, fvK] using h
  | .mset _ _, h => by simp only [nfK] at h; simp only [fvK]; exact nfK_fvK h
  | .mmap _ _ _ _, h => by
    simp only [nfK, Bool.and_eq_true] at h; simp only [fvK, Bool.and_eq_true]
    exact ⟨⟨nfK_fvK h.1.1, h.1.2⟩, nfK_fvK h.2⟩
  | .tuple _, h | .tupd _ _, h => by simp only [nfK] at h; simp only [fvK]; exact nfKs_fvKs h
/-- The lists of kinds of `nfKs` are of `fvKs`. -/
theorem nfKs_fvKs {Q : Id → Bool} : ∀ {ks : List LK}, nfKs Q ks = true → fvKs Q ks = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [nfKs, Bool.and_eq_true] at h; simp only [fvKs, Bool.and_eq_true]
    exact ⟨nfK_fvK h.1, nfKs_fvKs h.2⟩
end

/-- The constructors of the datatypes of `Q` have fields of kinds of `nfK`. -/
def NfCtors (Q : Id → Bool) (T : Id → List Ty → Option (Id × List LK)) : Prop :=
  KindsFn T ∧ ∀ c s tps ks, T c tps = some (s, ks) → Q s = true → nfKs Q ks = true

theorem NfCtors.fv {Q : Id → Bool} {T : Id → List Ty → Option (Id × List LK)} (h : NfCtors Q T) :
    FvCtors Q T :=
  ⟨h.1, fun c s tps ks hc hs => nfKs_fvKs (h.2 c s tps ks hc hs)⟩

theorem noClo_tuple_cons {v : Value} {vs : List Value}
    (h : contains_function (.TupleV (v :: vs)) = false) :
    contains_function v = false ∧ contains_function (.TupleV vs) = false := by
  simpa only [contains_function, any_contains_function, Bool.or_eq_false_iff] using h

theorem noClo_adt {c : Id} {tps : List Ty} {vs : List Value}
    (h : contains_function (.ADTV c tps vs) = false) : contains_function (.TupleV vs) = false := by
  simpa only [contains_function] using h

theorem noClo_set {A : Ty} {xs : List Value} (h : contains_function (.SetV A xs) = false) :
    ∀ x ∈ xs, contains_function x = false := by
  simp only [contains_function] at h; exact any_no_closure_iff.mp h

theorem noClo_map {A B : Ty} {xs : List MapEntry} {d : Value}
    (h : contains_function (.MapV A B xs d) = false) : contains_function d = false ∧
      ∀ a b, MapEntry.MapEntry a b ∈ xs → contains_function a = false ∧ contains_function b = false := by
  simp only [contains_function, Bool.or_eq_false_iff] at h
  exact ⟨h.2, any_no_closure_map_iff.mp h.1⟩

theorem noClo_mget {A B : Ty} {xs : List MapEntry} {d : Value}
    (h : contains_function (.MapV A B xs d) = false) (a : Value) :
    contains_function (mget xs d a) = false := by
  rcases mget_mem xs d a with e | ⟨b, hm, -⟩
  · rw [e]; exact (noClo_map h).1
  · exact ((noClo_map h).2 _ _ hm).2

theorem noClo_keys {A B : Ty} {xs : List MapEntry} {d : Value}
    (h : contains_function (.MapV A B xs d) = false) : ∀ a ∈ entryKeys xs, contains_function a = false :=
  fun _ ha => let ⟨_, hm⟩ := entryKeys_mem ha; ((noClo_map h).2 _ _ hm).1

/-! ## The semantics compares values without functions by their normal forms -/

section Sem
variable {O : Oracle} {P : Program} {Q : Id → Bool}

theorem eqC2_fv_step (hO : O.Sound) {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hE : FvCtors Q T) (hs : NoOwnEq Q T P) (hCd : ∀ g v, Cd g v → contains_function v = true) :
    ∀ (n : Nat) {k : LK} {a b : Value}, sizeOf a < n → sizeOf b < n → fvK Q k = true →
      Has T Cd k a → Has T Cd k b → contains_function a = false → contains_function b = false →
      EqC2 O P a b
  | 0, _, _, _, h, _, _, _, _, _, _ => by omega
  | n + 1, k, a, b, na, nb, hk, ha, hb, fa, fb => by
    have ih : ∀ {k : LK} {a b : Value}, sizeOf a < n → sizeOf b < n → fvK Q k = true →
        Has T Cd k a → Has T Cd k b → contains_function a = false → contains_function b = false →
        EqC2 O P a b := fun na nb hk ha hb fa fb =>
      eqC2_fv_step hO hE hs hCd n na nb hk ha hb fa fb
    have tup : ∀ {ks : List LK} {vs ws : List Value}, sizeOf (Value.TupleV vs) < n + 1 →
        sizeOf (Value.TupleV ws) < n + 1 → fvKs Q ks = true → Has T Cd (.tuple ks) (.TupleV vs) →
        Has T Cd (.tuple ks) (.TupleV ws) → contains_function (.TupleV vs) = false →
        contains_function (.TupleV ws) = false → EqC2 O P (.TupleV vs) (.TupleV ws) := by
      intro ks vs ws na nb hk ha hb fa fb
      cases ha with
      | tupleNil => cases hb; exact eqC2_tuple_nil hO
      | tupleCons h hr =>
        cases hb with
        | tupleCons h' hr' =>
          simp only [fvKs, Bool.and_eq_true] at hk
          have fa := noClo_tuple_cons fa
          have fb := noClo_tuple_cons fb
          simp at na nb
          exact eqC2_tuple_cons hO (ih (by omega) (by omega) hk.1 h h' fa.1 fb.1)
            (ih (k := .tuple _) (by simp; omega) (by simp; omega) hk.2 hr hr' fa.2 fb.2)
    cases ha with
    | tupleNil => cases hb; exact eqC2_tuple_nil hO
    | tupleCons h hr =>
      cases hb with
      | tupleCons h' hr' => exact tup na nb hk (.tupleCons h hr) (.tupleCons h' hr') fa fb
    | tupd h => cases hb with | tupd h' => exact tup na nb hk h h' fa fb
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
          (noClo_adt fa) (noClo_adt fb)
    | @mset e _ _ _ h _ _ =>
      cases hb with
      | mset h' _ _ =>
        simp at na nb
        exact eqC2_set hO fun x hx y hy => by
          have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy
          exact ih (k := e) (by omega) (by omega) hk (h x hx) (h' y hy) (noClo_set fa x hx)
            (noClo_set fb y hy)
    | @mmap k w _ _ _ _ xs d h1 h2 h3 hA _ _ _ =>
      simp only [fvK, Bool.and_eq_true] at hk
      cases hb with
      | @mmap _ _ _ _ _ _ ys e h1' h2' h3' hA' _ _ _ =>
        have fa' := noClo_map fa
        have fb' := noClo_map fb
        simp at na nb
        obtain ⟨T0, hT0, hc⟩ := (Option.any_eq_true _ _).mp hk.1.2
        refine eqC2_map hO (keysInf_of_erase (hA T0 hT0) hc) (keysInf_of_erase (hA' T0 hT0) hc)
          (fun a b ha hb => ?_) (fun a b ha hb => ?_)
        · have key : ∀ {a}, (a ∈ entryKeys xs ∨ a ∈ entryKeys ys) →
              sizeOf a < n ∧ Has T Cd k a ∧ contains_function a = false := by
            rintro a (ha | ha)
            · obtain ⟨w, hm⟩ := entryKeys_mem ha
              have := List.sizeOf_lt_of_mem hm; simp at this
              exact ⟨by omega, h1 _ _ hm, (fa'.2 _ _ hm).1⟩
            · obtain ⟨w, hm⟩ := entryKeys_mem ha
              have := List.sizeOf_lt_of_mem hm; simp at this
              exact ⟨by omega, h1' _ _ hm, (fb'.2 _ _ hm).1⟩
          exact ih (key ha).1 (key hb).1 hk.1.1 (key ha).2.1 (key hb).2.1 (key ha).2.2 (key hb).2.2
        · have va : sizeOf a < n ∧ Has T Cd w a ∧ contains_function a = false := by
            rcases ha with rfl | ⟨k, hm⟩
            · exact ⟨by omega, h3, fa'.1⟩
            · have := List.sizeOf_lt_of_mem hm; simp at this
              exact ⟨by omega, h2 _ _ hm, (fa'.2 _ _ hm).2⟩
          have vb : sizeOf b < n ∧ Has T Cd w b ∧ contains_function b = false := by
            rcases hb with rfl | ⟨k, hm⟩
            · exact ⟨by omega, h3', fb'.1⟩
            · have := List.sizeOf_lt_of_mem hm; simp at this
              exact ⟨by omega, h2' _ _ hm, (fb'.2 _ _ hm).2⟩
          exact ih va.1 vb.1 hk.2 va.2.1 vb.2.1 va.2.2 vb.2.2
    | code h | fn h => simp [hCd _ _ h] at fa
    | prim | any | truth => simp [fvK] at hk
    | _ => cases hb; constructor <;> intro n <;> rw [hO.value_eq] <;> simp [canonD]

/-- The semantics compares values without functions of a kind of `fvK` by their normal forms, where
the function values of `Cd` contain functions. -/
theorem eqC2_fv (hO : O.Sound) {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hE : FvCtors Q T) (hs : NoOwnEq Q T P) (hCd : ∀ g v, Cd g v → contains_function v = true)
    {k : LK} {a b : Value} (hk : fvK Q k = true) (ha : Has T Cd k a) (hb : Has T Cd k b)
    (fa : contains_function a = false) (fb : contains_function b = false) : EqC2 O P a b :=
  eqC2_fv_step hO hE hs hCd (max (sizeOf a) (sizeOf b) + 1) (by omega) (by omega) hk ha hb fa fb

end Sem

/-! ## The lowering keeps the normal forms of values without functions -/

/-- `R` relates values without functions with the same normal form to values with the same normal
form, and back. -/
def KeepsN (R : Value → Value → Prop) : Prop :=
  ∀ a a' b b', contains_function a = false → contains_function b = false → R a a' → R b b' →
    (canonD a = canonD b ↔ canonD a' = canonD b')

/-- Sets related member by member have the same normal form exactly when those that they are related
to have. -/
theorem set_keepsN {R : Value → Value → Prop} (hR : KeepsN R) {A B A' B' : Ty}
    {xs xs' ys ys' : List Value} (fx : ∀ x ∈ xs, contains_function x = false)
    (fy : ∀ y ∈ ys, contains_function y = false) (hx : Pm R xs xs') (hy : Pm R ys ys') :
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

/-- Related keys find related values in maps of related lookups. -/
theorem lookRel_getN {Rk Rw : Value → Value → Prop} (hk : KeepsN Rk) (hl : LeftD Rw)
    {xs xs' : List MapEntry} {d d' : Value} (fk : ∀ a ∈ entryKeys xs, contains_function a = false)
    (h : LookRel Rk Rw xs d xs' d') {a a' : Value} (fa : contains_function a = false)
    (ha : Rk a a') : Rw (mget xs d a) (mget xs' d' a') := by
  by_cases h0 : canonD (mget xs d a) = canonD d
  swap
  · obtain ⟨b, hb, e⟩ : ∃ b ∈ entryKeys xs, canonD b = canonD a := by
      by_contra h1; exact h0 (by rw [mget_none h1])
    obtain ⟨b', r1, r2⟩ := h.2.1 b hb (by rwa [mget_congr e])
    rwa [mget_congr e, mget_congr ((hk _ _ _ _ (fk b hb) fa r1 ha).mp e)] at r2
  by_cases h2 : ∃ b' ∈ entryKeys xs', canonD b' = canonD a'
  · obtain ⟨b', hb, e⟩ := h2
    obtain ⟨b, fb, r1, r2⟩ := h.2.2.1 b' hb
    rwa [mget_congr e, mget_congr ((hk _ _ _ _ (foV_noClo fb) fa r1 ha).mpr e)] at r2
  rw [mget_none h2]
  exact hl _ _ _ h.1 h0.symm

/-- Maps of related lookups have the same normal form exactly when those that they are related to
have. -/
theorem map_keepsN {Rk Rw : Value → Value → Prop} (hk : KeepsN Rk) (hw : KeepsN Rw) (hl : LeftD Rw)
    {A B A' B' A2 B2 A2' B2' : Ty} {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (fx : contains_function (.MapV A B xs d) = false) (fy : contains_function (.MapV A2 B2 ys e) = false)
    (hx : LookRel Rk Rw xs d xs' d') (hy : LookRel Rk Rw ys e ys' e') :
    canonD (.MapV A B xs d) = canonD (.MapV A2 B2 ys e) ↔
      canonD (.MapV A' B' xs' d') = canonD (.MapV A2' B2' ys' e') := by
  have hd := hw _ _ _ _ (noClo_map fx).1 (noClo_map fy).1 hx.1 hy.1
  have key : ∀ {a a' : Value}, contains_function a = false → Rk a a' →
      (canonD (mget xs d a) = canonD (mget ys e a) ↔
        canonD (mget xs' d' a') = canonD (mget ys' e' a')) := fun fa ha =>
    hw _ _ _ _ (noClo_mget fx _) (noClo_mget fy _) (lookRel_getN hk hl (noClo_keys fx) hx fa ha)
      (lookRel_getN hk hl (noClo_keys fy) hy fa ha)
  constructor
  · intro h
    refine canonD_map_get.mpr ⟨hd.mp (canonD_map_get.mp h).1, fun a' ha => ?_⟩
    obtain ⟨a, fa, r⟩ : ∃ a, FoV a ∧ Rk a a' := by
      rcases ha with ha | ha
      · obtain ⟨a, fa, r, -⟩ := hx.2.2.1 a' ha; exact ⟨a, fa, r⟩
      · obtain ⟨a, fa, r, -⟩ := hy.2.2.1 a' ha; exact ⟨a, fa, r⟩
    exact (key (foV_noClo fa) r).mp (mget_canonD h a)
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
        obtain ⟨b', r, -⟩ := hy.2.1 b hb (by rwa [mget_congr hba])
        rw [← mget_congr hba, ← mget_congr hba]
        exact (key (noClo_keys fy b hb) r).mpr (mget_canonD h b')
    · obtain ⟨b, hb, hba⟩ := hn h1
      obtain ⟨b', r, -⟩ := hx.2.1 b hb (by rwa [mget_congr hba])
      rw [← mget_congr hba, ← mget_congr hba]
      exact (key (noClo_keys fx b hb) r).mpr (mget_canonD h b')

section Low
variable {K : CMap} {C : Codes} {CT CT' : DCodes} {Q : Id → Bool}

namespace Own

theorem rels_canonDsN {R : LK → Value → Value → Prop} (hR : ∀ k, fvK Q k = true → KeepsN (R k)) :
    ∀ {ks : List LK} {xs as ys bs : List Value}, fvKs Q ks = true → Rels R ks xs as →
      Rels R ks ys bs → contains_function (.TupleV xs) = false →
      contains_function (.TupleV ys) = false → (canonDs xs = canonDs ys ↔ canonDs as = canonDs bs)
  | [], xs, as, ys, bs, _, h1, h2, _, _ => by
    cases xs <;> cases as <;> simp only [Rels] at h1
    cases ys <;> cases bs <;> simp only [Rels] at h2
    simp
  | k :: ks, xs, as, ys, bs, hk, h1, h2, fx, fy => by
    cases xs <;> cases as <;> simp only [Rels] at h1
    cases ys <;> cases bs <;> simp only [Rels] at h2
    simp only [fvKs, Bool.and_eq_true] at hk
    have fx := noClo_tuple_cons fx
    have fy := noClo_tuple_cons fy
    simp only [canonDs, List.cons.injEq]
    exact and_congr (hR _ hk.1 _ _ _ _ fx.1 fy.1 h1.1 h2.1) (rels_canonDsN hR hk.2 h1.2 h2.2 fx.2 fy.2)

theorem vkF_keepsN (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FvCtors Q K.kinds) {R : LK → Value → Value → Prop}
    (hR : ∀ k, fvK Q k = true → KeepsN (R k)) (hl : ∀ k, LeftD (R k)) {k : LK}
    (hk : fvK Q k = true) : KeepsN (VKF K C CT R k) := by
  intro x a y b fx fy h1 h2
  cases k <;> simp only [fvK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case int | bool | bv | real | str => rw [h1.2, h2.2]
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
        (rels_canonDsN hR (hE.2 _ _ _ _ hks hk) hs hs' (noClo_adt fx) (noClo_adt fy)).mp h⟩
    · rintro ⟨rfl, h⟩
      obtain rfl := hK _ _ _ _ _ hc hc'
      obtain rfl := hE.1 hks hks'
      rw [hks] at hks'; cases hks'
      exact ⟨rfl, (rels_canonDsN hR (hE.2 _ _ _ _ hks hk) hs hs' (noClo_adt fx) (noClo_adt fy)).mpr h⟩
  case code g =>
    cases (h1 : CodeR _ _ _) with | mk _ _ => simp [contains_function] at fx
  case fn g n =>
    obtain ⟨j, ps, h1, -⟩ := h1
    cases h1 with | mk _ _ => simp [contains_function] at fx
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
    simpa only [canonD, Value.TupleV.injEq] using rels_canonDsN hR hk h1 h2 fx fy
  case tupd c ks =>
    cases x <;> cases a <;> try exact h1.elim
    cases y <;> cases b <;> try exact h2.elim
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    simpa only [canonD, Value.TupleV.injEq, Value.ADTV.injEq, true_and] using
      rels_canonDsN hR hk h1 h2 fx fy
  case mset A e =>
    cases x <;> cases a <;> try exact h1.elim
    cases y <;> cases b <;> try exact h2.elim
    exact set_keepsN (hR e hk) (noClo_set fx) (noClo_set fy) h1 h2
  case mmap A B k w =>
    cases x <;> cases a <;> try exact h1.elim
    cases y <;> cases b <;> try exact h2.elim
    exact map_keepsN (hR k hk.1.1) (hR w hk.2) (hl w) fx fy (K.looks_inf h1 hk.1.2)
      (K.looks_inf h2 hk.1.2)

theorem vkn_keepsN (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FvCtors Q K.kinds) : ∀ (n : Nat) (k : LK), fvK Q k = true → KeepsN (VKn K C CT n k)
  | 0, _, _ => fun _ _ _ _ _ _ h _ => h.elim
  | n + 1, _, hk => vkF_keepsN hK hE (vkn_keepsN hK hE n) (vkn_leftD n) hk

/-- Values without functions of a kind of `fvK` have the same normal form exactly when the values
that they are lowered to have. -/
theorem vk_canonD_fv (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FvCtors Q K.kinds) {k : LK} (hk : fvK Q k = true) {x a y b : Value}
    (h1 : VK K C k x a CT) (h2 : VK K C k y b CT') (fx : contains_function x = false)
    (fy : contains_function y = false) : canonD x = canonD y ↔ canonD a = canonD b := by
  obtain ⟨n, h1⟩ := vk_iff_vkw.mp (vk_all h1)
  obtain ⟨m, h2⟩ := vk_iff_vkw.mp (vk_all h2)
  exact vkn_keepsN hK hE (max n m) k hk _ _ _ _ fx fy (vkn_le (Nat.le_max_left _ _) h1)
    (vkn_le (Nat.le_max_right _ _) h2)

/-- Values without functions of a kind of `fvK` of the same normal form are lowered to values of the
same normal form. -/
theorem vk_canonD_fv_mp (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FvCtors Q K.kinds) {k : LK} (hk : fvK Q k = true) {x a y b : Value}
    (h1 : VK K C k x a CT) (h2 : VK K C k y b CT') (fx : contains_function x = false)
    (fy : contains_function y = false) (h : canonD x = canonD y) : canonD a = canonD b :=
  (vk_canonD_fv hK hE hk h1 h2 fx fy).mp h

/-! ## What values of kinds of `nfK` are lowered to contains no functions -/

theorem rels_noClo_nf {R : LK → Value → Value → Prop}
    (hR : ∀ k, nfK Q k = true → ∀ {a a'}, R k a a' → contains_function a' = false) :
    ∀ {ks : List LK} {xs as : List Value}, nfKs Q ks = true → Rels R ks xs as →
      ∀ a ∈ as, contains_function a = false
  | [], xs, as, _, h => by
    cases xs <;> cases as <;> simp only [Rels] at h
    simp
  | k :: ks, xs, as, hk, h => by
    cases xs <;> cases as <;> simp only [Rels] at h
    simp only [nfKs, Bool.and_eq_true] at hk
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hR _ hk.1 h.1
    · exact rels_noClo_nf hR hk.2 h.2 a ha

theorem vkF_noClo_nf (hE : NfCtors Q K.kinds) {R : LK → Value → Value → Prop}
    (hR : ∀ k, nfK Q k = true → ∀ {a a'}, R k a a' → contains_function a' = false) {k : LK}
    (hk : nfK Q k = true) {a a' : Value} (h : VKF K C CT R k a a') : contains_function a' = false := by
  cases k <;> simp only [nfK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case int | bool =>
    obtain ⟨⟨i, rfl⟩, rfl⟩ := h; simp [contains_function]
  case bv | str =>
    obtain ⟨⟨i, rfl, -⟩, rfl⟩ := h; simp [contains_function]
  case real =>
    obtain ⟨⟨i, _, rfl, -⟩, rfl⟩ := h; simp [contains_function]
  case data s =>
    cases h with
    | mk hc hks hr =>
    simp only [contains_function]
    exact any_no_closure_iff.mpr (rels_noClo_nf hR (hE.2 _ _ _ _ hks hk) hr)
  case wrap c =>
    obtain ⟨i, _, rfl, rfl⟩ := h; simp [contains_function, any_contains_function]
  case char | sbv | fp =>
    obtain ⟨i, rfl, rfl, -⟩ := h; simp [contains_function]
  case rm =>
    obtain ⟨i, rfl, rfl⟩ := h; simp [contains_function]
  case code g =>
    cases (h : CodeR _ _ _) with | mk _ _ => simp [contains_function]
  case unit =>
    obtain ⟨rfl, rfl⟩ := h; simp [contains_function, any_contains_function]
  case tuple ks =>
    cases a <;> cases a' <;> try exact h.elim
    simp only [contains_function]
    exact any_no_closure_iff.mpr (rels_noClo_nf hR hk h)
  case tupd c ks =>
    cases a <;> cases a' <;> try exact h.elim
    obtain ⟨rfl, h⟩ := h
    simp only [contains_function]
    exact any_no_closure_iff.mpr (rels_noClo_nf hR hk h)
  case mset A e =>
    cases a <;> cases a' <;> try exact h.elim
    simp only [contains_function]
    exact any_no_closure_iff.mpr fun x hx => let ⟨_, _, r⟩ := h.2 x hx; hR _ hk r
  case mmap A B k w =>
    cases a <;> cases a' <;> try exact h.elim
    replace h := K.looks_inf h hk.1.2
    simp only [contains_function, Bool.or_eq_false_iff]
    refine ⟨any_no_closure_map_iff.mpr fun a b hm => ⟨?_, ?_⟩, hR _ hk.2 h.1⟩
    · obtain ⟨_, -, r, -⟩ := h.2.2.1 a (mem_entryKeys hm); exact hR _ hk.1.1 r
    · obtain ⟨_, r⟩ := h.2.2.2 a b hm; exact hR _ hk.2 r

theorem vkn_noClo_nf (hE : NfCtors Q K.kinds) :
    ∀ (n : Nat) (k : LK), nfK Q k = true → ∀ {a a' : Value}, VKn K C CT n k a a' →
      contains_function a' = false
  | 0, _, _, _, _, h => h.elim
  | n + 1, _, hk, _, _, h => vkF_noClo_nf hE (vkn_noClo_nf hE n) hk h

/-- What a value of a kind of `nfK` is lowered to contains no functions, whatever the value: values
of the kinds of codes are lowered to integers, and the members of sets and the keys and values of
maps of what values are lowered to are what some values are lowered to. -/
theorem vk_noClo_nf (hE : NfCtors Q K.kinds) {k : LK} (hk : nfK Q k = true) {x w : Value}
    (h : VK K C k x w CT) : contains_function w = false := by
  obtain ⟨n, h⟩ := vk_iff_vkw.mp h
  exact vkn_noClo_nf hE n k hk h

/-! ## The semantics compares lowered values without functions by their normal forms -/

section Sem
variable {O : Oracle} {P : Program}

theorem rels_eqC2_fv (hO : O.Sound) {R : LK → Value → Value → Prop}
    (hR : ∀ k, fvK Q k = true → ∀ {a a' b b'}, R k a a' → R k b b' →
      contains_function a' = false → contains_function b' = false → EqC2 O P a' b') :
    ∀ {ks : List LK} {xs as ys bs : List Value}, fvKs Q ks = true → Rels R ks xs as →
      Rels R ks ys bs → contains_function (.TupleV as) = false →
      contains_function (.TupleV bs) = false → EqC2 O P (.TupleV as) (.TupleV bs)
  | [], xs, as, ys, bs, _, h1, h2, _, _ => by
    cases xs <;> cases as <;> simp only [Rels] at h1
    cases ys <;> cases bs <;> simp only [Rels] at h2
    exact eqC2_tuple_nil hO
  | k :: ks, xs, as, ys, bs, hk, h1, h2, fa, fb => by
    cases xs <;> cases as <;> simp only [Rels] at h1
    cases ys <;> cases bs <;> simp only [Rels] at h2
    simp only [fvKs, Bool.and_eq_true] at hk
    have fa := noClo_tuple_cons fa
    have fb := noClo_tuple_cons fb
    exact eqC2_tuple_cons hO (hR _ hk.1 h1.1 h2.1 fa.1 fb.1)
      (rels_eqC2_fv hO hR hk.2 h1.2 h2.2 fa.2 fb.2)

theorem vkF_eqC2_fv (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FvCtors Q K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {R : LK → Value → Value → Prop}
    (hR : ∀ k, fvK Q k = true → ∀ {a a' b b'}, R k a a' → R k b b' →
      contains_function a' = false → contains_function b' = false → EqC2 O P a' b') {k : LK}
    (hk : fvK Q k = true) {a a' b b' : Value} (h1 : VKF K C CT R k a a')
    (h2 : VKF K C CT R k b b') (fa : contains_function a' = false)
    (fb : contains_function b' = false) : EqC2 O P a' b' := by
  cases k <;> simp only [fvK, Bool.false_eq_true, Bool.and_eq_true] at hk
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
    exact rels_eqC2_fv hO hR (hE.2 _ _ _ _ hks hk) hr hr' (noClo_adt fa) (noClo_adt fb)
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
  case fn g m =>
    obtain ⟨j, ps, -, rfl, -⟩ := h1
    simp [mkClo, contains_function] at fa
  case unit =>
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact eqC2_tuple_nil hO
  case tuple ks =>
    cases a <;> cases a' <;> try exact h1.elim
    cases b <;> cases b' <;> try exact h2.elim
    exact rels_eqC2_fv hO hR hk h1 h2 fa fb
  case tupd c ks =>
    cases a <;> cases a' <;> try exact h1.elim
    cases b <;> cases b' <;> try exact h2.elim
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    exact eqC2_adt hO (hne _) (hne _) fun _ =>
      rels_eqC2_fv hO hR hk h1 h2 (noClo_adt fa) (noClo_adt fb)
  case mset A e =>
    cases a <;> cases a' <;> try exact h1.elim
    cases b <;> cases b' <;> try exact h2.elim
    refine eqC2_set hO fun x hx y hy => ?_
    obtain ⟨_, _, r⟩ := h1.2 x hx
    obtain ⟨_, _, r'⟩ := h2.2 y hy
    exact hR _ hk r r' (noClo_set fa x hx) (noClo_set fb y hy)
  case mmap A B k w =>
    cases a <;> cases a' <;> try exact h1.elim
    rename_i xs d _ _ xs' d'
    cases b <;> cases b' <;> try exact h2.elim
    rename_i ys e _ _ ys' e'
    have fa' := noClo_map fa
    have fb' := noClo_map fb
    have l1 := K.looks_inf h1 hk.1.2
    have l2 := K.looks_inf h2 hk.1.2
    obtain ⟨t1, -⟩ := h1
    obtain ⟨t2, -⟩ := h2
    replace h1 := l1
    replace h2 := l2
    refine eqC2_map hO (CMap.keyTag_keysInf t1 hk.1.2 hP) (CMap.keyTag_keysInf t2 hk.1.2 hP)
      (fun a b ha hb => ?_) (fun a b ha hb => ?_)
    · have key : ∀ {a}, (a ∈ entryKeys xs' ∨ a ∈ entryKeys ys') →
          (∃ x, R k x a) ∧ contains_function a = false := by
        rintro a (ha | ha)
        · obtain ⟨x, -, r, -⟩ := h1.2.2.1 _ ha; exact ⟨⟨x, r⟩, noClo_keys fa a ha⟩
        · obtain ⟨x, -, r, -⟩ := h2.2.2.1 _ ha; exact ⟨⟨x, r⟩, noClo_keys fb a ha⟩
      obtain ⟨⟨_, r⟩, f⟩ := key ha
      obtain ⟨⟨_, r'⟩, f'⟩ := key hb
      exact hR _ hk.1.1 r r' f f'
    · have va : (∃ x, R w x a) ∧ contains_function a = false := by
        rcases ha with rfl | ⟨k, hm⟩
        · exact ⟨⟨_, h1.1⟩, fa'.1⟩
        · exact ⟨h1.2.2.2 _ _ hm, (fa'.2 _ _ hm).2⟩
      have vb : (∃ x, R w x b) ∧ contains_function b = false := by
        rcases hb with rfl | ⟨k, hm⟩
        · exact ⟨⟨_, h2.1⟩, fb'.1⟩
        · exact ⟨h2.2.2.2 _ _ hm, (fb'.2 _ _ hm).2⟩
      obtain ⟨⟨_, r⟩, f⟩ := va
      obtain ⟨⟨_, r'⟩, f'⟩ := vb
      exact hR _ hk.2 r r' f f'

theorem vkn_eqC2_fv (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FvCtors Q K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) :
    ∀ (n : Nat) (k : LK), fvK Q k = true → ∀ {a a' b b' : Value}, VKn K C CT n k a a' →
      VKn K C CT n k b b' → contains_function a' = false → contains_function b' = false →
      EqC2 O P a' b'
  | 0, _, _, _, _, _, _, h, _, _, _ => h.elim
  | n + 1, _, hk, _, _, _, _, h1, h2, fa, fb =>
    vkF_eqC2_fv hO hK hE hne hP (vkn_eqC2_fv hO hK hE hne hP n) hk h1 h2 fa fb

/-- The semantics compares what values of a kind of `fvK` are lowered to by their normal forms,
where those contain no functions. -/
theorem eqC2_fv_low (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FvCtors Q K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {k : LK} (hk : fvK Q k = true)
    {a a' b b' : Value} (h1 : VK K C k a a' CT) (h2 : VK K C k b b' CT)
    (fa : contains_function a' = false) (fb : contains_function b' = false) : EqC2 O P a' b' := by
  obtain ⟨n, h1⟩ := vk_iff_vkw.mp h1
  obtain ⟨m, h2⟩ := vk_iff_vkw.mp h2
  exact vkn_eqC2_fv hO hK hE hne hP (max n m) k hk (vkn_le (Nat.le_max_left _ _) h1)
    (vkn_le (Nat.le_max_right _ _) h2) fa fb

/-- Where the semantics finds what values without functions of a kind of `fvK` are lowered to
distinct, the values have distinct normal forms, if what they are lowered to contains no
functions. -/
theorem canonD_ne_of_low (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FvCtors Q K.kinds) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {k : LK} (hk : fvK Q k = true)
    {x a y b : Value} (h1 : VK K C k x a CT) (h2 : VK K C k y b CT)
    (fx : contains_function x = false) (fy : contains_function y = false)
    (fa : contains_function a = false) (fb : contains_function b = false) {n : Int}
    (h : O.value_eq P n a b = .Ok false) : canonD x ≠ canonD y := by
  intro e
  have := (eqC2_fv_low hO hK hE hne hP hk h1 h2 fa fb).1 n
  rw [h, decide_eq_true (vk_canonD_fv_mp hK hE hk h1 h2 fx fy e)] at this
  cases this

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction h with
  | nil => intro _ h; cases h
  | cons r _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, .head _, r⟩
    · obtain ⟨y, hy, r'⟩ := ih x hx; exact ⟨y, .tail _ hy, r'⟩

/-- Values of a kind of `nfK` that are lowered, position by position, to values that the semantics
finds distinct in the lowered program `P` are found distinct by the semantics in the input program
`Ps`: what they are lowered to contains no functions (`vk_noClo_nf`), so where the semantics finds
two of those distinct their normal forms differ (`canonD_ne_of_low`), and so do those of the values
without functions (`vk_canonD_fv_mp`), which the semantics of `Ps` compares by their normal
forms (`eqC2_fv`). -/
theorem dist_of_low {Ps : Program} {Cd : Vals} (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : NfCtors Q K.kinds) (hs : NoOwnEq Q K.kinds Ps) (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P)
    (hCd : ∀ g v, Cd g v → contains_function v = true) {k : LK} (hk : nfK Q k = true) :
    ∀ {xs ws : List Value}, List.Forall₂ (fun x w => Has K.kinds Cd k x ∧ VK K C k x w CT) xs ws →
      Dist O P ws → Dist O Ps xs := by
  intro xs ws h
  induction h with
  | nil => exact fun _ => dist_nil
  | @cons x w xs ws hxw hr ih =>
    intro hd
    obtain ⟨h1, h2⟩ := (dist_cons hO).mp hd
    refine (dist_cons hO).mpr ⟨fun fx y hy fy => ?_, ih h2⟩
    obtain ⟨v, hv, hyv⟩ := forall₂_mem_left hr y hy
    have fw := vk_noClo_nf hE hk hxw.2
    have fv := vk_noClo_nf hE hk hyv.2
    obtain ⟨n, hn⟩ := h1 fw v hv fv
    have ne := canonD_ne_of_low hO hK hE.fv hne hP (nfK_fvK hk) hyv.2 hxw.2 fy fx fv fw hn
    exact ⟨0, by rw [(eqC2_fv hO hE.fv hs hCd (nfK_fvK hk) hyv.1 hxw.1 fy fx).1 0,
      decide_eq_false ne]⟩

end Sem

end Own

end Low


section Kinds
variable {E F Q Q' : Id → Bool}

mutual
/-- The kinds of `clK` are of `nfK`, at the datatypes of `clK`. -/
theorem clK_nfK (hF : ∀ s, E s = true → F s = true) : ∀ {k : LK}, clK E F k = true → nfK F k = true
  | .mset _ e, h => clK_nfK hF (k := e) h
  | .mmap _ _ k w, h => by
    simp only [clK, nfK, Bool.and_eq_true] at h ⊢
    exact ⟨⟨clK_nfK hF (elK_clK hF h.1.1), h.1.2⟩, clK_nfK hF h.2⟩
  | .tuple ks, h => clKs_nfKs hF (ks := ks) h
  | .data _, h => h
  | .code _, _ | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _
  | .wrap _, _ | .sbv _, _ | .fp _ _, _ | .rm, _ => rfl
  | .prim, h | .any, h | .fn _ _, h | .tupd _ _, h | .truth, h => by simp [clK] at h
/-- `clK_nfK` of each kind. -/
theorem clKs_nfKs (hF : ∀ s, E s = true → F s = true) :
    ∀ {ks : List LK}, clKs E F ks = true → nfKs F ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [clKs, nfKs, Bool.and_eq_true] at h ⊢; exact ⟨clK_nfK hF h.1, clKs_nfKs hF h.2⟩
end

theorem ClCtors.nf {T : Id → List Ty → Option (Id × List LK)} (h : ClCtors E F T) : NfCtors F T :=
  ⟨h.1, fun c s tps ks hc hs => clKs_nfKs h.2.1 (h.2.2 c s tps ks hc hs)⟩

mutual
/-- `nfK` is monotone in the datatypes. -/
theorem nfK_mono (hQ : ∀ s, Q s = true → Q' s = true) : ∀ {k : LK}, nfK Q k = true → nfK Q' k = true
  | .mset _ e, h => nfK_mono hQ (k := e) h
  | .mmap _ _ k w, h => by
    simp only [nfK, Bool.and_eq_true] at h ⊢; exact ⟨⟨nfK_mono hQ h.1.1, h.1.2⟩, nfK_mono hQ h.2⟩
  | .tuple ks, h => nfKs_mono hQ (ks := ks) h
  | .tupd _ ks, h => nfKs_mono hQ (ks := ks) h
  | .data _, h => hQ _ h
  | .code _, _ | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _
  | .wrap _, _ | .sbv _, _ | .fp _ _, _ | .rm, _ => rfl
  | .prim, h | .any, h | .fn _ _, h | .truth, h => by simp [nfK] at h
/-- `nfK_mono` of each kind. -/
theorem nfKs_mono (hQ : ∀ s, Q s = true → Q' s = true) :
    ∀ {ks : List LK}, nfKs Q ks = true → nfKs Q' ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [nfKs, Bool.and_eq_true] at h ⊢; exact ⟨nfK_mono hQ h.1, nfKs_mono hQ h.2⟩
end

end Kinds

/-- Values of a kind of `fvK` without function values and of distinct normal forms are distinct for
the semantics. -/
theorem dist_of_canonD {O : Oracle} {P : Program} {Q : Id → Bool}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} (hO : O.Sound)
    (hE : FvCtors Q T) (hs : NoOwnEq Q T P) (hCd : ∀ g v, Cd g v → contains_function v = true)
    {k : LK} (hk : fvK Q k = true) :
    ∀ {xs : List Value}, (∀ x ∈ xs, Has T Cd k x) → (∀ x ∈ xs, contains_function x = false) →
      xs.Pairwise (fun a b => canonD a ≠ canonD b) → Dist O P xs
  | [], _, _, _ => dist_nil
  | x :: xs, hh, hf, hp => by
    rw [dist_cons hO]
    refine ⟨fun _ y hy fy => ⟨0, ?_⟩, dist_of_canonD hO hE hs hCd hk (fun z hz => hh z (.tail _ hz))
      (fun z hz => hf z (.tail _ hz)) (List.pairwise_cons.mp hp).2⟩
    have h := (eqC2_fv hO hE hs hCd hk (hh y (.tail _ hy)) (hh x (.head _)) (hf y (.tail _ hy))
      (hf x (.head _))).1 0
    rw [h, decide_eq_false]
    exact fun e => (List.pairwise_cons.mp hp).1 y hy e.symm

end Inox.Lowered
