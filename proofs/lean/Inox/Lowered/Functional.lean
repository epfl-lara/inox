/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CanonK
import all Inox.Semantics

@[expose] public section


/-!
# A value of a first-order kind has one lowering

What a value is lowered to at a first-order kind is determined up to the equality of the semantics
(`vk_funD`): two values that it is lowered to have the same normal form. Closures may have several
codes, so that this doesn't hold of the kinds with function values.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Classical

/-- `R` relates a value to values of one normal form. -/
def FnD (R : Value → Value → Prop) : Prop := ∀ a b c, R a b → R a c → canonD b = canonD c

theorem set_fnD {R : Value → Value → Prop} (hR : FnD R) {A B : Ty} {xs ys zs : List Value}
    (h1 : Pm R xs ys) (h2 : Pm R xs zs) : canonD (.SetV A ys) = canonD (.SetV B zs) := by
  refine canonD_set_eq.mpr ⟨fun y hy => ?_, fun z hz => ?_⟩
  · obtain ⟨x, hx, r⟩ := h1.2 y hy
    obtain ⟨z, hz, r'⟩ := h2.1 x hx
    exact ⟨z, hz, hR _ _ _ r' r⟩
  · obtain ⟨x, hx, r⟩ := h2.2 z hz
    obtain ⟨y, hy, r'⟩ := h1.1 x hx
    exact ⟨y, hy, hR _ _ _ r' r⟩

private theorem map_fnD_get {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hlk : LeftD Rk)
    (hfk : FnD Rk) (hl : LeftD Rw) (hf : FnD Rw) {xs ys zs : List MapEntry} {d e e' : Value}
    (h1 : LookRel Rk Rw xs d ys e) (h2 : LookRel Rk Rw xs d zs e') {a' : Value}
    (ha : a' ∈ entryKeys ys) : canonD (mget ys e a') = canonD (mget zs e' a') := by
  obtain ⟨a, fa, ra, rw1⟩ := h1.2.2.1 a' ha
  by_cases h0 : canonD (mget xs d a) = canonD d
  swap
  · obtain ⟨b, hb, eb⟩ : ∃ b ∈ entryKeys xs, canonD b = canonD a := by
      by_contra h1; exact h0 (by rw [mget_none h1])
    obtain ⟨b', r1, r2⟩ := h2.2.1 b hb (by rwa [mget_congr eb])
    rw [mget_congr eb, mget_congr (hfk _ _ _ (hlk _ _ _ r1 eb) ra)] at r2
    exact hf _ _ _ rw1 r2
  by_cases h3 : ∃ b' ∈ entryKeys zs, canonD b' = canonD a'
  · obtain ⟨b', hb, eb⟩ := h3
    obtain ⟨b, fb, r1, r2⟩ := h2.2.2.1 b' hb
    rw [mget_congr eb, mget_congr ((hk _ _ _ _ fb fa r1 ra).mpr eb)] at r2
    exact hf _ _ _ rw1 r2
  rw [mget_none h3]
  exact hf _ _ _ (hl _ _ _ rw1 h0) h2.1

theorem map_fnD {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hlk : LeftD Rk) (hfk : FnD Rk)
    (hl : LeftD Rw) (hf : FnD Rw) {A B A' B' : Ty} {xs ys zs : List MapEntry} {d e e' : Value}
    (h1 : LookRel Rk Rw xs d ys e) (h2 : LookRel Rk Rw xs d zs e') :
    canonD (.MapV A B ys e) = canonD (.MapV A' B' zs e') := by
  refine canonD_map_get.mpr ⟨hf _ _ _ h1.1 h2.1, fun a' ha => ?_⟩
  rcases ha with ha | ha
  · exact map_fnD_get hk hlk hfk hl hf h1 h2 ha
  · exact (map_fnD_get hk hlk hfk hl hf h2 h1 ha).symm

variable {K : CMap} {C : Codes} {CT : DCodes} {E : Id → Bool}

namespace Own

theorem rels_fnD {R : LK → Value → Value → Prop} (hR : ∀ k, foK E k = true → FnD (R k)) :
    ∀ {ks : List LK} {xs ys zs : List Value}, foKs E ks = true → Rels R ks xs ys →
      Rels R ks xs zs → canonDs ys = canonDs zs
  | [], [], [], [], _, _, _ => rfl
  | [], _ :: _, _, _, _, h, _ | [], [], _ :: _, _, _, h, _ | [], [], _, _ :: _, _, _, h
  | _ :: _, [], _, _, _, h, _ | _ :: _, _ :: _, [], _, _, h, _ | _ :: _, _ :: _, _, [], _, _, h =>
    h.elim
  | k :: ks, x :: xs, y :: ys, z :: zs, hk, h1, h2 => by
    simp only [foKs, Bool.and_eq_true] at hk
    simp only [canonDs, List.cons.injEq]
    exact ⟨hR k hk.1 _ _ _ h1.1 h2.1, rels_fnD hR hk.2 h1.2 h2.2⟩

theorem vkF_fnD (hE : FoCtors E K.kinds)
    {R : LK → Value → Value → Prop} (hR : ∀ k, foK E k = true → KeepsD (R k))
    (hl : ∀ k, LeftD (R k)) (hf : ∀ k, foK E k = true → FnD (R k)) {k : LK}
    (hk : foK E k = true) : FnD (VKF K C CT R k) := by
  intro x a b h1 h2
  cases k <;> simp only [foK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case int | prim | bool | bv | real | str => rw [h1.2, h2.2]
  case data s =>
    cases h1 with
    | mk hc hks hs =>
    cases h2 with
    | mk hc' hks' hs' =>
      obtain rfl := hE.1 hks hks'
      rw [hks] at hks'; cases hks'
      rw [hc] at hc'; cases hc'
      simp only [canonD, Value.ADTV.injEq, true_and]
      exact rels_fnD hf (hE.2 _ _ _ _ hks hk) hs hs'
  case wrap c =>
    obtain ⟨i, _, rfl, rfl⟩ := h1
    obtain ⟨j, _, h, rfl⟩ := h2
    cases h; simp [canonD]
  case char | sbv | fp =>
    obtain ⟨i, rfl, rfl, -⟩ := h1
    obtain ⟨j, h, rfl, -⟩ := h2
    cases h; rfl
  case rm =>
    obtain ⟨i, rfl, rfl⟩ := h1
    obtain ⟨j, h, rfl⟩ := h2
    cases h; rfl
  case unit => rw [h1.2, h2.2]
  case tuple ks =>
    cases x <;> cases a <;> try exact h1.elim
    cases b <;> try exact h2.elim
    simpa only [canonD, Value.TupleV.injEq] using rels_fnD hf hk h1 h2
  case tupd c ks =>
    cases x <;> cases a <;> try exact h1.elim
    cases b <;> try exact h2.elim
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    simpa only [canonD, Value.ADTV.injEq, true_and] using rels_fnD hf hk h1 h2
  case mset A e =>
    cases x <;> cases a <;> try exact h1.elim
    cases b <;> try exact h2.elim
    exact set_fnD (hf e hk) h1 h2
  case mmap A B k w =>
    cases x <;> cases a <;> try exact h1.elim
    cases b <;> try exact h2.elim
    exact map_fnD (hR k hk.1.1) (hl k) (hf k hk.1.1) (hl w) (hf w hk.2) (K.looks_inf h1 hk.1.2)
      (K.looks_inf h2 hk.1.2)

theorem vkn_fnD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds) : ∀ (n : Nat) (k : LK), foK E k = true → FnD (VKn K C CT n k)
  | 0, _, _ => fun _ _ _ h _ => h.elim
  | n + 1, _, hk => vkF_fnD hE (vkn_keepsD hK hE n) (vkn_leftD n) (vkn_fnD hK hE n) hk

/-- The values that a value is lowered to at a first-order kind have one normal form. -/
theorem vk_fnD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    {k : LK} (hk : foK E k = true) : FnD fun x x' => VK K C k x x' CT := by
  intro x a b h1 h2
  obtain ⟨n, h1⟩ := vk_iff_vkw.mp h1
  obtain ⟨m, h2⟩ := vk_iff_vkw.mp h2
  exact vkn_fnD hK hE (max n m) k hk _ _ _ (vkn_le (Nat.le_max_left _ _) h1)
    (vkn_le (Nat.le_max_right _ _) h2)

end Own

end Inox.Lowered
