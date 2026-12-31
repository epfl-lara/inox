/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CanonK
import all Inox.Semantics

@[expose] public section


/-!
# The values that one value is lowered to

A value of the input of a kind of elements of sets (`clK`), such as a set of function values, is
lowered to values of one normal form (`vk_canon`), where each function value inside has one code at
its dispatcher (`OneCode`). So the query compares what one value is lowered to in two places as
equal values, also where Inox doesn't compare the value with itself, as function values.
-/

namespace Inox.Lowered.Own

open Inox.Semantics
open Classical

variable {E F G H : Id → Bool} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals}

mutual
/-- The function values inside the values of the kind are of dispatchers of `G`, those in datatypes
where `H` has them. -/
def codesIn (G H : Id → Bool) : LK → Bool
  | .code g | .fn g _ => G g
  | .data s => H s
  | .mset _ e => codesIn G H e
  | .mmap _ _ k w => codesIn G H k && codesIn G H w
  | .tuple ks | .tupd _ ks => codesIns G H ks
  | _ => true
/-- `codesIn` of each kind. -/
def codesIns (G H : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => codesIn G H k && codesIns G H ks
end

theorem codesIns_eq_all (G H : Id → Bool) : ∀ ks : List LK, codesIns G H ks = ks.all (codesIn G H)
  | [] => rfl
  | k :: ks => by simp only [codesIns, List.all_cons, codesIns_eq_all G H ks]

/-- Each function value has at most one code at each dispatcher of `G`, and the datatypes of `H`
have fields with function values of these only. -/
structure OneCode (G H : Id → Bool) (K : CMap) (C : Codes) (CT : DCodes) : Prop where
  one : ∀ h, G h = true → ∀ v j j' B B', codesAt CT h C j = some B → B v →
    codesAt CT h C j' = some B' → B' v → j = j'
  data : ∀ c s tps ks, K.kinds c tps = some (s, ks) → H s = true → codesIns G H ks = true

/-- `R` relates each value of `H` to values of one normal form. -/
def OneD (H : Value → Prop) (R : Value → Value → Prop) : Prop :=
  ∀ v a b, H v → R v a → R v b → canonD a = canonD b

theorem rels_oneD {R : LK → Value → Value → Prop}
    (hR : ∀ k, clK E F k = true → codesIn G H k = true → OneD (Has K.kinds Cd k) (R k)) :
    ∀ {ks : List LK} {vs as bs : List Value}, clKs E F ks = true → codesIns G H ks = true →
      Has K.kinds Cd (.tuple ks) (.TupleV vs) → Rels R ks vs as → Rels R ks vs bs →
      canonDs as = canonDs bs
  | [], vs, as, bs, _, _, _, h1, h2 => by
    cases vs <;> cases as <;> simp only [Rels] at h1
    cases bs <;> simp only [Rels] at h2
    rfl
  | k :: ks, vs, as, bs, hk, hg, hh, h1, h2 => by
    cases vs <;> cases as <;> simp only [Rels] at h1
    cases bs <;> simp only [Rels] at h2
    simp only [clKs, codesIns, Bool.and_eq_true] at hk hg
    cases hh with
    | tupleCons hv hr =>
      simp only [canonDs, hR k hk.1 hg.1 _ _ _ hv h1.1 h2.1, rels_oneD hR hk.2 hg.2 hr h1.2 h2.2]

theorem set_oneD {H : Value → Prop} {R : Value → Value → Prop} (hR : OneD H R) {A B : Ty}
    {xs as bs : List Value} (hx : ∀ x ∈ xs, H x) (h1 : Pm R xs as) (h2 : Pm R xs bs) :
    canonD (.SetV A as) = canonD (.SetV B bs) := by
  refine canonD_set_eq.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨x, hm, r⟩ := h1.2 a ha
    obtain ⟨b, hb, r'⟩ := h2.1 x hm
    exact ⟨b, hb, hR _ _ _ (hx x hm) r' r⟩
  · obtain ⟨x, hm, r⟩ := h2.2 b hb
    obtain ⟨a, ha, r'⟩ := h1.1 x hm
    exact ⟨a, ha, hR _ _ _ (hx x hm) r' r⟩

theorem map_oneD {H : Value → Prop} {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hl : LeftD Rw)
    (hR : OneD H Rw) {A B A' B' : Ty} {xs as bs : List MapEntry} {d a0 b0 : Value}
    (hf : ∀ a ∈ entryKeys xs, FoV a) (hd : H d)
    (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → H b) (h1 : LookRel Rk Rw xs d as a0)
    (h2 : LookRel Rk Rw xs d bs b0) : canonD (.MapV A B as a0) = canonD (.MapV A' B' bs b0) := by
  have hget : ∀ a, H (mget xs d a) := fun a => by
    rcases mget_mem xs d a with h | ⟨b, hm, -⟩
    · rwa [h]
    · exact hx _ _ hm
  have key : ∀ {a a' : Value}, FoV a → Rk a a' →
      canonD (mget as a0 a') = canonD (mget bs b0 a') := fun {a a'} fa ha =>
    hR _ _ _ (hget a) (lookRel_get (A := A) (B := B) hk hl (.inr hf) h1 fa ha)
      (lookRel_get (A := A) (B := B) hk hl (.inr hf) h2 fa ha)
  refine canonD_map_get.mpr ⟨hR _ _ _ hd h1.1 h2.1, fun a' ha => ?_⟩
  rcases ha with ha | ha
  · obtain ⟨a, fa, r, -⟩ := h1.2.2.1 a' ha; exact key fa r
  · obtain ⟨a, fa, r, -⟩ := h2.2.2.1 a' ha; exact key fa r

theorem vkn_oneD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hC : OneCode G H K C CT) :
    ∀ (n : Nat) (k : LK), clK E F k = true → codesIn G H k = true →
      OneD (Has K.kinds Cd k) (VKn K C CT n k)
  | 0, _, _, _ => fun _ _ _ _ h _ => h.elim
  | n + 1, k, hk, hg => by
    have hR := vkn_oneD hK hE hF hC n
    intro v a b hv h1 h2
    simp only [VKn] at h1 h2
    cases k <;> simp only [clK, Bool.false_eq_true, Bool.and_eq_true] at hk <;>
      simp only [codesIn, Bool.and_eq_true] at hg
    case int | bool | bv | str | real => rw [h1.2, h2.2]
    case data s =>
      cases hv with
      | data hc0 hh =>
      cases h1 with
      | mk hc hks hs =>
      cases h2 with
      | mk hc' hks' hs' =>
        obtain rfl := hE.1 hks hks'
        obtain rfl := hE.1 hc0 hks
        rw [hc0] at hks hks'; cases hks; cases hks'
        rw [hc] at hc'; cases hc'
        simp only [canonD, rels_oneD hR (hF.2.2 _ _ _ _ hc0 hk) (hC.data _ _ _ _ hc0 hg) hh hs hs']
    case wrap c =>
      obtain ⟨i, _, rfl, rfl⟩ := h1
      obtain ⟨j, _, e, rfl⟩ := h2
      cases e; simp [canonD]
    case char | sbv | fp =>
      obtain ⟨i, rfl, rfl, -⟩ := h1
      obtain ⟨j, e, rfl, -⟩ := h2
      cases e; rfl
    case rm =>
      obtain ⟨i, rfl, rfl⟩ := h1
      obtain ⟨j, e, rfl⟩ := h2
      cases e; rfl
    case code g =>
      cases (h1 : CodeR _ _ _) with
      | mk hj hb =>
      cases (h2 : CodeR _ _ _) with
      | mk hj' hb' => rw [hC.one _ hg _ _ _ _ _ hj hb hj' hb']
    case unit => rw [h1.2, h2.2]
    case tuple ks =>
      cases v <;> cases a <;> try exact h1.elim
      cases b <;> try exact h2.elim
      simp only [canonD, rels_oneD hR hk hg hv h1 h2]
    case mset A e =>
      cases v <;> cases a <;> try exact h1.elim
      cases b <;> try exact h2.elim
      cases hv with
      | mset h _ _ => exact set_oneD (hR e hk hg) h h1 h2
    case mmap A B k w =>
      cases v <;> cases a <;> try exact h1.elim
      cases b <;> try exact h2.elim
      cases hv with
      | mmap hk' hw hd _ _ _ =>
        exact map_oneD (vkn_keepsD hK hE.fo n k (elK_foK hk.1.1)) (vkn_leftD n w) (hR w hk.2 hg.2)
          (fun a ha => let ⟨_, hm⟩ := entryKeys_mem ha; has_foV hE.fo (hk' _ _ hm) (elK_foK hk.1.1))
          hd hw (K.looks_inf h1 hk.1.2) (K.looks_inf h2 hk.1.2)

/-- What a value of a kind of elements of sets is lowered to has one normal form, whatever function
values it holds, where these are of dispatchers with one code for each. -/
theorem vk_canon (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hC : OneCode G H K C CT) {k : LK}
    (hk : clK E F k = true) (hg : codesIn G H k = true) {v a b : Value} (hv : Has K.kinds Cd k v)
    (h1 : VK K C k v a CT)
    (h2 : VK K C k v b CT) : canonD a = canonD b := by
  obtain ⟨n, h1⟩ := vk_iff_vkw.mp h1
  obtain ⟨m, h2⟩ := vk_iff_vkw.mp h2
  exact vkn_oneD hK hE hF hC (max n m) k hk hg _ _ _ hv (vkn_le (Nat.le_max_left _ _) h1)
    (vkn_le (Nat.le_max_right _ _) h2)

end Inox.Lowered.Own
