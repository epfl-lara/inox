module

public import Inox.Joined.CmpEq
public import Inox.SetOps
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
# Sets of values that may contain functions

The equality says that two values of a type of `CmpTy` are the same only where neither has
closures in its normal form (`value_eq_cf`), and related values without closures have the same
normal form (`tr_cf`). So membership, inclusion and equality give the same results on sets whose
elements match each other in any order (`SetRel`), and insertion, union, intersection and
difference keep such sets matched.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

/-! ## Values that the equality finds the same -/

section True
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {n : Int} (hO : O.SoundRest)
include hO

end True

/-! ## Related values without closures -/

section Rel
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program}

mutual
/-- Related values have the same normal form if one of them has no closures in its. -/
theorem tr_cf : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → CmpP P T → (cfV a ∨ cfV b) →
    canonD a = canonD b
  | _, _, _, _, .base _, _, _ => rfl
  | _, _, _, _, .tuple h, hT, hc => by
    rw [cfV_tuple, cfV_tuple] at hc
    simp only [canonD]; rw [trl_cf h (by simpa only [CmpStep] using hT.step) hc]
  | _, _, _, _, .adt hF h _ _, hT, hc => by
    rw [cfV_adt, cfV_adt] at hc
    have hT := hT.step; simp only [CmpStep] at hT
    simp only [canonD]; rw [trl_cf h (hT.2 _ _ hF) hc]
  | _, _, _, _, .set h _, hT, hc => by
    rw [cfV_set, cfV_set] at hc
    have h := tre_cf h (by simpa only [CmpStep] using hT.step)
    exact canonD_set_eq.mpr ⟨fun x hx => by
        obtain ⟨y, hy, h⟩ := h.1 x hx
        exact ⟨y, hy, (h (hc.imp (fun h => h x hx) (fun h => h y hy))).symm⟩,
      fun y hy => by
        obtain ⟨x, hx, h⟩ := h.2.1 y hy
        exact ⟨x, hx, h (hc.imp (fun h => h x hx) (fun h => h y hy))⟩⟩
  | _, _, _, _, .setS _ _ _ h hm _, hT, hc => by
    rw [cfV_set, cfV_set] at hc
    have h := (tre_cf h (by simpa only [CmpStep] using hT.step)).2.2
    exact canonD_set_eq.mpr ⟨fun x hx => by
        obtain ⟨y, hy, hp | hp⟩ := hm.1 x hx
        · exact ⟨y, hy, (h _ hp (hc.imp (fun h => h x hx) (fun h => h y hy))).symm⟩
        · exact ⟨y, hy, hp.1.symm⟩,
      fun y hy => by
        obtain ⟨x, hx, hp | hp⟩ := hm.2 y hy
        · exact ⟨x, hx, h _ hp (hc.imp (fun h => h x hx) (fun h => h y hy))⟩
        · exact ⟨x, hx, hp.1⟩⟩
  | _, _, _, _, .map h hd hok, hT, hc => by
    have hv := trm_valMap h
    have hv' := trm_valMap_r h
    have hT := hT.step; simp only [CmpStep] at hT
    rw [cfV_map fun x hx => cfV_of_noClo (fo_no_closure hT.1 (valMap_iff.mp hv x hx).1),
      cfV_map fun y hy => cfV_of_noClo (fo_no_closure hT.1 (valMap_iff.mp hv' y hy).1)] at hc
    have hd := tr_cf hd hT.2.2
    exact canonD_map_iff.mpr ⟨hd (hc.imp And.left And.left), fun κ =>
      trm_cf h hT.1 hT.2.1.mapK hT.2.2 κ hd (hc.imp (fun h => h.2 κ) (fun h => h.2 κ))⟩
  | _, _, _, _, .mapS (xs := xs) (ys := ys) _ _ _ h hd hok, hT, hc => by
    have hT := hT.step; simp only [CmpStep] at hT
    have hk : ∀ x ∈ xs, cfV (entryKey x) := fun x hx =>
      cfV_of_noClo (fo_no_closure hT.1 (valMap_iff.mp (trc_valMap (h (eqKey (entryKey x)))) x
        (List.mem_filter.mpr ⟨hx, by simp⟩)).1)
    have hk' : ∀ x ∈ ys, cfV (entryKey x) := fun x hx =>
      cfV_of_noClo (fo_no_closure hT.1 (valMap_iff.mp (trc_valMap_r (h (eqKey (entryKey x)))) x
        (List.mem_filter.mpr ⟨hx, by simp⟩)).1)
    rw [cfV_map hk, cfV_map hk'] at hc
    have hd := tr_cf hd hT.2.2
    refine canonD_map_iff.mpr ⟨hd (hc.imp And.left And.left), fun κ => ?_⟩
    have hs : ∀ (es : List MapEntry) δ, lookupK κ (clsE κ es) δ = lookupK κ es δ := fun es δ => by
      simp [lookupK, clsE, List.filter_filter]
    have := trc_cf (h κ) hT.1 hT.2.1.mapK hT.2.2 κ hd
    rw [hs, hs] at this
    exact this (hc.imp (fun h => h.2 κ) (fun h => h.2 κ))
  | _, _, _, _, .refine h, hT, hc => tr_cf h hT.step hc
  | _, _, _, _, .perm _ _ _ _ h, _, _ => h
  | _, _, _, _, .permK _ _ ha hb h, hT, _ => by
    have hk := keyTy_of_cmpTy hT
    rw [← canonK_eq_canonD (noFin_of_keyTy hk ha), ← canonK_eq_canonD (noFin_of_keyTy hk hb)]; exact h
  | _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf hg, _, hc => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg
    rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | _, _, _, _, .comp _ _ hf hg, _, hc | _, _, _, _, .sem _ hf hg, _, hc => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg
    rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | _, _, _, _, .clo (hsd := _) .., _, hc => by rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | _, _, _, _, .bag (hsd := _) _, hT, _ | _, _, _, _, .prop (hsd := _) .., hT, _
  | _, _, _, _, .any, hT, _ => by
    have := hT.step; simp [CmpStep] at this

theorem trl_cf : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    (∀ T ∈ Ts, CmpP P T) → ((∀ x ∈ xs, cfV x) ∨ ∀ y ∈ ys, cfV y) → canonDs xs = canonDs ys
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons h t, hT, hc => by
    simp only [canonDs]
    rw [tr_cf h (hT _ (.head _)) (hc.imp (fun h => h _ (.head _)) (fun h => h _ (.head _))),
      trl_cf t (fun T hm => hT T (.tail _ hm)) (hc.imp (fun h z hz => h z (.tail _ hz))
        (fun h z hz => h z (.tail _ hz)))]

theorem tre_cf : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys → CmpP P T →
    (∀ x ∈ xs, ∃ y ∈ ys, (cfV x ∨ cfV y) → canonD x = canonD y) ∧
      (∀ y ∈ ys, ∃ x ∈ xs, (cfV x ∨ cfV y) → canonD x = canonD y) ∧
      ∀ p ∈ xs.zip ys, (cfV p.1 ∨ cfV p.2) → canonD p.1 = canonD p.2
  | _, _, _, _, .nil, _ => by simp
  | _, _, _, _, .cons h t, hT => by
    have h0 := tr_cf h hT
    obtain ⟨h1, h2, h3⟩ := tre_cf t hT
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, h0⟩
      · obtain ⟨y, hy, h⟩ := h1 x hx; exact ⟨y, .tail _ hy, h⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, .head _, h0⟩
      · obtain ⟨x, hx, h⟩ := h2 y hy; exact ⟨x, .tail _ hx, h⟩
    · rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h0
      · exact h3 p hp

theorem trm_cf : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true → FoKeys P K → CmpP P V → ∀ (κ : Int) {d d' : Value},
    ((cfV d ∨ cfV d') → canonD d = canonD d') →
    (cfV (lookupK κ xs d) ∨ cfV (lookupK κ ys d')) →
    canonD (lookupK κ xs d) = canonD (lookupK κ ys d')
  | _, _, _, _, _, .nil, _, _, _, κ, _, _, hd, hc => hd hc
  | _, _, _, _, _, .cons (a := a) (b := b) (c := c) (d := e) (as := as) (bs := bs) h hv t, hK, hKc, hV, κ,
      d, d', hd, hc => by
    have hk : eqKey a = eqKey b := eqKey_eq_iff.mpr (tr_fo h hK hKc)
    by_cases hκ : eqKey a = κ
    · have e1 : lookupK κ (.MapEntry a c :: as) d = c := by
        rw [lookupK_cons]; exact ite_eq_left hκ
      have e2 : lookupK κ (.MapEntry b e :: bs) d' = e := by
        rw [lookupK_cons]; exact ite_eq_left (hk ▸ hκ)
      rw [e1, e2] at hc ⊢
      exact tr_cf hv hV hc
    · have e1 : lookupK κ (.MapEntry a c :: as) d = lookupK κ as d := by
        rw [lookupK_cons]; exact ite_eq_right hκ
      have e2 : lookupK κ (.MapEntry b e :: bs) d' = lookupK κ bs d' := by
        rw [lookupK_cons]; exact ite_eq_right (hk ▸ hκ)
      rw [e1, e2] at hc ⊢
      exact trm_cf t hK hKc hV κ hd hc

theorem trc_cf : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry}, TRCq Ws P l K V d d' xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true → FoKeys P K → CmpP P V → ∀ (κ : Int),
    ((cfV d ∨ cfV d') → canonD d = canonD d') →
    (cfV (lookupK κ xs d) ∨ cfV (lookupK κ ys d')) →
    canonD (lookupK κ xs d) = canonD (lookupK κ ys d')
  | _, _, _, _, _, _, _, .same h, hK, hKc, hV, κ, hd, hc => trm_cf h hK hKc hV κ hd hc
  | _, _, _, _, _, _, _, .left _ _ h, _, _, hV, κ, hd, hc => by
    rw [lookupK_cons] at hc ⊢
    split at hc
    · next hk => rw [ite_eq_left hk]; exact tr_cf h hV hc
    · next hk => rw [ite_eq_right hk]; exact hd hc
  | _, _, _, _, _, _, _, .right _ _ h, _, _, hV, κ, hd, hc => by
    rw [lookupK_cons] at hc ⊢
    split at hc
    · next hk => rw [ite_eq_left hk]; exact tr_cf h hV hc
    · next hk => rw [ite_eq_right hk]; exact hd hc
end

mutual
theorem tr_contains_function : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → contains_function a = contains_function b
  | _, _, _, _, .base _ => rfl
  | _, _, _, _, .tuple h => by simp only [contains_function]; exact trl_contains_function h
  | _, _, _, _, .adt _ h _ _ => by simp only [contains_function]; exact trl_contains_function h
  | _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf hg => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg; rfl
  | _, _, _, _, .comp _ _ hf hg | _, _, _, _, .sem _ hf hg => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg; rfl
  | _, _, _, _, .clo (hsd := _) .. => rfl
  | _, _, _, _, .prop (hsd := _) .. => rfl
  | _, _, _, _, .any => rfl
  | _, _, _, _, .set h _ => by simp only [contains_function]; exact tre_contains_function h
  | _, _, _, _, .setS (as := as) (bs := bs) (xs := xs) (ys := ys) _ _ _ h hm _ => by
    -- related elements both have closures or both none, and the others match without closures
    have hp : ∀ p ∈ as.zip bs, contains_function p.1 = contains_function p.2 := tre_contains_function_zip h
    simp only [contains_function]
    rw [Bool.eq_iff_iff, any_contains_function_iff, any_contains_function_iff]
    constructor
    · rintro ⟨x, hx, hc⟩
      obtain ⟨y, hy, h | h⟩ := hm.1 x hx
      · exact ⟨y, hy, (hp _ h).symm.trans hc⟩
      · rw [h.2.1] at hc; cases hc
    · rintro ⟨y, hy, hc⟩
      obtain ⟨x, hx, h | h⟩ := hm.2 y hy
      · exact ⟨x, hx, (hp _ h).trans hc⟩
      · rw [h.2.2] at hc; cases hc
  | _, _, _, _, .bag (hsd := _) h => by simp only [contains_function]; exact trb_contains_function h
  | _, _, _, _, .map h hd _ => by
    simp only [contains_function]; rw [trm_contains_function h, tr_contains_function hd]
  | _, _, _, _, .mapS (xs := xs) (ys := ys) hK _ _ h hd _ => by
    simp only [contains_function]
    have hd := tr_contains_function hd
    -- the entries of each class of keys are related, given the defaults
    have hc := fun κ => trc_contains_function (h κ) hK hd
    have key : ∀ {xs ys : List MapEntry} {d d' : Value},
        (∀ κ, (any_contains_function_map (clsE κ xs) || contains_function d) =
          (any_contains_function_map (clsE κ ys) || contains_function d')) → contains_function d = contains_function d' →
        (any_contains_function_map xs || contains_function d) = true →
          (any_contains_function_map ys || contains_function d') = true := by
      intro xs ys d d' hc hd h
      rw [Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · obtain ⟨k, v, hm, hkv⟩ := any_contains_function_map_iff.mp h
        have hm : MapEntry.MapEntry k v ∈ clsE (eqKey k) xs := by
          simp only [clsE]; exact List.mem_filter.mpr ⟨hm, by simp [entryKey]⟩
        have h1 := hc (eqKey k)
        rw [any_contains_function_map_iff.mpr ⟨k, v, hm, hkv⟩, Bool.true_or, eq_comm, Bool.or_eq_true] at h1
        refine h1.imp (fun h1 => ?_) id
        obtain ⟨k', v', hm', h'⟩ := any_contains_function_map_iff.mp h1
        exact any_contains_function_map_iff.mpr ⟨k', v', (List.mem_filter.mp hm').1, h'⟩
      · exact .inr (hd ▸ h)
    rw [Bool.eq_iff_iff]
    exact ⟨key hc hd, key (fun κ => (hc κ).symm) hd.symm⟩
  | _, _, _, _, .refine h => tr_contains_function h
  | _, _, _, _, .perm hT _ ha hb _ => by rw [fo_no_closure hT ha, fo_no_closure hT hb]
  | _, _, _, _, .permK hT _ ha hb _ => by rw [fo_no_closure hT ha, fo_no_closure hT hb]

theorem trl_contains_function : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    any_contains_function xs = any_contains_function ys
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons h t => by
    simp only [any_contains_function]; rw [tr_contains_function h, trl_contains_function t]

theorem tre_contains_function : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    any_contains_function xs = any_contains_function ys
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons h t => by
    simp only [any_contains_function]; rw [tr_contains_function h, tre_contains_function t]

theorem tre_contains_function_zip : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    ∀ p ∈ xs.zip ys, contains_function p.1 = contains_function p.2
  | _, _, _, _, .nil, _, hp => by simp at hp
  | _, _, _, _, .cons h t, p, hp => by
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact tr_contains_function h
    · exact tre_contains_function_zip t p hp

theorem trb_contains_function : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    any_contains_function_bag xs = any_contains_function_bag ys
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons h t => by
    simp only [any_contains_function_bag]; rw [tr_contains_function h, trb_contains_function t]

theorem trm_contains_function : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    any_contains_function_map xs = any_contains_function_map ys
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons h hv t => by
    simp only [any_contains_function_map]
    rw [tr_contains_function h, tr_contains_function hv, trm_contains_function t]

theorem trc_contains_function : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true →
    contains_function d = contains_function d' →
    (any_contains_function_map xs || contains_function d) = (any_contains_function_map ys || contains_function d')
  | _, _, _, _, _, _, _, .same h, _, hd => by rw [trm_contains_function h, hd]
  | _, _, _, _, _, _, _, .left _ hk h, hK, hd => by
    simp [any_contains_function_map, fo_no_closure hK hk, tr_contains_function h, hd]
  | _, _, _, _, _, _, _, .right _ hk h, hK, hd => by
    simp [any_contains_function_map, fo_no_closure hK hk, ← tr_contains_function h, hd]
end

end Rel

end Inox.Joined
