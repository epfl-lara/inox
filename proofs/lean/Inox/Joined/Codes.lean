/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Values
import all Inox.Semantics

@[expose] public section


/-!
# Values lowered up to the names of constructors, at their kinds

A value that is another one up to the names of the constructors (`VR`) is lowered to it at its kind
(`VK`) where the codes of its function values are codes that the dispatchers of their kinds take
(`DF`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)

mutual
/-- The codes of the function values of `v`, lowered to `v'`, at the positions of the kinds of a
dispatcher, are codes that `CT` accepts for it, through the fields of data. -/
inductive DF (K : CMap) (CT : DCodes) : LK → Value → Value → Prop where
  | code {h : Id} {v v' : Value}
      (hj : ∀ ps b env j, v = .ClosureV ps b env → v' = .IntV j → CT.ct h j v = true) :
      DF K CT (.code h) v v'
  | data {s s0 c c' : Id} {tps tps' : List Ty} {ks : List LK} {vs vs' : List Value}
      (hc : K.kinds c tps = some (s0, ks)) (h : DFs K CT ks vs vs') :
      DF K CT (.data s) (.ADTV c tps vs) (.ADTV c' tps' vs')
  | other {k : LK} {v v' : Value} (hc : ∀ h, k ≠ .code h) (hd : ∀ s, k ≠ .data s) : DF K CT k v v'
  /-- a value without closures, which has no codes -/
  | noClo {k : LK} {v v' : Value} (h : contains_function v = false) : DF K CT k v v'
inductive DFs (K : CMap) (CT : DCodes) : List LK → List Value → List Value → Prop where
  | nil : DFs K CT [] [] []
  | cons {k : LK} {ks : List LK} {v v' : Value} {vs vs' : List Value} (h : DF K CT k v v')
      (hs : DFs K CT ks vs vs') : DFs K CT (k :: ks) (v :: vs) (v' :: vs')
end

variable {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals}
  {P : Id → Bool}

/-- The kinds of `LK.plain`, where those of datatypes are of the datatypes of `P`. -/
def _root_.Inox.Lowered.LK.plainIn (P : Id → Bool) : LK → Bool
  | .data s => P s
  | k => k.plain

mutual
/-- A value that is another one up to the names of the constructors, of a kind whose fields are of
the kinds of `LK.plainIn`, is lowered to it at the kind, where `DF` holds of its codes. -/
theorem vk_of_vr_df (hr : C.Plain)
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → P s = true →
      ks.all (LK.plainIn P) = true)
    (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e) :
    ∀ {v v' : Value} {k : LK}, k.plainIn P = true → VR K C v v' → Has K.kinds Cd k v →
      DF K CT k v v' → VK K C k v v' CT
  | _, _, k, hk, .prim hp, hh, _ => by
    cases hh with
    | data => simp [IsPrim] at hp
    | code hc => obtain ⟨_, _, _, rfl⟩ := hCd _ _ hc; simp [IsPrim] at hp
    | any => exact vk_any.mpr (.prim hp)
    | prim => exact ⟨hp, rfl⟩
    | int | bool => exact ⟨⟨_, rfl⟩, rfl⟩
    | bv h | str h => exact ⟨⟨_, rfl, h⟩, rfl⟩
    | real h => exact ⟨⟨_, _, rfl, h⟩, rfl⟩
    | fn => simp [LK.plainIn, LK.plain] at hk
    | _ => simp [LK.plainIn, LK.plain] at hk
  | _, _, k, hk, .adt hc hs, hh, hd => by
    cases hh with
    | fn => simp [LK.plainIn, LK.plain] at hk
    | data hc' hv =>
      refine vk_adt_iff.mpr ⟨_, _, _, _, _, rfl, hc, hc', ?_⟩
      rw [hr] at hs ⊢
      refine vks_of_vrs_dfs hr hT hCd (hT _ _ _ _ hc' hk) hs hv ?_
      cases hd with
      | data h1 h2 => rw [hc'] at h1; cases h1; exact .inr h2
      | other _ h => exact absurd rfl (h _)
      | noClo h => exact .inl (by simpa [contains_function] using h)
    | code h => obtain ⟨_, _, _, h⟩ := hCd _ _ h; cases h
    | any => exact vk_any_of_vr (.adt hc hs)
    | prim hp => simp [IsPrim] at hp
  | _, _, k, hk, .tuple hs, hh, _ => by
    cases hh with
    | code h => obtain ⟨_, _, _, h⟩ := hCd _ _ h; cases h
    | any => exact vk_any_of_vr (.tuple hs)
    | prim hp => simp [IsPrim] at hp
    | fn => simp [LK.plainIn, LK.plain] at hk
    | _ => simp [LK.plainIn, LK.plain] at hk
  | _, _, k, hk, .code hj hb, hh, hd => by
    cases hh with
    | code h =>
      cases hd with
      | code h' =>
        obtain ⟨B', hj', hb'⟩ := codesAt_mk hj hb (h' _ _ _ _ rfl rfl)
        exact vk_code_of hj' hb'
      | other h => exact absurd rfl (h _)
      | noClo h => simp [contains_function] at h
    | any => exact vk_any_of_vr (.code hj hb)
    | prim hp => simp [IsPrim] at hp
    | _ => simp [LK.plainIn, LK.plain] at hk
  | _, _, k, hk, .prop p p' e e', hh, _ => by
    cases hh with
    | fn => simp [LK.plainIn, LK.plain] at hk
    | code h => obtain ⟨_, _, _, h⟩ := hCd _ _ h; cases h
    | any => exact vk_any_of_vr (.prop p p' e e')
    | prim hp => simp [IsPrim] at hp
    | truth => simp [LK.plainIn, LK.plain] at hk
/-- `vk_of_vr_df` position by position. -/
theorem vks_of_vrs_dfs (hr : C.Plain)
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → P s = true →
      ks.all (LK.plainIn P) = true)
    (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e) :
    ∀ {vs vs' : List Value} {ks : List LK}, ks.all (LK.plainIn P) = true → VRs K C vs vs' →
      Has K.kinds Cd (.tuple ks) (.TupleV vs) → any_contains_function vs = false ∨ DFs K CT ks vs vs' →
      VKs K C ks vs vs' CT
  | _, _, _, _, .nil, hh, _ => by cases hh; trivial
  | _, _, _, hk, .cons h hs, hh, hd => by
    cases hh with
    | tupleCons h1 h2 =>
      simp only [List.all_cons, Bool.and_eq_true] at hk
      simp only [any_contains_function, Bool.or_eq_false_iff] at hd
      refine ⟨vk_of_vr_df hr hT hCd hk.1 h h1 ?_, vks_of_vrs_dfs hr hT hCd hk.2 hs h2 ?_⟩
      · rcases hd with hd | hd
        · exact .noClo hd.1
        · cases hd; assumption
      · rcases hd with hd | hd
        · exact .inl hd.2
        · cases hd; exact .inr ‹_›
end

end Inox.Joined
