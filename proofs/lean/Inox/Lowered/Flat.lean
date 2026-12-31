/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.RepK
import all Inox.Semantics

@[expose] public section


/-!
# The lowering of the values with their representatives

What a value is lowered to are the lowerings of the value with its representatives, as it is read by
the codes that read values as they are (`vk_flat`, `vr_flat`): a fact about these codes holds of
those of a program with quotients at the values with their representatives.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {K : CMap} {C : Codes} {CT : DCodes}

namespace Own
variable {code : Int → Option (Value → Prop)} {r1 r2 : Id → List Ty → List Value → List Value}
  {R R' : LK → Value → Value → Prop}

mutual
theorem anyR_code (h : ∀ k v v', R k v v' → R' k v v') : ∀ {v v' : Value},
    AnyR K ⟨code, r1⟩ R v v' → AnyR K ⟨code, r2⟩ R' v v'
  | _, _, .prim h => .prim h
  | _, _, .adt hc hs => .adt hc (anyRs_code h hs)
  | _, _, .tuple hs => .tuple (anyRs_code h hs)
  | _, _, .code hj hb => .code hj hb
  | _, _, .prop p p' e e' => .prop p p' e e'
  | _, _, .kind hk htf h' => .kind hk htf (h _ _ _ h')
theorem anyRs_code (h : ∀ k v v', R k v v' → R' k v v') : ∀ {vs vs' : List Value},
    AnyRs K ⟨code, r1⟩ R vs vs' → AnyRs K ⟨code, r2⟩ R' vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (anyR_code h h1) (anyRs_code h h2)
end

/-- The step reads the codes alone. -/
theorem vkF_code (h : ∀ k v v', R k v v' → R' k v v') {k : LK} {v v' : Value}
    (hv : VKF K ⟨code, r1⟩ CT R k v v') : VKF K ⟨code, r2⟩ CT R' k v v' := by
  cases k
  case any => exact anyR_code h hv
  case data => exact dataR_mono h hv
  case tuple => cases v <;> cases v' <;> first | exact hv.elim | exact rels_mono h hv
  case tupd => cases v <;> cases v' <;> first | exact hv.elim | exact ⟨hv.1, rels_mono h hv.2⟩
  case mset => cases v <;> cases v' <;> first | exact hv.elim | exact pm_mono (h _) hv
  case mmap => cases v <;> cases v' <;> first | exact hv.elim | exact ⟨hv.1, mapLooks_mono (h _) (h _) hv.2⟩
  case code => cases hv with | mk hj hb => exact .mk hj hb
  case fn =>
    obtain ⟨j, ps, h1, h2⟩ := hv
    exact ⟨j, ps, by cases h1 with | mk hj hb => exact .mk hj hb, h2⟩
  all_goals exact hv

theorem vkn_code : ∀ (n : Nat) {k : LK} {v v' : Value},
    VKn K ⟨code, r1⟩ CT n k v v' → VKn K ⟨code, r2⟩ CT n k v v'
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => vkF_code (fun _ _ _ => vkn_code n) h

/-- The relation reads the codes alone. -/
theorem vk_code_rep {k : LK} {v v' : Value} :
    VK K ⟨code, r1⟩ k v v' CT ↔ VK K ⟨code, r2⟩ k v v' CT :=
  ⟨fun h => let ⟨n, h⟩ := vk_iff_vkw.mp h; vk_iff_vkw.mpr ⟨n, vkn_code n h⟩,
    fun h => let ⟨n, h⟩ := vk_iff_vkw.mp h; vk_iff_vkw.mpr ⟨n, vkn_code n h⟩⟩

theorem vk_flat {k : LK} {v v' : Value} : VK K C.flat k v v' CT ↔ VK K C k v v' CT := vk_code_rep

end Own

/-- A value is lowered to what the value with its representatives is. -/
theorem vk_flat {k : LK} {v v' : Value} :
    VK K C k v v' CT ↔ ∃ w, RepV C.rep v w ∧ VK K C.flat k w v' CT :=
  vk_rep.trans (exists_congr fun _ => and_congr Iff.rfl
    (Own.vk_flat.symm.trans (vk_own Codes.flat_plain).symm))

/-- `vk_flat` of each value. -/
theorem vks_flat {ks : List LK} {vs vs' : List Value} :
    VKs K C ks vs vs' CT ↔ ∃ ws, RepVs C.rep vs ws ∧ VKs K C.flat ks ws vs' CT :=
  vks_rep.trans (exists_congr fun _ => and_congr Iff.rfl
    ((Own.vks_rels.trans ((⟨Own.rels_mono fun _ _ _ => Own.vk_flat.mpr,
      Own.rels_mono fun _ _ _ => Own.vk_flat.mp⟩ : _ ↔ _).trans Own.vks_rels.symm)).trans
        (vks_own Codes.flat_plain).symm))

mutual
/-- What a value is lowered to is a lowering of the value with its representatives. -/
theorem vr_factor : ∀ {v v' : Value}, VR K C v v' → ∃ w, RepV C.rep v w ∧ VR K C.flat w v'
  | _, _, .prim h => ⟨_, .leaf (isLeaf_prim h), .prim h⟩
  | _, _, .adt h hs => let ⟨_, r, h'⟩ := vrs_factor hs; ⟨_, .adt r, .adt h h'⟩
  | _, _, .tuple hs => let ⟨_, r, h'⟩ := vrs_factor hs; ⟨_, .tuple r, .tuple h'⟩
  | _, _, .code h hb => ⟨_, .leaf rfl, .code h hb⟩
  | _, _, .prop p p' e e' => ⟨_, .leaf rfl, .prop p p' e e'⟩
theorem vrs_factor : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    ∃ ws, RepVs C.rep vs ws ∧ VRs K C.flat ws vs'
  | _, _, .nil => ⟨_, .nil, .nil⟩
  | _, _, .cons h hs =>
    let ⟨_, h1, h2⟩ := vr_factor h
    let ⟨_, h3, h4⟩ := vrs_factor hs
    ⟨_, .cons h1 h3, .cons h2 h4⟩
end

theorem vr_flat {v v' : Value} : VR K C v v' ↔ ∃ w, RepV C.rep v w ∧ VR K C.flat w v' :=
  ⟨vr_factor, fun ⟨_, h1, h2⟩ => vr_unfactor h1 h2⟩

end Inox.Lowered
