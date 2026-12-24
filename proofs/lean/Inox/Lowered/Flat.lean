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
  | _, _, .kind hk h' => .kind hk (h _ _ _ h')
theorem anyRs_code (h : ∀ k v v', R k v v' → R' k v v') : ∀ {vs vs' : List Value},
    AnyRs K ⟨code, r1⟩ R vs vs' → AnyRs K ⟨code, r2⟩ R' vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (anyR_code h h1) (anyRs_code h h2)
end

end Own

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

end Inox.Lowered
