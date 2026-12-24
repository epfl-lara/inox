module

public import Inox.EncodedWith
import all Inox.Semantics

@[expose] public section

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section Inj
variable {N : Names} {S : Sig} {Te : Ty} {Γ : Id → Option Kind}

/-- Types made of the element type decode to themselves when it does. -/
theorem decTys_const {N : Names} {Te : Ty} (hTe : decTy N Te = Te) :
    ∀ {tps : List Ty}, (∀ t ∈ tps, t = Te) → decTys N tps = tps
  | [], _ => rfl
  | t :: ts, h => by
    simp only [decTys]
    rw [h t (by simp), hTe, ← h t (by simp), decTys_const hTe (fun x hx => h x (by simp [hx]))]

/-- The type arguments of a monomorphic constructor are those it is encoded from. -/
theorem adt_tps {N : Names} {Te : Ty} (hTe : decTy N Te = Te) {tps tps2 : List Ty}
    (h : ∀ t ∈ tps, t = Te) (he : tps = encTys N tps2) (hnb : noBags N tps2 = true) :
    tps = tps2 := by
  rw [← decs_encs N tps2 hnb, ← he, decTys_const hTe h]

end Inj

end Inox.Encoded
