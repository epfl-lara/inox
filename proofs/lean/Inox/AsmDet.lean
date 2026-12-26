/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.AsmBack
public import Inox.EndsFwdMain
public import Inox.EndsBack
import all Inox.Semantics

@[expose] public section


/-!
# Determination is the same in the input and in the encoded program

`detEnc` and `detBack` with the end of evaluations through encodings proved (`endsFwd`,
`endsBack`, where no sort has an equality when functions may be partial): for programs with the same function types, a question of the input and its
encodings with the converse are determined alike, in both directions.
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.QEquiv Inox.Classes Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2)
  (h0 : ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none) (hSo : S.Ok)
  (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) (hR : O.Respects) (hH : Hyps O Ps P N R E T0 S)
include hB h0 hSo hF hasms hR hH

/-- **Determination is the same in the encoded program**: a question of the input determined `β`
has encodings determined `β`. -/
theorem detEncoded (hFt : ftOf P = ftOf Ps) : DetEnc O Ps P N R E T0 S :=
  detEnc hB hSo hF hasms hR hH hFt fun h => ⟨endsFwd hB hSo hF, endsBack hB (h0 h) hSo hF hasms⟩

/-- **Determination goes back from the encoded program**: an encoding of a question of the input
determined `β` has the question determined `β`. -/
theorem detBacked (hHB : HypsB O Ps N T0 S) (hFt : ftOf P = ftOf Ps) : DetBack O Ps P N R E T0 S :=
  detBack hB hSo hF hasms hR hH hHB hFt fun h => ⟨endsFwd hB hSo hF, endsBack hB (h0 h) hSo hF hasms⟩

end Inox.AsmConverse
