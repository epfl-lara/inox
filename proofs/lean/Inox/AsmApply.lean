/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.AsmDet
public import Inox.AsmHyps
public import Inox.FnApplyBack
import all Inox.Semantics

@[expose] public section


/-!
# Functions that relate, with or without assumptions

`apply_alike_det` and `applyBack` take the determination of encodings in both directions where
bodies may assume propositions (`Sig.asms`). With `Base.hyps` and `Base.hypsB`, `detEncoded` and
`detBacked` give it from what the theorems assume of the programs, for programs with the same
function types and an oracle that respects equivalence: functions that relate then correspond in
both directions whether or not bodies assume propositions (`apply_alike_base`, `applyBack_base`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- No sort has an equality where bodies may assume propositions and functions may be partial, where
these are not both so. -/
theorem eqs_of_notBoth {S : Sig} {Ps : Program}
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) :
    S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none := fun h1 h2 => by
  rcases hA with h | h
  · rw [h] at h1; cases h1
  · rw [h] at h2; cases h2

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2)
  (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none) (hSo : S.Ok) (hF : Funs O Ps P N T0 S) (hR : O.Respects) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
include hB h0 hSo hF hR hFt

/-- Determination is the same in the encoded program wherever bodies may assume propositions, where
no sort then has an equality if functions may be partial (`h0`). -/
theorem detEnc_base : S.asms = true → Inox.AsmConverse.DetEnc O Ps P N R E T0 S := fun h =>
  Inox.AsmConverse.detEncoded hB (h0 h) hSo hF h hR (Inox.AsmConverse.Base.hyps hB hSo hF) hFt

/-- Determination goes back from the encoded program wherever bodies may assume propositions. -/
theorem detBack_base : S.asms = true → DetBack O Ps P N R E T0 S := fun h =>
  Inox.AsmConverse.detBacked hB (h0 h) hSo hF h hR (Inox.AsmConverse.Base.hyps hB hSo hF)
    (Inox.AsmConverse.Base.hypsB hB hSo hF) hFt

/-- Functions that relate have values that relate, for the answers of the typing of functions,
whether or not bodies assume propositions. -/
theorem apply_alike_base (ht : S.totalFns = true) {ks : List Kind} {k : Kind} {f f' : Value}
    (hf : Rel O P N R E T0 S (.fn ks k) f f') :
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f' :=
  apply_alike_det hB hSo hF ht (detEnc_base hB h0 hSo hF hR hFt) hf

/-- Functions that relate correspond in both directions, whether or not bodies assume
propositions. -/
theorem applyBack_base (ht : S.totalFns = true) {ks : List Kind} {k : Kind} {f f' : Value}
    (hf : Rel O P N R E T0 S (.fn ks k) f f') :
    FnTyping.ApplyBack O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f' :=
  applyBack hB hSo hF ht (fun h => ⟨detEnc_base hB h0 hSo hF hR hFt h, detBack_base hB h0 hSo hF hR hFt h⟩) hf

end

end Inox.Encoded
