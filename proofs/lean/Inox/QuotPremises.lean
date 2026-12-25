/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagStages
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
# What the input gives of the sorts with an equality, for the stages of the elements of bags

`base_exists` takes, of the sorts with an equality (`Sig.eqs`, such as quotients), that they compare
the values that relate at each stage of the elements of bags with an equivalence, alike in both
programs (`QuotEqs`). `QuotPremises` states once what the input side supplies for this, so that the
laws of the equalities of quotients can discharge it:

* the values that relate at a sort with an equality are values `V` of that sort in the input (`dom`);
* on these, the equality of the input eventually gives a Boolean (`total`), and it is an equivalence
  (`refl`, `symm`, `trans`), whatever the stage;
* at each stage, values that relate get the same eventual Boolean in both programs (`same`), and with
  the same fuel on sorts without bags (`fuel`).

`QuotPremises.stages` gives `QuotEqs` at each stage, and `QuotPremises.ofNone` the premises where no
sort has an equality.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

/-- What the input gives of the sorts with an equality (`S.eqs`) at the stages of the elements of bags
(`stage`), with `V s` the values of the sort `s` in the input. The equivalence laws (`total`, `refl`,
`symm`, `trans`) are of the values of `V`, which the values that relate at each stage are of (`dom`);
`same` and `fuel` relate the equalities of both programs at each stage. -/
structure QuotPremises (O : Oracle) (Ps P : Program) (N : Names) (T0 : Nat → Ty) (S : Sig)
    (κ : Nat → Kind) (V : Id → Value → Prop) : Prop where
  dom : ∀ n s, S.eqs s ≠ none → ∀ a a',
    Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (.adt s) a a' → V s a
  total : ∀ s, S.eqs s ≠ none → ∀ a b, V s a → V s b →
    ∃ r, Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) r
  refl : ∀ s, S.eqs s ≠ none → ∀ a, V s a → Inox.Quotient.Ev (fun n => O.value_eq Ps n a a) true
  symm : ∀ s, S.eqs s ≠ none → ∀ a b, V s a → V s b →
    Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) true →
      Inox.Quotient.Ev (fun n => O.value_eq Ps n b a) true
  trans : ∀ s, S.eqs s ≠ none → ∀ a b c, V s a → V s b → V s c →
    Inox.Quotient.Ev (fun n => O.value_eq Ps n a b) true →
      Inox.Quotient.Ev (fun n => O.value_eq Ps n b c) true →
        Inox.Quotient.Ev (fun n => O.value_eq Ps n a c) true
  same : ∀ n s, S.eqs s ≠ none → ∀ a a' b b',
    Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (.adt s) a a' →
    Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (.adt s) b b' → ∀ r,
      Inox.Quotient.Ev (fun m => O.value_eq Ps m a b) r ↔
        Inox.Quotient.Ev (fun m => O.value_eq P m a' b') r
  /-- On sorts without bags in them (`B`), with the same fuel. -/
  fuel : ∀ n s, S.eqs s ≠ none → ∀ B, S.nb B → B s = true → ∀ a a' b b' m r,
    Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (.adt s) a a' →
    Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (.adt s) b b' →
      O.value_eq Ps m a b = .Ok r → O.value_eq P m a' b' = .Ok r

namespace QuotPremises
variable {O : Oracle} {Ps P : Program} {N : Names} {T0 : Nat → Ty} {S : Sig} {κ : Nat → Kind}
  {V : Id → Value → Prop}

/-- The premises give the equivalences of `base_exists` at each stage. -/
theorem stages (h : QuotPremises O Ps P N T0 S κ V) (n : Nat) :
    QuotEqs O Ps P S (Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S) where
  total s hs a _ b _ ha hb := h.total s hs a b (h.dom n s hs _ _ ha) (h.dom n s hs _ _ hb)
  refl s hs a _ ha := h.refl s hs a (h.dom n s hs _ _ ha)
  symm s hs a _ b _ ha hb := h.symm s hs a b (h.dom n s hs _ _ ha) (h.dom n s hs _ _ hb)
  trans s hs a _ b _ c _ ha hb hc :=
    h.trans s hs a b c (h.dom n s hs _ _ ha) (h.dom n s hs _ _ hb) (h.dom n s hs _ _ hc)
  same s hs := h.same n s hs
  fuel s hs := h.fuel n s hs

/-- No sort has an equality: nothing to supply. -/
theorem ofNone (h : ∀ s, S.eqs s = none) : QuotPremises O Ps P N T0 S κ V where
  dom _ s hs := absurd (h s) hs
  total s hs := absurd (h s) hs
  refl s hs := absurd (h s) hs
  symm s hs := absurd (h s) hs
  trans s hs := absurd (h s) hs
  same _ s hs := absurd (h s) hs
  fuel _ s hs := absurd (h s) hs

end QuotPremises

end Inox.Encoded
