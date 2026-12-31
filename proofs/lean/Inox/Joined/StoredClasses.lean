/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.StoredNest
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# What the lowering of stored values needs, from the hypotheses of the classes

`up_stored` and `up_own` ask that the equality of the semantics follows that of what the values are
lowered to (`ElRel`), that it returns, and that the values hold no function value, at the kinds of their
sets. `ClassHyps` gives all three at the kinds whose equality is kept: the lowering keeps the
equality of the kinds of `clK` (`ClassHyps.keeps`), the equivalences of the quotients have their laws
(`ClassHyps.laws`), and the values of these kinds are first-order.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (Shape Veq)

mutual
/-- The keys of the maps in the values of a kind whose equality is kept are of kinds of elements. -/
theorem keysIn_of_repKind {E F : Id → Bool} : ∀ {k : LK}, repKind F k = true → keysIn E k = true
  | .tuple ks, h => keysIns_of_repKinds (ks := ks) (by simpa only [repKind] using h)
  | .mset _ e, h => keysIn_of_repKind (k := e) (by simpa only [repKind] using h)
  | .mmap _ _ k w, h => by
    simp only [repKind, Bool.and_eq_true] at h
    have hk := h.2.2
    simp only [keysIn, keysIn_of_repKind (k := w) h.1.2, Bool.and_true]
    cases k <;> first | rfl | simp [keyKindInf] at hk
  | .int, _ | .bool, _ | .real, _ | .str, _ | .bv _ _, _ | .data _, _ | .prim, _ | .any, _ | .code _, _
  | .wrap _, _ | .char, _ | .unit, _ | .sbv _, _ | .fn _ _, _ | .fp _ _, _ | .rm, _ | .tupd _ _, _
  | .truth, _ => rfl
/-- `keysIn_of_repKind` of each kind. -/
theorem keysIns_of_repKinds {E F : Id → Bool} : ∀ {ks : List LK}, repKinds F ks = true →
    keysIns E ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, Bool.and_eq_true] at h
    simp only [keysIns, keysIn_of_repKind h.1, keysIns_of_repKinds h.2, Bool.and_self]
end

mutual
/-- The kinds of `nestKind` are of the instances whose equality is kept, where these hold `W` and `U`. -/
theorem nestKind_repKind {W U E : Id → Bool} (hW : ∀ s, W s = true → E s = true)
    (hU : ∀ s, U s = true → E s = true) : ∀ {k : LK}, nestKind W U k = true → repKind E k = true
  | .tuple ks, h => by
    simp only [nestKind, Bool.or_eq_true] at h
    rcases h with h | h
    · exact repKind_mono hW h
    · exact nestKinds_repKinds hW hU (ks := ks) h
  | .mset A e, h => by
    simp only [nestKind, Bool.or_eq_true] at h
    rcases h with h | h
    · exact repKind_mono hW h
    · exact nestKind_repKind hW hU (k := e) h
  | .data s, h => by
    simp only [nestKind, Bool.or_eq_true] at h
    simp only [repKind]
    rcases h with h | h
    · exact hW s h
    · exact hU s h
  | .int, h | .bool, h | .real, h | .str, h | .bv _ _, h | .mmap _ _ _ _, h | .prim, h | .any, h | .code _, h
  | .wrap _, h | .char, h | .unit, h | .sbv _, h | .fn _ _, h | .fp _ _, h | .rm, h | .tupd _ _, h
  | .truth, h =>
    repKind_mono hW (by simpa only [nestKind] using h)
theorem nestKinds_repKinds {W U E : Id → Bool} (hW : ∀ s, W s = true → E s = true)
    (hU : ∀ s, U s = true → E s = true) : ∀ {ks : List LK}, nestKind.nestKinds W U ks = true →
    repKind E (.tuple ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [nestKind.nestKinds, Bool.and_eq_true] at h
    have h2 := nestKinds_repKinds hW hU h.2
    rw [repKind_tuple] at h2 ⊢
    simp only [List.all_cons, nestKind_repKind hW hU h.1, h2, Bool.and_self]
end

section
variable {O : Oracle} {Ps P : Program} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
  {D : List Data} {E E' E'' : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id}
  {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop} {S : List Id}
  (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S)
include H

/-- The equality of the semantics on the values of a kind over the compared datatypes follows that
of what they are lowered to. -/
theorem ClassHyps.storedEl {e : LK} (hk : repKind (comparedSorts E E'') e = true) :
    ElRel O Ps P fun x x' => Has K.kinds Cd e x ∧ VK K C e x x' CT :=
  H.keeps.el (repKind_clK H.boolKinds.cmp (keysIn_of_repKind hk) hk)

/-- The semantics compares two values of a kind over the compared datatypes, with enough fuel. -/
theorem ClassHyps.storedVeq {e : LK} {a b : Value} (hk : repKind (comparedSorts E E'') e = true)
    (ha : Has K.kinds Cd e a) (hb : Has K.kinds Cd e b) : ∃ r, Veq O Ps a b r :=
  Inox.Quotient.veq_total H.sound H.laws.bool (H.bools hk ha) (H.bools hk hb)

/-- The values of a kind whose equality is kept hold no function value. -/
theorem ClassHyps.storedNoFn {e : LK} {a : Value} (hk : repKind E e = true) (ha : Has K.kinds Cd e a) :
    contains_function a = false := by
  have hF : FoCtors E K.kinds := ⟨H.kindsFn, fun c s tps ks hc hs => repKinds_foKs (by
    rw [repKinds_all]; exact (H.kinds.eqOk c s tps ks hc hs).1)⟩
  exact foV_noClo (has_foV hF ha (repKind_foK hk))

end

end Inox.Joined
