/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChosenCodes
public import Inox.Joined.SameUpto
public import Inox.Quotient.Typed
public import Inox.Quotient.CmpSorts
import all Inox.Semantics

@[expose] public section

/-!
# Typed values of comparable types are equal to themselves under the laws of the quotients

Where the equivalences of the quotients of a program satisfy their laws (`Quotient.Laws`) on the
representations that the link reads (`LinkRep`), as `Certify.quotLawsOf_assumed` gives of what the
solver assumes of the quotients (`InputRead.QuotientsAssumed`), a typed value of a comparable type
(`Quotient.cmpT`) is equal to itself (`valueEq_self_of_laws`), and a value of a sort with an equality
of its own that is equal to itself is the same as itself under every consistent answers
(`selfSame_of_valueEq`), so that the constant functions of it are congruent (`constV_congruent`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The laws of the quotients of the program `P`, as `Certify.QuotLawsOf` states them, for the
internal theorems below `Certify` to take: if it has quotients, comparable ones whose equivalences
the reader doesn't read as propositions (`props`), their equivalences satisfy their laws on
representations that the link reads. `Certify.quotLawsOf_assumed` gives it from
`InputRead.QuotientsAssumed`, which `certify_sound` and `certifyTotal_sound` take. -/
def LinkLaws (O : Oracle) (P : Program) (props : List Id) : Prop :=
  Inox.Quotient.HasQuotients P → O.Sound → O.TypingWF P → Inox.Quotient.SortsCmp (Inox.Quotient.cmpSorts P) P →
    (∀ c f, sort_equality P c = some f → props.contains f = false) →
    ∃ Rep : Id → List Ty → Value → Prop, Inox.Quotient.Laws O P Rep ∧
      ∀ f tps x, LinkRep (Inox.Quotient.cmpSorts P) O P f tps x → Rep f tps x

section
variable {O : Oracle} {P : Program}

/-- A typed value of a comparable type is equal to itself, where the equivalences of the quotients
satisfy their laws on the representations that the link reads. -/
theorem valueEq_self_of_laws (hO : O.Sound) (hTW : O.TypingWF P) {E : Bool → Id → Bool}
    (hS : Inox.Quotient.SortsCmp E P) {Rep : Id → List Ty → Value → Prop}
    (hL : Inox.Quotient.Laws O P Rep) (hR : ∀ f tps x, LinkRep E O P f tps x → Rep f tps x)
    {bs : List Binding} {v : Value} {T : Ty} (hv : O.has_type P (.Env [] bs) v T = true)
    (hc : Inox.Quotient.cmpT E false (erase T) = true) :
    ∃ m, O.value_eq P m v v = .Ok true := by
  have hv' := Inox.Quotient.hasE_of_type hTW hO _ v (Nat.lt_succ_self _) _ (.Env [] bs) _ (Nat.lt_succ_self _) hv
  simp only [env_types, Inox.QEquiv.resolveT_nil] at hv'
  obtain ⟨m, hm⟩ := Inox.Quotient.veq_refl hO hL (Inox.Quotient.hasS_of_hasE hS hO hL hR hv' hc)
  exact ⟨m, hm m (le_refl _)⟩

/-- A value of a sort with an equality of its own that is equal to itself is the same as itself. -/
theorem selfSame_of_valueEq (hO : O.Sound) {s : Id} {tps : List Ty} {c : Id} {t : List Ty}
    {xs : List Value} {Fs : List Ty} (hs : sortEq (pSs P) s = true)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hv : ∃ m, O.value_eq P m (.ADTV c t xs) (.ADTV c t xs) = .Ok true) :
    SelfSame O P (.ADTV c t xs) := by
  intro qa _ n
  by_cases hn : 0 < n
  · exact ((sameUpto_sameR (P := P) (Oracle.soundRest_withAnswers hO.toSoundRest qa)).eq hn hs hF).2 hv
  · exact same_zero (by omega) _ _

end

end Inox.Joined
