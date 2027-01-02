/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.QuotInstance
public import Inox.Joined.QuotTypes
import all Inox.Semantics

@[expose] public section

/-!
# The premises of the stages from what the solver assumes of the quotients of the input

`Coverage.QuotOk.ofQuotients` is `Coverage.QuotOk.ofCover` with the laws of the quotients of the input
that `InputRead.QuotientsOk` gives (`QuotientAssumption.laws`), on the values of comparable types, where
the input reads none of the equivalences of its quotients as predicates. The values `V s` are those of
the type `T s`, in an input that has quotients (`QuotPremises.guard`), which the values of a sort with
an equality that relate show.
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined Inox.Bags

/-- **What the input gives of the sorts with an equality of a coverage, from what the solver assumes of
its quotients** (`InputRead.QuotientsOk`), on the values of the comparable types `T s`, where the input
reads none of its equivalences as predicates (`hpr`). What stays to give: that the values that relate
at each stage at a sort with an equality are of its type (`dom`), and that the calls of the equalities
on the fields of values that relate are alike in both programs (`calls`). -/
theorem _root_.Inox.Input.Coverage.QuotOk.ofQuotients {O : Oracle} (hO : O.Sound) {L : BagLink}
    {C : Coverage} {R0 Re : InputRead} (h : coverCheck L C R0 Re = true)
    {K : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop}
    {pc : Bool} (hA : Inox.Quotient.HasQuotients R0.program → R0.QuotientsOk O K pc)
    (hS : cmpSortsB R0.program = true)
    (hpr : ∀ c f, sort_equality R0.program c = some f → R0.props.contains f = false)
    (T : Id → Ty) (hT : ∀ s, C.plain.sig.sig.eqs s ≠ none →
      Inox.Quotient.cmpT (cmpSorts R0.program) false (T s) = true)
    (dom : ∀ n s, C.plain.sig.sig.eqs s ≠ none → ∀ a a',
      Rel O Re.program C.names (stage O R0.program Re.program C.names (elemTy C.elems) C.plain.sig.sig
        (elemKindAt C.plain.sig) n) (fun _ => veq O R0.program) (elemTy C.elems) C.plain.sig.sig
        (.adt s) a a' → Inox.Quotient.HasE O R0.program (T s) a)
    (calls : ∀ n, QuotCalls O R0.program Re.program C.names C.plain.sig.sig
      (Rel O Re.program C.names (stage O R0.program Re.program C.names (elemTy C.elems) C.plain.sig.sig
        (elemKindAt C.plain.sig) n) (fun _ => veq O R0.program) (elemTy C.elems) C.plain.sig.sig)) :
    C.QuotOk O R0 Re
      (fun s a => Inox.Quotient.HasQuotients R0.program ∧ Inox.Quotient.HasE O R0.program (T s) a) :=
  QuotPremises.guard
    (fun hq => Coverage.QuotOk.ofCover hO h (sortsCmp_cmpSorts hS) (hA hq).quots.choose_spec.2.laws.bool
      (fun f tps x hx => by
        obtain ⟨-, c, -, -, -, hc, -⟩ := id hx
        exact (hA hq).quots.choose_spec.2.boolRep hc (by rw [hpr c f hc]; decide) hx) T hT dom calls)
    fun _ _ hs _ _ ha => QuotPremises.hasQuotients_of_rel (coverCheck_ctors h).1 hs ha

end Inox.BagInput
