/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HasTypeTcv
public import Inox.Joined.KeepsOf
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
# Values of types closed under the unfolding of the semantics

`tcv_of_has_type` asks `HasTyOk` of the type, which excludes the datatypes with an equality of
their own. `tcva_of_has_type_cl_nil` asks instead that the type, resolved and erased, is of a predicate
`Q` that is closed under the components of types and the fields of datatypes (`TyClosed`), where
the datatypes with an equality of their own have one that evaluates (`EqEv`) at their type
arguments. `keeps_of_admissible_cl` is `keeps_of_admissible` for such a predicate.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The sorts of the program whose fields have an equality. -/
abbrev progEqS (P : Program) : List Id := eqSorts (pCs P) (pSs P) true

/-- A predicate on erased types, closed under their components and the fields of their datatypes,
that excludes propositions, bit-vectors of no width and floating-point numbers of an invalid
format, takes the elements of bags to have an equality, and the datatypes to be of the arity of
their sorts, with an equality that evaluates where they have one of their own. -/
structure TyClosed (P : Program) (Q : Ty → Prop) : Prop where
  prop : ¬ Q .PropType
  bv : ∀ a w, Q (.BVType a w) → HasTyOk (pSs P) (.BVType a w) = true
  fp : ∀ e s, Q (.FPType e s) → HasTyOk (pSs P) (.FPType e s) = true
  tuple : ∀ ts, Q (.TupleType ts) → ∀ t ∈ ts, Q t
  set : ∀ u, Q (.SetType u) → Q u
  bag : ∀ u, Q (.BagType u) → Q u ∧ eqTy (pSs P) (progEqS P) true u = true
  map : ∀ u w, Q (.MapType u w) → Q u ∧ Q w
  adt : ∀ s ts, Q (.ADTType s ts) → sortArityEq (pSs P) s ts = true ∧
    ∀ c Fs, ctorTys (pCs P) (pSs P) s ts c = some Fs →
      (∀ F ∈ Fs, Q (erase F)) ∧ (sortEq (pSs P) s = true → EqEv P s ts Fs)

section
variable {O : Oracle} {P : Program} {Q : Ty → Prop}

theorem erase_mem_fix : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ {T : Ty}, T ∈ Ts → erase T = T
  | T :: Ts, h, U, hU => by
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.mp hU with rfl | hU
    · exact h.1
    · exact erase_mem_fix h.2 hU

/-- The types without refinements of such a predicate are types that the parts of values keep. -/
theorem TyClosed.parts (hQ : TyClosed P Q) : PartTypes P fun T => Q T ∧ erase T = T where
  bv h := by simpa [HasTyOk] using hQ.bv _ _ h.1
  fp h := by simpa [HasTyOk, fp_format] using hQ.fp _ _ h.1
  prop h := hQ.prop h.1
  tuple h T hT := by
    refine ⟨hQ.tuple _ h.1 T hT, ?_⟩
    have := h.2
    simp only [erase, Ty.TupleType.injEq] at this
    exact erase_mem_fix this hT
  set h := ⟨hQ.set _ h.1, by simpa only [erase, Ty.SetType.injEq] using h.2⟩
  bag h := ⟨(hQ.bag _ h.1).1, by simpa only [erase, Ty.BagType.injEq] using h.2⟩
  bagEq h := by
    have := h.2
    simp only [erase, Ty.BagType.injEq] at this
    rw [this]; exact (hQ.bag _ h.1).2
  map h := by
    have := h.2
    simp only [erase, Ty.MapType.injEq] at this
    exact ⟨⟨(hQ.map _ _ h.1).1, this.1⟩, (hQ.map _ _ h.1).2, this.2⟩
  adt := @fun _ _ c _ _ _ _ _ _ h hc hs => by
    obtain ⟨har, hfl⟩ := hQ.adt _ _ h.1
    simp only [sortArityEq, hs, beq_iff_eq] at har
    have hF := (hfl c _ (by simp only [ctorTys, hc, hs, har, beq_self_eq_true, Bool.and_self, ite_true]; rfl)).1
    refine ⟨har, fun T hT => ⟨hF _ (List.mem_map_of_mem hT), erase_erase _⟩⟩
  adtEq h hc := ((hQ.adt _ _ h.1).2 _ _ hc).2

variable {A : Ask} [AdmitsCaptured A O P] (hO : O.Sound) (hTW : O.Answered)
include hO hTW

/-- A value that the semantics types at a type that is, erased, of a predicate closed under the
unfolding of the semantics, is a value of `TCVA` at the erased type. -/
theorem tcva_of_has_type_cl_nil (hQ : TyClosed P Q) {vars : List Binding} {v : Value} {T : Ty}
    (hT : Q (erase T)) (h : O.has_type P (.Env [] vars) v T = true) : TCVA A P (erase T) v := by
  have := tcva_of_true (A := A) hO hTW hQ.parts
    (by rw [Inox.QEquiv.resolveT_nil]; exact ⟨hT, erase_erase _⟩) h
  rwa [Inox.QEquiv.resolveT_nil] at this

/-- `tcva_of_has_type_cl_nil`, for `TCV`. -/
theorem tcv_of_has_type_cl_nil [KeepsAdmitted O P] (hQ : TyClosed P Q) {vars : List Binding} {v : Value}
    {T : Ty} (hT : Q (erase T)) (h : O.has_type P (.Env [] vars) v T = true) : TCV O P (erase T) v :=
  tcva_of_has_type_cl_nil (A := .admitted O P) hO hTW hQ hT h

/-- The type checks of values in a program keep their values, of the types of a predicate closed
under the unfolding of the semantics, where evaluation makes admissible closures. -/
theorem keeps_of_admissible_cl (hD : DistinctEv O P) [EvalAdmits (.admissible O P) P]
    (hQ : TyClosed P Q) : Inox.Encoded.Keeps O P Q := by
  have hI : ∀ {T : Ty} {v : Value}, admissible O P (O.lambdas P) T v = true ↔
      TCVA (.admissible O P) P (erase T) v :=
    fun {_ _} => admissible_iff_tcad hD hO.toSoundRest (askChecked_admissible hD) (askEv_admissible hD)
  have := admitsCaptured_admissible hD
  exact ⟨fun t he hp vars v h => hI.2 (tcva_of_has_type_cl_nil (A := .admissible O P) hO hTW hQ
      (by rwa [he]) h),
    fun ts u f vs hf hv qa _ => admissible_apply hO hD ts u f vs hf hv qa⟩

end

end Inox.Joined
