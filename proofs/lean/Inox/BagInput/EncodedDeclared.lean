/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.CheckInput
public import Inox.BagInput.GuardedObligations
public import Inox.Joined.CodedClosed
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
# The interpretations of the encoded input are of the types that it declares

The encoded input `withInterps C R0 Re` interprets its uninterpreted functions by the merges of maps
(`mergeInterps`), by the functions that drop the keys of multiplicity 0 (`dropInterpsOf`), and by the
encodings of the interpretations of the input (`guardedInterps`). `InterpsDeclared` asks of each that the
encoded input declares its function, at the types of the interpretation.

The encoded input doesn't declare the functions that drop keys (`dropUndeclared`), so `InterpsDeclared`
holds only where there are none. `encDeclCheck` checks this, and that the encoded input declares the
function of merges at the types of each of its interpretations, and each uninterpreted function of the
coverage at the encodings of the types of the input. It reads no interpretations.

* `interpsDeclared_withInterps_of`: `InterpsDeclared` of `withInterps C R0 Re`, where `encDeclCheck` holds
  and the input has no interpretations of functions with type parameters to encode (`genInterps`);
* `interpsDeclared_withInterps`: the same for the inputs of a certificate that `varsOf` accepts, whatever the
  interpretations of the input.

What the quotients of the encoded input take of its interpretations is weaker: that their results hold no closures
(`InputRead.InterpsNoClo`). That holds of the functions that drop keys too, which `encNoCloCheck` checks of the types
of the results of all the interpretations that the checker makes.

* `interpsNoClo_withInterps`: `InputRead.InterpsNoClo` of `withInterps C {R0 with interps := js} Re`, for the inputs
  of a certificate that `varsOf` accepts, where `encNoCloCheck` holds.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- Whether the input `R` declares the uninterpreted function `f` at the type arguments `tps`, with parameters of
the types `pts` and a result of the type `r`, up to refinements. -/
def declaresAt (R : InputRead) (f : Id) (tps pts : List Ty) (r : Ty) : Bool :=
  R.unintTys.any fun (g, tparams, T) => g == f && tparams.length == tps.length &&
    tysEq (erase_all pts) (erase_all (paramTysOf (tyAt (tparams.zip tps) T))) &&
    tyEq (erase r) (erase (resTyOf (tyAt (tparams.zip tps) T)))

theorem declaresAt_spec {R : InputRead} {f : Id} {tps pts : List Ty} {r : Ty} (h : declaresAt R f tps pts r = true) :
    ∃ tparams T, (f, tparams, T) ∈ R.unintTys ∧ tparams.length = tps.length ∧
      erase_all pts = erase_all (paramTysOf (tyAt (tparams.zip tps) T)) ∧
      erase r = erase (resTyOf (tyAt (tparams.zip tps) T)) := by
  obtain ⟨⟨g, tparams, T⟩, hm, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, hl⟩, e1⟩, e2⟩ := h
  exact ⟨tparams, T, hm, hl, tysEq_eq e1, tyEq_eq e2⟩

/-- Whether the input `R` declares the function of the interpretation at its types (`declaresAt`). -/
def interpDeclared (R : InputRead) : Interpretation → Bool
  | .Interpretation f tps _ pts r _ => declaresAt R f tps pts r

/-- Whether the interpretations of the encoded input `Re` that the checker makes are of the types that `Re`
declares: those of merges, at the types of each; none of the functions that drop keys, which `Re` doesn't declare;
and those of the uninterpreted functions of the coverage, at the encodings of their types in the input `R0`. -/
def encDeclCheck (C : Coverage) (R0 Re : InputRead) : Bool :=
  (mergeInterps C.plain.sig Re).all (interpDeclared Re) && (dropInterpsOf C.names C.plain.sig).isEmpty &&
    C.sig.unint.all fun u => match unintTyOf R0 u.1 with
      | some T => declaresAt Re u.1 [] (encTys C.names (erase_all (paramTysOf T))) (encTy C.names (erase (resTyOf T)))
      | none => true

/-- Interpretations whose functions the input declares at their types (`interpDeclared`) are of its declared types. -/
theorem interpsDeclared_of_all {R : InputRead} {is : List Interpretation} (h : is.all (interpDeclared R) = true) :
    InterpsDeclared { R with interps := is } := fun _ _ _ _ _ _ hm =>
  declaresAt_spec (List.all_eq_true.1 h _ hm)

/-- `encDeclCheck` doesn't read the interpretations of the input. -/
theorem encDeclCheck_interps (C : Coverage) (R0 Re : InputRead) (js : List Interpretation) :
    encDeclCheck C { R0 with interps := js } Re = encDeclCheck C R0 Re := rfl

/-- **The interpretations of the encoded input are of the types that it declares**, where `encDeclCheck` holds and
the input has no interpretations of uninterpreted functions with type parameters to encode. -/
theorem interpsDeclared_withInterps_of {C : Coverage} {R0 Re : InputRead} (hg : genInterps C R0 = [])
    (hD : encDeclCheck C R0 Re = true) : InterpsDeclared (withInterps C R0 Re) := by
  simp only [encDeclCheck, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hD
  obtain ⟨⟨hmg, hdr⟩, hu⟩ := hD
  intro f tps ps pts r b hm
  change _ ∈ allInterps C R0 Re at hm
  simp only [allInterps, addedInterps, guardedInterps, hg, hdr, List.append_nil, List.mem_append] at hm
  rcases hm with hm | hm
  · exact declaresAt_spec (hmg _ hm)
  · obtain ⟨u, hu0, he⟩ := List.mem_filterMap.1 hm
    obtain ⟨g, tps', ps', pts', r', b', hen, hei⟩ := guardedInterp_spec he
    simp only [Interpretation.Interpretation.injEq] at hei
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hei
    obtain ⟨rfl, rfl, T, -, -, -, -, -, hT, -, rfl, rfl, -⟩ := encInterp_spec hen
    have h := hu u hu0
    rw [hT] at h
    exact declaresAt_spec h

/-- **The interpretations of the encoded input of a certificate that `varsOf` accepts are of the types that it
declares**, whatever the interpretations of the input, where `encDeclCheck` holds. -/
theorem interpsDeclared_withInterps {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hD : encDeclCheck C R0 Re = true) (js : List Interpretation) :
    InterpsDeclared (withInterps C { R0 with interps := js } Re) := by
  obtain ⟨-, hv⟩ := varsOf_sound h
  have hud : unintDeclCheck C R0 = true := by
    simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hv
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hud, -⟩ := hv
    exact hud
  exact interpsDeclared_withInterps_of (genInterps_nil_of (R0 := { R0 with interps := js }) hud)
    ((encDeclCheck_interps C R0 Re js).trans hD)

/-! ## The results of the interpretations hold no closures -/

/-- Whether the values of the type `T` in the input `R` hold no closures: it is of the sorts whose constructors carry
none (`plainSortsOf`), up to refinements. -/
def noCloTy (R : InputRead) (T : Ty) : Bool :=
  plainSorts R.ctors (plainSortsOf R) && Inox.BagInput.plainTy (plainSortsOf R).contains (erase T)

theorem noCloV_of_noCloTy {R : InputRead} {P : Program} (hP : pCs P = R.ctors) {T : Ty} (h : noCloTy R T = true)
    {A : Ask} {v : Value} (hv : TCVA A P (erase T) v) : noCloV v = true := by
  simp only [noCloTy, Bool.and_eq_true] at h
  exact noCloV_of_tcva (hP ▸ h.1) hv h.2

/-- Whether the interpretations of the encoded input `Re` that the checker makes have results whose values hold no
closures: those of merges and of the functions that drop keys, at the types of each, and those of the uninterpreted
functions of the coverage, at the encodings of the types of their results in the input `R0`. -/
def encNoCloCheck (C : Coverage) (R0 Re : InputRead) : Bool :=
  (addedInterps C.names C.plain.sig Re).all (fun | .Interpretation _ _ _ _ r _ => noCloTy Re r) &&
    C.sig.unint.all fun u => match unintTyOf R0 u.1 with
      | some T => noCloTy Re (encTy C.names (erase (resTyOf T)))
      | none => true

/-- `encNoCloCheck` doesn't read the interpretations of the input. -/
theorem encNoCloCheck_interps (C : Coverage) (R0 Re : InputRead) (js : List Interpretation) :
    encNoCloCheck C { R0 with interps := js } Re = encNoCloCheck C R0 Re := rfl

/-- **The interpretations of the encoded input have results that hold no closures**, where `encNoCloCheck` holds and
the input has no interpretations of uninterpreted functions with type parameters to encode. -/
theorem interpsNoClo_withInterps_of {C : Coverage} {R0 Re : InputRead} (hg : genInterps C R0 = [])
    (hN : encNoCloCheck C R0 Re = true) : (withInterps C R0 Re).InterpsNoClo := by
  simp only [encNoCloCheck, Bool.and_eq_true, List.all_eq_true] at hN
  obtain ⟨ha, hu⟩ := hN
  intro f tps ps pts r b hm A v hv
  change _ ∈ allInterps C R0 Re at hm
  simp only [allInterps, guardedInterps, hg, List.append_nil, List.mem_append] at hm
  rcases hm with hm | hm
  · exact noCloV_of_noCloTy rfl (ha _ hm) hv
  · obtain ⟨u, hu0, he⟩ := List.mem_filterMap.1 hm
    obtain ⟨g, tps', ps', pts', r', b', hen, hei⟩ := guardedInterp_spec he
    simp only [Interpretation.Interpretation.injEq] at hei
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hei
    obtain ⟨rfl, rfl, T, -, -, -, -, -, hT, -, rfl, rfl, -⟩ := encInterp_spec hen
    have h := hu u hu0
    rw [hT] at h
    exact noCloV_of_noCloTy rfl h hv

/-- **The interpretations of the encoded input of a certificate that `varsOf` accepts have results that hold no
closures**, whatever the interpretations of the input, where `encNoCloCheck` holds. -/
theorem interpsNoClo_withInterps {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hN : encNoCloCheck C R0 Re = true) (js : List Interpretation) :
    (withInterps C { R0 with interps := js } Re).InterpsNoClo := by
  obtain ⟨-, hv⟩ := varsOf_sound h
  have hud : unintDeclCheck C R0 = true := by
    simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hv
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hud, -⟩ := hv
    exact hud
  exact interpsNoClo_withInterps_of (genInterps_nil_of (R0 := { R0 with interps := js }) hud)
    ((encNoCloCheck_interps C R0 Re js).trans hN)

end Inox.BagInput
