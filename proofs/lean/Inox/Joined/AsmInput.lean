/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmFinal
public import Inox.Joined.AsmsFixed
import all Inox.Semantics

@[expose] public section

/-!
# The check of what an input assumes

`asmsChecked` decides, of an input with interpretations of its uninterpreted functions, that what its functions assume
about function values holds alike of equal ones (`asmsAlike_of_checked`): no recursion reaches an assumption
(`ranked`), and what is assumed type checks (`bodiesB`). With partial functions, that is so where what assumed
quantifiers range over ends (`AssumedEnds`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.QEquiv

/-- `declSig` gives `f` no type parameters, and some interpretation of the input has the types that it gives. -/
def sigInterp (R : InputRead) (f : Id) : Bool :=
  (R.declSig f).1.isEmpty && R.interps.any fun
    | .Interpretation g us _ pts r _ =>
      g == f && us.isEmpty && ebeqs (erase_all (R.declSig f).2.1) (erase_all pts) && ebeq (erase (R.declSig f).2.2) (erase r)

/-- **The check of what the functions of an input assume about function values.** No recursion reaches an assumption, in the
interpretations neither, and the propositions that are assumed type check. The uninterpreted functions called in bodies with lambdas that
assume something have an interpretation, and no type parameters, and so do those that what is assumed calls. With partial functions, no sort has an equality of its own. -/
def asmsChecked (R : InputRead) : Bool :=
  (!progPartial R.program || Inox.Halts.noEqB R.program) && ranked R.program && genericB R && bodiesB R (sigInterp R)

/-- The interpretation of `sigInterp` has the types of any `S` that is consistent with the interpretations. -/
theorem sigInterp_like {R : InputRead} {S : USig} (hS : SigsOk R.program S) {f : Id} (h : sigInterp R f = true) : SigLike R S f := by
  simp only [sigInterp, Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true] at h
  obtain ⟨n2, ⟨g, us, qs, pts, r, body⟩, hm, h⟩ := h
  simp only [beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hr⟩ := h
  have a2 := ebeqs_sound ha
  have r2 := ebeq_sound hr
  obtain ⟨l1, a1, r1⟩ := hS.2 g [] qs pts r body hm
  have n1 := List.eq_nil_of_length_eq_zero l1
  rw [n1] at a1 r1
  rw [List.zip_nil_left, esubsts_nil] at a1
  rw [List.zip_nil_left, esubst_nil, erase_erase] at r1
  refine ⟨fun h => ?_, fun us hl => ?_⟩
  · simp only [sigFits, n1, n2] at h ⊢
    rwa [← r1, ← r2]
  · rw [n2] at hl
    obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
    rw [n1, n2, List.zip_nil_left, esubsts_nil, esubsts_nil, esubst_nil, esubst_nil, erase_erase, erase_erase]
    exact ⟨rfl, a2.trans a1, r2.trans r1⟩

/-- **What the functions of an input that passes the check assume about function values holds alike of equal ones**, if
what assumed quantifiers range over ends, with partial functions. -/
theorem asmsAlike_of_checked {O : Oracle} {R : InputRead} (hO : O.Sound) (hR : O.Respects) (hT : O.Answered)
    (hP : AdmitsPure O R.program) (hLL : LamsListed O R.program (genSig R.program)) (hS : R.SigsFit) (hI : InterpsWf R.program)
    (hN : AssumedEnds O R.program)
    (h : asmsChecked R = true) : AsmsAlike O R.program := by
  simp only [asmsChecked, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hpp, hr⟩, hG⟩, hB⟩ := h
  obtain ⟨hG, hcl⟩ := genericB_ok hG hS hI
  have hSO := (genSig_spec hG).1
  obtain ⟨S0, hS0, hd, -⟩ := hS
  exact asmsAlike_of_bodies hO hR hT hP (fun h => Inox.Halts.noEqB_sound (hpp.resolve_left (by simp [h]))) hN hLL
    (bodiesB_ok hB hS0 (fun f hf => sigLike_of_eq (hd f hf)) hSO (fun f hf => sigInterp_like hSO hf) hcl) hr

end Inox.Joined
