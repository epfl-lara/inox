/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.CheckInput
public import Inox.Joined.AsmsFixed
public import Inox.Joined.KeepsOf
public import Inox.Joined.TypesLamsOf
import all Inox.Semantics

@[expose] public section

/-!
# The lambdas of the encoded input that are of their types

`typedEnc` computes the lambdas of the encoded input that the oracle of the encoding types: those that encode lambdas
of the input (`typedExact`) whose bodies Inox types there (`typedLamB`), where bags are those of the semantics. The
checker of the encoded input takes them (`Inox.Certify.TypedLams`), and `typesLams_enc` proves that it may.
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The type arguments of the calls of each function in the bodies of the lambdas `Ls` of the input. -/
def callArgs (R0 : InputRead) (Ls : List LambdaEntry) : Id → List (List Ty) :=
  let calls := (lamCalls R0 Ls).foldl (init := []) fun acc p =>
    if acc.any fun q => q.1 == p.1 && ebeqs q.2 p.2 then acc else p :: acc
  fun f => calls.filterMap fun p => if p.1 == f then some p.2 else none

/-- The lambdas of the input with the encodings that `LC` gives them whose bodies have values of their types
(`typedLamB`), where the functions of the input assume nothing about function values. -/
def typedCertsOf (R0 : InputRead) (LC : LamsCert) : List (LambdaEntry × LamCert) :=
  if asmsFixed R0.program then
    let _ : ByResults := ⟨false, [], []⟩
    let insts := callArgs R0 (LC.allCerts.map Prod.fst)
    let W := contractVals R0 insts
    let V := contractTys R0 insts
    LC.allCerts.filter fun | (.LambdaEntry ps b ctx, _) => typedLamB R0 W V (ps, b, ctx)
  else []

/-- The lambdas of the encoded input `Re` whose closures are of their types, under the oracle of the encoding. -/
def typedEnc (C : Coverage) (R0 Re : InputRead) : List LamEntry :=
  if (exactFns C).isEmpty then [] else
    let LC := lamsCertOf C R0 (withMerges C Re)
    typedExact C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re (LC.insts C R0) (LC.instsE C R0 Re)
      (typedCertsOf R0 LC) (admEntries C R0 Re)

theorem typedCertsOf_sub {R0 : InputRead} {LC : LamsCert} : ∀ c ∈ typedCertsOf R0 LC, c ∈ LC.allCerts := by
  intro c hc
  unfold typedCertsOf at hc
  split at hc
  · exact (List.mem_filter.1 hc).1
  · cases hc

/-- `typedLamB` doesn't read the interpretations of the input. -/
theorem typedLamB_interps [ByResults] (R : InputRead) (is : List Interpretation) :
    typedLamB { R with interps := is } = typedLamB R := by
  funext W V l
  unfold typedLamB
  simp only [typedHeads_interps, withSems_interps]
  rfl

/-- **The lambdas of `typedCertsOf` have values of their types**, under an oracle that admits every closure. -/
theorem runsLams_certs {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hTA : O.Answered) (hTW : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ P, LamsListed O P (genSig P)) {R0 : InputRead} {LC : LamsCert} {is : List Interpretation}
    (hG : GenericWith ({ R0 with interps := is } : InputRead).program
      (genSig ({ R0 with interps := is } : InputRead).program))
    (hcl : closedTC ({ R0 with interps := is } : InputRead).program = true)
    (hW : InterpsWf ({ R0 with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) :
    O.RunsLams ({ R0 with interps := is } : InputRead).program
      ((typedCertsOf R0 LC).map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx)) := by
  unfold typedCertsOf
  split
  swap
  · exact .nil
  next hFx =>
  have hF := (hTW ({ R0 with interps := is } : InputRead).program).typingFull hTA
  have hA := (hTW ({ R0 with interps := is } : InputRead).program).listed.checked hO.toSoundRest (hLL _)
    fun _ _ h => h
  have : KeepsAdmitted O ({ R0 with interps := is } : InputRead).program :=
    keepsAdmitted_lamsListed hO hTA hA.joined.orOpaque hA.joined.ev hF.noOpaque.ev (hLL _) hG hcl hW
      (asmsAlike_of_fixed hFx)
  have : InterpsOk O { R0 with interps := is } :=
    ⟨hit, hfit, fun _ => hF.noOpaque, fun h => absurd hF.noOpaque h,
      fun h => absurd hF.noOpaque h⟩
  let _ : ByResults := ⟨false, [], []⟩
  refine runsLams_of hO hR hF.toTypingWF (hTW _) (fun on => by cases on)
    (contractVals_ok hO hR hF.toTypingWF hit headV_arrow (callArgs R0 (LC.allCerts.map Prod.fst)))
    (contractTys_ok hO hR hF.toTypingWF hit (callArgs R0 (LC.allCerts.map Prod.fst))) fun l hl => ?_
  obtain ⟨⟨⟨ps, b, ctx⟩, c⟩, hm, rfl⟩ := List.mem_map.1 hl
  rw [contractVals_interps, contractTys_interps, typedLamB_interps]
  exact (List.mem_filter.1 hm).2

/-- **The oracle of the encoding types the lambdas of `typedEnc`**, where it carries the types of the lambdas of the
input over (`CarriesLams`). -/
theorem typesLams_enc {O O1 : Oracle} (hO : O.Sound) (hR : O.Respects) (hTA : O.Answered) (hTW : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ P, LamsListed O P (genSig P)) {C : Coverage} {R0 Re : InputRead} {is js : List Interpretation}
    (hG : GenericWith ({ R0 with interps := is } : InputRead).program
      (genSig ({ R0 with interps := is } : InputRead).program))
    (hcl : closedTC ({ R0 with interps := is } : InputRead).program = true)
    (hW : InterpsWf ({ R0 with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (h : CarriesLams O O1 C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) { R0 with interps := is }
      { Re with interps := js } ((lamsCertOf C R0 (withMerges C Re)).insts C R0)
      ((lamsCertOf C R0 (withMerges C Re)).instsE C R0 Re) (lamsCertOf C R0 (withMerges C Re)).allCerts
      (admEntries C R0 Re)) :
    O1.TypesLams ({ Re with interps := js } : InputRead).program (typedEnc C R0 Re) := by
  unfold typedEnc
  split
  · exact .nil
  · exact h _ typedCertsOf_sub (runsLams_certs hO hR hTA hTW hLL hG hcl hW hfit hit)

end Inox.BagInput
