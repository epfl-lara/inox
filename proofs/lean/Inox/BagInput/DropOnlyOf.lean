module

public import Inox.BagInput.UnintTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The encoded program interprets the functions that drop keys as `DropOnly` asks

Where the interpretations of the encoded program are those that the checker makes (`allInterps`),
its only interpretations of the function that walks the bags and of the function that drops their
keys of multiplicity 0 are those of `dropInterps`: the names of the others are the encoder's function
of merges and the uninterpreted functions, which `dropCheck` keeps apart from these.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

theorem dropOnly_of_all {C : Coverage} {R0 Re : InputRead} (hi : Re.interps = allInterps C R0 Re)
    (hc : dropCheck C.plain.sig Re = true) :
    ∀ d, (sigOf C).drop = some d → ∃ w, DropOnly C.names w d (sigOf C).dropTys Re.program := by
  intro d hd
  change C.sig.drop.map Prod.snd = some d at hd
  obtain ⟨⟨w, d'⟩, hwd, e⟩ := Option.map_eq_some_iff.1 hd
  simp only at e; subst e
  have hp : C.plain.sig.drop = some (w, d') := hwd
  refine ⟨w, ?_⟩
  unfold dropCheck at hc
  rw [hp] at hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hne, hg⟩, hu⟩, -⟩ := hc
  unfold InputRead.program
  rw [hi, allInterps, addedInterps, dropInterpsOf, hp, List.append_assoc]
  refine dropOnly_mid hne (fun g us ps pts rt body hm => ?_) (fun g us ps pts rt body hm => ?_)
  · obtain ⟨f, hf⟩ := mergeInterps_names hm
    rw [hf] at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
    exact hg
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨⟨u, ut⟩, hmu, hu'⟩ := List.mem_filterMap.1 hm
      obtain ⟨_, _, _, _, _, _, hen, hei⟩ := guardedInterp_spec hu'
      simp only [Interpretation.Interpretation.injEq] at hei
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hei
      obtain ⟨rfl, -⟩ := encInterp_spec hen
      exact hu _ hmu
    · obtain ⟨f, tps, ps, pts, r, b, he, -, e, hme, rfl⟩ := mem_genInterps hm
      cases he
      exact hu _ hme

/-- `coverCheck` checks `dropCheck`. -/
theorem dropCheck_of_cover {L : BagLink} {C : Coverage} {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) :
    dropCheck C.plain.sig Re = true := by
  have h1 : programsCheck C.plain (elemTy C.elems) R0 Re = true := by
    simp only [coverCheck, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2
  simp only [programsCheck, mergeCheck, Bool.and_eq_true] at h1
  exact h1.1.1.1.1.1.1.1.2.2

end Inox.BagInput
