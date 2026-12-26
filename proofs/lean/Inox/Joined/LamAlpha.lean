/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamRen
public import Inox.Joined.ClassKinds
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
# The codes of lambdas that are the same up to the names of their parameters

Where the program compares functions by their values, the closures of a lambda and of its
renaming (`lamRen`) in the same environment have the same results at the same arguments
(`apply_lamRen`), so one code where both are type checked (`relK_lamRen`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge

variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program} {br : ByResults}

/-- The type-checked closure of a lambda in an environment is related as the closure of its renaming in the
same environment is, where the program compares functions by their values. -/
theorem relK_lamRen
    [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (h : lamRen ps b ps' b' = true) {tys : List TypeBinding} {vars : List Binding}
    {Tk : Inox.Lowered.LK → Ty} {q : Ty → Option Value} {k : Inox.Lowered.LK}
    {v' : Value} (hf : CVal O P (erase (Tk k)) (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))))
    (hr : RelK O P Tk q k (.ClosureV ps' b' (capture (.Env tys vars) (.Lambda ps' b'))) v') :
    RelK O P Tk q k (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) v' := by
  obtain ⟨-, hfr⟩ := lamRen_spec h
  have hv : ∀ x ∈ capsOf ps b,
      lookup_var (sort_bindings (trim_vars (.Lambda ps b) [] vars)) x =
        lookup_var (sort_bindings (trim_vars (.Lambda ps' b') [] vars)) x := fun x hx => by
    rw [Inox.Canon.lookup_sort_trim (hfr x hx).1, Inox.Canon.lookup_sort_trim (hfr x hx).2]
  have hR : ∀ xs r, Has O P (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) xs r ↔
      Has O P (.ClosureV ps' b' (capture (.Env tys vars) (.Lambda ps' b'))) xs r := by
    intro xs r
    simp only [capture]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, (apply_lamRen hO h hv xs r).1 hm⟩,
      fun ⟨m, hm⟩ => ⟨m, (apply_lamRen hO h hv xs r).2 hm⟩⟩
  obtain ⟨⟨j, rfl, hj⟩, hc, hT, hb⟩ := hr
  have hcs := csame_of_results hO hTW hE hT hb hf hc hR
  exact ⟨⟨j, rfl, by rwa [Stands, chainCodeT_eq hcs]⟩, ⟨_, _, _, rfl⟩, hT, hf⟩

end Inox.Joined
