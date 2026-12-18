/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamRen
import Inox.Joined.ClassKinds

/-!
# The codes of lambdas that are the same up to the names of their parameters

Where the program compares functions by their values, the closures of a lambda and of its
renaming (`lamRen`) in the same environment have the same results at the same arguments
(`apply_lamRen`), so one code (`relK_lamRen`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge

variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program}

/-- Closures of `ABase` of the same results at the same arguments have one code, where the
program compares functions by their values. -/
theorem lamCode_of_has (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {As : List Ty} {ps ps' : List Param}
    {b b' : Expr} {env env' : Env} (hv : ABase O P As (.ClosureV ps b env))
    (hw : ABase O P As (.ClosureV ps' b' env'))
    (hR : ∀ xs r, Has O P (.ClosureV ps b env) xs r ↔ Has O P (.ClosureV ps' b' env') xs r) :
    lamCode O P (.ClosureV ps b env) = lamCode O P (.ClosureV ps' b' env') := by
  apply lamCode_eq_of_ext hO hEC hE hv hw
  have hAs := intOrBool_base hv.1
  have hpv := hv.2.1
  simp only [ptypes] at hpv
  rw [ext_equal_closure hO hE (wf_ext_abase hEC _ _)]
  intro xs hxs
  rw [Option.some.inj hpv, have_types_base hO _ noEnv hAs] at hxs
  by_cases hx : ∃ a, Has O P (.ClosureV ps b env) xs a
  · obtain ⟨a, ha⟩ := hx
    refine .inr ⟨a, a, ha, (hR xs a).1 ha, ?_⟩
    exact (ext_equal_base hO (hv.2.2 xs hxs a ha) a).2
      ⟨0, (value_eq_base hO (hv.2.2 xs hxs a ha) a).2 rfl⟩
  · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun a ha => hx ⟨a, (hR xs a).2 ha⟩⟩

/-- The closure of a lambda in an environment is related as the closure of its renaming in the
same environment is, where the program compares functions by their values. -/
theorem relK_lamRen (hO : O.Sound) {ps ps' : List Param} {b b' : Expr}
    (h : lamRen ps b ps' b' = true) {tys : List TypeBinding} {vars : List Binding}
    {Tk : Inox.Lowered.LK → Ty} {k : Inox.Lowered.LK} {v' : Value}
    (hr : RelK O P Tk k (.ClosureV ps' b' (capture (.Env tys vars) (.Lambda ps' b'))) v') :
    RelK O P Tk k (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) v' := by
  obtain ⟨hpt, hfr⟩ := lamRen_spec h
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
  obtain ⟨rfl, As, U, hT, hAs, hU, hb⟩ := hr
  have hA : IbFun O P As U (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) :=
    ⟨⟨_, _, _, rfl⟩, by rw [← hb.2.1]; simp only [ptypes, capture, env_types, hpt],
      fun xs hxs a ha => hb.2.2 xs hxs a ((hR xs a).1 ha)⟩
  refine ⟨?_, As, U, hT, hAs, hU, hA⟩
  rw [hT, chainCodeT_eq ((csame_ib_iff hO hAs hU hA hb).2 fun xs _ a => hR xs a)]

end Inox.Joined
