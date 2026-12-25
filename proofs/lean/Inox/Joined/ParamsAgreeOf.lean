/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TyClassCheck
public import Inox.Joined.InterpReads
import all Inox.Semantics

@[expose] public section

/-!
# The typings of the parameters of checked quantifiers agree

The quantifiers whose parameters `paramsClassCheck` checks, at types of `tcbTys`, have their typings
determined alike in two programs that differ only in their interpretations (`paramsAgree_of_check`,
which gives `ParamsAgree`): at values of type-checked closures, the typing is a question of the
class (`ParamsC`, from `paramsC_of_check`), determined alike (`Oracle.DetC.interps`); at other
values, it is determined `false` in both (`InterpsHyps.params_false`). The values at which it is
determined `true` are then of type-checked closures, in the program that types the values.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The parameters of quantifiers that the class checks, at types of `tcbTys`. -/
def paramsPok (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (Γ : List (Id × Ty)) (ps : List Param) : Bool :=
  paramsClassCheck cs ss GT Γ ps && tcbTys cs ss (erase_params ps)

section
variable {A : Ask} {O : Oracle} {P0 Pu : Program} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
  {GT : List (Callee × List Ty × List Ty × Ty)}

/-- A typing of checked parameters determined in one program is determined alike in the other. -/
theorem params_detC_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    (H : InterpHyps A O P0 Pu (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) GT)
    (hH : InterpsHyps O fs cs ss is is' eq ft A) (hTW : O.Answered) {Γ : List (Id × Ty)}
    {vars : List Binding} {vs : List Value} {ps : List Param} {β : Bool}
    (hp : paramsPok cs ss GT Γ ps = true) (hE : CtxVA A P0 Γ vars) (hPB : PsBound Γ vars ps)
    (h : O.DetC QEquiv.SQ (.params_have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs ps) β) :
    O.DetC QEquiv.SQ (.params_have_types (.Program fs cs ss is' eq ft) (.Env [] vars) vs ps) β := by
  simp only [paramsPok, Bool.and_eq_true] at hp
  by_cases ht : TCVLA A (.Program fs cs ss is eq ft)
      (erase_params (Intended.resolveP (env_types (.Env [] vars)) ps)) vs
  · have hq : SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A)
        (.params_have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs ps) :=
      ⟨_, QEquiv.sq_equivalence.refl _, rfl, paramsC_of_check H ps Γ vars hp.1 hE hPB, ht⟩
    simpa [Question.setProgram] using Oracle.DetC.interps hH hTW h hq
  · have hb := hH.params_false [] vars vs ps
      (by simpa [Inox.QEquiv.resolveP_nil] using hp.2) ht
    have e1 := hTW.detC _ _ h
    have e2 := hTW.detC _ _ hb.1
    rw [e1] at e2
    subst e2
    simpa [Question.setProgram] using hb.2

/-- A typing of checked parameters determined `true` is of values of type-checked closures. -/
theorem params_typed_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    (H : InterpHyps A O P0 Pu (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) GT)
    (hH : InterpsHyps O fs cs ss is is' eq ft A) (hTW : O.Answered) {Γ : List (Id × Ty)}
    {vars : List Binding} {vs : List Value} {ps : List Param}
    (hp : paramsPok cs ss GT Γ ps = true)
    (h : O.WFC (.params_have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs ps) →
      O.params_have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs ps = true) :
    TCVLA A P0 (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) vs := by
  simp only [paramsPok, Bool.and_eq_true] at hp
  by_cases ht : TCVLA A (.Program fs cs ss is eq ft)
      (erase_params (Intended.resolveP (env_types (.Env [] vars)) ps)) vs
  · have := tcvla_of_tcva H.tcva ht
    have hm : (param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x) =
        (param_types ps).map erase := List.map_congr_left fun t _ => esubst_nil t
    rw [hm, erase_all_map_erase]
    simpa [env_types, Inox.QEquiv.resolveP_nil, erase_params_eq] using this
  · have hb := hH.params_false [] vars vs ps
      (by simpa [Inox.QEquiv.resolveP_nil] using hp.2) ht
    have e1 := h ⟨false, hb.1⟩
    rw [params_answer hTW hb.1] at e1
    cases e1

/-- **The typings of checked parameters agree across interpretations.** -/
theorem paramsAgree_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    (H : InterpHyps A O P0 Pu (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) GT)
    (H' : InterpHyps A O P0 Pu (.Program fs cs ss is' eq ft) (.Program fs cs ss is eq ft) GT)
    (hH : InterpsHyps O fs cs ss is is' eq ft A) (hH' : InterpsHyps O fs cs ss is' is eq ft A)
    (hTW : O.Answered) :
    ParamsAgree A O P0 (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) (paramsPok cs ss GT) where
  det _ _ _ _ _ hp hE hPB :=
    ⟨params_detC_of_check H hH hTW hp hE hPB, params_detC_of_check H' hH' hTW hp hE hPB⟩
  typed _ _ _ _ hp _ _ h := params_typed_of_check H hH hTW hp h

end

end Inox.Joined
