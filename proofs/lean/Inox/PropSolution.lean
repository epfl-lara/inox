/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NoSolution
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The intended model of a solution, with the predicates

The model of a solution where the predicates are true on the arguments where their calls hold
(`interpP`): the calls of the functions and of the predicates agree with it (`callsOk_starP`,
`pcallsOk_star`), and so do the variables of the query (`varsOk_starP`). Its predicates agree with
their calls where the program has no refinements, over which the quantifiers of their bodies would
range (`ProgPlain`); without predicates, that holds whatever the program.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The intended model with the predicates gives the constants of the variables their values. -/
theorem varsOk_starP {Γ : List (Id × Ty)} (hΓ : VarsFresh D S Γ) (M0 : SmtModel) (cd : Codes)
    {vs : List Value} {bs : List Binding} (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    (tenv : List TypeBinding) :
    VarsOk D Γ (Env.Env tenv bs)
      (Model.star (defs D S) (interpP G O P D S) M0 cd (varsModel D M0 Γ vs)) := by
  intro x T hx w hw
  show (Model.star (defs D S) (interpP G O P D S) M0 cd (varsModel D M0 Γ vs)).values
    (model_key (nm x) (trT D T)) = trV D w
  rw [star_undef (defs D S) (interpP G O P D S) M0 cd (varsModel D M0 Γ vs)
    (k := model_key (nm x) (trT D T)) (lookup_defs_none hΓ hx _)]
  show native_model_lookup (varsModel D M0 Γ vs) (nm x) (trT D T) = trV D w
  rw [varsModel, lookup_setConsts, bindingOf_var Γ vs bs hbs x T hx w hw]

/-- The calls of the predicates agree with the intended model, where the program has no
refinements or there is no predicate. -/
theorem pcalls_starP [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hPB : PredBodies G P D S)
    (hpl : (∃ s ∈ S, s.prop = true) → ProgPlain D P) {M0 N : SmtModel} (cd : Codes)
    (hM0 : model_wf M0) (hN : model_wf N) (hu : N.usortDom = M0.usortDom) (m : Int) :
    PCallsOk G O P D S m (Model.star (defs D S) (interpP G O P D S) M0 cd N) := by
  by_cases h : ∃ s ∈ S, s.prop = true
  · exact pcallsOk_star hO hty hS hP (hpl h) hPB cd hM0 hN hu m
  · intro s hs hp
    exact absurd ⟨s, hs, hp⟩ h

end Inox.Bridge
