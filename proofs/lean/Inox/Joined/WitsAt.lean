/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InBs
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
# The witnesses that the check takes

A witness that two function values differ is an argument of theirs that the solver names. The check
takes each on its own (`witOkF`, `witTOk`): the solution of the query gives the variables of those that it takes the
values of arguments where the functions differ (`WitsW`), and any value to the others, such as
those of function values that are themselves witnesses.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos Smtm

/-- The check takes the witness with failures `w` at the link `L`: where the applications are of codes, the
functions of the witness are ones that the link says tell where these fail. -/
def witOkAt [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (w : WitF) : Bool :=
  (w.2.1.app || L.nf.contains (w.1.name, w.2.1.name)) && witFOk R r L w

/-- The check takes the witness with failures `w`, at the link and at the link with the refinements
of results, which `linkCheck` may hold of instead. -/
def witOkF [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (w : WitF) : Bool :=
  witOkAt R r { L with ur := [] } w && witOkAt R r (L.withRefs R r) w

theorem witOkAt_inBs [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    witOkAt R r (L.withInBs bs) = witOkAt R r L := by
  funext w
  unfold witOkAt
  simp only [witFOk_inBs]
  rfl

/-- The values of the variables of the witnesses that the check takes are witnesses, and the
applications that the constraints of the query need have values (`AppOkV`, `WitVF`, `WitVT`). -/
def WitsW [ByResults] (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (env : Env) : Prop :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  AppOkV G O (linkProgram R r L) env (appOksOf r (dataOf r) (sigsR r) Γ) ∧
    WitVF G O (linkProgram R r L) (dataOf r) env
      ((witFsC r (dataOf r) (sigsR r) Γ).filter (witOkF R r L)) ∧
    ∀ has w, witTOk R r L has w = true → WitVT G O (linkProgram R r L) (dataOf r) env (R.total || has) w

/-- The clauses of the witnesses with failures that the check takes. -/
def witClausesW [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  (appOksOf r (dataOf r) (sigsR r) Γ).map (appOkClause (dataOf r)) ++
    ((witFsC r (dataOf r) (sigsR r) Γ).filter (witOkF R r L)).map (witClauseF (dataOf r))

/-- The clauses of the witnesses that the check takes hold where the values of their variables are
witnesses. -/
theorem witClausesW_sound [ByResults] [FunTyping] {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {env : Env}
    (hE : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    {M : SmtModel}
    (hA : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hW : WitsW G O R r L env) :
    ∀ c ∈ witClausesW R r L, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold witClausesW at hc
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hc
    have hw'' := (List.mem_filter.mp (List.mem_filter.mp hw').1).1
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hw''
    exact witClauseF_sound hE hA (witFOf_spec hφ) (hW.2.1 w hw')
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  obtain ⟨h1, h2, h3, h4⟩ := appOksOf_spec ha
  exact appOkClause_sound hE hA h1 h2 h3 h4 (hW.1 a ha)

end Inox.Joined
