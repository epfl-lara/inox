/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge
public import Inox.Quant
public import Inox.Props
public import Inox.Codes
public import Cpc.Proofs.TypePreservation.Nonvacuity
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
# An accepted certificate: the query has no solution, on a first-order fragment

The theorem of an UNSAT answer, for the first-order programs of the fragment of
`Inox/Bridge.lean` whose calls all give values (`Total`), given what the certificate doesn't yet
prove. `Total` leaves out the functions that don't terminate and those with a precondition that
can fail.

A solution of a query is an assignment of values to its free variables under which each of its
expressions evaluates to `true` with some fuel. From one, `Inox/Bridge.lean` gives a model: the
intended model `Model.star`, whose functions are the calls of the program, over the model that
gives the free variables their values. It satisfies:

- the defining equations, for all the values of their parameters (`good_star`), since every call
  gives a value: `goodOn_star` with a predicate that accepts every argument;
- the base clauses of the certificate, when each is the translation of an expression of the
  query (`satisfies_star`), by the agreement theorem `ev`.

`no_good_model_of_instances` says that an accepted certificate has no such model, so the query
has no solution (`no_solution`). What stays a hypothesis is listed with the theorem.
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

/-- The calls of the functions of `S` to values of the types of their parameters give values,
with some fuel: the functions terminate and are never stuck. A function whose `Assume` fails on
some values of its parameters, as one with a precondition does, is stuck on them, so it is not
`Total`. No real is among the parameters and the fields of the datatypes (`Discrete`): a real of
a model need not be a value of the semantics, which has the fractions. -/
def Total (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) : Prop :=
  Discrete D S ∧ ∀ s ∈ S, ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    ∃ n v, fcall G O P n s.name [] [] vs = .Ok v

/-- When every call gives a value, the intended model satisfies the defining equations of the
program for all the values of their parameters. -/
theorem good_star [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (htot : Total G O P D S) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G O P D S s e) {M0 N : SmtModel} (cd : Codes)
    (hM0 : model_wf M0) (hN : model_wf N) (hu : N.usortDom = M0.usortDom) :
    Good eqs (Model.star (defs D S) (interpOf G O P D S) M0 cd N) :=
  fun e he vs hvs =>
    (goodOn_star hO hty hS hP htot.1 hE cd hM0 hN hu e he vs hvs).2
      (fun s hs _ us hus _ => htot.2 s hs us hus)

/-- The free variables `Γ` of a query: of types of the fragment, and named after no function. -/
structure VarsFresh (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Prop where
  types : ∀ p ∈ Γ, FragTy D p.2
  fresh : ∀ p ∈ Γ, ∀ s ∈ S, p.1 ≠ s.name

/-- The model of the free variables `Γ` with the values `vs`: `M0`, with the constants of the
variables set to the values. -/
noncomputable def varsModel (D : List Data) (M0 : SmtModel) (Γ : List (Id × Ty)) (vs : List Value) :
    SmtModel :=
  setConsts M0 (bindValues (ptys D Γ) (vs.map (trV D)))

theorem wf_varsModel (hD : DataOk D) {M0 : SmtModel} (hM0 : model_wf M0) {Γ : List (Id × Ty)}
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) :
    model_wf (varsModel D M0 Γ vs) :=
  wf_setConsts hM0 (typed_bindValues (typed_map hD _ hvs))

/-- A variable of `Γ` is not the name of a function of `S`. -/
theorem lookup_defs_none {Γ : List (Id × Ty)} (hΓ : VarsFresh D S Γ) {x : Id} {T : Ty}
    (hx : Γ.lookup x = some T) (U : SmtType) : Model.lookup (defs D S) (nm x) U = none := by
  unfold Model.lookup
  apply List.find?_eq_none.mpr
  intro d hd h
  simp only [defs, List.mem_map] at hd
  obtain ⟨s, hs, rfl⟩ := hd
  simp only [Sig.toDef, Bool.and_eq_true, beq_iff_eq] at h
  have hmem : (x, T) ∈ Γ := by
    have := List.lookup_eq_some_iff.mp hx
    obtain ⟨l₁, l₂, rfl, _⟩ := this
    simp
  exact hΓ.fresh (x, T) hmem s hs (nm_inj h.1).symm

/-- The intended model over the model of the free variables gives the constants of the variables
their values. -/
theorem varsOk_star {Γ : List (Id × Ty)} (hΓ : VarsFresh D S Γ) (M0 : SmtModel) (cd : Codes)
    {vs : List Value} {bs : List Binding} (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    (tenv : List TypeBinding) :
    VarsOk D Γ (Env.Env tenv bs)
      (Model.star (defs D S) (interpOf G O P D S) M0 cd (varsModel D M0 Γ vs)) := by
  intro x T hx w hw
  show (Model.star (defs D S) (interpOf G O P D S) M0 cd (varsModel D M0 Γ vs)).values
    (model_key (nm x) (trT D T)) = trV D w
  rw [star_undef (defs D S) (interpOf G O P D S) M0 cd (varsModel D M0 Γ vs)
    (k := model_key (nm x) (trT D T)) (lookup_defs_none hΓ hx _)]
  show native_model_lookup (varsModel D M0 Γ vs) (nm x) (trT D T) = trV D w
  rw [varsModel, lookup_setConsts, bindingOf_var Γ vs bs hbs x T hx w hw]

/-- The intended model of a solution satisfies the clauses that are translations of the
expressions of the query: those that evaluate to `true`, with some fuel, under the values `vs` of
the free variables. -/
theorem satisfies_star [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} (hΓ : VarsFresh D S Γ) {M0 : SmtModel}
    (hM0 : model_wf M0) (cd : Codes) {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd))
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs) (tenv : List TypeBinding)
    {base : List Term}
    (hbase : ∀ t ∈ base, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n, feval G O P n (Env.Env tenv bs) q = .Ok (.BoolV true)) :
    Satisfies (Model.star (defs D S) (interpOf G O P D S) M0 cd (varsModel D M0 Γ vs)) base := by
  have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 (wf_varsModel hS.data hM0 hvs) rfl
  refine ⟨hw, fun t ht => ?_⟩
  obtain ⟨q, hq, htr, n, hn⟩ := hbase t ht
  have hE : EnvTy D Γ (Env.Env tenv bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup Γ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  obtain ⟨_, hM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) hq _ _ hE hn
  rw [htr, hM _ hw (callsOk_star hO hty hS hP cd hM0 (wf_varsModel hS.data hM0 hvs) rfl n)
    (varsOk_star hΓ M0 cd hbs tenv)]
  rfl

/-- The base clauses `base` are the translations of the expressions `qs` of a query over the
free variables `Γ`, which are of `QTy`, or of the conditions of their assumptions that hold where
they are true (`condsE`), which are Booleans of the fragment. -/
def BaseFor (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qs : List Expr)
    (base : List Term) : Prop :=
  ∀ t ∈ base, ∃ q ∈ qs, (∃ q', QTy D S Γ q q' ∧ __eo_to_smt t = tr D S Γ q) ∨
    ∃ p ∈ condsE q, HasTy D S Γ p .BooleanType ∧ __eo_to_smt t = tr D S Γ p

/-- The values `vs` of the free variables `Γ` are a solution of the query `qs`: each of its
expressions holds, with some fuel. An expression that is a Boolean holds where it evaluates to
`true` (`feval_of_truth_q`). -/
def Solution (G : Graph) (O : Oracle) (P : Program) (D : List Data) (Γ : List (Id × Ty))
    (qs : List Expr) (vs : List Value) : Prop :=
  List.Forall₂ (HasV D) vs (Γ.map Prod.snd) ∧
    ∃ bs, bind_all (Γ.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ qs, ∃ n, ftruth G O P n (Env.Env [] bs) q = .Ok true

/-- An expression of the query of `QTy` holds or fails as it evaluates to `true` or `false`. -/
theorem feval_of_truth_q [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {q q' : Expr} (hq : QTy D S Γ q q') {env : Env}
    (hE : EnvTy D Γ env) {n : Int} {b : Bool} (h : ftruth G O P n env q = .Ok b) :
    feval G O P n env q = .Ok (.BoolV b) :=
  Inox.FMono.ftruth_bool h fun v hv =>
    bool_of_ev (ev hO hty hS hP.data (call_ty' hO hty hS hP n) (hasTy_of_q hq)) hE v
      (eval_of_q hq _ _ hv)

/-- The query has no solution: if the checker accepts a certificate whose defining equations are
those of the functions of `S` in `P` (`hE`) and whose base clauses are the translations of the
expressions `qs` of the query (`hbase`), for a program of the fragment whose calls all give
values (`htot`), then no values of the free variables make every expression of the query evaluate
to `true`, given that the facts that the check doesn't cover hold in the models of the defining
equations (`hfacts`). The model of a solution is over a well-formed model, which exists by the
theorem of Logos, with an injection of codes, which exists too (`Codes.nonempty`). -/
theorem no_solution [G.Reads] (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (htot : Total G O P D S)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G O P D S s e)
    {Γ : List (Id × Ty)} (hΓ : VarsFresh D S Γ) {qs : List Expr} (hbase : BaseFor D S Γ qs r.base)
    (hqs : ∀ q ∈ qs, ∃ q', QTy D S Γ q q')
    (hfacts : FactsHoldExcept (Good r.equations) r.covered (extend r.base r.fresh) r.facts) :
    ∀ vs, ¬ Solution G O P D Γ qs vs := by
  intro vs ⟨hvs, bs, hbs, hsol⟩
  obtain ⟨cd⟩ := Codes.nonempty
  obtain ⟨M0, hM0⟩ := Smtm.model_wf_nonvacuous
  have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 (wf_varsModel hS.data hM0 hvs) rfl
  refine no_good_model_of_instances sound hty hAccept hr hcheck htrust hkeeps hfacts _
    (good_star hO hty hS hP htot hE cd hM0 (wf_varsModel hS.data hM0 hvs) rfl)
    (satisfies_star hO hty hS hP hΓ hM0 cd hvs hbs [] ?_)
  intro t ht
  obtain ⟨q, hq, h⟩ := hbase t ht
  obtain ⟨n, hn⟩ := hsol q hq
  have hE : EnvTy D Γ (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup Γ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  obtain ⟨q₀, hq₀⟩ := hqs q hq
  have hn := feval_of_truth_q hO hty hS hP hq₀ hE hn
  rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
  · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), n, eval_of_q hqq _ _ hn⟩
  · exact ⟨p, hpt, htr, n, eval_of_pHolds hpt (cond_eval hO q hn p hp)⟩

end Inox.Bridge
