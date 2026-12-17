/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Enables
import Inox.Rules.ModelCheck

/-!
# The intended model of a solution

The plan of `doc/rules.md` proves each kind of rule sound in one model, the intended model `M σ`
of a solution `σ` of the query, rather than in every model of the clauses before it. This module
defines that model, as the models that it selects, and proves that one extends any model of the
base clauses where the calls and the variables agree with `σ`.

In it:
- the variables and the calls of the functions of the program are their values in `σ`
  (`Agrees`);
- the start of an `Unfold` instance of a template whose source is a call, which is the target of
  the `Enables` rules that reach the instance, means that this call gives a value (`StartMeans`).
  The certificate gives the start and the call of each such instance (`TermSteps.starts`, read
  from the instance's blocker and its template's source), so the meaning comes from the
  template and not from the shapes of the clauses around it, as `callCands` reads it;
- every other symbol that a step introduces is what its step makes it (`Step.Only`): a defined
  symbol, such as a local blocker or value of an instance, is its definition, a `Hypothesis`
  literal is `false`.

The start is the one symbol whose meaning is semantic, so every target has a meaning that doesn't
depend on the order of the steps: a cycle of `Enables` rules is no problem, and the `Enables`
rules of a target after the first are facts that hold by the same lemma as the first one.

The model exists where each `Enables` step's blockers imply its target's meaning, which is the
lemma of the kind `Enables`. `intendedCheck` (`Inox/Rules/ModelCheck.lean`) decides it with `enablesSemAll` of
`Inox/Rules/EnablesCheck.lean`, every target being one with a semantic meaning
(`allTargets`), and `no_agreeing_model_of_intended` concludes: an accepted certificate has no
model where the calls and the variables agree with a solution, given that its facts hold in the
intended models (`Intended`). The lemmas of the other kinds are about these models.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Model
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (G O P D S) in
/-- The meaning of the start `c` of instances in the intended model: each call of an instance
that it starts gives a value. -/
def StartMeans (r : TermSteps) (c : Term) (M : SmtModel) : Prop :=
  callMeans G O P D S (startCands r) c M

variable (G O P D S) in
/-- The intended models of a solution `env` of the query `Γ`: the calls and the variables agree
with it, each target of an `Enables` step holds exactly where the calls of the instances that it
starts give values, and each other step is as `Step.Only` says. -/
def Intended (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) (M : SmtModel) : Prop :=
  Agrees G O P D S Γ env M ∧ ∀ st ∈ r.fresh, SemOnly (StartMeans G O P D S r) st M

theorem isCyc_allTargets {r : TermSteps} {c : Term} (hc : c ∈ targetsOf r.fresh) :
    isCyc (allTargets r) c = true :=
  List.contains_iff_mem.mpr (List.mem_map_of_mem hc)

/-- Every target of the steps has its semantic meaning, `StartMeans`, among the mixed meanings
where every target is of the cycles. -/
theorem semOnly_mix_all {r : TermSteps} {M : SmtModel} {st : Step} (hst : st ∈ r.fresh) :
    SemOnly (mixMeans G O P D S r.fresh (startCands r) (allTargets r)) st M ↔
      SemOnly (StartMeans G O P D S r) st M := by
  cases st
  case enables c bs =>
    have hcy : isCyc (allTargets r) c = true := isCyc_allTargets (mem_targetsOf hst)
    simp only [SemOnly, mixMeans, hcy, ↓reduceIte, StartMeans]
  all_goals exact Iff.rfl

/-- An accepted certificate whose `Enables` steps `intendedCheck` accepts has no model where the
calls and the variables agree with a solution, given that its facts hold in its intended models,
with the clauses before them. -/
theorem no_agreeing_model_of_intended (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hfacts : FactsHold (Intended G O P D S Γ env r) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := by
  simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hnd, hen⟩ := hin
  have hcheck' := hcheck
  simp only [TermSteps.check, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hcheck'
  obtain ⟨⟨hfresh, -⟩, -⟩ := hcheck'
  have hsem := stepsSemOk_of_enablesSemAll hO hTW hty hS hP hEnv (all := r.fresh) hnd hbase hE halls
    r.fresh r.base [] (stepsFresh_of_stepsFreshB (namesCover_base r.base) hfresh)
    (keeps_of_apart hapart) (by simp) (by simp) (fun st h => h) hen
  exact no_good_model_of_accept_sem sound hty _ _ hAccept hr hcheck htrust hsem
    (factsHold_mono (fun M hM => ⟨hM.1, fun st hst => (semOnly_mix_all hst).mp (hM.2 st hst)⟩)
      hfacts)

/-- `no_agreeing_model_of_intended`, for the intended models that a predicate `K` also selects,
which the fresh constants of the steps keep: such as the codes of the lambdas of the query, which
are the closures of their bodies. -/
theorem no_agreeing_model_of_intendedK (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const)
    (hfacts : FactsHold (fun M => Intended G O P D S Γ env r M ∧ K M) (extend r.base r.fresh)
      r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base := by
  simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hnd, hen⟩ := hin
  have hcheck' := hcheck
  simp only [TermSteps.check, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hcheck'
  obtain ⟨⟨hfresh, -⟩, -⟩ := hcheck'
  have hsem := stepsSemOk_of_enablesSemAll hO hTW hty hS hP hEnv (all := r.fresh) hnd hbase hE halls
    r.fresh r.base [] (stepsFresh_of_stepsFreshB (namesCover_base r.base) hfresh)
    (keeps_of_apart hapart) (by simp) (by simp) (fun st h => h) hen
  intro M hA hKM
  exact no_good_model_of_accept_sem sound hty _ _ hAccept hr hcheck htrust
    (StepsSemOk.and hsem hK)
    (factsHold_mono (fun M hM => ⟨⟨hM.1.1, fun st hst => (semOnly_mix_all hst).mp (hM.2 st hst)⟩,
      hM.1.2⟩) hfacts) M ⟨hA, hKM⟩

end Model

end Inox.Rules
