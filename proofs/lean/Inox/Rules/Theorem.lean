/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Kinds
public import Inox.Sources.Axiom
public import Inox.Entailed
public import Inox.Reached.Theorem
public import Inox.Rules.EqualityCheck
public import Inox.Rules.LamCheck
public import Inox.Rules.Ctx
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
# The rules theorem, in the intended model

The kinds whose lemmas hold in the intended model of `Inox/Rules/Model.lean`, together:

- the clauses of the instances, by their sources (`Sources.sourceFacts`, `holds_sourceFact`);
- the instances of the axioms, by the counterexamples of their quantifiers (`Sources.axiomB`,
  `holds_axiom`), where the counterexamples of the query are ones;
- the clauses that the lemmas of the paths decide (`reachedIT`): `Unreachable`,
  the instances of defining equations whose guards guard their calls, the assumptions of calls;
- the `Enables` facts `(=> b c)` of a target after its step, under whose blocker evaluation goes
  through each call of the instances that the target starts (`enablesI`, `holds_enablesI`), where
  the target means its starts, by the lemma of the kind `Enables` (`enables_fact_sem`);
- the facts that follow from the clauses of the steps and the facts that the lemmas above cover
  (`clausesIT`), such as a `Dispatched` fact `(=> (not rest) (not b))` whose
  `rest` the definitions of the steps and their roots make true.

`Inox/Rules/Typed.lean` generalizes them to the refinements of the program, and concludes that an
accepted certificate has no model where the calls and the variables agree with a solution
(`no_agreeing_model_of_rulesITK_nf`).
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

/-- The `Enables` facts `(=> b c)` of a target `c` of a step, under whose blocker `b` evaluation
goes through each call of the instances that `c` starts, with all the steps (`cyclicFactP` where
every target means its starts). -/
def enablesI (r : TermSteps) (t : Term) : Bool :=
  cyclicFactP r (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) t

/-- What the intended model has that the clauses of the steps don't say (`SemOnly`), as clauses. A
guarded definition `(=> g (= c rhs))` of a Boolean makes `c` true where `g` is false, and so `c`
itself where `rhs` is `true`; a target `c` that means its blockers holds only where one of them
does, `(=> c (or b ...))`; the literal `c` of a hypothesis is false, `(not c)`; and a constant `c` that
stands for a term `rhs` where a guard holds, as the representative of a lambda does, stands for it
everywhere, `(= rhs c)`, so that the other terms that it stands for, under guards of their own, equal it
where they equal `rhs`. -/
def onlyClauses (r : TermSteps) : List SmtTerm :=
  let sem := semTargets r
  r.fresh.filterMap fun st => match st with
    | .enables c bs =>
      if !isCyc sem c ∧ __smtx_typeof (__eo_to_smt c) = .Bool ∧
          ∀ b ∈ bs, __smtx_typeof (__eo_to_smt b) = .Bool then
        some (.imp (__eo_to_smt c) (orAll (bs.map __eo_to_smt)))
      else none
    | .defineGuarded c g rhs =>
      if __smtx_typeof (__eo_to_smt c) = .Bool ∧ __smtx_typeof (__eo_to_smt g) = .Bool then
        some (if rhs = .Boolean true then __eo_to_smt c else .or (__eo_to_smt g) (__eo_to_smt c))
      else none
    | .hypothesis c _ _ => some (.not (__eo_to_smt c))
    | .defineGuardedR c _ rhs =>
      if __smtx_typeof (.eq (__eo_to_smt rhs) (__eo_to_smt c)) = .Bool then
        some (.eq (__eo_to_smt rhs) (__eo_to_smt c))
      else none
    | _ => none

/-- The definitions of the constants which stand for a term under a guard (`Step.defineGuardedR`), and which are this
term everywhere, as `onlyClauses` says. -/
def repClauses (r : TermSteps) : List SmtTerm :=
  r.fresh.filterMap fun
    | .defineGuardedR c _ rhs =>
      if __smtx_typeof (.eq (__eo_to_smt rhs) (__eo_to_smt c)) = .Bool then
        some (.eq (__eo_to_smt c) (__eo_to_smt rhs))
      else none
    | _ => none

section Theorem
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The clauses of `onlyClauses` hold in the intended models of the clauses of the steps. -/
theorem repClauses_sound {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) : ∀ c ∈ repClauses r, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
  have ho := hI.2.1 st hst
  split at hc
  · next a g rhs =>
    split at hc
    · cases hc
      have he : __smtx_model_eval M (__eo_to_smt rhs) = __smtx_model_eval M (__eo_to_smt a) := ho
      simp only [__smtx_model_eval, he]
      exact Inox.Fresh.eval_eq_self _
    · cases hc
  · cases hc

theorem onlyClauses_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {M : SmtModel} {assums : List Term} (hnd : (targetsOf r.fresh).Nodup)
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    (hI : Intended G O P D S Γ env r M) :
    ∀ c ∈ onlyClauses r, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
  have ho := hI.2.1 st hst
  cases st <;> simp only [reduceCtorEq] at hc
  case enables a bs =>
    split at hc
    · next hT =>
      cases hc
      obtain ⟨hcy, hTa, hTb⟩ := hT
      have hcy : isCyc (semTargets r) a = false := by simpa using hcy
      obtain ⟨ba, hba⟩ := Inox.Extend.eval_bool hty hsat.1 hTa
      have hTb' : ∀ b ∈ bs.map __eo_to_smt, ∃ v, __smtx_model_eval M b = .Boolean v := by
        intro b hb
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
        exact Inox.Extend.eval_bool hty hsat.1 (hTb b' hb')
      obtain ⟨v, hv, hv'⟩ := eval_orAll _ hTb'
      cases ba
      · simp only [__smtx_model_eval, hba, hv]
        cases v <;> rfl
      · have hm := ho.mp hba
        simp only [StartMeans, mixMeans, hcy, Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨b, hb, hbM⟩ := hm
        rw [blockersOf_eq hnd hst] at hb
        simp only [__smtx_model_eval, hba, hv, hv' ⟨_, List.mem_map_of_mem hb, hbM⟩]
        rfl
    · cases hc
  case hypothesis a _ _ =>
    cases hc
    have hf : __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean false := ho
    simp only [__smtx_model_eval, hf]
    rfl
  case defineGuardedR a g rhs =>
    split at hc
    · cases hc
      have he : __smtx_model_eval M (__eo_to_smt rhs) = __smtx_model_eval M (__eo_to_smt a) := ho
      simp only [__smtx_model_eval, he]
      exact Inox.Fresh.eval_eq_self _
    · cases hc
  rename_i a g rhs
  split at hc
  · next hT =>
    cases hc
    have hof := ho hT.1
    obtain ⟨bg, hbg⟩ := Inox.Extend.eval_bool hty hsat.1 hT.2
    obtain ⟨ba, hba⟩ := Inox.Extend.eval_bool hty hsat.1 hT.1
    split
    · next hr =>
      subst hr
      cases bg
      · exact hof hbg
      · have hcl := hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))
        simp only [eo_to_smt_mkImp, eo_to_smt_mkEq, __smtx_model_eval, hbg] at hcl
        rcases imp_true hcl with h' | h'
        · cases h'
        · exact Inox.eval_eq_bool (M := M) (x := __eo_to_smt a)
            (y := __eo_to_smt (.Boolean true)) (by simpa only [__smtx_model_eval] using h')
            (by simp [__eo_to_smt, __smtx_model_eval])
    cases bg
    · rw [hof hbg] at hba
      cases hba
      simp only [__smtx_model_eval, hbg, hof hbg]
      rfl
    · simp only [__smtx_model_eval, hbg, hba]
      cases ba <;> rfl
  · cases hc

/-- **Enables, of a target after its step, in the intended model.** A fact `(=> b c)` that
`enablesI` accepts holds in the intended models of the clauses of the steps. -/
theorem holds_enablesI [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) (hcs : CondOk G O P D S Γ env r)
    {t : Term} (ht : enablesI r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  unfold enablesI cyclicFactP cyclicFactQ at ht
  split at ht
  · next b c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
    obtain ⟨⟨⟨hbool, hcy⟩, st, hst, hc⟩, hchk⟩ := ht
    cases st <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hc
    case enables c' bs =>
      subst hc
      exact enables_fact_sem hO hTW hty hS hP hEnv hst hcy hchk hbool hbase hE halls hcs hnd hM.1
        (fun st hs t ht => hsub (clause_mem_extend hs ht)) hsat
        hM.2.1
  · cases ht

end Theorem

end Inox.Rules
