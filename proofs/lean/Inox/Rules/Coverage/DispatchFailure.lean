/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Witness
public import Inox.Certify.CodeFails
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `DispatchFailure` rule

Where the application `app` is dispatched to a lambda under the enabler `e`, Inox states that the
application fails, `fa`, exactly where the body of the lambda does, `fb`
(`LambdaTemplates.instantiateApp`): a `DispatchFailure` rule states `(=> e (= fa fb))`.

`clausesIT_dispatchFailure` proves that `clausesIT` covers it wherever the intended clauses `X` hold
the equation of the two failures, with the definitions of the steps in place, under a blocker `k`
that a chain of steps reaches from `e`: the clauses of the failures of the applications of codes
(`codeFailClauses`, from `lamCode_fails`) are such clauses. `clausesIT_dispatchFailure_same` proves
that it is covered with no clause at all where both failures are one term once the definitions of
the steps are in place.

This module also proves membership lemmas for `codeFailClauses` (`mem_codeFailClauses_lam`,
`mem_codeFailClauses_called`) and eliminates the `GapClause` premise when the clause comes from
`codeFailClauses`: `clausesIT_dispatchFailure_of_orAll`,
`clausesIT_dispatchFailure_of_codeFail_orAll`, `clausesIT_dispatchFailure_of_codeFail_direct`,
`clausesIT_dispatchFailure_of_codeFail_subst`, and `clausesIT_dispatchFailure_of_codeFail_called`.
It also proves `Yields.of_orAll_false`, `clausesIT_dispatchFailure_of_subst_orAll_false`,
`clausesIT_dispatchFailure_of_subst_orAll_false_imp`,
`clausesIT_dispatchFailure_of_codeFail_subst_orAll_false`,
`clausesIT_dispatchFailure_of_guardedSubst`, `clausesIT_dispatchFailure_of_guardedSubst_selAll`,
`clausesIT_dispatchFailure_of_codeFail_called_stepChain`, and — using `Horn.lean`'s extended
`isFalseP` / `DerivesG` / `YieldsG` rules for non-`false` guards — `GuardRefuted`,
`YieldsG.of_orAll`, `clausesIT_of_chainG`, `clausesIT_dispatchFailure_of_subst_orAll`,
`clausesIT_dispatchFailure_of_subst_orAll_imp`, and
`clausesIT_dispatchFailure_of_codeFail_subst_orAll`.

Named boundary: `hornFact`'s `isFalseP` peels guards that are syntactically `.Boolean false`,
negated by `.not g ∈ S`, or negated literals `.not k` with `k ∈ S`; guards refuted only via
multi-step unit propagation over arbitrary Boolean connectives or case-splitting go through
`unitFact` (without definition substitution) or `guardedSubst` (`entailedBy`).
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Certify Inox.Joined Inox.TypedTerms

set_option linter.internalConstructors false

/-- `clausesIT` covers `(=> e (= fa fb))` given a clause of `X` that equates the two failures, with the
definitions of the steps in place, under a blocker `k` that the steps reach from `e`. -/
theorem clausesIT_dispatchFailure {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {e k fa fb : Term} (hk : StepChain r e k)
    (hX : GapClause X (__eo_to_smt k) (substituted r.fresh e (Inox.Extend.mkEq fa fb)))
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true :=
  clausesIT_of_clause hk hX hs he hφ hφ'

/-- `clausesIT` covers `(=> e (= f f))` for any Boolean failure `f`. -/
theorem clausesIT_dispatchFailure_same {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {e f : Term}
    (he : __smtx_typeof (__eo_to_smt e) = .Bool) (hf : __smtx_typeof (__eo_to_smt f) = .Bool)
    (hff : __smtx_typeof (SmtTerm.eq (__eo_to_smt f) (__eo_to_smt f)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq f f)) = true := by
  have hh := hornFact_refl (C := Inox.Rules.clausesOfIT r Rf typed X) he hf hff
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq]
  rw [hh]
  simp

/-! ## Eliminating `GapClause` from `codeFailClauses` -/

/-- Peeling a guarded disjunction `orAll A c` when unit propagation refutes every guard in `A`. -/
theorem UDerives.of_orAll {C : List SmtTerm} {S : List Lit} {c : SmtTerm} :
    ∀ {A : List SmtTerm}, UDerives C S (Inox.TypedTerms.orAll A c, true) →
      (∀ g ∈ A, UDerives C S (g, false)) → UDerives C S (c, true)
  | [], h, _ => h
  | a :: _, h, hA =>
    UDerives.of_orAll (.orT_R h (hA a List.mem_cons_self))
      fun g hg => hA g (List.mem_cons_of_mem _ hg)

theorem mem_condClause {A : List SmtTerm} {c : SmtTerm}
    (ht : __smtx_typeof (Inox.TypedTerms.orAll A c) = .Bool) :
    Inox.TypedTerms.orAll A c ∈ condClause A c := by
  unfold condClause
  rw [ite_eq_left ht]
  exact List.mem_singleton_self _

/-- Membership of a lambda failure equation clause in `codeFailClauses`. -/
theorem mem_codeFailClauses_lam [ByResults] {R : InputRead} {r : TermSteps} {L : Link}
    {V : ValSig} {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {p : Sig × Sig} {u : SmtTerm} {us : List SmtTerm} {A : List SmtTerm}
    {q : Inox.Rules.LamCode} {ft : SmtTerm}
    (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (hus : u :: us ∈ withCodes ((run ++ lamCodeFailsOf true R r L).map (·.code))
      (failArgsIn (dataOf r) (scriptTerms r ++ choiceFails r (failPairsOf (sigsR r) L.nf)) p.1))
    (hval : valArgs V.vals (p.2.params.map Prod.snd) (u :: us) = some A)
    (hq : q ∈ lamCodeFailsOf true R r L)
    (hlam : lamAtB (dataOf r) (sigsR r) p.2 q u us = true)
    (hft : failT (dataOf r) (sigsR r) (codeFailTab R r L).call
      (Inox.Rules.failApp (dataOf r) (sigsR r) (q.lamPars ++ q.ctx))
      (q.lamPars ++ q.ctx) (bodyOf q.eq) = some ft)
    (hnb : Inox.Fresh.noBinder ft = true)
    (hty : __smtx_typeof (Inox.TypedTerms.orAll (notLam q u ++ A)
      (.eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft))) = .Bool) :
    Inox.TypedTerms.orAll (notLam q u ++ A)
      (.eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft)) ∈
      codeFailClauses R r L V J run := by
  unfold codeFailClauses
  dsimp only
  have hne : (failPairsOf (sigsR r) L.nf).isEmpty = false := by
    cases h : failPairsOf (sigsR r) L.nf with
    | nil => rw [h] at hp; cases hp
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, ite_false]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  unfold Inox.Certify.lamClauses
  refine List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨u :: us, hus, ?_⟩⟩
  rw [hval]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨hq, hlam⟩, ?_⟩)
  rw [hft]
  dsimp only
  rw [ite_eq_left hnb]
  refine List.mem_flatMap.mpr ⟨[], List.mem_singleton_self _, ?_⟩
  rw [List.append_nil]
  exact mem_condClause hty

/-- Membership of a guarded non-failure clause in `calledClauses` of `codeFailClauses`. -/
theorem mem_codeFailClauses_called [ByResults] {R : InputRead} {r : TermSteps} {L : Link}
    {V : ValSig} {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {j : SmtTerm × SmtTerm} {p : Sig × Sig}
    (hj : j ∈ J) (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (heq : j.2 = callT (dataOf r) p.2 (Inox.smtArgs j.2))
    (hj1 : __smtx_typeof j.1 = .Bool)
    (hty : __smtx_typeof (Inox.TypedTerms.orAll [.not j.1]
      (.not (callT (dataOf r) p.1 (Inox.smtArgs j.2)))) = .Bool) :
    Inox.TypedTerms.orAll [.not j.1] (.not (callT (dataOf r) p.1 (Inox.smtArgs j.2))) ∈
      codeFailClauses R r L V J run := by
  unfold codeFailClauses
  dsimp only
  have hne : (failPairsOf (sigsR r) L.nf).isEmpty = false := by
    cases h : failPairsOf (sigsR r) L.nf with
    | nil => rw [h] at hp; cases hp
    | cons _ _ => rfl
  simp only [hne, Bool.false_eq_true, ite_false]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  unfold calledClauses
  refine List.mem_flatMap.mpr ⟨j, hj, List.mem_flatMap.mpr ⟨p, hp, ?_⟩⟩
  rw [ite_eq_left ⟨heq, hj1⟩]
  exact mem_condClause hty

/-- `clausesIT` covers `(=> e φ)` when `X` contains a guarded clause `orAll A (__eo_to_smt φ)` and
unit propagation refutes every guard in `A` where `e` holds and `φ` is false. -/
theorem clausesIT_dispatchFailure_of_orAll {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {e φ : Term} {A : List SmtTerm}
    (hX : Inox.TypedTerms.orAll A (__eo_to_smt φ) ∈ X)
    (hA : ∀ g ∈ A, UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt e, true), (__eo_to_smt φ, false)] (g, false))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e φ) = true := by
  have hder := UDerives.of_orAll (.clause (mem_clausesOfIT_X hX)) hA
  have hu := unitFact_of_derives he hφ hder (.base (by simp))
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hu, Bool.true_or, Bool.or_true]

/-- `clausesIT` covers a `DispatchFailure` clause `(=> e (= fa fb))` directly from
`codeFailClauses` when unit propagation refutes every condition in `notLam q u ++ A`. -/
theorem clausesIT_dispatchFailure_of_codeFail_orAll [ByResults]
    {R : InputRead} {r : TermSteps} {L : Link} {V : ValSig}
    {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fa fb : Term} {p : Sig × Sig} {u : SmtTerm} {us : List SmtTerm} {A : List SmtTerm}
    {q : Inox.Rules.LamCode} {ft : SmtTerm}
    (hsub : codeFailClauses R r L V J run ⊆ X)
    (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (hus : u :: us ∈ withCodes ((run ++ lamCodeFailsOf true R r L).map (·.code))
      (failArgsIn (dataOf r) (scriptTerms r ++ choiceFails r (failPairsOf (sigsR r) L.nf)) p.1))
    (hval : valArgs V.vals (p.2.params.map Prod.snd) (u :: us) = some A)
    (hq : q ∈ lamCodeFailsOf true R r L)
    (hlam : lamAtB (dataOf r) (sigsR r) p.2 q u us = true)
    (hft : failT (dataOf r) (sigsR r) (codeFailTab R r L).call
      (Inox.Rules.failApp (dataOf r) (sigsR r) (q.lamPars ++ q.ctx))
      (q.lamPars ++ q.ctx) (bodyOf q.eq) = some ft)
    (hnb : Inox.Fresh.noBinder ft = true)
    (hfa : __eo_to_smt fa = callT (dataOf r) p.1 (u :: us))
    (hfb : __eo_to_smt fb = Inox.Fresh.substSmt (q.subst (dataOf r) us) ft)
    (hA : ∀ g ∈ notLam q u ++ A, UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt e, true), (__eo_to_smt (Inox.Extend.mkEq fa fb), false)] (g, false))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hty : __smtx_typeof (Inox.TypedTerms.orAll (notLam q u ++ A)
      (.eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft))) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true := by
  have hmem := hsub (mem_codeFailClauses_lam (J := J) (run := run) hp hus hval hq hlam hft hnb hty)
  have heq : __eo_to_smt (Inox.Extend.mkEq fa fb) =
      .eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft) := by
    rw [eo_to_smt_mkEq, hfa, hfb]
  exact clausesIT_dispatchFailure_of_orAll (by rw [heq]; exact hmem) hA he hφ

/-- Unconditional specialization of `clausesIT_dispatchFailure_of_codeFail_orAll` when
`notLam q u ++ A = []`. -/
theorem clausesIT_dispatchFailure_of_codeFail_direct [ByResults]
    {R : InputRead} {r : TermSteps} {L : Link} {V : ValSig}
    {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fa fb : Term} {p : Sig × Sig} {u : SmtTerm} {us : List SmtTerm}
    {q : Inox.Rules.LamCode} {ft : SmtTerm}
    (hsub : codeFailClauses R r L V J run ⊆ X)
    (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (hus : u :: us ∈ withCodes ((run ++ lamCodeFailsOf true R r L).map (·.code))
      (failArgsIn (dataOf r) (scriptTerms r ++ choiceFails r (failPairsOf (sigsR r) L.nf)) p.1))
    (hval : valArgs V.vals (p.2.params.map Prod.snd) (u :: us) = some [])
    (hq : q ∈ lamCodeFailsOf true R r L)
    (hlam : lamAtB (dataOf r) (sigsR r) p.2 q u us = true)
    (hnot : notLam q u = [])
    (hft : failT (dataOf r) (sigsR r) (codeFailTab R r L).call
      (Inox.Rules.failApp (dataOf r) (sigsR r) (q.lamPars ++ q.ctx))
      (q.lamPars ++ q.ctx) (bodyOf q.eq) = some ft)
    (hnb : Inox.Fresh.noBinder ft = true)
    (hfa : __eo_to_smt fa = callT (dataOf r) p.1 (u :: us))
    (hfb : __eo_to_smt fb = Inox.Fresh.substSmt (q.subst (dataOf r) us) ft)
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hty : __smtx_typeof (.eq (callT (dataOf r) p.1 (u :: us))
      (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true :=
  clausesIT_dispatchFailure_of_codeFail_orAll hsub hp hus hval hq hlam hft hnb hfa hfb
    (fun g hg => by simp [hnot] at hg) he hφ (by simp [hnot, Inox.TypedTerms.orAll, hty])

/-- Substitution variant eliminating `GapClause` from `clausesIT_dispatchFailure` when the
unconditional equation clause is in `codeFailClauses` and equals
`substituted r.fresh e (mkEq fa fb)`. -/
theorem clausesIT_dispatchFailure_of_codeFail_subst [ByResults]
    {R : InputRead} {r : TermSteps} {L : Link} {V : ValSig}
    {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fa fb : Term} {p : Sig × Sig} {u : SmtTerm} {us : List SmtTerm}
    {q : Inox.Rules.LamCode} {ft : SmtTerm}
    (hsub : codeFailClauses R r L V J run ⊆ X)
    (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (hus : u :: us ∈ withCodes ((run ++ lamCodeFailsOf true R r L).map (·.code))
      (failArgsIn (dataOf r) (scriptTerms r ++ choiceFails r (failPairsOf (sigsR r) L.nf)) p.1))
    (hval : valArgs V.vals (p.2.params.map Prod.snd) (u :: us) = some [])
    (hq : q ∈ lamCodeFailsOf true R r L)
    (hlam : lamAtB (dataOf r) (sigsR r) p.2 q u us = true)
    (hnot : notLam q u = [])
    (hft : failT (dataOf r) (sigsR r) (codeFailTab R r L).call
      (Inox.Rules.failApp (dataOf r) (sigsR r) (q.lamPars ++ q.ctx))
      (q.lamPars ++ q.ctx) (bodyOf q.eq) = some ft)
    (hnb : Inox.Fresh.noBinder ft = true)
    (hsubst : substituted r.fresh e (Inox.Extend.mkEq fa fb) =
      .eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft))
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true := by
  have hty : __smtx_typeof (Inox.TypedTerms.orAll (notLam q u ++ [])
      (.eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft))) = .Bool := by
    rw [hnot, List.nil_append]
    simpa only [Inox.TypedTerms.orAll, List.foldr_nil, hsubst] using hφ'
  have hmem := hsub (mem_codeFailClauses_lam (J := J) (run := run) hp hus hval hq hlam hft hnb hty)
  rw [hnot, List.nil_append] at hmem
  have hmem' : substituted r.fresh e (Inox.Extend.mkEq fa fb) ∈ X := by
    rw [hsubst]
    simpa only [Inox.TypedTerms.orAll, List.foldr_nil] using hmem
  exact clausesIT_of_chain hs he hφ hφ' (.clause (mem_clausesOfIT_X hmem') .self)

/-- `clausesIT` covers `(=> e (not (callT D p.1 (smtArgs j.2))))` from `calledClauses` of
`codeFailClauses` whenever `e` derives the guard `j.1`. -/
theorem clausesIT_dispatchFailure_of_codeFail_called [ByResults]
    {R : InputRead} {r : TermSteps} {L : Link} {V : ValSig}
    {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fails : Term} {j : SmtTerm × SmtTerm} {p : Sig × Sig}
    (hsub : codeFailClauses R r L V J run ⊆ X)
    (hj : j ∈ J) (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (heq : j.2 = callT (dataOf r) p.2 (Inox.smtArgs j.2))
    (hj1 : __smtx_typeof j.1 = .Bool)
    (hfails : __eo_to_smt fails = callT (dataOf r) p.1 (Inox.smtArgs j.2))
    (hgj : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt e, true), (__eo_to_smt (Term.Apply (.UOp .not) fails), false)] (j.1, true))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt (Term.Apply (.UOp .not) fails)) = .Bool)
    (hty : __smtx_typeof (Inox.TypedTerms.orAll [.not j.1]
      (.not (callT (dataOf r) p.1 (Inox.smtArgs j.2)))) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (.Apply (.UOp .not) fails)) = true := by
  have hmem := hsub (mem_codeFailClauses_called (V := V) (run := run) hj hp heq hj1 hty)
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) =
      .not (callT (dataOf r) p.1 (Inox.smtArgs j.2)) := by
    change SmtTerm.not (__eo_to_smt fails) = _
    rw [hfails]
  set C := Inox.Rules.clausesOfIT r Rf typed X
  set S : List Lit := [(__eo_to_smt e, true), (__eo_to_smt (Term.Apply (.UOp .not) fails), false)]
  obtain ⟨hcl, hsubR⟩ := propagate_closed C S
  set R := propagate C S
  have hclR : (Inox.TypedTerms.orAll [.not j.1]
      (.not (callT (dataOf r) p.1 (Inox.smtArgs j.2))), true) ∈ R :=
    hcl _ (List.mem_append_left _ (List.mem_map_of_mem (mem_clausesOfIT_X hmem))) _
      (mem_ugive_self _ _ _)
  have hjR : (j.1, true) ∈ R := hgj.mem hcl hsubR
  have hnotj : known R (.not j.1) false = true := by
    unfold known
    simp [known_of_mem hjR]
  have hntR : (__eo_to_smt (Term.Apply (.UOp .not) fails), true) ∈ R := by
    rw [hnot]
    exact hcl _ (List.mem_append_right _ hclR) _ (by simp [Inox.TypedTerms.orAll, ugive, hnotj])
  have hntF : (__eo_to_smt (Term.Apply (.UOp .not) fails), false) ∈ R :=
    hsubR (by simp [S])
  have hu : unitFact C (.imp (__eo_to_smt e) (__eo_to_smt (Term.Apply (.UOp .not) fails))) = true := by
    simp only [unitFact, he, hf, decide_true, Bool.true_and]
    exact clash_of_mem hntR hntF
  dsimp only [C] at hu
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp]
  rw [hu]
  simp

/-! ## Combining guards with `hornSubst` (false guards) and `guardedSubst` (arbitrary guards) -/

/-- `Yields` peels any (possibly non-empty) list of `.Boolean false` guards from
`Inox.TypedTerms.orAll A c`. -/
theorem Yields.of_orAll_false {C : List SmtTerm} {b c : SmtTerm} :
    ∀ {A : List SmtTerm}, (∀ g ∈ A, g = .Boolean false) →
      Yields C b (Inox.TypedTerms.orAll A c) c
  | [], _ => .self
  | a :: _, hA => by
    have ha : a = .Boolean false := hA a List.mem_cons_self
    change Yields C b (.or a (Inox.TypedTerms.orAll _ c)) c
    rw [ha]
    exact .orR (Yields.of_orAll_false fun g hg => hA g (List.mem_cons_of_mem _ hg))

/-- `hornSubst` covers `(=> e (mkEq fa fb))` when `X` contains a guarded clause
`orAll A (substituted r.fresh e (mkEq fa fb))` whose (possibly non-empty) guards are all
`.Boolean false`. -/
theorem clausesIT_dispatchFailure_of_subst_orAll_false {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fa fb : Term} {A : List SmtTerm}
    (hX : Inox.TypedTerms.orAll A (substituted r.fresh e (Inox.Extend.mkEq fa fb)) ∈ X)
    (hA : ∀ g ∈ A, g = .Boolean false)
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true :=
  clausesIT_of_chain hs he hφ hφ' (.clause (mem_clausesOfIT_X hX) (Yields.of_orAll_false hA))

/-- `hornSubst` covers `(=> e (mkEq fa fb))` when `X` contains an implication
`(=> k (orAll A (substituted r.fresh e (mkEq fa fb))))`, `StepChain` derives `k` from `e`, and all
guards in `A` are `.Boolean false`. -/
theorem clausesIT_dispatchFailure_of_subst_orAll_false_imp {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e k fa fb : Term} {A : List SmtTerm}
    (hk : StepChain r e k)
    (hX : SmtTerm.imp (__eo_to_smt k)
      (Inox.TypedTerms.orAll A (substituted r.fresh e (Inox.Extend.mkEq fa fb))) ∈ X)
    (hA : ∀ g ∈ A, g = .Boolean false)
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true :=
  clausesIT_of_chain hs he hφ hφ'
    (.clause (mem_clausesOfIT_X hX)
      (.imp (Yields.of_orAll_false hA) (hk.derives (Rf := Rf) (typed := typed) (X := X))))

/-- `codeFailClauses` specialization of `clausesIT_dispatchFailure_of_subst_orAll_false`: combines
`hornSubst` definition substitution with a possibly non-empty list of `.Boolean false` guards
`notLam q u ++ A`. -/
theorem clausesIT_dispatchFailure_of_codeFail_subst_orAll_false [ByResults]
    {R : InputRead} {r : TermSteps} {L : Link} {V : ValSig}
    {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fa fb : Term} {p : Sig × Sig} {u : SmtTerm} {us : List SmtTerm} {A : List SmtTerm}
    {q : Inox.Rules.LamCode} {ft : SmtTerm}
    (hsub : codeFailClauses R r L V J run ⊆ X)
    (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (hus : u :: us ∈ withCodes ((run ++ lamCodeFailsOf true R r L).map (·.code))
      (failArgsIn (dataOf r) (scriptTerms r ++ choiceFails r (failPairsOf (sigsR r) L.nf)) p.1))
    (hval : valArgs V.vals (p.2.params.map Prod.snd) (u :: us) = some A)
    (hq : q ∈ lamCodeFailsOf true R r L)
    (hlam : lamAtB (dataOf r) (sigsR r) p.2 q u us = true)
    (hft : failT (dataOf r) (sigsR r) (codeFailTab R r L).call
      (Inox.Rules.failApp (dataOf r) (sigsR r) (q.lamPars ++ q.ctx))
      (q.lamPars ++ q.ctx) (bodyOf q.eq) = some ft)
    (hnb : Inox.Fresh.noBinder ft = true)
    (hsubst : substituted r.fresh e (Inox.Extend.mkEq fa fb) =
      .eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft))
    (hA : ∀ g ∈ notLam q u ++ A, g = .Boolean false)
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool)
    (hty : __smtx_typeof (Inox.TypedTerms.orAll (notLam q u ++ A)
      (.eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft))) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true := by
  have hmem := hsub (mem_codeFailClauses_lam (J := J) (run := run) hp hus hval hq hlam hft hnb hty)
  exact clausesIT_dispatchFailure_of_subst_orAll_false (by rw [hsubst]; exact hmem) hA hs he hφ hφ'

/-- `clausesIT` covers `(=> e (mkEq fa fb))` via `guardedSubst` (`entailedBy`) once the
definitions guarded by `e` are in place. -/
theorem clausesIT_dispatchFailure_of_guardedSubst {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {e fa fb : Term}
    (hne : guardedBindings r.fresh e ≠ [])
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hnb : substNB (guardedBindings r.fresh e) ((guardedBindings r.fresh e).length + 1)
      (__eo_to_smt (Inox.Extend.mkEq fa fb)) = true)
    (hent : entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (.imp (__eo_to_smt e)
        (substN (guardedBindings r.fresh e) ((guardedBindings r.fresh e).length + 1)
          (__eo_to_smt (Inox.Extend.mkEq fa fb)))) = true) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true := by
  have hne' : (guardedBindings r.fresh e).isEmpty = false := by
    cases h : guardedBindings r.fresh e with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  have hgs : guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true := by
    simp only [guardedSubst, Inox.Extend.mkImp, hne', Bool.not_false, he, hφ, decide_true, hnb,
      Bool.true_and, hent, Bool.true_or]
  exact Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, hgs])

/-- `selAll` variant of `clausesIT_dispatchFailure_of_guardedSubst`. -/
theorem clausesIT_dispatchFailure_of_guardedSubst_selAll {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {e fa fb : Term}
    (hne : guardedBindings r.fresh e ≠ [])
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hnb : substNB (guardedBindings r.fresh e) ((guardedBindings r.fresh e).length + 1)
      (__eo_to_smt (Inox.Extend.mkEq fa fb)) = true)
    (hchg : selAll (substN (guardedBindings r.fresh e) ((guardedBindings r.fresh e).length + 1)
        (__eo_to_smt (Inox.Extend.mkEq fa fb))) ≠
      substN (guardedBindings r.fresh e) ((guardedBindings r.fresh e).length + 1)
        (__eo_to_smt (Inox.Extend.mkEq fa fb)))
    (hent : entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (.imp (__eo_to_smt e)
        (selAll (substN (guardedBindings r.fresh e) ((guardedBindings r.fresh e).length + 1)
          (__eo_to_smt (Inox.Extend.mkEq fa fb))))) = true) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true := by
  have hne' : (guardedBindings r.fresh e).isEmpty = false := by
    cases h : guardedBindings r.fresh e with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  have hgs : guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true := by
    simp only [guardedSubst, Inox.Extend.mkImp, hne', Bool.not_false, he, hφ, decide_true, hnb,
      Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inr ⟨hchg, hent⟩
  exact Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, hgs])

/-- `StepChain` specialization of `clausesIT_dispatchFailure_of_codeFail_called`. -/
theorem clausesIT_dispatchFailure_of_codeFail_called_stepChain [ByResults]
    {R : InputRead} {r : TermSteps} {L : Link} {V : ValSig}
    {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fails jTerm : Term} {j : SmtTerm × SmtTerm} {p : Sig × Sig}
    (hsub : codeFailClauses R r L V J run ⊆ X)
    (hj : j ∈ J) (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (heq : j.2 = callT (dataOf r) p.2 (Inox.smtArgs j.2))
    (hj1 : __smtx_typeof j.1 = .Bool)
    (hjTerm : __eo_to_smt jTerm = j.1)
    (hchain : StepChain r e jTerm)
    (hfails : __eo_to_smt fails = callT (dataOf r) p.1 (Inox.smtArgs j.2))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt (Term.Apply (.UOp .not) fails)) = .Bool)
    (hty : __smtx_typeof (Inox.TypedTerms.orAll [.not j.1]
      (.not (callT (dataOf r) p.1 (Inox.smtArgs j.2)))) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (.Apply (.UOp .not) fails)) = true := by
  have hgj : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt e, true), (__eo_to_smt (Term.Apply (.UOp .not) fails), false)] (j.1, true) := by
    rw [← hjTerm]
    exact hchain.uderives (Rf := Rf) (typed := typed) (X := X) (.base (by simp))
  exact clausesIT_dispatchFailure_of_codeFail_called hsub hj hp heq hj1 hfails hgj he hf hty

/-! ## Combining arbitrary non-`false` guards with `hornSubst` (`DerivesG` / `YieldsG`) -/

/-- A guard `g` is refuted under `b` for `Horn.isFalseP` if it is syntactically `false`, its
negation `.not g` is derived by `DerivesG`, or it is `.not k` with `k` derived by `DerivesG`. -/
def GuardRefuted (C : List SmtTerm) (b g : SmtTerm) : Prop :=
  g = .Boolean false ∨ DerivesG C b (.not g) ∨ ∃ k, g = .not k ∧ DerivesG C b k

theorem guardRefuted_false (C : List SmtTerm) (b : SmtTerm) :
    GuardRefuted C b (.Boolean false) :=
  .inl rfl

theorem guardRefuted_of_derives_not {C : List SmtTerm} {b g : SmtTerm}
    (h : Derives C b (.not g)) : GuardRefuted C b g :=
  .inr (.inl h.toG)

theorem guardRefuted_not_of_derives {C : List SmtTerm} {b k : SmtTerm}
    (h : Derives C b k) : GuardRefuted C b (.not k) :=
  .inr (.inr ⟨k, rfl, h.toG⟩)

theorem guardRefuted_of_stepChain_not {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b g : Term}
    (h : StepChain r b (.Apply (.UOp .not) g)) :
    GuardRefuted (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt g) :=
  guardRefuted_of_derives_not (h.derives (Rf := Rf) (typed := typed) (X := X))

theorem guardRefuted_not_of_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b k : Term}
    (h : StepChain r b k) :
    GuardRefuted (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (.not (__eo_to_smt k)) :=
  guardRefuted_not_of_derives (h.derives (Rf := Rf) (typed := typed) (X := X))

/-- `YieldsG` peels any (possibly non-empty) list of guards `A` from `Inox.TypedTerms.orAll A c`
whenever each guard is refuted by `GuardRefuted`. -/
theorem YieldsG.of_orAll {C : List SmtTerm} {b c : SmtTerm} :
    ∀ {A : List SmtTerm}, (∀ g ∈ A, GuardRefuted C b g) →
      YieldsG C b (Inox.TypedTerms.orAll A c) c
  | [], _ => .self
  | a :: _, hA => by
    have ih := YieldsG.of_orAll (c := c) fun g hg => hA g (List.mem_cons_of_mem _ hg)
    change YieldsG C b (.or a (Inox.TypedTerms.orAll _ c)) c
    rcases hA a List.mem_cons_self with rfl | hnot | ⟨k, rfl, hk⟩
    · exact .orR ih
    · exact .orNotR ih hnot
    · exact .orNegR ih hk

/-- `clausesIT` covers `(=> g φ)` via `hornSubst` whenever an extended chain `DerivesG` (allowing
arbitrary non-`false` guards refuted by `isFalseP`) derives `substituted r.fresh g φ` from `g`. -/
theorem clausesIT_of_chainG {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {g φ : Term} (hs : GapSubstOk r.fresh g φ)
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh g φ) = .Bool)
    (h : DerivesG (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt g) (substituted r.fresh g φ)) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp g φ) = true := by
  have hh : hornFact (Inox.Rules.clausesOfIT r Rf typed X)
      (.imp (__eo_to_smt g) (substituted r.fresh g φ)) = true :=
    hornFact_of_derivesG h hg hφ'
  have hsub : hornSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) (Inox.Extend.mkImp g φ) =
      true := by
    have hne : (substBindings r.fresh g).isEmpty = false := by
      cases h' : substBindings r.fresh g with
      | nil => exact absurd h' hs.1
      | cons _ _ => rfl
    simp only [Inox.Extend.mkImp, hornSubst, hne, Bool.not_false, hφ, decide_true, hs.2,
      Bool.true_and]
    exact hh
  exact Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, hsub])

/-- `hornSubst` covers `(=> e (mkEq fa fb))` when `X` contains a guarded clause
`orAll A (substituted r.fresh e (mkEq fa fb))` whose (possibly non-empty) guards are each refuted
by `GuardRefuted` (including non-`false` guards). -/
theorem clausesIT_dispatchFailure_of_subst_orAll {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fa fb : Term} {A : List SmtTerm}
    (hX : Inox.TypedTerms.orAll A (substituted r.fresh e (Inox.Extend.mkEq fa fb)) ∈ X)
    (hA : ∀ g ∈ A, GuardRefuted (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt e) g)
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true :=
  clausesIT_of_chainG hs he hφ hφ' (.clause (mem_clausesOfIT_X hX) (YieldsG.of_orAll hA))

/-- `hornSubst` covers `(=> e (mkEq fa fb))` when `X` contains an implication
`(=> k (orAll A (substituted r.fresh e (mkEq fa fb))))`, `DerivesG` derives `k` from `e`, and every
guard in `A` is refuted by `GuardRefuted`. -/
theorem clausesIT_dispatchFailure_of_subst_orAll_imp {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e k fa fb : Term} {A : List SmtTerm}
    (hk : DerivesG (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt e) (__eo_to_smt k))
    (hX : SmtTerm.imp (__eo_to_smt k)
      (Inox.TypedTerms.orAll A (substituted r.fresh e (Inox.Extend.mkEq fa fb))) ∈ X)
    (hA : ∀ g ∈ A, GuardRefuted (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt e) g)
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true :=
  clausesIT_of_chainG hs he hφ hφ' (.clause (mem_clausesOfIT_X hX) (.imp (YieldsG.of_orAll hA) hk))

/-- `codeFailClauses` specialization of `clausesIT_dispatchFailure_of_subst_orAll`: combines
`hornSubst` definition substitution with arbitrary non-empty (including non-`false`) guards
`notLam q u ++ A` refuted by `GuardRefuted`. -/
theorem clausesIT_dispatchFailure_of_codeFail_subst_orAll [ByResults]
    {R : InputRead} {r : TermSteps} {L : Link} {V : ValSig}
    {J : List (SmtTerm × SmtTerm)} {run : List Inox.Rules.LamCode}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm}
    {e fa fb : Term} {p : Sig × Sig} {u : SmtTerm} {us : List SmtTerm} {A : List SmtTerm}
    {q : Inox.Rules.LamCode} {ft : SmtTerm}
    (hsub : codeFailClauses R r L V J run ⊆ X)
    (hp : p ∈ failPairsOf (sigsR r) L.nf)
    (hus : u :: us ∈ withCodes ((run ++ lamCodeFailsOf true R r L).map (·.code))
      (failArgsIn (dataOf r) (scriptTerms r ++ choiceFails r (failPairsOf (sigsR r) L.nf)) p.1))
    (hval : valArgs V.vals (p.2.params.map Prod.snd) (u :: us) = some A)
    (hq : q ∈ lamCodeFailsOf true R r L)
    (hlam : lamAtB (dataOf r) (sigsR r) p.2 q u us = true)
    (hft : failT (dataOf r) (sigsR r) (codeFailTab R r L).call
      (Inox.Rules.failApp (dataOf r) (sigsR r) (q.lamPars ++ q.ctx))
      (q.lamPars ++ q.ctx) (bodyOf q.eq) = some ft)
    (hnb : Inox.Fresh.noBinder ft = true)
    (hsubst : substituted r.fresh e (Inox.Extend.mkEq fa fb) =
      .eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft))
    (hA : ∀ g ∈ notLam q u ++ A,
      GuardRefuted (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt e) g)
    (hs : GapSubstOk r.fresh e (Inox.Extend.mkEq fa fb))
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq fa fb)) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh e (Inox.Extend.mkEq fa fb)) = .Bool)
    (hty : __smtx_typeof (Inox.TypedTerms.orAll (notLam q u ++ A)
      (.eq (callT (dataOf r) p.1 (u :: us)) (Inox.Fresh.substSmt (q.subst (dataOf r) us) ft))) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp e (Inox.Extend.mkEq fa fb)) = true := by
  have hmem := hsub (mem_codeFailClauses_lam (J := J) (run := run) hp hus hval hq hlam hft hnb hty)
  exact clausesIT_dispatchFailure_of_subst_orAll (by rw [hsubst]; exact hmem) hA hs he hφ hφ'

end Inox.Rules.Coverage
