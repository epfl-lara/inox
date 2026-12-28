/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Typed
public import Inox.Reached.Lambdas
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Witness` and `Unreachable` rules

A `Witness` rule of two functions `f1` and `f2` under the blocker `g` introduces its start by a
`Define` rule, `start = (and g (and (not (= f1 f2)) true))`, and states that, where it holds, the
functions differ at the witness arguments: `(=> start differ)`, or, where extensional equality
observes failures, `(=> start (or (not (= e1 e2)) (and (not e1) (not e2) differ)))`, where `e1`
and `e2` are the failures of the applications, which steps define, and `differ` is defined under
`start` (`Templates.instantiateWitness`). An `Unreachable` rule under a blocker `b` states that a
failure literal is false there, `(=> b (not fails))`, where `fails` is the failure of a call or of an
application, which a step defines.

Both are covered once a clause of the intended model, a clause of `X`, gives the conclusion with the
definitions of the steps in place, under a premise that a chain of steps makes true
(`clausesIT_of_clause`): for a witness, the clause of `witClausesV` of `f1` and `f2`, under
`(not (= f1 f2))`, which the `Define` of the start makes true (`clausesIT_witness`); for a failure,
the clause of `noFailClauses` of the expression whose call fails.

Named gaps:

* `GapClause X k ψ`: `X` has the clause `(=> k ψ)`, where `ψ` is the conclusion of the fact with
  the definitions in place (`substBindings`). For witnesses, this is the completeness of
  `witClausesV`: the compared functions are variables of the query, and their clause is the one
  that Inox's witness states once the failures of the applications are those of the variables.
  The certificates where the functions are counterexamples of a quantifier
  (`none-no-intensional-counterexamples`) have no such clause.
* `GapSubstOk g φ`: the definitions that hold where `g` does are some, and `φ` has no binder once
  they are in place.
* The blocker and the conclusion, also with the definitions in place, are Boolean terms.

This module also provides `clausesIT_witness_of_derives`, `clausesIT_witness_of_witFsC_derives`,
`clausesIT_witness_of_witFsC_stepChain`, `gapClause_of_witClause`, `clausesIT_witness_of_witClause`,
`clausesIT_witness_of_witClauseT_plain`, `clausesIT_witness_of_witClauseT_guarded`, and
`clausesIT_witness_appOk_unreachable_guarded`. Non-`witFsC` witnesses (quantifier counterexamples
and `witFsOf` entries filtered out by `!(w.1.fail || !w.2.1.app)`) are not emitted into
`witClausesV`, so they require `X` to independently supply `witClause`, `witClauseT`, or a
corresponding witness clause.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- The conclusion `φ` of a fact under the blocker `g`, with the definitions that hold where `g`
does in place. -/
def substituted (fresh : List Step) (g φ : Term) : SmtTerm :=
  substN (substBindings fresh g) ((substBindings fresh g).length + 1) (__eo_to_smt φ)

/-- `X` has the clause `(=> k ψ)`. -/
def GapClause (X : List SmtTerm) (k ψ : SmtTerm) : Prop := SmtTerm.imp k ψ ∈ X

/-- The definitions that hold where `g` does are some, and `φ` has no binder once they are in
place. -/
def GapSubstOk (fresh : List Step) (g φ : Term) : Prop :=
  substBindings fresh g ≠ [] ∧
    substNB (substBindings fresh g) ((substBindings fresh g).length + 1) (__eo_to_smt φ) = true

theorem mem_clausesOfIT_X {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c : SmtTerm} (h : c ∈ X) : c ∈ Inox.Rules.clausesOfIT r Rf typed X := by
  unfold Inox.Rules.clausesOfIT
  exact List.mem_append_right _ h

/-- `clausesIT` covers a fact `(=> g φ)` once a chain of the clauses of `clausesOfIT` makes the
conclusion true under `g` with the definitions of the steps in place. -/
theorem clausesIT_of_chain {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {g φ : Term} (hs : GapSubstOk r.fresh g φ)
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh g φ) = .Bool)
    (h : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt g) (substituted r.fresh g φ)) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp g φ) = true := by
  have hh : hornFact (Inox.Rules.clausesOfIT r Rf typed X)
      (.imp (__eo_to_smt g) (substituted r.fresh g φ)) = true := by
    have hm := saturate_complete h
    simp [hornFact, hg, hφ', hm]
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

/-- `clausesIT` covers a fact `(=> g φ)` when `X` has a clause `(=> k ψ)`, where `ψ` is `φ` with the
definitions in place, and a chain of steps makes `k` true under `g`. -/
theorem clausesIT_of_clause {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {g k φ : Term} (hk : StepChain r g k)
    (hX : GapClause X (__eo_to_smt k) (substituted r.fresh g φ)) (hs : GapSubstOk r.fresh g φ)
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh g φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp g φ) = true :=
  clausesIT_of_chain hs hg hφ hφ'
    (.clause (mem_clausesOfIT_X hX) (.imp .self (hk.derives (Rf := Rf) (typed := typed) (X := X))))

/-- The start of a witness: where the blocker `g` holds and the functions `f1` and `f2` differ. -/
def witnessStart (g f1 f2 : Term) : Term :=
  Inox.Extend.mkAnd g (Inox.Extend.mkAnd (.Apply (.UOp .not) (Inox.Extend.mkEq f1 f2))
    (.Boolean true))

/-- `clausesIT` covers the fact `(=> start φ)` of every `Witness` rule whose start a `Define` step
introduces as `witnessStart g f1 f2`, given the clause of `X` of the two functions. -/
theorem clausesIT_witness {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {start g f1 f2 φ : Term}
    (hdef : Step.define start (witnessStart g f1 f2) ∈ r.fresh)
    (hX : GapClause X (.not (.eq (__eo_to_smt f1) (__eo_to_smt f2))) (substituted r.fresh start φ))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true := by
  -- the `Define` of the start makes `(not (= f1 f2))` true where the start holds
  have hk : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt start)
      (.not (.eq (__eo_to_smt f1) (__eo_to_smt f2))) :=
    .clause (mem_clausesOfIT_one hdef (φ := Inox.Extend.mkEq start (witnessStart g f1 f2)) rfl)
      (.eqL (.andR (.andL .self)) .refl)
  exact clausesIT_of_chain hs hg hφ hφ' (.clause (mem_clausesOfIT_X hX) (.imp .self hk))

/-! ## Eliminating `GapClause` from `witClausesV` -/

theorem mem_witClausesV_witClauseF {r : TermSteps} {D : List Data} {S : List Sig}
    {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)} {w : WitF} (hw : w ∈ witFsC r D S Γ) :
    witClauseF D w ∈ witClausesV r D S Γ true := by
  unfold witClausesV
  exact List.mem_append_right _ (List.mem_map_of_mem hw)

theorem mem_witClausesV_witClauseF_of_witFsOf {r : TermSteps} {D : List Data} {S : List Sig}
    {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)} {w : WitF} (hw : w ∈ witFsOf r D S Γ)
    (hc : (w.1.fail || !w.2.1.app) = true) :
    witClauseF D w ∈ witClausesV r D S Γ true :=
  mem_witClausesV_witClauseF (List.mem_filter.mpr ⟨hw, hc⟩)

theorem mem_witClausesV_appOkClause {r : TermSteps} {D : List Data} {S : List Sig}
    {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)} {a : AppOk} (ha : a ∈ appOksOf r D S Γ) :
    appOkClause D a ∈ witClausesV r D S Γ true := by
  unfold witClausesV
  exact List.mem_append_left _ (List.mem_map_of_mem ha)

theorem gapClause_of_witFsC {r : TermSteps} {D : List Data} {S : List Sig}
    {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)} {X : List SmtTerm} {w : WitF}
    (hsub : witClausesV r D S Γ true ⊆ X) (hw : w ∈ witFsC r D S Γ) :
    GapClause X (.not (.eq (gconst D w.2.2.1) (gconst D w.2.2.2.1)))
      (let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
       let T := SmtTerm.UConst (nm w.2.1.name) (w.2.1.toDef D).ty
       let args := w.2.2.2.2.map (gconst D)
       let FA := spine F (gconst D w.2.2.1 :: args)
       let FB := spine F (gconst D w.2.2.2.1 :: args)
       let A := spine T (gconst D w.2.2.1 :: args)
       let B := spine T (gconst D w.2.2.2.1 :: args)
       .or (.not (.eq FA FB))
         (.or (.and (.not FA) (.and (.not FB) (.and (.not (.eq A B)) (.Boolean true))))
           (.Boolean false))) :=
  hsub (mem_witClausesV_witClauseF hw)

/-- `clausesIT` covers a `Witness` rule directly from `witClausesV r D S Γ true ⊆ X` and
`w ∈ witFsC r D S Γ`, eliminating the `GapClause` premise. -/
theorem clausesIT_witness_of_witFsC {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {D : List Data} {S : List Sig} {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)}
    {X : List SmtTerm} {start g f1 f2 φ : Term} {w : WitF}
    (hdef : Step.define start (witnessStart g f1 f2) ∈ r.fresh)
    (hsub : witClausesV r D S Γ true ⊆ X) (hw : w ∈ witFsC r D S Γ)
    (hf1 : __eo_to_smt f1 = gconst D w.2.2.1)
    (hf2 : __eo_to_smt f2 = gconst D w.2.2.2.1)
    (hφsub : substituted r.fresh start φ =
      let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
      let T := SmtTerm.UConst (nm w.2.1.name) (w.2.1.toDef D).ty
      let args := w.2.2.2.2.map (gconst D)
      let FA := spine F (gconst D w.2.2.1 :: args)
      let FB := spine F (gconst D w.2.2.2.1 :: args)
      let A := spine T (gconst D w.2.2.1 :: args)
      let B := spine T (gconst D w.2.2.2.1 :: args)
      .or (.not (.eq FA FB))
        (.or (.and (.not FA) (.and (.not FB) (.and (.not (.eq A B)) (.Boolean true))))
          (.Boolean false)))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true := by
  refine clausesIT_witness hdef ?_ hs hg hφ hφ'
  rw [hf1, hf2, hφsub]
  exact gapClause_of_witFsC hsub hw

/-- Variant of `clausesIT_witness_of_witFsC` taking membership in `witFsOf` and the `witFsC`
filter condition directly. -/
theorem clausesIT_witness_of_witFsOf {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {D : List Data} {S : List Sig} {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)}
    {X : List SmtTerm} {start g f1 f2 φ : Term} {w : WitF}
    (hdef : Step.define start (witnessStart g f1 f2) ∈ r.fresh)
    (hsub : witClausesV r D S Γ true ⊆ X) (hw : w ∈ witFsOf r D S Γ)
    (hc : (w.1.fail || !w.2.1.app) = true)
    (hf1 : __eo_to_smt f1 = gconst D w.2.2.1)
    (hf2 : __eo_to_smt f2 = gconst D w.2.2.2.1)
    (hφsub : substituted r.fresh start φ =
      let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
      let T := SmtTerm.UConst (nm w.2.1.name) (w.2.1.toDef D).ty
      let args := w.2.2.2.2.map (gconst D)
      let FA := spine F (gconst D w.2.2.1 :: args)
      let FB := spine F (gconst D w.2.2.2.1 :: args)
      let A := spine T (gconst D w.2.2.1 :: args)
      let B := spine T (gconst D w.2.2.2.1 :: args)
      .or (.not (.eq FA FB))
        (.or (.and (.not FA) (.and (.not FB) (.and (.not (.eq A B)) (.Boolean true))))
          (.Boolean false)))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true :=
  clausesIT_witness_of_witFsC hdef hsub (List.mem_filter.mpr ⟨hw, hc⟩) hf1 hf2 hφsub hs hg hφ hφ'

/-- `clausesIT` covers `(=> b (not fails))` for a witness application in `appOksOf` whose clause
is emitted by `witClausesV`, eliminating the `GapClause` premise. -/
theorem clausesIT_witness_appOk_unreachable {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {D : List Data} {S : List Sig} {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)}
    {X : List SmtTerm} {b fails : Term} {a : AppOk}
    (hsub : witClausesV r D S Γ true ⊆ X) (ha : a ∈ appOksOf r D S Γ)
    (hdef : Step.define fails
      (Term.Boolean false) ∈ r.fresh ∨
        __eo_to_smt fails =
          spine (.UConst (nm a.1.name) (a.1.toDef D).ty)
            (gconst D a.2.1 :: a.2.2.map .Boolean))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hu : unitFact (Inox.Rules.clausesOfIT r Rf typed X)
      (.imp (__eo_to_smt b) (.not (__eo_to_smt fails))) = true := by
    rcases hdef with hd | heq
    · have hcl : SmtTerm.eq (__eo_to_smt fails) (.Boolean false) ∈
          Inox.Rules.clausesOfIT r Rf typed X := by
        have hfalse : __eo_to_smt (Term.Boolean false) = .Boolean false := rfl
        simpa only [eo_to_smt_mkEq, hfalse] using
          mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hd
            (φ := Inox.Extend.mkEq fails (.Boolean false)) rfl
      exact unitFact_of_false hb hf (.eqT_L (.clause hcl) (.notE (v := false) (.base (by simp))))
    · have hmem : appOkClause D a ∈ Inox.Rules.clausesOfIT r Rf typed X :=
        mem_clausesOfIT_X (hsub (mem_witClausesV_appOkClause ha))
      have hcl : SmtTerm.not (__eo_to_smt fails) ∈ Inox.Rules.clausesOfIT r Rf typed X := by
        rw [heq]; exact hmem
      exact unitFact_of_derives hb hf (.clause hcl) (.base (by simp))
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.true_or, Bool.or_true]

/-! ## Additional witness clause families (`witClause`, `witClauseT`, and generalized starts) -/

/-- `clausesIT` covers `(=> start φ)` for a `Witness` rule whenever `X` contains the clause of the
two compared functions and `Derives` proves `(not (= f1 f2))` under `start` (generalizing
`clausesIT_witness` beyond direct `Step.define start (witnessStart g f1 f2)`). -/
theorem clausesIT_witness_of_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {start f1 f2 φ : Term}
    (hk : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt start)
      (.not (.eq (__eo_to_smt f1) (__eo_to_smt f2))))
    (hX : GapClause X (.not (.eq (__eo_to_smt f1) (__eo_to_smt f2))) (substituted r.fresh start φ))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true :=
  clausesIT_of_chain hs hg hφ hφ' (.clause (mem_clausesOfIT_X hX) (.imp .self hk))

/-- `clausesIT` covers `(=> start φ)` from `witClausesV r D S Γ true ⊆ X` and `w ∈ witFsC r D S Γ`
whenever `Derives` proves `(not (= f1 f2))` under `start`. -/
theorem clausesIT_witness_of_witFsC_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {D : List Data} {S : List Sig} {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)}
    {X : List SmtTerm} {start f1 f2 φ : Term} {w : WitF}
    (hk : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt start)
      (.not (.eq (__eo_to_smt f1) (__eo_to_smt f2))))
    (hsub : witClausesV r D S Γ true ⊆ X) (hw : w ∈ witFsC r D S Γ)
    (hf1 : __eo_to_smt f1 = gconst D w.2.2.1)
    (hf2 : __eo_to_smt f2 = gconst D w.2.2.2.1)
    (hφsub : substituted r.fresh start φ =
      let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
      let T := SmtTerm.UConst (nm w.2.1.name) (w.2.1.toDef D).ty
      let args := w.2.2.2.2.map (gconst D)
      let FA := spine F (gconst D w.2.2.1 :: args)
      let FB := spine F (gconst D w.2.2.2.1 :: args)
      let A := spine T (gconst D w.2.2.1 :: args)
      let B := spine T (gconst D w.2.2.2.1 :: args)
      .or (.not (.eq FA FB))
        (.or (.and (.not FA) (.and (.not FB) (.and (.not (.eq A B)) (.Boolean true))))
          (.Boolean false)))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true := by
  refine clausesIT_witness_of_derives hk ?_ hs hg hφ hφ'
  rw [hf1, hf2, hφsub]
  exact gapClause_of_witFsC hsub hw

/-- Variant of `clausesIT_witness_of_witFsC_derives` using `StepChain` from `start` to
`(not (= f1 f2))`. -/
theorem clausesIT_witness_of_witFsC_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {D : List Data} {S : List Sig} {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)}
    {X : List SmtTerm} {start f1 f2 φ : Term} {w : WitF}
    (hk : StepChain r start (.Apply (.UOp .not) (Inox.Extend.mkEq f1 f2)))
    (hsub : witClausesV r D S Γ true ⊆ X) (hw : w ∈ witFsC r D S Γ)
    (hf1 : __eo_to_smt f1 = gconst D w.2.2.1)
    (hf2 : __eo_to_smt f2 = gconst D w.2.2.2.1)
    (hφsub : substituted r.fresh start φ =
      let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
      let T := SmtTerm.UConst (nm w.2.1.name) (w.2.1.toDef D).ty
      let args := w.2.2.2.2.map (gconst D)
      let FA := spine F (gconst D w.2.2.1 :: args)
      let FB := spine F (gconst D w.2.2.2.1 :: args)
      let A := spine T (gconst D w.2.2.1 :: args)
      let B := spine T (gconst D w.2.2.2.1 :: args)
      .or (.not (.eq FA FB))
        (.or (.and (.not FA) (.and (.not FB) (.and (.not (.eq A B)) (.Boolean true))))
          (.Boolean false)))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true := by
  have hd : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt start)
      (.not (.eq (__eo_to_smt f1) (__eo_to_smt f2))) := by
    have h1 := hk.derives (Rf := Rf) (typed := typed) (X := X)
    change Derives _ _ (SmtTerm.not (__eo_to_smt (Inox.Extend.mkEq f1 f2))) at h1
    rwa [eo_to_smt_mkEq] at h1
  exact clausesIT_witness_of_witFsC_derives hd hsub hw hf1 hf2 hφsub hs hg hφ hφ'

/-- `witClause D w ∈ X` directly provides the `GapClause` premise for a `witsOf` witness whose
differing flag is a query variable `w.2.2.2.2`. -/
theorem gapClause_of_witClause {D : List Data} {X : List SmtTerm} {w : Wit}
    (hmem : witClause D w ∈ X) :
    GapClause X (.not (.eq (gconst D w.2.1) (gconst D w.2.2.1)))
      (let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
       let A := spine F (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))
       let B := spine F (gconst D w.2.2.1 :: w.2.2.2.1.map (gconst D))
       .or (.not (.eq A B))
         (.or (.and (.not A) (.and (.not B) (.and (gconst D w.2.2.2.2) (.Boolean true))))
           (.Boolean false))) :=
  hmem

/-- `clausesIT` covers a `Witness` rule from `witClause D w ∈ X`, eliminating the `GapClause`
premise for variable-`d` witnesses (non-`witFsC`). -/
theorem clausesIT_witness_of_witClause {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {D : List Data} {X : List SmtTerm} {start g f1 f2 φ : Term} {w : Wit}
    (hdef : Step.define start (witnessStart g f1 f2) ∈ r.fresh)
    (hmem : witClause D w ∈ X)
    (hf1 : __eo_to_smt f1 = gconst D w.2.1)
    (hf2 : __eo_to_smt f2 = gconst D w.2.2.1)
    (hφsub : substituted r.fresh start φ =
      let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
      let A := spine F (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))
      let B := spine F (gconst D w.2.2.1 :: w.2.2.2.1.map (gconst D))
      .or (.not (.eq A B))
        (.or (.and (.not A) (.and (.not B) (.and (gconst D w.2.2.2.2) (.Boolean true))))
          (.Boolean false)))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true := by
  refine clausesIT_witness hdef ?_ hs hg hφ hφ'
  rw [hf1, hf2, hφsub]
  exact gapClause_of_witClause hmem

/-- `clausesIT` covers a total-function witness `witClauseT D S Γ w ∈ X` when its guard holds
trivially (`sideT D S Γ .BooleanType (witGuard D w) = .Boolean true`). -/
theorem clausesIT_witness_of_witClauseT_plain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {D : List Data} {S : List Sig} {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)}
    {X : List SmtTerm} {start g f1 f2 φ : Term} {w : WitT}
    (hdef : Step.define start (witnessStart g f1 f2) ∈ r.fresh)
    (hmem : witClauseT D S Γ w ∈ X)
    (hguard : sideT D S Γ .BooleanType (witGuard D w) = .Boolean true)
    (hf1 : __eo_to_smt f1 = sideT D S Γ w.ty w.a)
    (hf2 : __eo_to_smt f2 = sideT D S Γ w.ty w.b)
    (hφsub : substituted r.fresh start φ =
      let T := SmtTerm.UConst (nm w.app.name) (w.app.toDef D).ty
      let args := w.ws.map (gconst D)
      .not (.eq (spine T (sideT D S Γ w.ty w.a :: args)) (spine T (sideT D S Γ w.ty w.b :: args))))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true := by
  refine clausesIT_witness hdef ?_ hs hg hφ hφ'
  unfold witClauseT underGuard at hmem
  rw [hguard, ite_eq_left rfl] at hmem
  rw [hf1, hf2, hφsub]
  exact hmem

/-- `clausesIT` covers a total-function witness `witClauseT D S Γ w ∈ X` when its guard is non-trivial
but derived under `start` by `Derives`. -/
theorem clausesIT_witness_of_witClauseT_guarded {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {D : List Data} {S : List Sig} {Γ : List (Inox.Semantics.Id × Inox.Semantics.Ty)}
    {X : List SmtTerm} {start g f1 f2 φ : Term} {w : WitT}
    (hdef : Step.define start (witnessStart g f1 f2) ∈ r.fresh)
    (hmem : witClauseT D S Γ w ∈ X)
    (hne : sideT D S Γ .BooleanType (witGuard D w) ≠ .Boolean true)
    (hgd : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt start)
      (sideT D S Γ .BooleanType (witGuard D w)))
    (hct : __smtx_typeof (.imp (.not (.eq (sideT D S Γ w.ty w.a) (sideT D S Γ w.ty w.b)))
      (.not (.eq (spine (.UConst (nm w.app.name) (w.app.toDef D).ty)
          (sideT D S Γ w.ty w.a :: w.ws.map (gconst D)))
        (spine (.UConst (nm w.app.name) (w.app.toDef D).ty)
          (sideT D S Γ w.ty w.b :: w.ws.map (gconst D)))))) = .Bool)
    (hf1 : __eo_to_smt f1 = sideT D S Γ w.ty w.a)
    (hf2 : __eo_to_smt f2 = sideT D S Γ w.ty w.b)
    (hφsub : substituted r.fresh start φ =
      let T := SmtTerm.UConst (nm w.app.name) (w.app.toDef D).ty
      let args := w.ws.map (gconst D)
      .not (.eq (spine T (sideT D S Γ w.ty w.a :: args)) (spine T (sideT D S Γ w.ty w.b :: args))))
    (hs : GapSubstOk r.fresh start φ)
    (hg : __smtx_typeof (__eo_to_smt start) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hφ' : __smtx_typeof (substituted r.fresh start φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp start φ) = true := by
  unfold witClauseT underGuard at hmem
  rw [ite_eq_right hne, ite_eq_left hct] at hmem
  have hneq : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt start)
      (.not (.eq (sideT D S Γ w.ty w.a) (sideT D S Γ w.ty w.b))) := by
    rw [← hf1, ← hf2]
    exact .clause (mem_clausesOfIT_one hdef (φ := Inox.Extend.mkEq start (witnessStart g f1 f2)) rfl)
      (.eqL (.andR (.andL .self)) .refl)
  refine clausesIT_of_chain hs hg hφ hφ' ?_
  rw [hφsub]
  exact .clause (mem_clausesOfIT_X hmem) (.imp (.imp .self hneq) hgd)

/-- `clausesIT` covers `(=> b (not fails))` for a witness application in `appOksOf` when
`Step.defineGuarded fails b (Term.Boolean false)` holds in `r.fresh`. -/
theorem clausesIT_witness_appOk_unreachable_guarded {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b fails : Term}
    (hdef : Step.defineGuarded fails b (Term.Boolean false) ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hf : __smtx_typeof (SmtTerm.not (__eo_to_smt fails)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (.Apply (.UOp .not) fails)) = true := by
  have hfalse : __eo_to_smt (Term.Boolean false) = .Boolean false := rfl
  have hcl : SmtTerm.imp (__eo_to_smt b) (.eq (__eo_to_smt fails) (.Boolean false)) ∈
      Inox.Rules.clausesOfIT r Rf typed X := by
    simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq, hfalse] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
        (φ := Inox.Extend.mkImp b (Inox.Extend.mkEq fails (.Boolean false))) rfl
  have hu : unitFact (Inox.Rules.clausesOfIT r Rf typed X)
      (.imp (__eo_to_smt b) (.not (__eo_to_smt fails))) = true :=
    unitFact_of_false hb hf
      (.eqT_L (.impT (.clause hcl) (.base (by simp))) (.notE (v := false) (.base (by simp))))
  have hnot : __eo_to_smt (Term.Apply (.UOp .not) fails) = .not (__eo_to_smt fails) := rfl
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, hnot, hu, Bool.true_or, Bool.or_true]

end Inox.Rules.Coverage
