/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Chains
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The premise of the later blockers that depend on their target

An `Enables` rule `(=> b c)` adds the blocker `b` to the target `c`. The step of `c` has the first
blocker of `c`, and the later ones that don't depend on `c` (`RuleAcc.joined`); a later one that
does, as the blocker of a recursive call or of a matcher that an instance of an axiom meets again,
stays a fact (`RuleAcc.cyclic`). It holds because of what the steps mean, not because of their
clauses alone: a target that means its blockers holds only where one of them does
(`Step.Only`), which `onlyClauses` states as `(=> c (or b ... false))`. In the instance of an axiom
that a matcher `m` guards, a matcher `m'` that it meets has as its only blocker a conjunction of
`m` and of the conditions of the path, so `m'` holds only where `m` does, and the fact `(=> m' m)`
follows by unit propagation through the meaning of `m'`.

`OnlyChained r sts b c` is its premise, once for every target that several blockers enable and for
any blocker: unit propagation over the clauses of the steps `sts` and the clauses that the meanings
of the steps of `r` give makes a term both true and false where `b` is true and `c` false. It has
the premise of the other later blockers (`Chained` over the steps, `onlyChained_of_chained`).

* `clausesIT_enables_of_onlyChained`: `clausesIT` accepts the fact wherever `OnlyChained` holds,
  with steps of `r.fresh`. The meanings are clauses of `clausesOfIT`
  (`onlyClauses_subset_clausesOfIT`), which hold in the intended models (`onlyClauses_sound`).
* `chain_blocker_of_only`: where a target that means its blockers has one blocker, unit
  propagation goes from the target to its blocker, which is how a chain goes back through a
  recursion; `mem_onlyClauses_enables` gives the clause.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- The premise of a later `Enables` fact `(=> b c)`: unit propagation over the clauses of the
steps `sts` and the meanings of the steps of `r` refutes `b` true and `c` false. -/
def OnlyChained (r : TermSteps) (sts : List Step) (b c : Term) : Prop :=
  Chained (stepClauses sts ++ Inox.Rules.onlyClauses r) b c

/-- More steps keep a fact chained. -/
theorem OnlyChained.mono {r : TermSteps} {sts sts' : List Step} {b c : Term} (hs : sts ⊆ sts')
    (h : OnlyChained r sts b c) : OnlyChained r sts' b c := by
  refine Chained.mono (fun x hx => ?_) h
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨st, hst, hφ⟩ := List.mem_flatMap.mp hφ
    exact List.mem_append_left _ (List.mem_map.mpr ⟨φ, List.mem_flatMap.mpr ⟨st, hs hst, hφ⟩, rfl⟩)
  · exact List.mem_append_right _ hx

/-- The premise of the later blockers that don't depend on their target is a case of it. -/
theorem onlyChained_of_chained {r : TermSteps} {sts : List Step} {b c : Term}
    (h : Chained (stepClauses sts) b c) : OnlyChained r sts b c :=
  Chained.mono (fun _ hx => List.mem_append_left _ hx) h

/-- What the meanings of the steps say is among the clauses of `clausesOfIT`. -/
theorem onlyClauses_subset_clausesOfIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} :
    Inox.Rules.onlyClauses r ⊆ Inox.Rules.clausesOfIT r Rf typed X := by
  intro x hx
  unfold Inox.Rules.clausesOfIT
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))

/-- **`clausesIT` accepts a later `Enables` fact under its premise**, of steps of `r.fresh`. -/
theorem clausesIT_enables_of_onlyChained {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {sts : List Step} {b c : Term}
    (hsts : ∀ st ∈ sts, st ∈ r.fresh) (h : OnlyChained r sts b c)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hc : __smtx_typeof (__eo_to_smt c) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (mkImp b c) = true :=
  clausesIT_of_chained (fun _ hx => (List.mem_append.mp hx).elim (stepClauses_subset hsts ·)
    (onlyClauses_subset_clausesOfIT ·)) h hb hc

/-- The meaning of the step of a target `c` that means its blockers `bs`. -/
theorem mem_onlyClauses_enables {r : TermSteps} {c : Term} {bs : List Term}
    (hst : Step.enables c bs ∈ r.fresh) (hsem : Inox.Rules.isCyc (Inox.Rules.semTargets r) c = false)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool)
    (hbs : ∀ b ∈ bs, __smtx_typeof (__eo_to_smt b) = .Bool) :
    SmtTerm.imp (__eo_to_smt c) (Inox.Bridge.orAll (bs.map __eo_to_smt)) ∈
      Inox.Rules.onlyClauses r := by
  unfold Inox.Rules.onlyClauses
  refine List.mem_filterMap.mpr ⟨_, hst, ?_⟩
  simpa [hsem, hc] using hbs

/-- Unit propagation goes from a target that is true to its only blocker, through the meaning of
the target. -/
theorem chain_blocker_of_only {C : List SmtTerm} {S : List Lit} {c b : SmtTerm}
    (hcl : SmtTerm.imp c (Inox.Bridge.orAll [b]) ∈ C) (h : Chain C S (c, true)) :
    Chain C S (b, true) :=
  .orT_false (.impT (.clause hcl) h)

/-- Unit propagation refutes a target that is true where each of its blockers is false. -/
theorem uclash_of_only {C : List SmtTerm} {S : List Lit} {c : SmtTerm} {bs : List SmtTerm}
    (hcl : SmtTerm.imp c (Inox.Bridge.orAll bs) ∈ C) (h : Chain C S (c, true))
    (hbs : ∀ b ∈ bs, Chain C S (b, false)) : UClash C S := by
  have hor : Chain C S (Inox.Bridge.orAll bs, true) := .impT (.clause hcl) h
  clear hcl h
  induction bs with
  | nil => exact Or.inr (Or.inr hor)
  | cons b bs ih =>
    exact ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
      (.orT_R hor (hbs b (List.mem_cons_self ..)))

end Inox.Rules.Coverage
