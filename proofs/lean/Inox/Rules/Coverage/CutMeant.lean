import Inox.Rules.Coverage.LoopCut
import Inox.Rules.Coverage.SemMeant

/-!
# The constants of the steps are given

The check of the intended model asks that the constants of the blockers of a target are those of steps or of base clauses
(`Given`), where a step has the clauses that say what its constant is (`SelfClause`). `ConstsGiven` says so of the steps before the cut of the loops,
and `given_outsideOf` and `selfClause_cutStep` that the cut keeps it. So only the shape of the steps is left of what the steps
have to mean (`PositiveBlocks.lean`).
-/

namespace Inox.Rules.Coverage.CutMeant

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops
  Inox.Rules.Coverage.LoopCut Inox.Rules.Coverage.MeantBlocks Inox.Rules.Coverage.SemMeant

/-- The constant `s` of sort `T` is one that a base clause mentions, or that of a step of `sts` whose clauses mention it. -/
def Given (base : List Term) (sts : List Step) (s : native_String) (T : SmtType) : Prop :=
  (∃ a ∈ base, mentions s T (__eo_to_smt a) = true) ∨ ∃ st ∈ sts, SelfClause st ∧ __eo_to_smt st.const = .UConst s T

/-- The constants of the blockers of the steps `sts`, and of the right-hand sides of their definitions, are given. -/
def ConstsGiven (base : List Term) (sts : List Step) : Prop :=
  (∀ c bs, Step.enables c bs ∈ sts → ∀ b ∈ bs, ∀ s T, mentions s T (__eo_to_smt b) = true → Given base sts s T) ∧
    ∀ c rhs, Step.define c rhs ∈ sts → ∀ s T, mentions s T (__eo_to_smt rhs) = true → Given base sts s T

theorem andParts_mentions : ∀ (n : Nat) (t x : Term), x ∈ andParts n t → ∀ s T,
    mentions s T (__eo_to_smt x) = true → mentions s T (__eo_to_smt t) = true := by
  intro n t x h s T hm
  fun_induction andParts n t with
  | case1 n a b iha ihb =>
    have hb : mentions s T (__eo_to_smt (.Apply (.Apply (.UOp .and) a) b)) =
        (mentions s T (__eo_to_smt a) || mentions s T (__eo_to_smt b)) := rfl
    rw [hb, Bool.or_eq_true]
    exact (List.mem_append.mp h).imp iha ihb
  | case2 => cases h
  | case3 => cases List.mem_singleton.mp h; exact hm

/-- The constants of what the cut leaves of a blocker are given where those of the blocker are. -/
theorem given_outsideOf {base : List Term} {sts : List Step} {names : List native_String} {b : Term}
    (hg : ConstsGiven base sts) (hb : ∀ s T, mentions s T (__eo_to_smt b) = true → Given base sts s T) :
    ∀ s T, mentions s T (__eo_to_smt (outsideOf sts names b)) = true → Given base sts s T := by
  refine outsideOf_spec (P := fun t => ∀ s T, mentions s T (__eo_to_smt t) = true → Given base sts s T)
    (fun _ _ h => by cases h) (fun a b ha hb s T h => ?_)
    (fun x hx _ s T h => hb s T (andParts_mentions _ _ _ hx s T h))
    fun c rhs hst _ x hx _ s T h => hg.2 c rhs hst s T (andParts_mentions _ _ _ hx s T h)
  have h' : (mentions s T (__eo_to_smt a) || mentions s T (__eo_to_smt b)) = true := h
  exact (Bool.or_eq_true_iff.mp h').elim (ha s T) (hb s T)

theorem selfClause_cutStep {calls : Term → Bool} {sts : List Step} {st : Step} (h : SelfClause st) :
    SelfClause (cutStep calls sts st) := by
  cases st with
  | enables c bs =>
    have he : ∃ bs', cutStep calls sts (.enables c bs) = .enables c bs' := by
      unfold cutStep
      dsimp only
      split <;> exact ⟨_, rfl⟩
    obtain ⟨bs', he⟩ := he
    rw [he]
    exact cutStep_blockers he h
  | _ => exact h

end Inox.Rules.Coverage.CutMeant
