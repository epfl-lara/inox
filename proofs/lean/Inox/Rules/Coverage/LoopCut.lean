import Inox.Rules.Coverage.Loops

/-!
# What the cut of loops asks

`cutLoops` gives the targets of calls in loops only the conjuncts of their blockers that mention no
constant of a loop (`outsideOf`). `intendedCheck_cut` asks that the steps then mean what the check
asks (`EnablesMeant`), and `intendedCheck_arranged` says so of the steps as the checker arranges them. `enablesMeant_iff` says what
`EnablesMeant` asks of each step, and `PositiveBlocks.lean` proves it from their shape.
-/

namespace Inox.Rules.Coverage.LoopCut

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops

/-- **The steps as the checker arranges them have an intended model, where it cuts them**. -/
theorem intendedCheck_arranged {r : TermSteps} (hi : ∀ st ∈ (firstArranged r).1, Introduces st)
    (hb : ∀ st ∈ (firstArranged r).1, ∀ s, symName st = some s →
      (addClauseNames {} (modelBase (withSteps r (cutArranged r (firstArranged r))))).contains s = false)
    (hd : (firstArranged r).1.Pairwise fun a b => symName a ≠ symName b)
    (hl : LoopsCut (startsCall r) (firstArranged r).1)
    (hc : loopTargets (startsCall r) (firstArranged r).1 ≠ [])
    (hm : EnablesMeant (withSteps r (cutArranged r (firstArranged r)))) :
    intendedCheck (arranged r) = true := by
  unfold arranged
  dsimp only
  split
  · next h => exact h
  · rw [ite_eq_right (by simpa using hc), ite_eq_left (intendedCheck_cut hi hb hd hl hm)]
    exact intendedCheck_cut hi hb hd hl hm

/-- The cut keeps the blockers of a target that has some. -/
theorem cutStep_blockers {calls : Term → Bool} {sts : List Step} {c : Term} {bs bs' : List Term}
    (h : cutStep calls sts (.enables c bs) = .enables c bs') (hn : bs ≠ []) : bs' ≠ [] := by
  unfold cutStep at h
  by_cases hc : (loopTargets calls sts).contains c = true
  · simp only [hc, ite_true] at h
    injection h with _ h
    subst h
    intro he
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hn
    have : outsideOf sts (loopNames sts) b ∈ (bs.map (outsideOf sts (loopNames sts))).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_map_of_mem hb)
    rw [he] at this
    cases this
  · simp only [hc, ite_false, Bool.false_eq_true] at h
    injection h with _ h
    exact h ▸ hn

/-- **What `EnablesMeant` asks of each step**: blockers, and of a target of `semTargets` (as those
that start calls in loops are), that its calls come after what they mention and that the blockers
reach them; of the other targets, that their blockers are about what comes before. -/
theorem enablesMeant_iff {r : TermSteps} :
    EnablesMeant r ↔ ∀ pre c bs post, r.fresh = pre ++ Step.enables c bs :: post → bs ≠ [] ∧
      (isCyc (semTargets r) c = true →
        callsBefore (startCands r) c (modelBase r ++ pre.flatMap Step.clauses) = true ∧
        enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true) ∧
      (isCyc (semTargets r) c = false → termsBefore bs (modelBase r ++ pre.flatMap Step.clauses) = true) := by
  constructor
  · intro h pre c bs post he
    obtain ⟨h1, h2⟩ := h pre _ post he
    simp only [enablesOkB, blockersBefore, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h1 h2
    refine ⟨h1.1, fun hc => ?_, fun hc => ?_⟩
    · rcases h1.2 with h1 | h1
      · rw [hc] at h1; cases h1
      · exact h1
    · rcases h2 with h2 | h2
      · rw [hc] at h2; cases h2
      · exact h2
  · intro h pre st post he
    cases st with
    | enables c bs =>
      obtain ⟨h1, h2, h3⟩ := h pre c bs post he
      simp only [enablesOkB, blockersBefore, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff]
      cases hc : isCyc (semTargets r) c
      · exact ⟨⟨h1, .inl rfl⟩, .inr (h3 hc)⟩
      · exact ⟨⟨h1, .inr (h2 hc)⟩, .inl rfl⟩
    | _ => simp [enablesOkB, blockersBefore]

end Inox.Rules.Coverage.LoopCut
