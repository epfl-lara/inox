import Inox.Rules.Coverage.LoopCut
import Inox.Rules.Enables

/-!
# The check of the intended model, block by block

`intendedCheck_of_ordered` covers steps that have an order, so that each block is one step. Where
the targets that don't mean their calls have later blockers too, as `arrangement` gives them, the
steps of a target and of its blockers depend on each other and make blocks of several steps, which
the check reads in their least fixed point (`extend_sat_block`) where they are monotone in the
block's constants (`blockMonoB`).

`BlocksMeant r` says what the check asks of each block of `r`, in the order of `blocksOf`: a block of
one step is fresh after the blocks before it and its `Enables` step means what the check asks
(as `EnablesMeant` says of a step), and a block of several steps is fresh together (`BlockFresh`,
`blockMonoB` included) and each of its `Enables` steps means what the check asks, with the block
done. `intendedCheck_of_blocks` proves that the check accepts it, given distinct targets.
`BlocksMeant` is then the premise on what the rules make of their blocks, and `RuleChecker` counts
the blocks of the rules that aren't monotone (`MONO` lines of the chains report).
-/

namespace Inox.Rules.Coverage.MeantBlocks

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops

/-- What the check asks of the block `b` after the steps `done` and the clauses `assums`, of which
`names` are the names. -/
def BlockMeant (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (names : Std.HashSet native_String) (done : List Step) (assums : List Term) (b : List Step) : Prop :=
  (∃ st, b = [st] ∧ freshB st names = true ∧ enablesOkB s p0 cands cyc done assums st = true ∧
      blockersBefore cyc assums st = true) ∨
    (blockFreshB (isCyc cyc) b names = true ∧ ∀ st ∈ b, enablesOkB s p0 cands cyc (done ++ b) assums st = true)

theorem blocksOkB_of {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm} :
    ∀ (blocks : List (List Step)) (names : Std.HashSet native_String) (done : List Step) (assums : List Term),
      (∀ pre b post, blocks = pre ++ b :: post →
        BlockMeant s p0 cands cyc (addClauseNames names (pre.flatten.flatMap Step.clauses)) (done ++ pre.flatten)
          (assums ++ pre.flatten.flatMap Step.clauses) b) →
      blocksOkB s p0 cands cyc names done assums blocks = true
  | [], _, _, _, _ => rfl
  | b :: bs, names, done, assums, h => by
    have hb := h [] b bs rfl
    simp only [List.flatten_nil, List.flatMap_nil, List.append_nil] at hb
    have hn : addClauseNames names [] = names := rfl
    rw [hn] at hb
    unfold blocksOkB
    rw [Bool.and_eq_true]
    refine ⟨?_, blocksOkB_of bs _ _ _ fun pre b' post he => ?_⟩
    · rcases hb with ⟨st, rfl, h1, h2, h3⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, h3, Bool.and_self, Bool.true_or]
      · rw [Bool.or_eq_true]
        exact .inr (by rw [Bool.and_eq_true, List.all_eq_true]; exact ⟨h1, h2⟩)
    · have := h (b :: pre) b' post (by rw [he]; rfl)
      simpa only [List.flatten_cons, List.flatMap_append, addClauseNames, List.foldl_append,
        List.append_assoc] using this

/-- What the check asks of each block of `r`. -/
def BlocksMeant (r : TermSteps) : Prop :=
  ∀ pre b post, blocksOf r.fresh = pre ++ b :: post →
    BlockMeant (condSrcOf r) (pathsOf r) (startCands r) (semTargets r)
      (addClauseNames (addClauseNames {} (modelBase r)) (pre.flatten.flatMap Step.clauses)) pre.flatten
      (modelBase r ++ pre.flatten.flatMap Step.clauses) b

/-- **The check of the intended model accepts steps block by block**, where each block is fresh
after those before it, monotone in its constants if it has several steps, and its `Enables` steps
mean what the check asks. -/
theorem intendedCheck_of_blocks {r : TermSteps} (hd : r.fresh.Pairwise fun a b => symName a ≠ symName b)
    (hm : BlocksMeant r) : intendedCheck r = true := by
  unfold intendedCheck
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨targets_nodup hd, blocksOkB_of _ _ [] (modelBase r) fun pre b post he => by
    simpa only [List.nil_append] using hm pre b post he⟩

/-! ## The `Enables` steps after what they mention

Of what `EnablesMeant` asks, that the blockers of a target that doesn't mean its calls are about what
comes before (`blockersBefore`), and that the calls of one that does are (`callsBefore`), follow from
the order of the steps: each constant there is mentioned by the base clauses, or is the constant of a
step before, whose clauses mention it (`SelfClause`). Only the reach of the calls from the
blockers (`enablesSemBP`) is left as what the check computes. -/

/-- The clauses of `st` mention its constant: it is a definition, a root, a hypothesis, or an
`Enables` step with blockers. -/
def SelfClause : Step → Prop
  | .define .. | .defineGuarded .. | .defineGuardedR .. | .root _ | .hypothesis .. => True
  | .enables _ bs => bs ≠ []
  | _ => False

theorem selfClause_mentions {st : Step} (h : SelfClause st) {s : native_String} {T : SmtType}
    (hc : __eo_to_smt st.const = .UConst s T) : ∃ cl ∈ st.clauses, mentions s T (__eo_to_smt cl) = true := by
  have hm : mentions s T (__eo_to_smt st.const) = true := by rw [hc]; simp [mentions]
  cases st with
  | define c rhs => exact ⟨_, List.mem_singleton_self _, by simp [Step.const] at hm; simp [eo_to_smt_mkEq, mentions, hm]⟩
  | defineGuarded c g rhs => exact ⟨_, List.mem_singleton_self _, by simp [Step.const] at hm; simp [eo_to_smt_mkImp, eo_to_smt_mkEq, mentions, hm]⟩
  | defineGuardedR c g rhs => exact ⟨_, List.mem_singleton_self _, by simp [Step.const] at hm; simp [eo_to_smt_mkImp, eo_to_smt_mkEq, mentions, hm]⟩
  | root c => exact ⟨_, List.mem_singleton_self _, by simpa [Step.const] using hm⟩
  | hypothesis c a f => exact ⟨_, List.mem_singleton_self _, by simp [Step.const] at hm; simp [eo_to_smt_mkImp, eo_to_smt_mkAnd, mentions, hm]⟩
  | enables c bs =>
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_, List.mem_map_of_mem hb, by simp [Step.const] at hm; simp [eo_to_smt_mkImp, mentions, hm]⟩
  | _ => cases h

/-- Each constant of `u` is mentioned by the clauses `base`, or is the constant of a step of `pre`
whose clauses mention it. -/
def ConstsBefore (base : List Term) (pre : List Step) (u : SmtTerm) : Prop :=
  ∀ p ∈ addConsts [] u, (∃ a ∈ base, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
    ∃ st ∈ pre, SelfClause st ∧ __eo_to_smt st.const = .UConst p.1 p.2

theorem ConstsBefore.mentioned {base : List Term} {pre : List Step} {u : SmtTerm}
    (h : ConstsBefore base pre u) :
    (addConsts [] u).all (fun p => (base ++ pre.flatMap Step.clauses).any fun a =>
      mentions p.1 p.2 (__eo_to_smt a)) = true := by
  rw [List.all_eq_true]
  intro p hp
  rw [List.any_eq_true]
  rcases h p hp with ⟨a, ha, hm⟩ | ⟨st, hst, hs, hc⟩
  · exact ⟨a, List.mem_append_left _ ha, hm⟩
  · obtain ⟨cl, hcl, hm⟩ := selfClause_mentions hs hc
    exact ⟨cl, List.mem_append_right _ (List.mem_flatMap.mpr ⟨st, hst, hcl⟩), hm⟩

/-- **What `EnablesMeant` asks, but the reach of the calls**: where the blockers of the targets
that don't mean their calls, and the calls of those that do, are about what comes before, it is that
each target has blockers and that the blockers of those that mean their calls reach them. -/
theorem enablesMeant_of_before {r : TermSteps}
    (h : ∀ pre c bs post, r.fresh = pre ++ Step.enables c bs :: post → bs ≠ [] ∧
      (isCyc (semTargets r) c = true →
        (∀ q ∈ startCands r, q.1 = __eo_to_smt c → ConstsBefore (modelBase r) pre q.2) ∧
        enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true) ∧
      (isCyc (semTargets r) c = false → ∀ b ∈ bs, ConstsBefore (modelBase r) pre (__eo_to_smt b))) :
    EnablesMeant r := by
  rw [LoopCut.enablesMeant_iff]
  intro pre c bs post he
  obtain ⟨h1, h2, h3⟩ := h pre c bs post he
  refine ⟨h1, fun hc => ⟨?_, (h2 hc).2⟩, fun hc => ?_⟩
  · unfold callsBefore
    rw [List.all_eq_true]
    intro q hq
    by_cases hq1 : q.1 = __eo_to_smt c
    · simp only [hq1, decide_true, Bool.not_true, Bool.false_or]
      exact ((h2 hc).1 q hq hq1).mentioned
    · simp [hq1]
  · unfold termsBefore
    rw [List.all_eq_true]
    exact fun b hb => (h3 hc b hb).mentioned

/-- **The blockers of steps in order are about what comes before**: where the steps are apart in
turn (`Apart`, as the order of `orderSteps` gives them) and each constant of the blockers of an
`Enables` step is mentioned by the base clauses or is the constant of one of the steps whose clauses
mention it, it is one of a step before (`ConstsBefore`): not the step itself, whose blockers don't
mention its constant (`Introduces`), nor one after it, which it would mention. -/
theorem constsBefore_of_apart {base : List Term} {pre post : List Step} {c : Term} {bs : List Term}
    (ho : (pre ++ Step.enables c bs :: post).Pairwise Apart) (hi : Introduces (Step.enables c bs))
    (hcl : ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b), (∃ a ∈ base, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
      ∃ st' ∈ pre ++ Step.enables c bs :: post, SelfClause st' ∧ __eo_to_smt st'.const = .UConst p.1 p.2) :
    ∀ b ∈ bs, ConstsBefore base pre (__eo_to_smt b) := by
  intro b hb p hp
  have hm : mentions p.1 p.2 (__eo_to_smt b) = true := by
    -- `mem_addConsts` is stated with the codes of function values, which it doesn't use
    let _ : FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
    rcases (Inox.Rules.mem_addConsts [] p.1 p.2 _).mp hp with h | h
    · cases h
    · exact h
  rcases hcl b hb p hp with h | ⟨st', hst', hs, hc⟩
  · exact .inl h
  · rcases List.mem_append.mp hst' with hpre | hrest
    · exact .inr ⟨st', hpre, hs, hc⟩
    · exfalso
      rcases List.mem_cons.mp hrest with rfl | hpost
      · obtain ⟨s, T, hc', -, hparts⟩ := hi.const
        rw [hc] at hc'
        cases hc'
        rw [hparts b hb] at hm
        cases hm
      · have hap := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 st' hpost
        refine hap p.1 (by simp [symName, hc, asConst]) ⟨Extend.mkImp b c, List.mem_map_of_mem hb, ?_⟩
        simp only [eo_to_smt_mkImp, mentionsName, mentionsName_of_mentions hm, Bool.true_or]

/-- **`EnablesMeant` of steps in order**: where the steps are apart in turn, each `Enables` step
introduces its target, and each constant of its blockers is mentioned by the base clauses or is the
constant of a step whose clauses mention it, `EnablesMeant` asks only that each target has blockers,
and of a target that means its calls, that they come after what they mention and that its blockers
reach them. -/
theorem enablesMeant_of_apart {r : TermSteps} (ho : r.fresh.Pairwise Apart)
    (h : ∀ pre c bs post, r.fresh = pre ++ Step.enables c bs :: post → bs ≠ [] ∧ Introduces (Step.enables c bs) ∧
      (∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b), (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, SelfClause st' ∧ __eo_to_smt st'.const = .UConst p.1 p.2) ∧
      (isCyc (semTargets r) c = true →
        (∀ q ∈ startCands r, q.1 = __eo_to_smt c → ConstsBefore (modelBase r) pre q.2) ∧
        enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true)) :
    EnablesMeant r :=
  enablesMeant_of_before fun pre c bs post he =>
    let ⟨h1, hi, hcl, hs⟩ := h pre c bs post he
    ⟨h1, hs, fun _ => constsBefore_of_apart (he ▸ ho) hi (he ▸ hcl)⟩

end Inox.Rules.Coverage.MeantBlocks
