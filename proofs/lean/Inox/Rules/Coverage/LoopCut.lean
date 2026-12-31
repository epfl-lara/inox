import Inox.Rules.Coverage.Loops

/-!
# What the cut of loops leaves out

`cutLoops` gives the targets of calls in loops only the conjuncts of their blockers that mention no
constant of a loop (`outsideOf`). `intendedCheck_cut` asks that the steps then mean what the check
asks (`EnablesMeant`), which the check of the weaker blockers can't get from that of the blockers as
they were: the reach from `under b` loses the literals of what is left out.

This module names what Inox leaves out there, as a premise on its rules and not on the checker's
result (`CutFree`): each conjunct that the cut drops from the blocker of a call target is the
constant of a guarded definition of the steps (`defineGuarded x g rhs`), whose guard `g` is one of the
conjuncts that the cut keeps. That is the shape of Inox's `b_free` (`LambdaTemplates.registerFunction`:
`Define(Some(active), isFree, ¬(⋁ start ∧ λ = f))`, under the blocker `active` of the call), the only
kind of dropped conjunct that a run of the certificates finds where the checker cuts. `freeDropsB`
checks it, and the checker only cuts where it holds, so that the suites of certificates tell whether
Inox meets it. `intendedCheck_arranged` takes it as its premise. `enablesMeant_iff` says what
`EnablesMeant` then still asks of the steps: of a cut target of `semTargets`, that its calls come after
what they mention and that the conjuncts that the cut keeps reach them. That reach is not derived
here.
-/

namespace Inox.Rules.Coverage.LoopCut

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops

theorem outsideOf_eq (sts : List Step) (names : List native_String) (b : Term) :
    outsideOf sts names b = match (keptOf sts names b).reverse with
      | [] => .Boolean true
      | t :: ts => ts.foldl (fun b a => Extend.mkAnd a b) t := rfl

theorem mem_parts {sts : List Step} {names : List native_String} {b x : Term} (hx : x ∈ partsOf sts b) :
    x ∈ keptOf sts names b ∨ x ∈ droppedOf sts names b := by
  unfold keptOf droppedOf
  cases h : mentionsAny names x
  · exact .inl (List.mem_filter.mpr ⟨hx, by simp [h]⟩)
  · exact .inr (List.mem_filter.mpr ⟨hx, h⟩)

/-- The dropped conjunct `x` of `b` is a `b_free`: the constant of a guarded definition of `sts`
whose guard the cut keeps. -/
def FreeDrop (sts : List Step) (names : List native_String) (b x : Term) : Prop :=
  ∃ g rhs, Step.defineGuarded x g rhs ∈ sts ∧ g ∈ keptOf sts names b

/-- **The premise on what the cut leaves out**: the conjuncts that `cutLoops calls sts` drops from
the blockers of the targets of calls in loops are all `b_free`s (`FreeDrop`). -/
def CutFree (calls : Term → Bool) (sts : List Step) : Prop :=
  ∀ c bs, Step.enables c bs ∈ sts → (loopTargets calls sts).contains c = true →
    ∀ b ∈ bs, ∀ x ∈ droppedOf sts (loopNames sts) b, FreeDrop sts (loopNames sts) b x

theorem freeDropsB_spec {sts : List Step} {names : List native_String} {b : Term} :
    freeDropsB sts names b = true ↔ ∀ x ∈ droppedOf sts names b, FreeDrop sts names b x := by
  unfold freeDropsB FreeDrop
  simp only [List.all_eq_true, List.any_eq_true]
  refine forall_congr' fun x => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨st, hst, h⟩
    cases st <;> try cases h
    next x' g rhs =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      exact ⟨g, rhs, h.1 ▸ hst, h.2⟩
  · rintro ⟨g, rhs, hst, hg⟩
    exact ⟨_, hst, by simp [hg]⟩

theorem cutFreeB_iff {calls : Term → Bool} {sts : List Step} :
    cutFreeB calls sts = true ↔ CutFree calls sts := by
  unfold cutFreeB CutFree
  simp only [List.all_eq_true]
  constructor
  · intro h c bs hst hc b hb x hx
    have := h _ hst
    simp only [hc, Bool.not_true, Bool.false_or, List.all_eq_true] at this
    exact freeDropsB_spec.mp (this b hb) x hx
  · intro h st hst
    cases st with
    | enables c bs =>
      show (!(loopTargets calls sts).contains c || bs.all (freeDropsB sts (loopNames sts))) = true
      cases hc : (loopTargets calls sts).contains c
      · rfl
      · simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
        exact fun b hb => freeDropsB_spec.mpr (h c bs hst hc b hb)
    | _ => rfl

/-- **The steps as the checker arranges them have an intended model, where it cuts them**, given
that Inox only leaves `b_free`s out there (`CutFree`). -/
theorem intendedCheck_arranged {r : TermSteps} (hi : ∀ st ∈ (firstArranged r).1, Introduces st)
    (hb : ∀ st ∈ (firstArranged r).1, ∀ s, symName st = some s →
      (addClauseNames {} (modelBase r)).contains s = false)
    (hd : (firstArranged r).1.Pairwise fun a b => symName a ≠ symName b)
    (hl : LoopsCut (startsCall r) (firstArranged r).1)
    (hc : loopTargets (startsCall r) (firstArranged r).1 ≠ [])
    (hf : CutFree (startsCall r) (firstArranged r).1)
    (hm : EnablesMeant (withSteps r (cutArranged r (firstArranged r)))) :
    intendedCheck (arranged r) = true := by
  unfold arranged
  dsimp only
  split
  · next h => exact h
  · rw [ite_eq_right (by simpa [cutFreeB_iff.mpr hf] using hc), ite_eq_left (intendedCheck_cut hi hb hd hl hm)]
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
