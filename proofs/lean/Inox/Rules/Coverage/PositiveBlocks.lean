import Inox.Rules.Coverage.CutMeant

/-!
# Steps that depend on each other positively have an intended model

Steps that have no order, such as a matcher whose later blocker starts from an instance that the matcher enables, make
blocks that the check of the intended model reads in their least fixed point. It asks that the steps of
a block are monotone in its constants (`blockMonoB`), which follows from the shape of what the rules give them: the blockers of a
target and the right-hand side of a definition are conjunctions, or disjunctions, of constants and of terms that don't mention
the block (`PosTerm`), and a guard doesn't mention it (`PosStep`). So the check accepts steps in
any order (`intendedCheck_of_positive`), where the steps of each block of several are of this shape. The same holds of the steps with
their loops cut, and of those that the checker arranges (`intendedCheck_arranged_of_positive`): the cut doesn't have to
leave an order.
-/

namespace Inox.Rules.Coverage.PositiveBlocks

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops Inox.Rules.Coverage.LoopCut
  Inox.Rules.Coverage.MeantBlocks Inox.Rules.Coverage.SemMeant Inox.Rules.Coverage.CutMeant

/-- The Boolean constants `cs` occur in the term only as parts of its conjunctions and disjunctions. -/
inductive PosTerm (cs : List native_String) : SmtTerm → Prop
  | const (s : native_String) : PosTerm cs (.UConst s .Bool)
  | apart {t : SmtTerm} (h : noneInConsts cs t = true) : PosTerm cs t
  | and {a b : SmtTerm} (ha : PosTerm cs a) (hb : PosTerm cs b) : PosTerm cs (.and a b)
  | or {a b : SmtTerm} (ha : PosTerm cs a) (hb : PosTerm cs b) : PosTerm cs (.or a b)

theorem noneIn_of {cs : List native_String} {t u : SmtTerm}
    (h : ∀ s, mentions s .Bool u = true → mentions s .Bool t = true) (ht : noneInConsts cs t = true) :
    noneInConsts cs u = true := by
  simp only [noneInConsts, List.all_eq_true, Bool.not_eq_true'] at ht ⊢
  intro s hs
  cases hu : mentions s .Bool u with
  | false => rfl
  | true => exact absurd (ht s hs) (by simp [h s hu])

set_option linter.internalConstructors false in
/-- A term that doesn't mention the constants is monotone in them, and antitone. -/
theorem pos_neg_of_noneIn {cs : List native_String} : ∀ (t : SmtTerm), noneInConsts cs t = true →
    posInConsts cs t = true ∧ negInConsts cs t = true := by
  intro t h
  cases t with
  | UConst s T =>
    constructor
    · unfold posInConsts; split <;> [rfl; exact h]
    · unfold negInConsts; exact h
  | not x =>
    have hx := pos_neg_of_noneIn x (noneIn_of (fun _ hm => by simpa [mentions] using hm) h)
    constructor
    · unfold posInConsts; exact hx.2
    · unfold negInConsts; exact hx.1
  | and x y =>
    have hx := pos_neg_of_noneIn x (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    have hy := pos_neg_of_noneIn y (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    constructor
    · unfold posInConsts; simp only [hx, hy, Bool.and_self]
    · unfold negInConsts; simp only [hx, hy, Bool.and_self]
  | or x y =>
    have hx := pos_neg_of_noneIn x (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    have hy := pos_neg_of_noneIn y (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    constructor
    · unfold posInConsts; simp only [hx, hy, Bool.and_self]
    · unfold negInConsts; simp only [hx, hy, Bool.and_self]
  | imp x y =>
    have hx := pos_neg_of_noneIn x (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    have hy := pos_neg_of_noneIn y (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    constructor
    · unfold posInConsts; simp only [hx, hy, Bool.and_self]
    · unfold negInConsts; simp only [hx, hy, Bool.and_self]
  | eq x y =>
    have hx := pos_neg_of_noneIn x (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    have hy := pos_neg_of_noneIn y (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    constructor
    · unfold posInConsts
      repeat' split
      all_goals first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2 | exact h
    · unfold negInConsts
      repeat' split
      all_goals first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2 | exact h
  | ite c x y =>
    have hc := noneIn_of (u := c) (fun _ hm => by simp [mentions, hm]) h
    have hx := pos_neg_of_noneIn x (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    have hy := pos_neg_of_noneIn y (noneIn_of (fun _ hm => by simp [mentions, hm]) h)
    constructor
    · unfold posInConsts; simp only [hc, hx, hy, ↓reduceIte, Bool.and_self]
    · unfold negInConsts; simp only [hc, hx, hy, ↓reduceIte, Bool.and_self]
  | _ =>
    constructor
    · unfold posInConsts; exact h
    · unfold negInConsts; exact h
termination_by t => sizeOf t

theorem PosTerm.pos {cs : List native_String} {t : SmtTerm} (h : PosTerm cs t) : posInConsts cs t = true := by
  induction h with
  | const s => unfold posInConsts; rfl
  | apart h => exact (pos_neg_of_noneIn _ h).1
  | and _ _ ha hb => unfold posInConsts; rw [ha, hb]; rfl
  | or _ _ ha hb => unfold posInConsts; rw [ha, hb]; rfl

/-- The step introduces a Boolean by what mentions the constants `cs` of its block only positively. -/
inductive PosStep (cs : List native_String) : Step → Prop
  | define {c rhs : Term} (h : PosTerm cs (__eo_to_smt rhs)) : PosStep cs (.define c rhs)
  | defineGuarded {c g rhs : Term} (hg : noneInConsts cs (__eo_to_smt g) = true)
      (h : PosTerm cs (__eo_to_smt rhs)) : PosStep cs (.defineGuarded c g rhs)
  | enables {c : Term} {bs : List Term} (h : ∀ b ∈ bs, PosTerm cs (__eo_to_smt b)) : PosStep cs (.enables c bs)

/-- **Steps whose constants only occur positively are monotone.** -/
theorem PosStep.mono {cs : List native_String} {st : Step} (h : PosStep cs st) (sem : Term → Bool) :
    blockMonoB sem cs st = true := by
  cases h with
  | define h => exact h.pos
  | defineGuarded hg h => exact Bool.and_eq_true_iff.mpr ⟨(pos_neg_of_noneIn _ hg).2, h.pos⟩
  | enables h => exact Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun b hb => (h b hb).pos))

theorem PosTerm.subset {cs cs' : List native_String} (h : ∀ s ∈ cs', s ∈ cs) {t : SmtTerm} (ht : PosTerm cs t) :
    PosTerm cs' t := by
  induction ht with
  | const s => exact .const s
  | apart ht => exact .apart (List.all_eq_true.mpr fun s hs => List.all_eq_true.mp ht s (h s hs))
  | and _ _ ha hb => exact .and ha hb
  | or _ _ ha hb => exact .or ha hb

theorem PosStep.subset {cs cs' : List native_String} (h : ∀ s ∈ cs', s ∈ cs) {st : Step} (ht : PosStep cs st) :
    PosStep cs' st := by
  cases ht with
  | define ht => exact .define (ht.subset h)
  | defineGuarded hg ht => exact .defineGuarded (List.all_eq_true.mpr fun s hs => List.all_eq_true.mp hg s (h s hs)) (ht.subset h)
  | enables ht => exact .enables fun b hb => (ht b hb).subset h

/-- The constant of a positive step that introduces a Boolean. -/
theorem PosStep.cycleConst {cs : List native_String} {st : Step} (h : PosStep cs st) {s : native_String}
    (hc : __eo_to_smt st.const = .UConst s .Bool) : cycleStepConst st = some s := by
  cases h <;> (simp only [Step.const] at hc; simp only [cycleStepConst, hc])

/-- The steps of a block of several introduce Booleans that occur in it only positively. -/
def PosBlock (b : List Step) : Prop :=
  ∀ st ∈ b, (∃ s, __eo_to_smt st.const = .UConst s .Bool) ∧ PosStep (b.filterMap cycleStepConst) st

theorem symName_of_cycleConst {st : Step} {s : native_String} (h : cycleStepConst st = some s) : symName st = some s := by
  unfold cycleStepConst at h
  split at h
  all_goals first
    | contradiction
    | (split at h
       · next hc => cases h; simp [symName, Step.const, hc, asConst]
       · cases h)

theorem length_filterMap {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome = true) →
    (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    rw [List.filterMap_cons_some hb, List.length_cons, List.length_cons,
      length_filterMap fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- A positive block is fresh together. -/
theorem PosBlock.fresh {b : List Step} (h : PosBlock b) (hi : ∀ st ∈ b, Introduces st)
    (hd : b.Pairwise fun a b => symName a ≠ symName b) (sem : Term → Bool) {names : Std.HashSet native_String}
    (hn : ∀ st ∈ b, ∀ s, symName st = some s → names.contains s = false) : blockFreshB sem b names = true := by
  have hc : ∀ st ∈ b, ∃ s, __eo_to_smt st.const = .UConst s .Bool ∧ cycleStepConst st = some s := fun st hst => by
    obtain ⟨⟨s, hs⟩, hp⟩ := h st hst
    exact ⟨s, hs, hp.cycleConst hs⟩
  unfold blockFreshB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨length_filterMap fun st hst => by obtain ⟨s, -, hs⟩ := hc st hst; rw [hs]; rfl, ?_⟩, fun st hst => ?_⟩
  · refine List.Pairwise.filterMap _ ?_ hd
    intro a a' hne s hs s' hs' he
    subst he
    exact hne ((symName_of_cycleConst hs).trans (symName_of_cycleConst hs').symm)
  · obtain ⟨s, hs, hcs⟩ := hc st hst
    obtain ⟨s', T, hs', hu, -⟩ := (hi st hst).const
    rw [hs] at hs'; cases hs'
    rw [hcs]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true]
    exact ⟨⟨⟨hu, hn st hst s (symName_of_cycleConst hcs)⟩, (hi st hst).bool⟩, (h st hst).2.mono sem⟩

/-- The blocks of several steps among `sts` are positive. -/
def BlocksPositive (sts : List Step) : Prop := ∀ b ∈ blocksOf sts, (∀ st, b ≠ [st]) → PosBlock b

/-- **The check of the intended model accepts steps in any order** that introduce distinct constants which the base
clauses don't mention, where those that depend on each other do so positively (`PosBlock`), each target has blockers, and the constants
of the blockers are given. -/
theorem intendedCheck_of_positive {r : TermSteps} (hi : ∀ st ∈ r.fresh, Introduces st)
    (hb : ∀ st ∈ r.fresh, ∀ s, symName st = some s → (addClauseNames {} (modelBase r)).contains s = false)
    (hn : r.fresh.Pairwise fun a b => symName a ≠ symName b)
    (hne : ∀ c bs, Step.enables c bs ∈ r.fresh → bs ≠ [])
    (hg : ∀ c bs, Step.enables c bs ∈ r.fresh → ∀ b ∈ bs, ∀ s T, mentions s T (__eo_to_smt b) = true →
      Given (modelBase r) r.fresh s T)
    (hp : BlocksPositive r.fresh) : intendedCheck r = true := by
  refine intendedCheck_of_fresh hn (hn.imp_of_mem fun {a b} ha _ hab c bs c' bs' hac hbc hcc => ?_) hne
    fun pre b post he => ?_
  · subst hac; subst hbc
    exact hab (by simp only [symName, Step.const, hcc])
  have hfl : r.fresh = pre.flatten ++ (b ++ post.flatten) := by
    rw [← flatten_blocksOf r.fresh, he, List.flatten_append, List.flatten_cons]
  have hmem : ∀ st ∈ b, st ∈ r.fresh := fun st hst => hfl ▸ List.mem_append_right _ (List.mem_append_left _ hst)
  have hap := blocksOf_apart r.fresh
  rw [he] at hap
  obtain ⟨-, hap2, hap1⟩ := List.pairwise_append.mp hap
  have hnames : ∀ st ∈ b, ∀ s, symName st = some s →
      (addClauseNames (addClauseNames {} (modelBase r)) (pre.flatten.flatMap Step.clauses)).contains s = false := by
    intro st hst s hs
    rw [Inox.contains_addClauseNames, hb st (hmem st hst) s hs, Bool.false_or, Bool.eq_false_iff]
    intro h
    obtain ⟨cl, hcl, hm⟩ := List.any_eq_true.mp h
    obtain ⟨st0, h0, hcl⟩ := List.mem_flatMap.mp hcl
    obtain ⟨b0, hb0, h0⟩ := List.mem_flatten.mp h0
    exact hap1 b0 hb0 b List.mem_cons_self st0 h0 st hst s hs ⟨cl, hcl, hm⟩
  by_cases hs : ∃ st, b = [st]
  swap
  · have hs' : ∀ st, b ≠ [st] := fun st h => hs ⟨st, h⟩
    refine .inr ⟨hs', (hp b (he ▸ List.mem_append_right _ List.mem_cons_self) hs').fresh
      (fun st hst => hi st (hmem st hst)) ?_ _ hnames⟩
    rw [hfl] at hn
    exact (List.pairwise_append.mp (List.pairwise_append.mp hn).2.1).1
  obtain ⟨st, rfl⟩ := hs
  have hin := hmem st List.mem_cons_self
  refine .inl ⟨st, rfl, (hi st hin).freshB (hnames st List.mem_cons_self), ?_⟩
  cases st with
  | enables c bs =>
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    unfold termsBefore
    rw [List.all_eq_true]
    intro b hbs
    refine ConstsBefore.mentioned (base := modelBase r) (pre := pre.flatten) fun p hp' => ?_
    have hm : mentions p.1 p.2 (__eo_to_smt b) = true := by
      let _ : FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
      exact ((mem_addConsts [] p.1 p.2 _).1 hp').resolve_left List.not_mem_nil
    refine (hg c bs hin b hbs _ _ hm).imp_right fun ⟨st', hst', hsc, hc⟩ => ?_
    have hmn : Mentions (Step.enables c bs) p.1 := ⟨mkImp b c, List.mem_map_of_mem hbs, by
      simp only [eo_to_smt_mkImp, mentionsName, mentionsName_of_mentions hm, Bool.true_or]⟩
    have hsn : symName st' = some p.1 := by simp [symName, hc, asConst]
    rw [hfl] at hst'
    rcases List.mem_append.mp hst' with h | h
    · exact ⟨st', h, hsc, hc⟩
    exfalso
    rcases List.mem_append.mp h with h | h
    · cases List.mem_singleton.mp h
      obtain ⟨s, T, hc', -, hparts⟩ := (hi _ hin).const
      rw [hc] at hc'
      cases hc'
      rw [hparts b hbs] at hm
      cases hm
    · obtain ⟨b1, hb1, h1⟩ := List.mem_flatten.mp h
      exact (List.pairwise_cons.mp hap2).1 b1 hb1 _ (List.mem_singleton_self _) st' h1 _ hsn hmn
  | _ => rfl

/-- `orderCycles` keeps the steps. -/
theorem orderCycles_perm (sts : List Step) : (orderCycles sts).Perm sts := by
  have h := (orderSteps_spec sts).1
  unfold orderSteps at h
  unfold orderCycles
  dsimp only
  split
  · exact h
  · refine ((List.Perm.refl _).append (componentOrder_perm _)).trans ?_
    rw [List.take_append_drop]
    exact h

/-- What the rules give a step to introduce: constants that no base clause mentions, each by one step, and blockers
for each target, whose constants are given. -/
structure StepsGiven (base : List Term) (sts : List Step) : Prop where
  introduces : ∀ st ∈ sts, Introduces st
  new : ∀ st ∈ sts, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false
  once : sts.Pairwise fun a b => symName a ≠ symName b
  blocked : ∀ c bs, Step.enables c bs ∈ sts → bs ≠ []
  given : ConstsGiven base sts

/-- **The check of the intended model accepts the steps with their loops cut**, whatever still depends on each other
then, where it does so positively. -/
theorem intendedCheck_cut_of_positive {r : TermSteps} {q : List Step × List Term}
    (h : StepsGiven (modelBase (withSteps r (cutArranged r q))) q.1)
    (hp : BlocksPositive (orderCycles (cutLoops (startsCall r) q.1).1)) :
    intendedCheck (withSteps r (cutArranged r q)) = true := by
  have hi' := introduces_cutLoops (calls := startsCall r) h.once h.introduces
  have hperm : (withSteps r (cutArranged r q)).fresh.Perm (cutLoops (startsCall r) q.1).1 := orderCycles_perm _
  have hm : ∀ st, st ∈ (withSteps r (cutArranged r q)).fresh ↔ ∃ st' ∈ q.1, cutStep (startsCall r) q.1 st' = st := by
    intro st
    rw [hperm.mem_iff, cutLoops_eq, List.mem_map]
  have key : ∀ s T, Given (modelBase (withSteps r (cutArranged r q))) q.1 s T →
      Given (modelBase (withSteps r (cutArranged r q))) (withSteps r (cutArranged r q)).fresh s T :=
    fun s T h => h.imp_right fun ⟨st, hst, hs, hc⟩ =>
      ⟨_, (hm _).2 ⟨st, hst, rfl⟩, selfClause_cutStep hs, by rw [cutStep_const]; exact hc⟩
  have henables : ∀ c bs, Step.enables c bs ∈ (withSteps r (cutArranged r q)).fresh →
      bs ≠ [] ∧ ∀ b ∈ bs, ∀ s T, mentions s T (__eo_to_smt b) = true →
        Given (modelBase (withSteps r (cutArranged r q))) (withSteps r (cutArranged r q)).fresh s T := by
    intro c bs hin
    obtain ⟨st, hst, hcut⟩ := (hm _).1 hin
    cases st with
    | enables c0 bs0 =>
      have hn := h.blocked _ _ hst
      have hc0 : c0 = c := by
        have := cutStep_const (startsCall r) q.1 (.enables c0 bs0)
        rw [hcut] at this
        exact this.symm
      subst hc0
      refine ⟨cutStep_blockers hcut hn, fun b hb s T hmb => key _ _ ?_⟩
      unfold cutStep at hcut
      dsimp only at hcut
      split at hcut
      · injection hcut with _ e
        subst e
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hb)
        exact given_outsideOf h.given (h.given.1 _ _ hst _ hb0) _ _ hmb
      · injection hcut with _ e
        subst e
        exact h.given.1 _ _ hst _ hb _ _ hmb
    | _ => cases hcut
  refine intendedCheck_of_positive (fun st hst => hi' st (hperm.mem_iff.mp hst)) (fun st hst s hs => ?_)
    (hperm.symm.pairwise (symName_ne_cutLoops h.once) fun h => h.symm) (fun c bs hin => (henables c bs hin).1)
    (fun c bs hin => (henables c bs hin).2) hp
  obtain ⟨st', hst', rfl⟩ := (hm st).1 hst
  rw [symName_cutStep] at hs
  exact h.new st' hst' s hs

/-- **The steps as the checker arranges them have an intended model**, where the blocks that they have as they are, or
once their loops are cut, are positive. -/
theorem intendedCheck_arranged_of_positive {r : TermSteps}
    (h : (StepsGiven (modelBase (withSteps r (firstArranged r))) (firstArranged r).1 ∧ BlocksPositive (firstArranged r).1) ∨
      (loopTargets (startsCall r) (firstArranged r).1 ≠ [] ∧
        StepsGiven (modelBase (withSteps r (cutArranged r (firstArranged r)))) (firstArranged r).1 ∧
        BlocksPositive (orderCycles (cutLoops (startsCall r) (firstArranged r).1).1))) :
    intendedCheck (arranged r) = true := by
  unfold arranged
  dsimp only
  split
  · next h1 => exact h1
  · next h1 =>
    rcases h with ⟨h, hp⟩ | ⟨hc, h, hp⟩
    · exact absurd (intendedCheck_of_positive (r := withSteps r (firstArranged r)) h.introduces h.new h.once h.blocked
        h.given.1 hp) h1
    · have h2 := intendedCheck_cut_of_positive h hp
      rw [ite_eq_right (by simpa using hc), ite_eq_left h2]
      exact h2

end Inox.Rules.Coverage.PositiveBlocks
