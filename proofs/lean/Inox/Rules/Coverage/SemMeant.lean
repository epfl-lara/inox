import Inox.Rules.Coverage.BlocksMeant
import Inox.Rules.BlockerConsts

/-!
# The targets that mean their calls, in steps that have an order

A target of `semTargets` means that its calls give values. The check chose it because what the calls mention
comes before its block and because its blockers reach them, and this still holds given the targets that it
chose later (`semTargetsP_meant`, for blocks of any steps). The other targets mean their blockers, which are of
the steps before them where the steps have an order. So `EnablesMeant` of steps that are apart in turn follows
from their shape (`enablesMeant_of_ordered`): that each target has blockers (`Read.blockers`) and that the
constants of the blockers come before them. For steps in any order, the check of the intended model asks only that each
block is fresh (`blocksMeant_of_fresh`, `intendedCheck_of_fresh`).
-/

namespace Inox.Rules.Coverage.SemMeant

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced
  Inox.Rules.Coverage.Loops Inox.Rules.Coverage.MeantBlocks

/-- The targets of two `Enables` steps differ. -/
def TargetsApart (a b : Step) : Prop :=
  ∀ c bs c' bs', a = .enables c bs → b = .enables c' bs' → __eo_to_smt c ≠ __eo_to_smt c'

theorem eq_of_target {l : List Step} {c c' : Term} {bs bs' : List Term} (h : l.Pairwise TargetsApart)
    (h1 : Step.enables c bs ∈ l) (h2 : Step.enables c' bs' ∈ l) (he : __eo_to_smt c = __eo_to_smt c') :
    c = c' ∧ bs = bs' := by
  induction h with
  | nil => cases h1
  | cons ha _ ih =>
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · have := h1'.trans h2'.symm
      cases this
      exact ⟨rfl, rfl⟩
    · exact absurd he (ha _ h2' _ _ _ _ h1'.symm rfl)
    · exact absurd he.symm (ha _ h1' _ _ _ _ h2'.symm rfl)
    · exact ih h1' h2'

theorem flatten_map_single (l : List Step) : (l.map ([·])).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

/-- The check of the meaning of a target asks of `cyc` only which targets of the steps before it are of it. -/
theorem enablesSemBP_congr {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)} {cyc cyc' : List SmtTerm}
    {done : List Step} (h : ∀ c bs, Step.enables c bs ∈ done → isCyc cyc c = isCyc cyc' c) (c : Term) (bs : List Term) :
    enablesSemBP s p0 cands cyc done c bs = enablesSemBP s p0 cands cyc' done c bs := by
  have h1 : doneEnab cyc done = doneEnab cyc' done := by
    unfold doneEnab
    refine List.filterMap_congr fun st hst => ?_
    cases st with
    | enables c bs => simp only [h c bs hst]
    | _ => rfl
  have h2 : doneTargets cyc done = doneTargets cyc' done := by
    unfold doneTargets
    refine List.filterMap_congr fun st hst => ?_
    cases st with
    | enables c bs => simp only [h c bs hst]
    | _ => rfl
  unfold enablesSemBP pathsSemP candsOf
  rw [h1, h2]

/-- The targets that `semOfBlock` keeps are some of those given, and the blockers of each reach its calls, given
the others. -/
theorem semOfBlock_spec {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)} {done : List Step}
    {cyc : List SmtTerm} : ∀ (n : Nat) (new : List (Term × List Term)), ∀ q ∈ semOfBlock s p0 cands done cyc n new,
      q ∈ new ∧ enablesSemBP s p0 cands
        (cyc ++ (semOfBlock s p0 cands done cyc n new).map fun q => __eo_to_smt q.1) done q.1 q.2 = true
  | 0, _, _, h => nomatch h
  | n + 1, new, q, h => by
    rw [semOfBlock] at h ⊢
    split at h
    · rename_i he
      rw [ite_eq_left he]
      have hl := List.filter_eq_self.mp (List.filter_sublist.eq_of_length (eq_of_beq he))
      exact ⟨h, hl q h⟩
    · rename_i he
      rw [ite_eq_right he]
      have ⟨h1, h2⟩ := semOfBlock_spec n _ q h
      exact ⟨(List.mem_filter.mp h1).1, h2⟩

theorem mem_startsOfBlock {cands : List (SmtTerm × SmtTerm)} {late : Std.HashSet SmtTerm} {assums : List Term}
    {b : List Step} {q : Term × List Term} (h : q ∈ startsOfBlock cands late assums b) :
    Step.enables q.1 q.2 ∈ b ∧ callsBefore cands q.1 assums = true := by
  unfold startsOfBlock at h
  obtain ⟨st, hst, h⟩ := List.mem_filterMap.mp h
  cases st with
  | enables c bs =>
    dsimp only at h
    rw [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.and_eq_true, Option.some.injEq] at h
    obtain ⟨hc, rfl⟩ := h
    exact ⟨hst, hc.2.2⟩
  | _ => cases h

/-- The targets of `semTargetsP` are those of `cyc` and targets of the blocks. -/
theorem mem_semTargetsP {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)}
    {late : Std.HashSet SmtTerm} :
    ∀ {l : List (List Step)} {cyc : List SmtTerm} {done : List Step} {assums : List Term} {x : SmtTerm},
      (x ∈ cyc → x ∈ semTargetsP s p0 cands late cyc done assums l) ∧
      (x ∈ semTargetsP s p0 cands late cyc done assums l →
        x ∈ cyc ∨ ∃ c bs, Step.enables c bs ∈ l.flatten ∧ x = __eo_to_smt c)
  | [], _, _, _, _ => ⟨id, Or.inl⟩
  | b :: l, cyc, done, assums, x => by
    rw [semTargetsP]
    refine ⟨fun h => mem_semTargetsP.1 (List.mem_append_left _ h), fun h => ?_⟩
    rw [List.flatten_cons]
    rcases mem_semTargetsP.2 h with h | ⟨c, bs, hm, he⟩
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · obtain ⟨q, hq, he⟩ := List.mem_map.mp h
        exact Or.inr ⟨q.1, q.2, List.mem_append_left _ (mem_startsOfBlock (semOfBlock_spec _ _ q hq).1).1, he.symm⟩
    · exact Or.inr ⟨c, bs, List.mem_append_right _ hm, he⟩

/-- **The targets of `semTargetsP` mean their calls**: what these calls mention comes before the block of the target,
and its blockers reach them, given all these targets. -/
theorem semTargetsP_meant {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)}
    {late : Std.HashSet SmtTerm} :
    ∀ {l : List (List Step)} {cyc : List SmtTerm} {done : List Step} {assums : List Term},
      (done ++ l.flatten).Pairwise TargetsApart →
      (∀ x ∈ cyc, ∃ c bs, Step.enables c bs ∈ done ∧ x = __eo_to_smt c) →
      ∀ {pre b post c bs}, l = pre ++ b :: post → Step.enables c bs ∈ b →
        isCyc (semTargetsP s p0 cands late cyc done assums l) c = true →
        callsBefore cands c (assums ++ pre.flatten.flatMap Step.clauses) = true ∧
        enablesSemBP s p0 cands (semTargetsP s p0 cands late cyc done assums l) (stepsAt (done ++ pre.flatten) b) c bs
          = true
  | [], _, _, _, _, _, pre, _, _, _, _, he, _, _ => by cases pre <;> cases he
  | b :: l, cyc, done, assums, hd, hy, pre, b', post, c, bs, he, hm, hc => by
    rw [semTargetsP] at hc ⊢
    have hd' : ((done ++ b) ++ l.flatten).Pairwise TargetsApart := by
      rw [List.append_assoc, ← List.flatten_cons]
      exact hd
    cases pre with
    | cons b0 pre =>
      cases he
      have hy' : ∀ x ∈ cyc ++ (semOfBlock s p0 cands (stepsAt done b) cyc
          ((startsOfBlock cands late assums b).length + 1) (startsOfBlock cands late assums b)).map
            (fun q => __eo_to_smt q.1), ∃ c bs, Step.enables c bs ∈ done ++ b ∧ x = __eo_to_smt c := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨c, bs, h1, h2⟩ := hy x hx
          exact ⟨c, bs, List.mem_append_left _ h1, h2⟩
        · obtain ⟨q, hq, he⟩ := List.mem_map.mp hx
          exact ⟨q.1, q.2, List.mem_append_right _ (mem_startsOfBlock (semOfBlock_spec _ _ q hq).1).1, he.symm⟩
      have := semTargetsP_meant hd' hy' rfl hm hc
      rw [List.flatten_cons, List.flatMap_append, ← List.append_assoc, ← List.append_assoc]
      exact this
    | nil =>
      cases he
      simp only [List.flatten_nil, List.flatMap_nil, List.append_nil]
      have hpost : ∀ d ds, Step.enables d ds ∈ done ++ b → ∀ d' ds', Step.enables d' ds' ∈ l.flatten →
          __eo_to_smt d ≠ __eo_to_smt d' := fun d ds h1 d' ds' h2 =>
        (List.pairwise_append.mp hd').2.2 _ h1 _ h2 _ _ _ _ rfl rfl
      have hcyc : ∀ d ds, Step.enables d ds ∈ done ++ b →
          isCyc (cyc ++ (semOfBlock s p0 cands (stepsAt done b) cyc ((startsOfBlock cands late assums b).length + 1)
            (startsOfBlock cands late assums b)).map fun q => __eo_to_smt q.1) d =
          isCyc (semTargetsP s p0 cands late (cyc ++ (semOfBlock s p0 cands (stepsAt done b) cyc
            ((startsOfBlock cands late assums b).length + 1) (startsOfBlock cands late assums b)).map
              fun q => __eo_to_smt q.1) (done ++ b) (assums ++ b.flatMap Step.clauses) l) d := by
        intro d ds hds
        rw [Bool.eq_iff_iff]
        simp only [isCyc, List.contains_iff_mem]
        refine ⟨mem_semTargetsP.1, fun h => ?_⟩
        rcases mem_semTargetsP.2 h with h | ⟨d', ds', h1, h2⟩
        · exact h
        · exact absurd h2 (hpost d ds hds d' ds' h1)
      have hmb := List.mem_append_right done hm
      rw [← hcyc c bs hmb] at hc
      simp only [isCyc, List.contains_iff_mem] at hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨d, ds, h1, h2⟩ := hy _ hc
        rw [List.flatten_cons] at hd
        exact absurd h2.symm ((List.pairwise_append.mp hd).2.2 _ h1 _ (List.mem_append_left _ hm) _ _ _ _ rfl rfl)
      · obtain ⟨q, hq, he⟩ := List.mem_map.mp hc
        obtain ⟨h1, h2⟩ := semOfBlock_spec _ _ q hq
        obtain ⟨h1, h3⟩ := mem_startsOfBlock h1
        have hq' : q = (c, bs) := by
          have hb := (List.pairwise_append.mp (List.pairwise_append.mp hd').1).2.1
          obtain ⟨h4, h5⟩ := eq_of_target hb h1 hm he
          exact Prod.ext h4 h5
        subst hq'
        refine ⟨h3, ?_⟩
        rw [← h2]
        refine (enablesSemBP_congr (fun d ds hds => hcyc d ds ?_) c bs).symm
        unfold stepsAt at hds
        split at hds
        · exact List.mem_append_left _ hds
        · exact hds

/-- The check of the `Enables` steps of a block of `r`, whatever the order of its steps: those whose targets mean their
calls do so (`semTargetsP_meant`), and the others only need blockers. -/
theorem enablesOkB_of_blocks {r : TermSteps} (hd : r.fresh.Pairwise TargetsApart)
    (hne : ∀ c bs, Step.enables c bs ∈ r.fresh → bs ≠ []) {pre : List (List Step)} {b : List Step} {post : List (List Step)}
    (he : blocksOf r.fresh = pre ++ b :: post) {st : Step} (hst : st ∈ b) :
    enablesOkB (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) (stepsAt pre.flatten b)
      (modelBase r ++ pre.flatten.flatMap Step.clauses) st = true := by
  cases st with
  | enables c bs =>
    have hf : (blocksOf r.fresh).flatten = r.fresh := flatten_blocksOf _
    have hm : Step.enables c bs ∈ r.fresh := by
      rw [← hf, he, List.flatten_append, List.flatten_cons]
      exact List.mem_append_right _ (List.mem_append_left _ hst)
    simp only [enablesOkB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    refine ⟨hne c bs hm, ?_⟩
    cases hc : isCyc (semTargets r) c with
    | false => exact .inl rfl
    | true =>
      refine .inr ?_
      have := semTargetsP_meant (s := condSrcOf r) (p0 := pathsOf r) (cands := startCands r) (late := lateTargets r) (cyc := []) (done := [])
        (assums := modelBase r) (by rw [List.nil_append, hf]; exact hd) (fun _ h => nomatch h) he hst hc
      rw [List.nil_append] at this
      unfold semTargets
      exact this
  | _ => rfl

/-- **`BlocksMeant` from the freshness of the blocks**, for steps in any order: where targets are distinct and have
blockers, the check asks of each block only that it is fresh after those before it, and of a target on its own that doesn't mean
its calls that its blockers are about what comes before. What the targets that mean their calls need holds by the
choice of these targets. -/
theorem blocksMeant_of_fresh {r : TermSteps} (hd : r.fresh.Pairwise TargetsApart)
    (hne : ∀ c bs, Step.enables c bs ∈ r.fresh → bs ≠ [])
    (h : ∀ pre b post, blocksOf r.fresh = pre ++ b :: post →
      let names := addClauseNames (addClauseNames {} (modelBase r)) (pre.flatten.flatMap Step.clauses)
      (∃ st, b = [st] ∧ freshB st names = true ∧
        blockersBefore (semTargets r) (modelBase r ++ pre.flatten.flatMap Step.clauses) st = true) ∨
      ((∀ st, b ≠ [st]) ∧ blockFreshB (isCyc (semTargets r)) b names = true)) : BlocksMeant r := by
  intro pre b post he
  rcases h pre b post he with ⟨st, rfl, h1, h2⟩ | ⟨hb, h1⟩
  · exact .inl ⟨st, rfl, h1, enablesOkB_of_blocks hd hne he (List.mem_singleton_self _), h2⟩
  · refine .inr ⟨h1, fun st hst => ?_⟩
    have := enablesOkB_of_blocks hd hne he hst
    unfold stepsAt at this
    split at this
    · exact absurd rfl (hb _)
    · exact this

/-- `intendedCheck_of_blocks`, where only the freshness of the blocks is left. -/
theorem intendedCheck_of_fresh {r : TermSteps} (hn : r.fresh.Pairwise fun a b => symName a ≠ symName b)
    (hd : r.fresh.Pairwise TargetsApart) (hne : ∀ c bs, Step.enables c bs ∈ r.fresh → bs ≠ [])
    (h : ∀ pre b post, blocksOf r.fresh = pre ++ b :: post →
      let names := addClauseNames (addClauseNames {} (modelBase r)) (pre.flatten.flatMap Step.clauses)
      (∃ st, b = [st] ∧ freshB st names = true ∧
        blockersBefore (semTargets r) (modelBase r ++ pre.flatten.flatMap Step.clauses) st = true) ∨
      ((∀ st, b ≠ [st]) ∧ blockFreshB (isCyc (semTargets r)) b names = true)) : intendedCheck r = true :=
  intendedCheck_of_blocks hn (blocksMeant_of_fresh hd hne h)

/-- **`EnablesMeant` of steps in order, from their shape**: steps that are apart in turn, of
which each `Enables` step introduces its target and has blockers, and each constant of its blockers is mentioned by the base clauses or is the constant of one of the
steps whose clauses mention it. -/
theorem enablesMeant_of_ordered {r : TermSteps} (ho : r.fresh.Pairwise Apart)
    (h : ∀ pre c bs post, r.fresh = pre ++ Step.enables c bs :: post → bs ≠ [] ∧ Introduces (Step.enables c bs) ∧
      ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b), (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, SelfClause st' ∧ __eo_to_smt st'.const = .UConst p.1 p.2) :
    EnablesMeant r := by
  rw [LoopCut.enablesMeant_iff]
  intro pre c bs post he
  obtain ⟨h1, hi, hcl⟩ := h pre c bs post he
  refine ⟨h1, fun hc => ?_, fun _ => ?_⟩
  · unfold semTargets at hc ⊢
    rw [blocksOf_ordered ho] at hc ⊢
    have hd : r.fresh.Pairwise TargetsApart := by
      refine ho.imp_of_mem fun {a b} ha hb hab c bs c' bs' hac hbc hcc => ?_
      subst hac; subst hbc
      obtain ⟨pre, post, he⟩ := List.append_of_mem ha
      obtain ⟨pre', post', he'⟩ := List.append_of_mem hb
      obtain ⟨hne, _, _⟩ := h _ _ _ _ he
      obtain ⟨_, hi', _⟩ := h _ _ _ _ he'
      obtain ⟨s, T, hs, -, -⟩ := hi'.const
      obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ hne
      refine hab s (by simp [symName, hs, asConst]) ⟨Extend.mkImp b0 c, List.mem_map_of_mem hb0, ?_⟩
      have hs' : __eo_to_smt c = .UConst s T := hcc.trans hs
      simp [eo_to_smt_mkImp, hs', mentionsName]
    have := semTargetsP_meant (s := condSrcOf r) (p0 := pathsOf r) (cands := startCands r) (late := lateTargets r)
      (l := r.fresh.map ([·])) (cyc := []) (done := []) (assums := modelBase r) (pre := pre.map ([·]))
      (b := [.enables c bs]) (post := post.map ([·])) (c := c) (bs := bs)
      (by rw [List.nil_append, flatten_map_single]; exact hd) (fun _ h => nomatch h) (by rw [he]; simp)
      (List.mem_singleton_self _) hc
    rw [flatten_map_single] at this
    exact this
  · unfold termsBefore
    rw [List.all_eq_true]
    exact fun b hb => (constsBefore_of_apart (he ▸ ho) hi (he ▸ hcl) b hb).mentioned

/-- **`EnablesMeant` of the steps that the rules give, in order**: steps that `Read` has, apart in
turn and each introducing its constant, where each constant of the blockers of a target is mentioned
by the base clauses or is the constant of one of the steps whose clauses mention it. -/
theorem enablesMeant_of_read {apps : List App} {r : TermSteps} (hr : Read apps r.fresh)
    (ho : r.fresh.Pairwise Apart) (hi : ∀ st ∈ r.fresh, Introduces st)
    (hcl : ∀ c bs, Step.enables c bs ∈ r.fresh → ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b),
      (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, SelfClause st' ∧ __eo_to_smt st'.const = .UConst p.1 p.2) :
    EnablesMeant r :=
  enablesMeant_of_ordered ho fun _ c bs _ he =>
    have hm : Step.enables c bs ∈ r.fresh := he ▸ List.mem_append_right _ List.mem_cons_self
    ⟨hr.blockers c bs hm, hi _ hm, hcl c bs hm⟩

/-- The steps that the rule reader gives have clauses that mention their constants, but for the
`outside` steps, whose sets may be none. -/
theorem _root_.Inox.Rules.Coverage.Introduced.Read.selfClause {apps : List App} {sts : List Step} (hr : Read apps sts) {st : Step}
    (hst : st ∈ sts) (ho : ∀ c g sets, st ≠ .outside c g sets) : SelfClause st := by
  have h1 := hr.notFact st hst
  have h2 := (hr.notSkolem st hst).1
  cases st with
  | fact => cases h1
  | skolem c q ψ => exact absurd rfl (h2 c q ψ)
  | outside c g sets => exact absurd rfl (ho c g sets)
  | enables c bs => exact hr.blockers c bs hst
  | _ => trivial

/-- **`EnablesMeant` of the steps that the rules give, in order**, where each constant of a blocker
is mentioned by the base clauses of the model or is the constant of a step that isn't an `outside`
step. -/
theorem enablesMeant_of_read' {apps : List App} {r : TermSteps} (hr : Read apps r.fresh)
    (ho : r.fresh.Pairwise Apart) (hi : ∀ st ∈ r.fresh, Introduces st)
    (hcl : ∀ c bs, Step.enables c bs ∈ r.fresh → ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b),
      (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, (∀ c g sets, st' ≠ .outside c g sets) ∧ __eo_to_smt st'.const = .UConst p.1 p.2) :
    EnablesMeant r :=
  enablesMeant_of_read hr ho hi fun c bs hm b hb p hp =>
    (hcl c bs hm b hb p hp).imp_right fun ⟨st', hst', hno, he⟩ => ⟨st', hst', hr.selfClause hst' hno, he⟩

theorem blockerConstsB_spec {r : TermSteps} (h : blockerConstsB r = true) :
    ∀ c bs, Step.enables c bs ∈ r.fresh → ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b),
      (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, (∀ c g sets, st' ≠ .outside c g sets) ∧ __eo_to_smt st'.const = .UConst p.1 p.2 := by
  intro c bs hm b hb p hp
  have h1 := List.all_eq_true.mp h _ hm
  simp only [List.all_eq_true] at h1
  have h2 := h1 b hb p hp
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  refine h2.imp id fun ⟨st', hst', hno, he⟩ => ⟨st', hst', fun c g sets hc => ?_, he⟩
  subst hc
  cases hno

/-- **`EnablesMeant` of the steps that the rules give, in order, by the check of the constants of
their blockers** (`blockerConstsB`). -/
theorem enablesMeant_of_check {apps : List App} {r : TermSteps} (hr : Read apps r.fresh)
    (ho : r.fresh.Pairwise Apart) (hi : ∀ st ∈ r.fresh, Introduces st) (hb : blockerConstsB r = true) :
    EnablesMeant r :=
  enablesMeant_of_read' hr ho hi (blockerConstsB_spec hb)

end Inox.Rules.Coverage.SemMeant
