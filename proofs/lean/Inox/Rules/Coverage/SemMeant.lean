import Inox.Rules.Coverage.BlocksMeant

/-!
# The targets that mean their calls, in steps that have an order

Of what `EnablesMeant` asks, `enablesMeant_of_apart` left the reach of the targets that mean their
calls: that their blockers reach the calls that they start (`enablesSemBP`), after what the calls
mention (`callsBefore`). Where the steps have an order, so that each block is one step, that is what
picks these targets: `semTargetsP` takes a target that starts calls where its calls come after what
they mention and its blockers reach them, with the targets before it as they are then. The targets
after it don't change what the check reads of the steps before it (`enablesSemBP_congr`), as long as
no two steps have the same target (`sem_selected`). `enablesMeant_of_ordered` puts it together:
`EnablesMeant` of steps that are apart in turn follows from their shape, that each target has
blockers (`Read.blockers`) and that the constants of the blockers of the other targets come before
them.
-/

namespace Inox.Rules.Coverage.SemMeant

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced
  Inox.Rules.Coverage.Loops Inox.Rules.Coverage.MeantBlocks

theorem targetsOf_cons' (st : Step) (sts : List Step) :
    targetsOf (st :: sts) = (match st with
      | .enables c _ => [c]
      | _ => []) ++ targetsOf sts := by
  cases st <;> simp [targetsOf]

theorem mem_targetsOf' {c : Term} {bs : List Term} :
    ∀ {sts : List Step}, Step.enables c bs ∈ sts → c ∈ targetsOf sts
  | [], h => absurd h List.not_mem_nil
  | st :: sts, h => by
    rw [targetsOf_cons']
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact List.mem_append_right _ (mem_targetsOf' h)

theorem targetsOf_append (xs ys : List Step) : targetsOf (xs ++ ys) = targetsOf xs ++ targetsOf ys :=
  List.filterMap_append

/-- The targets of the steps `done` are of `cyc` where they are of `cyc'`. -/
def SameOn (cyc cyc' : List SmtTerm) (done : List Step) : Prop :=
  ∀ c bs, Step.enables c bs ∈ done → isCyc cyc c = isCyc cyc' c

theorem SameOn.tail {cyc cyc' : List SmtTerm} {st : Step} {done : List Step}
    (h : SameOn cyc cyc' (st :: done)) : SameOn cyc cyc' done :=
  fun c bs hm => h c bs (List.mem_cons_of_mem _ hm)

theorem doneEnab_congr {cyc cyc' : List SmtTerm} :
    ∀ {done : List Step}, SameOn cyc cyc' done → doneEnab cyc done = doneEnab cyc' done
  | [], _ => rfl
  | st :: done, h => by
    have ih := doneEnab_congr h.tail
    unfold doneEnab at ih ⊢
    cases st with
    | enables c bs => simp only [List.filterMap_cons, h c bs List.mem_cons_self, ih]
    | _ => simpa only [List.filterMap_cons] using ih

theorem doneTargets_congr {cyc cyc' : List SmtTerm} :
    ∀ {done : List Step}, SameOn cyc cyc' done → doneTargets cyc done = doneTargets cyc' done
  | [], _ => rfl
  | st :: done, h => by
    have ih := doneTargets_congr h.tail
    unfold doneTargets at ih ⊢
    cases st with
    | enables c bs => simp only [List.filterMap_cons, h c bs List.mem_cons_self, ih]
    | _ => simpa only [List.filterMap_cons] using ih

/-- The check of the reach of a target reads of the targets that mean their calls only which of
those of the steps before it are. -/
theorem enablesSemBP_congr {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)}
    {cyc cyc' : List SmtTerm} {done : List Step} (h : SameOn cyc cyc' done) (c : Term) (bs : List Term) :
    enablesSemBP s p0 cands cyc done c bs = enablesSemBP s p0 cands cyc' done c bs := by
  unfold enablesSemBP pathsSemP candsOf
  rw [doneEnab_congr h, doneTargets_congr h]

/-- What `semTargetsP` takes of a block of the one step `st`. -/
def selOf (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (done : List Step) (assums : List Term) : Step → List SmtTerm
  | .enables c bs =>
    if (cands.any (·.1 == __eo_to_smt c) && callsBefore cands c assums &&
        enablesSemBP s p0 cands (cyc ++ [__eo_to_smt c]) done c bs) = true then [__eo_to_smt c] else []
  | _ => []

/-- `semTargetsP` of a block of one step. -/
theorem semTargetsP_single (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (done : List Step) (assums : List Term) (st : Step) (l : List (List Step)) :
    semTargetsP s p0 cands cyc done assums ([st] :: l) =
    semTargetsP s p0 cands
      (cyc ++ (semOfBlock s p0 cands done cyc (([st].filterMap fun st => match st with
      | .enables c bs =>
        if cands.any (·.1 == __eo_to_smt c) && callsBefore cands c assums then some (c, bs) else none
      | _ => none).length + 1) ([st].filterMap fun st => match st with
      | .enables c bs =>
        if cands.any (·.1 == __eo_to_smt c) && callsBefore cands c assums then some (c, bs) else none
      | _ => none)).map fun q => __eo_to_smt q.1)
      (done ++ [st]) (assums ++ [st].flatMap Step.clauses) l := rfl

theorem semTargetsP_cons (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (done : List Step) (assums : List Term) (st : Step) (l : List (List Step)) :
    semTargetsP s p0 cands cyc done assums ([st] :: l) =
      semTargetsP s p0 cands (cyc ++ selOf s p0 cands cyc done assums st) (done ++ [st])
        (assums ++ st.clauses) l := by
  rw [semTargetsP_single]
  have hcl : [st].flatMap Step.clauses = st.clauses := by simp
  rw [hcl]
  congr 1
  cases st with
  | enables c bs =>
    simp only [List.filterMap_cons, List.filterMap_nil, selOf]
    cases hA : cands.any (·.1 == __eo_to_smt c) <;> cases hB : callsBefore cands c assums <;>
      cases hC : enablesSemBP s p0 cands (cyc ++ [__eo_to_smt c]) done c bs <;> simp [semOfBlock, hC]
  | _ => simp [semOfBlock, selOf]

/-- The targets that `semTargetsP` adds to `cyc` are of the steps. -/
theorem semTargetsP_sub (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) :
    ∀ (l : List Step) (cyc : List SmtTerm) (done : List Step) (assums : List Term),
      ∃ X, semTargetsP s p0 cands cyc done assums (l.map ([·])) = cyc ++ X ∧
        ∀ x ∈ X, x ∈ (targetsOf l).map __eo_to_smt
  | [], cyc, _, _ => ⟨[], by rw [List.append_nil]; rfl, by simp⟩
  | st :: l, cyc, done, assums => by
    obtain ⟨X, hX, hs⟩ := semTargetsP_sub s p0 cands l (cyc ++ selOf s p0 cands cyc done assums st)
      (done ++ [st]) (assums ++ st.clauses)
    refine ⟨selOf s p0 cands cyc done assums st ++ X, ?_, fun x hx => ?_⟩
    · rw [List.map_cons, semTargetsP_cons, hX, List.append_assoc]
    · rw [targetsOf_cons', List.map_append, List.mem_append]
      rcases List.mem_append.mp hx with hx | hx
      · left
        cases st with
        | enables c bs =>
          simp only [selOf] at hx
          split at hx
          · simpa using hx
          · cases hx
        | _ => cases hx
      · exact .inr (hs x hx)

theorem isCyc_append {cyc X : List SmtTerm} {c : Term} :
    isCyc (cyc ++ X) c = (isCyc cyc c || X.contains (__eo_to_smt c)) := by
  simp [isCyc]

/-- **The targets that mean their calls are those whose blockers reach them**, where each block
is one step: a target of the steps `l` that `semTargetsP` takes after the steps `done`, of which no
two have the same target, has its calls after what they mention, and its blockers reach them with
the targets that `semTargetsP` takes. -/
theorem sem_selected {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)} {c : Term}
    {bs : List Term} {post : List Step} :
    ∀ (pre : List Step) (cyc : List SmtTerm) (done : List Step) (assums : List Term),
      (∀ t ∈ targetsOf (pre ++ Step.enables c bs :: post), isCyc cyc t = false) →
      ((targetsOf (done ++ pre ++ Step.enables c bs :: post)).map __eo_to_smt).Nodup →
      isCyc (semTargetsP s p0 cands cyc done assums ((pre ++ Step.enables c bs :: post).map ([·]))) c = true →
      callsBefore cands c (assums ++ pre.flatMap Step.clauses) = true ∧
      enablesSemBP s p0 cands (semTargetsP s p0 cands cyc done assums
        ((pre ++ Step.enables c bs :: post).map ([·]))) (done ++ pre) c bs = true
  | [], cyc, done, assums, h1, hnd, hc => by
    simp only [List.nil_append, List.map_cons] at hc h1 hnd ⊢
    rw [semTargetsP_cons] at hc ⊢
    obtain ⟨X, hX, hs⟩ := semTargetsP_sub s p0 cands post
      (cyc ++ selOf s p0 cands cyc done assums (.enables c bs)) (done ++ [.enables c bs])
      (assums ++ (Step.enables c bs).clauses)
    rw [hX] at hc ⊢
    have hc0 : isCyc cyc c = false := h1 c (by rw [targetsOf_cons']; simp)
    -- the targets of `done` and of `post` are not `c`, nor each other
    simp only [List.append_nil, targetsOf_append, targetsOf_cons', List.singleton_append,
      List.map_append, List.map_cons] at hnd
    have hndX : ∀ x ∈ X, x ≠ __eo_to_smt c ∧ x ∉ (targetsOf done).map __eo_to_smt := by
      intro x hx
      have hx' := hs x hx
      have hnd' := hnd
      rw [List.nodup_append] at hnd'
      obtain ⟨-, hnd2, hdis⟩ := hnd'
      rw [List.nodup_cons] at hnd2
      refine ⟨fun he => hnd2.1 (he ▸ hx'), fun hd => hdis _ hd x (List.mem_cons_of_mem _ hx') rfl⟩
    simp only [selOf] at hc ⊢
    by_cases hsel : ((cands.any fun x => x.1 == __eo_to_smt c) && callsBefore cands c assums &&
        enablesSemBP s p0 cands (cyc ++ [__eo_to_smt c]) done c bs) = true
    · simp only [hsel, ↓reduceIte] at hc ⊢
      simp only [Bool.and_eq_true] at hsel
      refine ⟨by simpa using hsel.1.2, ?_⟩
      simp only [List.append_nil]
      rw [enablesSemBP_congr (cyc' := cyc ++ [__eo_to_smt c]) ?_ c bs]
      · exact hsel.2
      · intro c' bs' hm
        rw [isCyc_append (cyc := cyc ++ [__eo_to_smt c])]
        cases hx : X.contains (__eo_to_smt c')
        · simp
        · obtain ⟨-, hn⟩ := hndX _ (List.contains_iff_mem.mp hx)
          exact absurd (List.mem_map_of_mem (mem_targetsOf' hm)) hn
    · simp only [Bool.not_eq_true] at hsel
      simp only [hsel, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hc
      rw [isCyc_append, hc0, Bool.false_or] at hc
      exact absurd rfl (hndX _ (List.contains_iff_mem.mp hc)).1
  | st :: pre, cyc, done, assums, h1, hnd, hc => by
    simp only [List.cons_append, List.map_cons] at hc ⊢
    rw [semTargetsP_cons] at hc ⊢
    have h1' : ∀ t ∈ targetsOf (pre ++ Step.enables c bs :: post),
        isCyc (cyc ++ selOf s p0 cands cyc done assums st) t = false := by
      intro t ht
      rw [isCyc_append, h1 t (by rw [List.cons_append, targetsOf_cons']; exact List.mem_append_right _ ht),
        Bool.false_or]
      cases st with
      | enables c' bs' =>
        simp only [selOf]
        split
        · -- `t` and `c'` are targets of two steps
          simp only [List.append_assoc, List.cons_append, targetsOf_append, targetsOf_cons',
            List.map_append, List.map_cons, List.nodup_append,
            List.nodup_cons] at hnd
          have ht' : __eo_to_smt t ∈ (targetsOf (pre ++ Step.enables c bs :: post)).map __eo_to_smt :=
            List.mem_map_of_mem ht
          rw [targetsOf_append, targetsOf_cons'] at ht'
          simp only [List.contains_cons, List.contains_nil, Bool.or_false]
          cases he : (__eo_to_smt t == __eo_to_smt c')
          · rfl
          · rw [beq_iff_eq] at he
            rw [he] at ht'
            exact absurd (by simpa using ht') hnd.2.1.1
        · rfl
      | _ => rfl
    have hnd' : ((targetsOf ((done ++ [st]) ++ pre ++ Step.enables c bs :: post)).map __eo_to_smt).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hnd
    obtain ⟨hcb, hen⟩ := sem_selected pre _ (done ++ [st]) (assums ++ st.clauses) h1' hnd' hc
    refine ⟨by simpa only [List.flatMap_cons, List.append_assoc] using hcb, ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using hen

theorem exists_of_mem_targetsOf {c : Term} : ∀ {sts : List Step}, c ∈ targetsOf sts →
    ∃ bs, Step.enables c bs ∈ sts
  | [], h => by simp [targetsOf] at h
  | st :: sts, h => by
    rw [targetsOf_cons'] at h
    rcases List.mem_append.mp h with h | h
    · cases st with
      | enables c' bs => exact ⟨bs, by simp only [List.mem_singleton] at h; rw [h]; exact List.mem_cons_self⟩
      | _ => cases h
    · obtain ⟨bs, hm⟩ := exists_of_mem_targetsOf h
      exact ⟨bs, List.mem_cons_of_mem _ hm⟩

/-- No two steps have the same target where their constants are numbered apart. -/
theorem targets_smt_nodup : ∀ {sts : List Step}, (∀ st ∈ sts, ∃ i T, st.const = .UConst i T) →
    sts.Pairwise (fun st st' => constNumber st.const ≠ constNumber st'.const) →
    ((targetsOf sts).map __eo_to_smt).Nodup
  | [], _, _ => by simp [targetsOf]
  | st :: sts, hc, hn => by
    rw [List.pairwise_cons] at hn
    have ih := targets_smt_nodup (fun st' h' => hc st' (List.mem_cons_of_mem _ h')) hn.2
    rw [targetsOf_cons']
    cases st with
    | enables c bs =>
      simp only [List.singleton_append, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
      obtain ⟨bs', hm'⟩ := exists_of_mem_targetsOf hc'
      obtain ⟨i, T, hi⟩ := hc _ List.mem_cons_self
      obtain ⟨j, U, hj⟩ := hc _ (List.mem_cons_of_mem _ hm')
      simp only [Step.const] at hi hj
      subst hi hj
      simp only [__eo_to_smt, SmtTerm.UConst.injEq] at he
      exact hn.1 _ hm' (by simp [Step.const, constNumber, uconst_name_inj he.1])
    | _ => simpa using ih

/-- **`EnablesMeant` of steps in order, from their shape**: steps that are apart in turn, of
which no two have the same target, where each `Enables` step introduces its target and has blockers,
and each constant of its blockers is mentioned by the base clauses or is the constant of one of the
steps whose clauses mention it. -/
theorem enablesMeant_of_ordered {r : TermSteps} (ho : r.fresh.Pairwise Apart)
    (hnd : ((targetsOf r.fresh).map __eo_to_smt).Nodup)
    (h : ∀ pre c bs post, r.fresh = pre ++ Step.enables c bs :: post → bs ≠ [] ∧ Introduces (Step.enables c bs) ∧
      ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b), (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, SelfClause st' ∧ __eo_to_smt st'.const = .UConst p.1 p.2) :
    EnablesMeant r := by
  rw [LoopCut.enablesMeant_iff]
  intro pre c bs post he
  obtain ⟨h1, hi, hcl⟩ := h pre c bs post he
  refine ⟨h1, fun hc => ?_, fun _ => ?_⟩
  · have hsem : semTargets r = semTargetsP (condSrcOf r) (pathsOf r) (startCands r) [] [] (modelBase r)
        ((pre ++ Step.enables c bs :: post).map ([·])) := by
      unfold semTargets; rw [blocksOf_ordered ho, he]
    rw [hsem] at hc ⊢
    exact sem_selected pre [] [] (modelBase r) (fun _ _ => rfl) (by simpa [← he] using hnd) hc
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
  enablesMeant_of_ordered ho (targets_smt_nodup hr.const hr.nodup) fun _ c bs _ he =>
    have hm : Step.enables c bs ∈ r.fresh := he ▸ List.mem_append_right _ List.mem_cons_self
    ⟨hr.blockers c bs hm, hi _ hm, hcl c bs hm⟩

end Inox.Rules.Coverage.SemMeant
