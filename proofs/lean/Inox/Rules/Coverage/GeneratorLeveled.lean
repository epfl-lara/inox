import Inox.Rules.Coverage.Levels
import Inox.Rules.Coverage.GeneratorBridge

/-!
# Levels, but for what the cut steps mention

`LoopsCut` asks for an order of the steps but for what the `Enables` steps of the targets that
start calls mention. Some steps need levels rather than an order, as the matchers and the blockers of
the instances of axioms, which depend on each other positively. `LoopsLeveled` asks for levels but
for what these `Enables` steps mention, and gives `Leveled` once the loops are cut
(`leveled_cutLoops`), as `LoopsCut` gives `Acyclic` (`acyclic_cutLoops`).
-/

namespace Inox.Rules.Coverage.Gen

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops
  Inox.Rules.Coverage.PositiveBlocks Inox.Rules.Coverage.Levels

/-- The symbols of the steps have levels, but for what the `Enables` steps of the targets of
`calls` mention. -/
def LoopsLeveled (calls : Term → Bool) (sts : List Step) : Prop :=
  ∃ rank : native_String → Nat, ∀ st ∈ sts, (∀ c bs, st = .enables c bs → calls c = false) →
    ∀ st' ∈ sts, ∀ s s', symName st = some s → symName st' = some s' → Mentions st s' →
      rank s' ≤ rank s ∧ (s' ≠ s → rank s' = rank s →
        (∃ s, __eo_to_smt st.const = .UConst s .Bool) ∧ PosStep (levelOf rank sts s) st)

theorem LoopsLeveled.of_loopsCut {calls : Term → Bool} {sts : List Step} (h : LoopsCut calls sts) :
    LoopsLeveled calls sts := by
  obtain ⟨rank, h⟩ := h
  refine ⟨rank, fun st hst hc st' hst' s s' hs hs' hm => ?_⟩
  by_cases he : s = s'
  · subst he; exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  · have := h st hst hc st' hst' s s' hs hs' he hm
    exact ⟨Nat.le_of_lt this, fun _ he => by omega⟩

section
variable {calls : Term → Bool} {sts : List Step} (hd : sts.Pairwise fun a b => symName a ≠ symName b)
  (hi : ∀ st ∈ sts, Introduces st)

include hd hi in
/-- **Without what the blockers of the calls in loops say of the loops, the symbols have levels**,
where they have them but for these blockers. -/
theorem leveled_cutLoops (hl : LoopsLeveled calls sts) : Leveled (cutLoops calls sts).1 := by
  obtain ⟨rank, hr⟩ := hl
  obtain ⟨place, hle, hloop⟩ := exists_place hd
  let top := (sts.map fun st => rank ((symName st).getD (native_uconst_id 0))).foldr max 0 + 1
  have htop : ∀ st ∈ sts, ∀ s, symName st = some s → rank s < top := by
    have hmax : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => intro x h; cases h
      | cons a l ih =>
        intro x h
        rw [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih x h) (Nat.le_max_right _ _)
    intro st hst s hs
    refine Nat.lt_succ_of_le (hmax _ _ (List.mem_map.mpr ⟨st, hst, by rw [hs]; rfl⟩))
  have before : ∀ s s', rank s' < top → place s' < place s →
      place s' * top + rank s' < place s * top + rank s := by
    intro s s' h1 h2
    have := Nat.mul_le_mul_right top (Nat.succ_le_of_lt h2)
    rw [Nat.succ_mul] at this
    omega
  let R : native_String → Nat := fun s => place s * top + rank s
  -- the symbols of the same `R` have the same place and rank
  have hsame : ∀ st ∈ sts, ∀ st' ∈ sts, ∀ s s', symName st = some s → symName st' = some s' →
      R s' = R s → place s' = place s ∧ rank s' = rank s := by
    intro st hst st' hst' s s' hs hs' he
    have h1 := htop st hst s hs
    have h2 := htop st' hst' s' hs'
    have hp : place s' = place s := by
      rcases Nat.lt_trichotomy (place s') (place s) with h | h | h
      · have := before s s' h2 h; simp only [R] at he; omega
      · exact h
      · have := before s' s h1 h; simp only [R] at he; omega
    refine ⟨hp, ?_⟩
    simp only [R, hp] at he
    omega
  refine ⟨R, fun x hx x' hx' s s' hs hs' hm => ?_⟩
  have hx0 := hx
  rw [cutLoops_eq] at hx hx'
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hx
  obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hx'
  rw [symName_cutStep] at hs hs'
  by_cases hne : s' = s
  · subst hne; exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  have strict : R s' < R s → R s' ≤ R s ∧ (s' ≠ s → R s' = R s →
      (∃ s, __eo_to_smt (cutStep calls sts st).const = .UConst s .Bool) ∧
        PosStep (levelOf R (cutLoops calls sts).1 s) (cutStep calls sts st)) :=
    fun h => ⟨Nat.le_of_lt h, fun _ he => by omega⟩
  have same : Mentions st s' → (∀ c bs, st = .enables c bs → calls c = true →
      ¬ ∃ b ∈ loopsOf sts, st ∈ b) → cutStep calls sts st = st →
      R s' ≤ R s ∧ (s' ≠ s → R s' = R s →
        (∃ s, __eo_to_smt (cutStep calls sts st).const = .UConst s .Bool) ∧
          PosStep (levelOf R (cutLoops calls sts).1 s) (cutStep calls sts st)) := by
    intro hm hno hcut
    rcases Nat.lt_or_eq_of_le (hle st hst st' hst' s s' hs hs' hm) with h | h
    · exact strict (before s s' (htop st' hst' s' hs') h)
    · obtain ⟨b, hb, h1, -⟩ := hloop st hst st' hst' s s' hs hs' (fun e => hne e.symm) h
      obtain ⟨h3, h4⟩ := hr st hst (fun c bs he => by
        cases hc : calls c with
        | false => rfl
        | true => exact (hno c bs he hc ⟨b, hb, h1⟩).elim) st' hst' s s' hs hs' hm
      refine ⟨by simp only [R, h]; omega, fun _ he => ?_⟩
      obtain ⟨-, hrk⟩ := hsame st hst st' hst' s s' hs hs' he
      obtain ⟨hb1, hpos⟩ := h4 hne hrk
      rw [hcut]
      refine ⟨hb1, PosStep.subset (fun s0 h0 => ?_) hpos⟩
      simp only [levelOf, List.mem_filter, List.mem_filterMap, beq_iff_eq] at h0 ⊢
      obtain ⟨⟨y, hy, hn⟩, hR⟩ := h0
      rw [cutLoops_eq] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [symName_cutStep] at hn
      exact ⟨⟨z, hz, hn⟩, (hsame st hst z hz s s0 hs hn hR).2⟩
  cases st with
  | enables c bs =>
    have hm0 := hm
    unfold cutStep at hm
    dsimp only at hm
    split at hm
    · next hc =>
      obtain ⟨-, b, hb, hsb⟩ := (mem_loopTargets hd hst).mp hc
      obtain ⟨t, ht, hm⟩ := hm
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp ht
      obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hb0)
      have hm : (mentionsName s' (__eo_to_smt (outsideOf sts (loopNames sts) b1)) ||
        mentionsName s' (__eo_to_smt c)) = true := hm
      have hmb : ∀ x, mentionsName x (__eo_to_smt b1) = true → Mentions (.enables c bs) x := fun x h =>
        ⟨Extend.mkImp b1 c, List.mem_map_of_mem hb1, by
          show (mentionsName x (__eo_to_smt b1) || mentionsName x (__eo_to_smt c)) = true
          rw [h, Bool.true_or]⟩
      rcases Bool.or_eq_true _ _ ▸ hm with hm | hm
      · obtain ⟨hn, hm⟩ := mentions_outsideOf hi hm
        have hp : place s' ≤ place s := by
          rcases hm with hm | ⟨st0, h0, s0, hs0, hm0, hm⟩
          · exact hle _ hst st' hst' s s' hs hs' (hmb s' hm)
          · exact Nat.le_trans (hle st0 h0 st' hst' s0 s' hs0 hs' hm)
              (hle _ hst st0 h0 s s0 hs hs0 (hmb s0 hm0))
        rcases Nat.lt_or_eq_of_le hp with h | h
        · exact strict (before s s' (htop st' hst' s' hs') h)
        · obtain ⟨b', hb', -, h2⟩ := hloop _ hst st' hst' s s' hs hs' (fun e => hne e.symm) h
          exact (hn (mem_loopNames.mpr ⟨b', hb', st', h2, hs'⟩)).elim
      · obtain ⟨s1, T, hcs, -⟩ := (hi _ hst).const
        have hcs : __eo_to_smt c = .UConst s1 T := hcs
        rw [hcs] at hm
        have h1 : s1 = s' := by simpa [mentionsName] using hm
        have h2 : s1 = s := by simpa [symName, Step.const, hcs, asConst] using hs
        exact (hne (h1.symm.trans h2)).elim
    · next hc =>
      refine same ?_ (fun c' bs' he hc' hb => by
        cases he; exact hc ((mem_loopTargets hd hst).mpr ⟨hc', hb⟩)) ?_
      · unfold cutStep at hm0; dsimp only at hm0; simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm0; exact hm0
      · unfold cutStep; dsimp only; simp only [hc, Bool.false_eq_true, ↓reduceIte]
  | _ => exact same hm (fun _ _ he => by cases he) rfl

end

/-! ## Groups with levels -/

/-- The steps of a group have levels, but for what the cut steps mention. -/
def LevGroup (calls : Term → Bool) (r : native_String → Nat) (G : List Step) : Prop :=
  ∀ st ∈ G, (∀ c bs, st = .enables c bs → calls c = false) →
    ∀ st' ∈ G, ∀ s s', symName st = some s → symName st' = some s' → Mentions st s' →
      r s' ≤ r s ∧ (s' ≠ s → r s' = r s →
        (∃ s, __eo_to_smt st.const = .UConst s .Bool) ∧ PosStep (levelOf r G s) st)

theorem levGroup_iff {calls : Term → Bool} {sts : List Step} :
    LoopsLeveled calls sts ↔ ∃ r, LevGroup calls r sts := Iff.rfl

theorem levGroup_of_cutRanked {calls : Term → Bool} {r : native_String → Nat} {G : List Step}
    (h : CutRanked calls r G) : LevGroup calls r G := by
  intro st hst hc st' hst' s s' hs hs' hm
  by_cases he : s = s'
  · subst he; exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  · have := h st hst (fun ⟨c, bs, e, hcb⟩ => by rw [hc c bs e] at hcb; cases hcb) st' hst' s s' hs hs' he hm
    exact ⟨Nat.le_of_lt this, fun _ he => by omega⟩

theorem levGroup_subset {calls : Term → Bool} {r : native_String → Nat} {G G' : List Step}
    (h : LevGroup calls r G) (hs : ∀ st ∈ G', st ∈ G) : LevGroup calls r G' := by
  intro st hst hc st' hst' s s' h1 h2 hm
  obtain ⟨h3, h4⟩ := h st (hs st hst) hc st' (hs st' hst') s s' h1 h2 hm
  refine ⟨h3, fun hne he => (h4 hne he).imp_right fun h => PosStep.subset (fun s0 h0 => ?_) h⟩
  simp only [levelOf, List.mem_filter, List.mem_filterMap] at h0 ⊢
  obtain ⟨⟨st0, hst0, hn⟩, hr⟩ := h0
  exact ⟨⟨st0, hs st0 hst0, hn⟩, hr⟩

/-- **Groups of steps one after the other, each with levels, have levels**, where each mentions none of
the symbols of the later ones (but in the steps that are cut). -/
theorem levGroup_join {calls : Term → Bool} : ∀ Gs : List (List Step),
    (∀ G ∈ Gs, ∃ r B, (∀ st ∈ G, ∀ s, symName st = some s → r s < B) ∧ LevGroup calls r G) →
    Gs.Pairwise (Before calls) → ∃ r, LevGroup calls r Gs.flatten
  | [], _, _ => ⟨fun _ => 0, fun st h => by simp at h⟩
  | G :: Gs, hG, hp => by
    obtain ⟨hGs, hps⟩ := List.pairwise_cons.mp hp
    obtain ⟨r2, h2⟩ := levGroup_join Gs (fun H hH => hG H (List.mem_cons_of_mem _ hH)) hps
    obtain ⟨r1, B, hB, h1⟩ := hG G (List.mem_cons_self ..)
    open Classical in
    let inT : native_String → Prop := fun d => ∃ st ∈ Gs.flatten, symName st = some d
    have hnot : ∀ st ∈ G, ∀ s, symName st = some s → ¬ inT s := by
      rintro st hst s hs ⟨st', hst', hs'⟩
      obtain ⟨H, hH, hst'H⟩ := List.mem_flatten.mp hst'
      exact (hGs H hH).2 st hst st' hst'H s hs hs'
    let R : native_String → Nat := fun d => if inT d then B + r2 d else r1 d
    refine ⟨R, fun st hst hc st' hst' s s' hs hs' hm => ?_⟩
    have hcut : ¬ Cut calls st := fun ⟨c, bs, e, hcb⟩ => by rw [hc c bs e] at hcb; cases hcb
    rw [List.flatten_cons] at hst hst'
    -- the level of a symbol of a group is in that group
    have lev : ∀ s, (∃ st ∈ G ++ Gs.flatten, symName st = some s) →
        ∀ s0 ∈ levelOf R (G ++ Gs.flatten) s,
          (¬ inT s → s0 ∈ levelOf r1 G s) ∧ (inT s → s0 ∈ levelOf r2 Gs.flatten s) := by
      intro s _ s0 h0
      simp only [levelOf, List.mem_filter, List.mem_filterMap, beq_iff_eq] at h0
      obtain ⟨⟨y, hy, hn⟩, hR⟩ := h0
      simp only [levelOf, List.mem_filter, List.mem_filterMap, beq_iff_eq]
      rcases List.mem_append.mp hy with hy | hy
      · have hn0 := hnot y hy s0 hn
        have hb0 := hB y hy s0 hn
        refine ⟨fun hns => ⟨⟨y, hy, hn⟩, ?_⟩, fun hs' => ?_⟩
        · simp only [R, hn0, hns, ↓reduceIte] at hR; exact hR
        · simp only [R, hn0, hs', ↓reduceIte] at hR; omega
      · have hin : inT s0 := ⟨y, hy, hn⟩
        refine ⟨fun hns => ?_, fun hs' => ⟨⟨y, hy, hn⟩, ?_⟩⟩
        · obtain ⟨z, hz, hzs⟩ := (‹∃ st ∈ G ++ Gs.flatten, symName st = some s›)
          rcases List.mem_append.mp hz with hz | hz
          · have := hB z hz s hzs
            simp only [R, hin, hns, ↓reduceIte] at hR; omega
          · exact absurd ⟨z, hz, hzs⟩ hns
        · simp only [R, hin, hs', ↓reduceIte] at hR; omega
    rcases List.mem_append.mp hst with hst | hst
    · rcases List.mem_append.mp hst' with hst' | hst'
      · have hn := hnot st hst s hs
        have hn' := hnot st' hst' s' hs'
        obtain ⟨h3, h4⟩ := h1 st hst hc st' hst' s s' hs hs' hm
        simp only [R, hn, hn', ↓reduceIte]
        refine ⟨h3, fun hne he => (h4 hne he).imp_right fun h => PosStep.subset (fun s0 h0 => ?_) h⟩
        exact (lev s ⟨st, List.mem_append_left _ hst, hs⟩ s0 h0).1 hn
      · obtain ⟨H, hH, hst'H⟩ := List.mem_flatten.mp hst'
        exact absurd hm ((hGs H hH).1 st hst hcut st' hst'H s' hs')
    · have hin : inT s := ⟨st, hst, hs⟩
      rcases List.mem_append.mp hst' with hst' | hst'
      · have hn' := hnot st' hst' s' hs'
        have := hB st' hst' s' hs'
        simp only [R, hin, hn', ↓reduceIte]
        exact ⟨by omega, fun _ he => by omega⟩
      · have hin' : inT s' := ⟨st', hst', hs'⟩
        obtain ⟨h3, h4⟩ := h2 st hst hc st' hst' s s' hs hs' hm
        simp only [R, hin, hin', ↓reduceIte]
        refine ⟨by omega, fun hne he => (h4 hne (by omega)).imp_right fun h => PosStep.subset (fun s0 h0 => ?_) h⟩
        exact (lev s ⟨st, List.mem_append_right _ hst, hs⟩ s0 h0).2 hin

/-- A group with levels, or one of the kinds of `GroupOk`. -/
def GroupLev (calls : Term → Bool) (G : List Step) : Prop :=
  GroupOk calls G ∨ ∃ r B, (∀ st ∈ G, ∀ s, symName st = some s → r s < B) ∧ LevGroup calls r G

/-- **The steps have levels once the loops of the calls are cut**, where groups one after the other
cover them, each an instance printed from the model, or with an order, or with levels of its own, and
the check of the order of the groups holds. -/
theorem leveled_of_groups {calls : Term → Bool} {sts : List Step} (hd : sts.Pairwise fun a b => symName a ≠ symName b)
    (hi : ∀ st ∈ sts, Introduces st) (Gs : List (List Step)) (hcover : ∀ st ∈ sts, ∃ G ∈ Gs, st ∈ G)
    (hG : ∀ G ∈ Gs, GroupLev calls G) (hord : groupsInOrderB calls Gs = true) :
    Leveled (cutLoops calls sts).1 := by
  refine leveled_cutLoops hd hi ?_
  have hG2 : ∀ G ∈ Gs, ∃ r B, (∀ st ∈ G, ∀ s, symName st = some s → r s < B) ∧ LevGroup calls r G := by
    intro G hG'
    rcases hG G hG' with h | h
    · rcases h with ⟨mk, c, V, hr, hm, hs⟩ | ⟨r, B, hB, h⟩
      · obtain ⟨r, B, hB, h⟩ := instance_cutRanked hr hm V hs calls
        exact ⟨r, B, hB, levGroup_of_cutRanked h⟩
      · exact ⟨r, B, hB, levGroup_of_cutRanked h⟩
    · exact h
  obtain ⟨r, h⟩ := levGroup_join Gs hG2 (pairwise_of_groupsInOrderB hord)
  exact ⟨r, levGroup_subset h fun st hst => by
    obtain ⟨G, hG', h⟩ := hcover st hst; exact List.mem_flatten.mpr ⟨G, hG', h⟩⟩


/-! ## The order of the steps, checked

Inox's steps have no order by groups of instances: the query's instance defines a blocker under
which an instance of a quantifier defines a symbol that the query's instance mentions in turn. The
steps themselves have one but for the cut ones. `stepOrder` sorts the steps, each after those that it
mentions, and `stepsInOrderB` checks the order it gives, step by step, as groups of one. -/

/-- Whether the step `st` of `rem` mentions none of the symbols of the other steps of `rem`, or is cut. -/
def readyB (calls : Term → Bool) (rem : List Step) (st : Step) : Bool :=
  cutB calls st || rem.all fun st' => match symName st' with
    | some s' => symName st == some s' || !mentionsB st s'
    | none => true

/-- The steps in rounds, each round those of the rest that mention none of the rest, to the depth
`n`; and the steps that no round takes. -/
def stepOrder (calls : Term → Bool) : Nat → List Step → List Step × List Step
  | 0, rem => ([], rem)
  | n + 1, rem =>
    let (rd, nr) := rem.partition (readyB calls rem)
    if rd.isEmpty then ([], rem) else
    let (o, r) := stepOrder calls n nr
    (rd ++ o, r)

theorem mem_stepOrder {calls : Term → Bool} : ∀ (n : Nat) (rem : List Step), ∀ st ∈ rem,
    st ∈ (stepOrder calls n rem).1 ∨ st ∈ (stepOrder calls n rem).2
  | 0, rem, st, h => .inr h
  | n + 1, rem, st, h => by
    simp only [stepOrder, List.partition_eq_filter_filter]
    split
    · exact .inr h
    · by_cases hr : readyB calls rem st = true
      · exact .inl (List.mem_append_left _ (List.mem_filter.mpr ⟨h, hr⟩))
      · have hn : st ∈ rem.filter (fun x => !readyB calls rem x) :=
          List.mem_filter.mpr ⟨h, by simpa using hr⟩
        rcases mem_stepOrder n _ st hn with h' | h'
        · exact .inl (List.mem_append_right _ h')
        · exact .inr h'

/-- The check of the order of the steps: the rounds of `stepOrder` take them all, and as groups of
one in that order, no step that isn't cut mentions a symbol of a later one (`groupsInOrderB`). -/
def stepsInOrderB (calls : Term → Bool) (sts : List Step) : Bool :=
  let (o, r) := stepOrder calls sts.length sts
  r.isEmpty && groupsInOrderB calls (o.map fun st => [st])

/-- **The steps have levels once the loops of the calls are cut**, where the check of their order
holds. -/
theorem leveled_of_stepsInOrderB {calls : Term → Bool} {sts : List Step}
    (hd : sts.Pairwise fun a b => symName a ≠ symName b) (hi : ∀ st ∈ sts, Introduces st)
    (h : stepsInOrderB calls sts = true) : Leveled (cutLoops calls sts).1 := by
  simp only [stepsInOrderB, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hr, ho⟩ := h
  refine leveled_of_groups hd hi _ (fun st hst => ?_) (fun G hG => ?_) ho
  · rcases mem_stepOrder sts.length sts st hst with h | h
    · exact ⟨[st], List.mem_map.mpr ⟨st, h, rfl⟩, List.mem_singleton_self _⟩
    · rw [hr] at h; cases h
  · obtain ⟨st, _, rfl⟩ := List.mem_map.mp hG
    exact .inl (groupOk_single calls st)


/-! ## The levels of the steps, checked

Some steps have no order, as the matchers and the blockers of the instances of axioms, which depend
on each other positively. `stepLevels` gives the steps levels: in rounds, the steps that mention none
of the rest, or else the steps of a block that mentions no other step of the rest (what one step
reaches, of the fewest). `levelsB` checks the levels that it gives against `LoopsLeveled`. -/

/-- The constants `cs` occur in the term only as parts of its conjunctions and disjunctions, as a check. -/
def posTermB (cs : List native_String) : SmtTerm → Bool
  | .and a b => noneInConsts cs (.and a b) || (posTermB cs a && posTermB cs b)
  | .or a b => noneInConsts cs (.or a b) || (posTermB cs a && posTermB cs b)
  | .UConst s T => T == .Bool || noneInConsts cs (.UConst s T)
  | t => noneInConsts cs t

set_option linter.internalConstructors false in
theorem posTerm_of_posTermB {cs : List native_String} : ∀ {t : SmtTerm}, posTermB cs t = true → PosTerm cs t := by
  intro t h
  cases t
  case and a b =>
    simp only [posTermB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb⟩
    · exact .apart h
    · exact .and (posTerm_of_posTermB ha) (posTerm_of_posTermB hb)
  case or a b =>
    simp only [posTermB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb⟩
    · exact .apart h
    · exact .or (posTerm_of_posTermB ha) (posTerm_of_posTermB hb)
  case UConst s T =>
    simp only [posTermB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact .const s
    · exact .apart h
  all_goals exact .apart h

/-- The step mentions the constants `cs` only positively (`PosStep`), as a check. -/
def posStepB (cs : List native_String) : Step → Bool
  | .define _ rhs => posTermB cs (__eo_to_smt rhs)
  | .defineGuarded _ g rhs => noneInConsts cs (__eo_to_smt g) && posTermB cs (__eo_to_smt rhs)
  | .enables _ bs => bs.all fun b => posTermB cs (__eo_to_smt b)
  | _ => false

theorem posStep_of_posStepB {cs : List native_String} {st : Step} (h : posStepB cs st = true) :
    PosStep cs st := by
  cases st <;> simp only [posStepB, Bool.and_eq_true, List.all_eq_true, reduceCtorEq] at h
  · exact .define (posTerm_of_posTermB h)
  · exact .defineGuarded h.1 (posTerm_of_posTermB h.2)
  · exact .enables fun b hb => posTerm_of_posTermB (h b hb)

/-- The constant of the step is a Boolean constant. -/
def constBoolB (st : Step) : Bool :=
  match __eo_to_smt st.const with
  | .UConst _ .Bool => true
  | _ => false

theorem constBool_of_constBoolB {st : Step} (h : constBoolB st = true) :
    ∃ s, __eo_to_smt st.const = .UConst s .Bool := by
  unfold constBoolB at h
  split at h
  · next s hs => exact ⟨s, hs⟩
  · cases h

/-- The check of the levels `rank` of the steps: each step that isn't cut mentions the symbols of
no higher level than its own, and where it mentions another of its own, it introduces a Boolean and
mentions those of its level only positively. -/
def levelsB (calls : Term → Bool) (sts : List Step) (rank : native_String → Nat) : Bool :=
  sts.all fun st => cutB calls st || match symName st with
    | none => true
    | some s => sts.all fun st' => match symName st' with
      | none => true
      | some s' => !mentionsB st s' || (decide (rank s' ≤ rank s) &&
          (s' == s || rank s' != rank s || (constBoolB st && posStepB (levelOf rank sts s) st)))

theorem loopsLeveled_of_levelsB {calls : Term → Bool} {sts : List Step} {rank : native_String → Nat}
    (h : levelsB calls sts rank = true) : LoopsLeveled calls sts := by
  refine ⟨rank, fun st hst hc st' hst' s s' hs hs' hm => ?_⟩
  have h1 := List.all_eq_true.mp h st hst
  have hcut : cutB calls st = false := by
    cases st <;> simp only [cutB]
    exact Bool.eq_false_iff.mpr fun hcb => by rw [hc _ _ rfl] at hcb; cases hcb
  rw [hcut, Bool.false_or, hs] at h1
  have h2 := List.all_eq_true.mp h1 st' hst'
  rw [hs'] at h2
  simp only [mentionsB_iff.mpr hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
  refine ⟨h2.1, fun hne heq => ?_⟩
  rcases h2.2 with (h3 | h3) | h3
  · exact absurd h3 hne
  · exact absurd heq h3
  · exact ⟨constBool_of_constBoolB h3.1, posStep_of_posStepB h3.2⟩

/-- The indices of the steps that step `i` mentions, other than itself and than steps of its own
symbol; none for a cut step. -/
def stepEdges (calls : Term → Bool) (sts : List Step) : List (List Nat) :=
  sts.map fun st => if cutB calls st then [] else
    sts.zipIdx.filterMap fun (st', j) => match symName st' with
      | some s' => if symName st != some s' && mentionsB st s' then some j else none
      | none => none

/-- What the steps `seen` reach among `rem`, to the depth `n`. -/
def reachOf (E : List (List Nat)) (rem : List Nat) : Nat → List Nat → List Nat
  | 0, seen => seen
  | n + 1, seen =>
    let nxt := (seen.flatMap fun i => (E[i]?.getD []).filter fun j => rem.contains j && !seen.contains j).eraseDups
    if nxt.isEmpty then seen else reachOf E rem n (seen ++ nxt)

/-- The levels of the steps `rem` from `lvl` on, in rounds, to the depth `n`. -/
def levelRounds (E : List (List Nat)) : Nat → List Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | n + 1, x :: xs, lvl, acc =>
    let rem := x :: xs
    let ready := rem.filter fun i => (E[i]?.getD []).all fun j => !rem.contains j
    let blk := if !ready.isEmpty then ready else
      let R := reachOf E rem rem.length [x]
      let size (z : Nat) := (reachOf E rem rem.length [z]).length
      reachOf E rem rem.length [R.foldl (fun b z => if size z < size b then z else b) x]
    levelRounds E n (rem.filter fun i => !blk.contains i) (lvl + 1) (acc ++ blk.map (·, lvl))

/-- The levels that the rounds give the symbols of the steps. -/
def stepLevels (calls : Term → Bool) (sts : List Step) : native_String → Nat :=
  let lv := levelRounds (stepEdges calls sts) (sts.length + 1) (List.range sts.length) 0 []
  let byName := lv.filterMap fun (i, l) => (sts[i]? >>= symName).map (·, l)
  fun s => (byName.lookup s).getD 0

/-- The check of the levels of the steps, at the levels that the rounds give them. -/
def stepsLeveledB (calls : Term → Bool) (sts : List Step) : Bool :=
  levelsB calls sts (stepLevels calls sts)

/-- **The steps have levels once the loops of the calls are cut**, where the check of their levels
holds. -/
theorem leveled_of_stepsLeveledB {calls : Term → Bool} {sts : List Step}
    (hd : sts.Pairwise fun a b => symName a ≠ symName b) (hi : ∀ st ∈ sts, Introduces st)
    (h : stepsLeveledB calls sts = true) : Leveled (cutLoops calls sts).1 :=
  leveled_cutLoops hd hi (loopsLeveled_of_levelsB h)


/-! ## The steps of the certificate, each of one symbol

`addDefinitions` makes a definition of an instance a step only where no other definition and no step
of `fresh` is of its symbol; so where the steps of `fresh` are each of their own symbol, and each
symbol has one sort, the steps are each of their own symbol (the premise `hd` of
`leveled_of_stepsLeveledB`). -/

theorem addDefinitions_pairwise {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs : List Term} (hd : fresh.Pairwise fun a b => symName a ≠ symName b)
    (hsort : ∀ a b, a ∈ fresh ∨ (∃ t ∈ defs, freshStep "Define" t = .ok a) →
      (∃ t ∈ defs, freshStep "Define" t = .ok b) → symName a = symName b → a.const = b.const) :
    (addDefinitions eqs base fresh defs).Pairwise fun a b => symName a ≠ symName b := by
  unfold addDefinitions
  dsimp only
  generalize hl : List.filterMap _ defs = l
  have hmem : ∀ st ∈ l, ∃ t ∈ defs, freshStep "Define" t = .ok st := fun st h => by
    rw [← hl] at h
    obtain ⟨t, h1, h2⟩ := List.mem_filterMap.mp h
    refine ⟨t, h1, ?_⟩
    split at h2
    · next h3 => rw [h3]; exact congrArg _ (Option.some.inj h2)
    · cases h2
  generalize hq : (fun st : Step => _ && !fresh.any fun x => x.const == st.const) = q
  have hq1 : ∀ st, q st = true → (l.filter (·.const == st.const)).length = 1 ∧
      ∀ x ∈ fresh, x.const ≠ st.const := fun st h => by
    rw [← hq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.any_eq_false] at h
    exact ⟨h.1.2, h.2⟩
  have hfl : ∀ st ∈ l.filter q, st ∈ l ∧ q st = true := fun st h => List.mem_filter.mp h
  have hall : (fresh ++ l.filter q).Pairwise fun a b => symName a ≠ symName b := by
    refine List.pairwise_append.mpr ⟨hd, ?_, ?_⟩
    · refine (once_pairwise l q fun st h => (hq1 st h).1).imp_of_mem fun {a b} h1 h2 hne he => ?_
      exact hne (hsort a b (.inr (hmem a (hfl a h1).1)) (hmem b (hfl b h2).1) he)
    · intro a h1 b h2 he
      exact (hq1 b (hfl b h2).2).2 a h1 (hsort a b (.inl h1) (hmem b (hfl b h2).1) he)
  exact (orderSteps_spec _).1.symm.pairwise hall fun h => h.symm

/-- **The steps of the certificate have levels once the loops of the calls are cut**, where the
steps `fresh` of the rules are each of their own symbol and introduce it, the definitions that
`addDefinitions` takes introduce theirs, each symbol has one sort, and the check of the levels
holds. -/
theorem leveled_addDefinitions {calls : Term → Bool} {eqs : List Equation} {base : List Term}
    {fresh : List Step} {defs : List Term} (hi : ∀ st ∈ fresh, Introduces st)
    (hd : fresh.Pairwise fun a b => symName a ≠ symName b)
    (hdef : ∀ t ∈ defs, ∀ st, freshStep "Define" t = .ok st → Introduces st)
    (hsort : ∀ a b, a ∈ fresh ∨ (∃ t ∈ defs, freshStep "Define" t = .ok a) →
      (∃ t ∈ defs, freshStep "Define" t = .ok b) → symName a = symName b → a.const = b.const)
    (h : stepsLeveledB calls (addDefinitions eqs base fresh defs) = true) :
    Leveled (cutLoops calls (addDefinitions eqs base fresh defs)).1 :=
  leveled_of_stepsLeveledB (addDefinitions_pairwise hd hsort) (fun st hst => by
    rcases addDefinitions_mem hst with h | ⟨t, ht, h⟩
    · exact hi st h
    · exact hdef t ht st h) h


/-! ## One check for the levels

The premises of `leveled_of_stepsLeveledB` that are of each step or of two of them are decided too, so
that the levels rest on one check of the steps: each step introduces its symbol (`freshB` with no
names, `introduces_of_freshB`), no two are of one symbol, and `stepsLeveledB`. `RuleChecker` runs the
same over the steps that `addDefinitions` returns. -/

/-- The steps introduce their symbols, each of its own, and have levels once the loops of the calls
`calls` are cut. -/
def levelsCheckB (calls : Term → Bool) (sts : List Step) : Bool :=
  sts.all (freshB · {}) && decide (sts.Pairwise fun a b => symName a ≠ symName b) &&
    stepsLeveledB calls sts

/-- **The steps have levels once the loops of the calls are cut, where the check of the levels
holds.** -/
theorem leveled_of_levelsCheckB {calls : Term → Bool} {sts : List Step}
    (h : levelsCheckB calls sts = true) : Leveled (cutLoops calls sts).1 := by
  simp only [levelsCheckB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact leveled_of_stepsLeveledB h.1.2 (fun st hst => introduces_of_freshB (h.1.1 st hst)) h.2

end Inox.Rules.Coverage.Gen
