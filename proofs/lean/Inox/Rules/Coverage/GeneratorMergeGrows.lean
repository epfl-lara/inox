/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMergeRank

@[expose] public section

/-!
# The state after a merged block grows the state before the branches

After the block of a merged call, the state that the loop stands for (the clauses of the branches put back,
with the call replaced by its symbol `w`) grows the state before the branches (`grows_virt'`): the block grows
the state of the loop in the context of the block, and the state of the loop stood for a state that grew the
one before the branches.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

theorem forall₂_nil_left {α β : Type} {R : α → β → Prop} {l : List β} (h : List.Forall₂ R [] l) : l = [] := by
  cases h; rfl

/-- A step of the guarded clauses, an implication, is the step of the first clause of its symbol. -/
theorem steps_imp {mk : native_String → Bool} {c : Clauses} {st : native_String × SmtTerm}
    (h : st ∈ c.steps mk) {x : SmtTerm × SmtTerm × Tag} (hx : st.2 = stepTerm x) :
    ∃ z, (clausesOf c.guarded st.1).head? = some z ∧ st.2 = stepTerm z := by
  rcases Clauses.mem_steps.mp h with hp | ⟨hg, -⟩ | ⟨hd, -⟩
  · exact absurd hx (fun e => pathSteps_eq hp _ _ (by rw [e]; rfl))
  · obtain ⟨-, z, hz, hze⟩ := (mem_guardedSteps_iff _ st).mp hg
    exact ⟨z, hz, hze⟩
  · obtain ⟨c, T, rhs, he, -⟩ := defSteps_eq hd
    exact absurd (hx.symm.trans he) (stepTerm_ne_eq x _ _)

section block
variable {L : native_String → Prop}

set_option maxHeartbeats 800000 in
/-- **The state after a merged block grows the state before the branches**: the state that the loop stands
for after the block, with the clauses `TE'` of the branches whose call is replaced by `w`, grows the state
`s6` before the branches, as the state that it stood for before the block did. -/
theorem grows_virt' {kk k0 : Nat} {TE TE' : List (SmtTerm × SmtTerm × Tag)}
    {w : native_String} {s6 s s' : St}
    (hk0 : k0 ≤ s.clauses.guarded.length) (hP : s.clauses.guarded.take k0 = s6.clauses.guarded)
    (hV : Inv2 X (virt k0 TE s)) (hgV : Grows X kk s6 (virt k0 TE s)) (hF : Frozen X L (virt k0 TE s))
    (hpre : ∀ d ∈ s6.clauses.closed, X.hid d = false → L d)
    (hg : Grows (X.block L TE (virt k0 TE s)) s.next s s')
    (hm : s.clauses.meanings <+: s'.clauses.meanings)
    (hnewc : ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → ∃ n, X.idx d = some n ∧ s.next ≤ n)
    (hre : ∀ m ∈ s'.clauses.meanings.drop s.clauses.meanings.length, ∀ d, nameOf m.1 = some d →
      X.made d = true → ∀ n, X.idx d = some n → s.next ≤ n)
    (hdn : ∀ st ∈ defSteps X.made s'.clauses.defs, st ∉ defSteps X.made s.clauses.defs → st.1 ∉ s.clauses.closed)
    (hTE : List.Forall₂ (Repl X L (s.clauses.guarded.take k0) TE s'.clauses.pathNames w) TE TE')
    (hw : w ∈ s'.clauses.closed) (hwn : w ∉ s.clauses.closed) (hwh : X.hid w = false)
    (hkk : kk ≤ s.next) :
    Grows X kk s6 (virt k0 TE' s') := by
  have hss : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed := fun d h => closed_prefix hm h
  have h6s : ∀ d ∈ s6.clauses.closed, d ∈ s.clauses.closed := fun d h => hgV.mem_closed h
  have hP' : s'.clauses.guarded.take k0 = s6.clauses.guarded := by rw [take_of_prefix hg.guarded hk0, hP]
  have hLc : ∀ d, L d → d ∈ s.clauses.closed ∧ X.hid d = false := hF.closed
  refine ⟨Nat.le_trans hgV.next hg.next, ?_, ?_, ?_, ?_, ?_, fun d h => hg.paths d (hgV.paths d h), ?_⟩
  · -- closed
    obtain ⟨l1, e1, hl1⟩ := hgV.closed
    obtain ⟨t, ht⟩ := hm
    have hcl : s'.clauses.closed = s.clauses.closed ++ t.filterMap (fun m => nameOf m.1) := by
      simp only [Clauses.closed, ← ht, List.filterMap_append]
    have htd : s'.clauses.meanings.drop s.clauses.meanings.length = t := by rw [← ht, List.drop_left]
    refine ⟨l1 ++ t.filterMap (fun m => nameOf m.1), ?_, fun d hd hmd n hn => ?_⟩
    · show s'.clauses.closed = _
      rw [hcl, show s.clauses.closed = s6.clauses.closed ++ l1 from e1, List.append_assoc]
    · rcases List.mem_append.mp hd with hd | hd
      · exact hl1 d hd hmd n hn
      · obtain ⟨m, hmt, hmn⟩ := List.mem_filterMap.mp hd
        exact Nat.le_trans hkk (hre m (htd ▸ hmt) d hmn hmd n hn)
  · -- lhs
    intro d hd
    rw [mem_lhs_iff] at hd ⊢
    refine ⟨hd.1, ?_⟩
    show clausesOf (s'.clauses.guarded.take k0 ++ TE' ++ s'.clauses.guarded.drop k0) d ≠ []
    rw [clausesOf_append, clausesOf_append, hP']
    intro e
    simp only [List.append_eq_nil_iff] at e
    exact hd.2 e.1.1
  · -- guarded
    show s6.clauses.guarded <+: s'.clauses.guarded.take k0 ++ TE' ++ s'.clauses.guarded.drop k0
    rw [hP', List.append_assoc]
    exact List.prefix_append _ _
  · -- lhsClosed
    intro d hd hc hpn'
    refine hgV.lhsClosed d ?_ hc (fun h => hpn' (hg.paths d h))
    rw [mem_lhs_iff] at hd ⊢
    refine ⟨hd.1, ?_⟩
    by_cases hH : HeadOf TE d
    · rw [clausesOf_virt]
      intro e
      simp only [List.append_eq_nil_iff] at e
      exact hH e.1.2
    · rw [clausesOf_virt_of hH]
      have hq : clausesOf TE' d = [] := by
        have hf := forall₂_clausesOf (fun x y h => h.head) (c := d) hTE
        rw [show clausesOf TE d = [] from Classical.byContradiction hH] at hf
        exact forall₂_nil_left hf
      have h2 := hd.2
      rw [clausesOf_virt, hq, List.append_nil, ← clausesOf_append, List.take_append_drop] at h2
      have hd' : d ∈ s'.clauses.lhs (X.block L TE (virt k0 TE s)).made :=
        mem_lhs_iff.mpr ⟨block_made.mpr ⟨hd.1, fun h => hH h.2⟩, h2⟩
      exact (mem_lhs_iff.mp (hg.lhsClosed d hd' (h6s d hc) hpn')).2
  · -- rank
    intro ρ0 B0 h0
    obtain ⟨ρ, B, hρ, hB, hagree, hnew⟩ := hgV.rank ρ0 B0 h0
    obtain ⟨ρk, Bk, hk, -, -, -⟩ := hg.rank _ _ (RankOk.block hV hF hρ)
    refine ⟨spliceRank X L s s' ρ ρk B Bk, 2 * B + Bk,
      rankOk_splice hk0 hg.guarded hg.paths hTE hdn hV hρ hF hk hm hnewc hg.news.support
        (fun st h hn => hg.new_step_head h hn) hw hwn hwh, by omega, fun d hd hh => ?_, fun d hd hn hh => ?_⟩
    · have hL := hpre d hd hh
      simp only [spliceRank, hL, ↓reduceIte]
      exact hagree d hd hh
    · unfold spliceRank
      by_cases hL : L d
      · simp only [hL, ↓reduceIte]
        exact hnew d (hLc d hL).1 hn hh
      · simp only [hL, ↓reduceIte]
        split
        · omega
        · split
          · omega
          · omega
  · -- news
    refine ⟨fun q hq hn d hd => ?_, fun st hst hn => ?_, fun st hst hn d hdm hne ho => ?_,
      fun m hm' hn d hdm hne ho => ?_⟩
    · by_cases h : q ∈ s.clauses.paths
      · exact hgV.news.paths q h hn d hd
      · exact fun h' => hg.news.paths q hq h d hd (h6s d h')
    · by_cases h : st ∈ defSteps X.made s.clauses.defs
      · exact hgV.news.defs st h hn
      · exact fun h' => hdn st hst h (h6s _ h')
    · rcases steps_virt' (v := virt k0 TE s) hk0 hg.guarded hg.paths (fun d h => (hLc d h).1) hTE hdn hst with
        h1 | ⟨h1, h2⟩ | ⟨-, x, y, hxy, hx, hy⟩
      · have := hgV.news.support st h1 hn d hdm hne ho
        exact ⟨hss d this.1, this.2⟩
      · by_cases hdm' : (X.block L TE (virt k0 TE s)).made d = true
        · have := hg.news.support st h1 h2 d hdm' hne ho
          exact ⟨this.1, (block_hid_false this.2).1⟩
        · have hL : L d := by
            by_contra hL
            exact hdm' (block_made.mpr ⟨hdm, fun h => hL h.1⟩)
          exact ⟨hss d (hLc d hL).1, (hLc d hL).2⟩
      · rw [hy] at ho
        rcases occurs_stepTerm_repl hxy ho with ho | rfl
        · by_cases h6 : (st.1, stepTerm x) ∈ s6.clauses.steps X.made
          · exfalso
            obtain ⟨z6, hz6, he6⟩ := steps_imp h6 (x := x) rfl
            obtain ⟨z, hz, hze⟩ := steps_imp hst hy
            have hz' : (clausesOf (virt k0 TE' s').clauses.guarded st.1).head? = some z6 := by
              rw [clausesOf_virt, hP']
              cases e : clausesOf s6.clauses.guarded st.1 with
              | nil => rw [e] at hz6; cases hz6
              | cons a as => rw [e] at hz6; simpa using hz6
            rw [hz'] at hz
            cases hz
            exact hn (by rw [show st = (st.1, stepTerm x) from Prod.ext rfl (hze.trans he6.symm)]; exact h6)
          · have := hgV.news.support _ hx h6 d hdm hne ho
            exact ⟨hss d this.1, this.2⟩
        · exact ⟨hw, hwh⟩
    · by_cases h : m ∈ s.clauses.meanings
      · have := hgV.news.msupport m h hn d hdm hne ho
        exact ⟨hss d this.1, this.2⟩
      · by_cases hdm' : (X.block L TE (virt k0 TE s)).made d = true
        · have := hg.news.msupport m hm' h d hdm' hne ho
          exact ⟨this.1, (block_hid_false this.2).1⟩
        · have hL : L d := by
            by_contra hL
            exact hdm' (block_made.mpr ⟨hdm, fun h => hL h.1⟩)
          exact ⟨hss d (hLc d hL).1, (hLc d hL).2⟩

end block

end Inox.Rules.Coverage.Gen
