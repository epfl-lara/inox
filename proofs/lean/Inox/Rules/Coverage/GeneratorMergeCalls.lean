/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMergeStep

@[expose] public section

/-!
# The merge of the calls of the branches keeps the state

`mergeCalls_levels`: from the state `s10` after the branches of a conditional, whose clauses are those of the
state `s6` before them followed by those of the branches, the merge of the calls keeps the invariant, and the
state grows from `s6` (not from `s10`, as the clauses of the branches are rewritten).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

/-- A symbol whose meaning a run stores, of fresh symbols only, is fresh in it. -/
theorem newc_of_meanings {o : Ops} (hG : Good2 o X) {s s' : St} (hpre : s.clauses.meanings <+: s'.clauses.meanings)
    (hmn : ∀ m ∈ s'.clauses.meanings.drop s.clauses.meanings.length,
      False ∨ ∃ n pfx T, pfx ≠ "neg-inst" ∧ s.next ≤ n ∧ n < s'.next ∧ m.1 = o.fresh n pfx T) :
    ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → ∃ m ∈ s'.clauses.meanings.drop s.clauses.meanings.length,
      nameOf m.1 = some d ∧ ∃ n pfx T, pfx ≠ "neg-inst" ∧ s.next ≤ n ∧ X.idx d = some n ∧ o.fresh n pfx T = .UConst d T := by
  intro d hd hn
  obtain ⟨m, hm, hmd⟩ := List.mem_filterMap.mp hd
  obtain ⟨t, ht⟩ := hpre
  rw [← ht] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd (List.mem_filterMap.mpr ⟨m, hm, hmd⟩) hn
  · have hm' : m ∈ s'.clauses.meanings.drop s.clauses.meanings.length := by rw [← ht, List.drop_left]; exact hm
    refine ⟨m, hm', hmd, ?_⟩
    rcases hmn m hm' with h | ⟨n, pfx, T, hp, hn', -, he⟩
    · exact h.elim
    · obtain ⟨d', hd', hi⟩ := hG.fresh n pfx T
      rw [he, hd'] at hmd
      cases hmd
      exact ⟨n, pfx, T, hp, hn', hi, hd'⟩

/-! ## The invariant of the merge loop at its start -/

theorem loopInv_start {o : Ops} (hG : Good2 o X) {k k1 : Nat} {s6 s10 : St}
    (h6 : Inv2 X s6) (h10 : Inv2 X s10) (g : Grows X s6.next s6 s10) (hk : k ≤ s6.next)
    (hrun : RunOk o (fun _ => False) s6 s10) (hbr : s10.builds = s6.builds) (hrd : s10.reads = s6.reads)
    (h01 : s6.clauses.guarded.length ≤ k1)
    {PT PE : SmtTerm → Prop}
    (hT : ∀ x ∈ (s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length), PT x.1)
    (hE : ∀ x ∈ s10.clauses.guarded.drop k1, PE x.1) :
    LoopInv X k s6 s10 PT PE (fun d => d ∈ s6.clauses.closed ∧ X.hid d = false)
      (toMerge o ((s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length))
        (s10.clauses.guarded.drop k1)) []
      ((s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length))
      (s10.clauses.guarded.drop k1)
      { s10 with clauses := { s10.clauses with guarded := s10.clauses.guarded.take s6.clauses.guarded.length } } := by
  have hpre6 := g.guarded
  have hk0 := hpre6.length_le
  have htk : s10.clauses.guarded.take s6.clauses.guarded.length = s6.clauses.guarded :=
    (List.prefix_iff_eq_take.mp hpre6).symm
  have hTE : (s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length) ++
      s10.clauses.guarded.drop k1 = s10.clauses.guarded.drop s6.clauses.guarded.length := by
    have : s10.clauses.guarded.drop k1 =
        (s10.clauses.guarded.drop s6.clauses.guarded.length).drop (k1 - s6.clauses.guarded.length) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]
  have hV0 : virt s6.clauses.guarded.length
      ((s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length) ++
        s10.clauses.guarded.drop k1)
      { s10 with clauses := { s10.clauses with guarded := s10.clauses.guarded.take s6.clauses.guarded.length } } = s10 := by
    rw [hTE]
    unfold virt
    have hd0 : (s10.clauses.guarded.take s6.clauses.guarded.length).drop s6.clauses.guarded.length = [] := by
      simp
    simp only [List.take_take, Nat.min_self, hd0, List.append_nil, List.take_append_drop]
  have hmemTE : ∀ x ∈ (s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length) ++
      s10.clauses.guarded.drop k1, x ∈ s10.clauses.guarded.drop s6.clauses.guarded.length := fun x hx => hTE ▸ hx
  have hmem : ∀ x ∈ (s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length) ++
      s10.clauses.guarded.drop k1, x ∈ s10.clauses.guarded := fun x hx => List.mem_of_mem_drop (hmemTE x hx)
  have hmemT : ∀ x ∈ (s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length),
      x ∈ s10.clauses.guarded := fun x hx => hmem x (List.mem_append_left _ hx)
  have hmemE : ∀ x ∈ s10.clauses.guarded.drop k1, x ∈ s10.clauses.guarded :=
    fun x hx => hmem x (List.mem_append_right _ hx)
  have hout : ∀ {t}, Free (Unclosed X s6) t → Free (Outside X fun d => d ∈ s6.clauses.closed ∧ X.hid d = false) t :=
    fun h => Free.outside h fun _ _ _ hc hh => ⟨hc, hh⟩
  -- a call of the branches
  have hcallT : ∀ {gs : List (SmtTerm × SmtTerm × Tag)}, (∀ x ∈ gs, x ∈ s10.clauses.guarded) →
      ∀ y ∈ callsOf o gs, Known X s10 y.1 ∧ X.isCall y.1 = true ∧ ∀ b ∈ y.2, Free (Unclosed X s10) b := by
    intro gs hgs y hy
    obtain ⟨x, hx, hh, hf⟩ := mem_callsOf hy
    obtain ⟨hsub, hc⟩ := mem_fnCalls hf
    rw [hG.call] at hc
    refine ⟨h10.calls x (hgs x hx) hh _ hsub hc, hc, fun b hb => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (callsOf_blockers hy).2 b hb
    exact h10.guards z (hgs z hz)
  have hpairs : ∀ y ∈ toMerge o ((s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length))
      (s10.clauses.guarded.drop k1), (Known X s10 y.1.1 ∧ X.isCall y.1.1 = true ∧ ∀ b ∈ y.1.2, Free (Unclosed X s10) b) ∧
      (Known X s10 y.2.1 ∧ X.isCall y.2.1 = true ∧ ∀ b ∈ y.2.2, Free (Unclosed X s10) b) :=
    fun y hy => ⟨hcallT hmemT _ (mem_toMerge hy).1, hcallT hmemE _ (mem_toMerge hy).2⟩
  have hnoteq : ∀ {t}, X.isCall t = true → ∀ a b, t ≠ .eq a b := fun h a b e => by
    rw [e] at h; simp [Ctx.isCall] at h
  have hheadc : ∀ {t}, X.isCall t = true → ∀ d, X.made d = true → ¬ Occurs d (spineOf t).1 := by
    intro t h d hm ho
    obtain ⟨f, T, hf, hmf, -⟩ := hG.callHead t h
    rw [hf] at ho
    rw [occurs_uconst ho] at hm
    rw [hm] at hmf; cases hmf
  have hnewc := newc_of_meanings hG hrun.meaningsPre hrun.meanings
  refine {
    take := by show (s10.clauses.guarded.take _).take _ = _; rw [List.take_take, Nat.min_self, htk]
    inv := by rw [hV0]; exact h10
    grows := by rw [hV0]; exact g.weaken hk
    next := Nat.le_refl _
    mono := List.prefix_refl _
    pathsMono := fun _ h => h
    lhsMono := fun d h => by rw [hV0]; exact h
    frozen := by rw [hV0]; exact frozen_pre h6 g hrun.meaningsPre
    pre := fun d h hh => ⟨h, hh⟩
    blocks := fun d hd hn _ => absurd hd hn
    fresh := fun d hd h6c n hn => by
      obtain ⟨-, -, -, n', -, -, -, hle, hi, -⟩ := hnewc d hd h6c
      rw [hn] at hi; cases hi; exact hle
    builds := fun x hx => hout (h6.builds x (hbr ▸ hx)).unclosed
    reads := fun x hx => hout (h6.reads x (hrd ▸ hx)).unclosed
    calls := fun x hx hh u hu hc => by
      have hx' : x ∈ s6.clauses.guarded := by rw [← htk]; exact hx
      exact hout (h6.calls x hx' hh u hu hc).unclosed
    guards := fun x hx => by
      have hx' : x ∈ s6.clauses.guarded := by rw [← htk]; exact hx
      exact hout (h6.guards x hx')
    pend := fun c hFc h6c => absurd hFc.1 h6c
    preHeads := fun x hx c hd hm hc6 => by
      by_cases hpn : c ∈ s10.clauses.pathNames
      · exact .inr hpn
      · left
        have hl : c ∈ s10.clauses.lhs X.made := by
          refine mem_lhs_iff.mpr ⟨hm, List.ne_nil_of_mem (a := x) (List.mem_filter.mpr ⟨hmem x hx, by simp [hd]⟩)⟩
        exact (mem_lhs_iff.mp (g.lhsClosed c hl hc6 hpn)).2
    teHeads := fun x hx => h10.heads x (hmem x hx)
    hidTE := fun x hx hh => hrun.hidden x (hmemTE x hx) hh
    lhsBlk := fun c _ _ _ _ _ hne => by
      exfalso; apply hne
      show clausesOf ((s10.clauses.guarded.take _).drop _) c = []
      have hd0 : (s10.clauses.guarded.take s6.clauses.guarded.length).drop s6.clauses.guarded.length = [] := by simp
      rw [hd0]; rfl
    defsC := fun st hst hc hh => by
      refine ⟨Classical.byContradiction fun h6c => ?_, hh⟩
      obtain ⟨m, -, hmd, n', pfx, T', hp, hle, hi, hfe⟩ := hnewc st.1 hc h6c
      obtain ⟨x, hx, c, T, rhs, hxe, hmc, rfl⟩ := mem_defSteps hst
      obtain ⟨t, ht⟩ := hrun.defsPre
      rw [← ht] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have hst6 : (c, x.1) ∈ defSteps X.made s6.clauses.defs :=
          List.mem_filterMap.mpr ⟨x, hx, by rw [hxe]; simp [hmc]⟩
        have := h6.defsLt _ hst6 n' hi
        omega
      · have hx' : x ∈ s10.clauses.defs.drop s6.clauses.defs.length := by rw [← ht, List.drop_left]; exact hx
        obtain ⟨n, T2, -, -, he⟩ := hrun.defs x hx' c T rhs hxe
        exact hp (hG.freshName _ _ _ _ _ _ c hfe (by
          obtain ⟨d', hd', -⟩ := hG.fresh n "neg-inst" T2
          rw [hd'] at he ⊢; cases he; rfl))
    pairs := fun y hy => by
      obtain ⟨h1, h2⟩ := mem_toMerge hy
      obtain ⟨hne1, hb1⟩ := callsOf_blockers h1
      obtain ⟨hne2, hb2⟩ := callsOf_blockers h2
      refine ⟨hne1, fun b hb => ?_, hne2, fun b hb => ?_⟩
      · obtain ⟨z, hz, rfl⟩ := hb1 b hb; exact hT z hz
      · obtain ⟨z, hz, rfl⟩ := hb2 b hb; exact hE z hz
    known := fun y hy => by rw [hV0]; exact ⟨(hpairs y hy).1.1, (hpairs y hy).2.1⟩
    heads := fun y hy d hm ho => by
      exfalso
      rcases ho with ho | ho
      · exact hheadc (hpairs y hy).1.2.1 d hm ho
      · exact hheadc (hpairs y hy).2.2.1 d hm ho
    blockers := fun y hy b hb => by
      rw [hV0]
      rcases List.mem_append.mp hb with hb | hb
      · exact (hpairs y hy).1.2.2 b hb
      · exact (hpairs y hy).2.2.2 b hb
    mbs := fun e he => by cases he
    shape := fun y hy => ⟨hnoteq (hpairs y hy).1.2.1, hnoteq (hpairs y hy).2.2.1⟩ }

/-! ## The merge of the calls -/

/-- **The merge of the calls of the branches keeps the state**: from the state `s10` after the branches, whose
guarded clauses are those of the state `s6` before them, then those of the then-branch up to `k1`, then those of
the else-branch, the merge keeps the invariant, and the state grows from `s6`. -/
theorem mergeCalls_levels {o : Ops} (hG : Good2 o X) {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ X' : Ctx, Good2 o X' → RecOk X' r)
    (hrk : ∀ q a, RK o (fun _ => False) (fun _ => False) 0 (r q a) (fun _ => True))
    {k k1 : Nat} {s6 s10 : St} {cond : SmtTerm}
    (h6 : Inv2 X s6) (h10 : Inv2 X s10) (g : Grows X s6.next s6 s10) (hk : k ≤ s6.next)
    (hrun : RunOk o (fun _ => False) s6 s10) (hbr : s10.builds = s6.builds) (hrd : s10.reads = s6.reads)
    (hcond : Known X s6 cond)
    (h01 : s6.clauses.guarded.length ≤ k1)
    {PT PE : SmtTerm → Prop} (hPT : ∀ t, PT t → ∃ d U, t = SmtTerm.UConst d U)
    (hPE : ∀ t, PE t → ∃ d U, t = SmtTerm.UConst d U) (hdisj : ∀ t e, PT t → PE e → t ≠ e)
    (hT : ∀ x ∈ (s10.clauses.guarded.drop s6.clauses.guarded.length).take (k1 - s6.clauses.guarded.length), PT x.1)
    (hE : ∀ x ∈ s10.clauses.guarded.drop k1, PE x.1) :
    Inv2 X (G.mergeCalls o r cond s6.clauses.guarded.length k1 s10).2 ∧
      Grows X k s6 (G.mergeCalls o r cond s6.clauses.guarded.length k1 s10).2 ∧
      s10.next ≤ (G.mergeCalls o r cond s6.clauses.guarded.length k1 s10).2.next ∧
      s10.clauses.meanings <+: (G.mergeCalls o r cond s6.clauses.guarded.length k1 s10).2.clauses.meanings ∧
      (∀ d ∈ s10.clauses.lhs X.made, d ∈ (G.mergeCalls o r cond s6.clauses.guarded.length k1 s10).2.clauses.lhs X.made) ∧
      (∀ d ∈ s10.clauses.pathNames, d ∈ (G.mergeCalls o r cond s6.clauses.guarded.length k1 s10).2.clauses.pathNames) := by
  unfold G.mergeCalls
  rw [run_bind, run_get]
  dsimp only
  split
  · rw [run_pure]
    exact ⟨h10, g.weaken hk, Nat.le_refl _, List.prefix_refl _, fun _ h => h, fun _ h => h⟩
  rw [run_bind, run_modifyC, run_bind]
  have h0 := loopInv_start hG h6 h10 g hk hrun hbr hrd h01 hT hE
  obtain ⟨Fz', rest', mb', hL⟩ := loopInv_mergeLoop hG hr hrk h6 hcond hk hPT hPE hdisj _ _ [] _ _ _ _ h0
  generalize G.mergeLoop o r cond s10.clauses.meanings _ _ [] _ _ _ = res at hL
  obtain ⟨⟨T', E'⟩, sL⟩ := res
  dsimp only at hL ⊢
  rw [run_modifyC]
  have htk : s10.clauses.guarded.take s6.clauses.guarded.length = s6.clauses.guarded :=
    (List.prefix_iff_eq_take.mp g.guarded).symm
  have hfin : ({ sL with clauses := { sL.clauses with guarded := (s10.clauses.guarded.take s6.clauses.guarded.length ++
      T' ++ E' ++ sL.clauses.guarded.drop s6.clauses.guarded.length) } } : St) =
      virt s6.clauses.guarded.length (T' ++ E') sL := by
    unfold virt
    rw [hL.take, htk, List.append_assoc s6.clauses.guarded T' E']
  rw [hfin]
  exact ⟨hL.inv, hL.grows, hL.next, hL.mono, hL.lhsMono, hL.pathsMono⟩

end Inox.Rules.Coverage.Gen
