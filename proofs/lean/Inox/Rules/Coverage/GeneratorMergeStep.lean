/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMergePairs

@[expose] public section

/-!
# One merged pair keeps the invariant of the merge loop

- After the block of a merged pair, the symbols frozen before, and those whose meaning the block stores,
  are frozen (`frozen_virt'`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx} {L : native_String → Prop} {TE : List (SmtTerm × SmtTerm × Tag)}

/-- What a new step of the block, or a new meaning, reads, in the context of the block, is frozen or closed in
the block. -/
theorem block_read {v s' : St} {d : native_String} (hm : X.made d = true)
    (h : (X.block L TE v).made d = true → d ∈ s'.clauses.closed ∧ (X.block L TE v).hid d = false) :
    L d ∨ (d ∈ s'.clauses.closed ∧ d ∉ v.clauses.closed ∧ X.hid d = false) := by
  by_cases hL : L d
  · exact .inl hL
  have hm' : (X.block L TE v).made d = true := block_made.mpr ⟨hm, fun h => hL h.1⟩
  obtain ⟨hc, hh⟩ := h hm'
  obtain ⟨hh, hL'⟩ := block_hid_false hh
  rcases hL' with hL' | ⟨hn, -⟩
  · exact absurd hL' hL
  · exact .inr ⟨hc, hn, hh⟩

/-- **After the block of a merged pair, the symbols frozen before and those closed in the block are
frozen.** -/
theorem frozen_virt' {k0 : Nat} {TE' : List (SmtTerm × SmtTerm × Tag)} {w : native_String} {s s' : St}
    (hk0 : k0 ≤ s.clauses.guarded.length)
    (hV : Inv2 X (virt k0 TE s)) (hF : Frozen X L (virt k0 TE s))
    (hg : Grows (X.block L TE (virt k0 TE s)) s.next s s')
    (hm : s.clauses.meanings <+: s'.clauses.meanings)
    (hnewc : ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → ∃ n, X.idx d = some n ∧ s.next ≤ n)
    (hdn : ∀ st ∈ defSteps X.made s'.clauses.defs, st ∉ defSteps X.made s.clauses.defs → st.1 ∉ s.clauses.closed)
    (hTE : List.Forall₂ (Repl X L (s.clauses.guarded.take k0) TE s'.clauses.pathNames w) TE TE') :
    Frozen X (fun d => L d ∨ (d ∈ s'.clauses.closed ∧ d ∉ s.clauses.closed ∧ X.hid d = false))
      (virt k0 TE' s') := by
  have hLc : ∀ d, L d → d ∈ s.clauses.closed := fun d h => (hF.closed d h).1
  have hnew : ∀ {d}, d ∉ s.clauses.closed → ∀ {st : native_String × SmtTerm},
      st ∈ (virt k0 TE s).clauses.steps X.made → st.1 = d → d ∈ s'.clauses.closed → False := by
    intro d hd st hst he hc
    obtain ⟨n, hi, hn⟩ := hnewc d hc hd
    have := hV.step_idx hst (he ▸ hi)
    have : (virt k0 TE s).next = s.next := rfl
    omega
  refine ⟨fun d h => ?_, fun st hst hL d hd hne ho => ?_, fun i hi s0 hs0 hn hL d hd hne ho => ?_⟩
  · rcases h with h | ⟨h1, _, h3⟩
    · have := hF.closed d h
      exact ⟨closed_prefix hm this.1, this.2⟩
    · exact ⟨h1, h3⟩
  · rcases steps_virt' hk0 hg.guarded hg.paths hLc hTE hdn hst with h | ⟨h, hn⟩ | ⟨hnL, x, y, -, hx, -⟩
    · rcases hL with hL | ⟨hc, hn, -⟩
      · exact .inl (hF.steps st h hL d hd hne ho)
      · exact (hnew hn h rfl hc).elim
    · exact block_read hd fun hm' => hg.news.support st h hn d hm' hne ho
    · rcases hL with hL | ⟨hc, hn, -⟩
      · exact absurd hL hnL
      · exact (hnew hn hx rfl hc).elim
  · have hi' : i < s'.clauses.meanings.length := hi
    by_cases hlt : i < s.clauses.meanings.length
    · have he : s'.clauses.meanings[i] = s.clauses.meanings[i] := (hm.getElem hlt).symm
      have hs0' : nameOf s.clauses.meanings[i].1 = some s0 := by rw [← he]; exact hs0
      have hsc : s0 ∈ s.clauses.closed := mem_closed_of_nameOf hlt hs0'
      rcases hL with hL | ⟨-, hn', -⟩
      · have hn2 : s0 ∉ closedTake (virt k0 TE s).clauses i := by
          have := closedTake_prefix (c := s.clauses) (c' := s'.clauses) hm (Nat.le_of_lt hlt)
          intro h; exact hn (by show s0 ∈ closedTake s'.clauses i; rw [this]; exact h)
        exact .inl (hF.firsts i hlt s0 hs0' hn2 hL d hd hne (by show Occurs d s.clauses.meanings[i].2; rw [← he]; exact ho))
      · exact absurd hsc hn'
    · have hnm : s'.clauses.meanings[i] ∉ s.clauses.meanings := by
        intro hmem
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
        have hsc : s0 ∈ s.clauses.closed := List.mem_filterMap.mpr ⟨_, hmem, hs0⟩
        exact hn (closed_sub_closedTake (c := s.clauses) (c' := s'.clauses) hm (by omega) hsc)
      exact block_read hd fun hm' => hg.news.msupport _ (List.getElem_mem hi') hnm d hm'
        (by show nameOf s'.clauses.meanings[i].1 ≠ some d; rw [show nameOf s'.clauses.meanings[i].1 = some s0 from hs0]
            exact fun h => hne (Option.some.inj h).symm) ho

/-! ## Replaced terms -/

theorem withArgsOf_args' (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

/-- What a term with an occurrence of `a` mentions, `a` does. -/
theorem occurs_of_occursT {a : SmtTerm} {d : native_String} :
    ∀ {n : Nat} {t : SmtTerm}, occursT a n t = true → Occurs d a → Occurs d t
  | 0, _, h, _ => by simp [occursT] at h
  | n + 1, t, h, ho => by
    rw [occursT_succ] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [eq_of_beq h]; exact ho
    · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
      exact mentionsName_of_arg hs (occurs_of_occursT h ho)

/-- A term in which something was replaced by `w` mentions `w`. -/
theorem occurs_replaceT_ne {a : SmtTerm} {w : native_String} {T : SmtType} :
    ∀ {n : Nat} {t : SmtTerm}, replaceT a (.UConst w T) n t ≠ t → Occurs w (replaceT a (.UConst w T) n t)
  | 0, _, h => absurd rfl h
  | n + 1, t, h => by
    rw [replaceT_succ] at h ⊢
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte]; simp [Occurs, mentionsName]
    · simp only [hta, ↓reduceIte] at h ⊢
      have hl : ((argsOf t).map (replaceT a (.UConst w T) n)).length = (argsOf t).length := by simp
      by_cases h0 : argsOf t = []
      · rw [withArgsOf_of_nil _ _ h0] at h; exact absurd rfl h
      have hne : ∃ s ∈ argsOf t, replaceT a (.UConst w T) n s ≠ s := by
        by_contra hc
        simp only [not_exists, not_and, Decidable.not_not] at hc
        apply h
        rw [List.map_congr_left hc, List.map_id', withArgsOf_args']
      obtain ⟨s, hs, hsn⟩ := hne
      have h0' : argsOf (withArgsOf t ((argsOf t).map (replaceT a (.UConst w T) n))) ≠ [] := by
        rw [argsOf_withArgsOf _ _ hl]; simpa using h0
      unfold Occurs
      rw [mentionsName_eq_any h0', argsOf_withArgsOf _ _ hl, List.any_map]
      exact List.any_eq_true.mpr ⟨s, hs, occurs_replaceT_ne hsn⟩

/-- A pending call with something replaced by `w` doesn't occur in a term that doesn't mention `w`, where the
call didn't. -/
theorem occursT_replaced {a b t : SmtTerm} {w : native_String} {T : SmtType} {n m : Nat} (hb : occursT b n t = false)
    (hw : ¬ Occurs w t) : occursT (replaceT a (.UConst w T) m b) n t = false := by
  by_cases he : replaceT a (.UConst w T) m b = b
  · rw [he]; exact hb
  · cases e : occursT (replaceT a (.UConst w T) m b) n t
    · rfl
    · exact absurd (occurs_of_occursT e (occurs_replaceT_ne he)) hw

/-- The function of a replaced term is that of the term, or the symbol it is replaced by. -/
theorem occurs_spineOf_replaceT {a : SmtTerm} {w : native_String} {T : SmtType} {d : native_String} :
    ∀ {n : Nat} {t : SmtTerm}, Occurs d (spineOf (replaceT a (.UConst w T) n t)).1 → Occurs d (spineOf t).1 ∨ d = w
  | 0, _, h => .inl h
  | n + 1, t, h => by
    rw [replaceT_succ] at h
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at h
      exact .inr (occurs_uconst h)
    · simp only [hta, ↓reduceIte] at h
      by_cases happ : ∃ f x, t = .Apply f x
      · obtain ⟨f, x, rfl⟩ := happ
        exact occurs_spineOf_replaceT (n := n) (t := f) h
      · have hna : ∀ f x, t ≠ .Apply f x := fun f x e => happ ⟨f, x, e⟩
        rw [spineOf_of_not_apply (withArgsOf_not_apply _ hna)] at h
        rw [spineOf_of_not_apply hna]
        exact occurs_replaceT (a := a) (n := n + 1) (by rw [replaceT_succ]; simp only [hta, ↓reduceIte]; exact h)

/-- The symbols of the guarded clauses before and after a block, with the clauses of the branches replaced. -/
theorem lhs_virt' {R : SmtTerm × SmtTerm × Tag → SmtTerm × SmtTerm × Tag → Prop}
    (hR : ∀ x y, R x y → defName y.2.1 = defName x.2.1) {mk : native_String → Bool} {k0 : Nat}
    {TE' : List (SmtTerm × SmtTerm × Tag)} {s s' : St} (hk0 : k0 ≤ s.clauses.guarded.length)
    (hg : s.clauses.guarded <+: s'.clauses.guarded) (h : List.Forall₂ R TE TE') {d : native_String}
    (hd : d ∈ (virt k0 TE s).clauses.lhs mk) : d ∈ (virt k0 TE' s').clauses.lhs mk := by
  rw [mem_lhs_iff, clausesOf_virt] at hd ⊢
  refine ⟨hd.1, fun he => hd.2 ?_⟩
  have hP : s'.clauses.guarded.take k0 = s.clauses.guarded.take k0 := take_of_prefix hg hk0
  have hl := (forall₂_clausesOf hR (c := d) h).length_eq
  obtain ⟨t, ht⟩ := hg
  have hD : s'.clauses.guarded.drop k0 = s.clauses.guarded.drop k0 ++ t := by
    rw [← ht, List.drop_append_of_le_length hk0]
  rw [hP, hD, clausesOf_append] at he
  simp only [List.append_eq_nil_iff] at he ⊢
  exact ⟨⟨he.1.1, List.eq_nil_of_length_eq_zero (by rw [hl, he.1.2]; rfl)⟩, he.2.1⟩

/-! ## Mentions in the context of a block -/

theorem of_outside {L : native_String → Prop} {t : SmtTerm} (h : Free (Outside X L) t) {d : native_String}
    (hm : X.made d = true) (ho : Occurs d t) : L d := by
  by_contra hn
  exact not_occurs_of_free (Free.mono (fun u hu => ⟨hu.1, d, hu.2.2, hm, hn⟩) h) ho

/-- What a term of no symbol of no stored meaning mentions has a stored meaning and isn't hidden. -/
theorem closed_of_free {s : St} {t : SmtTerm} (h : Free (Unclosed X s) t) {d : native_String}
    (hm : X.made d = true) (ho : Occurs d t) : d ∈ s.clauses.closed ∧ X.hid d = false :=
  of_outside (L := fun d => d ∈ s.clauses.closed ∧ X.hid d = false) (Free.outside h fun _ _ _ h1 h2 => ⟨h1, h2⟩) hm ho

theorem free_unclosed_mono {s s' : St} (h : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed) {t : SmtTerm}
    (ht : Free (Unclosed X s) t) : Free (Unclosed X s') t :=
  Free.mono (fun _ ⟨h0, hb, d, hmd, hm, hc⟩ => ⟨h0, hb, d, hmd, hm, hc.imp (fun h' hd => h' (h d hd)) id⟩) ht

variable {k0 : Nat}

/-- A term of the state that the loop stands for that mentions only symbols of `L` is of the state of
the loop in the context of the block. -/
theorem unclosed_to_block {s : St} {t : SmtTerm} (h : Free (Unclosed X (virt k0 TE s)) t)
    (hL : ∀ d, X.made d = true → Occurs d t → d ∈ s.clauses.closed → X.hid d = false → L d) :
    Free (Unclosed (X.block L TE (virt k0 TE s)) s) t :=
  Free.mono (fun _ hu => unclosed_block rfl hu) (Free.or h (Free.outside h hL))

theorem known_to_block {s : St} {t : SmtTerm} (h : Known X (virt k0 TE s) t)
    (hL : ∀ d, X.made d = true → Occurs d t → d ∈ s.clauses.closed → X.hid d = false → L d) :
    Known (X.block L TE (virt k0 TE s)) s t :=
  Known.to_block h (Free.outside h.unclosed hL)

/-- What a term of the state after the block, in its context, mentions is frozen or closed in the block. -/
theorem outside_of_block {v s' : St} {t : SmtTerm} (h : Free (Unclosed (X.block L TE v) s') t) :
    Free (Outside X (fun d => L d ∨ (d ∈ s'.clauses.closed ∧ d ∉ v.clauses.closed ∧ X.hid d = false))) t := by
  refine Free.mono (fun u ⟨h0, d, hmd, hm, hn⟩ => ?_) h
  have hnb : ∀ b, u ≠ .Boolean b := fun b e => by subst e; simp [mentionsName] at hmd
  refine ⟨h0, hnb, d, hmd, ?_, ?_⟩
  · exact block_made.mpr ⟨hm, fun h' => hn (.inl h'.1)⟩
  · by_cases hc : d ∈ s'.clauses.closed
    · right
      cases e : (X.block L TE v).hid d
      · exfalso
        exact hn (block_read hm fun _ => ⟨hc, e⟩)
      · rfl
    · exact .inl hc

/-- A term of the state after the block, in its context, is of the state after the block. -/
theorem unclosed_of_block' {v s' : St} {t : SmtTerm} (hv : ∀ d, L d → d ∈ s'.clauses.closed ∧ X.hid d = false)
    (h : Free (Unclosed (X.block L TE v) s') t) : Free (Unclosed X s') t := by
  refine Free.mono (fun u ⟨h0, hb, d, hmd, hm, hn⟩ => ⟨h0, hb, d, hmd, ?_, ?_⟩) h
  · by_cases hL : L d
    · exfalso
      obtain ⟨hc, hh⟩ := hv d hL
      rcases hn with hn | hn
      · exact hn hc
      · rw [hh] at hn; cases hn
    · exact block_made.mpr ⟨hm, fun h' => hL h'.1⟩
  · rcases hn with hn | hn
    · exact .inl hn
    · exact .inr (by simp [Ctx.block, hn])

theorem Ctx.idx_of_made {d : native_String} (h : X.made d = true) : ∃ n, X.idx d = some n := by
  unfold Ctx.made at h
  split at h
  · next n e => exact ⟨n, e⟩
  · cases h

theorem defName_some {t : SmtTerm} {c : native_String} (h : defName t = some c) :
    ∃ T rhs, t = .eq (.UConst c T) rhs := by
  unfold defName at h
  split at h
  · next c' T rhs => cases h; exact ⟨T, rhs, rfl⟩
  · cases h

theorem replaceT_ne_eq {a b : SmtTerm} (hb : ∀ x y, b ≠ .eq x y) :
    ∀ (n : Nat) {t : SmtTerm}, (∀ x y, t ≠ .eq x y) → ∀ x y, replaceT a b n t ≠ .eq x y
  | 0, _, ht => ht
  | n + 1, t, ht => by
    intro x y e
    rw [replaceT_succ] at e
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at e; exact hb x y e
    · simp only [hta, ↓reduceIte] at e
      cases t <;> simp only [withArgsOf, reduceCtorEq] at e
      exact ht _ _ rfl

/-! ## The block of a pair keeps the state -/

/-- **The block of a merged pair keeps the state**, where its blockers, the blockers merged before, the
conditionals of its arguments and the function of its call are known: its call is a fresh symbol whose
meaning it stores. -/
theorem okAt_pairBlock {o : Ops} (hG : Good2 o X) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : RecOk X r)
    {s : St} (hs : Inv2 X s) {cond tc ec : SmtTerm} {mb : List (List SmtTerm × SmtTerm)} {bl : List SmtTerm}
    (hbl : Free (Unclosed X s) (orC bl)) (hne : ∀ c T, orC bl ≠ .UConst c T)
    (hmb : ∀ e ∈ mb, Free (Unclosed X s) e.2)
    (hargs : ∀ p ∈ (spineOf tc).2.zip (spineOf ec).2, Known X s (ifC cond p.1 p.2))
    (hhead : Known X s (spineOf tc).1) :
    OkAt X s.next s (G.pairBlock o r cond mb tc ec bl) (fun s' p => ∃ w U, FreshAt X s p.1 w U ∧
      p.1 = o.fresh s.next "call" U ∧ Known X s' p.1 ∧ w ∈ s'.clauses.closed ∧
      ∀ e ∈ p.2, e ∈ mb ∨ Free (Unclosed X s') e.2) := by
  unfold G.pairBlock
  refine okAt_bind (okAt_fresh hG hs "call" (o.sortOf tc)) fun s1 v hs1 g1 ⟨w, f, n1, c1, fe⟩ => ?_
  have hk1 : s.next ≤ s1.next := g1.next
  refine okAt_bind' (okAt_mergedBlocker (k := s1.next) hG hs1 (Nat.le_refl _) (free_unclosed_grows g1 hbl) hne
    (fun e he => free_unclosed_grows g1 (hmb e he))) hk1 fun s2 bp hs2 g2 ⟨hbm, hmb'⟩ => ?_
  obtain ⟨bm, mb'⟩ := bp
  have g12 := (g1.weaken (Nat.le_refl _)).trans (g2.weaken hk1)
  refine okAt_bind' (okAt_mergedArgs (k := s1.next) hG hr _ hs2 g2.next hbm
    (fun p hp => (hargs p hp).grows g12)) hk1 fun s3 args hs3 g3 hargs3 => ?_
  have g23 := g2.trans g3
  have g13 := g12.trans (g3.weaken hk1)
  have hnc : w ∉ s3.clauses.closed := by
    intro h
    obtain ⟨l, hl, hl'⟩ := g23.closed
    rw [hl] at h
    rcases List.mem_append.mp h with h | h
    · exact f.notClosed (by rw [← c1]; exact h)
    · have := hl' w h f.made _ f.idx
      omega
  have hcall : Known X s3 (args.foldl .Apply (spineOf tc).1) :=
    free_foldl_apply (bad_leaf hG s3) (hhead.grows g13) hargs3
  refine okAt_mergedCall_then hG hs3 f fe (by have := g23.next; omega) (Nat.le_refl _) hnc
    (free_unclosed_grows g3 hbm) hcall fun s4 hs4 g4 hv4 hc4 => okAt_pure hs4 ⟨w, _, f, fe, hv4, ?_, fun e he => ?_⟩
  · rw [hc4]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · rcases hmb' e he with h | h
    · exact .inl h
    · exact .inr (by rw [h]; exact free_unclosed_grows ((g3.weaken hk1).trans g4) hbm)

/-! ## What a run of a block stores -/

section run
variable {o : Ops} (hG : Good2 o X) {s s' : St}
include hG

theorem run_meaning_idx (h : Run o (fun _ => False) (fun _ => False) s s') {m : SmtTerm × SmtTerm}
    (hm : m ∈ s'.clauses.meanings.drop s.clauses.meanings.length) {d : native_String} (hd : nameOf m.1 = some d) :
    ∃ n, X.idx d = some n ∧ s.next ≤ n := by
  rcases h.meanings m hm with h' | ⟨n, pfx, T, -, hn, -, he⟩
  · exact h'.elim
  · obtain ⟨d', hd', hi⟩ := hG.fresh n pfx T
    rw [he, hd'] at hd
    cases hd
    exact ⟨n, hi, hn⟩

theorem run_newc (h : Run o (fun _ => False) (fun _ => False) s s') :
    ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → ∃ n, X.idx d = some n ∧ s.next ≤ n := by
  intro d hd hn
  obtain ⟨m, hm, hmd⟩ := List.mem_filterMap.mp hd
  obtain ⟨t, ht⟩ := h.meaningsPre
  rw [← ht] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd (List.mem_filterMap.mpr ⟨m, hm, hmd⟩) hn
  · refine run_meaning_idx hG h ?_ hmd
    rw [← ht, List.drop_left]; exact hm

theorem run_re (h : Run o (fun _ => False) (fun _ => False) s s') :
    ∀ m ∈ s'.clauses.meanings.drop s.clauses.meanings.length, ∀ d, nameOf m.1 = some d →
      X.made d = true → ∀ n, X.idx d = some n → s.next ≤ n := by
  intro m hm d hd _ n hn
  obtain ⟨n', hi, hle⟩ := run_meaning_idx hG h hm hd
  rw [hn] at hi; cases hi; exact hle

theorem run_dn (h : Run o (fun _ => False) (fun _ => False) s s')
    (hb : ∀ d ∈ s.clauses.closed, ∀ n, X.idx d = some n → X.free d = false → n < s.next) :
    ∀ st ∈ defSteps X.made s'.clauses.defs, st ∉ defSteps X.made s.clauses.defs → st.1 ∉ s.clauses.closed := by
  intro st hst hn hc
  obtain ⟨x, hx, c, T, rhs, hxe, hmc, rfl⟩ := mem_defSteps hst
  obtain ⟨t, ht⟩ := h.defsPre
  rw [← ht] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hn (List.mem_filterMap.mpr ⟨x, hx, by rw [hxe]; simp [hmc]⟩)
  · have hx' : x ∈ s'.clauses.defs.drop s.clauses.defs.length := by rw [← ht, List.drop_left]; exact hx
    rcases h.defs x hx' c T rhs hxe with h' | ⟨n, T', hn', -, he⟩
    · exact h'
    · obtain ⟨d', hd', hi⟩ := hG.fresh n "neg-inst" T'
      rw [hd'] at he
      cases he
      have := hb _ hc n hi (Ctx.free_of_made hmc)
      omega

end run

theorem forall₂_replaceCall {a v : SmtTerm} {R : SmtTerm × SmtTerm × Tag → SmtTerm × SmtTerm × Tag → Prop} :
    ∀ (gs : List (SmtTerm × SmtTerm × Tag)),
      (∀ x ∈ gs, R x (if hiddenTag x.2.2 then x else (x.1, replaceT a v 1000 x.2.1, x.2.2))) →
      List.Forall₂ R gs (replaceCall a v gs)
  | [], _ => .nil
  | x :: gs, h => .cons (h x List.mem_cons_self) (forall₂_replaceCall gs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem forall₂_append' {R : SmtTerm × SmtTerm × Tag → SmtTerm × SmtTerm × Tag → Prop} :
    ∀ {l1 l2 l1' l2' : List (SmtTerm × SmtTerm × Tag)}, List.Forall₂ R l1 l1' → List.Forall₂ R l2 l2' →
      List.Forall₂ R (l1 ++ l2) (l1' ++ l2')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 hs, h => .cons h1 (forall₂_append' hs h)

/-- **A clause of the branches with the call replaced** is a replaced clause, where the call is no equation
and the left side of no equation of the branches, and doesn't occur in the steps of the symbols of `L`. -/
theorem repl_replaceCall {L : native_String → Prop} {P TE : List (SmtTerm × SmtTerm × Tag)} {pn : List native_String}
    {a : SmtTerm} {w : native_String} {U : SmtType} (ha : ∀ x y, a ≠ .eq x y)
    {x : SmtTerm × SmtTerm × Tag} (hx : x ∈ TE)
    (hq : eqOfCall (TE.filter (!hiddenTag ·.2.2)) a = false)
    (hk : hiddenTag x.2.2 = false → ∀ c, defName x.2.1 = some c → L c → X.made c = true → clausesOf P c = [] →
      c ∉ pn → (clausesOf TE c).head? = some x → occursT a 1000 x.2.1 = false) :
    Repl X L P TE pn w x (if hiddenTag x.2.2 then x else (x.1, replaceT a (.UConst w U) 1000 x.2.1, x.2.2)) := by
  cases hh : hiddenTag x.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlhs : ∀ l rhs, x.2.1 = .eq l rhs → l ≠ a := by
      intro l rhs he hl
      have hxg : x ∈ TE.filter (!hiddenTag ·.2.2) := List.mem_filter.mpr ⟨hx, by simp [hh]⟩
      have := List.any_eq_false.mp hq x hxg
      rw [he] at this
      simp [hl] at this
    refine ⟨rfl, rfl, defName_replaceT ha (fun _ _ e => by cases e) 1000 hlhs, fun d ho => occurs_replaceT ho,
      fun c hd hL hm hPc hpn hf => ?_⟩
    rw [replaceT_of_occursT (hk hh c hd hL hm hPc hpn hf)]
  · simp only [↓reduceIte]
    exact ⟨rfl, rfl, rfl, fun d ho => .inl ho, fun _ _ _ _ _ _ _ => rfl⟩

/-! ## The invariant of the merge loop -/

/-- **The invariant of the merge loop**, from the state `s6` before the branches, whose guarded clauses are
`s6.clauses.guarded` (before the branches: `P`), and `s10` after them, at the state `s` of the loop, whose
guarded clauses are `P` and the blocks of the merged pairs so far, with the clauses `T` and `E` of the
branches so far, the pairs `rest` still to merge, and the merged blockers `mb`. The state that the loop
stands for is `virt k0 (T ++ E) s`: its guarded clauses are `P`, the branches, then the blocks. `Fz` are the
frozen symbols: those before the branches, those closed in the blocks, and those that the blocks read. -/
structure LoopInv (X : Ctx) (kk : Nat) (s6 s10 : St) (PT PE : SmtTerm → Prop) (Fz : native_String → Prop)
    (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) (mb : List (List SmtTerm × SmtTerm))
    (T E : List (SmtTerm × SmtTerm × Tag)) (s : St) : Prop where
  take : s.clauses.guarded.take s6.clauses.guarded.length = s6.clauses.guarded
  inv : Inv2 X (virt s6.clauses.guarded.length (T ++ E) s)
  grows : Grows X kk s6 (virt s6.clauses.guarded.length (T ++ E) s)
  next : s10.next ≤ s.next
  mono : s10.clauses.meanings <+: s.clauses.meanings
  pathsMono : ∀ d ∈ s10.clauses.pathNames, d ∈ s.clauses.pathNames
  lhsMono : ∀ d ∈ s10.clauses.lhs X.made, d ∈ (virt s6.clauses.guarded.length (T ++ E) s).clauses.lhs X.made
  frozen : Frozen X Fz (virt s6.clauses.guarded.length (T ++ E) s)
  pre : ∀ d ∈ s6.clauses.closed, X.hid d = false → Fz d
  blocks : ∀ d ∈ s.clauses.closed, d ∉ s10.clauses.closed → X.hid d = false → Fz d
  fresh : ∀ d ∈ s.clauses.closed, d ∉ s6.clauses.closed → ∀ n, X.idx d = some n → s6.next ≤ n
  builds : ∀ x ∈ s.builds, Free (Outside X Fz) x.2
  reads : ∀ x ∈ s.reads, Free (Outside X Fz) x.2
  calls : ∀ x ∈ s.clauses.guarded, hiddenTag x.2.2 = false → ∀ u, SubT u x.2.1 → X.isCall u = true →
    Free (Outside X Fz) u
  guards : ∀ x ∈ s.clauses.guarded, Free (Outside X Fz) x.1
  /-- the step of a frozen symbol of the branches has none of the calls still to merge -/
  pend : ∀ c, Fz c → c ∉ s6.clauses.closed → X.made c = true → clausesOf s6.clauses.guarded c = [] →
    c ∉ s.clauses.pathNames → ∀ x, (clausesOf (T ++ E) c).head? = some x → hiddenTag x.2.2 = false →
    ∀ y ∈ rest, occursT y.1.1 1000 x.2.1 = false ∧ occursT y.2.1 1000 x.2.1 = false
  /-- a clause of the branches of a symbol before them is not its step -/
  preHeads : ∀ x ∈ T ++ E, ∀ c, defName x.2.1 = some c → X.made c = true → c ∈ s6.clauses.closed →
    clausesOf s6.clauses.guarded c ≠ [] ∨ c ∈ s10.clauses.pathNames
  teHeads : ∀ x ∈ T ++ E, HeadsOk X s10 x.2.1
  hidTE : ∀ x ∈ T ++ E, hiddenTag x.2.2 = true → ∀ c U rhs, x.2.1 = .eq (.UConst c U) rhs →
    (SmtTerm.UConst c U, rhs) ∈ s10.clauses.meanings ∨ rhs = .UConst c U
  lhsBlk : ∀ c, X.made c = true → c ∈ s.clauses.closed → X.hid c = false → ¬ Fz c → c ∉ s.clauses.pathNames →
    clausesOf (s.clauses.guarded.drop s6.clauses.guarded.length) c ≠ [] →
    clausesOf s6.clauses.guarded c ≠ [] ∨ HeadOf (T ++ E) c
  defsC : ∀ st ∈ defSteps X.made s.clauses.defs, st.1 ∈ s.clauses.closed → X.hid st.1 = false → Fz st.1
  pairs : PairsOk PT PE rest
  known : ∀ y ∈ rest, Known X (virt s6.clauses.guarded.length (T ++ E) s) y.1.1 ∧
    Known X (virt s6.clauses.guarded.length (T ++ E) s) y.2.1
  heads : ∀ y ∈ rest, ∀ d, X.made d = true → (Occurs d (spineOf y.1.1).1 ∨ Occurs d (spineOf y.2.1).1) → Fz d
  blockers : ∀ y ∈ rest, ∀ b ∈ y.1.2 ++ y.2.2, Free (Unclosed X (virt s6.clauses.guarded.length (T ++ E) s)) b
  mbs : ∀ e ∈ mb, Free (Unclosed X (virt s6.clauses.guarded.length (T ++ E) s)) e.2 ∧ Free (Outside X Fz) e.2
  shape : ∀ y ∈ rest, (∀ a b, y.1.1 ≠ .eq a b) ∧ ∀ a b, y.2.1 ≠ .eq a b

/-- The invariant without the pair that the loop keeps as it is. -/
theorem LoopInv.tail {kk : Nat} {s6 s10 s : St} {PT PE : SmtTerm → Prop} {Fz : native_String → Prop}
    {y : (SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)} {rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))}
    {mb : List (List SmtTerm × SmtTerm)} {T E : List (SmtTerm × SmtTerm × Tag)}
    (h : LoopInv X kk s6 s10 PT PE Fz (y :: rest) mb T E s) : LoopInv X kk s6 s10 PT PE Fz rest mb T E s :=
  { h with
    pend := fun c h1 h2 h3 h4 h5 x h6 h7 y' hy => h.pend c h1 h2 h3 h4 h5 x h6 h7 y' (List.mem_cons_of_mem _ hy)
    pairs := fun y' hy => h.pairs y' (List.mem_cons_of_mem _ hy)
    known := fun y' hy => h.known y' (List.mem_cons_of_mem _ hy)
    heads := fun y' hy => h.heads y' (List.mem_cons_of_mem _ hy)
    blockers := fun y' hy => h.blockers y' (List.mem_cons_of_mem _ hy)
    shape := fun y' hy => h.shape y' (List.mem_cons_of_mem _ hy) }

/-! ## A merged pair keeps the invariant -/

/-- **A merged pair keeps the invariant of the merge loop.** -/
theorem loopInv_pair {o : Ops} (hG : Good2 o X) {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ X' : Ctx, Good2 o X' → RecOk X' r)
    (hrk : ∀ q a, RK o (fun _ => False) (fun _ => False) 0 (r q a) (fun _ => True))
    {kk : Nat} {s6 s10 s : St} {cond : SmtTerm} (h6 : Inv2 X s6) (hcond : Known X s6 cond) (hkk : kk ≤ s6.next)
    {PT PE : SmtTerm → Prop} (hPT : ∀ t, PT t → ∃ d U, t = SmtTerm.UConst d U)
    (hPE : ∀ t, PE t → ∃ d U, t = SmtTerm.UConst d U) (hdisj : ∀ t e, PT t → PE e → t ≠ e)
    {Fz : native_String → Prop} {tc ec : SmtTerm} {tb eb : List SmtTerm}
    {rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))} {mb : List (List SmtTerm × SmtTerm)}
    {T E : List (SmtTerm × SmtTerm × Tag)}
    (hI : LoopInv X kk s6 s10 PT PE Fz (((tc, tb), (ec, eb)) :: rest) mb T E s)
    (hcone : coneOk ((T ++ E).filter (!hiddenTag ·.2.2)) s.clauses.paths s10.clauses.meanings
      (tc :: ec :: rest.flatMap fun ((a, _), (c, _)) => [a, c]) ((spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb) = true)
    (hqt : eqOfCall ((T ++ E).filter (!hiddenTag ·.2.2)) tc = false)
    (hqe : eqOfCall ((T ++ E).filter (!hiddenTag ·.2.2)) ec = false) :
    ∃ Fz', LoopInv X kk s6 s10 PT PE Fz'
      (rest.map fun ((a, ab), (c, cb)) =>
        ((replaceT tc (G.pairBlock o r cond mb tc ec (tb ++ eb).eraseDups s).1.1 1000 a, ab),
          (replaceT ec (G.pairBlock o r cond mb tc ec (tb ++ eb).eraseDups s).1.1 1000 c, cb)))
      (G.pairBlock o r cond mb tc ec (tb ++ eb).eraseDups s).1.2
      (replaceCall tc (G.pairBlock o r cond mb tc ec (tb ++ eb).eraseDups s).1.1 T)
      (replaceCall ec (G.pairBlock o r cond mb tc ec (tb ++ eb).eraseDups s).1.1 E)
      (G.pairBlock o r cond mb tc ec (tb ++ eb).eraseDups s).2 := by
  -- the setting
  have hP : s.clauses.guarded.take s6.clauses.guarded.length = s6.clauses.guarded := hI.take
  have hk0 : s6.clauses.guarded.length ≤ s.clauses.guarded.length := by
    have := congrArg List.length hP; rw [List.length_take] at this; omega
  have hpair := hI.pairs _ List.mem_cons_self
  have hshape := hI.shape _ List.mem_cons_self
  have hkn := hI.known _ List.mem_cons_self
  obtain ⟨C, hC1, -, hC3, hC4⟩ := coneOk_spec hcone
  have hV := hI.inv
  have hms : s10.clauses.meanings <+: s.clauses.meanings := hI.mono
  -- the cone is frozen
  have hblocks : ∀ d ∈ s.clauses.closed, X.hid d = false → ¬ Fz d →
      d ∈ s10.clauses.meanings.filterMap fun m => nameOf m.1 := fun d hd hh hF =>
    Classical.byContradiction fun hn => hF (hI.blocks d hd hn hh)
  have hPfz : ∀ x ∈ s.clauses.guarded.take s6.clauses.guarded.length, ∀ c, defName x.2.1 = some c → X.made c = true →
      c ∈ s.clauses.closed → X.hid c = false → Fz c := by
    intro x hx c hd hm hc hh
    rw [hP] at hx
    by_cases h6c : c ∈ s6.clauses.closed
    · exact hI.pre c h6c hh
    · obtain ⟨T', rhs, he⟩ := defName_some hd
      obtain ⟨n, hn⟩ := Ctx.idx_of_made hm
      have h1 := h6.heads x hx c T' rhs he hm n hn
      have h2 := hI.fresh c hc h6c n hn
      omega
  have hBlk : ∀ c, X.made c = true → c ∈ s.clauses.closed → X.hid c = false → ¬ Fz c → c ∉ s.clauses.pathNames →
      clausesOf (s.clauses.guarded.drop s6.clauses.guarded.length) c ≠ [] → clausesOf (s.clauses.guarded.take s6.clauses.guarded.length) c ≠ [] ∨ HeadOf (T ++ E) c := by
    intro c hm hc hh hF hpn hne
    rw [hP]; exact hI.lhsBlk c hm hc hh hF hpn hne
  have hFL := frozen_cone (C := C) hV hI.frozen hms hblocks hPfz hBlk hI.defsC hI.hidTE hC3
  generalize hL : (fun d => Fz d ∨ (d ∈ C ∧ d ∈ s.clauses.closed ∧ X.hid d = false)) = L at hFL
  have hFzL : ∀ d, Fz d → L d := fun d h => hL ▸ .inl h
  have hLts : ∀ d, X.made d = true → (∃ t ∈ (spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb, Occurs d t) →
      d ∈ s.clauses.closed → X.hid d = false → L d := by
    intro d hm ht hc hh
    by_cases hF : Fz d
    · exact hFzL d hF
    · rw [← hL]
      exact .inr ⟨hC1 d (mem_definedBy_ms (hblocks d hc hh hF)) ht, hc, hh⟩
  -- the block, in its context
  have hsX : Inv2 (X.block L (T ++ E) (virt s6.clauses.guarded.length (T ++ E) s)) s :=
    Inv2.block hV hFL (fun x hx => Free.outside_mono hFzL (hI.builds x hx))
      (fun x hx => Free.outside_mono hFzL (hI.reads x hx))
      (fun x hx hh u hu hc => Free.outside_mono hFzL (hI.calls x hx hh u hu hc))
      (fun x hx => Free.outside_mono hFzL (hI.guards x hx))
  have hG' : Good2 o (X.block L (T ++ E) (virt s6.clauses.guarded.length (T ++ E) s)) := hG.block
  have hne : ∀ c T, orC (tb ++ eb).eraseDups ≠ .UConst c T :=
    orC_pair_ne_uconst hPT hPE hdisj ⟨hpair.1, hpair.2.1⟩ ⟨hpair.2.2.1, hpair.2.2.2⟩
  have hbl : Free (Unclosed (X.block L (T ++ E) (virt s6.clauses.guarded.length (T ++ E) s)) s)
      (orC (tb ++ eb).eraseDups) := by
    refine free_orC (unclosed_leaf s) fun b hb => ?_
    have hb' : b ∈ tb ++ eb := List.mem_eraseDups.mp hb
    exact unclosed_to_block (hI.blockers _ List.mem_cons_self b hb') fun d hm ho hc hh =>
      hLts d hm ⟨b, by simp only [List.mem_append] at hb' ⊢; tauto, ho⟩ hc hh
  have hmb : ∀ e ∈ mb, Free (Unclosed (X.block L (T ++ E) (virt s6.clauses.guarded.length (T ++ E) s)) s) e.2 :=
    fun e he => unclosed_to_block (hI.mbs e he).1 fun d hm ho _ _ => hFzL d (of_outside (hI.mbs e he).2 hm ho)
  have hcondV : Known X (virt s6.clauses.guarded.length (T ++ E) s) cond := hcond.grows hI.grows
  have hargs : ∀ p ∈ (spineOf tc).2.zip (spineOf ec).2,
      Known (X.block L (T ++ E) (virt s6.clauses.guarded.length (T ++ E) s)) s (ifC cond p.1 p.2) := by
    intro p hp
    have ha := List.of_mem_zip hp
    refine free_ifC (bad_leaf hG' s) (known_to_block hcondV fun d hm ho _ hh => hFzL d (hI.pre d (closed_of_free hcond.unclosed hm ho).1 hh))
      (known_to_block (Known.sub (subT_spineOf_args ha.1) hkn.1) fun d hm ho hc hh =>
        hLts d hm ⟨p.1, by simp [ha.1], ho⟩ hc hh)
      (known_to_block (Known.sub (subT_spineOf_args ha.2) hkn.2) fun d hm ho hc hh =>
        hLts d hm ⟨p.2, by simp [ha.2], ho⟩ hc hh)
  have hhead : Known (X.block L (T ++ E) (virt s6.clauses.guarded.length (T ++ E) s)) s (spineOf tc).1 :=
    known_to_block (Known.sub (subT_spineOf_head tc) hkn.1) fun d hm ho _ _ =>
      hFzL d (hI.heads _ List.mem_cons_self d hm (.inl ho))
  obtain ⟨hs', hg', w, U, hf, hv, hkv, hw, hmb'⟩ := okAt_pairBlock hG' (hr _ hG') hsX hbl hne hmb hargs hhead
  obtain ⟨hrun, -⟩ := rk_pairBlock (cond := cond) (tc := tc) (ec := ec) (mb := mb) (fun q a => (hrk q a).gen) hne s
    (Nat.zero_le _)
  generalize G.pairBlock o r cond mb tc ec (tb ++ eb).eraseDups s = pb at hs' hg' hf hv hkv hw hmb' hrun ⊢
  obtain ⟨⟨v, mb'⟩, s'⟩ := pb
  simp only at hs' hg' hf hv hkv hw hmb' hrun ⊢
  have hve : v = .UConst w U := hf.eq
  have hwi : X.idx w = some s.next := hf.idx
  have hwm : X.made w = true := (block_made.mp hf.made).1
  have hwn : w ∉ s.clauses.closed := hf.notClosed
  have hwh : X.hid w = false := (block_hid_false hf.vis).1
  have hm := hrun.meaningsPre
  have hnewc := run_newc hG hrun
  have hre := run_re hG hrun
  have hdn := run_dn hG hrun fun d hd n hn hfr => hV.below d hd n hn hfr
  have hLc : ∀ d, L d → d ∈ s.clauses.closed ∧ X.hid d = false := hFL.closed
  have hpn' : ∀ {c}, c ∉ s'.clauses.pathNames → c ∉ s.clauses.pathNames := fun h h' => h (hg'.paths _ h')
  -- the pending calls don't occur in the steps of the symbols of `L`
  have hpendL : ∀ a ∈ tc :: ec :: rest.flatMap (fun ((a, _), (c, _)) => [a, c]), ∀ x ∈ T ++ E,
      hiddenTag x.2.2 = false → ∀ c, defName x.2.1 = some c → L c → X.made c = true →
      clausesOf (s.clauses.guarded.take s6.clauses.guarded.length) c = [] → c ∉ s'.clauses.pathNames →
      (clausesOf (T ++ E) c).head? = some x → occursT a 1000 x.2.1 = false := by
    intro a ha x hx hh c hd hLc' hm' hPc hpn hf'
    rw [hP] at hPc
    rw [← hL] at hLc'
    rcases hLc' with hF | ⟨hcC, -, -⟩
    · by_cases hc6 : c ∈ s6.clauses.closed
      · rcases hI.preHeads x hx c hd hm' hc6 with h | h
        · exact absurd hPc h
        · exact absurd (hg'.paths _ (hI.pathsMono _ h)) hpn
      · have hp := hI.pend c hF hc6 hm' hPc (hpn' hpn) x hf' hh
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (hp _ List.mem_cons_self).1
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (hp _ List.mem_cons_self).2
        obtain ⟨y, hy, hay⟩ := List.mem_flatMap.mp ha
        have := hp y (List.mem_cons_of_mem _ hy)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hay
        rcases hay with rfl | rfl
        · exact this.1
        · exact this.2
    · exact hC4 c hcC x (List.mem_filter.mpr ⟨hx, by simp [hh]⟩) hd a ha
  have hTE : List.Forall₂ (Repl X L (s.clauses.guarded.take s6.clauses.guarded.length) (T ++ E) s'.clauses.pathNames w)
      (T ++ E) (replaceCall tc v T ++ replaceCall ec v E) := by
    rw [hve]
    refine forall₂_append' (forall₂_replaceCall T fun x hx => ?_) (forall₂_replaceCall E fun x hx => ?_)
    · exact repl_replaceCall hshape.1 (List.mem_append_left _ hx) hqt fun hh c hd hLc' hm' hPc hpn hf' =>
        hpendL tc List.mem_cons_self x (List.mem_append_left _ hx) hh c hd hLc' hm' hPc hpn hf'
    · exact repl_replaceCall hshape.2 (List.mem_append_right _ hx) hqe fun hh c hd hLc' hm' hPc hpn hf' =>
        hpendL ec (List.mem_cons_of_mem _ List.mem_cons_self) x (List.mem_append_right _ hx) hh c hd hLc' hm' hPc hpn hf'
  -- from the state that the loop stands for to the one after the block
  have hclVV : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed := fun d h => closed_prefix hm h
  have hlhsVV : ∀ d ∈ (virt s6.clauses.guarded.length (T ++ E) s).clauses.lhs X.made,
      d ∈ (virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s').clauses.lhs X.made :=
    fun d h => lhs_virt' (fun x y h => h.head) hk0 hg'.guarded hTE h
  have hknVV : ∀ {t}, Known X (virt s6.clauses.guarded.length (T ++ E) s) t →
      Known X (virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s') t :=
    fun h => Known.of_closed (s := virt s6.clauses.guarded.length (T ++ E) s)
      (s' := virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s') hclVV hlhsVV
      (fun d h => hg'.paths d h) h
  have hvK : Known X (virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s') v :=
    Known.of_block (fun d hLd hH _ => ⟨hclVV d (hLc d hLd).1, (hLc d hLd).2,
      (HeadOf.of_forall₂ (fun x y h => h.head) hTE).mpr hH⟩) hkv
  have hcallsTE : ∀ (a : SmtTerm) (G0 : List (SmtTerm × SmtTerm × Tag)), (∀ x ∈ G0, x ∈ T ++ E) →
      ∀ y ∈ replaceCall a v G0, hiddenTag y.2.2 = false →
        CallsKnown X (virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s') y.2.1 := by
    intro a G0 hG0 y hy hh
    obtain ⟨x, hx, rfl⟩ := forall₂_mem_right mem_replaceCall y hy
    have hxh : hiddenTag x.2.2 = false := by
      cases e : hiddenTag x.2.2
      · rfl
      · simp [e] at hh
    simp only [hxh, Bool.false_eq_true, ↓reduceIte]
    have hxV : x ∈ (virt s6.clauses.guarded.length (T ++ E) s).clauses.guarded := by
      exact List.mem_append_left _ (List.mem_append_right _ (hG0 x hx))
    have hck := hV.calls x hxV hxh
    have hvK' : Known X (virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s')
        (o.fresh s.next "call" U) := by rw [← hv]; exact hvK
    have := CallsKnown.replaceT hG (a := a) hvK' 1000 fun u hu hc => hknVV (hck u hu hc)
    rw [← hv] at this
    exact this
  have hcalls : ∀ y ∈ replaceCall tc v T ++ replaceCall ec v E, hiddenTag y.2.2 = false →
      CallsKnown X (virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s') y.2.1 := by
    intro y hy hh
    rcases List.mem_append.mp hy with hy | hy
    · exact hcallsTE tc T (fun x hx => List.mem_append_left _ hx) y hy hh
    · exact hcallsTE ec E (fun x hx => List.mem_append_right _ hx) y hy hh
  have hinv' := inv2_virt' hk0 hV hFL hs' hg' hm hnewc hdn hTE hw hwn hwh hcalls
  have hpreL : ∀ d ∈ s6.clauses.closed, X.hid d = false → L d := fun d h hh => hFzL d (hI.pre d h hh)
  have hgr' := grows_virt' hk0 hP hV hI.grows hFL hpreL hg' hm hnewc hre hdn hTE hw hwn hwh
    (Nat.le_trans hkk hI.grows.next)
  have hfz' := frozen_virt' hk0 hV hFL hg' hm hnewc hdn hTE
  have hnext6 : s6.next ≤ s.next := hI.grows.next
  -- the frozen symbols after the block
  refine ⟨fun d => L d ∨ (d ∈ s'.clauses.closed ∧ d ∉ s.clauses.closed ∧ X.hid d = false), ?_⟩
  have hfrL : ∀ d, L d → L d ∨ (d ∈ s'.clauses.closed ∧ d ∉ s.clauses.closed ∧ X.hid d = false) := fun d h => .inl h
  have hLv : ∀ d, L d → d ∈ s'.clauses.closed ∧ X.hid d = false := fun d h => ⟨hclVV d (hLc d h).1, (hLc d h).2⟩
  -- the clause of the branches of a replaced one
  have hback : ∀ x' ∈ replaceCall tc v T ++ replaceCall ec v E, ∃ x ∈ T ++ E,
      Repl X L (s.clauses.guarded.take s6.clauses.guarded.length) (T ++ E) s'.clauses.pathNames w x x' :=
    fun x' hx' => forall₂_mem_right hTE x' hx'
  -- the step of a symbol of `L` of a clause of the branches doesn't mention the merged call
  have hnw : ∀ c x, L c → X.made c = true → clausesOf (s.clauses.guarded.take s6.clauses.guarded.length) c = [] →
      c ∉ s.clauses.pathNames → (clausesOf (T ++ E) c).head? = some x → hiddenTag x.2.2 = false →
      ¬ Occurs w x.2.1 := by
    intro c x hLc' hm' hPc hpn hf' hh ho
    have hst : (c, stepTerm x) ∈ (virt s6.clauses.guarded.length (T ++ E) s).clauses.steps X.made := by
      refine Clauses.mem_steps.mpr (.inr (.inl ⟨(mem_guardedSteps_iff _ _).mpr ⟨hm', x, ?_, rfl⟩, ?_⟩))
      · rw [clausesOf_virt, hPc, List.nil_append]
        cases e : clausesOf (T ++ E) c with
        | nil => rw [e] at hf'; cases hf'
        | cons y ys => rw [e] at hf'; simpa using hf'
      · simpa [Clauses.keeps, virt, Clauses.pathNames] using hpn
    have hne : w ≠ c := fun e => hwn (e ▸ (hLc c hLc').1)
    have ho' : Occurs w (stepTerm x) := by
      unfold stepTerm; rw [hh]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Occurs at ho ⊢; simp [mentionsName, ho]
    exact hwn (hLc w (hFL.steps _ hst hLc' w hwm hne ho')).1
  exact {
    take := (take_of_prefix hg'.guarded hk0).trans hP
    inv := hinv'
    grows := hgr'
    next := Nat.le_trans hI.next hg'.next
    mono := hI.mono.trans hm
    pathsMono := fun d h => hg'.paths d (hI.pathsMono d h)
    lhsMono := fun d h => hlhsVV d (hI.lhsMono d h)
    frozen := hfz'
    pre := fun d h hh => .inl (hpreL d h hh)
    blocks := fun d hd hn hh => by
      by_cases hds : d ∈ s.clauses.closed
      · exact .inl (hFzL d (hI.blocks d hds hn hh))
      · exact .inr ⟨hd, hds, hh⟩
    fresh := fun d hd h6c n hn => by
      by_cases hds : d ∈ s.clauses.closed
      · exact hI.fresh d hds h6c n hn
      · obtain ⟨n', hi, hle⟩ := hnewc d hd hds
        rw [hn] at hi; cases hi; omega
    builds := fun x hx => outside_of_block (hs'.builds x hx).unclosed
    reads := fun x hx => outside_of_block (hs'.reads x hx).unclosed
    calls := fun x hx hh u hu hc => outside_of_block (hs'.calls x hx hh u hu (by rw [block_isCall]; exact hc)).unclosed
    guards := fun x hx => outside_of_block (hs'.guards x hx)
    pend := by
      intro c hFc h6c hm' hPc hpn x' hf' hh y' hy'
      have hPc' : clausesOf (s.clauses.guarded.take s6.clauses.guarded.length) c = [] := by rw [hP]; exact hPc
      have hf2 := forall₂_clausesOf (fun x y h => h.head) (c := c) hTE
      cases e' : clausesOf (replaceCall tc v T ++ replaceCall ec v E) c with
      | nil => rw [e'] at hf'; cases hf'
      | cons y1 ys =>
        rw [e'] at hf' hf2
        simp only [List.head?_cons, Option.some.injEq] at hf'
        subst hf'
        generalize e : clausesOf (T ++ E) c = lx at hf2
        cases hf2 with
        | @cons x _ xs _ hxy _ =>
          have hxm : x ∈ clausesOf (T ++ E) c := by rw [e]; exact List.mem_cons_self
          obtain ⟨hxTE, hxd⟩ := defName_of_mem_clausesOf hxm
          have hLc' : L c := by
            rcases hFc with h | ⟨hc', hcn, -⟩
            · exact h
            · exfalso
              obtain ⟨T2, rhs2, he2⟩ := defName_some hxd
              obtain ⟨n, hn⟩ := Ctx.idx_of_made hm'
              have h1 := hI.teHeads x hxTE c T2 rhs2 he2 hm' n hn
              obtain ⟨n', hi, hle⟩ := hnewc c hc' hcn
              rw [hn] at hi; cases hi
              have := hI.next; omega
          have hx1 : (clausesOf (T ++ E) c).head? = some x := by rw [e]; rfl
          have hkeep := hxy.keep c hxd hLc' hm' hPc' hpn hx1
          subst hkeep
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
          have hnw' := hnw c y1 hLc' hm' hPc' (hpn' hpn) hx1 hh
          have hz1 : z.1.1 ∈ tc :: ec :: rest.flatMap (fun ((a, _), (c, _)) => [a, c]) :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨z, hz, by simp⟩))
          have hz2 : z.2.1 ∈ tc :: ec :: rest.flatMap (fun ((a, _), (c, _)) => [a, c]) :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨z, hz, by simp⟩))
          rw [hve]
          exact ⟨occursT_replaced (hpendL _ hz1 y1 hxTE hh c hxd hLc' hm' hPc' hpn hx1) hnw',
            occursT_replaced (hpendL _ hz2 y1 hxTE hh c hxd hLc' hm' hPc' hpn hx1) hnw'⟩
    preHeads := fun x' hx' c hd hm' h6c => by
      obtain ⟨x, hx, hxy⟩ := hback x' hx'
      exact hI.preHeads x hx c (by rw [← hxy.head]; exact hd) hm' h6c
    teHeads := fun x' hx' c T2 rhs he hmc n hn => by
      obtain ⟨x, hx, hxy⟩ := hback x' hx'
      have hd : defName x.2.1 = some c := by rw [← hxy.head, he]; rfl
      obtain ⟨T3, rhs3, he3⟩ := defName_some hd
      exact hI.teHeads x hx c T3 rhs3 he3 hmc n hn
    hidTE := fun x' hx' hh => by
      have hx : x' ∈ T ++ E := by
        rcases List.mem_append.mp hx' with h | h
        · exact List.mem_append_left _ (mem_replaceCall_hidden h hh)
        · exact List.mem_append_right _ (mem_replaceCall_hidden h hh)
      exact hI.hidTE x' hx hh
    lhsBlk := fun c hm' hc' hh hnF hpn hne => by
      have hnL : ¬ L c := fun h => hnF (.inl h)
      have hcs : c ∈ s.clauses.closed := Classical.byContradiction fun h => hnF (.inr ⟨hc', h, hh⟩)
      have hnFz : ¬ Fz c := fun h => hnL (hFzL c h)
      by_cases hold : clausesOf (s.clauses.guarded.drop s6.clauses.guarded.length) c ≠ []
      · rcases hI.lhsBlk c hm' hcs hh hnFz (hpn' hpn) hold with h | h
        · exact .inl h
        · exact .inr ((HeadOf.of_forall₂ (fun x y h => h.head) hTE).mpr h)
      · have hm'' : (X.block L (T ++ E) (virt s6.clauses.guarded.length (T ++ E) s)).made c = true :=
          block_made.mpr ⟨hm', fun h => hnL h.1⟩
        have hl' : c ∈ s'.clauses.lhs (X.block L (T ++ E) (virt s6.clauses.guarded.length (T ++ E) s)).made := by
          refine mem_lhs_iff.mpr ⟨hm'', fun h0 => hne ?_⟩
          rw [← List.take_append_drop s6.clauses.guarded.length s'.clauses.guarded, clausesOf_append] at h0
          exact (List.append_eq_nil_iff.mp h0).2
        have hl := mem_lhs_iff.mp (hg'.lhsClosed c hl' hcs hpn)
        rw [← List.take_append_drop s6.clauses.guarded.length s.clauses.guarded, clausesOf_append, hP] at hl
        left
        intro h0
        rw [h0, List.nil_append] at hl
        exact hold hl.2
    defsC := fun st hst hc' hh => by
      by_cases hcs : st.1 ∈ s.clauses.closed
      · by_cases hst' : st ∈ defSteps X.made s.clauses.defs
        · exact .inl (hFzL _ (hI.defsC st hst' hcs hh))
        · exact absurd hcs (hdn st hst hst')
      · exact .inr ⟨hc', hcs, hh⟩
    pairs := fun y' hy' => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
      exact hI.pairs z (List.mem_cons_of_mem _ hz)
    known := fun y' hy' => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
      have hk := hI.known z (List.mem_cons_of_mem _ hz)
      exact ⟨free_replaceT (bad_leaf hG _) hvK 1000 (hknVV hk.1), free_replaceT (bad_leaf hG _) hvK 1000 (hknVV hk.2)⟩
    heads := fun y' hy' d hmd ho => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
      have hh := hI.heads z (List.mem_cons_of_mem _ hz) d hmd
      rw [hve] at ho
      rcases ho with ho | ho
      · rcases occurs_spineOf_replaceT ho with ho | rfl
        · exact .inl (hFzL d (hh (.inl ho)))
        · exact .inr ⟨hw, hwn, hwh⟩
      · rcases occurs_spineOf_replaceT ho with ho | rfl
        · exact .inl (hFzL d (hh (.inr ho)))
        · exact .inr ⟨hw, hwn, hwh⟩
    blockers := fun y' hy' b hb => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
      exact free_unclosed_mono (s := virt s6.clauses.guarded.length (T ++ E) s)
        (s' := virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s') hclVV
        (hI.blockers z (List.mem_cons_of_mem _ hz) b hb)
    mbs := fun e he => by
      rcases hmb' e he with h | h
      · exact ⟨free_unclosed_mono (s := virt s6.clauses.guarded.length (T ++ E) s)
          (s' := virt s6.clauses.guarded.length (replaceCall tc v T ++ replaceCall ec v E) s') hclVV (hI.mbs e h).1,
          Free.outside_mono (fun d h => hfrL d (hFzL d h)) (hI.mbs e h).2⟩
      · exact ⟨unclosed_of_block' hLv h, outside_of_block h⟩
    shape := fun y' hy' => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'
      have hsh := hI.shape z (List.mem_cons_of_mem _ hz)
      rw [hve]
      exact ⟨replaceT_ne_eq (fun _ _ e => by cases e) 1000 hsh.1, replaceT_ne_eq (fun _ _ e => by cases e) 1000 hsh.2⟩ }

/-! ## The merge loop keeps the invariant -/

/-- **The merge loop keeps its invariant.** -/
theorem loopInv_mergeLoop {o : Ops} (hG : Good2 o X) {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ X' : Ctx, Good2 o X' → RecOk X' r)
    (hrk : ∀ q a, RK o (fun _ => False) (fun _ => False) 0 (r q a) (fun _ => True))
    {kk : Nat} {s6 s10 : St} {cond : SmtTerm} (h6 : Inv2 X s6) (hcond : Known X s6 cond) (hkk : kk ≤ s6.next)
    {PT PE : SmtTerm → Prop} (hPT : ∀ t, PT t → ∃ d U, t = SmtTerm.UConst d U)
    (hPE : ∀ t, PE t → ∃ d U, t = SmtTerm.UConst d U) (hdisj : ∀ t e, PT t → PE e → t ≠ e) :
    ∀ (k : Nat) (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
      (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)) (s : St) (Fz : native_String → Prop),
      LoopInv X kk s6 s10 PT PE Fz rest mb T E s →
      ∃ Fz' rest' mb', LoopInv X kk s6 s10 PT PE Fz' rest' mb'
        (G.mergeLoop o r cond s10.clauses.meanings k rest mb T E s).1.1
        (G.mergeLoop o r cond s10.clauses.meanings k rest mb T E s).1.2
        (G.mergeLoop o r cond s10.clauses.meanings k rest mb T E s).2
  | 0, rest, mb, T, E, s, Fz, h => by
    unfold G.mergeLoop; exact ⟨Fz, rest, mb, h⟩
  | _ + 1, [], mb, T, E, s, Fz, h => by
    unfold G.mergeLoop; exact ⟨Fz, [], mb, h⟩
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, s, Fz, h => by
    rw [G.mergeLoop_succ, run_bind, run_get]
    dsimp only
    split
    · exact loopInv_mergeLoop hG hr hrk h6 hcond hkk hPT hPE hdisj k rest mb T E s Fz h.tail
    · next hc =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at hc
      obtain ⟨⟨⟨hcone, hqt⟩, hqe⟩, -⟩ := hc
      rw [run_bind]
      obtain ⟨Fz', h'⟩ := loopInv_pair hG hr hrk h6 hcond hkk hPT hPE hdisj h hcone hqt hqe
      exact loopInv_mergeLoop hG hr hrk h6 hcond hkk hPT hPE hdisj k _ _ _ _ _ Fz' h'

end Inox.Rules.Coverage.Gen
