/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInv

@[expose] public section

/-!
# The pieces of a merged call keep the state

The steps of one merge of `mergeLoop` (`Generator.lean`), in the `OkAt` framework of `GeneratorInv.lean`:
the blocker of the merged calls (`okAt_mergedBlocker`), an argument of the merged call (`okAt_mergedArg`),
all of them (`okAt_mergedArgs`, of the `mapM` of `mergeLoop`), and the clause and the meaning of the merged
call (`okAt_mergedCall`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

variable {X : Ctx}

/-- What the merge needs of `rec`, as it calls it (`fun q a => rec o n q [] a none`): from a state that
keeps the invariant, on a path of stored meanings, of a known term, it keeps the state and gives a known
term. -/
def RecOk (X : Ctx) (r : SmtTerm → SmtTerm → G SmtTerm) : Prop :=
  ∀ s q a, Inv2 X s → Free (Unclosed X s) q → Known X s a →
    OkAt X s.next s (r q a) (fun s' res => Known X s' res)

/-- `okAt_bind`, with the state after `m` as it is. -/
theorem okAt_bind_run {α β : Type} {k : Nat} {s : St} {m : G α} {f : α → G β} {Q : St → α → Prop}
    {R : St → β → Prop} (hm : OkAt X k s m Q)
    (hf : Inv2 X (m s).2 → Grows X k s (m s).2 → Q (m s).2 (m s).1 → OkAt X k (m s).2 (f (m s).1) R) :
    OkAt X k s (m >>= f) R := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨h4, h5, h6⟩ := hf h1 h2 h3
  exact ⟨h4, h2.trans h5, h6⟩

/-- **The blocker of merged calls keeps the state**: one of an earlier merge, or a fresh blocker defined
as the disjunction of the paths, which is no constant. -/
theorem okAt_mergedBlocker {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {mb : List (List SmtTerm × SmtTerm)} {bl : List SmtTerm}
    (hbl : Free (Unclosed X s) (orC bl)) (hne : ∀ c T, orC bl ≠ .UConst c T)
    (hmb : ∀ e ∈ mb, Free (Unclosed X s) e.2) :
    OkAt X k s (G.mergedBlocker o mb bl) (fun s' r => Free (Unclosed X s') r.1 ∧ ∀ e ∈ r.2, e ∈ mb ∨ e.2 = r.1) := by
  unfold G.mergedBlocker
  split
  · next x b hx =>
    exact okAt_pure hs ⟨hmb _ (List.mem_of_find?_eq_some hx), fun e he => .inl he⟩
  · refine okAt_bind (okAt_fresh hG hs "b" .Bool) fun s1 b hs1 g1 ⟨d, f, n1, c1, e1⟩ => ?_
    refine okAt_bind' (okAt_defn (k := s1.next) hs1 _ _ fun c T rhs he => ?_) (by rw [n1]; omega)
      fun s2 _ hs2 g2' _ => ?_
    · simp only [SmtTerm.eq.injEq] at he; exact absurd he.1 (hne c T)
    have g2 := g2'.weaken (k := k) (by rw [n1]; omega)
    have g12 := g1.trans g2
    have hnc2 : d ∉ s2.clauses.closed := g2'.not_closed (c1 ▸ f.notClosed) f.made f.idx (by rw [n1]; omega)
    refine okAt_bind (okAt_meaning hs2 b (orC bl) (fun d' T' e hm => ?_) (free_unclosed_grows g12 hbl))
      fun s3 _ hs3 _ h3 => ?_
    · rw [f.eq] at e; cases e
      refine ⟨fun n' hn' => ?_, .inl ⟨.Bool, f.eq ▸ e1 ▸ hG.freshB _⟩⟩
      rw [f.idx] at hn'; cases hn'
      have := g2.next
      exact ⟨by omega, hk⟩
    · have hbne : b ≠ orC bl := fun h => hne d .Bool (by rw [← h, f.eq])
      refine okAt_pure hs3 ⟨?_, fun e he => ?_⟩
      · rw [f.eq]; exact free_closed_uconst f.vis (h3.1 hbne d _ f.eq)
      · simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact .inl he
        · exact .inr rfl

/-- **An argument of a merged call keeps the state**: what `r` makes of the conditional of the values
in both branches, or a fresh symbol defined as it on the blocker of the merged calls. -/
theorem okAt_mergedArg {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {r : SmtTerm → SmtTerm → G SmtTerm} (hr : RecOk X r) {cond bm ta ea : SmtTerm}
    (hbm : Free (Unclosed X s) bm) (hm : Known X s (ifC cond ta ea)) :
    OkAt X k s (G.mergedArg o r cond bm ta ea) (fun s' a => Known X s' a) := by
  unfold G.mergedArg
  refine okAt_bind' (hr s bm _ hs hbm hm) hk fun s1 a hs1 g1 ha => ?_
  split
  · exact okAt_pure hs1 ha
  · next hn =>
    by_cases he : ta = ea
    · simp only [he, ↓reduceIte]; exact okAt_pure hs1 ha
    · simp only [he, ↓reduceIte]
      refine okAt_bind (okAt_fresh hG hs1 "arg" (o.sortOf (ifC cond ta ea))) fun s2 av hs2 g2 ⟨d, f, n2, c2, fe⟩ => ?_
      have hnb := notB_fresh hG (by decide) (fe ▸ f.eq)
      have g02 := (g1.weaken hk).trans g2
      refine okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows g02 hbm)
        (.inr (.inl ⟨d, _, _, by rw [f.eq], hnb, fun h => absurd (c2 ▸ h) f.notClosed, (ha.grows g2).unclosed⟩))
        (fun _ => by rw [f.eq]; exact .eqC (.of_known (ha.grows g2))) (.of_fresh f (by omega) rfl))
        fun s3 _ hs3 g3 hl3 => ?_
      refine okAt_bind (okAt_meaning hs3 av a (fun d' T' e hm => ?_) ((ha.grows (g2.trans g3)).unclosed))
        fun s4 _ hs4 g4 h4 => ?_
      · rw [f.eq] at e; cases e
        refine ⟨fun n' hn' => ?_, .inr (hl3 d _ _ (by rw [f.eq]) f.made)⟩
        rw [f.idx] at hn'; cases hn'
        have := g3.next; have := g1.next
        exact ⟨by omega, by omega⟩
      · have hne : av ≠ a := fun e => hn d _ (by rw [← e, f.eq])
        rw [f.eq] at h4 ⊢
        exact okAt_pure hs4 (known_uconst hnb (h4.1 (f.eq ▸ hne) d _ rfl) f.vis
          fun _ => g4.lhs _ (hl3 d _ _ (by rw [f.eq]) f.made))

/-- **The arguments of a merged call keep the state** (the `mapM` of `mergeLoop`). -/
theorem okAt_mergedArgs {o : Ops} (hG : Good2 o X) {k : Nat} {r : SmtTerm → SmtTerm → G SmtTerm} (hr : RecOk X r)
    {cond bm : SmtTerm} : ∀ (ps : List (SmtTerm × SmtTerm)) {s : St}, Inv2 X s → k ≤ s.next →
    Free (Unclosed X s) bm → (∀ p ∈ ps, Known X s (ifC cond p.1 p.2)) →
    OkAt X k s (ps.mapM fun (ta, ea) => G.mergedArg o r cond bm ta ea) (fun s' as => ∀ a ∈ as, Known X s' a)
  | [], s, hs, _, _, _ => okAt_pure hs (by simp)
  | (ta, ea) :: ps, s, hs, hk, hbm, hp => by
    rw [List.mapM_cons]
    refine okAt_bind (okAt_mergedArg hG hs hk hr hbm (hp _ (List.mem_cons_self ..))) fun s1 a hs1 g1 ha => ?_
    refine okAt_bind (okAt_mergedArgs hG hr ps hs1 (Nat.le_trans hk g1.next) (free_unclosed_grows g1 hbm)
      fun p hp' => (hp p (by simp [hp'])).grows g1) fun s2 as hs2 g2 has => ?_
    refine okAt_pure hs2 fun x hx => ?_
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha.grows g2
    · exact has x hx

/-- **The merged call keeps the state**: after its fresh symbol `v`, the clause that defines `v` as the
call on the blocker of the merged calls, and its meaning. -/
theorem okAt_mergedCall {k : Nat} {s0 s : St} {o : Ops} (hG : Good2 o X) (hs : Inv2 X s)
    {v : SmtTerm} {d : native_String} {T : SmtType} (hf : FreshAt X s0 v d T) (hv : v = o.fresh s0.next "call" T)
    (hlt : s0.next < s.next) (hk : k ≤ s0.next) (hnc : d ∉ s.clauses.closed)
    {bm call : SmtTerm} (hbm : Free (Unclosed X s) bm) (hc : Known X s call) :
    OkAt X k s (do G.guarded bm (.eq v call) ("merge-calls", "definition"); G.meaning v call)
      (fun s' _ => Known X s' v ∧ s'.clauses.closed = s.clauses.closed ++ [d]) := by
  have hnb := notB_fresh hG (by decide) (hv.symm.trans hf.eq)
  refine okAt_bind_run (okAt_guarded hG hs _ hbm
    (.inr (.inl ⟨d, T, _, by rw [hf.eq], hnb, fun h => absurd h hnc, hc.unclosed⟩))
    (fun _ => by rw [hf.eq]; exact .eqC (.of_known hc)) (.of_fresh hf hlt rfl)) fun hs1 g1 hl1 => ?_
  have hl := hl1 d T _ (by rw [hf.eq]) hf.made
  have hM := okAt_meaning (k := k) hs1 v call (fun d' T' e _ => by
    rw [hf.eq] at e; cases e
    refine ⟨fun n' hn' => ?_, .inr hl⟩
    rw [hf.idx] at hn'; cases hn'
    have := g1.next
    exact ⟨by omega, hk⟩) ((hc.grows g1).unclosed)
  refine ⟨hM.1, hM.2.1, ?_⟩
  have h := hM.2.2
  · have hne : v ≠ call := fun e => hc.not (by
      rw [← e, hf.eq]; exact .inr (.inl ⟨by simp [argsOf], (fun _ h => by cases h), d, by simp [mentionsName],
        hf.made, .inl hnc⟩))
    have hcl : (G.meaning v call (G.guarded bm (.eq v call) ("merge-calls", "definition") s).2).2.clauses.closed = s.clauses.closed ++ [d] := by
      rw [h.2 hne, hf.eq]; rfl
    refine ⟨?_, hcl⟩
    have hl' := hM.2.1.lhs _ hl
    have hd' : d ∈ (G.meaning v call (G.guarded bm (.eq v call) ("merge-calls", "definition") s).2).2.clauses.closed := by
      rw [hcl]; simp
    revert hl' hd'
    rw [hf.eq]
    exact fun hl' hd' => known_uconst hnb hd' hf.vis fun _ => hl'

/-- `okAt_mergedCall` in the shape of `mergeLoop`, followed by the rest of the loop. -/
theorem okAt_mergedCall_then {α : Type} {k : Nat} {s0 s : St} {o : Ops} (hG : Good2 o X) (hs : Inv2 X s)
    {v : SmtTerm} {d : native_String} {T : SmtType} (hf : FreshAt X s0 v d T) (hv : v = o.fresh s0.next "call" T)
    (hlt : s0.next < s.next) (hk : k ≤ s0.next) (hnc : d ∉ s.clauses.closed)
    {bm call : SmtTerm} (hbm : Free (Unclosed X s) bm) (hc : Known X s call) {m : G α} {R : St → α → Prop}
    (hm : ∀ s', Inv2 X s' → Grows X k s s' → Known X s' v → s'.clauses.closed = s.clauses.closed ++ [d] →
      OkAt X k s' m R) :
    OkAt X k s (G.guarded bm (.eq v call) ("merge-calls", "definition") >>= fun _ => G.meaning v call >>= fun _ => m) R := by
  rw [← bind_assoc]
  exact okAt_bind (okAt_mergedCall hG hs hf hv hlt hk hnc hbm hc) fun s' _ hs' g h => hm s' hs' g h.1 h.2

end Inox.Rules.Coverage.Gen
