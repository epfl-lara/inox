import Inox.Rules.Coverage.PositiveBlocks

/-!
# The symbols of the steps only need levels

`InOrder` and `Acyclic` ask that the symbols that Inox introduces have an order in which each comes after those that its step
mentions. That is more than the checker needs: a symbol may also depend on itself through others, where all of these are Booleans that only
use each other positively, as they have a least fixed point then. `Leveled` says so with levels: a step mentions no symbol of a higher level,
and those of its own level only positively. Each step can have the level that Inox makes its symbol at.

`stepKeys` gives each step how many it depends on, which is the same for two steps that depend on each other and less
for a step that the other doesn't depend on (`keyOf_le`, `reaches_of_keyOf`). So each block of the steps in the order of their keys is of one
level, and positive (`blocksPositive_of_leveled`), and the check of the intended model accepts the steps
(`intendedCheck_arranged_of_leveled`), also where the loops of the starts of calls are cut first. Nothing else is asked of what the steps depend on.
-/

namespace Inox.Rules.Coverage.Levels

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops
  Inox.Rules.Coverage.LoopCut Inox.Rules.Coverage.CutMeant Inox.Rules.Coverage.PositiveBlocks

/-! ## What a graph reaches -/

/-- The node `i` is marked. -/
def Marked (m : Array Bool) (i : Nat) : Prop := m[i]? = some true

/-- The graph `next` on `n` nodes goes from one node to another. -/
inductive Reaches (next : Array (List Nat)) (n i : Nat) : Nat → Prop
  | refl (h : i < n) : Reaches next n i i
  | step {j k : Nat} (h : Reaches next n i j) (hk : k ∈ next.getD j []) (hn : k < n) : Reaches next n i k

theorem Reaches.trans {next : Array (List Nat)} {n i j k : Nat} (h : Reaches next n i j) (h' : Reaches next n j k) :
    Reaches next n i k := by
  induction h' with
  | refl => exact h
  | step _ hk hn ih => exact ih.step hk hn

theorem Reaches.lt {next : Array (List Nat)} {n i j : Nat} (h : Reaches next n i j) : j < n := by
  cases h <;> assumption

/-- A path to another node leaves its first one. -/
theorem Reaches.leaves {next : Array (List Nat)} {n i j : Nat} (h : Reaches next n i j) (hne : j ≠ i) :
    ∃ k, k ∈ next.getD i [] ∧ k ≠ i ∧ Reaches next n k j := by
  induction h with
  | refl => exact absurd rfl hne
  | @step j k h hk hn ih =>
    by_cases hj : j = i
    · subst hj; exact ⟨k, hk, hne, .refl hn⟩
    · obtain ⟨k', h1, h2, h3⟩ := ih hj
      exact ⟨k', h1, h2, h3.step hk hn⟩

theorem marked_set {m : Array Bool} {x i : Nat} (hx : x < m.size) :
    Marked (m.setIfInBounds x true) i ↔ i = x ∨ Marked m i := by
  unfold Marked
  rw [Array.getElem?_setIfInBounds]
  by_cases h : x = i
  · subst h; simp [hx]
  · have h' : i ≠ x := fun e => h e.symm
    simp [h, h']

/-- **`reachFrom` marks what the graph reaches.** -/
theorem reachFrom_spec (next : Array (List Nat)) (stack : List Nat) (seen : Array Bool) :
    (reachFrom next stack seen).size = seen.size ∧
    (∀ i, Marked seen i → Marked (reachFrom next stack seen) i) ∧
    (∀ x ∈ stack, x < seen.size → Marked (reachFrom next stack seen) x) ∧
    (∀ i, Marked (reachFrom next stack seen) i → Marked seen i ∨ ∃ x ∈ stack, Reaches next seen.size x i) ∧
    ((∀ i, Marked seen i → ∀ y ∈ next.getD i [], y < seen.size → Marked seen y ∨ y ∈ stack) →
      ∀ i, Marked (reachFrom next stack seen) i → ∀ y ∈ next.getD i [], y < seen.size →
        Marked (reachFrom next stack seen) y) := by
  fun_induction reachFrom next stack seen with
  | case1 seen => exact ⟨rfl, fun _ h => h, by simp, fun _ h => .inl h, fun h i hi y hy hn => (h i hi y hy hn).resolve_right (by simp)⟩
  | case2 x xs seen hx ih =>
    have hlt : x < seen.size := (Array.getElem?_eq_some_iff.mp hx).1
    rw [Array.size_setIfInBounds] at ih
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨h1, fun i hi => h2 i ((marked_set hlt).mpr (.inr hi)), fun y hy hn => ?_, fun i hi => ?_, fun hc => h5 fun i hi y hy hn => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h2 _ ((marked_set hlt).mpr (.inl rfl))
      · exact h3 y (List.mem_append_right _ hy) hn
    · rcases h4 i hi with h | ⟨y, hy, h⟩
      · rcases (marked_set hlt).mp h with rfl | h
        · exact .inr ⟨_, List.mem_cons_self, .refl hlt⟩
        · exact .inl h
      · rcases List.mem_append.mp hy with hy | hy
        · refine .inr ⟨x, List.mem_cons_self, Reaches.trans (.step (.refl hlt) hy ?_) h⟩
          clear h5 h4 h3 h2 h1 hi
          induction h with
          | refl h => exact h
          | step _ _ _ ih => exact ih
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rcases (marked_set hlt).mp hi with rfl | hi
      · exact .inr (List.mem_append_left _ hy)
      · rcases hc i hi y hy hn with h | h
        · exact .inl ((marked_set hlt).mpr (.inr h))
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl ((marked_set hlt).mpr (.inl rfl))
          · exact .inr (List.mem_append_right _ h)
  | case3 x xs seen hx ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hm : x < seen.size → Marked seen x := fun hlt => by
      unfold Marked
      rw [Array.getElem?_eq_getElem hlt] at hx ⊢
      cases h : seen[x] with
      | true => rfl
      | false => rw [h] at hx; exact absurd rfl hx
    refine ⟨h1, h2, fun y hy hn => ?_, fun i hi => (h4 i hi).imp_right fun ⟨y, hy, h⟩ => ⟨y, List.mem_cons_of_mem _ hy, h⟩,
      fun hc => h5 fun i hi y hy hn => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h2 _ (hm hn)
      · exact h3 y hy hn
    · rcases hc i hi y hy hn with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (hm hn)
        · exact .inr h

/-- What the node `i` reaches. -/
theorem marked_reachFrom {next : Array (List Nat)} {n i j : Nat} (hi : i < n) :
    Marked (reachFrom next [i] (Array.replicate n false)) j ↔ Reaches next n i j := by
  obtain ⟨-, -, h3, h4, h5⟩ := reachFrom_spec next [i] (Array.replicate n false)
  have hno : ∀ k, ¬ Marked (Array.replicate n false) k := fun k h => by
    unfold Marked at h
    obtain ⟨_, h⟩ := Array.getElem?_eq_some_iff.mp h
    simp at h
  rw [Array.size_replicate] at h3 h4 h5
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := (h4 j h).resolve_left (hno j)
    cases List.mem_singleton.mp hx
    exact h
  · intro h
    induction h with
    | refl => exact h3 i List.mem_cons_self hi
    | step _ hk hn ih => exact h5 (fun k hk => absurd hk (hno k)) _ ih _ hk hn

theorem count_mono : ∀ {a b : List Bool}, a.length = b.length → (∀ i : Nat, a[i]? = some true → b[i]? = some true) →
    a.count true ≤ b.count true ∧ (a.count true = b.count true → a = b)
  | [], [], _, _ => by simp
  | x :: a, y :: b, hl, h => by
    obtain ⟨h1, h2⟩ := count_mono (a := a) (b := b) (by simpa using hl) fun (i : Nat) hi => by simpa using h (i + 1) (by simpa using hi)
    have h0 := h 0
    cases x <;> cases y <;> simp at h0 ⊢
    · exact ⟨h1, h2⟩
    · exact ⟨by omega, fun h => by omega⟩
    · exact ⟨h1, h2⟩

/-- The marks of a node that another one reaches are among those of this one, and the same where there are as many. -/
theorem reach_count {next : Array (List Nat)} {n i j : Nat} (h : Reaches next n i j) (hi : i < n) :
    (reachFrom next [j] (Array.replicate n false)).count true ≤ (reachFrom next [i] (Array.replicate n false)).count true ∧
    ((reachFrom next [j] (Array.replicate n false)).count true = (reachFrom next [i] (Array.replicate n false)).count true →
      reachFrom next [j] (Array.replicate n false) = reachFrom next [i] (Array.replicate n false)) := by
  have hsz := fun i => (reachFrom_spec next [i] (Array.replicate n false)).1
  have hm : ∀ k, Marked (reachFrom next [j] (Array.replicate n false)) k → Marked (reachFrom next [i] (Array.replicate n false)) k :=
    fun k hk => (marked_reachFrom hi).mpr (h.trans ((marked_reachFrom h.lt).mp hk))
  have hsj := (hsz j).trans (hsz i).symm
  generalize reachFrom next [j] (Array.replicate n false) = a at hm hsj ⊢
  generalize reachFrom next [i] (Array.replicate n false) = b at hm hsj ⊢
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨h1, h2⟩ := count_mono (a := a) (b := b) (by simpa using hsj) fun k hk => by simpa [Marked] using hm k (by simpa [Marked] using hk)
  simp only [List.count_toArray]
  exact ⟨h1, fun h => by rw [h2 h]⟩

/-! ## The keys of the steps -/

/-- The graph of the steps. -/
def graph (sts : List Step) : Array (List Nat) := (stepUses sts).toArray

/-- What the step `i` reaches. -/
def reached (sts : List Step) (i : Nat) : Array Bool :=
  reachFrom (graph sts) [i] (Array.replicate sts.length false)

/-- The key of the step `i`. -/
def keyOf (sts : List Step) (i : Nat) : Nat :=
  (reached sts i).count true * (sts.length + 1) + ((List.range sts.length).find? fun k =>
    (reached sts i)[k]? == some true &&
      ((List.range sts.length).map fun i => (reached sts i).count true)[k]? == some ((reached sts i).count true)).getD sts.length

theorem stepKeys_eq (sts : List Step) : stepKeys sts = (List.range sts.length).map (keyOf sts) := by
  unfold stepKeys keyOf reached graph
  simp only [List.map_map, List.getElem?_toArray]
  rfl

theorem getD_le {n : Nat} {p : Nat → Bool} : ((List.range n).find? p).getD n ≤ n := by
  cases h : (List.range n).find? p with
  | none => exact Nat.le_refl _
  | some k => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))

/-- **A step has no smaller key than those that it reaches.** -/
theorem keyOf_le {sts : List Step} {i j : Nat} (h : Reaches (graph sts) sts.length i j) (hi : i < sts.length) :
    keyOf sts j ≤ keyOf sts i := by
  obtain ⟨h1, h2⟩ := reach_count h hi
  rcases Nat.lt_or_eq_of_le h1 with hlt | he
  · unfold keyOf
    have h3 : (reached sts j).count true + 1 ≤ (reached sts i).count true := hlt
    have h4 := Nat.mul_le_mul_right (sts.length + 1) h3
    rw [Nat.add_mul, Nat.one_mul] at h4
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    refine Nat.le_trans (Nat.add_le_add_left getD_le _) ?_
    omega
  · have h5 : reached sts j = reached sts i := h2 he
    unfold keyOf
    rw [h5]

/-- **Steps with the same key reach each other.** -/
theorem reaches_of_keyOf {sts : List Step} {i j : Nat} (hi : i < sts.length) (hj : j < sts.length)
    (h : keyOf sts i = keyOf sts j) : Reaches (graph sts) sts.length i j := by
  have hex : ∀ i, i < sts.length → ∃ k, k < sts.length ∧ Reaches (graph sts) sts.length i k ∧ Reaches (graph sts) sts.length k i ∧
      keyOf sts i = (reached sts i).count true * (sts.length + 1) + k := by
    intro i hi
    unfold keyOf
    cases hf : (List.range sts.length).find? _ with
    | none =>
      have h0 := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
      have hm : (reached sts i)[i]? = some true := (marked_reachFrom hi).mpr (.refl hi)
      simp [hm, hi] at h0
    | some k =>
      have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hp
      have hr : Reaches (graph sts) sts.length i k := (marked_reachFrom hi).mp hp.1
      refine ⟨k, hk, hr, (marked_reachFrom hk).mp ?_, rfl⟩
      rw [(reach_count hr hi).2 hp.2]
      exact (marked_reachFrom hi).mpr (.refl hi)
  obtain ⟨k, hk, h1, -, e1⟩ := hex i hi
  obtain ⟨k', hk', -, h2, e2⟩ := hex j hj
  rw [e1, e2] at h
  have hkk : k = k' := by
    have := congrArg (· % (sts.length + 1)) h
    simpa [Nat.mul_add_mod_of_lt, Nat.lt_succ_of_lt hk, Nat.lt_succ_of_lt hk', Nat.mul_comm _ (sts.length + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt] using this
  exact h1.trans (hkk ▸ h2)

/-- The graph of the steps goes from a step to those whose symbols it mentions. -/
theorem mem_graph {sts : List Step} {i k : Nat} {st : Step} (hst : sts[i]? = some st) :
    k ∈ (graph sts).getD i [] ↔ ∃ st' s, sts[k]? = some st' ∧ symName st' = some s ∧ Mentions st s := by
  unfold graph stepUses
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, hst, Option.map_some, Option.getD_some,
    List.mem_filterMap]
  constructor
  · rintro ⟨⟨o, k'⟩, hm, h⟩
    dsimp only at h
    split at h
    · next hs =>
      cases h
      cases o with
      | none => cases hs
      | some s =>
        have hg := List.mem_zipIdx_iff_getElem?.mp hm
        simp only [List.getElem?_map] at hg
        cases hk : sts[k]? with
        | none => rw [hk] at hg; cases hg
        | some st' =>
          rw [hk] at hg
          refine ⟨st', s, rfl, by simpa using hg, ?_⟩
          have hs : (addClauseNames {} st.clauses).contains s = true := hs
          rw [Inox.contains_addClauseNames] at hs
          simpa [Mentions] using hs
    · cases h
  · rintro ⟨st', s, hk, hs, t, ht, hm⟩
    refine ⟨(some s, k), List.mem_zipIdx_iff_getElem?.mpr (by simp [hk, hs]), ?_⟩
    have : (addClauseNames {} st.clauses).contains s = true := by
      rw [Inox.contains_addClauseNames]
      simp only [Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨t, ht, hm⟩
    dsimp only
    rw [Option.any_some, this]
    rfl

/-! ## The blocks of steps with keys -/

theorem blocksFrom_keys {first : Std.HashMap native_String Nat} {P : List (Step × Nat)}
    (hf : ∀ s v, first[s]? = some v → ∃ p, P[v]? = some p ∧ Mentions p.1 s)
    (hs : P.Pairwise fun p q => p.2 ≤ q.2)
    (hm : ∀ p ∈ P, ∀ q ∈ P, ∀ s, symName q.1 = some s → Mentions p.1 s → q.2 ≤ p.2) :
    ∀ (rest : List (Step × Nat)) (i : Nat) (acc : List (Nat × List Step)), P.drop i = rest →
      (∀ b ∈ acc, b.1 < i ∧ ∃ p, P[b.1]? = some p ∧ ∀ st ∈ b.2, (st, p.2) ∈ P) →
      ∀ b ∈ blocksFrom first i acc (rest.map (·.1)), ∃ k, ∀ st ∈ b, (st, k) ∈ P
  | [], _, acc, _, hi => by
    intro b hb
    rw [List.map_nil, blocksFrom, List.mem_reverse] at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨-, p, -, h⟩ := hi b' hb'
    exact ⟨p.2, h⟩
  | p :: rest, i, acc, hd, hi => by
    have hst : P[i]? = some p := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hin : p ∈ P := List.mem_of_getElem? hst
    have hle : ∀ {a b : Nat} {x y : Step × Nat}, P[a]? = some x → P[b]? = some y → a ≤ b → x.2 ≤ y.2 := by
      intro a b x y hx hy hab
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hy
      rcases Nat.lt_or_eq_of_le hab with h | h
      · exact List.pairwise_iff_getElem.mp hs a b h1 h2 h
      · subst h; exact Nat.le_refl _
    rw [List.map_cons, blocksFrom_cons]
    refine blocksFrom_keys hf hs hm rest (i + 1) _ (by rw [← List.drop_drop, hd]; rfl) fun b hb => ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨Nat.lt_succ_self i, p, hst, fun st h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · obtain ⟨m, hm', h⟩ := List.mem_flatten.mp h
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm')
        obtain ⟨hlt, q, hq, hall⟩ := hi b ((List.takeWhile_sublist _).subset hb)
        have hj : firstAt first i p.1 ≤ b.1 := of_decide_eq_true (List.all_eq_true.mp List.all_takeWhile b hb)
        suffices q.2 = p.2 from this ▸ hall st h
        refine Nat.le_antisymm (hle hq hst (Nat.le_of_lt hlt)) ?_
        cases hsy : symName p.1 with
        | none => rw [firstAt_none hsy] at hj; omega
        | some s =>
          rw [firstAt_some hsy, Std.HashMap.getD_eq_getD_getElem?] at hj
          cases hv : first[s]? with
          | none => rw [hv] at hj; exact absurd hj (by simpa using hlt)
          | some v =>
            rw [hv] at hj
            obtain ⟨p0, h0, hm0⟩ := hf s v hv
            exact Nat.le_trans (hm p0 (List.mem_of_getElem? h0) p hin s hsy hm0) (hle h0 hq hj)
      · cases List.mem_singleton.mp h
        exact hin
    · obtain ⟨h1, h2⟩ := hi b ((List.dropWhile_sublist _).subset hb)
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩

/-- **The steps of a block have the same key**, for any keys that grow along the steps and that are no smaller where a
step mentions the symbol of another one. -/
theorem blocksOf_keys {P : List (Step × Nat)} (hs : P.Pairwise fun p q => p.2 ≤ q.2)
    (hm : ∀ p ∈ P, ∀ q ∈ P, ∀ s, symName q.1 = some s → Mentions p.1 s → q.2 ≤ p.2) :
    ∀ b ∈ blocksOf (P.map (·.1)), ∃ k, ∀ st ∈ b, (st, k) ∈ P := by
  refine blocksFrom_keys (fun s v hv => ?_) hs hm P 0 [] rfl (fun _ h => by simp at h)
  rcases firstOf_mentions s (P.map fun p : Step × Nat => p.1) 0 {} v hv with h | ⟨k, st, hk, rfl, hm⟩
  · simp at h
  · rw [List.getElem?_map] at hk
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨p, by simpa using hp, hm⟩

/-! ## The order of steps, whatever they depend on -/

theorem placeRounds_left : ∀ (n : Nat) (sts : List Step), (sts.Pairwise fun a b => symName a ≠ symName b) →
    ∀ a ∈ (placeRounds n sts).1, ∀ b ∈ (placeRounds n sts).2, Apart a b
  | 0, _, _ => by simp [placeRounds]
  | n + 1, sts, hd => by
    have hp := (placeRounds_spec (n + 1) sts).1
    have hd' := hp.symm.pairwise hd fun h => h.symm
    have hne := (List.pairwise_append.mp hd').2.2
    have hin : ∀ b ∈ (placeRounds (n + 1) sts).2, b ∈ sts := fun b h => hp.mem_iff.mp (List.mem_append_right _ h)
    intro a ha b hb
    have hab := hne a ha b hb
    have hbs := hin b hb
    rw [placeRounds] at ha hb
    split at ha
    · cases ha
    · next hemp =>
      rw [ite_eq_right hemp] at hb
      rcases List.mem_append.mp ha with ha | ha
      · intro s hs hm
        rcases readyB_iff.mp (List.mem_filter.mp ha).2 s hm with h | h
        · exact hab (h.trans hs.symm)
        · rw [(mem_introducedNames sts).mpr ⟨b, hbs, hs⟩] at h
          cases h
      · exact placeRounds_left n _ (hd.filter _) a ha b hb

/-- The first steps of `orderStepsPlaced` are in an order, and mention no symbol of the others. -/
theorem orderStepsPlaced_spec {sts : List Step} (hd : sts.Pairwise fun a b => symName a ≠ symName b) :
    (orderStepsPlaced sts).1.Perm sts ∧ ((orderStepsPlaced sts).1.take (orderStepsPlaced sts).2).Pairwise Apart ∧
      ∀ a ∈ (orderStepsPlaced sts).1.take (orderStepsPlaced sts).2,
        ∀ b ∈ (orderStepsPlaced sts).1.drop (orderStepsPlaced sts).2, Apart a b := by
  refine ⟨(orderSteps_spec sts).1, ?_⟩
  unfold orderStepsPlaced
  generalize orderTried sts = p
  obtain ⟨places, n⟩ := p
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hp, ho⟩, hl⟩ := h
    have hperm : (places.filterMap (sts.toArray[·]?)).Perm sts := by
      have h := (hp ▸ List.mergeSort_perm places (fun a b => decide (a ≤ b))).filterMap
        (sts.toArray[·]?)
      rw [filterMap_range_getElem?] at h
      exact h.symm
    generalize places.filterMap (sts.toArray[·]?) = ord at hperm ho hl ⊢
    have hdd := List.take_append_drop n ord
    generalize ord.take n = done at ho hl hdd ⊢
    generalize ord.drop n = left at hl hdd ⊢
    subst hdd
    obtain ⟨hq, hw⟩ := placeRounds_spec left.length left
    have hdis := (List.pairwise_append.mp (hperm.symm.pairwise hd fun h => h.symm)).2.1
    have hcross : ∀ a ∈ done, ∀ b ∈ left, Apart a b := by
      intro a ha b hb s' hs' hm
      rcases hl with hl | hl
      · rw [List.isEmpty_iff.mp hl] at hb; cases hb
      · refine (orderedB_iff.mp hl).1 (.root b.const) (List.mem_map_of_mem hb) s' hs' ?_
        obtain ⟨t, ht, hm⟩ := hm
        exact (named_addTerms _ _).mpr (.inr ⟨t, List.mem_flatMap.mpr ⟨a, ha, ht⟩, hm⟩)
    rw [← List.length_append, List.take_left, List.drop_left]
    refine ⟨List.pairwise_append.mpr ⟨(orderedB_iff.mp ho).2, hw hdis, fun a ha b hb =>
      hcross a ha b (hq.mem_iff.mp (List.mem_append_left _ hb))⟩, fun a ha b hb => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hcross a ha b (hq.mem_iff.mp (List.mem_append_right _ hb))
    · exact placeRounds_left _ _ hdis a ha b hb
  · rw [List.take_left, List.drop_left]
    exact ⟨(placeRounds_spec sts.length sts).2 hd, placeRounds_left _ _ hd⟩

/-! ## Levels -/

/-- The symbols of the steps that have the level of `s`. -/
def levelOf (rank : native_String → Nat) (sts : List Step) (s : native_String) : List native_String :=
  (sts.filterMap symName).filter fun s' => rank s' == rank s

/-- **The symbols of the steps have levels**: a step mentions no symbol of a higher level than its own, and where it
mentions another one of its own level, it introduces a Boolean and mentions those of this level only positively. Symbols with an order
(`Acyclic`) have levels, each its own. -/
def Leveled (sts : List Step) : Prop :=
  ∃ rank : native_String → Nat, ∀ a ∈ sts, ∀ b ∈ sts, ∀ s s', symName a = some s → symName b = some s' → Mentions a s' →
    rank s' ≤ rank s ∧ (s' ≠ s → rank s' = rank s →
      (∃ s, __eo_to_smt a.const = .UConst s .Bool) ∧ PosStep (levelOf rank sts s) a)

theorem Leveled.of_acyclic {sts : List Step} (h : Acyclic sts) : Leveled sts := by
  obtain ⟨rank, h⟩ := h
  refine ⟨rank, fun a ha b hb s s' hs hs' hm => ?_⟩
  by_cases he : s = s'
  · subst he; exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  · have := h a ha b hb s s' hs hs' he hm
    exact ⟨Nat.le_of_lt this, fun _ he => by omega⟩

/-- Steps that only the blockers of the starts of calls keep from an order (`LoopsCut`) have levels once their loops are cut. -/
theorem Leveled.of_loopsCut {calls : Term → Bool} {sts : List Step} (hd : sts.Pairwise fun a b => symName a ≠ symName b)
    (hi : ∀ st ∈ sts, Introduces st) (hl : LoopsCut calls sts) : Leveled (cutLoops calls sts).1 :=
  .of_acyclic (acyclic_cutLoops hd hi hl)

theorem Leveled.subset {sts sts' : List Step} (h : Leveled sts) (hs : ∀ st ∈ sts', st ∈ sts) : Leveled sts' := by
  obtain ⟨rank, h⟩ := h
  refine ⟨rank, fun a ha b hb s s' h1 h2 hm => ?_⟩
  obtain ⟨h3, h4⟩ := h a (hs a ha) b (hs b hb) s s' h1 h2 hm
  refine ⟨h3, fun hne he => (h4 hne he).imp_right fun h => PosStep.subset (fun s0 h0 => ?_) h⟩
  simp only [levelOf, List.mem_filter, List.mem_filterMap] at h0 ⊢
  obtain ⟨⟨st, hst, hn⟩, hr⟩ := h0
  exact ⟨⟨st, hs st hst, hn⟩, hr⟩

/-- **Where the symbols have levels, the blocks that the checker makes are positive.** -/
theorem blocksPositive_of_leveled {sts : List Step} (hd : sts.Pairwise fun a b => symName a ≠ symName b)
    (hname : ∀ st ∈ sts, ∃ s, symName st = some s) (hl : Leveled sts) : BlocksPositive (orderCycles sts) := by
  obtain ⟨hp, ho, hc⟩ := orderStepsPlaced_spec hd
  have hpc := orderCycles_perm sts
  have hdc := hpc.symm.pairwise hd fun h => h.symm
  -- the steps in their order, as a front and a rest with keys
  obtain ⟨A, D, hAD, hAo, hAD', hperm⟩ : ∃ A D, orderCycles sts = A ++ componentOrder D ∧ A.Pairwise Apart ∧
      (∀ a ∈ A, ∀ b ∈ D, Apart a b) ∧ (A ++ D).Perm sts := by
    refine ⟨(orderStepsPlaced sts).1.take (orderStepsPlaced sts).2, (orderStepsPlaced sts).1.drop (orderStepsPlaced sts).2, ?_, ho, hc,
      by rw [List.take_append_drop]; exact hp⟩
    unfold orderCycles
    dsimp only
    split
    · next h =>
      have h : (orderStepsPlaced sts).2 = (orderStepsPlaced sts).1.length := eq_of_beq h
      rw [h, List.take_length, List.drop_length]
      simp [componentOrder, stepKeys]
    · rfl
  have hDs : ∀ st ∈ D, st ∈ sts := fun st h => hperm.mem_iff.mp (List.mem_append_right _ h)
  have hAD2 := hperm.symm.pairwise hd fun h => h.symm
  have hDd := (List.pairwise_append.mp hAD2).2.1
  let K : List (Step × Nat) := (D.zip (stepKeys D)).mergeSort fun a b => a.2 ≤ b.2
  have hK : ∀ p ∈ K, ∃ i, ∃ h : i < D.length, p = (D[i], keyOf D i) := by
    intro p hpK
    have := (List.mergeSort_perm _ _).mem_iff.mp hpK
    rw [stepKeys_eq] at this
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp this
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
    have h3 : i < D.length := by simpa using h1
    exact ⟨i, h3, by rw [← h2]; simp⟩
  have hDi : ∀ i j (hi : i < D.length) (hj : j < D.length), symName D[i] = symName D[j] → i = j := by
    intro i j hi hj h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · exact absurd h (List.pairwise_iff_getElem.mp hDd i j hi hj h')
    · exact h'
    · exact absurd h.symm (List.pairwise_iff_getElem.mp hDd j i hj hi h')
  let P : List (Step × Nat) := A.zipIdx ++ K.map fun p => (p.1, A.length + p.2)
  have hPf : P.map (·.1) = orderCycles sts := by
    rw [hAD]
    simp only [P, List.map_append, List.map_map, List.zipIdx_map_fst]
    rfl
  have hAi : ∀ p ∈ A.zipIdx, ∃ h : p.2 < A.length, A[p.2] = p.1 := fun p h =>
    List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)
  have hsorted : P.Pairwise fun p q => p.2 ≤ q.2 := by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
      simp only [List.getElem_zipIdx]
      omega
    · refine List.pairwise_map.mpr ((List.pairwise_mergeSort (le := fun a b : Step × Nat => decide (a.2 ≤ b.2)) ?_ ?_ _).imp ?_)
      · intro a b c h1 h2
        exact decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
      · intro a b
        simpa using Nat.le_total a.2 b.2
      · intro a b h
        exact Nat.add_le_add_left (of_decide_eq_true h) _
    · intro a ha b hb
      obtain ⟨h1, -⟩ := hAi a ha
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hb
      exact Nat.le_trans (Nat.le_of_lt h1) (Nat.le_add_right _ _)
  have hgr : ∀ i j (hi : i < D.length) (hj : j < D.length) s, symName D[j] = some s → Mentions D[i] s →
      j ∈ (graph D).getD i [] := fun i j hi hj s hs hm =>
    (mem_graph (List.getElem?_eq_getElem hi)).mpr ⟨_, s, List.getElem?_eq_getElem hj, hs, hm⟩
  have hment : ∀ p ∈ P, ∀ q ∈ P, ∀ s, symName q.1 = some s → Mentions p.1 s → q.2 ≤ p.2 := by
    intro p hp' q hq s hs hm
    rcases List.mem_append.mp hp' with hp' | hp' <;> rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨h1, e1⟩ := hAi p hp'
      obtain ⟨h2, e2⟩ := hAi q hq
      refine Nat.le_of_not_lt fun hlt => ?_
      have := List.pairwise_iff_getElem.mp hAo p.2 q.2 h1 h2 hlt
      rw [e1, e2] at this
      exact this s hs hm
    · obtain ⟨h1, e1⟩ := hAi p hp'
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      obtain ⟨j, hj, rfl⟩ := hK q' hq'
      exact absurd hm (hAD' p.1 (e1 ▸ List.getElem_mem h1) _ (List.getElem_mem hj) s hs)
    · obtain ⟨h1, -⟩ := hAi q hq
      obtain ⟨p', -, rfl⟩ := List.mem_map.mp hp'
      exact Nat.le_trans (Nat.le_of_lt h1) (Nat.le_add_right _ _)
    · obtain ⟨p', hp0, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, hi, rfl⟩ := hK p' hp0
      obtain ⟨j, hj, rfl⟩ := hK q' hq'
      exact Nat.add_le_add_left (keyOf_le (.step (.refl hi) (hgr i j hi hj s hs hm) hj) hi) _
  intro b hb hsev
  rw [← hPf] at hb
  obtain ⟨k, hk⟩ := blocksOf_keys hsorted hment b hb
  have hbd : b.Pairwise fun a b => symName a ≠ symName b := by
    have := flatten_blocksOf (P.map (·.1))
    rw [hPf] at this hb
    rw [← this] at hdc
    exact (List.pairwise_flatten.mp hdc).1 b hb
  intro st hst
  -- another step of the block
  obtain ⟨st2, hst2, hne⟩ : ∃ st2 ∈ b, symName st2 ≠ symName st := by
    match b, hsev, hst, hbd with
    | [x], h, _, _ => exact absurd rfl (h x)
    | x :: y :: l, _, h, hp =>
      have hxy := (List.pairwise_cons.mp hp).1 y List.mem_cons_self
      by_cases hx : symName x = symName st
      · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, fun h => hxy (hx.trans h.symm)⟩
      · exact ⟨x, List.mem_cons_self, hx⟩
  -- the steps of the block are of the rest, and reach each other
  have hidx : ∀ st' ∈ b, ∃ j, ∃ hj : j < D.length, D[j] = st' ∧ A.length + keyOf D j = k := by
    have hA : ∀ st' ∈ b, (st', k) ∈ A.zipIdx → ∀ st'' ∈ b, symName st'' = symName st' := by
      intro st' h' hz st'' h''
      obtain ⟨h1, e1⟩ := hAi _ hz
      rcases List.mem_append.mp (hk st'' h'') with h | h
      · obtain ⟨h2, e2⟩ := hAi _ h
        exact congrArg symName (e2.symm.trans e1)
      · obtain ⟨q, -, e⟩ := List.mem_map.mp h
        have := congrArg Prod.snd e
        simp only at this h1
        omega
    intro st' h'
    rcases List.mem_append.mp (hk st' h') with h | h
    · exact absurd ((hA st' h' h st2 hst2).trans (hA st' h' h st hst).symm) hne
    · obtain ⟨q, hq, e⟩ := List.mem_map.mp h
      obtain ⟨j, hj, rfl⟩ := hK q hq
      cases e
      exact ⟨j, hj, rfl, rfl⟩
  obtain ⟨rank, hrank⟩ := hl
  have hedge : ∀ i j, Reaches (graph D) D.length i j → ∀ (hi : i < D.length) (hj : j < D.length) s s', symName D[i] = some s →
      symName D[j] = some s' → rank s' ≤ rank s := by
    intro i j h hi
    induction h with
    | refl => intro _ s s' h1 h2; rw [h1] at h2; cases h2; exact Nat.le_refl _
    | @step j k' h hk' hn ih =>
      intro hj' s s' h1 h2
      have hjl := h.lt
      obtain ⟨s0, h0⟩ := hname _ (hDs _ (List.getElem_mem hjl))
      obtain ⟨st', s1, h3, h4, h5⟩ := (mem_graph (List.getElem?_eq_getElem hjl)).mp hk'
      rw [List.getElem?_eq_getElem hj'] at h3
      cases h3
      rw [h2] at h4; cases h4
      exact Nat.le_trans (hrank _ (hDs _ (List.getElem_mem hjl)) _ (hDs _ (List.getElem_mem hj')) s0 s' h0 h2 h5).1 (ih hjl s s0 h1 h0)
  obtain ⟨i, hi, rfl, hki⟩ := hidx st hst
  obtain ⟨s, hs⟩ := hname _ (hDs _ (List.getElem_mem hi))
  have hsame : ∀ st' ∈ b, ∀ s', symName st' = some s' → rank s' = rank s := by
    intro st' h' s' hs'
    obtain ⟨j, hj, rfl, hkj⟩ := hidx st' h'
    have he : keyOf D i = keyOf D j := by omega
    exact Nat.le_antisymm (hedge i j (reaches_of_keyOf hi hj he) hi hj s s' hs hs')
      (hedge j i (reaches_of_keyOf hj hi he.symm) hj hi s' s hs' hs)
  obtain ⟨j, hj, rfl, hkj⟩ := hidx st2 hst2
  have he : keyOf D i = keyOf D j := by omega
  have hij := reaches_of_keyOf hi hj he
  obtain ⟨m, hm1, hm2, hm3⟩ := hij.leaves fun h => hne (by subst h; rfl)
  obtain ⟨stm, sm, h3, h4, h5⟩ := (mem_graph (List.getElem?_eq_getElem hi)).mp hm1
  obtain ⟨hml, rfl⟩ := List.getElem?_eq_some_iff.mp h3
  have hmi : Reaches (graph D) D.length m i := hm3.trans (reaches_of_keyOf hj hi he.symm)
  have hsm : sm ≠ s := fun h => hm2 (hDi m i hml hi (by rw [h4, hs, h]))
  obtain ⟨h6, h7⟩ := hrank _ (hDs _ (List.getElem_mem hi)) _ (hDs _ (List.getElem_mem hml)) s sm hs h4 h5
  obtain ⟨h8, h9⟩ := h7 hsm (Nat.le_antisymm h6 (hedge m i hmi hml hi sm s h4 hs))
  refine ⟨h8, h9.subset fun s' hs' => ?_⟩
  obtain ⟨st', h', hc'⟩ := List.mem_filterMap.mp hs'
  have hn := symName_of_cycleConst hc'
  refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨st', ?_, hn⟩, by simpa using hsame st' h' s' hn⟩
  obtain ⟨j', hj', rfl, -⟩ := hidx st' h'
  exact hDs _ (List.getElem_mem hj')

/-! ## The check of the intended model -/

theorem arrangement_eq (r : TermSteps) : ∃ sts, arrangement r = orderCycles sts := ⟨_, rfl⟩

theorem firstArranged_eq (r : TermSteps) : ∃ sts, (firstArranged r).1 = orderCycles sts := by
  unfold firstArranged
  dsimp only
  split
  · exact arrangement_eq r
  · exact arrangement_eq _

/-- **The steps as the checker arranges them have an intended model where their symbols have levels**, as the checker arranges them
first, or once the loops of the starts of calls are cut. -/
theorem intendedCheck_arranged_of_leveled {r : TermSteps}
    (h : (StepsGiven (modelBase (withSteps r (firstArranged r))) (firstArranged r).1 ∧ Leveled (firstArranged r).1) ∨
      (loopTargets (startsCall r) (firstArranged r).1 ≠ [] ∧
        StepsGiven (modelBase (withSteps r (cutArranged r (firstArranged r)))) (firstArranged r).1 ∧
        Leveled (cutLoops (startsCall r) (firstArranged r).1).1)) :
    intendedCheck (arranged r) = true := by
  refine intendedCheck_arranged_of_positive (h.imp (fun ⟨h, hl⟩ => ⟨h, ?_⟩) fun ⟨hc, h, hl⟩ => ⟨hc, h, ?_⟩)
  · obtain ⟨sts, he⟩ := firstArranged_eq r
    rw [he] at h hl ⊢
    have hp := orderCycles_perm sts
    exact blocksPositive_of_leveled (hp.pairwise h.once fun h => h.symm)
      (fun st hst => (h.introduces st (hp.mem_iff.mpr hst)).name) (hl.subset fun st hst => hp.mem_iff.mpr hst)
  · exact blocksPositive_of_leveled (symName_ne_cutLoops h.once)
      (fun st hst => (introduces_cutLoops h.once h.introduces st hst).name) hl

end Inox.Rules.Coverage.Levels
