/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Arrange
public import Inox.Rules.Coverage.Introduced
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtTranslate
import all Cpc.SmtTyping

@[expose] public section

/-!
# Steps that depend on each other through the calls that they start

`InOrder` (`Introduced.lean`) asks for an order of the symbols in which each comes after all those
that the other arguments of its step mention. The rules of Inox may have none: a function `f` that
has to differ from every lambda (`b_free`) is compared with a new one, a call of `f` is dispatched
to it, and the lambdas that its body makes are again ones that `f` may be equal to, so that `b_free`
depends on the target of the dispatch, whose blocker rests on `b_free`.

Such a cycle goes through the target of an `Enables` rule that starts a call. That target means that
its call gives a value, which doesn't depend on its blockers, so that these need not come before it.
`LoopsCut` says that this is all that keeps the steps from having an order. Under it, for steps of any
kind and terms of any type:

- `acyclic_cutLoops`: the steps have an order once the checker leaves out what the blockers of these
  targets say of the constants of loops (`cutLoops`);
- `cutLoops_fresh`: each step is fresh in turn, in the order that the checker puts them in, and
  `Read.loops_fresh` says so of the steps that the checker reads the rules as;
- `intendedCheck_cut` (and `LoopCut.intendedCheck_arranged`): the check of the intended model asks no more of the
  order: it accepts the steps where it accepts what each `Enables` step means.

Steps that have an order at all meet `LoopsCut` (`LoopsCut.of_acyclic`), whatever the targets are.
-/

namespace Inox.Rules.Coverage.Loops

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced

set_option linter.internalConstructors false

/-! ## The blocks of the steps -/

/-- No clause of `st` mentions the constant of `st'`. -/
def Apart (st st' : Step) : Prop := ∀ s, symName st' = some s → ¬ Mentions st s

/-- The first step whose clauses mention each name, as `blocksOf` finds it. -/
def firstOf (m : Std.HashMap native_String Nat) (l : List (Step × Nat)) :
    Std.HashMap native_String Nat :=
  l.foldl (init := m) fun m (st, i) =>
    (addClauseNames {} st.clauses).fold (init := m) fun m s => m.insertIfNew s i

theorem getElem?_insertAll (s : native_String) (i : Nat) :
    ∀ (l : List native_String) (m : Std.HashMap native_String Nat),
      (l.foldl (fun m s => m.insertIfNew s i) m)[s]? =
        m[s]?.or (if s ∈ l then some i else none)
  | [], m => by simp
  | a :: l, m => by
    rw [List.foldl_cons, getElem?_insertAll s i l, Std.HashMap.getElem?_insertIfNew]
    by_cases h : a = s
    · subst h
      by_cases hm : a ∈ m
      · obtain ⟨v, hv⟩ : ∃ v, m[a]? = some v := ⟨m[a], Std.HashMap.getElem?_eq_some_getElem hm⟩
        simp [hm]
      · simp [hm]
    · have h' : ¬ s = a := fun e => h e.symm
      simp [h, h']

theorem getElem?_step (s : native_String) (st : Step) (i : Nat) (m : Std.HashMap native_String Nat) :
    (Mentions st s → ((addClauseNames {} st.clauses).fold (init := m) fun m s => m.insertIfNew s i)[s]? =
        m[s]?.or (some i)) ∧
    (¬ Mentions st s → ((addClauseNames {} st.clauses).fold (init := m) fun m s => m.insertIfNew s i)[s]? =
        m[s]?) := by
  have hm : s ∈ (addClauseNames {} st.clauses).toList ↔ Mentions st s := by
    rw [Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem, mentions_iff]; simp
  rw [Std.HashSet.fold_eq_foldl_toList, getElem?_insertAll]
  exact ⟨fun h => by rw [ite_eq_left (hm.mpr h)], fun h => by rw [ite_eq_right (hm.not.mpr h)]; simp⟩

theorem firstOf_le (s : native_String) : ∀ (l : List Step) (n : Nat) (m : Std.HashMap native_String Nat),
    (∀ v, m[s]? = some v → v ≤ n) → ∀ k st, l[k]? = some st → Mentions st s →
      ∃ v, (firstOf m (l.zipIdx n))[s]? = some v ∧ v ≤ n + k
  | [], _, _, _, k, st, h, _ => by simp at h
  | a :: l, n, m, hv, k, st, h, hs => by
    have keep : ∀ (l : List Step) (n : Nat) (m : Std.HashMap native_String Nat) v, m[s]? = some v →
        (firstOf m (l.zipIdx n))[s]? = some v := by
      intro l
      induction l with
      | nil => intro n m v h; exact h
      | cons b l ih =>
        intro n m v h
        rw [List.zipIdx_cons]
        refine ih (n + 1) _ v ?_
        by_cases hb : Mentions b s
        · rw [(getElem?_step s b n m).1 hb, h]; rfl
        · rw [(getElem?_step s b n m).2 hb, h]
    rw [List.zipIdx_cons]
    cases k with
    | zero =>
      cases (Option.some.inj h : a = st)
      cases hm : m[s]? with
      | some v => exact ⟨v, keep l _ _ v (by rw [(getElem?_step s a n m).1 hs, hm]; rfl), hv v hm⟩
      | none => exact ⟨n, keep l _ _ n (by rw [(getElem?_step s a n m).1 hs, hm]; rfl), Nat.le_refl _⟩
    | succ k =>
      have := firstOf_le s l (n + 1) ((addClauseNames {} a.clauses).fold (init := m) fun m s =>
        m.insertIfNew s n) (fun v h => by
          by_cases ha : Mentions a s
          · rw [(getElem?_step s a n m).1 ha] at h
            cases hm : m[s]? with
            | some w => rw [hm] at h; cases h; exact Nat.le_succ_of_le (hv _ hm)
            | none => rw [hm] at h; cases h; exact Nat.le_succ _
          · rw [(getElem?_step s a n m).2 ha] at h; exact Nat.le_succ_of_le (hv v h)) k st h hs
      obtain ⟨v, h1, h2⟩ := this
      exact ⟨v, h1, by omega⟩

theorem firstOf_mentions (s : native_String) : ∀ (l : List Step) (n : Nat)
    (m : Std.HashMap native_String Nat) (v : Nat), (firstOf m (l.zipIdx n))[s]? = some v →
      m[s]? = some v ∨ ∃ k st, l[k]? = some st ∧ v = n + k ∧ Mentions st s
  | [], _, _, v, h => .inl h
  | a :: l, n, m, v, h => by
    rw [List.zipIdx_cons] at h
    rcases firstOf_mentions s l (n + 1) _ v h with h | ⟨k, st, hk, hv, hs⟩
    · by_cases ha : Mentions a s
      · rw [(getElem?_step s a n m).1 ha] at h
        cases hm : m[s]? with
        | some w => rw [hm] at h; exact .inl h
        | none => rw [hm] at h; cases h; exact .inr ⟨0, a, rfl, rfl, ha⟩
      · rw [(getElem?_step s a n m).2 ha] at h; exact .inl h
    · exact .inr ⟨k + 1, st, hk, by omega, hs⟩

theorem lt_of_dropWhile {j : Nat} : ∀ {acc : List (Nat × List Step)},
    acc.Pairwise (fun b b' => b'.1 < b.1) →
      ∀ b ∈ acc.dropWhile (fun b => decide (j ≤ b.1)), b.1 < j
  | [], _, b, h => by simp at h
  | a :: acc, hp, b, h => by
    rw [List.dropWhile_cons] at h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    split at h
    · exact lt_of_dropWhile h2 b h
    · next ha =>
      have ha : a.1 < j := by simpa using ha
      rcases List.mem_cons.mp h with rfl | h
      · exact ha
      · exact Nat.lt_trans (h1 b h) ha

/-- The index of the first step that mentions the constant of `st`, `i` where none does. -/
def firstAt (first : Std.HashMap native_String Nat) (i : Nat) (st : Step) : Nat :=
  match asConst (__eo_to_smt st.const) with
  | some (s, _) => first.getD s i
  | none => i

theorem firstAt_some {first : Std.HashMap native_String Nat} {i : Nat} {st : Step} {s : native_String}
    (h : symName st = some s) : firstAt first i st = first.getD s i := by
  unfold symName at h
  unfold firstAt
  cases hc : asConst (__eo_to_smt st.const) with
  | none => rw [hc] at h; cases h
  | some p => rw [hc] at h; cases h; rfl

theorem firstAt_none {first : Std.HashMap native_String Nat} {i : Nat} {st : Step}
    (h : symName st = none) : firstAt first i st = i := by
  unfold symName at h
  unfold firstAt
  cases hc : asConst (__eo_to_smt st.const) with
  | none => rfl
  | some p => rw [hc] at h; cases h

theorem blocksFrom_cons (first : Std.HashMap native_String Nat) (i : Nat)
    (acc : List (Nat × List Step)) (st : Step) (sts : List Step) :
    blocksFrom first i acc (st :: sts) = blocksFrom first (i + 1)
      ((i, ((acc.takeWhile fun b => decide (firstAt first i st ≤ b.1)).map (·.2)).reverse.flatten ++ [st]) ::
        acc.dropWhile fun b => decide (firstAt first i st ≤ b.1)) sts := by
  rw [blocksFrom]; rfl

theorem blocksFrom_apart {first : Std.HashMap native_String Nat} {l : List Step}
    (hf : ∀ s k st, l[k]? = some st → Mentions st s → ∃ v, first[s]? = some v ∧ v ≤ k) :
    ∀ (rest : List Step) (i : Nat) (acc : List (Nat × List Step)), l.drop i = rest →
      acc.Pairwise (fun b b' => b'.1 < b.1 ∧ ∀ st ∈ b'.2, ∀ st' ∈ b.2, Apart st st') →
      (∀ b ∈ acc, b.1 < i ∧ ∀ st ∈ b.2, ∃ k, k ≤ b.1 ∧ l[k]? = some st) →
      (blocksFrom first i acc rest).Pairwise fun b b' => ∀ st ∈ b, ∀ st' ∈ b', Apart st st'
  | [], i, acc, _, hp, _ => by
    rw [blocksFrom, List.pairwise_reverse, List.pairwise_map]
    exact hp.imp fun h => h.2
  | st :: rest, i, acc, hd, hp, hi => by
    have hst : l[i]? = some st := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    rw [blocksFrom_cons]
    generalize hj : firstAt first i st = j
    have hsplit := List.takeWhile_append_dropWhile (p := fun b : Nat × List Step => decide (j ≤ b.1)) (l := acc)
    have hpa := hsplit ▸ hp
    obtain ⟨-, hp2, hp3⟩ := List.pairwise_append.mp hpa
    have hdrop : ∀ b ∈ acc.dropWhile (fun b => decide (j ≤ b.1)), b ∈ acc := fun b h =>
      (List.dropWhile_sublist _).subset h
    have htake : ∀ b ∈ acc.takeWhile (fun b => decide (j ≤ b.1)), b ∈ acc := fun b h =>
      (List.takeWhile_sublist _).subset h
    have hlt := lt_of_dropWhile (j := j) (hp.imp fun h => h.1)
    refine blocksFrom_apart hf rest (i + 1) _ ?_ (List.pairwise_cons.mpr ⟨fun b' hb' => ⟨(hi b' (hdrop b' hb')).1, ?_⟩, hp2⟩) ?_
    · rw [← List.drop_drop, hd]; rfl
    · intro st0 h0 st' h'
      rcases List.mem_append.mp h' with h' | h'
      · obtain ⟨m, hm, h'⟩ := List.mem_flatten.mp h'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
        exact (hp3 b hb b' hb').2 st0 h0 st' h'
      · cases List.mem_singleton.mp h'
        intro s hs hm
        obtain ⟨k, hk, hl⟩ := (hi b' (hdrop b' hb')).2 st0 h0
        obtain ⟨v, hv, hvk⟩ := hf s k st0 hl hm
        have : j = v := by
          rw [← hj, firstAt_some hs, Std.HashMap.getD_eq_getD_getElem?, hv]; rfl
        have := hlt b' hb'
        omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨Nat.lt_succ_self i, fun st' h' => ?_⟩
        rcases List.mem_append.mp h' with h' | h'
        · obtain ⟨m, hm, h'⟩ := List.mem_flatten.mp h'
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
          obtain ⟨k, hk, hl⟩ := (hi b (htake b hb)).2 st' h'
          exact ⟨k, Nat.le_of_lt (Nat.lt_of_le_of_lt hk (hi b (htake b hb)).1), hl⟩
        · cases List.mem_singleton.mp h'
          exact ⟨i, Nat.le_refl _, hst⟩
      · exact ⟨Nat.lt_succ_of_lt (hi b (hdrop b hb)).1, (hi b (hdrop b hb)).2⟩

/-- **No block mentions the constants of a later one.** -/
theorem blocksOf_apart (sts : List Step) :
    (blocksOf sts).Pairwise fun b b' => ∀ st ∈ b, ∀ st' ∈ b', Apart st st' := by
  refine blocksFrom_apart (l := sts) (fun s k st h hm => ?_) sts 0 [] rfl List.Pairwise.nil
    (fun _ h => by simp at h)
  obtain ⟨v, h1, h2⟩ := firstOf_le s sts 0 {} (by simp) k st h hm
  exact ⟨v, h1, by omega⟩

theorem blocksFrom_single {first : Std.HashMap native_String Nat} {l : List Step}
    (hf : ∀ s v, first[s]? = some v → ∃ st, l[v]? = some st ∧ Mentions st s)
    (hl : l.Pairwise Apart) : ∀ (rest : List Step) (i : Nat) (acc : List (Nat × List Step)),
      l.drop i = rest → (∀ b ∈ acc, b.1 < i) →
      blocksFrom first i acc rest = (acc.map (·.2)).reverse ++ rest.map ([·])
  | [], _, _, _, _ => by simp [blocksFrom]
  | st :: rest, i, acc, hd, hi => by
    have hst : l[i]? = some st := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hj : i ≤ firstAt first i st := by
      cases hs : symName st with
      | none => rw [firstAt_none hs]
      | some s =>
        rw [firstAt_some hs, Std.HashMap.getD_eq_getD_getElem?]
        cases hv : first[s]? with
        | none => exact Nat.le_refl _
        | some v =>
          obtain ⟨st0, h0, hm⟩ := hf s v hv
          refine Nat.le_of_not_lt fun hlt => ?_
          have hlt : v < i := hlt
          obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp h0
          obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.mp hst
          have := List.pairwise_iff_getElem.mp hl v i h1 h2 hlt
          rw [e1, e2] at this
          exact this s hs hm
    have hno : ∀ b ∈ acc, ¬ (decide (firstAt first i st ≤ b.1) = true) := fun b hb h => by
      have := hi b hb; have := of_decide_eq_true h; omega
    have ht : acc.takeWhile (fun b => decide (firstAt first i st ≤ b.1)) = [] := by
      cases acc with
      | nil => rfl
      | cons a acc => rw [List.takeWhile_cons, ite_eq_right (hno a List.mem_cons_self)]
    have hdr : acc.dropWhile (fun b => decide (firstAt first i st ≤ b.1)) = acc := by
      cases acc with
      | nil => rfl
      | cons a acc => rw [List.dropWhile_cons, ite_eq_right (hno a List.mem_cons_self)]
    rw [blocksFrom_cons, ht, hdr, blocksFrom_single hf hl rest (i + 1) _ (by rw [← List.drop_drop, hd]; rfl)
      fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.lt_succ_self i
        · exact Nat.lt_succ_of_lt (hi b hb)]
    simp

/-- Steps in their order are blocks of one step each. -/
theorem blocksOf_ordered {sts : List Step} (h : sts.Pairwise Apart) :
    blocksOf sts = sts.map ([·]) := by
  refine (blocksFrom_single (l := sts) (fun s v hv => ?_) h sts 0 [] rfl (fun _ h => by simp at h)).trans
    (by simp)
  rcases firstOf_mentions s sts 0 {} v hv with h | ⟨k, st, hk, rfl, hm⟩
  · simp at h
  · exact ⟨st, by simpa using hk, hm⟩

/-! ## What the blockers say of the constants of no loop -/

theorem andParts_spec : ∀ (n : Nat) (t x : Term), x ∈ andParts n t →
    (∀ s, mentionsName s (__eo_to_smt x) = true → mentionsName s (__eo_to_smt t) = true) ∧
      (__smtx_typeof (__eo_to_smt t) = SmtType.Bool → __smtx_typeof (__eo_to_smt x) = SmtType.Bool) := by
  intro n t x h
  fun_induction andParts n t with
  | case1 n a b iha ihb =>
    have hb : ∀ s, mentionsName s (__eo_to_smt (.Apply (.Apply (.UOp .and) a) b)) =
        (mentionsName s (__eo_to_smt a) || mentionsName s (__eo_to_smt b)) := fun _ => rfl
    rcases List.mem_append.mp h with h | h
    · exact ⟨fun s hs => by rw [hb, (iha h).1 s hs, Bool.true_or], fun ht => (iha h).2 (typeof_and_bool ht).1⟩
    · exact ⟨fun s hs => by rw [hb, (ihb h).1 s hs, Bool.or_true], fun ht => (ihb h).2 (typeof_and_bool ht).2⟩
  | case2 => cases h
  | case3 => cases List.mem_singleton.mp h; exact ⟨fun _ h => h, fun h => h⟩

theorem mkAnd_foldl (P : Term → Prop) (hP : ∀ a b, P a → P b → P (Extend.mkAnd a b)) :
    ∀ (ts : List Term) (t : Term), P t → (∀ x ∈ ts, P x) → P (ts.foldl (fun b a => Extend.mkAnd a b) t)
  | [], _, h, _ => h
  | a :: ts, t, h, hs => mkAnd_foldl P hP ts _ (hP a t (hs a List.mem_cons_self) h)
      fun x hx => hs x (List.mem_cons_of_mem _ hx)

/-- What `outsideOf` keeps of the blocker `b`: operands that mention none of `names`, each an operand
of `b`, or of the value of one. -/
theorem outsideOf_spec {sts : List Step} {names : List native_String} {b : Term} (P : Term → Prop)
    (ht : P (.Boolean true)) (hP : ∀ a b, P a → P b → P (Extend.mkAnd a b))
    (hb : ∀ x ∈ andParts 100 b, names.any (addClauseNames {} [x]).contains = false → P x)
    (hd : ∀ c rhs, .define c rhs ∈ sts → c ∈ andParts 100 b → ∀ x ∈ andParts 100 rhs,
      names.any (addClauseNames {} [x]).contains = false → P x) : P (outsideOf sts names b) := by
  unfold outsideOf
  dsimp only
  generalize hts : List.filter _ _ = ts
  have hall : ∀ x ∈ ts, P x := by
    intro x hx
    rw [← hts] at hx
    obtain ⟨hx, hn⟩ := List.mem_filter.mp hx
    have hn : names.any (addClauseNames {} [x]).contains = false := by simpa using hn
    obtain ⟨t, h, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · next rhs hf =>
      obtain ⟨st, hst, hf⟩ := List.exists_of_findSome?_eq_some hf
      split at hf
      · next c rhs' =>
        split at hf
        · next he => cases hf; cases eq_of_beq he; exact hd _ _ hst h x hx hn
        · cases hf
      · cases hf
    · cases List.mem_singleton.mp hx; exact hb _ h hn
  have hrev : ∀ x ∈ ts.reverse, P x := fun x h => hall x (List.mem_reverse.mp h)
  split
  · exact ht
  · next t ts' he =>
    rw [he] at hrev
    exact mkAnd_foldl P hP ts' t (hrev t List.mem_cons_self) fun x h => hrev x (List.mem_cons_of_mem _ h)

theorem not_mem_names {names : List native_String} {x : Term}
    (h : names.any (addClauseNames {} [x]).contains = false) {s : native_String} (hs : s ∈ names) :
    mentionsName s (__eo_to_smt x) = false := by
  have := List.any_eq_false.mp h s hs
  rw [Inox.contains_addClauseNames] at this
  simpa using this

theorem not_mem_of_mentions {names : List native_String} {x : Term}
    (h : names.any (addClauseNames {} [x]).contains = false) {s : native_String}
    (hm : mentionsName s (__eo_to_smt x) = true) : s ∉ names := fun hs => by
  rw [not_mem_names h hs] at hm; cases hm

/-! ## Cutting the loops -/

/-- **The symbols have an order but for what the blockers of the targets `calls` mention**: one in
which each comes after those that its step mentions, for all the other steps. -/
def LoopsCut (calls : Term → Bool) (sts : List Step) : Prop :=
  ∃ rank : native_String → Nat, ∀ st ∈ sts, (∀ c bs, st = .enables c bs → calls c = false) →
    ∀ st' ∈ sts, ∀ s s', symName st = some s → symName st' = some s' → s ≠ s' → Mentions st s' →
      rank s' < rank s

theorem LoopsCut.of_acyclic {calls : Term → Bool} {sts : List Step} (h : Acyclic sts) :
    LoopsCut calls sts :=
  let ⟨rank, h⟩ := h
  ⟨rank, fun st hst _ st' hst' => h st hst st' hst'⟩

theorem LoopsCut.perm {calls : Term → Bool} {sts sts' : List Step} (h : LoopsCut calls sts)
    (hp : ∀ st ∈ sts', st ∈ sts) : LoopsCut calls sts' :=
  let ⟨rank, h⟩ := h
  ⟨rank, fun st hst hc st' hst' => h st (hp st hst) hc st' (hp st' hst')⟩

/-- More targets that start calls ask less of the order. -/
theorem LoopsCut.mono {calls calls' : Term → Bool} {sts : List Step} (h : LoopsCut calls sts)
    (hc : ∀ c, calls c = true → calls' c = true) : LoopsCut calls' sts :=
  let ⟨rank, h⟩ := h
  ⟨rank, fun st hst hn => h st hst fun c bs he => by
    cases hk : calls c with
    | false => rfl
    | true => rw [← hn c bs he, hc c hk]⟩

/-- The names of the constants of the loops. -/
def loopNames (sts : List Step) : List native_String :=
  (loopsOf sts).flatMap fun b => b.filterMap stepName

theorem mem_loopNames {sts : List Step} {s : native_String} :
    s ∈ loopNames sts ↔ ∃ b ∈ loopsOf sts, ∃ st ∈ b, symName st = some s := by
  unfold loopNames
  rw [List.mem_flatMap]
  exact exists_congr fun b => and_congr_right fun _ => List.mem_filterMap

/-- The step that `cutLoops` makes of `st`. -/
def cutStep (calls : Term → Bool) (sts : List Step) : Step → Step
  | .enables c bs => if (loopTargets calls sts).contains c then
      .enables c (bs.map (outsideOf sts (loopNames sts))).eraseDups else .enables c bs
  | st => st

theorem cutLoops_eq (calls : Term → Bool) (sts : List Step) :
    (cutLoops calls sts).1 = sts.map (cutStep calls sts) := by
  refine List.map_congr_left fun st _ => ?_
  cases st <;> try rfl
  unfold cutStep
  dsimp only
  split <;> rfl

theorem cutStep_const (calls : Term → Bool) (sts : List Step) (st : Step) :
    (cutStep calls sts st).const = st.const := by
  cases st <;> try rfl
  unfold cutStep
  dsimp only
  split <;> rfl

theorem symName_cutStep (calls : Term → Bool) (sts : List Step) (st : Step) :
    symName (cutStep calls sts st) = symName st := by
  unfold symName; rw [cutStep_const]

theorem mem_blocks {sts : List Step} {st : Step} : st ∈ sts ↔ ∃ b ∈ blocksOf sts, st ∈ b := by
  conv_lhs => rw [← flatten_blocksOf sts]
  exact List.mem_flatten

section
variable {calls : Term → Bool} {sts : List Step} (hd : sts.Pairwise fun a b => symName a ≠ symName b)
include hd

theorem mem_loopTargets {c : Term} {bs : List Term} (hst : Step.enables c bs ∈ sts) :
    (loopTargets calls sts).contains c = true ↔
      calls c = true ∧ ∃ b ∈ loopsOf sts, Step.enables c bs ∈ b := by
  rw [List.contains_iff_mem]
  unfold loopTargets
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, st, hs, h⟩
    split at h
    · next c' bs' =>
      split at h
      · next hc =>
        cases h
        have hin : Step.enables c bs' ∈ sts := mem_blocks.mpr ⟨b, (List.mem_filter.mp hb).1, hs⟩
        have := eq_of_symName hd hin hst rfl
        exact ⟨hc, b, hb, this ▸ hs⟩
      · cases h
    · cases h
  · rintro ⟨hc, b, hb, hs⟩
    exact ⟨b, hb, _, hs, by simp [hc]⟩

/-- The place of the block that introduces each constant. -/
theorem exists_place : ∃ place : native_String → Nat,
    (∀ st ∈ sts, ∀ st' ∈ sts, ∀ s s', symName st = some s → symName st' = some s' → Mentions st s' →
      place s' ≤ place s) ∧
    ∀ st ∈ sts, ∀ st' ∈ sts, ∀ s s', symName st = some s → symName st' = some s' → s ≠ s' →
      place s' = place s → ∃ b ∈ loopsOf sts, st ∈ b ∧ st' ∈ b := by
  let bs := blocksOf sts
  let place : native_String → Nat := fun s => bs.findIdx fun b => b.any fun st => symName st == some s
  have hflat : bs.flatten.Pairwise fun a b => symName a ≠ symName b := by
    show (blocksOf sts).flatten.Pairwise _
    rw [flatten_blocksOf]; exact hd
  have hdis := (List.pairwise_flatten.mp hflat).2
  have key : ∀ st ∈ sts, ∀ s, symName st = some s →
      ∃ h : place s < bs.length, st ∈ bs[place s] := by
    intro st hst s hs
    obtain ⟨b, hb, hsb⟩ := mem_blocks.mp hst
    have hlt : place s < bs.length := List.findIdx_lt_length_of_exists
      ⟨b, hb, List.any_eq_true.mpr ⟨st, hsb, by simp [hs]⟩⟩
    refine ⟨hlt, ?_⟩
    obtain ⟨st1, h1, h1s⟩ := List.any_eq_true.mp (List.findIdx_getElem (w := hlt))
    have h1s : symName st1 = some s := eq_of_beq h1s
    have : st1 ∈ sts := mem_blocks.mpr ⟨_, List.getElem_mem hlt, h1⟩
    exact eq_of_symName hd this hst (h1s.trans hs.symm) ▸ h1
  refine ⟨place, fun st hst st' hst' s s' hs hs' hm => ?_, fun st hst st' hst' s s' hs hs' hne he => ?_⟩
  · obtain ⟨h1, m1⟩ := key st hst s hs
    obtain ⟨h2, m2⟩ := key st' hst' s' hs'
    refine Nat.le_of_not_lt fun hlt => ?_
    exact List.pairwise_iff_getElem.mp (blocksOf_apart sts) _ _ h1 h2 hlt st m1 st' m2 s' hs' hm
  · obtain ⟨h1, m1⟩ := key st hst s hs
    obtain ⟨h2, m2⟩ := key st' hst' s' hs'
    have m2 : st' ∈ bs[place s] := by simpa only [he] using m2
    refine ⟨bs[place s], List.mem_filter.mpr ⟨List.getElem_mem h1, ?_⟩, m1, m2⟩
    refine decide_eq_true ?_
    generalize bs[place s] = b at m1 m2
    match b with
    | [] => cases m1
    | [x] =>
      cases List.mem_singleton.mp m1; cases List.mem_singleton.mp m2
      exact (hne (Option.some.inj (hs.symm.trans hs'))).elim
    | _ :: _ :: _ => simp

variable (hi : ∀ st ∈ sts, Introduces st)
include hi

omit hd in
/-- What `cutLoops` leaves of a blocker of a loop mentions no constant of the loops, and only what
the blocker mentions, or a step that defines a constant that it mentions. -/
theorem mentions_outsideOf {b : Term} {s : native_String}
    (h : mentionsName s (__eo_to_smt (outsideOf sts (loopNames sts) b)) = true) :
    s ∉ loopNames sts ∧ (mentionsName s (__eo_to_smt b) = true ∨ ∃ st ∈ sts, ∃ s0, symName st = some s0 ∧
      mentionsName s0 (__eo_to_smt b) = true ∧ Mentions st s) := by
  refine outsideOf_spec (P := fun t => mentionsName s (__eo_to_smt t) = true → s ∉ loopNames sts ∧
    (mentionsName s (__eo_to_smt b) = true ∨ ∃ st ∈ sts, ∃ s0, symName st = some s0 ∧
      mentionsName s0 (__eo_to_smt b) = true ∧ Mentions st s)) (fun h => by cases h) (fun a b ha hb h => ?_)
    (fun x hx hn h => ⟨not_mem_of_mentions hn h, .inl ((andParts_spec _ _ _ hx).1 s h)⟩)
    (fun c rhs hst hc x hx hn h => ?_) h
  · have h : (mentionsName s (__eo_to_smt a) || mentionsName s (__eo_to_smt b)) = true := h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact ha h
    · exact hb h
  · obtain ⟨s0, T, hcs, -⟩ := (hi _ hst).const
    have hcs : __eo_to_smt c = .UConst s0 T := hcs
    refine ⟨not_mem_of_mentions hn h, .inr ⟨_, hst, s0, by simp [symName, Step.const, hcs, asConst],
      (andParts_spec _ _ _ hc).1 s0 (by simp [hcs, mentionsName]), Extend.mkEq c rhs, List.mem_cons_self, ?_⟩⟩
    show (mentionsName s (__eo_to_smt c) || mentionsName s (__eo_to_smt rhs)) = true
    rw [(andParts_spec _ _ _ hx).1 s h, Bool.or_true]

/-- **Without what the blockers of the calls in loops say of the loops, the steps have an order**,
where these blockers are all that keeps them from one. -/
theorem acyclic_cutLoops (hl : LoopsCut calls sts) : Acyclic (cutLoops calls sts).1 := by
  obtain ⟨rank, hr⟩ := hl
  obtain ⟨place, hle, hloop⟩ := exists_place hd
  -- the place of the block first, and then the order in the block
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
  refine ⟨fun s => place s * top + rank s, fun x hx x' hx' s s' hs hs' hne hm => ?_⟩
  rw [cutLoops_eq] at hx hx'
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hx
  obtain ⟨st', hst', rfl⟩ := List.mem_map.mp hx'
  rw [symName_cutStep] at hs hs'
  have same : Mentions st s' → (∀ c bs, st = .enables c bs → calls c = true →
      ¬ ∃ b ∈ loopsOf sts, st ∈ b) → place s' * top + rank s' < place s * top + rank s := by
    intro hm hno
    rcases Nat.lt_or_eq_of_le (hle st hst st' hst' s s' hs hs' hm) with h | h
    · exact before s s' (htop st' hst' s' hs') h
    · obtain ⟨b, hb, h1, -⟩ := hloop st hst st' hst' s s' hs hs' hne h
      have := hr st hst (fun c bs he => by
        cases hc : calls c with
        | false => rfl
        | true => exact (hno c bs he hc ⟨b, hb, h1⟩).elim) st' hst' s s' hs hs' hne hm
      simp only [h]; omega
  cases st with
  | enables c bs =>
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
        · exact before s s' (htop st' hst' s' hs') h
        · obtain ⟨b', hb', -, h2⟩ := hloop _ hst st' hst' s s' hs hs' hne h
          exact (hn (mem_loopNames.mpr ⟨b', hb', st', h2, hs'⟩)).elim
      · -- the target mentions itself only
        obtain ⟨s1, T, hcs, -⟩ := (hi _ hst).const
        have hcs : __eo_to_smt c = .UConst s1 T := hcs
        rw [hcs] at hm
        have h1 : s1 = s' := by simpa [mentionsName] using hm
        have h2 : s1 = s := by simpa [symName, Step.const, hcs, asConst] using hs
        exact (hne (h2.symm.trans h1)).elim
    · next hc =>
      exact same hm fun c' bs' he hc' hb => by
        cases he; exact hc ((mem_loopTargets hd hst).mpr ⟨hc', hb⟩)
  | _ => exact same hm fun _ _ he => by cases he

/-- The steps that `cutLoops` leaves introduce their constants. -/
theorem introduces_cutLoops : ∀ st ∈ (cutLoops calls sts).1, Introduces st := by
  rw [cutLoops_eq]
  intro x hx
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hx
  have h := hi st hst
  cases st with
  | enables c bs =>
    unfold cutStep
    dsimp only
    split
    · next hc =>
      obtain ⟨-, b, hb, hsb⟩ := (mem_loopTargets hd hst).mp hc
      obtain ⟨s, T, hcs, hr, hp⟩ := h.const
      have hcs' : __eo_to_smt c = .UConst s T := hcs
      have hsn : symName (.enables c bs) = some s := by simp [symName, Step.const, hcs', asConst]
      have hin : s ∈ loopNames sts := mem_loopNames.mpr ⟨b, hb, _, hsb, hsn⟩
      refine ⟨rfl, ⟨s, T, hcs, hr, fun t ht => ?_⟩, fun t ht => ?_, rfl⟩
      · obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ht)
        refine Inox.mentions_of_mentionsName _ ?_
        cases hm : mentionsName s (__eo_to_smt (outsideOf sts (loopNames sts) b1)) with
        | false => rfl
        | true => exact ((mentions_outsideOf hi hm).1 hin).elim
      · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp ht
        obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hb0)
        obtain ⟨hb1t, hct⟩ := typeof_imp_bool (x := __eo_to_smt b1) (y := __eo_to_smt c)
          (h.bool (Extend.mkImp b1 c) (List.mem_map_of_mem hb1))
        have ho : __smtx_typeof (__eo_to_smt (outsideOf sts (loopNames sts) b1)) = SmtType.Bool := by
          have hand : ∀ a b : Term, __smtx_typeof (__eo_to_smt a) = SmtType.Bool →
              __smtx_typeof (__eo_to_smt b) = SmtType.Bool →
              __smtx_typeof (__eo_to_smt (Extend.mkAnd a b)) = SmtType.Bool := fun a b h1 h2 => by
            show __smtx_typeof (.and (__eo_to_smt a) (__eo_to_smt b)) = SmtType.Bool
            simp [__smtx_typeof, native_ite, native_Teq, h1, h2]
          refine outsideOf_spec (P := fun t => __smtx_typeof (__eo_to_smt t) = SmtType.Bool) rfl hand
            (fun x hx _ => (andParts_spec _ _ _ hx).2 hb1t) fun c' rhs hst' hc' x hx _ => ?_
          have he := (hi _ hst').bool (Extend.mkEq c' rhs) List.mem_cons_self
          exact (andParts_spec _ _ _ hx).2 ((typeof_eq_bool he).1.trans ((andParts_spec _ _ _ hc').2 hb1t))
        show __smtx_typeof (.imp (__eo_to_smt (outsideOf sts (loopNames sts) b1)) (__eo_to_smt c)) = SmtType.Bool
        simp [__smtx_typeof, native_ite, native_Teq, ho, hct]
    · exact h
  | _ => exact h

end

/-! ## The order that the checker finds -/

theorem symName_ne_cutLoops {calls : Term → Bool} {sts : List Step}
    (hd : sts.Pairwise fun a b => symName a ≠ symName b) :
    (cutLoops calls sts).1.Pairwise fun a b => symName a ≠ symName b := by
  rw [cutLoops_eq, List.pairwise_map]
  exact hd.imp fun h => by rwa [symName_cutStep, symName_cutStep]

/-- `orderCycles` puts steps that have an order in it. -/
theorem orderCycles_acyclic {sts : List Step} (ha : Acyclic sts)
    (hname : ∀ st ∈ sts, ∃ s, symName st = some s) : orderCycles sts = orderSteps sts := by
  have hn : (orderStepsPlaced sts).2 = sts.length := by
    unfold orderStepsPlaced
    generalize orderTried sts = p
    obtain ⟨places, n⟩ := p
    dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hperm : (places.filterMap (sts.toArray[·]?)).Perm sts := by
        have h := (h.1.1 ▸ List.mergeSort_perm places (fun a b => decide (a ≤ b))).filterMap
          (sts.toArray[·]?)
        rw [filterMap_range_getElem?] at h
        exact h.symm
      generalize places.filterMap (sts.toArray[·]?) = ord at hperm ⊢
      have hin : ∀ st ∈ ord.drop n, st ∈ sts := fun st h => hperm.mem_iff.mp (List.mem_of_mem_drop h)
      have hq := (placeRounds_spec (ord.drop n).length (ord.drop n)).1
      have he := placeRounds_complete (Nat.le_refl (ord.drop n).length) (ha.sublist hin)
        fun st h => hname st (hin st h)
      rw [he, List.append_nil] at hq
      have h1 := hq.length_eq
      have h2 := congrArg List.length (List.take_append_drop n ord)
      have h3 := hperm.length_eq
      rw [List.length_append] at h2
      omega
    · have hq := (placeRounds_spec sts.length sts).1
      rw [placeRounds_complete (Nat.le_refl _) ha hname, List.append_nil] at hq
      exact hq.length_eq
  unfold orderCycles orderSteps
  dsimp only
  have hlen : (orderStepsPlaced sts).1.length = sts.length := (orderSteps_spec sts).1.length_eq
  rw [hn, hlen, beq_self_eq_true, ite_eq_left rfl]

/-- **The steps are fresh in turn, in the order that the checker puts them in once it has cut the
loops**: those of any constants, each introduced once and not by a base clause, for which what the
blockers of the calls mention is all that keeps them from an order. -/
theorem cutLoops_fresh {calls : Term → Bool} {base : List Term} {sts : List Step}
    (hi : ∀ st ∈ sts, Introduces st)
    (hb : ∀ st ∈ sts, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false)
    (hd : sts.Pairwise fun a b => symName a ≠ symName b) (hl : LoopsCut calls sts) :
    stepsFreshB (addClauseNames {} base) (orderCycles (cutLoops calls sts).1) = true := by
  have hi' := introduces_cutLoops (calls := calls) hd hi
  rw [orderCycles_acyclic (acyclic_cutLoops hd hi hl) fun st h => (hi' st h).name]
  refine orderSteps_fresh hi' (fun x hx s hs => ?_) (symName_ne_cutLoops hd) (acyclic_cutLoops hd hi hl)
  rw [cutLoops_eq] at hx
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hx
  exact hb st hst s (by rwa [symName_cutStep] at hs)

/-- `InOrder`, but for what the blockers of the targets `calls` mention: no step mentions its own
symbol, and the symbols have an order in which each comes after those that the other arguments of its
step mention, for all the other steps. -/
def InOrderBut (calls : Term → Bool) (sts : List Step) : Prop :=
  (∀ st ∈ sts, ∀ s, symName st = some s → ∀ t ∈ st.parts, mentionsName s (__eo_to_smt t) = false) ∧
    ∃ rank : native_String → Nat, ∀ st ∈ sts, (∀ c bs, st = .enables c bs → calls c = false) →
      ∀ st' ∈ sts, ∀ s s', symName st = some s → symName st' = some s' →
        (∃ t ∈ st.parts, mentionsName s' (__eo_to_smt t) = true) → rank s' < rank s

theorem InOrderBut.of_inOrder {calls : Term → Bool} {sts : List Step} (h : InOrder sts) :
    InOrderBut calls sts := by
  obtain ⟨rank, h⟩ := h
  refine ⟨fun st hst s hs t ht => ?_, rank, fun st hst _ st' hst' => h st hst st' hst'⟩
  cases hm : mentionsName s (__eo_to_smt t) with
  | false => rfl
  | true => exact absurd (h st hst st hst s s hs hs ⟨t, ht, hm⟩) (Nat.lt_irrefl _)

/-- **The steps of the rules are accepted with their loops cut** (`Read.fresh` for steps whose order
only the blockers of calls break). -/
theorem Read.loops_fresh {calls : Term → Bool} {apps : List App} {base : List Term} {sts : List Step}
    (h : Read apps sts) (hty : ∀ t, Has apps t → __smtx_typeof (__eo_to_smt t) = SmtType.Bool)
    (hb : ∀ st ∈ sts, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false)
    (ho : InOrderBut calls sts) :
    stepsFreshB (addClauseNames {} base) (orderCycles (cutLoops calls sts).1) = true := by
  have hname : ∀ st ∈ sts, ∀ i T, st.const = .UConst i T →
      symName st = some (native_uconst_id i) := fun st _ i T hc => by
    simp only [symName, hc]; rfl
  obtain ⟨hself, rank, hr⟩ := ho
  refine cutLoops_fresh (fun st hst => ?_) hb (h.nodup.imp_of_mem fun {st st'} h1 h2 hne he => ?_)
    ⟨rank, fun st hst hc st' hst' s s' hs hs' hne hm =>
      hr st hst hc st' hst' s s' hs hs' (h.mentions hst hs hne hm)⟩
  · obtain ⟨i, T, hc⟩ := h.const st hst
    exact ⟨h.notFact st hst, ⟨native_uconst_id i, __eo_to_smt_type T, by rw [hc]; rfl,
      uconst_unreserved i, fun t ht => mentions_of_mentionsName _ (hself st hst _ (hname st hst i T hc) t ht)⟩,
      fun t ht => (h.clauses st hst t ht).elim (hty t) fun h => h.elim (fun ⟨_, _, _, _, _, h⟩ => h) fun ⟨_, _, he, hd⟩ => he ▸ hd.2,
      (h.notSkolem st hst).2⟩
  · obtain ⟨i, T, hc⟩ := h.const st h1
    obtain ⟨j, T', hc'⟩ := h.const st' h2
    rw [hname st h1 i T hc, hname st' h2 j T' hc'] at he
    rw [hc, hc'] at hne
    exact hne (congrArg some (uconst_name_inj (Option.some.inj he)))

/-! ## The check of the intended model -/

/-- What the check of the intended model asks of the `Enables` steps besides their order: each has
blockers, the blockers of a target that means its calls reach them, and the other blockers are about
what comes before. -/
def EnablesMeant (r : TermSteps) : Prop :=
  ∀ pre st post, r.fresh = pre ++ st :: post →
    enablesOkB (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre
        (modelBase r ++ pre.flatMap Step.clauses) st = true ∧
      blockersBefore (semTargets r) (modelBase r ++ pre.flatMap Step.clauses) st = true

theorem blocksOkB_single {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)}
    {cyc : List SmtTerm} : ∀ (sts : List Step) (names : Std.HashSet native_String) (done : List Step)
      (assums : List Term), stepsFreshB names sts = true →
      (∀ pre st post, sts = pre ++ st :: post →
        enablesOkB s p0 cands cyc (done ++ pre) (assums ++ pre.flatMap Step.clauses) st = true ∧
          blockersBefore cyc (assums ++ pre.flatMap Step.clauses) st = true) →
      blocksOkB s p0 cands cyc names done assums (sts.map ([·])) = true
  | [], _, _, _, _, _ => rfl
  | st :: sts, names, done, assums, hf, h => by
    rw [stepsFreshB, Bool.and_eq_true] at hf
    obtain ⟨h1, h2⟩ := h [] st sts rfl
    simp only [List.append_nil, List.flatMap_nil] at h1 h2
    rw [List.map_cons, blocksOkB]
    have hc : [st].flatMap Step.clauses = st.clauses := by simp
    rw [hc, hf.1, h1, h2, Bool.and_true, Bool.and_true, Bool.true_or, Bool.true_and]
    refine (blocksOkB_single sts _ _ _ hf.2 fun pre st' post he => ?_)
    have := h (st :: pre) st' post (by rw [he]; rfl)
    simpa only [List.append_assoc, List.singleton_append, List.flatMap_cons] using this

theorem targets_nodup {sts : List Step}
    (hd : sts.Pairwise fun a b => symName a ≠ symName b) : (targetsOf sts).Nodup := by
  unfold targetsOf
  refine List.Pairwise.filterMap _ ?_ hd
  intro a a' hne b hb b' hb' he
  cases a <;> cases hb
  cases a' <;> cases hb'
  exact hne (by simp [symName, Step.const, he])

/-- Steps that are fresh in turn have an intended model where their `Enables` steps mean what the
check asks. -/
theorem intendedCheck_of_ordered {r : TermSteps}
    (hd : r.fresh.Pairwise fun a b => symName a ≠ symName b) (ho : r.fresh.Pairwise Apart)
    (hf : stepsFreshB (addClauseNames {} (modelBase r)) r.fresh = true) (hm : EnablesMeant r) :
    intendedCheck r = true := by
  unfold intendedCheck
  rw [Bool.and_eq_true, decide_eq_true_eq, blocksOf_ordered ho]
  exact ⟨targets_nodup hd, blocksOkB_single r.fresh _ [] (modelBase r) hf fun pre st post he => hm pre st post he⟩

/-- **The check of the intended model accepts the steps with their loops cut**, where what the
blockers of the calls mention is all that keeps them from an order, and the `Enables` steps mean what
the check asks. -/
theorem intendedCheck_cut {r : TermSteps} {q : List Step × List Term}
    (hi : ∀ st ∈ q.1, Introduces st)
    (hb : ∀ st ∈ q.1, ∀ s, symName st = some s →
      (addClauseNames {} (modelBase (withSteps r (cutArranged r q)))).contains s = false)
    (hd : q.1.Pairwise fun a b => symName a ≠ symName b) (hl : LoopsCut (startsCall r) q.1)
    (hm : EnablesMeant (withSteps r (cutArranged r q))) :
    intendedCheck (withSteps r (cutArranged r q)) = true := by
  have hi' := introduces_cutLoops (calls := startsCall r) hd hi
  have ha := acyclic_cutLoops hd hi hl
  have hd' := symName_ne_cutLoops (calls := startsCall r) hd
  have he : orderCycles (cutLoops (startsCall r) q.1).1 = orderSteps (cutLoops (startsCall r) q.1).1 :=
    orderCycles_acyclic ha fun st h => (hi' st h).name
  obtain ⟨hp, ho⟩ := orderSteps_spec (cutLoops (startsCall r) q.1).1
  have hfr : (withSteps r (cutArranged r q)).fresh = orderSteps (cutLoops (startsCall r) q.1).1 := he
  refine intendedCheck_of_ordered ?_ ?_ (cutLoops_fresh hi hb hd hl) hm
  · rw [hfr]; exact hp.symm.pairwise hd' fun h => h.symm
  · rw [hfr]; exact ho ha (fun st h => (hi' st h).name) hd'

end Inox.Rules.Coverage.Loops
