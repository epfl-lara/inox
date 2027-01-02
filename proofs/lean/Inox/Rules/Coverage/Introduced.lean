/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RuleSteps
public import Std.Data.String.ToNat
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtTranslate
import all Cpc.SmtTyping

@[expose] public section

/-!
# The clauses that introduce new symbols are accepted

The rules `Define`, `Hypothesis`, `Root`, `Enables` and `Outside` of Inox each introduce a symbol
(`Intro`). The checker reads their clauses with `ruleSteps`, which makes a step of each symbol,
puts the steps in an order with `orderSteps`, and accepts them where each is fresh in turn
(`stepsFreshB`). This module proves that it does, for terms of any types:

- `ruleSteps_read`: `ruleSteps` reads any sequence of rules, of these kinds and of others, where no
  two rules but `Enables` rules introduce the same symbol, which `RuleChecker` checks in Inox.
  The clause of a `Define`, `Hypothesis`, `Root` or `Outside` rule is that of its step; that of an
  `Enables` rule is one of the step of its target, or follows from the definition of its blocker, or
  is a fact; and no two steps introduce the same constant. The rules of other kinds give facts,
  but for the `Typed` rule of an open typing, which defines it, and the `Dispatched` rule, whose
  blocker is one of the last `rest` of its dispatch: the clause `(=> b rest)` of its step is no
  clause of the rules (`Dispatch`), so `Read.clauses` allows it, with its typing.
- `orderSteps_fresh`: `orderSteps` finds an order in which the steps are fresh wherever there is
  one (`Acyclic`), whatever order Inox applies the rules in.
- `Read.fresh` puts the two together, and `addDefinitions_fresh` adds the definitions of the local
  symbols of the instances.
- `withSkolems_fresh` and `withSkolems_mem`: `withSkolems` puts the step of each counterexample among
  them, wherever there is an order for all of them.
- `Read.steps_fresh`: the steps of a certificate as `termSteps` puts them together, with those that
  `strictDefs` makes strict, are accepted.

What Inox has to meet is `InOrder`: that the symbols have an order in which each comes after those
that the other arguments of its step mention. The solver may apply the rule that defines a symbol
after rules that mention it, as for the `rest` of an open conjunction. The later blockers of an
`Enables` target join its step only if they don't depend on the target (`RuleAcc.joined`), so that
those found later may depend on it; that the first one doesn't is up to Inox, as
`QuantificationTemplates` sees to for the blockers of matchers. Where the blockers of calls depend on
their targets, `Loops.lean` proves that the checker finds an order too.
-/

namespace Inox.Rules.Coverage.Introduced

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

set_option linter.internalConstructors false

/-! ## The order of the steps -/

/-- A clause of the step mentions the name `s`. -/
def Mentions (st : Step) (s : native_String) : Prop :=
  ∃ t ∈ st.clauses, mentionsName s (__eo_to_smt t) = true

/-- The symbols of the steps have an order in which each step comes after those whose constants
its clauses mention. -/
def Acyclic (sts : List Step) : Prop :=
  ∃ rank : native_String → Nat, ∀ st ∈ sts, ∀ st' ∈ sts, ∀ s s', symName st = some s →
    symName st' = some s' → s ≠ s' → Mentions st s' → rank s' < rank s

/-- What makes a step fresh but for its place: its constant is one, which nothing else of the step
mentions, and its clauses are Booleans. -/
structure Introduces (st : Step) : Prop where
  notFact : st.isFact = false
  const : ∃ s T, __eo_to_smt st.const = .UConst s T ∧ Unreserved s ∧
    ∀ t ∈ st.parts, mentions s T (__eo_to_smt t) = false
  bool : ∀ t ∈ st.clauses, __smtx_typeof (__eo_to_smt t) = SmtType.Bool
  wf : st.wf = true

theorem Introduces.name {st : Step} (h : Introduces st) : ∃ s, symName st = some s := by
  obtain ⟨s, T, hc, -⟩ := h.const
  exact ⟨s, by simp [symName, hc, asConst]⟩

theorem Introduces.freshB {st : Step} (h : Introduces st) {names : Std.HashSet native_String}
    (hn : ∀ s, symName st = some s → names.contains s = false) : freshB st names = true := by
  obtain ⟨s, T, hc, hr, hp⟩ := h.const
  have hs := hn s (by simp [symName, hc, asConst])
  simp only [Inox.freshB, hc, asConst, h.notFact, hs, h.wf, Bool.not_false, Bool.true_and,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨hr, fun t ht => by rw [hp t ht]; rfl⟩, h.bool⟩

theorem mem_introducedNames {s : native_String} (sts : List Step) :
    (introducedNames sts).contains s = true ↔ ∃ st ∈ sts, symName st = some s := by
  have key : ∀ (sts : List Step) (acc : Std.HashSet native_String),
      (sts.foldl (fun acc st => match symName st with
        | some s => acc.insert s
        | none => acc) acc).contains s = true ↔
      acc.contains s = true ∨ ∃ st ∈ sts, symName st = some s := by
    intro sts
    induction sts with
    | nil => intro acc; simp
    | cons st sts ih =>
      intro acc
      rw [List.foldl_cons, ih]
      cases hs : symName st with
      | none => simp [hs]
      | some s' =>
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons,
          exists_eq_or_imp, hs, Option.some.injEq]
        constructor
        · rintro ((h | h) | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inl (.inr h)
          · exact .inl (.inl h)
          · exact .inr h
  exact (key sts {}).trans (by simp)

theorem mentions_iff {st : Step} {s : native_String} {acc : Std.HashSet native_String} :
    (addClauseNames acc st.clauses).contains s = true ↔ acc.contains s = true ∨ Mentions st s := by
  rw [contains_addClauseNames, Bool.or_eq_true, List.any_eq_true]; rfl

theorem readyB_iff {names : Std.HashSet native_String} {st : Step} :
    readyB names st = true ↔
      ∀ s, Mentions st s → symName st = some s ∨ names.contains s = false := by
  simp only [readyB, List.all_eq_true, Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem,
    mentions_iff, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
  simp

/-- Each step comes after those whose constants its clauses mention, and its constant is not of
`names`. -/
def Ordered (names : native_String → Prop) (sts : List Step) : Prop :=
  (∀ st ∈ sts, ∀ s, symName st = some s → ¬ names s) ∧
    sts.Pairwise fun st st' => ∀ s', symName st' = some s' → ¬ Mentions st s'

theorem ordered_cons {names : native_String → Prop} {st : Step} {sts : List Step} :
    Ordered names (st :: sts) ↔ (∀ s, symName st = some s → ¬ names s) ∧
      Ordered (fun s => names s ∨ Mentions st s) sts := by
  simp only [Ordered, not_or, List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, fun st' h s hs => ⟨h2 st' h s hs, h3 st' h s hs⟩, h4⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun st' h s hs => (h2 st' h s hs).1⟩,
      fun st' h s hs => (h2 st' h s hs).2, h3⟩⟩

theorem uconst_name_inj {i j : Nat} (h : native_uconst_id i = native_uconst_id j) : i = j := by
  have h := List.append_cancel_left h
  have h := (List.map_inj_right fun a b h => Char.toNat_inj.mp h).mp h
  exact Nat.repr_injective (String.toList_inj.mp h)

/-- The names of the set. -/
def Named (N : ConstNames) (s : native_String) : Prop :=
  (∃ i, N.nums.contains i = true ∧ s = native_uconst_id i) ∨ N.strs.contains s = true

theorem not_named_nil (s : native_String) : ¬ Named {} s := by simp [Named]

theorem eo_to_smt_apply {f : Term} (a : Term) (h : plainSpine f = true) :
    __eo_to_smt (.Apply f a) = .Apply (__eo_to_smt f) (__eo_to_smt a) := by
  match f with
  | .UConst _ _ | .Var _ _ | .DtCons _ _ _ | .DtSel _ _ _ _ => rfl
  | .Apply (.UConst _ _) _ | .Apply (.Var _ _) _ | .Apply (.DtCons _ _ _) _
  | .Apply (.DtSel _ _ _ _) _ => rfl
  | .Apply (.Apply (.UConst _ _) _) _ | .Apply (.Apply (.Var _ _) _) _
  | .Apply (.Apply (.DtCons _ _ _) _) _ | .Apply (.Apply (.DtSel _ _ _ _) _) _ => rfl
  | .Apply (.Apply (.Apply g _) _) _ => cases g <;> first | rfl | cases h

theorem mentionsName_exists {s : native_String} {F : SmtTerm} : ∀ {vs : Term}, varList vs = true →
    mentionsName s (__eo_to_smt_exists vs F) = mentionsName s F
  | .__eo_List_nil, _ => rfl
  | .Apply (.Apply .__eo_List_cons (.Var (.String _) _)) vs, h => by
    have h : varList vs = true := h
    exact mentionsName_exists (vs := vs) h

theorem named_strs {N : ConstNames} {s : native_String} (t : SmtTerm) :
    Named (N.addSmt t) s ↔ Named N s ∨ mentionsName s t = true := by
  simp only [Named, ConstNames.addSmt, contains_addNames, Bool.or_eq_true, or_assoc]

theorem named_addTerm {s : native_String} (N : ConstNames) (t : Term) :
    Named (N.addTerm t) s ↔ Named N s ∨ mentionsName s (__eo_to_smt t) = true := by
  have two : ∀ {p q r : Prop} {x y : Bool}, (r ↔ q ∨ y = true) → (q ↔ p ∨ x = true) →
      (r ↔ p ∨ (x || y) = true) := fun h1 h2 => by rw [h1, h2, Bool.or_eq_true, or_assoc]
  have none : ∀ {N : ConstNames} {x : SmtTerm}, mentionsName s x = false →
      (Named N s ↔ Named N s ∨ mentionsName s x = true) := fun h => by simp [h]
  fun_induction ConstNames.addTerm N t
  case case1 h1 h2 h3 => exact two h3 (two h2 h1)
  case case12 v vs a hv h =>
    refine h.trans (or_congr_right ?_)
    show _ ↔ mentionsName s (__eo_to_smt_exists (.Apply (.Apply .__eo_List_cons v) vs)
      (.not (__eo_to_smt a))) = true
    rw [mentionsName_exists hv]; rfl
  case case13 => exact named_strs _
  case case14 h => exact h
  case case15 s' dd i a h =>
    refine h.trans (or_congr_right ?_)
    show _ ↔ (mentionsName s (__eo_to_smt_tester (native_ite (__eo_to_smt_reserved_datatype_name s')
      .None (.DtCons s' _ i))) || mentionsName s (__eo_to_smt a)) = true
    cases __eo_to_smt_reserved_datatype_name s' <;> exact (Bool.false_or _ ▸ Iff.rfl)
  case case16 h h1 h2 => rw [eo_to_smt_apply _ h]; exact two h2 h1
  case case17 => exact named_strs _
  case case18 N i T =>
    show _ ↔ _ ∨ (native_uconst_id i == s) = true
    simp only [Named, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, or_and_right,
      exists_or, exists_eq_left']
    rw [eq_comm (a := s) (b := native_uconst_id i)]
    grind
  case case19 s' dd i =>
    refine none ?_
    show mentionsName s (native_ite (__eo_to_smt_reserved_datatype_name s') .None
      (.DtCons s' _ i)) = false
    cases __eo_to_smt_reserved_datatype_name s' <;> rfl
  case case20 s' dd i j =>
    refine none ?_
    show mentionsName s (native_ite (__eo_to_smt_reserved_datatype_name s') .None
      (.DtSel s' _ i j)) = false
    cases __eo_to_smt_reserved_datatype_name s' <;> rfl
  case case21 => exact none rfl
  case case22 => exact none rfl
  case case23 => exact named_strs _
  all_goals rename_i h1 h2; exact two h2 h1

theorem named_addTerms {s : native_String} : ∀ (ts : List Term) (N : ConstNames),
    Named (N.addTerms ts) s ↔ Named N s ∨ ∃ t ∈ ts, mentionsName s (__eo_to_smt t) = true
  | [], N => by simp [ConstNames.addTerms]
  | t :: ts, N => by
    refine (named_addTerms ts (N.addTerm t)).trans ?_
    rw [named_addTerm, List.exists_mem_cons_iff, or_assoc]

theorem has_eq_true {N : ConstNames} {st : Step} :
    N.has st = true ↔ ∃ s, symName st = some s ∧ Named N s := by
  unfold ConstNames.has
  split
  · next i T hc =>
    have hs : symName st = some (native_uconst_id i) := by rw [symName, hc]; rfl
    simp only [hs, Option.some.injEq, exists_eq_left', Named, Bool.or_eq_true]
    refine or_congr_left ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, h, hj⟩ => uconst_name_inj hj ▸ h⟩
  · split
    · next s hs =>
      simp only [hs, Option.some.injEq, exists_eq_left', Named, Bool.or_eq_true, List.any_eq_true,
        beq_iff_eq, Std.HashSet.mem_toList, Std.HashSet.contains_iff_mem]
      exact or_congr_left ⟨fun ⟨i, h, hi⟩ => ⟨i, h, hi.symm⟩, fun ⟨i, h, hi⟩ => ⟨i, h, hi.symm⟩⟩
    · next hs => simp [hs]

theorem orderedB_iff : ∀ {N : ConstNames} {sts : List Step},
    orderedB N sts = true ↔ Ordered (Named N) sts
  | _, [] => by simp [orderedB, Ordered]
  | N, st :: sts => by
    rw [orderedB, Bool.and_eq_true, orderedB_iff, ordered_cons, Bool.not_eq_true', ← Bool.not_eq_true,
      has_eq_true, funext fun s => propext (named_addTerms (s := s) st.clauses N)]
    simp only [not_exists, not_and]; rfl

/-- Steps in their order are fresh in turn. -/
theorem stepsFreshB_of_ordered : ∀ {sts : List Step} {names : Std.HashSet native_String},
    (∀ st ∈ sts, Introduces st) → Ordered (names.contains · = true) sts →
      stepsFreshB names sts = true
  | [], _, _, _ => rfl
  | st :: sts, names, hi, ho => by
    obtain ⟨h1, h2⟩ := ordered_cons.mp ho
    rw [stepsFreshB, Bool.and_eq_true]
    refine ⟨(hi st List.mem_cons_self).freshB fun s hs => by simpa using h1 s hs,
      stepsFreshB_of_ordered (fun st' h' => hi st' (List.mem_cons_of_mem _ h')) ?_⟩
    simpa only [mentions_iff] using h2

/-- Steps of different names with the same name are the same. -/
theorem eq_of_symName {sts : List Step} (hd : sts.Pairwise fun a b => symName a ≠ symName b)
    {a b : Step} (ha : a ∈ sts) (hb : b ∈ sts) (h : symName a = symName b) : a = b :=
  List.Pairwise.forall_of_forall_of_flip (R := fun a b => symName a = symName b → a = b)
    (fun _ _ _ => rfl) (hd.imp fun h h' => absurd h' h) (hd.imp fun h h' => absurd h'.symm h)
    ha hb h

/-- What the rounds give: a permutation of the steps, those placed in their order and before those
that are left. -/
theorem placeRounds_spec : ∀ (n : Nat) (sts : List Step),
    ((placeRounds n sts).1 ++ (placeRounds n sts).2).Perm sts ∧
      (sts.Pairwise (fun a b => symName a ≠ symName b) →
        (placeRounds n sts).1.Pairwise (fun st st' => ∀ s', symName st' = some s' → ¬ Mentions st s'))
  | 0, sts => by simp [placeRounds]
  | n + 1, sts => by
    rw [placeRounds]
    split
    · simp
    · obtain ⟨hp, ho⟩ := placeRounds_spec n (sts.filter (!readyB (introducedNames sts) ·))
      have hall := (List.filter_append_perm (readyB (introducedNames sts)) sts)
      refine ⟨?_, fun hd => ?_⟩
      · simp only [List.append_assoc]
        exact (List.Perm.append_left _ hp).trans hall
      · have hsub : ∀ st ∈ (placeRounds n (sts.filter (!readyB (introducedNames sts) ·))).1,
            st ∈ sts ∧ readyB (introducedNames sts) st = false := fun st h => by
          have := hp.mem_iff.mp (List.mem_append_left _ h)
          simpa using List.mem_filter.mp this
        have hready : ∀ st ∈ sts, readyB (introducedNames sts) st = true → ∀ st' ∈ sts,
            symName st ≠ symName st' → ∀ s', symName st' = some s' → ¬ Mentions st s' := by
          intro st _ hr st' h' hne s' hs' hm
          rcases readyB_iff.mp hr s' hm with h | h
          · exact hne (h.trans hs'.symm)
          · rw [(mem_introducedNames sts).mpr ⟨st', h', hs'⟩] at h; cases h
        refine List.pairwise_append.mpr ⟨?_, ho (hd.sublist List.filter_sublist), ?_⟩
        · refine (hd.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hne => ?_
          have ha := List.mem_filter.mp ha
          exact hready a ha.1 ha.2 b (List.mem_filter.mp hb).1 hne
        · intro a ha b hb
          have ha := List.mem_filter.mp ha
          obtain ⟨hb1, hb2⟩ := hsub b hb
          refine hready a ha.1 ha.2 b hb1 fun he => ?_
          -- the steps have different names, so that these two are the same
          have : a = b := eq_of_symName hd ha.1 hb1 he
          rw [this, hb2] at ha; cases ha.2

theorem Acyclic.sublist {sts sts' : List Step} (h : Acyclic sts) (hs : ∀ st ∈ sts', st ∈ sts) :
    Acyclic sts' :=
  h.imp fun _ h st hst st' hst' => h st (hs st hst) st' (hs st' hst')

/-- The rounds place all the steps where they have an order. -/
theorem placeRounds_complete : ∀ {n : Nat} {sts : List Step}, sts.length ≤ n → Acyclic sts →
    (∀ st ∈ sts, ∃ s, symName st = some s) → (placeRounds n sts).2 = []
  | 0, sts, hn, _, _ => by
    simpa [placeRounds] using hn
  | n + 1, sts, hn, ha, hname => by
    rw [placeRounds]
    split
    · next hemp =>
      -- no step is ready, so that each mentions the constant of one of a lower rank
      obtain ⟨rank, hr⟩ := ha
      have hno : ∀ st ∈ sts, readyB (introducedNames sts) st = false := by
        simpa [List.filter_eq_nil_iff] using hemp
      have key : ∀ k, ∀ st ∈ sts, ∀ s, symName st = some s → rank s = k → False := by
        intro k
        induction k using Nat.strongRecOn with
        | _ k ih =>
          intro st hst s hs hk
          have hnr : ¬ ∀ s, Mentions st s → symName st = some s ∨ (introducedNames sts).contains s = false :=
            fun h => absurd (hno st hst) (by simp [readyB_iff.mpr h])
          refine hnr fun s' hm => ?_
          by_cases he : symName st = some s'
          · exact .inl he
          · refine .inr ?_
            cases hc : (introducedNames sts).contains s' with
            | false => rfl
            | true =>
              obtain ⟨st', hst', hs'⟩ := (mem_introducedNames sts).mp hc
              exact (ih (rank s') (hk ▸ hr st hst st' hst' s s' hs hs'
                (fun h => he (h ▸ hs)) hm) st' hst' s' hs' rfl).elim
      cases sts with
      | nil => rfl
      | cons st sts =>
        obtain ⟨s, hs⟩ := hname st List.mem_cons_self
        exact (key _ st List.mem_cons_self s hs rfl).elim
    · next hemp =>
      have hlen : (sts.filter (!readyB (introducedNames sts) ·)).length < sts.length := by
        have h := (List.filter_append_perm (readyB (introducedNames sts)) sts).length_eq
        have hpos : 0 < (sts.filter (readyB (introducedNames sts))).length := by
          rw [List.length_pos_iff]; simpa using hemp
        rw [List.length_append] at h; omega
      exact placeRounds_complete (by omega) (ha.sublist fun _ h => List.mem_of_mem_filter h)
        fun st h => hname st (List.mem_of_mem_filter h)

theorem filterMap_range_getElem? : ∀ l : List Step,
    (List.range l.length).filterMap (l.toArray[·]?) = l
  | [] => rfl
  | a :: l => by
    have h := filterMap_range_getElem? l
    simp only [List.getElem?_toArray] at h ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp [List.filterMap_map, h]

/-- `orderSteps` keeps the steps, and puts them in an order where they have one. -/
theorem orderSteps_spec (sts : List Step) :
    (orderSteps sts).Perm sts ∧ (Acyclic sts → (∀ st ∈ sts, ∃ s, symName st = some s) →
      sts.Pairwise (fun a b => symName a ≠ symName b) →
        (orderSteps sts).Pairwise (fun st st' => ∀ s', symName st' = some s' → ¬ Mentions st s')) := by
  unfold orderSteps orderStepsPlaced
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
    have hd := List.take_append_drop n ord
    generalize ord.take n = done at ho hl hd ⊢
    generalize ord.drop n = left at hl hd ⊢
    subst hd
    obtain ⟨hq, hw⟩ := placeRounds_spec left.length left
    refine ⟨by rw [List.append_assoc]; exact (List.Perm.append_left _ hq).trans hperm,
      fun ha hname hdis => ?_⟩
    have hin : ∀ st ∈ left, st ∈ sts := fun st h =>
      hperm.mem_iff.mp (List.mem_append_right _ h)
    have hdis' := (hperm.symm.pairwise hdis fun h => h.symm)
    rw [placeRounds_complete (Nat.le_refl _) (ha.sublist hin) fun st h => hname st (hin st h)] at hq ⊢
    rw [List.append_nil] at hq ⊢
    refine List.pairwise_append.mpr ⟨(orderedB_iff.mp ho).2, hw (List.pairwise_append.mp hdis').2.1,
      fun a ha b hb s' hs' hm => ?_⟩
    have hb := hq.mem_iff.mp hb
    rcases hl with hl | hl
    · rw [List.isEmpty_iff.mp hl] at hb; cases hb
    · refine (orderedB_iff.mp hl).1 (.root b.const) (List.mem_map_of_mem hb) s' hs' ?_
      obtain ⟨t, ht, hm⟩ := hm
      exact (named_addTerms _ _).mpr (.inr ⟨t, List.mem_flatMap.mpr ⟨a, ha, ht⟩, hm⟩)
  · obtain ⟨hq, hw⟩ := placeRounds_spec sts.length sts
    refine ⟨hq, fun ha hname hdis => ?_⟩
    rw [placeRounds_complete (Nat.le_refl _) ha hname, List.append_nil]
    exact hw hdis

/-- **The steps are fresh in the order that the checker puts them in**: those of any constants,
each introduced once and not by a base clause, and that have an order at all. -/
theorem orderSteps_fresh {base : List Term} {sts : List Step} (hi : ∀ st ∈ sts, Introduces st)
    (hb : ∀ st ∈ sts, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false)
    (hd : sts.Pairwise fun a b => symName a ≠ symName b) (ha : Acyclic sts) :
    stepsFreshB (addClauseNames {} base) (orderSteps sts) = true := by
  obtain ⟨hp, ho⟩ := orderSteps_spec sts
  refine stepsFreshB_of_ordered (fun st h => hi st (hp.mem_iff.mp h)) ⟨fun st h s hs => ?_,
    ho ha (fun st h => (hi st h).name) hd⟩
  simp [hb st (hp.mem_iff.mp h) s hs]

/-! ## The rules that introduce a symbol -/

/-- The rules of Inox that introduce a symbol (`Rule` of `RuleKernel.scala`), on the terms that
Logos reads: the condition of a `Hypothesis` is what follows the literal in the conjunction. -/
inductive Intro where
  | define (guard : Option Term) (literal value : Term)
  | hypothesis (literal condition fact : Term)
  | root (start : Term)
  | enables (blocker target : Term)
  | outside (start element set : Term) (sets : List Term)

namespace Intro

/-- The name of the kind. -/
def kind : Intro → String
  | define .. => "Define" | hypothesis .. => "Hypothesis" | root .. => "Root"
  | enables .. => "Enables" | outside .. => "Outside"

/-- The symbol that the rule introduces. -/
def sym : Intro → Term
  | define _ l _ => l | hypothesis l _ _ => l | root s => s | enables _ t => t | outside _ e _ _ => e

/-- The other arguments. -/
def others : Intro → List Term
  | define g _ v => g.toList ++ [v]
  | hypothesis _ c f => [c, f]
  | root _ => []
  | enables b _ => [b]
  | outside s _ c cs => s :: c :: cs

/-- The clauses that the rule builds. -/
def clauses : Intro → List Term
  | define none l v => [Extend.mkEq l v]
  | define (some g) l v => [Extend.mkImp g (Extend.mkEq l v)]
  | hypothesis l c f => [Extend.mkImp (Extend.mkAnd l c) f]
  | root s => [s]
  | enables b t => [Extend.mkImp b t]
  | outside s e c cs => (c :: cs).map fun c => Extend.mkImp s (mkNotMember e c)

/-- The step of the rule. -/
def step : Intro → Step
  | define none l v => .define l v
  | define (some g) l v => .defineGuarded l g v
  | hypothesis l c f => .hypothesis l c f
  | root s => .root s
  | enables b t => .enables t [b]
  | outside s e c cs => .outside e s (c :: cs)

def isEnables : Intro → Bool
  | enables .. => true
  | _ => false

theorem step_const (ρ : Intro) : ρ.step.const = ρ.sym := by
  cases ρ with
  | define g => cases g <;> rfl
  | _ => rfl

theorem step_clauses (ρ : Intro) : ρ.step.clauses = ρ.clauses := by
  cases ρ with
  | define g => cases g <;> rfl
  | _ => rfl

theorem step_parts (ρ : Intro) : ρ.step.parts = ρ.others := by
  cases ρ with
  | define g => cases g <;> rfl
  | _ => rfl

end Intro

/-- An application of a rule: one that introduces a symbol, or one of another kind with its
clauses. -/
abbrev App := Intro ⊕ String × List Term

namespace App

/-- The kinds of the rules that introduce a symbol. -/
def introKinds : List String := ["Define", "Hypothesis", "Root", "Enables", "Outside"]

/-- The kind and the clauses, as the certificate gives them. -/
def group : App → String × List Term
  | .inl ρ => (ρ.kind, ρ.clauses)
  | .inr g => g

/-- What Inox applies: a rule that introduces a constant, of an infinite sort if it is an `Outside`
rule, or a rule of another kind. -/
def Ok : App → Prop
  | .inl ρ => (∃ i T, ρ.sym = .UConst i T) ∧ ρ.step.wf = true
  | .inr g => g.1 ∉ introKinds

/-- The number of the literal of the rule, but for the `Enables` rules, which may share their
target: `RuleChecker` checks that no two rules introduce the same one. -/
def literal : App → Option Nat
  | .inl ρ => if ρ.isEnables then none else constNumber ρ.sym
  | .inr _ => none

end App

theorem ruleGroups_apps : ∀ (apps : List App) (rest : List Term),
    ruleGroups (apps.map fun p => (p.group.1, p.group.2.length))
      (apps.flatMap (·.group.2) ++ rest) = apps.map App.group
  | [], _ => rfl
  | p :: apps, rest => by
    simp [ruleGroups, ruleGroups_apps apps rest]

/-! ## Reading the rules -/

/-- Where a clause of a rule goes: to the clauses of a step, to those that follow from a
definition, to the blockers of a target, or to the facts. -/
def Placed (a : RuleAcc) (t : Term) : Prop :=
  (∃ st ∈ a.fresh.toList, t ∈ st.clauses) ∨ (∃ d ∈ a.derived.toList, t = d.clause) ∨
    (∃ i c bs, a.targets.get? i = some (c, bs) ∧ ∃ b ∈ bs.toList, t = Extend.mkImp b c) ∨
    t ∈ a.facts.toList

/-- A clause of the rules. -/
def Has (done : List App) (t : Term) : Prop := ∃ p ∈ done, t ∈ p.group.2

/-- The step is of no counterexample, and its constant is of a sort that the step allows. -/
def Plain (st : Step) : Prop := (∀ c q ψ, st ≠ .skolem c q ψ) ∧ st.wf = true

/-- The blocker `b` of the target `c` of a `Dispatched` rule `(=> (not r) (not b))`: its rule
`(=> b c)`, which `c` being the last `rest` of the dispatch of `r`, is no rule of the
certificate, but a clause that the step of `c` adds, and that Logos types. -/
def Dispatch (done : List App) (b c : Term) : Prop :=
  (∃ r, Has done (Extend.mkImp (.Apply (.UOp .not) r) (.Apply (.UOp .not) b))) ∧
    __smtx_typeof (__eo_to_smt (Extend.mkImp b c)) = SmtType.Bool

/-- How `b` blocks `c`: by a rule `(=> b c)`, or by a `Dispatched` rule. -/
def Blocks (done : List App) (b c : Term) : Prop :=
  Has done (Extend.mkImp b c) ∨ Dispatch done b c

/-- The definition `(= c l)` of a representative `c` of lambdas that rules state under different conditions
(`RuleEnv.shared`): it is no clause of the certificate, but that of a rule `(=> g (= l c))` without its condition, and
Logos types it. -/
def Shared (done : List App) (t : Term) : Prop :=
  ∃ g l c, t = Extend.mkEq c l ∧ Has done (Extend.mkImp g (Extend.mkEq l c)) ∧
    __smtx_typeof (__eo_to_smt t) = SmtType.Bool

/-- What holds of the steps once the rules `done` are read. -/
structure Inv (E : RuleEnv) (done : List App) (a : RuleAcc) : Prop where
  /-- each step is of a constant, by one of the shapes that a rule gives -/
  const : ∀ st ∈ a.fresh.toList, ∃ i T, st.const = .UConst i T ∧
    (E.defined.contains i = false ∨ i ∈ done.filterMap App.literal)
  shape : ∀ st ∈ a.fresh.toList, st.isFact = false ∧ Plain st ∧
    ∀ t ∈ st.clauses, Has done t ∨ Shared done t
  /-- no two steps introduce the same constant -/
  nodup : a.fresh.toList.Pairwise fun st st' => constNumber st.const ≠ constNumber st'.const
  target : ∀ i c bs, a.targets.get? i = some (c, bs) → i ∈ a.targetOrder.toList ∧
    (∃ T, c = .UConst i T) ∧ ∀ b ∈ bs.toList, Blocks done b c
  known : ∀ i ∈ a.targetOrder.toList, (a.targets.get? i).isSome = true
  order : a.targetOrder.toList.Nodup
  /-- every clause is somewhere -/
  placed : ∀ t, Has done t → Placed a t
  /-- the clauses of the rules that introduce a symbol by themselves are those of its step -/
  steps : ∀ ρ : Intro, .inl ρ ∈ done → ρ.isEnables = false → ρ.step ∈ a.fresh.toList
  /-- each target has a blocker -/
  nonempty : ∀ i c bs, a.targets.get? i = some (c, bs) → bs.toList ≠ []
  /-- each `Enables` step of a rule has its blocker -/
  freshBlockers : ∀ c bs, Step.enables c bs ∈ a.fresh.toList → bs ≠ []

theorem nonempty_insert {t : Std.HashMap Nat (Term × Array Term)}
    (h : ∀ j c bs, t.get? j = some (c, bs) → bs.toList ≠ []) (i : Nat) (x : Term × Array Term)
    (hx : x.2.toList ≠ []) : ∀ j c bs, (t.insert i x).get? j = some (c, bs) → bs.toList ≠ [] := by
  intro j c bs hj
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
  split at hj
  · cases hj; exact hx
  · exact h j c bs (by simpa [Std.HashMap.get?_eq_getElem?] using hj)

theorem has_eq_false {a : RuleAcc} {c : Term} :
    a.has c = false ↔ ∀ st ∈ a.fresh.toList, constNumber st.const ≠ constNumber c := by
  simp only [RuleAcc.has, ← Array.any_toList, List.any_eq_false, beq_iff_eq, ne_eq]

/-- What the clause `t` of a rule of another kind gives: a fact, or the step of a constant that no
rule introduces and no step has. -/
def Other (E : RuleEnv) (a a' : RuleAcc) (t : Term) : Prop :=
  a' = a.fact t ∨ (∃ st i T, a' = a.step st ∧ st.const = .UConst i T ∧
    E.defined.contains i = false ∧ a.has st.const = false ∧ st.clauses = [t] ∧
    st.isFact = false ∧ Plain st) ∨
  (∃ i T g l, a' = (a.step (.define (.UConst i T) l)).fact t ∧ E.defined.contains i = false ∧
    a.has (.UConst i T) = false ∧ t = Extend.mkImp g (Extend.mkEq l (.UConst i T)) ∧
    __smtx_typeof (__eo_to_smt (Extend.mkEq (.UConst i T) l)) = SmtType.Bool) ∨
  ∃ i T b r, a' = (a.fact t).dispatchTo i b (.UConst i T) ∧
    t = Extend.mkImp (.Apply (.UOp .not) r) (.Apply (.UOp .not) b) ∧
    __smtx_typeof (__eo_to_smt (Extend.mkImp b (.UConst i T))) = SmtType.Bool

theorem freshStep_define_ok {t : Term} {st : Step} (h : freshStep "Define" t = .ok st) :
    st.clauses = [t] ∧ st.isFact = false ∧ Plain st := by
  unfold freshStep at h
  split at h <;> cases h
  · exact ⟨rfl, rfl, nofun, rfl⟩
  · exact ⟨rfl, rfl, nofun, rfl⟩
  all_goals simp_all

theorem constNumber_eq {c : Term} {i : Nat} (h : constNumber c = some i) : ∃ T, c = .UConst i T := by
  unfold constNumber at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem clause_other {E : RuleEnv} {r : Nat} {kind : String} (hk : kind ∉ App.introKinds)
    (a : RuleAcc) (t : Term) : ∃ a', RuleAcc.clause E r kind a t = .ok a' ∧ Other E a a' t := by
  simp only [App.introKinds, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold RuleAcc.clause
  split
  · exact absurd rfl hk.1
  · exact absurd rfl hk.2.1
  · exact absurd rfl hk.2.2.1
  · exact absurd rfl hk.2.2.2.1
  · refine ⟨_, rfl, ?_⟩
    unfold RuleAcc.counterexample
    split
    · next st hst =>
      split
      · next i hi =>
        obtain ⟨T, hc⟩ := constNumber_eq hi
        split
        · exact .inl rfl
        · next h =>
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
          obtain ⟨h1, h2, h3⟩ := freshStep_define_ok hst
          exact .inr (.inl ⟨st, i, T, rfl, hc, h.1.1.1, h.1.2, h1, h2, h3⟩)
      · exact .inl rfl
    · exact .inl rfl
  · refine ⟨_, rfl, ?_⟩
    unfold RuleAcc.inst
    split
    · next g i T rhs =>
      split
      · next h =>
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
        exact .inr (.inl ⟨_, i, T, rfl, rfl, h.1.2, h.2, rfl, rfl, nofun, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · refine ⟨_, rfl, ?_⟩
    unfold RuleAcc.sameLambda
    split
    · next g l i T =>
      split
      · exact .inl rfl
      · next h =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
        split
        · next hs =>
          exact .inr (.inr (.inl ⟨i, T, g, l, rfl, h.1, h.2, rfl, of_decide_eq_true (Bool.and_eq_true_iff.mp hs).2⟩))
        · exact .inr (.inl ⟨_, i, T, rfl, rfl, h.1, h.2, rfl, rfl, nofun, rfl⟩)
    · exact .inl rfl
  · refine ⟨_, rfl, ?_⟩
    unfold RuleAcc.typed
    split
    · next g i T =>
      split
      · exact .inl rfl
      · next h =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
        exact .inr (.inl ⟨_, i, T, rfl, rfl, h.1, h.2, rfl, rfl, nofun, rfl⟩)
    · exact .inl rfl
  · refine ⟨_, rfl, ?_⟩
    unfold RuleAcc.dispatched
    split
    · next r b =>
      dsimp only
      cases hi : constNumber (RuleAcc.lastRest E (E.defs.size + 1) r) with
      | none => exact .inl rfl
      | some i =>
        obtain ⟨T, hc⟩ := constNumber_eq hi
        dsimp only
        split
        · exact .inl rfl
        · next h =>
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', decide_eq_false_iff_not,
            not_not] at h
          rw [hc] at h ⊢
          exact .inr (.inr (.inr ⟨i, T, b, r, rfl, rfl, h.2⟩))
    · exact .inl rfl
  · exact ⟨_, rfl, .inl rfl⟩

/-- `done'` has what `done` has. -/
structure Sub (done done' : List App) : Prop where
  lit : ∀ i ∈ done.filterMap App.literal, i ∈ done'.filterMap App.literal
  has : ∀ t, Has done t → Has done' t

theorem Blocks.mono {done done' : List App} {b c : Term} (h : Blocks done b c)
    (hs : Sub done done') : Blocks done' b c :=
  h.imp (hs.has _) fun ⟨⟨r, hr⟩, ht⟩ => ⟨⟨r, hs.has _ hr⟩, ht⟩

theorem Shared.mono {done done' : List App} {t : Term} (h : Shared done t) (hs : Sub done done') :
    Shared done' t :=
  let ⟨g, l, c, h1, h2, h3⟩ := h
  ⟨g, l, c, h1, hs.has _ h2, h3⟩

theorem Placed.mono {a a' : RuleAcc} {t : Term} (h : Placed a t)
    (hf : ∀ st ∈ a.fresh.toList, st ∈ a'.fresh.toList)
    (hd : ∀ d ∈ a.derived.toList, d ∈ a'.derived.toList)
    (ht : ∀ i c bs, a.targets.get? i = some (c, bs) → ∃ bs', a'.targets.get? i = some (c, bs') ∧
      ∀ b ∈ bs.toList, b ∈ bs'.toList)
    (hx : ∀ t ∈ a.facts.toList, t ∈ a'.facts.toList) : Placed a' t := by
  rcases h with ⟨st, h, h'⟩ | ⟨d, h, h'⟩ | ⟨i, c, bs, h, b, hb, h'⟩ | h
  · exact .inl ⟨st, hf st h, h'⟩
  · exact .inr (.inl ⟨d, hd d h, h'⟩)
  · obtain ⟨bs', h1, h2⟩ := ht i c bs h
    exact .inr (.inr (.inl ⟨i, c, bs', h1, b, h2 b hb, h'⟩))
  · exact .inr (.inr (.inr (hx t h)))

/-- One more step, of a constant that no step has. -/
theorem Inv.addStep {E : RuleEnv} {done done' : List App} {a : RuleAcc} (h : Inv E done a)
    (hs : Sub done done') {st : Step} {i : Nat} {T : Term} (hc : st.const = .UConst i T)
    (hd : E.defined.contains i = false ∨ i ∈ done'.filterMap App.literal)
    (hn : a.has st.const = false) (hf : st.isFact = false) (hk : Plain st)
    (hcl : ∀ t ∈ st.clauses, Has done' t ∨ Shared done' t)
    (hnew : ∀ t, Has done' t → Has done t ∨ t ∈ st.clauses)
    (hsteps : ∀ ρ : Intro, .inl ρ ∈ done' → ρ.isEnables = false → .inl ρ ∈ done ∨ ρ.step = st)
    (hne : ∀ c bs, st = .enables c bs → bs ≠ []) :
    Inv E done' (a.step st) where
  const st' h' := by
    simp only [RuleAcc.step, Array.toList_push, List.mem_append, List.mem_singleton] at h'
    rcases h' with h' | rfl
    · obtain ⟨i, T, h1, h2⟩ := h.const st' h'
      exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
    · exact ⟨i, T, hc, hd⟩
  shape st' h' := by
    simp only [RuleAcc.step, Array.toList_push, List.mem_append, List.mem_singleton] at h'
    rcases h' with h' | rfl
    · obtain ⟨h1, h2, h3⟩ := h.shape st' h'
      exact ⟨h1, h2, fun t ht => (h3 t ht).imp (hs.has t) (·.mono hs)⟩
    · exact ⟨hf, hk, hcl⟩
  nodup := by
    simp only [RuleAcc.step, Array.toList_push]
    refine List.pairwise_append.mpr ⟨h.nodup, List.pairwise_singleton .., fun st' h' b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    exact has_eq_false.mp hn st' h'
  target i c bs hi := by
    obtain ⟨h1, h2, h3⟩ := h.target i c bs hi
    exact ⟨h1, h2, fun b hb => (h3 b hb).mono hs⟩
  known := h.known
  order := h.order
  placed t ht := by
    rcases hnew t ht with ht | ht
    · exact (h.placed t ht).mono (fun st h => by simp [RuleAcc.step, Array.mem_toList_iff.mp h])
        (fun _ h => h) (fun _ _ bs h => ⟨bs, h, fun _ h => h⟩) fun _ h => h
    · exact .inl ⟨st, by simp [RuleAcc.step], ht⟩
  nonempty := h.nonempty
  freshBlockers c bs h' := by
    simp only [RuleAcc.step, Array.toList_push, List.mem_append, List.mem_singleton] at h'
    rcases h' with h' | h'
    · exact h.freshBlockers c bs h'
    · exact hne c bs h'.symm
  steps ρ hρ he := by
    simp only [RuleAcc.step, Array.toList_push, List.mem_append, List.mem_singleton]
    exact (hsteps ρ hρ he).imp (h.steps ρ · he) id

/-- More facts. -/
theorem Inv.addFacts {E : RuleEnv} {done done' : List App} {a : RuleAcc} (h : Inv E done a)
    (hs : Sub done done') (fs : Array Term)
    (hnew : ∀ t, Has done' t → Has done t ∨ t ∈ fs.toList)
    (hsteps : ∀ ρ : Intro, .inl ρ ∈ done' → ρ.isEnables = false → .inl ρ ∈ done) :
    Inv E done' { a with facts := a.facts ++ fs } where
  const st h' := by
    obtain ⟨i, T, h1, h2⟩ := h.const st h'
    exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
  shape st h' := by
    obtain ⟨h1, h2, h3⟩ := h.shape st h'
    exact ⟨h1, h2, fun t ht => (h3 t ht).imp (hs.has t) (·.mono hs)⟩
  nodup := h.nodup
  target i c bs hi := by
    obtain ⟨h1, h2, h3⟩ := h.target i c bs hi
    exact ⟨h1, h2, fun b hb => (h3 b hb).mono hs⟩
  known := h.known
  order := h.order
  placed t ht := by
    rcases hnew t ht with ht | ht
    · refine (h.placed t ht).mono (fun _ h => h) (fun _ h => h)
        (fun _ _ bs h => ⟨bs, h, fun _ h => h⟩) fun _ h => ?_
      rw [Array.toList_append]; exact List.mem_append_left _ h
    · refine .inr (.inr (.inr ?_))
      rw [Array.toList_append]; exact List.mem_append_right _ ht
  steps ρ hρ he := h.steps ρ (hsteps ρ hρ he) he
  nonempty := h.nonempty
  freshBlockers := h.freshBlockers

theorem push_eq_append (a : RuleAcc) (t : Term) :
    a.fact t = { a with facts := a.facts ++ #[t] } := by
  simp [RuleAcc.fact]

theorem has_append {l l' : List App} {t : Term} : Has (l ++ l') t ↔ Has l t ∨ Has l' t := by
  simp only [Has, List.mem_append, or_and_right, exists_or]

theorem has_singleton {p : App} {t : Term} : Has [p] t ↔ t ∈ p.group.2 := by
  simp [Has]

theorem Sub.append (done l : List App) : Sub done (done ++ l) where
  lit i h := by rw [List.filterMap_append]; exact List.mem_append_left _ h
  has _ h := has_append.mpr (.inl h)

/-- One more blocker, of a `Dispatched` rule. -/
theorem Inv.dispatchTo {E : RuleEnv} {done : List App} {a : RuleAcc} (h : Inv E done a)
    {i : Nat} {T b : Term} (hd : Dispatch done b (.UConst i T)) :
    Inv E done (a.dispatchTo i b (.UConst i T)) := by
  unfold RuleAcc.dispatchTo
  split
  · next c' bs hget =>
    split
    · next he =>
      obtain rfl := eq_of_beq he
      refine {
        const := h.const, shape := h.shape, nodup := h.nodup,
        target := fun j c bs' hj => ?_, order := h.order, placed := fun t ht => ?_,
        known := fun j hj => ?_, steps := h.steps,
        nonempty := nonempty_insert h.nonempty _ _ (by simp), freshBlockers := h.freshBlockers }
      · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
        split at hj
        · next hij =>
          obtain rfl := eq_of_beq hij
          cases hj
          obtain ⟨h1, h2, h3⟩ := h.target i _ bs hget
          refine ⟨h1, h2, fun b' hb => ?_⟩
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact h3 b' hb
          · exact .inr hd
        · exact h.target j c bs' hj
      · have := h.known j hj
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at this ⊢
        split
        · rfl
        · exact this
      · refine (h.placed t ht).mono (fun _ h => h) (fun _ h => h) (fun j c bs' hj => ?_)
          fun _ h => h
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj hget ⊢
        split
        · next hij =>
          obtain rfl := eq_of_beq hij
          rw [hget] at hj; cases hj
          exact ⟨_, rfl, fun b hb => by simp [Array.mem_toList_iff.mp hb]⟩
        · exact ⟨bs', hj, fun _ h => h⟩
    · exact h
  · next hget =>
    refine {
      const := h.const, shape := h.shape, nodup := h.nodup,
      target := fun j c bs' hj => ?_, known := fun j hj => ?_, order := ?_, placed := fun t ht => ?_,
      steps := h.steps,
        nonempty := nonempty_insert h.nonempty _ _ (by simp), freshBlockers := h.freshBlockers }
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
      split at hj
      · next hij =>
        obtain rfl := eq_of_beq hij
        cases hj
        exact ⟨by simp, ⟨T, rfl⟩, fun b' hb => by
          obtain rfl : b' = b := by simpa using hb
          exact .inr hd⟩
      · obtain ⟨h1, h2, h3⟩ := h.target j c bs' hj
        exact ⟨by simp [Array.mem_toList_iff.mp h1], h2, h3⟩
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      split
      · rfl
      · next hij =>
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | rfl
        · exact h.known j hj
        · simp at hij
    · simp only [Array.toList_push]
      refine List.nodup_append.mpr ⟨h.order, List.pairwise_singleton .., fun j hj j' hj' he => ?_⟩
      have := h.known j hj
      rw [he, List.mem_singleton.mp hj', hget] at this; cases this
    · refine (h.placed t ht).mono (fun _ h => h) (fun _ h => h) (fun j c bs' hj => ?_)
        fun _ h => h
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj hget ⊢
      split
      · next hij =>
        obtain rfl := eq_of_beq hij
        rw [hget] at hj; cases hj
      · exact ⟨bs', hj, fun _ h => h⟩

/-- A rule of another kind. -/
theorem Inv.other {E : RuleEnv} {done : List App} {a : RuleAcc} {kind : String} {r : Nat}
    (hk : kind ∉ App.introKinds) : ∀ {ts ts0 : List Term},
    Inv E (done ++ [.inr (kind, ts0)]) a → ∃ a', ts.foldlM (RuleAcc.clause E r kind) a = .ok a' ∧
      Inv E (done ++ [.inr (kind, ts0 ++ ts)]) a'
  | [], ts0, h => ⟨a, rfl, by simpa using h⟩
  | t :: ts, ts0, h => by
    obtain ⟨a1, h1, h2⟩ := clause_other (E := E) (r := r) hk a t
    have hs : Sub (done ++ [.inr (kind, ts0)]) (done ++ [.inr (kind, ts0 ++ [t])]) :=
      ⟨fun i h => by simpa [List.filterMap_append, App.literal] using h, fun t' h => by
        rw [has_append, has_singleton] at h ⊢
        exact h.imp_right fun h => List.mem_append_left _ h⟩
    have hnew : ∀ t', Has (done ++ [.inr (kind, ts0 ++ [t])]) t' →
        Has (done ++ [.inr (kind, ts0)]) t' ∨ t' = t := fun t' h => by
      rw [has_append, has_singleton] at h ⊢
      simp only [App.group, List.mem_append, List.mem_singleton] at h ⊢
      exact or_assoc.mpr h
    have hst : ∀ ρ : Intro, (.inl ρ : App) ∈ done ++ [.inr (kind, ts0 ++ [t])] →
        ρ.isEnables = false → (.inl ρ : App) ∈ done ++ [.inr (kind, ts0)] := fun ρ h _ => by
      simpa using h
    have hinv : Inv E (done ++ [.inr (kind, ts0 ++ [t])]) a1 := by
      rcases h2 with rfl | ⟨st, i, T, rfl, hc, hd, hn, hcl, hf, hk⟩ | ⟨i, T, g, l, rfl, hd, hn, rfl, hty⟩ |
        ⟨i, T, b, r, rfl, rfl, hty⟩
      · rw [push_eq_append]
        exact h.addFacts hs _ (fun t' h => by simpa using hnew t' h) hst
      · refine h.addStep (hne := fun c bs he => by
            subst he; rintro rfl; simp [Step.clauses] at hcl) hs hc (.inl hd) hn hf hk (fun t' ht => ?_)
          (fun t' h => by simpa [hcl] using hnew t' h) fun ρ h he => .inl (hst ρ h he)
        rw [hcl, List.mem_singleton] at ht
        rw [has_append, has_singleton, ht]; exact .inl (.inr (by simp [App.group]))
      · -- the step of a shared representative, and its rule, which is a fact
        have hself : Has (done ++ [.inr (kind, ts0 ++ [Extend.mkImp g (Extend.mkEq l (.UConst i T))])])
            (Extend.mkImp g (Extend.mkEq l (.UConst i T))) := by
          rw [has_append, has_singleton]; exact .inr (by simp [App.group])
        have ha := h.addFacts hs #[Extend.mkImp g (Extend.mkEq l (.UConst i T))]
          (fun t' h => by simpa using hnew t' h) hst
        have hs' : Sub (done ++ [.inr (kind, ts0 ++ [Extend.mkImp g (Extend.mkEq l (.UConst i T))])])
            (done ++ [.inr (kind, ts0 ++ [Extend.mkImp g (Extend.mkEq l (.UConst i T))])]) :=
          ⟨fun _ h => h, fun _ h => h⟩
        rw [push_eq_append]
        exact ha.addStep (st := .define (.UConst i T) l) (hne := fun _ _ he => by cases he) hs' rfl (.inl hd) hn rfl ⟨nofun, rfl⟩
          (fun t' ht => by
            obtain rfl := List.mem_singleton.mp ht
            exact .inr ⟨g, l, _, rfl, hself, hty⟩)
          (fun _ h => .inl h) fun _ h _ => .inl h
      · rw [push_eq_append]
        refine (h.addFacts hs _ (fun t' h => by simpa using hnew t' h) hst).dispatchTo
          ⟨⟨r, ?_⟩, hty⟩
        rw [has_append, has_singleton]; exact .inr (by simp [App.group])
    obtain ⟨a2, h3, h4⟩ := Inv.other hk (ts := ts) hinv
    refine ⟨a2, ?_, by simpa using h4⟩
    rw [List.foldlM_cons, h1]; exact h3

/-- An `Enables` rule. -/
theorem Inv.enables {E : RuleEnv} {done : List App} {a : RuleAcc} (h : Inv E done a) (b : Term)
    (i : Nat) (T : Term) : ∃ a', a.enables E (Extend.mkImp b (.UConst i T)) = .ok a' ∧
      Inv E (done ++ [.inl (.enables b (.UConst i T))]) a' := by
  have hs := Sub.append done [.inl (.enables b (.UConst i T))]
  have hnew : ∀ t, Has (done ++ [.inl (.enables b (.UConst i T))]) t →
      Has done t ∨ t = Extend.mkImp b (.UConst i T) := fun t h => by
    rw [has_append, has_singleton] at h
    simpa [App.group, Intro.clauses] using h
  have hself : Has (done ++ [.inl (.enables b (.UConst i T))]) (Extend.mkImp b (.UConst i T)) :=
    has_append.mpr (.inr (has_singleton.mpr (by simp [App.group, Intro.clauses])))
  have hst : ∀ ρ : Intro, (.inl ρ : App) ∈ done ++ [.inl (.enables b (.UConst i T))] →
      ρ.isEnables = false → (.inl ρ : App) ∈ done := fun ρ h he => by
    simp only [List.mem_append, List.mem_singleton, Sum.inl.injEq] at h
    rcases h with h | rfl
    · exact h
    · cases he
  have key : ∃ a', RuleAcc.enables.blocker a (Extend.mkImp b (.UConst i T)) i b (.UConst i T) = .ok a' ∧
      Inv E (done ++ [.inl (.enables b (.UConst i T))]) a' := by
    unfold RuleAcc.enables.blocker
    split
    · next c' bs hget =>
      split
      · next he =>
        obtain rfl := eq_of_beq he
        refine ⟨_, rfl, ?_⟩
        refine {
          const := fun st h' => ?_, shape := fun st h' => ?_, nodup := h.nodup,
          target := fun j c bs' hj => ?_, order := h.order, placed := fun t ht => ?_,
          known := fun j hj => ?_,
          steps := fun ρ hρ he => h.steps ρ (hst ρ hρ he) he,
          nonempty := nonempty_insert h.nonempty _ _ (by simp), freshBlockers := h.freshBlockers }
        · obtain ⟨i, T, h1, h2⟩ := h.const st h'
          exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
        · obtain ⟨h1, h2, h3⟩ := h.shape st h'
          exact ⟨h1, h2, fun t ht => (h3 t ht).imp (hs.has t) (·.mono hs)⟩
        · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
          split at hj
          · next hij =>
            obtain rfl := eq_of_beq hij
            cases hj
            obtain ⟨h1, h2, h3⟩ := h.target i _ bs hget
            refine ⟨h1, h2, fun b' hb => ?_⟩
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · exact (h3 b' hb).mono hs
            · exact .inl hself
          · obtain ⟨h1, h2, h3⟩ := h.target j c bs' hj
            exact ⟨h1, h2, fun b hb => (h3 b hb).mono hs⟩
        · have := h.known j hj
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at this ⊢
          split
          · rfl
          · exact this
        · rcases hnew t ht with ht | rfl
          · refine (h.placed t ht).mono (fun _ h => h) (fun _ h => h) (fun j c bs' hj => ?_)
              fun _ h => h
            simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj hget ⊢
            split
            · next hij =>
              obtain rfl := eq_of_beq hij
              rw [hget] at hj; cases hj
              exact ⟨_, rfl, fun b hb => by simp [Array.mem_toList_iff.mp hb]⟩
            · exact ⟨bs', hj, fun _ h => h⟩
          · exact .inr (.inr (.inl ⟨i, .UConst i T, bs.push b, by simp, b, by simp, rfl⟩))
      · refine ⟨_, rfl, ?_⟩
        rw [push_eq_append]
        exact h.addFacts hs _ (fun t h => by simpa using hnew t h) hst
    · next hget =>
      refine ⟨_, rfl, ?_⟩
      refine {
        const := fun st h' => ?_, shape := fun st h' => ?_, nodup := h.nodup,
        target := fun j c bs' hj => ?_, known := fun j hj => ?_, order := ?_, placed := fun t ht => ?_,
        steps := fun ρ hρ he => h.steps ρ (hst ρ hρ he) he,
          nonempty := nonempty_insert h.nonempty _ _ (by simp), freshBlockers := h.freshBlockers }
      · obtain ⟨i, T, h1, h2⟩ := h.const st h'
        exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
      · obtain ⟨h1, h2, h3⟩ := h.shape st h'
        exact ⟨h1, h2, fun t ht => (h3 t ht).imp (hs.has t) (·.mono hs)⟩
      · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
        split at hj
        · next hij =>
          obtain rfl := eq_of_beq hij
          cases hj
          exact ⟨by simp, ⟨T, rfl⟩, fun b' hb => by
            obtain rfl : b' = b := by simpa using hb
            exact .inl hself⟩
        · obtain ⟨h1, h2, h3⟩ := h.target j c bs' hj
          exact ⟨by simp [Array.mem_toList_iff.mp h1], h2, fun b hb => (h3 b hb).mono hs⟩
      · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        split
        · rfl
        · next hij =>
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hj
          rcases hj with hj | rfl
          · exact h.known j hj
          · simp at hij
      · simp only [Array.toList_push]
        refine List.nodup_append.mpr ⟨h.order, List.pairwise_singleton .., fun j hj j' hj' he => ?_⟩
        have := h.known j hj
        rw [he, List.mem_singleton.mp hj', hget] at this; cases this
      · rcases hnew t ht with ht | rfl
        · refine (h.placed t ht).mono (fun _ h => h) (fun _ h => h) (fun j c bs' hj => ?_)
            fun _ h => h
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj hget ⊢
          split
          · next hij =>
            obtain rfl := eq_of_beq hij
            rw [hget] at hj; cases hj
          · exact ⟨bs', hj, fun _ h => h⟩
        · exact .inr (.inr (.inl ⟨i, .UConst i T, #[b], by simp, b, by simp, rfl⟩))
  show ∃ a', (match (constNumber b).bind E.defs.get? with
      | some rhs => if inConj (.UConst i T) rhs then
          Except.ok { a with derived := a.derived.push ⟨b, rhs, .UConst i T⟩ }
        else RuleAcc.enables.blocker a (Extend.mkImp b (.UConst i T)) i b (.UConst i T)
      | none => RuleAcc.enables.blocker a (Extend.mkImp b (.UConst i T)) i b (.UConst i T)) = .ok a' ∧ _
  split
  · next rhs _ =>
    split
    · refine ⟨_, rfl, ?_⟩
      refine {
        const := fun st h' => ?_, shape := fun st h' => ?_, nodup := h.nodup, known := h.known,
        target := fun j c bs' hj => ?_, order := h.order, placed := fun t ht => ?_,
        steps := fun ρ hρ he => h.steps ρ (hst ρ hρ he) he, nonempty := h.nonempty, freshBlockers := h.freshBlockers }
      · obtain ⟨i, T, h1, h2⟩ := h.const st h'
        exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
      · obtain ⟨h1, h2, h3⟩ := h.shape st h'
        exact ⟨h1, h2, fun t ht => (h3 t ht).imp (hs.has t) (·.mono hs)⟩
      · obtain ⟨h1, h2, h3⟩ := h.target j c bs' hj
        exact ⟨h1, h2, fun b hb => (h3 b hb).mono hs⟩
      · rcases hnew t ht with ht | rfl
        · exact (h.placed t ht).mono (fun _ h => h) (fun d h => by simp [Array.mem_toList_iff.mp h])
            (fun _ _ bs h => ⟨bs, h, fun _ h => h⟩) fun _ h => h
        · exact .inr (.inl ⟨⟨b, rhs, .UConst i T⟩, by simp, rfl⟩)
    · exact key
  · exact key

theorem outsideParts_clause (s e c : Term) :
    RuleAcc.outsideParts (Extend.mkImp s (mkNotMember e c)) = some (e, s, c) := rfl

theorem outsideParts_clauses (s e c : Term) (cs : List Term) :
    (Intro.outside s e c cs).clauses.map RuleAcc.outsideParts =
      (c :: cs).map fun c => some (e, s, c) := by
  simp only [Intro.clauses, List.map_map]; rfl

/-- What a rule that introduces a symbol by itself gives, where no step has the symbol: its step. -/
theorem rule_intro (E : RuleEnv) (a : RuleAcc) {ρ : Intro} (he : ρ.isEnables = false)
    (hn : a.has ρ.sym = false) (r : Nat) :
    a.rule E (App.group (.inl ρ), r) = .ok (a.step ρ.step) := by
  cases ρ with
  | define g l v => cases g <;> rfl
  | hypothesis l c f => rfl
  | root s => rfl
  | enables b t => cases he
  | outside s e c cs =>
    show Except.ok (a.outside (Intro.outside s e c cs).clauses) = _
    have h1 : (Intro.outside s e c cs).clauses.filterMap RuleAcc.outsideParts =
        (c :: cs).map fun c => (e, s, c) := by
      have := congrArg (List.filterMap id) (outsideParts_clauses s e c cs)
      simpa [List.filterMap_map, Function.comp_def] using this
    have hn' : a.has e = false := hn
    unfold RuleAcc.outside
    rw [outsideParts_clauses, h1]
    simp [hn', Intro.step, Function.comp_def]

/-- **Every rule is read**, and each clause goes where `Inv` says. -/
theorem rules_read {E : RuleEnv} : ∀ {todo done : List App} {a : RuleAcc} (k : Nat), Inv E done a →
    (∀ p ∈ todo, p.Ok) → ((done ++ todo).filterMap App.literal).Nodup →
    (∀ p ∈ todo, ∀ i, App.literal p = some i → E.defined.contains i = true) →
    ∃ a', ((todo.map App.group).zipIdx k).foldlM (RuleAcc.rule E) a = .ok a' ∧ Inv E (done ++ todo) a'
  | [], done, a, _, h, _, _, _ => ⟨a, rfl, by simpa using h⟩
  | p :: todo, done, a, k, h, hok, hd, hdef => by
    have hone : ∃ a', a.rule E (p.group, k) = .ok a' ∧ Inv E (done ++ [p]) a' := by
      have hp := hok p List.mem_cons_self
      cases p with
      | inr g =>
        obtain ⟨kind, ts⟩ := g
        have h0 : Inv E (done ++ [.inr (kind, [])]) a := by
          have := h.addFacts (Sub.append done [.inr (kind, [])]) #[]
            (fun t h => by rw [has_append, has_singleton] at h; simpa [App.group] using h)
            (fun ρ h _ => by simpa using h)
          simpa using this
        obtain ⟨a', h1, h2⟩ := Inv.other hp (r := k) (ts := ts) h0
        refine ⟨a', ?_, by simpa using h2⟩
        rw [← h1]
        unfold RuleAcc.rule
        split
        · next heq =>
          simp only [App.group, Prod.mk.injEq] at heq
          exact absurd (by simp [App.introKinds, heq.1.1]) hp
        · next heq => cases heq; rfl
      | inl ρ =>
        obtain ⟨⟨i, T, hs⟩, hw⟩ := hp
        cases he : ρ.isEnables with
        | true =>
          cases ρ with
          | enables b t =>
            obtain rfl : t = .UConst i T := hs
            obtain ⟨a', h1, h2⟩ := h.enables b i T
            refine ⟨a', ?_, h2⟩
            show [Extend.mkImp b (.UConst i T)].foldlM (RuleAcc.clause E k "Enables") a = _
            rw [List.foldlM_cons]
            show (a.enables E (Extend.mkImp b (.UConst i T)) >>= fun a => pure a) = _
            rw [h1]; rfl
          | _ => cases he
        | false =>
          have hl : App.literal (.inl ρ) = some i := by simp [App.literal, he, hs, constNumber]
          have hn : a.has ρ.sym = false := has_eq_false.mpr fun st hst hc => by
            obtain ⟨j, T', h1, h2⟩ := h.const st hst
            rw [h1, hs] at hc
            obtain rfl : j = i := by simpa [constNumber] using hc
            rcases h2 with h2 | h2
            · rw [hdef _ List.mem_cons_self _ hl] at h2; cases h2
            · rw [List.filterMap_append, List.filterMap_cons, hl, List.nodup_append] at hd
              exact hd.2.2 j h2 j List.mem_cons_self rfl
          have hc : ρ.step.const = .UConst i T := ρ.step_const.trans hs
          refine ⟨_, rule_intro E a he hn k, h.addStep (hne := fun c bs hst => by
              cases ρ with
              | define g => cases g <;> cases hst
              | enables => cases he
              | _ => cases hst) (Sub.append ..) hc (.inr ?_)
            (by rw [ρ.step_const]; exact hn) ?_ ?_ (fun t ht => ?_) (fun t ht => ?_)
            fun ρ' h' _ => ?_⟩
          · rw [List.filterMap_append, List.filterMap_cons, hl]
            exact List.mem_append_right _ List.mem_cons_self
          · cases ρ with
            | define g => cases g <;> rfl
            | _ => rfl
          · cases ρ with
            | define g => cases g <;> exact ⟨nofun, rfl⟩
            | outside s e c cs => exact ⟨nofun, hw⟩
            | enables => cases he
            | _ => exact ⟨nofun, rfl⟩
          · rw [ρ.step_clauses] at ht
            exact .inl (has_append.mpr (.inr (has_singleton.mpr ht)))
          · rw [has_append, has_singleton] at ht
            rw [ρ.step_clauses]; exact ht
          · simp only [List.mem_append, List.mem_singleton, Sum.inl.injEq] at h'
            exact h'.imp_right (congrArg Intro.step)
    obtain ⟨a1, h1, h2⟩ := hone
    obtain ⟨a2, h3, h4⟩ := rules_read (todo := todo) (k + 1) h2
      (fun p h => hok p (List.mem_cons_of_mem _ h)) (by simpa using hd)
      fun p h => hdef p (List.mem_cons_of_mem _ h)
    refine ⟨a2, ?_, by simpa using h4⟩
    rw [List.map_cons, List.zipIdx_cons, List.foldlM_cons, h1]; exact h3

theorem inv_nil (E : RuleEnv) : Inv E [] {} where
  const := nofun
  shape := nofun
  nodup := List.Pairwise.nil
  target i c bs h := by simp at h
  known := nofun
  order := List.Pairwise.nil
  placed := by rintro t ⟨p, h, -⟩; cases h
  steps := nofun
  nonempty i c bs h := by simp at h
  freshBlockers c bs h := by simp at h

/-! ## The steps and the facts -/

theorem contains_numbers {i : Nat} (l : List Step) (acc : Std.HashSet Nat) :
    (l.foldl (fun acc st => match constNumber st.const with
      | some i => acc.insert i
      | none => acc) acc).contains i = true ↔
      acc.contains i = true ∨ ∃ st ∈ l, constNumber st.const = some i := by
  induction l generalizing acc with
  | nil => simp
  | cons st l ih =>
    rw [List.foldl_cons, ih]
    cases hs : constNumber st.const with
    | none => simp [hs]
    | some j =>
      simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons,
        exists_eq_or_imp, hs, Option.some.injEq, or_assoc]
      exact or_left_comm

/-- The targets with their blockers. -/
theorem Inv.mem_blockers {E : RuleEnv} {done : List App} {a : RuleAcc} (h : Inv E done a)
    {c : Term} {bs : List Term} {taken : Bool} : (c, bs, taken) ∈ a.blockers ↔
      ∃ i bs', a.targets.get? i = some (c, bs') ∧ bs = bs'.toList ∧
        (taken = true ↔ ∃ st ∈ a.fresh.toList, constNumber st.const = some i) := by
  unfold RuleAcc.blockers
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists,
    ← Array.foldl_toList]
  constructor
  · rintro ⟨i, -, c', bs', h1, rfl, rfl, h2⟩
    exact ⟨i, bs', h1, rfl, by rw [← h2]; exact (contains_numbers _ _).trans (by simp)⟩
  · rintro ⟨i, bs', h1, rfl, h2⟩
    refine ⟨i, (h.target i c bs' h1).1, c, bs', h1, rfl, rfl, ?_⟩
    rw [Bool.eq_iff_iff, h2]; exact (contains_numbers _ _).trans (by simp)

/-- The steps that the rules give: of constants, each introduced once, by the clauses of the
rules. -/
structure Read (apps : List App) (sts : List Step) : Prop where
  const : ∀ st ∈ sts, ∃ i T, st.const = .UConst i T
  notFact : ∀ st ∈ sts, st.isFact = false
  notSkolem : ∀ st ∈ sts, Plain st
  clauses : ∀ st ∈ sts, ∀ t ∈ st.clauses, Has apps t ∨ Shared apps t ∨
    ∃ b c, t = Extend.mkImp b c ∧ Dispatch apps b c
  nodup : sts.Pairwise fun st st' => constNumber st.const ≠ constNumber st'.const
  /-- each target has blockers -/
  blockers : ∀ c bs, Step.enables c bs ∈ sts → bs ≠ []

theorem mem_of_mem_joined {D : Std.HashMap Nat (Std.HashSet Nat)} {c b : Term} {bs : List Term}
    (h : b ∈ RuleAcc.joined D c bs) : b ∈ bs := by
  unfold RuleAcc.joined at h
  rcases List.mem_append.mp h with h | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop (List.mem_of_mem_filter h)

/-- Each blocker is one of the step of its target, or depends on it. -/
theorem mem_joined_or_dependent (D : Std.HashMap Nat (Std.HashSet Nat)) (c : Term) {b : Term}
    {bs : List Term} (h : b ∈ bs) :
    b ∈ RuleAcc.joined D c bs ∨ b ∈ RuleAcc.dependent D c bs := by
  rw [← List.take_append_drop 1 bs, List.mem_append] at h
  unfold RuleAcc.joined RuleAcc.dependent
  rcases h with h | h
  · exact .inl (List.mem_append_left _ h)
  · cases hd : RuleAcc.dependsOn D c b
    · exact .inl (List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp [hd]⟩))
    · exact .inr (List.mem_filter.mpr ⟨h, hd⟩)

theorem Inv.read {E : RuleEnv} {apps : List App} {a : RuleAcc} (h : Inv E apps a) :
    Read apps a.steps := by
  have hen : ∀ st, st ∈ (a.blockers.filterMap fun (c, bs, taken) =>
      if taken then none else some (Step.enables c (RuleAcc.joined a.deps c bs))) → ∃ i T bs',
        a.targets.get? i = some (.UConst i T, bs') ∧
          st = .enables (.UConst i T) (RuleAcc.joined a.deps (.UConst i T) bs'.toList) ∧
        ∀ st ∈ a.fresh.toList, constNumber st.const ≠ some i := by
    intro st hst
    obtain ⟨⟨c, bs, taken⟩, h1, h2⟩ := List.mem_filterMap.mp hst
    obtain ⟨i, bs', h3, rfl, h4⟩ := h.mem_blockers.mp h1
    obtain ⟨-, ⟨T, rfl⟩, -⟩ := h.target i c bs' h3
    cases taken with
    | true => simp at h2
    | false =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and] at h4
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h2
      exact ⟨i, T, bs', h3, h2.symm, h4⟩
  constructor
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · obtain ⟨i, T, h1, -⟩ := h.const st hst; exact ⟨i, T, h1⟩
    · obtain ⟨i, T, bs', -, rfl, -⟩ := hen st hst; exact ⟨i, T, rfl⟩
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact (h.shape st hst).1
    · obtain ⟨i, T, bs', -, rfl, -⟩ := hen st hst; rfl
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact (h.shape st hst).2.1
    · obtain ⟨i, T, bs', -, rfl, -⟩ := hen st hst; exact ⟨nofun, rfl⟩
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact fun t ht => ((h.shape st hst).2.2 t ht).imp_right .inl
    · obtain ⟨i, T, bs', h1, rfl, -⟩ := hen st hst
      intro t ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      exact ((h.target i _ bs' h1).2.2 b (mem_of_mem_joined hb)).imp id
        fun hd => .inr ⟨b, _, rfl, hd⟩
  · refine List.pairwise_append.mpr ⟨h.nodup, ?_, fun st hst st' hst' => ?_⟩
    · unfold RuleAcc.blockers
      rw [List.filterMap_filterMap]
      refine List.pairwise_filterMap.mpr (h.order.imp fun {i j} hij st hst st' hst' => ?_)
      have key : ∀ i st, ((Option.map (fun x : Term × Array Term => (x.1, x.2.toList,
          (a.fresh.foldl (fun acc st => match constNumber st.const with
            | some i => acc.insert i
            | none => acc) ({} : Std.HashSet Nat)).contains i)) (a.targets.get? i)).bind fun x =>
          if x.2.2 then none else some (Step.enables x.1 (RuleAcc.joined a.deps x.1 x.2.1))) =
            some st →
          constNumber st.const = some i := by
        intro i st h1
        obtain ⟨x, h2, h3⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨⟨c, bs⟩, h4, rfl⟩ := Option.map_eq_some_iff.mp h2
        obtain ⟨-, ⟨T, rfl⟩, -⟩ := h.target i c bs h4
        split at h3
        · cases h3
        · cases h3; rfl
      rw [key i st hst, key j st' hst']
      exact fun h => hij (Option.some.inj h)
    · obtain ⟨i, T, bs', -, rfl, h1⟩ := hen st' hst'
      exact h1 st hst
  · intro c bs hst
    rcases List.mem_append.mp hst with hst | hst
    · exact h.freshBlockers c bs hst
    · obtain ⟨i, T, bs', h1, he, -⟩ := hen _ hst
      cases he
      have hn := h.nonempty i _ bs' h1
      unfold RuleAcc.joined
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hn
      rw [hx]
      simp

/-- Every clause of the rules is one of a step, or follows from a definition, or is an `Enables`
clause that is a fact, or another fact. -/
theorem Inv.accounted {E : RuleEnv} {apps : List App} {a : RuleAcc} (h : Inv E apps a) {t : Term}
    (ht : Has apps t) : (∃ st ∈ a.steps, t ∈ st.clauses) ∨ (∃ d ∈ a.derived.toList, t = d.clause) ∨
      t ∈ a.cyclic ∨ t ∈ a.facts.toList := by
  rcases h.placed t ht with ⟨st, h1, h2⟩ | h1 | ⟨i, c, bs, h1, b, hb, rfl⟩ | h1
  · exact .inl ⟨st, List.mem_append_left _ h1, h2⟩
  · exact .inr (.inl h1)
  · have hm := h.mem_blockers (c := c) (bs := bs.toList)
      (taken := decide (∃ st ∈ a.fresh.toList, constNumber st.const = some i)) |>.mpr
        ⟨i, bs, h1, rfl, by simp⟩
    by_cases hk : ∃ st ∈ a.fresh.toList, constNumber st.const = some i
    · refine .inr (.inr (.inl (List.mem_flatMap.mpr ⟨_, hm, ?_⟩)))
      simp only [hk, decide_true, ite_true]
      exact List.mem_map_of_mem hb
    · rcases mem_joined_or_dependent a.deps c hb with hb | hb
      · refine .inl ⟨.enables c (RuleAcc.joined a.deps c bs.toList), List.mem_append_right _
          (List.mem_filterMap.mpr ⟨_, hm, by rw [decide_eq_false hk]; rfl⟩), ?_⟩
        exact List.mem_map_of_mem hb
      · refine .inr (.inr (.inl (List.mem_flatMap.mpr ⟨_, hm, ?_⟩)))
        simp only [hk, decide_false, Bool.false_eq_true, ite_false]
        exact List.mem_map_of_mem hb
  · exact .inr (.inr (.inr h1))

/-- The constants that the rules introduce are among those that `ruleSteps` finds. -/
theorem introduced_mem {i : Nat} : ∀ (groups : List (String × List Term)) (acc : Std.HashSet Nat),
    (groups.foldl (fun acc (kind, ts) => ts.foldl (fun acc t => match introNumber kind t with
      | some i => acc.insert i
      | none => acc) acc) acc).contains i = true ↔
    acc.contains i = true ∨ ∃ g ∈ groups, ∃ t ∈ g.2, introNumber g.1 t = some i
  | [], acc => by simp
  | (kind, ts) :: groups, acc => by
    have key : ∀ (ts : List Term) (acc : Std.HashSet Nat),
        (ts.foldl (fun acc t => match introNumber kind t with
          | some i => acc.insert i
          | none => acc) acc).contains i = true ↔
        acc.contains i = true ∨ ∃ t ∈ ts, introNumber kind t = some i := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih =>
        intro acc
        rw [List.foldl_cons, ih]
        cases ht : introNumber kind t with
        | none => simp [ht]
        | some j =>
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons,
            exists_eq_or_imp, ht, Option.some.injEq, or_assoc]
          exact or_left_comm
    rw [List.foldl_cons]
    refine (introduced_mem groups _).trans ?_
    simp only [List.mem_cons, exists_eq_or_imp, ← or_assoc]
    exact or_congr_left (key ts acc)

theorem introduced_literal {p : App} {i : Nat} (h : p.literal = some i) :
    ∃ t ∈ p.group.2, introNumber p.group.1 t = some i := by
  cases p with
  | inr g => cases h
  | inl ρ =>
    cases ρ with
    | enables b t => cases h
    | define g l v => cases g <;> exact ⟨_, List.mem_cons_self, h⟩
    | outside s e c cs => exact ⟨_, List.mem_cons_self, h⟩
    | _ => exact ⟨_, List.mem_cons_self, h⟩

/-- **What `ruleSteps` gives of the rules that Inox applies**: it reads them all; the rules that
introduce a symbol by themselves become its step; and every clause is one of a step, or follows
from a definition, or is a fact. -/
theorem ruleSteps_read {apps : List App} (rest : List Term) (made : List (Std.HashSet Nat))
    (free : List Nat) (own : Std.HashSet Nat) (hok : ∀ p ∈ apps, p.Ok)
    (hd : (apps.filterMap App.literal).Nodup) :
    ∃ sts facts derived cyclic,
      ruleSteps (apps.map fun p => (p.group.1, p.group.2.length))
        (apps.flatMap (·.group.2) ++ rest) made free own = .ok (sts, facts, derived, cyclic) ∧
      Read apps sts ∧
      (∀ ρ : Intro, .inl ρ ∈ apps → ρ.isEnables = false → ρ.step ∈ sts) ∧
      (∀ t, Has apps t → (∃ st ∈ sts, t ∈ st.clauses) ∨ (∃ d ∈ derived, t = d.clause) ∨
        t ∈ cyclic ∨ t ∈ facts) := by
  unfold ruleSteps
  dsimp only
  rw [ruleGroups_apps, ite_eq_right (by
    simp [List.length_flatMap, List.map_map, Function.comp_def])]
  generalize hE : RuleEnv.mk _ _ _ _ _ _ = E
  obtain ⟨a, h1, h2⟩ := rules_read (E := E) (todo := apps) 0 (inv_nil E) hok (by simpa using hd)
    fun p hp i hi => by
      obtain ⟨t, h1, h2⟩ := introduced_literal hi
      rw [← hE]
      exact (introduced_mem _ _).mpr (.inr ⟨_, List.mem_map_of_mem hp, t, h1, h2⟩)
  rw [h1]
  rw [List.nil_append] at h2
  refine ⟨_, _, _, _, rfl, h2.read, fun ρ hρ he => List.mem_append_left _ (h2.steps ρ hρ he),
    fun t ht => ?_⟩
  exact (h2.accounted ht).imp_right (.imp_right (.imp_right (List.mem_append_left _)))

/-! ## The steps are accepted -/

theorem uconst_unreserved (i : Nat) : Unreserved (native_uconst_id i) := by
  have h : native_string_lit "@u." = [64, 117, 46] := by decide
  show (native_string_lit "@u." ++ _).take 2 ∉ reservedPrefixes
  rw [h]
  show [64, 117] ∉ reservedPrefixes
  decide

/-- The symbols of the steps have an order in which each comes after those that the other
arguments of its step mention. -/
def InOrder (sts : List Step) : Prop :=
  ∃ rank : native_String → Nat, ∀ st ∈ sts, ∀ st' ∈ sts, ∀ s s', symName st = some s →
    symName st' = some s' → (∃ t ∈ st.parts, mentionsName s' (__eo_to_smt t) = true) →
      rank s' < rank s

theorem Read.mentions {apps : List App} {sts : List Step} (h : Read apps sts) {st : Step}
    (hst : st ∈ sts) {s s' : native_String} (hs : symName st = some s) (hne : s ≠ s')
    (hm : Mentions st s') : ∃ t ∈ st.parts, mentionsName s' (__eo_to_smt t) = true := by
  have hc : mentionsName s' (__eo_to_smt st.const) = false := by
    obtain ⟨i, T, hc⟩ := h.const st hst
    have hs : some (native_uconst_id i) = some s := by rw [← hs, symName, hc]; rfl
    rw [hc]
    show (native_uconst_id i == s') = false
    rw [Option.some.inj hs]
    exact beq_eq_false_iff_ne.mpr hne
  obtain ⟨t, ht, hm⟩ := hm
  have h1 := h.notFact st hst
  have h2 := (h.notSkolem st hst).1
  cases st with
  | fact => cases h1
  | skolem c q ψ => exact absurd rfl (h2 c q ψ)
  | define c rhs =>
    obtain rfl := List.mem_singleton.mp ht
    have hm : (mentionsName s' (__eo_to_smt c) || mentionsName s' (__eo_to_smt rhs)) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.false_or] at hm
    exact ⟨rhs, List.mem_cons_self, hm⟩
  | defineGuarded c g rhs =>
    obtain rfl := List.mem_singleton.mp ht
    have hm : (mentionsName s' (__eo_to_smt g) || (mentionsName s' (__eo_to_smt c) ||
      mentionsName s' (__eo_to_smt rhs))) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.false_or, Bool.or_eq_true] at hm
    exact hm.elim (⟨g, List.mem_cons_self, ·⟩)
      (⟨rhs, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩)
  | defineGuardedR c g rhs =>
    obtain rfl := List.mem_singleton.mp ht
    have hm : (mentionsName s' (__eo_to_smt g) || (mentionsName s' (__eo_to_smt rhs) ||
      mentionsName s' (__eo_to_smt c))) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.or_false, Bool.or_eq_true] at hm
    exact hm.elim (⟨g, List.mem_cons_self, ·⟩)
      (⟨rhs, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩)
  | root c =>
    obtain rfl := List.mem_singleton.mp ht
    rw [show mentionsName s' (__eo_to_smt t) = false from hc] at hm; cases hm
  | hypothesis c a f =>
    obtain rfl := List.mem_singleton.mp ht
    have hm : ((mentionsName s' (__eo_to_smt c) || mentionsName s' (__eo_to_smt a)) ||
      mentionsName s' (__eo_to_smt f)) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.false_or, Bool.or_eq_true] at hm
    exact hm.elim (⟨a, List.mem_cons_self, ·⟩)
      (⟨f, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩)
  | enables c bs =>
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    have hm : (mentionsName s' (__eo_to_smt b) || mentionsName s' (__eo_to_smt c)) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.or_false] at hm
    exact ⟨b, hb, hm⟩
  | outside c g sets =>
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    have hm : (mentionsName s' (__eo_to_smt g) || (mentionsName s' (__eo_to_smt c) ||
      mentionsName s' (__eo_to_smt S))) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.false_or, Bool.or_eq_true] at hm
    exact hm.elim (⟨g, List.mem_cons_self, ·⟩) (⟨S, List.mem_cons_of_mem _ hS, ·⟩)

/-- **The steps of the rules are accepted, in the order that the checker puts them in**: where the
clauses are Booleans, as Logos types them, the symbols are new, and they have an order. -/
theorem Read.fresh {apps : List App} {base : List Term} {sts : List Step} (h : Read apps sts)
    (hty : ∀ t, Has apps t → __smtx_typeof (__eo_to_smt t) = SmtType.Bool)
    (hb : ∀ st ∈ sts, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false)
    (ho : InOrder sts) : stepsFreshB (addClauseNames {} base) (orderSteps sts) = true := by
  have hname : ∀ st ∈ sts, ∀ i T, st.const = .UConst i T →
      symName st = some (native_uconst_id i) := fun st _ i T hc => by
    simp only [symName, hc]; rfl
  obtain ⟨rank, hr⟩ := ho
  refine orderSteps_fresh (fun st hst => ?_) hb (h.nodup.imp_of_mem fun {st st'} h1 h2 hne he => ?_)
    ⟨rank, fun st hst st' hst' s s' hs hs' hne hm =>
      hr st hst st' hst' s s' hs hs' (h.mentions hst hs hne hm)⟩
  · obtain ⟨i, T, hc⟩ := h.const st hst
    refine ⟨h.notFact st hst, ⟨native_uconst_id i, __eo_to_smt_type T, by rw [hc]; rfl,
      uconst_unreserved i, fun t ht => ?_⟩, fun t ht => (h.clauses st hst t ht).elim (hty t)
        fun h => h.elim (fun ⟨_, _, _, _, _, h⟩ => h) fun ⟨_, _, he, hd⟩ => he ▸ hd.2,
      (h.notSkolem st hst).2⟩
    refine mentions_of_mentionsName _ ?_
    cases hm : mentionsName (native_uconst_id i) (__eo_to_smt t) with
    | false => rfl
    | true =>
      have hs := hname st hst i T hc
      exact absurd (hr st hst st hst _ _ hs hs ⟨t, ht, hm⟩) (Nat.lt_irrefl _)
  · obtain ⟨i, T, hc⟩ := h.const st h1
    obtain ⟨j, T', hc'⟩ := h.const st' h2
    rw [hname st h1 i T hc, hname st' h2 j T' hc'] at he
    rw [hc, hc'] at hne
    exact hne (congrArg some (uconst_name_inj (Option.some.inj he)))

/-! ## With the definitions of the instances -/

/-- Of the steps `l`, those whose constant is that of no other are of different constants. -/
theorem once_pairwise (l : List Step) (q : Step → Bool)
    (hq : ∀ st, q st = true → (l.filter (·.const == st.const)).length = 1) :
    (l.filter q).Pairwise fun a b => a.const ≠ b.const := by
  refine List.pairwise_iff_forall_sublist.mpr fun {a b} hs he => ?_
  have ha : q a = true := (List.mem_filter.mp (hs.subset List.mem_cons_self)).2
  have h := ((hs.trans List.filter_sublist).filter (·.const == a.const)).length_le
  rw [hq a ha] at h
  simp [he] at h

/-- **The steps with the definitions of the local symbols of the instances are accepted**: the
steps `fresh` of the rules and of the symbols that are left open, and the definitions `defs` that
`addDefinitions` takes, where they all have an order and each symbol has one sort. -/
theorem addDefinitions_fresh {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs : List Term} (hi : ∀ st ∈ fresh, Introduces st)
    (hb : ∀ st ∈ fresh, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false)
    (hd : fresh.Pairwise fun a b => symName a ≠ symName b)
    (hdef : ∀ t ∈ defs, ∀ st, freshStep "Define" t = .ok st → Introduces st)
    (hsort : ∀ a b, a ∈ fresh ∨ (∃ t ∈ defs, freshStep "Define" t = .ok a) →
      (∃ t ∈ defs, freshStep "Define" t = .ok b) → symName a = symName b → a.const = b.const)
    (ha : ∀ sts, (∀ st ∈ sts, st ∈ fresh ∨ ∃ t ∈ defs, freshStep "Define" t = .ok st) →
      Acyclic sts) :
    stepsFreshB (addClauseNames {} base) (addDefinitions eqs base fresh defs) = true := by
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
      (∀ s, symName st = some s → (addClauseNames {} base).contains s = false) ∧
      ∀ x ∈ fresh, x.const ≠ st.const := fun st h => by
    rw [← hq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.any_eq_false] at h
    refine ⟨h.1.2, fun s hs => ?_, h.2⟩
    have h2 := h.1.1.2
    unfold symName at hs
    cases hc : asConst (__eo_to_smt st.const) with
    | none => rw [hc] at hs; cases hs
    | some p => rw [hc] at hs h2; cases hs; simpa using h2
  have hfl : ∀ st ∈ l.filter q, st ∈ l ∧ q st = true := fun st h => List.mem_filter.mp h
  refine orderSteps_fresh (fun st h => ?_) (fun st h => ?_) (List.pairwise_append.mpr ⟨hd, ?_, ?_⟩)
    (ha _ fun st h => ?_)
  · rcases List.mem_append.mp h with h | h
    · exact hi st h
    · obtain ⟨t, h1, h2⟩ := hmem st (hfl st h).1; exact hdef t h1 st h2
  · rcases List.mem_append.mp h with h | h
    · exact hb st h
    · exact (hq1 st (hfl st h).2).2.1
  · refine (once_pairwise l q fun st h => (hq1 st h).1).imp_of_mem fun {a b} h1 h2 hne he => ?_
    exact hne (hsort a b (.inr (hmem a (hfl a h1).1)) (hmem b (hfl b h2).1) he)
  · intro a h1 b h2 he
    exact (hq1 b (hfl b h2).2).2.2 a h1 (hsort a b (.inl h1) (hmem b (hfl b h2).1) he)
  · exact (List.mem_append.mp h).imp_right fun h => hmem st (hfl st h).1

/-! ## With the steps of the counterexamples -/

theorem symName_congr {a b : Step} (h : a.const = b.const) : symName a = symName b := by
  rw [symName, symName, h]

theorem freshB_iff_has {st : Step} {names : Std.HashSet native_String} {N : ConstNames}
    (hN : ∀ s, names.contains s = true ↔ Named N s) :
    freshB st names = true ↔ freshB st {} = true ∧ N.has st = false := by
  have h : ∀ {s T}, asConst (__eo_to_smt st.const) = some (s, T) →
      (N.has st = false ↔ names.contains s = false) := fun {s T} hc => by
    rw [← Bool.not_eq_true, ← Bool.not_eq_true, has_eq_true, hN]
    simp [symName, hc]
  unfold freshB
  cases hc : asConst (__eo_to_smt st.const) with
  | none => simp
  | some p =>
    obtain ⟨s, T⟩ := p
    rw [h hc]
    simp only [Std.HashSet.contains_empty, Bool.not_false, Bool.and_true, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true]
    grind

/-- Steps stay fresh where the names before them that are new are none of their constants. -/
theorem stepsFreshB_weaken : ∀ {sts : List Step} {names names' : Std.HashSet native_String},
    stepsFreshB names sts = true → (∀ st ∈ sts, ∀ s, symName st = some s →
      names'.contains s = true → names.contains s = true) → stepsFreshB names' sts = true
  | [], _, _, _, _ => rfl
  | st :: sts, names, names', h, hs => by
    rw [stepsFreshB, Bool.and_eq_true] at h ⊢
    refine ⟨?_, stepsFreshB_weaken h.2 fun st' h' s hs' hc => ?_⟩
    · have h1 := h.1
      unfold freshB at h1 ⊢
      cases hc : asConst (__eo_to_smt st.const) with
      | none => simp [hc] at h1
      | some p =>
        obtain ⟨s, T⟩ := p
        have hn : names'.contains s = false := by
          cases hn : names'.contains s with
          | false => rfl
          | true =>
            have := hs st List.mem_cons_self s (by simp [symName, hc]) hn
            simp [hc, this] at h1
        simp only [hc, hn] at h1 ⊢
        simp only [Bool.and_eq_true, Bool.not_false, and_true] at h1 ⊢
        grind
    · rw [mentions_iff] at hc ⊢
      exact hc.imp_left (hs st' (List.mem_cons_of_mem _ h') s hs')

/-- `placeSkolems` keeps the steps after those that it places fresh, where `ready` keeps their
constants apart. -/
theorem placeSkolems_fresh {ready : PendingSkolem → Bool} {sts : List Step} :
    ∀ {ps : List PendingSkolem} {N : ConstNames} {names : Std.HashSet native_String},
    (∀ s, names.contains s = true ↔ Named N s) →
    (∀ p ∈ ps, ready p = true → ∀ st ∈ sts, ∀ s, symName st = some s → ¬ Mentions p.step s) →
    stepsFreshB names sts = true →
    ∃ names' : Std.HashSet native_String,
      (∀ s, names'.contains s = true ↔ Named (placeSkolems ready N ps).2.1 s) ∧
      stepsFreshB names' sts = true ∧ (∀ l, stepsFreshB names' l = true →
        stepsFreshB names ((placeSkolems ready N ps).1 ++ l) = true)
  | [], N, names, hN, _, h => ⟨names, hN, h, fun _ h => h⟩
  | p :: ps, N, names, hN, hr, h => by
    rw [placeSkolems]
    split
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      have hN' : ∀ s, (addClauseNames names p.step.clauses).contains s = true ↔
          Named (N.addTerms p.step.clauses) s := fun s => by
        rw [mentions_iff, named_addTerms, hN]; rfl
      obtain ⟨names', h1, h2, h3⟩ := placeSkolems_fresh (ps := ps) hN'
        (fun p h => hr p (List.mem_cons_of_mem _ h)) (stepsFreshB_weaken h fun st hst s hs hm =>
          (mentions_iff.mp hm).resolve_right (hr p List.mem_cons_self hc.1.1 st hst s hs))
      refine ⟨names', h1, h2, fun l hl => ?_⟩
      rw [List.cons_append, stepsFreshB, Bool.and_eq_true]
      exact ⟨(freshB_iff_has hN).mpr ⟨hc.2, hc.1.2⟩, h3 l hl⟩
    · exact placeSkolems_fresh (ps := ps) hN (fun p h => hr p (List.mem_cons_of_mem _ h)) h

/-- `last` has a later place for the constant of each step of `sts`, which are those from the place `n`
on. -/
def Last (last : Std.HashMap Nat Nat) : Nat → List Step → Prop
  | _, [] => True
  | n, st :: sts => (∀ i, constNumber st.const = some i → n < last.getD i 0) ∧ Last last (n + 1) sts

theorem last_lastPlaces (sts : List Step) : Last (lastPlaces sts) 0 sts := by
  have key : ∀ (sts : List Step) (m : Std.HashMap Nat Nat) (n : Nat),
      (∀ i, m.getD i 0 ≤ n) →
      (∀ i, m.getD i 0 ≤ ((sts.zipIdx n).foldl (fun m (st, n) => match constNumber st.const with
        | some i => m.insert i (n + 1)
        | none => m) m).getD i 0) ∧
      Last ((sts.zipIdx n).foldl (fun m (st, n) => match constNumber st.const with
        | some i => m.insert i (n + 1)
        | none => m) m) n sts := by
    intro sts
    induction sts with
    | nil => exact fun _ _ _ => ⟨fun _ => Nat.le_refl _, trivial⟩
    | cons st sts ih =>
      intro m n hm
      rw [List.zipIdx_cons, List.foldl_cons]
      dsimp only
      cases hc : constNumber st.const with
      | none =>
        obtain ⟨h1, h2⟩ := ih m (n + 1) fun i => Nat.le_succ_of_le (hm i)
        exact ⟨h1, fun i hi => (by rw [hc] at hi; cases hi), h2⟩
      | some j =>
        obtain ⟨h1, h2⟩ := ih (m.insert j (n + 1)) (n + 1) fun i => by
          rw [Std.HashMap.getD_insert]
          split
          · exact Nat.le_refl _
          · exact Nat.le_succ_of_le (hm i)
        refine ⟨fun i => Nat.le_trans ?_ (h1 i), fun i hi => ?_, h2⟩
        · rw [Std.HashMap.getD_insert]
          split
          · exact Nat.le_succ_of_le (hm i)
          · exact Nat.le_refl _
        · rw [hc] at hi
          obtain rfl := Option.some.inj hi
          have h := h1 j
          rw [Std.HashMap.getD_insert_self] at h
          exact h
  exact (key sts {} 0 (by simp)).2

theorem Last.lt {last : Std.HashMap Nat Nat} : ∀ {sts : List Step} {n : Nat}, Last last n sts →
    ∀ st ∈ sts, ∀ i, constNumber st.const = some i → n < last.getD i 0
  | st :: sts, n, h, st', h', i, hi => by
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1 i hi
    · exact Nat.lt_of_succ_lt (h.2.lt st' h' i hi)

/-- The names of a step that waits for its place are those of its clauses. -/
def OwnNames (p : PendingSkolem) : Prop := p.names = .addTerms {} p.step.clauses

theorem ready_not_mentions {p : PendingSkolem} {last : Std.HashMap Nat Nat} {n : Nat}
    {sts : List Step} (hp : OwnNames p) (hl : Last last n sts)
    (hc : ∀ st ∈ sts, ∃ i T, st.const = .UConst i T) (h : p.ready last n sts = true) :
    ∀ st ∈ sts, ∀ s, symName st = some s → ¬ Mentions p.step s := by
  intro st hst s hs hm
  have hn : Named p.names s := by rw [hp, named_addTerms]; exact .inr hm
  simp only [PendingSkolem.ready, Bool.and_eq_true, List.all_eq_true, Std.HashSet.mem_toList,
    ← Std.HashSet.contains_iff_mem, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rcases hn with ⟨j, hj, rfl⟩ | hn
  · obtain ⟨i, T, hi⟩ := hc st hst
    have hi' : symName st = some (native_uconst_id i) := by rw [symName, hi]; rfl
    rw [hi'] at hs
    obtain rfl := uconst_name_inj (Option.some.inj hs)
    exact absurd (hl.lt st hst i (by rw [hi]; rfl)) (Nat.not_lt.mpr (h1 i hj))
  · rcases h2 with h2 | h2
    · rw [Std.HashSet.isEmpty_iff_forall_contains] at h2
      rw [h2 s] at hn; cases hn
    · have := h2 st hst
      rw [hs] at this
      simp [hn] at this

theorem placeSkolems_rest {ready : PendingSkolem → Bool} : ∀ (ps : List PendingSkolem) (N : ConstNames),
    ∀ p ∈ (placeSkolems ready N ps).2.2, p ∈ ps
  | [], _, _, h => h
  | p :: ps, N, q, h => by
    rw [placeSkolems] at h
    split at h
    · exact List.mem_cons_of_mem _ (placeSkolems_rest ps _ q h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (placeSkolems_rest ps _ q h)

theorem insertSkolems_fresh {last : Std.HashMap Nat Nat} : ∀ {sts : List Step}
    {ps : List PendingSkolem} {N : ConstNames} {n : Nat} {names : Std.HashSet native_String},
    (∀ s, names.contains s = true ↔ Named N s) → (∀ p ∈ ps, OwnNames p) → Last last n sts →
    (∀ st ∈ sts, ∃ i T, st.const = .UConst i T) → stepsFreshB names sts = true →
    stepsFreshB names (insertSkolems last N n ps sts) = true ∧
      sts.Sublist (insertSkolems last N n ps sts)
  | [], ps, N, n, names, hN, _, _, _, h => by
    obtain ⟨names', h1, h2, h3⟩ := placeSkolems_fresh (ready := fun _ => true) (sts := []) (ps := ps)
      hN (fun _ _ _ _ h => nomatch h) h
    exact ⟨by simpa [insertSkolems] using h3 [] rfl, List.nil_sublist _⟩
  | st :: sts, ps, N, n, names, hN, hp, hl, hc, h => by
    rw [insertSkolems]
    split
    · exact ⟨h, List.Sublist.refl _⟩
    · obtain ⟨names', h1, h2, h3⟩ := placeSkolems_fresh (ps := ps) hN
        (fun p h' hr => ready_not_mentions (hp p h') hl hc hr) h
      dsimp only
      rw [stepsFreshB, Bool.and_eq_true] at h2
      obtain ⟨h4, h5⟩ := insertSkolems_fresh (sts := sts)
        (ps := (placeSkolems (fun p => p.ready last n (st :: sts)) N ps).2.2.filter fun p =>
          !(st.const == p.c || (ConstNames.addTerms {} st.clauses).has p.step))
        (N := (placeSkolems (fun p => p.ready last n (st :: sts)) N ps).2.1.addTerms st.clauses)
        (names := addClauseNames names' st.clauses)
        (fun s => by rw [mentions_iff, named_addTerms, h1]; rfl)
        (fun p h => hp p (placeSkolems_rest ps N p (List.mem_of_mem_filter h))) hl.2
        (fun st h => hc st (List.mem_cons_of_mem _ h)) h2.2
      refine ⟨h3 _ ?_, (h5.cons_cons st).trans (List.sublist_append_right ..)⟩
      rw [stepsFreshB, Bool.and_eq_true]
      exact ⟨h2.1, h4⟩

theorem named_base (base : List Term) (s : native_String) :
    (addClauseNames {} base).contains s = true ↔ Named (.addTerms {} base) s := by
  rw [contains_addClauseNames, named_addTerms, Bool.or_eq_true, List.any_eq_true]
  simp [not_named_nil]

theorem placeSkolems_mem {ready : PendingSkolem → Bool} : ∀ (ps : List PendingSkolem) (N : ConstNames),
    ∀ st ∈ (placeSkolems ready N ps).1, ∃ p ∈ ps, st = p.step
  | [], _, _, h => nomatch h
  | p :: ps, N, st, h => by
    rw [placeSkolems] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨p, List.mem_cons_self, rfl⟩
      · obtain ⟨p', h1, h2⟩ := placeSkolems_mem ps _ st h
        exact ⟨p', List.mem_cons_of_mem _ h1, h2⟩
    · obtain ⟨p', h1, h2⟩ := placeSkolems_mem ps _ st h
      exact ⟨p', List.mem_cons_of_mem _ h1, h2⟩

theorem insertSkolems_mem {last : Std.HashMap Nat Nat} : ∀ (sts : List Step) (ps : List PendingSkolem) (N : ConstNames)
    (n : Nat), ∀ st ∈ insertSkolems last N n ps sts, st ∈ sts ∨ ∃ p ∈ ps, st = p.step
  | [], ps, N, _, st, h => .inr (placeSkolems_mem ps N st (by simpa only [insertSkolems] using h))
  | st' :: sts, ps, N, later, st, h => by
    rw [insertSkolems] at h
    split at h
    · exact .inl h
    · dsimp only at h
      rcases List.mem_append.mp h with h | h
      · exact .inr (placeSkolems_mem ps N st h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl List.mem_cons_self
        · rcases insertSkolems_mem sts _ _ _ st h with h | ⟨p, h1, h2⟩
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr ⟨p, placeSkolems_rest ps N p (List.mem_of_mem_filter h1), h2⟩

theorem introduces_of_freshB {st : Step} {names : Std.HashSet native_String}
    (h : freshB st names = true) : Introduces st := by
  unfold freshB at h
  cases hc : asConst (__eo_to_smt st.const) with
  | none => simp [hc] at h
  | some p =>
    obtain ⟨s, T⟩ := p
    have hs : __eo_to_smt st.const = .UConst s T := by
      unfold asConst at hc
      split at hc
      · next h => rw [h]; cases hc; rfl
      · cases hc
    simp only [hc, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
      List.all_eq_true] at h
    exact ⟨h.1.1.1.1.1, ⟨s, T, hs, h.1.1.1.1.2, h.1.1.2⟩, h.1.2, h.2⟩

theorem introduces_of_stepsFreshB : ∀ {sts : List Step} {names : Std.HashSet native_String},
    stepsFreshB names sts = true → ∀ st ∈ sts, Introduces st
  | st :: sts, names, h, st', h' => by
    rw [stepsFreshB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact introduces_of_freshB h.1
    · exact introduces_of_stepsFreshB h.2 st' h'

theorem placeSkolems_perm {ready : PendingSkolem → Bool} : ∀ (ps : List PendingSkolem) (N : ConstNames),
    ((placeSkolems ready N ps).1 ++ (placeSkolems ready N ps).2.2.map (·.step)).Perm (ps.map (·.step))
  | [], _ => .refl _
  | p :: ps, N => by
    rw [placeSkolems]
    split
    · exact (placeSkolems_perm ps _).cons _
    · exact List.perm_middle.trans ((placeSkolems_perm ps _).cons _)

theorem insertSkolems_distinct {last : Std.HashMap Nat Nat} : ∀ (sts : List Step)
    (ps : List PendingSkolem) (N : ConstNames) (n : Nat),
    (sts ++ ps.map (·.step)).Pairwise (fun a b => symName a ≠ symName b) →
      (insertSkolems last N n ps sts).Pairwise fun a b => symName a ≠ symName b
  | [], ps, N, n, h => by
    rw [insertSkolems]
    have h := ((placeSkolems_perm (ready := fun _ => true) ps N).pairwise_iff fun h he => h he.symm).mpr h
    exact (List.pairwise_append.mp h).1
  | st :: sts, ps, N, n, h => by
    rw [insertSkolems]
    split
    · exact (List.pairwise_append.mp h).1
    · dsimp only
      generalize hr : (fun p : PendingSkolem => p.ready last n (st :: sts)) = ready
      rw [List.cons_append, List.pairwise_cons] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h2, h3, h4⟩ := List.pairwise_append.mp h2
      have hp := placeSkolems_perm (ready := ready) ps N
      obtain ⟨h5, h6, h7⟩ := List.pairwise_append.mp
        ((hp.pairwise_iff fun h he => h he.symm).mpr h3)
      generalize hq : (fun p : PendingSkolem => !_) = q
      have hrest := List.filter_sublist (p := q) (l := (placeSkolems ready N ps).2.2)
      have hsub : ∀ {a}, a ∈ (placeSkolems ready N ps).1 → a ∈ ps.map (·.step) := fun h =>
        hp.mem_iff.mp (List.mem_append_left _ h)
      have hsub' : ∀ {a}, a ∈ ((placeSkolems ready N ps).2.2.filter q).map (·.step) →
          a ∈ (placeSkolems ready N ps).2.2.map (·.step) := fun h => (hrest.map _).subset h
      have hout := insertSkolems_mem (last := last) sts ((placeSkolems ready N ps).2.2.filter q)
        ((placeSkolems ready N ps).2.1.addTerms st.clauses) (n + 1)
      refine List.pairwise_append.mpr ⟨h5, List.pairwise_cons.mpr ⟨fun b hb => ?_,
        insertSkolems_distinct sts _ _ _ (List.pairwise_append.mpr ⟨h2, h6.sublist (hrest.map _),
          fun a ha b hb => h4 a ha b (hp.mem_iff.mp (List.mem_append_right _ (hsub' hb)))⟩)⟩,
        fun a ha b hb => ?_⟩
      · rcases hout b hb with hb | ⟨p, hp', rfl⟩
        · exact h1 b (List.mem_append_left _ hb)
        · exact h1 _ (List.mem_append_right _ (hp.mem_iff.mp (List.mem_append_right _
            (hsub' (List.mem_map_of_mem hp')))))
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact fun he => h1 a (List.mem_append_right _ (hsub ha)) he.symm
        · rcases hout b hb with hb | ⟨p, hp', rfl⟩
          · exact fun he => h4 b hb a (hsub ha) he.symm
          · exact h7 a ha _ (hsub' (List.mem_map_of_mem hp'))

/-- **The steps stay accepted with those of the counterexamples**, which `withSkolems` puts among
them, and none is lost. -/
theorem withSkolems_fresh {base : List Term} (cs : List (Term × Term × Term × Term))
    {fresh : List Step} (hc : ∀ st ∈ fresh, ∃ i T, st.const = .UConst i T)
    (h : stepsFreshB (addClauseNames {} base) fresh = true) :
    stepsFreshB (addClauseNames {} base) (withSkolems base cs fresh) = true ∧
      ∀ st ∈ fresh, st ∈ withSkolems base cs fresh := by
  unfold withSkolems
  split
  · exact ⟨h, fun _ h => h⟩
  · dsimp only
    have hp := insertSkolems_fresh (ps := cs.map fun (c, k, q, ψ) =>
        ⟨c, .skolem k q ψ, .addTerms {} (Step.skolem k q ψ).clauses⟩)
      (named_base base) (fun p hp => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
        rfl) (last_lastPlaces fresh) hc h
    have hp := And.imp_right (fun h st (hst : st ∈ fresh) => h.subset hst) hp
    generalize insertSkolems _ _ _ _ _ = placed at hp ⊢
    generalize hl : List.filter _ _ = left
    have hleft : ∀ st ∈ left, Introduces st := fun st h' => by
      rw [← hl] at h'
      have h' := (List.mem_filter.mp h').2
      rw [Bool.and_eq_true] at h'
      exact introduces_of_freshB h'.2
    split
    · exact hp
    · split
      · next ho =>
        have hm := (orderSteps_spec (placed ++ left)).1
        refine ⟨stepsFreshB_of_ordered (fun st hst => ?_) ?_, fun st hst =>
          hm.mem_iff.mpr (List.mem_append_left _ (hp.2 st hst))⟩
        · exact (List.mem_append.mp (hm.mem_iff.mp hst)).elim
            (introduces_of_stepsFreshB hp.1 st) (hleft st)
        · have ho := orderedB_iff.mp ho
          rwa [← funext fun s => propext (named_base base s)] at ho
      · exact hp

/-- **Every counterexample has its step**, wherever there is an order of the steps with those of the
counterexamples, whatever the order of `fresh`. -/
theorem withSkolems_mem {base : List Term} {cs : List (Term × Term × Term × Term)}
    {fresh : List Step} (hi : ∀ x ∈ cs, Introduces (.skolem x.2.1 x.2.2.1 x.2.2.2))
    (hf : ∀ st ∈ fresh, Introduces st)
    (hb : ∀ st ∈ fresh ++ cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2, ∀ s,
      symName st = some s → (addClauseNames {} base).contains s = false)
    (hd : (fresh ++ cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2).Pairwise
      fun a b => symName a ≠ symName b)
    (ha : Acyclic (fresh ++ cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2)) :
    ∀ x ∈ cs, Step.skolem x.2.1 x.2.2.1 x.2.2.2 ∈ withSkolems base cs fresh := by
  intro x hx
  have hmap := List.mem_map_of_mem (f := fun x : Term × Term × Term × Term =>
    Step.skolem x.2.1 x.2.2.1 x.2.2.2) hx
  unfold withSkolems
  split
  · next he => rw [List.isEmpty_iff.mp he] at hx; cases hx
  dsimp only
  generalize hp : insertSkolems _ _ _ _ _ = placed
  have hcs : ((cs.map fun (c, k, q, ψ) => (⟨c, .skolem k q ψ,
      .addTerms {} (Step.skolem k q ψ).clauses⟩ : PendingSkolem)).map (·.step)) =
      cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2 := by
    rw [List.map_map]; rfl
  have hdp : placed.Pairwise fun a b => symName a ≠ symName b := by
    rw [← hp]; exact insertSkolems_distinct _ _ _ _ (by rw [hcs]; exact hd)
  have hmp : ∀ st ∈ placed, st ∈ fresh ++ cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2 :=
    fun st h => by
      rw [← hp] at h
      rcases insertSkolems_mem _ _ _ _ st h with h | ⟨p, h', rfl⟩
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hcs ▸ List.mem_map_of_mem h')
  have hall : ∀ st ∈ fresh ++ cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2, Introduces st :=
    fun st h => by
      rcases List.mem_append.mp h with h | h
      · exact hf st h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact hi y hy
  generalize hl : List.filter _ (cs.map fun (_, k, q, ψ) => Step.skolem k q ψ) = left
  have hsub : left.Sublist (cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2) :=
    hl ▸ List.filter_sublist
  have hml : ∀ st ∈ left, st ∈ fresh ++ cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2 :=
    fun st h => List.mem_append_right _ (hsub.subset h)
  have hor : Step.skolem x.2.1 x.2.2.1 x.2.2.2 ∈ placed ++ left := by
    have hsk := List.mem_append_right fresh hmap
    cases hany : placed.any (·.const == (Step.skolem x.2.1 x.2.2.1 x.2.2.2).const) with
    | true =>
      obtain ⟨st, h1, h2⟩ := List.any_eq_true.mp hany
      rw [← eq_of_symName hd (hmp st h1) hsk (symName_congr (eq_of_beq h2))]
      exact List.mem_append_left _ h1
    | false =>
      have h1 := (freshB_iff_has (named_base base)).mp ((hall _ hsk).freshB (hb _ hsk))
      rw [← hl]
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨hmap, by rw [hany, h1.1, h1.2]; rfl⟩)
  have hm : ∀ st ∈ placed ++ left,
      st ∈ fresh ++ cs.map fun x => Step.skolem x.2.1 x.2.2.1 x.2.2.2 := fun st h =>
    (List.mem_append.mp h).elim (hmp st) (hml st)
  split
  · next he => rwa [List.isEmpty_iff.mp he, List.append_nil] at hor
  · obtain ⟨hperm, ho⟩ := orderSteps_spec (placed ++ left)
    have hdl : (placed ++ left).Pairwise fun a b => symName a ≠ symName b := by
      refine List.pairwise_append.mpr ⟨hdp, (List.pairwise_append.mp hd).2.1.sublist hsub,
        fun a h1 b h2 he => ?_⟩
      have hab := eq_of_symName hd (hmp a h1) (hml b h2) he
      rw [← hl] at h2
      have h2 := (List.mem_filter.mp h2).2
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at h2
      exact h2.1.1 a h1 (by rw [hab]; exact beq_self_eq_true _)
    obtain ⟨rank, hr⟩ := ha
    rw [ite_eq_left (orderedB_iff.mpr ⟨fun st h s hs hn => ?_,
      ho ⟨rank, fun st h st' h' => hr st (hm st h) st' (hm st' h')⟩
        (fun st h => (hall st (hm st h)).name) hdl⟩)]
    · exact hperm.mem_iff.mpr hor
    · have := hb st (hm st (hperm.mem_iff.mp h)) s hs
      rw [(named_base base s).mpr hn] at this; cases this

/-! ## With the strict definitions -/

theorem strictStep_const (syms : List Term) (st : Step) : (strictStep syms st).const = st.const := by
  unfold strictStep
  split
  · split <;> rfl
  · rfl

theorem strictStep_symName (syms : List Term) (st : Step) :
    symName (strictStep syms st) = symName st := by
  rw [symName, symName, strictStep_const]

/-- A strict definition mentions what the guarded one does. -/
theorem strictStep_mentions {syms : List Term} {st : Step} {s : native_String} :
    Mentions (strictStep syms st) s ↔ Mentions st s := by
  unfold strictStep
  split
  · next c g rhs =>
    split
    · simp only [Mentions, Step.clauses, List.mem_singleton, exists_eq_left]
      show (mentionsName s (__eo_to_smt c) || (mentionsName s (__eo_to_smt g) ||
        mentionsName s (__eo_to_smt rhs))) = true ↔ (mentionsName s (__eo_to_smt g) ||
        (mentionsName s (__eo_to_smt c) || mentionsName s (__eo_to_smt rhs))) = true
      rw [← Bool.or_assoc, ← Bool.or_assoc, Bool.or_comm (mentionsName s (__eo_to_smt c))]
    · rfl
  · rfl

/-- The strict definition of a Boolean symbol introduces it as the guarded one does. -/
theorem Introduces.strict {syms : List Term} {st : Step} (h : Introduces st)
    (hs : ∀ c ∈ syms, __smtx_typeof (__eo_to_smt c) = SmtType.Bool) :
    Introduces (strictStep syms st) := by
  unfold strictStep
  split
  · next c g rhs =>
    split
    · next hm =>
      obtain ⟨s, T, hc, hr, hp⟩ := h.const
      have hcb := hs c (List.contains_iff_mem.mp hm)
      have hb : __smtx_typeof (.imp (__eo_to_smt g) (.eq (__eo_to_smt c) (__eo_to_smt rhs))) =
          SmtType.Bool := h.bool _ List.mem_cons_self
      obtain ⟨hg, he⟩ := typeof_imp_bool hb
      have hrhs := (typeof_eq_bool he).1.trans hcb
      refine ⟨rfl, ⟨s, T, hc, hr, fun t ht => ?_⟩, fun t ht => ?_, rfl⟩
      · obtain rfl := List.mem_singleton.mp ht
        show (mentions s T (__eo_to_smt g) || mentions s T (__eo_to_smt rhs)) = false
        rw [hp g List.mem_cons_self, hp rhs (List.mem_cons_of_mem _ List.mem_cons_self)]; rfl
      · obtain rfl := List.mem_singleton.mp ht
        show __smtx_typeof (.eq (__eo_to_smt c) (.and (__eo_to_smt g) (__eo_to_smt rhs))) =
          SmtType.Bool
        simp [__smtx_typeof, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq, hcb, hg,
          hrhs]
    · exact h
  · exact h

theorem falseSyms_bool {facts : List Term} : ∀ c ∈ falseSyms facts,
    __smtx_typeof (__eo_to_smt c) = SmtType.Bool := fun c h => by
  unfold falseSyms at h
  exact of_decide_eq_true (List.mem_filter.mp h).2

theorem unreachedSyms_bool {fresh : List Step} {facts same : List Term} :
    ∀ c ∈ unreachedSyms fresh facts same, __smtx_typeof (__eo_to_smt c) = SmtType.Bool := by
  have key : ∀ (n : Nat) (seen todo : List Term),
      (∀ c ∈ seen, __smtx_typeof (__eo_to_smt c) = SmtType.Bool) →
      ∀ c ∈ unreachedSyms.go fresh (samePairs same) n seen todo, __smtx_typeof (__eo_to_smt c) = SmtType.Bool := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro seen todo h
      rw [unreachedSyms.go]
      split
      · exact h
      · refine ih _ _ fun c hc => ?_
        rcases List.mem_append.mp hc with hc | hc
        · exact h c hc
        · exact of_decide_eq_true
            (List.mem_filter.mp (List.mem_eraseDups.mp (List.mem_filter.mp hc).1)).2
  exact key _ _ _ falseSyms_bool

theorem falseElses_bool {fresh : List Step} {facts : List Term} :
    ∀ c ∈ falseElses fresh facts, __smtx_typeof (__eo_to_smt c) = SmtType.Bool := fun c h => by
  unfold falseElses at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨st, -, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h
      · next hc =>
        cases h
        rw [Bool.and_eq_true] at hc
        exact of_decide_eq_true hc.2
      · cases h
    · cases h

theorem sameSyms_bool {facts : List Term} : ∀ c ∈ sameSyms facts,
    __smtx_typeof (__eo_to_smt c) = SmtType.Bool := fun c h => by
  obtain ⟨⟨a, b⟩, hp, h⟩ := List.mem_flatMap.mp h
  have hp := (List.mem_filter.mp hp).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact hp.1
  · exact hp.2

/-! ## All of them -/

theorem addDefinitions_mem {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs : List Term} {st : Step} (h : st ∈ addDefinitions eqs base fresh defs) :
    st ∈ fresh ∨ ∃ t ∈ defs, freshStep "Define" t = .ok st := by
  unfold addDefinitions at h
  dsimp only at h
  refine (List.mem_append.mp ((orderSteps_spec _).1.mem_iff.mp h)).imp_right fun h => ?_
  obtain ⟨t, h1, h2⟩ := List.mem_filterMap.mp (List.mem_filter.mp h).1
  refine ⟨t, h1, ?_⟩
  split at h2
  · next h3 => rw [h3]; exact congrArg _ (Option.some.inj h2)
  · cases h2

/-- The steps that `termSteps` orders: those of the rules `sts`, the roots `us` of the symbols that
are left open, and the definitions `defs` of the local symbols of the instances. -/
def IsStep (sts us : List Step) (defs : List Term) (st : Step) : Prop :=
  st ∈ us ∨ st ∈ sts ∨ ∃ t ∈ defs, freshStep "Define" t = .ok st

/-- **The steps of a certificate are accepted**: those `sts` of the rules that Inox applies
(`ruleSteps_read`), made strict for Boolean symbols `syms`, with the roots `us`, the definitions
`defs` of the instances that `addDefinitions` takes, and the counterexamples `cs`, where they all
have an order. -/
theorem Read.steps_fresh {apps : List App} {eqs : List Equation} {base syms defs : List Term}
    {sts us : List Step} (cs : List (Term × Term × Term × Term)) (h : Read apps sts)
    (hty : ∀ t, Has apps t → __smtx_typeof (__eo_to_smt t) = SmtType.Bool)
    (hsyms : ∀ c ∈ syms, __smtx_typeof (__eo_to_smt c) = SmtType.Bool)
    (hus : ∀ st ∈ us, Introduces st)
    (hdefs : ∀ t ∈ defs, ∀ st, freshStep "Define" t = .ok st → Introduces st)
    (hconst : ∀ st, IsStep sts us defs st → ∃ i T, st.const = .UConst i T)
    (hb : ∀ st, st ∈ us ∨ st ∈ sts → ∀ s, symName st = some s →
      (addClauseNames {} base).contains s = false)
    (hd : (us ++ sts).Pairwise fun a b => symName a ≠ symName b)
    (hsort : ∀ a b, IsStep sts us defs a → (∃ t ∈ defs, freshStep "Define" t = .ok b) →
      symName a = symName b → a.const = b.const)
    (ho : InOrder sts)
    (ha : ∃ rank : native_String → Nat, ∀ st, IsStep sts us defs st → ∀ st', IsStep sts us defs st' →
      ∀ s s', symName st = some s → symName st' = some s' → s ≠ s' → Mentions st s' →
        rank s' < rank s) :
    stepsFreshB (addClauseNames {} base)
      (withSkolems base cs (addDefinitions eqs base (us ++ (strictDefs sts syms).1) defs)) = true := by
  -- each step after `strictDefs` is one of before, but for its shape
  have hold : ∀ st, st ∈ us ++ (strictDefs sts syms).1 ∨
      (∃ t ∈ defs, freshStep "Define" t = .ok st) → ∃ st', IsStep sts us defs st' ∧
        st.const = st'.const ∧ ∀ s, Mentions st s ↔ Mentions st' s := fun st hst => by
    rcases hst with hst | hst
    · rcases List.mem_append.mp hst with hst | hst
      · exact ⟨st, .inl hst, rfl, fun _ => Iff.rfl⟩
      · obtain ⟨st', h', rfl⟩ := List.mem_map.mp hst
        exact ⟨st', .inr (.inl h'), strictStep_const syms st', fun _ => strictStep_mentions⟩
    · exact ⟨st, .inr (.inr hst), rfl, fun _ => Iff.rfl⟩
  have hsts : ∀ st ∈ sts, Introduces st := fun st hst =>
    introduces_of_stepsFreshB (h.fresh hty (fun st h => hb st (.inr h)) ho) st
      ((orderSteps_spec sts).1.mem_iff.mpr hst)
  refine (withSkolems_fresh cs (fun st hst => ?_) (addDefinitions_fresh (fun st hst => ?_)
    (fun st hst => ?_) ?_ hdefs (fun a b h1 h2 he => ?_) fun l hl => ?_)).1
  · obtain ⟨st', h1, h2, -⟩ := hold st (addDefinitions_mem hst)
    rw [h2]; exact hconst st' h1
  · rcases List.mem_append.mp hst with hst | hst
    · exact hus st hst
    · obtain ⟨st', h', rfl⟩ := List.mem_map.mp hst
      exact (hsts st' h').strict hsyms
  · rcases List.mem_append.mp hst with hst | hst
    · exact hb st (.inl hst)
    · obtain ⟨st', h', rfl⟩ := List.mem_map.mp hst
      rw [strictStep_symName]
      exact hb st' (.inr h')
  · have hm : (us ++ (strictDefs sts syms).1).map symName = (us ++ sts).map symName := by
      simp [strictDefs, Function.comp_def, strictStep_symName]
    have hd := (List.pairwise_map (f := symName) (R := (· ≠ ·))).mpr hd
    rw [← hm] at hd
    exact List.pairwise_map.mp hd
  · obtain ⟨a', h3, h4, -⟩ := hold a h1
    rw [h4]
    exact hsort a' b h3 h2 ((symName_congr h4).symm.trans he)
  · obtain ⟨rank, hr⟩ := ha
    refine ⟨rank, fun st hst st' hst' s s' hs hs' hne hm => ?_⟩
    obtain ⟨o, h1, h2, h3⟩ := hold st (hl st hst)
    obtain ⟨o', h1', h2', -⟩ := hold st' (hl st' hst')
    exact hr o h1 o' h1' s s' ((symName_congr h2).symm.trans hs) ((symName_congr h2').symm.trans hs') hne
      ((h3 s').mp hm)

end Inox.Rules.Coverage.Introduced
