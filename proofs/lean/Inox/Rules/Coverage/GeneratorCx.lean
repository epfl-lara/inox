/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorBridge

@[expose] public section

/-!
# The checker reads the steps of a counterexample

The checker reads the clauses of the instance of a counterexample one after the other
(`RuleAcc.counterexample`): a clause `(= c rhs)` or `(=> g (= c rhs))` is the step of `c` when the
instance makes `c`, no rule introduces it, the source expressions don't mention it, and no earlier clause
defines it; any other clause is a fact. Whatever the order of the clauses, the steps that the checker adds
are those that `cxStepsOf` reads off their translations (`cx_steps`). Each is one of the model's steps of the
instance (`Clauses.steps`: its paths, its guarded clauses and its definitions) where the clauses are the
model's and each symbol has one defining clause, so an order of the model's steps (`genQuant_stepsOrderedBy`)
is one of the checker's (`cx_acyclic`).
-/

namespace Inox.Rules.Coverage.Gen

open Eo SmtEval Smtm Inox.Fresh Inox Inox.Extend Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops

/-! ## The steps of the translated clauses -/

/-- The step of a clause `(= c r)` or `(=> b (= c r))` of a symbol of `mk` that no earlier clause
defines. -/
def cxStepOf (mk : native_String → Bool) (acc : List (native_String × SmtTerm)) (u : SmtTerm) :
    List (native_String × SmtTerm) :=
  match u with
  | .imp _ (.eq (.UConst c _) _) | .eq (.UConst c _) _ =>
    if mk c && !(acc.any (·.1 == c)) then acc ++ [(c, u)] else acc
  | _ => acc

/-- The steps of the clauses, in their order. -/
def cxStepsOf (mk : native_String → Bool) (us : List SmtTerm) : List (native_String × SmtTerm) :=
  us.foldl (cxStepOf mk) []

/-- The clause defines the symbol `c`, guarded or not. -/
def CxDefines (u : SmtTerm) (c : native_String) : Prop :=
  (∃ b T r, u = .imp b (.eq (.UConst c T) r)) ∨ ∃ T r, u = .eq (.UConst c T) r

theorem cxStepOf_spec {mk : native_String → Bool} {acc : List (native_String × SmtTerm)} {u : SmtTerm} :
    cxStepOf mk acc u = acc ∨ ∃ c, mk c = true ∧ acc.all (·.1 != c) ∧ CxDefines u c ∧
      cxStepOf mk acc u = acc ++ [(c, u)] := by
  unfold cxStepOf
  split
  · next b c T r =>
    by_cases h : mk c && !(acc.any (·.1 == c))
    · refine .inr ⟨c, by simp_all, ?_, .inl ⟨b, T, r, rfl⟩, by simp [h]⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
      simpa using h.2
    · simp [h]
  · next c T r =>
    by_cases h : mk c && !(acc.any (·.1 == c))
    · refine .inr ⟨c, by simp_all, ?_, .inr ⟨T, r, rfl⟩, by simp [h]⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
      simpa using h.2
    · simp [h]
  · exact .inl rfl

/-- Each step is one of a symbol of `mk` by a clause that defines it, and no two are of one symbol. -/
theorem cxStepsOf_spec (mk : native_String → Bool) :
    ∀ (us : List SmtTerm) (acc : List (native_String × SmtTerm)),
      (acc.map (·.1)).Nodup → (∀ p ∈ acc, mk p.1 = true ∧ CxDefines p.2 p.1) →
      ((us.foldl (cxStepOf mk) acc).map (·.1)).Nodup ∧
        ∀ p ∈ us.foldl (cxStepOf mk) acc, mk p.1 = true ∧ CxDefines p.2 p.1 ∧ (p ∈ acc ∨ p.2 ∈ us)
  | [], acc, hn, ha => ⟨hn, fun p hp => ⟨(ha p hp).1, (ha p hp).2, .inl hp⟩⟩
  | u :: us, acc, hn, ha => by
    simp only [List.foldl_cons]
    rcases cxStepOf_spec (mk := mk) (acc := acc) (u := u) with h | ⟨c, hc, hall, hd, h⟩
    · rw [h]
      obtain ⟨h1, h2⟩ := cxStepsOf_spec mk us acc hn ha
      exact ⟨h1, fun p hp => let ⟨a, b, c⟩ := h2 p hp; ⟨a, b, c.imp id fun h => List.mem_cons_of_mem _ h⟩⟩
    · rw [h]
      have hn' : ((acc ++ [(c, u)]).map (·.1)).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hn, by simp, ?_⟩
        intro x hx y hy
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        have := List.all_eq_true.mp hall q hq
        simpa using this
      have ha' : ∀ p ∈ acc ++ [(c, u)], mk p.1 = true ∧ CxDefines p.2 p.1 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ha p hp
        · simp only [List.mem_singleton] at hp; subst hp; exact ⟨hc, hd⟩
      obtain ⟨h1, h2⟩ := cxStepsOf_spec mk us _ hn' ha'
      refine ⟨h1, fun p hp => ?_⟩
      obtain ⟨a, b, c'⟩ := h2 p hp
      refine ⟨a, b, ?_⟩
      rcases c' with c' | c'
      · rcases List.mem_append.mp c' with c' | c'
        · exact .inl c'
        · simp only [List.mem_singleton] at c'; subst c'; exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ c')

/-- The steps of `cxStepsOf` are of distinct symbols of `mk`, each by one of the clauses that defines it. -/
theorem cxStepsOf_once (mk : native_String → Bool) (us : List SmtTerm) :
    ((cxStepsOf mk us).map (·.1)).Nodup ∧
      ∀ p ∈ cxStepsOf mk us, mk p.1 = true ∧ CxDefines p.2 p.1 ∧ p.2 ∈ us := by
  obtain ⟨h1, h2⟩ := cxStepsOf_spec mk us [] (by simp) (by simp)
  exact ⟨h1, fun p hp => let ⟨a, b, c⟩ := h2 p hp; ⟨a, b, c.resolve_left (by simp)⟩⟩

/-! ## The checker's steps -/

/-- A step that the counterexample adds to `a0`: the definition of a constant that no step of `a0`
introduces, guarded or not. -/
def CxNewStep (a0 : RuleAcc) (st : Step) : Prop :=
  ∃ i T rhs, hasN a0 i = false ∧ ((∃ g, st = .defineGuarded (.UConst i T) g rhs) ∨ st = .define (.UConst i T) rhs)

theorem symName_cxNewStep {a0 : RuleAcc} {st : Step} (h : CxNewStep a0 st) :
    ∃ i, symName st = some (native_uconst_id i) ∧ constNumber st.const = some i ∧
      (view st).1 = native_uconst_id i := by
  obtain ⟨i, T, rhs, _, ⟨g, rfl⟩ | rfl⟩ := h
  · exact ⟨i, rfl, rfl, rfl⟩
  · exact ⟨i, rfl, rfl, rfl⟩

theorem hasN_append_cx {a0 a : RuleAcc} {new : List Step} (ha : a.fresh.toList = a0.fresh.toList ++ new)
    (hn : ∀ st ∈ new, CxNewStep a0 st) (i : Nat) :
    hasN a i = (hasN a0 i || (new.map view).any (·.1 == native_uconst_id i)) := by
  unfold hasN
  rw [← Array.any_toList, ← Array.any_toList, ha, List.any_append]
  congr 1
  rw [List.any_map]
  refine any_congr_mem fun st hst => ?_
  obtain ⟨j, _, hc, hv⟩ := symName_cxNewStep (hn st hst)
  simp only [Function.comp, hc, hv]
  by_cases hij : j = i
  · subst hij; simp
  · have : native_uconst_id j ≠ native_uconst_id i := fun h => hij (uconst_name_inj h)
    simp [hij, this]

/-- The clauses of the instance whose translations define a symbol of `mk` are definitions of
constants. -/
def CxShaped (mk : native_String → Bool) (t : Term) : Prop :=
  (∀ b d T r, __eo_to_smt t = .imp b (.eq (.UConst d T) r) → mk d = true →
    ∃ g i T' rhs, t = Extend.mkImp g (Extend.mkEq (.UConst i T') rhs)) ∧
  (∀ d T r, __eo_to_smt t = .eq (.UConst d T) r → mk d = true →
    ∃ i T' rhs, t = Extend.mkEq (.UConst i T') rhs)

theorem freshStep_define {t : Term} {st : Step} (h : freshStep "Define" t = .ok st) :
    (∃ g c rhs, t = Extend.mkImp g (Extend.mkEq c rhs) ∧ st = .defineGuarded c g rhs) ∨
      ∃ c rhs, t = Extend.mkEq c rhs ∧ st = .define c rhs := by
  unfold freshStep at h
  split at h <;> first
    | (cases h; exact .inl ⟨_, _, _, rfl, rfl⟩)
    | (cases h; exact .inr ⟨_, _, rfl, rfl⟩)
    | (cases h; simp_all)
    | cases h

/-- Where the checker makes no step of a clause, `cxStepOf` reads none off its translation. -/
theorem cxStepOf_none {mk : native_String → Bool} {acc : List (native_String × SmtTerm)} {t : Term}
    (hshape : CxShaped mk t)
    (hno : ∀ i T, (∃ g rhs, t = Extend.mkImp g (Extend.mkEq (.UConst i T) rhs)) →
      False)
    (hno' : ∀ i T, (∃ rhs, t = Extend.mkEq (.UConst i T) rhs) → False) :
    cxStepOf mk acc (__eo_to_smt t) = acc := by
  unfold cxStepOf
  split
  · next b d T r heq =>
    cases hm : mk d
    · simp
    · obtain ⟨g, i, T', rhs, rfl⟩ := hshape.1 _ _ _ _ heq hm
      exact (hno i T' ⟨g, rhs, rfl⟩).elim
  · next d T r heq =>
    cases hm : mk d
    · simp
    · obtain ⟨i, T', rhs, rfl⟩ := hshape.2 _ _ _ heq hm
      exact (hno' i T' ⟨rhs, rfl⟩).elim
  · rfl

set_option linter.unusedSimpArgs false in
/-- **One clause of a counterexample**: the checker adds the step that `cxStepOf` reads off its
translation. -/
theorem cx_one {E : RuleEnv} {r : Nat} {mk : native_String → Bool} {a0 a : RuleAcc} {new : List Step}
    {t : Term}
    (hmk : ∀ i, mk (native_uconst_id i) =
      (!E.defined.contains i && !E.free.contains i && (E.made.getD r {}).contains i && !hasN a0 i))
    (hshape : CxShaped mk t)
    (ha : a.fresh.toList = a0.fresh.toList ++ new) (hn : ∀ st ∈ new, CxNewStep a0 st) :
    ∃ new', (a.counterexample E r t).fresh.toList = a0.fresh.toList ++ new' ∧
      new'.map view = cxStepOf mk (new.map view) (__eo_to_smt t) ∧ ∀ st ∈ new', CxNewStep a0 st := by
  -- the clause defines the constant `i` by the step `st`
  have key : ∀ (i : Nat) (T : Term) (st : Step), st.const = .UConst i T →
      (hasN a0 i = false → CxNewStep a0 st) → view st = (native_uconst_id i, __eo_to_smt t) →
      cxStepOf mk (new.map view) (__eo_to_smt t) =
        (if mk (native_uconst_id i) && !((new.map view).any (·.1 == native_uconst_id i)) then
          new.map view ++ [(native_uconst_id i, __eo_to_smt t)] else new.map view) →
      ∃ new', (if (E.defined.contains i || E.free.contains i || a.has st.const ||
          !(E.made.getD r {}).contains i) = true then a.fact t else a.step st).fresh.toList =
          a0.fresh.toList ++ new' ∧
        new'.map view = cxStepOf mk (new.map view) (__eo_to_smt t) ∧ ∀ st ∈ new', CxNewStep a0 st := by
    intro i T st hc hnew hv hst
    have hhas : a.has st.const = hasN a i := by rw [hc]; rfl
    rw [hst, hhas, hasN_append_cx ha hn, hmk]
    cases h1 : E.defined.contains i <;> cases h2 : E.free.contains i <;> cases h3 : (E.made.getD r {}).contains i <;>
      cases h4 : hasN a0 i <;> cases h5 : (new.map view).any (·.1 == native_uconst_id i) <;>
      simp only [Bool.and_false, Bool.and_true, Bool.false_and, Bool.not_true, Bool.not_false, Bool.or_true,
        Bool.or_false, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        RuleAcc.fact] <;>
      first
        | exact ⟨new, ha, rfl, hn⟩
        | refine ⟨new ++ [st], ?_, ?_, ?_⟩
          · simp [RuleAcc.step, ha]
          · simp only [List.map_append, List.map_cons, List.map_nil, hv]
          · intro st' hst'
            rcases List.mem_append.mp hst' with hst' | hst'
            · exact hn st' hst'
            · rw [List.mem_singleton.mp hst']; exact hnew h4
  unfold RuleAcc.counterexample
  split
  · next st hfs =>
    split
    · next i hi =>
      rcases freshStep_define hfs with ⟨g, c, rhs, rfl, rfl⟩ | ⟨c, rhs, rfl, rfl⟩
      · cases c <;> simp only [Step.const, constNumber, reduceCtorEq] at hi
        cases hi
        rename_i T
        refine key i T _ rfl (fun h4 => ⟨i, T, rhs, h4, .inl ⟨g, rfl⟩⟩) rfl ?_
        rfl
      · cases c <;> simp only [Step.const, constNumber, reduceCtorEq] at hi
        cases hi
        rename_i T
        refine key i T _ rfl (fun h4 => ⟨i, T, rhs, h4, .inr rfl⟩) rfl ?_
        rfl
    · next hi =>
      refine ⟨new, ha, ?_, hn⟩
      refine (cxStepOf_none hshape (fun i T ⟨g, rhs, he⟩ => ?_) (fun i T ⟨rhs, he⟩ => ?_)).symm
      · subst he; simp [freshStep, Extend.mkImp, Extend.mkEq] at hfs; subst hfs; simp [Step.const, constNumber] at hi
      · subst he; simp [freshStep, Extend.mkImp, Extend.mkEq] at hfs; subst hfs; simp [Step.const, constNumber] at hi
  · next e hfs =>
    refine ⟨new, ha, ?_, hn⟩
    refine (cxStepOf_none hshape (fun i T ⟨g, rhs, he⟩ => ?_) (fun i T ⟨rhs, he⟩ => ?_)).symm
    · subst he; simp [freshStep, Extend.mkImp, Extend.mkEq] at hfs
    · subst he; simp [freshStep, Extend.mkImp, Extend.mkEq] at hfs

/-- **The steps of the clauses of a counterexample**, in any order: the checker adds the steps that
`cxStepsOf` reads off the translations. -/
theorem cx_foldl {E : RuleEnv} {r : Nat} {mk : native_String → Bool} {a0 : RuleAcc}
    (hmk : ∀ i, mk (native_uconst_id i) =
      (!E.defined.contains i && !E.free.contains i && (E.made.getD r {}).contains i && !hasN a0 i)) :
    ∀ (ts : List Term), (∀ t ∈ ts, CxShaped mk t) →
    ∀ (a : RuleAcc) (new : List Step), a.fresh.toList = a0.fresh.toList ++ new → (∀ st ∈ new, CxNewStep a0 st) →
    ∃ new', (ts.foldl (RuleAcc.counterexample E r) a).fresh.toList = a0.fresh.toList ++ new' ∧
      new'.map view = (ts.map __eo_to_smt).foldl (cxStepOf mk) (new.map view) ∧ ∀ st ∈ new', CxNewStep a0 st
  | [], _, _, new, ha, hn => ⟨new, ha, rfl, hn⟩
  | t :: ts, hs, a, new, ha, hn => by
    obtain ⟨n1, h1, h2, h3⟩ := cx_one hmk (hs t (List.mem_cons_self ..)) ha hn
    obtain ⟨n2, h4, h5, h6⟩ := cx_foldl hmk ts (fun t ht => hs t (List.mem_cons_of_mem _ ht)) _ n1 h1 h3
    refine ⟨n2, h4, ?_, h6⟩
    rw [h5, h2]
    rfl

/-- **The steps of a counterexample**, from `a0`: those of `cxStepsOf`, each of a constant that `a0` has
no step of. -/
theorem cx_steps {E : RuleEnv} {r : Nat} {mk : native_String → Bool} {a0 : RuleAcc} {ts : List Term}
    (hmk : ∀ i, mk (native_uconst_id i) =
      (!E.defined.contains i && !E.free.contains i && (E.made.getD r {}).contains i && !hasN a0 i))
    (hs : ∀ t ∈ ts, CxShaped mk t) :
    ∃ new, (ts.foldl (RuleAcc.counterexample E r) a0).fresh.toList = a0.fresh.toList ++ new ∧
      new.map view = cxStepsOf mk (ts.map __eo_to_smt) ∧ ∀ st ∈ new, CxNewStep a0 st := by
  obtain ⟨new, h1, h2, h3⟩ := cx_foldl hmk ts hs a0 [] (by simp) (by simp)
  exact ⟨new, h1, h2, h3⟩

theorem mentions_view_cx {a0 : RuleAcc} {st : Step} (h : CxNewStep a0 st) (s : native_String) :
    Mentions st s ↔ Occurs s (view st).2 := by
  obtain ⟨i, T, rhs, _, ⟨g, rfl⟩ | rfl⟩ := h
  · simp [Mentions, Occurs, view, Step.clauses]
  · simp [Mentions, Occurs, view, Step.clauses]

/-- **An order of the steps that the checker reads off the clauses orders its steps.** -/
theorem cx_acyclic {a0 : RuleAcc} {mk : native_String → Bool} {us : List SmtTerm} {new : List Step}
    {rank : native_String → Nat} (hv : new.map view = cxStepsOf mk us) (hn : ∀ st ∈ new, CxNewStep a0 st)
    (ho : OrderedBy rank mk (cxStepsOf mk us)) : Acyclic new := by
  refine ⟨rank, fun st hst st' hst' s s' hs hs' hne hm => ?_⟩
  have hmem : ∀ x ∈ new, view x ∈ cxStepsOf mk us := fun x hx => hv ▸ List.mem_map_of_mem hx
  obtain ⟨i, hi, _, hvi⟩ := symName_cxNewStep (hn st hst)
  obtain ⟨j, hj, _, hvj⟩ := symName_cxNewStep (hn st' hst')
  rw [hi] at hs; rw [hj] at hs'
  cases Option.some.inj hs; cases Option.some.inj hs'
  have hmk : mk (view st').1 = true := ((cxStepsOf_once mk us).2 _ (hmem st' hst')).1
  rw [hvj] at hmk
  have := ho _ (hmem st hst) _ hmk (by rw [hvi]; exact hne.symm) ((mentions_view_cx (hn st hst) _).mp hm)
  rwa [hvi] at this

/-! ## The checker's steps are the model's -/

/-- The symbol `c` of `mk` has a step in the clauses once one of them defines it. -/
theorem guardedSteps_any {mk : native_String → Bool} {c : native_String} (hc : mk c = true) {x : SmtTerm × SmtTerm × Tag}
    (hx : ∃ T r, x.2.1 = .eq (.UConst c T) r) :
    ∀ (gs : List (SmtTerm × SmtTerm × Tag)) (acc : List (native_String × SmtTerm)),
      (x ∈ gs ∨ acc.any (·.1 == c) = true) → (gs.foldl (addStep mk) acc).any (·.1 == c) = true
  | [], acc, h => h.resolve_left (by simp)
  | y :: gs, acc, h => by
    simp only [List.foldl_cons]
    refine guardedSteps_any hc hx gs _ ?_
    by_cases hy : y = x
    · subst hy
      obtain ⟨T, r, he⟩ := hx
      refine .inr ?_
      unfold addStep
      rw [he]
      by_cases ha : acc.any (·.1 == c) = true
      · simp [ha]
      · simp [hc, ha]
    · rcases h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hy
        · exact .inl h
      · refine .inr ?_
        unfold addStep
        split
        · split
          · simp [h]
          · exact h
        · exact h

/-- Each step of `c` is by `v`, where each clause that defines `c` is `v`. -/
theorem guardedSteps_only {mk : native_String → Bool} {c : native_String} {v : SmtTerm} :
    ∀ (gs : List (SmtTerm × SmtTerm × Tag)) (acc : List (native_String × SmtTerm)),
      (∀ q ∈ acc, q.1 = c → q.2 = v) → (∀ y ∈ gs, ∀ T r, y.2.1 = .eq (.UConst c T) r → stepTerm y = v) →
      ∀ q ∈ gs.foldl (addStep mk) acc, q.1 = c → q.2 = v
  | [], _, ha, _ => ha
  | y :: gs, acc, ha, hg => by
    simp only [List.foldl_cons]
    refine guardedSteps_only gs _ ?_ (fun y' hy' => hg y' (List.mem_cons_of_mem _ hy'))
    unfold addStep
    split
    · next d T r he =>
      split
      · intro q hq hqc
        rcases List.mem_append.mp hq with hq | hq
        · exact ha q hq hqc
        · simp only [List.mem_singleton] at hq
          subst hq
          simp only at hqc
          subst hqc
          exact hg y (List.mem_cons_self ..) T r he
      · exact ha
    · exact ha

/-- **The step of a guarded clause**: where no other clause defines its symbol otherwise. -/
theorem mem_guardedSteps {mk : native_String → Bool} {gs : List (SmtTerm × SmtTerm × Tag)} {x : SmtTerm × SmtTerm × Tag}
    {c : native_String} {T : SmtType} {r : SmtTerm} (hx : x ∈ gs) (he : x.2.1 = .eq (.UConst c T) r) (hc : mk c = true)
    (hu : ∀ y ∈ gs, ∀ T r, y.2.1 = .eq (.UConst c T) r → stepTerm y = stepTerm x) :
    (c, stepTerm x) ∈ guardedSteps mk gs := by
  have h1 := guardedSteps_any hc ⟨T, r, he⟩ gs [] (.inl hx)
  obtain ⟨q, hq, hqc⟩ := List.any_eq_true.mp h1
  have hqc : q.1 = c := by simpa using hqc
  have := guardedSteps_only gs [] (by simp) hu q hq hqc
  have hq' : q = (c, stepTerm x) := Prod.ext hqc this
  exact hq' ▸ hq

/-- The clauses define each symbol of `mk` once. -/
def CxOnce (mk : native_String → Bool) (us : List SmtTerm) : Prop :=
  ∀ u ∈ us, ∀ u' ∈ us, ∀ c, mk c = true → CxDefines u c → CxDefines u' c → u = u'

/-- The guarded clauses as the model reads them (`stepTerm`): the printed ones in their printed forms. -/
def guardedAll (c : Clauses) : List SmtTerm := c.guarded.map stepTerm

/-- **The checker's steps of a counterexample are the model's**: where the guarded clauses, the hidden
ones among them, and the rest of the printed ones define each symbol of `mk` once, and no definition is a
guarded one of a symbol of `mk`. A symbol that only a hidden clause defines, such as the literal of the
instances of a nested quantifier, has a step in the model that the checker doesn't read, which takes
nothing from the checker's steps. -/
theorem cxStepsOf_sub {mk : native_String → Bool} {c : Clauses}
    (hon : CxOnce mk (guardedAll c ++ (c.all.map (·.1))))
    (hdefs : ∀ q ∈ c.defs, ∀ b d T r, q.1 = .imp b (.eq (.UConst d T) r) → mk d = false) :
    ∀ p ∈ cxStepsOf mk (c.all.map (·.1)), p ∈ c.steps mk := by
  intro p hp
  obtain ⟨hmk, hd, hu⟩ := (cxStepsOf_once mk _).2 p hp
  have hu' : p.2 ∈ guardedAll c ++ c.all.map (·.1) := List.mem_append_right _ hu
  -- a symbol of a path: its one defining clause is the path
  by_cases hpn : p.1 ∈ c.pathNames
  · obtain ⟨⟨b, g, e, t⟩, hq', hn⟩ := List.mem_filterMap.mp hpn
    obtain ⟨T, rfl⟩ : ∃ T, b = .UConst p.1 T := by
      simp only at hn; unfold nameOf at hn; split at hn
      · next d T => cases hn; exact ⟨T, rfl⟩
      · cases hn
    have hmem : SmtTerm.eq (.UConst p.1 T) (andC [g, e]) ∈ guardedAll c ++ c.all.map (·.1) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(_, t), List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(_, g, e, t), hq', rfl⟩)), rfl⟩)
    have he := hon _ hmem _ hu' p.1 hmk (.inr ⟨T, _, rfl⟩) hd
    refine Clauses.mem_steps.mpr (.inl (List.mem_filterMap.mpr ⟨(.UConst p.1 T, g, e, t), hq', ?_⟩))
    simp only [nameOf, Option.map_some]
    exact congrArg some (Prod.ext rfl he)
  have hk : c.keeps p = true := by simpa [Clauses.keeps] using hpn
  rw [Clauses.mem_steps]
  simp only [Clauses.all, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp,
    List.mem_filter] at hu
  rcases hu with (⟨q, ⟨hq, hqh⟩, hqe⟩ | ⟨q, hq, hqe⟩) | ⟨q, hq, hqe⟩
  · -- a guarded clause
    refine .inr (.inl ⟨?_, hk⟩)
    obtain ⟨b, e, t⟩ := q
    simp only at hqe hqh hq
    rcases hd with ⟨b', T, r, hb⟩ | ⟨T, r, hb⟩
    · rw [← hqe] at hb
      cases hb
      have hst : stepTerm (b, .eq (.UConst p.1 T) r, t) = .imp b (.eq (.UConst p.1 T) r) := by
        have : hiddenTag t = false := by simpa using hqh
        simp only [stepTerm, this]; rfl
      have hp' : p = (p.1, stepTerm (b, .eq (.UConst p.1 T) r, t)) := Prod.ext rfl (by rw [hst, ← hqe])
      rw [hp']
      refine mem_guardedSteps (x := (b, .eq (.UConst p.1 T) r, t)) hq rfl hmk ?_
      intro y hy T' r' hye
      have hym : stepTerm y ∈ guardedAll c ++ c.all.map (·.1) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      rw [hst]
      exact hon _ hym _ (by rw [hqe]; exact hu') p.1 hmk (.inl ⟨_, T', r', by simp only [stepTerm]; rw [hye]⟩)
        (.inl ⟨b, T, r, rfl⟩)
    · rw [← hqe] at hb; cases hb
  · -- a path
    refine .inl ?_
    obtain ⟨b, g, e, t⟩ := q
    simp only at hqe
    rcases hd with ⟨b', T, r, hb⟩ | ⟨T, r, hb⟩
    · rw [← hqe] at hb; cases hb
    · rw [← hqe] at hb
      cases hb
      unfold pathSteps
      refine List.mem_filterMap.mpr ⟨(.UConst p.1 T, g, e, t), hq, ?_⟩
      simp only [nameOf, Option.map_some]
      exact congrArg some (Prod.ext rfl hqe)
  · -- a definition
    refine .inr (.inr ⟨?_, hk⟩)
    unfold defSteps
    refine List.mem_filterMap.mpr ⟨q, hq, ?_⟩
    rcases hd with ⟨b', T, r, hb⟩ | ⟨T, r, hb⟩
    · rw [← hqe] at hb
      exact absurd (hdefs q hq _ _ _ _ hb) (by simp [hmk])
    · rw [← hqe] at hb
      simp only [hb, hmk, ↓reduceIte]
      exact congrArg some (Prod.ext rfl (hb.symm.trans hqe))

/-- **The order of the model's steps orders the checker's.** -/
theorem OrderedBy.cx {rank : native_String → Nat} {mk : native_String → Bool} {c : Clauses}
    (ho : OrderedBy rank mk (c.steps mk))
    (hsub : ∀ p ∈ cxStepsOf mk (c.all.map (·.1)), p ∈ c.steps mk) :
    OrderedBy rank mk (cxStepsOf mk (c.all.map (·.1))) :=
  fun st hst => ho st (hsub st hst)

end Inox.Rules.Coverage.Gen
