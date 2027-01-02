/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorLevels
public import Inox.Rules.Coverage.Introduced
public import Inox.Rules.Coverage.GeneratorPrinted
public import Inox.Rules.Coverage.Loops

@[expose] public section

/-!
# The checker reads the generator's steps

The checker reads the clauses of the instances one after the other (`RuleAcc.inst`): a clause
`(=> g (= c rhs))` is the step of `c` when the instances make `c` (`RuleEnv.own`), no rule introduces
it, and no earlier clause defines it; any other clause is a fact. Whatever the order of the clauses,
the steps that the checker adds are those that `stepsOf` reads off their translations
(`inst_foldl`), which are `guardedSteps` for the guarded clauses of the model (`guardedSteps_eq`). So
each constant has one step (`inst_once`), and an order of the model's steps is one of the checker's
(`inst_acyclic`).
-/

namespace Inox.Rules.Coverage.Gen

open Eo SmtEval Smtm Inox.Fresh Inox Inox.Extend Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops

/-! ## The steps of the translated clauses -/

/-- The step of a clause `(=> b (= c r))` of a symbol of `mk` that no earlier clause defines. -/
def stepOf (mk : native_String → Bool) (acc : List (native_String × SmtTerm)) (u : SmtTerm) :
    List (native_String × SmtTerm) :=
  match u with
  | .imp _ (.eq (.UConst c _) _) => if mk c && !(acc.any (·.1 == c)) then acc ++ [(c, u)] else acc
  | _ => acc

/-- The steps of the clauses, in their order. -/
def stepsOf (mk : native_String → Bool) (us : List SmtTerm) : List (native_String × SmtTerm) :=
  us.foldl (stepOf mk) []

set_option linter.internalConstructors false in
theorem addStep_eq (mk : native_String → Bool) (acc : List (native_String × SmtTerm))
    (x : SmtTerm × SmtTerm × Tag) : addStep mk acc x = stepOf mk acc (stepTerm x) := by
  obtain ⟨b, e, t⟩ := x
  cases e with
  | eq l r => cases l <;> rfl
  | _ => rfl

/-- The steps of the guarded clauses of the model are those of their translations. -/
theorem guardedSteps_eq (mk : native_String → Bool) (gs : List (SmtTerm × SmtTerm × Tag)) :
    guardedSteps mk gs = stepsOf mk (gs.map stepTerm) := by
  unfold guardedSteps stepsOf
  generalize ([] : List (native_String × SmtTerm)) = acc
  induction gs generalizing acc with
  | nil => rfl
  | cons x gs ih => simp only [List.foldl_cons, List.map_cons, addStep_eq, ih]

theorem stepOf_spec {mk : native_String → Bool} {acc : List (native_String × SmtTerm)} {u : SmtTerm} :
    stepOf mk acc u = acc ∨ ∃ c, mk c = true ∧ acc.all (·.1 != c) ∧ stepOf mk acc u = acc ++ [(c, u)] := by
  unfold stepOf
  split
  · next c _ _ =>
    by_cases h : (mk c && !(acc.any (·.1 == c))) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
      have hany : acc.any (·.1 == c) = false := List.any_eq_false.mpr fun p hp => by simpa using h.2 p hp
      refine .inr ⟨c, h.1, List.all_eq_true.mpr fun p hp => ?_, by simp only [h.1, hany, Bool.not_false, Bool.and_self, ↓reduceIte]⟩
      have := h.2 p hp
      simpa using this
    · exact .inl (by simp only [h, Bool.false_eq_true, ↓reduceIte])
  · exact .inl rfl

/-- The steps are of symbols of `mk`, each once. -/
theorem stepsOf_once (mk : native_String → Bool) (us : List SmtTerm) :
    (stepsOf mk us).Pairwise (fun p q => p.1 ≠ q.1) ∧ ∀ p ∈ stepsOf mk us, mk p.1 = true := by
  unfold stepsOf
  suffices ∀ acc : List (native_String × SmtTerm), acc.Pairwise (fun p q => p.1 ≠ q.1) →
      (∀ p ∈ acc, mk p.1 = true) → (us.foldl (stepOf mk) acc).Pairwise (fun p q => p.1 ≠ q.1) ∧
        ∀ p ∈ us.foldl (stepOf mk) acc, mk p.1 = true from this [] (by simp) (by simp)
  induction us with
  | nil => exact fun acc h1 h2 => ⟨h1, h2⟩
  | cons u us ih =>
    intro acc h1 h2
    refine ih _ ?_ ?_ <;> rcases stepOf_spec (mk := mk) (acc := acc) (u := u) with h | ⟨c, hc, ha, h⟩ <;> rw [h]
    · exact h1
    · refine List.pairwise_append.mpr ⟨h1, by simp, fun p hp q hq => ?_⟩
      rw [List.mem_singleton.mp hq]
      simpa using List.all_eq_true.mp ha p hp
    · exact h2
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact h2 p hp
      · rw [List.mem_singleton.mp hp]; exact hc

/-- The steps of a list of clauses mention what those clauses do. -/
theorem mem_stepsOf {mk : native_String → Bool} {us : List SmtTerm} {p : native_String × SmtTerm}
    (h : p ∈ stepsOf mk us) : p.2 ∈ us := by
  unfold stepsOf at h
  suffices ∀ acc : List (native_String × SmtTerm), (∀ p ∈ acc, p.2 ∈ us) →
      ∀ p ∈ us.foldl (stepOf mk) acc, p.2 ∈ us from this [] (by simp) p h
  intro acc hacc
  have : ∀ vs : List SmtTerm, (∀ v ∈ vs, v ∈ us) → ∀ acc : List (native_String × SmtTerm),
      (∀ p ∈ acc, p.2 ∈ us) → ∀ p ∈ vs.foldl (stepOf mk) acc, p.2 ∈ us := by
    intro vs
    induction vs with
    | nil => exact fun _ _ h => h
    | cons v vs ih =>
      intro hv acc h
      refine ih (fun w hw => hv w (List.mem_cons_of_mem _ hw)) _ ?_
      rcases stepOf_spec (mk := mk) (acc := acc) (u := v) with e | ⟨c, _, _, e⟩ <;> rw [e]
      · exact h
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact h p hp
        · rw [List.mem_singleton.mp hp]; exact hv v (List.mem_cons_self ..)
  exact this us (fun _ h => h) acc hacc

/-! ## The checker's steps -/

/-- Whether a step of `a` introduces the constant of number `i`. -/
def hasN (a : RuleAcc) (i : Nat) : Bool := a.fresh.any (constNumber ·.const == some i)

/-- A step of one clause by the name of its constant and the translation of its clause. -/
def view (st : Step) : native_String × SmtTerm :=
  ((symName st).getD default, match st.clauses with
    | [t] => __eo_to_smt t
    | _ => .Boolean true)

/-- A step that the instances add to `a0`: the definition of a constant that no step of `a0` introduces. -/
def NewStep (a0 : RuleAcc) (st : Step) : Prop :=
  ∃ i T g rhs, st = .defineGuarded (.UConst i T) g rhs ∧ hasN a0 i = false

theorem tr_imp_eq (g c rhs : Term) :
    __eo_to_smt (Extend.mkImp g (Extend.mkEq c rhs)) = .imp (__eo_to_smt g) (.eq (__eo_to_smt c) (__eo_to_smt rhs)) := by
  rfl

theorem symName_newStep {a0 : RuleAcc} {st : Step} (h : NewStep a0 st) :
    ∃ i, symName st = some (native_uconst_id i) ∧ constNumber st.const = some i ∧ (view st).1 = native_uconst_id i := by
  obtain ⟨i, T, g, rhs, rfl, _⟩ := h
  exact ⟨i, rfl, rfl, rfl⟩

theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons]
    rw [h x (List.mem_cons_self ..), ih fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem hasN_append {a0 a : RuleAcc} {new : List Step} (ha : a.fresh.toList = a0.fresh.toList ++ new)
    (hn : ∀ st ∈ new, NewStep a0 st) (i : Nat) :
    hasN a i = (hasN a0 i || (new.map view).any (·.1 == native_uconst_id i)) := by
  unfold hasN
  rw [← Array.any_toList, ← Array.any_toList, ha, List.any_append]
  congr 1
  rw [List.any_map]
  refine any_congr_mem fun st hst => ?_
  obtain ⟨j, _, hc, hv⟩ := symName_newStep (hn st hst)
  simp only [Function.comp, hc, hv]
  by_cases hij : j = i
  · subst hij; simp
  · have : native_uconst_id j ≠ native_uconst_id i := fun h => hij (uconst_name_inj h)
    simp [hij, this]

set_option linter.unusedSimpArgs false in
/-- **One clause of an instance**: the checker adds the step that `stepOf` reads off its
translation, where the clauses whose translations define a symbol of `mk` are definitions of
constants. -/
theorem inst_one {E : RuleEnv} {mk : native_String → Bool} {a0 a : RuleAcc} {new : List Step} {t : Term}
    (hmk : ∀ i, mk (native_uconst_id i) = (E.own i && !E.defined.contains i && !hasN a0 i))
    (hshape : ∀ b d T r, __eo_to_smt t = .imp b (.eq (.UConst d T) r) → mk d = true →
      ∃ g i T' rhs, t = Extend.mkImp g (Extend.mkEq (.UConst i T') rhs))
    (ha : a.fresh.toList = a0.fresh.toList ++ new) (hn : ∀ st ∈ new, NewStep a0 st) :
    ∃ new', (a.inst E t).fresh.toList = a0.fresh.toList ++ new' ∧
      new'.map view = stepOf mk (new.map view) (__eo_to_smt t) ∧ ∀ st ∈ new', NewStep a0 st := by
  unfold RuleAcc.inst
  split
  · next _ g i T rhs =>
    have htr : __eo_to_smt (Extend.mkImp g (Extend.mkEq (.UConst i T) rhs)) =
        .imp (__eo_to_smt g) (.eq (.UConst (native_uconst_id i) (__eo_to_smt_type T)) (__eo_to_smt rhs)) := rfl
    have hhas : a.has (.UConst i T) = hasN a i := rfl
    have hst : stepOf mk (new.map view) (__eo_to_smt (Extend.mkImp g (Extend.mkEq (.UConst i T) rhs))) =
        if mk (native_uconst_id i) && !((new.map view).any (·.1 == native_uconst_id i)) then
          new.map view ++ [(native_uconst_id i, __eo_to_smt (Extend.mkImp g (Extend.mkEq (.UConst i T) rhs)))]
        else new.map view := by
      rw [htr]; rfl
    change ∃ new', (if (E.own i && !E.defined.contains i && !a.has (Term.UConst i T)) = true then
      a.step (Step.defineGuarded (Term.UConst i T) g rhs) else a.fact (Extend.mkImp g (Extend.mkEq (Term.UConst i T) rhs))).fresh.toList =
      a0.fresh.toList ++ new' ∧ List.map view new' = stepOf mk (List.map view new)
        (__eo_to_smt (Extend.mkImp g (Extend.mkEq (Term.UConst i T) rhs))) ∧ ∀ st ∈ new', NewStep a0 st
    rw [hst, hhas, hasN_append ha hn, hmk]
    cases h1 : E.own i <;> cases h2 : E.defined.contains i <;> cases h3 : hasN a0 i <;>
      cases h4 : (new.map view).any (·.1 == native_uconst_id i) <;>
      simp only [Bool.and_false, Bool.and_true, Bool.false_and, Bool.not_true, Bool.not_false, Bool.or_true,
        Bool.or_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, RuleAcc.fact] <;>
      first
        | exact ⟨new, ha, rfl, hn⟩
        | refine ⟨new ++ [.defineGuarded (.UConst i T) g rhs], ?_, ?_, ?_⟩
          · simp [RuleAcc.step, ha]
          · simp only [List.map_append, List.map_cons, List.map_nil]; rfl
          · intro st hst
            rcases List.mem_append.mp hst with hst | hst
            · exact hn st hst
            · rw [List.mem_singleton.mp hst]; exact ⟨i, T, g, rhs, rfl, h3⟩
  · next hne =>
    refine ⟨new, ha, ?_, hn⟩
    unfold stepOf
    split
    · next b d T r heq =>
      cases hm : mk d
      · simp
      · obtain ⟨g, i, T', rhs, rfl⟩ := hshape _ _ _ _ heq hm
        exact absurd rfl (hne g i T' rhs)
    · rfl

/-- **The steps of the clauses of the instances**, in any order: the checker adds the steps that
`stepsOf` reads off the translations. -/
theorem inst_foldl {E : RuleEnv} {mk : native_String → Bool} {a0 : RuleAcc}
    (hmk : ∀ i, mk (native_uconst_id i) = (E.own i && !E.defined.contains i && !hasN a0 i)) :
    ∀ (ts : List Term), (∀ t ∈ ts, ∀ b d T r, __eo_to_smt t = .imp b (.eq (.UConst d T) r) → mk d = true →
      ∃ g i T' rhs, t = Extend.mkImp g (Extend.mkEq (.UConst i T') rhs)) →
    ∀ (a : RuleAcc) (new : List Step), a.fresh.toList = a0.fresh.toList ++ new → (∀ st ∈ new, NewStep a0 st) →
    ∃ new', (ts.foldl (RuleAcc.inst E) a).fresh.toList = a0.fresh.toList ++ new' ∧
      new'.map view = (ts.map __eo_to_smt).foldl (stepOf mk) (new.map view) ∧ ∀ st ∈ new', NewStep a0 st
  | [], _, _, new, ha, hn => ⟨new, ha, rfl, hn⟩
  | t :: ts, hs, a, new, ha, hn => by
    obtain ⟨n1, h1, h2, h3⟩ := inst_one hmk (hs t (List.mem_cons_self ..)) ha hn
    obtain ⟨n2, h4, h5, h6⟩ := inst_foldl hmk ts (fun t ht => hs t (List.mem_cons_of_mem _ ht)) _ n1 h1 h3
    refine ⟨n2, h4, ?_, h6⟩
    rw [h5, h2]
    rfl

/-- **The steps of the instances**, from `a0`: those of `stepsOf`, each of a constant that `a0` has no
step of. -/
theorem inst_steps {E : RuleEnv} {mk : native_String → Bool} {a0 : RuleAcc} {ts : List Term}
    (hmk : ∀ i, mk (native_uconst_id i) = (E.own i && !E.defined.contains i && !hasN a0 i))
    (hs : ∀ t ∈ ts, ∀ b d T r, __eo_to_smt t = .imp b (.eq (.UConst d T) r) → mk d = true →
      ∃ g i T' rhs, t = Extend.mkImp g (Extend.mkEq (.UConst i T') rhs)) :
    ∃ new, (ts.foldl (RuleAcc.inst E) a0).fresh.toList = a0.fresh.toList ++ new ∧
      new.map view = stepsOf mk (ts.map __eo_to_smt) ∧ ∀ st ∈ new, NewStep a0 st := by
  obtain ⟨new, h1, h2, h3⟩ := inst_foldl hmk ts hs a0 [] (by simp) (by simp)
  exact ⟨new, h1, h2, h3⟩

/-- **Each constant has one step**, where the instances add steps to `a0`. -/
theorem inst_once {a0 : RuleAcc} {mk : native_String → Bool} {us : List SmtTerm} {new : List Step}
    (hv : new.map view = stepsOf mk us) (hn : ∀ st ∈ new, NewStep a0 st) :
    new.Pairwise (fun a b => symName a ≠ symName b) := by
  have h := (stepsOf_once mk us).1
  rw [← hv, List.pairwise_map] at h
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) h
  obtain ⟨i, hi, _, hvi⟩ := symName_newStep (hn a ha)
  obtain ⟨j, hj, _, hvj⟩ := symName_newStep (hn b hb)
  rw [hi, hj]
  rw [hvi, hvj] at hab
  exact fun h => hab (Option.some.inj h)

theorem mentions_view {a0 : RuleAcc} {st : Step} (h : NewStep a0 st) (s : native_String) :
    Mentions st s ↔ Occurs s (view st).2 := by
  obtain ⟨i, T, g, rhs, rfl, _⟩ := h
  simp [Mentions, Occurs, view, Step.clauses]

/-- **An order of the model's steps orders the checker's**. -/
theorem inst_acyclic {a0 : RuleAcc} {mk : native_String → Bool} {us : List SmtTerm} {new : List Step}
    {rank : native_String → Nat} (hv : new.map view = stepsOf mk us) (hn : ∀ st ∈ new, NewStep a0 st)
    (ho : OrderedBy rank mk (stepsOf mk us)) :
    ∀ st ∈ new, ∀ st' ∈ new, ∀ s s', symName st = some s → symName st' = some s' → s ≠ s' → Mentions st s' →
      rank s' < rank s := by
  intro st hst st' hst' s s' hs hs' hne hm
  have hmem : ∀ x ∈ new, view x ∈ stepsOf mk us := fun x hx => hv ▸ List.mem_map_of_mem hx
  obtain ⟨i, hi, _, hvi⟩ := symName_newStep (hn st hst)
  obtain ⟨j, hj, _, hvj⟩ := symName_newStep (hn st' hst')
  rw [hi] at hs; rw [hj] at hs'
  cases Option.some.inj hs; cases Option.some.inj hs'
  have hmk : mk (view st').1 = true := (stepsOf_once mk us).2 _ (hmem st' hst')
  rw [hvj] at hmk
  have := ho _ (hmem st hst) _ hmk (by rw [hvi]; exact hne.symm) ((mentions_view (hn st hst) _).mp hm)
  rwa [hvi] at this

/-- The steps that the instances add have an order, where the model's have one. -/
theorem inst_acyclic' {a0 : RuleAcc} {mk : native_String → Bool} {us : List SmtTerm} {new : List Step}
    {rank : native_String → Nat} (hv : new.map view = stepsOf mk us) (hn : ∀ st ∈ new, NewStep a0 st)
    (ho : OrderedBy rank mk (stepsOf mk us)) : Acyclic new :=
  ⟨rank, fun st hst st' hst' s s' hs hs' hne hm => inst_acyclic hv hn ho st hst st' hst' s s' hs hs' hne hm⟩

/-! ## The steps of several instances -/

/-- The clause defines the symbol `c`. -/
def Defines (u : SmtTerm) (c : native_String) : Prop := ∃ b T r, u = .imp b (.eq (.UConst c T) r)

theorem stepOf_acc {m : native_String → Bool} {u : SmtTerm} {acc acc' : List (native_String × SmtTerm)}
    (h : ∀ c, Defines u c → m c = true → ∀ p ∈ acc, p.1 ≠ c) :
    stepOf m (acc ++ acc') u = acc ++ stepOf m acc' u := by
  unfold stepOf
  split
  · next b c T r =>
    cases hm : m c
    · simp
    · have hn : acc.any (·.1 == c) = false :=
        List.any_eq_false.mpr fun p hp => by simpa using h c ⟨b, T, r, rfl⟩ hm p hp
      rw [List.any_append, hn, Bool.false_or]
      split <;> simp
  · rfl

theorem foldl_stepOf_acc {m : native_String → Bool} : ∀ (us : List SmtTerm) (acc acc' : List (native_String × SmtTerm)),
    (∀ u ∈ us, ∀ c, Defines u c → m c = true → ∀ p ∈ acc, p.1 ≠ c) →
    us.foldl (stepOf m) (acc ++ acc') = acc ++ us.foldl (stepOf m) acc'
  | [], _, _, _ => rfl
  | u :: us, acc, acc', h => by
    simp only [List.foldl_cons]
    rw [stepOf_acc (h u (List.mem_cons_self ..))]
    exact foldl_stepOf_acc us acc _ fun v hv => h v (List.mem_cons_of_mem _ hv)

/-- The steps of clauses one after the other, where those after define no symbol of the steps of those
before. -/
theorem stepsOf_append {m : native_String → Bool} {us vs : List SmtTerm}
    (h : ∀ v ∈ vs, ∀ c, Defines v c → m c = true → ∀ p ∈ stepsOf m us, p.1 ≠ c) :
    stepsOf m (us ++ vs) = stepsOf m us ++ stepsOf m vs := by
  unfold stepsOf
  rw [List.foldl_append]
  have := foldl_stepOf_acc vs (us.foldl (stepOf m) []) [] h
  rwa [List.append_nil] at this

theorem stepOf_congr_one {m m' : native_String → Bool} {u : SmtTerm} {acc : List (native_String × SmtTerm)}
    (h : ∀ c, Defines u c → m c = m' c) : stepOf m acc u = stepOf m' acc u := by
  unfold stepOf
  split
  · next b c T r => rw [h c ⟨b, T, r, rfl⟩]
  · rfl

/-- The steps depend on the symbols only where the clauses define them. -/
theorem stepsOf_congr {m m' : native_String → Bool} {us : List SmtTerm}
    (h : ∀ u ∈ us, ∀ c, Defines u c → m c = m' c) : stepsOf m us = stepsOf m' us := by
  unfold stepsOf
  generalize ([] : List (native_String × SmtTerm)) = acc
  induction us generalizing acc with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons]
    rw [ih (fun v hv => h v (List.mem_cons_of_mem _ hv)), stepOf_congr_one (h u (List.mem_cons_self ..))]

/-- What each instance is to the others: each makes its own symbols and defines none of the others', and
the steps of one mention none of the symbols that the instances after it make. -/
def Apart2 (x y : List SmtTerm × (native_String → Bool)) : Prop :=
  (∀ d, x.2 d = true → y.2 d = false) ∧ (∀ u ∈ y.1, ∀ c, Defines u c → x.2 c = false) ∧
    (∀ u ∈ x.1, ∀ c, Defines u c → y.2 c = false) ∧ ∀ p ∈ stepsOf x.2 x.1, ∀ d, y.2 d = true → ¬ Occurs d p.2

/-- The instances make the symbol. -/
def anyMk (L : List (List SmtTerm × (native_String → Bool))) (d : native_String) : Bool := L.any (·.2 d)

/-- **The steps of instances one after the other have an order**, where those of each have one. -/
theorem orderedBy_join : ∀ L : List (List SmtTerm × (native_String → Bool)),
    (∀ x ∈ L, ∃ rank B, (∀ d, x.2 d = true → rank d < B) ∧ OrderedBy rank x.2 (stepsOf x.2 x.1)) →
    L.Pairwise Apart2 → ∃ rank, OrderedBy rank (anyMk L) (stepsOf (anyMk L) (L.flatMap (·.1)))
  | [], _, _ => ⟨fun _ => 0, fun st h => by simp [stepsOf] at h⟩
  | x :: L, hx, hp => by
    obtain ⟨hxL, hL⟩ := List.pairwise_cons.mp hp
    obtain ⟨r2, h2⟩ := orderedBy_join L (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hL
    obtain ⟨r1, B, hB, h1⟩ := hx x (List.mem_cons_self ..)
    have hM : anyMk (x :: L) = fun d => x.2 d || anyMk L d := by
      funext d; simp [anyMk]
    have hnot : ∀ d, x.2 d = true → anyMk L d = false := fun d hd => by
      simp only [anyMk, List.any_eq_false, Bool.not_eq_true]
      exact fun y hy => (hxL y hy).1 d hd
    have hdefL : ∀ v ∈ L.flatMap (·.1), ∀ c, Defines v c → x.2 c = false := by
      intro v hv c hc
      obtain ⟨y, hy, hvy⟩ := List.mem_flatMap.mp hv
      exact (hxL y hy).2.1 v hvy c hc
    have hdefx : ∀ u ∈ x.1, ∀ c, Defines u c → anyMk L c = false := by
      intro u hu c hc
      simp only [anyMk, List.any_eq_false, Bool.not_eq_true]
      exact fun y hy => (hxL y hy).2.2.1 u hu c hc
    have hS : stepsOf (anyMk (x :: L)) ((x :: L).flatMap (·.1)) = stepsOf x.2 x.1 ++ stepsOf (anyMk L) (L.flatMap (·.1)) := by
      rw [List.flatMap_cons, stepsOf_append, hM]
      · congr 1
        · exact stepsOf_congr fun u hu c hc => by rw [hdefx u hu c hc, Bool.or_false]
        · exact stepsOf_congr fun v hv c hc => by rw [hdefL v hv c hc, Bool.false_or]
      · intro v hv c hc _ p hp hpc
        rw [hM, stepsOf_congr (m' := x.2) fun u hu c hc => by rw [hdefx u hu c hc, Bool.or_false]] at hp
        have := (stepsOf_once x.2 x.1).2 p hp
        rw [hpc, hdefL v hv c hc] at this
        cases this
    refine ⟨fun d => if anyMk L d then B + r2 d else r1 d, ?_⟩
    rw [hS, hM]
    refine OrderedBy.append h1 h2 hnot (stepsOf_once _ _).2 (stepsOf_once _ _).2 (fun p hp d hd => ?_) hB
    simp only [anyMk, List.any_eq_true] at hd
    obtain ⟨y, hy, hyd⟩ := hd
    exact (hxL y hy).2.2.2 p hp d hyd

set_option linter.unusedSimpArgs false in
theorem stepOf_sub {m m' : native_String → Bool} (hm : ∀ d, m' d = true → m d = true)
    (acc : List (native_String × SmtTerm)) (u : SmtTerm) :
    stepOf m' (acc.filter (m' ·.1)) u = (stepOf m acc u).filter (m' ·.1) := by
  unfold stepOf
  split
  · next b c T r =>
    cases h' : m' c
    · cases m c
      · simp
      · simp only [h', Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        split <;> simp [List.filter_append, h']
    · have h := hm c h'
      by_cases hin : acc.any (·.1 == c) = true
      · have hin' : (acc.filter (m' ·.1)).any (·.1 == c) = true := by
          obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp hin
          have hpc : p.1 = c := by simpa using hpc
          exact List.any_eq_true.mpr ⟨p, List.mem_filter.mpr ⟨hp, by rw [hpc]; exact h'⟩, by simp [hpc]⟩
        simp [h, h', hin, hin']
      · have hin' : (acc.filter (m' ·.1)).any (·.1 == c) = false := by
          rw [Bool.not_eq_true] at hin
          exact List.any_eq_false.mpr fun p hp => by
            have := List.any_eq_false.mp hin p (List.mem_filter.mp hp).1
            simpa using this
        rw [Bool.not_eq_true] at hin
        simp [h, h', hin, hin', List.filter_append]
  · rfl

/-- **Fewer symbols, the same steps of them**: the steps of the symbols of `m'` among those of `m`
are those of `m` that are of `m'`. -/
theorem stepsOf_sub {m m' : native_String → Bool} (hm : ∀ d, m' d = true → m d = true) (us : List SmtTerm) :
    stepsOf m' us = (stepsOf m us).filter (m' ·.1) := by
  unfold stepsOf
  suffices ∀ acc : List (native_String × SmtTerm),
      us.foldl (stepOf m') (acc.filter (m' ·.1)) = (us.foldl (stepOf m) acc).filter (m' ·.1) from this []
  induction us with
  | nil => intro; rfl
  | cons u us ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [stepOf_sub hm, ih]

theorem OrderedBy.mono {r : native_String → Nat} {m m' : native_String → Bool} {S : List (native_String × SmtTerm)}
    (h : OrderedBy r m S) (hm : ∀ d, m' d = true → m d = true) : OrderedBy r m' S :=
  fun st hst d hd => h st hst d (hm d hd)

/-- An order of the steps of the symbols of `m` orders those of fewer symbols. -/
theorem OrderedBy.of_sub {r : native_String → Nat} {m m' : native_String → Bool} {us : List SmtTerm}
    (h : OrderedBy r m (stepsOf m us)) (hm : ∀ d, m' d = true → m d = true) : OrderedBy r m' (stepsOf m' us) := by
  rw [stepsOf_sub hm]
  exact fun st hst => (h.mono hm) st (List.mem_filter.mp hst).1

theorem defines_of_stepOf {m : native_String → Bool} {acc : List (native_String × SmtTerm)} {v : SmtTerm}
    {c : native_String} (e : stepOf m acc v = acc ++ [(c, v)]) : Defines v c := by
  revert e
  unfold stepOf
  split
  · next b c' T r =>
    split
    · intro e
      have := (List.append_cancel_left e)
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
      rw [← this]
      exact ⟨b, T, r, rfl⟩
    · intro e
      have := congrArg List.length e
      simp at this
  · intro e
    have := congrArg List.length e
    simp at this

theorem mem_foldl_stepOf {m : native_String → Bool} {p : native_String × SmtTerm} :
    ∀ (us : List SmtTerm) (acc : List (native_String × SmtTerm)), p ∈ acc → p ∈ us.foldl (stepOf m) acc
  | [], _, h => h
  | u :: us, acc, h => by
    refine mem_foldl_stepOf us _ ?_
    rcases stepOf_spec (mk := m) (acc := acc) (u := u) with e | ⟨c, _, _, e⟩ <;> rw [e]
    · exact h
    · exact List.mem_append_left _ h

/-- **Where a symbol has one definition, it is its step**, wherever it is. -/
theorem mem_stepsOf_of_unique {m : native_String → Bool} {us : List SmtTerm} {p : native_String × SmtTerm}
    (hp : p.2 ∈ us) (hd : Defines p.2 p.1) (hm : m p.1 = true) (hu : ∀ u ∈ us, Defines u p.1 → u = p.2) :
    p ∈ stepsOf m us := by
  unfold stepsOf
  suffices ∀ (vs : List SmtTerm) (acc : List (native_String × SmtTerm)), (∀ v ∈ vs, v ∈ us) →
      (p ∈ acc ∨ (p.2 ∈ vs ∧ ∀ q ∈ acc, q.1 ≠ p.1)) → p ∈ vs.foldl (stepOf m) acc from
    this us [] (fun _ h => h) (.inr ⟨hp, by simp⟩)
  intro vs
  induction vs with
  | nil => intro acc _ h; rcases h with h | ⟨h, _⟩; exact h; cases h
  | cons v vs ih =>
    intro acc hvs h
    have hvs' : ∀ w ∈ vs, w ∈ us := fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    rcases h with h | ⟨h, hacc⟩
    · exact mem_foldl_stepOf _ _ h
    · by_cases hv : v = p.2
      · obtain ⟨b, T, r, he⟩ := hd
        rw [List.foldl_cons]
        refine mem_foldl_stepOf _ _ ?_
        have hn : acc.any (·.1 == p.1) = false := List.any_eq_false.mpr fun q hq => by simpa using hacc q hq
        subst hv
        obtain ⟨c0, u0⟩ := p
        dsimp only at he hm hn ⊢
        subst he
        simp [stepOf, hm, hn]
      · have hp' : p.2 ∈ vs := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hv
          · exact h
        refine ih _ hvs' (.inr ⟨hp', ?_⟩)
        rcases stepOf_spec (mk := m) (acc := acc) (u := v) with e | ⟨c, _, _, e⟩ <;> rw [e]
        · exact hacc
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hacc q hq
          · rw [List.mem_singleton.mp hq]
            intro hc
            exact hv (hu _ (hvs _ (List.mem_cons_self ..)) (hc ▸ defines_of_stepOf e))

theorem defines_of_mem_stepsOf {m : native_String → Bool} {us : List SmtTerm} {p : native_String × SmtTerm}
    (h : p ∈ stepsOf m us) : Defines p.2 p.1 := by
  unfold stepsOf at h
  suffices ∀ (vs : List SmtTerm) (acc : List (native_String × SmtTerm)), (∀ q ∈ acc, Defines q.2 q.1) →
      ∀ q ∈ vs.foldl (stepOf m) acc, Defines q.2 q.1 from this us [] (by simp) p h
  intro vs
  induction vs with
  | nil => exact fun _ h => h
  | cons v vs ih =>
    intro acc hacc
    refine ih _ ?_
    unfold stepOf
    split
    · next b c T r =>
      split
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hacc q hq
        · rw [List.mem_singleton.mp hq]; exact ⟨b, T, r, rfl⟩
      · exact hacc
    · exact hacc

/-- **An order of the steps of some clauses orders those of fewer clauses**, in any order, where each
symbol has one definition. -/
theorem OrderedBy.of_members {r : native_String → Nat} {m : native_String → Bool} {us us' : List SmtTerm}
    (h : OrderedBy r m (stepsOf m us)) (hs : ∀ u ∈ us', u ∈ us)
    (hu : ∀ c, m c = true → ∀ u ∈ us, ∀ v ∈ us, Defines u c → Defines v c → u = v) :
    OrderedBy r m (stepsOf m us') := by
  intro p hp
  have hm := (stepsOf_once m us').2 p hp
  have hd := defines_of_mem_stepsOf hp
  exact h p (mem_stepsOf_of_unique (hs _ (mem_stepsOf hp)) hd hm
    fun u hu' hdu => hu _ hm u hu' _ (hs _ (mem_stepsOf hp)) hdu hd)

/-- **The steps that the checker reads off the clauses of instances one after the other have an
order** (`Acyclic`), and so levels (`Leveled.of_acyclic`), where the model's steps of each instance
have one: whatever the order of the clauses, for the constants that the checker reads as the
instances' own (`mk`), which need only be among those that the instances make. -/
theorem inst_leveled {E : RuleEnv} {a0 : RuleAcc} {L : List (List SmtTerm × (native_String → Bool))} {ts : List Term}
    {mk : native_String → Bool} (htr : ts.map __eo_to_smt = L.flatMap (·.1))
    (hmk : ∀ i, mk (native_uconst_id i) = (E.own i && !E.defined.contains i && !hasN a0 i))
    (hsub : ∀ d, mk d = true → anyMk L d = true)
    (hs : ∀ t ∈ ts, ∀ b d T r, __eo_to_smt t = .imp b (.eq (.UConst d T) r) → mk d = true →
      ∃ g i T' rhs, t = Extend.mkImp g (Extend.mkEq (.UConst i T') rhs))
    (hx : ∀ x ∈ L, ∃ rank B, (∀ d, x.2 d = true → rank d < B) ∧ OrderedBy rank x.2 (stepsOf x.2 x.1))
    (hp : L.Pairwise Apart2) :
    ∃ new, (ts.foldl (RuleAcc.inst E) a0).fresh.toList = a0.fresh.toList ++ new ∧
      (∀ st ∈ new, NewStep a0 st) ∧ new.Pairwise (fun a b => symName a ≠ symName b) ∧ Acyclic new := by
  obtain ⟨new, h1, h2, h3⟩ := inst_steps hmk hs
  rw [htr] at h2
  obtain ⟨rank, ho⟩ := orderedBy_join L hx hp
  have hac := inst_acyclic' h2 h3 (ho.of_sub hsub)
  exact ⟨new, h1, h3, inst_once h2 h3, hac⟩

/-- **The same, whatever the order of the printed clauses**, where each constant that the checker
reads as the instances' own has one definition among them (as `ownDefs` makes sure): the printed
clauses need only be among the model's. -/
theorem inst_leveled_unique {E : RuleEnv} {a0 : RuleAcc} {L : List (List SmtTerm × (native_String → Bool))}
    {ts : List Term} {mk : native_String → Bool} (htr : ∀ u ∈ ts.map __eo_to_smt, u ∈ L.flatMap (·.1))
    (hu : ∀ c, mk c = true → ∀ u ∈ L.flatMap (·.1), ∀ v ∈ L.flatMap (·.1), Defines u c → Defines v c → u = v)
    (hmk : ∀ i, mk (native_uconst_id i) = (E.own i && !E.defined.contains i && !hasN a0 i))
    (hsub : ∀ d, mk d = true → anyMk L d = true)
    (hs : ∀ t ∈ ts, ∀ b d T r, __eo_to_smt t = .imp b (.eq (.UConst d T) r) → mk d = true →
      ∃ g i T' rhs, t = Extend.mkImp g (Extend.mkEq (.UConst i T') rhs))
    (hx : ∀ x ∈ L, ∃ rank B, (∀ d, x.2 d = true → rank d < B) ∧ OrderedBy rank x.2 (stepsOf x.2 x.1))
    (hp : L.Pairwise Apart2) :
    ∃ new, (ts.foldl (RuleAcc.inst E) a0).fresh.toList = a0.fresh.toList ++ new ∧
      (∀ st ∈ new, NewStep a0 st) ∧ new.Pairwise (fun a b => symName a ≠ symName b) ∧ Acyclic new := by
  obtain ⟨new, h1, h2, h3⟩ := inst_steps hmk hs
  obtain ⟨rank, ho⟩ := orderedBy_join L hx hp
  have hac := inst_acyclic' h2 h3 ((ho.of_sub hsub).of_members htr hu)
  exact ⟨new, h1, h3, inst_once h2 h3, hac⟩

/-- The clauses that define no symbol of `m` add no step, wherever they are. -/
theorem stepsOf_filter {m : native_String → Bool} {us : List SmtTerm} (P : SmtTerm → Bool)
    (h : ∀ u ∈ us, P u = false → ∀ c, Defines u c → m c = false) : stepsOf m us = stepsOf m (us.filter P) := by
  unfold stepsOf
  generalize ([] : List (native_String × SmtTerm)) = acc
  induction us generalizing acc with
  | nil => rfl
  | cons u us ih =>
    have ih' := fun acc => ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) acc
    cases hP : P u
    · rw [List.filter_cons_of_neg (by simp [hP]), List.foldl_cons, ← ih']
      congr 1
      unfold stepOf
      split
      · next b c T r =>
        have hm := h _ (List.mem_cons_self ..) hP c ⟨b, T, r, rfl⟩
        simp [hm]
      · rfl
    · rw [List.filter_cons_of_pos hP, List.foldl_cons, List.foldl_cons, ih']

theorem OrderedBy.sub {r : native_String → Nat} {m : native_String → Bool} {S S' : List (native_String × SmtTerm)}
    (h : OrderedBy r m S) (hs : ∀ x ∈ S', x ∈ S) : OrderedBy r m S' :=
  fun st hst => h st (hs st hst)

/-- **The steps that the checker reads off the guarded clauses of one instance have an order**, those
of the symbols of no path (the checker defines the blockers of the paths by rules of their own,
`E.defined`), by the rank that the generator keeps. -/
theorem genClauses_orderedBy {X : Ctx} {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool) :
    ∃ rank B, (∀ d, X.made d = true → rank d < B) ∧ OrderedBy rank X.made
      ((stepsOf X.made ((genClauses o start e pol X.k0).1.guarded.map stepTerm)).filter (genClauses o start e pol X.k0).1.keeps) := by
  obtain ⟨ρ, B, hB, ho⟩ := (genClauses_ranked hG hX hs he pol).orderedBy
  refine ⟨ρ, B, hB, ?_⟩
  rw [← guardedSteps_eq]
  exact ho.sub fun x hx => Clauses.mem_steps.mpr (.inr (.inl (List.mem_filter.mp hx)))

/-- The same of a function body. -/
theorem genBody_orderedBy {X : Ctx} {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool) :
    ∃ rank B, (∀ d, X.made d = true → rank d < B) ∧ OrderedBy rank X.made
      ((stepsOf X.made ((genBody o start call e failing X.k0).1.guarded.map stepTerm)).filter (genBody o start call e failing X.k0).1.keeps) := by
  obtain ⟨ρ, B, hB, ho⟩ := (genBody_ranked hG hX hs hc he failing).orderedBy
  refine ⟨ρ, B, hB, ?_⟩
  rw [← guardedSteps_eq]
  exact ho.sub fun x hx => Clauses.mem_steps.mpr (.inr (.inl (List.mem_filter.mp hx)))

/-- The same of an instance of a quantifier or of a counterexample (`genQuant`), at any matcher and
blocker. -/
theorem genQuant_orderedBy {X : Ctx} {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e dom : SmtTerm} {inst : Option SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e)
    (hi : ∀ i c T, inst = some i → i = .UConst c T → X.made c = false)
    (hdk : CallsKnown X { next := X.k0 } dom) (hik : ∀ i, inst = some i → CallsKnown X { next := X.k0 } i)
    (failing : Bool) :
    ∃ rank B, (∀ d, X.made d = true → rank d < B) ∧ OrderedBy rank X.made
      ((stepsOf X.made ((genQuant o start e dom inst failing X.k0).1.guarded.map stepTerm)).filter (genQuant o start e dom inst failing X.k0).1.keeps) := by
  obtain ⟨ρ, B, hB, ho⟩ := (genQuant_ranked (dom := dom) hG hX hs he hi hdk hik failing).1.orderedBy
  refine ⟨ρ, B, hB, ?_⟩
  rw [← guardedSteps_eq]
  exact ho.sub fun x hx => Clauses.mem_steps.mpr (.inr (.inl (List.mem_filter.mp hx)))

/-- **All the steps of an instance of a quantifier or of a counterexample have an order**: the paths,
the guarded clauses and the definitions `(= c rhs)` of its symbols, the clauses that the checker reads as
steps of the instance of a counterexample (`RuleAcc.counterexample`), at any matcher and blocker. -/
theorem genQuant_stepsOrderedBy {X : Ctx} {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e dom : SmtTerm}
    {inst : Option SmtTerm} (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e)
    (hi : ∀ i c T, inst = some i → i = .UConst c T → X.made c = false)
    (hdk : CallsKnown X { next := X.k0 } dom) (hik : ∀ i, inst = some i → CallsKnown X { next := X.k0 } i)
    (failing : Bool) :
    ∃ rank B, (∀ d, X.made d = true → rank d < B) ∧
      OrderedBy rank X.made ((genQuant o start e dom inst failing X.k0).1.steps X.made) :=
  (genQuant_ranked hG hX hs he hi hdk hik failing).1.orderedBy

/-! ## The definitions of the local symbols -/

/-- A definition `(= c rhs)` of a symbol of one meaning, which is the model's: the steps that
`addDefinitions` adds. -/
def MeaningStep (mk : native_String → Bool) (c : Clauses) (st : Step) : Prop :=
  ∃ c0 rhs s T i, ∃ hi : i < c.meanings.length, st = .define c0 rhs ∧ __eo_to_smt c0 = .UConst s T ∧
    c.meanings[i] = (.UConst s T, __eo_to_smt rhs) ∧ mk s = true ∧
    ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some s → j = i

/-- **The definitions of the symbols of one meaning have an order**, the order of their first
meanings, where the meanings are ranked. -/
theorem meaningSteps_acyclic {mk : native_String → Bool} {c : Clauses} (h : MRanked mk c) {sts : List Step}
    (hs : ∀ st ∈ sts, MeaningStep mk c st) : Acyclic sts := by
  refine ⟨firstMeaning c, fun st hst st' hst' a a' ha ha' hne hm => ?_⟩
  obtain ⟨c0, rhs, s, T, i, hi, rfl, hc0, hmi, _, hu⟩ := hs st hst
  obtain ⟨c1, rhs1, s1, T1, i1, hi1, rfl, hc1, _, hmk1, _⟩ := hs st' hst'
  have e1 : a = s := by
    simp only [symName, Step.const, hc0, asConst, Option.map_some] at ha; exact (Option.some.inj ha).symm
  have e2 : a' = s1 := by
    simp only [symName, Step.const, hc1, asConst, Option.map_some] at ha'; exact (Option.some.inj ha').symm
  subst e1 e2
  obtain ⟨t, ht, hmt⟩ := hm
  simp only [Step.clauses, List.mem_singleton] at ht
  subst ht
  have htr : __eo_to_smt (Extend.mkEq c0 rhs) = .eq (__eo_to_smt c0) (__eo_to_smt rhs) := rfl
  rw [htr, hc0] at hmt
  have ho : Occurs a' c.meanings[i].2 := by
    rw [hmi]
    simp only [mentionsName, Bool.or_eq_true, beq_iff_eq] at hmt
    rcases hmt with hmt | hmt
    · exact absurd hmt hne
    · exact hmt
  exact MRanked.lt h hi (by rw [hmi]; rfl) hu hmk1 hne.symm ho

/-! ## Renaming -/

/-- **An order survives the renaming of an instance**: where the instance's symbols are renamed
by `ν` and its terms by `w`, injectively on the symbols it makes, and a renamed symbol occurs in a
renamed term only where the symbol occurs in the term. -/
theorem OrderedBy.rename {r r' : native_String → Nat} {mk mk' : native_String → Bool}
    {ν : native_String → native_String} {w : SmtTerm → SmtTerm} {S : List (native_String × SmtTerm)}
    (h : OrderedBy r mk S) (hr : ∀ d, mk d = true → r' (ν d) = r d) (hS : ∀ st ∈ S, mk st.1 = true)
    (hmk : ∀ d', mk' d' = true → ∃ d, mk d = true ∧ ν d = d')
    (ho : ∀ d t, mk d = true → Occurs (ν d) (w t) → Occurs d t) :
    OrderedBy r' mk' (S.map fun p => (ν p.1, w p.2)) := by
  intro st hst d' hd' hne ho'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hst
  obtain ⟨d, hd, rfl⟩ := hmk d' hd'
  have hne' : d ≠ p.1 := fun e => hne (by rw [e])
  have := h p hp d hd hne' (ho d p.2 hd ho')
  dsimp only
  rw [hr d hd, hr p.1 (hS p hp)]
  exact this

/-- The rank of a printed name: that of the model's symbol that it prints. -/
noncomputable def View.rank {mk : native_String → Bool} (V : View mk) (r : native_String → Nat) (d' : native_String) : Nat :=
  open Classical in if h : ∃ d, mk d = true ∧ V.name d = d' then r (Classical.choose h) else 0

theorem View.rank_name {mk : native_String → Bool} (V : View mk) (r : native_String → Nat) {d : native_String}
    (hd : mk d = true) : V.rank r (V.name d) = r d := by
  have h : ∃ d', mk d' = true ∧ V.name d' = V.name d := ⟨d, hd, rfl⟩
  unfold View.rank
  simp only [h, ↓reduceDIte]
  have hc := Classical.choose_spec h
  rw [V.inj _ _ hc.1 hd hc.2]

/-- A printed definition `(= B R)` of a symbol of one meaning: the view of that meaning. -/
def PrintedMeaningStep {mk : native_String → Bool} (V : View mk) (c : Clauses) (st : Step) : Prop :=
  ∃ B R s T i, ∃ hi : i < c.meanings.length, st = .define B R ∧ c.meanings[i].1 = .UConst s T ∧
    __eo_to_smt B = V.w (.UConst s T) ∧ __eo_to_smt R = V.w c.meanings[i].2 ∧ mk s = true ∧
    ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some s → j = i

/-- **The printed definitions of the symbols of one meaning have an order**, where the model's meanings
are ranked and the certificate prints them through a view (`PrintedAs.meanings`). -/
theorem printedMeaningSteps_acyclic {mk : native_String → Bool} {c : Clauses} (h : MRanked mk c) (V : View mk)
    {sts : List Step} (hs : ∀ st ∈ sts, PrintedMeaningStep V c st) : Acyclic sts := by
  refine ⟨V.rank (firstMeaning c), fun st hst st' hst' a a' ha ha' hne hm => ?_⟩
  obtain ⟨B, R, s, T, i, hi, rfl, hl, hB, hR, hmk, hu⟩ := hs st hst
  obtain ⟨B1, R1, s1, T1, i1, hi1, rfl, _, hB1, _, hmk1, _⟩ := hs st' hst'
  rw [V.const _ _ hmk] at hB
  rw [V.const _ _ hmk1] at hB1
  have e1 : a = V.name s := by
    simp only [symName, Step.const, hB, asConst, Option.map_some] at ha; exact (Option.some.inj ha).symm
  have e2 : a' = V.name s1 := by
    simp only [symName, Step.const, hB1, asConst, Option.map_some] at ha'; exact (Option.some.inj ha').symm
  subst e1 e2
  obtain ⟨t, ht, hmt⟩ := hm
  simp only [Step.clauses, List.mem_singleton] at ht
  subst ht
  have htr : __eo_to_smt (Extend.mkEq B R) = .eq (__eo_to_smt B) (__eo_to_smt R) := rfl
  rw [htr, hB, hR] at hmt
  have hne' : s1 ≠ s := fun e => hne (by rw [e])
  have ho : Occurs s1 c.meanings[i].2 := by
    simp only [mentionsName, Bool.or_eq_true, beq_iff_eq] at hmt
    rcases hmt with hmt | hmt
    · exact absurd hmt hne
    · exact V.occurs _ _ hmk1 hmt
  rw [V.rank_name _ hmk, V.rank_name _ hmk1]
  exact MRanked.lt h hi (by rw [hl]; rfl) hu hmk1 hne' ho

/-! ## The steps of groups one after the other -/

/-- The step is an `Enables` step of a target that starts a call: `LoopsCut` asks nothing of what it mentions. -/
def Cut (calls : Term → Bool) (st : Step) : Prop := ∃ c bs, st = .enables c bs ∧ calls c = true

/-- The steps of a group have an order, but for what the cut steps mention. -/
def CutRanked (calls : Term → Bool) (r : native_String → Nat) (G : List Step) : Prop :=
  ∀ st ∈ G, ¬ Cut calls st → ∀ st' ∈ G, ∀ s s', symName st = some s → symName st' = some s' → s ≠ s' →
    Mentions st s' → r s' < r s

/-- What a group is to a later one: its steps that aren't cut mention none of the later one's
symbols, and the two introduce different symbols. -/
def Before (calls : Term → Bool) (G H : List Step) : Prop :=
  (∀ st ∈ G, ¬ Cut calls st → ∀ st' ∈ H, ∀ s', symName st' = some s' → ¬ Mentions st s') ∧
    ∀ st ∈ G, ∀ st' ∈ H, ∀ s, symName st = some s → symName st' ≠ some s

theorem loopsCut_iff {calls : Term → Bool} {sts : List Step} :
    LoopsCut calls sts ↔ ∃ r, CutRanked calls r sts := by
  constructor
  · rintro ⟨r, h⟩
    refine ⟨r, fun st hst hc st' hst' => h st hst (fun c bs e => Bool.eq_false_iff.mpr fun hcb => hc ⟨c, bs, e, hcb⟩) st' hst'⟩
  · rintro ⟨r, h⟩
    refine ⟨r, fun st hst hc st' hst' => h st hst (fun ⟨c, bs, e, hcb⟩ => by rw [hc c bs e] at hcb; cases hcb) st' hst'⟩

/-- **Groups of steps one after the other, each with an order, have one**, where each mentions none
of the symbols of the later ones (but in the steps that are cut): the symbols of the later groups come
after those of the earlier ones. -/
theorem cutRanked_join {calls : Term → Bool} : ∀ Gs : List (List Step),
    (∀ G ∈ Gs, ∃ r B, (∀ st ∈ G, ∀ s, symName st = some s → r s < B) ∧ CutRanked calls r G) →
    Gs.Pairwise (Before calls) → ∃ r, CutRanked calls r Gs.flatten
  | [], _, _ => ⟨fun _ => 0, fun st h => by simp at h⟩
  | G :: Gs, hG, hp => by
    obtain ⟨hGs, hps⟩ := List.pairwise_cons.mp hp
    obtain ⟨r2, h2⟩ := cutRanked_join Gs (fun H hH => hG H (List.mem_cons_of_mem _ hH)) hps
    obtain ⟨r1, B, hB, h1⟩ := hG G (List.mem_cons_self ..)
    open Classical in
    let inT : native_String → Prop := fun d => ∃ st ∈ Gs.flatten, symName st = some d
    have hnot : ∀ st ∈ G, ∀ s, symName st = some s → ¬ inT s := by
      rintro st hst s hs ⟨st', hst', hs'⟩
      obtain ⟨H, hH, hst'H⟩ := List.mem_flatten.mp hst'
      exact (hGs H hH).2 st hst st' hst'H s hs hs'
    refine ⟨fun d => if inT d then B + r2 d else r1 d, fun st hst hc st' hst' s s' hs hs' hne hm => ?_⟩
    rw [List.flatten_cons] at hst hst'
    rcases List.mem_append.mp hst with hst | hst
    · rcases List.mem_append.mp hst' with hst' | hst'
      · simp only [hnot st hst s hs, hnot st' hst' s' hs', ↓reduceIte]
        exact h1 st hst hc st' hst' s s' hs hs' hne hm
      · obtain ⟨H, hH, hst'H⟩ := List.mem_flatten.mp hst'
        exact absurd hm ((hGs H hH).1 st hst hc st' hst'H s' hs')
    · have hin : inT s := ⟨st, hst, hs⟩
      rcases List.mem_append.mp hst' with hst' | hst'
      · simp only [hin, hnot st' hst' s' hs', ↓reduceIte]
        exact Nat.lt_of_lt_of_le (hB st' hst' s' hs') (Nat.le_add_right _ _)
      · have hin' : inT s' := ⟨st', hst', hs'⟩
        simp only [hin, hin', ↓reduceIte]
        exact Nat.add_lt_add_left (h2 st hst hc st' hst' s s' hs hs' hne hm) _

/-- The same as `LoopsCut`. -/
theorem loopsCut_join {calls : Term → Bool} (Gs : List (List Step))
    (hG : ∀ G ∈ Gs, ∃ r B, (∀ st ∈ G, ∀ s, symName st = some s → r s < B) ∧ CutRanked calls r G)
    (hp : Gs.Pairwise (Before calls)) : LoopsCut calls Gs.flatten :=
  loopsCut_iff.mpr (cutRanked_join Gs hG hp)

/-- **Printed steps with the model's order**: where each printed step is of the name of a symbol
`s` of the model, and mentions other names only through the view of a term `u` of the model whose
symbols come before `s`, the printed steps have an order, the model's through the view. It covers
the guarded steps, the definitions of the paths and those of the meanings alike. -/
theorem views_ranked {mk : native_String → Bool} (V : View mk) (r : native_String → Nat) {sts : List Step}
    (h : ∀ st ∈ sts, ∃ s u, mk s = true ∧ symName st = some (V.name s) ∧
      (∀ a, Mentions st a → a = V.name s ∨ mentionsName a (V.w u) = true) ∧
      ∀ d, mk d = true → d ≠ s → Occurs d u → r d < r s) :
    ∀ st ∈ sts, ∀ st' ∈ sts, ∀ s s', symName st = some s → symName st' = some s' → s ≠ s' → Mentions st s' →
      V.rank r s' < V.rank r s := by
  intro st hst st' hst' a a' ha ha' hne hm
  obtain ⟨s, u, hs, hn, hment, hord⟩ := h st hst
  obtain ⟨s1, _, hs1, hn1, _, _⟩ := h st' hst'
  rw [hn] at ha; rw [hn1] at ha'
  cases Option.some.inj ha; cases Option.some.inj ha'
  rcases hment _ hm with e | ho
  · exact absurd e.symm hne
  · rw [V.rank_name _ hs, V.rank_name _ hs1]
    exact hord s1 hs1 (fun e => hne (by rw [e])) (V.occurs _ _ hs1 ho)

theorem acyclic_of_views {mk : native_String → Bool} (V : View mk) (r : native_String → Nat) {sts : List Step}
    (h : ∀ st ∈ sts, ∃ s u, mk s = true ∧ symName st = some (V.name s) ∧
      (∀ a, Mentions st a → a = V.name s ∨ mentionsName a (V.w u) = true) ∧
      ∀ d, mk d = true → d ≠ s → Occurs d u → r d < r s) : Acyclic sts :=
  ⟨V.rank r, views_ranked V r h⟩

/-- A printed step of an instance: a step of the model (a guarded one or the definition of a path)
whose clause is the view of the model's, or the definition of a symbol of one meaning. -/
def PrintedStep {mk : native_String → Bool} (V : View mk) (c : Clauses) (st : Step) : Prop :=
  (∃ p ∈ c.steps mk, mk p.1 = true ∧ symName st = some (V.name p.1) ∧
    ∃ t, st.clauses = [t] ∧ __eo_to_smt t = V.w p.2) ∨ PrintedMeaningStep V c st

theorem firstMeaning_le (c : Clauses) (d : native_String) : firstMeaning c d ≤ c.meanings.length :=
  List.findIdx_le_length

/-- **The printed steps of an instance have an order** (the model's order of first meanings, through
the view), bounded, where its steps and its meanings are ranked. -/
theorem instance_cutRanked {mk : native_String → Bool} {c : Clauses} (hr : Ranked mk c) (_hm : MRanked mk c)
    (V : View mk) {sts : List Step} (hs : ∀ st ∈ sts, PrintedStep V c st) (calls : Term → Bool) :
    ∃ r B, (∀ st ∈ sts, ∀ s, symName st = some s → r s < B) ∧ CutRanked calls r sts := by
  obtain ⟨ρ, B, hρ⟩ := hr
  have hac := views_ranked V ρ (sts := sts) fun st hst => by
    rcases hs st hst with ⟨p, hp, hmk, hn, t, ht, htr⟩ | ⟨B, R, s, T, i, hi, rfl, hl, hB, hR, hmk, hu⟩
    · refine ⟨p.1, p.2, hmk, hn, fun a ⟨t', ht', hma⟩ => .inr ?_, fun d hd hne ho => hρ.steps p hp rfl d hd hne ho⟩
      rw [ht, List.mem_singleton] at ht'
      rw [ht', htr] at hma
      exact hma
    · refine ⟨s, c.meanings[i].2, hmk, ?_, fun a ⟨t', ht', hma⟩ => ?_, fun d hd hne ho =>
        hρ.unique hi (by rw [hl]; rfl) hu hd hne ho⟩
      · rw [V.const _ _ hmk] at hB
        simp only [symName, Step.const, hB, asConst, Option.map_some]
      · simp only [Step.clauses, List.mem_singleton] at ht'
        subst ht'
        have htr : __eo_to_smt (Extend.mkEq B R) = .eq (__eo_to_smt B) (__eo_to_smt R) := rfl
        rw [htr, hB, V.const _ _ hmk, hR] at hma
        simp only [mentionsName, Bool.or_eq_true, beq_iff_eq] at hma
        exact hma.imp_left Eq.symm
  refine ⟨V.rank ρ, B + 1, fun _ _ d _ => Nat.lt_succ_of_le ?_,
    fun st hst _ st' hst' => hac st hst st' hst'⟩
  unfold View.rank
  split
  · exact hρ.le _
  · exact Nat.zero_le _

/-! ## All the steps -/

/-- The kinds of groups: those of an instance, printed from the model, and the others, with an order
of their own. -/
def GroupOk (calls : Term → Bool) (G : List Step) : Prop :=
  (∃ (mk : native_String → Bool) (c : Clauses) (V : View mk), Ranked mk c ∧ MRanked mk c ∧
    ∀ st ∈ G, PrintedStep V c st) ∨
  ∃ r B, (∀ st ∈ G, ∀ s, symName st = some s → r s < B) ∧ CutRanked calls r G

/-- **The steps have an order but for the cut ones** (`LoopsCut`, and so levels once the loops are
cut, `Leveled.of_loopsCut`), where they are in groups one after the other, each an instance printed
from the model or with an order of its own. -/
theorem loopsCut_of_groups {calls : Term → Bool} {sts : List Step} (Gs : List (List Step))
    (hcover : ∀ st ∈ sts, ∃ G ∈ Gs, st ∈ G) (hG : ∀ G ∈ Gs, GroupOk calls G) (hp : Gs.Pairwise (Before calls)) :
    LoopsCut calls sts := by
  refine (loopsCut_join Gs (fun G hG' => ?_) hp).perm fun st hst => ?_
  · rcases hG G hG' with ⟨mk, c, V, hr, hm, hs⟩ | h
    · exact instance_cutRanked hr hm V hs calls
    · exact h
  · obtain ⟨G, hG', hst⟩ := hcover st hst
    exact List.mem_flatten.mpr ⟨G, hG', hst⟩

/-! ## A check of the order of the groups -/

/-- Whether the step is cut. -/
def cutB (calls : Term → Bool) : Step → Bool
  | .enables c _ => calls c
  | _ => false

theorem cutB_iff {calls : Term → Bool} {st : Step} : cutB calls st = true ↔ Cut calls st := by
  cases st <;> simp [cutB, Cut]

/-- Whether the step mentions the name `s`. -/
def mentionsB (st : Step) (s : native_String) : Bool := st.clauses.any fun t => mentionsName s (__eo_to_smt t)

theorem mentionsB_iff {st : Step} {s : native_String} : mentionsB st s = true ↔ Mentions st s := by
  simp [mentionsB, Mentions]

/-- The check that `RuleChecker` can make of the groups, in the order of their rules: no step that
isn't cut mentions a symbol of a later group, and no two groups introduce the same symbol. -/
def beforeB (calls : Term → Bool) (G H : List Step) : Bool :=
  G.all fun st => H.all fun st' => match symName st' with
    | some s' => (cutB calls st || !mentionsB st s') && symName st != some s'
    | none => true

def groupsInOrderB (calls : Term → Bool) : List (List Step) → Bool
  | [] => true
  | G :: Gs => Gs.all (beforeB calls G) && groupsInOrderB calls Gs

theorem before_of_beforeB {calls : Term → Bool} {G H : List Step} (h : beforeB calls G H = true) :
    Before calls G H := by
  refine ⟨fun st hst hc st' hst' s' hs' hm => ?_, fun st hst st' hst' s hs hs' => ?_⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp h st hst) st' hst'
    rw [hs'] at this
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this.1 with h1 | h1
    · exact hc (cutB_iff.mp h1)
    · rw [mentionsB_iff.mpr hm] at h1; cases h1
  · have := List.all_eq_true.mp (List.all_eq_true.mp h st hst) st' hst'
    rw [hs'] at this
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this.2 hs

/-- **The check of the order of the groups gives what `loopsCut_of_groups` asks.** -/
theorem pairwise_of_groupsInOrderB {calls : Term → Bool} :
    ∀ {Gs : List (List Step)}, groupsInOrderB calls Gs = true → Gs.Pairwise (Before calls)
  | [], _ => .nil
  | G :: Gs, h => by
    simp only [groupsInOrderB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun H hH => before_of_beforeB (h.1 H hH)) (pairwise_of_groupsInOrderB h.2)

/-- **A step alone is a group with an order**: the steps outside the model (the `Enables` steps of
targets that start no call, `Typed`, `Dispatched`, `SameLambda`, the counterexamples) can each be a
group of their own, where the check of the order of the groups (`groupsInOrderB`) places them. -/
theorem groupOk_single (calls : Term → Bool) (st : Step) : GroupOk calls [st] := by
  refine .inr ⟨fun _ => 0, 1, fun _ _ _ _ => Nat.zero_lt_one, fun a ha _ b hb s s' hs hs' hne _ => ?_⟩
  rw [List.mem_singleton] at ha hb
  subst ha hb
  rw [hs] at hs'
  exact absurd (Option.some.inj hs') hne

/-- The steps that no instance covers as groups of one. -/
theorem loopsCut_of_instances {calls : Term → Bool} {sts : List Step} (Is : List (List Step))
    (hI : ∀ G ∈ Is, GroupOk calls G) (rest : List Step)
    (hcover : ∀ st ∈ sts, (∃ G ∈ Is, st ∈ G) ∨ st ∈ rest) (Gs : List (List Step))
    (hGs : ∀ G ∈ Gs, G ∈ Is ∨ ∃ st ∈ rest, G = [st])
    (hall : (∀ G ∈ Is, G ∈ Gs) ∧ ∀ st ∈ rest, [st] ∈ Gs)
    (hord : groupsInOrderB calls Gs = true) : LoopsCut calls sts := by
  refine loopsCut_of_groups Gs (fun st hst => ?_) (fun G hG => ?_) (pairwise_of_groupsInOrderB hord)
  · rcases hcover st hst with ⟨G, hG, h⟩ | h
    · exact ⟨G, hall.1 G hG, h⟩
    · exact ⟨[st], hall.2 st h, List.mem_singleton_self _⟩
  · rcases hGs G hG with h | ⟨st, _, rfl⟩
    · exact hI G h
    · exact groupOk_single calls st

end Inox.Rules.Coverage.Gen
