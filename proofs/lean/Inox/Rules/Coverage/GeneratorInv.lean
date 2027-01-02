/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorPaths
public import Inox.RuleSteps

@[expose] public section

/-!
# The symbols of the generator's steps have levels: the invariant

The checker reads the clauses of an instance as steps (`RuleAcc.inst`): a clause `(=> g (= c rhs))`
is the step of `c` when the instance made `c` and no earlier clause defines it, and a path
definition `(= b (and g c))` is the step of `b` (a `Define` rule). The rank of a symbol is when the
generator stores its meaning: after all its definitions, those of its path and of its value.

**The first-order core of the generator ranks its steps** (`genClauses_ranked`): the step of a
symbol mentions the other symbols that the instance makes only if their meaning is stored first.
So the steps of one instance have an order (`Acyclic`); the symbols that they mention but the
instance doesn't make are those of its start and of its expression.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

/-! ## The steps of the clauses -/

/-- The name of a constant. -/
def nameOf : SmtTerm → Option native_String
  | .UConst s _ => some s
  | _ => none

/-- What the checker reads of a guarded clause `(g, e, t)`: the clause `(=> g e)`, printed, or, of a
hidden tag (`hiddenTag`), the equation `e` of a meaning, which the checker adds as a step of its own
(`addDefinitions`) and which reads no guard: `(=> true e)`. -/
def stepTerm (x : SmtTerm × SmtTerm × Tag) : SmtTerm := .imp (if hiddenTag x.2.2 then .Boolean true else x.1) x.2.1

/-- The clause `(=> g e)` of `guarded` as the checker reads the clauses of an instance
(`RuleAcc.inst`): the step of its constant `c` when `e` is `(= c rhs)`, the instance made `c`
(`mk`), and no earlier clause defines it. -/
def addStep (mk : native_String → Bool) (acc : List (native_String × SmtTerm))
    (x : SmtTerm × SmtTerm × Tag) : List (native_String × SmtTerm) :=
  match x.2.1 with
  | .eq (.UConst c _) _ => if mk c && !(acc.any (·.1 == c)) then acc ++ [(c, stepTerm x)] else acc
  | _ => acc

/-- The steps of the clauses of `guarded`. -/
def guardedSteps (mk : native_String → Bool) (gs : List (SmtTerm × SmtTerm × Tag)) :
    List (native_String × SmtTerm) :=
  gs.foldl (addStep mk) []

/-- The steps of the paths: `(= b (and g c))` for each. -/
def pathSteps (ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)) : List (native_String × SmtTerm) :=
  ps.filterMap fun q => (nameOf q.1).map fun n => (n, .eq q.1 (andC [q.2.1, q.2.2.1]))

/-- The steps of the definitions `(= c rhs)` of symbols of `mk` among `defs`, which the checker reads
as steps of the instances of counterexamples (`RuleAcc.counterexample`). -/
def defSteps (mk : native_String → Bool) (ds : List (SmtTerm × Tag)) : List (native_String × SmtTerm) :=
  ds.filterMap fun x => match x.1 with
    | .eq (.UConst c _) _ => if mk c then some (c, x.1) else none
    | _ => none

/-- The symbols that the paths define: the blockers of the paths. -/
def Clauses.pathNames (c : Clauses) : List native_String := c.paths.filterMap fun q => nameOf q.1

/-- A step of a guarded clause or of a definition that the checker reads: of no symbol that a path
defines (`RuleAcc.inst` skips the symbols of `E.defined`, and the blockers of the paths are defined by
rules of their own). -/
def Clauses.keeps (c : Clauses) (st : native_String × SmtTerm) : Bool := !(c.pathNames.contains st.1)

/-- The steps of the clauses, by the symbol that each defines. -/
def Clauses.steps (mk : native_String → Bool) (c : Clauses) : List (native_String × SmtTerm) :=
  pathSteps c.paths ++ (guardedSteps mk c.guarded).filter c.keeps ++ (defSteps mk c.defs).filter c.keeps

theorem Clauses.mem_steps {mk : native_String → Bool} {c : Clauses} {st : native_String × SmtTerm} :
    st ∈ c.steps mk ↔ st ∈ pathSteps c.paths ∨ (st ∈ guardedSteps mk c.guarded ∧ c.keeps st = true) ∨
      (st ∈ defSteps mk c.defs ∧ c.keeps st = true) := by
  simp only [Clauses.steps, List.mem_append, List.mem_filter, or_assoc]

theorem Clauses.keeps_of_sub {c c' : Clauses} (h : ∀ d ∈ c.pathNames, d ∈ c'.pathNames)
    {st : native_String × SmtTerm} (hk : c'.keeps st = true) : c.keeps st = true := by
  have h2 : st.1 ∉ c'.pathNames := by simpa [Clauses.keeps] using hk
  simpa [Clauses.keeps] using fun h' => h2 (h _ h')

theorem Clauses.keeps_congr {c c' : Clauses} (h : c'.paths = c.paths) : c'.keeps = c.keeps := by
  unfold Clauses.keeps Clauses.pathNames; rw [h]

/-- The symbols that the guarded clauses define. -/
def Clauses.lhs (mk : native_String → Bool) (c : Clauses) : List native_String :=
  (guardedSteps mk c.guarded).map (·.1)

/-- The symbols whose meaning is stored, in order: their ranks. -/
def Clauses.closed (c : Clauses) : List native_String := c.meanings.filterMap fun m => nameOf m.1

/-- The name `d` occurs in the term, also under binders (`mentionsName`, as `Mentions` reads the steps). -/
def Occurs (d : native_String) (t : SmtTerm) : Prop := mentionsName d t = true

/-- The symbols whose meaning is stored among the first `i` meanings. -/
def closedTake (c : Clauses) (i : Nat) : List native_String := (c.meanings.take i).filterMap fun m => nameOf m.1

/-- **A rank of the symbols that orders the steps**: the symbols whose meaning is stored have ranks
below `B`, the others `B`; the step of a symbol, and the first meaning stored for a symbol, mention other
symbols that the instance makes only of lower ranks. The order of the meanings is one such rank until
`mergeCalls` merges calls: the clauses of a branch then read the merged calls, whose meanings are stored
after them. -/
structure RankOk (mk hd : native_String → Bool) (c : Clauses) (ρ : native_String → Nat) (B : Nat) : Prop where
  bound : ∀ d ∈ c.closed, hd d = false → ρ d < B
  top : ∀ d, (d ∉ c.closed ∨ hd d = true) → ρ d = B
  steps : ∀ st ∈ c.steps mk, hd st.1 = false → ∀ d, mk d = true → d ≠ st.1 → Occurs d st.2 → ρ d < ρ st.1
  firsts : ∀ i (h : i < c.meanings.length) s, nameOf c.meanings[i].1 = some s → s ∉ closedTake c i → hd s = false →
    ∀ d, mk d = true → d ≠ s → Occurs d c.meanings[i].2 → ρ d < ρ s

/-- **The steps are ranked**: some rank orders the steps and the first meanings, but of the symbols
that `hd` hides, which count as of no stored meaning (the symbols of the branches that a merged call
may not read). -/
def Ranked (mk : native_String → Bool) (c : Clauses) (hd : native_String → Bool := fun _ => false) : Prop :=
  ∃ ρ B, RankOk mk hd c ρ B

/-! ## Terms -/

section
variable {P Q : SmtTerm → Prop}

theorem Free.mono (hPQ : ∀ u, Q u → P u) : ∀ {t : SmtTerm}, Free P t → Free Q t
  | _, .mk hn ha hb => .mk (fun h => hn (hPQ _ h)) (fun a h => Free.mono hPQ (ha a h)) (fun b h => Free.mono hPQ (hb b h))

theorem free_uconst {d : native_String} {T : SmtType} (h : ¬ P (.UConst d T)) : Free P (.UConst d T) :=
  .mk h (by simp [argsOf]) (by simp [bodiesOf])

theorem occurs_imp {d : native_String} {a b : SmtTerm} (h : Occurs d (.imp a b)) : Occurs d a ∨ Occurs d b := by
  simpa [Occurs, mentionsName] using h

theorem occurs_eq {d : native_String} {a b : SmtTerm} (h : Occurs d (.eq a b)) : Occurs d a ∨ Occurs d b := by
  simpa [Occurs, mentionsName] using h

theorem occurs_stepTerm {d : native_String} {x : SmtTerm × SmtTerm × Tag} (h : Occurs d (stepTerm x)) :
    Occurs d x.1 ∨ Occurs d x.2.1 := by
  unfold stepTerm at h
  rcases occurs_imp h with h | h
  · split at h
    · simp [Occurs, mentionsName] at h
    · exact .inl h
  · exact .inr h

theorem occurs_uconst {d c : native_String} {T : SmtType} (h : Occurs d (.UConst c T)) : d = c := by
  simp only [Occurs, mentionsName, beq_iff_eq] at h; exact h.symm

/-- A name that a term with arguments mentions is mentioned by one of them. -/
theorem mentionsName_args {d : native_String} {t : SmtTerm} (h0 : argsOf t ≠ []) (h : mentionsName d t = true) :
    ∃ a ∈ argsOf t, mentionsName d a = true := by
  cases t <;> simp_all [argsOf, mentionsName, or_assoc]
end

theorem mentionsName_of_mem_args {d : native_String} {t a : SmtTerm} (ha : a ∈ argsOf t)
    (h : mentionsName d a = true) : mentionsName d t = true := by
  cases t <;> simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl <;> simp [mentionsName, h]

/-- A name that a subterm that the generator reads mentions, the term mentions. -/
theorem mentionsName_of_subF {d : native_String} {u t : SmtTerm} (hu : SubF u t) (h : mentionsName d u = true) :
    mentionsName d t = true := by
  induction hu with
  | refl => exact h
  | arg ha _ ih => exact mentionsName_of_mem_args ha ih
  | @body t b hb _ ih =>
    cases t <;> simp only [bodiesOf, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; simpa [mentionsName] using ih

/-- **A name that a term mentions is mentioned by one of its leaves** (a subterm that the generator reads and that has
no arguments, such as a constant or a binder). -/
theorem leaf_of_mentionsName {d : native_String} : ∀ {t : SmtTerm}, mentionsName d t = true →
    ∃ v, SubF v t ∧ argsOf v = [] ∧ mentionsName d v = true
  | t, h => by
    by_cases h0 : argsOf t = []
    · exact ⟨t, .refl, h0, h⟩
    · obtain ⟨a, ha, h'⟩ := mentionsName_args h0 h
      have := Inox.Fresh.argsOf_lt ha
      obtain ⟨v, hv, hv0, hvn⟩ := leaf_of_mentionsName h'
      exact ⟨v, .arg ha hv, hv0, hvn⟩
termination_by t => sizeOf t

/-- **`h` is made of the parts of `t` and of the names of `D`** (`PartsOf`), and so are the names that it mentions,
also under binders: each is one that `t` mentions, or one of `D`. -/
structure MadeOf (D : native_String → Prop) (t h : SmtTerm) : Prop where
  parts : PartsOf D t h
  names : ∀ d, mentionsName d h = true → D d ∨ mentionsName d t = true

theorem idxOf_append_of_mem {l l' : List native_String} {a : native_String} (h : a ∈ l) :
    (l ++ l').idxOf a = l.idxOf a := by
  rw [List.idxOf_append]; simp [h]

theorem length_le_idxOf_append {l l' : List native_String} {a : native_String} (h : a ∉ l) :
    l.length ≤ (l ++ l').idxOf a := by
  rw [List.idxOf_append]; simp [h]

/-! ## The clauses that the generator adds -/

theorem mem_addStep {mk : native_String → Bool} {acc : List (native_String × SmtTerm)}
    {x : SmtTerm × SmtTerm × Tag} {st : native_String × SmtTerm} (h : st ∈ addStep mk acc x) :
    st ∈ acc ∨ ∃ c T rhs, x.2.1 = .eq (.UConst c T) rhs ∧ mk c = true ∧ c ∉ acc.map (·.1) ∧
      st = (c, stepTerm x) := by
  unfold addStep at h
  split at h
  · next c T rhs he =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hc
      rcases List.mem_append.mp h with h | h
      · exact .inl h
      · refine .inr ⟨c, T, rhs, he, hc.1, fun hm => ?_, List.mem_singleton.mp h⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact hc.2 q hq rfl
    · exact .inl h
  · exact .inl h

theorem addStep_sub {mk : native_String → Bool} {acc : List (native_String × SmtTerm)}
    {x : SmtTerm × SmtTerm × Tag} {st : native_String × SmtTerm} (h : st ∈ acc) : st ∈ addStep mk acc x := by
  unfold addStep
  split
  · split
    · exact List.mem_append_left _ h
    · exact h
  · exact h

theorem lhs_addStep {mk : native_String → Bool} {acc : List (native_String × SmtTerm)}
    {x : SmtTerm × SmtTerm × Tag} {c : native_String} {T : SmtType} {rhs : SmtTerm}
    (he : x.2.1 = .eq (.UConst c T) rhs) (hc : mk c = true) : c ∈ (addStep mk acc x).map (·.1) := by
  unfold addStep
  rw [he]
  dsimp only
  by_cases ha : (acc.any fun q => q.1 == c) = true
  · simp only [ha, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨q, hq, e⟩ := List.any_eq_true.mp ha
    exact List.mem_map.mpr ⟨q, hq, by simpa using e⟩
  · simp only [Bool.not_eq_true] at ha
    simp [hc, ha]

theorem guardedSteps_append (mk : native_String → Bool) (gs : List (SmtTerm × SmtTerm × Tag))
    (x : SmtTerm × SmtTerm × Tag) : guardedSteps mk (gs ++ [x]) = addStep mk (guardedSteps mk gs) x := by
  simp [guardedSteps]

theorem pathSteps_append (ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)) (q : SmtTerm × SmtTerm × SmtTerm × Tag) :
    pathSteps (ps ++ [q]) = pathSteps ps ++ ((nameOf q.1).map fun n => (n, .eq q.1 (andC [q.2.1, q.2.2.1]))).toList := by
  simp only [pathSteps, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases nameOf q.1 <;> rfl

theorem closed_append (c : Clauses) (m : SmtTerm × SmtTerm) :
    ({ c with meanings := c.meanings ++ [m] } : Clauses).closed = c.closed ++ (nameOf m.1).toList := by
  simp only [Clauses.closed, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases nameOf m.1 <;> rfl

theorem RankOk.le {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) (d : native_String) : ρ d ≤ B := by
  by_cases hc : d ∈ c.closed ∧ hd d = false
  · exact Nat.le_of_lt (h.bound d hc.1 hc.2)
  · refine Nat.le_of_eq (h.top d ?_)
    by_cases h1 : d ∈ c.closed
    · exact .inr (by simpa [h1] using hc)
    · exact .inl h1

theorem RankOk.closed_of_lt {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) {d : native_String} (hlt : ρ d < B) : d ∈ c.closed ∧ hd d = false := by
  refine Classical.byContradiction fun hn => ?_
  have : d ∉ c.closed ∨ hd d = true := by
    by_cases h1 : d ∈ c.closed
    · exact .inr (by cases e : hd d <;> simp_all)
    · exact .inl h1
  rw [h.top d this] at hlt; exact Nat.lt_irrefl _ hlt

/-- The steps mention only symbols whose meaning is stored, and that aren't hidden. -/
theorem RankOk.mem_closed {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) {st : native_String × SmtTerm} (hst : st ∈ c.steps mk) (hs : hd st.1 = false)
    {d : native_String} (hm : mk d = true) (hne : d ≠ st.1) (ho : Occurs d st.2) : d ∈ c.closed ∧ hd d = false :=
  h.closed_of_lt (Nat.lt_of_lt_of_le (h.steps st hst hs d hm hne ho) (h.le _))

theorem Ranked.plain {mk hd : native_String → Bool} {c : Clauses} (h : Ranked mk c hd) (hh : ∀ d, hd d = false) :
    Ranked mk c := by
  have : hd = fun _ => false := funext hh
  subst this; exact h

theorem Ranked.mem_closed {mk : native_String → Bool} {c : Clauses} (h : Ranked mk c) {st : native_String × SmtTerm}
    (hst : st ∈ c.steps mk) {d : native_String} (hd : mk d = true) (hne : d ≠ st.1) (ho : Occurs d st.2) :
    d ∈ c.closed :=
  let ⟨_, _, h⟩ := h; (h.mem_closed hst rfl hd hne ho).1

theorem closedTake_length (c : Clauses) : closedTake c c.meanings.length = c.closed := by
  simp [closedTake, Clauses.closed]

theorem mem_closed_of_closedTake {c : Clauses} {i : Nat} {d : native_String} (h : d ∈ closedTake c i) : d ∈ c.closed := by
  unfold closedTake at h; unfold Clauses.closed
  obtain ⟨m, hm, hn⟩ := List.mem_filterMap.mp h
  exact List.mem_filterMap.mpr ⟨m, List.mem_of_mem_take hm, hn⟩

theorem name_mem_closed {c : Clauses} {i : Nat} (hi : i < c.meanings.length) {s : native_String}
    (hs : nameOf c.meanings[i].1 = some s) : s ∈ c.closed :=
  List.mem_filterMap.mpr ⟨_, List.getElem_mem hi, hs⟩

/-- Clauses of the same meanings, whose steps are those of `c` or of symbols of no stored meaning that
mention only symbols whose meaning is stored, keep a rank. -/
theorem RankOk.of_steps {mk hd : native_String → Bool} {c c' : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) (hm : c'.meanings = c.meanings)
    (hs : ∀ st ∈ c'.steps mk, st ∈ c.steps mk ∨ ((st.1 ∉ c.closed ∨ hd st.1 = true) ∧
      ∀ d, mk d = true → d ≠ st.1 → Occurs d st.2 → d ∈ c.closed ∧ hd d = false)) : RankOk mk hd c' ρ B := by
  have hc : c'.closed = c.closed := by simp only [Clauses.closed, hm]
  have ht : ∀ i, closedTake c' i = closedTake c i := fun i => by simp only [closedTake, hm]
  refine ⟨fun d hd' hh => h.bound d (hc ▸ hd') hh, fun d hd' => h.top d (by rw [hc] at hd'; exact hd'),
    fun st hst hs1 d hd' hne ho => ?_, fun i hi s hs hn hsh d hd' hne ho => ?_⟩
  · rcases hs st hst with hs | ⟨hn, hcl⟩
    · exact h.steps st hs hs1 d hd' hne ho
    · rw [h.top _ hn]; exact h.bound d (hcl d hd' hne ho).1 (hcl d hd' hne ho).2
  · have hi' : i < c.meanings.length := hm ▸ hi
    have e : c'.meanings[i] = c.meanings[i] := by simp only [hm]
    rw [e] at hs ho; rw [ht] at hn
    exact h.firsts i hi' s hs hn hsh d hd' hne ho

/-- The rank after storing the meaning `m`: the symbol of the meaning, where it had none and isn't
hidden, is ranked above those that had one. -/
def bumpRank (c : Clauses) (hd : native_String → Bool) (ρ : native_String → Nat) (B : Nat) (m : SmtTerm × SmtTerm)
    (d : native_String) : Nat :=
  if d ∈ c.closed ∧ hd d = false then ρ d else if nameOf m.1 = some d ∧ hd d = false then B else B + 1

/-- **Storing a meaning keeps a rank**, of what mentions only symbols whose meaning is stored. -/
theorem RankOk.meaning {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) (m : SmtTerm × SmtTerm)
    (hm : ∀ d, mk d = true → Occurs d m.2 → nameOf m.1 ≠ some d → d ∈ c.closed ∧ hd d = false) :
    RankOk mk hd { c with meanings := c.meanings ++ [m] } (bumpRank c hd ρ B m) (B + 1) := by
  have hc := closed_append c m
  have hcl : ∀ d, d ∈ c.closed ∧ hd d = false → bumpRank c hd ρ B m d = ρ d := fun d h' => by
    simp [bumpRank, h'.1, h'.2]
  have hge : ∀ d, ¬ (d ∈ c.closed ∧ hd d = false) → B ≤ bumpRank c hd ρ B m d := fun d h' => by
    unfold bumpRank; split
    · exact absurd ‹_› h'
    · split <;> omega
  refine ⟨fun d hd' hh => ?_, fun d hd' => ?_, fun st hst hs1 d hd' hne ho => ?_,
    fun i hi s hs hn hsh d hd' hne ho => ?_⟩
  · rw [hc] at hd'
    unfold bumpRank
    split
    · rename_i hv; exact Nat.lt_succ_of_lt (h.bound d hv.1 hv.2)
    · rename_i hv
      rcases List.mem_append.mp hd' with hd' | hd'
      · exact absurd ⟨hd', hh⟩ hv
      · cases e : nameOf m.1 with
        | none => rw [e] at hd'; cases hd'
        | some x => rw [e] at hd'; simp only [Option.toList_some, List.mem_singleton] at hd'; subst hd'; simp [hh]
  · rw [hc] at hd'
    unfold bumpRank
    rcases hd' with hd' | hd'
    · have h1 : d ∉ c.closed := fun h' => hd' (List.mem_append_left _ h')
      have h2 : nameOf m.1 ≠ some d := fun e => hd' (List.mem_append_right _ (by rw [e]; simp))
      simp [h1, h2]
    · simp [hd']
  · have hst' : st ∈ c.steps mk := hst
    have hdc := h.mem_closed hst' hs1 hd' hne ho
    rw [hcl d hdc]
    by_cases hs : st.1 ∈ c.closed ∧ hd st.1 = false
    · rw [hcl _ hs]; exact h.steps st hst' hs1 d hd' hne ho
    · exact Nat.lt_of_lt_of_le (h.bound d hdc.1 hdc.2) (hge _ hs)
  · dsimp only at hi hs ho hn
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < c.meanings.length
    · rw [List.getElem_append_left hlt] at hs ho
      have hn' : s ∉ closedTake c i := by
        unfold closedTake at hn ⊢; rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hn
      have hsc := name_mem_closed hlt hs
      have hlt' := h.firsts i hlt s hs hn' hsh d hd' hne ho
      have hdc := h.closed_of_lt (Nat.lt_of_lt_of_le hlt' (Nat.le_of_lt (h.bound s hsc hsh)))
      rw [hcl d hdc, hcl s ⟨hsc, hsh⟩]; exact hlt'
    · have hi' : i = c.meanings.length := by omega
      subst hi'
      rw [List.getElem_append_right (Nat.le_refl _)] at hs ho
      simp only [Nat.sub_self, List.getElem_singleton] at hs ho
      have hn' : s ∉ c.closed := by
        unfold closedTake at hn; rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hn
        exact hn
      have hdc := hm d hd' ho (by rw [hs]; exact fun e => hne (Option.some.inj e).symm)
      rw [hcl d hdc]
      exact Nat.lt_of_lt_of_le (h.bound d hdc.1 hdc.2) (hge _ fun h' => hn' h'.1)

/-! ## What the generator keeps -/

/-- What the proof is about: the blockers, the numbers of the fresh symbols, and the first number
of the instance: it makes the symbols of the numbers from `k0` on. Of these, the free ones (`free`)
have neither a meaning nor a step: the symbols that the type clauses pick freely, as the arguments
at which a function is checked or the parts of a collection, which the steps mention without a
rank. Within the merge of calls, the symbols of the branches whose steps come after the merged
clauses are set apart (`res`: not made here), and the others may not be read (`hid`: read as symbols
whose meaning isn't stored). -/
structure Ctx where
  isB : SmtTerm → Prop
  idx : native_String → Option Nat
  k0 : Nat
  free : native_String → Bool := fun _ => false
  res : native_String → Bool := fun _ => false
  hid : native_String → Bool := fun _ => false
  /-- the calls of functions (`Ops.fnCall`), which `mergeCalls` merges -/
  call : SmtTerm → Bool := fun _ => false

/-- The calls: the applications that the context calls calls. -/
def Ctx.isCall (X : Ctx) : SmtTerm → Bool
  | .Apply f a => X.call (.Apply f a)
  | _ => false

/-- No symbol is set apart or hidden: the context of a whole instance. -/
def Ctx.Plain (X : Ctx) : Prop := ∀ d, X.res d = false ∧ X.hid d = false

/-- The instance makes the symbol, and it isn't free: the symbols whose steps are ranked. -/
def Ctx.made (X : Ctx) (d : native_String) : Bool :=
  match X.idx d with
  | some n => decide (X.k0 ≤ n) && !X.free d && !X.res d
  | none => false

/-- The prefixes of the free symbols of the type clauses (`Ctx.free`). -/
def freePfx (pfx : String) : Bool :=
  pfx ∈ ["choice", "x", "key", "elem", "mapKey", "mapValue", "mapDefault", "mapRest", "setElem", "setRest",
    "bagElem", "bagMult", "bagRest", "floor"]

variable (X : Ctx)

/-- A term without arguments (`argsOf`), such as a constant or a binder, that mentions a symbol
that the instance makes whose meaning isn't stored yet. -/
def Unclosed (s : St) (u : SmtTerm) : Prop :=
  argsOf u = [] ∧ (∀ b, u ≠ .Boolean b) ∧ ∃ d, mentionsName d u = true ∧ X.made d = true ∧
    (d ∉ s.clauses.closed ∨ X.hid d = true)

/-- A constant that the instance makes, no blocker, whose meaning is stored but that no step
defines (yet): the typings that other templates define, the check of an ADT none of whose
constructors has a field to check. No later step may define it. -/
def Sealed (s : St) (u : SmtTerm) : Prop :=
  ∃ d T, u = .UConst d T ∧ X.made d = true ∧ d ∈ s.clauses.closed ∧ d ∉ s.clauses.lhs X.made ∧
    ∀ T', ¬ X.isB (.UConst d T')

/-- A blocker of a path. -/
def PathB (s : St) (u : SmtTerm) : Prop := ∃ d T, u = .UConst d T ∧ d ∈ s.clauses.pathNames

/-- A blocker of no path, a constant whose meaning isn't stored yet, or a sealed one. A blocker of a
path, whose meaning is stored, is known: no step of the checker defines it but its path. -/
def Bad (s : St) (u : SmtTerm) : Prop := (X.isB u ∧ ¬ PathB s u) ∨ Unclosed X s u ∨ Sealed X s u

/-- The term mentions no blocker and no constant whose meaning isn't stored yet. -/
def Known (s : St) (t : SmtTerm) : Prop := Free (Bad X s) t

/-- `u` is a subterm of `t`, outside of binders. -/
inductive SubT (u : SmtTerm) : SmtTerm → Prop
  | refl : SubT u u
  | arg {t a : SmtTerm} : a ∈ argsOf t → SubT u a → SubT u t

/-- The calls in the term are known: the merged calls are read off the printed clauses. -/
def CallsKnown (s : St) (t : SmtTerm) : Prop := ∀ u, SubT u t → X.isCall u = true → Known X s u

/-- **The meanings are ranked**: the meaning stored for a symbol mentions another symbol that the
instance makes only if a meaning of that symbol was stored before. -/
def MRanked (mk : native_String → Bool) (c : Clauses) : Prop :=
  ∀ i (h : i < c.meanings.length), ∀ d, mk d = true → Occurs d c.meanings[i].2 → nameOf c.meanings[i].1 ≠ some d →
    d ∈ (c.meanings.take i).filterMap fun m => nameOf m.1

theorem MRanked.append {mk : native_String → Bool} {c : Clauses} (h : MRanked mk c) (m : SmtTerm × SmtTerm)
    (hm : ∀ d, mk d = true → Occurs d m.2 → nameOf m.1 ≠ some d → d ∈ c.closed) :
    MRanked mk { c with meanings := c.meanings ++ [m] } := by
  intro i hi d hd ho hn
  dsimp only at hi ho hn ⊢
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < c.meanings.length
  · rw [List.getElem_append_left hlt] at ho hn
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact h i hlt d hd ho hn
  · have hi' : i = c.meanings.length := by omega
    subst hi'
    rw [List.getElem_append_right (Nat.le_refl _)] at ho hn
    simp only [Nat.sub_self, List.getElem_singleton] at ho hn
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    exact hm d hd ho hn

theorem MRanked.of_meanings {mk : native_String → Bool} {c c' : Clauses} (h : MRanked mk c)
    (e : c'.meanings = c.meanings) : MRanked mk c' := by
  unfold MRanked at *; rw [e]; exact h

/-- The clauses whose right side is an equation of a constant of the instance, a possible step. -/
def EqForm (X : Ctx) (e : SmtTerm) : Prop := ∃ c T rhs, e = .eq (.UConst c T) rhs ∧ X.made c = true

/-- The clause `e`, where it is an equation of a symbol that the instance makes, is of a symbol made
before the state: no later fresh symbol has a clause before it is made. -/
def HeadsOk (s : St) (e : SmtTerm) : Prop :=
  ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = true → ∀ n, X.idx c = some n → n < s.next

/-- What the state keeps: the steps are ranked, the meanings are of symbols made before. -/
structure Inv2 (s : St) : Prop where
  start : X.k0 ≤ s.next
  ranked : Ranked X.made s.clauses X.hid
  below : ∀ d ∈ s.clauses.closed, ∀ n, X.idx d = some n → X.free d = false → n < s.next
  mranked : MRanked X.made s.clauses
  /-- the constructions of quotients that their symbols stand for are known -/
  builds : ∀ x ∈ s.builds, Known X s x.2
  /-- the representatives read are known -/
  reads : ∀ x ∈ s.reads, Known X s x.2
  /-- the symbols set apart or hidden are older than the fresh ones -/
  young : ∀ d n, X.idx d = some n → s.next ≤ n → d ∉ s.clauses.closed → X.res d = false ∧ X.hid d = false
  /-- the calls of the printed guarded clauses are known -/
  calls : ∀ x ∈ s.clauses.guarded, hiddenTag x.2.2 = false → CallsKnown X s x.2.1
  /-- the symbols that the guarded clauses define were made before -/
  heads : ∀ x ∈ s.clauses.guarded, HeadsOk X s x.2.1
  /-- the blockers of the paths were made before -/
  pathsLt : ∀ d ∈ s.clauses.pathNames, ∀ n, X.idx d = some n → n < s.next
  /-- the symbols that the definitions define were made before -/
  defsLt : ∀ st ∈ defSteps X.made s.clauses.defs, ∀ n, X.idx st.1 = some n → n < s.next
  /-- the guards of the guarded clauses mention no symbol of no stored meaning -/
  guards : ∀ x ∈ s.clauses.guarded, Free (Unclosed X s) x.1

/-- A rank of `s'` that extends one of `s`: the symbols whose meaning `s` stores keep their ranks, and
those whose meaning `s'` stores after are ranked above them. -/
def RankGrows (X : Ctx) (s s' : St) : Prop :=
  ∀ ρ B, RankOk X.made X.hid s.clauses ρ B → ∃ ρ' B', RankOk X.made X.hid s'.clauses ρ' B' ∧ B ≤ B' ∧
    (∀ d ∈ s.clauses.closed, X.hid d = false → ρ' d = ρ d) ∧
    ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → X.hid d = false → B ≤ ρ' d

/-- From `s` to `s'`, the paths and the definitions of symbols that are added are of symbols whose
meaning `s` doesn't store, and the new steps mention only symbols whose meaning `s'` stores and that aren't
hidden (even the steps of hidden symbols, which the rank doesn't order). -/
structure GrowsNew (s s' : St) : Prop where
  paths : ∀ q ∈ s'.clauses.paths, q ∉ s.clauses.paths → ∀ d, nameOf q.1 = some d → d ∉ s.clauses.closed
  defs : ∀ st ∈ defSteps X.made s'.clauses.defs, st ∉ defSteps X.made s.clauses.defs → st.1 ∉ s.clauses.closed
  support : ∀ st ∈ s'.clauses.steps X.made, st ∉ s.clauses.steps X.made → ∀ d, X.made d = true → d ≠ st.1 →
    Occurs d st.2 → d ∈ s'.clauses.closed ∧ X.hid d = false
  /-- the same of the new meanings -/
  msupport : ∀ m ∈ s'.clauses.meanings, m ∉ s.clauses.meanings → ∀ d, X.made d = true → nameOf m.1 ≠ some d →
    Occurs d m.2 → d ∈ s'.clauses.closed ∧ X.hid d = false

theorem GrowsNew.refl (s : St) : GrowsNew X s s :=
  ⟨fun _ h hn => absurd h hn, fun _ _ h => absurd ‹_› h, fun _ _ h => absurd ‹_› h, fun _ _ h => absurd ‹_› h⟩

theorem GrowsNew.trans {s1 s2 s3 : St} (h1 : GrowsNew X s1 s2) (h2 : GrowsNew X s2 s3)
    (hc : ∀ d ∈ s1.clauses.closed, d ∈ s2.clauses.closed) (hc' : ∀ d ∈ s2.clauses.closed, d ∈ s3.clauses.closed) :
    GrowsNew X s1 s3 := by
  refine ⟨fun q hq hn d hd => ?_, fun st hst hn => ?_, fun st hst hn d hm hne ho => ?_, fun m hm' hn d hm hne ho => ?_⟩
  · by_cases h : q ∈ s2.clauses.paths
    · exact h1.paths q h hn d hd
    · exact fun h' => h2.paths q hq h d hd (hc d h')
  · by_cases h : st ∈ defSteps X.made s2.clauses.defs
    · exact h1.defs st h hn
    · exact fun h' => h2.defs st hst h (hc _ h')
  · by_cases h : st ∈ s2.clauses.steps X.made
    · have := h1.support st h hn d hm hne ho
      exact ⟨hc' d this.1, this.2⟩
    · exact h2.support st hst h d hm hne ho
  · by_cases h : m ∈ s2.clauses.meanings
    · have := h1.msupport m h hn d hm hne ho
      exact ⟨hc' d this.1, this.2⟩
    · exact h2.msupport m hm' h d hm hne ho

/-- The same paths, definitions and steps. -/
theorem GrowsNew.of_clauses {s s' t t' : St} (h : GrowsNew X s s') (h1 : t.clauses = s.clauses)
    (h2 : t'.clauses = s'.clauses) : GrowsNew X t t' := by
  obtain ⟨hp, hd, hs, hm⟩ := h
  exact ⟨by rw [h1, h2]; exact hp, by rw [h1, h2]; exact hd, by rw [h1, h2]; exact hs, by rw [h1, h2]; exact hm⟩

theorem GrowsNew.of_eq {s s' : St} (hp : s'.clauses.paths = s.clauses.paths) (hd : s'.clauses.defs = s.clauses.defs)
    (hg : s'.clauses.guarded = s.clauses.guarded)
    (hm : ∀ m ∈ s'.clauses.meanings, m ∉ s.clauses.meanings → ∀ d, X.made d = true → nameOf m.1 ≠ some d →
      Occurs d m.2 → d ∈ s'.clauses.closed ∧ X.hid d = false) : GrowsNew X s s' := by
  have hst : s'.clauses.steps X.made = s.clauses.steps X.made := by
    unfold Clauses.steps; rw [Clauses.keeps_congr hp, hp, hg, hd]
  exact ⟨fun q h hn => absurd (hp ▸ h) hn, fun st h hn => absurd (hd ▸ h) hn, fun st h hn => absurd (hst ▸ h) hn, hm⟩

/-- The state grows: from `s` to `s'`, the meanings stored are of symbols of numbers from `k` on, the
guarded clauses of `s` stay the first ones, no guarded clause newly defines a symbol whose meaning `s`
stores, and the ranks of `s` extend to `s'`. -/
structure Grows (k : Nat) (s s' : St) : Prop where
  next : s.next ≤ s'.next
  closed : ∃ l, s'.clauses.closed = s.clauses.closed ++ l ∧
    ∀ d ∈ l, X.made d = true → ∀ n, X.idx d = some n → k ≤ n
  lhs : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made
  guarded : s.clauses.guarded <+: s'.clauses.guarded
  lhsClosed : ∀ d ∈ s'.clauses.lhs X.made, d ∈ s.clauses.closed → d ∉ s'.clauses.pathNames → d ∈ s.clauses.lhs X.made
  rank : RankGrows X s s'
  /-- the blockers of paths stay so -/
  paths : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames
  /-- the new paths, definitions and guarded steps are of symbols of no stored meaning and not hidden -/
  news : GrowsNew X s s'

/-- From `s`, `m` keeps `Inv2`, grows the state, and gives what `Q` says. -/
def OkAt {α : Type} (k : Nat) (s : St) (m : G α) (Q : St → α → Prop) : Prop :=
  Inv2 X (m s).2 ∧ Grows X k s (m s).2 ∧ Q (m s).2 (m s).1

variable {X}

theorem HeadsOk.grows {s s' : St} (h : s.next ≤ s'.next) {e : SmtTerm} (he : HeadsOk X s e) : HeadsOk X s' e :=
  fun c T rhs e' hm n hn => Nat.lt_of_lt_of_le (he c T rhs e' hm n hn) h

theorem HeadsOk.of_not {s : St} {e : SmtTerm} (h : ¬ EqForm X e) : HeadsOk X s e :=
  fun c T rhs e' hm _ _ => absurd ⟨c, T, rhs, e', hm⟩ h

theorem RankGrows.refl (s : St) : RankGrows X s s :=
  fun ρ B h => ⟨ρ, B, h, Nat.le_refl _, fun _ _ _ => rfl, fun _ h1 h2 => absurd h1 h2⟩

theorem RankGrows.trans {s1 s2 s3 : St} (h1 : RankGrows X s1 s2) (h2 : RankGrows X s2 s3)
    (hc : ∀ d ∈ s1.clauses.closed, d ∈ s2.clauses.closed) : RankGrows X s1 s3 := by
  intro ρ B h
  obtain ⟨ρ2, B2, r2, b2, e2, g2⟩ := h1 ρ B h
  obtain ⟨ρ3, B3, r3, b3, e3, g3⟩ := h2 ρ2 B2 r2
  refine ⟨ρ3, B3, r3, Nat.le_trans b2 b3, fun d hd hh => by rw [e3 d (hc d hd) hh, e2 d hd hh],
    fun d hd hn hh => ?_⟩
  by_cases h2d : d ∈ s2.clauses.closed
  · rw [e3 d h2d hh]; exact g2 d h2d hn hh
  · exact Nat.le_trans b2 (g3 d hd h2d hh)

/-- A rank of the same clauses. -/
theorem RankGrows.of_rank {s s' : St} (hc : s'.clauses.closed = s.clauses.closed)
    (h : ∀ ρ B, RankOk X.made X.hid s.clauses ρ B → RankOk X.made X.hid s'.clauses ρ B) : RankGrows X s s' :=
  fun ρ B hr => ⟨ρ, B, h ρ B hr, Nat.le_refl _, fun _ _ _ => rfl, fun _ h1 h2 => absurd (hc ▸ h1) h2⟩

theorem Grows.refl (k : Nat) (s : St) : Grows X k s s :=
  ⟨Nat.le_refl _, ⟨[], by simp, by simp⟩, fun _ h => h, List.prefix_refl _, fun _ h _ _ => h, RankGrows.refl s,
    fun _ h => h, GrowsNew.refl X s⟩

theorem Grows.trans {k : Nat} {s1 s2 s3 : St} (h1 : Grows X k s1 s2) (h2 : Grows X k s2 s3) : Grows X k s1 s3 := by
  obtain ⟨n1, ⟨l1, e1, h1c⟩, l1s, p1, c1, r1, q1, w1⟩ := h1
  obtain ⟨n2, ⟨l2, e2, h2c⟩, l2s, p2, c2, r2, q2, w2⟩ := h2
  have hc : ∀ d ∈ s1.clauses.closed, d ∈ s2.clauses.closed := fun d h => by rw [e1]; exact List.mem_append_left _ h
  have hc' : ∀ d ∈ s2.clauses.closed, d ∈ s3.clauses.closed := fun d h => by rw [e2]; exact List.mem_append_left _ h
  refine ⟨Nat.le_trans n1 n2, ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun d hd => ?_⟩, fun d h => l2s d (l1s d h),
    p1.trans p2, fun d h hc1 hp3 => c1 d (c2 d h (hc d hc1) hp3) hc1 (fun h' => hp3 (q2 d h')), r1.trans r2 hc, fun d h => q2 d (q1 d h),
    GrowsNew.trans X w1 w2 hc hc'⟩
  rcases List.mem_append.mp hd with hd | hd
  · exact h1c d hd
  · exact h2c d hd

theorem Grows.weaken {k k' : Nat} {s s' : St} (h : Grows X k' s s') (hk : k ≤ k') : Grows X k s s' :=
  ⟨h.next, let ⟨l, e, hl⟩ := h.closed; ⟨l, e, fun d hd hm n hn => Nat.le_trans hk (hl d hd hm n hn)⟩, h.lhs,
    h.guarded, h.lhsClosed, h.rank, h.paths, h.news⟩

theorem Grows.mem_closed {k : Nat} {s s' : St} (h : Grows X k s s') {d : native_String} (hd : d ∈ s.clauses.closed) :
    d ∈ s'.clauses.closed := by
  obtain ⟨l, e, _⟩ := h.closed
  rw [e]; exact List.mem_append_left _ hd

/-- A symbol made before the numbers from `k`, whose meaning isn't stored, stays so. -/
theorem Grows.not_closed {k : Nat} {s s' : St} (h : Grows X k s s') {d : native_String} (hd : d ∉ s.clauses.closed)
    (hm : X.made d = true) {n : Nat} (hn : X.idx d = some n) (hk : n < k) : d ∉ s'.clauses.closed := by
  obtain ⟨l, e, hl⟩ := h.closed
  rw [e]
  intro hm'
  rcases List.mem_append.mp hm' with h' | h'
  · exact hd h'
  · exact absurd (hl d h' hm n hn) (by omega)

theorem Unclosed.of_grows {k : Nat} {s s' : St} (h : Grows X k s s') {u : SmtTerm} (hu : Unclosed X s' u) :
    Unclosed X s u := by
  obtain ⟨h1, h2, d, hn, hm, hc⟩ := hu
  exact ⟨h1, h2, d, hn, hm, hc.imp_left fun hc h' => hc (h.mem_closed h')⟩

theorem free_unclosed_of_closed {s s' : St} (h : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed) {t : SmtTerm}
    (ht : Free (Unclosed X s) t) : Free (Unclosed X s') t :=
  Free.mono (fun _ ⟨h1, h2, d, hn, hm, hc⟩ => ⟨h1, h2, d, hn, hm, hc.imp_left fun hc h' => hc (h d h')⟩) ht

theorem unclosed_uconst {s : St} {d : native_String} {T : SmtType} (hm : X.made d = true) (hc : d ∉ s.clauses.closed) :
    Unclosed X s (.UConst d T) :=
  ⟨by simp [argsOf], (fun _ h => nomatch h), d, by simp [mentionsName], hm, .inl hc⟩

theorem not_unclosed_uconst {s : St} {d : native_String} {T : SmtType}
    (hc : X.made d = true → d ∈ s.clauses.closed ∧ X.hid d = false) :
    ¬ Unclosed X s (.UConst d T) := by
  rintro ⟨_, _, d', hn, hm, hnc⟩
  simp only [mentionsName, beq_iff_eq] at hn
  subst hn
  rcases hnc with hnc | hnc
  · exact hnc (hc hm).1
  · rw [(hc hm).2] at hnc; cases hnc

/-- A sealed constant was sealed before, or its meaning wasn't stored yet. -/
theorem Sealed.back {s s' : St} (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made) {u : SmtTerm} (hu : Sealed X s' u) :
    Unclosed X s u ∨ Sealed X s u := by
  obtain ⟨d, T, rfl, hm, _, hnl, hb⟩ := hu
  by_cases hd : d ∈ s.clauses.closed
  · exact .inr ⟨d, T, rfl, hm, hd, fun h => hnl (hl d h), hb⟩
  · exact .inl (unclosed_uconst hm hd)

theorem Known.of_closed {s s' : St} (h : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed)
    (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made)
    (hp : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames) {t : SmtTerm}
    (ht : Known X s t) : Known X s' t :=
  Free.mono (fun _ hu => hu.imp (fun ⟨hb, hnp⟩ => ⟨hb, fun ⟨d, T, e, hd⟩ => hnp ⟨d, T, e, hp d hd⟩⟩) fun hu => hu.elim
    (fun ⟨h1, h2, d, hn, hm, hc⟩ => .inl ⟨h1, h2, d, hn, hm, hc.imp_left fun hc h' => hc (h d h')⟩)
    (Sealed.back hl)) ht

theorem Known.grows {k : Nat} {s s' : St} (h : Grows X k s s') {t : SmtTerm} (ht : Known X s t) : Known X s' t :=
  Known.of_closed (fun _ hd => h.mem_closed hd) h.lhs h.paths ht

theorem Known.sub {s : St} {t u : SmtTerm} (h : SubT u t) (ht : Known X s t) : Known X s u := by
  induction h with
  | refl => exact ht
  | arg ha _ ih => exact ih (ht.args _ ha)

theorem CallsKnown.of_known {s : St} {t : SmtTerm} (ht : Known X s t) : CallsKnown X s t :=
  fun _ h _ => ht.sub h

theorem CallsKnown.of_closed {s s' : St} (h : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed)
    (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made)
    (hp : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames) {t : SmtTerm}
    (ht : CallsKnown X s t) : CallsKnown X s' t :=
  fun u hu hc => Known.of_closed h hl hp (ht u hu hc)

theorem CallsKnown.grows {k : Nat} {s s' : St} (h : Grows X k s s') {t : SmtTerm} (ht : CallsKnown X s t) :
    CallsKnown X s' t :=
  fun u hu hc => (ht u hu hc).grows h

/-- A term that is no call, of arguments whose calls are known. -/
theorem CallsKnown.node {s : St} {t : SmtTerm} (hc : X.isCall t = false) (ha : ∀ a ∈ argsOf t, CallsKnown X s a) :
    CallsKnown X s t := by
  intro u hu hcu
  cases hu with
  | refl => rw [hc] at hcu; cases hcu
  | arg hat hua => exact ha _ hat u hua hcu

/-- A term that is no application, of arguments whose calls are known. -/
theorem CallsKnown.op {s : St} {t : SmtTerm} (hc : ∀ f a, t ≠ .Apply f a) (ha : ∀ a ∈ argsOf t, CallsKnown X s a) :
    CallsKnown X s t :=
  .node (by cases t <;> first | rfl | exact absurd rfl (hc _ _)) ha

theorem CallsKnown.uconst {s : St} {d : native_String} {T : SmtType} : CallsKnown X s (.UConst d T) :=
  .op (fun _ _ h => by cases h) (fun _ h => by simp [argsOf] at h)

theorem CallsKnown.bool {s : St} {b : Bool} : CallsKnown X s (.Boolean b) :=
  .op (fun _ _ h => by cases h) (fun _ h => by simp [argsOf] at h)

theorem CallsKnown.eqC {s : St} {d : native_String} {T : SmtType} {rhs : SmtTerm} (h : CallsKnown X s rhs) :
    CallsKnown X s (.eq (.UConst d T) rhs) :=
  .op (fun _ _ h => by cases h) fun a ha => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .uconst
    · exact h

theorem CallsKnown.not {s : St} {a : SmtTerm} (h : CallsKnown X s a) : CallsKnown X s (.not a) :=
  .op (fun _ _ h => by cases h) fun b hb => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact h

theorem CallsKnown.or {s : St} {a b : SmtTerm} (ha : CallsKnown X s a) (hb : CallsKnown X s b) :
    CallsKnown X s (.or a b) :=
  .op (fun _ _ h => by cases h) fun c hc => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb

theorem CallsKnown.imp {s : St} {a b : SmtTerm} (ha : CallsKnown X s a) (hb : CallsKnown X s b) :
    CallsKnown X s (.imp a b) :=
  .op (fun _ _ h => by cases h) fun c hc => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb

theorem CallsKnown.and {s : St} {a b : SmtTerm} (ha : CallsKnown X s a) (hb : CallsKnown X s b) :
    CallsKnown X s (.and a b) :=
  .op (fun _ _ h => by cases h) fun c hc => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb

theorem CallsKnown.argOf {s : St} {t a : SmtTerm} (h : CallsKnown X s t) (ha : a ∈ argsOf t) : CallsKnown X s a :=
  fun u hu hc => h u (.arg ha hu) hc

theorem CallsKnown.argClosed {s : St} : ArgClosed (CallsKnown X s) := fun h ha => h.argOf ha

/-- A term of the arguments of `t`, under connectives of no call, whose calls are known. -/
theorem CallsKnown.sameArgs {s : St} {t t' : SmtTerm} (h : CallsKnown X s t) (hc : ∀ f a, t' ≠ .Apply f a)
    (ha : ∀ a ∈ argsOf t', a ∈ argsOf t) : CallsKnown X s t' :=
  .op hc fun a h' => h.argOf (ha a h')

theorem ck_andOf {s : St} : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, CallsKnown X s x) → CallsKnown X s (andOf xs)
  | [], _ => .bool
  | x :: xs, h => by
    have key : ∀ ys : List SmtTerm, (∀ y ∈ ys, CallsKnown X s y) →
        CallsKnown X s (ys.foldr .and (.Boolean true)) := by
      intro ys
      induction ys with
      | nil => intro _; exact .bool
      | cons y ys ih => intro hy; exact .and (hy y (by simp)) (ih fun z hz => hy z (by simp [hz]))
    exact key _ h

theorem ck_orOf {s : St} : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, CallsKnown X s x) → CallsKnown X s (orOf xs)
  | [], _ => .bool
  | x :: xs, h => by
    have key : ∀ ys : List SmtTerm, (∀ y ∈ ys, CallsKnown X s y) →
        CallsKnown X s (ys.foldr .or (.Boolean false)) := by
      intro ys
      induction ys with
      | nil => intro _; exact .bool
      | cons y ys ih => intro hy; exact .or (hy y (by simp)) (ih fun z hz => hy z (by simp [hz]))
    exact key _ h

theorem ck_andC {s : St} {es : List SmtTerm} (h : ∀ x ∈ es, CallsKnown X s x) : CallsKnown X s (andC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .and _ _ => andParts e
      | e => [e]), CallsKnown X s x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact andParts_closed CallsKnown.argClosed (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  unfold andC
  split
  · exact .bool
  · next x hx => exact hf x (mem_simpler (hx ▸ List.mem_singleton_self x))
  · exact ck_andOf fun x hx => hf x (mem_simpler hx)

theorem ck_orC {s : St} {es : List SmtTerm} (h : ∀ x ∈ es, CallsKnown X s x) : CallsKnown X s (orC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .or _ _ => orParts e
      | e => [e]), CallsKnown X s x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact orParts_closed CallsKnown.argClosed (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  unfold orC
  split
  · exact .bool
  · next x hx => exact hf x (mem_simpler (hx ▸ List.mem_singleton_self x))
  · exact ck_orOf fun x hx => hf x (mem_simpler hx)

theorem ck_negate {s : St} : ∀ (n : Nat) {e : SmtTerm}, CallsKnown X s e → CallsKnown X s (negate n e)
  | 0, _, h => .not h
  | n + 1, e, h => by
    unfold negate
    split
    · exact h.argOf (by simp [argsOf])
    · exact ck_andC (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h.argOf (by simp [argsOf])
        · exact ck_negate n (h.argOf (by simp [argsOf])))
    · exact ck_andC (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ck_negate n (orParts_closed CallsKnown.argClosed h y hy))
    · exact ck_orC (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ck_negate n (andParts_closed CallsKnown.argClosed h y hy))
    all_goals first
      | exact .not h
      | exact .bool
      | exact h.sameArgs (fun _ _ h => by cases h) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> simp [argsOf])
      | exact .op (fun _ _ h => by cases h) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact h.argOf (by simp [argsOf])
          · exact ck_negate n (h.argOf (by simp [argsOf]))
          · exact ck_negate n (h.argOf (by simp [argsOf])))

theorem ck_notC {s : St} {e : SmtTerm} (h : CallsKnown X s e) : CallsKnown X s (notC e) := ck_negate 1000 h

theorem ck_impliesC {s : St} : ∀ (n : Nat) {l r : SmtTerm}, CallsKnown X s l → CallsKnown X s r →
    CallsKnown X s (impliesC n l r)
  | 0, _, _, hl, hr => .imp hl hr
  | n + 1, l, r, hl, hr => by
    unfold impliesC
    split
    · exact .bool
    · exact .bool
    · exact hr
    · exact .not hl
    · exact ck_impliesC n (ck_andC (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hl
        · exact hr.argOf (by simp [argsOf]))) (hr.argOf (by simp [argsOf]))
    · exact .imp hl hr

theorem free_unclosed_grows {k : Nat} {s s' : St} (h : Grows X k s s') {t : SmtTerm} (ht : Free (Unclosed X s) t) :
    Free (Unclosed X s') t :=
  Free.mono (fun _ hu => hu.of_grows h) ht

theorem Known.unclosed {s : St} {t : SmtTerm} (ht : Known X s t) : Free (Unclosed X s) t :=
  Free.mono (fun _ hu => .inr (.inl hu)) ht

theorem unclosed_leaf (s : St) : Leafy (Unclosed X s) := fun _ h => ⟨h.1, h.2.1⟩

/-- A symbol that a term of no symbol of no stored meaning mentions has a stored meaning, and isn't
hidden. -/
theorem seen_of_occurs {s : St} {d : native_String} (hm : X.made d = true) :
    ∀ {t : SmtTerm}, Free (Unclosed X s) t → Occurs d t → d ∈ s.clauses.closed ∧ X.hid d = false
  | t, .mk hn ha _, ho => by
    by_cases h0 : argsOf t = []
    · by_cases hb : ∃ b, t = .Boolean b
      · obtain ⟨b, rfl⟩ := hb; simp [Occurs, mentionsName] at ho
      · refine Classical.byContradiction fun hc => hn ⟨h0, fun b e => hb ⟨b, e⟩, d, ho, hm, ?_⟩
        by_cases hd : d ∈ s.clauses.closed
        · right
          cases h : X.hid d
          · exact absurd ⟨hd, h⟩ hc
          · rfl
        · exact .inl hd
    · obtain ⟨a, haa, hoa⟩ := mentionsName_args h0 ho
      exact seen_of_occurs hm (ha a haa) hoa

theorem mem_closed_of_occurs {s : St} {d : native_String} (hm : X.made d = true) {t : SmtTerm}
    (ht : Free (Unclosed X s) t) (ho : Occurs d t) : d ∈ s.clauses.closed :=
  (seen_of_occurs hm ht ho).1

theorem okAt_pure {α : Type} {k : Nat} {s : St} {Q : St → α → Prop} {a : α} (hs : Inv2 X s) (h : Q s a) :
    OkAt X k s (pure a : G α) Q :=
  ⟨hs, Grows.refl k s, h⟩

theorem okAt_bind {α β : Type} {k : Nat} {s : St} {m : G α} {f : α → G β} {Q : St → α → Prop}
    {R : St → β → Prop} (hm : OkAt X k s m Q)
    (hf : ∀ s1 a, Inv2 X s1 → Grows X k s s1 → Q s1 a → OkAt X k s1 (f a) R) : OkAt X k s (m >>= f) R := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨h4, h5, h6⟩ := hf _ _ h1 h2 h3
  exact ⟨h4, h2.trans h5, h6⟩

theorem okAt_weaken {α : Type} {k k' : Nat} {s : St} {m : G α} {Q : St → α → Prop} (h : OkAt X k' s m Q)
    (hk : k ≤ k') : OkAt X k s m Q :=
  ⟨h.1, h.2.1.weaken hk, h.2.2⟩

theorem okAt_mono {α : Type} {k : Nat} {s : St} {m : G α} {Q R : St → α → Prop} (h : OkAt X k s m Q)
    (hQR : ∀ s' a, Q s' a → R s' a) : OkAt X k s m R :=
  ⟨h.1, h.2.1, hQR _ _ h.2.2⟩

/-- The steps of `c'` are those of `c`, or steps of symbols of no stored meaning that mention only
symbols whose meaning is stored. -/
def NewSteps (mk hd : native_String → Bool) (c c' : Clauses) : Prop :=
  ∀ st ∈ c'.steps mk, st ∈ c.steps mk ∨ ((st.1 ∉ c.closed ∨ hd st.1 = true) ∧
    ∀ d, mk d = true → d ≠ st.1 → Occurs d st.2 → d ∈ c.closed ∧ hd d = false)

theorem Ranked.of_steps {mk hd : native_String → Bool} {c c' : Clauses} (h : Ranked mk c hd)
    (hm : c'.meanings = c.meanings) (hst : NewSteps mk hd c c') : Ranked mk c' hd :=
  let ⟨ρ, B, h⟩ := h; ⟨ρ, B, h.of_steps hm hst⟩

/-- **Clauses of the same meanings grow the state**, where their guarded clauses extend those of `s`,
define no symbol whose meaning `s` stores anew, and add only steps of symbols of no stored meaning. -/
theorem grows_of_steps {k : Nat} {s s' : St} (hn : s.next ≤ s'.next) (hm : s'.clauses.meanings = s.clauses.meanings)
    (hg : s.clauses.guarded <+: s'.clauses.guarded) (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made)
    (hlc : ∀ d ∈ s'.clauses.lhs X.made, d ∈ s.clauses.closed → d ∉ s'.clauses.pathNames → d ∈ s.clauses.lhs X.made)
    (hst : NewSteps X.made X.hid s.clauses s'.clauses) (hp : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames)
    (hpn : ∀ q ∈ s'.clauses.paths, q ∉ s.clauses.paths → ∀ d, nameOf q.1 = some d → d ∉ s.clauses.closed)
    (hdn : ∀ st ∈ defSteps X.made s'.clauses.defs, st ∉ defSteps X.made s.clauses.defs → st.1 ∉ s.clauses.closed) :
    Grows X k s s' := by
  have hc : s'.clauses.closed = s.clauses.closed := by simp only [Clauses.closed, hm]
  refine ⟨hn, ⟨[], by simp [hc], by simp⟩, hl, hg, hlc, RankGrows.of_rank hc fun ρ B h => h.of_steps hm hst, hp,
    hpn, hdn, fun st h hn d hm hne ho => ?_, fun m h hn => absurd (hm ▸ h) hn⟩
  rcases hst st h with h' | ⟨_, h'⟩
  · exact absurd h' hn
  · rw [hc]; exact h' d hm hne ho

/-- `Inv2` of such clauses, where the constructions and the reads are known. -/
theorem inv2_of_steps {s s' : St} (hs : Inv2 X s) (hn : s.next ≤ s'.next) (hm : s'.clauses.meanings = s.clauses.meanings)
    (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made) (hst : NewSteps X.made X.hid s.clauses s'.clauses)
    (hp : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames)
    (hb : ∀ x ∈ s'.builds, Known X s x.2) (hr : ∀ x ∈ s'.reads, Known X s x.2)
    (hk : ∀ x ∈ s'.clauses.guarded, hiddenTag x.2.2 = false → CallsKnown X s x.2.1)
    (hh : ∀ x ∈ s'.clauses.guarded, HeadsOk X s' x.2.1)
    (hpl : ∀ d ∈ s'.clauses.pathNames, ∀ n, X.idx d = some n → n < s'.next)
    (hdl : ∀ st ∈ defSteps X.made s'.clauses.defs, ∀ n, X.idx st.1 = some n → n < s'.next)
    (hgd : ∀ x ∈ s'.clauses.guarded, Free (Unclosed X s) x.1) : Inv2 X s' := by
  have hc : s'.clauses.closed = s.clauses.closed := by simp only [Clauses.closed, hm]
  have hcl : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed := fun _ h => by rw [hc]; exact h
  exact ⟨Nat.le_trans hs.start hn, hs.ranked.of_steps hm hst,
    fun d hd n hi hf => Nat.lt_of_lt_of_le (hs.below d (hc ▸ hd) n hi hf) hn, hs.mranked.of_meanings hm,
    fun x hx => Known.of_closed hcl hl hp (hb x hx), fun x hx => Known.of_closed hcl hl hp (hr x hx),
    fun d m hd hle hdc => hs.young d m hd (Nat.le_trans hn hle) (fun h => hdc (hcl d h)),
    fun x hx ht => (hk x hx ht).of_closed hcl hl hp, hh, hpl, hdl, fun x hx => free_unclosed_of_closed hcl (hgd x hx)⟩

/-- The same clauses. -/
theorem grows_of_clauses {k : Nat} {s s' : St} (hn : s.next ≤ s'.next) (hc : s'.clauses = s.clauses) : Grows X k s s' :=
  grows_of_steps hn (by rw [hc]) (by rw [hc]) (fun _ h => by rw [hc]; exact h)
    (fun _ h _ _ => by rw [hc] at h; exact h) (fun st h => .inl (by rw [hc] at h; exact h)) (fun _ h => by rw [hc]; exact h)
    (fun _ h hn => absurd (by rw [hc] at h; exact h) hn) (fun _ h hn => absurd (by rw [hc] at h; exact h) hn)

/-- A change of the clauses that keeps the guarded clauses, the paths and the meanings. -/
theorem okAt_modifyC {k : Nat} {s : St} (hs : Inv2 X s) {f : Clauses → Clauses} (hg : (f s.clauses).guarded = s.clauses.guarded)
    (hp : (f s.clauses).paths = s.clauses.paths) (hm : (f s.clauses).meanings = s.clauses.meanings)
    (hd : ∀ st ∈ defSteps X.made (f s.clauses).defs, st ∈ defSteps X.made s.clauses.defs ∨
      (st.1 ∉ s.clauses.closed ∧
        (∀ d, X.made d = true → d ≠ st.1 → Occurs d st.2 → d ∈ s.clauses.closed ∧ X.hid d = false) ∧
        ∀ n, X.idx st.1 = some n → n < s.next)) :
    OkAt X k s (G.modifyC f) (fun _ _ => True) := by
  rw [OkAt, modifyC_run]
  have hl : (f s.clauses).lhs X.made = s.clauses.lhs X.made := by simp only [Clauses.lhs, hg]
  have hst : NewSteps X.made X.hid s.clauses (f s.clauses) := by
    intro st h
    rw [Clauses.mem_steps, Clauses.keeps_congr hp, hg, hp] at h
    rcases h with h | ⟨h, hk⟩ | ⟨h, hk⟩
    · exact .inl (Clauses.mem_steps.mpr (.inl h))
    · exact .inl (Clauses.mem_steps.mpr (.inr (.inl ⟨h, hk⟩)))
    · rcases hd st h with h | h
      · exact .inl (Clauses.mem_steps.mpr (.inr (.inr ⟨h, hk⟩)))
      · exact .inr ⟨.inl h.1, h.2.1⟩
  have hll : ∀ d ∈ s.clauses.lhs X.made, d ∈ (f s.clauses).lhs X.made := fun _ h => by rw [hl]; exact h
  have hpp : ∀ d ∈ s.clauses.pathNames, d ∈ (f s.clauses).pathNames := fun _ h => by
    simp only [Clauses.pathNames, hp] at h ⊢; exact h
  exact ⟨inv2_of_steps (s' := { s with clauses := f s.clauses }) hs (Nat.le_refl _) hm hll hst hpp hs.builds hs.reads
    (by dsimp only; rw [hg]; exact hs.calls) (by dsimp only; rw [hg]; exact hs.heads)
    (by intro d hd; simp only [Clauses.pathNames, hp] at hd; exact hs.pathsLt d hd)
    (fun st h => (hd st h).elim (hs.defsLt st) (·.2.2)) (by dsimp only; rw [hg]; exact hs.guards),
    grows_of_steps (Nat.le_refl _) hm (by dsimp only; rw [hg]) hll
      (fun d h _ _ => by dsimp only at h; rw [hl] at h; exact h) hst hpp
      (fun q h hn => absurd (by rw [hp] at h; exact h) hn)
      (fun st h hn => ((hd st h).resolve_left hn).1), trivial⟩

theorem okAt_outside {k : Nat} {s : St} (hs : Inv2 X s) (e : SmtTerm) :
    OkAt X k s (G.outside e) (fun _ _ => True) :=
  okAt_modifyC hs rfl rfl rfl (fun _ h => .inl h)

theorem mem_defSteps {mk : native_String → Bool} {ds : List (SmtTerm × Tag)} {st : native_String × SmtTerm}
    (h : st ∈ defSteps mk ds) : ∃ x ∈ ds, ∃ c T rhs, x.1 = .eq (.UConst c T) rhs ∧ mk c = true ∧ st = (c, x.1) := by
  unfold defSteps at h
  rw [List.mem_filterMap] at h
  obtain ⟨x, hx, hxs⟩ := h
  refine ⟨x, hx, ?_⟩
  split at hxs
  · rename_i c T rhs heq
    split at hxs
    · cases hxs; exact ⟨c, T, rhs, heq, by assumption, by rw [heq]⟩
    · cases hxs
  · cases hxs

theorem defSteps_append (mk : native_String → Bool) (ds ds' : List (SmtTerm × Tag)) :
    defSteps mk (ds ++ ds') = defSteps mk ds ++ defSteps mk ds' := by
  simp only [defSteps, List.filterMap_append]

/-- A definition that is no equation of a symbol of the instance adds no step. -/
theorem okAt_defn {k : Nat} {s : St} (hs : Inv2 X s) (e : SmtTerm) (t : Tag)
    (he : ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = false) : OkAt X k s (G.defn e t) (fun _ _ => True) :=
  okAt_modifyC hs rfl rfl rfl fun st h => by
    rw [defSteps_append, List.mem_append] at h
    rcases h with h | h
    · exact .inl h
    · obtain ⟨x, hx, c, T, rhs, hxe, hc, -⟩ := mem_defSteps h
      simp only [List.mem_singleton] at hx; subst hx
      rw [he c T rhs hxe] at hc; cases hc

/-- The definition `(= c rhs)` of a symbol whose meaning isn't stored, by what mentions only symbols
whose meanings are. -/
theorem okAt_defnEq {k : Nat} {s : St} (hs : Inv2 X s) {c : native_String} {T : SmtType} {rhs : SmtTerm} (t : Tag)
    (hc : c ∉ s.clauses.closed) (hrhs : Free (Unclosed X s) rhs) (hi : ∀ n, X.idx c = some n → n < s.next) :
    OkAt X k s (G.defn (.eq (.UConst c T) rhs) t) (fun _ _ => True) :=
  okAt_modifyC hs rfl rfl rfl fun st h => by
    rw [defSteps_append, List.mem_append] at h
    rcases h with h | h
    · exact .inl h
    · obtain ⟨x, hx, c', T', rhs', hxe, _, rfl⟩ := mem_defSteps h
      simp only [List.mem_singleton] at hx; subst hx
      dsimp only at hxe
      cases hxe
      refine .inr ⟨hc, fun d hd hne ho => ?_, hi⟩
      rcases occurs_eq ho with ho | ho
      · exact absurd (occurs_uconst ho) hne
      · exact seen_of_occurs hd hrhs ho

/-- What the instance needs of the blockers and of its fresh symbols. -/
structure Good2 (o : Ops) (X : Ctx) : Prop where
  leaf : ∀ t, X.isB t → ∃ s T, t = SmtTerm.UConst s T
  name : ∀ d T T', X.isB (.UConst d T) → X.isB (.UConst d T')
  fresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T ∧ X.idx d = some n
  freshB : ∀ n, X.isB (o.fresh n "b" .Bool)
  freshNotB : ∀ n pfx T, pfx ≠ "b" → ¬ X.isB (o.fresh n pfx T)
  /-- the free symbols are those of the free prefixes -/
  kind : ∀ n pfx T d, o.fresh n pfx T = .UConst d T → X.free d = freePfx pfx
  guard : ∀ (P : SmtTerm → Prop), Leafy P → ∀ t g, o.guard t = some g → Free P t → Free P g
  /-- the invariant of a construction mentions only what it and its symbol do -/
  inv : ∀ (P : SmtTerm → Prop), Leafy P → ∀ res v i, o.invariant res v = some i → Free P res →
    Free P v → Free P i
  /-- the class of a construction of a quotient mentions only what the construction does -/
  cls : ∀ (P : SmtTerm → Prop), Leafy P → ∀ res c, o.classOf res = some c → Free P res → Free P c
  /-- the value that a read of a representative is of is a part of it -/
  quotArg : ∀ (P : SmtTerm → Prop), Leafy P → ∀ e x, o.quotArg e = some x → Free P e → Free P x
  /-- a read of a representative mentions only what it and the representation do -/
  reselect : ∀ (P : SmtTerm → Prop), Leafy P → ∀ e r, Free P e → Free P r → Free P (o.reselect e r)
  /-- the read of a representative of a value mentions only what the value does -/
  repSel : ∀ (P : SmtTerm → Prop), Leafy P → ∀ re, Free P re → Free P (o.repSel re)
  /-- the call of an equivalence mentions only what the equality and the representatives do -/
  eqv : ∀ (P : SmtTerm → Prop), Leafy P → ∀ e r1 r2, Free P e → Free P r1 → Free P r2 →
    Free P (o.eqvCall e r1 r2)
  /-- the assumptions lifted out of a quantifier, and what is left of it, are parts of it -/
  lift : ∀ (P : SmtTerm → Prop), Leafy P → ∀ e, Free P e → (∀ a ∈ (o.liftAsm e).1, Free P a) ∧ Free P (o.liftAsm e).2
  /-- what the refinement of a call typed by truth says is made of the call and of the names of its declaration
  (`D`: the function's templates bring their own called functions, literals and binders), which are no symbols that
  the instance makes and no blockers -/
  truth : ∀ t h f, o.truthOf t = some (h, f) → ∃ D : native_String → Prop,
    (∀ d, D d → X.made d = false ∧ ∀ T, ¬ X.isB (.UConst d T)) ∧ MadeOf D t h ∧ MadeOf D t f
  /-- the calls are those of the context, which are applications -/
  call : ∀ t, o.fnCall t = X.isCall t
  /-- whether an application is a call depends only on its function and its number of arguments -/
  callSpine : ∀ t t', (spineOf t).1 = (spineOf t').1 → (spineOf t).2.length = (spineOf t').2.length →
    X.isCall t = X.isCall t'
  /-- the function of a call is a constant that is no fresh symbol, and that the instance doesn't make -/
  callHead : ∀ t, X.isCall t = true → ∃ f T, (spineOf t).1 = .UConst f T ∧ X.made f = false ∧
    ∀ n pfx T', o.fresh n pfx T' ≠ .UConst f T
  /-- the fresh symbols are told apart by their numbers and prefixes -/
  freshInj : ∀ n m p q T T', o.fresh n p T = o.fresh m q T' → n = m ∧ p = q
  /-- the name of a fresh symbol tells its prefix, whatever its sort -/
  freshName : ∀ n m p q T T' (d : native_String), o.fresh n p T = .UConst d T → o.fresh m q T' = .UConst d T' → p = q

theorem ck_of_isB {o : Ops} (hG : Good2 o X) {s : St} {w : SmtTerm} (h : X.isB w) : CallsKnown X s w := by
  obtain ⟨d, T, rfl⟩ := hG.leaf _ h; exact .uconst

theorem bad_leaf {o : Ops} (hG : Good2 o X) (s : St) : Leafy (Bad X s) :=
  fun u hu => hu.elim (fun h => Leafy.of_uconst hG.leaf u h.1) fun hu => hu.elim (unclosed_leaf s u)
    fun ⟨_, _, e, _⟩ => by subst e; exact ⟨by simp [argsOf], fun _ h => nomatch h⟩

/-- **A term made of a known term and of names that are no symbols of the instance and no blockers is known.** -/
theorem MadeOf.known {o : Ops} (hG : Good2 o X) {s : St} {D : native_String → Prop} {t h : SmtTerm}
    (hm : MadeOf D t h) (hD : ∀ d, D d → X.made d = false ∧ ∀ T, ¬ X.isB (.UConst d T)) (ht : Known X s t) :
    Known X s h :=
  free_of_subF fun u hu hb => by
    rcases hb with ⟨hB, hnp⟩ | ⟨h1, h2, d, hn, hmade, hc⟩ | hS
    · obtain ⟨d, T, rfl⟩ := hG.leaf u hB
      rcases hm.parts d T hu with hd | hs
      · exact (hD d hd).2 T hB
      · exact ht.subF hs (.inl ⟨hB, hnp⟩)
    · rcases hm.names d (mentionsName_of_subF hu hn) with hd | ht'
      · rw [(hD d hd).1] at hmade; cases hmade
      · obtain ⟨v, hv, hv0, hvn⟩ := leaf_of_mentionsName ht'
        refine ht.subF hv (.inr (.inl ⟨hv0, fun b hb => ?_, d, hvn, hmade, hc⟩))
        subst hb; simp [mentionsName] at hvn
    · have hS' := hS
      obtain ⟨d, T, rfl, hmade, -⟩ := hS'
      rcases hm.parts d T hu with hd | hs
      · rw [(hD d hd).1] at hmade; cases hmade
      · exact ht.subF hs (.inr (.inr hS))

/-- A fresh symbol: made by the instance, of the next number, of no stored meaning. -/
structure FreshAt (X : Ctx) (s : St) (r : SmtTerm) (d : native_String) (T : SmtType) : Prop where
  eq : r = .UConst d T
  idx : X.idx d = some s.next
  made : X.made d = true
  notClosed : d ∉ s.clauses.closed
  vis : X.hid d = false

theorem Ctx.free_of_made {d : native_String} (h : X.made d = true) : X.free d = false := by
  unfold Ctx.made at h
  split at h
  · cases hf : X.free d <;> simp_all
  · cases h

theorem HeadsOk.of_known {s : St} (hs : Inv2 X s) {e : SmtTerm} (h : Known X s e) : HeadsOk X s e := by
  intro c T rhs he hm n hn
  subst he
  have hu : Known X s (.UConst c T) := h.arg (by simp [argsOf])
  have hcl : c ∈ s.clauses.closed := by
    refine Classical.byContradiction fun hn' => hu.not (.inr (.inl ⟨by simp [argsOf], (fun _ h => by cases h), c,
      by simp [mentionsName], hm, .inl hn'⟩))
  exact hs.below c hcl n hn (Ctx.free_of_made hm)

theorem head_of_guardedSteps {mk : native_String → Bool} (gs : List (SmtTerm × SmtTerm × Tag)) :
    ∀ st ∈ guardedSteps mk gs, ∃ x ∈ gs, ∃ T rhs, x.2.1 = .eq (.UConst st.1 T) rhs := by
  unfold guardedSteps
  suffices ∀ (ys : List (SmtTerm × SmtTerm × Tag)) (acc : List (native_String × SmtTerm)), (∀ y ∈ ys, y ∈ gs) →
      (∀ st ∈ acc, ∃ x ∈ gs, ∃ T rhs, x.2.1 = .eq (.UConst st.1 T) rhs) →
      ∀ st ∈ ys.foldl (addStep mk) acc, ∃ x ∈ gs, ∃ T rhs, x.2.1 = .eq (.UConst st.1 T) rhs from
    this gs [] (fun _ h => h) (by simp)
  intro ys
  induction ys with
  | nil => intro acc _ h; exact h
  | cons y ys ih =>
    intro acc hy h
    refine ih _ (fun z hz => hy z (List.mem_cons_of_mem _ hz)) fun st hst => ?_
    rcases mem_addStep hst with hst | ⟨c, T, rhs, he, _, _, rfl⟩
    · exact h st hst
    · exact ⟨y, hy y (List.mem_cons_self ..), T, rhs, he⟩

/-- The symbols that the guarded clauses define were made before. -/
theorem Inv2.lhs_lt {s : St} (hs : Inv2 X s) {c : native_String} (hc : c ∈ s.clauses.lhs X.made) (hm : X.made c = true)
    {n : Nat} (hn : X.idx c = some n) : n < s.next := by
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hc
  obtain ⟨x, hx, T, rhs, he⟩ := head_of_guardedSteps _ st hst
  exact hs.heads x hx st.1 T rhs he hm n hn

theorem HeadsOk.of_fresh {s sf : St} {r rhs e : SmtTerm} {d : native_String} {T : SmtType} (hf : FreshAt X sf r d T)
    (hlt : sf.next < s.next) (he : e = .eq r rhs) : HeadsOk X s e := by
  intro c T' rhs' he' _ n hn
  rw [he, hf.eq] at he'; cases he'
  rw [hf.idx] at hn; cases hn; exact hlt

theorem fresh_run (o : Ops) (pfx : String) (T : SmtType) (s : St) :
    G.fresh o pfx T s = (o.fresh s.next pfx T, { s with next := s.next + 1 }) := rfl

theorem okAt_fresh {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (pfx : String) (T : SmtType)
    (hpfx : freePfx pfx = false := by decide) :
    OkAt X k s (G.fresh o pfx T)
      (fun s' r => ∃ d, FreshAt X s r d T ∧ s'.next = s.next + 1 ∧ s'.clauses = s.clauses ∧ r = o.fresh s.next pfx T) := by
  obtain ⟨d, hd, hi⟩ := hG.fresh s.next pfx T
  have hdc : d ∉ s.clauses.closed := fun h => by have := hs.below d h _ hi (by rw [hG.kind _ _ _ _ hd, hpfx]); omega
  have hy := hs.young d _ hi (Nat.le_refl _) hdc
  have hmk : X.made d = true := by simp [Ctx.made, hi, hs.start, hG.kind _ _ _ _ hd, hpfx, hy.1]
  rw [OkAt, fresh_run]
  refine ⟨⟨by show X.k0 ≤ s.next + 1; have := hs.start; omega, hs.ranked,
      fun d' h n hn hf => by have := hs.below d' h n hn hf; show n < s.next + 1; omega, hs.mranked,
      hs.builds, hs.reads, fun d' m hm hle hdc => hs.young d' m hm (by show s.next ≤ m; change s.next + 1 ≤ m at hle; omega) hdc,
      hs.calls, fun x hx => (hs.heads x hx).grows (Nat.le_succ _),
      fun d h n hn => Nat.lt_succ_of_lt (hs.pathsLt d h n hn),
      fun st h n hn => Nat.lt_succ_of_lt (hs.defsLt st h n hn), hs.guards⟩,
    grows_of_clauses (by show s.next ≤ s.next + 1; omega) rfl,
    d, ⟨hd, hi, hmk, hdc, hy.2⟩,
    rfl, rfl, rfl⟩

theorem guarded_run (b e : SmtTerm) (t : Tag) (s : St) :
    G.guarded b e t s = ((), { s with clauses := { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } }) := rfl


/-- **A guarded clause keeps the steps ranked**, on a path whose symbols' meanings are stored, when it
mentions no symbol whose meaning isn't stored, or defines a symbol that is no blocker by what
mentions none, or is no equation, or defines the blocker of a path, of which the checker reads no step
but the path. -/
theorem okAt_guarded' {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) {g e : SmtTerm} (t : Tag)
    (hg : Free (Unclosed X s) g)
    (he : Known X s e ∨ (∃ c T rhs, e = .eq (.UConst c T) rhs ∧ (∀ T', ¬ X.isB (.UConst c T')) ∧
      (c ∈ s.clauses.closed → c ∈ s.clauses.lhs X.made) ∧ Free (Unclosed X s) rhs) ∨ ¬ EqForm X e ∨
      ∃ c T rhs, e = .eq (.UConst c T) rhs ∧ c ∈ s.clauses.pathNames)
    (hk : hiddenTag t = false → CallsKnown X s e) (hh : HeadsOk X s e) :
    OkAt X k s (G.guarded g e t)
      (fun s' _ => ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = true → c ∈ s'.clauses.lhs X.made) := by
  rw [OkAt, guarded_run]
  have hsteps : ∀ st ∈ ({ s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } : Clauses).steps X.made,
      st ∈ s.clauses.steps X.made ∨ ∃ c T rhs, e = .eq (.UConst c T) rhs ∧ X.made c = true ∧
        c ∉ s.clauses.lhs X.made ∧ c ∉ s.clauses.pathNames ∧ st = (c, stepTerm (g, e, t)) := by
    intro st hst
    rw [Clauses.mem_steps] at hst
    dsimp only at hst
    simp only [guardedSteps_append] at hst
    rcases hst with h | ⟨h, hk⟩ | ⟨h, hk⟩
    · exact .inl (Clauses.mem_steps.mpr (.inl h))
    · rcases mem_addStep h with h | ⟨c, T, rhs, he', hc, hnl, rfl⟩
      · exact .inl (Clauses.mem_steps.mpr (.inr (.inl ⟨h, hk⟩)))
      · exact .inr ⟨c, T, rhs, he', hc, hnl, by simpa [Clauses.keeps, Clauses.pathNames] using hk, rfl⟩
    · exact .inl (Clauses.mem_steps.mpr (.inr (.inr ⟨h, hk⟩)))
  have hlhs : ∀ d ∈ s.clauses.lhs X.made,
      d ∈ ({ s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } : Clauses).lhs X.made := by
    intro d hd
    simp only [Clauses.lhs, guardedSteps_append] at hd ⊢
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact List.mem_map_of_mem (addStep_sub hq)
  -- a symbol that the clause defines anew is none whose meaning is stored, and its step mentions only
  -- symbols whose meaning is
  have hnew : ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = true → c ∉ s.clauses.lhs X.made →
      c ∉ s.clauses.pathNames → c ∉ s.clauses.closed ∧ Free (Unclosed X s) rhs := by
    intro c T rhs he' hc hnl hnp
    rcases he with he | ⟨c', T', rhs', he'', hnb, hcl, hr⟩ | he | ⟨c', T', rhs', he'', hp⟩
    · subst he'
      have hu : Free (Bad X s) (.UConst c T) := he.arg (by simp [argsOf])
      refine ⟨fun h => ?_, Free.mono (fun _ h => .inr (.inl h)) (he.arg (by simp [argsOf]))⟩
      by_cases hb : ∃ T', X.isB (.UConst c T')
      · obtain ⟨T', hb⟩ := hb
        exact hu.not (.inl ⟨hG.name c T' T hb, fun ⟨d, T'', e, hd⟩ => by cases e; exact hnp hd⟩)
      · exact hu.not (.inr (.inr ⟨c, T, rfl, hc, h, hnl, fun T' h' => hb ⟨T', h'⟩⟩))
    · rw [he'] at he''; cases he''
      exact ⟨fun h => hnl (hcl h), hr⟩
    · exact absurd ⟨c, T, rhs, he', hc⟩ he
    · rw [he'] at he''; cases he''
      exact absurd hp hnp
  have hst : NewSteps X.made X.hid s.clauses { s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } := by
    intro st hst
    rcases hsteps st hst with h | ⟨c, T, rhs, rfl, hc, hnl, hnp, rfl⟩
    · exact .inl h
    · obtain ⟨hcl, hr⟩ := hnew c T rhs rfl hc hnl hnp
      refine .inr ⟨.inl hcl, fun d hd hne ho => ?_⟩
      rcases occurs_stepTerm ho with ho | ho
      · exact seen_of_occurs hd hg ho
      · rcases occurs_eq ho with ho | ho
        · exact absurd (occurs_uconst ho) hne
        · exact seen_of_occurs hd hr ho
  have hlc : ∀ d ∈ ({ s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } : Clauses).lhs X.made,
      d ∈ s.clauses.closed → d ∉ s.clauses.pathNames → d ∈ s.clauses.lhs X.made := by
    intro d hd hdc hdp
    simp only [Clauses.lhs, guardedSteps_append] at hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    rcases mem_addStep hq with hq | ⟨c, T, rhs, he', hc, hnl, rfl⟩
    · exact List.mem_map_of_mem hq
    · exact absurd hdc (hnew c T rhs he' hc (by simpa [Clauses.lhs] using hnl) hdp).1
  refine ⟨inv2_of_steps (s' := { s with clauses := { s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } })
      hs (Nat.le_refl _) rfl hlhs hst (fun _ h => h) hs.builds hs.reads (fun x hx ht => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hs.calls x hx ht
        · simp only [List.mem_singleton] at hx; subst hx; exact hk ht) (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hs.heads x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact hh) hs.pathsLt hs.defsLt (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hs.guards x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact hg),
    grows_of_steps (Nat.le_refl _) rfl (List.prefix_append _ _) hlhs hlc hst (fun _ h => h)
      (fun _ h hn => absurd h hn) (fun _ h hn => absurd h hn), fun c T rhs he' hc => ?_⟩
  simp only [Clauses.lhs, guardedSteps_append]
  exact lhs_addStep (x := (g, e, t)) he' hc

/-- **A guarded clause keeps the steps ranked**, on a path whose symbols' meanings are stored, when it
mentions no symbol whose meaning isn't stored, or defines a symbol that is no blocker by what
mentions none, or is no equation. -/
theorem okAt_guarded {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) {g e : SmtTerm} (t : Tag)
    (hg : Free (Unclosed X s) g)
    (he : Known X s e ∨ (∃ c T rhs, e = .eq (.UConst c T) rhs ∧ (∀ T', ¬ X.isB (.UConst c T')) ∧
      (c ∈ s.clauses.closed → c ∈ s.clauses.lhs X.made) ∧ Free (Unclosed X s) rhs) ∨ ¬ EqForm X e)
    (hk : hiddenTag t = false → CallsKnown X s e) (hh : HeadsOk X s e) :
    OkAt X k s (G.guarded g e t)
      (fun s' _ => ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = true → c ∈ s'.clauses.lhs X.made) :=
  okAt_guarded' hG hs t hg (he.imp_right fun h => h.imp_right .inl) hk hh

theorem meaning_run (l r : SmtTerm) (s : St) :
    G.meaning l r s = if l == r then ((), s) else
      ((), { s with clauses := { s.clauses with meanings := s.clauses.meanings ++ [(l, r)] } }) := by
  unfold G.meaning; split <;> rfl

theorem lt_of_not_made {d : native_String} (hd : X.made d = false) (hf : X.free d = false)
    (hr : X.res d = false) {n : Nat} (hn : X.idx d = some n) : n < X.k0 := by
  simp only [Ctx.made, hn, hf, hr, Bool.not_false, Bool.and_true, decide_eq_false_iff_not, Nat.not_le] at hd
  exact hd

/-- **Storing a meaning keeps the state**, of a symbol made before, from the number `k` on, whether or
not a step defines it. -/
theorem okAt_meaningU {k : Nat} {s : St} (hs : Inv2 X s) (l r : SmtTerm)
    (hl : ∀ d T, l = .UConst d T → X.made d = true → ∀ n, X.idx d = some n → n < s.next ∧ k ≤ n)
    (hr : Free (Unclosed X s) r) :
    OkAt X k s (G.meaning l r) (fun s' _ => (l ≠ r → ∀ d T, l = .UConst d T → d ∈ s'.clauses.closed) ∧
      (l ≠ r → s'.clauses.closed = s.clauses.closed ++ (nameOf l).toList)) := by
  rw [OkAt, meaning_run]
  by_cases he : (l == r) = true
  · simp only [he, ↓reduceIte]
    exact ⟨hs, Grows.refl k s, fun h => absurd (eq_of_beq he) h, fun h => absurd (eq_of_beq he) h⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hc := closed_append s.clauses (l, r)
    have hnew : ∀ d ∈ (nameOf l).toList, ∃ T, l = .UConst d T := by
      intro d hd
      unfold nameOf at hd
      split at hd
      · next d' T => simp only [Option.toList_some, List.mem_singleton] at hd; exact ⟨T, by rw [hd]⟩
      · simp at hd
    have hcl : ∀ d ∈ s.clauses.closed, d ∈ (s.clauses.closed ++ (nameOf l).toList) :=
      fun d h => List.mem_append_left _ h
    have hm : ∀ d, X.made d = true → Occurs d (l, r).2 → nameOf (l, r).1 ≠ some d →
        d ∈ s.clauses.closed ∧ X.hid d = false :=
      fun d hd ho _ => seen_of_occurs hd hr ho
    refine ⟨⟨hs.start, let ⟨ρ, B, h⟩ := hs.ranked; ⟨_, _, h.meaning _ hm⟩, fun d hd n hn hf => ?_,
      hs.mranked.append _ fun d hd ho _ => mem_closed_of_occurs hd hr ho,
      fun x hx => Known.of_closed (fun d h => by dsimp only; rw [hc]; exact hcl d h) (by exact fun _ h => h)
        (by exact fun _ h => h) (hs.builds x hx),
      fun x hx => Known.of_closed (fun d h => by dsimp only; rw [hc]; exact hcl d h) (by exact fun _ h => h)
        (by exact fun _ h => h) (hs.reads x hx), fun d m hd hle hdc => hs.young d m hd hle (fun h => hdc (by
          dsimp only; rw [hc]; exact List.mem_append_left _ h)),
      fun x hx ht => (hs.calls x hx ht).of_closed (fun d h => by dsimp only; rw [hc]; exact hcl d h)
        (by exact fun _ h => h) (by exact fun _ h => h), hs.heads, hs.pathsLt, hs.defsLt,
      fun x hx => free_unclosed_of_closed (fun d h => by dsimp only; rw [hc]; exact hcl d h) (hs.guards x hx)⟩,
      ⟨Nat.le_refl _, ⟨_, hc, fun d hd hm n hn => ?_⟩, fun _ h => h, List.prefix_refl _, fun _ h _ _ => h,
        fun ρ B h => ⟨_, _, h.meaning _ hm, Nat.le_succ _, fun d hd hh => by simp [bumpRank, hd, hh],
          fun d _ hd hh => by simp only [bumpRank, hd, false_and, ↓reduceIte]; split <;> omega⟩, fun _ h => h,
        GrowsNew.of_eq X rfl rfl rfl fun m hm' hn d hd hne ho => by
          dsimp only at hm'
          rcases List.mem_append.mp hm' with h | h
          · exact absurd h hn
          · simp only [List.mem_singleton] at h; subst h
            have := seen_of_occurs hd hr ho
            exact ⟨by dsimp only; rw [hc]; exact List.mem_append_left _ this.1, this.2⟩⟩,
        fun _ d T e => ?_, fun _ => hc⟩
    · dsimp only at hd; rw [hc] at hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hs.below d hd n hn hf
      · obtain ⟨T, e⟩ := hnew d hd
        cases hm : X.made d
        · by_cases hr : X.res d = true
          · by_cases hdc : d ∈ s.clauses.closed
            · exact hs.below d hdc n hn hf
            · exact Classical.byContradiction fun hlt => by
                have := (hs.young d n hn (Nat.le_of_not_lt hlt) hdc).1; rw [hr] at this; cases this
          · have := lt_of_not_made hm hf (by simpa using hr) hn; have := hs.start; exact Nat.lt_of_lt_of_le ‹_› this
        · exact (hl d T e hm n hn).1
    · obtain ⟨T, e⟩ := hnew d hd
      exact (hl d T e hm n hn).2
    · rw [hc, e]; simp [nameOf]

/-- **Storing a meaning keeps the state**, of a symbol made before, from the number `k` on, of which a
guarded clause is a step unless it is a blocker. -/
theorem okAt_meaning {k : Nat} {s : St} (hs : Inv2 X s) (l r : SmtTerm)
    (hl : ∀ d T, l = .UConst d T → X.made d = true → (∀ n, X.idx d = some n → n < s.next ∧ k ≤ n) ∧
      ((∃ T', X.isB (.UConst d T')) ∨ d ∈ s.clauses.lhs X.made)) (hr : Free (Unclosed X s) r) :
    OkAt X k s (G.meaning l r) (fun s' _ => (l ≠ r → ∀ d T, l = .UConst d T → d ∈ s'.clauses.closed) ∧
      (l ≠ r → s'.clauses.closed = s.clauses.closed ++ (nameOf l).toList)) :=
  okAt_meaningU hs l r (fun d T e hm => (hl d T e hm).1) hr

theorem okAt_bind' {α β : Type} {k k' : Nat} {s : St} {m : G α} {f : α → G β} {Q : St → α → Prop}
    {R : St → β → Prop} (hm : OkAt X k' s m Q) (hk : k ≤ k')
    (hf : ∀ s1 a, Inv2 X s1 → Grows X k' s s1 → Q s1 a → OkAt X k s1 (f a) R) : OkAt X k s (m >>= f) R := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨h4, h5, h6⟩ := hf _ _ h1 h2 h3
  exact ⟨h4, (h2.weaken hk).trans h5, h6⟩

/-- **A path keeps the state**: the definition of a blocker made before, from the number `k` on, of
no stored meaning, on a path and under a condition that mention no symbol of no stored meaning. -/
theorem okAt_define {k : Nat} {s : St} (hs : Inv2 X s) {g id cond : SmtTerm} {b : native_String} {T : SmtType}
    (cs role : String) (he : id = .UConst b T) (hm : X.made b = true) (hnc : b ∉ s.clauses.closed)
    (hi : ∀ n, X.idx b = some n → n < s.next ∧ k ≤ n) (hB : X.isB id)
    (hg : Free (Unclosed X s) g) (hc : Free (Unclosed X s) cond) :
    OkAt X k s (G.define g id cond cs role) (fun s' _ => s'.clauses.closed = s.clauses.closed ++ [b]) := by
  unfold G.define
  have hand : Free (Unclosed X s) (andC [g, cond]) := free_andC (unclosed_leaf s) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hg
    · exact hc)
  let s1 : St := { s with clauses := { s.clauses with paths := s.clauses.paths ++ [(id, g, cond, (cs, role))] } }
  have hc1 : s1.clauses.closed = s.clauses.closed := rfl
  have hl1 : s1.clauses.lhs X.made = s.clauses.lhs X.made := rfl
  have hp1 : ∀ d ∈ s.clauses.pathNames, d ∈ s1.clauses.pathNames := fun _ h => by
    simp only [s1, Clauses.pathNames, List.filterMap_append, List.mem_append]; exact .inl h
  have h1 : OkAt X k s (G.modifyC fun c => { c with paths := c.paths ++ [(id, g, cond, (cs, role))] })
      (fun s' _ => s' = s1) := by
    rw [OkAt, modifyC_run]
    have hst : NewSteps X.made X.hid s.clauses s1.clauses := by
      intro st hst
      rw [Clauses.mem_steps] at hst
      simp only [s1, pathSteps_append, List.mem_append] at hst
      rcases hst with (hst | hst) | ⟨hst, hk⟩ | ⟨hst, hk⟩
      · exact .inl (Clauses.mem_steps.mpr (.inl hst))
      · rw [he] at hst
        simp only [nameOf, Option.map_some, Option.toList_some, List.mem_singleton] at hst
        subst hst
        refine .inr ⟨.inl hnc, fun d hd hne ho => ?_⟩
        rcases occurs_eq ho with ho | ho
        · exact absurd (occurs_uconst ho) hne
        · exact seen_of_occurs hd hand ho
      · exact .inl (Clauses.mem_steps.mpr (.inr (.inl ⟨hst, Clauses.keeps_of_sub hp1 hk⟩)))
      · exact .inl (Clauses.mem_steps.mpr (.inr (.inr ⟨hst, Clauses.keeps_of_sub hp1 hk⟩)))
    exact ⟨inv2_of_steps (s' := s1) hs (Nat.le_refl _) rfl (fun _ h => h) hst hp1 hs.builds hs.reads hs.calls hs.heads (by
      intro d hd n hn
      simp only [s1, Clauses.pathNames, List.filterMap_append, List.mem_append] at hd
      rcases hd with hd | hd
      · exact hs.pathsLt d hd n hn
      · simp [he, nameOf] at hd; subst hd; exact (hi n hn).1) hs.defsLt hs.guards,
      grows_of_steps (s' := s1) (Nat.le_refl _) rfl (List.prefix_refl _) (fun _ h => h) (fun _ h _ _ => h) hst hp1
        (fun q hq hn d hd => by
          simp only [s1, List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact absurd hq hn
          · simp [he, nameOf] at hd; subst hd; exact hnc)
        (fun _ h hn => absurd h hn), rfl⟩
  refine okAt_bind h1 fun s2 _ hs2 g2 e2 => ?_
  subst e2
  refine okAt_mono (okAt_meaning hs2 id _ (fun d T' e hm' => ?_) (free_unclosed_grows g2 hand)) fun s' _ h => ?_
  · rw [he] at e; cases e
    exact ⟨hi, .inl ⟨T, he ▸ hB⟩⟩
  · have hne : id ≠ andC [g, cond] := by
      intro e
      have := hand.not
      rw [← e, he] at this
      exact this (unclosed_uconst hm hnc)
    rw [h.2 hne, hc1, he]; rfl

theorem notB_fresh {o : Ops} (hG : Good2 o X) {n : Nat} {pfx : String} {T : SmtType} (hp : pfx ≠ "b")
    {d : native_String} (he : o.fresh n pfx T = .UConst d T) : ∀ T', ¬ X.isB (.UConst d T') :=
  fun T' h => hG.freshNotB n pfx T hp (he ▸ hG.name d T' T h)

/-- A symbol that the instance doesn't make and that is no blocker is known. -/
theorem known_notMade {s : St} {d : native_String} {T : SmtType} (hb : ∀ T', ¬ X.isB (.UConst d T'))
    (hm : X.made d = false) : Known X s (.UConst d T) :=
  free_uconst fun h => by
    rcases h with h | ⟨_, _, d', hn, hm', _⟩ | ⟨d', T', e, hm', _⟩
    · exact hb T h.1
    · have := occurs_uconst (d := d') (c := d) (T := T) hn
      subst this; rw [hm] at hm'; cases hm'
    · cases e; rw [hm] at hm'; cases hm'

/-- **A fresh free symbol keeps the state**: no symbol of the instance, it is known. -/
theorem okAt_freshFree {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (pfx : String) (T : SmtType)
    (hb : pfx ≠ "b") (hpfx : freePfx pfx = true) :
    OkAt X k s (G.fresh o pfx T) (fun s' r => (∀ s'', Known X s'' r) ∧ s'.next = s.next + 1 ∧
      s'.clauses = s.clauses ∧ ∃ d, r = .UConst d T ∧ X.made d = false ∧ ∀ T', ¬ X.isB (.UConst d T')) := by
  obtain ⟨d, hd, hi⟩ := hG.fresh s.next pfx T
  have hmk : X.made d = false := by simp [Ctx.made, hi, hG.kind _ _ _ _ hd, hpfx]
  have hnb := notB_fresh hG hb hd
  rw [OkAt, fresh_run]
  refine ⟨⟨by show X.k0 ≤ s.next + 1; have := hs.start; omega, hs.ranked,
      fun d' h n hn hf => by have := hs.below d' h n hn hf; show n < s.next + 1; omega, hs.mranked,
      hs.builds, hs.reads, fun d' m hm hle hdc => hs.young d' m hm (by show s.next ≤ m; change s.next + 1 ≤ m at hle; omega) hdc,
      hs.calls, fun x hx => (hs.heads x hx).grows (Nat.le_succ _),
      fun d h n hn => Nat.lt_succ_of_lt (hs.pathsLt d h n hn),
      fun st h n hn => Nat.lt_succ_of_lt (hs.defsLt st h n hn), hs.guards⟩,
    grows_of_clauses (by show s.next ≤ s.next + 1; omega) rfl,
    fun s'' => by rw [hd]; exact known_notMade hnb hmk, rfl, rfl, d, hd, hmk, hnb⟩

/-- **The floor keeps the state**: its symbol is free, so it is known. -/
theorem okAt_floor {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) {e : SmtTerm} (he : Known X s e)
    (T : SmtType) : OkAt X k s (G.floor o e T) (fun s' r => Known X s' r) :=
  okAt_bind (okAt_outside hs e) fun _ _ hs1 g1 _ => by
    split
    · exact okAt_pure hs1 (he.grows g1)
    · exact okAt_mono (okAt_freshFree hG hs1 "floor" T (by decide) (by decide)) fun _ _ h => h.1 _


/-- **A failure keeps the state**, on a path and of a condition that mention no symbol of no stored
meaning. -/
theorem okAt_failure {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {g c : SmtTerm} (cs : String) (hg : Free (Unclosed X s) g) (hc : Known X s c) :
    OkAt X k s (G.failure o g c cs) (fun _ _ => True) := by
  unfold G.failure
  split
  · exact okAt_mono (okAt_guarded hG hs _ hg (.inl hc) (fun _ => CallsKnown.of_known hc) (.of_known hs hc)) fun _ _ _ => trivial
  · refine okAt_bind (okAt_fresh hG hs "fail" .Bool) fun s1 f hs1 g1 ⟨d, hf, hn, hc1, hfe⟩ => ?_
    refine okAt_bind' (okAt_modifyC (k := s1.next) hs1 rfl rfl rfl (fun _ h => .inl h)) (by rw [hn]; omega)
      fun s2 _ hs2 g2 _ => ?_
    have g12 := g1.trans (g2.weaken (by rw [hn]; omega))
    refine okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows g12 hg)
      (.inr (.inl ⟨d, .Bool, _, by rw [hf.eq], notB_fresh hG (by decide) (hfe ▸ hf.eq),
        fun h => absurd h (g2.not_closed (hc1 ▸ hf.notClosed) hf.made hf.idx (by rw [hn]; omega)),
        free_not (unclosed_leaf s2) ((hc.grows g12).unclosed)⟩)) (fun _ => by rw [hf.eq]; exact .eqC (.not (.of_known (hc.grows g12)))) (.of_fresh hf (by have := g2.next; omega) rfl)) fun s3 _ hs3 g3 hl3 => ?_
    have hlhs := hl3 d .Bool _ (by rw [hf.eq]) hf.made
    have g13 := g12.trans g3
    refine okAt_bind (okAt_meaning hs3 f _ (fun d' T' e hm => ?_) (free_andC (unclosed_leaf s3) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact free_unclosed_grows g13 hg
      · exact free_not (unclosed_leaf s3) ((hc.grows g13).unclosed)))) fun s4 _ hs4 _ _ => okAt_defn hs4 _ _ fun _ _ _ h => by cases h
    rw [hf.eq] at e; cases e
    refine ⟨fun n' hn' => ?_, .inr hlhs⟩
    rw [hf.idx] at hn'; cases hn'
    have := g2.next; have := g3.next
    exact ⟨by omega, hk⟩

theorem known_uconst {s : St} {d : native_String} {T : SmtType} (hb : ∀ T', ¬ X.isB (.UConst d T'))
    (hc : d ∈ s.clauses.closed) (hh : X.hid d = false) (hl : X.made d = true → d ∈ s.clauses.lhs X.made) :
    Known X s (.UConst d T) :=
  free_uconst fun h => h.elim (fun h => hb T h.1) fun h => h.elim (not_unclosed_uconst fun _ => ⟨hc, hh⟩)
    fun ⟨_, _, e, hm, _, hnl, _⟩ => by cases e; exact hnl (hl hm)

/-- **A let value keeps the state.** -/
theorem okAt_letBound {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {p re : SmtTerm} (hp : Free (Unclosed X s) p) (hre : Known X s re) :
    OkAt X k s (letBound o p re) (fun s' r => Known X s' r) := by
  unfold letBound
  split
  · exact okAt_pure hs hre
  · next hn =>
    refine okAt_bind (okAt_fresh hG hs "lt" (o.sortOf re)) fun s1 lt hs1 g1 ⟨d, hf, hn1, hc1, hfe⟩ => ?_
    have hnb := notB_fresh hG (by decide) (hfe ▸ hf.eq)
    refine okAt_bind (okAt_guarded hG hs1 _ (free_unclosed_grows g1 hp)
      (.inr (.inl ⟨d, _, _, by rw [hf.eq], hnb, fun h => absurd (hc1 ▸ h) hf.notClosed, (hre.grows g1).unclosed⟩)) (fun _ => by rw [hf.eq]; exact .eqC (.of_known (hre.grows g1))) (.of_fresh hf (by omega) rfl))
      fun s2 _ hs2 g2 hl2 => ?_
    refine okAt_bind (okAt_meaning hs2 lt re (fun d' T' e hm => ?_) ((hre.grows (g1.trans g2)).unclosed))
      fun s3 _ hs3 g3 h3 => ?_
    · rw [hf.eq] at e; cases e
      refine ⟨fun n' hn' => ?_, .inr (hl2 d _ _ (by rw [hf.eq]) hf.made)⟩
      rw [hf.idx] at hn'; cases hn'
      have := g2.next
      exact ⟨by omega, hk⟩
    · have hne : lt ≠ re := fun e => hn d _ (by rw [← e, hf.eq])
      rw [hf.eq] at h3 ⊢
      exact okAt_pure hs3 (known_uconst hnb (h3.1 (hf.eq ▸ hne) d _ rfl) hf.vis
        fun _ => g3.lhs _ (hl2 d _ _ (by rw [hf.eq]) hf.made))

theorem okAt_mapM {k : Nat} {f : SmtTerm → G SmtTerm} :
    ∀ {l : List SmtTerm} {s : St}, Inv2 X s → (∀ a ∈ l, Known X s a) →
      (∀ a ∈ l, ∀ s', Inv2 X s' → Grows X k s s' → OkAt X k s' (f a) (fun s'' r => Known X s'' r)) →
      OkAt X k s (l.mapM f) (fun s' rs => rs.length = l.length ∧ ∀ r ∈ rs, Known X s' r)
  | [], s, hs, _, _ => okAt_pure hs (by simp)
  | a :: l, s, hs, hl, hf => by
    rw [List.mapM_cons]
    refine okAt_bind (hf a (by simp) s hs (Grows.refl k s)) fun s1 b hs1 g1 hb => ?_
    refine okAt_bind (okAt_mapM hs1 (fun a' ha' => (hl a' (by simp [ha'])).grows g1)
      fun a' ha' s' hs' g' => hf a' (by simp [ha']) s' hs' (g1.trans g')) fun s2 bs hs2 g2 hbs => ?_
    refine okAt_pure hs2 ⟨by simp [hbs.1], fun r hr => ?_⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb.grows g2
    · exact hbs.2 r hr

theorem okAt_mapMα {α : Type} {k : Nat} {f : α → G SmtTerm} :
    ∀ {l : List α} {s : St}, Inv2 X s →
      (∀ a ∈ l, ∀ s', Inv2 X s' → Grows X k s s' → OkAt X k s' (f a) (fun s'' r => Known X s'' r)) →
      OkAt X k s (l.mapM f) (fun s' rs => ∀ r ∈ rs, Known X s' r)
  | [], s, hs, _ => okAt_pure hs (by simp)
  | a :: l, s, hs, hf => by
    rw [List.mapM_cons]
    refine okAt_bind (hf a (by simp) s hs (Grows.refl k s)) fun s1 b hs1 g1 hb => ?_
    refine okAt_bind (okAt_mapMα hs1 fun a' ha' s' hs' g' => hf a' (by simp [ha']) s' hs' (g1.trans g'))
      fun s2 bs hs2 g2 hbs => ?_
    refine okAt_pure hs2 fun r hr => ?_
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb.grows g2
    · exact hbs r hr

/-- An existential over a term that mentions no symbol of no stored meaning mentions none either. -/
theorem free_unclosed_exists {s : St} {x : native_String} {T : SmtType} {b : SmtTerm}
    (hb : Free (Unclosed X s) b) : Free (Unclosed X s) (.exists x T b) := by
  have hn : ¬ Unclosed X s (.exists x T b) := fun ⟨_, _, d, hn, hm, hc⟩ => by
    have := seen_of_occurs hm hb (by simpa [Occurs, mentionsName] using hn)
    rcases hc with hc | hc
    · exact hc this.1
    · rw [this.2] at hc; cases hc
  refine ⟨hn, by simp [argsOf], fun c hc => ?_⟩
  simp only [bodiesOf, List.mem_singleton] at hc; subst hc; exact hb

/-- A quantifier over a term that mentions no symbol of no stored meaning mentions none either. -/
theorem free_unclosed_mkForall {s : St} {b : SmtTerm} (hb : Free (Unclosed X s) b)
    (vs : List (native_String × SmtType)) : Free (Unclosed X s) (mkForall vs b) :=
  mkForall_up (fun _ h => ⟨fun hu => by simp [Unclosed, argsOf] at hu, fun a ha => by
      simp only [argsOf, List.mem_singleton] at ha; subst ha; exact h, by simp [bodiesOf]⟩)
    (fun _ _ _ h => free_unclosed_exists h) hb

/-- **The other operators keep the state**, when their arguments do. -/
theorem okAt_recOp {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {r : SmtTerm → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} (hp : Free (Unclosed X s) p) (he : Known X s e)
    (hr : ∀ a ∈ argsOf e, ∀ s', Inv2 X s' → Grows X s.next s s' → OkAt X s.next s' (r a) (fun s'' r => Known X s'' r)) :
    OkAt X s.next s (recOp o r p fs e) (fun s' r => Known X s' r) := by
  unfold recOp mapArgsM
  refine okAt_bind (okAt_bind (okAt_mapM hs (fun a ha => he.arg ha) hr) fun s1 as hs1 g1 has =>
    okAt_pure (Q := fun s' res => Known X s' res) hs1 (free_withArgsOf (bad_leaf hG s1) (he.grows g1) has.2 has.1))
    fun s1 res hs1 g1 hres => ?_
  split
  · split
    · exact okAt_pure hs1 hres
    · split
      · next g' hg' =>
        have hk := g1.next
        exact okAt_bind (okAt_failure hG hs1 hk _ (free_unclosed_grows g1 hp)
          (hG.guard _ (bad_leaf hG s1) _ _ hg' hres)) fun s2 _ hs2 g2 _ => okAt_pure hs2 (hres.grows g2)
      · exact okAt_pure hs1 hres
  · exact okAt_pure hs1 hres

/-- **A fresh symbol defined on a path keeps the state**: the symbol, defined as `rhs` on the path `p`
and of the meaning `re`, both known, is known after. -/
theorem okAt_defineFresh {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {pfx : String} {T : SmtType} {p rhs re : SmtTerm} {t : Tag} (hpfx : pfx ≠ "b")
    (hp : Free (Unclosed X s) p) (hrhs : Known X s rhs) (hre : Known X s re) {β : Type}
    {f : SmtTerm → G β} {R : St → β → Prop}
    (hf : ∀ s' v, Inv2 X s' → Grows X k s s' → Known X s' v → OkAt X k s' (f v) R)
    (hfr : freePfx pfx = false := by decide) :
    OkAt X k s (G.fresh o pfx T >>= fun v => G.guarded p (.eq v rhs) t >>= fun _ =>
      G.meaning v re >>= fun _ => f v) R := by
  refine okAt_bind (okAt_fresh hG hs pfx T hfr) fun s2 v hs2 g2 ⟨d, hf', hn2, hc2, hfe⟩ => ?_
  have hnb := notB_fresh hG hpfx (hfe ▸ hf'.eq)
  refine okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows g2 hp)
    (.inr (.inl ⟨d, _, _, by rw [hf'.eq], hnb, fun h => absurd (hc2 ▸ h) hf'.notClosed,
      (Known.grows g2 hrhs).unclosed⟩)) (fun _ => by rw [hf'.eq]; exact .eqC (.of_known (Known.grows g2 hrhs))) (.of_fresh hf' (by omega) rfl)) fun s3 _ hs3 g3 hl3 => ?_
  refine okAt_bind (okAt_meaning hs3 v re (fun d' T' e hm => ?_) (Known.grows (g2.trans g3) hre).unclosed)
    fun s4 _ hs4 g4 h4 => ?_
  · rw [hf'.eq] at e; cases e
    refine ⟨fun n' hn' => ?_, .inr (hl3 d _ _ (by rw [hf'.eq]) hf'.made)⟩
    rw [hf'.idx] at hn'; cases hn'
    have := g3.next
    exact ⟨by omega, hk⟩
  have hne : v ≠ re := fun h => by
    have hk : Known X s v := h ▸ hre
    rw [hf'.eq] at hk
    obtain ⟨hk, _⟩ := hk
    exact hk (.inr (.inl ⟨by simp [argsOf], (fun b h => by cases h), d, by simp [mentionsName], hf'.made, .inl hf'.notClosed⟩))
  have hv : Known X s4 v := by
    rw [hf'.eq] at h4 ⊢
    exact known_uconst hnb (h4.1 (hf'.eq ▸ hne) d _ rfl) hf'.vis fun _ => g4.lhs _ (hl3 d _ _ (by rw [hf'.eq]) hf'.made)
  exact hf s4 v hs4 ((g2.trans g3).trans g4) hv

/-- `okAt_defineFresh`, of a definition and a meaning that may mention blockers. -/
theorem okAt_defineFreshU {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {pfx : String} {T : SmtType} {p rhs re : SmtTerm} {t : Tag} (hpfx : pfx ≠ "b")
    (hp : Free (Unclosed X s) p) (hrhs : Free (Unclosed X s) rhs) (hre : Free (Unclosed X s) re)
    (hrk : hiddenTag t = false → CallsKnown X s rhs) {β : Type}
    {f : SmtTerm → G β} {R : St → β → Prop}
    (hf : ∀ s' v, Inv2 X s' → Grows X k s s' → Known X s' v → OkAt X k s' (f v) R)
    (hfr : freePfx pfx = false := by decide) :
    OkAt X k s (G.fresh o pfx T >>= fun v => G.guarded p (.eq v rhs) t >>= fun _ =>
      G.meaning v re >>= fun _ => f v) R := by
  refine okAt_bind (okAt_fresh hG hs pfx T hfr) fun s2 v hs2 g2 ⟨d, hf', hn2, hc2, hfe⟩ => ?_
  have hnb := notB_fresh hG hpfx (hfe ▸ hf'.eq)
  refine okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows g2 hp)
    (.inr (.inl ⟨d, _, _, by rw [hf'.eq], hnb, fun h => absurd (hc2 ▸ h) hf'.notClosed,
      free_unclosed_grows g2 hrhs⟩)) (fun h => by rw [hf'.eq]; exact .eqC ((hrk h).grows g2)) (.of_fresh hf' (by omega) rfl)) fun s3 _ hs3 g3 hl3 => ?_
  refine okAt_bind (okAt_meaning hs3 v re (fun d' T' e hm => ?_) (free_unclosed_grows (g2.trans g3) hre))
    fun s4 _ hs4 g4 h4 => ?_
  · rw [hf'.eq] at e; cases e
    refine ⟨fun n' hn' => ?_, .inr (hl3 d _ _ (by rw [hf'.eq]) hf'.made)⟩
    rw [hf'.idx] at hn'; cases hn'
    have := g3.next
    exact ⟨by omega, hk⟩
  have hne : v ≠ re := fun h => by
    have hk : Free (Unclosed X s) v := h ▸ hre
    rw [hf'.eq] at hk
    exact hk.not ⟨by simp [argsOf], (fun b h => by cases h), d, by simp [mentionsName], hf'.made, .inl hf'.notClosed⟩
  have hv : Known X s4 v := by
    rw [hf'.eq] at h4 ⊢
    exact known_uconst hnb (h4.1 (hf'.eq ▸ hne) d _ rfl) hf'.vis fun _ => g4.lhs _ (hl3 d _ _ (by rw [hf'.eq]) hf'.made)
  exact hf s4 v hs4 ((g2.trans g3).trans g4) hv

theorem okAt_noteBuild {k : Nat} {s : St} (hs : Inv2 X s) (cls : Option SmtTerm) (v : SmtTerm) {res : SmtTerm}
    (hr : Known X s res) : OkAt X k s (G.noteBuild cls v res) (fun _ _ => True) := by
  unfold G.noteBuild
  split
  · refine ⟨⟨hs.start, hs.ranked, hs.below, hs.mranked, fun x hx => ?_, hs.reads, hs.young, hs.calls, hs.heads, hs.pathsLt, hs.defsLt, hs.guards⟩,
      grows_of_clauses (Nat.le_refl _) rfl, trivial⟩
    change x ∈ s.builds ++ [(v, res)] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hs.builds x hx
    · exact hr
  · exact okAt_pure hs trivial

theorem okAt_noteRead {k : Nat} {s : St} (hs : Inv2 X s) (p re : SmtTerm) {rep : SmtTerm}
    (hr : Known X s rep) : OkAt X k s (G.noteRead p re rep) (fun _ _ => True) := by
  refine ⟨⟨hs.start, hs.ranked, hs.below, hs.mranked, hs.builds, fun x hx => ?_, hs.young, hs.calls, hs.heads, hs.pathsLt, hs.defsLt, hs.guards⟩,
    grows_of_clauses (Nat.le_refl _) rfl, trivial⟩
  change x ∈ s.reads ++ [((p, re), rep)] at hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hs.reads x hx
  · exact hr

theorem okAt_notePolarized {k : Nat} {s : St} (hs : Inv2 X s) (o : Ops) (d : SmtTerm) (kn : Option Bool) :
    OkAt X k s (G.notePolarized o d kn) (fun _ _ => True) := by
  unfold G.notePolarized
  split
  · exact ⟨⟨hs.start, hs.ranked, hs.below, hs.mranked, hs.builds, hs.reads, hs.young, hs.calls, hs.heads, hs.pathsLt,
      hs.defsLt, hs.guards⟩, grows_of_clauses (Nat.le_refl _) rfl, trivial⟩
  · exact okAt_pure hs trivial

theorem okAt_typing {k : Nat} {s : St} (hs : Inv2 X s) (p re : SmtTerm) (t : QTyping) :
    OkAt X k s (G.typing p re t) (fun _ _ => True) :=
  okAt_modifyC hs rfl rfl rfl (fun _ h => .inl h)

theorem okAt_get {k : Nat} {s : St} (hs : Inv2 X s) : OkAt X k s (get : G St) (fun s' st => st = s') :=
  ⟨hs, Grows.refl k s, rfl⟩

theorem okAt_get_bind {α : Type} {k : Nat} {s : St} {f : St → G α} {R : St → α → Prop} (h : OkAt X k s (f s) R) :
    OkAt X k s (get >>= f) R := h

theorem inv2_clear {s : St} (hs : Inv2 X s) : Inv2 X { s with builds := [], reads := [] } :=
  ⟨hs.start, hs.ranked, hs.below, hs.mranked, (fun _ h => by cases h), (fun _ h => by cases h), hs.young, hs.calls, hs.heads, hs.pathsLt, hs.defsLt, hs.guards⟩

theorem own_run {α : Type} (m : G α) (s : St) : G.own m s =
    ((m { s with builds := [], reads := [] }).1,
      { (m { s with builds := [], reads := [] }).2 with builds := s.builds, reads := s.reads }) := rfl

/-- **Clauses of a builder of their own keep the state**, when they do from the state with no
construction or read of quotients. -/
theorem okAt_own {k : Nat} {s : St} (hs : Inv2 X s) {m : G SmtTerm}
    (hm : OkAt X k { s with builds := [], reads := [] } m (fun s' r => Known X s' r)) :
    OkAt X k s (G.own m) (fun s' r => Known X s' r) := by
  obtain ⟨hi, hg, hq⟩ := hm
  rw [OkAt, own_run]
  have hcl : ∀ d ∈ s.clauses.closed, d ∈ (m { s with builds := [], reads := [] }).2.clauses.closed :=
    fun d h => hg.mem_closed h
  exact ⟨⟨hi.start, hi.ranked, hi.below, hi.mranked,
    fun x hx => Known.of_closed hcl hg.lhs hg.paths (hs.builds x hx),
    fun x hx => Known.of_closed hcl hg.lhs hg.paths (hs.reads x hx), hi.young, hi.calls, hi.heads, hi.pathsLt, hi.defsLt, hi.guards⟩,
    ⟨hg.next, hg.closed, hg.lhs, hg.guarded, hg.lhsClosed, hg.rank, hg.paths, hg.news.of_clauses X rfl rfl⟩,
    Known.of_closed (by exact fun _ h => h) (by exact fun _ h => h) (by exact fun _ h => h) hq⟩

/-- **A read of a representative keeps the state.** -/
theorem okAt_quotRep {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {p re : SmtTerm} (hp : Free (Unclosed X s) p) (hre : Known X s re) :
    OkAt X k s (quotRep o p re) (fun s' r => Known X s' r) := by
  unfold quotRep
  refine okAt_bind (okAt_get hs) fun s1 st hs1 g1 hst => ?_
  subst hst
  split
  · next rr h => obtain ⟨_, h⟩ := mem_of_lookup h; exact okAt_pure hs1 (hs1.builds _ h)
  · split
    · next rep h => obtain ⟨_, h⟩ := mem_of_lookup h; exact okAt_pure hs1 (hs1.reads _ h)
    · have hre1 := Known.grows g1 hre
      refine okAt_defineFresh hG hs1 (Nat.le_trans hk g1.next) (by decide)
        (free_unclosed_grows g1 hp) hre1 hre1 fun s2 rep hs2 g2 hrep => ?_
      have hre2 := Known.grows g2 hre1
      refine okAt_bind (Q := fun _ _ => True) ?_ fun s3 _ hs3 g3 _ =>
        okAt_bind (okAt_noteRead hs3 p re (Known.grows g3 hrep)) fun s4 _ hs4 g4 _ =>
          okAt_pure hs4 (Known.grows (g3.trans g4) hrep)
      unfold G.readValue
      split
      · exact okAt_pure hs2 trivial
      · exact okAt_defineFresh hG hs2 (Nat.le_trans (Nat.le_trans hk g1.next) g2.next) (by decide)
          (free_unclosed_grows (g1.trans g2) hp) hre2 hre2 fun s3 _ hs3 _ _ => okAt_pure hs3 trivial

/-- **The constructions with an invariant keep the state**, when their arguments and `r` do. -/
theorem okAt_recCons {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {r : SmtTerm → G SmtTerm}
    {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} (hp : Free (Unclosed X s) p) (he : Known X s e)
    (hr : ∀ a s', Inv2 X s' → Grows X s.next s s' → Known X s' a →
      OkAt X s.next s' (r a) (fun s'' r => Known X s'' r)) :
    OkAt X s.next s (recCons o r p fs e) (fun s' r => Known X s' r) := by
  unfold recCons mapArgsM
  refine okAt_bind (okAt_bind (okAt_mapM hs (fun a ha => he.arg ha)
    fun a ha s' hs' g' => hr a s' hs' g' (Known.grows g' (he.arg ha))) fun s1 as hs1 g1 has =>
    okAt_pure (Q := fun s' res => Known X s' res) hs1 (free_withArgsOf (bad_leaf hG s1) (he.grows g1) has.2 has.1))
    fun s1 res hs1 g1 hres => ?_
  have hcls : Known X s1 ((o.classOf res).getD res) := by
    cases hc : o.classOf res with
    | none => exact hres
    | some c => exact hG.cls _ (bad_leaf hG s1) _ _ hc hres
  refine okAt_defineFresh hG hs1 g1.next (by split <;> decide) (free_unclosed_grows g1 hp) hcls hres
    (fun s4 v hs4 g14' hv => ?_) (by split <;> decide)
  have g14 := g1.trans g14'
  refine okAt_bind (okAt_noteBuild hs4 _ v (Known.grows g14' hres)) fun s5 _ hs5 g5 _ => ?_
  have hv5 := Known.grows g5 hv
  have g15 := g14.trans g5
  split
  · split
    · exact okAt_pure hs5 hv5
    · split
      · next i hi =>
        refine okAt_bind (hr i s5 hs5 g15 (hG.inv _ (bad_leaf hG s5) _ _ _ hi
          (Known.grows (g14'.trans g5) hres) hv5)) fun s6 c hs6 g6 hc => ?_
        exact okAt_bind (okAt_failure hG hs6 (g15.trans g6).next _
          (free_unclosed_grows (g15.trans g6) hp) hc) fun s7 _ hs7 g7 _ =>
          okAt_pure hs7 (Known.grows (g6.trans g7) hv5)
      · exact okAt_pure hs5 hv5
  · exact okAt_pure hs5 hv5

theorem not_eqForm_imp {a b : SmtTerm} : ¬ EqForm X (.imp a b) := fun ⟨_, _, _, h, _⟩ => by cases h

/-- The call typed by truth is known, and so are the clauses of its refinement. -/
theorem okAt_recTruth {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {r : SmtTerm → G SmtTerm}
    {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hp : Free (Unclosed X s) p) (he : Known X s e)
    (hr : ∀ a ∈ argsOf e, ∀ s', Inv2 X s' → Grows X s.next s s' → OkAt X s.next s' (r a) (fun s'' r => Known X s'' r))
    (hq : ∀ a q s', Inv2 X s' → Grows X s.next s s' → Known X s' a →
      OkAt X s.next s' (rq a q) (fun s'' r => Known X s'' r)) :
    OkAt X s.next s (recTruth o r rq p fs e pol) (fun s' r => Known X s' r) := by
  unfold recTruth
  refine okAt_bind (okAt_recOp hG hs hp he hr) fun s1 call hs1 g1 hc => ?_
  split
  · exact okAt_pure hs1 hc
  · next h fl ht =>
    obtain ⟨D, hD, hmh, hmf⟩ := hG.truth _ _ _ ht
    have hh := hmh.known hG hD hc
    have hf := hmf.known hG hD hc
    split
    · refine okAt_bind (hq _ _ s1 hs1 g1 hh) fun s2 t hs2 g2 htt => ?_
      have hk : Known X s2 (.imp call t) := free_imp (bad_leaf hG s2) (Known.grows g2 hc) htt
      exact okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows (g1.trans g2) hp) (.inl hk)
        (fun _ => CallsKnown.of_known hk) (.of_known hs2 hk)) fun s3 _ hs3 g3 _ =>
        okAt_pure hs3 (Known.grows (g2.trans g3) hc)
    · refine okAt_bind (hq _ _ s1 hs1 g1 hf) fun s2 t hs2 g2 htt => ?_
      have hk : Known X s2 (.imp (.not call) t) :=
        free_imp (bad_leaf hG s2) (free_not (bad_leaf hG s2) (Known.grows g2 hc)) htt
      exact okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows (g1.trans g2) hp) (.inl hk)
        (fun _ => CallsKnown.of_known hk) (.of_known hs2 hk)) fun s3 _ hs3 g3 _ =>
        okAt_pure hs3 (Known.grows (g2.trans g3) hc)
    · refine okAt_bind (hq _ _ s1 hs1 g1 hh) fun s2 t hs2 g2 htt => ?_
      have hk : Known X s2 (.imp call t) := free_imp (bad_leaf hG s2) (Known.grows g2 hc) htt
      refine okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows (g1.trans g2) hp) (.inl hk)
        (fun _ => CallsKnown.of_known hk) (.of_known hs2 hk)) fun s3 _ hs3 g3 _ => ?_
      have hk' : Known X s3 (.imp (.not call) (.not t)) :=
        free_imp (bad_leaf hG s3) (free_not (bad_leaf hG s3) (Known.grows (g2.trans g3) hc))
          (free_not (bad_leaf hG s3) (Known.grows g3 htt))
      exact okAt_bind (okAt_guarded hG hs3 _ (free_unclosed_grows ((g1.trans g2).trans g3) hp) (.inl hk')
        (fun _ => CallsKnown.of_known hk') (.of_known hs3 hk')) fun s4 _ hs4 g4 _ =>
        okAt_pure hs4 (Known.grows ((g2.trans g3).trans g4) hc)

/-- The last cases of `rec` make known terms from known ones. -/
theorem okAt_recTail {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {r : SmtTerm → G SmtTerm}
    {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hp : Free (Unclosed X s) p) (he : Known X s e)
    (hr : ∀ a s', Inv2 X s' → Grows X s.next s s' → Known X s' a →
      OkAt X s.next s' (r a) (fun s'' r => Known X s'' r))
    (hq : ∀ a q s', Inv2 X s' → Grows X s.next s s' → Known X s' a →
      OkAt X s.next s' (rq a q) (fun s'' r => Known X s'' r)) :
    OkAt X s.next s (recTail o r rq p fs e pol) (fun s' r => Known X s' r) := by
  unfold recTail
  split
  · next x hx =>
    exact okAt_bind (hr x s hs (Grows.refl _ _) (hG.quotArg _ (bad_leaf hG s) _ _ hx he))
      fun s1 x' hs1 g1 hx' => okAt_bind (okAt_quotRep hG hs1 g1.next (free_unclosed_grows g1 hp) hx')
      fun s2 r hs2 g2 hr => okAt_pure hs2 (hG.reselect _ (bad_leaf hG s2) _ _ (Known.grows (g1.trans g2) he) hr)
  · split
    · exact okAt_recTruth hG hs hp he (fun a ha s' hs' g' => hr a s' hs' g' (Known.grows g' (he.arg ha))) hq
    · split
      · exact okAt_recCons hG hs hp he fun a s' hs' g' ha => hr a s' hs' g' ha
      · exact okAt_recOp hG hs hp he fun a ha s' hs' g' => hr a s' hs' g' (Known.grows g' (he.arg ha))

theorem shortAnd_imp (a : native_String) (A : SmtType) (c : native_String) (C : SmtType) :
    impliesC 1000 (notC (.UConst a A)) (notC (.UConst c C)) = .imp (.not (.UConst a A)) (.not (.UConst c C)) := rfl

theorem shortOr_imp (a : native_String) (A : SmtType) (c : native_String) (C : SmtType) :
    impliesC 1000 (notC (.UConst a A)) (.UConst c C) = .imp (.not (.UConst a A)) (.UConst c C) := rfl

theorem free_closed_uconst {s : St} {d : native_String} {T : SmtType} (hh : X.hid d = false)
    (hc : d ∈ s.clauses.closed) : Free (Unclosed X s) (.UConst d T) :=
  free_uconst (not_unclosed_uconst fun _ => ⟨hc, hh⟩)

/-- The symbol `r` of a conjunction or a disjunction: a constant of no blocker. -/
def Result (X : Ctx) (s : St) (r : SmtTerm) : Prop := ∃ d T, r = .UConst d T ∧ (∀ T', ¬ X.isB (.UConst d T')) ∧
  X.made d = true ∧ d ∉ s.clauses.closed ∧ ∃ n, X.idx d = some n ∧ n < s.next

theorem Result.grows {s s' : St} {r : SmtTerm} (h : Result X s r) (g : Grows X s.next s s') : Result X s' r :=
  let ⟨d, T, e, hb, hm, hc, n, hi, hn⟩ := h
  ⟨d, T, e, hb, hm, g.not_closed hc hm hi hn, n, hi, Nat.lt_of_lt_of_le hn g.next⟩

theorem Result.heads {s : St} {r rhs e : SmtTerm} (h : Result X s r) (he : e = .eq r rhs) : HeadsOk X s e := by
  intro c T' rhs' he' _ n hn
  obtain ⟨d, T, e', _, _, _, m, hm, hlt⟩ := h
  rw [he, e'] at he'; cases he'
  rw [hm] at hn; cases hn; exact hlt

theorem Result.notClosed {s : St} {r : SmtTerm} (h : Result X s r) {d : native_String} {T : SmtType}
    (e : r = .UConst d T) : d ∈ s.clauses.closed → d ∈ s.clauses.lhs X.made := by
  obtain ⟨d', T', e', _, _, hc, _⟩ := h
  rw [e] at e'; cases e'
  exact fun h => absurd h hc

/-- The symbol `r` is defined by a guarded clause. -/
def Defined (X : Ctx) (s : St) (r : SmtTerm) : Prop := ∀ d T, r = .UConst d T → X.made d = true → d ∈ s.clauses.lhs X.made

theorem Defined.grows {k : Nat} {s s' : St} {r : SmtTerm} (h : Defined X s r) (g : Grows X k s s') : Defined X s' r :=
  fun d T e hm => g.lhs d (h d T e hm)

set_option linter.unusedTactic false in
/-- **A failure literal left free on its path keeps the state**: defined as its meaning, the failure of
the condition on the path. -/
theorem okAt_freeFail {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {p c : SmtTerm}
    (hp : Free (Unclosed X s) p) (hc : Known X s c) {β : Type} {f : SmtTerm → G β} {R : St → β → Prop}
    (hf : ∀ s' v, Inv2 X s' → Grows X s.next s s' → Known X s' v → OkAt X s.next s' (f v) R) :
    OkAt X s.next s (G.fresh o "fail" .Bool >>= fun v => G.guarded p (.eq v (andC [p, .not c])) meantTag >>= fun _ =>
      G.meaning v (andC [p, .not c]) >>= fun _ => G.noteFailure v >>= fun _ =>
      G.defn (.imp v p) ("assume", "failure-path") >>= fun _ => f v) R := by
  have hm0 : Free (Unclosed X s) (andC [p, .not c]) := free_andC (unclosed_leaf s) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact free_not (unclosed_leaf s) hc.unclosed)
  exact okAt_defineFreshU hG hs (Nat.le_refl _) (by decide) hp hm0 hm0 (fun h => absurd h (by decide)) fun s1 v hs1 g1 hv =>
    okAt_bind (okAt_modifyC hs1 rfl rfl rfl (fun _ h => .inl h)) fun s2 _ hs2 g2 _ => okAt_bind (okAt_defn hs2 _ _ fun _ _ _ h => by cases h) fun s3 _ hs3 g3 _ =>
    hf s3 v hs3 ((g1.trans g2).trans g3) (hv.grows (g2.trans g3))

/-- **A quantifier keeps the state**, when what its conjuncts without variables are does: its literals
are defined as their meanings. -/
theorem okAt_recForall {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s)
    {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {p e : SmtTerm} {pol : Option Bool}
    (hp : Free (Unclosed X s) p) (he : Known X s e)
    (hr : ∀ p' a pol' s', Inv2 X s' → Grows X s.next s s' → Free (Unclosed X s') p' → Known X s' a →
      OkAt X s.next s' (r p' a pol') (fun s'' r => Known X s'' r)) :
    OkAt X s.next s (recForall o r p e pol) (fun s' r => Known X s' r) := by
  unfold recForall
  obtain ⟨hasm, hq⟩ := hG.lift _ (bad_leaf hG s) e he
  generalize o.liftAsm e = lq at hasm hq
  obtain ⟨asms, q⟩ := lq
  dsimp only at hasm hq ⊢
  refine okAt_bind (okAt_mapM hs hasm fun a ha s' hs' g' =>
    hr p a _ s' hs' g' (free_unclosed_grows g' hp) (Known.grows g' (hasm a ha))) fun s1 _ hs1 g1 _ => ?_
  generalize hvb : forallVars q = vb
  obtain ⟨vs, b⟩ := vb
  have hb : Known X s b := by have := free_forallVars _ hq; rw [hvb] at this; exact this
  dsimp only
  refine okAt_bind (okAt_mapMα hs1 fun x hx s' hs' g' => ?_) fun s2 res hs2 _ hres =>
    okAt_pure hs2 (free_andC (bad_leaf hG s2) hres)
  obtain ⟨c, args⟩ := x
  have g0 := g1.trans g'
  have hc : Known X s' c := Known.grows g0 (free_forallConjuncts (bad_leaf hG s) hb _ hx)
  have hp' := free_unclosed_grows g0 hp
  have hfa : Free (Unclosed X s') (mkForall args c) := free_unclosed_mkForall hc.unclosed args
  have hk := g0.next
  dsimp only
  split
  · exact hr p c pol s' hs' g0 hp' hc
  · split
    · exact okAt_bind (okAt_modifyC hs' rfl rfl rfl (fun _ h => .inl h)) fun s3 _ hs3 _ _ => okAt_pure hs3 (free_bool (bad_leaf hG s3) true)
    · exact okAt_defineFreshU hG hs' hk (by decide) hp' hfa hfa (fun h => absurd h (by decide)) fun s3 v hs3 _ hv =>
        okAt_bind (okAt_modifyC hs3 rfl rfl rfl (fun _ h => .inl h)) fun s4 _ hs4 g4 _ => okAt_pure hs4 (hv.grows g4)
    · exact okAt_defineFreshU hG hs' hk (by decide) hp' hfa hfa (fun h => absurd h (by decide)) fun s3 v hs3 _ hv =>
        okAt_bind (okAt_fresh hG hs3 _ _) fun s4 ni hs4 g4 ⟨d, hfa, _, hcl, _⟩ => by
        rw [hfa.eq]
        exact okAt_bind (okAt_defnEq hs4 _ (by rw [hcl]; exact hfa.notClosed) (hv.grows g4).unclosed
          (fun n h => by rw [hfa.idx] at h; cases h; have := g4.next; omega)) fun s5 _ hs5 g5 _ =>
        okAt_bind (okAt_modifyC hs5 rfl rfl rfl (fun _ h => .inl h)) fun s6 _ hs6 g6 _ =>
        okAt_bind (okAt_modifyC hs6 rfl rfl rfl (fun _ h => .inl h)) fun s7 _ hs7 g7 _ =>
        okAt_pure hs7 (hv.grows (((g4.trans g5).trans g6).trans g7))

end Inox.Rules.Coverage.Gen
