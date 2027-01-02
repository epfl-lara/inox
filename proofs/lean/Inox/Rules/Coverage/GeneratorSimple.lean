/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorConsts

@[expose] public section

/-!
# The simple operands of a conjunction, as the generator runs on their group

`simpleGroups` groups the consecutive operands of a conjunction that are simple (`isSimple`) under the facts of
those before them. The generator then runs on the conjunction of each group (`andC g`), with the facts of the
groups before it. Where the operands of the group are simple under the facts of the run (`SimpleSeq`), so are
those that `andC` reads of them (`simpleSeq_simpler`), and the run gives back their conjunction in one group
(`simpleGroups_seq`).

The facts that the partial operations ask for are ones that `conjuncts` and `negated` don't split (`Atom`), so
that a fact of a term at one depth is one at a greater depth (`atom_mem`), and more facts, as far as these are
concerned, keep a term simple (`unguarded_mono`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-- A fact that `conjuncts` and `negated` don't split, at any depth: what the facts of the partial operations
are, so that the facts of a term, at a greater depth, still have them (`atom_mem`). -/
def Atom (g : SmtTerm) : Prop :=
  conjuncts 1 g = [g] ∧ (∀ c, g = .not c → negated 1 c = [.not c]) ∧ g ≠ .not (.Boolean false)

/-- **The facts that don't split are the facts of a term at any greater depth.** -/
theorem atom_mem {g : SmtTerm} (hg : Atom g) : ∀ n c,
    (g ∈ conjuncts n c → g ∈ conjuncts (n + 1) c) ∧ (g ∈ negated n c → g ∈ negated (n + 1) c)
  | 0, c => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [conjuncts, List.mem_singleton] at h; subst h; rw [hg.1]; simp
    · simp only [negated, List.mem_singleton] at h; subst h; rw [hg.2.1 c rfl]; simp
  | n + 1, c => by
    have ih := atom_mem hg n
    refine ⟨fun h => ?_, fun h => ?_⟩
    · unfold conjuncts at h ⊢
      split at h
      · simp only [List.mem_flatMap] at h ⊢
        obtain ⟨y, hy, h⟩ := h; exact ⟨y, hy, (ih y).1 h⟩
      · simp only [List.mem_flatMap] at h ⊢
        obtain ⟨y, hy, h⟩ := h; exact ⟨y, hy, (ih y).2 h⟩
      · exact (ih _).1 h
      · exact absurd h (by simp)
      · exact h
    · unfold negated at h ⊢
      split at h
      · simp only [List.mem_flatMap] at h ⊢
        obtain ⟨y, hy, h⟩ := h; exact ⟨y, hy, (ih y).2 h⟩
      · exact (ih _).1 h
      · simp only [List.mem_append] at h ⊢
        exact h.imp (ih _).1 (ih _).2
      · exact h

/-- `hasCall` at a greater depth: a term without calls to a depth has none to a greater one. -/
theorem hasCall_succ {o : Ops} : ∀ {n : Nat} {t : SmtTerm}, hasCall o n t = false → hasCall o (n + 1) t = false
  | 0, _, h => by simp [hasCall] at h
  | n + 1, t, h => by
    rw [hasCall] at h ⊢
    simp only [Bool.or_eq_false_iff, List.any_eq_false] at h ⊢
    exact ⟨h.1, fun a ha => by simpa using hasCall_succ (by simpa using h.2 a ha)⟩

/-- `foldl` of the check of the operands of a conjunction, each with the facts of those before it. -/
theorem foldl_ug_false (u : List SmtTerm → SmtTerm → Bool) (nx : SmtTerm → List SmtTerm) :
    ∀ (l : List SmtTerm) (r : Bool) (fs : List SmtTerm),
      (l.foldl (fun (r, fs) x => (r || u fs x, fs ++ nx x)) (r, fs)).1 = false ↔
        r = false ∧ ∀ j (hj : j < l.length), u (fs ++ (l.take j).flatMap nx) l[j] = false
  | [], r, fs => by simp
  | x :: l, r, fs => by
    rw [List.foldl_cons]
    simp only
    rw [foldl_ug_false u nx l]
    simp only [Bool.or_eq_false_iff, List.length_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj => ?_⟩
      cases j with
      | zero => simpa using h2
      | succ j =>
        have := h3 j (by omega)
        simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using this
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, by simpa using h3 0 (by omega)⟩, fun j hj => ?_⟩
      have := h3 (j + 1) (by omega)
      simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using this

/-- `unguarded` at a greater depth: a term whose partial operations the facts guard to a depth has them guarded to
a greater one. -/
theorem unguarded_succ {o : Ops} : ∀ {n : Nat} {fs : List SmtTerm} {e : SmtTerm},
    unguarded o n fs e = false → unguarded o (n + 1) fs e = false
  | 0, _, _, h => by simp [unguarded] at h
  | n + 1, fs, e, h => by
    unfold unguarded at h ⊢
    split
    · simp only [Bool.or_eq_false_iff] at h ⊢
      exact ⟨⟨unguarded_succ h.1.1, unguarded_succ h.1.2⟩, unguarded_succ h.2⟩
    · rw [foldl_ug_false] at h ⊢
      exact ⟨h.1, fun j hj => unguarded_succ (h.2 j hj)⟩
    · rw [foldl_ug_false] at h ⊢
      exact ⟨h.1, fun j hj => unguarded_succ (h.2 j hj)⟩
    · simp only [Bool.or_eq_false_iff] at h ⊢
      exact ⟨unguarded_succ h.1, unguarded_succ h.2⟩
    · simp only [Bool.or_eq_false_iff, List.any_eq_false] at h ⊢
      exact ⟨h.1, fun a ha => by simpa using unguarded_succ (by simpa using h.2 a ha)⟩

/-- The facts `fs'` have those of `fs` that `conjuncts` and `negated` don't split. -/
def FactsSub (fs fs' : List SmtTerm) : Prop := ∀ g, Atom g → g ∈ fs → g ∈ fs'

theorem FactsSub.append {fs fs' : List SmtTerm} (h : FactsSub fs fs') (l : List SmtTerm) :
    FactsSub (fs ++ l) (fs' ++ l) := fun g hg hm => by
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ (h g hg hm)
  · exact List.mem_append_right _ hm

theorem FactsSub.refl (fs : List SmtTerm) : FactsSub fs fs := fun _ _ h => h

theorem FactsSub.trans {fs fs' fs'' : List SmtTerm} (h : FactsSub fs fs') (h' : FactsSub fs' fs'') :
    FactsSub fs fs'' := fun g hg hm => h' g hg (h g hg hm)

/-- **More facts keep the partial operations guarded**, where the facts that they ask for are atoms. -/
theorem unguarded_mono {o : Ops} (hga : ∀ t g, o.guard t = some g → Atom g) :
    ∀ {n : Nat} {fs fs' : List SmtTerm} {e : SmtTerm}, FactsSub fs fs' →
      unguarded o n fs e = false → unguarded o n fs' e = false
  | 0, _, _, _, _, h => by simp [unguarded] at h
  | n + 1, fs, fs', e, hs, h => by
    unfold unguarded at h ⊢
    split
    · simp only [Bool.or_eq_false_iff] at h ⊢
      exact ⟨⟨unguarded_mono hga hs h.1.1, unguarded_mono hga (hs.append _) h.1.2⟩,
        unguarded_mono hga (hs.append _) h.2⟩
    · rw [foldl_ug_false] at h ⊢
      exact ⟨h.1, fun j hj => unguarded_mono hga (hs.append _) (h.2 j hj)⟩
    · rw [foldl_ug_false] at h ⊢
      exact ⟨h.1, fun j hj => unguarded_mono hga (hs.append _) (h.2 j hj)⟩
    · simp only [Bool.or_eq_false_iff] at h ⊢
      exact ⟨unguarded_mono hga hs h.1, unguarded_mono hga (hs.append _) h.2⟩
    · simp only [Bool.or_eq_false_iff, List.any_eq_false] at h ⊢
      refine ⟨?_, fun a ha => by simpa using unguarded_mono hga hs (by simpa using h.2 a ha)⟩
      split
      · next g hg =>
        rw [hg] at h
        simp only [Bool.not_eq_false', List.contains_iff_mem] at h ⊢
        exact hs g (hga _ g hg) h.1
      · rfl

/-! ## The depth of the connectives

`conjuncts` and `negated` go through the connectives of a term to the depth that they are given: below that
depth, they don't depend on it (`conjuncts_stable`). A conjunction with an operand `false`, or a disjunction with
one `true`, counts as too deep: `andC` and `orC` stop there, and leave out the facts of what follows; so does an
implication of `true`, a disjunction of its negated premise with `true`. -/

/-- The depth of the connectives of a term that `conjuncts` and `negated` go through. -/
def condDepth : SmtTerm → Nat
  | .and a b => if a == .Boolean false || b == .Boolean false then 1000 else max (condDepth a) (condDepth b) + 1
  | .or a b => if a == .Boolean true || b == .Boolean true then 1000 else max (condDepth a) (condDepth b) + 1
  | .not a => condDepth a + 1
  | .imp a b => if b == .Boolean true then 1000 else max (condDepth a) (condDepth b) + 1
  | _ => 0

theorem condDepth_and {a b : SmtTerm} (h : condDepth (.and a b) < 1000) :
    a ≠ .Boolean false ∧ b ≠ .Boolean false ∧ condDepth a < condDepth (.and a b) ∧ condDepth b < condDepth (.and a b) := by
  by_cases ha : a = .Boolean false
  · subst ha; simp [condDepth] at h
  by_cases hb : b = .Boolean false
  · subst hb; simp [condDepth] at h
  have e : condDepth (.and a b) = max (condDepth a) (condDepth b) + 1 := by simp [condDepth, ha, hb]
  exact ⟨ha, hb, by omega, by omega⟩

theorem condDepth_or {a b : SmtTerm} (h : condDepth (.or a b) < 1000) :
    a ≠ .Boolean true ∧ b ≠ .Boolean true ∧ condDepth a < condDepth (.or a b) ∧ condDepth b < condDepth (.or a b) := by
  by_cases ha : a = .Boolean true
  · subst ha; simp [condDepth] at h
  by_cases hb : b = .Boolean true
  · subst hb; simp [condDepth] at h
  have e : condDepth (.or a b) = max (condDepth a) (condDepth b) + 1 := by simp [condDepth, ha, hb]
  exact ⟨ha, hb, by omega, by omega⟩

/-- The operands of a conjunction are less deep than it, and none is `false`. -/
theorem condDepth_andParts : ∀ {a b : SmtTerm}, condDepth (.and a b) < 1000 → ∀ y ∈ andParts (.and a b),
    condDepth y < condDepth (.and a b) ∧ y ≠ .Boolean false
  | a, b, h, y, hy => by
    obtain ⟨ha, hb, hda, hdb⟩ := condDepth_and h
    simp only [andParts, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hda, ha⟩
    · cases b
      case and c d =>
        obtain ⟨h1, h2⟩ := condDepth_andParts (a := c) (b := d) (by omega) y hy
        exact ⟨by omega, h2⟩
      case Boolean v =>
        cases v
        · exact absurd rfl hb
        · simp [andParts] at hy
      all_goals (simp only [andParts, List.mem_singleton] at hy; subst hy; exact ⟨hdb, hb⟩)

theorem condDepth_orParts : ∀ {a b : SmtTerm}, condDepth (.or a b) < 1000 → ∀ y ∈ orParts (.or a b),
    condDepth y < condDepth (.or a b) ∧ y ≠ .Boolean true
  | a, b, h, y, hy => by
    obtain ⟨ha, hb, hda, hdb⟩ := condDepth_or h
    simp only [orParts, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hda, ha⟩
    · cases b
      case or c d =>
        obtain ⟨h1, h2⟩ := condDepth_orParts (a := c) (b := d) (by omega) y hy
        exact ⟨by omega, h2⟩
      case Boolean v =>
        cases v
        · simp [orParts] at hy
        · exact absurd rfl hb
      all_goals (simp only [orParts, List.mem_singleton] at hy; subst hy; exact ⟨hdb, hb⟩)

/-- **Below the depth of its connectives, `conjuncts` and `negated` don't depend on the depth they are given.** -/
theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem conjuncts_stable : ∀ (n : Nat) (c : SmtTerm), n < 1000 → condDepth c < n →
    conjuncts n c = conjuncts (n + 1) c ∧ negated n c = negated (n + 1) c
  | 0, _, _, h => by omega
  | n + 1, c, hn, h => by
    have ih := conjuncts_stable n
    constructor
    · cases c
      case and a b =>
        simp only [conjuncts]
        exact flatMap_congr' fun y hy => (ih y (by omega) (by
          have := (condDepth_andParts (by omega) y hy).1; omega)).1
      case not x =>
        cases x
        case or a b =>
          simp only [conjuncts]
          have hd : condDepth (.or a b) < n := by
            have : condDepth (.not (.or a b)) = condDepth (.or a b) + 1 := rfl
            omega
          exact flatMap_congr' fun y hy => (ih y (by omega) (by
            have := (condDepth_orParts (by omega) y hy).1; omega)).2
        case not e =>
          simp only [conjuncts]
          exact (ih e (by omega) (by simp only [condDepth] at h; omega)).1
        all_goals rfl
      case Boolean v => cases v <;> rfl
      all_goals rfl
    · cases c
      case or a b =>
        simp only [negated]
        exact flatMap_congr' fun y hy => (ih y (by omega) (by
          have := (condDepth_orParts (by omega) y hy).1; omega)).2
      case not e =>
        simp only [negated]
        exact (ih e (by omega) (by simp only [condDepth] at h; omega)).1
      case imp l r =>
        show conjuncts n l ++ negated n r = conjuncts (n + 1) l ++ negated (n + 1) r
        have hd : condDepth (.imp l r) = if r == .Boolean true then 1000 else max (condDepth l) (condDepth r) + 1 := rfl
        have hl : condDepth l < n := by rw [hd] at h; split at h <;> omega
        have hr : condDepth r < n := by rw [hd] at h; split at h <;> omega
        rw [(ih l (by omega) hl).1, (ih r (by omega) hr).2]
      all_goals rfl

theorem condDepth_imp {a b : SmtTerm} (h : condDepth (.imp a b) < 1000) :
    b ≠ .Boolean true ∧ condDepth a < condDepth (.imp a b) ∧ condDepth b < condDepth (.imp a b) := by
  by_cases hb : b = .Boolean true
  · subst hb; simp [condDepth] at h
  have e : condDepth (.imp a b) = max (condDepth a) (condDepth b) + 1 := by simp [condDepth, hb]
  exact ⟨hb, by omega, by omega⟩

theorem isSimple_mono {o : Ops} (hga : ∀ t g, o.guard t = some g → Atom g) {fs fs' : List SmtTerm} {x : SmtTerm}
    (hs : FactsSub fs fs') (h : isSimple o fs x = true) : isSimple o fs' x = true := by
  unfold isSimple at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h ⊢
  refine ⟨h.1, h.2.imp id fun h' => unguarded_mono hga hs h'⟩

/-! ## Operands simple under the facts of those before them -/

/-- Each of `xs` is simple under `fs` and the facts (`nx`) of those before it. -/
def SimpleSeq (o : Ops) (fs : List SmtTerm) (nx : SmtTerm → List SmtTerm) (xs : List SmtTerm) : Prop :=
  ∀ j (hj : j < xs.length), isSimple o (fs ++ (xs.take j).flatMap nx) xs[j] = true

section
variable {o : Ops} {nx : SmtTerm → List SmtTerm}

theorem simpleSeq_nil (fs : List SmtTerm) : SimpleSeq o fs nx [] := fun j hj => by simp at hj

theorem simpleSeq_cons {fs : List SmtTerm} {x : SmtTerm} {xs : List SmtTerm} :
    SimpleSeq o fs nx (x :: xs) ↔ isSimple o fs x = true ∧ SimpleSeq o (fs ++ nx x) nx xs := by
  constructor
  · intro h
    refine ⟨by have := h 0 (by simp); simp only [List.take_zero, List.flatMap_nil, List.append_nil, List.getElem_cons_zero] at this; exact this, fun j hj => ?_⟩
    have := h (j + 1) (by simp; omega)
    simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using this
  · rintro ⟨h1, h2⟩ j hj
    cases j with
    | zero => simpa using h1
    | succ j =>
      have := h2 j (by simp at hj; omega)
      simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using this

theorem simpleSeq_append {fs : List SmtTerm} : ∀ {l l' : List SmtTerm},
    SimpleSeq o fs nx (l ++ l') ↔ SimpleSeq o fs nx l ∧ SimpleSeq o (fs ++ l.flatMap nx) nx l'
  | [], l' => by simp [simpleSeq_nil]
  | x :: l, l' => by
    rw [List.cons_append, simpleSeq_cons, simpleSeq_cons, simpleSeq_append]
    simp only [List.flatMap_cons, List.append_assoc, and_assoc]

theorem simpleSeq_mono (hga : ∀ t g, o.guard t = some g → Atom g) {fs fs' : List SmtTerm} {xs : List SmtTerm}
    (hs : FactsSub fs fs') (h : SimpleSeq o fs nx xs) : SimpleSeq o fs' nx xs := fun j hj =>
  isSimple_mono hga (hs.append _) (h j hj)

theorem simpleSeq_take {fs : List SmtTerm} {xs : List SmtTerm} (h : SimpleSeq o fs nx xs) (k : Nat) :
    SimpleSeq o fs nx (xs.take k) := fun j hj => by
  have hj' : j < xs.length := by simp at hj; omega
  have := h j hj'
  simp only [List.length_take] at hj
  rw [List.take_take, Nat.min_eq_left (by omega), List.getElem_take]
  exact this

/-- **Leaving out operands whose facts are among those before them** keeps the others simple. -/
theorem simpleSeq_filter (hga : ∀ t g, o.guard t = some g → Atom g) (p : SmtTerm → Bool) :
    ∀ {fs : List SmtTerm} {xs : List SmtTerm}, SimpleSeq o fs nx xs →
      (∀ x ∈ xs, p x = false → FactsSub (nx x) fs) → SimpleSeq o fs nx (xs.filter p)
  | _, [], _, _ => simpleSeq_nil _
  | fs, x :: xs, h, hp => by
    rw [simpleSeq_cons] at h
    have hp' : ∀ y ∈ xs, p y = false → FactsSub (nx y) (fs ++ nx x) := fun y hy hf g hg hm =>
      List.mem_append_left _ (hp y (List.mem_cons_of_mem _ hy) hf g hg hm)
    have ih := simpleSeq_filter hga p h.2 hp'
    rw [List.filter_cons]
    split
    · exact simpleSeq_cons.mpr ⟨h.1, ih⟩
    · next hx =>
      refine simpleSeq_mono hga (fun g hg hm => ?_) ih
      rcases List.mem_append.mp hm with hm | hm
      · exact hm
      · exact hp x List.mem_cons_self (by simpa using hx) g hg hm

/-- **Leaving out the repeated operands** keeps the others simple. -/
theorem simpleSeq_eraseDups (hga : ∀ t g, o.guard t = some g → Atom g) :
    ∀ (n : Nat) {fs : List SmtTerm} {xs : List SmtTerm}, xs.length ≤ n → SimpleSeq o fs nx xs →
      SimpleSeq o fs nx xs.eraseDups
  | _, _, [], _, _ => by simp [simpleSeq_nil]
  | n + 1, fs, x :: xs, hl, h => by
    rw [List.eraseDups_cons]
    rw [simpleSeq_cons] at h ⊢
    refine ⟨h.1, simpleSeq_eraseDups hga n (le_trans (List.length_filter_le _ _) (by simp at hl; omega)) ?_⟩
    refine simpleSeq_filter hga _ h.2 fun y _ hy => ?_
    have : y = x := by simpa using hy
    subst this
    exact fun g _ hm => List.mem_append_right _ hm
  | 0, _, _ :: _, hl, _ => by simp at hl

/-- **The operands that `simpler` keeps are simple**, where those that it leaves out for being the unit have facts
among those before them. -/
theorem simpleSeq_simpler (hga : ∀ t g, o.guard t = some g → Atom g) {u st : SmtTerm} {fs xs : List SmtTerm}
    (hu : ∀ g, Atom g → g ∉ nx u) (h : SimpleSeq o fs nx xs) : SimpleSeq o fs nx (simpler u st xs) := by
  unfold simpler
  apply simpleSeq_eraseDups hga _ le_rfl
  have hf := simpleSeq_filter hga (· != u) h fun x _ hx g hg hm => by
    have : x = u := by simpa using hx
    subst this; exact absurd hm (hu g hg)
  split
  · exact simpleSeq_take hf _
  · exact hf

theorem facts_simple {fs xs : List SmtTerm} (h : SimpleSeq o fs nx xs) :
    ∀ q ∈ simpleGroups.facts nx fs xs, isSimple o q.2 q.1 = true := by
  induction xs generalizing fs with
  | nil => simp [simpleGroups.facts]
  | cons x xs ih =>
    rw [simpleSeq_cons] at h
    intro q hq
    simp only [simpleGroups.facts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

theorem takeWhile_all {α : Type} (p : α → Bool) : ∀ (l : List α), (∀ q ∈ l, p q = true) → l.takeWhile p = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.takeWhile_cons, h x List.mem_cons_self]
    simp only [↓reduceIte, takeWhile_all p l fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem mem_takeWhile_pred {α : Type} (p : α → Bool) : ∀ (l : List α) {q : α}, q ∈ l.takeWhile p → p q = true
  | [], _, h => by simp at h
  | x :: l, q, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · next hx =>
      rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact mem_takeWhile_pred p l h
    · simp at h

theorem group_all (l : List (SmtTerm × List SmtTerm)) (h : ∀ q ∈ l, isSimple o q.2 q.1 = true) (hl : l ≠ []) :
    simpleGroups.group o l = [l.map (·.1)] := by
  obtain ⟨⟨e, f⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [simpleGroups.group]
  have he : isSimple o f e = true := h _ List.mem_cons_self
  have htw : ((e, f) :: rest).takeWhile (fun (e, f) => isSimple o f e) = (e, f) :: rest :=
    takeWhile_all _ _ fun q hq => h q hq
  simp only [he, ↓reduceIte, htw, List.length_cons, Nat.add_sub_cancel, List.drop_length]
  rw [simpleGroups.group]

/-- **The operands simple under the facts of those before them are one group.** -/
theorem simpleGroups_seq {fs xs : List SmtTerm} (h : SimpleSeq o fs nx xs) (hne : xs ≠ []) :
    simpleGroups o fs xs nx = [xs] := by
  unfold simpleGroups
  rw [group_all _ (facts_simple h) (by cases xs <;> simp_all [simpleGroups.facts])]
  congr 1
  clear h hne
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih => simp [simpleGroups.facts, ih]

theorem hasCall_andParts {n : Nat} : ∀ {t : SmtTerm}, hasCall o n t = false → ∀ y ∈ andParts t, hasCall o n y = false
  | t, h, y, hy => by
    unfold andParts at hy
    split at hy
    · next a b =>
      cases n with
      | zero => simp [hasCall] at h
      | succ n =>
        rw [hasCall] at h
        simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
        have ha : hasCall o n a = false := by simpa using h.2 ⟨a, by simp [argsOf]⟩ (List.mem_attach _ _)
        have hb : hasCall o n b = false := by simpa using h.2 ⟨b, by simp [argsOf]⟩ (List.mem_attach _ _)
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hasCall_succ ha
        · exact hasCall_succ (hasCall_andParts (n := n) hb y hy)
    · simp at hy
    · simp only [List.mem_singleton] at hy; subst hy; exact h
termination_by t => sizeOf t

theorem hasCall_orParts {n : Nat} : ∀ {t : SmtTerm}, hasCall o n t = false → ∀ y ∈ orParts t, hasCall o n y = false
  | t, h, y, hy => by
    unfold orParts at hy
    split at hy
    · next a b =>
      cases n with
      | zero => simp [hasCall] at h
      | succ n =>
        rw [hasCall] at h
        simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
        have ha : hasCall o n a = false := by simpa using h.2 ⟨a, by simp [argsOf]⟩ (List.mem_attach _ _)
        have hb : hasCall o n b = false := by simpa using h.2 ⟨b, by simp [argsOf]⟩ (List.mem_attach _ _)
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hasCall_succ ha
        · exact hasCall_succ (hasCall_orParts (n := n) hb y hy)
    · simp at hy
    · simp only [List.mem_singleton] at hy; subst hy; exact h
termination_by t => sizeOf t

/-- **The operands of a simple conjunction are simple under the facts of those before them.** -/
theorem simpleSeq_andParts {F : List SmtTerm} {a b : SmtTerm} (h : isSimple o F (.and a b) = true) :
    SimpleSeq o F conjunctsF (andParts (.and a b)) := by
  intro j hj
  unfold isSimple at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h ⊢
  refine ⟨hasCall_andParts h.1 _ (List.getElem_mem hj), h.2.imp id fun h' => ?_⟩
  rw [unguarded] at h'
  exact unguarded_succ (((foldl_ug_false _ _ _ _ _).mp h').2 j hj)

theorem simpleSeq_orParts {F : List SmtTerm} {a b : SmtTerm} (h : isSimple o F (.or a b) = true) :
    SimpleSeq o F negatedF (orParts (.or a b)) := by
  intro j hj
  unfold isSimple at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h ⊢
  refine ⟨hasCall_orParts h.1 _ (List.getElem_mem hj), h.2.imp id fun h' => ?_⟩
  rw [unguarded] at h'
  exact unguarded_succ (((foldl_ug_false _ _ _ _ _).mp h').2 j hj)

/-- **The operands that `andC` reads of simple operands are simple.** -/
theorem simpleSeq_andFlat (hga : ∀ t g, o.guard t = some g → Atom g) :
    ∀ {fs g : List SmtTerm}, SimpleSeq o fs conjunctsF g → SimpleSeq o fs conjunctsF (g.flatMap andFlat)
  | _, [], _ => simpleSeq_nil _
  | fs, x :: g, h => by
    rw [simpleSeq_cons] at h
    rw [List.flatMap_cons, simpleSeq_append]
    cases x
    case and a b =>
      refine ⟨simpleSeq_andParts h.1, simpleSeq_mono hga ?_ (simpleSeq_andFlat hga h.2)⟩
      refine FactsSub.append (FactsSub.refl fs) _ |>.trans ?_
      intro y hy hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ hm
      · refine List.mem_append_right _ ?_
        have : conjunctsF (.and a b) = (andParts (.and a b)).flatMap (conjuncts 999) := rfl
        rw [this, List.mem_flatMap] at hm
        obtain ⟨z, hz, hm⟩ := hm
        exact List.mem_flatMap.mpr ⟨z, hz, (atom_mem hy 999 z).1 hm⟩
    all_goals exact ⟨simpleSeq_cons.mpr ⟨h.1, simpleSeq_nil _⟩, by simpa [andFlat] using simpleSeq_andFlat hga h.2⟩

theorem simpleSeq_orFlat (hga : ∀ t g, o.guard t = some g → Atom g) :
    ∀ {fs g : List SmtTerm}, SimpleSeq o fs negatedF g → SimpleSeq o fs negatedF (g.flatMap orFlat)
  | _, [], _ => simpleSeq_nil _
  | fs, x :: g, h => by
    rw [simpleSeq_cons] at h
    rw [List.flatMap_cons, simpleSeq_append]
    cases x
    case or a b =>
      refine ⟨simpleSeq_orParts h.1, simpleSeq_mono hga ?_ (simpleSeq_orFlat hga h.2)⟩
      intro y hy hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ hm
      · refine List.mem_append_right _ ?_
        have : negatedF (.or a b) = (orParts (.or a b)).flatMap (negated 999) := rfl
        rw [this, List.mem_flatMap] at hm
        obtain ⟨z, hz, hm⟩ := hm
        exact List.mem_flatMap.mpr ⟨z, hz, (atom_mem hy 999 z).2 hm⟩
    all_goals exact ⟨simpleSeq_cons.mpr ⟨h.1, simpleSeq_nil _⟩, by simpa [orFlat] using simpleSeq_orFlat hga h.2⟩

/-- **What `andC` keeps of simple operands is simple.** -/
theorem simpleSeq_andC (hga : ∀ t g, o.guard t = some g → Atom g) {fs g : List SmtTerm}
    (h : SimpleSeq o fs conjunctsF g) :
    SimpleSeq o fs conjunctsF (simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat)) :=
  simpleSeq_simpler hga (fun _ _ hm => by simp [conjunctsF, conjuncts] at hm) (simpleSeq_andFlat hga h)

theorem simpleSeq_orC (hga : ∀ t g, o.guard t = some g → Atom g) {fs g : List SmtTerm}
    (h : SimpleSeq o fs negatedF g) :
    SimpleSeq o fs negatedF (simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat)) :=
  simpleSeq_simpler hga (fun y hy hm => by
    simp only [negatedF, negated, List.mem_singleton] at hm
    exact hy.2.2 hm) (simpleSeq_orFlat hga h)

theorem facts_length_seq (F : List SmtTerm) : ∀ xs : List SmtTerm, (simpleGroups.facts nx F xs).length = xs.length := by
  intro xs
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih => simp [simpleGroups.facts, ih]

theorem facts_map' (F : List SmtTerm) : ∀ xs : List SmtTerm, (simpleGroups.facts nx F xs).map (·.1) = xs := by
  intro xs
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih => simp [simpleGroups.facts, ih]

theorem facts_get (F : List SmtTerm) : ∀ (xs : List SmtTerm) (j : Nat) (hj : j < (simpleGroups.facts nx F xs).length),
    (simpleGroups.facts nx F xs)[j] = (xs[j]'(by rw [facts_length_seq] at hj; exact hj), F ++ (xs.take j).flatMap nx) := by
  intro xs
  induction xs generalizing F with
  | nil => intro j hj; simp [simpleGroups.facts] at hj
  | cons x xs ih =>
    intro j hj
    cases j with
    | zero => simp [simpleGroups.facts]
    | succ j =>
      simp only [simpleGroups.facts, List.getElem_cons_succ]
      rw [ih]
      simp [List.take_succ_cons, List.flatMap_cons, List.append_assoc]

theorem facts_take (F : List SmtTerm) : ∀ (xs : List SmtTerm) (m : Nat),
    (simpleGroups.facts nx F xs).take m = simpleGroups.facts nx F (xs.take m) := by
  intro xs
  induction xs generalizing F with
  | nil => intro m; simp [simpleGroups.facts]
  | cons x xs ih =>
    intro m
    cases m with
    | zero => simp [simpleGroups.facts]
    | succ m => simp [simpleGroups.facts, ih]

theorem facts_drop (F : List SmtTerm) : ∀ (xs : List SmtTerm) (m : Nat),
    (simpleGroups.facts nx F xs).drop m = simpleGroups.facts nx (F ++ (xs.take m).flatMap nx) (xs.drop m) := by
  intro xs
  induction xs generalizing F with
  | nil => intro m; simp [simpleGroups.facts]
  | cons x xs ih =>
    intro m
    cases m with
    | zero => simp [simpleGroups.facts]
    | succ m => simp [simpleGroups.facts, ih, List.append_assoc]

theorem simpleSeq_of_facts {F xs : List SmtTerm}
    (h : ∀ q ∈ simpleGroups.facts nx F xs, isSimple o q.2 q.1 = true) : SimpleSeq o F nx xs := by
  intro j hj
  have hj' : j < (simpleGroups.facts nx F xs).length := by rw [facts_length_seq]; exact hj
  have := h _ (List.getElem_mem hj')
  rw [facts_get] at this
  exact this

/-- Each group is one operand, or operands simple under `F`, the facts of the groups before it, and those before
them. -/
def GroupsOk (o : Ops) (nx : SmtTerm → List SmtTerm) : List SmtTerm → List (List SmtTerm) → Prop
  | _, [] => True
  | F, g :: gs => ((∃ q, g = [q]) ∨ SimpleSeq o F nx g) ∧ GroupsOk o nx (F ++ g.flatMap nx) gs

/-- **The groups that `simpleGroups` makes are one operand, or operands simple under the facts of those before
them.** -/
theorem group_facts : ∀ (F xs : List SmtTerm), GroupsOk o nx F (simpleGroups.group o (simpleGroups.facts nx F xs))
  | _, [] => by simp [simpleGroups.facts, simpleGroups.group, GroupsOk]
  | F, x :: xs => by
    have hfx : simpleGroups.facts nx F (x :: xs) = (x, F) :: simpleGroups.facts nx (F ++ nx x) xs := rfl
    rw [hfx, simpleGroups.group]
    split
    · next hs =>
      generalize hsp : ((x, F) :: simpleGroups.facts nx (F ++ nx x) xs).takeWhile (fun (e, f) => isSimple o f e) = span
      have hspan : span = simpleGroups.facts nx F ((x :: xs).take span.length) := by
        rw [← facts_take, hfx]
        have := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (fun (p : SmtTerm × List SmtTerm) =>
          match p with | (e, f) => isSimple o f e) (l := (x, F) :: simpleGroups.facts nx (F ++ nx x) xs))
        rw [hsp] at this
        exact this
      have hpos : 0 < span.length := by
        rw [← hsp, List.takeWhile_cons]; simp [hs]
      have hrest : (simpleGroups.facts nx (F ++ nx x) xs).drop (span.length - 1) =
          simpleGroups.facts nx (F ++ ((x :: xs).take span.length).flatMap nx) ((x :: xs).drop span.length) := by
        rw [facts_drop]
        obtain ⟨m, hm⟩ : ∃ m, span.length = m + 1 := ⟨span.length - 1, by omega⟩
        rw [hm]; simp [List.take_succ_cons, List.flatMap_cons, List.append_assoc]
      have hm : span.map (·.1) = (x :: xs).take span.length := by
        have := facts_map' (nx := nx) F ((x :: xs).take span.length)
        rw [← hspan] at this
        exact this
      dsimp only
      rw [hrest, hm]
      refine ⟨.inr ?_, ?_⟩
      · have hall : ∀ q ∈ span, isSimple o q.2 q.1 = true := by
          intro q hq; rw [← hsp] at hq; exact mem_takeWhile_pred (fun (p : SmtTerm × List SmtTerm) => match p with | (e, f) => isSimple o f e) _ hq
        rw [hspan] at hall
        exact simpleSeq_of_facts hall
      · exact group_facts _ _
    · exact ⟨.inl ⟨x, rfl⟩, by simpa using group_facts (F ++ nx x) xs⟩
termination_by _ xs => xs.length
decreasing_by
  all_goals first | (simp_wf; omega) | simp_wf

theorem GroupsOk.get : ∀ {F : List SmtTerm} {gs : List (List SmtTerm)}, GroupsOk o nx F gs →
    ∀ k (hk : k < gs.length), (∃ q, gs[k] = [q]) ∨ SimpleSeq o (F ++ (gs.take k).flatten.flatMap nx) nx gs[k]
  | _, [], _, k, hk => by simp at hk
  | F, g :: gs, ⟨h1, h2⟩, k, hk => by
    cases k with
    | zero => simpa using h1
    | succ k =>
      have := GroupsOk.get h2 k (by simp at hk; omega)
      simpa [List.take_succ_cons, List.flatten_cons, List.flatMap_append, List.append_assoc] using this

/-- `group_facts` for `simpleGroups`. -/
theorem simpleGroups_facts (fs ps : List SmtTerm) (k : Nat) (hk : k < (simpleGroups o fs ps nx).length) :
    (∃ q, (simpleGroups o fs ps nx)[k] = [q]) ∨
      SimpleSeq o (fs ++ ((simpleGroups o fs ps nx).take k).flatten.flatMap nx) nx (simpleGroups o fs ps nx)[k] :=
  (group_facts fs ps).get k hk

end

end Inox.Rules.Coverage.Gen
