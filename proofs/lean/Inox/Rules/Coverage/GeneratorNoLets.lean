/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach

@[expose] public section

/-!
# The generator adds no lets

The marks of lets (`markVar`, read by `letVarOf`) are conditionals whose condition is
`(xor (= x y) true)` of two strings. `rec` consumes the marks of the lets that it meets (`recLets`), and
what it builds of other terms has none: its conditionals are those of the source, the conditions of the
merged arguments (`ifC` of a fresh blocker) and the negations of conditionals (`negate`), whose
conditions are those of the source.

`NoLets t` says that no subterm of `t` (outside of binders but those of quantifiers) is a mark. On such
inputs, what `rec`, `recLets`, `recAnd`, `andChain`, `recOr` and `orChain` make is `NoLets`, and so is
the body of every printed clause (`hiddenTag` false) that they add (`gen_noLets`, `gen_adds`). The clauses
of the state that the run starts from may have marks: the statement is about the clauses that the run adds
after them. `mergeCalls` rewrites the clauses of the branches of a conditional, which the run itself added.

The statement needs of the operations that the guard of a term without marks has none (`GuardKeeps`), and
what `Hyp` says (fresh symbols are constants; no quotients, no constructions with invariants, no lifted
assumptions).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Sites

/-- No subterm of `t` is the mark of a let variable (`letVarOf`). -/
def NoLets (t : SmtTerm) : Prop := Free (fun s => (letVarOf s).isSome = true) t

/-! ## Terms without marks -/

theorem NoLets.arg {t a : SmtTerm} (h : NoLets t) (ha : a ∈ argsOf t) : NoLets a := Free.arg h ha
theorem NoLets.bodies {t : SmtTerm} (h : NoLets t) : ∀ b ∈ bodiesOf t, NoLets b := Free.bodies h

theorem NoLets.noMark {t : SmtTerm} (h : NoLets t) : letVarOf t = none := by
  have hn := Free.not h
  cases hv : letVarOf t
  · rfl
  · rw [hv] at hn; simp at hn

theorem argClosed_noLets : ArgClosed NoLets := fun h ha => NoLets.arg h ha

/-- Whether a conditional is a mark depends on its condition only. -/
theorem letVarOf_ite_congr {c a b x y : SmtTerm} (h : letVarOf (.ite c a b) = none) :
    letVarOf (.ite c x y) = none := by
  unfold letVarOf
  split
  · next heq => cases heq; simp [letVarOf] at h
  · rfl

theorem letVarOf_ite_uconst (s : native_String) (T : SmtType) (x y : SmtTerm) :
    letVarOf (.ite (.UConst s T) x y) = none := by simp [letVarOf]

theorem noLets_mk {t : SmtTerm} (hv : letVarOf t = none) (ha : ∀ a ∈ argsOf t, NoLets a)
    (hb : ∀ b ∈ bodiesOf t, NoLets b) : NoLets t :=
  ⟨by simp [hv], ha, hb⟩

theorem noLets_of_args {t : SmtTerm} (hv : letVarOf t = none) (hb : bodiesOf t = [])
    (ha : ∀ a ∈ argsOf t, NoLets a) : NoLets t :=
  noLets_mk hv ha (by simp [hb])

theorem noLets_bool (b : Bool) : NoLets (.Boolean b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf])

theorem noLets_uconst (s : native_String) (T : SmtType) : NoLets (.UConst s T) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf])

theorem noLets_of_uconst {t : SmtTerm} (h : ∃ s T, t = .UConst s T) : NoLets t := by
  obtain ⟨s, T, rfl⟩ := h; exact noLets_uconst s T

theorem noLets_not {a : SmtTerm} (ha : NoLets a) : NoLets (.not a) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha])

theorem noLets_and {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.and a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_or {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.or a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_imp {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.imp a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_eq {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.eq a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_apply {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.Apply a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_ite {c a b : SmtTerm} (hv : letVarOf (.ite c a b) = none) (hc : NoLets c) (ha : NoLets a)
    (hb : NoLets b) : NoLets (.ite c a b) :=
  noLets_of_args hv (by simp [bodiesOf]) (by simp [argsOf, hc, ha, hb])

theorem noLets_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, NoLets x) : NoLets (andOf xs) :=
  free_andOf' (by simp [letVarOf]) (fun _ _ => by simp [letVarOf]) h

theorem noLets_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, NoLets x) : NoLets (orOf xs) :=
  free_orOf' (by simp [letVarOf]) (fun _ _ => by simp [letVarOf]) h

theorem noLets_andC {es : List SmtTerm} (h : ∀ x ∈ es, NoLets x) : NoLets (andC es) :=
  free_andC' (by simp [letVarOf]) (fun _ _ => by simp [letVarOf]) h

theorem noLets_orC {es : List SmtTerm} (h : ∀ x ∈ es, NoLets x) : NoLets (orC es) :=
  free_orC' (by simp [letVarOf]) (fun _ _ => by simp [letVarOf]) h

theorem noLets_pair {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : ∀ x ∈ [a, b], NoLets x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- `negate` makes no mark: its conditionals are those of the term, with the same conditions. -/
theorem noLets_negate : ∀ (n : Nat) {e : SmtTerm}, NoLets e → NoLets (negate n e)
  | 0, _, h => noLets_not h
  | n + 1, e, h => by
    unfold negate
    split
    · exact h.arg (by simp [argsOf])
    · exact noLets_andC (noLets_pair (h.arg (by simp [argsOf])) (noLets_negate n (h.arg (by simp [argsOf]))))
    · exact noLets_andC (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact noLets_negate n (free_orParts h y hy))
    · exact noLets_orC (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact noLets_negate n (free_andParts h y hy))
    all_goals first
      | exact noLets_not h
      | exact noLets_bool _
      | exact noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact h.arg (by simp [argsOf]))
      | exact noLets_ite (letVarOf_ite_congr h.noMark) (h.arg (by simp [argsOf]))
          (noLets_negate n (h.arg (by simp [argsOf]))) (noLets_negate n (h.arg (by simp [argsOf])))

theorem noLets_notC {e : SmtTerm} (h : NoLets e) : NoLets (notC e) := noLets_negate 1000 h

theorem noLets_impliesC : ∀ (n : Nat) {l r : SmtTerm}, NoLets l → NoLets r → NoLets (impliesC n l r)
  | 0, _, _, hl, hr => noLets_imp hl hr
  | n + 1, l, r, hl, hr => by
    unfold impliesC
    split
    · exact noLets_bool true
    · exact noLets_bool true
    · exact hr
    · exact noLets_not hl
    · exact noLets_impliesC n (noLets_andC (noLets_pair hl (hr.arg (by simp [argsOf])))) (hr.arg (by simp [argsOf]))
    · exact noLets_imp hl hr

/-- `ifC` makes no mark where its condition makes none of a conditional, as a constant doesn't. -/
theorem noLets_ifC {c t e : SmtTerm} (hcv : ∀ x y, letVarOf (.ite c x y) = none) (hc : NoLets c)
    (ht : NoLets t) (he : NoLets e) : NoLets (ifC c t e) := by
  unfold ifC
  split
  · exact ht
  · split <;> (try split) <;> (try split) <;> first
      | exact hc | exact ht | exact he
      | exact noLets_notC hc
      | exact noLets_orC (noLets_pair hc he)
      | exact noLets_orC (noLets_pair (noLets_notC hc) ht)
      | exact noLets_andC (noLets_pair (noLets_notC hc) he)
      | exact noLets_andC (noLets_pair hc ht)
      | exact noLets_ite (hcv _ _) hc ht he

/-- The operation of a term that is no conditional, at arguments without marks, has none. -/
theorem noLets_withArgsOf {t : SmtTerm} {as : List SmtTerm} (hI : ∀ c a b, t ≠ .ite c a b) (ht : NoLets t)
    (has : ∀ a ∈ as, NoLets a) (hl : as.length = (argsOf t).length) : NoLets (withArgsOf t as) := by
  refine ⟨fun hv => ?_, fun a ha => has a (argsOf_withArgsOf t as hl ▸ ha),
    fun b hb => ht.bodies b (bodies_withArgsOf hl hb)⟩
  unfold letVarOf at hv
  split at hv
  · next heq => obtain ⟨c', x', y', h'⟩ := withArgsOf_ite heq; exact hI c' x' y' h'
  · simp at hv

/-- Replacing a subterm by a constant makes no mark. -/
theorem noLets_replaceT {a b : SmtTerm} (hb : ∃ s T, b = .UConst s T) :
    ∀ (n : Nat) {t : SmtTerm}, NoLets t → NoLets (replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    unfold replaceT
    split
    · exact noLets_of_uconst hb
    · rw [run_mapArgsM_pure]
      refine ⟨fun hv => ?_, fun y hy => ?_, fun d hd => h.bodies d (bodies_withArgsOf (by simp) hd)⟩
      · obtain ⟨⟨x, w⟩, hw⟩ := Option.isSome_iff_exists.mp hv
        obtain ⟨v, hv', -⟩ := letVarOf_replaceT hb hw
        rw [h.noMark] at hv'; cases hv'
      · rw [argsOf_withArgsOf t _ (by simp)] at hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact noLets_replaceT hb n (h.arg hz)

theorem noLets_foldl_apply : ∀ {args : List SmtTerm} {h : SmtTerm}, NoLets h → (∀ a ∈ args, NoLets a) →
    NoLets (args.foldl .Apply h)
  | [], _, hh, _ => hh
  | a :: args, _, hh, ha => by
    simp only [List.foldl_cons]
    exact noLets_foldl_apply (noLets_apply hh (ha a (by simp))) fun x hx => ha x (by simp [hx])

/-- The body of a let has marks: a term without marks is no let. -/
theorem letOf_mark {e b : SmtTerm} {ms : List SmtTerm} (h : letOf e = some (ms, b)) :
    ∃ m ∈ ms, (letVarOf m).isSome = true := by
  unfold letOf at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · next hne =>
        cases h
        cases h1 : (letMarks _).isEmpty
        · cases h2 : (letMarks _).all (fun m => (letVarOf m).isSome)
          · rw [h1, h2] at hne; simp at hne
          · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (by simpa using h1)
            exact ⟨m, hm, List.all_eq_true.mp h2 m hm⟩
        · rw [h1] at hne; simp at hne
  · cases h

theorem NoLets.letOf_none {e : SmtTerm} (h : NoLets e) : letOf e = none := by
  cases hl : letOf e with
  | none => rfl
  | some mb =>
    obtain ⟨ms, b⟩ := mb
    obtain ⟨m, hm, hv⟩ := letOf_mark hl
    exact absurd hv (Free.not ((letOf_closed argClosed_noLets hl h).1 m hm))

theorem NoLets.assumeOf {e c b : SmtTerm} (h : NoLets e) (hab : Gen.assumeOf e = some (c, b)) :
    NoLets c ∧ NoLets b :=
  assumeOf_closed argClosed_noLets hab h

def eqLeft : SmtTerm → Option SmtTerm
  | .eq m _ => some m
  | _ => none

/-- Neither a conjunction nor an equation: what replacing keeps out of the marks of a let. -/
def NotAE (t : SmtTerm) : Prop := (∀ x y, t ≠ .and x y) ∧ ∀ x y, t ≠ .eq x y

theorem letMarks_of_not_eq {c : SmtTerm} (h : ∀ m z, c ≠ .eq m z) :
    letMarks c = (andParts c).filterMap eqLeft := by
  unfold letMarks
  split
  · exact absurd rfl (h _ _)
  · rfl

theorem andParts_single {t : SmtTerm} (h1 : ∀ x y, t ≠ .and x y) (h2 : t ≠ .Boolean true) : andParts t = [t] := by
  unfold andParts
  split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl h2
  · rfl

theorem withArgsOf_and {t : SmtTerm} {as : List SmtTerm} {x y : SmtTerm} (h : withArgsOf t as = .and x y) :
    ∃ x' y', t = .and x' y' := by
  cases t <;> simp only [withArgsOf, reduceCtorEq] at h
  exact ⟨_, _, rfl⟩

theorem withArgsOf_eq {t : SmtTerm} {as : List SmtTerm} {x y : SmtTerm} (h : withArgsOf t as = .eq x y) :
    ∃ x' y', t = .eq x' y' := by
  cases t <;> simp only [withArgsOf, reduceCtorEq] at h
  exact ⟨_, _, rfl⟩

theorem withArgsOf_xor {t : SmtTerm} {as : List SmtTerm} {x y : SmtTerm} (h : withArgsOf t as = .xor x y) :
    ∃ x' y', t = .xor x' y' := by
  cases t <;> simp only [withArgsOf, reduceCtorEq] at h
  exact ⟨_, _, rfl⟩

theorem withArgsOf_true {t : SmtTerm} {as : List SmtTerm} (h : withArgsOf t as = .Boolean true) :
    t = .Boolean true := by
  cases t <;> simp only [withArgsOf, reduceCtorEq] at h
  exact h

theorem replaceT_eq_rep {a b : SmtTerm} (n : Nat) (t : SmtTerm) :
    replaceT a b (n + 1) t = if t = a then b else withArgsOf t ((argsOf t).map (replaceT a b n)) := by
  rw [replaceT, run_mapArgsM_pure]

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
    ∀ {x : α}, x ∈ l1 → ∃ y ∈ l2, R x y
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hr ht, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, h'⟩ := forall₂_mem_left ht h; exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩

section
variable {a b : SmtTerm} (ha : NotAE a) (hb : ∃ s T, b = .UConst s T)
include ha hb

omit ha in
theorem rep_eq_pre : ∀ (n : Nat) {p m' z' : SmtTerm}, replaceT a b n p = .eq m' z' →
    ∃ m z k, p = .eq m z ∧ m' = replaceT a b k m
  | 0, p, m', z', h => ⟨m', z', 0, h, rfl⟩
  | n + 1, p, m', z', h => by
    rw [replaceT_eq_rep] at h
    split at h
    · obtain ⟨s, T, rfl⟩ := hb; cases h
    · obtain ⟨m, z, rfl⟩ := withArgsOf_eq h
      simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ,
        SmtTerm.eq.injEq] at h
      exact ⟨m, z, n, rfl, h.1.symm⟩

omit hb in
theorem rep_eq_post : ∀ (n : Nat) {m z : SmtTerm}, ∃ k, ∃ z', replaceT a b n (.eq m z) = .eq (replaceT a b k m) z'
  | 0, m, z => ⟨0, z, rfl⟩
  | n + 1, m, z => by
    rw [replaceT_eq_rep, ite_eq_right (fun h => ha.2 m z h.symm)]
    exact ⟨n, _, rfl⟩

/-- The left sides of the equations of a part, before and after the replacement. -/
def RepRel (a b : SmtTerm) (m m' : SmtTerm) : Prop := ∃ k, m' = replaceT a b k m

omit ha in
theorem rep_not_and_true : ∀ (n : Nat) {y : SmtTerm}, (∀ x z, y ≠ .and x z) → y ≠ .Boolean true →
    (∀ x z, replaceT a b n y ≠ .and x z) ∧ replaceT a b n y ≠ .Boolean true
  | 0, y, h1, h2 => ⟨h1, h2⟩
  | n + 1, y, h1, h2 => by
    rw [replaceT_eq_rep]
    split
    · obtain ⟨s, T, rfl⟩ := hb; exact ⟨fun _ _ h => (by cases h), fun h => (by cases h)⟩
    · refine ⟨fun x z h => ?_, fun h => h2 (withArgsOf_true h)⟩
      obtain ⟨x', z', h'⟩ := withArgsOf_and h; exact h1 x' z' h'

theorem filter_single : ∀ (n : Nat) (p : SmtTerm),
    List.Forall₂ (RepRel a b) ([p].filterMap eqLeft) ([replaceT a b n p].filterMap eqLeft) := by
  intro n p
  cases hp : eqLeft p with
  | none =>
    cases hq : eqLeft (replaceT a b n p) with
    | none => simp [hp, hq]
    | some m' =>
      exfalso
      cases hr : replaceT a b n p <;> rw [hr] at hq <;> simp only [eqLeft, reduceCtorEq] at hq
      obtain ⟨m, z, k, rfl, -⟩ := rep_eq_pre hb n hr
      simp [eqLeft] at hp
  | some m =>
    have : ∃ z, p = .eq m z := by
      cases p <;> simp only [eqLeft, reduceCtorEq, Option.some.injEq] at hp
      exact ⟨_, by rw [hp]⟩
    obtain ⟨z, rfl⟩ := this
    obtain ⟨k, z', hk⟩ := rep_eq_post ha n (m := m) (z := z)
    rw [hk]
    show List.Forall₂ _ [m] [replaceT a b k m]
    exact .cons ⟨k, rfl⟩ .nil

theorem filter_andParts : ∀ (y : SmtTerm) (n : Nat),
    List.Forall₂ (RepRel a b) ((andParts y).filterMap eqLeft) ((andParts (replaceT a b n y)).filterMap eqLeft)
  | y, 0 => by
    simp only [replaceT]
    exact List.forall₂_same.mpr fun m _ => ⟨0, rfl⟩
  | y, n + 1 => by
    by_cases hya : y = a
    · subst hya
      rw [replaceT_eq_rep, ite_eq_left rfl]
      obtain ⟨s, T, rfl⟩ := hb
      have h1 : andParts (.UConst s T) = [.UConst s T] := andParts_single (fun _ _ h => by cases h) (fun h => by cases h)
      rw [h1]
      by_cases ht : y = .Boolean true
      · subst ht; simp [andParts, eqLeft]
      · rw [andParts_single ha.1 ht]
        have : eqLeft y = none := by
          cases hy : y <;> first | rfl | exact absurd hy (ha.2 _ _)
        have h2 : eqLeft (.UConst s T) = none := rfl
        simp only [List.filterMap_cons, List.filterMap_nil, this, h2]
        exact .nil
    · by_cases hA : ∃ p q, y = .and p q
      · obtain ⟨p, q, rfl⟩ := hA
        rw [replaceT_eq_rep, ite_eq_right hya]
        simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ, andParts]
        have hh := filter_single ha hb n p
        have ht := filter_andParts q n
        have e : ∀ (p : SmtTerm) l, (p :: l).filterMap eqLeft = [p].filterMap eqLeft ++ l.filterMap eqLeft :=
          fun p l => by rw [← List.singleton_append, List.filterMap_append]
        rw [e p, e (replaceT a b n p)]
        exact List.rel_append hh ht
      · have h1 : ∀ x z, y ≠ .and x z := fun x z h => hA ⟨x, z, h⟩
        by_cases ht : y = .Boolean true
        · subst ht
          rw [replaceT_eq_rep, ite_eq_right hya]
          simp [withArgsOf, andParts]
        · rw [andParts_single h1 ht]
          obtain ⟨h1', ht'⟩ := rep_not_and_true hb (n + 1) h1 ht
          rw [andParts_single h1' ht']
          exact filter_single ha hb (n + 1) y
termination_by y => sizeOf y

theorem letMarks_rep (n : Nat) (c : SmtTerm) :
    List.Forall₂ (RepRel a b) (letMarks c) (letMarks (replaceT a b n c)) := by
  by_cases hE : ∃ m z, c = .eq m z
  · obtain ⟨m, z, rfl⟩ := hE
    obtain ⟨k, z', hk⟩ := rep_eq_post ha n (m := m) (z := z)
    rw [hk]; simp only [letMarks]; exact .cons ⟨k, rfl⟩ .nil
  · have hE' : ∀ m z, c ≠ .eq m z := fun m z h => hE ⟨m, z, h⟩
    have hE'' : ∀ m z, replaceT a b n c ≠ .eq m z := fun m z h => by
      obtain ⟨m0, z0, k, h0, -⟩ := rep_eq_pre hb n h; exact hE' _ _ h0
    rw [letMarks_of_not_eq hE', letMarks_of_not_eq hE'']
    exact filter_andParts ha hb c n

omit ha in
theorem letVarOf_rep_some : ∀ (k : Nat) {m : SmtTerm}, (letVarOf (replaceT a b k m)).isSome = true →
    (letVarOf m).isSome = true
  | 0, _, h => h
  | k + 1, m, h => by
    rw [replaceT_eq_rep] at h
    split at h
    · obtain ⟨s, T, rfl⟩ := hb; simp [letVarOf] at h
    · obtain ⟨⟨x, w⟩, hw⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v, hv, -⟩ := letVarOf_replaceT hb hw
      simp [hv]

omit ha hb in
theorem letMarks_ite (c x y : SmtTerm) : letMarks (.ite c x y) = [] := by
  rw [letMarks_of_not_eq (fun _ _ h => by cases h), andParts_single (fun _ _ h => by cases h) (fun h => by cases h)]
  rfl

omit ha hb in
theorem letMarks_uconst (s : native_String) (T : SmtType) : letMarks (.UConst s T) = [] := by
  rw [letMarks_of_not_eq (fun _ _ h => by cases h), andParts_single (fun _ _ h => by cases h) (fun h => by cases h)]
  rfl

omit ha hb in
theorem letOf_isSome_iff {t : SmtTerm} : (letOf t).isSome = true ↔ ∃ c x y, t = .ite (.xor c (.Boolean true)) x y ∧
    letVarOf c = none ∧ letMarks c ≠ [] ∧ ∀ m ∈ letMarks c, (letVarOf m).isSome = true := by
  constructor
  · intro h
    unfold letOf at h
    split at h
    · next c x y =>
      refine ⟨c, x, y, rfl, ?_⟩
      split at h
      · simp at h
      · next h1 =>
        split at h
        · simp at h
        · next h2 =>
          refine ⟨by simpa using h1, ?_, ?_⟩
          · intro he; rw [he] at h2; simp at h2
          · intro m hm
            cases h3 : (letMarks c).all (fun m => (letVarOf m).isSome)
            · rw [h3] at h2; simp at h2
            · exact List.all_eq_true.mp h3 m hm
    · simp at h
  · rintro ⟨c, x, y, rfl, h1, h2, h3⟩
    unfold letOf
    simp only [h1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hne : (letMarks c).isEmpty = false := by
      cases hh : (letMarks c).isEmpty
      · rfl
      · exact absurd (List.isEmpty_iff.mp hh) h2
    have hall : (letMarks c).all (fun m => (letVarOf m).isSome) = true := List.all_eq_true.mpr h3
    simp [hne, hall]

/-- **A replacement by a constant makes no let**: the let forms of what it makes of `t` are of let forms of `t`,
where what is replaced is no conjunction or equation. -/
theorem letOf_rep_some : ∀ (n : Nat) {t : SmtTerm}, (letOf (replaceT a b n t)).isSome = true → (letOf t).isSome = true
  | 0, _, h => h
  | n + 1, t, h => by
    obtain ⟨c', x', y', he, h1, h2, h3⟩ := letOf_isSome_iff.mp h
    rw [replaceT_eq_rep] at he
    split at he
    · obtain ⟨s, T, rfl⟩ := hb; cases he
    · next hta =>
      obtain ⟨X, Y, Z, rfl⟩ := withArgsOf_ite he
      simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ,
        SmtTerm.ite.injEq] at he
      obtain ⟨hX, -, -⟩ := he
      -- the condition
      have key : ∃ c k, X = .xor c (.Boolean true) ∧ c' = replaceT a b k c := by
        cases n with
        | zero => exact ⟨c', 0, hX, rfl⟩
        | succ n =>
          rw [replaceT_eq_rep] at hX
          split at hX
          · obtain ⟨s, T, rfl⟩ := hb; cases hX
          · obtain ⟨c, T, rfl⟩ := withArgsOf_xor hX
            simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ,
              SmtTerm.xor.injEq] at hX
            obtain ⟨hc, hT⟩ := hX
            have := replaceT_of_noConst hb n (free_bool (Leafy.of_uconst fun _ h => h) true) hT
            subst this
            exact ⟨c, n, rfl, hc.symm⟩
      obtain ⟨c, k, rfl, rfl⟩ := key
      have hrel := letMarks_rep ha hb k c
      refine letOf_isSome_iff.mpr ⟨c, Y, Z, rfl, ?_, ?_, ?_⟩
      · cases hv : letVarOf c
        · rfl
        · exfalso
          have hci : ∃ p q r, c = .ite p q r := by
            unfold letVarOf at hv; split at hv
            · exact ⟨_, _, _, rfl⟩
            · cases hv
          obtain ⟨p, q, r, rfl⟩ := hci
          apply h2
          cases k with
          | zero => exact letMarks_ite p q r
          | succ k =>
            rw [replaceT_eq_rep]
            split
            · obtain ⟨s, T, rfl⟩ := hb; exact letMarks_uconst s T
            · exact letMarks_ite _ _ _
      · intro hn; rw [hn] at hrel; exact h2 (List.forall₂_nil_left_iff.mp hrel)
      · intro m hm
        obtain ⟨m', hm', j, rfl⟩ := forall₂_mem_left hrel hm
        exact letVarOf_rep_some hb j (h3 _ hm')
end
/-! ## Properties of terms that only conditionals break

`NoLets`, and the properties of the let forms below (`LetsCallFree`, `LetsOk`), say of every subterm that it is
no conditional of some kind, whose condition is `(xor c true)` (`IteMarks`). What the generator builds of terms
that have such a property has it too, but for `negate`, which keeps the conditions of conditionals (`Kit.neg`),
and the replacements of subterms by constants (`Kit.replace`). -/

/-- What `X` says holds only of conditionals whose condition is `(xor c true)`, as the marks of lets and the
bodies of lets. -/
def IteMarks (X : SmtTerm → Prop) : Prop := ∀ s, X s → ∃ c a b, s = .ite (.xor c (.Boolean true)) a b

section
variable {X : SmtTerm → Prop} (hX : IteMarks X)
include hX

theorem IteMarks.not_of {t : SmtTerm} (h : ∀ c a b, t ≠ .ite (.xor c (.Boolean true)) a b) : ¬ X t := fun hx => by
  obtain ⟨c, a, b, rfl⟩ := hX _ hx; exact h c a b rfl

theorem freeX_of_args {t : SmtTerm} (hne : ∀ c a b, t ≠ .ite (.xor c (.Boolean true)) a b) (hb : bodiesOf t = [])
    (ha : ∀ a ∈ argsOf t, Free X a) : Free X t :=
  ⟨hX.not_of hne, ha, by simp [hb]⟩

theorem freeX_bool (b : Bool) : Free X (.Boolean b) :=
  freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf])

theorem freeX_uconst (s : native_String) (T : SmtType) : Free X (.UConst s T) :=
  freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf])

theorem freeX_of_uconst {t : SmtTerm} (h : ∃ s T, t = .UConst s T) : Free X t := by
  obtain ⟨s, T, rfl⟩ := h; exact freeX_uconst hX s T

theorem freeX_not {a : SmtTerm} (ha : Free X a) : Free X (.not a) :=
  freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf, ha])

theorem freeX_and {a b : SmtTerm} (ha : Free X a) (hb : Free X b) : Free X (.and a b) :=
  freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem freeX_or {a b : SmtTerm} (ha : Free X a) (hb : Free X b) : Free X (.or a b) :=
  freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem freeX_imp {a b : SmtTerm} (ha : Free X a) (hb : Free X b) : Free X (.imp a b) :=
  freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem freeX_eq {a b : SmtTerm} (ha : Free X a) (hb : Free X b) : Free X (.eq a b) :=
  freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem freeX_apply {a b : SmtTerm} (ha : Free X a) (hb : Free X b) : Free X (.Apply a b) :=
  freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

/-- A conditional whose condition is no `xor` (as a constant). -/
theorem freeX_ite_plain {c a b : SmtTerm} (hc' : ∀ c₀ d, c ≠ .xor c₀ d) (hc : Free X c) (ha : Free X a)
    (hb : Free X b) : Free X (.ite c a b) :=
  freeX_of_args hX (fun c₀ _ _ h => by injection h with h1; exact hc' _ _ h1) (by simp [bodiesOf])
    (by simp [argsOf, hc, ha, hb])

theorem freeX_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Free X x) : Free X (andOf xs) :=
  free_andOf' (hX.not_of fun _ _ _ h => by cases h) (fun _ _ => hX.not_of fun _ _ _ h => by cases h) h

theorem freeX_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Free X x) : Free X (orOf xs) :=
  free_orOf' (hX.not_of fun _ _ _ h => by cases h) (fun _ _ => hX.not_of fun _ _ _ h => by cases h) h

theorem freeX_andC {es : List SmtTerm} (h : ∀ x ∈ es, Free X x) : Free X (andC es) :=
  free_andC' (hX.not_of fun _ _ _ h => by cases h) (fun _ _ => hX.not_of fun _ _ _ h => by cases h) h

theorem freeX_orC {es : List SmtTerm} (h : ∀ x ∈ es, Free X x) : Free X (orC es) :=
  free_orC' (hX.not_of fun _ _ _ h => by cases h) (fun _ _ => hX.not_of fun _ _ _ h => by cases h) h

omit hX in
theorem freeX_pair {a b : SmtTerm} (ha : Free X a) (hb : Free X b) : ∀ x ∈ [a, b], Free X x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- `negate` keeps the property, where its conditionals keep it (`hneg`). -/
theorem freeX_negate (hneg : ∀ n c a b, Free X (.ite c a b) → ¬ X (.ite c (negate n a) (negate n b))) :
    ∀ (n : Nat) {e : SmtTerm}, Free X e → Free X (negate n e)
  | 0, _, h => freeX_not hX h
  | n + 1, e, h => by
    unfold negate
    split
    · exact h.arg (by simp [argsOf])
    · exact freeX_andC hX (freeX_pair (h.arg (by simp [argsOf])) (freeX_negate hneg n (h.arg (by simp [argsOf]))))
    · exact freeX_andC hX (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact freeX_negate hneg n (free_orParts h y hy))
    · exact freeX_orC hX (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact freeX_negate hneg n (free_andParts h y hy))
    all_goals first
      | exact freeX_not hX h
      | exact freeX_bool hX _
      | exact freeX_of_args hX (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact h.arg (by simp [argsOf]))
      | exact ⟨hneg n _ _ _ h, by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact h.arg (by simp [argsOf])
          · exact freeX_negate hneg n (h.arg (by simp [argsOf]))
          · exact freeX_negate hneg n (h.arg (by simp [argsOf])), by simp [bodiesOf]⟩

theorem freeX_impliesC (hneg : ∀ n c a b, Free X (.ite c a b) → ¬ X (.ite c (negate n a) (negate n b))) :
    ∀ (n : Nat) {l r : SmtTerm}, Free X l → Free X r → Free X (impliesC n l r)
  | 0, _, _, hl, hr => freeX_imp hX hl hr
  | n + 1, l, r, hl, hr => by
    unfold impliesC
    split
    · exact freeX_bool hX true
    · exact freeX_bool hX true
    · exact hr
    · exact freeX_not hX hl
    · exact freeX_impliesC hneg n (freeX_andC hX (freeX_pair hl (hr.arg (by simp [argsOf])))) (hr.arg (by simp [argsOf]))
    · exact freeX_imp hX hl hr

/-- `ifC` of a constant condition. -/
theorem freeX_ifC (hneg : ∀ n c a b, Free X (.ite c a b) → ¬ X (.ite c (negate n a) (negate n b)))
    {c t e : SmtTerm} (hc : ∃ s T, c = .UConst s T) (ht : Free X t) (he : Free X e) : Free X (ifC c t e) := by
  have hcX := freeX_of_uconst hX hc
  have hnc : Free X (notC c) := freeX_negate hX hneg 1000 hcX
  unfold ifC
  split
  · exact ht
  · split <;> (try split) <;> (try split) <;> first
      | exact hcX | exact ht | exact he | exact hnc
      | exact freeX_orC hX (freeX_pair hcX he)
      | exact freeX_orC hX (freeX_pair hnc ht)
      | exact freeX_andC hX (freeX_pair hnc he)
      | exact freeX_andC hX (freeX_pair hcX ht)
      | exact freeX_ite_plain hX (by obtain ⟨s, T, rfl⟩ := hc; exact fun _ _ h => by cases h) hcX ht he

theorem freeX_withArgsOf {t : SmtTerm} {as : List SmtTerm} (hI : ∀ c a b, t ≠ .ite c a b) (ht : Free X t)
    (has : ∀ a ∈ as, Free X a) (hl : as.length = (argsOf t).length) : Free X (withArgsOf t as) :=
  ⟨hX.not_of fun c a b h => by obtain ⟨c', x', y', h'⟩ := withArgsOf_ite h; exact hI c' x' y' h',
    fun a ha => has a (argsOf_withArgsOf t as hl ▸ ha), fun b hb => ht.bodies b (bodies_withArgsOf hl hb)⟩

theorem freeX_withArgsOf' {t : SmtTerm} {as : List SmtTerm} (hI : ∀ c a b, t ≠ .ite c a b)
    (ht : ∀ b ∈ bodiesOf t, Free X b) (has : ∀ a ∈ as, Free X a) (hl : as.length = (argsOf t).length) :
    Free X (withArgsOf t as) :=
  ⟨hX.not_of fun c a b h => by obtain ⟨c', x', y', h'⟩ := withArgsOf_ite h; exact hI c' x' y' h',
    fun a ha => has a (argsOf_withArgsOf t as hl ▸ ha), fun b hb => ht b (bodies_withArgsOf hl hb)⟩

theorem freeX_foldl_apply : ∀ {args : List SmtTerm} {h : SmtTerm}, Free X h → (∀ a ∈ args, Free X a) →
    Free X (args.foldl .Apply h)
  | [], _, hh, _ => hh
  | a :: args, _, hh, ha => by
    simp only [List.foldl_cons]
    exact freeX_foldl_apply (freeX_apply hX hh (ha a (by simp))) fun x hx => ha x (by simp [hx])

end

theorem free_bot : ∀ t : SmtTerm, Free (fun _ => False) t
  | _ => ⟨id, fun a _ => free_bot a, fun b _ => free_bot b⟩
termination_by t => sizeOf t
decreasing_by
  · exact Inox.Fresh.argsOf_lt ‹_›
  · exact sizeOf_body ‹_›

theorem free_or_iff {P Q : SmtTerm → Prop} : ∀ {t : SmtTerm}, Free (fun s => P s ∨ Q s) t ↔ Free P t ∧ Free Q t := by
  constructor
  · intro h; exact ⟨free_weakenP (fun _ h => .inl h) h, free_weakenP (fun _ h => .inr h) h⟩
  · rintro ⟨h1, h2⟩; exact go h1 h2
where
  go {P Q : SmtTerm → Prop} : ∀ {t : SmtTerm}, Free P t → Free Q t → Free (fun s => P s ∨ Q s) t
    | _, .mk hn ha hb, .mk hn' ha' hb' => .mk (fun h => h.elim hn hn') (fun a h => go (ha a h) (ha' a h))
        (fun b h => go (hb b h) (hb' b h))

/-! ## The clauses that a run adds -/

/-- The printed guarded clauses have bodies of the property. -/
def Printed (X : SmtTerm → Prop) (gs : List (SmtTerm × SmtTerm × Tag)) : Prop :=
  ∀ q ∈ gs, hiddenTag q.2.2 = false → Free X q.2.1

section
variable {X : SmtTerm → Prop}

theorem Printed.nil : Printed X [] := fun _ h => by cases h

theorem Printed.append {a b : List (SmtTerm × SmtTerm × Tag)} (ha : Printed X a) (hb : Printed X b) :
    Printed X (a ++ b) := fun q hq hh => by
  rcases List.mem_append.mp hq with hq | hq
  · exact ha q hq hh
  · exact hb q hq hh

theorem Printed.sub {a b : List (SmtTerm × SmtTerm × Tag)} (hb : Printed X b) (h : ∀ x ∈ a, x ∈ b) : Printed X a :=
  fun q hq hh => hb q (h q hq) hh

theorem printed_replaceCall {c v : SmtTerm} {gs : List (SmtTerm × SmtTerm × Tag)}
    (hr : ∀ t, Free X t → Free X (replaceT c v 1000 t)) (h : Printed X gs) : Printed X (replaceCall c v gs) := by
  intro q hq hh
  unfold replaceCall at hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  cases hxh : hiddenTag x.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hr _ (h x hx hxh)
  · simp [hxh] at hh
end

/-- A prefix of guarded clauses and a bound on the fresh symbols: the state that a run starts from. -/
abbrev Pre : Type := List (SmtTerm × SmtTerm × Tag) × Nat

/-- The guarded clauses are those of `pre.1`, then clauses whose printed bodies have the property, and the next
fresh symbol is from `pre.2` on. -/
def NInv (X : SmtTerm → Prop) (pre : Pre) (s : St) : Prop :=
  (∃ new, s.clauses.guarded = pre.1 ++ new ∧ Printed X new) ∧ pre.2 ≤ s.next

/-- `m` keeps `NInv X pre` and gives what `Q` says. -/
def NOk (X : SmtTerm → Prop) (pre : Pre) {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, NInv X pre s → Q (m s).1 ∧ NInv X pre (m s).2

section
variable {X : SmtTerm → Prop} {pre : Pre}

theorem NInv.le {s : St} (h : NInv X pre s) : pre.1.length ≤ s.clauses.guarded.length := by
  obtain ⟨⟨new, h1, -⟩, -⟩ := h; rw [h1]; simp

theorem nok_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : NOk X pre (pure a : G α) Q :=
  fun _ hs => ⟨h, hs⟩

theorem nok_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop}
    (hm : NOk X pre m Q) (hf : ∀ a, Q a → NOk X pre (f a) R) : NOk X pre (m >>= f) R :=
  fun s hs => hf _ (hm s hs).1 _ (hm s hs).2

theorem nok_run {α : Type} {m : G α} {Q : α → Prop} (hm : NOk X pre m Q) :
    NOk X pre m (fun r => Q r ∧ ∃ s, (m s).1 = r) :=
  fun s hs => ⟨⟨(hm s hs).1, s, rfl⟩, (hm s hs).2⟩

theorem nok_mono {α : Type} {m : G α} {Q R : α → Prop} (hm : NOk X pre m Q) (h : ∀ a, Q a → R a) :
    NOk X pre m R :=
  fun s hs => ⟨h _ (hm s hs).1, (hm s hs).2⟩

theorem nok_modifyC {f : Clauses → Clauses} (hg : ∀ c, (f c).guarded = c.guarded := by intro; rfl) :
    NOk X pre (G.modifyC f) (fun _ => True) := by
  intro s hs
  rw [modifyC_run]
  obtain ⟨⟨new, h1, h2⟩, hN⟩ := hs
  exact ⟨trivial, ⟨new, (hg _).trans h1, h2⟩, hN⟩

theorem nok_get : NOk X pre (get : G St) (NInv X pre) := fun _ hs => ⟨hs, hs⟩

theorem nok_typing (p re : SmtTerm) (t : QTyping) : NOk X pre (G.typing p re t) (fun _ => True) := nok_modifyC

theorem nok_notePolarized (o : Ops) (d : SmtTerm) (known : Option Bool) :
    NOk X pre (G.notePolarized o d known) (fun _ => True) := by
  unfold G.notePolarized
  split
  · exact fun _ hs => ⟨trivial, hs⟩
  · exact nok_pure trivial

/-- A fresh symbol is a constant, and has the properties that `Kit.fresh` gives. -/
theorem nok_fresh {o : Ops} (hO : Hyp o) (pfx : String) (T : SmtType) :
    NOk X pre (G.fresh o pfx T) (fun r => (∃ n, r = o.fresh n pfx T) ∧ ∃ s U, r = .UConst s U) :=
  fun s hs => ⟨⟨⟨s.next, rfl⟩, hO.freshLeaf s.next pfx T⟩, hs.1, Nat.le_succ_of_le hs.2⟩

theorem nok_guarded (b e : SmtTerm) (t : Tag) (he : hiddenTag t = false → Free X e) :
    NOk X pre (G.guarded b e t) (fun _ => True) := by
  intro s hs
  obtain ⟨⟨new, h1, h2⟩, hN⟩ := hs
  refine ⟨trivial, ⟨new ++ [(b, e, t)], ?_, h2.append ?_⟩, hN⟩
  · change s.clauses.guarded ++ [(b, e, t)] = _
    rw [h1, List.append_assoc]
  · intro q hq hh
    simp only [List.mem_singleton] at hq; subst hq; exact he hh

theorem nok_hidden (b e : SmtTerm) : NOk X pre (G.guarded b e meantTag) (fun _ => True) :=
  nok_guarded b e meantTag fun h => absurd h (by decide)

theorem nok_defn (e : SmtTerm) (t : Tag) : NOk X pre (G.defn e t) (fun _ => True) := nok_modifyC

theorem nok_meaning (l r : SmtTerm) : NOk X pre (G.meaning l r) (fun _ => True) := by
  unfold G.meaning; split
  · exact nok_pure trivial
  · exact nok_modifyC

theorem nok_outside (e : SmtTerm) : NOk X pre (G.outside e) (fun _ => True) := nok_modifyC

theorem nok_noteFailure (f : SmtTerm) : NOk X pre (G.noteFailure f) (fun _ => True) := nok_modifyC

theorem nok_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) :
    NOk X pre (G.quant p pol inst q) (fun _ => True) := nok_modifyC

theorem nok_define (g id c : SmtTerm) (cs role : String) : NOk X pre (G.define g id c cs role) (fun _ => True) := by
  unfold G.define
  exact nok_bind nok_modifyC fun _ _ => nok_meaning _ _

theorem nok_own {α : Type} {m : G α} {Q : α → Prop} (hm : NOk X pre m Q) : NOk X pre (G.own m) Q := by
  unfold G.own
  refine nok_bind nok_get fun st hst => ?_
  refine nok_bind (Q := fun _ => True) (fun _ _ => ⟨trivial, hst⟩) fun _ _ => ?_
  exact nok_bind hm fun a ha => nok_bind (Q := fun _ => True) (fun _ hs => ⟨trivial, hs⟩) fun _ _ => nok_pure ha

theorem nok_mapM' {α : Type} {f : α → G SmtTerm} {Q : SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, NOk X pre (f a) Q) → NOk X pre (l.mapM f) (fun rs => ∀ r ∈ rs, Q r)
  | [], _ => nok_pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine nok_bind (h a (by simp)) fun b hb => ?_
    refine nok_bind (nok_mapM' fun a ha => h a (by simp [ha])) fun bs hbs => nok_pure ?_
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact hbs r hr

end

/-- The constants that `rec` makes of `v`, from any state, have `Bd`. -/
def ConstsBd (o : Ops) (Bd : SmtTerm → Prop) (v : SmtTerm) : Prop :=
  ∀ n p fs st s T, (rec o n p fs v none st).1 = .UConst s T → Bd (.UConst s T)

/-- The constants that `rec` makes of `v`, from a state whose next number is at least `N`, have `Bd`. -/
def ConstsBdFrom (o : Ops) (Bd : SmtTerm → Prop) (N : Nat) (v : SmtTerm) : Prop :=
  ∀ n p fs (st : St), N ≤ st.next → ∀ s T, (rec o n p fs v none st).1 = .UConst s T → Bd (.UConst s T)

theorem ConstsBd.from {o : Ops} {Bd : SmtTerm → Prop} {v : SmtTerm} (h : ConstsBd o Bd v) (N : Nat) :
    ConstsBdFrom o Bd N v := fun n p fs st _ s T hr => h n p fs st s T hr


/-- **The refinements of a call typed by truth have nothing that a property of lets and calls says**: they have
neither (`Hyp.truthPlain`). -/
theorem free_of_truth {o : Ops} (hO : Hyp o) {X : SmtTerm → Prop}
    (hX : ∀ s, X s → (letVarOf s).isSome = true ∨ ∃ f, CallIn o s f) {t h f : SmtTerm}
    (ht : o.truthOf t = some (h, f)) : Free X h ∧ Free X f := by
  have key : ∀ {u}, Free (fun s => o.call s = true ∨ (letVarOf s).isSome) u → Free X u := by
    intro u hu
    have hn : NoCall o u := noCall_of_free (hu.weaken fun _ hx => .inl hx)
    induction hu with
    | mk hn0 _ _ iha ihb =>
      refine .mk (fun hx => ?_) (fun a ha => iha a ha (hn.arg ha)) (fun b hb => ihb b hb fun s hs => hn s (.body hb hs))
      rcases hX _ hx with h | ⟨f, hf⟩
      · exact hn0 (.inr h)
      · exact hn f hf
  exact ⟨key (hO.truthPlain _ _ _ ht).1, key (hO.truthPlain _ _ _ ht).2⟩

/-- **The refinements of a call typed by truth have nothing that a property of lets says**: they have no lets
(`Hyp.truthLets`). -/
theorem free_of_truth_lets {o : Ops} (hO : Hyp o) {X : SmtTerm → Prop}
    (hX : ∀ s, X s → (letVarOf s).isSome = true ∨ (letOf s).isSome = true) {t h f : SmtTerm}
    (ht : o.truthOf t = some (h, f)) : Free X h ∧ Free X f :=
  ⟨(hO.truthLets _ _ _ ht).1.weaken hX, (hO.truthLets _ _ _ ht).2.weaken hX⟩

/-- What the generator needs of a property `X` of terms (`Free X`), with the property `isB` that its outputs
keep where its inputs have it (`Free isB`, the values of lets): `X` only says conditionals (`IteMarks`), `negate`
keeps it, a fresh symbol has both, the values of the marks of a term of the property have `isB`, replacing a
subterm `A` (the marks of lets, and the calls that `mergeCalls` merges) by a constant of `isB` keeps `X`, and so
does the guard of a partial operation. -/
structure Kit (o : Ops) (X isB : SmtTerm → Prop) : Type where
  marks : IteMarks X
  neg : ∀ n c a b, Free X (.ite c a b) → ¬ X (.ite c (negate n a) (negate n b))
  leafy : Leafy isB
  freshB : ∀ n pfx T, Free isB (o.fresh n pfx T)
  /-- the constants that may replace a subterm -/
  Bd : SmtTerm → Prop
  bdB : ∀ b, (∃ s T, b = .UConst s T) → Free isB b → Bd b
  /-- the terms that are replaced -/
  A : SmtTerm → Prop
  markA : ∀ m x v, letVarOf m = some (x, v) → A m
  fnA : ∀ t, o.fnCall t = true → A t
  repA : ∀ a b, (∃ s T, b = .UConst s T) → A a → ∀ n t, A t → A (replaceT a b n t)
  replace : ∀ a b, A a → (∃ s T, b = .UConst s T) → Bd b → ∀ t, Free X t → Free X (replaceT a b 1000 t)
  guard : ∀ e g, o.guard e = some g → Free X e → Free X g
  /-- what the property says is a let or the mark of one -/
  plain : ∀ s, X s → (letVarOf s).isSome = true ∨ (letOf s).isSome = true

section
variable {o : Ops} (hO : Hyp o) {X isB : SmtTerm → Prop} (hK : Kit o X isB)
variable {pre : Pre}

include hO hK

/-- A fresh symbol is a constant of both properties. -/
theorem nok_freshK (pfx : String) (T : SmtType) :
    NOk X pre (G.fresh o pfx T) (fun r => Free X r ∧ Free isB r ∧ ∃ s U, r = .UConst s U) :=
  nok_mono (nok_fresh hO pfx T) fun _ ⟨⟨n, hn⟩, hu⟩ => ⟨freeX_of_uconst hK.marks hu, hn ▸ hK.freshB n pfx T, hu⟩

theorem nok_failure (g c : SmtTerm) (cs : String) (hc : Free X c) :
    NOk X pre (G.failure o g c cs) (fun _ => True) := by
  unfold G.failure
  split
  · exact nok_guarded _ _ _ fun _ => hc
  · refine nok_bind (nok_freshK hO hK _ _) fun f hf => ?_
    refine nok_bind nok_modifyC fun _ _ => ?_
    refine nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hK.marks hf.1 (freeX_not hK.marks hc)) fun _ _ => ?_
    refine nok_bind (nok_meaning _ _) fun _ _ => ?_
    exact nok_defn _ _

theorem nok_letBound {p re : SmtTerm} (hre : Free X re) (hreB : (∃ s T, re = .UConst s T) → hK.Bd re) :
    NOk X pre (letBound o p re)
      (fun b => (∃ s T, b = .UConst s T) ∧ hK.Bd b ∧ (Free isB re → Free isB b)) := by
  unfold letBound
  split
  · next s T => exact nok_pure ⟨⟨s, T, rfl⟩, hreB ⟨s, T, rfl⟩, id⟩
  · exact nok_bind (nok_freshK hO hK _ _) fun lt hlt =>
      nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hK.marks hlt.1 hre) fun _ _ =>
        nok_bind (nok_meaning _ _) fun _ _ => nok_pure ⟨hlt.2.2, hK.bdB _ hlt.2.2 hlt.2.1, fun _ => hlt.2.1⟩

theorem nok_floor {e : SmtTerm} (T : SmtType) (he : callFree o e = true → Free X e) :
    NOk X pre (G.floor o e T) (fun r => Free X r ∧ (Free isB e → Free isB r)) := by
  unfold G.floor
  refine nok_bind (nok_outside e) fun _ _ => ?_
  split
  · next hc => exact nok_pure ⟨he hc, id⟩
  · exact nok_mono (nok_freshK hO hK _ _) fun _ h => ⟨h.1, fun _ => h.2.1⟩

theorem nok_recOp {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a ∈ argsOf e, NOk X pre (r a) (fun r' => Free X r' ∧ (Free isB a → Free isB r')))
    (hI : ∀ c a b, e ≠ .ite c a b) (he : ∀ b ∈ bodiesOf e, Free X b) :
    NOk X pre (recOp o r p fs e) (fun r' => Free X r' ∧ (Free isB e → Free isB r')) := by
  unfold recOp
  refine nok_bind (Q := fun r' => Free X r' ∧ (Free isB e → Free isB r')) ?_ fun res hres => ?_
  · unfold mapArgsM
    refine nok_bind (Q := fun as => as.length = (argsOf e).length ∧ ∀ a ∈ as, Free X a ∧ (Free isB e → Free isB a))
      ?_ fun as has => nok_pure ⟨freeX_withArgsOf' hK.marks hI he (fun a ha => (has.2 a ha).1) has.1,
        fun hbe => free_withArgsOf hK.leafy hbe (fun a ha => (has.2 a ha).2 hbe) has.1⟩
    have key : ∀ l : List SmtTerm, (∀ a ∈ l, NOk X pre (r a) (fun r' => Free X r' ∧ (Free isB e → Free isB r'))) →
        NOk X pre (l.mapM r) (fun as => as.length = l.length ∧ ∀ a ∈ as, Free X a ∧ (Free isB e → Free isB a)) := by
      intro l
      induction l with
      | nil => intro _; exact nok_pure (by simp)
      | cons a l ih =>
        intro h
        rw [List.mapM_cons]
        refine nok_bind (h a (by simp)) fun b hb => ?_
        refine nok_bind (ih fun a ha => h a (by simp [ha])) fun bs hbs => nok_pure ⟨by simp [hbs.1], fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact hbs.2 x hx
    exact key _ fun a ha => nok_mono (hr a ha) fun r' h => ⟨h.1, fun hbe => h.2 (hbe.arg ha)⟩
  · split
    · split
      · exact nok_pure hres
      · split
        · next g' hg' =>
          exact nok_bind (nok_failure hO hK p _ _ (hK.guard _ _ hg' hres.1)) fun _ _ => nok_pure hres
        · exact nok_pure hres
    · exact nok_pure hres

theorem nok_recForall {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {p e : SmtTerm} {pol : Option Bool}
    (hr : ∀ p' a pol', Free X a → NOk X pre (r p' a pol') (fun r' => Free X r' ∧ (Free isB a → Free isB r')))
    (he : Free X e) : NOk X pre (recForall o r p e pol) (fun r' => Free X r' ∧ (Free isB e → Free isB r')) := by
  have hM := hK.marks
  unfold recForall
  rw [hO.noLift e]
  dsimp only
  refine nok_bind (nok_mapM' (Q := fun _ => True) fun a ha => by simp at ha) fun _ _ => ?_
  generalize hvb : forallVars e = vb
  obtain ⟨vs, b⟩ := vb
  have hb : Free X b := by have := free_forallVars _ he; rw [hvb] at this; exact this
  have hbb : Free isB e → Free isB b := fun hbe => by have := free_forallVars _ hbe; rw [hvb] at this; exact this
  dsimp only
  refine nok_bind (nok_mapM' (Q := fun x => Free X x ∧ (Free isB e → Free isB x)) fun x hx => ?_) fun res hres =>
    nok_pure ⟨freeX_andC hM fun x hx => (hres x hx).1, fun hbe => free_andC hK.leafy fun x hx => (hres x hx).2 hbe⟩
  obtain ⟨c, args⟩ := x
  have hc : Free X c := forallConjuncts_closed argClosed_free (fun _ _ => freeX_imp hM) (fun _ => freeX_andC hM) hb _ hx
  have hbc : Free isB e → Free isB c := fun hbe => free_forallConjuncts hK.leafy (hbb hbe) _ hx
  dsimp only
  split
  · exact nok_mono (hr p c pol hc) fun _ h => ⟨h.1, fun hbe => h.2 (hbc hbe)⟩
  · split
    · exact nok_bind (nok_quant _ _ _ _) fun _ _ => nok_pure ⟨freeX_bool hM true, fun _ => free_bool hK.leafy true⟩
    · exact nok_bind (nok_freshK hO hK _ _) fun i hi => nok_bind (nok_hidden _ _) fun _ _ =>
        nok_bind (nok_meaning _ _) fun _ _ => nok_bind (nok_quant _ _ _ _) fun _ _ => nok_pure ⟨hi.1, fun _ => hi.2.1⟩
    · exact nok_bind (nok_freshK hO hK _ _) fun i hi => nok_bind (nok_hidden _ _) fun _ _ =>
        nok_bind (nok_meaning _ _) fun _ _ => nok_bind (nok_freshK hO hK _ _) fun _ _ =>
        nok_bind (nok_defn _ _) fun _ _ => nok_bind (nok_quant _ _ _ _) fun _ _ => nok_bind (nok_quant _ _ _ _) fun _ _ =>
        nok_pure ⟨hi.1, fun _ => hi.2.1⟩

/-! ### The merge of the calls of the branches of a conditional -/

omit hO hK in
theorem fnCall_of_mem_fnCalls : ∀ {n : Nat} {t c : SmtTerm}, c ∈ fnCalls o n t → o.fnCall c = true
  | 0, _, _, h => by simp [fnCalls] at h
  | n + 1, t, c, h => by
    unfold fnCalls at h
    split at h
    · next hf =>
      rcases List.mem_cons.mp h with rfl | h
      · exact hf
      · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h; exact fnCall_of_mem_fnCalls h
    · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h; exact fnCall_of_mem_fnCalls h

omit hO hK in
theorem fnCall_of_callsOf {gs : List (SmtTerm × SmtTerm × Tag)} : ∀ x ∈ callsOf o gs, o.fnCall x.1 = true := by
  intro x hx
  unfold callsOf at hx
  obtain ⟨fi, hfi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨b, fi'⟩, ho, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hfi)
  obtain ⟨q, _, hbf⟩ := List.mem_flatMap.mp ho
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hbf
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact fnCall_of_mem_fnCalls hc

theorem nok_mergedBlocker (mb : List (List SmtTerm × SmtTerm)) (bl : List SmtTerm) :
    NOk X pre (G.mergedBlocker o mb bl) (fun _ => True) := by
  unfold G.mergedBlocker
  split
  · exact nok_pure trivial
  · exact nok_bind (nok_freshK hO hK _ _) fun _ _ => nok_bind (nok_defn _ _) fun _ _ =>
      nok_bind (nok_meaning _ _) fun _ _ => nok_pure trivial

theorem nok_mergedArg {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a, Free X a → NOk X pre (r q a) (Free X))
    {cond bm ta ea : SmtTerm} (hc : ∃ s T, cond = .UConst s T) (hta : Free X ta) (hea : Free X ea) :
    NOk X pre (G.mergedArg o r cond bm ta ea) (Free X) := by
  unfold G.mergedArg
  refine nok_bind (hr bm _ (freeX_ifC hK.marks hK.neg hc hta hea)) fun a ha => ?_
  split
  · exact nok_pure ha
  · split
    · exact nok_pure ha
    · exact nok_bind (nok_freshK hO hK _ _) fun av hav =>
        nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hK.marks hav.1 ha) fun _ _ =>
        nok_bind (nok_meaning _ _) fun _ _ => nok_pure hav.1

theorem nok_mergeLoop {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, Free X a → ∀ pre, NOk X pre (r q a) (Free X)) {cond : SmtTerm} (hc : ∃ s T, cond = .UConst s T)
    (ms0 : List (SmtTerm × SmtTerm)) :
    ∀ (k : Nat) (ms : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) (mb : List (List SmtTerm × SmtTerm))
      (T E : List (SmtTerm × SmtTerm × Tag)),
      (∀ x ∈ ms, Free X x.1.1 ∧ Free X x.2.1 ∧ hK.A x.1.1 ∧ hK.A x.2.1) → Printed X T → Printed X E → ∀ pre,
      NOk X pre (G.mergeLoop o r cond ms0 k ms mb T E) (fun TE => Printed X TE.1 ∧ Printed X TE.2)
  | 0, _, _, T, E, _, hT, hE, _ => by unfold G.mergeLoop; exact nok_pure ⟨hT, hE⟩
  | _ + 1, [], _, T, E, _, hT, hE, _ => by unfold G.mergeLoop; exact nok_pure ⟨hT, hE⟩
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, hms, hT, hE, pre => by
    obtain ⟨htc, hec, htcA, hecA⟩ := hms _ List.mem_cons_self
    unfold G.mergeLoop
    refine nok_bind nok_get fun _ _ => ?_
    dsimp only
    split
    · exact nok_mergeLoop hr hc ms0 k rest mb T E (fun x hx => hms x (List.mem_cons_of_mem _ hx)) hT hE pre
    refine nok_bind (nok_freshK hO hK _ _) fun v hv => ?_
    refine nok_bind (nok_mergedBlocker hO hK _ _) fun bmb _ => ?_
    obtain ⟨bm, mb'⟩ := bmb
    dsimp only
    refine nok_bind (nok_mapM' (Q := Free X) fun x hx => ?_) fun args hargs => ?_
    · obtain ⟨ta, ea⟩ := x
      have hz := List.of_mem_zip hx
      exact nok_mergedArg hO hK (fun q a ha => hr q a ha pre) hc ((free_spineOf tc htc).2 ta hz.1)
        ((free_spineOf ec hec).2 ea hz.2)
    have hcall := freeX_foldl_apply hK.marks (free_spineOf tc htc).1 hargs
    refine nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hK.marks hv.1 hcall) fun _ _ => ?_
    refine nok_bind (nok_meaning _ _) fun _ _ => ?_
    refine nok_mergeLoop hr hc ms0 k _ mb' _ _ ?_
      (printed_replaceCall (hK.replace _ _ htcA hv.2.2 (hK.bdB _ hv.2.2 hv.2.1)) hT)
      (printed_replaceCall (hK.replace _ _ hecA hv.2.2 (hK.bdB _ hv.2.2 hv.2.1)) hE) pre
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2, h3, h4⟩ := hms y (List.mem_cons_of_mem _ hy)
    exact ⟨hK.replace _ _ htcA hv.2.2 (hK.bdB _ hv.2.2 hv.2.1) _ h1, hK.replace _ _ hecA hv.2.2 (hK.bdB _ hv.2.2 hv.2.1) _ h2,
      hK.repA _ _ hv.2.2 htcA _ _ h3, hK.repA _ _ hv.2.2 hecA _ _ h4⟩

/-- **The merge of the calls of the branches keeps the property**, where the clauses of the branches, from the
`k0`-th, are among those that the run added (`pre.length ≤ k0`, `pre.length ≤ k1`): it rewrites them with
fresh constants for the merged calls, and the clauses of the merged arguments are those of `r`. -/
theorem nok_mergeCalls {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, Free X a → ∀ pre, NOk X pre (r q a) (Free X)) {cond : SmtTerm} (hc : ∃ s T, cond = .UConst s T)
    {k0 k1 : Nat} (hk0 : pre.1.length ≤ k0) (hk1 : pre.1.length ≤ k1) :
    NOk X pre (G.mergeCalls o r cond k0 k1) (fun _ => True) := by
  unfold G.mergeCalls
  refine nok_bind nok_get fun st hst => ?_
  obtain ⟨⟨new, hgs, hnew⟩, hN⟩ := hst
  have hdrop : ∀ {k : Nat}, pre.1.length ≤ k → st.clauses.guarded.drop k = new.drop (k - pre.1.length) := by
    intro k hk
    rw [hgs, List.drop_append, List.drop_eq_nil_of_le hk, List.nil_append]
  have htake : st.clauses.guarded.take k0 = pre.1 ++ new.take (k0 - pre.1.length) := by
    rw [hgs, List.take_append, List.take_of_length_le hk0]
  dsimp only
  split
  · exact nok_pure trivial
  refine nok_bind (Q := fun _ => True) (fun s hs0 => ⟨trivial, ⟨new.take (k0 - pre.1.length), ?_,
    hnew.sub fun x hx => List.mem_of_mem_take hx⟩, by rw [modifyC_run]; exact hs0.2⟩) fun _ _ => ?_
  · rw [modifyC_run]; exact htake
  have hT : Printed X ((st.clauses.guarded.drop k0).take (k1 - k0)) :=
    hnew.sub fun x hx => by
      have hx := List.mem_of_mem_take hx
      rw [hdrop hk0] at hx; exact List.mem_of_mem_drop hx
  have hE : Printed X (st.clauses.guarded.drop k1) :=
    hnew.sub fun x hx => by rw [hdrop hk1] at hx; exact List.mem_of_mem_drop hx
  refine nok_bind (nok_mergeLoop hO hK hr hc _ _ _ [] _ _ (fun x hx =>
    ⟨free_callsOf hT _ (mem_toMerge hx).1, free_callsOf hE _ (mem_toMerge hx).2,
      hK.fnA _ (fnCall_of_callsOf _ (mem_toMerge hx).1), hK.fnA _ (fnCall_of_callsOf _ (mem_toMerge hx).2)⟩)
    hT hE pre) fun TE hTE => ?_
  obtain ⟨T', E'⟩ := TE
  obtain ⟨hT', hE'⟩ := hTE
  intro s hs
  obtain ⟨⟨new2, h2, hn2⟩, hN2⟩ := hs
  refine ⟨trivial, ⟨new.take (k0 - pre.1.length) ++ T' ++ E' ++ new2.drop (k0 - pre.1.length), ?_,
    (((hnew.sub fun x hx => List.mem_of_mem_take hx).append hT').append hE').append
      (hn2.sub fun x hx => List.mem_of_mem_drop hx)⟩, hN2⟩
  rw [modifyC_run]
  change st.clauses.guarded.take k0 ++ T' ++ E' ++ s.clauses.guarded.drop k0 = _
  rw [htake, h2, List.drop_append, List.drop_eq_nil_of_le hk0, List.nil_append]
  simp only [List.append_assoc]

/-! ### The generator -/


/-- The refinements of a call typed by truth have nothing that the property says. -/
theorem free_truth {t h f : SmtTerm} (ht : o.truthOf t = some (h, f)) : Free X h ∧ Free X f :=
  free_of_truth_lets hO hK.plain ht

/-- The case of a call typed by truth keeps what the operation does: the clauses that it adds are of the call and
of what `rq` makes of its refinements. -/
theorem nok_recTruth {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hop : NOk X pre (recOp o r p fs e) (fun r' => Free X r' ∧ (Free isB e → Free isB r')))
    (hq : ∀ u pol', Free X u → NOk X pre (rq u pol') (fun t => Free X t)) :
    NOk X pre (recTruth o r rq p fs e pol) (fun r' => Free X r' ∧ (Free isB e → Free isB r')) := by
  unfold recTruth
  refine nok_bind hop fun c hc => ?_
  split
  · exact nok_pure hc
  · next h fl ht =>
    obtain ⟨hh, hf⟩ := free_truth hO hK ht
    split
    · exact nok_bind (hq h _ hh) fun t htx => nok_bind (nok_guarded _ _ _ fun _ => freeX_imp hK.marks hc.1 htx)
        fun _ _ => nok_pure hc
    · exact nok_bind (hq fl _ hf) fun t htx =>
        nok_bind (nok_guarded _ _ _ fun _ => freeX_imp hK.marks (freeX_not hK.marks hc.1) htx) fun _ _ => nok_pure hc
    · exact nok_bind (hq h _ hh) fun t htx => nok_bind (nok_guarded _ _ _ fun _ => freeX_imp hK.marks hc.1 htx)
        fun _ _ => nok_bind (nok_guarded _ _ _ fun _ => freeX_imp hK.marks (freeX_not hK.marks hc.1) (freeX_not hK.marks htx))
        fun _ _ => nok_pure hc

end

/-- A term that `rec` walks by its operator: no uncovered construct, assumption or let. -/
def Plain (o : Ops) (e : SmtTerm) : Prop := o.special e = false ∧ assumeOf e = none ∧ letOf e = none

/-- What the generator needs of its inputs (`In`; `InL` for the variables of a let that are still to bind and its
body) to make outputs of the property `X` of a `Kit`: terms of `X` are inputs, the inputs that it keeps whole
have `X` (those without calls, the uncovered constructs and the assumptions that mention one, and quantifiers),
and the parts that it walks are inputs. -/
structure InKit {o : Ops} {X isB : SmtTerm → Prop} (hK : Kit o X isB) (In : Nat → SmtTerm → Prop)
    (InL : Nat → List SmtTerm → SmtTerm → Prop) : Prop where
  ofX : ∀ {N} e, Free X e → In N e
  keep : ∀ {N} e, In N e → NoCall o e → Free X e
  special : ∀ {N} e, In N e → o.special e = true → Free X e
  mentionsSp : ∀ {N} e c b, In N e → o.special e = false → assumeOf e = some (c, b) →
    mentions o.special 1000 c = true → Free X e
  assume : ∀ {N} e c b, In N e → o.special e = false → assumeOf e = some (c, b) →
    mentions o.special 1000 c = false → In N c ∧ In N b
  lets : ∀ {N} e ms b, In N e → o.special e = false → assumeOf e = none → letOf e = some (ms, b) → InL N ms b
  arg : ∀ {N} e a, In N e → Plain o e → (∀ x y, e ≠ .and x y) → (∀ x y, e ≠ .or x y) → a ∈ argsOf e → In N a
  andParts : ∀ {N} x y, In N (.and x y) → Plain o (.and x y) →
    (2 ≤ (andParts (.and x y)).length ∨ ∀ q ∈ andParts (.and x y), Free X q) ∧
    ∀ q ∈ andParts (.and x y), In N q ∧ In N (andC [q])
  orParts : ∀ {N} x y, In N (.or x y) → Plain o (.or x y) →
    (2 ≤ (orParts (.or x y)).length ∨ ∀ q ∈ orParts (.or x y), Free X q) ∧
    ∀ q ∈ orParts (.or x y), In N q ∧ In N (orC [q])
  imp : ∀ {N} l r, In N (.imp l r) → Plain o (.imp l r) → ∀ q ∈ [SmtTerm.not l, r], In N q ∧ In N (orC [q])
  quant : ∀ {N} e, isForall e = true → In N e → Plain o e → Free X e
  lNil : ∀ {N} b, InL N [] b → In N b
  lSkip : ∀ {N} m ms b, InL N (m :: ms) b → letVarOf m = none → InL N ms b
  lVal : ∀ {N} m ms b x v, InL N (m :: ms) b → letVarOf m = some (x, v) →
    In N v ∧ (Free isB v ∨ ConstsBdFrom o hK.Bd N v)
  /-- the variable bound to what `letBound` makes of the value, in a run from a state above the bound -/
  lStep : ∀ {N} m ms b x v n p fs (st : St), InL N (m :: ms) b → letVarOf m = some (x, v) → N ≤ st.next →
    (∃ s T, (letBound o p (rec o n p fs v none st).1 (rec o n p fs v none st).2).1 = .UConst s T) →
    hK.Bd (letBound o p (rec o n p fs v none st).1 (rec o n p fs v none st).2).1 →
    InL (letBound o p (rec o n p fs v none st).1 (rec o n p fs v none st).2).2.next ms
      (replaceT m (letBound o p (rec o n p fs v none st).1 (rec o n p fs v none st).2).1 1000 b)
  lFloor : ∀ {N} ms b, InL N ms b → callFree o b = true → Free X b

theorem andOf_eq_foldr (es : List SmtTerm) : andOf es = es.foldr .and (.Boolean true) := by cases es <;> rfl
theorem orOf_eq_foldr (es : List SmtTerm) : orOf es = es.foldr .or (.Boolean false) := by cases es <;> rfl

theorem noCall_andOf_mem {o : Ops} {x : SmtTerm} : ∀ {es : List SmtTerm}, NoCall o (andOf es) → x ∈ es → NoCall o x
  | [], _, hx => by simp at hx
  | e :: es, h, hx => by
    rw [andOf_eq_foldr, List.foldr_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.arg (by simp [argsOf])
    · exact noCall_andOf_mem (by rw [andOf_eq_foldr]; exact h.arg (by simp [argsOf])) hx

theorem noCall_orOf_mem {o : Ops} {x : SmtTerm} : ∀ {es : List SmtTerm}, NoCall o (orOf es) → x ∈ es → NoCall o x
  | [], _, hx => by simp at hx
  | e :: es, h, hx => by
    rw [orOf_eq_foldr, List.foldr_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.arg (by simp [argsOf])
    · exact noCall_orOf_mem (by rw [orOf_eq_foldr]; exact h.arg (by simp [argsOf])) hx

theorem group_nil {o : Ops} : ∀ {l : List (SmtTerm × List SmtTerm)}, simpleGroups.group o l = [] → l = []
  | [], _ => rfl
  | (e, f) :: rest, h => by
    rw [simpleGroups.group] at h
    split at h <;> simp at h

theorem group_cases (o : Ops) (l : List (SmtTerm × List SmtTerm)) :
    ∀ g ∈ simpleGroups.group o l, (∃ q, g = [q]) ∨ ∀ y ∈ g, ∃ f, isSimple o f y = true := by
  fun_induction simpleGroups.group o l with
  | case1 => intro g hg; simp at hg
  | case2 e f rest _ span ih =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · refine .inr fun y hy => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      exact ⟨q.2, by simpa using List.all_eq_true.mp List.all_takeWhile q hq⟩
    · exact ih g hg
  | case3 e f rest _ ih =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact .inl ⟨e, rfl⟩
    · exact ih g hg

theorem group_single (o : Ops) (l : List (SmtTerm × List SmtTerm)) (g : List SmtTerm)
    (h : simpleGroups.group o l = [g]) (hl : 2 ≤ l.length) : ∀ y ∈ g, ∃ f, isSimple o f y = true := by
  match l, h, hl with
  | (e, f) :: rest, h, hl =>
    rw [simpleGroups.group] at h
    split at h
    · simp only [List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      exact ⟨q.2, by simpa using List.all_eq_true.mp List.all_takeWhile q hq⟩
    · simp only [List.cons.injEq] at h
      have := group_nil h.2
      subst this
      simp at hl

theorem facts_length (o : Ops) {next : SmtTerm → List SmtTerm} :
    ∀ (fs ps : List SmtTerm), (simpleGroups.facts next fs ps).length = ps.length
  | _, [] => by simp [simpleGroups.facts]
  | fs, e :: es => by simp [simpleGroups.facts, facts_length o _ es]

theorem simpleGroups_cases {o : Ops} {fs ps : List SmtTerm} {next : SmtTerm → List SmtTerm} {g : List SmtTerm}
    (hg : g ∈ simpleGroups o fs ps next) : (∃ q, g = [q]) ∨ ∀ y ∈ g, ∃ f, isSimple o f y = true := by
  unfold simpleGroups at hg
  exact group_cases o _ g hg

theorem simpleGroups_single {o : Ops} {fs ps : List SmtTerm} {next : SmtTerm → List SmtTerm} {x : SmtTerm}
    (F : List SmtTerm → SmtTerm) (h : (simpleGroups o fs ps next).map F = [x]) (hl : 2 ≤ ps.length) :
    ∃ g, g ∈ simpleGroups o fs ps next ∧ x = F g ∧ ∀ y ∈ g, ∃ f, isSimple o f y = true := by
  obtain ⟨g, hg, rfl⟩ : ∃ g, simpleGroups o fs ps next = [g] ∧ x = F g := by
    cases hs : simpleGroups o fs ps next with
    | nil => rw [hs] at h; cases h
    | cons g gs =>
      rw [hs] at h
      cases gs with
      | nil => simp at h; exact ⟨g, rfl, h.symm⟩
      | cons _ _ => simp at h
  refine ⟨g, by rw [hg]; simp, rfl, group_single o _ g (by unfold simpleGroups at hg; exact hg) ?_⟩
  rw [facts_length o]; exact hl

section
variable {o : Ops} (hO : Hyp o) {X isB : SmtTerm → Prop} (hK : Kit o X isB)
variable {In : Nat → SmtTerm → Prop} {InL : Nat → List SmtTerm → SmtTerm → Prop} (hI : InKit hK In InL)
include hO hK hI

set_option maxHeartbeats 4000000 in
set_option linter.unusedTactic false in
/-- **The generator makes outputs of a property that only conditionals break** (`Kit`) of inputs that it keeps
whole only where they have it (`InKit`): what each case makes has it, and so have the bodies of the printed
clauses that it adds after those of `pre`; what it makes of inputs of `isB` has `isB`. -/
theorem gen_kitIn : ∀ n : Nat,
    (∀ N p fs e pol, In N e → ∀ pre : Pre, pre.2 = N →
      NOk X pre (rec o n p fs e pol) (fun r => Free X r ∧ (Free isB e → Free isB r))) ∧
    (∀ N p fs ms b pol, InL N ms b → ∀ pre : Pre, pre.2 = N →
      NOk X pre (recLets o n p fs ms b pol) (fun r => Free X r ∧
        ((∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → Free isB v) → Free isB b → Free isB r))) ∧
    (∀ N p fs ps pol, (2 ≤ ps.length ∨ ∀ x ∈ ps, Free X x) → (∀ x ∈ ps, In N x ∧ In N (andC [x])) →
      ∀ pre : Pre, pre.2 = N →
      NOk X pre (recAnd o n p fs ps pol) (fun r => Free X r ∧ ((∀ x ∈ ps, Free isB x) → Free isB r))) ∧
    (∀ N r p fs xs pol, Free X r → (∀ x ∈ xs, In N x) → ∀ pre : Pre, pre.2 = N →
      NOk X pre (andChain o n r p fs xs pol) (fun r' => Free X r' ∧ ((∀ x ∈ xs, Free isB x) → Free isB r'))) ∧
    (∀ N p fs ps pol, (2 ≤ ps.length ∨ ∀ x ∈ ps, Free X x) → (∀ x ∈ ps, In N x ∧ In N (orC [x])) →
      ∀ pre : Pre, pre.2 = N →
      NOk X pre (recOr o n p fs ps pol) (fun r => Free X r ∧ ((∀ x ∈ ps, Free isB x) → Free isB r))) ∧
    (∀ N r p fs xs pol, Free X r → (∀ x ∈ xs, In N x) → ∀ pre : Pre, pre.2 = N →
      NOk X pre (orChain o n r p fs xs pol) (fun r' => Free X r' ∧ ((∀ x ∈ xs, Free isB x) → Free isB r')))
  | 0 => by
    have hM := hK.marks
    have hL := hK.leafy
    refine ⟨fun N p fs e pol he pre hpre => ?_, fun N p fs ms b pol hms pre hpre => ?_,
      fun N p fs ps pol _ hps pre hpre => ?_, fun N r p fs xs pol hr hxs pre hpre => ?_,
      fun N p fs ps pol _ hps pre hpre => ?_, fun N r p fs xs pol hr hxs pre hpre => ?_⟩ <;> subst hpre
    · rw [rec]; exact nok_floor hO hK _ fun hc => hI.keep e he (noCall_of_callFree hc)
    · rw [recLets]
      exact nok_mono (nok_floor hO hK _ fun hc => hI.lFloor ms b hms hc) fun _ h => ⟨h.1, fun _ => h.2⟩
    · rw [recAnd]
      exact nok_mono (nok_floor hO hK _ fun hc => freeX_andOf hM fun x hx =>
        hI.keep x (hps x hx).1 (noCall_andOf_mem (noCall_of_callFree hc) hx))
        fun _ h => ⟨h.1, fun hb => h.2 (free_andOf hL hb)⟩
    · rw [andChain]
      exact nok_bind (nok_floor hO hK _ fun hc => freeX_andOf hM fun x hx =>
          hI.keep x (hxs x hx) (noCall_andOf_mem (noCall_of_callFree hc) hx)) fun v hv =>
        nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hr hv.1) fun _ _ =>
          nok_pure ⟨hv.1, fun hb => hv.2 (free_andOf hL hb)⟩
    · rw [recOr]
      exact nok_mono (nok_floor hO hK _ fun hc => freeX_orOf hM fun x hx =>
        hI.keep x (hps x hx).1 (noCall_orOf_mem (noCall_of_callFree hc) hx))
        fun _ h => ⟨h.1, fun hb => h.2 (free_orOf hL hb)⟩
    · rw [orChain]
      exact nok_bind (nok_floor hO hK _ fun hc => freeX_orOf hM fun x hx =>
          hI.keep x (hxs x hx) (noCall_orOf_mem (noCall_of_callFree hc) hx)) fun v hv =>
        nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hr hv.1) fun _ _ =>
          nok_pure ⟨hv.1, fun hb => hv.2 (free_orOf hL hb)⟩
  | n + 1 => by
    have hM := hK.marks
    have hL := hK.leafy
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := gen_kitIn n
    refine ⟨fun N p fs e pol he pre hpre => ?_, fun N p fs ms b pol hms pre hpre => ?_,
      fun N p fs ps pol hlen hps pre hpre => ?_, fun N r p fs xs pol hr hxs pre hpre => ?_,
      fun N p fs ps pol hlen hps pre hpre => ?_, fun N r p fs xs pol hr hxs pre hpre => ?_⟩ <;> subst hpre
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact nok_bind (nok_outside e) fun _ _ => nok_pure ⟨hI.special e he hs, id⟩
      have hs' : o.special e = false := by simpa using hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        have hbb : Free isB e → Free isB b := fun hbe => (free_assumeOf hab hbe).2
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]
          exact nok_bind (nok_outside e) fun _ _ => nok_pure ⟨hI.mentionsSp e c b he hs' hab hm, id⟩
        · have hm' : mentions o.special 1000 c = false := by simpa using hm
          obtain ⟨hc, hb⟩ := hI.assume e c b he hs' hab hm'
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact nok_bind (nok_fresh hO _ _) fun f _ =>
              nok_bind (nok_hidden _ _) fun _ _ => nok_bind (nok_meaning _ _) fun _ _ =>
              nok_bind (nok_noteFailure _) fun _ _ => nok_bind (nok_defn _ _) fun _ _ =>
              nok_bind (nok_fresh hO _ _) fun h _ =>
              nok_bind (nok_define _ _ _ _ _) fun _ _ =>
              nok_bind (hrec _ h fs c _ hc pre rfl) fun c'' hc'' => nok_bind (nok_guarded _ _ _ fun _ => hc''.1) fun _ _ =>
              nok_mono (hrec _ p fs b pol hb pre rfl) fun _ h => ⟨h.1, fun hbe => h.2 (hbb hbe)⟩
          · split
            · exact nok_bind (hrec _ p fs c _ hc pre rfl) fun c' hc' =>
                nok_bind (nok_failure hO hK p c' _ hc'.1) fun _ _ =>
                  nok_mono (hrec _ p fs b pol hb pre rfl) fun _ h => ⟨h.1, fun hbe => h.2 (hbb hbe)⟩
            · exact nok_bind (nok_fresh hO _ _) fun f _ =>
                nok_bind (nok_hidden _ _) fun _ _ => nok_bind (nok_meaning _ _) fun _ _ =>
                nok_bind (nok_noteFailure _) fun _ _ => nok_bind (nok_defn _ _) fun _ _ =>
                nok_bind (nok_fresh hO _ _) fun h _ => nok_bind (nok_fresh hO _ _) fun fl _ =>
                nok_bind (nok_define _ _ _ _ _) fun _ _ =>
                nok_bind (nok_define _ _ _ _ _) fun _ _ =>
                nok_bind (hrec _ h fs c _ hc pre rfl) fun c'' hc'' => nok_bind (nok_guarded _ _ _ fun _ => hc''.1) fun _ _ =>
                nok_bind (hrec _ fl fs c _ hc pre rfl) fun e' he' =>
                nok_bind (nok_guarded _ _ _ fun _ => freeX_not hM he'.1) fun _ _ =>
                nok_mono (hrec _ p fs b pol hb pre rfl) fun _ h => ⟨h.1, fun hbe => h.2 (hbb hbe)⟩
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        exact nok_mono (hlets _ p fs marks b pol (hI.lets e marks b he hs' hab hl) pre rfl)
          fun _ h => ⟨h.1, fun hbe => h.2 (fun m hm _ _ hv => free_letVarOf hv ((free_letOf hl hbe).1 m hm))
            (free_letOf hl hbe).2⟩
      | none =>
      dsimp only
      have hP : Plain o e := ⟨hs', hab, hl⟩
      by_cases hqe : o.quotEq e = true
      · obtain ⟨a, b, rfl⟩ := hO.quotEqEq e hqe
        simp only [hqe]
        have ha : In pre.2 a := hI.arg _ a he hP (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by simp [argsOf])
        have hb : In pre.2 b := hI.arg _ b he hP (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by simp [argsOf])
        have hleaf : ∀ f : SmtTerm, argsOf f = [] → bodiesOf f = [] → Free X f := fun f hfa hfb =>
          freeX_of_args hM (fun _ _ _ h => by subst h; simp [argsOf] at hfa) hfb (by simp [hfa])
        have hsel : ∀ re, Free X re → Free X (o.repSel re) := fun re h => by
          obtain ⟨f, hf, hfa, hfb, -⟩ := hO.repSelApp a b hqe re
          rw [hf]; exact freeX_apply hM (hleaf f hfa hfb) h
        refine nok_bind (hrec _ p fs a none ha pre rfl) fun re1 hre1 => ?_
        refine nok_bind (hrec _ p fs b none hb pre rfl) fun re2 hre2 => ?_
        refine nok_bind (nok_freshK hO hK _ _) fun qe hq => ?_
        refine nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hq.1 (freeX_eq hM hre1.1 hre2.1)) fun _ _ => ?_
        refine nok_bind (nok_meaning _ _) fun _ _ => ?_
        refine nok_bind (hrec _ p fs _ none (hI.ofX _ (hsel _ hre1.1)) pre rfl) fun r1 hr1 => ?_
        refine nok_bind (hrec _ p fs _ none (hI.ofX _ (hsel _ hre2.1)) pre rfl) fun r2 hr2 => ?_
        have heqv : Free X (o.eqvCall (.eq a b) r1 r2) := by
          obtain ⟨f, hf, hfa, hfb, -⟩ := hO.eqvApp a b hqe r1 r2
          rw [hf]; exact freeX_apply hM (freeX_apply hM (hleaf f hfa hfb) hr1.1) hr2.1
        refine nok_bind (hrec _ p fs _ _ (hI.ofX _ heqv) pre rfl) fun d hd => ?_
        refine nok_bind (nok_notePolarized o d _) fun _ _ => ?_
        refine nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hq.1 hd.1) fun _ _ => ?_
        exact nok_bind (nok_typing _ _ _) fun _ _ => nok_pure ⟨hq.1, fun _ => hq.2.1⟩
      have hq : o.quotEq e = false := by simpa using hqe
      cases e
      case Apply f a =>
        dsimp only
        try simp only [hq]
        have hop := nok_recOp hO hK (r := fun a => rec o n p fs a none) (p := p) (fs := fs) (e := .Apply f a)
          (pre := pre) (fun a ha => hrec _ p fs a none
            (hI.arg _ a he hP (fun _ _ h => by cases h) (fun _ _ h => by cases h) ha) pre rfl)
            (fun _ _ _ h => by cases h) (fun b hb => by simp [bodiesOf] at hb)
        rcases recTail_truth hO (fun a => rec o n p fs a none) (fun a q => rec o n p fs a q) p fs (.Apply f a) pol
          with h | h <;> rw [h]
        · exact hop
        · exact nok_recTruth hO hK hop fun u pol' hu => nok_mono (hrec _ p fs u pol' (hI.ofX u hu) pre rfl) fun _ h => h.1
      all_goals try dsimp only
      all_goals try simp only [hq]
      all_goals try dsimp only
      all_goals try rw [recTail_op hO _ _ _ _ _ _ (hO.truth_of_app fun _ _ h => by cases h)]
      all_goals first
        | exact nok_recOp hO hK (fun a ha => hrec _ p fs a none
            (hI.arg _ a he hP (fun _ _ h => by cases h) (fun _ _ h => by cases h) ha) pre rfl)
            (fun _ _ _ h => by cases h) (fun b hb => by
              first
                | (simp [bodiesOf] at hb; done)
                | exact absurd hs' (by rw [hO.specialExists]; decide))
        | skip
      case not x =>
        split
        · exact nok_recForall hO hK (fun p' a pol' ha => hrec _ p' fs a pol' (hI.ofX a ha) pre rfl) (hI.quant _ (by assumption) he hP)
        · exact nok_bind (hrec _ p fs x _ (hI.arg _ x he hP (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (by simp [argsOf])) pre rfl) fun x' hx' =>
            nok_pure ⟨freeX_not hM hx'.1, fun hbe => free_not hL (hx'.2 (hbe.arg (by simp [argsOf])))⟩
      case imp l r =>
        have hl : In pre.2 l := hI.arg _ l he hP (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by simp [argsOf])
        have hr : In pre.2 r := hI.arg _ r he hP (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by simp [argsOf])
        split
        · exact nok_mono (hor _ p fs _ pol (.inl (by simp)) (hI.imp l r he hP) pre rfl) fun _ h =>
            ⟨h.1, fun hbe => h.2 (freeX_pair (free_not hL (hbe.arg (by simp [argsOf]))) (hbe.arg (by simp [argsOf])))⟩
        · exact nok_bind (hrec _ p fs l none hl pre rfl) fun l' hl' => nok_bind (hrec _ p fs r none hr pre rfl) fun r' hr' =>
            nok_pure ⟨freeX_impliesC hM hK.neg 1000 hl'.1 hr'.1, fun hbe =>
              free_impliesC hL 1000 (hl'.2 (hbe.arg (by simp [argsOf]))) (hr'.2 (hbe.arg (by simp [argsOf])))⟩
      case and x y =>
        obtain ⟨h1, h2⟩ := hI.andParts x y he hP
        exact nok_mono (hand _ p fs _ pol h1 h2 pre rfl) fun _ h => ⟨h.1, fun hbe => h.2 (free_andParts hbe)⟩
      case or x y =>
        obtain ⟨h1, h2⟩ := hI.orParts x y he hP
        exact nok_mono (hor _ p fs _ pol h1 h2 pre rfl) fun _ h => ⟨h.1, fun hbe => h.2 (free_orParts hbe)⟩
      case ite c t el =>
        have hna : ∀ x y, SmtTerm.ite c t el ≠ .and x y := fun _ _ h => by cases h
        have hno : ∀ x y, SmtTerm.ite c t el ≠ .or x y := fun _ _ h => by cases h
        have hc : In pre.2 c := hI.arg _ c he hP hna hno (by simp [argsOf])
        have ht : In pre.2 t := hI.arg _ t he hP hna hno (by simp [argsOf])
        have hel : In pre.2 el := hI.arg _ el he hP hna hno (by simp [argsOf])
        split
        · next hsim => exact nok_pure ⟨hI.keep _ he (noCall_of_free (free_of_isSimple hsim)), id⟩
        · refine nok_bind (nok_fresh hO _ _) fun b1 hb1 => nok_bind (nok_fresh hO _ _) fun b2 _ =>
            nok_bind (nok_freshK hO hK _ _) fun r hr => ?_
          refine nok_bind (hrec _ p fs c none hc pre rfl) fun c' hc' => ?_
          refine nok_bind (nok_define _ _ _ _ _) fun _ _ => ?_
          refine nok_bind (nok_define _ _ _ _ _) fun _ _ => ?_
          refine nok_bind nok_get fun _ h0 => ?_
          refine nok_bind (nok_own (hrec _ b1 _ t pol ht pre rfl)) fun t' ht' => ?_
          refine nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hr.1 ht'.1) fun _ _ => ?_
          refine nok_bind nok_get fun _ h1 => ?_
          refine nok_bind (nok_own (hrec _ b2 _ el pol hel pre rfl)) fun el' hel' => ?_
          refine nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hr.1 hel'.1) fun _ _ => ?_
          refine nok_bind (nok_mergeCalls hO hK (fun q a ha pre => nok_mono (hrec _ q [] a none (hI.ofX a ha) pre rfl)
            fun _ h => h.1) hb1.2 h0.le h1.le) fun _ _ => ?_
          exact nok_bind (nok_meaning _ _) fun _ _ => nok_pure ⟨hr.1, fun _ => hr.2.1⟩
    · cases ms with
      | nil => rw [recLets]; exact nok_mono (hrec _ p fs b pol (hI.lNil b hms) pre rfl) fun _ h => ⟨h.1, fun _ => h.2⟩
      | cons m ms =>
        rw [recLets]
        split
        · next hv =>
          exact nok_mono (hlets _ p fs ms b pol (hI.lSkip m ms b hms hv) pre rfl)
            fun _ h => ⟨h.1, fun hvs => h.2 fun m' h' => hvs m' (by simp [h'])⟩
        · next x v hv =>
          obtain ⟨hvf, hvB⟩ := hI.lVal m ms b x v hms hv
          intro s hs
          have h1 := hrec _ p fs v none hvf pre rfl s hs
          have hB : (∃ s' T, (rec o n p fs v none s).1 = .UConst s' T) → hK.Bd (rec o n p fs v none s).1 :=
            fun ⟨s', T, hu⟩ => hvB.elim (fun h => hK.bdB _ ⟨s', T, hu⟩ (h1.1.2 h)) (fun h => hu ▸ h _ p fs s hs.2 s' T hu)
          have h2 := nok_letBound hO hK (p := p) h1.1.1 hB _ h1.2
          have hst := hI.lStep m ms b x v n p fs s hms hv hs.2 h2.1.1 h2.1.2.1
          have h3 := hlets _ p fs ms _ pol hst
            (pre.1, (letBound o p (rec o n p fs v none s).1 (rec o n p fs v none s).2).2.next) rfl _ ⟨h2.2.1, le_refl _⟩
          exact ⟨⟨h3.1.1, fun hvs hbb => h3.1.2 (fun m' h' => hvs m' (by simp [h']))
              (free_replaceT hL (h2.1.2.2 (h1.1.2 (hvs m (by simp) x v hv))) 1000 hbb)⟩,
            h3.2.1, le_trans h2.2.2 h3.2.2⟩
    · rw [recAnd]
      have hg : ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, In pre.2 x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        rcases simpleGroups_cases hg with ⟨q, rfl⟩ | hsim
        · exact (hps q (mem_simpleGroups hg (by simp))).2
        · exact hI.ofX _ (freeX_andC hM fun y hy => hI.keep y (hps y (mem_simpleGroups hg hy)).1
            (by obtain ⟨f, hf⟩ := hsim y hy; exact noCall_of_free (free_of_isSimple hf)))
      have hgb : (∀ x ∈ ps, Free isB x) → ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, Free isB x := by
        intro hb x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_andC hL fun y hy => hb y (mem_simpleGroups hg hy)
      split
      · next x hx =>
        refine nok_pure ⟨?_, fun hb => hgb hb x (by rw [hx]; simp)⟩
        rcases hlen with hlen | hfx
        · obtain ⟨g, hg, rfl, hsim⟩ := simpleGroups_single andC hx hlen
          exact freeX_andC hM fun y hy => hI.keep y (hps y (mem_simpleGroups hg hy)).1
            (by obtain ⟨f, hf⟩ := hsim y hy; exact noCall_of_free (free_of_isSimple hf))
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (show x ∈ _ by rw [hx]; simp)
          exact freeX_andC hM fun y hy => hfx y (mem_simpleGroups hg hy)
      · exact nok_bind (nok_freshK hO hK _ _) fun r hr =>
          nok_bind (hachain _ r p fs _ pol hr.1 hg pre rfl) fun _ _ => nok_bind (nok_meaning _ _) fun _ _ =>
            nok_pure ⟨hr.1, fun _ => hr.2.1⟩
    · cases xs with
      | nil =>
        rw [andChain]
        exact nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hr (freeX_bool hM true)) fun _ _ =>
          nok_pure ⟨freeX_bool hM true, fun _ => free_bool hL true⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          exact nok_bind (hrec _ p fs x pol (hxs x (by simp)) pre rfl) fun x' hx' =>
            nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hr hx'.1) fun _ _ =>
              nok_pure ⟨hx'.1, fun hb => hx'.2 (hb x (by simp))⟩
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          refine nok_bind (hrec _ p fs x _ (hxs x (by simp)) pre rfl) fun x' hx' => ?_
          refine nok_bind (nok_freshK hO hK _ _) fun b hb => ?_
          refine nok_bind (nok_define _ _ _ _ _) fun _ _ => ?_
          refine nok_bind (nok_guarded _ _ _ fun _ =>
            freeX_impliesC hM hK.neg 1000 (freeX_negate hM hK.neg 1000 hb.1) (freeX_negate hM hK.neg 1000 hr)) fun _ _ => ?_
          exact nok_bind (hachain _ r b _ (y :: ys) pol hr (fun z hz => hxs z (by simp_all)) pre rfl) fun rest hrest =>
            nok_pure ⟨freeX_and hM hx'.1 (freeX_and hM hrest.1 (freeX_bool hM _)),
              fun hbs => free_and hL (hx'.2 (hbs x (by simp)))
                (free_and hL (hrest.2 fun z hz => hbs z (by simp_all)) (free_bool hL _))⟩
    · rw [recOr]
      have hg : ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, In pre.2 x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        rcases simpleGroups_cases hg with ⟨q, rfl⟩ | hsim
        · exact (hps q (mem_simpleGroups hg (by simp))).2
        · exact hI.ofX _ (freeX_orC hM fun y hy => hI.keep y (hps y (mem_simpleGroups hg hy)).1
            (by obtain ⟨f, hf⟩ := hsim y hy; exact noCall_of_free (free_of_isSimple hf)))
      have hgb : (∀ x ∈ ps, Free isB x) → ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, Free isB x := by
        intro hb x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_orC hL fun y hy => hb y (mem_simpleGroups hg hy)
      split
      · next x hx =>
        refine nok_pure ⟨?_, fun hb => hgb hb x (by rw [hx]; simp)⟩
        rcases hlen with hlen | hfx
        · obtain ⟨g, hg, rfl, hsim⟩ := simpleGroups_single orC hx hlen
          exact freeX_orC hM fun y hy => hI.keep y (hps y (mem_simpleGroups hg hy)).1
            (by obtain ⟨f, hf⟩ := hsim y hy; exact noCall_of_free (free_of_isSimple hf))
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (show x ∈ _ by rw [hx]; simp)
          exact freeX_orC hM fun y hy => hfx y (mem_simpleGroups hg hy)
      · exact nok_bind (nok_freshK hO hK _ _) fun r hr =>
          nok_bind (hochain _ r p fs _ pol hr.1 hg pre rfl) fun _ _ => nok_bind (nok_meaning _ _) fun _ _ =>
            nok_pure ⟨hr.1, fun _ => hr.2.1⟩
    · cases xs with
      | nil =>
        rw [orChain]
        exact nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hr (freeX_bool hM false)) fun _ _ =>
          nok_pure ⟨freeX_bool hM false, fun _ => free_bool hL false⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          exact nok_bind (hrec _ p fs x pol (hxs x (by simp)) pre rfl) fun x' hx' =>
            nok_bind (nok_guarded _ _ _ fun _ => freeX_eq hM hr hx'.1) fun _ _ =>
              nok_pure ⟨hx'.1, fun hb => hx'.2 (hb x (by simp))⟩
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          refine nok_bind (hrec _ p fs x _ (hxs x (by simp)) pre rfl) fun x' hx' => ?_
          refine nok_bind (nok_freshK hO hK _ _) fun b hb => ?_
          refine nok_bind (nok_define _ _ _ _ _) fun _ _ => ?_
          refine nok_bind (nok_guarded _ _ _ fun _ =>
            freeX_impliesC hM hK.neg 1000 (freeX_negate hM hK.neg 1000 hb.1) hr) fun _ _ => ?_
          exact nok_bind (hochain _ r b _ (y :: ys) pol hr (fun z hz => hxs z (by simp_all)) pre rfl) fun rest hrest =>
            nok_pure ⟨freeX_or hM hx'.1 (freeX_or hM hrest.1 (freeX_bool hM _)),
              fun hbs => free_or hL (hx'.2 (hbs x (by simp)))
                (free_or hL (hrest.2 fun z hz => hbs z (by simp_all)) (free_bool hL _))⟩

end

/-- `gen_kitIn` on inputs of the property (`Free X`), where the values of the marks of a term of the property
have `isB` or give constants of `Bd` (`hLB`). -/
theorem gen_kit {o : Ops} (hO : Hyp o) {X isB : SmtTerm → Prop} (hK : Kit o X isB)
    (hLB : ∀ m x v, Free X m → letVarOf m = some (x, v) → Free isB v ∨ ConstsBd o hK.Bd v) : ∀ n : Nat,
    (∀ p fs e pol, Free X e → ∀ pre,
      NOk X pre (rec o n p fs e pol) (fun r => Free X r ∧ (Free isB e → Free isB r))) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → Free X v ∧ (Free isB v ∨ ConstsBd o hK.Bd v)) →
      Free X b → ∀ pre,
      NOk X pre (recLets o n p fs ms b pol) (fun r => Free X r ∧
        ((∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → Free isB v) → Free isB b → Free isB r))) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, Free X x) → ∀ pre,
      NOk X pre (recAnd o n p fs ps pol) (fun r => Free X r ∧ ((∀ x ∈ ps, Free isB x) → Free isB r))) ∧
    (∀ r p fs xs pol, Free X r → (∀ x ∈ xs, Free X x) → ∀ pre,
      NOk X pre (andChain o n r p fs xs pol) (fun r' => Free X r' ∧ ((∀ x ∈ xs, Free isB x) → Free isB r'))) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, Free X x) → ∀ pre,
      NOk X pre (recOr o n p fs ps pol) (fun r => Free X r ∧ ((∀ x ∈ ps, Free isB x) → Free isB r))) ∧
    (∀ r p fs xs pol, Free X r → (∀ x ∈ xs, Free X x) → ∀ pre,
      NOk X pre (orChain o n r p fs xs pol) (fun r' => Free X r' ∧ ((∀ x ∈ xs, Free isB x) → Free isB r'))) := by
  intro n
  have hM := hK.marks
  have one : ∀ {q : SmtTerm}, Free X q → ∀ y ∈ [q], Free X y := fun h y hy => by
    simp only [List.mem_singleton] at hy; subst hy; exact h
  have hI : InKit hK (fun _ => Free X) (fun _ ms b =>
      (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → Free X v ∧ (Free isB v ∨ ConstsBd o hK.Bd v)) ∧ Free X b) :=
    { ofX := fun _ h => h
      keep := fun _ h _ => h
      special := fun _ h _ => h
      mentionsSp := fun _ _ _ h _ _ _ => h
      assume := fun _ _ _ he _ hab _ => free_assumeOf hab he
      lets := fun _ ms b he _ _ hl => ⟨fun m hm x v hv => ⟨free_letVarOf hv ((free_letOf hl he).1 m hm),
        hLB m x v ((free_letOf hl he).1 m hm) hv⟩, (free_letOf hl he).2⟩
      arg := fun _ _ he _ _ _ ha => he.arg ha
      andParts := fun _ _ he _ => ⟨.inr (free_andParts he), fun q hq =>
        ⟨free_andParts he q hq, freeX_andC hM (one (free_andParts he q hq))⟩⟩
      orParts := fun _ _ he _ => ⟨.inr (free_orParts he), fun q hq =>
        ⟨free_orParts he q hq, freeX_orC hM (one (free_orParts he q hq))⟩⟩
      imp := fun _ _ he _ q hq => by
        have hq' := freeX_pair (freeX_not hM (he.arg (by simp [argsOf]))) (he.arg (by simp [argsOf])) q hq
        exact ⟨hq', freeX_orC hM (one hq')⟩
      quant := fun _ _ he _ => he
      lNil := fun _ h => h.2
      lSkip := fun _ _ _ h _ => ⟨fun m' hm' => h.1 m' (by simp [hm']), h.2⟩
      lVal := fun m _ _ x v h hv => ⟨(h.1 m (by simp) x v hv).1, (h.1 m (by simp) x v hv).2.imp id (·.from _)⟩
      lStep := fun m _ _ x v _ _ _ _ h hv _ hU hB => ⟨fun m' hm' => h.1 m' (by simp [hm']),
        hK.replace _ _ (hK.markA m x v hv) hU hB _ h.2⟩
      lFloor := fun _ _ h _ => h.2 }
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gen_kitIn hO hK hI n
  exact ⟨fun p fs e pol he pre => h1 _ p fs e pol he pre rfl,
    fun p fs ms b pol hms hb pre => h2 _ p fs ms b pol ⟨hms, hb⟩ pre rfl,
    fun p fs ps pol hps pre => h3 _ p fs ps pol (.inr hps)
      (fun x hx => ⟨hps x hx, freeX_andC hM (one (hps x hx))⟩) pre rfl,
    fun r p fs xs pol hr hxs pre => h4 _ r p fs xs pol hr hxs pre rfl,
    fun p fs ps pol hps pre => h5 _ p fs ps pol (.inr hps)
      (fun x hx => ⟨hps x hx, freeX_orC hM (one (hps x hx))⟩) pre rfl,
    fun r p fs xs pol hr hxs pre => h6 _ r p fs xs pol hr hxs pre rfl⟩


/-! ## From any state -/

/-- From any state, `m` gives what `Q` says, keeps the guarded clauses as a prefix, and the printed clauses
that it adds after them have the property `X`. -/
def AddsK (X : SmtTerm → Prop) {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, Q (m s).1 ∧ s.clauses.guarded <+: (m s).2.clauses.guarded ∧
    Printed X ((m s).2.clauses.guarded.drop s.clauses.guarded.length)

theorem adds_of_nok {X : SmtTerm → Prop} {α : Type} {m : G α} {Q : α → Prop} (h : ∀ pre, NOk X pre m Q) :
    AddsK X m Q := by
  intro s
  obtain ⟨hq, ⟨new, h1, h2⟩, -⟩ := h (s.clauses.guarded, s.next) s ⟨⟨[], by simp, Printed.nil⟩, le_refl _⟩
  refine ⟨hq, ⟨new, h1.symm⟩, ?_⟩
  rw [h1, List.drop_left]
  exact h2

/-! ## No marks of lets -/

/-- The marks of lets. -/
def LetMark (s : SmtTerm) : Prop := (letVarOf s).isSome = true

/-- The guard of a partial operation without marks has none. -/
def GuardKeeps (o : Ops) : Prop := ∀ e g, o.guard e = some g → NoLets e → NoLets g

theorem iteMarks_letMark : IteMarks LetMark := by
  intro s h
  unfold LetMark letVarOf at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · simp at h

def kit_noLets {o : Ops} (hG : GuardKeeps o) : Kit o LetMark (fun _ => False) where
  marks := iteMarks_letMark
  neg n c a b h := by
    have := letVarOf_ite_congr (x := negate n a) (y := negate n b) (NoLets.noMark h)
    unfold LetMark; rw [this]; simp
  leafy _ h := h.elim
  freshB _ _ _ := free_bot _
  Bd _ := True
  bdB _ _ _ := trivial
  A _ := True
  markA _ _ _ _ := trivial
  fnA _ _ := trivial
  repA _ _ _ _ _ _ _ := trivial
  replace _ _ _ hb _ _ ht := noLets_replaceT hb 1000 ht
  guard := hG
  plain _ h := .inl h

/-- **The generator adds no lets**: on terms without marks, what each case makes has none, and so have the
bodies of the printed clauses that it adds after those of `pre`. `recLets` is given the values of its marks and
a body without marks (a body of a let whose marks are all gone). -/
theorem gen_noLets {o : Ops} (hO : Hyp o) (hG : GuardKeeps o) (n : Nat) :
    (∀ p fs e pol, NoLets e → ∀ pre, NOk LetMark pre (rec o n p fs e pol) NoLets) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → NoLets v) → NoLets b →
      ∀ pre, NOk LetMark pre (recLets o n p fs ms b pol) NoLets) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoLets x) → ∀ pre, NOk LetMark pre (recAnd o n p fs ps pol) NoLets) ∧
    (∀ r p fs xs pol, NoLets r → (∀ x ∈ xs, NoLets x) → ∀ pre, NOk LetMark pre (andChain o n r p fs xs pol) NoLets) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoLets x) → ∀ pre, NOk LetMark pre (recOr o n p fs ps pol) NoLets) ∧
    (∀ r p fs xs pol, NoLets r → (∀ x ∈ xs, NoLets x) → ∀ pre, NOk LetMark pre (orChain o n r p fs xs pol) NoLets) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gen_kit hO (kit_noLets hG) (fun _ _ _ _ _ => .inl (free_bot _)) n
  exact ⟨fun p fs e pol he pre => nok_mono (h1 p fs e pol he pre) fun _ h => h.1,
    fun p fs ms b pol hms hb pre => nok_mono (h2 p fs ms b pol (fun m hm x v hv => ⟨hms m hm x v hv, .inl (free_bot _)⟩) hb pre)
      fun _ h => h.1,
    fun p fs ps pol hps pre => nok_mono (h3 p fs ps pol hps pre) fun _ h => h.1,
    fun r p fs xs pol hr hxs pre => nok_mono (h4 r p fs xs pol hr hxs pre) fun _ h => h.1,
    fun p fs ps pol hps pre => nok_mono (h5 p fs ps pol hps pre) fun _ h => h.1,
    fun r p fs xs pol hr hxs pre => nok_mono (h6 r p fs xs pol hr hxs pre) fun _ h => h.1⟩

/-- **The generator adds no lets**, from any state: `gen_noLets` in the form of `AddsK`. -/
theorem gen_adds {o : Ops} (hO : Hyp o) (hG : GuardKeeps o) (n : Nat) :
    (∀ p fs e pol, NoLets e → AddsK LetMark (rec o n p fs e pol) NoLets) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → NoLets v) → NoLets b →
      AddsK LetMark (recLets o n p fs ms b pol) NoLets) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoLets x) → AddsK LetMark (recAnd o n p fs ps pol) NoLets) ∧
    (∀ r p fs xs pol, NoLets r → (∀ x ∈ xs, NoLets x) → AddsK LetMark (andChain o n r p fs xs pol) NoLets) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoLets x) → AddsK LetMark (recOr o n p fs ps pol) NoLets) ∧
    (∀ r p fs xs pol, NoLets r → (∀ x ∈ xs, NoLets x) → AddsK LetMark (orChain o n r p fs xs pol) NoLets) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gen_noLets hO hG n
  exact ⟨fun p fs e pol he => adds_of_nok (h1 p fs e pol he),
    fun p fs ms b pol hms hb => adds_of_nok (h2 p fs ms b pol hms hb),
    fun p fs ps pol hps => adds_of_nok (h3 p fs ps pol hps),
    fun r p fs xs pol hr hxs => adds_of_nok (h4 r p fs xs pol hr hxs),
    fun p fs ps pol hps => adds_of_nok (h5 p fs ps pol hps),
    fun r p fs xs pol hr hxs => adds_of_nok (h6 r p fs xs pol hr hxs)⟩

/-! ## Lets without calls

A let form (`letOf`) that `rec` meets is walked by `recLets`, which replaces its marks. A let form is kept whole
only inside a term that `rec` keeps as it is: a simple conditional or group (`isSimple`), a term without calls at
the floor, a term that the model doesn't cover (`special`) or an assumption whose condition mentions one. So on
inputs whose let forms have no calls (`LetsCallFree`), and whose let values are `Bare` (`LetsOk`, so that the
symbols that replace the marks make no calls), the let forms of what the generator makes, and of the printed
clauses that it adds, have no calls. -/

/-- A let form with a call. -/
def LetCall (o : Ops) (s : SmtTerm) : Prop := (letOf s).isSome = true ∧ ∃ f, CallIn o s f

/-- No let form in `t` (outside of binders but those of quantifiers) has a call. -/
def LetsCallFree (o : Ops) (t : SmtTerm) : Prop := Free (LetCall o) t

/-- A let form with a call, or a mark of a let whose value is not `Bare`. -/
def BadLet (o : Ops) (s : SmtTerm) : Prop := LetCall o s ∨ ∃ x v, letVarOf s = some (x, v) ∧ ¬ Bare o v

section
variable {o : Ops}

theorem badLet_iff {t : SmtTerm} : Free (BadLet o) t ↔ LetsCallFree o t ∧ LetsOk o t := free_or_iff

theorem iteMarks_letCall : IteMarks (LetCall o) := by
  intro s ⟨h, _⟩
  obtain ⟨c, a, b, rfl, -⟩ := letOf_isSome_iff.mp h
  exact ⟨c, a, b, rfl⟩

theorem iteMarks_badLet : IteMarks (BadLet o) := by
  rintro s (h | ⟨x, v, h, -⟩)
  · exact iteMarks_letCall s h
  · exact iteMarks_letMark s (by simp [LetMark, h])

theorem LetsCallFree.arg {t a : SmtTerm} (h : LetsCallFree o t) (ha : a ∈ argsOf t) : LetsCallFree o a := Free.arg h ha
theorem LetsCallFree.bodies {t : SmtTerm} (h : LetsCallFree o t) : ∀ b ∈ bodiesOf t, LetsCallFree o b := Free.bodies h

theorem LetsCallFree.assumeOf {e c b : SmtTerm} (h : LetsCallFree o e) (hab : Gen.assumeOf e = some (c, b)) :
    LetsCallFree o c ∧ LetsCallFree o b := free_assumeOf hab h

theorem LetsCallFree.andParts {e : SmtTerm} (h : LetsCallFree o e) : ∀ x ∈ Gen.andParts e, LetsCallFree o x :=
  free_andParts h

theorem LetsCallFree.orParts {e : SmtTerm} (h : LetsCallFree o e) : ∀ x ∈ Gen.orParts e, LetsCallFree o x :=
  free_orParts h

theorem LetsCallFree.forallConjuncts {vs : List (native_String × SmtType)} {b : SmtTerm} (h : LetsCallFree o b) :
    ∀ x ∈ Gen.forallConjuncts o vs b, LetsCallFree o x.1 :=
  forallConjuncts_closed argClosed_free (fun _ _ => freeX_imp iteMarks_letCall) (fun _ => freeX_andC iteMarks_letCall) h

/-- A let form without calls in it has none. -/
theorem LetsCallFree.noCall_of_letOf {t : SmtTerm} {mb : List SmtTerm × SmtTerm} (hl : letOf t = some mb)
    (h : LetsCallFree o t) : NoCall o t := fun f hf => Free.not h ⟨by simp [hl], f, hf⟩

theorem letsCallFree_of_noCall : ∀ {t : SmtTerm}, NoCall o t → LetsCallFree o t
  | t, h => ⟨(fun ⟨_, f, hf⟩ => h f hf), (fun a ha => letsCallFree_of_noCall (h.arg ha)),
      (fun b hb => letsCallFree_of_noCall (fun s hs => h s (.body hb hs)))⟩
termination_by t => sizeOf t
decreasing_by
  · exact Inox.Fresh.argsOf_lt ‹_›
  · exact sizeOf_body ‹_›

theorem letsCallFree_bool (b : Bool) : LetsCallFree o (.Boolean b) := freeX_bool iteMarks_letCall b
theorem letsCallFree_uconst (s : native_String) (T : SmtType) : LetsCallFree o (.UConst s T) :=
  freeX_uconst iteMarks_letCall s T
theorem letsCallFree_not {a : SmtTerm} (ha : LetsCallFree o a) : LetsCallFree o (.not a) := freeX_not iteMarks_letCall ha
theorem letsCallFree_eq {a b : SmtTerm} (ha : LetsCallFree o a) (hb : LetsCallFree o b) : LetsCallFree o (.eq a b) :=
  freeX_eq iteMarks_letCall ha hb
theorem letsCallFree_and {a b : SmtTerm} (ha : LetsCallFree o a) (hb : LetsCallFree o b) : LetsCallFree o (.and a b) :=
  freeX_and iteMarks_letCall ha hb
theorem letsCallFree_or {a b : SmtTerm} (ha : LetsCallFree o a) (hb : LetsCallFree o b) : LetsCallFree o (.or a b) :=
  freeX_or iteMarks_letCall ha hb
theorem letsCallFree_imp {a b : SmtTerm} (ha : LetsCallFree o a) (hb : LetsCallFree o b) : LetsCallFree o (.imp a b) :=
  freeX_imp iteMarks_letCall ha hb
theorem letsCallFree_apply {a b : SmtTerm} (ha : LetsCallFree o a) (hb : LetsCallFree o b) :
    LetsCallFree o (.Apply a b) := freeX_apply iteMarks_letCall ha hb
theorem letsCallFree_andC {es : List SmtTerm} (h : ∀ x ∈ es, LetsCallFree o x) : LetsCallFree o (andC es) :=
  freeX_andC iteMarks_letCall h
theorem letsCallFree_orC {es : List SmtTerm} (h : ∀ x ∈ es, LetsCallFree o x) : LetsCallFree o (orC es) :=
  freeX_orC iteMarks_letCall h
theorem letsCallFree_andOf {es : List SmtTerm} (h : ∀ x ∈ es, LetsCallFree o x) : LetsCallFree o (andOf es) :=
  freeX_andOf iteMarks_letCall h
theorem letsCallFree_orOf {es : List SmtTerm} (h : ∀ x ∈ es, LetsCallFree o x) : LetsCallFree o (orOf es) :=
  freeX_orOf iteMarks_letCall h
theorem letsCallFree_withArgsOf {t : SmtTerm} {as : List SmtTerm} (hI : ∀ c a b, t ≠ .ite c a b)
    (ht : LetsCallFree o t) (has : ∀ a ∈ as, LetsCallFree o a) (hl : as.length = (argsOf t).length) :
    LetsCallFree o (withArgsOf t as) := freeX_withArgsOf iteMarks_letCall hI ht has hl
theorem letsCallFree_foldl_apply {args : List SmtTerm} {h : SmtTerm} (hh : LetsCallFree o h)
    (ha : ∀ a ∈ args, LetsCallFree o a) : LetsCallFree o (args.foldl .Apply h) :=
  freeX_foldl_apply iteMarks_letCall hh ha

theorem letOf_isSome_ite_congr {c a b x y : SmtTerm} (h : (letOf (.ite c x y)).isSome = true) :
    (letOf (.ite c a b)).isSome = true := by
  obtain ⟨c', x', y', he, h1⟩ := letOf_isSome_iff.mp h
  cases he
  exact letOf_isSome_iff.mpr ⟨c', a, b, rfl, h1⟩

theorem letVarOf_ite_some {c a b : SmtTerm} {z : native_String} {v : SmtTerm}
    (h : letVarOf (.ite c a b) = some (z, v)) : v = a ∧ ∀ x y, letVarOf (.ite c x y) = some (z, x) := by
  unfold letVarOf at h
  split at h
  · next heq =>
    cases heq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun x y => rfl⟩
  · cases h

section
variable (hO : Hyp o)
include hO

/-- `negate` makes no let form with a call. -/
theorem letCall_neg : ∀ n c a b, Free (LetCall o) (.ite c a b) → ¬ LetCall o (.ite c (negate n a) (negate n b)) := by
  intro n c a b h ⟨hs, f, hf⟩
  refine Free.not h ⟨letOf_isSome_ite_congr hs, f, ?_⟩
  cases hf with
  | here hc => rw [hO.not_call fun _ _ h => by cases h] at hc; cases hc
  | arg ha hs' =>
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .arg (by simp [argsOf]) hs'
    · exact .arg (by simp [argsOf]) (hO.callIn_negate n hs')
    · exact .arg (by simp [argsOf]) (hO.callIn_negate n hs')
  | body hb _ => simp [bodiesOf] at hb

theorem badLet_neg : ∀ n c a b, Free (BadLet o) (.ite c a b) → ¬ BadLet o (.ite c (negate n a) (negate n b)) := by
  intro n c a b h hb
  rcases hb with hb | ⟨x, v, hv, hnb⟩
  · exact letCall_neg hO n c a b (badLet_iff.mp h).1 hb
  · obtain ⟨rfl, hv'⟩ := letVarOf_ite_some hv
    refine Free.not h (.inr ⟨x, a, hv' a b, fun hba => hnb ?_⟩)
    exact free_negate (leafy_bare hO) n hba

theorem letsCallFree_notC {e : SmtTerm} (h : LetsCallFree o e) : LetsCallFree o (notC e) :=
  freeX_negate iteMarks_letCall (letCall_neg hO) 1000 h

theorem letsCallFree_impliesC (n : Nat) {l r : SmtTerm} (hl : LetsCallFree o l) (hr : LetsCallFree o r) :
    LetsCallFree o (impliesC n l r) := freeX_impliesC iteMarks_letCall (letCall_neg hO) n hl hr

theorem letsCallFree_ifC {c t e : SmtTerm} (hc : ∃ s T, c = .UConst s T) (ht : LetsCallFree o t)
    (he : LetsCallFree o e) : LetsCallFree o (ifC c t e) := freeX_ifC iteMarks_letCall (letCall_neg hO) hc ht he

/-- **A replacement by a constant keeps the let forms without calls**, where what is replaced is no conjunction
or equation, and the constant is no function of a call (`Bare`). -/
theorem letsCallFree_replaceT {a b : SmtTerm} (ha : NotAE a) (hb : ∃ s T, b = .UConst s T) (hbB : Bare o b) :
    ∀ (n : Nat) {t : SmtTerm}, LetsCallFree o t → LetsCallFree o (replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    obtain ⟨s, T, hbe⟩ := hb
    have hvl : argsOf b = [] := by rw [hbe]; rfl
    have hvb : bodiesOf b = [] := by rw [hbe]; rfl
    have hvh : Headless o b := Classical.byContradiction fun hn => Free.not hbB hn
    have hvc : o.call b = false := hO.not_call fun _ _ h => by rw [hbe] at h; cases h
    by_cases hta : t = a
    · rw [replaceT_eq_rep, ite_eq_left hta, hbe]; exact letsCallFree_uconst s T
    have hr : replaceT a b (n + 1) t = withArgsOf t ((argsOf t).map (replaceT a b n)) := by
      rw [replaceT_eq_rep, ite_eq_right hta]
    refine ⟨fun ⟨hs, f, hf⟩ => ?_, fun y hy => ?_, fun d hd => ?_⟩
    · obtain ⟨fi₀, _, h0, -⟩ := callIn_replaceT hO hvl hvb hvh hvc (n + 1) hf
      exact Free.not h ⟨letOf_rep_some ha ⟨s, T, hbe⟩ (n + 1) hs, fi₀, h0⟩
    · rw [hr, argsOf_withArgsOf t _ (by simp)] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact letsCallFree_replaceT ha ⟨s, T, hbe⟩ hbB n (h.arg hz)
    · rw [hr] at hd; exact h.bodies d (bodies_withArgsOf (by simp) hd)

omit hO in
theorem notAE_rep {a b : SmtTerm} (hb : ∃ s T, b = .UConst s T) (_ha : NotAE a) :
    ∀ n t, NotAE t → NotAE (replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    rw [replaceT_eq_rep]
    split
    · obtain ⟨s, T, rfl⟩ := hb; exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun x y hw => by obtain ⟨x', y', h'⟩ := withArgsOf_and hw; exact h.1 x' y' h',
        fun x y hw => by obtain ⟨x', y', h'⟩ := withArgsOf_eq hw; exact h.2 x' y' h'⟩

end
end

/-- The guard of a partial operation whose let forms have no calls and whose let values are `Bare` is so too. -/
def GuardKeepsLets (o : Ops) : Prop := ∀ e g, o.guard e = some g → Free (BadLet o) e → Free (BadLet o) g

/-- The calls that `mergeCalls` merges are no conjunctions or equations (they are applications). -/
def FnCallsShaped (o : Ops) : Prop := ∀ t, o.fnCall t = true → NotAE t

def kit_letsCallFree {o : Ops} (hO : Hyp o) (hG : GuardKeepsLets o) (hF : FnCallsShaped o) :
    Kit o (BadLet o) (fun s => ¬ Headless o s) where
  marks := iteMarks_badLet
  neg := badLet_neg hO
  leafy := leafy_bare hO
  freshB := bare_fresh hO
  Bd := Bare o
  bdB _ _ h := h
  A := NotAE
  markA m x v hv := by
    unfold letVarOf at hv
    split at hv
    · exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · cases hv
  fnA := hF
  repA a b hb ha n t ht := notAE_rep hb ha n t ht
  replace a b ha hb hbB t ht := by
    obtain ⟨h1, h2⟩ := badLet_iff.mp ht
    exact badLet_iff.mpr ⟨letsCallFree_replaceT hO ha hb hbB 1000 h1, letsOk_replaceT hO hb hbB 1000 h2⟩
  guard := hG
  plain _ h := h.elim (fun h => .inr h.1) fun ⟨_, _, hx, _⟩ => .inl (by simp [hx])

/-- **The let forms that the generator keeps have no calls**: on inputs whose let forms have no calls and whose
let values are `Bare` (`Free (BadLet o)`, that is `LetsCallFree ∧ LetsOk`, `badLet_iff`), what each case makes is
so too, and so are the bodies of the printed clauses that it adds after those of `pre`; what it makes of a `Bare`
input is `Bare`. -/
theorem gen_letsCallFree {o : Ops} (hO : Hyp o) (hG : GuardKeepsLets o) (hF : FnCallsShaped o) (n : Nat) :
    (∀ p fs e pol, Free (BadLet o) e → ∀ pre,
      NOk (BadLet o) pre (rec o n p fs e pol) (fun r => Free (BadLet o) r ∧ (Bare o e → Bare o r))) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → Free (BadLet o) v ∧ Bare o v) →
      Free (BadLet o) b → ∀ pre,
      NOk (BadLet o) pre (recLets o n p fs ms b pol) (fun r => Free (BadLet o) r ∧ (Bare o b → Bare o r))) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, Free (BadLet o) x) → ∀ pre,
      NOk (BadLet o) pre (recAnd o n p fs ps pol) (fun r => Free (BadLet o) r ∧ ((∀ x ∈ ps, Bare o x) → Bare o r))) ∧
    (∀ r p fs xs pol, Free (BadLet o) r → (∀ x ∈ xs, Free (BadLet o) x) → ∀ pre,
      NOk (BadLet o) pre (andChain o n r p fs xs pol)
        (fun r' => Free (BadLet o) r' ∧ ((∀ x ∈ xs, Bare o x) → Bare o r'))) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, Free (BadLet o) x) → ∀ pre,
      NOk (BadLet o) pre (recOr o n p fs ps pol) (fun r => Free (BadLet o) r ∧ ((∀ x ∈ ps, Bare o x) → Bare o r))) ∧
    (∀ r p fs xs pol, Free (BadLet o) r → (∀ x ∈ xs, Free (BadLet o) x) → ∀ pre,
      NOk (BadLet o) pre (orChain o n r p fs xs pol)
        (fun r' => Free (BadLet o) r' ∧ ((∀ x ∈ xs, Bare o x) → Bare o r'))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gen_kit hO (kit_letsCallFree hO hG hF)
    (fun m x v hm hv => .inl (Classical.byContradiction fun hn => Free.not hm (.inr ⟨x, v, hv, hn⟩))) n
  exact ⟨h1, fun p fs ms b pol hms hb pre =>
    nok_mono (h2 p fs ms b pol (fun m hm x v hv => ⟨(hms m hm x v hv).1, .inl (hms m hm x v hv).2⟩) hb pre)
      fun _ h => ⟨h.1, h.2 fun m hm x v hv => (hms m hm x v hv).2⟩, h3, h4, h5, h6⟩

/-- `gen_letsCallFree` of `rec`, from any state, with the property spelled out: on an input whose let forms have
no calls and whose let values are `Bare`, the result is so too, and so are the printed clauses that the run adds
after those of the state (`Printed (BadLet o)`, read with `badLet_iff`). -/
theorem rec_adds_letsCallFree {o : Ops} (hO : Hyp o) (hG : GuardKeepsLets o) (hF : FnCallsShaped o) (n : Nat)
    (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) (he : LetsCallFree o e) (hle : LetsOk o e) :
    AddsK (BadLet o) (rec o n p fs e pol) (fun r => LetsCallFree o r ∧ LetsOk o r) :=
  adds_of_nok fun pre => nok_mono ((gen_letsCallFree hO hG hF n).1 p fs e pol (badLet_iff.mpr ⟨he, hle⟩) pre)
    fun _ h => badLet_iff.mp h.1

theorem Printed.letsCallFree {o : Ops} {gs : List (SmtTerm × SmtTerm × Tag)} (h : Printed (BadLet o) gs) :
    ∀ q ∈ gs, hiddenTag q.2.2 = false → LetsCallFree o q.2.1 ∧ LetsOk o q.2.1 :=
  fun q hq hh => badLet_iff.mp (h q hq hh)

theorem badLet_of_noCall {o : Ops} {e : SmtTerm} (h : NoCall o e) (hl : LetsOk o e) : Free (BadLet o) e :=
  badLet_iff.mpr ⟨letsCallFree_of_noCall h, hl⟩
/-- The function at the bottom of a chain of applications is in the chain. -/
theorem free_spine_head {P : SmtTerm → Prop} : ∀ (t : SmtTerm), Free P t → Free P (spine t).1
  | .Apply f y, h => by simp only [spine]; exact free_spine_head f (Free.args h f (by simp [argsOf]))
  | t, h => by
    cases t
    case Apply f y => simp only [spine]; exact free_spine_head f (Free.args h f (by simp [argsOf]))
    all_goals simpa [spine] using h

/-- A `Bare` term has no calls: the function of a call is not headless. -/
theorem noCall_of_bare {o : Ops} (hO : Hyp o) {e : SmtTerm} (h : Bare o e) : NoCall o e := by
  intro f hf
  induction hf with
  | here hc =>
    obtain ⟨g, y, rfl, -⟩ := hO.callApp _ hc
    refine (free_spine_head g (Free.args h g (by simp [argsOf]))).not fun hh => ?_
    have := hh g y rfl
    rw [hc] at this; cases this
  | arg ha _ ih => exact ih (Free.args h _ ha)
  | body hb _ ih => exact ih (Free.bodies h _ hb)

/-- The values of the lets of a `Bare` term are `Bare`. -/
theorem letsOk_of_bare {o : Ops} {e : SmtTerm} (h : Bare o e) : LetsOk o e := by
  induction h with
  | mk _ ha _ iha ihb =>
    refine .mk ?_ iha ihb
    rintro ⟨x, v, hv, hnb⟩
    exact hnb (letVarOf_closed (P := Bare o) (fun h ha => Free.args h _ ha) hv (.mk ‹_› ha ‹_›))

theorem badLet_of_bare {o : Ops} (hO : Hyp o) {e : SmtTerm} (h : Bare o e) : Free (BadLet o) e :=
  badLet_of_noCall (noCall_of_bare hO h) (letsOk_of_bare h)

/-- **The generator keeps `Bare` terms `Bare`**, from any state. -/
theorem rec_bare {o : Ops} (hO : Hyp o) (hG : GuardKeepsLets o) (hF : FnCallsShaped o) (n : Nat) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) (st : St) (he : Bare o e) :
    Bare o (rec o n p fs e pol st).1 :=
  ((gen_letsCallFree hO hG hF n).1 p fs e pol (badLet_of_bare hO he) (st.clauses.guarded, st.next) st
    ⟨⟨[], by simp, Printed.nil⟩, le_refl _⟩).1.2 he

/-- `rec_bare` of the lets: `Bare` marks and a `Bare` body give a `Bare` result. -/
theorem recLets_bare {o : Ops} (hO : Hyp o) (hG : GuardKeepsLets o) (hF : FnCallsShaped o) (n : Nat) (p : SmtTerm)
    (fs ms : List SmtTerm) (b : SmtTerm) (pol : Option Bool) (st : St) (hms : ∀ m ∈ ms, Bare o m) (hb : Bare o b) :
    Bare o (recLets o n p fs ms b pol st).1 :=
  ((gen_letsCallFree hO hG hF n).2.1 p fs ms b pol
    (fun m hm x v hv => have hv' := letVarOf_closed (P := Bare o) (fun h ha => Free.args h _ ha) hv (hms m hm)
      ⟨badLet_of_bare hO hv', hv'⟩)
    (badLet_of_bare hO hb) (st.clauses.guarded, st.next) st ⟨⟨[], by simp, Printed.nil⟩, le_refl _⟩).1.2 hb



/-! ## Lets whose values may have calls

The statements above take let values that are `Bare`, which a tame term has only without calls. Here the values
of lets only need a property `V` that `negate` and the replacements keep and under which every constant that `rec`
makes of a value is `Bare` (`ConstsBd o (Bare o)`): fresh symbols are, and so is a `Headless` constant. -/

/-- A mark of a let whose value is not of `V`. -/
def ValBad (V : SmtTerm → Prop) (s : SmtTerm) : Prop := ∃ x v, letVarOf s = some (x, v) ∧ ¬ V v

/-- The values of the lets in `t` are of `V` (`LetsOk o` is `LetsV (Bare o)`). -/
def LetsV (V : SmtTerm → Prop) (t : SmtTerm) : Prop := Free (ValBad V) t

/-- A let form with a call, or a mark of a let whose value is not of `V`. -/
def CallLet (o : Ops) (V : SmtTerm → Prop) (s : SmtTerm) : Prop := LetCall o s ∨ ValBad V s

/-- What `V` needs: `negate` and the replacements by `Bare` constants keep it, and the constants that `rec`
makes of a value of `V` are `Bare`. -/
structure ValsOk (o : Ops) (V : SmtTerm → Prop) : Prop where
  neg : ∀ n v, V v → V (negate n v)
  rep : ∀ a b, NotAE a → (∃ s T, b = .UConst s T) → Bare o b → ∀ n v, V v → V (replaceT a b n v)
  consts : ∀ v, V v → ConstsBd o (Bare o) v

section
variable {o : Ops} {V : SmtTerm → Prop}

theorem callLet_iff {t : SmtTerm} : Free (CallLet o V) t ↔ LetsCallFree o t ∧ LetsV V t := free_or_iff

theorem letsOk_iff_letsV {t : SmtTerm} : LetsOk o t ↔ LetsV (Bare o) t := Iff.rfl

theorem iteMarks_callLet : IteMarks (CallLet o V) := by
  rintro s (h | ⟨x, v, h, -⟩)
  · exact iteMarks_letCall s h
  · exact iteMarks_letMark s (by simp [LetMark, h])

theorem LetsV.replaceT {a b : SmtTerm} (hb : ∃ s T, b = .UConst s T)
    (hV : ∀ n v, V v → V (Gen.replaceT a b n v)) :
    ∀ (n : Nat) {t : SmtTerm}, LetsV V t → LetsV V (Gen.replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    unfold Gen.replaceT
    split
    · obtain ⟨s, T, rfl⟩ := hb
      exact ⟨fun ⟨_, _, h, _⟩ => (by simp [letVarOf] at h), by simp [argsOf], by simp [bodiesOf]⟩
    · rw [run_mapArgsM_pure]
      refine ⟨fun ⟨x, w, hw, hnb⟩ => ?_, fun y hy => ?_,
        fun b hb => h.bodies b (bodies_withArgsOf (by simp) hb)⟩
      · obtain ⟨v, hv, rfl⟩ := letVarOf_replaceT hb hw
        have hvb : V v := Classical.byContradiction fun hn => h.not ⟨x, v, hv, hn⟩
        exact hnb (hV n v hvb)
      · rw [argsOf_withArgsOf t _ (by simp)] at hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact LetsV.replaceT hb hV n (h.arg hz)

theorem callLet_neg (hO : Hyp o) (hV : ∀ n v, V v → V (negate n v)) :
    ∀ n c a b, Free (CallLet o V) (.ite c a b) → ¬ CallLet o V (.ite c (negate n a) (negate n b)) := by
  intro n c a b h hb
  rcases hb with hb | ⟨x, v, hv, hnV⟩
  · exact letCall_neg hO n c a b (callLet_iff.mp h).1 hb
  · obtain ⟨rfl, hv'⟩ := letVarOf_ite_some hv
    exact Free.not h (.inr ⟨x, a, hv' a b, fun hVa => hnV (hV n a hVa)⟩)

end

/-- The guard of a partial operation keeps the let forms without calls and the values of lets of `V`. -/
def GuardKeepsV (o : Ops) (V : SmtTerm → Prop) : Prop :=
  ∀ e g, o.guard e = some g → Free (CallLet o V) e → Free (CallLet o V) g

def kit_callLets {o : Ops} {V : SmtTerm → Prop} (hO : Hyp o) (hV : ValsOk o V) (hG : GuardKeepsV o V)
    (hF : FnCallsShaped o) : Kit o (CallLet o V) (fun s => ¬ Headless o s) where
  marks := iteMarks_callLet
  neg := callLet_neg hO hV.neg
  leafy := leafy_bare hO
  freshB := bare_fresh hO
  Bd := Bare o
  bdB _ _ h := h
  A := NotAE
  markA m x v hv := by
    unfold letVarOf at hv
    split at hv
    · exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · cases hv
  fnA := hF
  repA a b hb ha n t ht := notAE_rep hb ha n t ht
  replace a b ha hb hbB t ht := by
    obtain ⟨h1, h2⟩ := callLet_iff.mp ht
    exact callLet_iff.mpr ⟨letsCallFree_replaceT hO ha hb hbB 1000 h1, LetsV.replaceT hb (hV.rep a b ha hb hbB) 1000 h2⟩
  guard := hG
  plain _ h := h.elim (fun h => .inr h.1) fun ⟨_, _, hx, _⟩ => .inl (by simp [hx])

/-- **The let forms that the generator keeps have no calls, for let values that may have calls**: on inputs
whose let forms have no calls and whose let values are of `V` (`ValsOk`), what each case makes is so too, and so
are the bodies of the printed clauses that it adds after those of `pre`; what it makes of a `Bare` input is
`Bare`. `recLets` is given values of `V` without let forms with calls. -/
theorem gen_callLets {o : Ops} {V : SmtTerm → Prop} (hO : Hyp o) (hV : ValsOk o V) (hG : GuardKeepsV o V)
    (hF : FnCallsShaped o) (n : Nat) :
    (∀ p fs e pol, Free (CallLet o V) e → ∀ pre,
      NOk (CallLet o V) pre (rec o n p fs e pol) (fun r => Free (CallLet o V) r ∧ (Bare o e → Bare o r))) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → Free (CallLet o V) v ∧ V v) →
      Free (CallLet o V) b → ∀ pre,
      NOk (CallLet o V) pre (recLets o n p fs ms b pol) (fun r => Free (CallLet o V) r)) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, Free (CallLet o V) x) → ∀ pre,
      NOk (CallLet o V) pre (recAnd o n p fs ps pol)
        (fun r => Free (CallLet o V) r ∧ ((∀ x ∈ ps, Bare o x) → Bare o r))) ∧
    (∀ r p fs xs pol, Free (CallLet o V) r → (∀ x ∈ xs, Free (CallLet o V) x) → ∀ pre,
      NOk (CallLet o V) pre (andChain o n r p fs xs pol)
        (fun r' => Free (CallLet o V) r' ∧ ((∀ x ∈ xs, Bare o x) → Bare o r'))) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, Free (CallLet o V) x) → ∀ pre,
      NOk (CallLet o V) pre (recOr o n p fs ps pol)
        (fun r => Free (CallLet o V) r ∧ ((∀ x ∈ ps, Bare o x) → Bare o r))) ∧
    (∀ r p fs xs pol, Free (CallLet o V) r → (∀ x ∈ xs, Free (CallLet o V) x) → ∀ pre,
      NOk (CallLet o V) pre (orChain o n r p fs xs pol)
        (fun r' => Free (CallLet o V) r' ∧ ((∀ x ∈ xs, Bare o x) → Bare o r'))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gen_kit hO (kit_callLets hO hV hG hF)
    (fun m x v hm hv => .inr (hV.consts v (Classical.byContradiction fun hn => Free.not hm (.inr ⟨x, v, hv, hn⟩)))) n
  exact ⟨h1, fun p fs ms b pol hms hb pre =>
    nok_mono (h2 p fs ms b pol (fun m hm x v hv => ⟨(hms m hm x v hv).1, .inr (hV.consts v (hms m hm x v hv).2)⟩)
      hb pre) fun _ h => h.1, h3, h4, h5, h6⟩

/-- `gen_callLets` of `rec`, from any state: on an input whose let forms have no calls and whose let values are
of `V`, the result is so too, and so are the printed clauses that the run adds after those of the state. -/
theorem rec_adds_callLets {o : Ops} {V : SmtTerm → Prop} (hO : Hyp o) (hV : ValsOk o V) (hG : GuardKeepsV o V)
    (hF : FnCallsShaped o) (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool)
    (he : LetsCallFree o e) (hle : LetsV V e) :
    AddsK (CallLet o V) (rec o n p fs e pol) (fun r => LetsCallFree o r ∧ LetsV V r) :=
  adds_of_nok fun pre => nok_mono ((gen_callLets hO hV hG hF n).1 p fs e pol (callLet_iff.mpr ⟨he, hle⟩) pre)
    fun _ h => callLet_iff.mp h.1

theorem Printed.callLets {o : Ops} {V : SmtTerm → Prop} {gs : List (SmtTerm × SmtTerm × Tag)}
    (h : Printed (CallLet o V) gs) :
    ∀ q ∈ gs, hiddenTag q.2.2 = false → LetsCallFree o q.2.1 ∧ LetsV V q.2.1 :=
  fun q hq hh => callLet_iff.mp (h q hq hh)


/-! ## Tame sources

A tame source (`TameS`) may have lets whose values have calls, so it need not be `LetsCallFree` itself: `rec`
walks those lets (`recLets`). What it keeps whole has no calls (the simple terms, the terms without calls at the
floor, quantifiers) or no lets (the conditions of assumptions), so what it makes, and the printed clauses that
it adds, are `LetsCallFree` and `LetsOk`. The fresh symbols of a source are below the bound of the run
(`FreshBelow`): the symbol that a let binds is then new to its body (`letBound_rec_fresh`), so the body with the
mark replaced stays tame (`LetsTame.tameF_rt`, with `ReplHyp`). -/

section
variable {o : Ops} {st : Bool}

/-- The variables of a tame let that `recLets` has still to bind, and its body. -/
def TameLets (o : Ops) (st : Bool) (N : Nat) (ms : List SmtTerm) (b : SmtTerm) : Prop :=
  (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → TameS o st v ∧ NoShadow x b ∧
    (∀ s T, v = .UConst s T → Headless o v) ∧ FreshBelow o N v) ∧ TameS o st b ∧ FreshBelow o N b

/-- The variables of a let that `recLets` has still to bind, and its body, of `BadLet`-free terms. -/
def FreeLets (o : Ops) (ms : List SmtTerm) (b : SmtTerm) : Prop :=
  (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → Free (BadLet o) v ∧ (Bare o v ∨ ConstsBd o (Bare o) v)) ∧
    Free (BadLet o) b

theorem tame_assume {e c b : SmtTerm} (ht : TameS o st e) (hab : assumeOf e = some (c, b)) :
    TameS o st c ∧ TameS o st b := by
  unfold assumeOf at hab
  split at hab
  · next c' b' el =>
    cases hab
    have hx := ht.arg (a := .xor c (.Boolean false)) (by simp [argsOf]) (by simp [visited, argsOf])
    exact ⟨hx.arg (by simp [argsOf]) (by simp [visited, argsOf]), ht.arg (by simp [argsOf]) (by simp [visited, argsOf])⟩
  · cases hab

theorem tameLets_of_letOf (hO : Hyp o) {N : Nat} {e b : SmtTerm} {ms : List SmtTerm} (ht : TameS o st e)
    (hl : letOf e = some (ms, b)) (hfr : FreshBelow o N e) : TameLets o st N ms b := by
  obtain ⟨c, el, rfl, rfl⟩ := letOf_spec hl
  have hc : TameAt o st (decide (c ∈ visited (.xor c (.Boolean true)))) c :=
    (TameAt.arg ht (a := .xor c (.Boolean true)) (by simp [argsOf])).arg (by simp [argsOf])
  refine ⟨fun m hm x v hv => ?_, ht.arg (by simp [argsOf]) (by simp [visited, argsOf]), hfr.arg (by simp [argsOf])⟩
  obtain ⟨f', hf'⟩ := tame_letMarks hc hm
  have hsub := LetsPaths.letOf_sub hl hm
  obtain ⟨y, w, rfl⟩ := letVarOf_spec hv
  exact ⟨by simpa [visited, argsOf] using hf'.arg (a := v) (by simp [argsOf]), ht.noShadow hl _ hm x v hv,
    fun s T hs => hf'.valHeadless hO hv ⟨s, T, hs⟩, (hfr.sub hsub).arg (by simp [argsOf])⟩

theorem orC_not (l : SmtTerm) : orC [.not l] = .not l := by
  simp [orC, simpler, List.eraseDups_cons]

end

section
variable {o : Ops} {st : Bool} (hO : Hyp o) (hG : GuardKeepsLets o) (hF : FnCallsShaped o)
  (hR : LetsTame.ReplHyp o)
include hO hG hF hR

omit hG hF hR in
/-- The constants that `rec` makes of a value that can't be a constant (`mayConst`) are fresh, so `Bare`. -/
theorem constsBd_of_mayConst {v : SmtTerm} (hmc : mayConst v = false) : ConstsBd o (Bare o) v := by
  intro n p fs s w T h
  obtain ⟨j, pfx, U, -, -, h3⟩ := (rec_constOut hO.freshSort hO.freshInj
    (reselect_of_noQuotArg hO.noQuotArg) n).1 p fs v none s hmc w T h
  rw [← h3]; exact bare_fresh hO j pfx U

set_option maxHeartbeats 1000000 in
/-- The inputs of `rec`: terms whose let forms have no calls and whose let values are `Bare`, or tame ones. -/
theorem inKit_tame : InKit (kit_letsCallFree hO hG hF) (fun N e => Free (BadLet o) e ∨ (TameS o st e ∧ FreshBelow o N e))
    (fun N ms b => FreeLets o ms b ∨ TameLets o st N ms b) where
  ofX _ h := .inl h
  keep e h hn := h.elim id fun ht => badLet_of_noCall hn (TameS.letsOk hO ht.1 hn)
  special e h hs := h.elim id fun ht => by rw [TameS.special ht.1] at hs; cases hs
  mentionsSp e c b h _ hab hm := h.elim id fun ht => by rw [(TameS.assume ht.1 hab).2.1] at hm; cases hm
  assume e c b h _ hab _ := h.elim (fun hf => ⟨.inl (free_assumeOf hab hf).1, .inl (free_assumeOf hab hf).2⟩)
    fun ht => by
      obtain ⟨ht1, hfe⟩ := ht
      obtain ⟨hc1, hb1⟩ := tame_assume ht1 hab
      unfold assumeOf at hab
      split at hab
      · cases hab
        exact ⟨.inr ⟨hc1, (hfe.arg (a := .xor c (.Boolean false)) (by simp [argsOf])).arg (by simp [argsOf])⟩,
          .inr ⟨hb1, hfe.arg (by simp [argsOf])⟩⟩
      · cases hab
  lets e ms b h _ _ hl := h.elim
    (fun he => .inl ⟨fun m hm x v hv => ⟨free_letVarOf hv ((free_letOf hl he).1 m hm),
      .inl (Classical.byContradiction fun hn => Free.not ((free_letOf hl he).1 m hm) (.inr ⟨x, v, hv, hn⟩))⟩,
      (free_letOf hl he).2⟩)
    fun ht => .inr (tameLets_of_letOf hO ht.1 hl ht.2)
  arg e a h _ hna hno ha := h.elim (fun hf => .inl (hf.arg ha)) fun ht => .inr ⟨ht.1.arg ha (by
    rw [visited_eq (by cases e <;> simp_all [isAndB]) (by cases e <;> simp_all [isOrB])]; exact ha), ht.2.arg ha⟩
  andParts x y h _ := h.elim
    (fun he => ⟨.inr (free_andParts he), fun q hq => ⟨.inl (free_andParts he q hq),
      .inl (freeX_andC iteMarks_badLet fun z hz => (by simp at hz; rw [hz]; exact free_andParts he q hq))⟩⟩)
    fun ht => by
      have hq' : ∀ q ∈ andParts (.and x y), TameS o st q ∧ FreshBelow o _ q := fun q hq =>
        ⟨tame_andParts ht.1 hq, ht.2.sub (LetsPaths.andParts_sub hq)⟩
      exact ⟨.inl (TameS.and ht.1).1, fun q hq => ⟨.inr (hq' q hq), .inr ⟨(andC_tame hO (hq' q hq).1 ((TameS.and ht.1).2 q hq)).1,
        (andC_tame hO (hq' q hq).1 ((TameS.and ht.1).2 q hq)).2.2.1 _ (hq' q hq).2⟩⟩⟩
  orParts x y h _ := h.elim
    (fun he => ⟨.inr (free_orParts he), fun q hq => ⟨.inl (free_orParts he q hq),
      .inl (freeX_orC iteMarks_badLet fun z hz => (by simp at hz; rw [hz]; exact free_orParts he q hq))⟩⟩)
    fun ht => by
      have hq' : ∀ q ∈ orParts (.or x y), TameS o st q ∧ FreshBelow o _ q := fun q hq =>
        ⟨tame_orParts ht.1 hq, ht.2.sub (LetsPaths.orParts_sub hq)⟩
      exact ⟨.inl (TameS.or ht.1).1, fun q hq => ⟨.inr (hq' q hq), .inr ⟨(orC_tame hO (hq' q hq).1 ((TameS.or ht.1).2 q hq)).1,
        (orC_tame hO (hq' q hq).1 ((TameS.or ht.1).2 q hq)).2.2.1 _ (hq' q hq).2⟩⟩⟩
  imp l r h _ q hq := h.elim
    (fun he => by
      have hq' := freeX_pair (freeX_not iteMarks_badLet (he.arg (by simp [argsOf]))) (he.arg (by simp [argsOf])) q hq
      exact ⟨.inl hq', .inl (freeX_orC iteMarks_badLet fun z hz => by simp at hz; subst hz; exact hq')⟩)
    fun ht => by
      have hl : TameS o st l := ht.1.arg (by simp [argsOf]) (by simp [visited, argsOf])
      have hr : TameS o st r := ht.1.arg (by simp [argsOf]) (by simp [visited, argsOf])
      have hn : TameS o st (.not l) := tame_not hO hl fun h1 h2 => by
        obtain ⟨y, hy⟩ := TameAt.heads ht.1 l (by simp [argsOf]) h1 h2; cases hy
      have hfl : FreshBelow o _ (.not l) := (ht.2.arg (by simp [argsOf])).not
      have hfr : FreshBelow o _ r := ht.2.arg (by simp [argsOf])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨.inr ⟨hn, hfl⟩, by rw [orC_not]; exact .inr ⟨hn, hfl⟩⟩
      · exact ⟨.inr ⟨hr, hfr⟩, .inr ⟨(orC_tame hO hr (TameS.imp ht.1)).1, (orC_tame hO hr (TameS.imp ht.1)).2.2.1 _ hfr⟩⟩
  quant e hfa h _ := h.elim id fun ht => by
    obtain ⟨⟨vs, P⟩, hq⟩ := Option.isSome_iff_exists.mp hfa
    obtain ⟨rfl, hne⟩ := asForall_eq hq
    match vs, hne with
    | (y, U) :: vs, _ =>
      change Free _ (.not (.exists y U (existsOf vs (.not P))))
      change TameS o _ (.not (.exists y U (existsOf vs (.not P)))) ∧ _ at ht
      cases ht.1.arg (a := .exists y U (existsOf vs (.not P))) (by simp [argsOf]) (by simp [visited, argsOf]) with
      | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 =>
        have hb := hq (existsOf vs (.not P)) (by simp [bodiesOf])
        have hnc : NoCall o (existsOf vs (.not P)) := noCall_of_free (free_weakenP (fun _ h => .inl h) hb)
        have hlo : LetsOk o (existsOf vs (.not P)) := free_weakenP (fun _ ⟨_, _, h, _⟩ => .inr (.inl (by simp [h]))) hb
        have hex : Free _ (.exists y U (existsOf vs (.not P))) := ⟨iteMarks_badLet.not_of fun _ _ _ h => (by cases h),
          fun a ha => (by simp [argsOf] at ha), fun b' hb' => by
            simp only [bodiesOf, List.mem_singleton] at hb'; subst hb'
            exact badLet_of_noCall hnc hlo⟩
        refine ⟨iteMarks_badLet.not_of fun _ _ _ h => (by cases h), fun a ha => ?_,
          fun b' hb' => by simp [bodiesOf] at hb'⟩
        simp only [argsOf, List.mem_singleton] at ha; subst ha; exact hex
  lNil b h := h.elim (fun h => .inl h.2) fun h => .inr h.2
  lSkip m ms b h _ := h.elim (fun h => .inl ⟨fun m' hm' => h.1 m' (by simp [hm']), h.2⟩)
    fun h => .inr ⟨fun m' hm' => h.1 m' (by simp [hm']), h.2⟩
  lVal m ms b x v h hv := h.elim (fun h => ⟨.inl (h.1 m (by simp) x v hv).1, (h.1 m (by simp) x v hv).2.imp id (·.from _)⟩)
    fun h => by
      obtain ⟨hv', -, hhd, hfv⟩ := h.1 m (by simp) x v hv
      refine ⟨.inr ⟨hv', hfv⟩, .inr fun n p fs st hN s T hr => ?_⟩
      have hq := ((rec_argConsts qh_mono hO.freshSort (qh_fresh hO) hO.freshInj hO.noLift hO.noQuotArg n).1
        p fs v none _ (hv'.oq hO hhd hfv) st hN).2
      rw [hr] at hq
      replace hq := hq _ ArgC.here
      exact ⟨fun h' => h' hq.1, fun a ha => by simp [argsOf] at ha, fun b hb => by simp [bodiesOf] at hb⟩
  lStep m ms b x v n p fs st h hv hN hU hB := h.elim
    (fun h => .inl ⟨fun m' hm' => h.1 m' (by simp [hm']),
      (kit_letsCallFree hO hG hF).replace _ _ ((kit_letsCallFree hO hG hF).markA m x v hv) hU hB _ h.2⟩)
    fun h => by
      obtain ⟨hv', -, hhd, hfv⟩ := h.1 m (by simp) x v hv
      obtain ⟨⟨w, U, hwe⟩, hbare, hfbd, hNN⟩ := letBound_rec_bd hO (p := p) (fs := fs) (n := n) hN (hv'.oq hO hhd hfv)
      have hmi : ∃ c x y, m = .ite c x y := LetsTame.ite_of_letVarOf (by simp [hv])
      have hmv : (letVarOf m).isSome = true := by simp [hv]
      have hU' : ∃ s T, (SmtTerm.UConst w U) = .UConst s T := ⟨w, U, rfl⟩
      rw [hwe] at hbare hfbd ⊢
      refine .inr ⟨fun m' hm' x' v' hv' => ?_, LetsTame.tameF_rtC hO hR hmv hbare h.2.1 1000,
        (h.2.2.mono hNN).rtC hfbd⟩
      obtain ⟨a1, a2, a3, a4⟩ := h.1 m' (by simp [hm']) x' v' hv'
      exact ⟨a1, LetsTame.noShadow_rt hmi hU' a2 1000, a3, a4.mono hNN⟩
  lFloor ms b h hc := h.elim (fun h => h.2)
    fun h => badLet_of_noCall (noCall_of_callFree hc) (TameS.letsOk hO h.2.1 (noCall_of_callFree hc))

/-- **The let forms that the generator makes from a tame source have no calls**: on a tame source (or one whose let
forms have no calls and whose let values are `Bare`), what `rec` makes is `LetsCallFree` and `LetsOk`, and so are
the bodies of the printed clauses that it adds after those of `pre`. -/
theorem rec_tame_letsCallFree (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool)
    (pre : Pre) (he : Free (BadLet o) e ∨ (TameS o st e ∧ FreshBelow o pre.2 e)) :
    NOk (BadLet o) pre (rec o n p fs e pol) (fun r => LetsCallFree o r ∧ LetsOk o r) :=
  nok_mono ((gen_kitIn hO (kit_letsCallFree hO hG hF) (inKit_tame hO hG hF hR) n).1 _ p fs e pol he pre rfl)
    fun _ h => badLet_iff.mp h.1

/-- `rec_tame_letsCallFree` from a state whose next fresh symbol is above those of the source: the result, and
the printed clauses that the run adds after those of the state (`Printed.letsCallFree`), are `LetsCallFree` and
`LetsOk`. -/
theorem rec_adds_tame (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool)
    (he : TameS o st e) (s : St) (hfr : FreshBelow o s.next e) :
    (LetsCallFree o (rec o n p fs e pol s).1 ∧ LetsOk o (rec o n p fs e pol s).1) ∧
      s.clauses.guarded <+: (rec o n p fs e pol s).2.clauses.guarded ∧
      Printed (BadLet o) ((rec o n p fs e pol s).2.clauses.guarded.drop s.clauses.guarded.length) := by
  obtain ⟨hq, ⟨new, h1, h2⟩, -⟩ := rec_tame_letsCallFree hO hG hF hR n p fs e pol (s.clauses.guarded, s.next)
    (.inr ⟨he, hfr⟩) s ⟨⟨[], by simp, Printed.nil⟩, le_refl _⟩
  refine ⟨hq, ⟨new, h1.symm⟩, ?_⟩
  rw [h1, List.drop_left]
  exact h2
end

end Inox.Rules.Coverage.Gen
