/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMergeLoop
public import Inox.Rules.Coverage.GeneratorRuns

@[expose] public section

/-!
# The runs of a merged block, the calls, and the replaced terms

- The block of a merged pair of calls is a run that stores meanings only of symbols made fresh in it and
  defines no constant (`rk_pairBlock`).

- The calls that `fnCalls` and `callsOf` find are subterms of the clauses (`mem_fnCalls`, `mem_callsOf`).
- What replacing a call by a symbol does to the symbols that a term mentions and to the symbol that a clause
  defines (`occurs_replaceT`, `replaceT_of_occursT`, `defName_replaceT`, `replaceT_eq_form`), and the clauses of
  the branches with a call replaced (`mem_replaceCall`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

/-! ## A merged block is a run -/

/-- **The block of a merged pair of calls is a run** that stores meanings only of symbols made fresh in it
(the merged blocker, the arguments and the call) and defines no constant, as the disjunction of its paths
is none. -/
theorem rk_pairBlock {o : Ops} {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ {I D : SmtTerm → Prop} {L : Nat} q a, RK o I D L (r q a) (fun _ => True))
    {cond tc ec : SmtTerm} {mb : List (List SmtTerm × SmtTerm)} {bl : List SmtTerm}
    (hne : ∀ c T, orC bl ≠ .UConst c T) :
    RK o (fun _ => False) (fun _ => False) 0 (G.pairBlock o r cond mb tc ec bl) (fun _ => True) := by
  unfold G.pairBlock
  refine rk_fresh_bind fun n _ => ?_
  refine rk_mergedBlocker_bind hne fun I' D' L' hI _ _ bm mb' => ?_
  dsimp only
  refine rk_bind (rk_mapM fun _ _ => rk_mergedArg hr) fun args _ => ?_
  exact rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ =>
    rk_bind (rk_meaning _ (hI _ (.inr ⟨by decide, rfl⟩))) fun _ _ => rk_pure trivial

/-! ## Calls -/

variable {X : Ctx}

theorem SubT.trans {u v t : SmtTerm} (h1 : SubT u v) (h2 : SubT v t) : SubT u t := by
  induction h2 with
  | refl => exact h1
  | arg ha _ ih => exact .arg ha ih

theorem subT_spineOf_args {t a : SmtTerm} (h : a ∈ (spineOf t).2) : SubT a t := by
  by_cases hx : ∃ f x, t = .Apply f x
  · obtain ⟨f, x, rfl⟩ := hx
    rw [spineOf_apply] at h
    rcases List.mem_append.mp h with h | h
    · exact .arg (by simp [argsOf]) (subT_spineOf_args h)
    · simp only [List.mem_singleton] at h
      subst h
      exact .arg (by simp [argsOf]) .refl
  · rw [spineOf_of_not_apply fun f x e => hx ⟨f, x, e⟩] at h
    simp at h
termination_by sizeOf t

theorem subT_spineOf_head (t : SmtTerm) : SubT (spineOf t).1 t := by
  by_cases hx : ∃ f x, t = .Apply f x
  · obtain ⟨f, x, rfl⟩ := hx
    rw [spineOf_apply]
    exact .arg (by simp [argsOf]) (subT_spineOf_head f)
  · rw [spineOf_of_not_apply fun f x e => hx ⟨f, x, e⟩]
    exact .refl
termination_by sizeOf t

/-- **The calls of a term are subterms of it.** -/
theorem mem_fnCalls {o : Ops} : ∀ {n : Nat} {t u : SmtTerm}, u ∈ fnCalls o n t → SubT u t ∧ o.fnCall u = true
  | 0, _, _, h => by simp [fnCalls] at h
  | n + 1, t, u, h => by
    unfold fnCalls at h
    by_cases hc : o.fnCall t = true
    · simp only [hc, ↓reduceIte, List.mem_cons, List.mem_flatMap] at h
      rcases h with rfl | ⟨a, ha, hu⟩
      · exact ⟨.refl, hc⟩
      · obtain ⟨h1, h2⟩ := mem_fnCalls hu
        exact ⟨h1.trans (subT_spineOf_args ha), h2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at h
      obtain ⟨a, ha, hu⟩ := h
      obtain ⟨h1, h2⟩ := mem_fnCalls hu
      exact ⟨.arg ha h1, h2⟩

/-- **The calls of the clauses are calls of their printed clauses.** -/
theorem mem_callsOf {o : Ops} {gs : List (SmtTerm × SmtTerm × Tag)} {y : SmtTerm × List SmtTerm}
    (h : y ∈ callsOf o gs) : ∃ x ∈ gs, hiddenTag x.2.2 = false ∧ y.1 ∈ fnCalls o 1000 x.2.1 := by
  unfold callsOf at h
  dsimp only at h
  obtain ⟨fi, hfi, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hfi)
  obtain ⟨x, hx, hqx⟩ := List.mem_flatMap.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqx
  obtain ⟨hx, hh⟩ := List.mem_filter.mp hx
  exact ⟨x, hx, by simpa using hh, hc⟩

/-! ## Replaced terms -/

private theorem withArgsOf_args (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

/-- **A replaced term mentions only what the term does, and the symbol.** -/
theorem occurs_replaceT {a : SmtTerm} {w : native_String} {T : SmtType} {d : native_String} :
    ∀ {n : Nat} {t : SmtTerm}, Occurs d (replaceT a (.UConst w T) n t) → Occurs d t ∨ d = w
  | 0, _, h => .inl h
  | n + 1, t, h => by
    rw [replaceT_succ] at h
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at h
      exact .inr (occurs_uconst h)
    · simp only [hta, ↓reduceIte] at h
      have hl : ((argsOf t).map (replaceT a (.UConst w T) n)).length = (argsOf t).length := by simp
      by_cases h0 : argsOf t = []
      · rw [withArgsOf_of_nil _ _ h0] at h
        exact .inl h
      · have h0' : argsOf (withArgsOf t ((argsOf t).map (replaceT a (.UConst w T) n))) ≠ [] := by
          rw [argsOf_withArgsOf _ _ hl]; simpa using h0
        unfold Occurs at h
        rw [mentionsName_eq_any h0', argsOf_withArgsOf _ _ hl, List.any_map] at h
        obtain ⟨s, hs, hm⟩ := List.any_eq_true.1 h
        rcases occurs_replaceT (n := n) (t := s) hm with ho | ho
        · exact .inl (mentionsName_of_arg hs ho)
        · exact .inr ho

/-- **Where the call doesn't occur, nothing is replaced.** -/
theorem replaceT_of_occursT {a b : SmtTerm} : ∀ {n : Nat} {t : SmtTerm}, occursT a n t = false → replaceT a b n t = t
  | 0, _, _ => rfl
  | n + 1, t, h => by
    rw [occursT_succ, Bool.or_eq_false_iff] at h
    rw [replaceT_succ]
    have hta : ¬ t = a := fun e => by rw [e] at h; simp at h
    simp only [hta, ↓reduceIte]
    have : (argsOf t).map (replaceT a b n) = argsOf t := by
      conv => rhs; rw [← List.map_id (argsOf t)]
      refine List.map_congr_left fun s hs => replaceT_of_occursT ?_
      have := h.2
      rw [List.any_eq_false] at this
      simpa using this s hs
    rw [this, withArgsOf_args]

theorem defName_of_not_eq {t : SmtTerm} (h : ∀ x y, t ≠ .eq x y) : defName t = none := by
  unfold defName; split
  · next c T rhs => exact absurd rfl (h _ rhs)
  · rfl

/-- A constant other than the call stays as it is. -/
theorem replaceT_uconst {a b : SmtTerm} {c : native_String} {T : SmtType} (hc : a ≠ .UConst c T) :
    ∀ n, replaceT a b n (.UConst c T) = .UConst c T
  | 0 => rfl
  | n + 1 => by
    rw [replaceT_succ]
    have : ¬ SmtTerm.UConst c T = a := fun e => hc e.symm
    simp only [this, ↓reduceIte]
    rfl

/-- **Replacing a call keeps the symbol that a clause defines**, where the call is no left side of the
clause (the call, and what replaces it, are no equations). -/
theorem defName_replaceT {a b : SmtTerm} (ha : ∀ x y, a ≠ .eq x y) (hb : ∀ x y, b ≠ .eq x y) :
    ∀ (n : Nat) {t : SmtTerm}, (∀ l rhs, t = .eq l rhs → l ≠ a) →
      defName (replaceT a b n t) = defName t
  | 0, _, _ => rfl
  | n + 1, t, ht => by
    rw [replaceT_succ]
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte]
      rw [defName_of_not_eq hb, defName_of_not_eq ha]
    · simp only [hta, ↓reduceIte]
      cases t
      case eq l r =>
        have hla : l ≠ a := ht l r rfl
        show defName (.eq (replaceT a b n l) (replaceT a b n r)) = defName (.eq l r)
        cases n with
        | zero => rfl
        | succ m =>
          rw [replaceT_succ]
          simp only [hla, ↓reduceIte]
          by_cases h0 : argsOf l = []
          · rw [h0, List.map_nil, withArgsOf_of_nil _ _ h0]
            cases l <;> rfl
          · cases l
            all_goals rfl
      all_goals rfl

/-- **Replacing a call keeps a definition a definition of the same symbol.** -/
theorem replaceT_eq_form {a b : SmtTerm} (ha : ∀ x y, a ≠ .eq x y) (n : Nat) {t : SmtTerm} {c : native_String}
    {T : SmtType} {rhs : SmtTerm} (ht : t = .eq (.UConst c T) rhs) (hc : a ≠ .UConst c T) :
    ∃ rhs', replaceT a b n t = .eq (.UConst c T) rhs' := by
  subst ht
  cases n with
  | zero => exact ⟨rhs, rfl⟩
  | succ m =>
    rw [replaceT_succ]
    have hta : ¬ SmtTerm.eq (.UConst c T) rhs = a := fun e => ha _ _ e.symm
    simp only [hta, ↓reduceIte]
    exact ⟨replaceT a b m rhs, by
      show SmtTerm.eq (replaceT a b m (.UConst c T)) (replaceT a b m rhs) = _
      rw [replaceT_uconst hc]⟩

/-- **The clauses of a branch with a call replaced**: each as it was where hidden, with the call replaced
otherwise. -/
theorem mem_replaceCall {c v : SmtTerm} {gs : List (SmtTerm × SmtTerm × Tag)} :
    List.Forall₂ (fun x y => y = if hiddenTag x.2.2 then x else (x.1, replaceT c v 1000 x.2.1, x.2.2))
      gs (replaceCall c v gs) := by
  induction gs with
  | nil => exact .nil
  | cons x gs ih => exact .cons rfl ih

end Inox.Rules.Coverage.Gen
