/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorPaths
public import Inox.RuleSteps

@[expose] public section

/-!
# The cone check and the replacement of a merged call

Two facts that the merge of the calls of both branches (`mergeCalls`) relies on:

- `coneOk_spec`: where `coneOk` holds, there is a set of symbols, the cone, that contains the symbols of
  the branches that the terms read, that is closed under what the definitions of its symbols read, and
  none of whose defining clauses has a call still to merge.
- `occursT_replaceT` and `occursT_of_mentions_replaceT`: replacing a merged call by a fresh symbol brings
  no call still to merge into a clause, and the fresh symbol appears only where the call was.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-! ## The cone -/

/-- Whether a term that `reads` gives for `d` mentions `e`. -/
private theorem contains_addNames_empty (e : native_String) (t : SmtTerm) :
    (addNames {} t).contains e = mentionsName e t := by
  rw [contains_addNames]; simp

/-- What `cone` computes: a set that contains the symbols seen and those of the front, that is in `U`
where these are, and that is closed under `reads` (within `U`) where the symbols seen read, within `U`,
only symbols seen or in the front. -/
theorem cone_spec {U : List native_String} {reads : native_String → List SmtTerm} :
    ∀ {n : Nat} {fr seen C : List native_String}, cone U reads n fr seen = some C →
      (∀ x ∈ fr, x ∈ C) ∧ (∀ x ∈ seen, x ∈ C) ∧
      ((∀ x ∈ fr, x ∈ U) → (∀ x ∈ seen, x ∈ U) → ∀ x ∈ C, x ∈ U) ∧
      ((∀ d ∈ seen, ∀ t ∈ reads d, ∀ e ∈ U, mentionsName e t = true → e ∈ seen ∨ e ∈ fr) →
        ∀ d ∈ C, ∀ t ∈ reads d, ∀ e ∈ U, mentionsName e t = true → e ∈ C)
  | 0, _, _, _, h => by simp [cone] at h
  | n + 1, [], seen, C, h => by
    simp only [cone, Option.some.injEq] at h
    subst h
    refine ⟨by simp, fun _ h => h, fun _ h => h, fun hc d hd t ht e he hm => ?_⟩
    simpa using hc d hd t ht e he hm
  | n + 1, d :: fr, seen, C, h => by
    simp only [cone] at h
    split at h
    · rename_i hs
      have hs : d ∈ seen := by simpa using hs
      obtain ⟨h1, h2, h3, h4⟩ := cone_spec h
      refine ⟨fun x hx => ?_, h2, fun hu hs' => h3 (fun x hx => hu x (by simp [hx])) hs',
        fun hc => h4 fun d' hd' t ht e he hm => ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h2 _ hs
        · exact h1 x hx
      · rcases hc d' hd' t ht e he hm with h | h
        · exact .inl h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inl hs
          · exact .inr h
    · obtain ⟨h1, h2, h3, h4⟩ := cone_spec h
      refine ⟨fun x hx => ?_, fun x hx => h2 x (by simp [hx]), fun hu hs' => h3 ?_ ?_,
        fun hc => h4 fun d' hd' t ht e he hm => ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h2 _ (by simp)
        · exact h1 x (by simp [hx])
      · intro x hx
        simp only [List.mem_append, List.mem_filter] at hx
        rcases hx with hx | hx
        · exact hu x (by simp [hx])
        · exact hx.1
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hu _ (by simp)
        · exact hs' x hx
      · simp only [List.mem_cons] at hd'
        rcases hd' with rfl | hd'
        · refine .inr (List.mem_append_right _ (List.mem_filter.2 ⟨he, ?_⟩))
          exact List.any_eq_true.2 ⟨t, ht, by rw [contains_addNames_empty]; exact hm⟩
        · rcases hc d' hd' t ht e he hm with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · simp only [List.mem_cons] at h
            rcases h with rfl | h
            · exact .inl (by simp)
            · exact .inr (List.mem_append_left _ h)

/-- **What `coneOk` gives**: a cone of symbols of the branches that contains those that the terms read,
that is closed under what the definitions of its symbols read, and whose defining clauses have no call
still to merge. -/
theorem coneOk_spec {gs : List (SmtTerm × SmtTerm × Tag)} {ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)}
    {ms : List (SmtTerm × SmtTerm)} {pend ts : List SmtTerm} (h : coneOk gs ps ms pend ts = true) :
    ∃ C : List native_String,
      (∀ d ∈ definedBy gs ps ms, (∃ t ∈ ts, mentionsName d t = true) → d ∈ C) ∧
      (∀ d ∈ C, d ∈ definedBy gs ps ms) ∧
      (∀ d ∈ C, ∀ t ∈ readsOf gs ps ms d, ∀ e ∈ definedBy gs ps ms, mentionsName e t = true → e ∈ C) ∧
      (∀ d ∈ C, ∀ x ∈ gs, defName x.2.1 = some d → ∀ p ∈ pend, occursT p 1000 x.2.1 = false) := by
  dsimp only [coneOk] at h
  split at h
  · cases h
  rename_i C hC
  obtain ⟨h1, _, h3, h4⟩ := cone_spec hC
  refine ⟨C, fun d hd ⟨t, ht, hm⟩ => h1 d ?_, h3 (fun x hx => (List.mem_filter.1 hx).1) (by simp),
    h4 (by simp), fun d hd x hx hdx p hp => ?_⟩
  · exact List.mem_filter.2 ⟨hd, List.any_eq_true.2 ⟨t, ht, by rw [contains_addNames_empty]; exact hm⟩⟩
  · have := List.all_eq_true.1 h d hd
    have := List.all_eq_true.1 this x (List.mem_filter.2 ⟨hx, by simp [hdx]⟩)
    simpa using List.all_eq_true.1 this p hp

/-! ## The meanings of the merged calls that the checker defines -/

/-- The meanings that the checker defines of the merge of calls are meanings of the clauses. -/
theorem mem_meanings_of_mergedMeanings {c : Clauses} {x : SmtTerm × SmtTerm} (h : x ∈ mergedMeanings c) :
    x ∈ c.meanings := by
  dsimp only [mergedMeanings] at h
  split at h
  · cases h
  · exact (List.mem_filter.1 h).1

/-- **The meanings that the checker defines are closed under what they read**: the meaning of a symbol that
one of them mentions is one of them too. So a chain of meanings from a merged symbol stays among them. -/
theorem mergedMeanings_closed {c : Clauses} {l m : SmtTerm} (h : (l, m) ∈ mergedMeanings c)
    {d : native_String} (hm : mentionsName d m = true) {T : SmtType} {m' : SmtTerm}
    (h' : (.UConst d T, m') ∈ c.meanings) : (.UConst d T, m') ∈ mergedMeanings c := by
  dsimp only [mergedMeanings] at h ⊢
  split at h
  · cases h
  rename_i C hC
  obtain ⟨hl, hlC⟩ := List.mem_filter.1 h
  refine List.mem_filter.2 ⟨h', ?_⟩
  obtain ⟨d0, hd0⟩ : ∃ d0, constName l = some d0 := by
    revert hlC; cases constName l <;> simp
  rw [hd0] at hlC
  have hd0C : d0 ∈ C := by simpa using hlC
  have hcl := (cone_spec hC).2.2.2 (by simp) d0 hd0C m
    (List.mem_map.2 ⟨(l, m), List.mem_filter.2 ⟨hl, by simp [hd0]⟩, rfl⟩) d
    (List.mem_filterMap.2 ⟨_, h', rfl⟩) hm
  simpa [constName] using hcl

/-- `mergedMeanings_closed`, for a left side named `d`. -/
theorem mergedMeanings_closed' {c : Clauses} {l m : SmtTerm} (h : (l, m) ∈ mergedMeanings c)
    {d : native_String} (hm : mentionsName d m = true) {d' m' : SmtTerm} (hd : constName d' = some d)
    (h' : (d', m') ∈ c.meanings) : (d', m') ∈ mergedMeanings c := by
  cases d' <;> simp only [constName, reduceCtorEq, Option.some.injEq] at hd
  subst hd
  exact mergedMeanings_closed h hm h'

/-- `cone` has fuel enough where it exceeds the front, and the symbols of `U` it may still add, each with
as many symbols of `U` as it may read. -/
theorem cone_isSome {U : List native_String} {reads : native_String → List SmtTerm} :
    ∀ {n : Nat} {fr seen : List native_String}, (∀ x ∈ fr, x ∈ U) →
      fr.length + U.length * (U.filter fun x => !seen.contains x).length < n →
      (cone U reads n fr seen).isSome
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, [], seen, _, _ => by simp [cone]
  | n + 1, d :: fr, seen, hU, h => by
    simp only [cone]
    split
    · exact cone_isSome (fun x hx => hU x (by simp [hx])) (by simp only [List.length_cons] at h; omega)
    · rename_i hs
      refine cone_isSome (fun x hx => ?_) ?_
      · simp only [List.mem_append, List.mem_filter] at hx
        rcases hx with hx | hx
        · exact hU x (by simp [hx])
        · exact hx.1
      · have hlt : (U.filter fun x => !(d :: seen).contains x).length <
            (U.filter fun x => !seen.contains x).length := by
          have he : (U.filter fun x => !(d :: seen).contains x) =
              (U.filter fun x => !seen.contains x).filter fun x => !(x == d) := by
            rw [List.filter_filter]; congr 1; funext x
            simp only [List.contains_cons, Bool.not_or]
          rw [he]
          exact List.length_filter_lt_length_iff_exists.2
            ⟨d, List.mem_filter.2 ⟨hU d (by simp), by simpa using hs⟩, by simp⟩
        have hf : (U.filter fun e => (reads d).any (addNames {} · |>.contains e)).length ≤ U.length :=
          List.length_filter_le _ _
        simp only [List.length_append, List.length_cons] at h ⊢
        have := Nat.mul_le_mul_left U.length (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at this
        omega

/-- The meaning of a merged symbol is one that the checker defines. -/
theorem mem_mergedMeanings {c : Clauses} {d : native_String} {T : SmtType} {m : SmtTerm}
    (h : (.UConst d T, m) ∈ c.meanings) (hd : d ∈ mergedSymbols c) : (.UConst d T, m) ∈ mergedMeanings c := by
  have hU : (c.meanings.filterMap (constName ·.1)).length ≤ c.meanings.length := List.length_filterMap_le _ _
  have hF : ((c.meanings.filterMap (constName ·.1)).filter fun x => !([] : List native_String).contains x).length
      ≤ c.meanings.length := (List.length_filter_le _ _).trans hU
  have hS := cone_isSome (reads := fun d => (c.meanings.filter (constName ·.1 == some d)).map (·.2))
    (n := c.meanings.length * (c.meanings.length + 1) + 1) (seen := [])
    (fr := (c.meanings.filterMap (constName ·.1)).filter (mergedSymbols c).contains)
    (fun x hx => (List.mem_filter.1 hx).1) (by
      have h1 := List.length_filter_le ((mergedSymbols c).contains) (c.meanings.filterMap (constName ·.1))
      have h2 := Nat.mul_le_mul hU hF
      rw [Nat.mul_succ]; omega)
  dsimp only [mergedMeanings]
  split
  · rename_i hn; rw [hn] at hS; cases hS
  rename_i C hC
  refine List.mem_filter.2 ⟨h, ?_⟩
  have := (cone_spec hC).1 d (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨_, h, rfl⟩, by simpa using hd⟩)
  simpa [constName] using this

/-! ## Replacing a call by a fresh symbol -/

theorem withArgsOf_withArgsOf (t : SmtTerm) (as bs : List SmtTerm) :
    withArgsOf (withArgsOf t as) bs = withArgsOf t bs := by
  cases t <;> rfl

private theorem withArgsOf_argsOf_self (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

/-- A term with arguments mentions what its arguments mention. -/
theorem mentionsName_eq_any {d : native_String} {t : SmtTerm} (h : argsOf t ≠ []) :
    mentionsName d t = (argsOf t).any (mentionsName d) := by
  cases t <;> simp_all [argsOf, mentionsName, Bool.or_assoc]

theorem mentionsName_of_arg {d : native_String} {t s : SmtTerm} (hs : s ∈ argsOf t)
    (h : mentionsName d s = true) : mentionsName d t = true := by
  rw [mentionsName_eq_any (List.ne_nil_of_mem hs)]
  exact List.any_eq_true.2 ⟨s, hs, h⟩

theorem replaceT_succ (a b : SmtTerm) (n : Nat) (t : SmtTerm) :
    replaceT a b (n + 1) t = if t = a then b else withArgsOf t ((argsOf t).map (replaceT a b n)) := by
  simp only [replaceT, run_mapArgsM_pure]

theorem occursT_succ (a : SmtTerm) (n : Nat) (t : SmtTerm) :
    occursT a (n + 1) t = (t == a || (argsOf t).any (occursT a n)) := by
  simp only [occursT]

private theorem ite_t {α : Type} {c : Prop} [Decidable c] {x y : α} (h : c) : (if c then x else y) = x := by
  simp [h]
private theorem ite_f {α : Type} {c : Prop} [Decidable c] {x y : α} (h : ¬ c) : (if c then x else y) = y := by
  simp [h]

section
variable {a : SmtTerm} {w : native_String} {T : SmtType}

/-- Where the result of a replacement doesn't mention the fresh symbol, nothing was replaced. -/
theorem replaceT_eq_self_of_not_mentions :
    ∀ {k : Nat} {t : SmtTerm}, mentionsName w (replaceT a (.UConst w T) k t) = false →
      replaceT a (.UConst w T) k t = t
  | 0, _, _ => rfl
  | k + 1, t, h => by
    rw [replaceT_succ] at h ⊢
    split
    · rename_i hta; rw [ite_t hta] at h; simp [mentionsName] at h
    · rename_i hta
      rw [ite_f hta] at h
      have hl : ((argsOf t).map (replaceT a (.UConst w T) k)).length = (argsOf t).length := by simp
      have : (argsOf t).map (replaceT a (.UConst w T) k) = argsOf t := by
        conv => rhs; rw [← List.map_id (argsOf t)]
        refine List.map_congr_left fun s hs => replaceT_eq_self_of_not_mentions ?_
        cases hm : mentionsName w (replaceT a (.UConst w T) k s)
        · rfl
        · have := mentionsName_of_arg (t := withArgsOf t ((argsOf t).map (replaceT a (.UConst w T) k)))
            (by rw [argsOf_withArgsOf _ _ hl]; exact List.mem_map_of_mem hs) hm
          rw [h] at this; cases this
      rw [this, withArgsOf_argsOf_self]

private theorem eq_of_map_eq {f g : SmtTerm → SmtTerm} :
    ∀ {l1 l2 : List SmtTerm}, (∀ x ∈ l1, ∀ y ∈ l2, f x = g y → x = y) → l1.map f = l2.map g → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: l1, y :: l2, hi, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hi x (by simp) y (by simp) h.1,
      eq_of_map_eq (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy])) h.2]

/-- **Replacing by a fresh symbol is injective**, at any depths, on the terms that don't mention it. -/
theorem replaceT_inj :
    ∀ {m k : Nat} {s t : SmtTerm}, mentionsName w s = false → mentionsName w t = false →
      replaceT a (.UConst w T) m s = replaceT a (.UConst w T) k t → s = t
  | 0, k, s, t, hs, _, h => by
    rw [show replaceT a (.UConst w T) 0 s = s from rfl] at h
    subst h
    exact replaceT_eq_self_of_not_mentions hs
  | m + 1, 0, s, t, _, ht, h => by
    rw [show replaceT a (.UConst w T) 0 t = t from rfl] at h
    subst h
    exact (replaceT_eq_self_of_not_mentions ht).symm
  | m + 1, k + 1, s, t, hs, ht, h => by
    rw [replaceT_succ, replaceT_succ] at h
    by_cases hsa : s = a <;> by_cases hta : t = a
    · rw [hsa, hta]
    · rw [ite_t hsa, ite_f hta] at h
      have := withArgsOf_uconst _ _ h.symm
      subst this; simp [mentionsName] at ht
    · rw [ite_f hsa, ite_t hta] at h
      have := withArgsOf_uconst _ _ h
      subst this; simp [mentionsName] at hs
    · rw [ite_f hsa, ite_f hta] at h
      have hla : ((argsOf s).map (replaceT a (.UConst w T) m)).length = (argsOf s).length := by simp
      have hlb : ((argsOf t).map (replaceT a (.UConst w T) k)).length = (argsOf t).length := by simp
      have hargs : argsOf s = argsOf t := by
        have := congrArg argsOf h
        rw [argsOf_withArgsOf _ _ hla, argsOf_withArgsOf _ _ hlb] at this
        refine eq_of_map_eq (fun x hx y hy hxy => replaceT_inj ?_ ?_ hxy) this
        · cases hm : mentionsName w x
          · rfl
          · rw [mentionsName_of_arg hx hm] at hs; cases hs
        · cases hm : mentionsName w y
          · rfl
          · rw [mentionsName_of_arg hy hm] at ht; cases ht
      calc s = withArgsOf s (argsOf s) := (withArgsOf_argsOf_self s).symm
        _ = withArgsOf (withArgsOf s ((argsOf s).map (replaceT a (.UConst w T) m))) (argsOf s) := by
          rw [withArgsOf_withArgsOf]
        _ = withArgsOf (withArgsOf t ((argsOf t).map (replaceT a (.UConst w T) k))) (argsOf t) := by
          rw [h, hargs]
        _ = t := by rw [withArgsOf_withArgsOf, withArgsOf_argsOf_self]

/-- **Replacing a call by a fresh symbol brings no call in**: where the replaced form of a call `A`
occurs in the replaced form of `x`, `A` occurs in `x`. -/
theorem occursT_replaceT {A x : SmtTerm} {n : Nat}
    (hA : mentionsName w A = false) (hx : mentionsName w x = false) (ha : mentionsName w a = false)
    (h : occursT (replaceT a (.UConst w T) 1000 A) n (replaceT a (.UConst w T) n x) = true) :
    occursT A n x = true := by
  induction n generalizing x with
  | zero => simp [occursT] at h
  | succ n ih =>
    rw [occursT_succ]
    rw [replaceT_succ a _ n x] at h
    by_cases hxa : x = a
    · rw [ite_t hxa, occursT_succ] at h
      simp only [argsOf, List.any_nil, Bool.or_false, beq_iff_eq] at h
      have hr : replaceT a (.UConst w T) 1 a = .UConst w T := by simp [replaceT]
      have := replaceT_inj (m := 1) (k := 1000) ha hA (hr.trans h)
      simp [hxa, this]
    · rw [ite_f hxa, occursT_succ] at h
      have hl : ((argsOf x).map (replaceT a (.UConst w T) n)).length = (argsOf x).length := by simp
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h ⊢
      rcases h with h | ⟨s', hs', hos⟩
      · exact .inl (replaceT_inj (m := n + 1) (k := 1000) hx hA (by rw [replaceT_succ, ite_f hxa]; exact h))
      · rw [argsOf_withArgsOf _ _ hl, List.mem_map] at hs'
        obtain ⟨s, hs, rfl⟩ := hs'
        refine .inr ⟨s, hs, ih ?_ hos⟩
        cases hm : mentionsName w s
        · rfl
        · rw [mentionsName_of_arg hs hm] at hx; cases hx

/-- **The fresh symbol appears only where the call was**: where the replaced form of `x` mentions the
fresh symbol, which `x` doesn't, the call occurs in `x`. -/
theorem occursT_of_mentions_replaceT {x : SmtTerm} {n : Nat}
    (hx : mentionsName w x = false) (h : mentionsName w (replaceT a (.UConst w T) n x) = true) :
    occursT a n x = true := by
  induction n generalizing x with
  | zero => simp only [replaceT] at h; rw [hx] at h; cases h
  | succ n ih =>
    rw [occursT_succ]
    rw [replaceT_succ] at h
    by_cases hxa : x = a
    · simp [hxa]
    · rw [ite_f hxa] at h
      have hl : ((argsOf x).map (replaceT a (.UConst w T) n)).length = (argsOf x).length := by simp
      have h0 : argsOf (withArgsOf x ((argsOf x).map (replaceT a (.UConst w T) n))) ≠ [] := by
        intro h0
        rw [argsOf_withArgsOf _ _ hl, List.map_eq_nil_iff] at h0
        rw [withArgsOf_of_nil _ _ h0, hx] at h; cases h
      rw [mentionsName_eq_any h0, argsOf_withArgsOf _ _ hl, List.any_map] at h
      obtain ⟨s, hs, hm⟩ := List.any_eq_true.1 h
      have hsx : mentionsName w s = false := by
        cases hm' : mentionsName w s
        · rfl
        · rw [mentionsName_of_arg hs hm'] at hx; cases hx
      simp only [Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨s, hs, ih hsx hm⟩

end

end Inox.Rules.Coverage.Gen
