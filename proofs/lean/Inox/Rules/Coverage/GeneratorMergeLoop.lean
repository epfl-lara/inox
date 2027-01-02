/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMergeGrows
public import Inox.Rules.Coverage.GeneratorMergeArgs

@[expose] public section

/-!
# The merge loop keeps the steps ranked

Each merged pair of calls runs a block (`pairBlock`: the symbol of the merged call, its blocker, its
arguments, its clause and meaning) on the state of the loop, in the context of the block; the state that the
loop stands for then keeps the invariant and grows the state before the branches.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

namespace G

/-- The block of a merged pair of calls `tc`, `ec` on the paths `bl`: the symbol `v` of the merged call,
the blocker of the merged calls, the merged arguments, the clause and the meaning of `v`. -/
def pairBlock (o : Ops) (r : SmtTerm → SmtTerm → G SmtTerm) (cond : SmtTerm) (mb : List (List SmtTerm × SmtTerm))
    (tc ec : SmtTerm) (bl : List SmtTerm) : G (SmtTerm × List (List SmtTerm × SmtTerm)) := do
  let v ← fresh o "call" (o.sortOf tc)
  let (bm, mb') ← mergedBlocker o mb bl
  let args ← ((spineOf tc).2.zip (spineOf ec).2).mapM fun (ta, ea) => mergedArg o r cond bm ta ea
  let call := args.foldl .Apply (spineOf tc).1
  guarded bm (.eq v call) ("merge-calls", "definition")
  meaning v call
  pure (v, mb')

theorem mergeLoop_succ (o : Ops) (r : SmtTerm → SmtTerm → G SmtTerm) (cond : SmtTerm) (ms : List (SmtTerm × SmtTerm))
    (k : Nat) (tc ec : SmtTerm) (tb eb : List SmtTerm) (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
    (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)) :
    mergeLoop o r cond ms (k + 1) (((tc, tb), (ec, eb)) :: rest) mb T E = get >>= fun c =>
      if (!coneOk ((T ++ E).filter (!hiddenTag ·.2.2)) c.clauses.paths ms
          (tc :: ec :: rest.flatMap fun ((a, _), (c, _)) => [a, c])
          ((spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb) || eqOfCall ((T ++ E).filter (!hiddenTag ·.2.2)) tc ||
          eqOfCall ((T ++ E).filter (!hiddenTag ·.2.2)) ec || callFn tc != callFn ec) = true then
        mergeLoop o r cond ms k rest mb T E
      else pairBlock o r cond mb tc ec (tb ++ eb).eraseDups >>= fun p =>
        mergeLoop o r cond ms k (rest.map fun ((a, ab), (c, cb)) => ((replaceT tc p.1 1000 a, ab), (replaceT ec p.1 1000 c, cb)))
          p.2 (replaceCall tc p.1 T) (replaceCall ec p.1 E) := by
  rw [mergeLoop]
  simp only [pairBlock, bind_assoc, pure_bind]

end G

/-! ## Mentions -/

theorem constName_eq_nameOf (t : SmtTerm) : constName t = nameOf t := by cases t <;> rfl

theorem occurs_of_body {d : native_String} {t b : SmtTerm} (hb : b ∈ bodiesOf t) (h : Occurs d b) : Occurs d t := by
  cases t <;> simp only [bodiesOf, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb; simpa [Occurs, mentionsName] using h

/-- The leaves that mention `d`. -/
def MentionsLeaf (d : native_String) (u : SmtTerm) : Prop :=
  argsOf u = [] ∧ (∀ b, u ≠ .Boolean b) ∧ mentionsName d u = true

theorem leafy_mentionsLeaf (d : native_String) : Leafy (MentionsLeaf d) := fun _ h => ⟨h.1, h.2.1⟩

theorem bodiesOf_lt' {t b : SmtTerm} (h : b ∈ bodiesOf t) : sizeOf b < sizeOf t := by
  unfold bodiesOf at h
  split at h <;> simp at h
  subst h; simp

theorem free_of_not_occurs {d : native_String} : ∀ t, ¬ Occurs d t → Free (MentionsLeaf d) t
  | t, h => ⟨fun h' => h h'.2.2, fun a ha => free_of_not_occurs a fun h' => h (mentionsName_of_arg ha h'),
      fun b hb => free_of_not_occurs b fun h' => h (occurs_of_body hb h')⟩
termination_by t => sizeOf t
decreasing_by
  · exact argsOf_lt ha
  · exact bodiesOf_lt' hb

theorem not_occurs_of_free {d : native_String} : ∀ {t : SmtTerm}, Free (MentionsLeaf d) t → ¬ Occurs d t
  | t, .mk hn ha _, ho => by
    by_cases h0 : argsOf t = []
    · by_cases hb : ∃ b, t = .Boolean b
      · obtain ⟨b, rfl⟩ := hb; simp [Occurs, mentionsName] at ho
      · exact hn ⟨h0, fun b e => hb ⟨b, e⟩, ho⟩
    · obtain ⟨a, haa, hoa⟩ := mentionsName_args h0 ho
      exact not_occurs_of_free (ha a haa) hoa

theorem occurs_andC {d : native_String} {es : List SmtTerm} (h : Occurs d (andC es)) : ∃ x ∈ es, Occurs d x := by
  by_contra hn
  simp only [not_exists, not_and] at hn
  exact not_occurs_of_free (free_andC (leafy_mentionsLeaf d) fun x hx => free_of_not_occurs x (hn x hx)) h

/-- **What a term mentions**, of the symbols that the instance makes and whose meanings are stored, being
of `L`, it mentions no other symbol that the instance makes, out of `L`. -/
theorem Free.outside {s : St} {L : native_String → Prop} :
    ∀ {t : SmtTerm}, Free (Unclosed X s) t →
      (∀ d, X.made d = true → Occurs d t → d ∈ s.clauses.closed → X.hid d = false → L d) → Free (Outside X L) t
  | t, .mk hn ha hb, hL => .mk (fun ⟨h0, d, hmd, hm, hnl⟩ => by
      by_cases hbo : ∃ b, t = .Boolean b
      · obtain ⟨b, rfl⟩ := hbo; simp [mentionsName] at hmd
      · refine hnl (hL d hm hmd ?_ ?_)
        · by_contra hc; exact hn ⟨h0, fun b e => hbo ⟨b, e⟩, d, hmd, hm, .inl hc⟩
        · cases e : X.hid d
          · rfl
          · exact absurd ⟨h0, fun b e => hbo ⟨b, e⟩, d, hmd, hm, .inr e⟩ hn)
    (fun a h => Free.outside (ha a h) fun d hm ho => hL d hm (mentionsName_of_arg h ho))
    (fun b h => Free.outside (hb b h) fun d hm ho => hL d hm (occurs_of_body h ho))

theorem Free.outside_mono {L L' : native_String → Prop} (hL : ∀ d, L d → L' d) {t : SmtTerm}
    (h : Free (Outside X L) t) : Free (Outside X L') t :=
  Free.mono (fun _ ⟨h0, d, hm, hmd, hn⟩ => ⟨h0, d, hm, hmd, fun h => hn (hL d h)⟩) h

/-! ## The symbols of the state before the branches are frozen -/

/-- **The symbols whose meanings the state before the branches stores are frozen**, in a state that grows
it and whose meanings extend its meanings. -/
theorem frozen_pre {k : Nat} {s6 s : St} (h6 : Inv2 X s6) (g : Grows X k s6 s)
    (hm : s6.clauses.meanings <+: s.clauses.meanings) :
    Frozen X (fun d => d ∈ s6.clauses.closed ∧ X.hid d = false) s := by
  obtain ⟨ρ, B, hρ⟩ := h6.ranked
  refine ⟨fun d h => ⟨g.mem_closed h.1, h.2⟩, fun st hst hL d hd hne ho => ?_, fun i hi s0 hs0 hn hL d hd hne ho => ?_⟩
  · have hst6 : st ∈ s6.clauses.steps X.made := by
      by_contra hn; exact g.new_step_head hst hn hL.1
    exact hρ.closed_of_lt (Nat.lt_of_lt_of_le (hρ.steps st hst6 hL.2 d hd hne ho) (hρ.le _))
  · by_cases hlt : i < s6.clauses.meanings.length
    · have he : s.clauses.meanings[i] = s6.clauses.meanings[i] := (hm.getElem hlt).symm
      have := hρ.firsts i hlt s0 (by rw [← he]; exact hs0)
        (by rw [← closedTake_prefix hm (Nat.le_of_lt hlt)]; exact hn) hL.2 d hd hne (by rw [← he]; exact ho)
      exact hρ.closed_of_lt (Nat.lt_of_lt_of_le this (hρ.le _))
    · exact absurd (closed_sub_closedTake hm (by omega) hL.1) hn

/-! ## The cone of a merged pair is frozen -/

section cone
variable {k0 : Nat} {TE : List (SmtTerm × SmtTerm × Tag)} {s : St} {Fz : native_String → Prop}
  {ms0 : List (SmtTerm × SmtTerm)}

theorem mem_readsOf_gs {gs : List (SmtTerm × SmtTerm × Tag)} {ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)}
    {ms : List (SmtTerm × SmtTerm)} {c : native_String} {x : SmtTerm × SmtTerm × Tag} (hx : x ∈ gs)
    (hd : defName x.2.1 = some c) {u : SmtTerm} (hu : u = x.1 ∨ u = x.2.1) : u ∈ readsOf gs ps ms c := by
  unfold readsOf
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hd]⟩, ?_⟩))
  rcases hu with rfl | rfl <;> simp

theorem mem_readsOf_ps {gs : List (SmtTerm × SmtTerm × Tag)} {ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)}
    {ms : List (SmtTerm × SmtTerm)} {c : native_String} {q : SmtTerm × SmtTerm × SmtTerm × Tag} (hq : q ∈ ps)
    (hd : nameOf q.1 = some c) {u : SmtTerm} (hu : u = q.2.1 ∨ u = q.2.2.1) : u ∈ readsOf gs ps ms c := by
  unfold readsOf
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨hq, by
    simp [constName_eq_nameOf, hd]⟩, ?_⟩))
  rcases hu with rfl | rfl <;> simp

theorem mem_readsOf_ms {gs : List (SmtTerm × SmtTerm × Tag)} {ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)}
    {ms : List (SmtTerm × SmtTerm)} {c : native_String} {m : SmtTerm × SmtTerm} (hm : m ∈ ms)
    (hd : nameOf m.1 = some c) : m.2 ∈ readsOf gs ps ms c := by
  unfold readsOf
  exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp [constName_eq_nameOf, hd]⟩, rfl⟩)

theorem mem_definedBy_ms {gs : List (SmtTerm × SmtTerm × Tag)} {ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)}
    {ms : List (SmtTerm × SmtTerm)} {d : native_String} (h : d ∈ ms.filterMap fun m => nameOf m.1) :
    d ∈ definedBy gs ps ms := by
  obtain ⟨m, hm, he⟩ := List.mem_filterMap.mp h
  unfold definedBy
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨m, hm, by rw [constName_eq_nameOf]; exact he⟩)

theorem defName_of_mem_clausesOf {gs : List (SmtTerm × SmtTerm × Tag)} {c : native_String} {x : SmtTerm × SmtTerm × Tag}
    (h : x ∈ clausesOf gs c) : x ∈ gs ∧ defName x.2.1 = some c := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨h1, by simpa using h2⟩

/-- **What the steps of a symbol of the cone read is read by its definitions** (`readsOf`). -/
theorem reads_of_step
    (hP : ∀ x ∈ s.clauses.guarded.take k0, ∀ c, defName x.2.1 = some c → X.made c = true → c ∈ s.clauses.closed →
      X.hid c = false → Fz c)
    (hBlk : ∀ c, X.made c = true → c ∈ s.clauses.closed → X.hid c = false → ¬ Fz c → c ∉ s.clauses.pathNames →
      clausesOf (s.clauses.guarded.drop k0) c ≠ [] → clausesOf (s.clauses.guarded.take k0) c ≠ [] ∨ HeadOf TE c)
    (hdefs : ∀ st ∈ defSteps X.made s.clauses.defs, st.1 ∈ s.clauses.closed → X.hid st.1 = false → Fz st.1)
    (hhid : ∀ x ∈ TE, hiddenTag x.2.2 = true → ∀ c T rhs, x.2.1 = .eq (.UConst c T) rhs →
      (SmtTerm.UConst c T, rhs) ∈ ms0 ∨ rhs = .UConst c T)
    {st : native_String × SmtTerm} (hst : st ∈ (virt k0 TE s).clauses.steps X.made)
    (hc : st.1 ∈ s.clauses.closed) (hh : X.hid st.1 = false) (hnF : ¬ Fz st.1)
    {d : native_String} (hne : d ≠ st.1) (ho : Occurs d st.2) :
    ∃ u ∈ readsOf (TE.filter (!hiddenTag ·.2.2)) s.clauses.paths ms0 st.1, Occurs d u := by
  rcases Clauses.mem_steps.mp hst with h | ⟨h, hk⟩ | ⟨h, hk⟩
  · unfold pathSteps at h
    obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp h
    cases e : nameOf q.1 with
    | none => rw [e] at hqe; cases hqe
    | some c =>
      rw [e] at hqe; cases hqe
      rcases occurs_eq ho with ho | ho
      · have : q.1 = .UConst c (match q.1 with | .UConst _ T => T | _ => .Bool) := by
          revert e; cases q.1 <;> simp [nameOf]
        rw [this] at ho; exact absurd (occurs_uconst ho) hne
      · obtain ⟨x, hx, hox⟩ := occurs_andC ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        exact ⟨x, mem_readsOf_ps hq e hx, hox⟩
  · obtain ⟨hm, x, hx, hst2⟩ := (mem_guardedSteps_iff _ st).mp h
    rw [clausesOf_virt] at hx
    rw [hst2] at ho
    have hpn : st.1 ∉ s.clauses.pathNames := by simpa [Clauses.keeps, virt, Clauses.pathNames] using hk
    cases hp : clausesOf (s.clauses.guarded.take k0) st.1 with
    | cons y ys =>
      rw [hp] at hx; simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx; subst hx
      have := defName_of_mem_clausesOf (hp ▸ List.mem_cons_self : y ∈ clausesOf _ st.1)
      exact absurd (hP y this.1 st.1 this.2 hm hc hh) hnF
    | nil =>
      rw [hp, List.nil_append] at hx
      cases ht : clausesOf TE st.1 with
      | cons y ys =>
        rw [ht] at hx; simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx; subst hx
        obtain ⟨hxT, hxd⟩ := defName_of_mem_clausesOf (ht ▸ List.mem_cons_self : y ∈ clausesOf TE st.1)
        cases hhx : hiddenTag y.2.2
        · have hxg : y ∈ TE.filter (!hiddenTag ·.2.2) := List.mem_filter.mpr ⟨hxT, by simp [hhx]⟩
          rcases occurs_stepTerm ho with ho | ho
          · exact ⟨y.1, mem_readsOf_gs hxg hxd (.inl rfl), ho⟩
          · exact ⟨y.2.1, mem_readsOf_gs hxg hxd (.inr rfl), ho⟩
        · unfold stepTerm at ho
          simp only [hhx, ↓reduceIte] at ho
          rcases occurs_imp ho with ho | ho
          · simp [Occurs, mentionsName] at ho
          · unfold defName at hxd
            split at hxd
            · next _ c T rhs he =>
              cases hxd
              rw [he] at ho
              rcases occurs_eq ho with ho | ho
              · exact absurd (occurs_uconst ho) hne
              · rcases hhid y hxT hhx _ T rhs he with hm' | hr
                · exact ⟨rhs, mem_readsOf_ms hm' rfl, ho⟩
                · rw [hr] at ho; exact absurd (occurs_uconst ho) hne
            · cases hxd
      | nil =>
        rw [ht, List.nil_append] at hx
        have hne' : clausesOf (s.clauses.guarded.drop k0) st.1 ≠ [] := fun e => by rw [e] at hx; cases hx
        rcases hBlk st.1 hm hc hh hnF hpn hne' with h' | h'
        · exact absurd hp h'
        · exact absurd ht h'
  · exact absurd (hdefs st h hc hh) hnF

/-- **The cone of a merged pair is frozen**, with the symbols frozen before: what the steps and the first
meanings of its symbols read is in it, or frozen before. -/
theorem frozen_cone {C : List native_String} (hV : Inv2 X (virt k0 TE s)) (hF : Frozen X Fz (virt k0 TE s))
    (hms : ms0 <+: s.clauses.meanings)
    (hblocks : ∀ d ∈ s.clauses.closed, X.hid d = false → ¬ Fz d → d ∈ ms0.filterMap fun m => nameOf m.1)
    (hP : ∀ x ∈ s.clauses.guarded.take k0, ∀ c, defName x.2.1 = some c → X.made c = true → c ∈ s.clauses.closed →
      X.hid c = false → Fz c)
    (hBlk : ∀ c, X.made c = true → c ∈ s.clauses.closed → X.hid c = false → ¬ Fz c → c ∉ s.clauses.pathNames →
      clausesOf (s.clauses.guarded.drop k0) c ≠ [] → clausesOf (s.clauses.guarded.take k0) c ≠ [] ∨ HeadOf TE c)
    (hdefs : ∀ st ∈ defSteps X.made s.clauses.defs, st.1 ∈ s.clauses.closed → X.hid st.1 = false → Fz st.1)
    (hhid : ∀ x ∈ TE, hiddenTag x.2.2 = true → ∀ c T rhs, x.2.1 = .eq (.UConst c T) rhs →
      (SmtTerm.UConst c T, rhs) ∈ ms0 ∨ rhs = .UConst c T)
    (hC : ∀ d ∈ C, ∀ t ∈ readsOf (TE.filter (!hiddenTag ·.2.2)) s.clauses.paths ms0 d,
      ∀ e ∈ definedBy (TE.filter (!hiddenTag ·.2.2)) s.clauses.paths ms0, mentionsName e t = true → e ∈ C) :
    Frozen X (fun d => Fz d ∨ (d ∈ C ∧ d ∈ s.clauses.closed ∧ X.hid d = false)) (virt k0 TE s) := by
  obtain ⟨ρ, B, hρ⟩ := hV.ranked
  have hread : ∀ c, c ∈ C → ∀ u ∈ readsOf (TE.filter (!hiddenTag ·.2.2)) s.clauses.paths ms0 c, ∀ d,
      X.made d = true → Occurs d u → d ∈ s.clauses.closed → X.hid d = false →
      Fz d ∨ (d ∈ C ∧ d ∈ s.clauses.closed ∧ X.hid d = false) := by
    intro c hc u hu d _ ho hdc hdh
    by_cases hFd : Fz d
    · exact .inl hFd
    · exact .inr ⟨hC c hc u hu d (mem_definedBy_ms (hblocks d hdc hdh hFd)) ho, hdc, hdh⟩
  refine ⟨fun d h => h.elim (hF.closed d) fun h => ⟨h.2.1, h.2.2⟩, fun st hst hL d hd hne ho => ?_,
    fun i hi s0 hs0 hn hL d hd hne ho => ?_⟩
  · rcases hL with hL | ⟨hC', hc, hh⟩
    · exact .inl (hF.steps st hst hL d hd hne ho)
    by_cases hFs : Fz st.1
    · exact .inl (hF.steps st hst hFs d hd hne ho)
    obtain ⟨hdc, hdh⟩ := hρ.closed_of_lt (Nat.lt_of_lt_of_le (hρ.steps st hst hh d hd hne ho) (hρ.le _))
    obtain ⟨u, hu, hou⟩ := reads_of_step hP hBlk hdefs hhid hst hc hh hFs hne ho
    exact hread _ hC' u hu d hd hou hdc hdh
  · rcases hL with hL | ⟨hC', hc, hh⟩
    · exact .inl (hF.firsts i hi s0 hs0 hn hL d hd hne ho)
    by_cases hFs : Fz s0
    · exact .inl (hF.firsts i hi s0 hs0 hn hFs d hd hne ho)
    obtain ⟨hdc, hdh⟩ := hρ.closed_of_lt (Nat.lt_of_lt_of_le (hρ.firsts i hi s0 hs0 hn hh d hd hne ho) (hρ.le _))
    have hlt : i < ms0.length := by
      by_contra hge
      exact hn (closed_sub_closedTake (c := { s.clauses with meanings := ms0 }) hms (by simp; omega)
        (hblocks s0 hc hh hFs))
    have he : s.clauses.meanings[i] = ms0[i] := (hms.getElem hlt).symm
    have hmem : ms0[i] ∈ ms0 := List.getElem_mem hlt
    refine hread _ hC' _ (mem_readsOf_ms hmem (by rw [← he]; exact hs0)) d hd ?_ hdc hdh
    rw [← he]; exact ho

end cone

end Inox.Rules.Coverage.Gen
