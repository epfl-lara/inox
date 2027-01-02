/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInv
public import Inox.Rules.Coverage.GeneratorCone

@[expose] public section

/-!
# The merge of calls keeps the steps ranked

`mergeCalls` (the end of the `ite` case of `rec`) replaces the calls of a function in both branches by
one call, whose arguments and blocker it defines after the clauses of the branches.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

/-! ## The heads of the steps -/

theorem lhs_made_guarded {mk : native_String → Bool} (gs : List (SmtTerm × SmtTerm × Tag)) :
    ∀ st ∈ guardedSteps mk gs, mk st.1 = true := by
  unfold guardedSteps
  suffices ∀ acc : List (native_String × SmtTerm), (∀ st ∈ acc, mk st.1 = true) →
      ∀ st ∈ gs.foldl (addStep mk) acc, mk st.1 = true from this [] (by simp)
  induction gs with
  | nil => intro acc h; exact h
  | cons x gs ih =>
    intro acc h
    refine ih _ fun st hst => ?_
    rcases mem_addStep hst with hst | ⟨c, _, _, _, hc, _, rfl⟩
    · exact h st hst
    · exact hc

/-- **The steps are of symbols made before**: the symbols that the steps define, with a number, have
numbers below the next one. -/
theorem Inv2.step_idx {s : St} (hs : Inv2 X s) {st : native_String × SmtTerm} (h : st ∈ s.clauses.steps X.made)
    {n : Nat} (hn : X.idx st.1 = some n) : n < s.next := by
  rcases Clauses.mem_steps.mp h with h | ⟨h, _⟩ | ⟨h, _⟩
  · unfold pathSteps at h
    obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp h
    cases e : nameOf q.1 with
    | none => rw [e] at hqe; cases hqe
    | some d =>
      rw [e] at hqe; cases hqe
      exact hs.pathsLt d (List.mem_filterMap.mpr ⟨q, hq, e⟩) n hn
  · exact hs.lhs_lt (List.mem_map_of_mem h) (lhs_made_guarded _ st h) hn
  · obtain ⟨x, hx, c, T, rhs, hxe, hc, rfl⟩ := mem_defSteps h
    exact hs.defsLt _ h n hn

/-! ## Replacing a call by a fresh symbol keeps the calls known -/

theorem SubT.cases' {u t : SmtTerm} (h : SubT u t) : u = t ∨ ∃ a ∈ argsOf t, SubT u a := by
  cases h with
  | refl => exact .inl rfl
  | arg ha h => exact .inr ⟨_, ha, h⟩

theorem spineOf_apply (f x : SmtTerm) : spineOf (.Apply f x) = ((spineOf f).1, (spineOf f).2 ++ [x]) := rfl

theorem spineOf_of_not_apply {t : SmtTerm} (h : ∀ f x, t ≠ .Apply f x) : spineOf t = (t, []) := by
  cases t <;> first | rfl | exact absurd rfl (h _ _)

theorem withArgsOf_not_apply {t : SmtTerm} (as : List SmtTerm) (h : ∀ f x, t ≠ .Apply f x) :
    ∀ f x, withArgsOf t as ≠ .Apply f x := by
  intro f x e
  cases t <;> simp only [withArgsOf, reduceCtorEq] at e
  exact h _ _ rfl

/-- **The function of a replaced term**: where it is a constant, it is that of the term, with as many
arguments, or the replacing symbol. -/
theorem spineOf_replaceT {a b : SmtTerm} (hb : ∀ f x, b ≠ .Apply f x) :
    ∀ (n : Nat) (t : SmtTerm) (f : native_String) (T : SmtType), (spineOf (replaceT a b n t)).1 = .UConst f T →
      ((spineOf t).1 = .UConst f T ∧ (spineOf (replaceT a b n t)).2.length = (spineOf t).2.length) ∨
        b = .UConst f T
  | 0, t, f, T, h => .inl ⟨h, rfl⟩
  | n + 1, t, f, T, h => by
    rw [replaceT_succ] at h ⊢
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at h ⊢
      rw [spineOf_of_not_apply hb] at h
      exact .inr h
    · simp only [hta, ↓reduceIte] at h ⊢
      by_cases hap : ∃ g x, t = .Apply g x
      · obtain ⟨g, x, rfl⟩ := hap
        simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero,
          List.getD_cons_succ, spineOf_apply] at h ⊢
        rcases spineOf_replaceT hb n g f T h with ⟨h1, h2⟩ | h1
        · exact .inl ⟨h1, by simp [h2]⟩
        · exact .inr h1
      · have hn : ∀ g x, t ≠ .Apply g x := fun g x e => hap ⟨g, x, e⟩
        rw [spineOf_of_not_apply (withArgsOf_not_apply _ hn)] at h ⊢
        rw [spineOf_of_not_apply hn]
        have := withArgsOf_uconst _ _ h
        subst this
        exact .inl ⟨rfl, by simp⟩

/-- **A replaced term is a call only where the term is**, when the replacing symbol is fresh. -/
theorem isCall_replaceT {o : Ops} (hG : Good2 o X) {a : SmtTerm} {k : Nat} {pfx : String} {U : SmtType}
    (n : Nat) (t : SmtTerm) (h : X.isCall (replaceT a (o.fresh k pfx U) n t) = true) : X.isCall t = true := by
  obtain ⟨f, T, hf, -, hnf⟩ := hG.callHead _ h
  obtain ⟨v, hv, -⟩ := hG.fresh k pfx U
  rcases spineOf_replaceT (by rw [hv]; exact fun _ _ e => by cases e) n t f T hf with ⟨h1, h2⟩ | h1
  · rw [← h, hG.callSpine t (replaceT a (o.fresh k pfx U) n t) (by rw [h1, hf]) h2.symm]
  · exact absurd h1 (hnf k pfx U)

/-- **Replacing a call by a fresh symbol keeps the calls known**, where the symbol is known. -/
theorem CallsKnown.replaceT {o : Ops} (hG : Good2 o X) {s : St} {a : SmtTerm} {k : Nat} {pfx : String} {U : SmtType}
    (hb : Known X s (o.fresh k pfx U)) :
    ∀ (n : Nat) {t : SmtTerm}, CallsKnown X s t → CallsKnown X s (replaceT a (o.fresh k pfx U) n t)
  | 0, _, h => h
  | n + 1, t, h => by
    intro u hu hc
    obtain ⟨v, hv, -⟩ := hG.fresh k pfx U
    rw [replaceT_succ] at hu
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at hu
      rw [hv] at hu
      rcases hu.cases' with rfl | ⟨a', ha', _⟩
      · simp [Ctx.isCall] at hc
      · simp [argsOf] at ha'
    · simp only [hta, ↓reduceIte] at hu
      rcases hu.cases' with rfl | ⟨a', ha', hu'⟩
      · have hct : X.isCall t = true := by
          refine isCall_replaceT hG (a := a) (k := k) (pfx := pfx) (U := U) (n + 1) t ?_
          rw [replaceT_succ]; simp only [hta, ↓reduceIte]; exact hc
        have := free_replaceT (bad_leaf hG s) (a := a) hb (n + 1) (h t .refl hct)
        rw [replaceT_succ] at this; simp only [hta, ↓reduceIte] at this; exact this
      · have hl : ((argsOf t).map (Gen.replaceT a (o.fresh k pfx U) n)).length = (argsOf t).length := by simp
        rw [argsOf_withArgsOf _ _ hl, List.mem_map] at ha'
        obtain ⟨y, hy, rfl⟩ := ha'
        exact CallsKnown.replaceT hG hb n (fun u' hu' hc' => h u' (.arg hy hu') hc') u hu' hc

/-! ## The step of a symbol is its first clause -/

/-- The clauses that define `c`. -/
def clausesOf (gs : List (SmtTerm × SmtTerm × Tag)) (c : native_String) : List (SmtTerm × SmtTerm × Tag) :=
  gs.filter (defName ·.2.1 == some c)

theorem clausesOf_append (gs gs' : List (SmtTerm × SmtTerm × Tag)) (c : native_String) :
    clausesOf (gs ++ gs') c = clausesOf gs c ++ clausesOf gs' c := List.filter_append _ _

theorem defName_of_addStep {x : SmtTerm × SmtTerm × Tag} {c : native_String} {T : SmtType} {rhs : SmtTerm}
    (h : x.2.1 = .eq (.UConst c T) rhs) : defName x.2.1 = some c := by rw [h]; rfl

/-- **The step of a symbol is its first clause**: the steps of the guarded clauses are, for each symbol
that the instance makes, the first clause that defines it. -/
theorem mem_guardedSteps_iff {mk : native_String → Bool} (gs : List (SmtTerm × SmtTerm × Tag))
    (st : native_String × SmtTerm) :
    st ∈ guardedSteps mk gs ↔ mk st.1 = true ∧ ∃ x, (clausesOf gs st.1).head? = some x ∧ st.2 = stepTerm x := by
  induction gs using List.reverseRecOn generalizing st with
  | nil => simp [guardedSteps, clausesOf]
  | append_singleton gs x ih =>
    have hmem : ∀ c, (guardedSteps mk gs).any (·.1 == c) = true ↔ mk c = true ∧ clausesOf gs c ≠ [] := by
      intro c
      simp only [List.any_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨h1, y, hy, -⟩ := (ih q).mp hq
        exact ⟨h1, fun h => by rw [h] at hy; cases hy⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil h2
        exact ⟨(c, stepTerm y), (ih (c, stepTerm y)).mpr ⟨h1, y, by rw [hy]; rfl, rfl⟩, rfl⟩
    rw [guardedSteps_append, clausesOf_append]
    unfold addStep
    split
    · next _ c T rhs he =>
      have hdx : defName x.2.1 = some c := by rw [he]; rfl
      have hx : ∀ d, clausesOf [x] d = if c = d then [x] else [] := fun d => by
        by_cases h : c = d <;> simp [clausesOf, hdx, h]
      by_cases hc : (mk c && !((guardedSteps mk gs).any (·.1 == c))) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hn : clausesOf gs c = [] := by
          by_contra hne; have := (hmem c).mpr ⟨hc.1, hne⟩; rw [hc.2] at this; cases this
        rw [List.mem_append, ih, List.mem_singleton, hx]
        constructor
        · rintro (⟨h1, y, hy, h2⟩ | rfl)
          · refine ⟨h1, y, ?_, h2⟩
            cases e : clausesOf gs st.1 with
            | nil => rw [e] at hy; cases hy
            | cons _ _ => rw [e] at hy; simpa using hy
          · refine ⟨hc.1, x, ?_, rfl⟩
            simp [hn]
        · rintro ⟨h1, y, hy, h2⟩
          by_cases hcd : c = st.1
          · subst hcd
            rw [hn] at hy; simp at hy; subst hy
            exact .inr (Prod.ext rfl h2)
          · simp only [hcd, ↓reduceIte, List.append_nil] at hy
            exact .inl ⟨h1, y, hy, h2⟩
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
        rw [ih, hx]
        constructor
        · rintro ⟨h1, y, hy, h2⟩
          refine ⟨h1, y, ?_, h2⟩
          cases e : clausesOf gs st.1 with
          | nil => rw [e] at hy; cases hy
          | cons _ _ => rw [e] at hy; simpa using hy
        · rintro ⟨h1, y, hy, h2⟩
          by_cases hcd : c = st.1
          · have hne : clausesOf gs st.1 ≠ [] := by
              intro hn
              rw [← hcd] at hn h1
              have : (guardedSteps mk gs).any (·.1 == c) = false := by
                cases e : (guardedSteps mk gs).any (·.1 == c)
                · rfl
                · exact absurd ((hmem c).mp e).2 (by simpa using hn)
              simp [h1, this] at hc
            obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hne
            rw [hz] at hy ⊢
            exact ⟨h1, y, by simpa using hy, h2⟩
          · simp only [hcd, ↓reduceIte, List.append_nil] at hy
            exact ⟨h1, y, hy, h2⟩
    · next hne =>
      have hdx : defName x.2.1 = none := by
        unfold defName; split
        · next c T rhs he => exact absurd he (hne c T rhs)
        · rfl
      have hx : ∀ d, clausesOf [x] d = [] := fun d => by simp [clausesOf, hdx]
      rw [ih, hx, List.append_nil]

/-- The symbols that the guarded clauses define, that the instance makes. -/
theorem mem_lhs_iff {mk : native_String → Bool} {c : Clauses} {d : native_String} :
    d ∈ c.lhs mk ↔ mk d = true ∧ clausesOf c.guarded d ≠ [] := by
  simp only [Clauses.lhs, List.mem_map]
  constructor
  · rintro ⟨st, hst, rfl⟩
    obtain ⟨h1, y, hy, -⟩ := (mem_guardedSteps_iff _ st).mp hst
    exact ⟨h1, fun h => by rw [h] at hy; cases hy⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil h2
    exact ⟨(d, stepTerm y), (mem_guardedSteps_iff _ _).mpr ⟨h1, y, by rw [hy]; rfl, rfl⟩, rfl⟩

theorem defSteps_mono {mk mk' : native_String → Bool} (hmk : ∀ c, mk c = true → mk' c = true)
    {ds : List (SmtTerm × Tag)} {st : native_String × SmtTerm} (h : st ∈ defSteps mk ds) : st ∈ defSteps mk' ds := by
  obtain ⟨x, hx, c, T, rhs, hxe, hc, rfl⟩ := mem_defSteps h
  unfold defSteps
  refine List.mem_filterMap.mpr ⟨x, hx, ?_⟩
  rw [hxe]; simp [hmk c hc]

/-! ## The state that the merge loop stands for

The merge loop runs on a state whose guarded clauses are those before the branches, then those of the
merged calls; it stands for the state with the clauses of the branches put back in between. -/

/-- The state that a state of the merge loop stands for: the clauses of the branches `TE` put back after
the first `k0` guarded clauses. -/
def virt (k0 : Nat) (TE : List (SmtTerm × SmtTerm × Tag)) (s : St) : St :=
  { s with clauses := { s.clauses with guarded := s.clauses.guarded.take k0 ++ TE ++ s.clauses.guarded.drop k0 } }

/-- Some clause of `TE` defines `d`. -/
def HeadOf (TE : List (SmtTerm × SmtTerm × Tag)) (d : native_String) : Prop := clausesOf TE d ≠ []

theorem clausesOf_virt (k0 : Nat) (TE : List (SmtTerm × SmtTerm × Tag)) (s : St) (d : native_String) :
    clausesOf (virt k0 TE s).clauses.guarded d =
      clausesOf (s.clauses.guarded.take k0) d ++ clausesOf TE d ++ clausesOf (s.clauses.guarded.drop k0) d := by
  simp only [virt, clausesOf_append]

theorem clausesOf_virt_of {k0 : Nat} {TE : List (SmtTerm × SmtTerm × Tag)} {s : St} {d : native_String}
    (h : ¬ HeadOf TE d) : clausesOf (virt k0 TE s).clauses.guarded d = clausesOf s.clauses.guarded d := by
  rw [clausesOf_virt, show clausesOf TE d = [] from Classical.byContradiction h, List.append_nil, ← clausesOf_append,
    List.take_append_drop]

/-! ## The context of a block

The block of a merged call runs `rec` on the state of the loop, in a context where the symbols of `L`
(those that the block may read) that the clauses of the branches define are set apart (the state of the loop
hasn't their clauses), and the symbols out of `L` that the state closed or made before are hidden. -/

open Classical in
/-- The context of a block of the merge. -/
noncomputable def Ctx.block (X : Ctx) (L : native_String → Prop) (TE : List (SmtTerm × SmtTerm × Tag)) (v : St) : Ctx :=
  { X with res := fun d => X.res d || decide (L d ∧ HeadOf TE d),
           hid := fun d => X.hid d || decide (¬ L d ∧ (d ∈ v.clauses.closed ∨ ∀ n, X.idx d = some n → n < v.next)) }

section block
variable {L : native_String → Prop} {TE : List (SmtTerm × SmtTerm × Tag)} {v : St}

theorem block_made {d : native_String} :
    (X.block L TE v).made d = true ↔ X.made d = true ∧ ¬ (L d ∧ HeadOf TE d) := by
  unfold Ctx.made Ctx.block
  cases X.idx d with
  | none => simp
  | some n => simp [Bool.and_assoc, and_assoc]

theorem block_made_le {d : native_String} (h : (X.block L TE v).made d = true) : X.made d = true :=
  (block_made.mp h).1

theorem block_hid {d : native_String} :
    (X.block L TE v).hid d = true ↔
      X.hid d = true ∨ (¬ L d ∧ (d ∈ v.clauses.closed ∨ ∀ n, X.idx d = some n → n < v.next)) := by
  simp [Ctx.block]

theorem block_hid_false {d : native_String} (h : (X.block L TE v).hid d = false) :
    X.hid d = false ∧ (L d ∨ (d ∉ v.clauses.closed ∧ ∃ n, X.idx d = some n ∧ v.next ≤ n)) := by
  have h' : ¬ ((X.block L TE v).hid d = true) := by simp [h]
  rw [block_hid] at h'
  refine ⟨by simpa using (not_or.mp h').1, ?_⟩
  by_cases hL : L d
  · exact .inl hL
  · have := (not_or.mp h').2
    simp only [hL, not_false_eq_true, true_and, not_or, not_forall] at this
    obtain ⟨h1, n, hn, hlt⟩ := this
    exact .inr ⟨h1, n, hn, by omega⟩

@[simp] theorem block_isB : (X.block L TE v).isB = X.isB := rfl
@[simp] theorem block_idx : (X.block L TE v).idx = X.idx := rfl
@[simp] theorem block_isCall : (X.block L TE v).isCall = X.isCall := by
  funext t; cases t <;> rfl

theorem Good2.block {o : Ops} (hG : Good2 o X) : Good2 o (X.block L TE v) :=
  { hG with
    call := fun t => by rw [block_isCall]; exact hG.call t
    callSpine := fun t t' h1 h2 => by rw [block_isCall]; exact hG.callSpine t t' h1 h2
    callHead := fun t h => by
      rw [block_isCall] at h
      obtain ⟨f, T, hf, hm, hn⟩ := hG.callHead t h
      refine ⟨f, T, hf, ?_, hn⟩
      cases e : (X.block L TE v).made f
      · rfl
      · rw [block_made_le e] at hm; cases hm
    truth := fun t h f ht => by
      obtain ⟨D, hD, hh, hf⟩ := hG.truth t h f ht
      refine ⟨D, fun d hd => ⟨?_, by rw [block_isB]; exact (hD d hd).2⟩, hh, hf⟩
      cases e : (X.block L TE v).made d
      · rfl
      · have := (hD d hd).1; rw [block_made_le e] at this; cases this }

/-- The leaves that mention a symbol that the instance makes, out of `L`. -/
def Outside (X : Ctx) (L : native_String → Prop) (u : SmtTerm) : Prop :=
  argsOf u = [] ∧ ∃ d, mentionsName d u = true ∧ X.made d = true ∧ ¬ L d

theorem Free.or {P Q : SmtTerm → Prop} : ∀ {t : SmtTerm}, Free P t → Free Q t → Free (fun u => P u ∨ Q u) t
  | _, .mk hn ha hb, .mk hn' ha' hb' =>
    .mk (fun h => h.elim hn hn') (fun a h => Free.or (ha a h) (ha' a h)) (fun b h => Free.or (hb b h) (hb' b h))

theorem unclosed_block {s s' : St} (hc : s'.clauses.closed = s.clauses.closed) {u : SmtTerm}
    (h : Unclosed (X.block L TE v) s u) : Unclosed X s' u ∨ Outside X L u := by
  obtain ⟨h1, h2, d, hn, hm, hc'⟩ := h
  have hm' := block_made_le hm
  rcases hc' with hc' | hc'
  · exact .inl ⟨h1, h2, d, hn, hm', .inl (by rw [hc]; exact hc')⟩
  · rcases block_hid.mp hc' with hh | ⟨hL, -⟩
    · exact .inl ⟨h1, h2, d, hn, hm', .inr hh⟩
    · exact .inr ⟨h1, d, hn, hm', hL⟩

/-- **What the whole state knows, of symbols of `L`, the state of the loop knows in the context of the
block.** -/
theorem Known.to_block {k0 : Nat} {s : St} {t : SmtTerm} (ht : Known X (virt k0 TE s) t) (ho : Free (Outside X L) t) :
    Known (X.block L TE v) s t := by
  refine Free.mono (fun u hu => ?_) (Free.or ht ho)
  rcases hu with ⟨hb, hp⟩ | hu | ⟨d, T, rfl, hm, hc, hl, hb⟩
  · exact .inl (.inl ⟨hb, hp⟩)
  · rcases unclosed_block rfl hu with hu | hu
    · exact .inl (.inr (.inl hu))
    · exact .inr hu
  · obtain ⟨hm', hR⟩ := block_made.mp hm
    by_cases hL : L d
    · refine .inl (.inr (.inr ⟨d, T, rfl, hm', hc, fun hl' => hl ?_, hb⟩))
      obtain ⟨-, hne⟩ := mem_lhs_iff.mp hl'
      rw [clausesOf_virt_of (fun h => hR ⟨hL, h⟩)] at hne
      exact mem_lhs_iff.mpr ⟨hm, hne⟩
    · exact .inr ⟨by simp [argsOf], d, by simp [mentionsName], hm', hL⟩

/-- **What the state of the loop knows in the context of the block, the whole state knows**, where the
symbols set apart are closed, not hidden, and still defined by the clauses of the branches `TE'`. -/
theorem Known.of_block {k0 : Nat} {TE' : List (SmtTerm × SmtTerm × Tag)} {s : St} {t : SmtTerm}
    (hR : ∀ d, L d → HeadOf TE d → X.made d = true → d ∈ s.clauses.closed ∧ X.hid d = false ∧ HeadOf TE' d)
    (ht : Known (X.block L TE v) s t) : Known X (virt k0 TE' s) t := by
  refine Free.mono (fun u hu => ?_) ht
  rcases hu with ⟨hb, hp⟩ | ⟨h1, h2, d, hn, hm, hc⟩ | ⟨d, T, rfl, hm, hc, hl, hb⟩
  · exact .inl ⟨hb, hp⟩
  · refine .inr (.inl ⟨h1, h2, d, hn, ?_, ?_⟩)
    · refine block_made.mpr ⟨hm, fun ⟨hL, hH⟩ => ?_⟩
      obtain ⟨hc', hh, -⟩ := hR d hL hH hm
      rcases hc with hc | hc
      · exact hc hc'
      · rw [hh] at hc; cases hc
    · rcases hc with hc | hc
      · exact .inl hc
      · exact .inr (by simp [Ctx.block, hc])
  · have hn : ¬ HeadOf TE' d := fun h => hl (mem_lhs_iff.mpr ⟨hm, by
      rw [clausesOf_virt]; intro e; simp only [List.append_eq_nil_iff] at e; exact h e.1.2⟩)
    have hm' : (X.block L TE v).made d = true := block_made.mpr ⟨hm, fun ⟨hL, hH⟩ => hn (hR d hL hH hm).2.2⟩
    refine .inr (.inr ⟨d, T, rfl, hm', hc, fun hl' => hl ?_, hb⟩)
    obtain ⟨-, hne⟩ := mem_lhs_iff.mp hl'
    refine mem_lhs_iff.mpr ⟨hm, ?_⟩
    rw [clausesOf_virt]; rw [← List.take_append_drop k0 s.clauses.guarded, clausesOf_append] at hne
    intro e; simp only [List.append_eq_nil_iff] at e; exact hne (by rw [e.1.1, e.2]; rfl)

/-- **The symbols of `L` are frozen in `v`**: their meanings are stored, they aren't hidden, and their steps
and first meanings read, of the symbols that the instance makes, only symbols of `L`. -/
structure Frozen (X : Ctx) (L : native_String → Prop) (v : St) : Prop where
  closed : ∀ d, L d → d ∈ v.clauses.closed ∧ X.hid d = false
  steps : ∀ st ∈ v.clauses.steps X.made, L st.1 → ∀ d, X.made d = true → d ≠ st.1 → Occurs d st.2 → L d
  firsts : ∀ i (h : i < v.clauses.meanings.length) s, nameOf v.clauses.meanings[i].1 = some s →
    s ∉ closedTake v.clauses i → L s → ∀ d, X.made d = true → d ≠ s → Occurs d v.clauses.meanings[i].2 → L d

theorem mem_closed_of_nameOf {c : Clauses} {i : Nat} (h : i < c.meanings.length) {s : native_String}
    (hs : nameOf c.meanings[i].1 = some s) : s ∈ c.closed :=
  List.mem_filterMap.mpr ⟨_, List.getElem_mem h, hs⟩

open Classical in
/-- **The rank of the state of the loop in the context of the block**: that of the whole state on `L`, the
others on top. -/
theorem RankOk.block {k0 : Nat} {s : St} (hv : Inv2 X (virt k0 TE s)) (hF : Frozen X L (virt k0 TE s))
    {ρ : native_String → Nat} {B : Nat} (h : RankOk X.made X.hid (virt k0 TE s).clauses ρ B) :
    RankOk (X.block L TE (virt k0 TE s)).made (X.block L TE (virt k0 TE s)).hid s.clauses
      (fun d => if L d then ρ d else B) B := by
  have hsub : ∀ x ∈ s.clauses.guarded, x ∈ (virt k0 TE s).clauses.guarded := fun x hx => by
    rw [← List.take_append_drop k0 s.clauses.guarded] at hx
    simp only [virt, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inl hx)
    · exact .inr hx
  have hdef : ∀ st ∈ defSteps (X.block L TE (virt k0 TE s)).made s.clauses.defs, st ∈ defSteps X.made s.clauses.defs :=
    fun st h => defSteps_mono (fun _ => block_made_le) h
  -- the steps of the state of the loop, of symbols not hidden, are steps of the whole state, of symbols of `L`
  have hsteps : ∀ st ∈ s.clauses.steps (X.block L TE (virt k0 TE s)).made,
      (X.block L TE (virt k0 TE s)).hid st.1 = false → st ∈ (virt k0 TE s).clauses.steps X.made ∧ L st.1 := by
    intro st hst hh
    have hL : (∀ n, X.idx st.1 = some n → n < s.next) → L st.1 := fun hi => by
      rcases (block_hid_false hh).2 with h | ⟨-, n, hn, hle⟩
      · exact h
      · exact absurd (hi n hn) (by show ¬ n < s.next; change s.next ≤ n at hle; omega)
    rcases Clauses.mem_steps.mp hst with h | ⟨h, hk⟩ | ⟨h, hk⟩
    · exact ⟨Clauses.mem_steps.mpr (.inl h), hL fun n hn => by
        unfold pathSteps at h
        obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp h
        cases e : nameOf q.1 with
        | none => rw [e] at hqe; cases hqe
        | some d =>
          rw [e] at hqe; cases hqe
          exact hv.pathsLt d (List.mem_filterMap.mpr ⟨q, hq, e⟩) n hn⟩
    · obtain ⟨hm, x, hx, hst2⟩ := (mem_guardedSteps_iff _ st).mp h
      have hxm : x ∈ clausesOf s.clauses.guarded st.1 := List.mem_of_mem_head? hx
      obtain ⟨hxg, hxd⟩ := List.mem_filter.mp hxm
      have hLs : L st.1 := hL fun n hn => by
        have hd : defName x.2.1 = some st.1 := by simpa using hxd
        unfold defName at hd
        split at hd
        · next _ c T rhs he =>
          cases hd
          exact hv.heads x (hsub x hxg) _ T rhs he (block_made_le hm) n hn
        · cases hd
      have hnh : ¬ HeadOf TE st.1 := fun h => (block_made.mp hm).2 ⟨hLs, h⟩
      refine ⟨Clauses.mem_steps.mpr (.inr (.inl ⟨(mem_guardedSteps_iff _ st).mpr ⟨block_made_le hm, x, ?_, hst2⟩, hk⟩)), hLs⟩
      rw [clausesOf_virt_of hnh]; exact hx
    · have h' := hdef st h
      exact ⟨Clauses.mem_steps.mpr (.inr (.inr ⟨h', hk⟩)), hL (hv.defsLt st h')⟩
  have hcl : ∀ d, d ∈ s.clauses.closed → (X.block L TE (virt k0 TE s)).hid d = false → L d := fun d hd hh => by
    rcases (block_hid_false hh).2 with h | ⟨h, -⟩
    · exact h
    · exact absurd hd h
  have hLh : ∀ d, L d → (X.block L TE (virt k0 TE s)).hid d = false := fun d hL => by
    cases e : (X.block L TE (virt k0 TE s)).hid d
    · rfl
    · rcases block_hid.mp e with e | ⟨e, -⟩
      · rw [(hF.closed d hL).2] at e; cases e
      · exact absurd hL e
  refine ⟨fun d hd hh => ?_, fun d hd => ?_, fun st hst hh d hd hne ho => ?_,
    fun i hi s0 hs0 hn hh d hd hne ho => ?_⟩
  · have hL := hcl d hd hh
    simp only [hL, ↓reduceIte]; exact h.bound d hd (hF.closed d hL).2
  · have : ¬ L d := fun hL => by
      rcases hd with hd | hd
      · exact hd (hF.closed d hL).1
      · rw [hLh d hL] at hd; cases hd
    simp [this]
  · obtain ⟨hst', hL⟩ := hsteps st hst hh
    have hd' := block_made_le hd
    have hLd := hF.steps st hst' hL d hd' hne ho
    simp only [hL, hLd, ↓reduceIte]
    exact h.steps st hst' (hF.closed _ hL).2 d hd' hne ho
  · have hL := hcl s0 (mem_closed_of_nameOf hi hs0) hh
    have hd' := block_made_le hd
    have hLd := hF.firsts i hi s0 hs0 hn hL d hd' hne ho
    simp only [hL, hLd, ↓reduceIte]
    exact h.firsts i hi s0 hs0 hn (hF.closed _ hL).2 d hd' hne ho

open Classical in
/-- **The state of the loop keeps the invariant in the context of the block**, where the symbols of `L` are
frozen, and the constructions, the reads, the calls and the guards of the state of the loop mention no
other symbol that the instance makes. -/
theorem Inv2.block {k0 : Nat} {s : St} (hv : Inv2 X (virt k0 TE s)) (hF : Frozen X L (virt k0 TE s))
    (hb : ∀ x ∈ s.builds, Free (Outside X L) x.2) (hr : ∀ x ∈ s.reads, Free (Outside X L) x.2)
    (hc : ∀ x ∈ s.clauses.guarded, hiddenTag x.2.2 = false → ∀ u, SubT u x.2.1 → X.isCall u = true →
      Free (Outside X L) u)
    (hg : ∀ x ∈ s.clauses.guarded, Free (Outside X L) x.1) :
    Inv2 (X.block L TE (virt k0 TE s)) s := by
  have hsub : ∀ x ∈ s.clauses.guarded, x ∈ (virt k0 TE s).clauses.guarded := fun x hx => by
    rw [← List.take_append_drop k0 s.clauses.guarded] at hx
    simp only [virt, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inl hx)
    · exact .inr hx
  have hdef : ∀ st ∈ defSteps (X.block L TE (virt k0 TE s)).made s.clauses.defs, st ∈ defSteps X.made s.clauses.defs :=
    fun st h => defSteps_mono (fun _ => block_made_le) h
  obtain ⟨ρ, B, h⟩ := hv.ranked
  refine ⟨hv.start, ⟨fun d => if L d then ρ d else B, B, RankOk.block hv hF h⟩, hv.below, fun i hi d hd ho hn => hv.mranked i hi d (block_made_le hd) ho hn,
    fun x hx => Known.to_block (hv.builds x hx) (hb x hx), fun x hx => Known.to_block (hv.reads x hx) (hr x hx),
    fun d n hn hle hdc => ?_, fun x hx ht u hu hcu => ?_, fun x hx c T rhs he hm => hv.heads x (hsub x hx) c T rhs he (block_made_le hm),
    hv.pathsLt, fun st h' => hv.defsLt st (hdef st h'), fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hv.young d n hn hle hdc
    have hnL : ¬ L d := fun hL => hdc (hF.closed d hL).1
    refine ⟨by simp [Ctx.block, h1, hnL], ?_⟩
    simp only [Ctx.block, h2, hnL, not_false_eq_true, true_and,
      Bool.false_or, decide_eq_false_iff_not, not_or, not_forall]
    exact ⟨hdc, n, hn, by show ¬ n < s.next; change s.next ≤ n at hle; omega⟩
  · rw [block_isCall] at hcu
    exact Known.to_block (hv.calls x (hsub x hx) ht u hu hcu) (hc x hx ht u hu hcu)
  · refine Free.mono (fun u hu => ?_) (Free.or (hv.guards x (hsub x hx)) (hg x hx))
    exact unclosed_block rfl hu

end block

end Inox.Rules.Coverage.Gen
