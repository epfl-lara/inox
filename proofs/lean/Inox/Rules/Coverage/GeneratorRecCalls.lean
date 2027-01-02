/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorGuards
public import Inox.Rules.Coverage.GeneratorPaths

@[expose] public section

/-!
# The guards of the printed clauses that `rec` adds go through its path

A run of `rec` (and of the other functions of its mutual block) on the path `p` keeps the guarded clauses
that it is given first, and guards each printed clause that it adds (`hiddenTag` false) by a blocker that
goes through `p` (`Through`): `p` itself, the blocker of a path whose guard goes through `p`, or a merged
blocker, defined as the disjunction of blockers that go through `p` (`guards_levels`). The fact is purely
operational: it holds of every `Ops`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-! ## The statement -/

/-- `g` goes through `p`, by the paths `P` and the definitions `D`: `p` itself, the blocker of a path of a
guard that goes through `p`, or a merged blocker, defined as the disjunction of blockers that do. -/
inductive Through (P : List (SmtTerm × SmtTerm × SmtTerm × Tag)) (D : List (SmtTerm × Tag)) (p : SmtTerm) :
    SmtTerm → Prop
  | here : Through P D p p
  | path {g g' c : SmtTerm} {t : Tag} : (g, g', c, t) ∈ P → Through P D p g' → Through P D p g
  | merged {g : SmtTerm} {bl : List SmtTerm} {t : Tag} : (.eq (orC bl) g, t) ∈ D → (∀ b ∈ bl, Through P D p b) →
      Through P D p g

/-- The run of `m` from `s` keeps the guarded clauses, the paths and the definitions of `s` first, and
guards each printed clause that it adds by a blocker that goes through `p`. -/
def GuardsThrough (p : SmtTerm) {α : Type} (m : G α) (s : St) : Prop :=
  s.next ≤ (m s).2.next ∧ s.clauses.guarded <+: (m s).2.clauses.guarded ∧
    s.clauses.paths <+: (m s).2.clauses.paths ∧ s.clauses.defs <+: (m s).2.clauses.defs ∧
    ∀ x ∈ (m s).2.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = false →
      Through (m s).2.clauses.paths (m s).2.clauses.defs p x.1

/-! ## Through -/

section
variable {P P' : List (SmtTerm × SmtTerm × SmtTerm × Tag)} {D D' : List (SmtTerm × Tag)} {p q g : SmtTerm}

theorem Through.mono (h : Through P D p g) (hP : ∀ x ∈ P, x ∈ P') (hD : ∀ x ∈ D, x ∈ D') : Through P' D' p g := by
  induction h with
  | here => exact .here
  | path hr _ ih => exact .path (hP _ hr) ih
  | merged hd _ ih => exact .merged (hD _ hd) ih

theorem Through.trans (h : Through P D q g) (hq : Through P D p q) : Through P D p g := by
  induction h with
  | here => exact hq
  | path hr _ ih => exact .path hr ih
  | merged hd _ ih => exact .merged hd ih

end

/-- `g` goes through `p` in the clauses of `s`. -/
abbrev Thr (s : St) (p g : SmtTerm) : Prop := Through s.clauses.paths s.clauses.defs p g

/-- From `s` to `s'`: the symbols made, the guarded clauses, the paths and the definitions grow. -/
structure Grow (s s' : St) : Prop where
  next : s.next ≤ s'.next
  guarded : s.clauses.guarded <+: s'.clauses.guarded
  paths : s.clauses.paths <+: s'.clauses.paths
  defs : s.clauses.defs <+: s'.clauses.defs

theorem Grow.refl (s : St) : Grow s s := ⟨Nat.le_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem Grow.trans {s1 s2 s3 : St} (h : Grow s1 s2) (h' : Grow s2 s3) : Grow s1 s3 :=
  ⟨Nat.le_trans h.next h'.next, h.guarded.trans h'.guarded, h.paths.trans h'.paths, h.defs.trans h'.defs⟩

theorem Thr.mono {s s' : St} {p g : SmtTerm} (h : Thr s p g) (hg : Grow s s') : Thr s' p g :=
  Through.mono h (fun _ hx => hg.paths.subset hx) (fun _ hx => hg.defs.subset hx)

theorem nmem_drop_len {α : Type} {l : List α} {x : α} (h : x ∈ l.drop l.length) : False := by
  simp at h

/-- From `s` to `s'`, guarding the printed clauses added by blockers through `p`. -/
structure GR (p : SmtTerm) (s s' : St) : Prop where
  grow : Grow s s'
  thr : ∀ x ∈ s'.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = false → Thr s' p x.1

theorem GR.refl (p : SmtTerm) (s : St) : GR p s s := ⟨Grow.refl s, fun _ hx => (nmem_drop_len hx).elim⟩

theorem GR.trans {p : SmtTerm} {s1 s2 s3 : St} (h : GR p s1 s2) (h' : GR p s2 s3) : GR p s1 s3 := by
  refine ⟨h.grow.trans h'.grow, fun x hx hh => ?_⟩
  obtain ⟨t, ht⟩ := h'.grow.guarded
  rw [← ht] at hx
  rcases mem_drop_append' h.grow.guarded.length_le hx with hx | hx
  · exact (h.thr x hx hh).mono h'.grow
  · rw [ht] at hx; exact h'.thr x hx hh
where
  mem_drop_append' {α : Type} {l t : List α} {n : Nat} {x : α} (hn : n ≤ l.length)
      (hx : x ∈ (l ++ t).drop n) : x ∈ l.drop n ∨ x ∈ (l ++ t).drop l.length := by
    rw [List.drop_append_of_le_length hn] at hx
    rcases List.mem_append.mp hx with h | h
    · exact .inl h
    · exact .inr (by rw [List.drop_left]; exact h)

/-- A run on the path `q` that goes through `p` guards by blockers through `p`. -/
theorem GR.lift {p q : SmtTerm} {s s' : St} (h : GR q s s') (hq : Thr s p q) : GR p s s' :=
  ⟨h.grow, fun x hx hh => (h.thr x hx hh).trans (hq.mono h.grow)⟩

theorem gr_of_eq {p : SmtTerm} {s s' : St} (hn : s.next ≤ s'.next) (hg : s'.clauses.guarded = s.clauses.guarded)
    (hp : s.clauses.paths <+: s'.clauses.paths) (hd : s.clauses.defs <+: s'.clauses.defs) : GR p s s' :=
  ⟨⟨hn, hg ▸ List.prefix_refl _, hp, hd⟩, fun x hx => by rw [hg] at hx; simp at hx⟩

/-- Every run of `m` on the path `p`, from a state where the blockers that `A` says go through `p`, guards
by blockers through `p`, and gives what `Q` says. -/
def TK (p : SmtTerm) (A : SmtTerm → Prop) {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, (∀ g, A g → Thr s p g) → GR p s (m s).2 ∧ Q (m s).1

section
variable {p : SmtTerm} {A A' : SmtTerm → Prop}

theorem tk_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : TK p A (pure a : G α) Q :=
  fun s _ => ⟨GR.refl p s, h⟩

theorem tk_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop}
    (hm : TK p A m Q) (hf : ∀ a, Q a → TK p A (f a) R) : TK p A (m >>= f) R := fun s hs => by
  rw [run_bind]
  have h1 := hm s hs
  have h2 := hf _ h1.2 (m s).2 fun g hg => (hs g hg).mono h1.1.grow
  exact ⟨h1.1.trans h2.1, h2.2⟩

theorem TK.mono {α : Type} {m : G α} {Q R : α → Prop} (hm : TK p A m Q) (h : ∀ a, Q a → R a) : TK p A m R :=
  fun s hs => ⟨(hm s hs).1, h _ (hm s hs).2⟩

theorem TK.weaken {α : Type} {m : G α} {Q : α → Prop} (hm : TK p A m Q) (h : ∀ g, A g → A' g) : TK p A' m Q :=
  fun s hs => hm s fun g hg => hs g (h g hg)

/-- A run on a path `q`, `p` or one that `A` says. -/
theorem TK.lift {α : Type} {m : G α} {Q : α → Prop} {q : SmtTerm} (hm : ∀ s, GR q s (m s).2 ∧ Q (m s).1)
    (hq : q = p ∨ A q) : TK p A m Q := fun s hs =>
  ⟨(hm s).1.lift (by rcases hq with rfl | hq; exact .here; exact hs q hq), (hm s).2⟩

theorem tk_modifyC {f : Clauses → Clauses} (hg : ∀ c, (f c).guarded = c.guarded) (hp : ∀ c, (f c).paths = c.paths)
    (hd : ∀ c, (f c).defs = c.defs) : TK p A (G.modifyC f) (fun _ => True) := fun s _ => by
  rw [run_modifyC]
  exact ⟨gr_of_eq (Nat.le_refl _) (hg _) (by rw [hp]; exact List.prefix_refl _) (by rw [hd]; exact List.prefix_refl _), trivial⟩

theorem tk_get : TK p A (get : G St) (fun _ => True) := fun s _ => by rw [run_get]; exact ⟨GR.refl p s, trivial⟩

theorem tk_fresh (pfx : String) (T : SmtType) : TK p A (G.fresh o pfx T) (fun _ => True) := fun s _ => by
  rw [run_fresh]
  exact ⟨gr_of_eq (by simp) rfl (List.prefix_refl _) (List.prefix_refl _), trivial⟩

theorem tk_guarded {b e : SmtTerm} {t : Tag} (hb : b = p ∨ A b) : TK p A (G.guarded b e t) (fun _ => True) :=
  fun s hs => by
  refine ⟨⟨⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, List.prefix_refl _, List.prefix_refl _⟩, fun x hx _ => ?_⟩, trivial⟩
  change x ∈ (s.clauses.guarded ++ [(b, e, t)]).drop s.clauses.guarded.length at hx
  rw [List.drop_left] at hx
  simp only [List.mem_singleton] at hx
  subst hx
  rcases hb with rfl | hb
  · exact .here
  · exact hs b hb

theorem tk_defn (e : SmtTerm) (t : Tag) : TK p A (G.defn e t) (fun _ => True) := fun _ _ =>
  ⟨⟨⟨Nat.le_refl _, List.prefix_refl _, List.prefix_refl _, ⟨[(e, t)], rfl⟩⟩, fun _ hx => (nmem_drop_len hx).elim⟩, trivial⟩

theorem tk_meaning (l r : SmtTerm) : TK p A (G.meaning l r) (fun _ => True) := by
  unfold G.meaning; split
  · exact tk_pure trivial
  · exact tk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem tk_outside (e : SmtTerm) : TK p A (G.outside e) (fun _ => True) :=
  tk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem tk_floor (e : SmtTerm) (T : SmtType) : TK p A (G.floor o e T) (fun _ => True) :=
  tk_bind (tk_outside e) fun _ _ => by split; exact tk_pure trivial; exact tk_fresh _ _

theorem tk_define (g id c : SmtTerm) (cs role : String) : TK p A (G.define g id c cs role) (fun _ => True) :=
  tk_bind (Q := fun _ => True) (fun _ _ => ⟨⟨⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩,
    fun _ hx => (nmem_drop_len hx).elim⟩, trivial⟩) fun _ _ => tk_meaning _ _

/-- **A path defines a blocker through `p`**, where its guard goes through `p`. -/
theorem tk_define_bind {β : Type} {g id c : SmtTerm} {cs role : String} {k : G β} {R : β → Prop}
    (hg : g = p ∨ A g) (hk : TK p (fun x => A x ∨ x = id) k R) :
    TK p A (G.define g id c cs role >>= fun _ => k) R := by
  unfold G.define
  rw [bind_assoc]
  intro s hs
  rw [run_bind]
  generalize hs1 : (G.modifyC (fun c' => { c' with paths := c'.paths ++ [(id, g, c, (cs, role))] }) s).2 = s1
  have hrow : (id, g, c, (cs, role)) ∈ s1.clauses.paths := by
    rw [← hs1]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have g1 : GR p s s1 := by
    rw [← hs1]
    exact ⟨⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩, fun _ hx => (nmem_drop_len hx).elim⟩
  have hs1' : ∀ x, A x → Thr s1 p x := fun x hx => (hs x hx).mono g1.grow
  have hthr : Thr s1 p id := .path hrow (by rcases hg with rfl | hg; exact .here; exact hs1' g hg)
  have h2 := tk_bind (tk_meaning (A := fun x => A x ∨ x = id) id (andC [g, c])) (fun _ _ => hk) s1
    (fun x hx => by rcases hx with hx | rfl; exact hs1' x hx; exact hthr)
  exact ⟨g1.trans h2.1, h2.2⟩

theorem tk_failure {g : SmtTerm} (c : SmtTerm) (cs : String) (hg : g = p ∨ A g) :
    TK p A (G.failure o g c cs) (fun _ => True) := by
  unfold G.failure
  split
  · exact tk_guarded hg
  · exact tk_bind (tk_fresh _ _) fun _ _ => tk_bind (tk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      fun _ _ => tk_bind (tk_guarded hg) fun _ _ => tk_bind (tk_meaning _ _) fun _ _ => tk_defn _ _

theorem tk_own {α : Type} {m : G α} {Q : α → Prop} (hm : TK p A m Q) : TK p A (G.own m) Q := fun s hs => by
  obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, hQ⟩ := hm { s with builds := [], reads := [] } hs
  exact ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, hQ⟩

theorem tk_mapM {α β : Type} {f : α → G β} :
    ∀ {l : List α}, (∀ a ∈ l, TK p A (f a) (fun _ => True)) → TK p A (l.mapM f) (fun _ => True)
  | [], _ => tk_pure trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact tk_bind (h a (by simp)) fun _ _ =>
      tk_bind (tk_mapM fun a ha => h a (by simp [ha])) fun _ _ => tk_pure trivial

theorem tk_mapArgsM {r : SmtTerm → G SmtTerm} {e : SmtTerm} (hr : ∀ a, TK p A (r a) (fun _ => True)) :
    TK p A (mapArgsM r e) (fun _ => True) := by
  unfold mapArgsM
  exact tk_bind (tk_mapM fun a _ => hr a) fun _ _ => tk_pure trivial

theorem tk_recOp {r : SmtTerm → G SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a, TK p A (r a) (fun _ => True)) : TK p A (recOp o r p fs e) (fun _ => True) := by
  unfold recOp
  refine tk_bind (tk_mapArgsM hr) fun res _ => ?_
  split
  · split
    · exact tk_pure trivial
    · split
      · exact tk_bind (tk_failure _ _ (.inl rfl)) fun _ _ => tk_pure trivial
      · exact tk_pure trivial
  · exact tk_pure trivial

theorem tk_noteBuild (cls : Option SmtTerm) (v res : SmtTerm) : TK p A (G.noteBuild cls v res) (fun _ => True) := by
  unfold G.noteBuild; split
  · exact fun _ _ => ⟨gr_of_eq (Nat.le_refl _) rfl (List.prefix_refl _) (List.prefix_refl _), trivial⟩
  · exact tk_pure trivial

theorem tk_notePolarized (d : SmtTerm) (k : Option Bool) : TK p A (G.notePolarized o d k) (fun _ => True) := by
  unfold G.notePolarized; split
  · exact fun _ _ => ⟨gr_of_eq (Nat.le_refl _) rfl (List.prefix_refl _) (List.prefix_refl _), trivial⟩
  · exact tk_pure trivial

theorem tk_typing (q' re : SmtTerm) (t : QTyping) : TK p A (G.typing q' re t) (fun _ => True) :=
  tk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem tk_recCons {r : SmtTerm → G SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a, TK p A (r a) (fun _ => True)) : TK p A (recCons o r p fs e) (fun _ => True) := by
  unfold recCons
  refine tk_bind (tk_mapArgsM hr) fun res _ => ?_
  refine tk_bind (tk_fresh _ _) fun v _ => ?_
  refine tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_bind (tk_meaning _ _) fun _ _ =>
    tk_bind (tk_noteBuild _ _ _) fun _ _ => ?_
  split
  · split
    · exact tk_pure trivial
    · split
      · exact tk_bind (hr _) fun c _ => tk_bind (tk_failure _ _ (.inl rfl)) fun _ _ => tk_pure trivial
      · exact tk_pure trivial
  · exact tk_pure trivial

theorem tk_readValue (re : SmtTerm) : TK p A (G.readValue o p re) (fun _ => True) := by
  unfold G.readValue
  split
  · exact tk_pure trivial
  · exact tk_bind (tk_fresh _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ =>
      tk_bind (tk_meaning _ _) fun _ _ => tk_pure trivial

theorem tk_quotRep (re : SmtTerm) : TK p A (quotRep o p re) (fun _ => True) := by
  unfold quotRep
  refine tk_bind tk_get fun st _ => ?_
  split
  · exact tk_pure trivial
  · split
    · exact tk_pure trivial
    · exact tk_bind (tk_fresh _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ =>
        tk_bind (tk_meaning _ _) fun _ _ => tk_bind (tk_readValue _) fun _ _ =>
        tk_bind (Q := fun _ => True) (fun _ _ => ⟨gr_of_eq (Nat.le_refl _) rfl (List.prefix_refl _) (List.prefix_refl _), trivial⟩)
          fun _ _ => tk_pure trivial

theorem tk_recTruth {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {fs : List SmtTerm}
    {e : SmtTerm} {pol : Option Bool} (hr : ∀ a, TK p A (r a) (fun _ => True))
    (hq : ∀ a q, TK p A (rq a q) (fun _ => True)) : TK p A (recTruth o r rq p fs e pol) (fun _ => True) := by
  unfold recTruth
  refine tk_bind (tk_recOp hr) fun call _ => ?_
  split
  · exact tk_pure trivial
  · split
    · exact tk_bind (hq _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial
    · exact tk_bind (hq _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial
    · exact tk_bind (hq _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ =>
        tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial

theorem tk_recTail {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {fs : List SmtTerm}
    {e : SmtTerm} {pol : Option Bool} (hr : ∀ a, TK p A (r a) (fun _ => True))
    (hq : ∀ a q, TK p A (rq a q) (fun _ => True)) : TK p A (recTail o r rq p fs e pol) (fun _ => True) := by
  unfold recTail
  split
  · exact tk_bind (hr _) fun x' _ => tk_bind (tk_quotRep x') fun _ _ => tk_pure trivial
  · split
    · exact tk_recTruth hr hq
    · split
      · exact tk_recCons hr
      · exact tk_recOp hr

theorem tk_letBound (re : SmtTerm) : TK p A (letBound o p re) (fun _ => True) := by
  unfold letBound
  split
  · exact tk_pure trivial
  · exact tk_bind (tk_fresh _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ =>
      tk_bind (tk_meaning _ _) fun _ _ => tk_pure trivial

theorem tk_quant (q' : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (f : SmtTerm) :
    TK p A (G.quant q' pol inst f) (fun _ => True) :=
  tk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem tk_recForall {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hr : ∀ a pol', TK p A (r p a pol') (fun _ => True)) : TK p A (recForall o r p e pol) (fun _ => True) := by
  unfold recForall
  refine tk_bind (tk_mapM fun a _ => hr a _) fun _ _ => ?_
  refine tk_bind (tk_mapM fun x _ => ?_) fun _ _ => tk_pure trivial
  dsimp only
  split
  · exact hr _ _
  · split
    · exact tk_bind (tk_quant _ _ _ _) fun _ _ => tk_pure trivial
    · exact tk_bind (tk_fresh _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ =>
        tk_bind (tk_meaning _ _) fun _ _ => tk_bind (tk_quant _ _ _ _) fun _ _ => tk_pure trivial
    · exact tk_bind (tk_fresh _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ =>
        tk_bind (tk_meaning _ _) fun _ _ => tk_bind (tk_fresh _ _) fun _ _ =>
        tk_bind (tk_defn _ _) fun _ _ => tk_bind (tk_quant _ _ _ _) fun _ _ =>
        tk_bind (tk_quant _ _ _ _) fun _ _ => tk_pure trivial


theorem tk_noteFailure (f : SmtTerm) : TK p A (G.noteFailure f) (fun _ => True) :=
  tk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **A merged blocker goes through `p`**, where the blockers of its disjunction do. -/
theorem tk_defnOr_bind {β : Type} {bl : List SmtTerm} {g : SmtTerm} {t : Tag} {k : G β} {R : β → Prop}
    (hbl : ∀ b ∈ bl, b = p ∨ A b) (hk : TK p (fun x => A x ∨ x = g) k R) :
    TK p A (G.defn (.eq (orC bl) g) t >>= fun _ => k) R := by
  intro s hs
  rw [run_bind]
  have g1 := (tk_defn (p := p) (A := A) (.eq (orC bl) g) t s hs).1
  generalize hs1 : (G.defn (.eq (orC bl) g) t s).2 = s1 at g1
  have hd : (SmtTerm.eq (orC bl) g, t) ∈ s1.clauses.defs := by
    rw [← hs1]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hs1' : ∀ x, A x → Thr s1 p x := fun x hx => (hs x hx).mono g1.grow
  have hthr : Thr s1 p g := .merged hd fun b hb => by
    rcases hbl b hb with rfl | hb; exact .here; exact hs1' b hb
  have h2 := hk s1 fun x hx => by rcases hx with hx | rfl; exact hs1' x hx; exact hthr
  exact ⟨g1.trans h2.1, h2.2⟩

theorem tk_mergedArg {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a s, GR q s (r q a s).2)
    {cond bm ta ea : SmtTerm} (hbm : bm = p ∨ A bm) : TK p A (G.mergedArg o r cond bm ta ea) (fun _ => True) := by
  unfold G.mergedArg
  refine tk_bind (TK.lift (Q := fun _ => True) (fun s => ⟨hr bm _ s, trivial⟩) hbm) fun a _ => ?_
  split
  · exact tk_pure trivial
  · split
    · exact tk_pure trivial
    · exact tk_bind (tk_fresh _ _) fun _ _ => tk_bind (tk_guarded hbm) fun _ _ =>
        tk_bind (tk_meaning _ _) fun _ _ => tk_pure trivial

theorem tk_mergedBlocker_bind {β : Type} {mb : List (List SmtTerm × SmtTerm)} {bl : List SmtTerm}
    {k : SmtTerm × List (List SmtTerm × SmtTerm) → G β} {R : β → Prop}
    (hbl : ∀ b ∈ bl, b = p ∨ A b) (hmb : ∀ y ∈ mb, y.2 = p ∨ A y.2)
    (hk : ∀ bm mb' (B : SmtTerm → Prop), (∀ g, A g → B g) → (bm = p ∨ B bm) → (∀ y ∈ mb', y.2 = p ∨ B y.2) →
      TK p B (k (bm, mb')) R) :
    TK p A (G.mergedBlocker o mb bl >>= k) R := by
  unfold G.mergedBlocker
  split
  · next bl' b h =>
    rw [pure_bind]
    exact hk b mb A (fun _ h => h) (hmb _ (List.mem_of_find?_eq_some h)) hmb
  · rw [bind_assoc]
    refine tk_bind (tk_fresh _ _) fun b _ => ?_
    rw [bind_assoc]
    refine tk_defnOr_bind hbl ?_
    rw [bind_assoc]
    refine tk_bind (tk_meaning _ _) fun _ _ => ?_
    rw [pure_bind]
    refine hk _ _ _ (fun _ h => .inl h) (.inr (.inr rfl)) fun y hy => ?_
    rcases List.mem_append.mp hy with hy | hy
    · exact (hmb y hy).imp id .inl
    · simp only [List.mem_singleton] at hy; subst hy; exact .inr (.inr rfl)

/-- **The merge loop guards by blockers through `p`**, where the blockers of the pairs to merge and those
made before go through `p`, and keeps the guards and the tags of the clauses of the branches. -/
theorem tk_mergeLoop {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a s, GR q s (r q a s).2)
    (cond : SmtTerm) (ms0 : List (SmtTerm × SmtTerm)) :
    ∀ (A : SmtTerm → Prop) (k : Nat) (ms : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
      (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)),
      (∀ y ∈ ms, ∀ b ∈ y.1.2 ++ y.2.2, b = p ∨ A b) → (∀ y ∈ mb, y.2 = p ∨ A y.2) →
      TK p A (G.mergeLoop o r cond ms0 k ms mb T E)
        (fun TE => ∀ x ∈ TE.1 ++ TE.2, ∃ y ∈ T ++ E, y.1 = x.1 ∧ y.2.2 = x.2.2)
  | _, 0, _, _, T, E, _, _ => by unfold G.mergeLoop; exact tk_pure fun x hx => ⟨x, hx, rfl, rfl⟩
  | _, _ + 1, [], _, T, E, _, _ => by unfold G.mergeLoop; exact tk_pure fun x hx => ⟨x, hx, rfl, rfl⟩
  | A, k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, hms, hmb => by
    have hrest : ∀ y ∈ rest, ∀ b ∈ y.1.2 ++ y.2.2, b = p ∨ A b := fun y hy => hms y (List.mem_cons_of_mem _ hy)
    have hhead := hms _ List.mem_cons_self
    unfold G.mergeLoop
    refine tk_bind tk_get fun _ _ => ?_
    dsimp only
    split
    · exact tk_mergeLoop hr cond ms0 A k rest mb T E hrest hmb
    refine tk_bind (tk_fresh _ _) fun v _ => ?_
    refine tk_mergedBlocker_bind (fun b hb => hhead b (List.mem_eraseDups.mp hb)) hmb
      fun bm mb' B hAB hbm hmb' => ?_
    dsimp only
    refine tk_bind (tk_mapM fun _ _ => tk_mergedArg hr hbm) fun args _ => ?_
    refine tk_bind (tk_guarded hbm) fun _ _ => tk_bind (tk_meaning _ _) fun _ _ => ?_
    refine (tk_mergeLoop hr cond ms0 B k _ mb' _ _ ?_ hmb').mono fun TE h x hx => ?_
    · intro y hy b hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (hrest z hz b hb).imp id (hAB b)
    · obtain ⟨y, hy, h1, h2⟩ := h x hx
      have key : ∀ {c w : SmtTerm} {gs : List (SmtTerm × SmtTerm × Tag)}, y ∈ replaceCall c w gs →
          ∃ z ∈ gs, z.1 = y.1 ∧ z.2.2 = y.2.2 := by
        intro c w gs hy
        unfold replaceCall at hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        refine ⟨z, hz, ?_⟩
        split <;> exact ⟨rfl, rfl⟩
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨z, hz, h3, h4⟩ := key hy
        exact ⟨z, List.mem_append_left _ hz, h3.trans h1, h4.trans h2⟩
      · obtain ⟨z, hz, h3, h4⟩ := key hy
        exact ⟨z, List.mem_append_right _ hz, h3.trans h1, h4.trans h2⟩

/-- What the merge of the calls does from `s` to `s'`, where the clauses of the branches are those from the
`k0`-th: it keeps the clauses before them, grows the paths and the definitions, and guards the printed
clauses from the `k0`-th by blockers through `p`, where those of `s` are. -/
structure MergeT (p : SmtTerm) (k0 : Nat) (s s' : St) : Prop where
  next : s.next ≤ s'.next
  take : s'.clauses.guarded.take k0 = s.clauses.guarded.take k0
  paths : s.clauses.paths <+: s'.clauses.paths
  defs : s.clauses.defs <+: s'.clauses.defs
  thr : ∀ x ∈ s'.clauses.guarded.drop k0, hiddenTag x.2.2 = false → Thr s' p x.1

end

theorem mergeCalls_thr {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a s, GR q s (r q a s).2)
    (cond p : SmtTerm) {k0 k1 : Nat} (s : St) (h01 : k0 ≤ k1) (h1 : k1 ≤ s.clauses.guarded.length)
    (hT : ∀ y ∈ s.clauses.guarded.drop k0, hiddenTag y.2.2 = false → Thr s p y.1) :
    MergeT p k0 s (G.mergeCalls o r cond k0 k1 s).2 := by
  unfold G.mergeCalls
  rw [run_bind, run_get]
  dsimp only
  split
  · rw [run_pure]
    exact ⟨Nat.le_refl _, rfl, List.prefix_refl _, List.prefix_refl _, hT⟩
  rw [run_bind, run_modifyC, run_bind]
  have hk0 : (s.clauses.guarded.take k0).length = k0 := by simp; omega
  have hsub : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0) ++ s.clauses.guarded.drop k1,
      x ∈ s.clauses.guarded.drop k0 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_of_mem_take hx
    · have : s.clauses.guarded.drop k1 = (s.clauses.guarded.drop k0).drop (k1 - k0) := by
        rw [List.drop_drop]; congr 1; omega
      rw [this] at hx; exact List.mem_of_mem_drop hx
  have hms : ∀ y ∈ toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1),
      ∀ b ∈ y.1.2 ++ y.2.2, b = p ∨ Thr s p b := by
    intro y hy b hb
    obtain ⟨h1, h2⟩ := mem_toMerge hy
    refine .inr ?_
    have blk : ∀ {gs : List (SmtTerm × SmtTerm × Tag)} {x : SmtTerm × List SmtTerm}, x ∈ callsOf o gs →
        ∀ b ∈ x.2, ∃ z ∈ gs, hiddenTag z.2.2 = false ∧ z.1 = b := by
      intro gs x hx b hb
      unfold callsOf at hx
      dsimp only at hx
      obtain ⟨fi, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hb)
      obtain ⟨z, hz, hq'z⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq').1
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq'z
      have hz' := List.mem_filter.mp hz
      exact ⟨z, hz'.1, by simpa using hz'.2, rfl⟩
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨z, hz, hh, rfl⟩ := blk h1 b hb
      exact hT z (hsub z (List.mem_append_left _ hz)) hh
    · obtain ⟨z, hz, hh, rfl⟩ := blk h2 b hb
      exact hT z (hsub z (List.mem_append_right _ hz)) hh
  obtain ⟨h, hTE⟩ := tk_mergeLoop (p := p) hr cond s.clauses.meanings (fun g => Thr s p g) _ _ []
    ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1) hms (by simp)
    { s with clauses := { s.clauses with guarded := s.clauses.guarded.take k0 } } (fun g hg => hg)
  generalize G.mergeLoop o r cond s.clauses.meanings _ _ [] _ _ _ = L at h hTE
  obtain ⟨⟨T', E'⟩, sL⟩ := L
  dsimp only at h hTE ⊢
  rw [run_modifyC]
  dsimp only
  refine ⟨h.grow.next, ?_, h.grow.paths, h.grow.defs, fun x hx hh => ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.take_left' hk0]
  · rw [List.append_assoc, List.append_assoc, List.drop_left' hk0] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, h1, h2⟩ := hTE x (List.mem_append_left _ hx)
      rw [← h1]
      exact Through.mono (hT y (hsub y hy) (h2 ▸ hh)) (fun _ hz => h.grow.paths.subset hz) (fun _ hz => h.grow.defs.subset hz)
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, h1, h2⟩ := hTE x (List.mem_append_right _ hx)
        rw [← h1]
        exact Through.mono (hT y (hsub y hy) (h2 ▸ hh)) (fun _ hz => h.grow.paths.subset hz)
          (fun _ hz => h.grow.defs.subset hz)
      · rw [← hk0] at hx
        exact h.thr x hx hh

/-- **The tail of the case of a conditional**: the branches, each followed by its last clause, then the
merge of their calls from the clauses of the first branch on, then the rest. -/
theorem tk_iteTail {p : SmtTerm} {A : SmtTerm → Prop} {α β γ : Type} {m1 : G α} {f1 : α → G Unit} {m2 : G β}
    {f2 : β → G Unit} {fin : α → β → G γ} {R : γ → Prop} (mc : Nat → Nat → G Unit)
    (h1 : TK p A m1 (fun _ => True)) (hf1 : ∀ a, TK p A (f1 a) (fun _ => True))
    (h2 : TK p A m2 (fun _ => True)) (hf2 : ∀ b, TK p A (f2 b) (fun _ => True))
    (hfin : ∀ a b, TK p A (fin a b) R)
    (hmc : ∀ k0 k1 (s : St), k0 ≤ k1 → k1 ≤ s.clauses.guarded.length →
      (∀ y ∈ s.clauses.guarded.drop k0, hiddenTag y.2.2 = false → Thr s p y.1) → MergeT p k0 s (mc k0 k1 s).2) :
    TK p A (get >>= fun (st : St) => m1 >>= fun a => f1 a >>= fun _ => get >>= fun (st2 : St) =>
      m2 >>= fun b => f2 b >>= fun _ => mc st.clauses.guarded.length st2.clauses.guarded.length >>= fun _ =>
        fin a b) R := by
  intro s hs
  simp only [run_bind, run_get]
  have hA : ∀ {s s' : St}, (∀ g, A g → Thr s p g) → GR p s s' → ∀ g, A g → Thr s' p g :=
    fun h g g' hg' => (h g' hg').mono g.grow
  obtain ⟨g1, -⟩ := h1 s hs
  obtain ⟨g2, -⟩ := hf1 (m1 s).1 (m1 s).2 (hA hs g1)
  have hs2 := hA (hA hs g1) g2
  have g12 := g1.trans g2
  generalize (f1 (m1 s).1 (m1 s).2).2 = s2 at g2 hs2 g12 ⊢
  obtain ⟨g3, -⟩ := h2 s2 hs2
  obtain ⟨g4, -⟩ := hf2 (m2 s2).1 (m2 s2).2 (hA hs2 g3)
  have g14 := g12.trans (g3.trans g4)
  have g34 := g3.trans g4
  generalize (f2 (m2 s2).1 (m2 s2).2).2 = s4 at g4 g14 g34 ⊢
  have hm := hmc s.clauses.guarded.length s2.clauses.guarded.length s4 g12.grow.guarded.length_le
    g34.grow.guarded.length_le g14.thr
  have g5 : GR p s (mc s.clauses.guarded.length s2.clauses.guarded.length s4).2 := by
    refine ⟨⟨Nat.le_trans g14.grow.next hm.next, ?_, g14.grow.paths.trans hm.paths, g14.grow.defs.trans hm.defs⟩,
      hm.thr⟩
    have : s.clauses.guarded = (mc s.clauses.guarded.length s2.clauses.guarded.length s4).2.clauses.guarded.take
        s.clauses.guarded.length := by
      rw [hm.take]; obtain ⟨t, ht⟩ := g14.grow.guarded; rw [← ht, List.take_left]
    have h' := List.take_prefix s.clauses.guarded.length
      (mc s.clauses.guarded.length s2.clauses.guarded.length s4).2.clauses.guarded
    rwa [← this] at h'
  obtain ⟨g6, hR⟩ := hfin (m1 s).1 (m2 s2).1 _ (hA hs g5)
  exact ⟨g5.trans g6, hR⟩

/-- **Each run of the generator guards its printed clauses by blockers through its path.** -/
theorem tk_levels (o : Ops) : ∀ n : Nat,
    (∀ p fs e pol s, GR p s (rec o n p fs e pol s).2) ∧
    (∀ p fs ms b pol s, GR p s (recLets o n p fs ms b pol s).2) ∧
    (∀ p fs ps pol s, GR p s (recAnd o n p fs ps pol s).2) ∧
    (∀ r p fs xs pol s, GR p s (andChain o n r p fs xs pol s).2) ∧
    (∀ p fs ps pol s, GR p s (recOr o n p fs ps pol s).2) ∧
    (∀ r p fs xs pol s, GR p s (orChain o n r p fs xs pol s).2) := by
  suffices h : ∀ n : Nat,
      (∀ p fs e pol, TK p (fun _ => False) (rec o n p fs e pol) (fun _ => True)) ∧
      (∀ p fs ms b pol, TK p (fun _ => False) (recLets o n p fs ms b pol) (fun _ => True)) ∧
      (∀ p fs ps pol, TK p (fun _ => False) (recAnd o n p fs ps pol) (fun _ => True)) ∧
      (∀ r p fs xs pol, TK p (fun _ => False) (andChain o n r p fs xs pol) (fun _ => True)) ∧
      (∀ p fs ps pol, TK p (fun _ => False) (recOr o n p fs ps pol) (fun _ => True)) ∧
      (∀ r p fs xs pol, TK p (fun _ => False) (orChain o n r p fs xs pol) (fun _ => True)) by
    intro n
    have hn := h n
    have z : ∀ {s : St} {p : SmtTerm}, ∀ g, (fun _ => False) g → Thr s p g := fun _ h => h.elim
    exact ⟨fun p fs e pol s => (hn.1 p fs e pol s z).1, fun p fs ms b pol s => (hn.2.1 p fs ms b pol s z).1,
      fun p fs ps pol s => (hn.2.2.1 p fs ps pol s z).1, fun r p fs xs pol s => (hn.2.2.2.1 r p fs xs pol s z).1,
      fun p fs ps pol s => (hn.2.2.2.2.1 p fs ps pol s z).1, fun r p fs xs pol s => (hn.2.2.2.2.2 r p fs xs pol s z).1⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun p fs e pol => ?_, fun p fs ms b pol => ?_, fun p fs ps pol => ?_,
      fun r p fs xs pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
    · rw [rec]; exact tk_floor _ _
    · rw [recLets]; exact tk_floor _ _
    · rw [recAnd]; exact tk_floor _ _
    · rw [andChain]; exact tk_bind (tk_floor _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial
    · rw [recOr]; exact tk_floor _ _
    · rw [orChain]; exact tk_bind (tk_floor _ _) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial
  | succ n ih =>
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := ih
    have R : ∀ {p q : SmtTerm} {A : SmtTerm → Prop} fs e pol, (q = p ∨ A q) →
        TK p A (rec o n q fs e pol) (fun _ => True) := fun fs e pol hq =>
      TK.lift (fun s => hrec _ fs e pol s fun _ h => h.elim) hq
    refine ⟨fun p fs e pol => ?_, fun p fs ms b pol => ?_, fun p fs ps pol => ?_,
      fun r p fs xs pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact tk_bind (tk_outside e) fun _ _ => tk_pure trivial
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact tk_bind (tk_outside e) fun _ _ => tk_pure trivial
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact tk_bind (tk_fresh _ _) fun f _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ =>
              tk_bind (tk_meaning _ _) fun _ _ => tk_bind (tk_noteFailure _) fun _ _ =>
              tk_bind (tk_defn _ _) fun _ _ => tk_bind (tk_fresh _ _) fun h _ =>
              tk_define_bind (.inl rfl) <|
              tk_bind (R fs c _ (.inr (.inr rfl))) fun _ _ =>
              tk_bind (tk_guarded (.inr (.inr rfl))) fun _ _ => R fs b pol (.inl rfl)
          · split
            · exact tk_bind (R fs c _ (.inl rfl)) fun c' _ => tk_bind (tk_failure c' _ (.inl rfl)) fun _ _ =>
                R fs b pol (.inl rfl)
            · exact tk_bind (tk_fresh _ _) fun f _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ =>
                tk_bind (tk_meaning _ _) fun _ _ => tk_bind (tk_noteFailure _) fun _ _ =>
                tk_bind (tk_defn _ _) fun _ _ => tk_bind (tk_fresh _ _) fun h _ => tk_bind (tk_fresh _ _) fun fl _ =>
                tk_define_bind (.inl rfl) <| tk_define_bind (.inl rfl) <|
                tk_bind (R fs c _ (.inr (.inl (.inr rfl)))) fun _ _ =>
                tk_bind (tk_guarded (.inr (.inl (.inr rfl)))) fun _ _ =>
                tk_bind (R fs c _ (.inr (.inr rfl))) fun _ _ =>
                tk_bind (tk_guarded (.inr (.inr rfl))) fun _ _ => R fs b pol (.inl rfl)
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        exact hlets p fs marks b pol
      | none =>
      dsimp only
      cases e
      all_goals try dsimp only
      all_goals first
        | exact tk_recTail (fun a => R fs a none (.inl rfl)) (fun a q => R fs a q (.inl rfl))
        | skip
      case eq a b =>
        cases hq : o.quotEq (.eq a b)
        rotate_left
        · exact tk_bind (R fs a none (.inl rfl)) fun re1 _ => tk_bind (R fs b none (.inl rfl)) fun re2 _ =>
            tk_bind (tk_fresh _ _) fun qe _ =>
            tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_bind (tk_meaning _ _) fun _ _ =>
            tk_bind (R fs _ none (.inl rfl)) fun r1 _ => tk_bind (R fs _ none (.inl rfl)) fun r2 _ =>
            tk_bind (R fs _ _ (.inl rfl)) fun d _ => tk_bind (tk_notePolarized _ _) fun _ _ =>
            tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_bind (tk_typing _ _ _) fun _ _ =>
            tk_pure trivial
        · exact tk_recTail (fun a => R fs a none (.inl rfl)) (fun a q => R fs a q (.inl rfl))
      case not x =>
        split
        · exact tk_recForall fun a pol' => R fs a pol' (.inl rfl)
        · exact tk_bind (hrec p fs x _) fun _ _ => tk_pure trivial
      case imp l r =>
        split
        · exact hor p fs _ pol
        · exact tk_bind (hrec p fs l none) fun _ _ => tk_bind (hrec p fs r none) fun _ _ => tk_pure trivial
      case and => exact hand p fs _ pol
      case or => exact hor p fs _ pol
      case ite c t el =>
        split
        · exact tk_pure trivial
        · refine tk_bind (tk_fresh _ _) fun b1 _ => tk_bind (tk_fresh _ _) fun b2 _ =>
            tk_bind (tk_fresh _ _) fun r _ => ?_
          refine tk_bind (R fs c none (.inl rfl)) fun c' _ => ?_
          refine tk_define_bind (.inl rfl) (tk_define_bind (.inl rfl) ?_)
          exact tk_iteTail (fun k0 k1 => G.mergeCalls o (fun q a => rec o n q [] a none) b1 k0 k1)
            (tk_own (R _ t pol (.inr (.inl (.inr rfl))))) (fun _ => tk_guarded (.inr (.inl (.inr rfl))))
            (tk_own (R _ el pol (.inr (.inr rfl)))) (fun _ => tk_guarded (.inr (.inr rfl)))
            (fun _ _ => tk_bind (tk_meaning _ _) fun _ _ => tk_pure trivial)
            (fun k0 k1 s h01 h1 hT => mergeCalls_thr (fun q a s => (hrec q [] a none s fun _ h => h.elim).1)
              b1 p s h01 h1 hT)
    · cases ms with
      | nil => rw [recLets]; exact hrec p fs b pol
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets p fs ms b pol
        · exact tk_bind (hrec p fs _ none) fun re _ => tk_bind (tk_letBound re) fun _ _ => hlets p fs ms _ pol
    · rw [recAnd]
      split
      · exact tk_pure trivial
      · exact tk_bind (tk_fresh _ _) fun r _ => tk_bind (hachain r p fs _ pol) fun _ _ =>
          tk_bind (tk_meaning _ _) fun _ _ => tk_pure trivial
    · cases xs with
      | nil => rw [andChain]; exact tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          exact tk_bind (hrec p fs x pol) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          refine tk_bind (hrec p fs x _) fun x' _ => tk_bind (tk_fresh _ _) fun b _ => ?_
          refine tk_define_bind (.inl rfl) (tk_bind (tk_guarded (.inl rfl)) fun _ _ => ?_)
          exact tk_bind (TK.lift (Q := fun _ => True) (fun s => hachain r b _ (y :: ys) pol s fun _ h => h.elim) (.inr (.inr rfl)))
            fun _ _ => tk_pure trivial
    · rw [recOr]
      split
      · exact tk_pure trivial
      · exact tk_bind (tk_fresh _ _) fun r _ => tk_bind (hochain r p fs _ pol) fun _ _ =>
          tk_bind (tk_meaning _ _) fun _ _ => tk_pure trivial
    · cases xs with
      | nil => rw [orChain]; exact tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          exact tk_bind (hrec p fs x pol) fun _ _ => tk_bind (tk_guarded (.inl rfl)) fun _ _ => tk_pure trivial
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          refine tk_bind (hrec p fs x _) fun x' _ => tk_bind (tk_fresh _ _) fun b _ => ?_
          refine tk_define_bind (.inl rfl) (tk_bind (tk_guarded (.inl rfl)) fun _ _ => ?_)
          exact tk_bind (TK.lift (Q := fun _ => True) (fun s => hochain r b _ (y :: ys) pol s fun _ h => h.elim) (.inr (.inr rfl)))
            fun _ _ => tk_pure trivial

/-- **The guards of the printed clauses that `rec` adds go through its path**: every run of the generator
keeps the guarded clauses, the paths and the definitions that it is given first, and guards each printed
clause that it adds by `p`, the blocker of a path through `p`, or a merged blocker over such. -/
theorem guards_levels (o : Ops) : ∀ n : Nat,
    (∀ p fs e pol s, GuardsThrough p (rec o n p fs e pol) s) ∧
    (∀ p fs ms b pol s, GuardsThrough p (recLets o n p fs ms b pol) s) ∧
    (∀ p fs ps pol s, GuardsThrough p (recAnd o n p fs ps pol) s) ∧
    (∀ r p fs xs pol s, GuardsThrough p (andChain o n r p fs xs pol) s) ∧
    (∀ p fs ps pol s, GuardsThrough p (recOr o n p fs ps pol) s) ∧
    (∀ r p fs xs pol s, GuardsThrough p (orChain o n r p fs xs pol) s) := fun n =>
  have h := tk_levels o n
  have c : ∀ {p : SmtTerm} {s s' : St}, GR p s s' → s.next ≤ s'.next ∧ s.clauses.guarded <+: s'.clauses.guarded ∧
      s.clauses.paths <+: s'.clauses.paths ∧ s.clauses.defs <+: s'.clauses.defs ∧
      ∀ x ∈ s'.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = false →
        Through s'.clauses.paths s'.clauses.defs p x.1 :=
    fun g => ⟨g.grow.next, g.grow.guarded, g.grow.paths, g.grow.defs, g.thr⟩
  ⟨fun p fs e pol s => c (h.1 p fs e pol s), fun p fs ms b pol s => c (h.2.1 p fs ms b pol s),
   fun p fs ps pol s => c (h.2.2.1 p fs ps pol s), fun r p fs xs pol s => c (h.2.2.2.1 r p fs xs pol s),
   fun p fs ps pol s => c (h.2.2.2.2.1 p fs ps pol s), fun r p fs xs pol s => c (h.2.2.2.2.2 r p fs xs pol s)⟩

end Inox.Rules.Coverage.Gen
