/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorGuards
public import Inox.Rules.Coverage.GeneratorPaths

@[expose] public section

/-!
# What the runs of the generator add to the definitions, the meanings and the hidden clauses

A run of `rec` (and of the other functions of its mutual block) (`runs_levels`):
- adds definitions `(= c rhs)` of a constant `c` only where `c` is a symbol of prefix "neg-inst" made
  fresh during the run (the negated instances of `recForall`); the definition `(= (orC bl) b)` of a merged
  blocker (`mergedBlocker`) defines no constant, as `bl` has a blocker of each branch, and those differ;
- stores meanings only of symbols of other prefixes made fresh during the run;
- stores the meaning of each hidden clause `(=> p (= c rhs))` that it adds, unless `rhs` is `c` itself
  (`G.meaning` stores none of `(c, c)`, which happens where the input mentions a symbol made later).

The facts are purely operational; they need only that the fresh symbols are constants, and that their
names tell their numbers (`runs_levels`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-! ## The statement -/

/-- What a run from `s` to `s'` adds; `I` says which symbols may get a meaning without being fresh
in the run. -/
structure RunOk (o : Ops) (I : SmtTerm → Prop) (s s' : St) : Prop where
  next : s.next ≤ s'.next
  defsPre : s.clauses.defs <+: s'.clauses.defs
  /-- a definition of a constant that the run adds is of a fresh symbol of prefix "neg-inst" -/
  defs : ∀ x ∈ s'.clauses.defs.drop s.clauses.defs.length, ∀ c T rhs, x.1 = .eq (.UConst c T) rhs →
    ∃ n T', s.next ≤ n ∧ n < s'.next ∧ o.fresh n "neg-inst" T' = .UConst c T
  meaningsPre : s.clauses.meanings <+: s'.clauses.meanings
  /-- a meaning that the run stores is of a fresh symbol of another prefix, or one that `I` allows -/
  meanings : ∀ m ∈ s'.clauses.meanings.drop s.clauses.meanings.length,
    I m.1 ∨ ∃ n pfx T, pfx ≠ "neg-inst" ∧ s.next ≤ n ∧ n < s'.next ∧ m.1 = o.fresh n pfx T
  /-- a hidden clause that the run adds is a meaning, stored by the end of the run, or says `(= c c)` -/
  hidden : ∀ x ∈ s'.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = true →
    ∀ c T rhs, x.2.1 = .eq (.UConst c T) rhs → (SmtTerm.UConst c T, rhs) ∈ s'.clauses.meanings ∨ rhs = .UConst c T

/-! ## Runs -/

/-- From `s` to `s'`, with the symbols that may get a meaning (`I`) or a definition (`D`) without being
fresh in between: `RunOk` that keeps the guarded clauses first. -/
structure Run (o : Ops) (I D : SmtTerm → Prop) (s s' : St) : Prop where
  next : s.next ≤ s'.next
  guardedPre : s.clauses.guarded <+: s'.clauses.guarded
  defsPre : s.clauses.defs <+: s'.clauses.defs
  defs : ∀ x ∈ s'.clauses.defs.drop s.clauses.defs.length, ∀ c T rhs, x.1 = .eq (.UConst c T) rhs →
    D (.UConst c T) ∨ ∃ n T', s.next ≤ n ∧ n < s'.next ∧ o.fresh n "neg-inst" T' = .UConst c T
  meaningsPre : s.clauses.meanings <+: s'.clauses.meanings
  meanings : ∀ m ∈ s'.clauses.meanings.drop s.clauses.meanings.length,
    I m.1 ∨ ∃ n pfx T, pfx ≠ "neg-inst" ∧ s.next ≤ n ∧ n < s'.next ∧ m.1 = o.fresh n pfx T
  hidden : ∀ x ∈ s'.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = true →
    ∀ c T rhs, x.2.1 = .eq (.UConst c T) rhs → (SmtTerm.UConst c T, rhs) ∈ s'.clauses.meanings ∨ rhs = .UConst c T

/-- Every run of `m` from a state with `L` symbols made at least is a `Run`, and gives what `Q` says. -/
def RK (o : Ops) (I D : SmtTerm → Prop) (L : Nat) {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, L ≤ s.next → Run o I D s (m s).2 ∧ Q (m s).1

variable {o : Ops} {I D I' D' : SmtTerm → Prop} {L : Nat}

theorem mem_drop_append {α : Type} {l t : List α} {n : Nat} {x : α} (hn : n ≤ l.length)
    (hx : x ∈ (l ++ t).drop n) : x ∈ l.drop n ∨ x ∈ (l ++ t).drop l.length := by
  rw [List.drop_append_of_le_length hn] at hx
  rcases List.mem_append.mp hx with h | h
  · exact .inl h
  · exact .inr (by rw [List.drop_left]; exact h)

theorem nmem_drop_length {α : Type} {l : List α} {x : α} (h : x ∈ l.drop l.length) : False := by
  simp at h

theorem Run.refl (s : St) : Run o I D s s :=
  ⟨Nat.le_refl _, List.prefix_refl _, List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim,
    List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim, fun _ hx => (nmem_drop_length hx).elim⟩

theorem Run.trans {s1 s2 s3 : St} (h12 : Run o I D s1 s2) (h23 : Run o I D s2 s3) : Run o I D s1 s3 := by
  refine ⟨Nat.le_trans h12.next h23.next, h12.guardedPre.trans h23.guardedPre, h12.defsPre.trans h23.defsPre,
    fun x hx => ?_, h12.meaningsPre.trans h23.meaningsPre, fun m hm => ?_, fun x hx hh => ?_⟩
  · obtain ⟨t, ht⟩ := h23.defsPre
    rw [← ht] at hx
    rcases mem_drop_append h12.defsPre.length_le hx with hx | hx
    · intro c T rhs he
      rcases h12.defs x hx c T rhs he with h | ⟨n, T', h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨n, T', h1, by have := h23.next; omega, h3⟩
    · intro c T rhs he
      rw [ht] at hx
      rcases h23.defs x hx c T rhs he with h | ⟨n, T', h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨n, T', by have := h12.next; omega, h2, h3⟩
  · obtain ⟨t, ht⟩ := h23.meaningsPre
    rw [← ht] at hm
    rcases mem_drop_append h12.meaningsPre.length_le hm with hm | hm
    · rcases h12.meanings m hm with h | ⟨n, pfx, T, h0, h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨n, pfx, T, h0, h1, by have := h23.next; omega, h3⟩
    · rw [ht] at hm
      rcases h23.meanings m hm with h | ⟨n, pfx, T, h0, h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨n, pfx, T, h0, by have := h12.next; omega, h2, h3⟩
  · obtain ⟨t, ht⟩ := h23.guardedPre
    rw [← ht] at hx
    intro c T rhs he
    rcases mem_drop_append h12.guardedPre.length_le hx with hx | hx
    · rcases h12.hidden x hx hh c T rhs he with h | h
      · exact .inl (h23.meaningsPre.subset h)
      · exact .inr h
    · rw [ht] at hx
      exact h23.hidden x hx hh c T rhs he

theorem Run.weaken {s s' : St} (h : Run o I D s s') (hI : ∀ g, I g → I' g) (hD : ∀ g, D g → D' g) :
    Run o I' D' s s' :=
  ⟨h.next, h.guardedPre, h.defsPre, fun x hx c T rhs he => (h.defs x hx c T rhs he).imp (hD _) id,
    h.meaningsPre, fun m hm => (h.meanings m hm).imp (hI _) id, h.hidden⟩

theorem Run.toRunOk {s s' : St} (h : Run o I (fun _ => False) s s') : RunOk o I s s' :=
  ⟨h.next, h.defsPre, fun x hx c T rhs he => (h.defs x hx c T rhs he).resolve_left id, h.meaningsPre,
    h.meanings, h.hidden⟩

/-- A run that changes no guarded clause, definition or meaning. -/
theorem run_of_eq {s s' : St} (hn : s.next ≤ s'.next) (hg : s'.clauses.guarded = s.clauses.guarded)
    (hd : s'.clauses.defs = s.clauses.defs) (hm : s'.clauses.meanings = s.clauses.meanings) : Run o I D s s' :=
  ⟨hn, hg ▸ List.prefix_refl _, hd ▸ List.prefix_refl _, fun x hx => by rw [hd] at hx; simp at hx,
    hm ▸ List.prefix_refl _, fun x hx => by rw [hm] at hx; simp at hx, fun x hx => by rw [hg] at hx; simp at hx⟩

theorem rk_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : RK o I D L (pure a : G α) Q :=
  fun s _ => ⟨Run.refl s, h⟩

theorem rk_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop}
    (hm : RK o I D L m Q) (hf : ∀ a, Q a → RK o I D L (f a) R) : RK o I D L (m >>= f) R := fun s hs => by
  rw [run_bind]
  have h1 := hm s hs
  have h2 := hf _ h1.2 (m s).2 (Nat.le_trans hs h1.1.next)
  exact ⟨h1.1.trans h2.1, h2.2⟩

theorem RK.mono {α : Type} {m : G α} {Q R : α → Prop} (hm : RK o I D L m Q) (h : ∀ a, Q a → R a) :
    RK o I D L m R := fun s hs => ⟨(hm s hs).1, h _ (hm s hs).2⟩

/-- A run with fewer symbols allowed, from fewer symbols made. -/
theorem RK.lift {α : Type} {m : G α} {Q : α → Prop} {L0 : Nat} (hm : RK o I D L0 m Q) (hL : L0 ≤ L)
    (hI : ∀ g, I g → I' g) (hD : ∀ g, D g → D' g) : RK o I' D' L m Q :=
  fun s hs => ⟨(hm s (Nat.le_trans hL hs)).1.weaken hI hD, (hm s (Nat.le_trans hL hs)).2⟩

/-- A run of the generator, from the empty sets, in any context. -/
theorem RK.gen {α : Type} {m : G α} {Q : α → Prop} (hm : RK o (fun _ => False) (fun _ => False) 0 m Q) :
    RK o I D L m Q :=
  hm.lift (Nat.zero_le _) (fun _ h => h.elim) (fun _ h => h.elim)

theorem rk_modifyC {f : Clauses → Clauses} (hg : ∀ c, (f c).guarded = c.guarded)
    (hd : ∀ c, (f c).defs = c.defs) (hm : ∀ c, (f c).meanings = c.meanings) :
    RK o I D L (G.modifyC f) (fun _ => True) := fun s _ => by
  rw [run_modifyC]; exact ⟨run_of_eq (Nat.le_refl _) (hg _) (hd _) (hm _), trivial⟩

theorem rk_get : RK o I D L (get : G St) (fun _ => True) := fun s _ => by
  rw [run_get]; exact ⟨Run.refl s, trivial⟩

theorem rk_fresh (pfx : String) (T : SmtType) : RK o I D L (G.fresh o pfx T) (fun _ => True) := fun s _ => by
  rw [run_fresh]; exact ⟨run_of_eq (by simp) rfl rfl rfl, trivial⟩

/-- **A fresh symbol may get a meaning, or a definition where of prefix "neg-inst", in what follows.** -/
theorem rk_fresh_bind {β : Type} {pfx : String} {T : SmtType} {f : SmtTerm → G β} {R : β → Prop}
    (hf : ∀ n, L ≤ n → RK o (fun g => I g ∨ (pfx ≠ "neg-inst" ∧ g = o.fresh n pfx T))
      (fun g => D g ∨ (pfx = "neg-inst" ∧ g = o.fresh n pfx T)) (n + 1) (f (o.fresh n pfx T)) R) :
    RK o I D L (G.fresh o pfx T >>= f) R := fun s hs => by
  rw [run_bind, run_fresh]
  dsimp only
  obtain ⟨h, hR⟩ := hf s.next hs { s with next := s.next + 1 } (Nat.le_refl _)
  have hn := h.next
  simp only at hn
  refine ⟨⟨by omega, h.guardedPre, h.defsPre, fun x hx c U rhs he => ?_, h.meaningsPre, fun m hm => ?_,
    h.hidden⟩, hR⟩
  · rcases h.defs x hx c U rhs he with (h' | ⟨hp, he'⟩) | ⟨n, T', h1, h2, h3⟩
    · exact .inl h'
    · exact .inr ⟨s.next, T, Nat.le_refl _, by omega, by rw [← hp, ← he']⟩
    · exact .inr ⟨n, T', by simp at h1; omega, h2, h3⟩
  · rcases h.meanings m hm with (h' | ⟨hp, he'⟩) | ⟨n, pfx', T', h0, h1, h2, h3⟩
    · exact .inl h'
    · exact .inr ⟨s.next, pfx, T, hp, Nat.le_refl _, by omega, he'⟩
    · exact .inr ⟨n, pfx', T', h0, by simp at h1; omega, h2, h3⟩

theorem rk_guarded {b e : SmtTerm} {t : Tag} (ht : hiddenTag t = false) :
    RK o I D L (G.guarded b e t) (fun _ => True) := fun s _ => by
  refine ⟨⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim,
    List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim, fun x hx hh => ?_⟩, trivial⟩
  change x ∈ (s.clauses.guarded ++ [(b, e, t)]).drop s.clauses.guarded.length at hx
  rw [List.drop_left] at hx
  simp only [List.mem_singleton] at hx
  subst hx; simp [ht] at hh

theorem rk_defn {e : SmtTerm} (t : Tag) (he : ∀ c T rhs, e = .eq (.UConst c T) rhs → D (.UConst c T)) :
    RK o I D L (G.defn e t) (fun _ => True) := fun s _ => by
  refine ⟨⟨Nat.le_refl _, List.prefix_refl _, ⟨[(e, t)], rfl⟩, fun x hx c T rhs hx' => ?_,
    List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim, fun _ hx => (nmem_drop_length hx).elim⟩, trivial⟩
  change x ∈ (s.clauses.defs ++ [(e, t)]).drop s.clauses.defs.length at hx
  rw [List.drop_left] at hx
  simp only [List.mem_singleton] at hx
  subst hx; exact .inl (he c T rhs hx')

/-- A definition of no constant. -/
theorem rk_defn_imp (a b : SmtTerm) (t : Tag) : RK o I D L (G.defn (.imp a b) t) (fun _ => True) :=
  rk_defn t fun _ _ _ h => by cases h

theorem rk_meaning {l : SmtTerm} (r : SmtTerm) (hl : I l) : RK o I D L (G.meaning l r) (fun _ => True) := by
  unfold G.meaning; split
  · exact rk_pure trivial
  · refine fun s _ => ⟨⟨Nat.le_refl _, List.prefix_refl _, List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim,
      ⟨[(l, r)], rfl⟩, fun m hm => ?_, fun _ hx => (nmem_drop_length hx).elim⟩, trivial⟩
    change m ∈ (s.clauses.meanings ++ [(l, r)]).drop s.clauses.meanings.length at hm
    rw [List.drop_left] at hm
    simp only [List.mem_singleton] at hm
    subst hm; exact .inl hl

/-- **A hidden clause followed by its meaning.** -/
theorem rk_hidden {β : Type} {p l r : SmtTerm} {t : Tag} {k : G β} {R : β → Prop} (hl : I l)
    (hk : RK o I D L k R) :
    RK o I D L (G.guarded p (.eq l r) t >>= fun _ => G.meaning l r >>= fun _ => k) R := by
  unfold G.meaning
  split
  · next hlr =>
    have hlr' : l = r := eq_of_beq hlr
    simp only [pure_bind]
    refine rk_bind (Q := fun _ => True) ?_ fun _ _ => hk
    intro s _
    refine ⟨⟨Nat.le_refl _, ⟨[(p, SmtTerm.eq l r, t)], rfl⟩, List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim,
      List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim, fun x hx _ c T rhs he => ?_⟩, trivial⟩
    change x ∈ (s.clauses.guarded ++ [(p, SmtTerm.eq l r, t)]).drop s.clauses.guarded.length at hx
    rw [List.drop_left] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [SmtTerm.eq.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .inr hlr'.symm
  · rw [← bind_assoc]
    refine rk_bind (Q := fun _ => True) ?_ fun _ _ => hk
    intro s _
    refine ⟨⟨Nat.le_refl _, ⟨[(p, SmtTerm.eq l r, t)], rfl⟩, List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim,
      ⟨[(l, r)], rfl⟩, fun m hm => ?_, fun x hx _ c T rhs he => ?_⟩, trivial⟩
    · change m ∈ (s.clauses.meanings ++ [(l, r)]).drop s.clauses.meanings.length at hm
      rw [List.drop_left] at hm
      simp only [List.mem_singleton] at hm
      subst hm; exact .inl hl
    · change x ∈ (s.clauses.guarded ++ [(p, SmtTerm.eq l r, t)]).drop s.clauses.guarded.length at hx
      rw [List.drop_left] at hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [SmtTerm.eq.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inl (List.mem_append_right _ (List.mem_singleton_self _))

theorem rk_outside (e : SmtTerm) : RK o I D L (G.outside e) (fun _ => True) :=
  rk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem rk_floor (e : SmtTerm) (T : SmtType) : RK o I D L (G.floor o e T) (fun _ => True) :=
  rk_bind (rk_outside e) fun _ _ => by split; exact rk_pure trivial; exact rk_fresh _ _

theorem rk_define (g id c : SmtTerm) (cs role : String) (hid : I id) :
    RK o I D L (G.define g id c cs role) (fun _ => True) :=
  rk_bind (rk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ _ => rk_meaning _ hid

theorem hiddenTag_false {cs r : String} (h1 : r ≠ "representative") (h2 : r ≠ "meaning") :
    hiddenTag (cs, r) = false := by
  simp [hiddenTag, repTag, meantTag, h1, h2]

theorem rk_failure (g c : SmtTerm) (cs : String) : RK o I D L (G.failure o g c cs) (fun _ => True) := by
  unfold G.failure
  split
  · exact rk_guarded (hiddenTag_false (by decide) (by decide))
  · exact rk_fresh_bind fun n _ => rk_bind (rk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ _ =>
      rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ =>
      rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ => rk_defn_imp _ _ _

theorem rk_noteFailure (f : SmtTerm) : RK o I D L (G.noteFailure f) (fun _ => True) :=
  rk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem rk_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) :
    RK o I D L (G.quant p pol inst q) (fun _ => True) :=
  rk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem rk_noteBuild (cls : Option SmtTerm) (v res : SmtTerm) :
    RK o I D L (G.noteBuild cls v res) (fun _ => True) := by
  unfold G.noteBuild; split
  · exact fun _ _ => ⟨run_of_eq (Nat.le_refl _) rfl rfl rfl, trivial⟩
  · exact rk_pure trivial

theorem rk_noteRead (p re rep : SmtTerm) : RK o I D L (G.noteRead p re rep) (fun _ => True) :=
  fun _ _ => ⟨run_of_eq (Nat.le_refl _) rfl rfl rfl, trivial⟩

theorem rk_typing (p re : SmtTerm) (t : QTyping) : RK o I D L (G.typing p re t) (fun _ => True) :=
  rk_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem rk_notePolarized (d : SmtTerm) (k : Option Bool) : RK o I D L (G.notePolarized o d k) (fun _ => True) := by
  unfold G.notePolarized; split
  · exact fun _ _ => ⟨run_of_eq (Nat.le_refl _) rfl rfl rfl, trivial⟩
  · exact rk_pure trivial

/-- A `Run` reads only the numbers of symbols made and the clauses. -/
theorem Run.congr {s1 s2 t1 t2 : St} (h : Run o I D s1 t1) (hs : s2.next = s1.next ∧ s2.clauses = s1.clauses)
    (ht : t2.next = t1.next ∧ t2.clauses = t1.clauses) : Run o I D s2 t2 := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  rw [← hs1, ← hs2, ← ht1, ← ht2] at *
  exact ⟨a, b, c, d, e, f, g⟩

theorem rk_own {α : Type} {m : G α} {Q : α → Prop} (hm : RK o I D L m Q) : RK o I D L (G.own m) Q :=
  fun s hs => ⟨(hm { s with builds := [], reads := [] } hs).1.congr ⟨rfl, rfl⟩ ⟨rfl, rfl⟩,
    (hm { s with builds := [], reads := [] } hs).2⟩

theorem rk_mapM {α β : Type} {f : α → G β} :
    ∀ {l : List α}, (∀ a ∈ l, RK o I D L (f a) (fun _ => True)) → RK o I D L (l.mapM f) (fun _ => True)
  | [], _ => rk_pure trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact rk_bind (h a (by simp)) fun _ _ =>
      rk_bind (rk_mapM fun a ha => h a (by simp [ha])) fun _ _ => rk_pure trivial

theorem rk_mapArgsM {r : SmtTerm → G SmtTerm} {e : SmtTerm} (hr : ∀ a, RK o I D L (r a) (fun _ => True)) :
    RK o I D L (mapArgsM r e) (fun _ => True) := by
  unfold mapArgsM
  exact rk_bind (rk_mapM fun a _ => hr a) fun _ _ => rk_pure trivial

theorem rk_recOp {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a, RK o I D L (r a) (fun _ => True)) : RK o I D L (recOp o r p fs e) (fun _ => True) := by
  unfold recOp
  refine rk_bind (rk_mapArgsM hr) fun res _ => ?_
  split
  · split
    · exact rk_pure trivial
    · split
      · exact rk_bind (rk_failure _ _ _) fun _ _ => rk_pure trivial
      · exact rk_pure trivial
  · exact rk_pure trivial

theorem rk_recCons {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ {I D : SmtTerm → Prop} {L : Nat} a, RK o I D L (r a) (fun _ => True)) :
    RK o I D L (recCons o r p fs e) (fun _ => True) := by
  unfold recCons
  refine rk_bind (rk_mapArgsM fun a => hr a) fun res _ => ?_
  dsimp only
  have hpfx : (if (o.classOf res).isSome = true then "abs" else "adt") ≠ "neg-inst" := by split <;> decide
  generalize (if (o.classOf res).isSome = true then "abs" else "adt") = pfx at hpfx ⊢
  refine rk_fresh_bind fun n _ => ?_
  refine rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ =>
    rk_bind (rk_meaning _ (.inr ⟨hpfx, rfl⟩)) fun _ _ => rk_bind (rk_noteBuild _ _ _) fun _ _ => ?_
  split
  · split
    · exact rk_pure trivial
    · split
      · exact rk_bind (hr _) fun c _ => rk_bind (rk_failure _ _ _) fun _ _ => rk_pure trivial
      · exact rk_pure trivial
  · exact rk_pure trivial

theorem rk_readValue (p re : SmtTerm) : RK o I D L (G.readValue o p re) (fun _ => True) := by
  unfold G.readValue
  split
  · exact rk_pure trivial
  · exact rk_fresh_bind fun n _ => rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ =>
      rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ => rk_pure trivial

theorem rk_quotRep (p re : SmtTerm) : RK o I D L (quotRep o p re) (fun _ => True) := by
  unfold quotRep
  refine rk_bind rk_get fun st _ => ?_
  split
  · exact rk_pure trivial
  · split
    · exact rk_pure trivial
    · exact rk_fresh_bind fun n _ => rk_hidden (.inr ⟨by decide, rfl⟩)
        (rk_bind (rk_readValue _ _) fun _ _ => rk_bind (rk_noteRead _ _ _) fun _ _ => rk_pure trivial)

theorem rk_recTruth {p : SmtTerm} {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {fs : List SmtTerm}
    {e : SmtTerm} {pol : Option Bool} (hr : ∀ a, RK o I D L (r a) (fun _ => True))
    (hq : ∀ a q, RK o I D L (rq a q) (fun _ => True)) : RK o I D L (recTruth o r rq p fs e pol) (fun _ => True) := by
  unfold recTruth
  refine rk_bind (rk_recOp hr) fun call _ => ?_
  split
  · exact rk_pure trivial
  · split
    · exact rk_bind (hq _ _) fun _ _ => rk_bind (rk_guarded (by decide)) fun _ _ => rk_pure trivial
    · exact rk_bind (hq _ _) fun _ _ => rk_bind (rk_guarded (by decide)) fun _ _ => rk_pure trivial
    · exact rk_bind (hq _ _) fun _ _ => rk_bind (rk_guarded (by decide)) fun _ _ =>
        rk_bind (rk_guarded (by decide)) fun _ _ => rk_pure trivial

theorem rk_recTail {p : SmtTerm} {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {fs : List SmtTerm}
    {e : SmtTerm} {pol : Option Bool} (hr : ∀ {I D : SmtTerm → Prop} {L : Nat} a, RK o I D L (r a) (fun _ => True))
    (hq : ∀ a q, RK o I D L (rq a q) (fun _ => True)) : RK o I D L (recTail o r rq p fs e pol) (fun _ => True) := by
  unfold recTail
  split
  · exact rk_bind (hr _) fun x' _ => rk_bind (rk_quotRep _ x') fun _ _ => rk_pure trivial
  · split
    · exact rk_recTruth (fun a => hr a) hq
    · split
      · exact rk_recCons hr
      · exact rk_recOp (fun a => hr a)

theorem rk_letBound (p re : SmtTerm) : RK o I D L (letBound o p re) (fun _ => True) := by
  unfold letBound
  split
  · exact rk_pure trivial
  · exact rk_fresh_bind fun n _ => rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ =>
      rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ => rk_pure trivial

theorem rk_recForall {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {p e : SmtTerm} {pol : Option Bool}
    (hr : ∀ {I D : SmtTerm → Prop} {L : Nat} a pol', RK o I D L (r p a pol') (fun _ => True)) :
    RK o I D L (recForall o r p e pol) (fun _ => True) := by
  unfold recForall
  refine rk_bind (rk_mapM fun a _ => hr a _) fun _ _ => ?_
  refine rk_bind (rk_mapM fun x _ => ?_) fun _ _ => rk_pure trivial
  dsimp only
  split
  · exact hr _ _
  · split
    · exact rk_bind (rk_quant _ _ _ _) fun _ _ => rk_pure trivial
    · exact rk_fresh_bind fun n _ => rk_hidden (.inr ⟨by decide, rfl⟩)
        (rk_bind (rk_quant _ _ _ _) fun _ _ => rk_pure trivial)
    · refine rk_fresh_bind fun n _ => rk_hidden (.inr ⟨by decide, rfl⟩) ?_
      refine rk_fresh_bind fun n' _ => rk_bind (rk_defn _ fun c T rhs he => ?_) fun _ _ =>
        rk_bind (rk_quant _ _ _ _) fun _ _ => rk_bind (rk_quant _ _ _ _) fun _ _ => rk_pure trivial
      simp only [SmtTerm.eq.injEq] at he
      exact .inr ⟨rfl, he.1.symm⟩

/-! ## The merge of the calls of the branches of a conditional -/

/-- The simplified disjunction of constants, two of which differ, is no constant. -/
theorem orC_ne_uconst {bl : List SmtTerm} (hc : ∀ x ∈ bl, ∃ d U, x = .UConst d U) {t e : SmtTerm}
    (ht : t ∈ bl) (he : e ∈ bl) (hne : t ≠ e) (c : native_String) (T : SmtType) : orC bl ≠ .UConst c T := by
  have hsimp : ∀ {F : List SmtTerm}, (∀ x ∈ F, ∃ d U, x = .UConst d U) → ∀ {y}, y ∈ F →
      y ∈ simpler (.Boolean false) (.Boolean true) F := by
    intro F hF y hy
    unfold simpler
    dsimp only
    have hkept : y ∈ F.filter (· != .Boolean false) := by
      obtain ⟨d, U, rfl⟩ := hF y hy
      exact List.mem_filter.mpr ⟨hy, by simp⟩
    have hnone : (F.filter (· != .Boolean false)).findIdx? (· == .Boolean true) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro x hx
      obtain ⟨d, U, rfl⟩ := hF x (List.mem_filter.mp hx).1
      simp
    rw [hnone]
    exact List.mem_eraseDups.mpr hkept
  have hF : ∀ x ∈ bl.flatMap (fun e => match e with
      | .or _ _ => orParts e
      | e => [e]), ∃ d U, x = .UConst d U := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
    obtain ⟨d, U, rfl⟩ := hc y hy
    simp only [List.mem_singleton] at hxy
    exact ⟨d, U, hxy⟩
  have hmem : ∀ {y}, y ∈ bl → y ∈ bl.flatMap (fun e => match e with
      | .or _ _ => orParts e
      | e => [e]) := by
    intro y hy
    refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
    obtain ⟨d, U, rfl⟩ := hc y hy
    simp
  have key : ∀ S : List SmtTerm, t ∈ S → e ∈ S → (match S with
      | [] => SmtTerm.Boolean false
      | [x] => x
      | xs => orOf xs) ≠ .UConst c T := by
    intro S ht' he'
    split
    · simp at ht'
    · simp only [List.mem_singleton] at ht' he'
      exact absurd (ht'.trans he'.symm) hne
    · cases S with
      | nil => simp at ht'
      | cons y ys => simp [orOf]
  unfold orC
  exact key _ (hsimp hF (hmem ht)) (hsimp hF (hmem he))

/-- The blockers of a call of the clauses `gs` are some, and guards of clauses of `gs`. -/
theorem callsOf_blockers {o : Ops} {gs : List (SmtTerm × SmtTerm × Tag)} {x : SmtTerm × List SmtTerm}
    (hx : x ∈ callsOf o gs) : x.2 ≠ [] ∧ ∀ b ∈ x.2, ∃ y ∈ gs, y.1 = b := by
  unfold callsOf at hx
  dsimp only at hx
  obtain ⟨fi, hfi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q, hq, hqfi⟩ := List.mem_map.mp (List.mem_eraseDups.mp hfi)
  dsimp only
  refine ⟨fun h => ?_, fun b hb => ?_⟩
  · have : q.1 ∈ ((List.filter (fun x => x.2 == fi) (List.flatMap (fun x => (fnCalls o 1000 x.2.1).map (x.1, ·))
        (gs.filter (!hiddenTag ·.2.2)))).map (·.1)).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hq, by simp [hqfi]⟩))
    rw [h] at this; simp at this
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hb)
    obtain ⟨y, hy, hq'y⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq').1
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq'y
    exact ⟨y, (List.mem_filter.mp hy).1, rfl⟩

theorem mem_replaceCall_hidden {c v : SmtTerm} {gs : List (SmtTerm × SmtTerm × Tag)} {x : SmtTerm × SmtTerm × Tag}
    (hx : x ∈ replaceCall c v gs) (hh : hiddenTag x.2.2 = true) : x ∈ gs := by
  unfold replaceCall at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split at hh
  · simp_all
  · simp_all

theorem rk_mergedArg {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ {I D : SmtTerm → Prop} {L : Nat} q a, RK o I D L (r q a) (fun _ => True)) {cond bm ta ea : SmtTerm} :
    RK o I D L (G.mergedArg o r cond bm ta ea) (fun _ => True) := by
  unfold G.mergedArg
  refine rk_bind (hr bm _) fun a _ => ?_
  split
  · exact rk_pure trivial
  · split
    · exact rk_pure trivial
    · exact rk_fresh_bind fun n _ => rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ =>
        rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ => rk_pure trivial

/-- **The merged blocker defines no constant**, as the disjunction of two blockers or more. -/
theorem rk_mergedBlocker_bind {β : Type} {mb : List (List SmtTerm × SmtTerm)} {bl : List SmtTerm}
    {k : SmtTerm × List (List SmtTerm × SmtTerm) → G β} {R : β → Prop} (hbl : ∀ c T, orC bl ≠ .UConst c T)
    (hk : ∀ (I' D' : SmtTerm → Prop) (L' : Nat), (∀ g, I g → I' g) → (∀ g, D g → D' g) → L ≤ L' →
      ∀ bm mb', RK o I' D' L' (k (bm, mb')) R) :
    RK o I D L (G.mergedBlocker o mb bl >>= k) R := by
  unfold G.mergedBlocker
  split
  · rw [pure_bind]
    exact hk I D L (fun _ h => h) (fun _ h => h) (Nat.le_refl _) _ _
  · rw [bind_assoc]
    refine rk_fresh_bind fun n hn => ?_
    rw [bind_assoc]
    refine rk_bind (rk_defn _ fun c T rhs he => ?_) fun _ _ => ?_
    · simp only [SmtTerm.eq.injEq] at he
      exact absurd he.1 (hbl c T)
    rw [bind_assoc]
    refine rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ => ?_
    rw [pure_bind]
    exact hk _ _ (n + 1) (fun _ h => .inl h) (fun _ h => .inl h) (by omega) _ _

section
variable {PT PE : SmtTerm → Prop} (hPT : ∀ t, PT t → ∃ d U, t = SmtTerm.UConst d U)
  (hPE : ∀ t, PE t → ∃ d U, t = SmtTerm.UConst d U) (hdisj : ∀ t e, PT t → PE e → t ≠ e)

/-- The pairs of calls to merge: each with some blockers of the first branch (`PT`) and some of the
second (`PE`). -/
def PairsOk (PT PE : SmtTerm → Prop) (ms : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) : Prop :=
  ∀ y ∈ ms, y.1.2 ≠ [] ∧ (∀ b ∈ y.1.2, PT b) ∧ y.2.2 ≠ [] ∧ ∀ b ∈ y.2.2, PE b

include hPT hPE hdisj

theorem orC_pair_ne_uconst {tb eb : List SmtTerm} (ht : tb ≠ [] ∧ ∀ b ∈ tb, PT b) (he : eb ≠ [] ∧ ∀ b ∈ eb, PE b) :
    ∀ c T, orC (tb ++ eb).eraseDups ≠ .UConst c T := by
  obtain ⟨t, htm⟩ := List.exists_mem_of_ne_nil _ ht.1
  obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil _ he.1
  refine orC_ne_uconst (fun x hx => ?_) (List.mem_eraseDups.mpr (List.mem_append_left _ htm))
    (List.mem_eraseDups.mpr (List.mem_append_right _ hem)) (hdisj t e (ht.2 t htm) (he.2 e hem))
  rcases List.mem_append.mp (List.mem_eraseDups.mp hx) with hx | hx
  · exact hPT x (ht.2 x hx)
  · exact hPE x (he.2 x hx)

/-- **The merge loop adds definitions of no constant and meanings of fresh symbols only**, keeps the
hidden clauses of the branches as they are, and adds those of runs of `r`. -/
theorem rk_mergeLoop {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ {I D : SmtTerm → Prop} {L : Nat} q a, RK o I D L (r q a) (fun _ => True)) (cond : SmtTerm)
    (ms0 : List (SmtTerm × SmtTerm)) :
    ∀ (I D : SmtTerm → Prop) (L : Nat) (k : Nat) (ms : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
      (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)), PairsOk PT PE ms →
      RK o I D L (G.mergeLoop o r cond ms0 k ms mb T E)
        (fun TE => ∀ x ∈ TE.1 ++ TE.2, hiddenTag x.2.2 = true → x ∈ T ++ E)
  | _, _, _, 0, _, _, T, E, _ => by unfold G.mergeLoop; exact rk_pure fun x hx _ => hx
  | _, _, _, _ + 1, [], _, T, E, _ => by unfold G.mergeLoop; exact rk_pure fun x hx _ => hx
  | I, D, L, k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, hms => by
    have hrest : PairsOk PT PE rest := fun y hy => hms y (List.mem_cons_of_mem _ hy)
    have hhead := hms _ List.mem_cons_self
    unfold G.mergeLoop
    refine rk_bind rk_get fun _ _ => ?_
    dsimp only
    split
    · exact rk_mergeLoop hr cond ms0 I D L k rest mb T E hrest
    refine rk_fresh_bind fun n _ => ?_
    refine rk_mergedBlocker_bind (orC_pair_ne_uconst hPT hPE hdisj ⟨hhead.1, hhead.2.1⟩ ⟨hhead.2.2.1, hhead.2.2.2⟩)
      fun I' D' L' hI _ _ bm mb' => ?_
    dsimp only
    refine rk_bind (rk_mapM fun _ _ => rk_mergedArg hr) fun args _ => ?_
    refine rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ =>
      rk_bind (rk_meaning _ (hI _ (.inr ⟨by decide, rfl⟩))) fun _ _ => ?_
    refine (rk_mergeLoop hr cond ms0 I' D' L' k _ mb' _ _ ?_).mono fun TE h x hx hh => ?_
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hrest z hz
    · rcases List.mem_append.mp (h x hx hh) with h' | h'
      · exact List.mem_append_left _ (mem_replaceCall_hidden h' hh)
      · exact List.mem_append_right _ (mem_replaceCall_hidden h' hh)

end

/-- What the merge of the calls does from `s` to `s'`, where the clauses of the branches are those from the
`k0`-th: it keeps the clauses before them, defines no constant but fresh negated instances, stores meanings
of fresh symbols only, and adds hidden clauses only of the branches or with their meanings. -/
structure MergeRun (o : Ops) (k0 : Nat) (s s' : St) : Prop where
  next : s.next ≤ s'.next
  take : s'.clauses.guarded.take k0 = s.clauses.guarded.take k0
  defsPre : s.clauses.defs <+: s'.clauses.defs
  defs : ∀ x ∈ s'.clauses.defs.drop s.clauses.defs.length, ∀ c T rhs, x.1 = .eq (.UConst c T) rhs →
    ∃ n T', s.next ≤ n ∧ n < s'.next ∧ o.fresh n "neg-inst" T' = .UConst c T
  meaningsPre : s.clauses.meanings <+: s'.clauses.meanings
  meanings : ∀ m ∈ s'.clauses.meanings.drop s.clauses.meanings.length,
    ∃ n pfx T, pfx ≠ "neg-inst" ∧ s.next ≤ n ∧ n < s'.next ∧ m.1 = o.fresh n pfx T
  hidden : ∀ x ∈ s'.clauses.guarded.drop k0, hiddenTag x.2.2 = true → x ∈ s.clauses.guarded.drop k0 ∨
    ∀ c T rhs, x.2.1 = .eq (.UConst c T) rhs → (SmtTerm.UConst c T, rhs) ∈ s'.clauses.meanings ∨ rhs = .UConst c T

theorem mergeCalls_run {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ {I D : SmtTerm → Prop} {L : Nat} q a, RK o I D L (r q a) (fun _ => True)) (cond : SmtTerm)
    {k0 k1 : Nat} (s : St) {PT PE : SmtTerm → Prop} (hPT : ∀ t, PT t → ∃ d U, t = SmtTerm.UConst d U)
    (hPE : ∀ t, PE t → ∃ d U, t = SmtTerm.UConst d U) (hdisj : ∀ t e, PT t → PE e → t ≠ e)
    (h01 : k0 ≤ k1) (h1 : k1 ≤ s.clauses.guarded.length)
    (hT : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), PT x.1) (hE : ∀ x ∈ s.clauses.guarded.drop k1, PE x.1) :
    MergeRun o k0 s (G.mergeCalls o r cond k0 k1 s).2 := by
  unfold G.mergeCalls
  rw [run_bind, run_get]
  dsimp only
  split
  · rw [run_pure]
    exact ⟨Nat.le_refl _, rfl, List.prefix_refl _, fun _ hx => (nmem_drop_length hx).elim, List.prefix_refl _,
      fun _ hx => (nmem_drop_length hx).elim, fun x hx _ => .inl hx⟩
  rw [run_bind, run_modifyC, run_bind]
  have hk0 : (s.clauses.guarded.take k0).length = k0 := by simp; omega
  have hms : PairsOk PT PE (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)) := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_toMerge hy
    obtain ⟨hne1, hb1⟩ := callsOf_blockers h1
    obtain ⟨hne2, hb2⟩ := callsOf_blockers h2
    refine ⟨hne1, fun b hb => ?_, hne2, fun b hb => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hb1 b hb; exact hT z hz
    · obtain ⟨z, hz, rfl⟩ := hb2 b hb; exact hE z hz
  obtain ⟨h, hTE⟩ := rk_mergeLoop hPT hPE hdisj hr cond s.clauses.meanings (fun _ => False) (fun _ => False) 0 _ _ []
    ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1) hms
    { s with clauses := { s.clauses with guarded := s.clauses.guarded.take k0 } } (Nat.zero_le _)
  generalize G.mergeLoop o r cond s.clauses.meanings _ _ [] _ _ _ = L at h hTE
  obtain ⟨⟨T', E'⟩, sL⟩ := L
  dsimp only at h hTE ⊢
  rw [run_modifyC]
  dsimp only
  have hsub : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0) ++ s.clauses.guarded.drop k1,
      x ∈ s.clauses.guarded.drop k0 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_of_mem_take hx
    · have : s.clauses.guarded.drop k1 = (s.clauses.guarded.drop k0).drop (k1 - k0) := by
        rw [List.drop_drop]; congr 1; omega
      rw [this] at hx; exact List.mem_of_mem_drop hx
  refine ⟨h.next, ?_, h.defsPre, fun x hx c T rhs he => (h.defs x hx c T rhs he).resolve_left id, h.meaningsPre,
    fun m hm => (h.meanings m hm).resolve_left id, fun x hx hh => ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.take_left' hk0]
  · rw [List.append_assoc, List.append_assoc, List.drop_left' hk0] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (hsub x (hTE x (List.mem_append_left _ hx) hh))
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inl (hsub x (hTE x (by simp [hx]) hh))
      · rw [← hk0] at hx
        exact .inr (h.hidden x hx hh)

/-- A run that goes from `s` to `s4`, followed by a merge of the clauses from the end of `s`, is a run. -/
theorem run_merge {s s4 s5 : St} (h : Run o I D s s4) (hm : MergeRun o s.clauses.guarded.length s4 s5) :
    Run o I D s s5 := by
  have hl := h.guardedPre.length_le
  refine ⟨Nat.le_trans h.next hm.next, ?_, h.defsPre.trans hm.defsPre, fun x hx => ?_,
    h.meaningsPre.trans hm.meaningsPre, fun m hm' => ?_, fun x hx hh => ?_⟩
  · have : s.clauses.guarded = s5.clauses.guarded.take s.clauses.guarded.length := by
      rw [hm.take]; obtain ⟨t, ht⟩ := h.guardedPre; rw [← ht, List.take_left]
    rw [this]; exact List.take_prefix _ _
  · obtain ⟨t, ht⟩ := hm.defsPre
    rw [← ht] at hx
    intro c T rhs he
    rcases mem_drop_append h.defsPre.length_le hx with hx | hx
    · rcases h.defs x hx c T rhs he with h' | ⟨n, T', h1, h2, h3⟩
      · exact .inl h'
      · exact .inr ⟨n, T', h1, by have := hm.next; omega, h3⟩
    · rw [ht] at hx
      obtain ⟨n, T', h1, h2, h3⟩ := hm.defs x hx c T rhs he
      exact .inr ⟨n, T', by have := h.next; omega, h2, h3⟩
  · obtain ⟨t, ht⟩ := hm.meaningsPre
    rw [← ht] at hm'
    rcases mem_drop_append h.meaningsPre.length_le hm' with hm' | hm'
    · rcases h.meanings m hm' with h' | ⟨n, pfx, T, h0, h1, h2, h3⟩
      · exact .inl h'
      · exact .inr ⟨n, pfx, T, h0, h1, by have := hm.next; omega, h3⟩
    · rw [ht] at hm'
      obtain ⟨n, pfx, T, h0, h1, h2, h3⟩ := hm.meanings m hm'
      exact .inr ⟨n, pfx, T, h0, by have := h.next; omega, h2, h3⟩
  · intro c T rhs he
    rcases hm.hidden x hx hh with hx | hx
    · rcases h.hidden x hx hh c T rhs he with h' | h'
      · exact .inl (hm.meaningsPre.subset h')
      · exact .inr h'
    · exact hx c T rhs he

theorem take_sub_drop {α : Type} {l t : List α} {k : Nat} (hk : k ≤ l.length) :
    ((l ++ t).drop k).take (l.length - k) = l.drop k := by
  rw [List.drop_append_of_le_length hk]
  exact List.take_left' (by simp)

/-- **The tail of the case of a conditional**: the branches, each followed by its last clause, then the
merge of their calls from the clauses of the first branch on, then the rest. The blockers of the clauses
of the branches differ, as those of the first are its path or fresh in it, and those of the second are
its path or fresh in it. -/
theorem rk_iteTail {α β γ : Type} {m1 : G α} {f1 : α → G Unit} {m2 : G β} {f2 : β → G Unit}
    {fin : α → β → G γ} {R : γ → Prop} (mc : Nat → Nat → G Unit) {b1 b2 : SmtTerm} {n1 n2 : Nat}
    (h1 : RK o I D L m1 (fun _ => True)) (hf1 : ∀ a, RK o I D L (f1 a) (fun _ => True))
    (h2 : RK o I D L m2 (fun _ => True)) (hf2 : ∀ b, RK o I D L (f2 b) (fun _ => True))
    (hfin : ∀ a b, RK o I D L (fin a b) R)
    (g1 : Keeps o (· = b1) m1 (fun _ => True)) (gf1 : ∀ a, Keeps o (· = b1) (f1 a) (fun _ => True))
    (g2 : Keeps o (· = b2) m2 (fun _ => True)) (gf2 : ∀ b, Keeps o (· = b2) (f2 b) (fun _ => True))
    (hmc : ∀ k0 k1 (s : St) (PT PE : SmtTerm → Prop), (∀ t, PT t → ∃ d U, t = SmtTerm.UConst d U) →
      (∀ t, PE t → ∃ d U, t = SmtTerm.UConst d U) → (∀ t e, PT t → PE e → t ≠ e) →
      k0 ≤ k1 → k1 ≤ s.clauses.guarded.length →
      (∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), PT x.1) → (∀ x ∈ s.clauses.guarded.drop k1, PE x.1) →
      MergeRun o k0 s (mc k0 k1 s).2)
    (hfresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T)
    (hinj : ∀ n m p q T T', o.fresh n p T = o.fresh m q T' → n = m ∧ p = q)
    (hb1 : b1 = o.fresh n1 "b" .Bool) (hb2 : b2 = o.fresh n2 "b" .Bool) (h12 : n1 ≠ n2) (hn1 : n1 < L)
    (hn2 : n2 < L) :
    RK o I D L (get >>= fun (st : St) => m1 >>= fun a => f1 a >>= fun _ => get >>= fun (st2 : St) =>
      m2 >>= fun b => f2 b >>= fun _ => mc st.clauses.guarded.length st2.clauses.guarded.length >>= fun _ =>
        fin a b) R := by
  intro s hs
  simp only [run_bind, run_get]
  obtain ⟨r1, -⟩ := h1 s hs
  obtain ⟨k1', -⟩ := g1 s
  obtain ⟨r2, -⟩ := hf1 (m1 s).1 (m1 s).2 (Nat.le_trans hs r1.next)
  obtain ⟨k2', -⟩ := gf1 (m1 s).1 (m1 s).2
  have hs2 : L ≤ (f1 (m1 s).1 (m1 s).2).2.next := Nat.le_trans hs (Nat.le_trans r1.next r2.next)
  have gT := ggrows_trans k1' k2'
  generalize (f1 (m1 s).1 (m1 s).2).2 = s2 at r2 k2' hs2 gT ⊢
  obtain ⟨r3, -⟩ := h2 s2 hs2
  obtain ⟨k3', -⟩ := g2 s2
  obtain ⟨r4, -⟩ := hf2 (m2 s2).1 (m2 s2).2 (Nat.le_trans hs2 r3.next)
  obtain ⟨k4', -⟩ := gf2 (m2 s2).1 (m2 s2).2
  have gE := ggrows_trans k3' k4'
  have r34 := r3.trans r4
  generalize (f2 (m2 s2).1 (m2 s2).2).2 = s4 at r4 k4' gE r34 ⊢
  have hl1 := r1.guardedPre.length_le
  have hl2 := r2.guardedPre.length_le
  have hl4 := r34.guardedPre.length_le
  have hconst : ∀ g, (g = b1 ∨ FreshIn o s s2 g) ∨ (g = b2 ∨ FreshIn o s2 s4 g) → ∃ d U, g = SmtTerm.UConst d U := by
    intro g hg
    have : ∃ n pfx T, g = o.fresh n pfx T := by
      rcases hg with (rfl | ⟨n, pfx, T, -, -, rfl⟩) | (rfl | ⟨n, pfx, T, -, -, rfl⟩)
      · exact ⟨_, _, _, hb1⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, hb2⟩
      · exact ⟨_, _, _, rfl⟩
    obtain ⟨n, pfx, T, rfl⟩ := this
    obtain ⟨d, hd⟩ := hfresh n pfx T
    exact ⟨d, T, hd⟩
  have hsn := Nat.le_trans hs (Nat.le_trans r1.next r2.next)
  have hdisj : ∀ t e, (t = b1 ∨ FreshIn o s s2 t) → (e = b2 ∨ FreshIn o s2 s4 e) → t ≠ e := by
    intro t e ht he hte
    subst hte
    rcases ht with rfl | ⟨n, pfx, T, h1', h2', rfl⟩ <;> rcases he with he | ⟨m, q, U, h3, h4, he⟩
    · exact h12 (hinj _ _ _ _ _ _ (hb1.symm.trans (he.trans hb2))).1
    · have := (hinj _ _ _ _ _ _ (hb1.symm.trans he)).1; omega
    · have := (hinj _ _ _ _ _ _ (he.trans hb2)).1; omega
    · have := (hinj _ _ _ _ _ _ he).1; omega
  have hm := hmc s.clauses.guarded.length s2.clauses.guarded.length s4 _ _ (fun g hg => hconst g (.inl hg))
    (fun g hg => hconst g (.inr hg)) hdisj (Nat.le_trans hl1 hl2) hl4 (fun x hx => ?_) (fun x hx => gE.2.2 x hx)
  · obtain ⟨r6, hR⟩ := hfin (m1 s).1 (m2 s2).1 (mc s.clauses.guarded.length s2.clauses.guarded.length s4).2
      (Nat.le_trans hs (Nat.le_trans ((r1.trans r2).trans r34).next hm.next))
    exact ⟨(run_merge ((r1.trans r2).trans r34) hm).trans r6, hR⟩
  · obtain ⟨t, ht⟩ := r34.guardedPre
    rw [← ht, take_sub_drop (Nat.le_trans hl1 hl2)] at hx
    exact gT.2.2 x hx

/-! ## The generator -/

section
variable (hfresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T)
  (hinj : ∀ n m p q T T', o.fresh n p T = o.fresh m q T' → n = m ∧ p = q)
include hfresh hinj

/-- **Each run of the generator defines no constant but fresh negated instances, stores meanings only of
fresh symbols, and stores those of the hidden clauses that it adds.** -/
theorem rk_levels : ∀ n : Nat,
    (∀ p fs e pol, RK o (fun _ => False) (fun _ => False) 0 (rec o n p fs e pol) (fun _ => True)) ∧
    (∀ p fs ms b pol, RK o (fun _ => False) (fun _ => False) 0 (recLets o n p fs ms b pol) (fun _ => True)) ∧
    (∀ p fs ps pol, RK o (fun _ => False) (fun _ => False) 0 (recAnd o n p fs ps pol) (fun _ => True)) ∧
    (∀ r p fs xs pol, RK o (fun _ => False) (fun _ => False) 0 (andChain o n r p fs xs pol) (fun _ => True)) ∧
    (∀ p fs ps pol, RK o (fun _ => False) (fun _ => False) 0 (recOr o n p fs ps pol) (fun _ => True)) ∧
    (∀ r p fs xs pol, RK o (fun _ => False) (fun _ => False) 0 (orChain o n r p fs xs pol) (fun _ => True))
  | 0 => by
    refine ⟨fun p fs e pol => ?_, fun p fs ms b pol => ?_, fun p fs ps pol => ?_,
      fun r p fs xs pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
    · rw [rec]; exact rk_floor _ _
    · rw [recLets]; exact rk_floor _ _
    · rw [recAnd]; exact rk_floor _ _
    · rw [andChain]; exact rk_bind (rk_floor _ _) fun _ _ => rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ => rk_pure trivial
    · rw [recOr]; exact rk_floor _ _
    · rw [orChain]; exact rk_bind (rk_floor _ _) fun _ _ => rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ => rk_pure trivial
  | n + 1 => by
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := rk_levels n
    have hg : ∀ {cs r : String}, r ≠ "representative" → r ≠ "meaning" → ∀ {I D : SmtTerm → Prop} {L : Nat} {b e : SmtTerm},
        RK o I D L (G.guarded b e (cs, r)) (fun _ => True) := fun h1 h2 => rk_guarded (hiddenTag_false h1 h2)
    refine ⟨fun p fs e pol => ?_, fun p fs ms b pol => ?_, fun p fs ps pol => ?_,
      fun r p fs xs pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact rk_bind (rk_outside e) fun _ _ => rk_pure trivial
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact rk_bind (rk_outside e) fun _ _ => rk_pure trivial
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact rk_fresh_bind fun n1 _ => rk_hidden (.inr ⟨by decide, rfl⟩) <|
              rk_bind (rk_noteFailure _) fun _ _ => rk_bind (rk_defn_imp _ _ _) fun _ _ =>
              rk_fresh_bind fun n2 _ => rk_bind (rk_define _ _ _ _ _ (.inr ⟨by decide, rfl⟩)) fun _ _ =>
              rk_bind (hrec _ fs c _).gen fun _ _ => rk_bind (hg (by decide) (by decide)) fun _ _ =>
              (hrec p fs b pol).gen
          · split
            · exact rk_bind (hrec p fs c _).gen fun c' _ => rk_bind (rk_failure _ _ _) fun _ _ => (hrec p fs b pol).gen
            · exact rk_fresh_bind fun n1 _ => rk_hidden (.inr ⟨by decide, rfl⟩) <|
                rk_bind (rk_noteFailure _) fun _ _ => rk_bind (rk_defn_imp _ _ _) fun _ _ =>
                rk_fresh_bind fun n2 _ => rk_fresh_bind fun n3 _ =>
                rk_bind (rk_define _ _ _ _ _ (.inl (.inr ⟨by decide, rfl⟩))) fun _ _ =>
                rk_bind (rk_define _ _ _ _ _ (.inr ⟨by decide, rfl⟩)) fun _ _ =>
                rk_bind (hrec _ fs c _).gen fun _ _ => rk_bind (hg (by decide) (by decide)) fun _ _ =>
                rk_bind (hrec _ fs c _).gen fun _ _ => rk_bind (hg (by decide) (by decide)) fun _ _ =>
                (hrec p fs b pol).gen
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
        | exact rk_recTail (fun a => (hrec p fs a none).gen) (fun a q => (hrec p fs a q).gen)
        | skip
      case eq a b =>
        cases hq : o.quotEq (.eq a b)
        rotate_left
        · exact rk_bind (hrec p fs a none).gen fun re1 _ => rk_bind (hrec p fs b none).gen fun re2 _ =>
            rk_fresh_bind fun n1 _ => rk_bind (hg (by decide) (by decide)) fun _ _ =>
            rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ =>
            rk_bind (hrec p fs _ none).gen fun r1 _ => rk_bind (hrec p fs _ none).gen fun r2 _ =>
            rk_bind (hrec p fs _ _).gen fun d _ => rk_bind (rk_notePolarized _ _) fun _ _ =>
            rk_bind (hg (by decide) (by decide)) fun _ _ => rk_bind (rk_typing _ _ _) fun _ _ =>
            rk_pure trivial
        · exact rk_recTail (fun a => (hrec p fs a none).gen) (fun a q => (hrec p fs a q).gen)
      case not x =>
        split
        · exact rk_recForall fun a pol' => (hrec p fs a pol').gen
        · exact rk_bind (hrec p fs x _) fun _ _ => rk_pure trivial
      case imp l r =>
        split
        · exact hor p fs _ pol
        · exact rk_bind (hrec p fs l none) fun _ _ => rk_bind (hrec p fs r none) fun _ _ => rk_pure trivial
      case and => exact hand p fs _ pol
      case or => exact hor p fs _ pol
      case ite c t el =>
        split
        · exact rk_pure trivial
        · refine rk_fresh_bind fun n1 hn1 => rk_fresh_bind fun n2 hn2 => rk_fresh_bind fun n3 hn3 => ?_
          refine rk_bind (hrec p fs c none).gen fun c' _ => ?_
          refine rk_bind (rk_define _ _ _ _ _ (.inl (.inl (.inr ⟨by decide, rfl⟩)))) fun _ _ =>
            rk_bind (rk_define _ _ _ _ _ (.inl (.inr ⟨by decide, rfl⟩))) fun _ _ => ?_
          have hlev := keeps_levels o n
          exact rk_iteTail (fun k0 k1 => G.mergeCalls o (fun q a => rec o n q [] a none) (o.fresh n1 "b" .Bool) k0 k1)
            (rk_own (hrec _ _ t pol).gen) (fun _ => hg (by decide) (by decide))
            (rk_own (hrec _ _ el pol).gen) (fun _ => hg (by decide) (by decide))
            (fun _ _ => rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ => rk_pure trivial)
            (keeps_own (hlev.1 _ _ t pol)) (fun _ => keeps_guarded _ _ rfl)
            (keeps_own (hlev.1 _ _ el pol)) (fun _ => keeps_guarded _ _ rfl)
            (fun k0 k1 s PT PE hPT hPE hdisj h01 h1 hT hE =>
              mergeCalls_run (fun q a => (hrec q [] a none).gen) _ s hPT hPE hdisj h01 h1 hT hE)
            hfresh hinj rfl rfl (by omega) (by omega) (by omega)
    · cases ms with
      | nil => rw [recLets]; exact hrec p fs b pol
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets p fs ms b pol
        · exact rk_bind (hrec p fs _ none) fun re _ => rk_bind (rk_letBound _ re) fun _ _ => hlets p fs ms _ pol
    · rw [recAnd]
      split
      · exact rk_pure trivial
      · exact rk_fresh_bind fun n1 _ => rk_bind (hachain _ p fs _ pol).gen fun _ _ =>
          rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ => rk_pure trivial
    · cases xs with
      | nil => rw [andChain]; exact rk_bind (hg (by decide) (by decide)) fun _ _ => rk_pure trivial
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          exact rk_bind (hrec p fs x pol) fun _ _ => rk_bind (hg (by decide) (by decide)) fun _ _ => rk_pure trivial
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          refine rk_bind (hrec p fs x _).gen fun x' _ => rk_fresh_bind fun n1 _ => ?_
          refine rk_bind (rk_define _ _ _ _ _ (.inr ⟨by decide, rfl⟩)) fun _ _ =>
            rk_bind (hg (by decide) (by decide)) fun _ _ => ?_
          exact rk_bind (hachain r _ _ (y :: ys) pol).gen fun _ _ => rk_pure trivial
    · rw [recOr]
      split
      · exact rk_pure trivial
      · exact rk_fresh_bind fun n1 _ => rk_bind (hochain _ p fs _ pol).gen fun _ _ =>
          rk_bind (rk_meaning _ (.inr ⟨by decide, rfl⟩)) fun _ _ => rk_pure trivial
    · cases xs with
      | nil => rw [orChain]; exact rk_bind (hg (by decide) (by decide)) fun _ _ => rk_pure trivial
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          exact rk_bind (hrec p fs x pol) fun _ _ => rk_bind (hg (by decide) (by decide)) fun _ _ => rk_pure trivial
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          refine rk_bind (hrec p fs x _).gen fun x' _ => rk_fresh_bind fun n1 _ => ?_
          refine rk_bind (rk_define _ _ _ _ _ (.inr ⟨by decide, rfl⟩)) fun _ _ =>
            rk_bind (hg (by decide) (by decide)) fun _ _ => ?_
          exact rk_bind (hochain r _ _ (y :: ys) pol).gen fun _ _ => rk_pure trivial

/-- **What the runs of `rec` add to the definitions, the meanings and the hidden clauses**: definitions of
constants only of fresh negated instances, meanings only of fresh symbols of other prefixes, and the
meaning of each hidden clause that they add (or the clause says `(= c c)`). No run stores a meaning of
a symbol that it didn't make, not even `andChain` and `orChain` of their result `r`. -/
theorem runs_levels : ∀ n : Nat,
    (∀ p fs e pol s, RunOk o (fun _ => False) s (rec o n p fs e pol s).2) ∧
    (∀ p fs ms b pol s, RunOk o (fun _ => False) s (recLets o n p fs ms b pol s).2) ∧
    (∀ p fs ps pol s, RunOk o (fun _ => False) s (recAnd o n p fs ps pol s).2) ∧
    (∀ r p fs xs pol s, RunOk o (fun _ => False) s (andChain o n r p fs xs pol s).2) ∧
    (∀ p fs ps pol s, RunOk o (fun _ => False) s (recOr o n p fs ps pol s).2) ∧
    (∀ r p fs xs pol s, RunOk o (fun _ => False) s (orChain o n r p fs xs pol s).2) := fun n =>
  have h := rk_levels hfresh hinj n
  ⟨fun p fs e pol s => ((h.1 p fs e pol) s (Nat.zero_le _)).1.toRunOk,
   fun p fs ms b pol s => ((h.2.1 p fs ms b pol) s (Nat.zero_le _)).1.toRunOk,
   fun p fs ps pol s => ((h.2.2.1 p fs ps pol) s (Nat.zero_le _)).1.toRunOk,
   fun r p fs xs pol s => ((h.2.2.2.1 r p fs xs pol) s (Nat.zero_le _)).1.toRunOk,
   fun p fs ps pol s => ((h.2.2.2.2.1 p fs ps pol) s (Nat.zero_le _)).1.toRunOk,
   fun r p fs xs pol s => ((h.2.2.2.2.2 r p fs xs pol) s (Nat.zero_le _)).1.toRunOk⟩

end

end Inox.Rules.Coverage.Gen
