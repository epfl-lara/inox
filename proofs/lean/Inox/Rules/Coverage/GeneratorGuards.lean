/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator

@[expose] public section

/-!
# The guards of the clauses that the generator adds

A run of `rec` (and of the other functions of its mutual block) keeps the guarded clauses that it is given
first, and guards each clause that it adds by its path or by a symbol made fresh during the run
(`adds_levels`). The merge of the calls of both branches of a conditional (`mergeCalls`) rebuilds the
clauses of the branches, but keeps their guards in place, and guards the clauses that it adds by symbols
that it makes fresh: the merged blocker (`mergedBlocker`) is fresh, or one that the same merge made.

The fact is purely operational: it holds of every `Ops`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-! ## The statement -/

/-- A guard of a clause that a run from `s` to `s'` adds: the path of the run, or a symbol fresh in it. -/
def GuardOk (o : Ops) (p : SmtTerm) (s s' : St) (g : SmtTerm) : Prop :=
  g = p ∨ ∃ n pfx T, s.next ≤ n ∧ n < s'.next ∧ g = o.fresh n pfx T

/-- The run of `m` from `s` keeps the clauses of `s` first and guards the ones it adds by `p` or fresh
symbols. -/
def Adds (o : Ops) (p : SmtTerm) {α : Type} (m : G α) (s : St) : Prop :=
  s.next ≤ (m s).2.next ∧ s.clauses.guarded <+: (m s).2.clauses.guarded ∧
    ∀ x ∈ (m s).2.clauses.guarded.drop s.clauses.guarded.length, GuardOk o p s (m s).2 x.1

/-! ## Runs that guard their clauses by given guards or fresh symbols -/

/-- `g` is a symbol made fresh between `s` and `s'`. -/
def FreshIn (o : Ops) (s s' : St) (g : SmtTerm) : Prop :=
  ∃ n pfx T, s.next ≤ n ∧ n < s'.next ∧ g = o.fresh n pfx T

/-- From `s` to `s'`: no fresh symbol is made twice, the guarded clauses of `s` are kept first, and each
one added is guarded by a guard that `A` says or by a symbol fresh in between. -/
def GGrows (o : Ops) (A : SmtTerm → Prop) (s s' : St) : Prop :=
  s.next ≤ s'.next ∧ s.clauses.guarded <+: s'.clauses.guarded ∧
    ∀ x ∈ s'.clauses.guarded.drop s.clauses.guarded.length, A x.1 ∨ FreshIn o s s' x.1

/-- Every run of `m` grows the state so, and gives what `Q` says. -/
def Keeps (o : Ops) (A : SmtTerm → Prop) {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, GGrows o A s (m s).2 ∧ Q (m s).1

variable {o : Ops} {A B : SmtTerm → Prop}

theorem FreshIn.mono {s0 s1 s2 s3 : St} {g : SmtTerm} (h : FreshIn o s1 s2 g) (h0 : s0.next ≤ s1.next)
    (h3 : s2.next ≤ s3.next) : FreshIn o s0 s3 g := by
  obtain ⟨n, pfx, T, h1, h2, rfl⟩ := h
  exact ⟨n, pfx, T, by omega, by omega, rfl⟩

theorem ggrows_refl (s : St) : GGrows o A s s :=
  ⟨Nat.le_refl _, List.prefix_refl _, fun x hx => by simp at hx⟩

theorem ggrows_trans {s1 s2 s3 : St} (h12 : GGrows o A s1 s2) (h23 : GGrows o A s2 s3) : GGrows o A s1 s3 := by
  refine ⟨Nat.le_trans h12.1 h23.1, h12.2.1.trans h23.2.1, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := h23.2.1
  have hl := h12.2.1.length_le
  rw [← ht, List.drop_append_of_le_length hl] at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases h12.2.2 x hx with h | h
    · exact .inl h
    · exact .inr (h.mono (Nat.le_refl _) h23.1)
  · have hx' : x ∈ s3.clauses.guarded.drop s2.clauses.guarded.length := by
      rw [← ht, List.drop_left]; exact hx
    rcases h23.2.2 x hx' with h | h
    · exact .inl h
    · exact .inr (h.mono h12.1 (Nat.le_refl _))

theorem GGrows.weaken {s s' : St} (h : GGrows o A s s') (hAB : ∀ g, A g → B g) : GGrows o B s s' :=
  ⟨h.1, h.2.1, fun x hx => (h.2.2 x hx).imp (hAB _) id⟩

/-- A run that changes no guarded clause and makes no fresh symbol. -/
theorem ggrows_of_eq {s s' : St} (hn : s.next ≤ s'.next) (hg : s'.clauses.guarded = s.clauses.guarded) :
    GGrows o A s s' :=
  ⟨hn, hg ▸ List.prefix_refl _, fun x hx => by rw [hg] at hx; simp at hx⟩

theorem run_bind {α β : Type} (m : G α) (f : α → G β) (s : St) : (m >>= f) s = f (m s).1 (m s).2 := rfl
theorem run_pure {α : Type} (a : α) (s : St) : (pure a : G α) s = (a, s) := rfl
theorem run_get (s : St) : (get : G St) s = (s, s) := rfl
theorem run_modifyC (f : Clauses → Clauses) (s : St) :
    G.modifyC f s = ((), { s with clauses := f s.clauses }) := rfl
theorem run_fresh (pfx : String) (T : SmtType) (s : St) :
    G.fresh o pfx T s = (o.fresh s.next pfx T, { s with next := s.next + 1 }) := rfl

theorem keeps_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Keeps o A (pure a : G α) Q :=
  fun s => ⟨ggrows_refl s, h⟩

theorem keeps_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop}
    (hm : Keeps o A m Q) (hf : ∀ a, Q a → Keeps o A (f a) R) : Keeps o A (m >>= f) R := fun s => by
  rw [run_bind]
  have h1 := hm s
  have h2 := hf _ h1.2 (m s).2
  exact ⟨ggrows_trans h1.1 h2.1, h2.2⟩

theorem Keeps.mono {α : Type} {m : G α} {Q R : α → Prop} (hm : Keeps o A m Q) (h : ∀ a, Q a → R a) :
    Keeps o A m R := fun s => ⟨(hm s).1, h _ (hm s).2⟩

theorem Keeps.weaken {α : Type} {m : G α} {Q : α → Prop} (hm : Keeps o A m Q) (hAB : ∀ g, A g → B g) :
    Keeps o B m Q := fun s => ⟨(hm s).1.weaken hAB, (hm s).2⟩

/-- A run on the path `q` is one on a path that `A` says. -/
theorem Keeps.lift {α : Type} {m : G α} {Q : α → Prop} {q : SmtTerm} (hm : Keeps o (· = q) m Q) (hq : A q) :
    Keeps o A m Q := hm.weaken fun _ h => h ▸ hq

theorem keeps_modifyC {f : Clauses → Clauses} (hf : ∀ c, (f c).guarded = c.guarded) :
    Keeps o A (G.modifyC f) (fun _ => True) := fun s => by
  rw [run_modifyC]; exact ⟨ggrows_of_eq (Nat.le_refl _) (hf _), trivial⟩

theorem keeps_get : Keeps o A (get : G St) (fun _ => True) := fun s => by
  rw [run_get]; exact ⟨ggrows_refl s, trivial⟩

theorem keeps_fresh (pfx : String) (T : SmtType) : Keeps o A (G.fresh o pfx T) (fun _ => True) := fun s => by
  rw [run_fresh]; exact ⟨ggrows_of_eq (by simp) rfl, trivial⟩

/-- **A fresh symbol guards what follows**: the clauses after it may be guarded by it too. -/
theorem keeps_fresh_bind {β : Type} {pfx : String} {T : SmtType} {f : SmtTerm → G β} {R : β → Prop}
    (hf : ∀ b, Keeps o (fun g => A g ∨ g = b) (f b) R) : Keeps o A (G.fresh o pfx T >>= f) R := fun s => by
  rw [run_bind, run_fresh]
  dsimp only
  obtain ⟨⟨hn, hp, hx⟩, hR⟩ := hf (o.fresh s.next pfx T) { s with next := s.next + 1 }
  refine ⟨⟨by simp at hn; omega, hp, fun x hx' => ?_⟩, hR⟩
  rcases hx x hx' with (h | h) | h
  · exact .inl h
  · exact .inr ⟨s.next, pfx, T, Nat.le_refl _, by simp at hn; omega, h⟩
  · exact .inr (h.mono (by simp) (Nat.le_refl _))

theorem keeps_guarded {b : SmtTerm} (e : SmtTerm) (t : Tag) (hb : A b) :
    Keeps o A (G.guarded b e t) (fun _ => True) := fun s => by
  refine ⟨⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, fun x hx => ?_⟩, trivial⟩
  change x ∈ (s.clauses.guarded ++ [(b, e, t)]).drop s.clauses.guarded.length at hx
  rw [List.drop_left] at hx
  simp only [List.mem_singleton] at hx
  subst hx; exact .inl hb

theorem keeps_defn (e : SmtTerm) (t : Tag) : Keeps o A (G.defn e t) (fun _ => True) :=
  keeps_modifyC fun _ => rfl

theorem keeps_meaning (l r : SmtTerm) : Keeps o A (G.meaning l r) (fun _ => True) := by
  unfold G.meaning; split
  · exact keeps_pure trivial
  · exact keeps_modifyC fun _ => rfl

theorem keeps_outside (e : SmtTerm) : Keeps o A (G.outside e) (fun _ => True) :=
  keeps_modifyC fun _ => rfl

theorem keeps_floor (e : SmtTerm) (T : SmtType) : Keeps o A (G.floor o e T) (fun _ => True) :=
  keeps_bind (keeps_outside e) fun _ _ => by split; exact keeps_pure trivial; exact keeps_fresh _ _

theorem keeps_define (g id c : SmtTerm) (cs role : String) :
    Keeps o A (G.define g id c cs role) (fun _ => True) :=
  keeps_bind (keeps_modifyC fun _ => rfl) fun _ _ => keeps_meaning _ _

theorem keeps_failure {g : SmtTerm} (c : SmtTerm) (cs : String) (hg : A g) :
    Keeps o A (G.failure o g c cs) (fun _ => True) := by
  unfold G.failure
  split
  · exact keeps_guarded _ _ hg
  · exact keeps_bind (keeps_fresh _ _) fun _ _ => keeps_bind (keeps_modifyC fun _ => rfl) fun _ _ =>
      keeps_bind (keeps_guarded _ _ hg) fun _ _ => keeps_bind (keeps_meaning _ _) fun _ _ => keeps_defn _ _

theorem keeps_noteFailure (f : SmtTerm) : Keeps o A (G.noteFailure f) (fun _ => True) :=
  keeps_modifyC fun _ => rfl

theorem keeps_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) :
    Keeps o A (G.quant p pol inst q) (fun _ => True) :=
  keeps_modifyC fun _ => rfl

theorem keeps_noteBuild (cls : Option SmtTerm) (v res : SmtTerm) :
    Keeps o A (G.noteBuild cls v res) (fun _ => True) := by
  unfold G.noteBuild; split
  · exact fun _ => ⟨ggrows_of_eq (Nat.le_refl _) rfl, trivial⟩
  · exact keeps_pure trivial

theorem keeps_noteRead (p re rep : SmtTerm) : Keeps o A (G.noteRead p re rep) (fun _ => True) :=
  fun _ => ⟨ggrows_of_eq (Nat.le_refl _) rfl, trivial⟩

theorem keeps_typing (p re : SmtTerm) (t : QTyping) : Keeps o A (G.typing p re t) (fun _ => True) :=
  keeps_modifyC fun _ => rfl

theorem keeps_notePolarized (d : SmtTerm) (k : Option Bool) : Keeps o A (G.notePolarized o d k) (fun _ => True) := by
  unfold G.notePolarized; split
  · exact fun _ => ⟨ggrows_of_eq (Nat.le_refl _) rfl, trivial⟩
  · exact keeps_pure trivial

/-- `own` changes only the constructions and the reads of quotients. -/
theorem keeps_own {α : Type} {m : G α} {Q : α → Prop} (hm : Keeps o A m Q) : Keeps o A (G.own m) Q :=
  fun s => hm { s with builds := [], reads := [] }

theorem keeps_mapM {α β : Type} {f : α → G β} :
    ∀ {l : List α}, (∀ a ∈ l, Keeps o A (f a) (fun _ => True)) → Keeps o A (l.mapM f) (fun _ => True)
  | [], _ => keeps_pure trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact keeps_bind (h a (by simp)) fun _ _ =>
      keeps_bind (keeps_mapM fun a ha => h a (by simp [ha])) fun _ _ => keeps_pure trivial

theorem keeps_mapArgsM {r : SmtTerm → G SmtTerm} {e : SmtTerm} (hr : ∀ a, Keeps o A (r a) (fun _ => True)) :
    Keeps o A (mapArgsM r e) (fun _ => True) := by
  unfold mapArgsM
  exact keeps_bind (keeps_mapM fun a _ => hr a) fun _ _ => keeps_pure trivial

/-! ## The helpers of the generator -/

section
variable {p : SmtTerm} (hp : A p)
include hp

theorem keeps_recOp {r : SmtTerm → G SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a, Keeps o A (r a) (fun _ => True)) : Keeps o A (recOp o r p fs e) (fun _ => True) := by
  unfold recOp
  refine keeps_bind (keeps_mapArgsM hr) fun res _ => ?_
  split
  · split
    · exact keeps_pure trivial
    · split
      · exact keeps_bind (keeps_failure _ _ hp) fun _ _ => keeps_pure trivial
      · exact keeps_pure trivial
  · exact keeps_pure trivial

theorem keeps_recCons {r : SmtTerm → G SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a, Keeps o A (r a) (fun _ => True)) : Keeps o A (recCons o r p fs e) (fun _ => True) := by
  unfold recCons
  refine keeps_bind (keeps_mapArgsM hr) fun res _ => ?_
  refine keeps_bind (keeps_fresh _ _) fun v _ => ?_
  refine keeps_bind (keeps_guarded _ _ hp) fun _ _ => keeps_bind (keeps_meaning _ _) fun _ _ =>
    keeps_bind (keeps_noteBuild _ _ _) fun _ _ => ?_
  split
  · split
    · exact keeps_pure trivial
    · split
      · exact keeps_bind (hr _) fun c _ => keeps_bind (keeps_failure _ _ hp) fun _ _ => keeps_pure trivial
      · exact keeps_pure trivial
  · exact keeps_pure trivial

theorem keeps_readValue (re : SmtTerm) : Keeps o A (G.readValue o p re) (fun _ => True) := by
  unfold G.readValue
  split
  · exact keeps_pure trivial
  · exact keeps_bind (keeps_fresh _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hp) fun _ _ =>
      keeps_bind (keeps_meaning _ _) fun _ _ => keeps_pure trivial

theorem keeps_quotRep (re : SmtTerm) : Keeps o A (quotRep o p re) (fun _ => True) := by
  unfold quotRep
  refine keeps_bind keeps_get fun st _ => ?_
  split
  · exact keeps_pure trivial
  · split
    · exact keeps_pure trivial
    · exact keeps_bind (keeps_fresh _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hp) fun _ _ =>
        keeps_bind (keeps_meaning _ _) fun _ _ => keeps_bind (keeps_readValue hp _) fun _ _ =>
        keeps_bind (keeps_noteRead _ _ _) fun _ _ => keeps_pure trivial

theorem keeps_recTruth {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {fs : List SmtTerm}
    {e : SmtTerm} {pol : Option Bool} (hr : ∀ a, Keeps o A (r a) (fun _ => True))
    (hq : ∀ a q, Keeps o A (rq a q) (fun _ => True)) : Keeps o A (recTruth o r rq p fs e pol) (fun _ => True) := by
  unfold recTruth
  refine keeps_bind (keeps_recOp hp hr) fun call _ => ?_
  split
  · exact keeps_pure trivial
  · split
    · exact keeps_bind (hq _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hp) fun _ _ => keeps_pure trivial
    · exact keeps_bind (hq _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hp) fun _ _ => keeps_pure trivial
    · exact keeps_bind (hq _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hp) fun _ _ =>
        keeps_bind (keeps_guarded _ _ hp) fun _ _ => keeps_pure trivial

theorem keeps_recTail {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {fs : List SmtTerm}
    {e : SmtTerm} {pol : Option Bool} (hr : ∀ a, Keeps o A (r a) (fun _ => True))
    (hq : ∀ a q, Keeps o A (rq a q) (fun _ => True)) : Keeps o A (recTail o r rq p fs e pol) (fun _ => True) := by
  unfold recTail
  split
  · exact keeps_bind (hr _) fun x' _ => keeps_bind (keeps_quotRep hp x') fun _ _ => keeps_pure trivial
  · split
    · exact keeps_recTruth hp hr hq
    · split
      · exact keeps_recCons hp hr
      · exact keeps_recOp hp hr

theorem keeps_letBound (re : SmtTerm) : Keeps o A (letBound o p re) (fun _ => True) := by
  unfold letBound
  split
  · exact keeps_pure trivial
  · exact keeps_bind (keeps_fresh _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hp) fun _ _ =>
      keeps_bind (keeps_meaning _ _) fun _ _ => keeps_pure trivial

theorem keeps_recForall {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hr : ∀ a pol', Keeps o A (r p a pol') (fun _ => True)) : Keeps o A (recForall o r p e pol) (fun _ => True) := by
  unfold recForall
  refine keeps_bind (keeps_mapM fun a _ => hr a _) fun _ _ => ?_
  refine keeps_bind (keeps_mapM fun x _ => ?_) fun _ _ => keeps_pure trivial
  dsimp only
  split
  · exact hr _ _
  · split
    · exact keeps_bind (keeps_quant _ _ _ _) fun _ _ => keeps_pure trivial
    · exact keeps_bind (keeps_fresh _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hp) fun _ _ =>
        keeps_bind (keeps_meaning _ _) fun _ _ => keeps_bind (keeps_quant _ _ _ _) fun _ _ => keeps_pure trivial
    · exact keeps_bind (keeps_fresh _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hp) fun _ _ =>
        keeps_bind (keeps_meaning _ _) fun _ _ => keeps_bind (keeps_fresh _ _) fun _ _ =>
        keeps_bind (keeps_defn _ _) fun _ _ => keeps_bind (keeps_quant _ _ _ _) fun _ _ =>
        keeps_bind (keeps_quant _ _ _ _) fun _ _ => keeps_pure trivial

end

/-! ## The merge of the calls of the branches of a conditional -/

theorem fst_replaceCall (c v : SmtTerm) (gs : List (SmtTerm × SmtTerm × Tag)) :
    (replaceCall c v gs).map (·.1) = gs.map (·.1) := by
  unfold replaceCall
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  split <;> rfl

theorem keeps_mergedArg {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, Keeps o (· = q) (r q a) (fun _ => True)) {cond bm ta ea : SmtTerm} (hbm : A bm) :
    Keeps o A (G.mergedArg o r cond bm ta ea) (fun _ => True) := by
  unfold G.mergedArg
  refine keeps_bind ((hr bm _).lift hbm) fun a _ => ?_
  split
  · exact keeps_pure trivial
  · split
    · exact keeps_pure trivial
    · exact keeps_bind (keeps_fresh _ _) fun _ _ => keeps_bind (keeps_guarded _ _ hbm) fun _ _ =>
        keeps_bind (keeps_meaning _ _) fun _ _ => keeps_pure trivial

/-- **The merged blocker is one of those made before, or fresh**: what follows may be guarded by it. -/
theorem keeps_mergedBlocker_bind {β : Type} {mb : List (List SmtTerm × SmtTerm)} {bl : List SmtTerm}
    {k : SmtTerm × List (List SmtTerm × SmtTerm) → G β} {R : β → Prop} (hmb : ∀ y ∈ mb, A y.2)
    (hk : ∀ B : SmtTerm → Prop, (∀ g, A g → B g) → ∀ bm mb', B bm → (∀ y ∈ mb', B y.2) →
      Keeps o B (k (bm, mb')) R) :
    Keeps o A (G.mergedBlocker o mb bl >>= k) R := by
  unfold G.mergedBlocker
  split
  · next bl' b h =>
    rw [pure_bind]
    exact hk A (fun _ h => h) b mb (hmb _ (List.mem_of_find?_eq_some h)) hmb
  · rw [bind_assoc]
    refine keeps_fresh_bind fun b => ?_
    rw [bind_assoc]; refine keeps_bind (keeps_defn _ _) fun _ _ => ?_
    rw [bind_assoc]; refine keeps_bind (keeps_meaning _ _) fun _ _ => ?_
    rw [pure_bind]
    refine hk _ (fun _ h => .inl h) b _ (.inr rfl) fun y hy => ?_
    rcases List.mem_append.mp hy with hy | hy
    · exact .inl (hmb y hy)
    · simp only [List.mem_singleton] at hy; subst hy; exact .inr rfl

/-- **The merge loop keeps the guards of the branches and guards what it adds by its blockers**, which
are those made before (`mb`) or fresh. -/
theorem keeps_mergeLoop {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, Keeps o (· = q) (r q a) (fun _ => True)) (cond : SmtTerm) (ms0 : List (SmtTerm × SmtTerm)) :
    ∀ (A : SmtTerm → Prop) (k : Nat) (ms : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
      (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)), (∀ y ∈ mb, A y.2) →
      Keeps o A (G.mergeLoop o r cond ms0 k ms mb T E)
        (fun TE => TE.1.map (·.1) = T.map (·.1) ∧ TE.2.map (·.1) = E.map (·.1))
  | _, 0, _, _, T, E, _ => by unfold G.mergeLoop; exact keeps_pure ⟨rfl, rfl⟩
  | _, _ + 1, [], _, T, E, _ => by unfold G.mergeLoop; exact keeps_pure ⟨rfl, rfl⟩
  | A, k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, hmb => by
    unfold G.mergeLoop
    refine keeps_bind keeps_get fun _ _ => ?_
    dsimp only
    split
    · exact keeps_mergeLoop hr cond ms0 A k rest mb T E hmb
    refine keeps_fresh_bind fun v => ?_
    refine keeps_mergedBlocker_bind (fun y hy => .inl (hmb y hy)) fun B _ bm mb' hbm hmb' => ?_
    dsimp only
    refine keeps_bind (keeps_mapM fun _ _ => keeps_mergedArg hr hbm) fun args _ => ?_
    refine keeps_bind (keeps_guarded _ _ hbm) fun _ _ => keeps_bind (keeps_meaning _ _) fun _ _ => ?_
    refine (keeps_mergeLoop hr cond ms0 B k _ mb' _ _ hmb').mono fun TE h => ?_
    rw [h.1, h.2, fst_replaceCall, fst_replaceCall]
    exact ⟨rfl, rfl⟩

/-- What the merge of the calls does from `s` to `s'`, where the clauses of the branches are those from the
`k0`-th: it keeps the clauses before them, keeps the guards of all of them in place, and guards those that
it adds by fresh symbols. -/
def MergeOk (o : Ops) (k0 : Nat) (s s' : St) : Prop :=
  s.next ≤ s'.next ∧ s'.clauses.guarded.take k0 = s.clauses.guarded.take k0 ∧
    ∃ new : List SmtTerm, s'.clauses.guarded.map (·.1) = s.clauses.guarded.map (·.1) ++ new ∧
      ∀ g ∈ new, FreshIn o s s' g

theorem take_drop_take {α : Type} (l : List α) {k0 k1 : Nat} (h : k0 ≤ k1) :
    l.take k0 ++ (l.drop k0).take (k1 - k0) ++ l.drop k1 = l := by
  have : l.drop k1 = (l.drop k0).drop (k1 - k0) := by rw [List.drop_drop]; congr 1; omega
  rw [this, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem mergeCalls_ok {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, Keeps o (· = q) (r q a) (fun _ => True)) (cond : SmtTerm) {k0 k1 : Nat} (s : St)
    (h01 : k0 ≤ k1) (h1 : k1 ≤ s.clauses.guarded.length) :
    MergeOk o k0 s (G.mergeCalls o r cond k0 k1 s).2 := by
  unfold G.mergeCalls
  rw [run_bind, run_get]
  dsimp only
  split
  · rw [run_pure]; exact ⟨Nat.le_refl _, rfl, [], by simp, by simp⟩
  rw [run_bind, run_modifyC, run_bind]
  have hk0 : (s.clauses.guarded.take k0).length = k0 := by simp; omega
  obtain ⟨⟨hn, hpre, hx⟩, hTE⟩ := keeps_mergeLoop hr cond s.clauses.meanings (fun _ => False) _ _ []
    ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1) (by simp)
    { s with clauses := { s.clauses with guarded := s.clauses.guarded.take k0 } }
  generalize G.mergeLoop o r cond s.clauses.meanings _ _ [] _ _ _ = L at hn hpre hx hTE
  obtain ⟨⟨T', E'⟩, sL⟩ := L
  dsimp only at hn hpre hx hTE ⊢
  rw [run_modifyC]
  dsimp only
  refine ⟨hn, ?_, (sL.clauses.guarded.drop k0).map (·.1), ?_, fun g hg => ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.take_left' hk0]
  · simp only [List.map_append, hTE.1, hTE.2]
    conv => rhs; rw [← take_drop_take s.clauses.guarded h01]
    simp
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hg
    rw [← hk0] at hx'
    rcases hx x hx' with h | h
    · exact h.elim
    · exact h

/-- A run that grows `s` to `s4`, followed by a merge of the clauses from the end of `s`, grows `s`. -/
theorem ggrows_merge {s s4 s5 : St} (h : GGrows o A s s4) (hm : MergeOk o s.clauses.guarded.length s4 s5) :
    GGrows o A s s5 := by
  obtain ⟨hn, hpre, hx⟩ := h
  obtain ⟨hn', htake, new, hmap, hnew⟩ := hm
  have hl := hpre.length_le
  refine ⟨Nat.le_trans hn hn', ?_, fun x hx' => ?_⟩
  · have : s.clauses.guarded = s5.clauses.guarded.take s.clauses.guarded.length := by
      rw [htake]; obtain ⟨t, ht⟩ := hpre; rw [← ht, List.take_left]
    rw [this]; exact List.take_prefix _ _
  · have hx1 : x.1 ∈ (s5.clauses.guarded.map (·.1)).drop s.clauses.guarded.length := by
      rw [← List.map_drop]; exact List.mem_map_of_mem hx'
    rw [hmap, List.drop_append_of_le_length (by simpa using hl)] at hx1
    rcases List.mem_append.mp hx1 with h1 | h1
    · rw [← List.map_drop] at h1
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h1
      rcases hx y hy with h | h
      · exact .inl (hyx ▸ h)
      · exact .inr (hyx ▸ h.mono (Nat.le_refl _) hn')
    · exact .inr ((hnew _ h1).mono hn (Nat.le_refl _))

/-- **The tail of the case of a conditional**: the branches, each followed by its last clause, then the
merge of their calls from the clauses of the first branch on, then the rest. -/
theorem keeps_iteTail {α β γ : Type} {m1 : G α} {f1 : α → G Unit} {m2 : G β} {f2 : β → G Unit}
    {fin : α → β → G γ} {R : γ → Prop} (mc : Nat → Nat → G Unit)
    (h1 : Keeps o A m1 (fun _ => True)) (hf1 : ∀ a, Keeps o A (f1 a) (fun _ => True))
    (h2 : Keeps o A m2 (fun _ => True)) (hf2 : ∀ b, Keeps o A (f2 b) (fun _ => True))
    (hmc : ∀ k0 k1 (s : St), k0 ≤ k1 → k1 ≤ s.clauses.guarded.length → MergeOk o k0 s (mc k0 k1 s).2)
    (hfin : ∀ a b, Keeps o A (fin a b) R) :
    Keeps o A (get >>= fun (st : St) => m1 >>= fun a => f1 a >>= fun _ => get >>= fun (st2 : St) =>
      m2 >>= fun b => f2 b >>= fun _ => mc st.clauses.guarded.length st2.clauses.guarded.length >>= fun _ =>
        fin a b) R := by
  intro s
  simp only [run_bind, run_get]
  obtain ⟨g1, -⟩ := h1 s
  obtain ⟨g2, -⟩ := hf1 (m1 s).1 (m1 s).2
  generalize hs2 : (f1 (m1 s).1 (m1 s).2).2 = s2 at g2 ⊢
  obtain ⟨g3, -⟩ := h2 s2
  obtain ⟨g4, -⟩ := hf2 (m2 s2).1 (m2 s2).2
  generalize (f2 (m2 s2).1 (m2 s2).2).2 = s4 at g4 ⊢
  have hm := hmc s.clauses.guarded.length s2.clauses.guarded.length s4
    (Nat.le_trans g1.2.1.length_le g2.2.1.length_le) (Nat.le_trans g3.2.1.length_le g4.2.1.length_le)
  have g5 := ggrows_merge (ggrows_trans (ggrows_trans (ggrows_trans g1 g2) g3) g4) hm
  obtain ⟨g6, hR⟩ := hfin (m1 s).1 (m2 s2).1 (mc s.clauses.guarded.length s2.clauses.guarded.length s4).2
  exact ⟨ggrows_trans g5 g6, hR⟩

/-! ## The generator -/

/-- **Each run of the generator guards the clauses that it adds by its path or by fresh symbols**, and
keeps the clauses that it is given first. -/
theorem keeps_levels (o : Ops) : ∀ n : Nat,
    (∀ p fs e pol, Keeps o (· = p) (rec o n p fs e pol) (fun _ => True)) ∧
    (∀ p fs ms b pol, Keeps o (· = p) (recLets o n p fs ms b pol) (fun _ => True)) ∧
    (∀ p fs ps pol, Keeps o (· = p) (recAnd o n p fs ps pol) (fun _ => True)) ∧
    (∀ r p fs xs pol, Keeps o (· = p) (andChain o n r p fs xs pol) (fun _ => True)) ∧
    (∀ p fs ps pol, Keeps o (· = p) (recOr o n p fs ps pol) (fun _ => True)) ∧
    (∀ r p fs xs pol, Keeps o (· = p) (orChain o n r p fs xs pol) (fun _ => True))
  | 0 => by
    refine ⟨fun p fs e pol => ?_, fun p fs ms b pol => ?_, fun p fs ps pol => ?_,
      fun r p fs xs pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
    · rw [rec]; exact keeps_floor _ _
    · rw [recLets]; exact keeps_floor _ _
    · rw [recAnd]; exact keeps_floor _ _
    · rw [andChain]; exact keeps_bind (keeps_floor _ _) fun _ _ => keeps_bind (keeps_guarded _ _ rfl) fun _ _ => keeps_pure trivial
    · rw [recOr]; exact keeps_floor _ _
    · rw [orChain]; exact keeps_bind (keeps_floor _ _) fun _ _ => keeps_bind (keeps_guarded _ _ rfl) fun _ _ => keeps_pure trivial
  | n + 1 => by
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := keeps_levels o n
    refine ⟨fun p fs e pol => ?_, fun p fs ms b pol => ?_, fun p fs ps pol => ?_,
      fun r p fs xs pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact keeps_bind (keeps_outside e) fun _ _ => keeps_pure trivial
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact keeps_bind (keeps_outside e) fun _ _ => keeps_pure trivial
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact keeps_fresh_bind fun f => keeps_bind (keeps_guarded _ _ (.inl rfl)) fun _ _ =>
              keeps_bind (keeps_meaning _ _) fun _ _ => keeps_bind (keeps_noteFailure _) fun _ _ =>
              keeps_bind (keeps_defn _ _) fun _ _ => keeps_fresh_bind fun h =>
              keeps_bind (keeps_define _ _ _ _ _) fun _ _ =>
              keeps_bind ((hrec h fs c _).lift (.inr rfl)) fun _ _ =>
              keeps_bind (keeps_guarded _ _ (.inr rfl)) fun _ _ => (hrec p fs b pol).lift (.inl (.inl rfl))
          · split
            · exact keeps_bind (hrec p fs c _) fun c' _ => keeps_bind (keeps_failure c' _ rfl) fun _ _ =>
                hrec p fs b pol
            · exact keeps_fresh_bind fun f => keeps_bind (keeps_guarded _ _ (.inl rfl)) fun _ _ =>
                keeps_bind (keeps_meaning _ _) fun _ _ => keeps_bind (keeps_noteFailure _) fun _ _ =>
                keeps_bind (keeps_defn _ _) fun _ _ => keeps_fresh_bind fun h => keeps_fresh_bind fun fl =>
                keeps_bind (keeps_define _ _ _ _ _) fun _ _ => keeps_bind (keeps_define _ _ _ _ _) fun _ _ =>
                keeps_bind ((hrec h fs c _).lift (.inl (.inr rfl))) fun _ _ =>
                keeps_bind (keeps_guarded _ _ (.inl (.inr rfl))) fun _ _ =>
                keeps_bind ((hrec fl fs c _).lift (.inr rfl)) fun _ _ =>
                keeps_bind (keeps_guarded _ _ (.inr rfl)) fun _ _ => (hrec p fs b pol).lift (.inl (.inl (.inl rfl)))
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
        | exact keeps_recTail (A := (· = p)) (p := p) rfl (fun a => hrec p fs a none) (fun a q => hrec p fs a q)
        | skip
      case eq a b =>
        cases hq : o.quotEq (.eq a b)
        rotate_left
        · exact keeps_bind (hrec p fs a none) fun re1 _ => keeps_bind (hrec p fs b none) fun re2 _ =>
            keeps_bind (keeps_fresh _ _) fun qe _ =>
            keeps_bind (keeps_guarded _ _ rfl) fun _ _ => keeps_bind (keeps_meaning _ _) fun _ _ =>
            keeps_bind (hrec p fs _ none) fun r1 _ => keeps_bind (hrec p fs _ none) fun r2 _ =>
            keeps_bind (hrec p fs _ _) fun d _ => keeps_bind (keeps_notePolarized _ _) fun _ _ =>
            keeps_bind (keeps_guarded _ _ rfl) fun _ _ => keeps_bind (keeps_typing _ _ _) fun _ _ =>
            keeps_pure trivial
        · exact keeps_recTail (A := (· = p)) (p := p) rfl (fun a => hrec p fs a none) (fun a q => hrec p fs a q)
      case not x =>
        split
        · exact keeps_recForall (A := (· = p)) (p := p) rfl fun a pol' => hrec p fs a pol'
        · exact keeps_bind (hrec p fs x _) fun _ _ => keeps_pure trivial
      case imp l r =>
        split
        · exact hor p fs _ pol
        · exact keeps_bind (hrec p fs l none) fun _ _ => keeps_bind (hrec p fs r none) fun _ _ => keeps_pure trivial
      case and => exact hand p fs _ pol
      case or => exact hor p fs _ pol
      case ite c t el =>
        split
        · exact keeps_pure trivial
        · refine keeps_fresh_bind fun b1 => keeps_fresh_bind fun b2 => keeps_fresh_bind fun r => ?_
          refine keeps_bind ((hrec p fs c none).lift (.inl (.inl (.inl rfl)))) fun c' _ => ?_
          refine keeps_bind (keeps_define _ _ _ _ _) fun _ _ => keeps_bind (keeps_define _ _ _ _ _) fun _ _ => ?_
          exact keeps_iteTail (fun k0 k1 => G.mergeCalls o (fun q a => rec o n q [] a none) b1 k0 k1)
            (keeps_own ((hrec b1 _ t pol).lift (.inl (.inl (.inr rfl)))))
            (fun _ => keeps_guarded _ _ (.inl (.inl (.inr rfl))))
            (keeps_own ((hrec b2 _ el pol).lift (.inl (.inr rfl))))
            (fun _ => keeps_guarded _ _ (.inl (.inr rfl)))
            (fun _ _ s h01 h1 => mergeCalls_ok (fun q a => hrec q [] a none) b1 s h01 h1)
            (fun _ _ => keeps_bind (keeps_meaning _ _) fun _ _ => keeps_pure trivial)
    · cases ms with
      | nil => rw [recLets]; exact hrec p fs b pol
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets p fs ms b pol
        · exact keeps_bind (hrec p fs _ none) fun re _ => keeps_bind (keeps_letBound (A := (· = p)) (p := p) rfl re) fun _ _ =>
            hlets p fs ms _ pol
    · rw [recAnd]
      split
      · exact keeps_pure trivial
      · exact keeps_bind (keeps_fresh _ _) fun r _ => keeps_bind (hachain r p fs _ pol) fun _ _ =>
          keeps_bind (keeps_meaning _ _) fun _ _ => keeps_pure trivial
    · cases xs with
      | nil => rw [andChain]; exact keeps_bind (keeps_guarded _ _ rfl) fun _ _ => keeps_pure trivial
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          exact keeps_bind (hrec p fs x pol) fun _ _ => keeps_bind (keeps_guarded _ _ rfl) fun _ _ => keeps_pure trivial
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          refine keeps_bind (hrec p fs x _) fun x' _ => keeps_fresh_bind fun b => ?_
          refine keeps_bind (keeps_define _ _ _ _ _) fun _ _ => keeps_bind (keeps_guarded _ _ (.inl rfl)) fun _ _ => ?_
          exact keeps_bind ((hachain r b _ (y :: ys) pol).lift (.inr rfl)) fun _ _ => keeps_pure trivial
    · rw [recOr]
      split
      · exact keeps_pure trivial
      · exact keeps_bind (keeps_fresh _ _) fun r _ => keeps_bind (hochain r p fs _ pol) fun _ _ =>
          keeps_bind (keeps_meaning _ _) fun _ _ => keeps_pure trivial
    · cases xs with
      | nil => rw [orChain]; exact keeps_bind (keeps_guarded _ _ rfl) fun _ _ => keeps_pure trivial
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          exact keeps_bind (hrec p fs x pol) fun _ _ => keeps_bind (keeps_guarded _ _ rfl) fun _ _ => keeps_pure trivial
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          refine keeps_bind (hrec p fs x _) fun x' _ => keeps_fresh_bind fun b => ?_
          refine keeps_bind (keeps_define _ _ _ _ _) fun _ _ => keeps_bind (keeps_guarded _ _ (.inl rfl)) fun _ _ => ?_
          exact keeps_bind ((hochain r b _ (y :: ys) pol).lift (.inr rfl)) fun _ _ => keeps_pure trivial

theorem adds_of_keeps {p : SmtTerm} {α : Type} {m : G α} {Q : α → Prop} (h : Keeps o (· = p) m Q) (s : St) :
    Adds o p m s :=
  (h s).1

/-- **The guards of the clauses that `rec` adds**: every guarded clause that a run of the generator adds
is guarded by the path of the run or by a symbol made fresh during the run, and the clauses that it is
given come first. -/
theorem adds_levels (o : Ops) : ∀ n : Nat,
    (∀ p fs e pol s, Adds o p (rec o n p fs e pol) s) ∧
    (∀ p fs ms b pol s, Adds o p (recLets o n p fs ms b pol) s) ∧
    (∀ p fs ps pol s, Adds o p (recAnd o n p fs ps pol) s) ∧
    (∀ r p fs xs pol s, Adds o p (andChain o n r p fs xs pol) s) ∧
    (∀ p fs ps pol s, Adds o p (recOr o n p fs ps pol) s) ∧
    (∀ r p fs xs pol s, Adds o p (orChain o n r p fs xs pol) s) := fun n =>
  have h := keeps_levels o n
  ⟨fun p fs e pol => adds_of_keeps (h.1 p fs e pol),
   fun p fs ms b pol => adds_of_keeps (h.2.1 p fs ms b pol),
   fun p fs ps pol => adds_of_keeps (h.2.2.1 p fs ps pol),
   fun r p fs xs pol => adds_of_keeps (h.2.2.2.1 r p fs xs pol),
   fun p fs ps pol => adds_of_keeps (h.2.2.2.2.1 p fs ps pol),
   fun r p fs xs pol => adds_of_keeps (h.2.2.2.2.2 r p fs xs pol)⟩

end Inox.Rules.Coverage.Gen
