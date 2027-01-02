/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Rules.Coverage.GeneratorRecCalls
public import Inox.Rules.Coverage.GeneratorNoLets

@[expose] public section

/-!
# The calls of a merged argument rerun the calls of the branch that their guard takes

`mergedArg` runs `rec` on the conditional `ifC b1 ta ea` of the arguments `ta`, `ea` of two calls of the
branches of a conditional on the blocker `b1`, under the merged blocker `q`. Each call of the printed clauses
and of the conditions of the paths that the run adds, and of its result, reruns a call of `ta` or `ea` of the
branch that its guard takes (`RerunAt`): this is `ArgRun` of GeneratorReach, for every fuel.

The proof follows the run with an invariant on the clauses that it adds (`CS`): their guards go through the
guard of the run (`Desc`), their calls rerun calls of the branch that their guard takes. The guard of a run only goes down the paths (and the merged blockers) that the run
adds, where what reruns under a guard reruns under those below it (`RerunAt.desc`). The merges of the calls
of the branches of a conditional inside the run use `ArgRun` of the fuel below (`ArgRunS`), whose reruns of
the calls of the inner merged argument rerun, through the inner merged blocker, the calls of the branches of
the inner conditional, which rerun those of `ta`, `ea` (`MergeCtxR.rerunAt`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Sites

/-! ## What the program must be -/

/-- What the proof needs of the program: `Hyp`, and conditionals, conjunctions and disjunctions that aren't
special. -/
structure CallHyp (o : Ops) : Prop extends Hyp o where
  specialIte : ∀ c x y, o.special (.ite c x y) = false
  guardLets : GuardKeepsLets o
  fnShaped : FnCallsShaped o

/-! ## The calls of a term -/

section
variable {o : Ops} {P Q : SmtTerm → Prop}

/-- Each call of `t` is one that `P` says. -/
def Cl (o : Ops) (P : SmtTerm → Prop) (t : SmtTerm) : Prop := ∀ fi, CallIn o t fi → P fi

theorem Cl.weaken {t : SmtTerm} (h : Cl o P t) (hPQ : ∀ f, P f → Q f) : Cl o Q t := fun fi hfi => hPQ fi (h fi hfi)

theorem cl_of_calls {t : SmtTerm} {us : List SmtTerm} (h : ∀ f, CallIn o t f → ∃ u ∈ us, CallIn o u f)
    (hu : ∀ u ∈ us, Cl o P u) : Cl o P t := fun fi hfi => by
  obtain ⟨u, hu', h'⟩ := h fi hfi
  exact hu u hu' fi h'

theorem cl_of_sub {t u : SmtTerm} (h : ∀ f, CallIn o t f → CallIn o u f) (hu : Cl o P u) : Cl o P t :=
  fun fi hfi => hu fi (h fi hfi)

theorem cl_of_noCall {t : SmtTerm} (h : NoCall o t) : Cl o P t := fun fi hfi => (h fi hfi).elim

end

/-! ## Subterms -/

/-- `u` is `t` or in an argument of it. -/
inductive SubT : SmtTerm → SmtTerm → Prop
  | refl (t : SmtTerm) : SubT t t
  | arg {t a u : SmtTerm} : a ∈ argsOf t → SubT a u → SubT t u

section
variable {o : Ops}

theorem SubT.trans {t u w : SmtTerm} (h : SubT t u) (h' : SubT u w) : SubT t w := by
  induction h with
  | refl => exact h'
  | arg ha _ ih => exact .arg ha (ih h')

theorem SubT.callIn {t u s : SmtTerm} (h : SubT t u) (hs : CallIn o u s) : CallIn o t s := by
  induction h with
  | refl => exact hs
  | arg ha _ ih => exact .arg ha (ih hs)

theorem SubT.free {P : SmtTerm → Prop} {t u : SmtTerm} (h : SubT t u) (ht : Free P t) : Free P u := by
  induction h with
  | refl => exact ht
  | arg ha _ ih => exact ih (ht.arg ha)

theorem SubT.cl {P : SmtTerm → Prop} {t u : SmtTerm} (h : SubT t u) (ht : Cl o P t) : Cl o P u :=
  cl_of_sub (fun _ hs => h.callIn hs) ht

theorem subT_arg {t a : SmtTerm} (ha : a ∈ argsOf t) : SubT t a := .arg ha (.refl a)

theorem argClosed_subT (e : SmtTerm) : ArgClosed (SubT e) := fun h ha => h.trans (subT_arg ha)

theorem subT_spineOf (t : SmtTerm) : SubT t (spineOf t).1 ∧ ∀ a ∈ (spineOf t).2, SubT t a := by
  cases t
  case Apply f a =>
    obtain ⟨h1, h2⟩ := subT_spineOf f
    have hf : SubT (.Apply f a) f := subT_arg (by simp [argsOf])
    refine ⟨by simpa [spineOf] using hf.trans h1, fun x hx => ?_⟩
    simp only [spineOf, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hf.trans (h2 x hx)
    · exact subT_arg (by simp [argsOf])
  all_goals exact ⟨by simpa [spineOf] using SubT.refl _, by simp [spineOf]⟩
termination_by sizeOf t

theorem subT_fnCalls : ∀ (n : Nat) {t c : SmtTerm}, c ∈ fnCalls o n t → SubT t c
  | 0, _, _, hc => by simp [fnCalls] at hc
  | n + 1, t, c, hc => by
    unfold fnCalls at hc
    split at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact .refl _
      · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
        exact ((subT_spineOf t).2 a ha).trans (subT_fnCalls n hc)
    · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
      exact (subT_arg ha).trans (subT_fnCalls n hc)

end

/-! ## The calls and the lets of the terms that the generator builds -/

section
variable {o : Ops} (hO : CallHyp o)
include hO

theorem CallHyp.noCall_fresh (n : Nat) (pfx : String) (T : SmtType) : NoCall o (o.fresh n pfx T) :=
  fun _ hs => hO.callIn_fresh hs

theorem CallHyp.noCall_uconst (c : native_String) (T : SmtType) : NoCall o (.UConst c T) := fun _ hs => by
  cases hs with
  | here hc => rw [hO.not_call (by intro _ _ h; cases h)] at hc; cases hc
  | arg ha _ => simp [argsOf] at ha
  | body hb _ => simp [bodiesOf] at hb

theorem CallHyp.noCall_bool (b : Bool) : NoCall o (.Boolean b) := fun _ hs => hO.callIn_bool hs

variable {P : SmtTerm → Prop}

theorem CallHyp.cl_args {t : SmtTerm} (h : ∀ f a, t ≠ .Apply f a) (hb : bodiesOf t = [])
    (ha : ∀ a ∈ argsOf t, Cl o P a) : Cl o P t :=
  cl_of_calls (fun _ hs => hO.callIn_args h hs hb) ha

theorem CallHyp.cl_not {x : SmtTerm} (hx : Cl o P x) : Cl o P (.not x) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simpa [argsOf] using hx)

theorem CallHyp.cl_eq {x y : SmtTerm} (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.eq x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hx, hy])

theorem CallHyp.cl_imp {x y : SmtTerm} (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.imp x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hx, hy])

theorem CallHyp.cl_and {x y : SmtTerm} (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.and x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hx, hy])

theorem CallHyp.cl_or {x y : SmtTerm} (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.or x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hx, hy])

theorem CallHyp.cl_ite {c x y : SmtTerm} (hc : Cl o P c) (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.ite c x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hc, hx, hy])

theorem CallHyp.cl_bool (b : Bool) : Cl o P (.Boolean b) := cl_of_noCall (hO.noCall_bool b)

theorem CallHyp.cl_fresh (n : Nat) (pfx : String) (T : SmtType) : Cl o P (o.fresh n pfx T) :=
  cl_of_noCall (hO.noCall_fresh n pfx T)

theorem CallHyp.cl_uconst (c : native_String) (T : SmtType) : Cl o P (.UConst c T) :=
  cl_of_noCall (hO.noCall_uconst c T)

theorem CallHyp.cl_andC {es : List SmtTerm} (h : ∀ e ∈ es, Cl o P e) : Cl o P (andC es) :=
  cl_of_calls (fun _ hs => hO.callIn_andC hs) h

theorem CallHyp.cl_orC {es : List SmtTerm} (h : ∀ e ∈ es, Cl o P e) : Cl o P (orC es) :=
  cl_of_calls (fun _ hs => hO.callIn_orC hs) h

theorem CallHyp.cl_notC {e : SmtTerm} (h : Cl o P e) : Cl o P (notC e) :=
  cl_of_sub (fun _ hs => hO.callIn_notC hs) h

theorem CallHyp.cl_impliesC (n : Nat) {l r : SmtTerm} (hl : Cl o P l) (hr : Cl o P r) : Cl o P (impliesC n l r) :=
  cl_of_calls (us := [l, r]) (fun _ hs => by
    rcases hO.callIn_impliesC n hs with h' | h'
    · exact ⟨l, by simp, h'⟩
    · exact ⟨r, by simp, h'⟩) (by simp [hl, hr])

theorem CallHyp.cl_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Cl o P x) : Cl o P (andOf xs) := by
  unfold andOf; split
  · exact hO.cl_bool true
  · exact cl_of_calls (fun _ hs => hO.callIn_foldr_and hs) h

theorem CallHyp.cl_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Cl o P x) : Cl o P (orOf xs) := by
  unfold orOf; split
  · exact hO.cl_bool false
  · exact cl_of_calls (fun _ hs => hO.callIn_foldr_or hs) h

theorem CallHyp.cl_ifC {c x y : SmtTerm} (hc : Cl o P c) (hx : Cl o P x) (hy : Cl o P y) : Cl o P (ifC c x y) := by
  unfold ifC
  split
  · exact hx
  · split
    all_goals first
      | exact hc
      | exact hO.cl_notC hc
      | exact hO.cl_orC (by simp [hc, hx, hy, hO.cl_notC hc])
      | exact hO.cl_andC (by simp [hc, hx, hy, hO.cl_notC hc])
      | (split
         · exact hx
         · split
           · exact hy
           · exact hO.cl_ite hc hx hy)

end

/-! ## Reruns under a guard, and under the guards below it -/

/-- A merged argument: the conditional `ifC b1 ta ea` of the arguments `ta`, `ea` of two calls of the branches
of the conditional on the blocker `b1`, under the merged blocker `q`. -/
structure MA where
  q : SmtTerm
  b1 : SmtTerm
  ta : SmtTerm
  ea : SmtTerm

/-- Each call of `t`, under the guard `g`, reruns a call of the branch of `D` that `g` takes. -/
abbrev Kn (o : Ops) (D : MA) (c : Clauses) (g t : SmtTerm) : Prop := Cl o (RerunAt o c D.q D.b1 D.ta D.ea g) t

/-- `g` is below `p`: it is `p`, or the blocker of a path that continues one below `p`, or a merged blocker
each of whose blockers is below `p`. -/
abbrev Desc (c : Clauses) (p g : SmtTerm) : Prop := Gen.Through c.paths c.defs p g

section
variable {o : Ops} {D : MA}

theorem kn_iff_reruns {c : Clauses} {g t : SmtTerm} : Kn o D c g t ↔ Reruns o c D.q g D.b1 D.ta D.ea t := Iff.rfl

theorem Desc.mono {c c' : Clauses} (hc : CSub c c') {p g : SmtTerm} (h : Desc c p g) : Desc c' p g :=
  Gen.Through.mono h (fun x hx => hc.paths x hx) hc.defs

theorem Desc.trans {c : Clauses} {p q g : SmtTerm} (h : Desc c p q) (h' : Desc c q g) : Desc c p g :=
  Gen.Through.trans h' h

theorem through_desc {c : Clauses} {x g g' : SmtTerm} (h : Sites.Through c x g) (hd : Desc c g g') :
    Sites.Through c x g' := by
  induction hd with
  | here => exact h
  | path hr _ ih => exact .row hr ih
  | merged hd _ ih => exact .merge hd ih

theorem Sites.Side.desc {c : Clauses} {g g' b1 : SmtTerm} {u : Bool} (h : Side o c g b1 u) (hd : Desc c g g') :
    Side o c g' b1 u := by
  cases h with
  | pos h => exact .pos (through_desc h hd)
  | neg h1 h2 h => exact .neg h1 h2 (through_desc h hd)
  | negc h1 h => exact .negc h1 (through_desc h hd)
  | posp h1 hx h => exact .posp h1 hx (through_desc h hd)
  | negp h1 hx h => exact .negp h1 hx (through_desc h hd)
  | lit h1 ho hl h => exact .lit h1 ho hl (through_desc h hd)
  | litn h1 ho hl h => exact .litn h1 ho hl (through_desc h hd)

theorem Sites.Excl.desc {c : Clauses} {g g' b : SmtTerm} (h : Excl o c g b) (hd : Desc c g g') : Excl o c g' b := by
  obtain ⟨b1, h⟩ := h
  exact ⟨b1, h.imp (fun h => ⟨h.1.desc hd, h.2⟩) fun h => ⟨h.1.desc hd, h.2⟩⟩

theorem Sites.Taken.desc {c : Clauses} {g g' b1 ta ea fi₀ : SmtTerm} (h : Taken o c g b1 ta ea fi₀) (hd : Desc c g g') :
    Taken o c g' b1 ta ea fi₀ :=
  h.imp (fun h => ⟨h.1, h.2.imp id (·.desc hd)⟩) fun h => ⟨h.1, h.2.imp id (·.desc hd)⟩

theorem Sites.Picks.desc {c : Clauses} {g g' x t : SmtTerm} (h : Picks o c g x t) (hd : Desc c g g') : Picks o c g' x t := by
  induction h with
  | refl => exact .refl
  | args hl _ ih => exact .args hl fun i a b ha hb => ih i a b ha hb
  | mean hm _ ih => exact .mean hm ih
  | ite hs _ ih => exact .ite (hs.desc hd) ih
  | rerun h => exact .rerun h
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem Sites.RerunAt.desc {c : Clauses} {q b1 ta ea g fi : SmtTerm} (h : RerunAt o c q b1 ta ea g fi) :
    ∀ {g'}, Desc c g g' → RerunAt o c q b1 ta ea g' fi := by
  induction h with
  | taken hp hk => exact fun hd => .taken hp (Sites.Taken.desc hk hd)
  | pick _ hp ih => exact fun hd => .pick (ih hd) (hp.desc hd)
  | merge f hd hg hq hp hr _ =>
    exact fun hd' => .merge f hd (through_desc hg hd') (fun b hb he => hq b hb fun hx => he (hx.desc hd'))
      (fun b hb he => hp b hb fun hx => he (hx.desc hd')) fun b hb he => hr b hb fun hx => he (hx.desc hd')

theorem Kn.desc {c : Clauses} {g g' t : SmtTerm} (h : Kn o D c g t) (hd : Desc c g g') : Kn o D c g' t :=
  fun fi hfi => (h fi hfi).desc hd

theorem Kn.mono {c c' : Clauses} (hc : CSub c c') {g t : SmtTerm} (h : Kn o D c g t) : Kn o D c' g t :=
  fun fi hfi => (h fi hfi).mono hc

end

/-! ## Runs whose clauses rerun the calls of the branches

A run on the path `p`, below the merged blocker `D.q`: each printed clause and path condition that it adds is
under a guard below `p`, and its calls rerun calls of the branch of `D` that its guard takes. -/

/-- From `s` to `s'`, on the path `p`: the state grows, and the printed clauses and paths added are under guards
below `p`, with their calls rerun under their guards; the paths added define blockers. -/
structure CS (o : Ops) (D : MA) (p : SmtTerm) (s s' : St) : Prop where
  grow : Grow s s'
  means : s.clauses.meanings <+: s'.clauses.meanings
  cls : ∀ x ∈ s'.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = false →
    Thr s' p x.1 ∧ Kn o D s'.clauses x.1 x.2.1
  pth : ∀ y ∈ s'.clauses.paths.drop s.clauses.paths.length,
    Blk o y.1 ∧ Thr s' p y.2.1 ∧ Kn o D s'.clauses y.2.1 y.2.2.1

/-- What the terms that `K` says being known under `p` gives, where the blockers that `A` says are below `p`. -/
def Der (o : Ops) (D : MA) (p : SmtTerm) (A K : SmtTerm → Prop) (t : SmtTerm) : Prop :=
  ∀ c : Clauses, (∀ g, A g → Desc c p g) → (∀ u, K u → Kn o D c p u) → Kn o D c p t

/-- Every run of `m` on the path `p` below `D.q`, from a state where the blockers that `A` says are below `p` and
the terms that `K` says are known under `p`, keeps `CS`, gives a result that `Q` says, and knows under `p` the
terms that `R` says of the result. -/
def CKg (o : Ops) (D : MA) (p : SmtTerm) (A K : SmtTerm → Prop) {α : Type} (m : G α) (Q : α → Prop)
    (R : α → SmtTerm → Prop) : Prop :=
  ∀ s, Thr s D.q p → (∀ g, A g → Thr s p g) → (∀ u, K u → Kn o D s.clauses p u) →
    CS o D p s (m s).2 ∧ Q (m s).1 ∧ ∀ t, R (m s).1 t → Kn o D (m s).2.clauses p t

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A A' K K' : SmtTerm → Prop}

theorem Grow.csub {s s' : St} (h : Grow s s') (hm : s.clauses.meanings <+: s'.clauses.meanings) :
    CSub s.clauses s'.clauses :=
  ⟨fun _ hx => h.paths.subset hx, fun _ hx => h.defs.subset hx, fun _ hx => hm.subset hx⟩

theorem CS.csub {s s' : St} (h : CS o D p s s') : CSub s.clauses s'.clauses := h.grow.csub h.means

theorem CS.kn {s s' : St} {g t : SmtTerm} (h : CS o D p s s') (ht : Kn o D s.clauses g t) : Kn o D s'.clauses g t :=
  ht.mono h.csub

theorem CS.thr {s s' : St} {x g : SmtTerm} (h : CS o D p s s') (ht : Thr s x g) : Thr s' x g := ht.mono h.grow

theorem CS.refl (s : St) : CS o D p s s :=
  ⟨Grow.refl s, List.prefix_refl _, fun _ hx => (nmem_drop_len hx).elim, fun _ hx => (nmem_drop_len hx).elim⟩

theorem mem_drop_append_len {α : Type} {l t : List α} {n : Nat} {x : α} (hn : n ≤ l.length)
    (hx : x ∈ (l ++ t).drop n) : x ∈ l.drop n ∨ x ∈ (l ++ t).drop l.length := by
  rw [List.drop_append_of_le_length hn] at hx
  rcases List.mem_append.mp hx with h | h
  · exact .inl h
  · exact .inr (by rw [List.drop_left]; exact h)

theorem CS.trans {s1 s2 s3 : St} (h : CS o D p s1 s2) (h' : CS o D p s2 s3) : CS o D p s1 s3 := by
  refine ⟨h.grow.trans h'.grow, h.means.trans h'.means, fun x hx hh => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht⟩ := h'.grow.guarded
    rw [← ht] at hx
    rcases mem_drop_append_len h.grow.guarded.length_le hx with hx | hx
    · obtain ⟨h1, h2⟩ := h.cls x hx hh; exact ⟨h'.thr h1, h'.kn h2⟩
    · rw [ht] at hx; exact h'.cls x hx hh
  · obtain ⟨t, ht⟩ := h'.grow.paths
    rw [← ht] at hy
    rcases mem_drop_append_len h.grow.paths.length_le hy with hy | hy
    · obtain ⟨h1, h2, h3⟩ := h.pth y hy; exact ⟨h1, h'.thr h2, h'.kn h3⟩
    · rw [ht] at hy; exact h'.pth y hy

/-- A run on a path `p'` below `p` is one on `p`. -/
theorem CS.lift {p' : SmtTerm} {s s' : St} (h : CS o D p' s s') (hp : Thr s p p') : CS o D p s s' :=
  ⟨h.grow, h.means, fun x hx hh => ⟨(h.cls x hx hh).1.trans (h.thr hp), (h.cls x hx hh).2⟩,
    fun y hy => ⟨(h.pth y hy).1, (h.pth y hy).2.1.trans (h.thr hp), (h.pth y hy).2.2⟩⟩

theorem cs_of_eq {s s' : St} (hn : s.next ≤ s'.next) (hg : s'.clauses.guarded = s.clauses.guarded)
    (hp : s'.clauses.paths = s.clauses.paths) (hd : s.clauses.defs <+: s'.clauses.defs)
    (hm : s.clauses.meanings <+: s'.clauses.meanings) : CS o D p s s' :=
  ⟨⟨hn, hg ▸ List.prefix_refl _, hp ▸ List.prefix_refl _, hd⟩, hm, fun x hx => by rw [hg] at hx; simp at hx,
    fun q hq => by rw [hp] at hq; simp at hq⟩

theorem Der.of {t : SmtTerm} (h : K t) : Der o D p A K t := fun _ _ hs => hs t h

theorem Der.weaken {t : SmtTerm} (h : Der o D p A K t) (hA : ∀ g, A g → A' g) (hK : ∀ u, K u → K' u) :
    Der o D p A' K' t :=
  fun c ha hs => h c (fun g hg => ha g (hA g hg)) fun u hu => hs u (hK u hu)

theorem ckg_pure {α : Type} {Q : α → Prop} {R : α → SmtTerm → Prop} {a : α} (hQ : Q a)
    (hR : ∀ t, R a t → Der o D p A K t) : CKg o D p A K (pure a : G α) Q R :=
  fun s _ ha hs => ⟨CS.refl s, hQ, fun t ht => hR t ht s.clauses ha hs⟩

theorem ckg_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : α → SmtTerm → Prop} {Q' : β → Prop}
    {R' : β → SmtTerm → Prop} (hm : CKg o D p A K m Q R)
    (hf : ∀ a, Q a → CKg o D p A (fun t => K t ∨ R a t) (f a) Q' R') :
    CKg o D p A K (m >>= f) Q' R' := fun s hq ha hs => by
  rw [run_bind]
  obtain ⟨h1, hQ, hr⟩ := hm s hq ha hs
  obtain ⟨h2, hQ', hr'⟩ := hf _ hQ (m s).2 (h1.thr hq) (fun g hg => h1.thr (ha g hg)) fun t ht => by
    rcases ht with ht | ht
    · exact h1.kn (hs t ht)
    · exact hr t ht
  exact ⟨h1.trans h2, hQ', hr'⟩

theorem CKg.mono {α : Type} {m : G α} {Q Q' : α → Prop} {R R' : α → SmtTerm → Prop} (hm : CKg o D p A K m Q R)
    (hQ : ∀ a, Q a → Q' a) (hR : ∀ a t, R' a t → R a t) : CKg o D p A K m Q' R' := fun s hq ha hs => by
  obtain ⟨h1, h2, h3⟩ := hm s hq ha hs
  exact ⟨h1, hQ _ h2, fun t ht => h3 t (hR _ t ht)⟩

theorem CKg.weakenK {α : Type} {m : G α} {Q : α → Prop} {R : α → SmtTerm → Prop} (hm : CKg o D p A K m Q R)
    (hA : ∀ g, A g → A' g) (hK : ∀ t, K t → Der o D p A' K' t) : CKg o D p A' K' m Q R := fun s hq ha hs =>
  hm s hq (fun g hg => ha g (hA g hg)) fun t ht =>
    hK t ht s.clauses (fun g hg => ha g hg) hs

theorem ckg_modifyC {f : Clauses → Clauses} (hg : ∀ c, (f c).guarded = c.guarded) (hp : ∀ c, (f c).paths = c.paths)
    (hd : ∀ c, c.defs <+: (f c).defs) (hm : ∀ c, c.meanings <+: (f c).meanings) :
    CKg o D p A K (G.modifyC f) (fun _ => True) (fun _ _ => False) := fun s _ _ _ => by
  rw [run_modifyC]
  exact ⟨cs_of_eq (Nat.le_refl _) (hg _) (hp _) (hd _) (hm _), trivial, fun _ h => h.elim⟩

theorem ckg_typing (q re : SmtTerm) (t : QTyping) : CKg o D p A K (G.typing q re t) (fun _ => True) (fun _ _ => False) :=
  ckg_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => List.prefix_refl _)

theorem ckg_notePolarized (o : Ops) (d : SmtTerm) (known : Option Bool) :
    CKg o D p A K (G.notePolarized o d known) (fun _ => True) (fun _ _ => False) := by
  unfold G.notePolarized
  split
  · exact fun s _ _ _ => ⟨cs_of_eq (Nat.le_refl _) rfl rfl (List.prefix_refl _) (List.prefix_refl _), trivial,
      fun _ h => h.elim⟩
  · exact ckg_pure trivial fun _ h => h.elim

theorem ckg_get : CKg o D p A K (get : G St) (fun _ => True) (fun _ _ => False) := fun s _ _ _ => by
  rw [run_get]; exact ⟨CS.refl s, trivial, fun _ h => h.elim⟩

theorem ckg_fresh (hO : CallHyp o) (pfx : String) (T : SmtType) :
    CKg o D p A K (G.fresh o pfx T) (fun v => ∃ k, v = o.fresh k pfx T) (fun v t => t = v) := fun s _ _ _ => by
  rw [run_fresh]
  exact ⟨cs_of_eq (by simp) rfl rfl (List.prefix_refl _) (List.prefix_refl _), ⟨_, rfl⟩, fun t ht => by
    subst ht; exact cl_of_noCall (hO.noCall_fresh _ _ _)⟩

theorem ckg_fresh_blk (hO : CallHyp o) :
    CKg o D p A K (G.fresh o "b" .Bool) (fun v => Blk o v) (fun v t => t = v) :=
  (ckg_fresh hO "b" .Bool).mono (fun _ ⟨k, h⟩ => ⟨k, h⟩) fun _ _ h => h

/-- A printed clause under `b`, which is `p` or below it, of a term known under `p`. -/
theorem ckg_guarded {b e : SmtTerm} {t : Tag} (hb : b = p ∨ A b) (he : Der o D p A K e) :
    CKg o D p A K (G.guarded b e t) (fun _ => True) (fun _ _ => False) := fun s _ ha hs => by
  have hbt : Thr s p b := by rcases hb with rfl | hb; exact .here; exact ha b hb
  refine ⟨⟨⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, List.prefix_refl _, List.prefix_refl _⟩, List.prefix_refl _,
    fun x hx _ => ?_, fun q hq => (nmem_drop_len hq).elim⟩, trivial, fun _ h => h.elim⟩
  change x ∈ (s.clauses.guarded ++ [(b, e, t)]).drop s.clauses.guarded.length at hx
  rw [List.drop_left] at hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact ⟨hbt.mono (Grow.refl s |> fun _ => ⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, List.prefix_refl _, List.prefix_refl _⟩),
    Kn.mono (c := s.clauses) (c' := { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] }) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
      ((he s.clauses (fun g hg => ha g hg) hs).desc hbt)⟩

theorem ckg_guardedHidden {b e : SmtTerm} {t : Tag} (ht : hiddenTag t = true) :
    CKg o D p A K (G.guarded b e t) (fun _ => True) (fun _ _ => False) := fun s _ _ _ => by
  refine ⟨⟨⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, List.prefix_refl _, List.prefix_refl _⟩, List.prefix_refl _,
    fun x hx hh => ?_, fun q hq => (nmem_drop_len hq).elim⟩, trivial, fun _ h => h.elim⟩
  change x ∈ (s.clauses.guarded ++ [(b, e, t)]).drop s.clauses.guarded.length at hx
  rw [List.drop_left] at hx
  simp only [List.mem_singleton] at hx
  subst hx
  rw [ht] at hh; cases hh

theorem ckg_defn (e : SmtTerm) (t : Tag) : CKg o D p A K (G.defn e t) (fun _ => True) (fun _ _ => False) :=
  ckg_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨[(e, t)], rfl⟩) (fun _ => List.prefix_refl _)

theorem ckg_meaning (l r : SmtTerm) : CKg o D p A K (G.meaning l r) (fun _ => True) (fun _ _ => False) := by
  unfold G.meaning; split
  · exact ckg_pure trivial fun _ h => h.elim
  · exact ckg_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => ⟨[(l, r)], rfl⟩)

theorem ckg_outside (e : SmtTerm) : CKg o D p A K (G.outside e) (fun _ => True) (fun _ _ => False) :=
  ckg_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => List.prefix_refl _)

theorem ckg_noteFailure (f : SmtTerm) : CKg o D p A K (G.noteFailure f) (fun _ => True) (fun _ _ => False) :=
  ckg_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => List.prefix_refl _)

theorem ckg_quant (q : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (f : SmtTerm) :
    CKg o D p A K (G.quant q pol inst f) (fun _ => True) (fun _ _ => False) :=
  ckg_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => List.prefix_refl _)

theorem ckg_noteBuild (cls : Option SmtTerm) (v res : SmtTerm) :
    CKg o D p A K (G.noteBuild cls v res) (fun _ => True) (fun _ _ => False) := by
  unfold G.noteBuild; split
  · exact fun s _ _ _ => ⟨cs_of_eq (Nat.le_refl _) rfl rfl (List.prefix_refl _) (List.prefix_refl _), trivial,
      fun _ h => h.elim⟩
  · exact ckg_pure trivial fun _ h => h.elim

theorem ckg_own {α : Type} {m : G α} {Q : α → Prop} {R : α → SmtTerm → Prop} (hm : CKg o D p A K m Q R) :
    CKg o D p A K (G.own m) Q R := fun s hq ha hs => by
  obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩, hQ, hR⟩ := hm { s with builds := [], reads := [] } hq ha hs
  exact ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩, hQ, hR⟩

/-- **A path defines a blocker below `p`**, on a guard below `p`, under a condition known under `p`; the run after
it knows the blocker below `p`. -/
theorem ckg_define_bind {β : Type} {g id c : SmtTerm} {cs role : String} {k : G β} {Q : β → Prop}
    {R : β → SmtTerm → Prop} (hid : Blk o id) (hg : g = p ∨ A g) (hc : Der o D p A K c)
    (hk : CKg o D p (fun x => A x ∨ x = id) K k Q R) :
    CKg o D p A K (G.define g id c cs role >>= fun _ => k) Q R := by
  unfold G.define
  rw [bind_assoc]
  intro s hq ha hs
  rw [run_bind]
  generalize hs1 : (G.modifyC (fun c' => { c' with paths := c'.paths ++ [(id, g, c, (cs, role))] }) s).2 = s1
  have hgt : Thr s p g := by rcases hg with rfl | hg; exact .here; exact ha g hg
  have hrow : (id, g, c, (cs, role)) ∈ s1.clauses.paths := by
    rw [← hs1]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have c1 : CS o D p s s1 := by
    rw [← hs1]
    refine ⟨⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩, List.prefix_refl _,
      fun _ hx => (nmem_drop_len hx).elim, fun y hy => ?_⟩
    change y ∈ (s.clauses.paths ++ [(id, g, c, (cs, role))]).drop s.clauses.paths.length at hy
    rw [List.drop_left] at hy
    simp only [List.mem_singleton] at hy
    subst hy
    have g1 : Grow s { s with clauses := { s.clauses with paths := s.clauses.paths ++ [(id, g, c, (cs, role))] } } :=
      ⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩
    exact ⟨hid, hgt.mono g1, (((hc s.clauses (fun x hx => ha x hx) hs).desc hgt).mono
      (g1.csub (List.prefix_refl _)))⟩
  have hthr : Thr s1 p id := .path hrow (c1.thr hgt)
  have h2 := ckg_bind (ckg_meaning (D := D) (p := p) (A := fun x => A x ∨ x = id) (K := K) id (andC [g, c]))
    (fun _ _ => hk.weakenK (fun _ h => h) fun t ht => Der.of (Or.inl ht)) s1 (c1.thr hq)
    (fun x hx => by rcases hx with hx | rfl; exact c1.thr (ha x hx); exact hthr) fun t ht => c1.kn (hs t ht)
  exact ⟨c1.trans h2.1, h2.2⟩

theorem ckg_mapM {Kx : SmtTerm → Prop} {α β : Type} {f : α → G β} {Q : β → Prop} {R : β → SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, CKg o D p A Kx (f a) Q R) →
      CKg o D p A Kx (l.mapM f) (fun bs => bs.length = l.length ∧ ∀ b ∈ bs, Q b) (fun bs t => ∃ b ∈ bs, R b t)
  | [], _ => ckg_pure ⟨rfl, by simp⟩ fun _ ⟨_, h, _⟩ => by simp at h
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ckg_bind (h a (by simp)) fun b hb => ?_
    refine ckg_bind ((ckg_mapM (Kx := fun t => Kx t ∨ R b t) fun a' ha' => (h a' (List.mem_cons_of_mem _ ha')).weakenK
      (fun _ h => h) fun t ht => Der.of (.inl ht))) fun bs hbs => ckg_pure ⟨by simp [hbs.1], ?_⟩ ?_
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hb
      · exact hbs.2 x hx
    · rintro t ⟨x, hx, ht⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Der.of (.inl (.inr ht))
      · exact Der.of (.inr ⟨x, hx, ht⟩)

/-- A run on a blocker `b` below `p`: its clauses are below `p`, and it knows what it knows under `b`. -/
theorem CKg.child {b : SmtTerm} {α : Type} {m : G α} {Q : α → Prop} {R : α → SmtTerm → Prop}
    {Ab Kb : SmtTerm → Prop} (hm : CKg o D b Ab Kb m Q R) (hb : b = p ∨ A b)
    (hA : ∀ s, Thr s D.q p → (∀ g, A g → Thr s p g) → Thr s p b → ∀ g, Ab g → Thr s b g)
    (hK : ∀ c : Clauses, (∀ g, A g → Desc c p g) → Desc c p b → (∀ u, K u → Kn o D c p u) → ∀ u, Kb u → Kn o D c b u) :
    CKg o D p A K m Q (fun a t => R a t ∧ False) := fun s hq ha hs => by
  have hbt : Thr s p b := by rcases hb with rfl | hb; exact .here; exact ha b hb
  obtain ⟨h1, h2, _⟩ := hm s (hbt.trans hq) (hA s hq ha hbt) (hK s.clauses ha hbt hs)
  exact ⟨h1.lift hbt, h2, fun _ ht => ht.2.elim⟩

end

/-! ## The steps of the generator -/

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A K : SmtTerm → Prop} (hO : CallHyp o)
include hO

theorem CallHyp.der_imp {x y : SmtTerm} (hx : Der o D p A K x) (hy : Der o D p A K y) : Der o D p A K (.imp x y) :=
  fun c ha hs => hO.cl_imp (hx c ha hs) (hy c ha hs)

theorem CallHyp.der_not {x : SmtTerm} (h : Der o D p A K x) : Der o D p A K (.not x) :=
  fun c ha hs => hO.cl_not (h c ha hs)

theorem CallHyp.der_eq {x y : SmtTerm} (hx : Der o D p A K x) (hy : Der o D p A K y) : Der o D p A K (.eq x y) :=
  fun c ha hs => hO.cl_eq (hx c ha hs) (hy c ha hs)

theorem CallHyp.der_and {x y : SmtTerm} (hx : Der o D p A K x) (hy : Der o D p A K y) : Der o D p A K (.and x y) :=
  fun c ha hs => hO.cl_and (hx c ha hs) (hy c ha hs)

theorem CallHyp.der_or {x y : SmtTerm} (hx : Der o D p A K x) (hy : Der o D p A K y) : Der o D p A K (.or x y) :=
  fun c ha hs => hO.cl_or (hx c ha hs) (hy c ha hs)

theorem CallHyp.der_bool (b : Bool) : Der o D p A K (.Boolean b) := fun _ _ _ => hO.cl_bool b

theorem CallHyp.der_uconst (x : native_String) (T : SmtType) : Der o D p A K (.UConst x T) :=
  fun _ _ _ => hO.cl_uconst x T

theorem CallHyp.der_fresh (n : Nat) (pfx : String) (T : SmtType) : Der o D p A K (o.fresh n pfx T) :=
  fun _ _ _ => hO.cl_fresh n pfx T

/-- The floor keeps a known term, or names it by a fresh symbol. -/
theorem CallHyp.ckg_floor {e : SmtTerm} (T : SmtType) (he : Der o D p A K e) :
    CKg o D p A K (G.floor o e T) (fun _ => True) (fun x u => u = x) := by
  unfold G.floor
  refine ckg_bind (ckg_outside e) fun _ _ => ?_
  split
  · exact ckg_pure trivial fun u hu => hu ▸ he.weaken (fun _ h => h) fun _ h => .inl h
  · exact (ckg_fresh hO _ _).mono (fun _ _ => trivial) fun _ _ h => h

theorem CallHyp.der_notC {x : SmtTerm} (h : Der o D p A K x) : Der o D p A K (notC x) :=
  fun c ha hs => hO.cl_notC (h c ha hs)

theorem CallHyp.der_andC {es : List SmtTerm} (h : ∀ e ∈ es, Der o D p A K e) : Der o D p A K (andC es) :=
  fun c ha hs => hO.cl_andC fun e he => h e he c ha hs

theorem CallHyp.der_orC {es : List SmtTerm} (h : ∀ e ∈ es, Der o D p A K e) : Der o D p A K (orC es) :=
  fun c ha hs => hO.cl_orC fun e he => h e he c ha hs

theorem CallHyp.der_andOf {es : List SmtTerm} (h : ∀ e ∈ es, Der o D p A K e) : Der o D p A K (andOf es) :=
  fun c ha hs => hO.cl_andOf fun e he => h e he c ha hs

theorem CallHyp.der_orOf {es : List SmtTerm} (h : ∀ e ∈ es, Der o D p A K e) : Der o D p A K (orOf es) :=
  fun c ha hs => hO.cl_orOf fun e he => h e he c ha hs

theorem CallHyp.der_impliesC (n : Nat) {l r : SmtTerm} (hl : Der o D p A K l) (hr : Der o D p A K r) :
    Der o D p A K (impliesC n l r) := fun c ha hs => hO.cl_impliesC n (hl c ha hs) (hr c ha hs)

theorem CallHyp.der_ifC {c x y : SmtTerm} (hc : Der o D p A K c) (hx : Der o D p A K x) (hy : Der o D p A K y) :
    Der o D p A K (ifC c x y) := fun c' ha hs => hO.cl_ifC (hc c' ha hs) (hx c' ha hs) (hy c' ha hs)

omit hO in
theorem der_sub {t u : SmtTerm} (h : Der o D p A K t) (hs : SubT t u) : Der o D p A K u :=
  fun c ha hk => hs.cl (h c ha hk)

/-- A failure on `p` or a blocker below it, of a condition known under `p`. -/
theorem CallHyp.ckg_failure {g c : SmtTerm} (cs : String) (hg : g = p ∨ A g) (hc : Der o D p A K c) :
    CKg o D p A K (G.failure o g c cs) (fun _ => True) (fun _ _ => False) := by
  unfold G.failure
  split
  · exact ckg_guarded hg hc
  · refine ckg_bind (ckg_fresh hO _ _) fun f hf => ?_
    refine ckg_bind (ckg_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _)
      (fun _ => List.prefix_refl _)) fun _ _ => ?_
    refine ckg_bind (ckg_guarded hg (hO.der_eq (Der.of (.inl (.inr rfl))) (hO.der_not (hc.weaken (fun _ h => h)
      fun _ h => .inl (.inl h))))) fun _ _ => ?_
    exact ckg_bind (ckg_meaning _ _) fun _ _ => ckg_defn _ _

end

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A : SmtTerm → Prop}

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {i : Nat} {a : α} {b : β}, l[i]? = some a → l'[i]? = some b →
      R a b
  | _, _, .nil, _, _, _, ha, _ => by simp at ha
  | _, _, .cons h _, 0, _, _, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb; subst ha hb; exact h
  | _, _, .cons _ hl, i + 1, _, _, ha, hb => by
    simp only [List.getElem?_cons_succ] at ha hb; exact forall₂_getElem? hl ha hb

theorem ckg_mapM₂ {Kx : SmtTerm → Prop} {α β : Type} {f : α → G β} {Q : α → β → Prop} {R : β → SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, CKg o D p A Kx (f a) (Q a) R) →
      CKg o D p A Kx (l.mapM f) (fun bs => List.Forall₂ Q l bs) (fun bs t => ∃ b ∈ bs, R b t)
  | [], _ => ckg_pure .nil fun _ ⟨_, h, _⟩ => by simp at h
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ckg_bind (h a List.mem_cons_self) fun b hb => ?_
    refine ckg_bind ((ckg_mapM₂ (Kx := fun t => Kx t ∨ R b t) fun a' ha' => (h a' (List.mem_cons_of_mem _ ha')).weakenK
      (fun _ h => h) fun t ht => Der.of (Or.inl ht))) fun bs hbs => ckg_pure (.cons hb hbs) ?_
    rintro t ⟨x, hx, ht⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Der.of (.inl (.inr ht))
    · exact Der.of (.inr ⟨x, hx, ht⟩)

variable {K : SmtTerm → Prop} (hO : CallHyp o)
include hO

/-- **The operation of what `rec` makes of the arguments of a known term is known**: its calls are those of the
arguments, and itself where the term is a call, which it picks to. -/
theorem CallHyp.ckg_mapArgs {r : SmtTerm → G SmtTerm} {e : SmtTerm} (hse : o.special e = false)
    (hr : ∀ a ∈ argsOf e, CKg o D p A K (r a) (Sites.Run o a) (fun x t => t = x)) (he : K e) :
    CKg o D p A K (mapArgsM r e) (fun res => ∃ as, res = withArgsOf e as ∧ List.Forall₂ (Sites.Run o) (argsOf e) as)
      (fun res t => t = res) := by
  unfold mapArgsM
  refine ckg_bind (ckg_mapM₂ hr) fun as has => ckg_pure ⟨as, rfl, has⟩ ?_
  rintro t rfl c _ hs fi hfi
  have hl : as.length = (argsOf e).length := has.length_eq.symm
  cases hfi with
  | here hc =>
    replace hc := call_withArgsOf_out hO.toHyp hse has hc
    refine .pick (hs e (.inl he) e (.here hc)) ?_
    have hp : Picks o c p (withArgsOf e as) (withArgsOf e (argsOf e)) :=
      .args hl fun i a b ha hb => .rerun (forall₂_getElem? has hb ha)
    rwa [withArgsOf_self] at hp
  | arg ha h =>
    rw [argsOf_withArgsOf e as hl] at ha
    exact hs _ (.inr ⟨_, ha, rfl⟩) fi h
  | body hb h => exact hs e (.inl he) fi (.body (bodies_withArgsOf hl hb) h)

/-- **The operation of a known term is known**, and so is the failure of its definedness. -/
theorem CallHyp.ckg_recOp {r : SmtTerm → G SmtTerm} {fs : List SmtTerm} {e : SmtTerm} (hse : o.special e = false)
    (hr : ∀ a ∈ argsOf e, CKg o D p A K (r a) (Sites.Run o a) (fun x t => t = x)) (he : K e) :
    CKg o D p A K (recOp o r p fs e) (fun _ => True) (fun res t => t = res) := by
  unfold recOp
  refine ckg_bind (hO.ckg_mapArgs hse hr he) fun res _ => ?_
  have hres : Der o D p A (fun t => K t ∨ t = res) res := Der.of (.inr rfl)
  split
  · split
    · exact ckg_pure trivial fun _ h => h ▸ hres
    · split
      · next g' hg' =>
        refine ckg_bind (hO.ckg_failure _ (.inl rfl) fun c ha hs fi hfi =>
          hres c ha hs fi (hO.guardCalls _ _ hg' fi hfi)) fun _ _ => ckg_pure trivial fun _ h => ?_
        subst h; exact Der.of (.inl (.inr rfl))
      · exact ckg_pure trivial fun _ h => h ▸ hres
  · exact ckg_pure trivial fun _ h => h ▸ hres

end

/-! ## Terms without lets

`rec` meets a let only in a term with the marked value of a variable (`letVarOf`). The merged arguments have
none, and neither has what `rec` makes of them. -/

section
variable {o : Ops}

/-- The let forms have no calls and the values of the lets are `Bare` (`badLet_iff`). -/
abbrev LF (o : Ops) (t : SmtTerm) : Prop := Free (BadLet o) t

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A K : SmtTerm → Prop} (hO : CallHyp o)
include hO


/-- **The case of a call typed by truth knows what the operation does**: the clauses that it adds are of the call
and of what `rq` makes of its refinements, which have no calls. -/
theorem CallHyp.ckg_recTruth {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {fs : List SmtTerm}
    {e : SmtTerm} {pol : Option Bool}
    (hop : CKg o D p A K (recOp o r p fs e) (fun _ => True) (fun x u => u = x))
    (hq : ∀ u pol' {K' : SmtTerm → Prop}, NoCall o u → LF o u →
      CKg o D p A K' (rq u pol') (fun _ => True) (fun x t => t = x)) :
    CKg o D p A K (recTruth o r rq p fs e pol) (fun _ => True) (fun x u => u = x) := by
  unfold recTruth
  refine ckg_bind hop fun c _ => ?_
  split
  · exact ckg_pure trivial fun u hu => hu ▸ Der.of (.inr rfl)
  · next h fl ht =>
    have hX : ∀ s, BadLet o s → (letVarOf s).isSome = true ∨ (letOf s).isSome = true := fun _ h =>
      h.elim (fun h => .inr h.1) fun ⟨_, _, hx, _⟩ => .inl (by simp [hx])
    obtain ⟨hlh, hlf⟩ := free_of_truth_lets hO.toHyp hX ht
    obtain ⟨hnh, hnf⟩ := free_of_truth hO.toHyp (X := fun s => o.call s = true) (fun _ h => .inr ⟨_, .here h⟩) ht
    replace hnh := noCall_of_free hnh
    replace hnf := noCall_of_free hnf
    split
    · refine ckg_bind (hq h _ hnh hlh) fun t _ => ?_
      refine ckg_bind (ckg_guarded (.inl rfl) (hO.der_imp (Der.of (.inl (.inr rfl))) (Der.of (.inr rfl)))) fun _ _ => ?_
      exact ckg_pure trivial fun u hu => hu ▸ Der.of (.inl (.inl (.inr rfl)))
    · refine ckg_bind (hq fl _ hnf hlf) fun t _ => ?_
      refine ckg_bind (ckg_guarded (.inl rfl)
        (hO.der_imp (hO.der_not (Der.of (.inl (.inr rfl)))) (Der.of (.inr rfl)))) fun _ _ => ?_
      exact ckg_pure trivial fun u hu => hu ▸ Der.of (.inl (.inl (.inr rfl)))
    · refine ckg_bind (hq h _ hnh hlh) fun t _ => ?_
      refine ckg_bind (ckg_guarded (.inl rfl) (hO.der_imp (Der.of (.inl (.inr rfl))) (Der.of (.inr rfl)))) fun _ _ => ?_
      refine ckg_bind (ckg_guarded (.inl rfl) (hO.der_imp (hO.der_not (Der.of (.inl (.inl (.inr rfl)))))
        (hO.der_not (Der.of (.inl (.inr rfl)))))) fun _ _ => ?_
      exact ckg_pure trivial fun u hu => hu ▸ Der.of (.inl (.inl (.inl (.inr rfl))))

end

theorem LF.arg {t a : SmtTerm} (h : LF o t) (ha : a ∈ argsOf t) : LF o a := Free.arg h ha
theorem LF.body {t b : SmtTerm} (h : LF o t) (hb : b ∈ bodiesOf t) : LF o b := Free.bodies h b hb
theorem lf_uconst (s : native_String) (T : SmtType) : LF o (.UConst s T) := freeX_uconst iteMarks_badLet s T
theorem lf_of_uconst {t : SmtTerm} (h : ∃ s T, t = .UConst s T) : LF o t := freeX_of_uconst iteMarks_badLet h
theorem lf_not {a : SmtTerm} (h : LF o a) : LF o (.not a) := freeX_not iteMarks_badLet h
theorem lf_eq {a b : SmtTerm} (ha : LF o a) (hb : LF o b) : LF o (.eq a b) := freeX_eq iteMarks_badLet ha hb
theorem lf_imp {a b : SmtTerm} (ha : LF o a) (hb : LF o b) : LF o (.imp a b) := freeX_imp iteMarks_badLet ha hb
theorem lf_andC {es : List SmtTerm} (h : ∀ x ∈ es, LF o x) : LF o (andC es) := freeX_andC iteMarks_badLet h
theorem lf_orC {es : List SmtTerm} (h : ∀ x ∈ es, LF o x) : LF o (orC es) := freeX_orC iteMarks_badLet h
theorem lf_andParts {e : SmtTerm} (h : LF o e) : ∀ x ∈ andParts e, LF o x := free_andParts h
theorem lf_orParts {e : SmtTerm} (h : LF o e) : ∀ x ∈ orParts e, LF o x := free_orParts h
theorem LF.assumeOf {e c b : SmtTerm} (h : LF o e) (hab : Gen.assumeOf e = some (c, b)) : LF o c ∧ LF o b :=
  assumeOf_closed argClosed_free hab h

theorem lf_forallConjuncts {vs : List (native_String × SmtType)} {b : SmtTerm} (hb : LF o b) :
    ∀ x ∈ forallConjuncts o vs b, LF o x.1 :=
  forallConjuncts_closed argClosed_free (fun _ _ => lf_imp) (fun _ => lf_andC) hb

theorem CallHyp.lf_notC (hO : CallHyp o) {e : SmtTerm} (h : LF o e) : LF o (notC e) :=
  freeX_negate iteMarks_badLet (badLet_neg hO.toHyp) 1000 h

/-- The conditional of a constant. -/
theorem CallHyp.lf_ifC_uconst (hO : CallHyp o) {c x y : SmtTerm} (hc : ∃ s T, c = .UConst s T) (hx : LF o x)
    (hy : LF o y) : LF o (ifC c x y) :=
  freeX_ifC iteMarks_badLet (badLet_neg hO.toHyp) hc hx hy

/-- Replacing a call by a fresh symbol. -/
theorem CallHyp.lf_replaceT (hO : CallHyp o) {a b : SmtTerm} (ha : NotAE a) (hb : ∃ s T, b = .UConst s T)
    (hbB : Bare o b) {t : SmtTerm} (h : LF o t) : LF o (Gen.replaceT a b 1000 t) :=
  (kit_letsCallFree hO.toHyp hO.guardLets hO.fnShaped).replace a b ha hb hbB t h

end

/-! ## Quantifiers -/

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A K : SmtTerm → Prop}

theorem callIn_forallVars (q : SmtTerm) {fi : SmtTerm} (h : CallIn o (forallVars q).2 fi) : CallIn o q fi :=
  forallVars_up (R := fun t => CallIn o t fi) (fun _ h => .arg (by simp [argsOf]) h)
    (fun _ _ _ h => .body (by simp [bodiesOf]) h) h

variable (hO : CallHyp o)
include hO

/-- **The quantifier of a known term**: its conjuncts without variables are runs on parts of the body, and the
others are fresh symbols whose clauses are hidden. -/
theorem CallHyp.ckg_recForall {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hr : ∀ a pol', Der o D p A K a → LF o a → CKg o D p A K (r p a pol') (fun _ => True) (fun x t => t = x))
    (he : Der o D p A K e) (hne : LF o e) :
    CKg o D p A K (recForall o r p e pol) (fun _ => True) (fun x t => t = x) := by
  unfold recForall
  rw [hO.noLift e]
  dsimp only
  rw [List.mapM_nil]
  refine ckg_bind (ckg_pure (Q := fun _ => True) (R := fun _ _ => False) trivial fun _ h => h.elim) fun _ _ => ?_
  generalize hvb : forallVars e = vb
  obtain ⟨vs, b⟩ := vb
  have hb : ∀ fi, CallIn o b fi → CallIn o e fi := fun fi h => by
    have := callIn_forallVars (o := o) e (fi := fi); rw [hvb] at this; exact this h
  have hnb : LF o b := by have := free_forallVars e hne; rw [hvb] at this; exact this
  dsimp only
  have hK : ∀ t, K t → Der o D p A (fun t => K t ∨ False) t := fun t ht => Der.of (.inl ht)
  refine ckg_bind (ckg_mapM (Q := fun _ => True) (R := fun x t => t = x) fun x hx => ?_) fun res _ =>
    ckg_pure trivial fun t ht => ?_
  · obtain ⟨c, args⟩ := x
    have hc : ∀ fi, CallIn o c fi → CallIn o e fi :=
      forallConjuncts_closed (P := fun x => ∀ fi, CallIn o x fi → CallIn o e fi) (fun h ha fi hfi => h fi (.arg ha hfi))
        (fun x y hx hy fi hfi => (hO.callIn_imp hfi).elim (hx fi) (hy fi))
        (fun xs hxs fi hfi => let ⟨x, hx, h⟩ := hO.callIn_andC hfi; hxs x hx fi h) hb _ hx
    have hnc : LF o c := lf_forallConjuncts hnb _ hx
    have hdc : Der o D p A (fun t => K t ∨ False) c := fun c' ha hs fi hfi => he c' ha (fun u hu => hs u (.inl hu)) fi
      (hc fi hfi)
    dsimp only
    split
    · exact (hr c pol (fun c' ha hs fi hfi => he c' ha hs fi (hc fi hfi)) hnc).weakenK (fun _ h => h) hK
    · split
      · exact ckg_bind (ckg_quant _ _ _ _) fun _ _ => ckg_pure trivial fun t ht => ht ▸ hO.der_bool true
      · exact ckg_bind (ckg_fresh hO _ _) fun i _ => ckg_bind (ckg_guardedHidden rfl) fun _ _ =>
          ckg_bind (ckg_meaning _ _) fun _ _ => ckg_bind (ckg_quant _ _ _ _) fun _ _ =>
          ckg_pure trivial fun t ht => ht ▸ Der.of (.inl (.inl (.inl (.inr rfl))))
      · exact ckg_bind (ckg_fresh hO _ _) fun i _ => ckg_bind (ckg_guardedHidden rfl) fun _ _ =>
          ckg_bind (ckg_meaning _ _) fun _ _ => ckg_bind (ckg_fresh hO _ _) fun _ _ =>
          ckg_bind (ckg_defn _ _) fun _ _ => ckg_bind (ckg_quant _ _ _ _) fun _ _ => ckg_bind (ckg_quant _ _ _ _) fun _ _ =>
          ckg_pure trivial fun t ht => ht ▸ Der.of (.inl (.inl (.inl (.inl (.inl (.inl (.inr rfl)))))))
  · subst ht
    exact hO.der_andC fun x hx => Der.of (.inr ⟨x, hx, rfl⟩)

end

/-! ## The merged calls inside the run

A conditional inside the run merges the calls of its branches, under a merged blocker `bm` of their blockers.
What `rec` makes of a merged argument, under `bm`, reruns calls of the branches of the inner conditional
(`ArgRun` of the fuel below, for the inner `MA`); those are calls of the branch clauses, which rerun, under
their blockers, calls of the outer branches. -/

/-- The merged blocker `bm` of a pair of calls `tc`, `ec` on the blockers `tb`, `eb` of the two sides of the
conditional on `b1`: the disjunction of blockers `bl` of theirs, below `D.q`, under which the calls are known. -/
structure MergeCtxR (o : Ops) (D : MA) (p : SmtTerm) (c : Clauses) (bm b1 tc ec : SmtTerm) (tb eb bl : List SmtTerm) : Prop where
  defn : ∃ t, (.eq (orC bl) bm, t) ∈ c.defs
  sub : ∀ b ∈ bl, b ∈ tb ∨ b ∈ eb
  tcalls : ∀ b ∈ tb, Kn o D c b tc ∧ Side o c b b1 true ∧ Desc c p b
  ecalls : ∀ b ∈ eb, Kn o D c b ec ∧ Side o c b b1 false ∧ Desc c p b

section
variable {o : Ops} {D : MA} {p : SmtTerm}

theorem MergeCtxR.mono {c c' : Clauses} (hc : CSub c c') {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (h : MergeCtxR o D p c bm b1 tc ec tb eb bl) : MergeCtxR o D p c' bm b1 tc ec tb eb bl where
  defn := let ⟨t, ht⟩ := h.defn; ⟨t, hc.defs _ ht⟩
  sub := h.sub
  tcalls b hb := ⟨(h.tcalls b hb).1.mono hc, (h.tcalls b hb).2.1.mono hc, (h.tcalls b hb).2.2.mono hc⟩
  ecalls b hb := ⟨(h.ecalls b hb).1.mono hc, (h.ecalls b hb).2.1.mono hc, (h.ecalls b hb).2.2.mono hc⟩

/-- The merged blocker is below `p`. -/
theorem MergeCtxR.desc {c : Clauses} {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (h : MergeCtxR o D p c bm b1 tc ec tb eb bl) : Desc c p bm := by
  obtain ⟨t, hd⟩ := h.defn
  exact .merged hd fun b hb => by
    rcases h.sub b hb with hb | hb
    · exact (h.tcalls b hb).2.2
    · exact (h.ecalls b hb).2.2

/-- **What reruns a call of the inner branches reruns one of the outer branches**, under a guard through the
merged blocker, where the inner merged arguments are parts of the calls. -/
theorem MergeCtxR.rerunAt {c : Clauses} {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (h : MergeCtxR o D p c bm b1 tc ec tb eb bl) {ta ea : SmtTerm}
    (hqp : Desc c D.q p) (hta : ∀ fi, CallIn o ta fi → CallIn o tc fi) (hea : ∀ fi, CallIn o ea fi → CallIn o ec fi)
    {g fi : SmtTerm} (hr : RerunAt o c bm b1 ta ea g fi) (hg : Sites.Through c bm g) :
    RerunAt o c D.q D.b1 D.ta D.ea g fi := by
  induction hr with
  | taken hp hk =>
    rename_i fi₀
    obtain ⟨t', hd⟩ := h.defn
    refine .merge (fun _ => fi₀) hd hg (fun b hb _ => ?_) (fun b _ _ => hp b) (fun b hb hx => ?_)
    · rcases h.sub b hb with hb | hb
      · exact hqp.trans (h.tcalls b hb).2.2
      · exact hqp.trans (h.ecalls b hb).2.2
    · rcases h.sub b hb with hb | hb
      · obtain ⟨hc, hs, _⟩ := h.tcalls b hb
        rcases hk with ⟨hi, _⟩ | ⟨hi, he | hs'⟩
        · exact hc _ (hta _ hi)
        · subst he; exact hc _ (hta _ hi)
        · exact (hx ⟨b1, .inr ⟨hs', hs⟩⟩).elim
      · obtain ⟨hc, hs, _⟩ := h.ecalls b hb
        rcases hk with ⟨hi, he | hs'⟩ | ⟨hi, _⟩
        · subst he; exact hc _ (hea _ hi)
        · exact (hx ⟨b1, .inl ⟨hs', hs⟩⟩).elim
        · exact hc _ (hea _ hi)
  | pick _ hp ih => exact .pick (ih hg) hp
  | merge f hd hg' hq hp _ ih =>
    exact .merge f hd hg' (fun b hb he => hqp.trans (h.desc.trans (hq b hb he))) hp
      fun b hb he => ih b hb he (through_of_gen (fun _ h => h) (fun _ h => h) (hq b hb he))

theorem MergeCtxR.kn {c : Clauses} {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (h : MergeCtxR o D p c bm b1 tc ec tb eb bl) {ta ea : SmtTerm}
    (hqp : Desc c D.q p) (hta : ∀ fi, CallIn o ta fi → CallIn o tc fi) (hea : ∀ fi, CallIn o ea fi → CallIn o ec fi)
    {g t : SmtTerm} (hr : Reruns o c bm g b1 ta ea t) (hg : Sites.Through c bm g) : Kn o D c g t :=
  fun fi hfi => h.rerunAt hqp hta hea (hr fi hfi) hg

end

/-! ### The merged arguments inside the run -/

/-- **`ArgRun`, strong**: the run of `rec` at the fuel `n` on a merged argument without lets, under its merged
blocker, is one on that blocker, and knows its result there. -/
def ArgRunS (o : Ops) (n : Nat) : Prop :=
  ∀ (D : MA) (s : St), Blk o D.b1 → LF o D.ta → LF o D.ea →
    CS o D D.q s (rec o n D.q [] (ifC D.b1 D.ta D.ea) none s).2 ∧
    Kn o D (rec o n D.q [] (ifC D.b1 D.ta D.ea) none s).2.clauses D.q (rec o n D.q [] (ifC D.b1 D.ta D.ea) none s).1

/-- A merged argument inside the run: known under the merged blocker, and it picks to the conditional of the
arguments of the branches, under any guard. -/
def ArgOkR (o : Ops) (D : MA) (c : Clauses) (bm b1 ta ea arg : SmtTerm) : Prop :=
  Kn o D c bm arg ∧ ∀ g, Picks o c g arg (ifC b1 ta ea)

section
variable {o : Ops} {D : MA} {p : SmtTerm}

theorem ArgOkR.mono {c c' : Clauses} (hc : CSub c c') {bm b1 ta ea arg : SmtTerm} (h : ArgOkR o D c bm b1 ta ea arg) :
    ArgOkR o D c' bm b1 ta ea arg := ⟨h.1.mono hc, fun g => (h.2 g).mono hc⟩

theorem ArgOkR.side {c : Clauses} {bm b1 ta ea arg : SmtTerm} (h : ArgOkR o D c bm b1 ta ea arg) {g : SmtTerm}
    {u : Bool} (hs : Side o c g b1 u) : Picks o c g arg (if u then ta else ea) := .trans (h.2 g) (.ite hs .refl)

/-- The run on an inner merged argument is one on `p`, whose clauses are known for `D`. -/
theorem CS.conv {bm b1 tc ec ta ea : SmtTerm} {tb eb bl : List SmtTerm} {s s' : St}
    (h : CS o ⟨bm, b1, ta, ea⟩ bm s s') (hctx : MergeCtxR o D p s.clauses bm b1 tc ec tb eb bl) (hqp : Thr s D.q p)
    (hta : ∀ fi, CallIn o ta fi → CallIn o tc fi) (hea : ∀ fi, CallIn o ea fi → CallIn o ec fi) : CS o D p s s' := by
  have hctx1 := hctx.mono h.csub
  have hp : Thr s p bm := hctx.desc
  refine ⟨h.grow, h.means, fun x hx hh => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := h.cls x hx hh
    exact ⟨h1.trans (h.thr hp), hctx1.kn (h.thr hqp) hta hea h2 (through_of_gen (fun _ h => h) (fun _ h => h) h1)⟩
  · obtain ⟨h1, h2, h3⟩ := h.pth y hy
    exact ⟨h1, h2.trans (h.thr hp), hctx1.kn (h.thr hqp) hta hea h3 (through_of_gen (fun _ h => h) (fun _ h => h) h2)⟩

variable {n : Nat} (hO : CallHyp o) (hA : ArgRunS o n)
include hO hA

/-- **A merged argument inside the run**: the run on it is one on `p`, and its result is an `ArgOkR`. -/
theorem mergedArg_cs {s : St} (hqp : Thr s D.q p) {bm b1 tc ec ta ea : SmtTerm} {tb eb bl : List SmtTerm}
    (hb1 : Blk o b1) (hctx : MergeCtxR o D p s.clauses bm b1 tc ec tb eb bl)
    (hta : ∀ fi, CallIn o ta fi → CallIn o tc fi) (hea : ∀ fi, CallIn o ea fi → CallIn o ec fi)
    (hnt : LF o ta) (hne : LF o ea) :
    CS o D p s (G.mergedArg o (fun q a => rec o n q [] a none) b1 bm ta ea s).2 ∧
      ArgOkR o D (G.mergedArg o (fun q a => rec o n q [] a none) b1 bm ta ea s).2.clauses bm b1 ta ea
        (G.mergedArg o (fun q a => rec o n q [] a none) b1 bm ta ea s).1 := by
  obtain ⟨hc1, hk1⟩ := hA ⟨bm, b1, ta, ea⟩ s hb1 hnt hne
  have hcs1 : CS o D p s (rec o n bm [] (ifC b1 ta ea) none s).2 := hc1.conv hctx hqp hta hea
  have hctx1 := hctx.mono hc1.csub
  have hok1 : ArgOkR o D (rec o n bm [] (ifC b1 ta ea) none s).2.clauses bm b1 ta ea
      (rec o n bm [] (ifC b1 ta ea) none s).1 :=
    ⟨hctx1.kn (hc1.thr hqp) hta hea hk1 .here, fun _ => .rerun ⟨n, bm, [], none, s, rfl⟩⟩
  have hbmp : Thr (rec o n bm [] (ifC b1 ta ea) none s).2 p bm := hctx1.desc
  unfold G.mergedArg
  simp only [bind_run']
  generalize ha : (rec o n bm [] (ifC b1 ta ea) none s) = R at *
  obtain ⟨a, s1⟩ := R
  dsimp only at *
  split
  · exact ⟨hcs1, hok1⟩
  · split
    · exact ⟨hcs1, hok1⟩
    · simp only [bind_run', fresh_run', guarded_run', meaning_run']
      generalize hav : o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea)) = av
      have hg2 : Grow s1 { s1 with next := s1.next + 1, clauses := { s1.clauses with guarded :=
          s1.clauses.guarded ++ [(bm, .eq av a, ("merge-calls", "definition"))] } } :=
        ⟨by simp, ⟨_, rfl⟩, List.prefix_refl _, List.prefix_refl _⟩
      have hc2 : CSub s1.clauses { s1.clauses with guarded := s1.clauses.guarded ++ [(bm, .eq av a, ("merge-calls", "definition"))] } :=
        ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
      have hcs2 : CS o D p s1 { s1 with next := s1.next + 1, clauses := { s1.clauses with guarded :=
          s1.clauses.guarded ++ [(bm, .eq av a, ("merge-calls", "definition"))] } } := by
        refine ⟨hg2, List.prefix_refl _, fun x hx _ => ?_, fun q hq => (nmem_drop_len hq).elim⟩
        change x ∈ (s1.clauses.guarded ++ [_]).drop s1.clauses.guarded.length at hx
        rw [List.drop_left] at hx
        simp only [List.mem_singleton] at hx
        subst hx
        refine ⟨hbmp.mono hg2, fun fi hfi => ?_⟩
        obtain ⟨x, hx, hfx⟩ := hO.callIn_args (fun _ _ h => by cases h) hfi
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [← hav] at hfx; exact (hO.callIn_fresh hfx).elim
        · exact (hok1.1.mono hc2) fi hfx
      have hkav : Kn o D s1.clauses bm av := by rw [← hav]; exact cl_of_noCall (hO.noCall_fresh _ _ _)
      split
      · next heq =>
        rw [beq_iff_eq] at heq
        simp only [pure_run']
        refine ⟨hcs1.trans hcs2, hkav.mono hc2, fun g => ?_⟩
        subst heq; exact (hok1.2 g).mono hc2
      · have hc4 : CSub { s1.clauses with guarded := s1.clauses.guarded ++ [(bm, .eq av a, ("merge-calls", "definition"))] }
            { s1.clauses with guarded := s1.clauses.guarded ++ [(bm, .eq av a, ("merge-calls", "definition"))], meanings := s1.clauses.meanings ++ [(av, a)] } :=
          ⟨fun _ h => h, fun _ h => h, fun _ h => by simp [h]⟩
        have hcs3 : CS o D p { s1 with next := s1.next + 1, clauses := { s1.clauses with guarded :=
            s1.clauses.guarded ++ [(bm, .eq av a, ("merge-calls", "definition"))] } }
            { s1 with next := s1.next + 1, clauses := { s1.clauses with guarded := s1.clauses.guarded ++ [(bm, .eq av a, ("merge-calls", "definition"))], meanings := s1.clauses.meanings ++ [(av, a)] } } :=
          cs_of_eq (Nat.le_refl _) rfl rfl (List.prefix_refl _) ⟨_, rfl⟩
        simp only [pure_run']
        refine ⟨hcs1.trans (hcs2.trans hcs3), (hkav.mono hc2).mono hc4, fun g => ?_⟩
        exact .mean (by simp) (((hok1.2 g).mono hc2).mono hc4)

end

section
variable {o : Ops} {D : MA} {p : SmtTerm}

theorem picks_args_sideR {c : Clauses} {bm b1 g : SmtTerm} {u : Bool} (hs : Side o c g b1 u) :
    ∀ {L : List (SmtTerm × SmtTerm)} {args : List SmtTerm},
      List.Forall₂ (fun p a => ArgOkR o D c bm b1 p.1 p.2 a) L args →
      List.Forall₂ (Picks o c g) args (L.map fun p => if u then p.1 else p.2)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hL => .cons (h.side hs) (picks_args_sideR hs hL)

/-- **The call of the merged arguments is known under the merged blocker**: the function and the arguments are
those of both calls, or known as merged arguments, and a call that applies the function to the first merged
arguments picks, on each side, to the call of the first arguments of that side. -/
theorem MergeCtxR.kn_call (hO : CallHyp o) {c : Clauses} {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (hctx : MergeCtxR o D p c bm b1 tc ec tb eb bl) (hqp : Desc c D.q p) (hh : (spineOf tc).1 = (spineOf ec).1)
    (hl : (spineOf tc).2.length = (spineOf ec).2.length) {args : List SmtTerm}
    (hargs : List.Forall₂ (fun p a => ArgOkR o D c bm b1 p.1 p.2 a) ((spineOf tc).2.zip (spineOf ec).2) args)
    (n : Nat) (pfx : String) (T : SmtType) :
    Kn o D c bm (.eq (o.fresh n pfx T) (args.foldl .Apply (spineOf tc).1)) := by
  have toT : ∀ fi, CallIn o ((spineOf tc).2.foldl .Apply (spineOf tc).1) fi → CallIn o tc fi := by
    intro fi h; rwa [spineOf_foldl tc] at h
  have toE : ∀ fi, CallIn o ((spineOf ec).2.foldl .Apply (spineOf tc).1) fi → CallIn o ec fi := by
    intro fi h; rw [hh] at h; rwa [spineOf_foldl ec] at h
  have hlen : args.length = (spineOf tc).2.length := by rw [← hargs.length_eq]; simp [hl]
  have hT : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if true then p.1 else p.2) = (spineOf tc).2 := by
    simp [List.map_fst_zip, hl]
  have hE : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if false then p.1 else p.2) = (spineOf ec).2 := by
    simp [List.map_snd_zip, hl]
  have hq : ∀ b ∈ bl, Gen.Through c.paths c.defs D.q b := fun b hb => by
    rcases hctx.sub b hb with hb | hb
    · exact hqp.trans (hctx.tcalls b hb).2.2
    · exact hqp.trans (hctx.ecalls b hb).2.2
  obtain ⟨t0, hd⟩ := hctx.defn
  intro fi hfi
  obtain ⟨x, hx, hfx⟩ := hO.callIn_args (fun _ _ h => by cases h) hfi
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (hO.callIn_fresh hfx).elim
  rcases callIn_foldl_cases _ _ _ hfx with hf | ⟨a, ha, hf⟩ | ⟨j, hj, rfl, hc⟩
  · refine .merge (fun _ => fi) hd .here (fun b hb _ => hq b hb) (fun _ _ _ => .refl) fun b hb _ => ?_
    rcases hctx.sub b hb with hb | hb
    · exact (hctx.tcalls b hb).1 fi (toT _ <| callIn_foldl_of_head hf _)
    · exact (hctx.ecalls b hb).1 fi (toE _ <| callIn_foldl_of_head hf _)
  · obtain ⟨p', hp, hok⟩ := forall₂_mem_right' hargs ha
    exact hok.1 fi hf
  · have hlj : ∀ ys : List SmtTerm, ys.length = args.length → (args.take j).length = (ys.take j).length := by
      intro ys hy; simp [hy]
    refine .merge (fun b => if b ∈ tb then ((spineOf tc).2.take j).foldl .Apply (spineOf tc).1
        else ((spineOf ec).2.take j).foldl .Apply (spineOf tc).1) hd .here (fun b hb _ => hq b hb)
        (fun b hb _ => ?_) fun b hb _ => ?_
    · by_cases hbt : b ∈ tb
      · simp only [hbt, ↓reduceIte]
        have := picks_args_sideR (hctx.tcalls b hbt).2.1 hargs
        rw [hT] at this
        exact Picks.foldl₂ (List.forall₂_take j this) .refl
      · simp only [hbt, ↓reduceIte]
        have hbe := (hctx.sub b hb).resolve_left hbt
        have := picks_args_sideR (hctx.ecalls b hbe).2.1 hargs
        rw [hE] at this
        exact Picks.foldl₂ (List.forall₂_take j this) .refl
    · by_cases hbt : b ∈ tb
      · simp only [hbt, ↓reduceIte]
        refine (hctx.tcalls b hbt).1 _ (toT _ <| callIn_prefix _ _ j ?_)
        rwa [← call_foldl_eq hO.toHyp (hlj _ hlen.symm)]
      · simp only [hbt, ↓reduceIte]
        have hbe := (hctx.sub b hb).resolve_left hbt
        refine (hctx.ecalls b hbe).1 _ (toE _ <| callIn_prefix _ _ j ?_)
        rwa [← call_foldl_eq hO.toHyp (hlj _ (by rw [hlen, hl]))]

variable {n : Nat} (hO : CallHyp o) (hA : ArgRunS o n)
include hO hA

/-- **The merged arguments inside the run**, each an `ArgOkR` of its pair of arguments. -/
theorem mergedArgs_cs {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm} (hb1 : Blk o b1)
    {f : SmtTerm × SmtTerm → G SmtTerm} (hf : ∀ q, f q = G.mergedArg o (fun q a => rec o n q [] a none) b1 bm q.1 q.2) :
    ∀ (L : List (SmtTerm × SmtTerm)) (s : St), Thr s D.q p → MergeCtxR o D p s.clauses bm b1 tc ec tb eb bl →
      (∀ q ∈ L, (∀ fi, CallIn o q.1 fi → CallIn o tc fi) ∧ (∀ fi, CallIn o q.2 fi → CallIn o ec fi) ∧
        LF o q.1 ∧ LF o q.2) →
      CS o D p s (L.mapM f s).2 ∧
      List.Forall₂ (fun q a => ArgOkR o D (L.mapM f s).2.clauses bm b1 q.1 q.2 a) L (L.mapM f s).1
  | [], s, _, _, _ => ⟨CS.refl s, .nil⟩
  | q :: L, s, hqp, hctx, hL => by
    simp only [List.mapM_cons, bind_run', pure_run', hf q]
    obtain ⟨h1, h2, h3, h4⟩ := hL q List.mem_cons_self
    obtain ⟨hc1, hok1⟩ := mergedArg_cs hO hA hqp hb1 hctx h1 h2 h3 h4
    obtain ⟨hc2, hok2⟩ := mergedArgs_cs hb1 hf L _ (hc1.thr hqp) (hctx.mono hc1.csub)
      fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
    exact ⟨hc1.trans hc2, .cons (hok1.mono hc2.csub) hok2⟩

end

/-! ### The merge loop inside the run -/

section
variable {o : Ops} {D : MA} {p : SmtTerm}

/-- Replacing `a` by a fresh symbol that picks to it, under `g`, keeps what is known under `g`. -/
theorem Kn.replaceT (hO : CallHyp o) {c : Clauses} {g a t : SmtTerm} {n : Nat} {pfx : String} {T : SmtType}
    (hp : Picks o c g (o.fresh n pfx T) a) (h : Kn o D c g t) (k : Nat) :
    Kn o D c g (Gen.replaceT a (o.fresh n pfx T) k t) := by
  obtain ⟨x, U, hx⟩ := hO.freshLeaf n pfx T
  intro fi hfi
  obtain ⟨fi₀, k', h0, rfl⟩ := callIn_replaceT hO.toHyp (by rw [hx]; rfl) (by rw [hx]; rfl) (hO.freshHead n pfx T)
    (hO.freshCall n pfx T) k hfi
  exact .pick (h fi₀ h0) (picks_replaceT hp k' fi₀)

/-- The clauses of a branch on a side of the conditional, known under their guards below `p`, without lets. -/
def TOkR (o : Ops) (D : MA) (p : SmtTerm) (c : Clauses) (b1 : SmtTerm) (T : List (SmtTerm × SmtTerm × Tag)) (u : Bool) :
    Prop :=
  ∀ x ∈ T, hiddenTag x.2.2 = false → Kn o D c x.1 x.2.1 ∧ Side o c x.1 b1 u ∧ Desc c p x.1 ∧ LF o x.2.1

theorem TOkR.mono {c c' : Clauses} (hc : CSub c c') {b1 : SmtTerm} {T : List (SmtTerm × SmtTerm × Tag)} {u : Bool}
    (h : TOkR o D p c b1 T u) : TOkR o D p c' b1 T u :=
  fun x hx ht => ⟨(h x hx ht).1.mono hc, (h x hx ht).2.1.mono hc, (h x hx ht).2.2.1.mono hc, (h x hx ht).2.2.2⟩

theorem TOkR.replaceCall (hO : CallHyp o) {c : Clauses} {b1 a : SmtTerm} {T : List (SmtTerm × SmtTerm × Tag)}
    {u : Bool} {n : Nat} {pfx : String} {U : SmtType} (ha : NotAE a)
    (hp : ∀ g, Side o c g b1 u → Picks o c g (o.fresh n pfx U) a) (h : TOkR o D p c b1 T u) : TOkR o D p c b1 (Gen.replaceCall a (o.fresh n pfx U) T) u := by
  intro x' hx' ht
  unfold Gen.replaceCall at hx'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
  split at ht
  · next hh => simp only [hh] at ht; cases ht
  · next hh =>
    simp only [hh]
    have ⟨hc, hs, hd, hn⟩ := h x hx (by simpa using hh)
    exact ⟨hc.replaceT hO (hp _ hs) _, hs, hd, hO.lf_replaceT ha (hO.freshLeaf n pfx U) (bare_fresh hO.toHyp n pfx U) hn⟩

/-- The pairs still to merge: the calls of each, known under their blockers below `p`, each on its side, without
lets. -/
def PairsOkR (o : Ops) (D : MA) (p : SmtTerm) (c : Clauses) (b1 : SmtTerm)
    (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) : Prop :=
  ∀ q ∈ rest, ((∀ b ∈ q.1.2, Kn o D c b q.1.1 ∧ Side o c b b1 true ∧ Desc c p b) ∧ LF o q.1.1 ∧ NotAE q.1.1) ∧
    ((∀ b ∈ q.2.2, Kn o D c b q.2.1 ∧ Side o c b b1 false ∧ Desc c p b) ∧ LF o q.2.1 ∧ NotAE q.2.1)

theorem mergedBlocker_grow (s : St) (mb : List (List SmtTerm × SmtTerm)) (bl : List SmtTerm) :
    s.next ≤ (G.mergedBlocker o mb bl s).2.next ∧
    s.clauses.defs <+: (G.mergedBlocker o mb bl s).2.clauses.defs ∧
    s.clauses.meanings <+: (G.mergedBlocker o mb bl s).2.clauses.meanings := by
  unfold G.mergedBlocker
  cases hf : mb.find? (fun x => sameBlockers x.1 bl) with
  | some q => exact ⟨Nat.le_refl _, List.prefix_refl _, List.prefix_refl _⟩
  | none =>
    simp only [bind_run', fresh_run', defn_run', meaning_run']
    split <;> simp only [pure_run'] <;> exact ⟨by simp, ⟨_, rfl⟩, by first | exact List.prefix_refl _ | exact ⟨_, rfl⟩⟩

variable {n : Nat} (hO : CallHyp o) (hA : ArgRunS o n)
include hO hA

/-- **The merge loop inside the run**: each merged pair adds the clauses of its merged arguments and of its
merged call, known for `D` under guards below `p`, and the clauses of the branches, with the calls replaced by
the merged call symbol, stay known. -/
theorem mergeLoop_cs {b1 : SmtTerm} (hb1 : Blk o b1) (ms : List (SmtTerm × SmtTerm)) :
    ∀ (k : Nat) (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
      (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)) (s : St),
      Thr s D.q p → TOkR o D p s.clauses b1 T true → TOkR o D p s.clauses b1 E false →
      PairsOkR o D p s.clauses b1 rest → MbOk s.clauses mb →
      CS o D p s (G.mergeLoop o (fun q a => rec o n q [] a none) b1 ms k rest mb T E s).2 ∧
      TOkR o D p (G.mergeLoop o (fun q a => rec o n q [] a none) b1 ms k rest mb T E s).2.clauses b1
        (G.mergeLoop o (fun q a => rec o n q [] a none) b1 ms k rest mb T E s).1.1 true ∧
      TOkR o D p (G.mergeLoop o (fun q a => rec o n q [] a none) b1 ms k rest mb T E s).2.clauses b1
        (G.mergeLoop o (fun q a => rec o n q [] a none) b1 ms k rest mb T E s).1.2 false
  | 0, _, _, T, E, s, _, hT, hE, _, _ => by
    simp only [G.mergeLoop, pure_run']; exact ⟨CS.refl s, hT, hE⟩
  | k + 1, [], _, T, E, s, _, hT, hE, _, _ => by
    simp only [G.mergeLoop, pure_run']; exact ⟨CS.refl s, hT, hE⟩
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, s, hqp, hT, hE, hP, hM => by
    have hPr : PairsOkR o D p s.clauses b1 rest := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    have hP0 := hP _ List.mem_cons_self
    simp only [G.mergeLoop, bind_run', get_run']
    by_cases hcond : (!coneOk (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) s.clauses.paths ms
        (tc :: ec :: List.flatMap (fun x => [x.1.1, x.2.1]) rest) ((spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb) ||
        eqOfCall (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) tc ||
        eqOfCall (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) ec || callFn tc != callFn ec) = true
    · simp only [hcond, ↓reduceIte]
      exact mergeLoop_cs hb1 ms k rest mb T E s hqp hT hE hPr hM
    · simp only [hcond, ↓reduceIte, Bool.false_eq_true]
      have hcf : callFn tc = callFn ec := by
        by_contra hne; apply hcond; simp [hne]
      rw [callFn_eq, callFn_eq, Prod.mk.injEq] at hcf
      obtain ⟨hh, hl⟩ := hcf
      simp only [bind_run', fresh_run']
      obtain ⟨hg2, hp2, hc2, hM2, bl', hd2, hbl'⟩ :=
        mergedBlocker_run (o := o) { s with next := s.next + 1 } mb (tb ++ eb).eraseDups hM
      generalize hB : G.mergedBlocker o mb (tb ++ eb).eraseDups { s with next := s.next + 1 } = B at *
      obtain ⟨⟨bm, mb'⟩, s2⟩ := B
      dsimp only at *
      have hcs2 : CS o D p s s2 := by
        obtain ⟨hn, hd, hm⟩ := hB ▸ mergedBlocker_grow (o := o) { s with next := s.next + 1 } mb (tb ++ eb).eraseDups
        exact cs_of_eq (by simp at hn; omega) hg2 hp2 hd hm
      have hctx : MergeCtxR o D p s2.clauses bm b1 tc ec tb eb bl' :=
        { defn := hd2
          sub := fun b hb => by simpa [List.mem_eraseDups] using hbl' b hb
          tcalls := fun b hb => ⟨(hP0.1.1 b hb).1.mono hc2, (hP0.1.1 b hb).2.1.mono hc2, (hP0.1.1 b hb).2.2.mono hc2⟩
          ecalls := fun b hb => ⟨(hP0.2.1 b hb).1.mono hc2, (hP0.2.1 b hb).2.1.mono hc2, (hP0.2.1 b hb).2.2.mono hc2⟩ }
      have hL : ∀ q ∈ (spineOf tc).2.zip (spineOf ec).2,
          (∀ fi, CallIn o q.1 fi → CallIn o tc fi) ∧ (∀ fi, CallIn o q.2 fi → CallIn o ec fi) ∧
            LF o q.1 ∧ LF o q.2 := by
        intro q hq
        refine ⟨fun fi h => ?_, fun fi h => ?_, ?_, ?_⟩
        · have := callIn_foldl_of_arg h _ (spineOf tc).1 (List.of_mem_zip hq).1
          rwa [spineOf_foldl] at this
        · have := callIn_foldl_of_arg h _ (spineOf ec).1 (List.of_mem_zip hq).2
          rwa [spineOf_foldl] at this
        · exact ((subT_spineOf tc).2 _ (List.of_mem_zip hq).1).free hP0.1.2.1
        · exact ((subT_spineOf ec).2 _ (List.of_mem_zip hq).2).free hP0.2.2.1
      obtain ⟨hcs3, hargs⟩ := mergedArgs_cs (f := fun x => G.mergedArg o (fun q a => rec o n q [] a none) b1 bm x.1 x.2)
        hO hA hb1 (fun _ => rfl) _ s2 (hcs2.thr hqp) hctx hL
      generalize List.mapM (fun x => G.mergedArg o (fun q a => rec o n q [] a none) b1 bm x.1 x.2)
        ((spineOf tc).2.zip (spineOf ec).2) s2 = A at *
      obtain ⟨args, s3⟩ := A
      dsimp only at *
      simp only [guarded_run', meaning_run']
      generalize hv : o.fresh s.next "call" (o.sortOf tc) = v
      have hctx3 := hctx.mono hcs3.csub
      have hkcall : Kn o D s3.clauses bm (.eq v (args.foldl .Apply (spineOf tc).1)) := by
        rw [← hv]; exact hctx3.kn_call hO ((hcs2.trans hcs3).thr hqp) hh hl hargs _ _ _
      have hg4 : Grow s3 { s3 with clauses := { s3.clauses with guarded := s3.clauses.guarded ++
          [(bm, .eq v (args.foldl .Apply (spineOf tc).1), ("merge-calls", "definition"))] } } :=
        ⟨Nat.le_refl _, ⟨_, rfl⟩, List.prefix_refl _, List.prefix_refl _⟩
      have hc34 : CSub s3.clauses { s3.clauses with guarded := s3.clauses.guarded ++
          [(bm, .eq v (args.foldl .Apply (spineOf tc).1), ("merge-calls", "definition"))] } :=
        ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
      have hcs4 : CS o D p s3 { s3 with clauses := { s3.clauses with guarded := s3.clauses.guarded ++
          [(bm, .eq v (args.foldl .Apply (spineOf tc).1), ("merge-calls", "definition"))] } } := by
        refine ⟨hg4, List.prefix_refl _, fun x hx _ => ?_, fun q hq => (nmem_drop_len hq).elim⟩
        change x ∈ (s3.clauses.guarded ++ [_]).drop s3.clauses.guarded.length at hx
        rw [List.drop_left] at hx
        simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨Desc.mono hc34 hctx3.desc, hkcall.mono hc34⟩
      have hT' : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if true then p.1 else p.2) = (spineOf tc).2 := by
        simp [List.map_fst_zip, hl]
      have hE' : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if false then p.1 else p.2) = (spineOf ec).2 := by
        simp [List.map_snd_zip, hl]
      have hpc : ∀ (c : Clauses), CSub s3.clauses c → ∀ g,
          (Side o c g b1 true → Picks o c g (args.foldl .Apply (spineOf tc).1) tc) ∧
          (Side o c g b1 false → Picks o c g (args.foldl .Apply (spineOf tc).1) ec) := by
        intro c hc g
        have hargs' := hargs.imp fun _ _ h => h.mono hc
        refine ⟨fun hs => ?_, fun hs => ?_⟩
        · have := Picks.foldl₂ (picks_args_sideR hs hargs') (Picks.refl (t := (spineOf tc).1) (o := o) (c := c) (g := g))
          rwa [hT', spineOf_foldl] at this
        · have := Picks.foldl₂ (picks_args_sideR hs hargs') (Picks.refl (t := (spineOf tc).1) (o := o) (c := c) (g := g))
          have h2 := spineOf_foldl ec; rw [← hh] at h2; rwa [hE', h2] at this
      have fin : ∀ s5 : St, CS o D p s3 s5 →
          (∀ g, Side o s5.clauses g b1 true → Picks o s5.clauses g v tc) →
          (∀ g, Side o s5.clauses g b1 false → Picks o s5.clauses g v ec) →
          let R := G.mergeLoop o (fun q a => rec o n q [] a none) b1 ms k
            (List.map (fun x => ((replaceT tc v 1000 x.1.1, x.1.2), replaceT ec v 1000 x.2.1, x.2.2)) rest) mb'
            (replaceCall tc v T) (replaceCall ec v E) s5
          CS o D p s R.2 ∧ TOkR o D p R.2.clauses b1 R.1.1 true ∧ TOkR o D p R.2.clauses b1 R.1.2 false := by
        intro s5 hcs5 hpT hpE
        have hcs05 : CS o D p s s5 := (hcs2.trans hcs3).trans hcs5
        have hc05 : CSub s.clauses s5.clauses := hcs05.csub
        rw [← hv] at hpT hpE ⊢
        have hP' : PairsOkR o D p s5.clauses b1 (List.map (fun x => ((replaceT tc (o.fresh s.next "call" (o.sortOf tc)) 1000 x.1.1, x.1.2),
              replaceT ec (o.fresh s.next "call" (o.sortOf tc)) 1000 x.2.1, x.2.2)) rest) := by
          intro q' hq'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
          refine ⟨⟨fun b hb => ?_, hO.lf_replaceT hP0.1.2.2 (hO.freshLeaf _ _ _) (bare_fresh hO.toHyp _ _ _) (hPr q hq).1.2.1,
              notAE_rep (hO.freshLeaf _ _ _) hP0.1.2.2 1000 _ (hPr q hq).1.2.2⟩,
            ⟨fun b hb => ?_, hO.lf_replaceT hP0.2.2.2 (hO.freshLeaf _ _ _) (bare_fresh hO.toHyp _ _ _) (hPr q hq).2.2.1,
              notAE_rep (hO.freshLeaf _ _ _) hP0.2.2.2 1000 _ (hPr q hq).2.2.2⟩⟩
          · have ⟨hcb, hsb, hdb⟩ := (hPr q hq).1.1 b hb
            exact ⟨(hcb.mono hc05).replaceT hO (hpT b (hsb.mono hc05)) _, hsb.mono hc05, hdb.mono hc05⟩
          · have ⟨hcb, hsb, hdb⟩ := (hPr q hq).2.1 b hb
            exact ⟨(hcb.mono hc05).replaceT hO (hpE b (hsb.mono hc05)) _, hsb.mono hc05, hdb.mono hc05⟩
        obtain ⟨h1, h4, h5⟩ := mergeLoop_cs hb1 ms k _ mb' _ _ s5 (hcs05.thr hqp)
          ((hT.mono hc05).replaceCall hO hP0.1.2.2 hpT) ((hE.mono hc05).replaceCall hO hP0.2.2.2 hpE) hP' ((hM2.mono hcs3.csub).mono hcs5.csub)
        exact ⟨hcs05.trans h1, h4, h5⟩
      split
      · next hveq =>
        rw [beq_iff_eq] at hveq
        subst hveq
        exact fin _ hcs4 (fun g hs => (hpc _ hc34 g).1 hs) (fun g hs => (hpc _ hc34 g).2 hs)
      · have hc45 : CSub s3.clauses { s3.clauses with guarded := s3.clauses.guarded ++ [(bm, .eq v (args.foldl .Apply (spineOf tc).1), ("merge-calls", "definition"))], meanings := s3.clauses.meanings ++ [(v, args.foldl .Apply (spineOf tc).1)] } :=
          ⟨fun _ h => h, fun _ h => h, fun _ h => by simp [h]⟩
        refine fin _ (hcs4.trans (cs_of_eq (Nat.le_refl _) rfl rfl (List.prefix_refl _) ⟨_, rfl⟩))
          (fun g hs => .mean (by simp) ((hpc _ hc45 g).1 hs)) (fun g hs => .mean (by simp) ((hpc _ hc45 g).2 hs))

end

section
variable {o : Ops} {D : MA} {p : SmtTerm} {n : Nat} (hO : CallHyp o) (hA : ArgRunS o n)
include hO hA

omit hO hA in
theorem mem_drop_of_le {α : Type} {l : List α} {m k : Nat} (h : m ≤ k) {x : α} (hx : x ∈ l.drop k) : x ∈ l.drop m := by
  have : l.drop k = (l.drop m).drop (k - m) := by rw [List.drop_drop]; congr 1; omega
  rw [this] at hx; exact List.mem_of_mem_drop hx

omit hO hA in
theorem callsOf_mem {gs : List (SmtTerm × SmtTerm × Tag)} {y : SmtTerm × List SmtTerm} (h : y ∈ callsOf o gs) :
    ∃ x ∈ gs, hiddenTag x.2.2 = false ∧ y.1 ∈ fnCalls o 1000 x.2.1 := by
  unfold callsOf at h
  dsimp only at h
  obtain ⟨fi, hfi, rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨b, fi'⟩, ho, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hfi)
  obtain ⟨q, hq, hbf⟩ := List.mem_flatMap.mp ho
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hbf
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [List.mem_filter] at hq
  exact ⟨q, hq.1, by simpa using hq.2, hc⟩

omit hO hA in
theorem mem_drop_take_append {α : Type} {l r : List α} {m k : Nat} (hm : m ≤ k) (hk : k ≤ l.length) {x : α}
    (hx : x ∈ (l.take k ++ r).drop m) : x ∈ l.drop m ∨ x ∈ r := by
  rw [List.drop_append_of_le_length (by simp; omega)] at hx
  rcases List.mem_append.mp hx with hx | hx
  · left
    rw [List.drop_take] at hx
    exact List.mem_of_mem_take hx
  · exact .inr hx

/-- **`mergeCalls` inside the run**, after a run from `s0` whose new clauses from the `k0`-th are the branches:
those of the then branch on the then side of the conditional on `b1`, those of the else branch on the else side,
and without lets. -/
theorem mergeCalls_cs {b1 : SmtTerm} (hb1 : Blk o b1) {s0 s : St} (hqp : Thr s D.q p) (hs0 : CS o D p s0 s)
    {k0 k1 : Nat} (h0 : s0.clauses.guarded.length ≤ k0) (h01 : k0 ≤ k1) (h1 : k1 ≤ s.clauses.guarded.length)
    (hT : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), hiddenTag x.2.2 = false → Side o s.clauses x.1 b1 true)
    (hE : ∀ x ∈ s.clauses.guarded.drop k1, hiddenTag x.2.2 = false → Side o s.clauses x.1 b1 false)
    (hN : ∀ x ∈ s.clauses.guarded.drop k0, hiddenTag x.2.2 = false → LF o x.2.1) :
    CS o D p s0 (G.mergeCalls o (fun q a => rec o n q [] a none) b1 k0 k1 s).2 := by
  unfold G.mergeCalls
  simp only [bind_run', get_run']
  by_cases hz : (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)).isEmpty = true
  · simp only [hz, ↓reduceIte, pure_run']; exact hs0
  simp only [hz, Bool.false_eq_true, ↓reduceIte, bind_run', modifyC_run']
  have hnew : ∀ x ∈ s.clauses.guarded.drop k0, hiddenTag x.2.2 = false → Thr s p x.1 ∧ Kn o D s.clauses x.1 x.2.1 :=
    fun x hx hh => hs0.cls x (mem_drop_of_le h0 hx) hh
  have hTm : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), x ∈ s.clauses.guarded.drop k0 :=
    fun x hx => List.mem_of_mem_take hx
  have hEm : ∀ x ∈ s.clauses.guarded.drop k1, x ∈ s.clauses.guarded.drop k0 := fun x hx => mem_drop_of_le h01 hx
  generalize hsA : { s with clauses := { s.clauses with guarded := s.clauses.guarded.take k0 } } = sA
  have hcA : CSub s.clauses sA.clauses := by rw [← hsA]; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  have hTok : TOkR o D p sA.clauses b1 ((s.clauses.guarded.drop k0).take (k1 - k0)) true := fun x hx ht =>
    ⟨((hnew x (hTm x hx) ht).2).mono hcA, (hT x hx ht).mono hcA, Desc.mono hcA (hnew x (hTm x hx) ht).1, hN x (hTm x hx) ht⟩
  have hEok : TOkR o D p sA.clauses b1 (s.clauses.guarded.drop k1) false := fun x hx ht =>
    ⟨((hnew x (hEm x hx) ht).2).mono hcA, (hE x hx ht).mono hcA, Desc.mono hcA (hnew x (hEm x hx) ht).1, hN x (hEm x hx) ht⟩
  have hP : PairsOkR o D p sA.clauses b1
      (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_toMerge hq
    have side : ∀ {L : List (SmtTerm × SmtTerm × Tag)} {y : SmtTerm × List SmtTerm} {u : Bool},
        TOkR o D p sA.clauses b1 L u → y ∈ callsOf o L →
          (∀ b ∈ y.2, Kn o D sA.clauses b y.1 ∧ Side o sA.clauses b b1 u ∧ Desc sA.clauses p b) ∧ LF o y.1 ∧
            NotAE y.1 := by
      intro L y u hL hy
      refine ⟨fun b hb => ?_, ?_, ?_⟩
      · obtain ⟨x, hx, hh, rfl, hf⟩ := blockers_of_callsOf hy b hb
        obtain ⟨hk, hs, hd, _⟩ := hL x hx hh
        exact ⟨fun fi h => hk fi (callIn_of_fnCalls hf fi h), hs, hd⟩
      · obtain ⟨x, hx, hh, hf⟩ := callsOf_mem hy
        exact (subT_fnCalls 1000 hf).free (hL x hx hh).2.2.2
      · obtain ⟨x, hx, hh, hf⟩ := callsOf_mem hy
        exact hO.fnShaped _ (fnCall_of_mem_fnCalls hf)
    exact ⟨side hTok hq1, side hEok hq2⟩
  have hcsA : CS o D p s0 sA := by
    rw [← hsA]
    refine ⟨⟨hs0.grow.next, ?_, hs0.grow.paths, hs0.grow.defs⟩, hs0.means, fun x hx hh => ?_, fun y hy => ?_⟩
    · obtain ⟨t, ht⟩ := hs0.grow.guarded
      refine ⟨(s.clauses.guarded.take k0).drop s0.clauses.guarded.length, ?_⟩
      conv => rhs; rw [← List.take_append_drop s0.clauses.guarded.length (s.clauses.guarded.take k0)]
      rw [List.take_take, Nat.min_eq_left h0, ← ht, List.take_left]
    · have hx' : x ∈ s.clauses.guarded.drop s0.clauses.guarded.length := by
        rw [List.drop_take] at hx; exact List.mem_of_mem_take hx
      exact ⟨(hs0.cls x hx' hh).1, Kn.mono (c := s.clauses) (c' := { s.clauses with guarded := s.clauses.guarded.take k0 }) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ (hs0.cls x hx' hh).2⟩
    · exact ⟨(hs0.pth y hy).1, (hs0.pth y hy).2.1, Kn.mono (c := s.clauses) (c' := { s.clauses with guarded := s.clauses.guarded.take k0 }) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ (hs0.pth y hy).2.2⟩
  have hqA : Thr sA D.q p := by rw [← hsA]; exact hqp
  obtain ⟨hl1, hl4, hl5⟩ := mergeLoop_cs hO hA hb1 s.clauses.meanings _ _ [] _ _ sA hqA hTok hEok hP (fun _ h => by cases h)
  generalize G.mergeLoop o (fun q a => rec o n q [] a none) b1 s.clauses.meanings _ _ [] _ _ sA = R at *
  obtain ⟨⟨T', E'⟩, s2⟩ := R
  dsimp only at *
  have hsAlen : sA.clauses.guarded.length = k0 := by rw [← hsA]; simp; omega
  have hc02 : CS o D p s0 s2 := hcsA.trans hl1
  have hc2 : CSub s2.clauses { s2.clauses with guarded := s.clauses.guarded.take k0 ++ T' ++ E' ++ s2.clauses.guarded.drop k0 } :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  have hgA : sA.clauses.guarded = s.clauses.guarded.take k0 := by rw [← hsA]
  refine ⟨⟨hc02.grow.next, ?_, hc02.grow.paths, hc02.grow.defs⟩, hc02.means, fun x hx hh => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht⟩ := hcsA.grow.guarded
    rw [hgA] at ht
    exact ⟨_, by rw [List.append_assoc, List.append_assoc, ← ht, List.append_assoc]⟩
  · have hx' : x ∈ (s.clauses.guarded.take k0 ++ (T' ++ E' ++ s2.clauses.guarded.drop k0)).drop
        s0.clauses.guarded.length := by simpa [List.append_assoc] using hx
    have hc3 : CSub s.clauses { s2.clauses with guarded := s.clauses.guarded.take k0 ++ T' ++ E' ++ s2.clauses.guarded.drop k0 } :=
      hcA.trans (hl1.csub.trans hc2)
    rcases mem_drop_take_append h0 (by omega) hx' with hx | hx
    · obtain ⟨ht, hk⟩ := hs0.cls x hx hh
      exact ⟨(hl1.thr (by rw [← hsA]; exact ht) : Thr s2 p x.1), hk.mono hc3⟩
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hl4 x hx hh).2.2.1, (hl4 x hx hh).1.mono hc2⟩
        · exact ⟨(hl5 x hx hh).2.2.1, (hl5 x hx hh).1.mono hc2⟩
      · rw [← hsAlen] at hx
        exact ⟨(hl1.cls x hx hh).1, (hl1.cls x hx hh).2.mono hc2⟩
  · exact ⟨(hc02.pth y hy).1, (hc02.pth y hy).2.1, (hc02.pth y hy).2.2.mono hc2⟩

end

/-! ## The branches of a conditional inside the run -/

/-- The branches of a conditional in `rec`, the merge of their calls, then `k` of what they give. -/
def iteTail (o : Ops) (n : Nat) (b1 b2 r t el : SmtTerm) (fs1 fs2 : List SmtTerm) (pol : Option Bool) {β : Type}
    (k : SmtTerm → SmtTerm → G β) : G β := do
  let k0 := (← get).clauses.guarded.length
  let t' ← G.own (rec o n b1 fs1 t pol)
  G.guarded b1 (.eq r t') ("if-expr", "then")
  let k1 := (← get).clauses.guarded.length
  let el' ← G.own (rec o n b2 fs2 el pol)
  G.guarded b2 (.eq r el') ("if-expr", "else")
  G.mergeCalls o (fun q a => rec o n q [] a none) b1 k0 k1
  k t' el'

section
variable {o : Ops} {D : MA} {p : SmtTerm} {n : Nat} (hO : CallHyp o) (hA : ArgRunS o n)
include hO hA

/-- **The branches of a conditional, then the merge of their calls, inside the run**: the branches run on their
blockers `b1` and `b2`, the blockers of the paths on the condition and on its negation, which are below `p`; the
clauses of each are on its side of the conditional on `b1`. -/
theorem ckg_iteTailK
    (hL : ∀ (p' : SmtTerm) (A' K' : SmtTerm → Prop) fs e pol, Der o D p' A' K' e → LF o e →
      CKg o D p' A' K' (rec o n p' fs e pol) (fun _ => True) (fun x u => u = x))
    {A K : SmtTerm → Prop} {b1 b2 c' r t el : SmtTerm} {fs1 fs2 : List SmtTerm} {pol : Option Bool} {t1 t2 : Tag}
    (hb1 : Blk o b1) (hA1 : A b1) (hA2 : A b2) (hr : ∃ x T, r = .UConst x T)
    (hdt : ∀ c : Clauses, (∀ g, A g → Desc c p g) → (∀ u, K u → Kn o D c p u) → (b1, p, c', t1) ∈ c.paths →
      (b2, p, notC c', t2) ∈ c.paths → Kn o D c b1 t)
    (hde : ∀ c : Clauses, (∀ g, A g → Desc c p g) → (∀ u, K u → Kn o D c p u) → (b1, p, c', t1) ∈ c.paths →
      (b2, p, notC c', t2) ∈ c.paths → Kn o D c b2 el) (hnt : LF o t) (hne : LF o el)
    {β : Type} {k : SmtTerm → SmtTerm → G β} {Q : β → Prop} {R : β → SmtTerm → Prop}
    (hk : ∀ a a', CKg o D p A K (k a a') Q R) :
    ∀ s, (b1, p, c', t1) ∈ s.clauses.paths → (b2, p, notC c', t2) ∈ s.clauses.paths → Thr s D.q p →
      (∀ g, A g → Thr s p g) → (∀ u, K u → Kn o D s.clauses p u) →
      CS o D p s ((iteTail o n b1 b2 r t el fs1 fs2 pol k) s).2 ∧
      Q ((iteTail o n b1 b2 r t el fs1 fs2 pol k) s).1 ∧
      ∀ u, R ((iteTail o n b1 b2 r t el fs1 fs2 pol k) s).1 u →
        Kn o D ((iteTail o n b1 b2 r t el fs1 fs2 pol k) s).2.clauses p u := by
  intro s hr1 hr2 hq ha hs
  unfold iteTail
  simp only [bind_run', get_run']
  have hb1p : Thr s p b1 := ha b1 hA1
  have hb2p : Thr s p b2 := ha b2 hA2
  have hnr : LF o r := lf_of_uconst hr
  have hkr : ∀ c g, Kn o D c g r := fun _ _ => by obtain ⟨x, T, rfl⟩ := hr; exact hO.cl_uconst x T
  -- the then branch
  obtain ⟨hnA, -, hpA⟩ := rec_adds_letsCallFree hO.toHyp hO.guardLets hO.fnShaped n b1 fs1 t pol (badLet_iff.mp hnt).1
    (badLet_iff.mp hnt).2 { s with builds := [], reads := [] }
  replace hnA : LF o _ := badLet_iff.mpr hnA
  obtain ⟨c1, -, hk1⟩ := ckg_own (hL b1 (fun _ => False) (· = t) fs1 t pol (Der.of rfl) hnt) s (hb1p.trans hq)
    (fun _ h => h.elim) fun u hu => hu ▸ hdt s.clauses ha hs hr1 hr2
  have ho1 := own_clauses (rec o n b1 fs1 t pol) s
  rw [← ho1.2] at hnA; rw [← ho1.1] at hpA
  generalize G.own (rec o n b1 fs1 t pol) s = A1 at *
  obtain ⟨a, sA⟩ := A1
  dsimp only at *
  simp only [guarded_run']
  generalize hsB : { sA with clauses := { sA.clauses with guarded := sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))] } } = sB
  have cB : CS o D b1 sA sB := by
    rw [← hsB]
    refine ⟨⟨Nat.le_refl _, ⟨_, rfl⟩, List.prefix_refl _, List.prefix_refl _⟩, List.prefix_refl _, fun x hx _ => ?_,
      fun q hq => (nmem_drop_len hq).elim⟩
    change x ∈ (sA.clauses.guarded ++ [_]).drop sA.clauses.guarded.length at hx
    rw [List.drop_left] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    refine ⟨.here, fun fi hfi => ?_⟩
    rcases hO.callIn_eq hfi with h | h
    · exact hkr _ _ fi h
    · exact Kn.mono (c := sA.clauses) (c' := { sA.clauses with guarded := sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))] })
        ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ (hk1 a rfl) fi h
  have cpB : CS o D p s sB := (c1.lift hb1p).trans (cB.lift (c1.thr hb1p))
  -- the else branch
  obtain ⟨hnC, -, hpC⟩ := rec_adds_letsCallFree hO.toHyp hO.guardLets hO.fnShaped n b2 fs2 el pol (badLet_iff.mp hne).1
    (badLet_iff.mp hne).2 { sB with builds := [], reads := [] }
  replace hnC : LF o _ := badLet_iff.mpr hnC
  obtain ⟨c2, -, hk2⟩ := ckg_own (hL b2 (fun _ => False) (· = el) fs2 el pol (Der.of rfl) hne) sB
    ((cpB.thr hb2p).trans (cpB.thr hq)) (fun _ h => h.elim) fun u hu => hu ▸
      hde sB.clauses (fun g hg => cpB.thr (ha g hg)) (fun u hu => cpB.kn (hs u hu)) (cpB.grow.paths.subset hr1)
        (cpB.grow.paths.subset hr2)
  have ho2 := own_clauses (rec o n b2 fs2 el pol) sB
  rw [← ho2.2] at hnC; rw [← ho2.1] at hpC
  generalize G.own (rec o n b2 fs2 el pol) sB = A2 at *
  obtain ⟨a', sC⟩ := A2
  dsimp only at *
  generalize hsD : { sC with clauses := { sC.clauses with guarded := sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] } } = sD
  have cD : CS o D b2 sC sD := by
    rw [← hsD]
    refine ⟨⟨Nat.le_refl _, ⟨_, rfl⟩, List.prefix_refl _, List.prefix_refl _⟩, List.prefix_refl _, fun x hx _ => ?_,
      fun q hq => (nmem_drop_len hq).elim⟩
    change x ∈ (sC.clauses.guarded ++ [_]).drop sC.clauses.guarded.length at hx
    rw [List.drop_left] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    refine ⟨.here, fun fi hfi => ?_⟩
    rcases hO.callIn_eq hfi with h | h
    · exact hkr _ _ fi h
    · exact Kn.mono (c := sC.clauses) (c' := { sC.clauses with guarded := sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] })
        ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ (hk2 a' rfl) fi h
  have cpD : CS o D p sB sD := (c2.lift (cpB.thr hb2p)).trans (cD.lift (c2.thr (cpB.thr hb2p)))
  have cpSD : CS o D p s sD := cpB.trans cpD
  -- the clauses of the branches
  obtain ⟨X, hX⟩ := c1.grow.guarded
  obtain ⟨Y, hY⟩ := c2.grow.guarded
  have hgB : sB.clauses.guarded = sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))] := by rw [← hsB]
  have hgD : sD.clauses.guarded = sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] := by rw [← hsD]
  have hDg : sD.clauses.guarded = (s.clauses.guarded ++ (X ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))])) ++
      (Y ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]) := by
    rw [hgD, ← hY, hgB, ← hX]; simp
  have hlenB : sB.clauses.guarded.length = (s.clauses.guarded ++ (X ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))])).length := by
    rw [hgB, ← hX]; simp
  have hTm : (sD.clauses.guarded.drop s.clauses.guarded.length).take (sB.clauses.guarded.length - s.clauses.guarded.length) =
      sB.clauses.guarded.drop s.clauses.guarded.length := by
    rw [hDg, hlenB, List.append_assoc, List.drop_left, List.length_append, Nat.add_sub_cancel_left, List.take_left, hgB,
      ← hX, List.append_assoc, List.drop_left]
  have hEm' : ∀ x ∈ sD.clauses.guarded.drop sB.clauses.guarded.length, x ∈ sD.clauses.guarded.drop sC.clauses.guarded.length ∨
      x ∈ sC.clauses.guarded.drop sB.clauses.guarded.length := by
    have e1 : sD.clauses.guarded.drop sB.clauses.guarded.length = Y ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] := by
      rw [hgD, ← hY, List.append_assoc, List.drop_left]
    have e2 : sD.clauses.guarded.drop sC.clauses.guarded.length = [(b2, SmtTerm.eq r a', ("if-expr", "else"))] := by
      rw [hgD, List.drop_left]
    have e3 : sC.clauses.guarded.drop sB.clauses.guarded.length = Y := by rw [← hY, List.drop_left]
    intro x hx
    rw [e1] at hx; rw [e2, e3]
    rcases List.mem_append.mp hx with hx | hx
    · exact .inr hx
    · exact .inl hx
  have hsubSD := cpSD.csub
  have hT : ∀ x ∈ (sD.clauses.guarded.drop s.clauses.guarded.length).take (sB.clauses.guarded.length - s.clauses.guarded.length),
      hiddenTag x.2.2 = false → Side o sD.clauses x.1 b1 true := by
    rw [hTm]
    intro x hx hh
    have := ((c1.trans cB).cls x hx hh).1
    exact .pos (through_of_gen (fun _ h => h) (fun _ h => h) (this.mono (cpD.grow)))
  have hE : ∀ x ∈ sD.clauses.guarded.drop sB.clauses.guarded.length, hiddenTag x.2.2 = false →
      Side o sD.clauses x.1 b1 false := by
    intro x hx hh
    have hth : Thr sD b2 x.1 := by
      rcases hEm' x hx with hx | hx
      · exact (cD.cls x hx hh).1
      · exact ((c2.cls x hx hh).1).mono cD.grow
    exact .neg (cpSD.grow.paths.subset hr1) (cpSD.grow.paths.subset hr2) (through_of_gen (fun _ h => h) (fun _ h => h) hth)
  have hN : ∀ x ∈ sD.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = false → LF o x.2.1 := by
    have hXp : Printed (BadLet o) X := by
      have := hpA; rw [← hX, List.drop_left] at this; exact this
    have hYp : Printed (BadLet o) Y := by
      have := hpC; rw [← hY, List.drop_left] at this; exact this
    rw [hDg, List.append_assoc, List.drop_left]
    refine (hXp.append (fun q hq _ => ?_)).append (hYp.append fun q hq _ => ?_)
    · simp only [List.mem_singleton] at hq; subst hq; exact lf_eq hnr hnA
    · simp only [List.mem_singleton] at hq; subst hq; exact lf_eq hnr hnC
  have hk1eq : (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length = sB.clauses.guarded.length := by
    rw [hgB]
  simp only [hk1eq]
  have cE := mergeCalls_cs hO hA hb1 (cpSD.thr hq) cpSD (Nat.le_refl _)
    (by rw [hlenB]; simp) (by rw [hDg, hlenB]; simp) hT hE hN
  generalize G.mergeCalls o (fun q a => rec o n q [] a none) b1 s.clauses.guarded.length sB.clauses.guarded.length sD = ME at *
  obtain ⟨_, sE⟩ := ME
  dsimp only at *
  obtain ⟨cF, hQ, hR⟩ := hk a a' sE (cE.thr hq) (fun g hg => cE.thr (ha g hg)) fun u hu => cE.kn (hs u hu)
  exact ⟨cE.trans cF, hQ, hR⟩


/-- `ckg_iteTailK` on branches known under `p`. -/
theorem ckg_iteTail
    (hL : ∀ (p' : SmtTerm) (A' K' : SmtTerm → Prop) fs e pol, Der o D p' A' K' e → LF o e →
      CKg o D p' A' K' (rec o n p' fs e pol) (fun _ => True) (fun x u => u = x))
    {A K : SmtTerm → Prop} {b1 b2 c' r t el : SmtTerm} {fs1 fs2 : List SmtTerm} {pol : Option Bool} {t1 t2 : Tag}
    (hb1 : Blk o b1) (hA1 : A b1) (hA2 : A b2) (hr : ∃ x T, r = .UConst x T)
    (hdt : Der o D p A K t) (hde : Der o D p A K el) (hnt : LF o t) (hne : LF o el)
    {β : Type} {k : SmtTerm → SmtTerm → G β} {Q : β → Prop} {R : β → SmtTerm → Prop}
    (hk : ∀ a a', CKg o D p A K (k a a') Q R) :
    ∀ s, (b1, p, c', t1) ∈ s.clauses.paths → (b2, p, notC c', t2) ∈ s.clauses.paths → Thr s D.q p →
      (∀ g, A g → Thr s p g) → (∀ u, K u → Kn o D s.clauses p u) →
      CS o D p s ((iteTail o n b1 b2 r t el fs1 fs2 pol k) s).2 ∧
      Q ((iteTail o n b1 b2 r t el fs1 fs2 pol k) s).1 ∧
      ∀ u, R ((iteTail o n b1 b2 r t el fs1 fs2 pol k) s).1 u →
        Kn o D ((iteTail o n b1 b2 r t el fs1 fs2 pol k) s).2.clauses p u :=
  ckg_iteTailK hO hA hL hb1 hA1 hA2 hr (fun c ha hs _ _ => (hdt c ha hs).desc (ha b1 hA1))
    (fun c ha hs _ _ => (hde c ha hs).desc (ha b2 hA2)) hnt hne hk

end

/-! ## The run invariant of every case of the generator -/

/-- `CKg`, from the states that have the paths `rows`. -/
def CKr (o : Ops) (D : MA) (p : SmtTerm) (A K : SmtTerm → Prop) (rows : List PathRow) {α : Type} (m : G α)
    (Q : α → Prop) (R : α → SmtTerm → Prop) : Prop :=
  ∀ s, (∀ y ∈ rows, y ∈ s.clauses.paths) → Thr s D.q p → (∀ g, A g → Thr s p g) → (∀ u, K u → Kn o D s.clauses p u) →
    CS o D p s (m s).2 ∧ Q (m s).1 ∧ ∀ t, R (m s).1 t → Kn o D (m s).2.clauses p t

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A K : SmtTerm → Prop}

theorem CKr.ck {α : Type} {m : G α} {Q : α → Prop} {R : α → SmtTerm → Prop} (h : CKr o D p A K [] m Q R) :
    CKg o D p A K m Q R := fun s hq ha hs => h s (fun _ h => by cases h) hq ha hs

theorem ckr_bind {rows : List PathRow} {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : α → SmtTerm → Prop}
    {Q' : β → Prop} {R' : β → SmtTerm → Prop} (hm : CKg o D p A K m Q R)
    (hf : ∀ a, Q a → CKr o D p A (fun t => K t ∨ R a t) rows (f a) Q' R') :
    CKr o D p A K rows (m >>= f) Q' R' := fun s hrs hq ha hs => by
  rw [run_bind]
  obtain ⟨h1, hQ, hr⟩ := hm s hq ha hs
  obtain ⟨h2, hQ', hr'⟩ := hf _ hQ (m s).2 (fun y hy => h1.grow.paths.subset (hrs y hy)) (h1.thr hq)
    (fun g hg => h1.thr (ha g hg)) fun t ht => by
      rcases ht with ht | ht
      · exact h1.kn (hs t ht)
      · exact hr t ht
  exact ⟨h1.trans h2, hQ', hr'⟩

/-- **A path defines a blocker below `p`**, and the run after it has the path. -/
theorem ckr_define_bind {rows : List PathRow} {β : Type} {g id c : SmtTerm} {cs role : String} {k : G β}
    {Q : β → Prop} {R : β → SmtTerm → Prop} (hid : Blk o id) (hg : g = p ∨ A g) (hc : Der o D p A K c)
    (hk : CKr o D p (fun x => A x ∨ x = id) K (rows ++ [(id, g, c, (cs, role))]) k Q R) :
    CKr o D p A K rows (G.define g id c cs role >>= fun _ => k) Q R := by
  unfold G.define
  rw [bind_assoc]
  intro s hrs hq ha hs
  rw [run_bind]
  generalize hs1 : (G.modifyC (fun c' => { c' with paths := c'.paths ++ [(id, g, c, (cs, role))] }) s).2 = s1
  have hgt : Thr s p g := by rcases hg with rfl | hg; exact .here; exact ha g hg
  have hrow : (id, g, c, (cs, role)) ∈ s1.clauses.paths := by
    rw [← hs1]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have g1 : Grow s s1 := by rw [← hs1]; exact ⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩
  have c1 : CS o D p s s1 := by
    rw [← hs1]
    refine ⟨⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩, List.prefix_refl _,
      fun _ hx => (nmem_drop_len hx).elim, fun y hy => ?_⟩
    change y ∈ (s.clauses.paths ++ [(id, g, c, (cs, role))]).drop s.clauses.paths.length at hy
    rw [List.drop_left] at hy
    simp only [List.mem_singleton] at hy
    subst hy
    have g1 : Grow s { s with clauses := { s.clauses with paths := s.clauses.paths ++ [(id, g, c, (cs, role))] } } :=
      ⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩
    exact ⟨hid, hgt.mono g1, (((hc s.clauses (fun x hx => ha x hx) hs).desc hgt).mono
      (g1.csub (List.prefix_refl _)))⟩
  have hthr : Thr s1 p id := .path hrow (c1.thr hgt)
  have hm := ckg_meaning (o := o) (D := D) (p := p) (A := fun x => A x ∨ x = id) (K := K) id (andC [g, c])
  obtain ⟨h1, -, -⟩ := hm s1 (c1.thr hq) (fun x hx => by rcases hx with hx | rfl; exact c1.thr (ha x hx); exact hthr)
    fun t ht => c1.kn (hs t ht)
  rw [run_bind]
  have h2 := hk (G.meaning id (andC [g, c]) s1).2 (fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact h1.grow.paths.subset (g1.paths.subset (hrs y hy))
      · simp only [List.mem_singleton] at hy; subst hy; exact h1.grow.paths.subset hrow)
    (h1.thr (c1.thr hq)) (fun x hx => by rcases hx with hx | rfl; exact h1.thr (c1.thr (ha x hx)); exact h1.thr hthr)
    fun t ht => h1.kn (c1.kn (hs t ht))
  exact ⟨c1.trans (h1.trans h2.1), h2.2⟩

/-- The result of `rec` is what it makes of its input. -/
theorem CKg.outP {n : Nat} {p' : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool} {Q : SmtTerm → Prop}
    {R : SmtTerm → SmtTerm → Prop} {P : SmtTerm → Prop} (h : CKg o D p A K (rec o n p' fs e pol) Q R)
    (hP : ∀ st, P (rec o n p' fs e pol st).1) :
    CKg o D p A K (rec o n p' fs e pol) (fun x => Q x ∧ P x) R := fun s hq ha hs =>
  let ⟨h1, h2, h3⟩ := h s hq ha hs; ⟨h1, ⟨h2, hP s⟩, h3⟩

theorem CKg.out {n : Nat} {p' : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool} {Q : SmtTerm → Prop}
    {R : SmtTerm → SmtTerm → Prop} (h : CKg o D p A K (rec o n p' fs e pol) Q R) :
    CKg o D p A K (rec o n p' fs e pol) (fun x => Q x ∧ Sites.Run o e x) R := fun s hq ha hs =>
  let ⟨h1, h2, h3⟩ := h s hq ha hs; ⟨h1, ⟨h2, n, p', fs, pol, s, rfl⟩, h3⟩

end

/-- **The run invariant at the fuel `n`**: on a path `p` below `D.q`, each case of the generator on inputs without
lets, whose calls what is known gives, keeps `CS` and knows its result (but the chains, whose result is the
conjunction, or disjunction, of terms known under their own blockers). -/
def Lv (o : Ops) (n : Nat) : Prop :=
  (∀ (D : MA) p (A K : SmtTerm → Prop) fs e pol, Der o D p A K e → LF o e →
    CKg o D p A K (rec o n p fs e pol) (fun _ => True) (fun x u => u = x)) ∧
  (∀ (D : MA) p (A K : SmtTerm → Prop) fs ps pol, (∀ x ∈ ps, Der o D p A K x ∧ LF o x) →
    CKg o D p A K (recAnd o n p fs ps pol) (fun _ => True) (fun x u => u = x)) ∧
  (∀ (D : MA) p (A K : SmtTerm → Prop) r fs xs pol, (∃ x T, r = .UConst x T) → (∀ x ∈ xs, Der o D p A K x ∧ LF o x) →
    CKg o D p A K (andChain o n r p fs xs pol) (fun _ => True) (fun _ _ => False)) ∧
  (∀ (D : MA) p (A K : SmtTerm → Prop) fs ps pol, (∀ x ∈ ps, Der o D p A K x ∧ LF o x) →
    CKg o D p A K (recOr o n p fs ps pol) (fun _ => True) (fun x u => u = x)) ∧
  (∀ (D : MA) p (A K : SmtTerm → Prop) r fs xs pol, (∃ x T, r = .UConst x T) → (∀ x ∈ xs, Der o D p A K x ∧ LF o x) →
    CKg o D p A K (orChain o n r p fs xs pol) (fun _ => True) (fun _ _ => False))

section
variable {o : Ops} (hO : CallHyp o)
include hO

theorem lv_zero : Lv o 0 := by
  refine ⟨fun D p A K fs e pol he _ => ?_, fun D p A K fs ps pol hps => ?_, fun D p A K r fs xs pol hr hxs => ?_,
    fun D p A K fs ps pol hps => ?_, fun D p A K r fs xs pol hr hxs => ?_⟩
  · rw [rec]; exact hO.ckg_floor _ he
  · rw [recAnd]; exact hO.ckg_floor _ (hO.der_andOf fun x hx => (hps x hx).1)
  · rw [andChain]
    have hdr : ∀ {A' K' : SmtTerm → Prop}, Der o D p A' K' r := by obtain ⟨x, T, rfl⟩ := hr; exact hO.der_uconst x T
    exact ckg_bind (hO.ckg_floor _ (hO.der_andOf fun x hx => (hxs x hx).1)) fun v _ =>
      ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq hdr (Der.of (.inr rfl)))) fun _ _ => ckg_pure trivial fun _ h => h.elim
  · rw [recOr]; exact hO.ckg_floor _ (hO.der_orOf fun x hx => (hps x hx).1)
  · rw [orChain]
    have hdr : ∀ {A' K' : SmtTerm → Prop}, Der o D p A' K' r := by obtain ⟨x, T, rfl⟩ := hr; exact hO.der_uconst x T
    exact ckg_bind (hO.ckg_floor _ (hO.der_orOf fun x hx => (hxs x hx).1)) fun v _ =>
      ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq hdr (Der.of (.inr rfl)))) fun _ _ => ckg_pure trivial fun _ h => h.elim

end

section
variable {o : Ops} (hO : CallHyp o)
include hO

omit hO in
/-- A chain on the path `p`, of terms known there. -/
theorem ckg_chainTail {D : MA} {p : SmtTerm} {A K : SmtTerm → Prop} {n : Nat} (hL : Lv o n) {r b : SmtTerm}
    {fs : List SmtTerm} {xs : List SmtTerm} {pol : Option Bool} (isAnd : Bool) (hr : ∃ x T, r = .UConst x T)
    (hb : b = p ∨ A b) (hxs : ∀ x ∈ xs, Der o D p A K x ∧ LF o x) :
    CKg o D p A K ((if isAnd then andChain else orChain) o n r b fs xs pol) (fun _ => True) (fun _ _ => False) := by
  have hm : CKg o D b (fun _ => False) (· ∈ xs) ((if isAnd then andChain else orChain) o n r b fs xs pol)
      (fun _ => True) (fun _ _ => False) := by
    cases isAnd
    · exact hL.2.2.2.2 D b _ _ r fs xs pol hr fun x hx => ⟨Der.of hx, (hxs x hx).2⟩
    · exact hL.2.2.1 D b _ _ r fs xs pol hr fun x hx => ⟨Der.of hx, (hxs x hx).2⟩
  exact (hm.child hb (fun _ _ _ _ _ h => h.elim) fun c ha hd hs u hu => ((hxs u hu).1 c ha hs).desc hd).mono
    (fun _ h => h) fun _ _ h => h.elim

theorem lv_chains {n : Nat} (hL : Lv o n) :
    (∀ (D : MA) p (A K : SmtTerm → Prop) r fs xs pol, (∃ x T, r = .UConst x T) → (∀ x ∈ xs, Der o D p A K x ∧ LF o x) →
      CKg o D p A K (andChain o (n + 1) r p fs xs pol) (fun _ => True) (fun _ _ => False)) ∧
    (∀ (D : MA) p (A K : SmtTerm → Prop) r fs xs pol, (∃ x T, r = .UConst x T) → (∀ x ∈ xs, Der o D p A K x ∧ LF o x) →
      CKg o D p A K (orChain o (n + 1) r p fs xs pol) (fun _ => True) (fun _ _ => False)) := by
  refine ⟨fun D p A K r fs xs pol hr hxs => ?_, fun D p A K r fs xs pol hr hxs => ?_⟩
  all_goals
    have hdr : ∀ {A' K' : SmtTerm → Prop}, Der o D p A' K' r := by obtain ⟨x, T, rfl⟩ := hr; exact hO.der_uconst x T
  · match xs, hxs with
    | [], _ =>
      rw [andChain]
      exact ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq hdr (hO.der_bool true))) fun _ _ => ckg_pure trivial fun _ h => h.elim
    | [x], hxs =>
      rw [andChain]
      refine ckg_bind (hL.1 D p A K fs x pol (hxs x (by simp)).1 (hxs x (by simp)).2) fun x' _ => ?_
      exact ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq hdr (Der.of (.inr rfl)))) fun _ _ => ckg_pure trivial fun _ h => h.elim
    | x :: y :: ys, hxs =>
      rw [andChain]
      refine ckg_bind (hL.1 D p A K fs x _ (hxs x (by simp)).1 (hxs x (by simp)).2) fun x' _ => ?_
      refine ckg_bind (ckg_fresh_blk hO) fun b hb => ?_
      refine ckg_define_bind hb (.inl rfl) (Der.of (.inl (.inr rfl))) ?_
      refine ckg_bind (ckg_guarded (.inl rfl) (hO.der_impliesC 1000 (hO.der_notC (Der.of (.inr rfl))) (hO.der_notC hdr)))
        fun _ _ => ?_
      refine ckg_bind (ckg_chainTail hL true hr (.inr (.inr rfl)) fun z hz => ⟨?_, (hxs z (by simp_all)).2⟩)
        fun _ _ => ckg_pure trivial fun _ h => h.elim
      exact ((hxs z (by simp_all)).1.weaken (fun _ h => .inl h) fun _ h => .inl (.inl (.inl h)))
      exact fun h => nomatch h
  · match xs, hxs with
    | [], _ =>
      rw [orChain]
      exact ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq hdr (hO.der_bool false))) fun _ _ => ckg_pure trivial fun _ h => h.elim
    | [x], hxs =>
      rw [orChain]
      refine ckg_bind (hL.1 D p A K fs x pol (hxs x (by simp)).1 (hxs x (by simp)).2) fun x' _ => ?_
      exact ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq hdr (Der.of (.inr rfl)))) fun _ _ => ckg_pure trivial fun _ h => h.elim
    | x :: y :: ys, hxs =>
      rw [orChain]
      refine ckg_bind (hL.1 D p A K fs x _ (hxs x (by simp)).1 (hxs x (by simp)).2) fun x' _ => ?_
      refine ckg_bind (ckg_fresh_blk hO) fun b hb => ?_
      refine ckg_define_bind hb (.inl rfl) (hO.der_notC (Der.of (.inl (.inr rfl)))) ?_
      refine ckg_bind (ckg_guarded (.inl rfl) (hO.der_impliesC 1000 (hO.der_notC (Der.of (.inr rfl))) hdr))
        fun _ _ => ?_
      refine ckg_bind (ckg_chainTail hL false hr (.inr (.inr rfl)) fun z hz => ⟨?_, (hxs z (by simp_all)).2⟩)
        fun _ _ => ckg_pure trivial fun _ h => h.elim
      exact ((hxs z (by simp_all)).1.weaken (fun _ h => .inl h) fun _ h => .inl (.inl (.inl h)))
      exact fun h => nomatch h

theorem lv_groups {n : Nat} (hL : Lv o n) :
    (∀ (D : MA) p (A K : SmtTerm → Prop) fs ps pol, (∀ x ∈ ps, Der o D p A K x ∧ LF o x) →
      CKg o D p A K (recAnd o (n + 1) p fs ps pol) (fun _ => True) (fun x u => u = x)) ∧
    (∀ (D : MA) p (A K : SmtTerm → Prop) fs ps pol, (∀ x ∈ ps, Der o D p A K x ∧ LF o x) →
      CKg o D p A K (recOr o (n + 1) p fs ps pol) (fun _ => True) (fun x u => u = x)) := by
  refine ⟨fun D p A K fs ps pol hps => ?_, fun D p A K fs ps pol hps => ?_⟩
  · rw [recAnd]
    have hg : ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, Der o D p A K x ∧ LF o x := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact ⟨hO.der_andC fun y hy => (hps y (mem_simpleGroups hg hy)).1,
        lf_andC fun y hy => (hps y (mem_simpleGroups hg hy)).2⟩
    split
    · next x hx => exact ckg_pure trivial fun u hu => hu ▸ (hg x (by rw [hx]; simp)).1
    · refine ckg_bind (ckg_fresh hO _ _) fun r ⟨k, hk⟩ => ?_
      have hr : ∃ x T, r = .UConst x T := hk ▸ hO.freshLeaf k _ _
      refine ckg_bind ((ckg_chainTail hL true hr (.inl rfl) fun x hx => ⟨(hg x hx).1.weaken (fun _ h => h)
        fun _ h => .inl h, (hg x hx).2⟩)) fun _ _ => ?_
      exact ckg_bind (ckg_meaning _ _) fun _ _ => ckg_pure trivial fun u hu => hu ▸ Der.of (.inl (.inl (.inr rfl)))
  · rw [recOr]
    have hg : ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, Der o D p A K x ∧ LF o x := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact ⟨hO.der_orC fun y hy => (hps y (mem_simpleGroups hg hy)).1,
        lf_orC fun y hy => (hps y (mem_simpleGroups hg hy)).2⟩
    split
    · next x hx => exact ckg_pure trivial fun u hu => hu ▸ (hg x (by rw [hx]; simp)).1
    · refine ckg_bind (ckg_fresh hO _ _) fun r ⟨k, hk⟩ => ?_
      have hr : ∃ x T, r = .UConst x T := hk ▸ hO.freshLeaf k _ _
      refine ckg_bind ((ckg_chainTail hL false hr (.inl rfl) fun x hx => ⟨(hg x hx).1.weaken (fun _ h => h)
        fun _ h => .inl h, (hg x hx).2⟩)) fun _ _ => ?_
      exact ckg_bind (ckg_meaning _ _) fun _ _ => ckg_pure trivial fun u hu => hu ▸ Der.of (.inl (.inl (.inr rfl)))

end

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A K : SmtTerm → Prop}

/-- A clause under a child `b` of what a run under `b` makes, then a run under `p`. -/
theorem CKg.guardChild {b : SmtTerm} {Ab Kb : SmtTerm → Prop} {m : G SmtTerm} {F : SmtTerm → SmtTerm} {t : Tag}
    {β : Type} {k : G β} {Q' : β → Prop} {R' : β → SmtTerm → Prop}
    (hm : CKg o D b Ab Kb m (fun _ => True) (fun x u => u = x))
    (hF : ∀ a, Der o D b Ab (fun u => Kb u ∨ u = a) (F a)) (hb : b = p ∨ A b)
    (hA : ∀ s, Thr s D.q p → (∀ g, A g → Thr s p g) → Thr s p b → ∀ g, Ab g → Thr s b g)
    (hK : ∀ c : Clauses, (∀ g, A g → Desc c p g) → Desc c p b → (∀ u, K u → Kn o D c p u) → ∀ u, Kb u → Kn o D c b u)
    (hk : CKg o D p A K k Q' R') :
    CKg o D p A K (m >>= fun a => G.guarded b (F a) t >>= fun _ => k) Q' R' := by
  have h1 : CKg o D b Ab Kb (m >>= fun a => G.guarded b (F a) t) (fun _ => True) (fun _ _ => False) :=
    ckg_bind hm fun a _ => ckg_guarded (.inl rfl) (hF a)
  have h2 := ckg_bind (h1.child hb hA hK) fun _ _ => hk.weakenK (fun _ h => h) fun u hu => Der.of (.inl hu)
  simpa only [bind_assoc] using h2

end

/-! ## The lets without calls -/

/-- A constant that `rec` makes of a `Bare` term is no function of a call (`rec_constOut`). -/
def ConstHeadless (o : Ops) : Prop :=
  ∀ n p fs v pol st (s : native_String) (T : SmtType), Bare o v → (rec o n p fs v pol st).1 = .UConst s T →
    Headless o (.UConst s T)

section
variable {o : Ops} (hO : CallHyp o)
include hO

/-- The floor makes a term without calls. -/
theorem CallHyp.ckg_floorN {D : MA} {p : SmtTerm} {A K : SmtTerm → Prop} (e : SmtTerm) (T : SmtType) :
    CKg o D p A K (G.floor o e T) (fun _ => True) (fun x u => u = x) := by
  unfold G.floor
  refine ckg_bind (ckg_outside e) fun _ _ => ?_
  split
  · rename_i h; exact ckg_pure trivial fun u hu => hu ▸ fun _ _ _ => cl_of_noCall (noCall_of_callFree h)
  · exact (ckg_fresh hO _ _).mono (fun _ _ => trivial) fun _ _ h => h


end

/-- **The run invariant of `recLets` at the fuel `n`**, on marks and a body without calls. -/
def LvL (o : Ops) (n : Nat) : Prop :=
  ∀ (D : MA) p (A K : SmtTerm → Prop) fs ms b pol, (∀ m ∈ ms, NoCall o m ∧ LF o m) → NoCall o b → LF o b →
    CKg o D p A K (recLets o n p fs ms b pol) (fun _ => True) (fun x u => u = x)

section
variable {o : Ops} (hO : CallHyp o)
include hO

theorem lvL_zero : LvL o 0 := fun D p A K fs ms b pol _ _ _ => by rw [recLets]; exact hO.ckg_floorN _ _

theorem lvL_succ (hK : ConstHeadless o) {n : Nat} (hL : Lv o n) (hLL : LvL o n) : LvL o (n + 1) := by
  intro D p A K fs ms b pol hms hb hlb
  cases ms with
  | nil => rw [recLets]; exact hL.1 D p A K fs b pol (fun _ _ _ => cl_of_noCall hb) hlb
  | cons m ms =>
  rw [recLets]
  have hms' : ∀ m' ∈ ms, NoCall o m' ∧ LF o m' := fun m' h => hms m' (List.mem_cons_of_mem _ h)
  split
  · exact hLL D p A K fs ms b pol hms' hb hlb
  · rename_i x v hv
    have hmm := hms m List.mem_cons_self
    have hvf : NoCall o v := noCall_of_free (free_letVarOf hv (free_of_noCall hmm.1))
    have hlv : LF o v := free_letVarOf hv hmm.2
    have hbv : Bare o v := Classical.byContradiction fun hn => Free.not hmm.2 (.inr ⟨x, v, hv, hn⟩)
    refine ckg_bind ((hL.1 D p A K fs v none (fun _ _ _ => cl_of_noCall hvf) hlv).out) fun re ⟨_, hre⟩ => ?_
    -- the bound: the constant `re`, or a fresh one
    have hbound : ∀ {A' K' : SmtTerm → Prop}, (∀ u, K u ∨ u = re → K' u) →
        CKg o D p A' K' (letBound o p re) (fun bd => (∃ s T, bd = .UConst s T) ∧ Headless o bd) (fun _ _ => False) := by
      intro A' K' hK'
      unfold letBound
      split
      · rename_i s T _
        obtain ⟨n', p', fs', pol', st', h⟩ := hre
        exact ckg_pure ⟨⟨s, T, rfl⟩, hK n' p' fs' v pol' st' s T hbv h⟩ fun _ h => h.elim
      · refine ckg_bind (ckg_fresh hO _ _) fun lt ⟨k, hk⟩ => ?_
        subst hk
        refine ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq (hO.der_fresh _ _ _) (Der.of (.inl (hK' _ (.inr rfl))))))
          fun _ _ => ckg_bind (ckg_meaning _ _) fun _ _ =>
            ckg_pure ⟨hO.freshLeaf k _ _, hO.freshHead k _ _⟩ fun _ h => h.elim
    refine ckg_bind (hbound fun u h => h) fun bd ⟨⟨s, T, hbd⟩, hhd⟩ => ?_
    subst hbd
    refine (hLL D p A _ fs ms _ pol hms' (noCall_replaceT hO.toHyp (by simp [argsOf]) hhd
      (hO.noCall_uconst s T) 1000 hb) ?_).weakenK (fun _ h => h) fun u hu => Der.of hu
    exact hO.lf_replaceT ((kit_letsCallFree hO.toHyp hO.guardLets hO.fnShaped).markA m x v hv) ⟨s, T, rfl⟩
      ⟨fun h => h hhd, by simp [argsOf], by simp [bodiesOf]⟩ hlb

end

section
variable {o : Ops} (hO : CallHyp o)
include hO

/-- **The run invariant of `rec` at the step.** -/
theorem lv_rec {n : Nat} (hL : Lv o n) (hLL : LvL o n) (hAR : ArgRunS o n) (D : MA) (p : SmtTerm) (A K : SmtTerm → Prop)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) (he : Der o D p A K e) (hne : LF o e) :
    CKg o D p A K (rec o (n + 1) p fs e pol) (fun _ => True) (fun x u => u = x) := by
  have hself : CKg o D p A K (G.outside e >>= fun _ => pure e) (fun _ => True) (fun x u => u = x) :=
    ckg_bind (ckg_outside e) fun _ _ => ckg_pure trivial fun u hu => hu ▸ he.weaken (fun _ h => h) fun _ h => .inl h
  -- a child run of `c` under the blocker `h` below `p`, whose result a clause under `h` gives
  have hchild : ∀ {A' K' : SmtTerm → Prop} {h c : SmtTerm} {F : SmtTerm → SmtTerm} {t : Tag} {β : Type} {k : G β}
      {Q' : β → Prop} {R' : β → SmtTerm → Prop} (pl : Option Bool), (∀ g, A g → A' g) → (∀ u, K u → K' u) → A' h →
      Der o D p A K c → LF o c → (∀ a, Der o D h (fun _ => False) (fun u => u = c ∨ u = a) (F a)) →
      CKg o D p A' K' k Q' R' →
      CKg o D p A' K' (rec o n h fs c pl >>= fun a => G.guarded h (F a) t >>= fun _ => k) Q' R' :=
    by
      intro A' K' h c F t β k Q' R' pl hA' hK' hh hdc hnc hF hk
      exact CKg.guardChild (hL.1 D h (fun _ => False) (· = c) fs c pl (Der.of rfl) hnc) hF (.inr hh) (fun _ _ _ _ _ h => h.elim)
        (fun c' ha hd hs u hu => hu ▸
          ((hdc c' (fun g hg => ha g (hA' g hg)) fun u hu => hs u (hK' u hu)).desc hd)) hk
  unfold rec
  split
  · exact hself
  rename_i hs
  rw [Bool.not_eq_true] at hs
  cases hab : assumeOf e with
  | some cb =>
    obtain ⟨c, b⟩ := cb
    obtain ⟨hsc, hsb⟩ := assumeOf_closed (argClosed_subT e) hab (.refl e)
    obtain ⟨hnc, hnb⟩ := hne.assumeOf hab
    have hdc := der_sub he hsc
    have hdb := der_sub he hsb
    have hb : ∀ {A' K' : SmtTerm → Prop}, (∀ g, A g → A' g) → (∀ u, K u → K' u) →
        CKg o D p A' K' (rec o n p fs b pol) (fun _ => True) (fun x u => u = x) := fun hA' hK' =>
      hL.1 D p _ _ fs b pol (hdb.weaken hA' hK') hnb
    simp only
    split
    · exact hself
    split
    · refine ckg_bind (ckg_fresh hO _ _) fun f ⟨kf, hf⟩ => ?_
      subst hf
      refine ckg_bind (ckg_guardedHidden rfl) fun _ _ => ckg_bind (ckg_meaning _ _) fun _ _ =>
        ckg_bind (ckg_noteFailure _) fun _ _ => ckg_bind (ckg_defn _ _) fun _ _ => ?_
      refine ckg_bind (ckg_fresh_blk hO) fun h hh => ?_
      refine ckg_define_bind hh (.inl rfl) (hO.der_not (hO.der_fresh _ _ _)) ?_
      exact hchild _ (fun _ h => .inl h) (fun _ h => by simp only [h, true_or]) (.inr rfl) hdc hnc
        (fun a => Der.of (.inr rfl)) (hb (fun _ h => .inl h) fun _ h => by simp only [h, true_or])
    split
    · refine ckg_bind (hL.1 D p A K fs c _ hdc hnc) fun c' _ => ?_
      exact ckg_bind (hO.ckg_failure _ (.inl rfl) (Der.of (.inr rfl))) fun _ _ =>
        hb (fun _ h => h) fun _ h => .inl (.inl h)
    · refine ckg_bind (ckg_fresh hO _ _) fun f ⟨kf, hf⟩ => ?_
      subst hf
      refine ckg_bind (ckg_guardedHidden rfl) fun _ _ => ckg_bind (ckg_meaning _ _) fun _ _ =>
        ckg_bind (ckg_noteFailure _) fun _ _ => ckg_bind (ckg_defn _ _) fun _ _ => ?_
      refine ckg_bind (ckg_fresh_blk hO) fun h hh => ?_
      refine ckg_bind (ckg_fresh_blk hO) fun fl hfl => ?_
      refine ckg_define_bind hh (.inl rfl) (hO.der_not (hO.der_fresh _ _ _)) ?_
      refine ckg_define_bind hfl (.inl rfl) (hO.der_fresh _ _ _) ?_
      exact hchild _ (fun _ h => .inl (.inl h)) (fun _ h => by simp only [h, true_or]) (.inl (.inr rfl)) hdc hnc
        (fun a => Der.of (.inr rfl)) (hchild _ (fun _ h => .inl (.inl h)) (fun _ h => by simp only [h, true_or]) (.inr rfl) hdc hnc
          (fun a => hO.der_not (Der.of (.inr rfl))) (hb (fun _ h => .inl (.inl h)) fun _ h => by simp only [h, true_or]))
  | none =>
  simp only
  cases hl : letOf e with
  | some mb =>
    obtain ⟨marks, b⟩ := mb
    simp only
    have hnc : NoCall o e := LetsCallFree.noCall_of_letOf hl (badLet_iff.mp hne).1
    obtain ⟨hmf, hbf⟩ := free_letOf hl (free_of_noCall hnc)
    obtain ⟨hml, hbl⟩ := free_letOf hl hne
    exact hLL D p A K fs marks b pol (fun m hm => ⟨noCall_of_free (hmf m hm), hml m hm⟩) (noCall_of_free hbf) hbl
  | none =>
  simp only
  have hop : CKg o D p A K (recOp o (fun a => rec o n p fs a none) p fs e) (fun _ => True) (fun x u => u = x) :=
    (hO.ckg_recOp (K := fun t => K t ∨ t = e) hs (fun a ha =>
      ((hL.1 D p A _ fs a none (der_sub (he.weaken (fun _ h => h) fun _ h => .inl h) (subT_arg ha))
        (hne.arg ha)).out).mono (fun _ h => h.2) fun _ _ h => h) (.inr rfl)).weakenK (fun _ h => h) fun t ht => by
      rcases ht with ht | rfl
      · exact Der.of ht
      · exact he
  have hsub : ∀ {a}, a ∈ argsOf e → Der o D p A K a ∧ LF o a := fun ha => ⟨der_sub he (subT_arg ha), hne.arg ha⟩
  have wk : ∀ {A' K' : SmtTerm → Prop} {t}, Der o D p A K t → (∀ g, A g → A' g) → (∀ u, K u → K' u) →
      Der o D p A' K' t := fun h hA hK => h.weaken hA hK
  split
  · rename_i x
    split
    · exact hO.ckg_recForall (fun a pol' hda hna => hL.1 D p A K fs a pol' hda hna) he hne
    obtain ⟨hdx, hnx⟩ := hsub (a := x) (by simp [argsOf])
    exact ckg_bind (hL.1 D p A K fs x _ hdx hnx) fun x' _ => ckg_pure trivial fun u hu => hu ▸ hO.der_not (Der.of (.inr rfl))
  · rename_i l r
    obtain ⟨hdl, hnl⟩ := hsub (a := l) (by simp [argsOf])
    obtain ⟨hdr, hnr⟩ := hsub (a := r) (by simp [argsOf])
    split
    · refine hL.2.2.2.1 D p A K fs _ pol fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hO.der_not hdl, lf_not hnl⟩
      · exact ⟨hdr, hnr⟩
    · refine ckg_bind (hL.1 D p A K fs l none hdl hnl) fun l' _ => ?_
      refine ckg_bind (hL.1 D p A (fun t => K t ∨ t = l') fs r none (wk hdr (fun _ h => h) fun _ h => .inl h) hnr)
        fun r' _ => ?_
      exact ckg_pure trivial fun u hu => hu ▸ hO.der_impliesC 1000 (Der.of (.inl (.inr rfl))) (Der.of (.inr rfl))
  · exact hL.2.1 D p A K fs _ pol fun x hx =>
      ⟨der_sub he (andParts_closed (argClosed_subT _) (.refl _) x hx), lf_andParts hne x hx⟩
  · exact hL.2.2.2.1 D p A K fs _ pol fun x hx =>
      ⟨der_sub he (orParts_closed (argClosed_subT _) (.refl _) x hx), lf_orParts hne x hx⟩
  · rename_i c t el
    obtain ⟨hdc, hnc⟩ := hsub (a := c) (by simp [argsOf])
    obtain ⟨hdt, hnt⟩ := hsub (a := t) (by simp [argsOf])
    obtain ⟨hde, hnel⟩ := hsub (a := el) (by simp [argsOf])
    split
    · exact ckg_pure trivial fun u hu => hu ▸ he
    refine CKr.ck (ckr_bind (ckg_fresh_blk hO) fun b1 hb1 => ckr_bind (ckg_fresh_blk hO) fun b2 _ =>
      ckr_bind (ckg_fresh hO _ _) fun r ⟨kr, hr⟩ => ?_)
    subst hr
    refine ckr_bind (hL.1 D p A _ fs c none (wk hdc (fun _ h => h) fun _ h => by simp only [h, true_or]) hnc)
      fun c' _ => ?_
    refine ckr_define_bind hb1 (.inl rfl) (Der.of (.inr rfl)) ?_
    refine ckr_define_bind (by exact ‹Blk o b2›) (.inl rfl) (hO.der_notC (Der.of (.inr rfl))) ?_
    intro s hrs hq ha hs
    exact ckg_iteTail (Q := fun _ => True) (R := fun x u => u = x) hO hAR (fun p' A' K' fs e pol => hL.1 D p' A' K' fs e pol) hb1 (.inl (.inr rfl)) (.inr rfl)
      (hO.freshLeaf kr _ _) (wk hdt (fun _ h => .inl (.inl h)) fun _ h => by simp only [h, true_or])
      (wk hde (fun _ h => .inl (.inl h)) fun _ h => by simp only [h, true_or]) hnt hnel
      (fun a a' => ckg_bind (ckg_meaning _ _) fun _ _ => ckg_pure trivial fun u hu => by subst hu; exact hO.der_fresh _ _ _)
      s (hrs _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
      (hrs _ (List.mem_append_right _ (List.mem_singleton_self _))) hq ha hs
  · split
    · rename_i a b _ _ _ _ _ heq
      obtain ⟨hda, hna⟩ := hsub (a := a) (by simp [argsOf])
      obtain ⟨hdb, hnb⟩ := hsub (a := b) (by simp [argsOf])
      have hlf : ∀ {x : SmtTerm} {pol' : Option Bool} {A' K' : SmtTerm → Prop}, LF o x →
          CKg o D p A' K' (rec o n p fs x pol') (fun _ => True) (fun x u => u = x) →
          CKg o D p A' K' (rec o n p fs x pol') (fun r => LF o r) (fun x u => u = x) :=
          fun {x pol' A' K'} hx hm s hq ha hs => by
        obtain ⟨h1, -, h3⟩ := hm s hq ha hs
        obtain ⟨h4, -⟩ := rec_adds_letsCallFree hO.toHyp hO.guardLets hO.fnShaped n p fs _ pol' (badLet_iff.mp hx).1
          (badLet_iff.mp hx).2 s
        exact ⟨h1, badLet_iff.mpr h4, h3⟩
      have hleaf : ∀ {f : SmtTerm} {A' K' : SmtTerm → Prop}, argsOf f = [] → bodiesOf f = [] →
          Der o D p A' K' f ∧ LF o f := fun hfa hfb =>
        ⟨fun _ _ _ fi h => by
          cases h with
          | here hc => obtain ⟨_, _, rfl, _⟩ := hO.callApp _ hc; simp [argsOf] at hfa
          | arg ha _ => simp [hfa] at ha
          | body hb _ => simp [hfb] at hb,
          freeX_of_args iteMarks_badLet (fun _ _ _ h => by subst h; simp [argsOf] at hfa) hfb (by simp [hfa])⟩
      have happ : ∀ {f x : SmtTerm} {A' K' : SmtTerm → Prop}, o.call (.Apply f x) = false →
          Der o D p A' K' f → Der o D p A' K' x → Der o D p A' K' (.Apply f x) := fun hc hf hx c ha hs fi h => by
        cases h with
        | here h => rw [hc] at h; cases h
        | arg hm h =>
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact hf c ha hs fi h
          · exact hx c ha hs fi h
        | body hb _ => simp [bodiesOf] at hb
      have hselD : ∀ {re : SmtTerm} {A' K' : SmtTerm → Prop}, Der o D p A' K' re → Der o D p A' K' (o.repSel re) :=
        fun {re A' K'} hd => by
          obtain ⟨f, hf, hfa, hfb, hc⟩ := hO.repSelApp a b heq re
          rw [hf] at hc ⊢
          exact happ hc (hleaf (A' := A') (K' := K') hfa hfb).1 hd
      have hselL : ∀ {re : SmtTerm}, LF o re → LF o (o.repSel re) := fun {re} hl => by
        obtain ⟨f, hf, hfa, hfb, -⟩ := hO.repSelApp a b heq re
        rw [hf]
        exact freeX_apply iteMarks_badLet (hleaf (A' := A) (K' := K) hfa hfb).2 hl
      refine ckg_bind (hlf hna (hL.1 D p A K fs a none hda hna)) fun re1 hl1 => ?_
      refine ckg_bind (hlf hnb (hL.1 D p A _ fs b none (wk hdb (fun _ h => h) fun _ h => .inl h) hnb)) fun re2 hl2 => ?_
      refine ckg_bind (ckg_fresh hO _ _) fun qe _ => ?_
      refine ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq (Der.of (by simp)) (hO.der_eq (Der.of (by simp))
        (Der.of (by simp))))) fun _ _ => ?_
      refine ckg_bind (ckg_meaning _ _) fun _ _ => ?_
      refine ckg_bind (hlf (hselL hl1) (hL.1 D p A _ fs _ none (hselD (Der.of (by simp))) (hselL hl1))) fun r1 hr1 => ?_
      refine ckg_bind (hlf (hselL hl2) (hL.1 D p A _ fs _ none (hselD (Der.of (by simp))) (hselL hl2))) fun r2 hr2 => ?_
      obtain ⟨f, hf, hfa, hfb, hc1, hc2⟩ := hO.eqvApp a b heq r1 r2
      have hle : LF o (o.eqvCall (.eq a b) r1 r2) := by
        rw [hf]
        exact freeX_apply iteMarks_badLet (freeX_apply iteMarks_badLet (hleaf (A' := A) (K' := K) hfa hfb).2 hr1) hr2
      refine ckg_bind (hL.1 D p A _ fs _ _ (by
        rw [hf] at hc2 ⊢
        exact happ hc2 (happ hc1 (hleaf hfa hfb).1 (Der.of (by simp))) (Der.of (by simp))) hle) fun d _ => ?_
      refine ckg_bind (ckg_notePolarized o d _) fun _ _ => ?_
      refine ckg_bind (ckg_guarded (.inl rfl) (hO.der_eq (Der.of (by simp)) (Der.of (by simp)))) fun _ _ => ?_
      exact ckg_bind (ckg_typing _ _ _) fun _ _ => ckg_pure trivial fun u hu => hu ▸ Der.of (by simp)
    · rcases recTail_truth hO.toHyp (fun a => rec o n p fs a none) (fun a q => rec o n p fs a q) p fs _ pol
        with h | h <;> rw [h]
      · exact hop
      · exact hO.ckg_recTruth hop fun u pol' _ hnc hlf => hL.1 D p A _ fs u pol' (fun _ _ _ => cl_of_noCall hnc) hlf

end

/-! ## The merged conditional -/

section
variable {o : Ops} (hO : CallHyp o)
include hO

/-- `rec` gives back a constant. -/
theorem CallHyp.rec_uconst_fst (x : native_String) (T : SmtType) :
    ∀ n p fs pol st, (Gen.rec o n p fs (.UConst x T) pol st).1 = .UConst x T
  | 0, p, fs, pol, st => by
    rw [Gen.rec, floor_fst (o := o), callFree_of_noCall _ (hO.noCall_uconst x T)]; rfl
  | n + 1, p, fs, pol, st => by
    by_cases hs : o.special (.UConst x T) = true
    · unfold Gen.rec; simp only [hs, ↓reduceIte]; rfl
    rw [Bool.not_eq_true] at hs
    rw [rec_op_fst hO.toHyp n p fs _ pol st hs (.inr ⟨rfl, rfl⟩)]
    simp only [mapArgsM, argsOf, List.mapM_nil, bind, StateT.bind, pure, StateT.pure]
    exact withArgsOf_of_nil _ [] rfl


end

/-! ## The shapes of conjunctions and disjunctions of the merged conditional -/

theorem simpler_cons {u st a : SmtTerm} {l : List SmtTerm} (hu : a ≠ u) :
    ∃ l', simpler u st (a :: l) = a :: l' ∧ ∀ z ∈ l', z ∈ l := by
  unfold simpler
  have hau : (a != u) = true := by simpa using hu
  simp only [List.filter_cons, hau, ↓reduceIte]
  have hmem : ∀ {z : SmtTerm} {t : List SmtTerm}, z ∈ (t.filter fun b => !b == a).eraseDups → z ∈ t := by
    intro z t hz
    rw [List.mem_eraseDups] at hz
    exact (List.mem_filter.mp hz).1
  split
  · rename_i i _
    refine ⟨_, by rw [List.take_succ_cons, List.eraseDups_cons], fun z hz => ?_⟩
    exact (List.mem_filter.mp (List.mem_of_mem_take (hmem hz))).1
  · exact ⟨_, List.eraseDups_cons, fun z hz => (List.mem_filter.mp (hmem hz)).1⟩

theorem andParts_foldr : ∀ l : List SmtTerm, andParts (l.foldr .and (.Boolean true)) = l
  | [] => rfl
  | x :: l => by simp only [List.foldr_cons, andParts, andParts_foldr l]

theorem orParts_foldr : ∀ l : List SmtTerm, orParts (l.foldr .or (.Boolean false)) = l
  | [] => rfl
  | x :: l => by simp only [List.foldr_cons, orParts, orParts_foldr l]

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A K : SmtTerm → Prop}

/-- A run under a child `b` of `p`, whose known terms the paths `rows` give, then a run under `p`. -/
theorem ckr_child_bind {rows : List PathRow} {b : SmtTerm} {Kb : SmtTerm → Prop} {α β : Type} {m : G α}
    {f : α → G β} {Q : α → Prop} {R : α → SmtTerm → Prop} {Q' : β → Prop} {R' : β → SmtTerm → Prop}
    (hm : CKg o D b (fun _ => False) Kb m Q R) (hb : A b)
    (hK : ∀ c : Clauses, (∀ y ∈ rows, y ∈ c.paths) → ∀ u, Kb u → Kn o D c b u)
    (hf : ∀ a, CKg o D p A K (f a) Q' R') : CKr o D p A K rows (m >>= f) Q' R' := fun s hrs hq ha hs => by
  rw [run_bind]
  obtain ⟨h1, -, -⟩ := hm s ((ha b hb).trans hq) (fun _ h => h.elim) (hK _ hrs)
  have c1 := h1.lift (ha b hb)
  obtain ⟨h2, hQ, hR⟩ := hf _ (m s).2 (c1.thr hq) (fun g hg => c1.thr (ha g hg)) fun t ht => c1.kn (hs t ht)
  exact ⟨c1.trans h2, hQ, hR⟩

theorem ckr_of_ck {rows : List PathRow} {α : Type} {m : G α} {Q : α → Prop} {R : α → SmtTerm → Prop}
    (h : CKg o D p A K m Q R) : CKr o D p A K rows m Q R := fun s _ hq ha hs => h s hq ha hs

end

section
variable {o : Ops} (hO : CallHyp o)
include hO

/-- **The merged conditional as a conjunction** `andC [ℓ, u]`: the literal `ℓ` has no calls, and the calls of `u`
are known under the guards on the side `v` of the conditional on `b1`, which the paths whose condition is what
`rec` makes of a conjunction of `ℓ` and more are on. -/
theorem CallHyp.ckg_andShape {n : Nat} (hLs : ∀ m, m < n → Lv o m) (hLn : Lv o n) {D : MA} {ℓ u : SmtTerm}
    {v : Bool} (hlc : NoCall o ℓ) (hln : LF o ℓ) (hlf : andFlat ℓ = [ℓ]) (hlT : ℓ ≠ .Boolean true)
    (hun : LF o u) (hku : ∀ c g, Side o c g D.b1 v → Kn o D c g u)
    (hS : ∀ (c : Clauses) b p x (t : Tag) g gs, (b, p, x, t) ∈ c.paths → Out o (andC gs) x → Sites.AndRun gs x → ℓ ∈ gs →
      Sites.Through c b g → Side o c g D.b1 v) :
    CKg o D D.q (fun _ => False) (fun _ => False) (Gen.rec o n D.q [] (andC [ℓ, u]) none) (fun _ => True)
      (fun x y => y = x) := by
  have hZ : ∀ z ∈ ℓ :: andFlat u, LF o z ∧ ∀ c g, Side o c g D.b1 v → Kn o D c g z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hln, fun _ _ _ => cl_of_noCall hlc⟩
    unfold andFlat at hz
    split at hz
    · exact ⟨lf_andParts hun z hz, fun c g h fi hfi => hku c g h fi (callIn_of_andParts hz hfi)⟩
    · rw [List.mem_singleton] at hz; subst hz; exact ⟨hun, hku⟩
  have hfl : [ℓ, u].flatMap andFlat = ℓ :: andFlat u := by simp [hlf]
  obtain ⟨xs', hxs, hxs'⟩ := simpler_cons (st := .Boolean false) (l := andFlat u) hlT
  have hX : ∀ z ∈ ℓ :: xs', LF o z ∧ ∀ c g, Side o c g D.b1 v → Kn o D c g z := fun z hz =>
    hZ z (by rcases List.mem_cons.mp hz with rfl | hz; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hxs' z hz))
  have hdn : ∀ {p : SmtTerm} {A K : SmtTerm → Prop} {t : SmtTerm}, NoCall o t → Der o D p A K t :=
    fun h _ _ _ => cl_of_noCall h
  -- the groups: all operands, the first group starts with `ℓ` and has no calls
  have hsimple : ∀ {fs : List SmtTerm} {x : SmtTerm}, isSimple o fs x = true → NoCall o x :=
    fun h => noCall_of_free (free_of_isSimple h)
  rw [andC_eq, hfl, hxs]
  cases xs' with
  | nil => exact hLn.1 D D.q _ _ [] ℓ none (hdn hlc) hln
  | cons y ys =>
  simp only
  cases n with
  | zero => rw [Gen.rec]; exact hO.ckg_floorN _ _
  | succ m =>
  have hA : andOf (ℓ :: y :: ys) = .and ℓ ((y :: ys).foldr .and (.Boolean true)) := rfl
  rw [hA]
  unfold Gen.rec
  simp only [hO.specialAnd, Bool.false_eq_true, ↓reduceIte, show assumeOf (.and ℓ ((y :: ys).foldr .and (.Boolean true)))
    = none from rfl, show letOf (.and ℓ ((y :: ys).foldr .and (.Boolean true))) = none from rfl]
  rw [show andParts (.and ℓ ((y :: ys).foldr .and (.Boolean true))) = ℓ :: y :: ys from by
    simp only [andParts, andParts_foldr]]
  cases m with
  | zero => rw [recAnd]; exact hO.ckg_floorN _ _
  | succ m' =>
  rw [recAnd]
  have hfl' := simpleGroups_flatten o [] (ℓ :: y :: ys) conjunctsF
  have hsh := simpleGroups_shape o [] (ℓ :: y :: ys) conjunctsF
  have hmem : ∀ G ∈ simpleGroups o [] (ℓ :: y :: ys) conjunctsF, ∀ e ∈ G, e ∈ ℓ :: y :: ys :=
    fun G hG e he => mem_simpleGroups hG he
  have hnG : ∀ G ∈ simpleGroups o [] (ℓ :: y :: ys) conjunctsF, LF o (andC G) := fun G hG =>
    lf_andC fun e he => (hX e (hmem G hG e he)).1
  split
  · rename_i g heq
    -- one group: all of the operands, which are simple
    cases hsg : simpleGroups o [] (ℓ :: y :: ys) conjunctsF with
    | nil => rw [hsg] at heq; simp at heq
    | cons G Gs =>
    rw [hsg] at heq hfl' hsh
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hfl'
    subst hfl'
    rcases (hsh _ List.mem_cons_self).2 with ⟨q, hq⟩ | hall
    · simp at hq
    · exact ckg_pure trivial fun t ht => ht ▸ hdn fun fi hfi => by
        obtain ⟨e, he, hfe⟩ := hO.callIn_andC hfi
        obtain ⟨f, hf⟩ := hall e he
        exact hsimple hf fi hfe
  rename_i hne1
  refine ckg_bind (ckg_fresh hO _ _) fun r ⟨kr, hr⟩ => ?_
  subst hr
  refine ckg_bind (Q := fun _ => True) (R := fun _ _ => False) ?_ fun _ _ => ckg_bind (ckg_meaning _ _) fun _ _ =>
    ckg_pure trivial fun t ht => by subst ht; exact hO.der_fresh _ _ _
  cases hsg : simpleGroups o [] (ℓ :: y :: ys) conjunctsF with
  | nil => rw [hsg] at hfl'; simp at hfl'
  | cons G0 Gs =>
  rw [hsg] at hfl' hsh hmem hnG
  have hG0 : G0 ≠ [] := (hsh G0 List.mem_cons_self).1
  obtain ⟨g0, G0', rfl⟩ := List.exists_cons_of_ne_nil hG0
  simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl'
  obtain ⟨rfl, -⟩ := hfl'
  have hc0 : NoCall o (andC (g0 :: G0')) := by
    rcases (hsh _ List.mem_cons_self).2 with ⟨q, hq⟩ | hall
    · simp only [List.cons.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
      intro fi hfi
      obtain ⟨e, he, hfe⟩ := hO.callIn_andC hfi
      rw [List.mem_singleton] at he; subst he; exact hlc fi hfe
    · intro fi hfi
      obtain ⟨e, he, hfe⟩ := hO.callIn_andC hfi
      obtain ⟨f, hf⟩ := hall e he
      exact hsimple hf fi hfe
  cases Gs with
  | nil => exact (hne1 _ (by rw [hsg]; rfl)).elim
  | cons G1 Gs' =>
  simp only [List.map_cons]
  cases m' with
  | zero =>
    rw [andChain]
    exact ckg_bind (hO.ckg_floorN _ _) fun v _ => ckg_bind (ckg_guarded (.inl rfl)
      (hO.der_eq (hO.der_fresh _ _ _) (Der.of (.inr rfl)))) fun _ _ => ckg_pure trivial fun _ h => h.elim
  | succ j =>
  have hLj := hLs j (by omega)
  rw [andChain]
  · refine CKr.ck (ckr_bind ((hLj.1 D D.q _ _ [] (andC (g0 :: G0')) _ (hdn hc0)
      (hnG _ List.mem_cons_self)).outP (P := fun x => Sites.Run o (andC (g0 :: G0')) x ∧ Sites.AndRun (g0 :: G0') x)
        (fun st => ⟨⟨_, _, _, _, st, rfl⟩, Sites.andRun_first hO.toHyp hsg _ _ _ st⟩))
      fun x' ⟨_, hrun, harun⟩ => ckr_bind (ckg_fresh_blk hO) fun b hb => ?_)
    have hout : Out o (andC (g0 :: G0')) x' := by
      obtain ⟨n', p', fs', pol', st', h⟩ := hrun
      exact ⟨n', p', fs', pol', st', .inl hc0, h⟩
    refine ckr_define_bind hb (.inl rfl) (Der.of (.inl (.inr rfl))) ?_
    refine ckr_bind (ckg_guarded (.inl rfl) (hO.der_impliesC 1000 (hO.der_notC (Der.of (.inr rfl)))
      (hO.der_notC (hO.der_fresh _ _ _)))) fun _ _ => ?_
    refine ckr_child_bind (hLj.2.2.1 D b (fun _ => False) (· ∈ andC G1 :: Gs'.map andC) _ _ _ none
      (hO.freshLeaf kr _ _) fun z hz => ⟨Der.of hz, ?_⟩) (.inr rfl) (fun c hrs z hz => ?_)
      fun _ => ckg_pure trivial fun _ h => h.elim
    · simp only [List.mem_cons, List.mem_map] at hz
      rcases hz with rfl | ⟨G, hG, rfl⟩
      · exact hnG G1 (by simp)
      · exact hnG G (by simp [hG])
    · have hrow := hrs _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hside := hS c b D.q x' _ b _ hrow hout harun List.mem_cons_self .here
      have hG : ∃ G, (G = G1 ∨ G ∈ Gs') ∧ z = andC G := by
        simp only [List.mem_cons, List.mem_map] at hz
        rcases hz with rfl | ⟨G, hG, rfl⟩
        · exact ⟨G1, .inl rfl, rfl⟩
        · exact ⟨G, .inr hG, rfl⟩
      obtain ⟨G, hG, rfl⟩ := hG
      exact hO.cl_andC fun e he => (hX e (hmem G (by rcases hG with rfl | hG <;> simp [*]) e he)).2 c b hside
  · exact fun h => nomatch h


/-- **The merged conditional as a disjunction** `orC [ℓ, u]`: the literal `ℓ` has no calls, and the calls of `u`
are known under the guards on the side `v` of the conditional on `b1`, which the paths whose condition is what
`rec` makes of a disjunction of `ℓ` and more are on. -/
theorem CallHyp.ckg_orShape {n : Nat} (hLs : ∀ m, m < n → Lv o m) (hLn : Lv o n) {D : MA} {ℓ u : SmtTerm}
    {v : Bool} (hlc : NoCall o ℓ) (hln : LF o ℓ) (hlf : orFlat ℓ = [ℓ]) (hlF : ℓ ≠ .Boolean false)
    (hun : LF o u) (hku : ∀ c g, Side o c g D.b1 v → Kn o D c g u)
    (hS : ∀ (c : Clauses) b p x (t : Tag) g gs, (b, p, notC x, t) ∈ c.paths → Out o (orC gs) x → Sites.OrRun gs x → ℓ ∈ gs →
      Sites.Through c b g → Side o c g D.b1 v) :
    CKg o D D.q (fun _ => False) (fun _ => False) (Gen.rec o n D.q [] (orC [ℓ, u]) none) (fun _ => True)
      (fun x y => y = x) := by
  have hZ : ∀ z ∈ ℓ :: orFlat u, LF o z ∧ ∀ c g, Side o c g D.b1 v → Kn o D c g z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hln, fun _ _ _ => cl_of_noCall hlc⟩
    unfold orFlat at hz
    split at hz
    · exact ⟨lf_orParts hun z hz, fun c g h fi hfi => hku c g h fi (callIn_of_orParts hz hfi)⟩
    · rw [List.mem_singleton] at hz; subst hz; exact ⟨hun, hku⟩
  have hfl : [ℓ, u].flatMap orFlat = ℓ :: orFlat u := by simp [hlf]
  obtain ⟨xs', hxs, hxs'⟩ := simpler_cons (st := .Boolean true) (l := orFlat u) hlF
  have hX : ∀ z ∈ ℓ :: xs', LF o z ∧ ∀ c g, Side o c g D.b1 v → Kn o D c g z := fun z hz =>
    hZ z (by rcases List.mem_cons.mp hz with rfl | hz; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hxs' z hz))
  have hdn : ∀ {p : SmtTerm} {A K : SmtTerm → Prop} {t : SmtTerm}, NoCall o t → Der o D p A K t :=
    fun h _ _ _ => cl_of_noCall h
  -- the groups: all operands, the first group starts with `ℓ` and has no calls
  have hsimple : ∀ {fs : List SmtTerm} {x : SmtTerm}, isSimple o fs x = true → NoCall o x :=
    fun h => noCall_of_free (free_of_isSimple h)
  rw [orC_eq, hfl, hxs]
  cases xs' with
  | nil => exact hLn.1 D D.q _ _ [] ℓ none (hdn hlc) hln
  | cons y ys =>
  simp only
  cases n with
  | zero => rw [Gen.rec]; exact hO.ckg_floorN _ _
  | succ m =>
  have hA : orOf (ℓ :: y :: ys) = .or ℓ ((y :: ys).foldr .or (.Boolean false)) := rfl
  rw [hA]
  unfold Gen.rec
  simp only [hO.specialOr, Bool.false_eq_true, ↓reduceIte, show assumeOf (.or ℓ ((y :: ys).foldr .or (.Boolean false)))
    = none from rfl, show letOf (.or ℓ ((y :: ys).foldr .or (.Boolean false))) = none from rfl]
  rw [show orParts (.or ℓ ((y :: ys).foldr .or (.Boolean false))) = ℓ :: y :: ys from by
    simp only [orParts, orParts_foldr]]
  cases m with
  | zero => rw [recOr]; exact hO.ckg_floorN _ _
  | succ m' =>
  rw [recOr]
  have hfl' := simpleGroups_flatten o [] (ℓ :: y :: ys) negatedF
  have hsh := simpleGroups_shape o [] (ℓ :: y :: ys) negatedF
  have hmem : ∀ G ∈ simpleGroups o [] (ℓ :: y :: ys) negatedF, ∀ e ∈ G, e ∈ ℓ :: y :: ys :=
    fun G hG e he => mem_simpleGroups hG he
  have hnG : ∀ G ∈ simpleGroups o [] (ℓ :: y :: ys) negatedF, LF o (orC G) := fun G hG =>
    lf_orC fun e he => (hX e (hmem G hG e he)).1
  split
  · rename_i g heq
    -- one group: all of the operands, which are simple
    cases hsg : simpleGroups o [] (ℓ :: y :: ys) negatedF with
    | nil => rw [hsg] at heq; simp at heq
    | cons G Gs =>
    rw [hsg] at heq hfl' hsh
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hfl'
    subst hfl'
    rcases (hsh _ List.mem_cons_self).2 with ⟨q, hq⟩ | hall
    · simp at hq
    · exact ckg_pure trivial fun t ht => ht ▸ hdn fun fi hfi => by
        obtain ⟨e, he, hfe⟩ := hO.callIn_orC hfi
        obtain ⟨f, hf⟩ := hall e he
        exact hsimple hf fi hfe
  rename_i hne1
  refine ckg_bind (ckg_fresh hO _ _) fun r ⟨kr, hr⟩ => ?_
  subst hr
  refine ckg_bind (Q := fun _ => True) (R := fun _ _ => False) ?_ fun _ _ => ckg_bind (ckg_meaning _ _) fun _ _ =>
    ckg_pure trivial fun t ht => by subst ht; exact hO.der_fresh _ _ _
  cases hsg : simpleGroups o [] (ℓ :: y :: ys) negatedF with
  | nil => rw [hsg] at hfl'; simp at hfl'
  | cons G0 Gs =>
  rw [hsg] at hfl' hsh hmem hnG
  have hG0 : G0 ≠ [] := (hsh G0 List.mem_cons_self).1
  obtain ⟨g0, G0', rfl⟩ := List.exists_cons_of_ne_nil hG0
  simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hfl'
  obtain ⟨rfl, -⟩ := hfl'
  have hc0 : NoCall o (orC (g0 :: G0')) := by
    rcases (hsh _ List.mem_cons_self).2 with ⟨q, hq⟩ | hall
    · simp only [List.cons.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
      intro fi hfi
      obtain ⟨e, he, hfe⟩ := hO.callIn_orC hfi
      rw [List.mem_singleton] at he; subst he; exact hlc fi hfe
    · intro fi hfi
      obtain ⟨e, he, hfe⟩ := hO.callIn_orC hfi
      obtain ⟨f, hf⟩ := hall e he
      exact hsimple hf fi hfe
  cases Gs with
  | nil => exact (hne1 _ (by rw [hsg]; rfl)).elim
  | cons G1 Gs' =>
  simp only [List.map_cons]
  cases m' with
  | zero =>
    rw [orChain]
    exact ckg_bind (hO.ckg_floorN _ _) fun v _ => ckg_bind (ckg_guarded (.inl rfl)
      (hO.der_eq (hO.der_fresh _ _ _) (Der.of (.inr rfl)))) fun _ _ => ckg_pure trivial fun _ h => h.elim
  | succ j =>
  have hLj := hLs j (by omega)
  rw [orChain]
  · refine CKr.ck (ckr_bind ((hLj.1 D D.q _ _ [] (orC (g0 :: G0')) _ (hdn hc0)
      (hnG _ List.mem_cons_self)).outP (P := fun x => Sites.Run o (orC (g0 :: G0')) x ∧ Sites.OrRun (g0 :: G0') x)
        (fun st => ⟨⟨_, _, _, _, st, rfl⟩, Sites.orRun_first hO.toHyp hsg _ _ _ st⟩))
      fun x' ⟨_, hrun, harun⟩ => ckr_bind (ckg_fresh_blk hO) fun b hb => ?_)
    have hout : Out o (orC (g0 :: G0')) x' := by
      obtain ⟨n', p', fs', pol', st', h⟩ := hrun
      exact ⟨n', p', fs', pol', st', .inl hc0, h⟩
    refine ckr_define_bind hb (.inl rfl) (hO.der_notC (Der.of (.inl (.inr rfl)))) ?_
    refine ckr_bind (ckg_guarded (.inl rfl) (hO.der_impliesC 1000 (hO.der_notC (Der.of (.inr rfl)))
      (hO.der_fresh _ _ _))) fun _ _ => ?_
    refine ckr_child_bind (hLj.2.2.2.2 D b (fun _ => False) (· ∈ orC G1 :: Gs'.map orC) _ _ _ none
      (hO.freshLeaf kr _ _) fun z hz => ⟨Der.of hz, ?_⟩) (.inr rfl) (fun c hrs z hz => ?_)
      fun _ => ckg_pure trivial fun _ h => h.elim
    · simp only [List.mem_cons, List.mem_map] at hz
      rcases hz with rfl | ⟨G, hG, rfl⟩
      · exact hnG G1 (by simp)
      · exact hnG G (by simp [hG])
    · have hrow := hrs _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hside := hS c b D.q x' _ b _ hrow hout harun List.mem_cons_self .here
      have hG : ∃ G, (G = G1 ∨ G ∈ Gs') ∧ z = orC G := by
        simp only [List.mem_cons, List.mem_map] at hz
        rcases hz with rfl | ⟨G, hG, rfl⟩
        · exact ⟨G1, .inl rfl, rfl⟩
        · exact ⟨G, .inr hG, rfl⟩
      obtain ⟨G, hG, rfl⟩ := hG
      exact hO.cl_orC fun e he => (hX e (hmem G (by rcases hG with rfl | hG <;> simp [*]) e he)).2 c b hside
  · exact fun h => nomatch h

end


section
variable {o : Ops} (hO : CallHyp o)
include hO

/-- **The merged conditional at the fuel `n`**, from the run invariant at `n` and, at the step, at the fuel below. -/
theorem CallHyp.argRunS_of {n : Nat} (hL : Lv o n) (hLs : ∀ m, m < n → Lv o m ∧ ArgRunS o m) :
    ArgRunS o n := by
  intro D s hb1 hnt hne
  suffices h : CKg o D D.q (fun _ => False) (fun _ => False) (Gen.rec o n D.q [] (ifC D.b1 D.ta D.ea) none)
      (fun _ => True) (fun x u => u = x) by
    obtain ⟨h1, -, h3⟩ := h s .here (fun _ h => h.elim) fun _ h => h.elim
    exact ⟨h1, h3 _ rfl⟩
  obtain ⟨k, hk⟩ := hb1
  obtain ⟨x, T, hx⟩ := hO.freshLeaf k "b" .Bool
  have hb : D.b1 = .UConst x T := hk.trans hx
  have hdb : ∀ {p : SmtTerm} {A K : SmtTerm → Prop}, Der o D p A K D.b1 := by rw [hb]; exact hO.der_uconst x T
  have hnb : LF o D.b1 := by rw [hb]; exact lf_uconst x T
  have hncb : NoCall o D.b1 := by rw [hb]; exact hO.noCall_uconst x T
  have hnot : notC D.b1 = .not D.b1 := by rw [hb]; rfl
  have hncn : NoCall o (notC D.b1) := fun fi hfi =>
    (hO.cl_notC (P := fun _ => False) (fun f h => (hncb f h).elim) fi hfi).elim
  unfold ifC
  split
  · rename_i heq
    exact hL.1 D D.q _ _ [] D.ta none (fun c _ _ fi hfi => .taken (fun _ => .refl) (.inl ⟨hfi, .inl heq⟩)) hnt
  split
  · exact hL.1 D D.q _ _ [] _ none hdb hnb
  · exact hL.1 D D.q _ _ [] _ none (hO.der_notC hdb) (hO.lf_notC hnb)
  · -- `orC [b1, ea]`
    exact hO.ckg_orShape (fun m hm => (hLs m hm).1) hL hncb hnb (by rw [hb]; rfl) (by rw [hb]; exact nofun) hne
      (fun c g h fi hfi => .taken (fun _ => .refl) (.inr ⟨hfi, .inr h⟩))
      fun c b p x t g gs hr ho hrun hm ht => .lit hr (.orG ho hrun) (List.mem_flatMap.mpr ⟨_, hm, by simp [orLits]⟩) ht
  · -- `orC [notC b1, ta]`
    exact hO.ckg_orShape (fun m hm => (hLs m hm).1) hL hncn (hO.lf_notC hnb) (by rw [hnot]; rfl)
      (by rw [hnot]; exact nofun) hnt (fun c g h fi hfi => .taken (fun _ => .refl) (.inl ⟨hfi, .inr h⟩))
      fun c b p x t g gs hr ho hrun hm ht => .lit hr (.orG ho hrun) (List.mem_flatMap.mpr ⟨_, hm, by rw [hnot]; simp [orLits]⟩) ht
  · -- `andC [notC b1, ea]`
    exact hO.ckg_andShape (fun m hm => (hLs m hm).1) hL hncn (hO.lf_notC hnb) (by rw [hnot]; rfl)
      (by rw [hnot]; exact nofun) hne (fun c g h fi hfi => .taken (fun _ => .refl) (.inr ⟨hfi, .inr h⟩))
      fun c b p x t g gs hr ho hrun hm ht => .litn (v := true) hr (.andG ho hrun) (List.mem_map.mpr ⟨_, hm, rfl⟩) ht
  · -- `andC [b1, ta]`
    exact hO.ckg_andShape (fun m hm => (hLs m hm).1) hL hncb hnb (by rw [hb]; rfl) (by rw [hb]; exact nofun) hnt
      (fun c g h fi hfi => .taken (fun _ => .refl) (.inl ⟨hfi, .inr h⟩))
      fun c b p x t g gs hr ho hrun hm ht => .lit hr (.andG ho hrun) (List.mem_map.mpr ⟨_, hm, rfl⟩) ht
  have hT : D.b1 ≠ .Boolean true := by rw [hb]; exact nofun
  have hF : D.b1 ≠ .Boolean false := by rw [hb]; exact nofun
  simp only [hT, hF, ↓reduceIte]
  cases n with
  | zero => rw [Gen.rec]; exact hO.ckg_floorN _ _
  | succ m =>
  obtain ⟨hLm', hAm⟩ := hLs m (by omega)
  have ha0 : assumeOf (.ite D.b1 D.ta D.ea) = none := by rw [hb]; rfl
  have hl0 : letOf (.ite D.b1 D.ta D.ea) = none := by rw [hb]; rfl
  unfold Gen.rec
  simp only [hO.specialIte, Bool.false_eq_true, ↓reduceIte, ha0, hl0]
  split
  · rename_i hsim
    exact ckg_pure trivial fun u hu => hu ▸ fun _ _ _ => cl_of_noCall (noCall_of_free (free_of_isSimple hsim))
  refine CKr.ck (ckr_bind (ckg_fresh_blk hO) fun b1 hb1 => ckr_bind (ckg_fresh_blk hO) fun b2 _ =>
    ckr_bind (ckg_fresh hO _ _) fun r ⟨kr, hr⟩ => ?_)
  subst hr
  refine ckr_bind ((hLm'.1 D D.q _ _ [] D.b1 none hdb hnb).out) fun c' ⟨_, hc'⟩ => ?_
  have hcb : c' = D.b1 := by
    obtain ⟨n', p', fs', pol', st', h⟩ := hc'
    rw [← h, hb, hO.rec_uconst_fst]
  subst hcb
  refine ckr_define_bind hb1 (.inl rfl) hdb ?_
  refine ckr_define_bind (by exact ‹Blk o b2›) (.inl rfl) (hO.der_notC hdb) ?_
  intro s hrs hq ha hs
  exact ckg_iteTailK (Q := fun _ => True) (R := fun x u => u = x) hO hAm
    (fun p' A' K' fs e pol => hLm'.1 D p' A' K' fs e pol) hb1 (.inl (.inr rfl)) (.inr rfl) (hO.freshLeaf kr _ _)
    (fun c _ _ hr1 _ fi hfi => .taken (fun _ => .refl) (.inl ⟨hfi, .inr (.pos (.cond hr1))⟩))
    (fun c _ _ _ hr2 fi hfi => .taken (fun _ => .refl) (.inr ⟨hfi, .inr (.negc hr2 .here)⟩)) hnt hne
    (fun a a' => ckg_bind (ckg_meaning _ _) fun _ _ => ckg_pure trivial fun u hu => by subst hu; exact hO.der_fresh _ _ _)
    s (hrs _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
    (hrs _ (List.mem_append_right _ (List.mem_singleton_self _))) hq ha hs

end

/-! ## `ArgRun` of `rec`, at every fuel -/

theorem mem_drop_of_prefix {α : Type} {l l' : List α} {x : α} (h : l <+: l') (hx : x ∈ l') (hn : x ∉ l) :
    x ∈ l'.drop l.length := by
  obtain ⟨t, rfl⟩ := h
  rw [List.drop_left]
  rcases List.mem_append.mp hx with h | h
  · exact (hn h).elim
  · exact h

/-- **What `rec` gives on a merged argument** (`ArgRun`, where the let forms of the arguments `ta` and `ea` of the
calls of the branches have no calls, and the values of their lets are `Bare`: `LF`). -/
def ArgRunNL (o : Ops) (r : SmtTerm → SmtTerm → G SmtTerm) : Prop :=
  ∀ (q b1 ta ea : SmtTerm) (s : St), Blk o b1 → LF o ta → LF o ea →
    let s' := (r q (ifC b1 ta ea) s).2
    CSub s.clauses s'.clauses ∧ (∀ x ∈ s.clauses.guarded, x ∈ s'.clauses.guarded) ∧
    (∀ x ∈ s'.clauses.guarded, x ∉ s.clauses.guarded → hiddenTag x.2.2 = false →
      Sites.Through s'.clauses q x.1 ∧ Reruns o s'.clauses q x.1 b1 ta ea x.2.1) ∧
    (∀ y ∈ s'.clauses.paths, y ∉ s.clauses.paths →
      Blk o y.1 ∧ Sites.Through s'.clauses q y.2.1 ∧ Reruns o s'.clauses q y.2.1 b1 ta ea y.2.2.1) ∧
    Reruns o s'.clauses q q b1 ta ea (r q (ifC b1 ta ea) s).1 ∧ Sites.Run o (ifC b1 ta ea) (r q (ifC b1 ta ea) s).1

section
variable {o : Ops} (hO : CallHyp o)
include hO

theorem CallHyp.lv_succ {n : Nat} (hL : Lv o n) (hLL : LvL o n) (hA : ArgRunS o n) : Lv o (n + 1) :=
  ⟨lv_rec hO hL hLL hA, (lv_groups hO hL).1, (lv_chains hO hL).1, (lv_groups hO hL).2, (lv_chains hO hL).2⟩

/-- **The run invariant and the merged conditional at every fuel.** -/
theorem CallHyp.lv_argRunS (hK : ConstHeadless o) : ∀ n, Lv o n ∧ LvL o n ∧ ArgRunS o n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hL : Lv o n ∧ LvL o n := by
      cases n with
      | zero => exact ⟨lv_zero hO, lvL_zero hO⟩
      | succ m =>
        obtain ⟨h1, h2, h3⟩ := ih m (by omega)
        exact ⟨hO.lv_succ h1 h2 h3, lvL_succ hO hK h1 h2⟩
    exact ⟨hL.1, hL.2, hO.argRunS_of hL.1 fun m hm => ⟨(ih m hm).1, (ih m hm).2.2⟩⟩

/-- **`rec` reruns the calls of the branches on a merged argument, at every fuel**: under the hypotheses of the
generator (`Hyp`), with conditionals, disjunctions and conjunctions that aren't special, guards that keep `LF` and
merged calls that are no conjunctions or equations (`CallHyp`), where the constants that `rec` makes of `Bare`
terms are no functions of calls (`ConstHeadless`). -/
theorem CallHyp.argRun (hK : ConstHeadless o) (n : Nat) : ArgRunNL o (fun q a => Gen.rec o n q [] a none) := by
  intro q b1 ta ea s hb hnt hne
  obtain ⟨hcs, hkn⟩ := (hO.lv_argRunS hK n).2.2 ⟨q, b1, ta, ea⟩ s hb hnt hne
  refine ⟨hcs.grow.csub hcs.means, fun x hx => hcs.grow.guarded.subset hx, fun x hx hn hh => ?_,
    fun y hy hn => ?_, hkn, ⟨n, q, [], none, s, rfl⟩⟩
  · obtain ⟨h1, h2⟩ := hcs.cls x (mem_drop_of_prefix hcs.grow.guarded hx hn) hh
    exact ⟨through_of_gen (fun _ h => h) (fun _ h => h) h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := hcs.pth y (mem_drop_of_prefix hcs.grow.paths hy hn)
    exact ⟨h1, through_of_gen (fun _ h => h) (fun _ h => h) h2, h3⟩


/-- **`rec` reruns the calls of the terms that it made, at every fuel** (`RunHyp`), on terms with lets free of
calls: the clauses that it adds and its result rerun what their input does, under guards through its path, and the
result has lets free of calls too. -/
theorem CallHyp.runHyp (hK : ConstHeadless o) (n : Nat) :
    RunHyp o (LF o) (fun q fs u pol => Gen.rec o n q fs u pol) := by
  intro q b1 ta ea fs u pol s hu hr
  obtain ⟨hcs, -, hkn⟩ := (hO.lv_argRunS hK n).1.1 ⟨q, b1, ta, ea⟩ q (fun _ => False) (fun t => t = u) fs u pol
    (Der.of rfl) hu s .here (fun _ h => h.elim) fun t ht => ht ▸ hr
  obtain ⟨h4, -⟩ := rec_adds_letsCallFree hO.toHyp hO.guardLets hO.fnShaped n q fs u pol (badLet_iff.mp hu).1
    (badLet_iff.mp hu).2 s
  refine ⟨hcs.grow.csub hcs.means, fun x hx => hcs.grow.guarded.subset hx, fun x hx hn hh => ?_,
    fun y hy hn => ?_, hkn _ rfl, badLet_iff.mpr h4, hcs.grow.next⟩
  · obtain ⟨h1, h2⟩ := hcs.cls x (mem_drop_of_prefix hcs.grow.guarded hx hn) hh
    exact ⟨through_of_gen (fun _ h => h) (fun _ h => h) h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := hcs.pth y (mem_drop_of_prefix hcs.grow.paths hy hn)
    exact ⟨h1, through_of_gen (fun _ h => h) (fun _ h => h) h2, h3⟩

end

end Inox.Rules.Coverage.Gen
