/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMergeCalls

@[expose] public section

/-!
# The symbols of the generator's steps have levels

The checker reads the clauses of an instance as steps (`RuleAcc.inst`): a clause `(=> g (= c rhs))`
is the step of `c` when the instance made `c` and no earlier clause defines it, and a path
definition `(= b (and g c))` is the step of `b` (a `Define` rule). The invariant that the generator keeps
is in `GeneratorInv`, the merge of calls in `GeneratorMerge`.

**The first-order core of the generator ranks its steps** (`genClauses_ranked`): the step of a
symbol mentions the other symbols that the instance makes only if their meaning is stored first.
So the steps of one instance have an order (`Acyclic`); the symbols that they mention but the
instance doesn't make are those of its start and of its expression.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

/-- **The generator ranks its steps**: on a path whose symbols' meanings are stored, of an expression
that mentions no blocker and no symbol of no stored meaning, what each case gives mentions none
either, and it keeps the steps ranked. -/
def LevelsAt (o : Ops) (X : Ctx) (n : Nat) : Prop :=
    (∀ p fs e pol s, Inv2 X s → Free (Unclosed X s) p → Known X s e →
      OkAt X s.next s (rec o n p fs e pol) (fun s' r => Known X s' r)) ∧
    (∀ p fs ms b pol s, Inv2 X s → Free (Unclosed X s) p → (∀ m ∈ ms, Known X s m) → Known X s b →
      OkAt X s.next s (recLets o n p fs ms b pol) (fun s' r => Known X s' r)) ∧
    (∀ p fs ps pol s, Inv2 X s → Free (Unclosed X s) p → (∀ x ∈ ps, Known X s x) →
      OkAt X s.next s (recAnd o n p fs ps pol) (fun s' r => Known X s' r)) ∧
    (∀ r p fs xs pol s, Inv2 X s → Free (Unclosed X s) p → (∀ x ∈ xs, Known X s x) → Result X s r →
      OkAt X s.next s (andChain o n r p fs xs pol) (fun s' res => Known X s' res ∧ Defined X s' r)) ∧
    (∀ p fs ps pol s, Inv2 X s → Free (Unclosed X s) p → (∀ x ∈ ps, Known X s x) →
      OkAt X s.next s (recOr o n p fs ps pol) (fun s' r => Known X s' r)) ∧
    (∀ r p fs xs pol s, Inv2 X s → Free (Unclosed X s) p → (∀ x ∈ xs, Known X s x) → Result X s r →
      OkAt X s.next s (orChain o n r p fs xs pol) (fun s' res => Known X s' res ∧ Defined X s' r))

/-! ## Runs that grow the state from an earlier one -/

/-- `OkAt` from a state `s0` before `s`: the run of `m` from `s` keeps the invariant, grows the state
from `s0`, and gives what `R` says (`OkAt X k s m R` is `OkFrom X k s s m R`). -/
def OkFrom {α : Type} (X : Ctx) (k : Nat) (s0 s : St) (m : G α) (R : St → α → Prop) : Prop :=
  Inv2 X (m s).2 ∧ Grows X k s0 (m s).2 ∧ R (m s).2 (m s).1

theorem okFrom_self {α : Type} {k : Nat} {s : St} {m : G α} {R : St → α → Prop} :
    OkFrom X k s s m R ↔ OkAt X k s m R := Iff.rfl

theorem okFrom_of_okAt {α : Type} {k : Nat} {s0 s : St} {m : G α} {R : St → α → Prop} (hg : Grows X k s0 s)
    (h : OkAt X k s m R) : OkFrom X k s0 s m R :=
  ⟨h.1, hg.trans h.2.1, h.2.2⟩

theorem okFrom_pure {α : Type} {k : Nat} {s0 s : St} {R : St → α → Prop} {a : α} (hs : Inv2 X s)
    (hg : Grows X k s0 s) (h : R s a) : OkFrom X k s0 s (pure a : G α) R :=
  ⟨hs, hg, h⟩

theorem okFrom_get_bind {α : Type} {k : Nat} {s0 s : St} {f : St → G α} {R : St → α → Prop}
    (h : OkFrom X k s0 s (f s) R) : OkFrom X k s0 s (get >>= f) R := h

/-- `OkFrom` of a bind, from what the run of `m` from `s` gives. -/
theorem okFrom_bind_of {α β : Type} {k : Nat} {s0 s : St} {m : G α} {f : α → G β} {R : St → β → Prop}
    (h : OkFrom X k s0 (m s).2 (f (m s).1) R) : OkFrom X k s0 s (m >>= f) R := h

theorem okFrom_bind {α β : Type} {k : Nat} {s0 s : St} {m : G α} {f : α → G β} {Q : St → α → Prop}
    {R : St → β → Prop} (hm : OkFrom X k s0 s m Q)
    (hf : ∀ s' a, Inv2 X s' → Grows X k s0 s' → Q s' a → OkFrom X k s0 s' (f a) R) :
    OkFrom X k s0 s (m >>= f) R :=
  hf _ _ hm.1 hm.2.1 hm.2.2

/-- `OkFrom` of a bind, of a first step that keeps the invariant. -/
theorem okFrom_bind_okAt {α β : Type} {k k' : Nat} {s0 s : St} {m : G α} {f : α → G β} {Q : St → α → Prop}
    {R : St → β → Prop} (hm : OkAt X k' s m Q)
    (hf : ∀ s' a, Inv2 X s' → Grows X k' s s' → Q s' a → OkFrom X k s0 s' (f a) R) :
    OkFrom X k s0 s (m >>= f) R :=
  hf _ _ hm.1 hm.2.1 hm.2.2

/-- `okFrom_bind_okAt`, with what the first step adds as a run (`RK`) and to the guarded clauses
(`Keeps`), and of a first step that keeps the constructions and the reads of quotients. -/
theorem okFrom_bind_rk {o : Ops} {I D A : SmtTerm → Prop} {L : Nat} {α β : Type} {k k' : Nat} {s0 s : St}
    {m : G α} {f : α → G β} {Q : St → α → Prop} {P P' : α → Prop} {R : St → β → Prop} (hm : OkAt X k' s m Q)
    (hrk : RK o I D L m P) (hL : L ≤ s.next) (hke : Keeps o A m P')
    (hbr : ∀ s, (m s).2.builds = s.builds ∧ (m s).2.reads = s.reads)
    (hf : ∀ s' a, Inv2 X s' → Grows X k' s s' → Q s' a → Run o I D s s' → GGrows o A s s' →
      s'.builds = s.builds ∧ s'.reads = s.reads → OkFrom X k s0 s' (f a) R) :
    OkFrom X k s0 s (m >>= f) R :=
  hf _ _ hm.1 hm.2.1 hm.2.2 (hrk s hL).1 (hke s).1 (hbr s)

/-- A path defines its blocker. -/
theorem define_pathNames (g id cond : SmtTerm) (cs role : String) (s : St) {b : native_String} {T : SmtType}
    (he : id = .UConst b T) : b ∈ (G.define g id cond cs role s).2.clauses.pathNames := by
  unfold G.define
  rw [run_bind, meaning_run]
  have : b ∈ (G.modifyC (fun c => { c with paths := c.paths ++ [(id, g, cond, (cs, role))] }) s).2.clauses.pathNames := by
    rw [modifyC_run]
    simp [Clauses.pathNames, he, nameOf]
  split
  · exact this
  · exact this

/-- `okAt_define`, with the blocker a blocker of a path after. -/
theorem okAt_definePath {k : Nat} {s : St} (hs : Inv2 X s) {g id cond : SmtTerm} {b : native_String} {T : SmtType}
    (cs role : String) (he : id = .UConst b T) (hm : X.made b = true) (hnc : b ∉ s.clauses.closed)
    (hi : ∀ n, X.idx b = some n → n < s.next ∧ k ≤ n) (hB : X.isB id)
    (hg : Free (Unclosed X s) g) (hc : Free (Unclosed X s) cond) :
    OkAt X k s (G.define g id cond cs role)
      (fun s' _ => s'.clauses.closed = s.clauses.closed ++ [b] ∧ b ∈ s'.clauses.pathNames) :=
  let h := okAt_define hs cs role he hm hnc hi hB hg hc
  ⟨h.1, h.2.1, h.2.2, define_pathNames g id cond cs role s he⟩

/-- The blocker of a path, whose meaning is stored, is known. -/
theorem known_pathB {s : St} {d : native_String} {T : SmtType} (hB : X.isB (.UConst d T))
    (hp : d ∈ s.clauses.pathNames) (hc : d ∈ s.clauses.closed) (hh : X.hid d = false) :
    Known X s (.UConst d T) :=
  free_uconst fun h => h.elim (fun h => h.2 ⟨d, T, rfl, hp⟩) fun h => h.elim
    (not_unclosed_uconst fun _ => ⟨hc, hh⟩) fun ⟨_, _, e, _, _, _, hb⟩ => by cases e; exact hb T hB

set_option maxHeartbeats 1000000 in
set_option linter.unusedTactic false in
/-- `ok_levels`, in every context (the merge of calls runs `rec` in contexts of its own). -/
theorem ok_levels_all {o : Ops} : ∀ (n : Nat) (X : Ctx), Good2 o X → LevelsAt o X n
  | 0, X, hG => by
    unfold LevelsAt
    have hL := bad_leaf hG
    refine ⟨fun p fs e pol s hs _ he => ?_, fun p fs ms b pol s hs _ _ hb => ?_, fun p fs ps pol s hs _ hps => ?_,
      fun r p fs xs pol s hs hp hxs hr => ?_, fun p fs ps pol s hs _ hps => ?_, fun r p fs xs pol s hs hp hxs hr => ?_⟩
    · rw [rec]; exact okAt_floor hG hs he _
    · rw [recLets]; exact okAt_floor hG hs hb _
    · rw [recAnd]; exact okAt_floor hG hs (free_andOf (hL s) hps) _
    · rw [andChain]
      have hrs := hr
      obtain ⟨d, T, rfl, hnb, -⟩ := hr
      refine okAt_bind (okAt_floor hG hs (free_andOf (hL s) hxs) _) fun s0 v hs0 g0 hv => ?_
      exact okAt_bind (okAt_guarded hG hs0 _ (free_unclosed_grows g0 hp) (.inr (.inl ⟨d, T, _, rfl, hnb, (hrs.grows g0).notClosed rfl,
        Known.unclosed hv⟩)) (fun _ => .eqC (.of_known hv)) ((hrs.grows g0).heads rfl)) fun s1 _ hs1 g1 hl1 =>
        okAt_pure hs1 ⟨hv.grows g1, fun d' T' e hm => hl1 d' T' _ (by rw [e]) hm⟩
    · rw [recOr]; exact okAt_floor hG hs (free_orOf (hL s) hps) _
    · rw [orChain]
      have hrs := hr
      obtain ⟨d, T, rfl, hnb, -⟩ := hr
      refine okAt_bind (okAt_floor hG hs (free_orOf (hL s) hxs) _) fun s0 v hs0 g0 hv => ?_
      exact okAt_bind (okAt_guarded hG hs0 _ (free_unclosed_grows g0 hp) (.inr (.inl ⟨d, T, _, rfl, hnb, (hrs.grows g0).notClosed rfl,
        Known.unclosed hv⟩)) (fun _ => .eqC (.of_known hv)) ((hrs.grows g0).heads rfl)) fun s1 _ hs1 g1 hl1 =>
        okAt_pure hs1 ⟨hv.grows g1, fun d' T' e hm => hl1 d' T' _ (by rw [e]) hm⟩
  | n + 1, X, hG => by
    unfold LevelsAt
    have hIH : ∀ X', Good2 o X' → LevelsAt o X' n := fun X' hG' => ok_levels_all n X' hG'
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := ok_levels_all n X hG
    have hL := bad_leaf hG
    -- a call of the generator on a later state, whose frame starts at `k`
    have sub : ∀ {α : Type} {k : Nat} {s : St} {m : G α} {Q : St → α → Prop}, OkAt X s.next s m Q → k ≤ s.next →
        OkAt X k s m Q := fun h hk => okAt_weaken h hk
    refine ⟨fun p fs e pol s hs hp he => ?_, fun p fs ms b pol s hs hp hms hb => ?_, fun p fs ps pol s hs hp hps => ?_,
      fun r p fs xs pol s hs hp hxs hr => ?_, fun p fs ps pol s hs hp hps => ?_, fun r p fs xs pol s hs hp hxs hr => ?_⟩
    · unfold rec
      by_cases hsp : o.special e = true
      · simp only [hsp, ↓reduceIte]
        exact okAt_bind (okAt_outside hs e) fun s1 _ hs1 g1 _ => okAt_pure hs1 (he.grows g1)
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        obtain ⟨hc, hb⟩ := free_assumeOf hab he
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]
          exact okAt_bind (okAt_outside hs e) fun s1 _ hs1 g1 _ => okAt_pure hs1 (he.grows g1)
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · refine okAt_freeFail hG hs hp (free_absQ (bad_leaf hG s) (fun e he => (hG.lift _ (bad_leaf hG s) e he).2) true c hc) fun s3 f hs3 g3 hf => ?_
            refine okAt_bind (okAt_fresh hG hs3 "b" .Bool) fun s4 h hs4 g4 ⟨d, fh, nh, ch, eh⟩ => ?_
            refine okAt_bind (okAt_define hs4 _ _ fh.eq fh.made (by rw [ch]; exact fh.notClosed)
              (fun n' hn => by rw [fh.idx] at hn; cases hn; have := g3.next; exact ⟨by omega, by omega⟩)
              (eh ▸ hG.freshB _) (free_unclosed_grows (g3.trans g4) hp)
              (free_not (unclosed_leaf s4) (hf.grows g4).unclosed)) fun s5 _ hs5 g5 h5 => ?_
            have hh : Free (Unclosed X s5) h := by rw [fh.eq]; refine free_closed_uconst fh.vis ?_; rw [h5]; simp
            have g05 := (g3.trans g4).trans g5
            refine okAt_bind (sub (hrec h fs c _ s5 hs5 hh (Known.grows g05 hc)) g05.next) fun s6 c' hs6 g6 hc' => ?_
            refine okAt_bind (okAt_guarded hG hs6 _ (free_unclosed_grows g6 hh) (.inl hc') (fun _ => CallsKnown.of_known hc') (.of_known hs6 hc')) fun s7 _ hs7 g7 _ => ?_
            have g07 := (g05.trans g6).trans g7
            exact sub (hrec p fs b pol s7 hs7 (free_unclosed_grows g07 hp) (Known.grows g07 hb)) g07.next
          · split
            · refine okAt_bind (hrec p fs c _ s hs hp hc) fun s1 c' hs1 g1 hc' => ?_
              refine okAt_bind (okAt_failure hG hs1 g1.next _ (free_unclosed_grows g1 hp) hc') fun s2 _ hs2 g2 _ => ?_
              have g12 := g1.trans g2
              exact sub (hrec p fs b pol s2 hs2 (free_unclosed_grows g12 hp) (Known.grows g12 hb)) g12.next
            · refine okAt_freeFail hG hs hp hc fun s3 f hs3 g3 hf => ?_
              refine okAt_bind (okAt_fresh hG hs3 "b" .Bool) fun s4 h hs4 g4 ⟨d, fh, nh, ch, eh⟩ => ?_
              refine okAt_bind (okAt_fresh hG hs4 "b" .Bool) fun s4' l hs4' g4' ⟨d', fl, nl, cl, el⟩ => ?_
              have g34 := g4.trans g4'
              refine okAt_bind (okAt_define hs4' _ _ fh.eq fh.made (by rw [cl, ch]; exact fh.notClosed)
                (fun n' hn => by rw [fh.idx] at hn; cases hn; have := g3.next; exact ⟨by omega, by omega⟩)
                (eh ▸ hG.freshB _) (free_unclosed_grows (g3.trans g34) hp)
                (free_not (unclosed_leaf s4') (hf.grows g34).unclosed)) fun s5 _ hs5 g5 h5 => ?_
              have hdl : d' ≠ d := fun e => by
                have := fh.idx; rw [← e, fl.idx, nh] at this; have := Option.some.inj this; omega
              refine okAt_bind (okAt_define hs5 _ _ fl.eq fl.made (by
                  rw [h5, cl]; intro hm
                  rcases List.mem_append.mp hm with hm | hm
                  · exact fl.notClosed hm
                  · exact hdl (List.mem_singleton.mp hm))
                (fun n' hn => by rw [fl.idx] at hn; cases hn; have := g3.next; have := g5.next; exact ⟨by omega, by omega⟩)
                (el ▸ hG.freshB _) (free_unclosed_grows ((g3.trans g34).trans g5) hp)
                ((hf.grows (g34.trans g5)).unclosed)) fun s6 _ hs6 g6 h6 => ?_
              have hh : Free (Unclosed X s6) h := by rw [fh.eq]; refine free_closed_uconst fh.vis ?_; rw [h6, h5]; simp
              have hl : Free (Unclosed X s6) l := by rw [fl.eq]; refine free_closed_uconst fl.vis ?_; rw [h6]; simp
              have g06 := ((g3.trans g34).trans g5).trans g6
              refine okAt_bind (sub (hrec h fs c _ s6 hs6 hh (Known.grows g06 hc)) g06.next) fun s7 c' hs7 g7 hc' => ?_
              refine okAt_bind (okAt_guarded hG hs7 _ (free_unclosed_grows g7 hh) (.inl hc') (fun _ => CallsKnown.of_known hc') (.of_known hs7 hc')) fun s8 _ hs8 g8 _ => ?_
              have g08 := (g06.trans g7).trans g8
              refine okAt_bind (sub (hrec l fs c _ s8 hs8 (free_unclosed_grows (g7.trans g8) hl) (Known.grows g08 hc))
                g08.next) fun s9 e' hs9 g9 he' => ?_
              refine okAt_bind (okAt_guarded hG hs9 _ (free_unclosed_grows ((g7.trans g8).trans g9) hl)
                (.inl (free_not (hL s9) he')) (fun _ => CallsKnown.of_known (free_not (hL s9) he')) (.of_known hs9 (free_not (hL s9) he'))) fun s10 _ hs10 g10 _ => ?_
              have g010 := (g08.trans g9).trans g10
              exact sub (hrec p fs b pol s10 hs10 (free_unclosed_grows g010 hp) (Known.grows g010 hb)) g010.next
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        obtain ⟨hms, hb⟩ := free_letOf hl he
        exact hlets p fs marks b pol s hs hp hms hb
      | none =>
      dsimp only
      cases e
      all_goals try dsimp only
      all_goals first
        | exact okAt_recTail hG hs hp he
            (fun a s' hs' g' ha => sub (hrec p fs a none s' hs' (free_unclosed_grows g' hp) ha) g'.next)
            (fun a q s' hs' g' ha => sub (hrec p fs a q s' hs' (free_unclosed_grows g' hp) ha) g'.next)
        | skip
      case eq a b =>
        have ha : Known X s a := he.arg (by simp [argsOf])
        have hb : Known X s b := he.arg (by simp [argsOf])
        cases hq : o.quotEq (.eq a b)
        rotate_left
        · refine okAt_bind (hrec p fs a none s hs hp ha) fun s1 re1 hs1 g1 h1 => ?_
          refine okAt_bind (sub (hrec p fs b none s1 hs1 (free_unclosed_grows g1 hp) (Known.grows g1 hb)) g1.next)
            fun s2 re2 hs2 g2 h2 => ?_
          have g12 := g1.trans g2
          have hre : Known X s2 (.eq re1 re2) := free_eq (bad_leaf hG s2) (Known.grows g2 h1) h2
          refine okAt_defineFresh hG hs2 g12.next (by decide) (free_unclosed_grows g12 hp) hre hre
            fun s3 qe hs3 g3 hqe => ?_
          have g13 := g12.trans g3
          refine okAt_bind (sub (hrec p fs _ none s3 hs3 (free_unclosed_grows g13 hp)
            (hG.repSel _ (bad_leaf hG s3) _ (Known.grows (g2.trans g3) h1))) g13.next) fun s4 r1 hs4 g4 hr1 => ?_
          have g14 := g13.trans g4
          refine okAt_bind (sub (hrec p fs _ none s4 hs4 (free_unclosed_grows g14 hp)
            (hG.repSel _ (bad_leaf hG s4) _ (Known.grows (g3.trans g4) h2))) g14.next) fun s5 r2 hs5 g5 hr2 => ?_
          have g15 := g14.trans g5
          refine okAt_bind (sub (hrec p fs _ _ s5 hs5 (free_unclosed_grows g15 hp)
            (hG.eqv _ (bad_leaf hG s5) _ _ _ (Known.grows g15 he) (Known.grows g5 hr1) hr2)) g15.next)
            fun s6' d hs6' g6' hd' => ?_
          refine okAt_bind (okAt_notePolarized hs6' _ _ _) fun s6 _ hs6 g6'' _ => ?_
          have g6 := g6'.trans g6''
          have hd := Known.grows g6'' hd'
          have g16 := g15.trans g6
          have g36 := (g4.trans g5).trans g6
          exact okAt_bind (okAt_guarded hG hs6 _ (free_unclosed_grows g16 hp)
            (.inl (free_eq (bad_leaf hG s6) (Known.grows g36 hqe) hd)) (fun _ => CallsKnown.of_known (free_eq (bad_leaf hG s6) (Known.grows g36 hqe) hd)) (.of_known hs6 (free_eq (bad_leaf hG s6) (Known.grows g36 hqe) hd))) fun s7 _ hs7 g7 _ =>
            okAt_bind (okAt_typing hs7 _ _ _) fun s8 _ hs8 g8 _ =>
            okAt_pure hs8 (Known.grows ((g36.trans g7).trans g8) hqe)
        · exact okAt_recTail hG hs hp he
            (fun a s' hs' g' ha => sub (hrec p fs a none s' hs' (free_unclosed_grows g' hp) ha) g'.next)
            (fun a q s' hs' g' ha => sub (hrec p fs a q s' hs' (free_unclosed_grows g' hp) ha) g'.next)
      case not x =>
        split
        · exact okAt_recForall hG hs hp he fun p' a pol' s' hs' g' hp' ha => sub (hrec p' fs a pol' s' hs' hp' ha) g'.next
        · exact okAt_bind (hrec p fs x _ s hs hp (he.arg (by simp [argsOf]))) fun s1 x' hs1 _ hx' =>
            okAt_pure hs1 (free_not (hL s1) hx')
      case imp l r =>
        have hl : Known X s l := he.arg (by simp [argsOf])
        have hr : Known X s r := he.arg (by simp [argsOf])
        split
        · exact hor p fs _ pol s hs hp (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact free_not (hL s) hl
            · exact hr)
        · refine okAt_bind (hrec p fs l none s hs hp hl) fun s1 l' hs1 g1 hl' => ?_
          refine okAt_bind (sub (hrec p fs r none s1 hs1 (free_unclosed_grows g1 hp) (hr.grows g1)) g1.next)
            fun s2 r' hs2 g2 hr' => okAt_pure hs2 (free_impliesC (hL s2) 1000 (hl'.grows g2) hr')
      case and => exact hand p fs _ pol s hs hp (free_andParts he)
      case or => exact hor p fs _ pol s hs hp (free_orParts he)
      case ite c t el =>
        have hc : Known X s c := he.arg (by simp [argsOf])
        have ht : Known X s t := he.arg (by simp [argsOf])
        have hel : Known X s el := he.arg (by simp [argsOf])
        split
        · exact okAt_pure hs he
        · refine okAt_bind (okAt_fresh hG hs "b" .Bool) fun s1 b1 hs1 g1 ⟨d1, f1, n1, c1, e1⟩ => ?_
          refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b2 hs2 g2 ⟨d2, f2, n2, c2, e2⟩ => ?_
          refine okAt_bind (okAt_fresh hG hs2 "e" (o.sortOf _)) fun s3 r hs3 g3 ⟨d3, f3, n3, c3, e3⟩ => ?_
          have g03 := (g1.trans g2).trans g3
          have hcl3 : s3.clauses.closed = s.clauses.closed := by rw [c3, c2, c1]
          refine okAt_bind' (hrec p fs c none s3 hs3 (free_unclosed_grows g03 hp) (Known.grows g03 hc))
            (by rw [n3, n2, n1]; omega) fun s4 c' hs4 g4 hc' => ?_
          have g04 := g03.trans (g4.weaken (by rw [n3, n2, n1]; omega))
          have hnc : ∀ {d : native_String} {n : Nat}, X.idx d = some n → n < s3.next → d ∉ s.clauses.closed →
              X.made d = true → d ∉ s4.clauses.closed := fun hi hn hd hm =>
            g4.not_closed (by rw [hcl3]; exact hd) hm hi hn
          have hn1 : s.next < s4.next := by have := g4.next; rw [n3, n2, n1] at this; omega
          refine okAt_bind (okAt_definePath hs4 _ _ f1.eq f1.made
            (hnc f1.idx (by rw [n3, n2, n1]; omega) f1.notClosed f1.made)
            (fun n' h => by rw [f1.idx] at h; cases h; exact ⟨hn1, Nat.le_refl _⟩) (e1 ▸ hG.freshB _)
            (free_unclosed_grows g04 hp) hc'.unclosed) fun s5 _ hs5 g5 ⟨h5, hp5⟩ => ?_
          have hd12 : d2 ≠ d1 := fun h => by
            have := f1.idx; rw [← h, f2.idx, n1] at this; have := Option.some.inj this; omega
          have hnc2 : d2 ∉ s5.clauses.closed := by
            rw [h5]; intro hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hnc f2.idx (by rw [n3, n2]; omega) (by rw [← c1]; exact f2.notClosed) f2.made hm
            · exact hd12 (List.mem_singleton.mp hm)
          refine okAt_bind (okAt_define hs5 _ _ f2.eq f2.made hnc2
            (fun n' h => by rw [f2.idx] at h; cases h; have := g4.next; have := g5.next; exact ⟨by omega, by omega⟩)
            (e2 ▸ hG.freshB _) (free_unclosed_grows (g04.trans g5) hp)
            (free_notC (unclosed_leaf s5) (free_unclosed_grows g5 hc'.unclosed))) fun s6 _ hs6 g6 h6 => ?_
          have g06 := (g04.trans g5).trans g6
          have hb1 : Free (Unclosed X s6) b1 := by
            rw [f1.eq]; refine free_closed_uconst f1.vis ?_; rw [h6, h5]; simp
          have hb2 : Free (Unclosed X s6) b2 := by
            rw [f2.eq]; refine free_closed_uconst f2.vis ?_; rw [h6]; simp
          have hd31 : d3 ≠ d1 := fun h => by
            have := f1.idx; rw [← h, f3.idx, n2, n1] at this; have := Option.some.inj this; omega
          have hd32 : d3 ≠ d2 := fun h => by
            have := f2.idx; rw [← h, f3.idx, n2] at this; have := Option.some.inj this; omega
          have hnc3 : d3 ∉ s6.clauses.closed := by
            rw [h6, h5]; intro hm
            rcases List.mem_append.mp hm with hm | hm
            · rcases List.mem_append.mp hm with hm | hm
              · exact hnc f3.idx (by rw [n3]; omega) (by rw [← c1, ← c2]; exact f3.notClosed) f3.made hm
              · exact hd31 (List.mem_singleton.mp hm)
            · exact hd32 (List.mem_singleton.mp hm)
          -- from `s6` on, the state grows from `s6`: the merge rewrites the clauses of the branches
          refine okAt_get_bind (okFrom_self.1 ?_)
          have hfresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T := fun n pfx T =>
            let ⟨d, h, _⟩ := hG.fresh n pfx T; ⟨d, h⟩
          have hrl := rk_levels hfresh hG.freshInj n
          have hlev := keeps_levels o n
          refine okFrom_bind_rk (okAt_own hs6 (hrec b1 _ t pol _ (inv2_clear hs6) hb1 (ht.grows g06)))
            (rk_own (hrl.1 _ _ t pol)) (Nat.zero_le _) (keeps_own (hlev.1 _ _ t pol))
            (fun _ => ⟨rfl, rfl⟩)
            fun s7 t' hs7 g7' ht' r7 k7 b7 => ?_
          have g7 := g7'.weaken g06.next
          have hnb3 := notB_fresh hG (by decide) (e3 ▸ f3.eq)
          have hlt3 : s2.next < s6.next := by
            have := g4.next; have := g5.next; have := g6.next; rw [n3] at *; omega
          have hnc7 := g7'.not_closed hnc3 f3.made f3.idx hlt3
          refine okFrom_bind_rk (o := o) (I := fun _ => False) (D := fun _ => False) (okAt_guarded (k := s6.next) hG hs7 _ (free_unclosed_grows g7 hb1)
            (.inr (.inl ⟨d3, _, _, by rw [f3.eq], hnb3, fun h => absurd h hnc7, ht'.unclosed⟩)) (fun _ => by rw [f3.eq]; exact .eqC (.of_known ht')) (.of_fresh f3 (by have := g7.next; omega) rfl))
            (rk_guarded (hiddenTag_false (by decide) (by decide))) (Nat.zero_le _) (keeps_guarded (A := (· = b1)) _ _ rfl)
            (fun _ => ⟨rfl, rfl⟩)
            fun s8 _ hs8 g8' hl8 r8 k8 b8 => ?_
          have g8 := g8'.weaken g06.next
          have g68 := g7.trans g8
          refine okFrom_get_bind ?_
          refine okFrom_bind_rk (okAt_own hs8 (hrec b2 _ el pol _ (inv2_clear hs8) (free_unclosed_grows g68 hb2)
            (hel.grows (g06.trans g68))))
            (rk_own (hrl.1 _ _ el pol)) (Nat.zero_le _) (keeps_own (hlev.1 _ _ el pol))
            (fun _ => ⟨rfl, rfl⟩)
            fun s9 el' hs9 g9' hel' r9 k9 b9 => ?_
          have g9 := g9'.weaken (g06.trans g68).next
          refine okFrom_bind_rk (o := o) (I := fun _ => False) (D := fun _ => False) (okAt_guarded (k := s6.next) hG hs9 _ (free_unclosed_grows (g68.trans g9) hb2)
            (.inr (.inl ⟨d3, _, _, by rw [f3.eq], hnb3, fun _ => g9.lhs _ (hl8 d3 _ _ (by rw [f3.eq]) f3.made),
              hel'.unclosed⟩)) (fun _ => by rw [f3.eq]; exact .eqC (.of_known hel')) (.of_fresh f3 (by have := g7.next; have := g8.next; have := g9.next; omega) rfl))
            (rk_guarded (hiddenTag_false (by decide) (by decide))) (Nat.zero_le _) (keeps_guarded (A := (· = b2)) _ _ rfl)
            (fun _ => ⟨rfl, rfl⟩)
            fun s10 _ hs10 g10' _ r10 k10 b10 => ?_
          have g10 := g10'.weaken g06.next
          have hlhs : d3 ∈ s10.clauses.lhs X.made := g10.lhs _ (g9.lhs _ (hl8 d3 _ _ (by rw [f3.eq]) f3.made))
          -- the merge of the calls of the branches
          have g610 : Grows X s6.next s6 s10 :=
            g7'.trans (g8'.trans ((g9'.weaken (g7'.trans g8').next).trans g10'))
          have hrun : RunOk o (fun _ => False) s6 s10 := (((r7.trans r8).trans r9).trans r10).toRunOk
          have hcond : Known X s6 b1 := by
            rw [f1.eq]
            exact known_pathB (f1.eq ▸ e1 ▸ hG.freshB _) (g6.paths _ hp5) (by rw [h6, h5]; simp) f1.vis
          have kT := ggrows_trans k7 k8
          have kE := ggrows_trans k9 k10
          have r810 := r9.trans r10
          have hl68 := (r7.trans r8).guardedPre.length_le
          have hfr : ∀ g, (g = b1 ∨ FreshIn o s6 s8 g) ∨ (g = b2 ∨ FreshIn o s8 s10 g) →
              ∃ d U, g = SmtTerm.UConst d U := by
            intro g hg
            rcases hg with (rfl | ⟨m, pfx, T, -, -, rfl⟩) | (rfl | ⟨m, pfx, T, -, -, rfl⟩)
            · exact ⟨_, _, f1.eq⟩
            · obtain ⟨d, hd⟩ := hfresh m pfx T; exact ⟨d, T, hd⟩
            · exact ⟨_, _, f2.eq⟩
            · obtain ⟨d, hd⟩ := hfresh m pfx T; exact ⟨d, T, hd⟩
          have hn36 : s3.next ≤ s6.next := by have := g4.next; have := g5.next; have := g6.next; omega
          have hn68 : s6.next ≤ s8.next := Nat.le_trans r7.next r8.next
          have hdisj : ∀ t e, (t = b1 ∨ FreshIn o s6 s8 t) → (e = b2 ∨ FreshIn o s8 s10 e) → t ≠ e := by
            intro t e ht he hte
            subst hte
            rcases ht with rfl | ⟨m, pfx, T, h1', h2', rfl⟩ <;> rcases he with he | ⟨m', q, U, h3, h4, he⟩
            · have := (hG.freshInj _ _ _ _ _ _ (e1.symm.trans (he.trans e2))).1; omega
            · have := (hG.freshInj _ _ _ _ _ _ (e1.symm.trans he)).1; omega
            · have := (hG.freshInj _ _ _ _ _ _ (he.trans e2)).1; omega
            · have := (hG.freshInj _ _ _ _ _ _ he).1; omega
          have hT : ∀ x ∈ (s10.clauses.guarded.drop s6.clauses.guarded.length).take
              (s8.clauses.guarded.length - s6.clauses.guarded.length), x.1 = b1 ∨ FreshIn o s6 s8 x.1 := by
            intro x hx
            obtain ⟨l, hl⟩ := r810.guardedPre
            rw [← hl, take_sub_drop hl68] at hx
            exact kT.2.2 x hx
          have hbr : s10.builds = s6.builds := by rw [b10.1, b9.1, b8.1, b7.1]
          have hrd : s10.reads = s6.reads := by rw [b10.2, b9.2, b8.2, b7.2]
          obtain ⟨hsm, gm, hnm, hmm, hlm, -⟩ := mergeCalls_levels hG
            (fun X' hG' s' q a hs' hq ha => (hIH X' hG').1 q [] a none s' hs' hq ha)
            (fun q a => hrl.1 q [] a none) hs6 hs10 g610 g06.next hrun hbr hrd hcond hl68
            (PT := fun g => g = b1 ∨ FreshIn o s6 s8 g) (PE := fun g => g = b2 ∨ FreshIn o s8 s10 g)
            (fun g hg => hfr g (.inl hg)) (fun g hg => hfr g (.inr hg)) hdisj hT (fun x hx => kE.2.2 x hx)
          refine okFrom_bind_of ?_
          generalize G.mergeCalls o (fun q a => rec o n q [] a none) b1 s6.clauses.guarded.length
            s8.clauses.guarded.length s10 = pm at hsm gm hnm hmm hlm ⊢
          obtain ⟨_, sm⟩ := pm
          dsimp only at hsm gm hnm hmm hlm ⊢
          have hcl : ∀ d ∈ s10.clauses.closed, d ∈ sm.clauses.closed := fun d hd =>
            (hmm.sublist.filterMap _).subset hd
          refine okFrom_of_okAt gm (okAt_bind (okAt_meaning hsm r (.ite c' t' el') (fun d' T' e hm => ?_)
            (free_unclosed_of_closed hcl (free_ite (unclosed_leaf s10)
              (free_unclosed_grows (g5.trans g6 |>.trans g7 |>.trans g8 |>.trans g9 |>.trans g10) hc'.unclosed)
              (free_unclosed_grows (g8.trans g9 |>.trans g10) ht'.unclosed)
              (free_unclosed_grows g10 hel'.unclosed)))) fun s11 _ hs11 g11 h11 => ?_)
          · rw [f3.eq] at e; cases e
            refine ⟨fun n' h => ?_, .inr (hlm _ hlhs)⟩
            rw [f3.idx] at h; cases h
            have := g4.next; have := g5.next; have := g6.next; have := g7.next; have := g8.next
            have := g9.next; have := g10.next
            exact ⟨by omega, by omega⟩
          · rw [f3.eq] at h11 ⊢
            exact okAt_pure hs11 (known_uconst hnb3 (h11.1 (fun h => by cases h) d3 _ rfl) f3.vis
              fun _ => g11.lhs _ (hlm _ hlhs))
    · cases ms with
      | nil => rw [recLets]; exact hrec p fs b pol s hs hp hb
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets p fs ms b pol s hs hp (fun m' h => hms m' (by simp [h])) hb
        · next x v hv =>
          have hvf := free_letVarOf hv (hms m (by simp))
          refine okAt_bind (hrec p fs v none s hs hp hvf) fun s1 re hs1 g1 hre => ?_
          refine okAt_bind (okAt_letBound hG hs1 g1.next (free_unclosed_grows g1 hp) hre) fun s2 bound hs2 g2 hbound => ?_
          have g12 := g1.trans g2
          exact sub (hlets p fs ms _ pol s2 hs2 (free_unclosed_grows g12 hp)
            (fun m' h => (hms m' (by simp [h])).grows g12) (free_replaceT (hL s2) hbound 1000 (hb.grows g12))) g12.next
    · rw [recAnd]
      have hg : ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, Known X s x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_andC (hL s) fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact okAt_pure hs (hg x (by rw [hx]; simp))
      · refine okAt_bind (okAt_fresh hG hs "e" .Bool) fun s1 r hs1 g1 ⟨d, f, n1, c1, e⟩ => ?_
        have hnb := notB_fresh hG (by decide) (e ▸ f.eq)
        refine okAt_bind (sub (hachain r p fs _ pol s1 hs1 (free_unclosed_grows g1 hp) (fun x hx => (hg x hx).grows g1)
          ⟨d, _, f.eq, hnb, f.made, fun h => f.notClosed (c1 ▸ h), _, f.idx, by rw [n1]; omega⟩) g1.next) fun s2 m hs2 g2 ⟨hm, hdef⟩ => ?_
        refine okAt_bind (okAt_meaning hs2 r m (fun d' T' e' hmd => ?_) hm.unclosed) fun s3 _ hs3 g3 h3 => ?_
        · rw [f.eq] at e'; cases e'
          refine ⟨fun n' h => ?_, .inr (hdef d _ f.eq f.made)⟩
          rw [f.idx] at h; cases h
          have := g2.next; exact ⟨by omega, Nat.le_refl _⟩
        · refine okAt_pure hs3 ?_
          rw [f.eq]
          refine known_uconst hnb ?_ f.vis fun _ => g3.lhs _ (hdef d _ f.eq f.made)
          by_cases hrm : r = m
          · refine g3.mem_closed (Classical.byContradiction fun hc => ?_)
            have := hm.not; rw [← hrm, f.eq] at this
            exact this (.inr (.inl (unclosed_uconst f.made hc)))
          · exact h3.1 hrm d _ f.eq
    · cases xs with
      | nil =>
        rw [andChain]
        have hrs := hr
        obtain ⟨d, T, rfl, hnb, -⟩ := hr
        exact okAt_bind (okAt_guarded hG hs _ hp (.inr (.inl ⟨d, T, _, rfl, hnb, hrs.notClosed rfl, free_bool (unclosed_leaf s) true⟩)) (fun _ => .eqC .bool) (hrs.heads rfl))
          fun s1 _ hs1 _ hl1 => okAt_pure hs1 ⟨free_bool (hL s1) true, fun d' T' e hm => hl1 d' T' _ (by rw [e]) hm⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          have hrs := hr
          obtain ⟨d, T, rfl, hnb, -⟩ := hr
          refine okAt_bind (hrec p fs x pol s hs hp (hxs x (by simp))) fun s1 x' hs1 g1 hx' => ?_
          exact okAt_bind (okAt_guarded hG hs1 _ (free_unclosed_grows g1 hp)
            (.inr (.inl ⟨d, T, _, rfl, hnb, (hrs.grows g1).notClosed rfl, hx'.unclosed⟩)) (fun _ => .eqC (.of_known hx')) ((hrs.grows g1).heads rfl)) fun s2 _ hs2 g2 hl2 =>
            okAt_pure hs2 ⟨hx'.grows g2, fun d' T' e hm => hl2 d' T' _ (by rw [e]) hm⟩
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          have hrs := hr
          obtain ⟨d, T, rfl, hnb, -⟩ := hr
          refine okAt_bind (hrec p fs x _ s hs hp (hxs x (by simp))) fun s1 x' hs1 g1 hx' => ?_
          refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b hs2 g2 ⟨db, fb, n2, _, eb⟩ => ?_
          have g02 := g1.trans g2
          refine okAt_bind (okAt_define hs2 _ _ fb.eq fb.made (by rw [show s2.clauses = s1.clauses from ‹_›]; exact fb.notClosed)
            (fun n' h => by rw [fb.idx] at h; cases h; exact ⟨by omega, g1.next⟩) (eb ▸ hG.freshB _)
            (free_unclosed_grows g02 hp) (hx'.grows g2).unclosed) fun s3 _ hs3 g3 h3 => ?_
          have hbc : Free (Unclosed X s3) b := by rw [fb.eq]; exact free_closed_uconst fb.vis (by rw [h3]; simp)
          refine okAt_bind (okAt_guarded hG hs3 _ (free_unclosed_grows (g02.trans g3) hp)
            (.inr (.inr (by rw [fb.eq, shortAnd_imp]; exact not_eqForm_imp))) (fun _ => by rw [fb.eq, shortAnd_imp]; exact .imp (.not .uconst) (.not .uconst)) (.of_not (by rw [fb.eq, shortAnd_imp]; exact not_eqForm_imp))) fun s4 _ hs4 g4 _ => ?_
          have g04 := (g02.trans g3).trans g4
          refine okAt_bind (sub (hachain _ b _ (y :: ys) pol s4 hs4 (free_unclosed_grows g4 hbc)
            (fun z hz => (hxs z (by simp_all)).grows g04) (hrs.grows g04)) g04.next) fun s5 rest hs5 g5 ⟨hrest, hdef⟩ => ?_
          exact okAt_pure hs5 ⟨free_and (hL s5) (hx'.grows ((g2.trans g3).trans (g4.trans g5)))
            (free_and (hL s5) hrest (free_bool (hL s5) _)), hdef⟩
    · rw [recOr]
      have hg : ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, Known X s x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_orC (hL s) fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact okAt_pure hs (hg x (by rw [hx]; simp))
      · refine okAt_bind (okAt_fresh hG hs "e" .Bool) fun s1 r hs1 g1 ⟨d, f, n1, c1, e⟩ => ?_
        have hnb := notB_fresh hG (by decide) (e ▸ f.eq)
        refine okAt_bind (sub (hochain r p fs _ pol s1 hs1 (free_unclosed_grows g1 hp) (fun x hx => (hg x hx).grows g1)
          ⟨d, _, f.eq, hnb, f.made, fun h => f.notClosed (c1 ▸ h), _, f.idx, by rw [n1]; omega⟩) g1.next) fun s2 m hs2 g2 ⟨hm, hdef⟩ => ?_
        refine okAt_bind (okAt_meaning hs2 r m (fun d' T' e' hmd => ?_) hm.unclosed) fun s3 _ hs3 g3 h3 => ?_
        · rw [f.eq] at e'; cases e'
          refine ⟨fun n' h => ?_, .inr (hdef d _ f.eq f.made)⟩
          rw [f.idx] at h; cases h
          have := g2.next; exact ⟨by omega, Nat.le_refl _⟩
        · refine okAt_pure hs3 ?_
          rw [f.eq]
          refine known_uconst hnb ?_ f.vis fun _ => g3.lhs _ (hdef d _ f.eq f.made)
          by_cases hrm : r = m
          · refine g3.mem_closed (Classical.byContradiction fun hc => ?_)
            have := hm.not; rw [← hrm, f.eq] at this
            exact this (.inr (.inl (unclosed_uconst f.made hc)))
          · exact h3.1 hrm d _ f.eq
    · cases xs with
      | nil =>
        rw [orChain]
        have hrs := hr
        obtain ⟨d, T, rfl, hnb, -⟩ := hr
        exact okAt_bind (okAt_guarded hG hs _ hp (.inr (.inl ⟨d, T, _, rfl, hnb, hrs.notClosed rfl, free_bool (unclosed_leaf s) false⟩)) (fun _ => .eqC .bool) (hrs.heads rfl))
          fun s1 _ hs1 _ hl1 => okAt_pure hs1 ⟨free_bool (hL s1) false, fun d' T' e hm => hl1 d' T' _ (by rw [e]) hm⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          have hrs := hr
          obtain ⟨d, T, rfl, hnb, -⟩ := hr
          refine okAt_bind (hrec p fs x pol s hs hp (hxs x (by simp))) fun s1 x' hs1 g1 hx' => ?_
          exact okAt_bind (okAt_guarded hG hs1 _ (free_unclosed_grows g1 hp)
            (.inr (.inl ⟨d, T, _, rfl, hnb, (hrs.grows g1).notClosed rfl, hx'.unclosed⟩)) (fun _ => .eqC (.of_known hx')) ((hrs.grows g1).heads rfl)) fun s2 _ hs2 g2 hl2 =>
            okAt_pure hs2 ⟨hx'.grows g2, fun d' T' e hm => hl2 d' T' _ (by rw [e]) hm⟩
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          have hrs := hr
          obtain ⟨d, T, rfl, hnb, -⟩ := hr
          refine okAt_bind (hrec p fs x _ s hs hp (hxs x (by simp))) fun s1 x' hs1 g1 hx' => ?_
          refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b hs2 g2 ⟨db, fb, n2, _, eb⟩ => ?_
          have g02 := g1.trans g2
          refine okAt_bind (okAt_define hs2 _ _ fb.eq fb.made (by rw [show s2.clauses = s1.clauses from ‹_›]; exact fb.notClosed)
            (fun n' h => by rw [fb.idx] at h; cases h; exact ⟨by omega, g1.next⟩) (eb ▸ hG.freshB _)
            (free_unclosed_grows g02 hp) (free_notC (unclosed_leaf s2) (hx'.grows g2).unclosed)) fun s3 _ hs3 g3 h3 => ?_
          have hbc : Free (Unclosed X s3) b := by rw [fb.eq]; exact free_closed_uconst fb.vis (by rw [h3]; simp)
          refine okAt_bind (okAt_guarded hG hs3 _ (free_unclosed_grows (g02.trans g3) hp)
            (.inr (.inr (by rw [fb.eq, shortOr_imp]; exact not_eqForm_imp))) (fun _ => by rw [fb.eq, shortOr_imp]; exact .imp (.not .uconst) .uconst) (.of_not (by rw [fb.eq, shortOr_imp]; exact not_eqForm_imp))) fun s4 _ hs4 g4 _ => ?_
          have g04 := (g02.trans g3).trans g4
          refine okAt_bind (sub (hochain _ b _ (y :: ys) pol s4 hs4 (free_unclosed_grows g4 hbc)
            (fun z hz => (hxs z (by simp_all)).grows g04) (hrs.grows g04)) g04.next) fun s5 rest hs5 g5 ⟨hrest, hdef⟩ => ?_
          exact okAt_pure hs5 ⟨free_or (hL s5) (hx'.grows ((g2.trans g3).trans (g4.trans g5)))
            (free_or (hL s5) hrest (free_bool (hL s5) _)), hdef⟩

/-! ## The clauses of an instance -/

theorem inv2_start (X : Ctx) (hX : X.Plain) : Inv2 X { next := X.k0 } :=
  ⟨Nat.le_refl _, ⟨fun _ => 0, 0, fun d h => by simp [Clauses.closed] at h, fun _ _ => rfl,
      fun st h => by simp [Clauses.steps, pathSteps, guardedSteps, defSteps] at h, fun i h => by simp at h⟩,
    fun d h => by simp [Clauses.closed] at h,
    fun i h => by simp at h, fun x h => by simp at h, fun x h => by simp at h, fun d _ _ _ _ => hX d,
    fun x h => by simp at h, fun x h => by simp at h, fun d h => by simp [Clauses.pathNames] at h,
    fun st h => by simp [defSteps] at h, fun x h => by simp at h⟩

theorem ok_levels {o : Ops} (hG : Good2 o X) (n : Nat) : LevelsAt o X n := ok_levels_all n X hG

/-- Other definitions, with no more steps, keep the steps ranked. -/
theorem Ranked.of_defs {mk : native_String → Bool} {c c' : Clauses} (h : Ranked mk c) (hg : c'.guarded = c.guarded)
    (hp : c'.paths = c.paths) (hm : c'.meanings = c.meanings)
    (hd : ∀ st ∈ defSteps mk c'.defs, st ∈ defSteps mk c.defs) : Ranked mk c' := by
  refine h.of_steps hm fun st hst => .inl ?_
  rw [Clauses.mem_steps, Clauses.keeps_congr hp, hg, hp] at hst
  rcases hst with h1 | ⟨h1, hk⟩ | ⟨h1, hk⟩
  · exact Clauses.mem_steps.mpr (.inl h1)
  · exact Clauses.mem_steps.mpr (.inr (.inl ⟨h1, hk⟩))
  · exact Clauses.mem_steps.mpr (.inr (.inr ⟨hd st h1, hk⟩))

/-- The definitions that the failures do not hold add no step. -/
theorem defSteps_nots (mk : native_String → Bool) (ds : List (SmtTerm × Tag)) (fs : List SmtTerm) (t : Tag) :
    defSteps mk (ds ++ fs.map fun f => (.not f, t)) = defSteps mk ds := by
  rw [defSteps_append]
  suffices h : defSteps mk (fs.map fun f => (.not f, t)) = [] by rw [h, List.append_nil]
  induction fs with
  | nil => rfl
  | cons f fs ih => unfold defSteps at ih ⊢; rw [List.map_cons, List.filterMap_cons]; exact ih

/-- **The steps of an instance are ranked** (`genClauses`): from a start and of an expression that
mention no symbol that the instance makes, and of an expression that mentions no blocker, the step of
each symbol that its clauses define mentions another symbol that the instance makes only if that
symbol's meaning is stored before. -/
theorem genClauses_ranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool) :
    Ranked X.made (genClauses o start e pol X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e pol { next := X.k0 } (inv2_start X hX) hs he
  have h2 := (okAt_guarded (k := 0) hG hs1 ("root", "holds") (free_unclosed_grows g1 hs) (.inl hp) (fun _ => CallsKnown.of_known hp) (.of_known hs1 hp)).1
  rw [guarded_run] at h2
  refine (h2.ranked.plain fun d => (hX d).2).of_defs rfl rfl rfl fun st h => ?_
  have hdefs : (genClauses o start e pol X.k0).1.defs =
      (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.defs ++
        (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.failures.map
          fun f => (.not f, ("root", "no-failure")) := rfl
  rw [hdefs, defSteps_nots] at h
  exact h

/-- **The steps of a function body are ranked** (`genBody`), where its call mentions no blocker and no
symbol that the instance makes. -/
theorem genBody_ranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool) :
    Ranked X.made (genBody o start call e failing X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e none { next := X.k0 } (inv2_start X hX) hs he
  have hres : ∀ st : St, Inv2 X st → Known X st call → Known X st (rec o (genFuel e) start [] e none { next := X.k0 }).1 →
      Known X st (if failing then SmtTerm.imp (.not (o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool))
        (.eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) else .eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) ∨
      ¬ EqForm X (if failing then SmtTerm.imp (.not (o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool))
        (.eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) else .eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) := by
    intro st _ hc' hp'
    cases failing
    · exact .inl (free_eq (bad_leaf hG st) hc' hp')
    · exact .inr not_eqForm_imp
  have h2 := (okAt_guarded (k := 0) hG hs1 ("function", "body") (free_unclosed_grows g1 hs)
    ((hres _ hs1 (Known.grows g1 hc) hp).elim .inl (fun h => .inr (.inr h))) (fun _ => by
      obtain ⟨d, hd, -⟩ := hG.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool
      cases failing
      · exact .of_known (free_eq (bad_leaf hG _) (Known.grows g1 hc) hp)
      · simp only [↓reduceIte]; rw [hd]
        exact .imp (.not .uconst) (.of_known (free_eq (bad_leaf hG _) (Known.grows g1 hc) hp))) ((hres _ hs1 (Known.grows g1 hc) hp).elim (.of_known hs1) .of_not)).1
  rw [guarded_run] at h2
  exact h2.ranked.plain fun d => (hX d).2

/-- **The meanings of an instance are ranked** (`genClauses`): the meaning stored for a symbol
mentions another symbol that the instance makes only if one of that symbol was stored before. -/
theorem genClauses_mranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool) :
    MRanked X.made (genClauses o start e pol X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e pol { next := X.k0 } (inv2_start X hX) hs he
  have h2 := (okAt_guarded (k := 0) hG hs1 ("root", "holds") (free_unclosed_grows g1 hs) (.inl hp) (fun _ => CallsKnown.of_known hp) (.of_known hs1 hp)).1
  rw [guarded_run] at h2
  exact h2.mranked

/-- The meanings of a function body are ranked (`genBody`). -/
theorem genBody_mranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool) :
    MRanked X.made (genBody o start call e failing X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e none { next := X.k0 } (inv2_start X hX) hs he
  have hres : ∀ st : St, Inv2 X st → Known X st call → Known X st (rec o (genFuel e) start [] e none { next := X.k0 }).1 →
      Known X st (if failing then SmtTerm.imp (.not (o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool))
        (.eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) else .eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) ∨
      ¬ EqForm X (if failing then SmtTerm.imp (.not (o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool))
        (.eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) else .eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) := by
    intro st _ hc' hp'
    cases failing
    · exact .inl (free_eq (bad_leaf hG st) hc' hp')
    · exact .inr not_eqForm_imp
  have h2 := (okAt_guarded (k := 0) hG hs1 ("function", "body") (free_unclosed_grows g1 hs)
    ((hres _ hs1 (Known.grows g1 hc) hp).elim .inl (fun h => .inr (.inr h))) (fun _ => by
      obtain ⟨d, hd, -⟩ := hG.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool
      cases failing
      · exact .of_known (free_eq (bad_leaf hG _) (Known.grows g1 hc) hp)
      · simp only [↓reduceIte]; rw [hd]
        exact .imp (.not .uconst) (.of_known (free_eq (bad_leaf hG _) (Known.grows g1 hc) hp))) ((hres _ hs1 (Known.grows g1 hc) hp).elim (.of_known hs1) .of_not)).1
  rw [guarded_run] at h2
  exact h2.mranked

/-- The clauses of an instance with one more guarded clause under its start, of no symbol of the
instance, are ranked, and so are their meanings. -/
theorem ranked_root {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm} (pol : Option Bool)
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) {x : SmtTerm} {t : Tag}
    (hx : ¬ EqForm X x) (hxk : hiddenTag t = false → CallsKnown X (rec o (genFuel e) start [] e pol { next := X.k0 }).2 x)
    (d : List (SmtTerm × Tag))
    (hd : ∀ st ∈ defSteps X.made d,
      st ∈ defSteps X.made (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.defs) :
    let c := (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses
    Ranked X.made { c with guarded := c.guarded ++ [(start, x, t)], defs := d } ∧
      MRanked X.made { c with guarded := c.guarded ++ [(start, x, t)], defs := d } := by
  obtain ⟨hs1, g1, _⟩ := (ok_levels hG (genFuel e)).1 start [] e pol { next := X.k0 } (inv2_start X hX) hs he
  have h2 := (okAt_guarded (k := 0) hG hs1 t (free_unclosed_grows g1 hs) (.inr (.inr hx)) hxk (.of_not hx)).1
  rw [guarded_run] at h2
  exact ⟨(h2.ranked.plain fun d => (hX d).2).of_defs rfl rfl rfl hd, h2.mranked⟩

/-- **The steps of an instance of a quantifier are ranked, and so are its meanings** (`genQuant`), at
any matcher and blocker: its body is the template's at the arguments of the matcher, under the blocker
`start`, and the literal of its instances, where negative, is the template's. -/
theorem genQuant_ranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e dom : SmtTerm} {inst : Option SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e)
    (hi : ∀ i c T, inst = some i → i = .UConst c T → X.made c = false)
    (hdk : CallsKnown X { next := X.k0 } dom) (hik : ∀ i, inst = some i → CallsKnown X { next := X.k0 } i)
    (failing : Bool) :
    Ranked X.made (genQuant o start e dom inst failing X.k0).1 ∧
      MRanked X.made (genQuant o start e dom inst failing X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e none { next := X.k0 } (inv2_start X hX) hs he
  have hb : CallsKnown X (rec o (genFuel e) start [] e none { next := X.k0 }).2
      (.imp dom (if failing then orOf [(rec o (genFuel e) start [] e none { next := X.k0 }).1,
        o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool]
        else (rec o (genFuel e) start [] e none { next := X.k0 }).1)) := by
    refine .imp (hdk.grows g1) ?_
    obtain ⟨d, hd, -⟩ := hG.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool
    cases failing
    · exact .of_known hp
    · simp only [↓reduceIte, orOf]; rw [hd]
      exact .or (.of_known hp) (.or .uconst .bool)
  unfold genQuant
  cases inst with
  | none =>
    refine ranked_root hG hX none hs he not_eqForm_imp (fun _ => hb) _ fun st h => ?_
    revert h; cases failing <;> intro h <;> simp only [Bool.false_eq_true, ↓reduceIte, defSteps_nots] at h <;> exact h
  | some i =>
    have hd : ∀ st ∈ defSteps X.made (if failing then (rec o (genFuel e) start [] e none { next := X.k0 }).2.clauses.defs
        else (rec o (genFuel e) start [] e none { next := X.k0 }).2.clauses.defs ++
          (rec o (genFuel e) start [] e none { next := X.k0 }).2.clauses.failures.map
            fun f => (.not f, ("root", "no-failure"))),
        st ∈ defSteps X.made (rec o (genFuel e) start [] e none { next := X.k0 }).2.clauses.defs := by
      intro st h
      revert h; cases failing <;> intro h <;> simp only [Bool.false_eq_true, ↓reduceIte, defSteps_nots] at h <;> exact h
    refine ranked_root hG hX none hs he (fun ⟨c, T, rhs, h, hm⟩ => ?_)
      (fun _ => .op (fun _ _ h => by cases h) fun a ha => by
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact (hik _ rfl).grows g1
        · exact hb) _ hd
    cases h
    rw [hi _ c T rfl rfl] at hm; cases hm

/-- The place of the first meaning of the symbol `d`. -/
def firstMeaning (c : Clauses) (d : native_String) : Nat := c.meanings.findIdx fun m => nameOf m.1 == some d

theorem findIdx_le_of {α : Type} {p : α → Bool} {xs : List α} {j : Nat} (hj : j < xs.length)
    (hp : p xs[j] = true) : xs.findIdx p ≤ j :=
  Classical.byContradiction fun h => by have := List.not_of_lt_findIdx (Nat.lt_of_not_le h); rw [hp] at this; cases this

theorem findIdx_lt_of_mem_filterMap {ms : List (SmtTerm × SmtTerm)} {d : native_String} {i : Nat}
    (h : d ∈ (ms.take i).filterMap fun m => nameOf m.1) : ms.findIdx (fun m => nameOf m.1 == some d) < i := by
  obtain ⟨m, hm, hn⟩ := List.mem_filterMap.mp h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hj' : j < i := by simp at hj; omega
  have hji : j < ms.length := by simp at hj; omega
  have := findIdx_le_of (xs := ms) (p := fun m => nameOf m.1 == some d) hji
    (by rw [List.getElem_take] at hn; simp [hn])
  omega

/-- **An order of the meanings**: where a symbol has one meaning, the symbols that the instance makes
and that it mentions have their first meanings before it. So the definitions of the symbols of one
meaning (`addDefinitions`) have an order. -/
theorem MRanked.lt {mk : native_String → Bool} {c : Clauses} (h : MRanked mk c) {i : Nat}
    (hi : i < c.meanings.length) {s : native_String} (hs : nameOf c.meanings[i].1 = some s)
    (hu : ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some s → j = i)
    {d : native_String} (hd : mk d = true) (hne : d ≠ s) (ho : Occurs d c.meanings[i].2) :
    firstMeaning c d < firstMeaning c s := by
  have h1 := findIdx_lt_of_mem_filterMap (h i hi d hd ho (by rw [hs]; exact fun e => hne (Option.some.inj e).symm))
  have h2 : firstMeaning c s = i := by
    unfold firstMeaning
    have hle := findIdx_le_of (xs := c.meanings) (p := fun m => nameOf m.1 == some s) hi (by simp [hs])
    have hlt : c.meanings.findIdx (fun m => nameOf m.1 == some s) < c.meanings.length := by omega
    have hp := List.findIdx_getElem (w := hlt)
    exact hu _ hlt (by simpa using hp)
  unfold firstMeaning at *
  omega

/-- The ranks of the closed symbols are in the order of their first meanings. -/
theorem firstMeaning_lt_of_idxOf {c : Clauses} {d s : native_String} (hd : d ∈ c.closed)
    (h : c.closed.idxOf d < c.closed.idxOf s) : firstMeaning c d < firstMeaning c s := by
  unfold firstMeaning
  unfold Clauses.closed at hd h
  generalize c.meanings = ms at hd h
  induction ms with
  | nil => simp at hd
  | cons m ms ih =>
    rw [List.findIdx_cons, List.findIdx_cons]
    cases hm : nameOf m.1 with
    | none =>
      simp only [List.filterMap_cons, hm] at hd h
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, hm] at *
      have := ih hd h
      omega
    | some x =>
      simp only [List.filterMap_cons, hm, List.idxOf_cons] at hd h
      by_cases hx : x = d
      · subst hx
        have hs : x ≠ s := fun e => by subst e; simp at h
        simp [hs]
      · have hs : x ≠ s := fun e => by subst e; simp [hx] at h
        simp only [beq_iff_eq, hx, hs, ↓reduceIte, Option.some.injEq] at h ⊢
        rcases List.mem_cons.mp hd with hd | hd
        · exact absurd hd.symm hx
        · have := ih hd (by omega)
          omega

/-- **A rank orders the meaning of a symbol of one meaning.** -/
theorem RankOk.unique {mk : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk (fun _ => false) c ρ B) {i : Nat} (hi : i < c.meanings.length) {s : native_String}
    (hs : nameOf c.meanings[i].1 = some s) (hu : ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some s → j = i)
    {d : native_String} (hd : mk d = true) (hne : d ≠ s) (ho : Occurs d c.meanings[i].2) : ρ d < ρ s := by
  refine h.firsts i hi s hs (fun hm => ?_) rfl d hd hne ho
  unfold closedTake at hm
  obtain ⟨m, hm, hn⟩ := List.mem_filterMap.mp hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hj' : j < i := by simp at hj; omega
  have hji : j < c.meanings.length := by omega
  have := hu j hji (by rw [List.getElem_take] at hn; exact hn)
  omega

/-! ## The steps of several instances -/

/-- The steps have an order: each mentions another symbol of `mk` only if that one's rank is lower. -/
def OrderedBy (rank : native_String → Nat) (mk : native_String → Bool) (sts : List (native_String × SmtTerm)) : Prop :=
  ∀ st ∈ sts, ∀ d, mk d = true → d ≠ st.1 → Occurs d st.2 → rank d < rank st.1

/-- **The steps of an instance have an order**, bounded. -/
theorem Ranked.orderedBy {mk : native_String → Bool} {c : Clauses} (h : Ranked mk c) :
    ∃ rank B, (∀ d, mk d = true → rank d < B) ∧ OrderedBy rank mk (c.steps mk) :=
  let ⟨ρ, B, h⟩ := h; ⟨ρ, B + 1, fun d _ => Nat.lt_succ_of_le (h.le d), fun st hst => h.steps st hst rfl⟩

/-- **The steps of two instances have an order**, where each has one, and the first mentions no symbol
that the second makes: the ranks of the second come after those of the first. -/
theorem OrderedBy.append {r1 r2 : native_String → Nat} {m1 m2 : native_String → Bool}
    {S1 S2 : List (native_String × SmtTerm)} (h1 : OrderedBy r1 m1 S1) (h2 : OrderedBy r2 m2 S2)
    (hd : ∀ d, m1 d = true → m2 d = false) (hl1 : ∀ st ∈ S1, m1 st.1 = true) (hl2 : ∀ st ∈ S2, m2 st.1 = true)
    (hx : ∀ st ∈ S1, ∀ d, m2 d = true → ¬ Occurs d st.2) {B : Nat} (hB : ∀ d, m1 d = true → r1 d < B) :
    OrderedBy (fun d => if m2 d then B + r2 d else r1 d) (fun d => m1 d || m2 d) (S1 ++ S2) := by
  intro st hst d hm hne ho
  rcases List.mem_append.mp hst with hst | hst
  · have hs1 := hl1 st hst
    have hm2 : m2 d = false := by
      cases h : m2 d
      · rfl
      · exact absurd ho (hx st hst d h)
    simp only [hm2, Bool.or_false] at hm
    simp only [hm2, hd _ hs1, Bool.false_eq_true, ↓reduceIte]
    exact h1 st hst d hm hne ho
  · have hs2 := hl2 st hst
    simp only [hs2, ↓reduceIte]
    cases h : m2 d
    · simp only [h, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      exact Nat.lt_of_lt_of_le (hB d hm) (Nat.le_add_right _ _)
    · simp only [↓reduceIte]
      exact Nat.add_lt_add_left (h2 st hst d h hne ho) _

theorem Ranked.lt_bound {c : Clauses} (d : native_String) : c.closed.idxOf d < c.closed.length + 1 :=
  Nat.lt_succ_of_le List.idxOf_le_length

end Inox.Rules.Coverage.Gen
