/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorOutCost

@[expose] public section

/-!
# What the generator gives back is no bigger than its input

What `rec` gives back of a term `e` (`Sites.Out`) is, case by case: `e` itself, a fresh symbol, what it gives
back of a part of `e` (the body of an assumption or of a let, with the marks of the let variables replaced by
constants), the operation of `e` of what it gives back of the operands, a simple group of operands of a
conjunction or a disjunction joined by `andC` or `orC`, `impliesC` of what it gives back of the operands of an
implication, or `andC` of what it gives back of the conjuncts of the body of a quantifier. So it is no bigger
than `e` for any measure that these constructions don't raise (`SizeOk`): `rec_outSize`, `Sites.Out.size_le`.

`termSize` is no such measure: of a simple `(or a b)`, `rec` gives back `(or a (or b false))`, as Logos reads
it, with two more nodes, and `termSize` doesn't see into the body of a quantifier, which `rec` gives parts of
back. `outCost` is one: the size with weights for the nodes of the conjunctions, the disjunctions and the
implications that pay for what `andC` and `orC` add, and for the bodies of quantifiers, with a cost `C` of each
call at the cost of its arguments (`outCost_sizeOk`). It is at least `termSize` (`termSize_le_outCost`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Sites

/-! ## The results of the runs -/

/-- Every run of `m` gives back what `P` says. -/
def AllOut {α : Type} (m : G α) (P : α → Prop) : Prop := ∀ s, P (m s).1

theorem ao_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : AllOut (pure a : G α) P := fun _ => h

theorem ao_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop} (hm : AllOut m Q)
    (hf : ∀ a, Q a → AllOut (f a) R) : AllOut (m >>= f) R := fun s => by
  rw [run_bind]; exact hf _ (hm s) _

theorem ao_then {α β : Type} {m : G α} {f : α → G β} {R : β → Prop} (hf : ∀ a, AllOut (f a) R) :
    AllOut (m >>= f) R := fun s => by
  rw [run_bind]; exact hf _ _

theorem ao_mono {α : Type} {m : G α} {P Q : α → Prop} (h : AllOut m P) (hPQ : ∀ a, P a → Q a) : AllOut m Q :=
  fun s => hPQ _ (h s)

theorem ao_of_nk {α : Type} {m : G α} {Q : α → Prop} (h : NK 0 m Q) : AllOut m Q :=
  fun s => (h s (Nat.zero_le _)).2

theorem ao_mapM {α : Type} {f : α → G SmtTerm} {R : α → SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, AllOut (f a) (R a)) → AllOut (l.mapM f) (fun rs => List.Forall₂ R l rs)
  | [], _ => fun s => by rw [List.mapM_nil, run_pure]; exact .nil
  | a :: l, h => by
    rw [List.mapM_cons]
    exact ao_bind (h a (by simp)) fun b hb => ao_bind (ao_mapM fun a' ha' => h a' (by simp [ha'])) fun bs hbs =>
      ao_pure (.cons hb hbs)

/-- Through the binds of a run whose results don't matter, to its last run, which `h` is about. -/
macro "ao_rest " h:term : tactic =>
  `(tactic| repeat' (first | exact ao_pure $h | exact $h | refine ao_then fun _ => ?_))

/-! ## The groups of simple operands -/

theorem facts_fst {next : SmtTerm → List SmtTerm} : ∀ (fs ps : List SmtTerm),
    (simpleGroups.facts next fs ps).map (·.1) = ps
  | _, [] => rfl
  | fs, e :: es => by simp only [simpleGroups.facts, List.map_cons]; rw [facts_fst]

theorem group_sublist (o : Ops) (l : List (SmtTerm × List SmtTerm)) :
    ∀ g ∈ simpleGroups.group o l, g.Sublist (l.map (·.1)) := by
  fun_induction simpleGroups.group o l with
  | case1 => intro g hg; simp at hg
  | case2 e f rest _ span ih =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact (List.takeWhile_sublist _).map _
    · exact (ih g hg).trans (((List.drop_sublist _ _).map _).trans (List.sublist_cons_self _ _))
  | case3 e f rest _ ih =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp
    · simp only [List.map_cons]; exact (ih g hg).cons _

/-- **A group of simple operands is a sublist of the operands.** -/
theorem simpleGroups_sublist {o : Ops} {fs ps : List SmtTerm} {next : SmtTerm → List SmtTerm} {g : List SmtTerm}
    (hg : g ∈ simpleGroups o fs ps next) : g.Sublist ps := by
  unfold simpleGroups at hg
  have := group_sublist o _ g hg
  rwa [facts_fst] at this


theorem free_of_letMarks {P : SmtTerm → Prop} {c m : SmtTerm} (h : Free P c) (hm : m ∈ letMarks c) : Free P m := by
  unfold letMarks at hm
  split at hm
  · simp only [List.mem_singleton] at hm; subst hm; exact h.arg (by simp [argsOf])
  · obtain ⟨q, hq, hqm⟩ := List.mem_filterMap.mp hm
    split at hqm
    · cases hqm; exact (free_andParts h _ hq).arg (by simp [argsOf])
    · cases hqm

/-! ## The measures that the generator doesn't raise -/

/-- **What a measure `μ` of terms needs for `rec` to give back no bigger terms than it is given**: constants
cost at most one and every term at least one; an operand costs no more than its term; an operation of operands
that `rec` made, each no bigger than the operand it is made of, costs no more than the operation of these
(but for conjunctions and disjunctions, which `rec` reads by their groups of operands); replacing the mark of a
let variable by a constant raises no cost; `andC` and `orC` of a group of operands cost no more than the
conjunction or the disjunction, or the implication that is read as a disjunction, and neither do `andOf` and
`orOf` of all its operands (the floor); `impliesC` of what `rec` makes of the operands of an implication costs
no more than the implication; and `andC` of terms that cost no more than the conjuncts that `rec` reads out of
the body of a quantifier, or than one, costs no more than the quantifier. -/
structure SizeOk (o : Ops) (μ : SmtTerm → Nat) : Prop where
  const : ∀ s T, μ (.UConst s T) ≤ 1
  bool : ∀ b, μ (.Boolean b) ≤ 1
  pos : ∀ t, 1 ≤ μ t
  arg : ∀ t a, a ∈ argsOf t → μ a ≤ μ t
  op : ∀ t as, o.special t = false → (∀ x y, t ≠ .and x y) → (∀ x y, t ≠ .or x y) →
    List.Forall₂ (fun a a' => Sites.Run o a a' ∧ μ a' ≤ μ a) (argsOf t) as → μ (withArgsOf t as) ≤ μ t
  repl : ∀ m s T k t, (letVarOf m).isSome = true → Headless o (.UConst s T) → μ (replaceT m (.UConst s T) k t) ≤ μ t
  andG : ∀ x y g, g.Sublist (andParts (.and x y)) → μ (andC g) ≤ μ (.and x y)
  orG : ∀ x y g, g.Sublist (orParts (.or x y)) → μ (orC g) ≤ μ (.or x y)
  impG : ∀ l r g, g.Sublist [.not l, r] → μ (orC g) ≤ μ (.imp l r)
  andFloor : ∀ x y, μ (andOf (andParts (.and x y))) ≤ μ (.and x y)
  orFloor : ∀ x y, μ (orOf (orParts (.or x y))) ≤ μ (.or x y)
  impFloor : ∀ l r, μ (orOf [.not l, r]) ≤ μ (.imp l r)
  implies : ∀ l r l' r', μ l' ≤ μ l → μ r' ≤ μ r → μ (impliesC 1000 l' r') ≤ μ (.imp l r)
  quant : ∀ e (mf : SmtTerm → Bool) (ys : List SmtTerm), isForall e = true →
    List.Forall₂ (fun c y => μ y ≤ max 1 (μ c)) (guardedConjs mf [] (andParts (forallVars e).2)) ys →
      μ (andC ys) ≤ μ e

section
variable {o : Ops} {μ : SmtTerm → Nat} (hμ : SizeOk o μ)
  (hfresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T)
include hμ hfresh

theorem SizeOk.fresh_le (n : Nat) (pfx : String) (T : SmtType) (t : SmtTerm) : μ (o.fresh n pfx T) ≤ μ t := by
  obtain ⟨d, hd⟩ := hfresh n pfx T
  rw [hd]; exact Nat.le_trans (hμ.const _ _) (hμ.pos t)

theorem ao_fresh {pfx : String} {T : SmtType} {t : SmtTerm} : AllOut (G.fresh o pfx T) (μ · ≤ μ t) := fun s => by
  rw [run_fresh]; exact hμ.fresh_le hfresh _ _ _ _

theorem ao_floor {e t : SmtTerm} {T : SmtType} (h : μ e ≤ μ t) : AllOut (G.floor o e T) (μ · ≤ μ t) := by
  unfold G.floor
  refine ao_then fun _ => ?_
  split
  · exact ao_pure h
  · exact ao_fresh hμ hfresh

omit hfresh in
theorem ao_recOp {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hs : o.special e = false) (hA : ∀ x y, e ≠ .and x y) (hO : ∀ x y, e ≠ .or x y)
    (hr : ∀ a ∈ argsOf e, AllOut (r a) (fun a' => Sites.Run o a a' ∧ μ a' ≤ μ a)) :
    AllOut (recOp o r p fs e) (μ · ≤ μ e) := by
  unfold recOp mapArgsM
  refine ao_bind (Q := (μ · ≤ μ e)) (ao_bind (ao_mapM hr) fun as has => ao_pure (P := (μ · ≤ μ e)) (hμ.op e as hs hA hO has)) fun res hres => ?_
  split
  · split
    · exact ao_pure hres
    · split
      · exact ao_then fun _ => ao_pure hres
      · exact ao_pure hres
  · exact ao_pure hres

omit hfresh in
theorem ao_recTruth {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hs : o.special e = false) (hA : ∀ x y, e ≠ .and x y) (hO : ∀ x y, e ≠ .or x y)
    (hr : ∀ a ∈ argsOf e, AllOut (r a) (fun a' => Sites.Run o a a' ∧ μ a' ≤ μ a)) :
    AllOut (recTruth o r rq p fs e pol) (μ · ≤ μ e) := by
  unfold recTruth
  refine ao_bind (ao_recOp hμ hs hA hO hr) fun call hc => ?_
  split
  · exact ao_pure hc
  · split
    · exact ao_then fun _ => ao_then fun _ => ao_pure hc
    · exact ao_then fun _ => ao_then fun _ => ao_pure hc
    · exact ao_then fun _ => ao_then fun _ => ao_then fun _ => ao_pure hc

theorem ao_recCons {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} :
    AllOut (recCons o r p fs e) (μ · ≤ μ e) := by
  unfold recCons
  refine ao_then fun res => ?_
  refine ao_bind (Q := (μ · ≤ μ e)) (ao_fresh hμ hfresh) fun v hv => ?_
  refine ao_then fun _ => ao_then fun _ => ao_then fun _ => ?_
  split
  · split
    · exact ao_pure hv
    · split
      · exact ao_then fun _ => ao_then fun _ => ao_pure hv
      · exact ao_pure hv
  · exact ao_pure hv

theorem ao_recAnd {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {x y : SmtTerm} :
    AllOut (recAnd o n p fs (andParts (.and x y)) pol) (μ · ≤ μ (.and x y)) := by
  cases n with
  | zero => rw [recAnd]; exact ao_floor hμ hfresh (hμ.andFloor x y)
  | succ n =>
    rw [recAnd]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs (andParts (.and x y)) conjunctsF).map andC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      exact ao_pure (hμ.andG x y g (simpleGroups_sublist hg))
    · exact ao_bind (ao_fresh hμ hfresh) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

theorem ao_recOr {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {x y : SmtTerm} :
    AllOut (recOr o n p fs (orParts (.or x y)) pol) (μ · ≤ μ (.or x y)) := by
  cases n with
  | zero => rw [recOr]; exact ao_floor hμ hfresh (hμ.orFloor x y)
  | succ n =>
    rw [recOr]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs (orParts (.or x y)) negatedF).map orC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      exact ao_pure (hμ.orG x y g (simpleGroups_sublist hg))
    · exact ao_bind (ao_fresh hμ hfresh) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

theorem ao_recOrImp {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {l r : SmtTerm} :
    AllOut (recOr o n p fs [.not l, r] pol) (μ · ≤ μ (.imp l r)) := by
  cases n with
  | zero => rw [recOr]; exact ao_floor hμ hfresh (hμ.impFloor l r)
  | succ n =>
    rw [recOr]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs [.not l, r] negatedF).map orC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      exact ao_pure (hμ.impG l r g (simpleGroups_sublist hg))
    · exact ao_bind (ao_fresh hμ hfresh) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

theorem ao_recForall (hlift : ∀ e, o.liftAsm e = ([], e)) {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm}
    {p e : SmtTerm} {pol : Option Bool} (hf : isForall e = true)
    (hle : LetsOk o e) (hr : ∀ c pol', LetsOk o c → AllOut (r p c pol') (μ · ≤ μ c)) :
    AllOut (recForall o r p e pol) (μ · ≤ μ e) := by
  unfold recForall
  rw [hlift]
  simp only [List.mapM_nil, pure_bind]
  generalize hfv : forallVars e = vb
  obtain ⟨vs, b'⟩ := vb
  have hlb : LetsOk o b' := by have := free_forallVars _ hle; rw [hfv] at this; exact this
  dsimp only
  refine ao_bind (ao_mapM (R := fun ca y => μ y ≤ max 1 (μ ca.1)) fun ca hca => ?_) fun res hres => ao_pure ?_
  · have hlc : LetsOk o ca.1 :=
      forallConjuncts_closed argClosed_free (fun _ _ => letsOk_imp) (fun _ => letsOk_andC) hlb _ hca
    obtain ⟨c, args⟩ := ca
    dsimp only at hlc ⊢
    split
    · exact ao_mono (hr c pol hlc) fun _ h => Nat.le_trans h (Nat.le_max_right _ _)
    · split
      · exact ao_then fun _ => ao_pure (Nat.le_trans (hμ.bool true) (Nat.le_max_left _ _))
      · refine ao_bind (Q := (μ · ≤ μ (.Boolean true))) (ao_fresh hμ hfresh) fun i hi => ?_
        ao_rest (Nat.le_trans hi (Nat.le_trans (hμ.bool true) (Nat.le_max_left _ _)))
      · refine ao_bind (Q := (μ · ≤ μ (.Boolean true))) (ao_fresh hμ hfresh) fun i hi => ?_
        ao_rest (Nat.le_trans hi (Nat.le_trans (hμ.bool true) (Nat.le_max_left _ _)))
  · refine hμ.quant e (fun e => o.partialFns && !o.pureE e) res hf ?_
    rw [hfv]
    unfold forallConjuncts at hres
    exact List.forall₂_map_left_iff.mp hres

end

/-! ## The generator -/

section
variable {o : Ops} (hO : Hyp o) {μ : SmtTerm → Nat} (hμ : SizeOk o μ)
include hO hμ

omit hμ in
/-- The constants that `rec` gives back of a term whose constants are no functions of calls (`Bare`) are no
functions of calls either (`rec_argConsts`). -/
theorem ao_rec_headless (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (v : SmtTerm) (pol : Option Bool) (hv : Bare o v) :
    AllOut (rec o n p fs v pol) (fun re => ∀ s T, re = .UConst s T → Headless o re) := by
  have hQm : QMono (fun _ u => Headless o u) := fun _ _ _ _ h => h
  have hQf : QFresh o (fun _ u => Headless o u) := fun j pfx T _ _ => hO.freshHead j pfx T
  have h := (rec_argConsts hQm hO.freshSort hQf hO.freshInj hO.noLift hO.noQuotArg n).1 p fs v pol 0
    (fun u hu => by have := free_constIn hv hu.constIn; exact Classical.not_not.mp this)
  intro st s T hre
  have := (h st (Nat.zero_le _)).2 (.UConst s T) (hre ▸ .here)
  rw [hre]; exact this

omit hμ in
theorem ao_letBound_headless {p re : SmtTerm} (hre : ∀ s T, re = .UConst s T → Headless o re) :
    AllOut (letBound o p re) (fun bd => ∃ s T, bd = .UConst s T ∧ Headless o bd) := by
  unfold letBound
  split
  · exact ao_pure ⟨_, _, rfl, hre _ _ rfl⟩
  · refine ao_bind (Q := fun lt => ∃ s T, lt = .UConst s T ∧ Headless o lt) (fun st => ?_) fun lt hlt =>
      ao_then fun _ => ao_then fun _ => ao_pure hlt
    rw [run_fresh]
    obtain ⟨d, hd⟩ := hO.freshSort st.next "lt" (o.sortOf re)
    exact ⟨d, _, hd, hO.freshHead _ _ _⟩

set_option maxHeartbeats 1000000 in
/-- **What `rec` gives back is no bigger than what it is given**, for a measure that the generator's
constructions don't raise (`SizeOk`), where the values of the lets are no functions of calls (`LetsOk`), so
that the symbols that the lets are replaced by make no call. -/
theorem rec_outSize : ∀ n : Nat,
    (∀ p fs e pol, LetsOk o e → AllOut (rec o n p fs e pol) (μ · ≤ μ e)) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, LetsOk o m) → LetsOk o b → AllOut (recLets o n p fs ms b pol) (μ · ≤ μ b))
  | 0 => ⟨fun p fs e pol _ => by rw [rec]; exact ao_floor hμ hO.freshSort (Nat.le_refl _),
      fun p fs ms b pol _ _ => by rw [recLets]; exact ao_floor hμ hO.freshSort (Nat.le_refl _)⟩
  | n + 1 => by
    obtain ⟨ihrec, ihlets⟩ := rec_outSize n
    have hfresh := hO.freshSort
    have harg : ∀ p fs pol (e : SmtTerm), LetsOk o e → ∀ a ∈ argsOf e,
        AllOut (rec o n p fs a pol) (fun a' => Sites.Run o a a' ∧ μ a' ≤ μ a) :=
      fun p fs pol _ he a ha s => ⟨⟨n, p, fs, pol, s, rfl⟩, ihrec p fs a pol (Free.arg he ha) s⟩
    refine ⟨fun p fs e pol he => ?_, fun p fs ms b pol hms hb => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact ao_then fun _ => ao_pure (Nat.le_refl _)
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.not_eq_true] at hs
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        have hbe : b ∈ argsOf e := by
          unfold assumeOf at hab
          split at hab
          · cases hab; simp [argsOf]
          · cases hab
        have hB : AllOut (rec o n p fs b pol) (μ · ≤ μ e) :=
          ao_mono (ihrec p fs b pol (Free.arg he hbe)) fun _ h => Nat.le_trans h (hμ.arg _ _ hbe)
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact ao_then fun _ => ao_pure (Nat.le_refl _)
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · ao_rest hB
          · split
            · ao_rest hB
            · ao_rest hB
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        unfold letOf at hl
        split at hl
        · rename_i c b' el
          split_ifs at hl
          cases hl
          have hc : LetsOk o c := Free.arg (a := c) (Free.arg (a := .xor c (.Boolean true)) he (by simp [argsOf])) (by simp [argsOf])
          exact ao_mono (ihlets p fs _ _ pol (fun m hm => free_of_letMarks hc hm) (Free.arg (a := b) he (by simp [argsOf])))
            fun _ h => Nat.le_trans h (hμ.arg _ b (by simp [argsOf]))
        · cases hl
      | none =>
      dsimp only
      cases e
      all_goals dsimp only
      all_goals try (
        unfold recTail
        split
        · rename_i x hx; rw [hO.noQuotArg] at hx; cases hx
        · split
          · exact ao_recTruth hμ hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) (harg p fs none _ he)
          · split
            · exact ao_recCons hμ hfresh
            · exact ao_recOp hμ hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) (harg p fs none _ he))
      case eq a b =>
        cases hq : o.quotEq (.eq a b)
        · dsimp only
          unfold recTail
          split
          · rename_i x hx; rw [hO.noQuotArg] at hx; cases hx
          · split
            · exact ao_recTruth hμ hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) (harg p fs none _ he)
            · split
              · exact ao_recCons hμ hfresh
              · exact ao_recOp hμ hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) (harg p fs none _ he)
        · dsimp only
          refine ao_then fun _ => ao_then fun _ => ao_bind (Q := (μ · ≤ μ (.eq a b))) (ao_fresh hμ hfresh) fun qe hqe => ?_
          ao_rest hqe
      case not x =>
        split
        · exact ao_recForall hμ hfresh hO.noLift (by assumption) he fun c pol' hc => ihrec p fs c pol' hc
        · exact ao_bind (harg p fs _ (.not x) he x (by simp [argsOf])) fun x' hx' =>
          ao_pure (hμ.op (.not x) [x'] hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) (.cons hx' .nil))
      case imp l r =>
        split
        · exact ao_recOrImp hμ hfresh
        · exact ao_bind (ihrec p fs l none (Free.arg he (by simp [argsOf]))) fun l' hl' =>
            ao_bind (ihrec p fs r none (Free.arg he (by simp [argsOf]))) fun r' hr' =>
            ao_pure (hμ.implies l r l' r' hl' hr')
      case and x y => exact ao_recAnd hμ hfresh
      case or x y => exact ao_recOr hμ hfresh
      case ite c t el =>
        split
        · exact ao_pure (Nat.le_refl _)
        · refine ao_then fun _ => ao_then fun _ => ao_bind (Q := (μ · ≤ μ (.ite c t el))) (ao_fresh hμ hfresh) fun r hr => ?_
          ao_rest hr
    · cases ms with
      | nil => rw [recLets]; exact ihrec p fs b pol hb
      | cons m ms =>
        rw [recLets]
        split
        · exact ihlets p fs ms b pol (fun m' hm' => hms m' (by simp [hm'])) hb
        · rename_i x v hm
          have hv : Bare o v := by
            have := Free.not (hms m (by simp))
            by_contra hn; exact this ⟨x, v, hm, hn⟩
          refine ao_bind (ao_rec_headless hO n p fs v none hv) fun re hre =>
            ao_bind (ao_letBound_headless hO hre) fun bd hbd => ?_
          obtain ⟨s, T, rfl, hbh⟩ := hbd
          have hbB : Bare o (.UConst s T) := Free.mk (fun h => h hbh) (by simp [argsOf]) (by simp [bodiesOf])
          exact ao_mono (ihlets p fs ms _ pol (fun m' hm' => hms m' (by simp [hm']))
              (letsOk_replaceT hO ⟨s, T, rfl⟩ hbB 1000 hb))
            fun _ h => Nat.le_trans h (hμ.repl m s T 1000 b (by rw [hm]; rfl) hbh)

/-- **`rec_outSize` in the style of `rec_argConsts`**: from any state, the runs make no fewer symbols, and
give back no bigger terms than they are given. -/
theorem rec_outSize_nk (n : Nat) :
    (∀ p fs e pol L, LetsOk o e → NK L (rec o n p fs e pol) (μ · ≤ μ e)) ∧
    (∀ p fs ms b pol L, (∀ m ∈ ms, LetsOk o m) → LetsOk o b → NK L (recLets o n p fs ms b pol) (μ · ≤ μ b)) := by
  obtain ⟨hrec, hlets, -⟩ := rk_levels hO.freshSort hO.freshInj n
  obtain ⟨hr, hl⟩ := rec_outSize hO hμ n
  exact ⟨fun p fs e pol L he s hs => ⟨((nk_of o (hrec p fs e pol).gen) s hs).1, hr p fs e pol he s⟩,
    fun p fs ms b pol L hms hb s hs => ⟨((nk_of o (hlets p fs ms b pol).gen) s hs).1, hl p fs ms b pol hms hb s⟩⟩

/-- **What the generator makes of a source is no bigger than it**, where the values of its lets are no
functions of calls. -/
theorem Sites.Out.size_le {x c : SmtTerm} (hx : LetsOk o x) (h : Sites.Out o x c) : μ c ≤ μ x := by
  obtain ⟨n, p, fs, pol, st, -, rfl⟩ := h
  exact (rec_outSize hO hμ n).1 p fs x pol hx st

end

/-! ## `outCost` is a measure that the generator doesn't raise -/

section
variable {α : Type}

theorem sum_le_of_sublist {f : α → Nat} {l₁ l₂ : List α} (h : l₁.Sublist l₂) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem map_sum_le {f g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp); have := map_sum_le (l := l) fun b hb => h b (by simp [hb]); omega

theorem length_le_sum {g : α → Nat} : ∀ (l : List α), l.length ≤ (l.map fun x => 1 + g x).sum
  | [] => Nat.le_refl _
  | a :: l => by simp only [List.length_cons, List.map_cons, List.sum_cons]; have := length_le_sum (g := g) l; omega

theorem forall₂_sum_le {β : Type} {R : α → β → Prop} {f : β → Nat} {K : Nat} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, a ∈ l → R a b → f b ≤ K) → (l'.map f).sum ≤ l.length * K
  | _, _, .nil, _ => by simp
  | a :: l, b :: l', .cons hab h, hK => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := hK a b (by simp) hab
    have := forall₂_sum_le h fun a' b' ha' hr => hK a' b' (by simp [ha']) hr
    omega

end

theorem forall₂_map_sum_le {R : SmtTerm → SmtTerm → Prop} {f : SmtTerm → Nat} :
    ∀ {l l' : List SmtTerm}, List.Forall₂ (fun a a' => R a a' ∧ f a' ≤ f a) l l' → (l'.map f).sum ≤ (l.map f).sum
  | _, _, .nil => Nat.le_refl _
  | _, _, .cons h hs => by simp only [List.map_cons, List.sum_cons]; have := forall₂_map_sum_le hs; have := h.2; omega

theorem guardedConjs_length {mf : SmtTerm → Bool} : ∀ (before ps : List SmtTerm),
    (guardedConjs mf before ps).length = ps.length
  | _, [] => rfl
  | before, c :: cs => by simp only [guardedConjs, List.length_cons]; rw [guardedConjs_length]

/-- A conjunct that `guardedConjs` makes is one of the conjuncts, or one of them under the conjunction of some
of the conjuncts. -/
theorem guardedConjs_shape {mf : SmtTerm → Bool} : ∀ (before ps : List SmtTerm) {c : SmtTerm},
    c ∈ guardedConjs mf before ps →
      c ∈ ps ∨ ∃ bs q, c = .imp (andC bs) q ∧ bs.Sublist (before ++ ps) ∧ q ∈ ps
  | _, [], c, h => by simp [guardedConjs] at h
  | before, c0 :: cs, c, h => by
    simp only [guardedConjs, List.mem_cons] at h
    rcases h with rfl | h
    · split
      · exact .inl (by simp)
      · exact .inr ⟨before.filter mf, c0, rfl, (List.filter_sublist).trans (List.sublist_append_left _ _), by simp⟩
    · rcases guardedConjs_shape (before ++ [c0]) cs h with h | ⟨bs, q, rfl, hbs, hq⟩
      · exact .inl (by simp [h])
      · exact .inr ⟨bs, q, rfl, by simpa using hbs, by simp [hq]⟩

theorem glueW_pos (t : SmtTerm) : 1 ≤ glueW t := by unfold glueW; split <;> omega

theorem glueW_and_le (x y : SmtTerm) : glueW (.and x y) ≤ 3 := by unfold glueW; split <;> first | omega | simp_all

theorem glueW_or_le (x y : SmtTerm) : glueW (.or x y) ≤ 3 := by unfold glueW; split <;> first | omega | simp_all

theorem glueW_and_other {x y : SmtTerm} (h1 : ∀ a b, y ≠ .and a b) (h2 : y ≠ .Boolean true) :
    glueW (.and x y) = 3 := by
  cases y
  case and a b => exact absurd rfl (h1 a b)
  case Boolean v => cases v; rfl; exact absurd rfl h2
  all_goals rfl

theorem glueW_or_other {x y : SmtTerm} (h1 : ∀ a b, y ≠ .or a b) (h2 : y ≠ .Boolean false) :
    glueW (.or x y) = 3 := by
  cases y
  case or a b => exact absurd rfl (h1 a b)
  case Boolean v => cases v; exact absurd rfl h2; rfl
  all_goals rfl

/-- The operation of a term but a conjunction or a disjunction weighs as the term, of any operands. -/
theorem glueW_withArgsOf {t : SmtTerm} (as : List SmtTerm) (hA : ∀ x y, t ≠ .and x y) (hO : ∀ x y, t ≠ .or x y) :
    glueW (withArgsOf t as) = glueW t := by
  cases t <;> first | exact absurd rfl (hA _ _) | exact absurd rfl (hO _ _) | rfl

section
variable {o : Ops} {C : SmtTerm → Nat → Nat}

theorem outCost_pos (t : SmtTerm) : 1 ≤ outCost o C t := by
  rw [outCost_eq]; have := glueW_pos t; omega

theorem outCost_arg {t a : SmtTerm} (h : a ∈ argsOf t) : outCost o C a ≤ outCost o C t := by
  rw [outCost_eq o C t]
  have := le_sum_of_mem (List.mem_map_of_mem (f := outCost o C) h)
  omega

theorem termSize_le_outCost (t : SmtTerm) : termSize t ≤ outCost o C t := by
  rw [termSize_eq, outCost_eq]
  have := glueW_pos t
  have : ((argsOf t).map termSize).sum ≤ ((argsOf t).map (outCost o C)).sum :=
    map_sum_le fun a ha => have : sizeOf a < sizeOf t := argsOf_lt ha; termSize_le_outCost a
  omega
termination_by sizeOf t

variable (hO : Hyp o)
include hO

theorem outCost_of_nonApp {t : SmtTerm} (hA : ∀ f a, t ≠ .Apply f a) :
    outCost o C t = glueW t + ((argsOf t).map (outCost o C)).sum +
      ((bodiesOf t).map fun b => (outCost o C b + 1) * (2 * outCost o C b + 8)).sum := by
  rw [outCost_eq, hO.not_call hA]; simp

theorem outCost_and (x y : SmtTerm) : outCost o C (.and x y) = glueW (.and x y) + outCost o C x + outCost o C y := by
  rw [outCost_of_nonApp hO fun _ _ h => by cases h]; simp [argsOf, bodiesOf]; omega

theorem outCost_or (x y : SmtTerm) : outCost o C (.or x y) = glueW (.or x y) + outCost o C x + outCost o C y := by
  rw [outCost_of_nonApp hO fun _ _ h => by cases h]; simp [argsOf, bodiesOf]; omega

theorem outCost_imp (x y : SmtTerm) : outCost o C (.imp x y) = 4 + outCost o C x + outCost o C y := by
  rw [outCost_of_nonApp hO fun _ _ h => by cases h]; simp [argsOf, bodiesOf, glueW]; omega

theorem outCost_not (x : SmtTerm) : outCost o C (.not x) = 1 + outCost o C x := by
  rw [outCost_of_nonApp hO fun _ _ h => by cases h]; simp [argsOf, bodiesOf, glueW]

theorem outCost_bool (b : Bool) : outCost o C (.Boolean b) = 1 := by
  rw [outCost_of_nonApp hO fun _ _ h => by cases h]; simp [argsOf, bodiesOf, glueW]

theorem outCost_uconst (s : native_String) (T : SmtType) : outCost o C (.UConst s T) = 1 := by
  rw [outCost_of_nonApp hO fun _ _ h => by cases h]; simp [argsOf, bodiesOf, glueW]

theorem outCost_exists (x : native_String) (T : SmtType) (b : SmtTerm) :
    outCost o C (.exists x T b) = 1 + (outCost o C b + 1) * (2 * outCost o C b + 8) := by
  rw [outCost_of_nonApp hO fun _ _ h => by cases h]; simp [argsOf, bodiesOf, glueW]

theorem outCost_foldr_and : ∀ (xs : List SmtTerm),
    outCost o C (xs.foldr .and (.Boolean true)) = 1 + (xs.map fun x => 1 + outCost o C x).sum
  | [] => outCost_bool hO true
  | x :: xs => by
    have hw : glueW (.and x (xs.foldr .and (.Boolean true))) = 1 := by cases xs <;> rfl
    rw [List.foldr_cons, outCost_and hO, hw, outCost_foldr_and xs]
    simp only [List.map_cons, List.sum_cons]; omega

theorem outCost_foldr_or : ∀ (xs : List SmtTerm),
    outCost o C (xs.foldr .or (.Boolean false)) = 1 + (xs.map fun x => 1 + outCost o C x).sum
  | [] => outCost_bool hO false
  | x :: xs => by
    have hw : glueW (.or x (xs.foldr .or (.Boolean false))) = 1 := by cases xs <;> rfl
    rw [List.foldr_cons, outCost_or hO, hw, outCost_foldr_or xs]
    simp only [List.map_cons, List.sum_cons]; omega

omit hO in
theorem andParts_nil {y : SmtTerm} (h : andParts y = []) : y = .Boolean true := by
  cases y <;> simp_all [andParts]
  rename_i v; cases v <;> simp_all [andParts]

omit hO in
theorem orParts_nil {y : SmtTerm} (h : orParts y = []) : y = .Boolean false := by
  cases y <;> simp_all [orParts]
  rename_i v; cases v <;> simp_all [orParts]

/-- The operands of a conjunction cost less than it, each with one more. -/
theorem andParts_and_sum : ∀ (x y : SmtTerm),
    ((andParts (.and x y)).map fun q => 1 + outCost o C q).sum + 1 ≤ outCost o C (.and x y)
  | x, y => by
    show ((x :: andParts y).map fun q => 1 + outCost o C q).sum + 1 ≤ _
    rw [outCost_and hO]
    simp only [List.map_cons, List.sum_cons]
    by_cases hA : ∃ a b, y = .and a b
    · obtain ⟨a, b, rfl⟩ := hA
      have ih := andParts_and_sum a b
      have hw : glueW (.and x (.and a b)) = 1 := rfl
      omega
    by_cases hT : y = .Boolean true
    · subst hT
      have hw : glueW (.and x (.Boolean true)) = 1 := rfl
      simp [andParts, outCost_bool hO]; omega
    have hw := glueW_and_other (x := x) (fun a b h => hA ⟨a, b, h⟩) hT
    rcases andParts_cases' y with hy | hy | ⟨a, b, rfl⟩
    · exact absurd (andParts_nil hy) hT
    · rw [hy]; simp; omega
    · exact absurd ⟨a, b, rfl⟩ hA
termination_by _ y => sizeOf y

theorem orParts_or_sum : ∀ (x y : SmtTerm),
    ((orParts (.or x y)).map fun q => 1 + outCost o C q).sum + 1 ≤ outCost o C (.or x y)
  | x, y => by
    show ((x :: orParts y).map fun q => 1 + outCost o C q).sum + 1 ≤ _
    rw [outCost_or hO]
    simp only [List.map_cons, List.sum_cons]
    by_cases hA : ∃ a b, y = .or a b
    · obtain ⟨a, b, rfl⟩ := hA
      have ih := orParts_or_sum a b
      have hw : glueW (.or x (.or a b)) = 1 := rfl
      omega
    by_cases hT : y = .Boolean false
    · subst hT
      have hw : glueW (.or x (.Boolean false)) = 1 := rfl
      simp [orParts, outCost_bool hO]; omega
    have hw := glueW_or_other (x := x) (fun a b h => hA ⟨a, b, h⟩) hT
    rcases orParts_cases' y with hy | hy | ⟨a, b, rfl⟩
    · exact absurd (orParts_nil hy) hT
    · rw [hy]; simp; omega
    · exact absurd ⟨a, b, rfl⟩ hA
termination_by _ y => sizeOf y

theorem andParts_sum_le (t : SmtTerm) : ((andParts t).map fun q => 1 + outCost o C q).sum ≤ outCost o C t + 1 := by
  rcases andParts_cases' t with h | h | ⟨x, y, rfl⟩
  · rw [h]; simp
  · rw [h]; simp; omega
  · have := andParts_and_sum hO (C := C) x y; omega

theorem orParts_sum_le (t : SmtTerm) : ((orParts t).map fun q => 1 + outCost o C q).sum ≤ outCost o C t + 1 := by
  rcases orParts_cases' t with h | h | ⟨x, y, rfl⟩
  · rw [h]; simp
  · rw [h]; simp; omega
  · have := orParts_or_sum hO (C := C) x y; omega

theorem andFlat_sum_le (q : SmtTerm) : ((andFlat q).map fun x => 1 + outCost o C x).sum ≤ 1 + outCost o C q := by
  unfold andFlat
  split
  · rename_i x y
    have := andParts_and_sum hO (C := C) x y; omega
  · simp

theorem orFlat_sum_le (q : SmtTerm) : ((orFlat q).map fun x => 1 + outCost o C x).sum ≤ 1 + outCost o C q := by
  unfold orFlat
  split
  · rename_i x y
    have := orParts_or_sum hO (C := C) x y; omega
  · simp

/-- **`andC` costs at most one more than its operands, each with one more.** -/
theorem outCost_andC_le (L : List SmtTerm) :
    outCost o C (andC L) ≤ 1 + (L.map fun x => 1 + outCost o C x).sum := by
  have hfl : ((L.flatMap andFlat).map fun x => 1 + outCost o C x).sum ≤ (L.map fun x => 1 + outCost o C x).sum := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have := andFlat_sum_le hO (C := C) q; omega
  have hsub := simpler_sublist (.Boolean true) (.Boolean false) (L.flatMap andFlat)
  rw [andC_eq]
  generalize simpler (.Boolean true) (.Boolean false) (L.flatMap andFlat) = S at hsub ⊢
  have hS := sum_le_of_sublist (f := fun x => 1 + outCost o C x) hsub
  rcases S with _ | ⟨z, _ | ⟨z2, zs⟩⟩
  · simp only [outCost_bool hO]; omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hS ⊢; omega
  · show outCost o C ((z :: z2 :: zs).foldr .and (.Boolean true)) ≤ _
    rw [outCost_foldr_and hO]; omega

theorem outCost_orC_le (L : List SmtTerm) :
    outCost o C (orC L) ≤ 1 + (L.map fun x => 1 + outCost o C x).sum := by
  have hfl : ((L.flatMap orFlat).map fun x => 1 + outCost o C x).sum ≤ (L.map fun x => 1 + outCost o C x).sum := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have := orFlat_sum_le hO (C := C) q; omega
  have hsub := simpler_sublist (.Boolean false) (.Boolean true) (L.flatMap orFlat)
  rw [orC_eq]
  generalize simpler (.Boolean false) (.Boolean true) (L.flatMap orFlat) = S at hsub ⊢
  have hS := sum_le_of_sublist (f := fun x => 1 + outCost o C x) hsub
  rcases S with _ | ⟨z, _ | ⟨z2, zs⟩⟩
  · simp only [outCost_bool hO]; omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hS ⊢; omega
  · show outCost o C ((z :: z2 :: zs).foldr .or (.Boolean false)) ≤ _
    rw [outCost_foldr_or hO]; omega

/-- **`impliesC` costs no more than the implication.** -/
theorem outCost_impliesC_le : ∀ (n : Nat) (l r : SmtTerm),
    outCost o C (impliesC n l r) ≤ 4 + outCost o C l + outCost o C r
  | 0, l, r => by rw [impliesC, outCost_imp hO]
  | n + 1, l, r => by
    unfold impliesC
    split
    · rw [outCost_bool hO]; omega
    · rw [outCost_bool hO]; omega
    · omega
    · rw [outCost_not hO]; omega
    · have aux : ∀ l1 l2 r2, outCost o C (impliesC n (andC [l1, l2]) r2) ≤ 4 + outCost o C l1 + outCost o C (.imp l2 r2) := by
        intro l1 l2 r2
        have h1 := outCost_impliesC_le n (andC [l1, l2]) r2
        have h2 := outCost_andC_le hO (C := C) [l1, l2]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
        rw [outCost_imp hO]; omega
      exact aux _ _ _
    · rw [outCost_imp hO]

/-- The chain of existentials of a quantifier costs more than its body. -/
theorem outCost_existsOf (P : SmtTerm) : ∀ vs : List (native_String × SmtType),
    outCost o C P + 1 ≤ outCost o C (existsOf vs (.not P))
  | [] => by simp only [existsOf, List.foldr_nil]; rw [outCost_not hO]; omega
  | (x, T) :: vs => by
    have ih := outCost_existsOf P vs
    have h : existsOf ((x, T) :: vs) (.not P) = .exists x T (existsOf vs (.not P)) := rfl
    rw [h, outCost_exists hO]
    have : outCost o C (existsOf vs (.not P)) + 1 ≤
        (outCost o C (existsOf vs (.not P)) + 1) * (2 * outCost o C (existsOf vs (.not P)) + 8) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- **The parts of the body of a quantifier that `rec` gives back cost no more than the quantifier.** -/
theorem outCost_quant (e : SmtTerm) (mf : SmtTerm → Bool) (ys : List SmtTerm) (hf : isForall e = true)
    (hys : List.Forall₂ (fun c y => outCost o C y ≤ max 1 (outCost o C c))
      (guardedConjs mf [] (andParts (forallVars e).2)) ys) :
    outCost o C (andC ys) ≤ outCost o C e := by
  obtain ⟨⟨vs, P0⟩, hq⟩ := Option.isSome_iff_exists.mp hf
  rw [forallVars_of_some hq] at hys
  obtain ⟨rfl, hne⟩ := asForall_eq hq
  match vs, hne with
  | (x, T) :: vs, _ =>
  show _ ≤ outCost o C (.not (.exists x T (existsOf vs (.not P0))))
  generalize hB : existsOf vs (.not P0) = B
  have hPB := outCost_existsOf hO (o := o) (C := C) P0 vs
  rw [hB] at hPB
  generalize hP : andParts P0 = P at hys
  let S := (P.map fun q => 1 + outCost o C q).sum
  have hSb : S ≤ outCost o C B := by
    have h1 := andParts_sum_le hO (o := o) (C := C) P0
    rw [hP] at h1; omega
  have hc : ∀ c ∈ guardedConjs mf [] P, outCost o C c ≤ 5 + 2 * S := by
    intro c hc
    rcases guardedConjs_shape [] P hc with hc | ⟨bs, q, rfl, hbs, hq⟩
    · have := le_sum_of_mem (List.mem_map_of_mem (f := fun q => 1 + outCost o C q) hc); omega
    · have h1 := outCost_andC_le hO (o := o) (C := C) bs
      have h2 := sum_le_of_sublist (f := fun q => 1 + outCost o C q) (by simpa using hbs)
      have h3 := le_sum_of_mem (List.mem_map_of_mem (f := fun q => 1 + outCost o C q) hq)
      rw [outCost_imp hO]; omega
  have hsum := forall₂_sum_le (K := 6 + 2 * S) (f := fun y => 1 + outCost o C y) hys fun c y hc' hr => by
    have := hc c hc'; have : max 1 (outCost o C c) ≤ 5 + 2 * S := Nat.max_le.mpr ⟨by omega, this⟩; omega
  rw [guardedConjs_length] at hsum
  have hlen : P.length ≤ S := length_le_sum P
  have h1 := outCost_andC_le hO (o := o) (C := C) ys
  rw [outCost_not hO, outCost_exists hO]
  have : P.length * (6 + 2 * S) ≤ (outCost o C B + 1) * (2 * outCost o C B + 8) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Where the arguments are made by `rec`, the operation is a call only where the term is, of the same
function. -/
theorem call_spine_out {t : SmtTerm} {as : List SmtTerm} (hchain : ∀ g b, t = .Apply g b → Chain o g)
    (has : List.Forall₂ (Sites.Run o) (argsOf t) as) (hc : o.call (withArgsOf t as) = true) :
    o.call t = true ∧ (spine (withArgsOf t as)).1 = (spine t).1 := by
  by_cases hA : ∃ g b, t = .Apply g b
  · obtain ⟨g, b, rfl⟩ := hA
    simp only [argsOf] at has
    cases has with
    | cons hg hb =>
      cases hb with
      | cons _ hn =>
        cases hn
        obtain ⟨n, p, fs, pol, st, rfl⟩ := hg
        simp only [withArgsOf, List.getD_cons_zero, List.getD_cons_succ] at hc ⊢
        rcases spine_rec hO n p fs g pol st (hchain g b rfl) with h | ⟨k, pfx, T, h⟩
        · exact ⟨by rw [← hc]; exact (hO.callHead _ _ _ _ h).symm, by simp only [spine, h]⟩
        · rw [hO.freshHead k pfx T _ _ h] at hc; cases hc
  · have hA' : ∀ g b, t ≠ .Apply g b := fun g b h => hA ⟨g, b, h⟩
    rw [hO.not_call fun g b h => ?_] at hc
    · cases hc
    obtain ⟨g', b', h'⟩ := withArgsOf_apply h
    exact hA' g' b' h'

variable (hC : ∀ F m m', m ≤ m' → C F m ≤ C F m')
include hC

/-- **An operation of operands that `rec` made, each no bigger, is no bigger**, where its function part is a chain
that `rec` keeps. -/
theorem outCost_op {t : SmtTerm} {as : List SmtTerm} (hchain : ∀ g b, t = .Apply g b → Chain o g)
    (hA : ∀ x y, t ≠ .and x y) (hOr : ∀ x y, t ≠ .or x y)
    (has : List.Forall₂ (fun a a' => Sites.Run o a a' ∧ outCost o C a' ≤ outCost o C a) (argsOf t) as) :
    outCost o C (withArgsOf t as) ≤ outCost o C t := by
  by_cases h0 : argsOf t = []
  · rw [withArgsOf_of_nil t as h0]
  have hl : as.length = (argsOf t).length := has.length_eq.symm
  have hargs := argsOf_withArgsOf t as hl
  have hne : argsOf (withArgsOf t as) ≠ [] := by
    rw [hargs]; intro h; subst h; exact h0 (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))
  have hsum := forall₂_map_sum_le has
  rw [outCost_eq o C (withArgsOf t as), outCost_eq o C t, hargs, bodiesOf_of_args hne, bodiesOf_of_args h0,
    glueW_withArgsOf as hA hOr]
  by_cases hc : o.call (withArgsOf t as) = true
  · obtain ⟨hct, hsp⟩ := call_spine_out hO hchain (has.imp fun _ _ h => h.1) hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hct), hsp]
    have := hC (spine t).1 _ _ hsum
    simp only [List.map_nil, List.sum_nil]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hc))]; simp only [List.map_nil, List.sum_nil]; omega

omit hO hC in
theorem glueW_replaceT {m bd : SmtTerm} (hm : (letVarOf m).isSome = true) (_hbd : ∃ s T, bd = .UConst s T)
    (k : Nat) (t : SmtTerm) : glueW (withArgsOf t ((argsOf t).map (replaceT m bd k))) ≤ glueW t := by
  have hbool : ∀ v, replaceT m bd k (.Boolean v) = .Boolean v := fun v => by
    rcases replaceT_cases (m := m) (bd := bd) (k := k) (t := .Boolean v) with ⟨h, -⟩ | ⟨k', h⟩
    · obtain ⟨x, y, v', w, rfl⟩ := letVarOf_isSome_shape hm; cases h
    · rw [h]; rfl
  by_cases hA : ∃ a b, t = .and a b
  · obtain ⟨a, b, rfl⟩ := hA
    show glueW (.and (replaceT m bd k a) (replaceT m bd k b)) ≤ _
    by_cases hb : ∃ b1 b2, b = .and b1 b2
    · obtain ⟨b1, b2, rfl⟩ := hb
      obtain ⟨k', hk⟩ := replaceT_and (bd := bd) hm (k := k) (a := b1) (b := b2)
      rw [hk]; exact glueW_pos _
    by_cases hT : b = .Boolean true
    · subst hT; rw [hbool]; exact Nat.le_of_eq rfl
    · rw [glueW_and_other (fun a' b' h => hb ⟨a', b', h⟩) hT]; exact glueW_and_le _ _
  by_cases hO' : ∃ a b, t = .or a b
  · obtain ⟨a, b, rfl⟩ := hO'
    show glueW (.or (replaceT m bd k a) (replaceT m bd k b)) ≤ _
    by_cases hb : ∃ b1 b2, b = .or b1 b2
    · obtain ⟨b1, b2, rfl⟩ := hb
      obtain ⟨k', hk⟩ := replaceT_or (bd := bd) hm (k := k) (a := b1) (b := b2)
      rw [hk]; exact glueW_pos _
    by_cases hT : b = .Boolean false
    · subst hT; rw [hbool]; exact Nat.le_of_eq rfl
    · rw [glueW_or_other (fun a' b' h => hb ⟨a', b', h⟩) hT]; exact glueW_or_le _ _
  rw [glueW_withArgsOf _ (fun a b h => hA ⟨a, b, h⟩) (fun a b h => hO' ⟨a, b, h⟩)]

/-- **Replacing the mark of a let variable by a constant that is the function of no call raises no cost.** -/
theorem outCost_replaceT {m : SmtTerm} {s : native_String} {T : SmtType} (hm : (letVarOf m).isSome = true)
    (hbh : Headless o (.UConst s T)) : ∀ (k : Nat) (t : SmtTerm), outCost o C (replaceT m (.UConst s T) k t) ≤ outCost o C t
  | k, t => by
    rcases replaceT_cases (m := m) (bd := .UConst s T) (k := k) (t := t) with ⟨-, h'⟩ | ⟨k', h'⟩
    · rw [h', outCost_uconst hO]; exact outCost_pos t
    rw [h']
    by_cases h0 : argsOf t = []
    · rw [h0, List.map_nil, withArgsOf_of_nil t [] h0]
    have hl : ((argsOf t).map (replaceT m (.UConst s T) k')).length = (argsOf t).length := by simp
    have hargs := argsOf_withArgsOf t _ hl
    have hne : argsOf (withArgsOf t ((argsOf t).map (replaceT m (.UConst s T) k'))) ≠ [] := by
      rw [hargs]; simpa using h0
    have hsum : (((argsOf t).map (replaceT m (.UConst s T) k')).map (outCost o C)).sum ≤
        ((argsOf t).map (outCost o C)).sum := by
      rw [List.map_map]
      exact map_sum_le fun a ha => have : sizeOf a < sizeOf t := argsOf_lt ha; outCost_replaceT hm hbh k' a
    have hg := glueW_replaceT hm ⟨s, T, rfl⟩ k' t
    rw [outCost_eq o C (withArgsOf t _), outCost_eq o C t, hargs, bodiesOf_of_args hne, bodiesOf_of_args h0]
    simp only [List.map_nil, List.sum_nil]
    by_cases hc : o.call (withArgsOf t ((argsOf t).map (replaceT m (.UConst s T) k'))) = true
    · -- a call of the replaced term is one of the term, of the same function
      have hApp : ∃ g c, t = .Apply g c := by
        by_contra hA
        rw [hO.not_call fun g b h => ?_] at hc
        · cases hc
        obtain ⟨g', b', h'⟩ := withArgsOf_apply h
        exact hA ⟨g', b', h'⟩
      obtain ⟨g, c, rfl⟩ := hApp
      simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ] at hc ⊢
      have hbl : argsOf (SmtTerm.UConst s T) = [] := rfl
      rcases spine_replaceT hbl k' g with h' | h' | h'
      · have hct : o.call (.Apply g c) = true := by rw [← hc]; exact (hO.callHead _ _ _ _ h').symm
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hct)]
        simp only [spine, h']
        simp only [argsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum ⊢
        have := hC (spine g).1 _ _ hsum
        simp only [withArgsOf, glueW] at hg ⊢
        omega
      · exact absurd hc (by rw [hbh _ _ h']; simp)
      · exact absurd hc (by rw [headless_of_ne hO h' _ _ rfl]; simp)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hc))]
      split <;> omega
termination_by _ t => sizeOf t

/-- **`outCost` is a measure that the generator doesn't raise**, for any cost of calls that is monotone in the cost
of their arguments. -/
theorem outCost_sizeOk : SizeOk o (outCost o C) where
  const s T := by rw [outCost_uconst hO]
  bool b := by rw [outCost_bool hO]
  pos := outCost_pos
  arg _ _ h := outCost_arg h
  op t as hs hA hOr has := outCost_op hO hC (fun g b h => by subst h; exact hO.chain g b hs) hA hOr has
  repl m s T k t hm hbh := outCost_replaceT hO hC hm hbh k t
  andG x y g hg := by
    have h1 := outCost_andC_le hO (o := o) (C := C) g
    have h2 := sum_le_of_sublist (f := fun q => 1 + outCost o C q) hg
    have h3 := andParts_and_sum hO (o := o) (C := C) x y
    omega
  orG x y g hg := by
    have h1 := outCost_orC_le hO (o := o) (C := C) g
    have h2 := sum_le_of_sublist (f := fun q => 1 + outCost o C q) hg
    have h3 := orParts_or_sum hO (o := o) (C := C) x y
    omega
  impG l r g hg := by
    have h1 := outCost_orC_le hO (o := o) (C := C) g
    have h2 := sum_le_of_sublist (f := fun q => 1 + outCost o C q) hg
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, outCost_not hO] at h2
    rw [outCost_imp hO]; omega
  andFloor x y := by
    show outCost o C ((x :: andParts y).foldr .and (.Boolean true)) ≤ _
    rw [outCost_foldr_and hO]
    have h := andParts_and_sum hO (o := o) (C := C) x y
    change ((x :: andParts y).map fun q => 1 + outCost o C q).sum + 1 ≤ _ at h
    omega
  orFloor x y := by
    show outCost o C ((x :: orParts y).foldr .or (.Boolean false)) ≤ _
    rw [outCost_foldr_or hO]
    have h := orParts_or_sum hO (o := o) (C := C) x y
    change ((x :: orParts y).map fun q => 1 + outCost o C q).sum + 1 ≤ _ at h
    omega
  impFloor l r := by
    show outCost o C ([.not l, r].foldr .or (.Boolean false)) ≤ _
    rw [outCost_foldr_or hO, outCost_imp hO]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, outCost_not hO]; omega
  implies l r l' r' hl hr := by
    have := outCost_impliesC_le hO (o := o) (C := C) 1000 l' r'
    rw [outCost_imp hO]; omega
  quant e mf ys hf hys := outCost_quant hO e mf ys hf hys

/-- **What the generator makes of a source costs no more than it.** -/
theorem Sites.Out.outCost_le {x c : SmtTerm} (hx : LetsOk o x) (h : Sites.Out o x c) : outCost o C c ≤ outCost o C x :=
  Sites.Out.size_le hO (outCost_sizeOk hO hC) hx h

/-- **A term with its operands made by the generator costs no more than the term** (`OutCost` of `budget_cost`),
where the term is no conjunction or disjunction, its function part, if an application, is a chain that `rec`
keeps, and the values of the lets in its operands are no functions of calls. -/
theorem outCost_withArgsOf_out {s : SmtTerm} {as : List SmtTerm} (hchain : ∀ g b, s = .Apply g b → Chain o g)
    (hA : ∀ x y, s ≠ .and x y) (hOr : ∀ x y, s ≠ .or x y) (hlets : ∀ a ∈ argsOf s, LetsOk o a)
    (has : List.Forall₂ (Sites.Out o) (argsOf s) as) : outCost o C (withArgsOf s as) ≤ outCost o C s := by
  refine outCost_op hO hC hchain hA hOr ?_
  have : ∀ {l l' : List SmtTerm}, (∀ a ∈ l, LetsOk o a) → List.Forall₂ (Sites.Out o) l l' →
      List.Forall₂ (fun a a' => Sites.Run o a a' ∧ outCost o C a' ≤ outCost o C a) l l' := by
    intro l l' hl h
    induction h with
    | nil => exact .nil
    | cons hab _ ih =>
      exact .cons ⟨hab.run, Sites.Out.outCost_le hO hC (hl _ (by simp)) hab⟩ (ih fun a ha => hl a (by simp [ha]))
  exact this hlets has

end

end Inox.Rules.Coverage.Gen
