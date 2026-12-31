/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Contract
public import Inox.Joined.HeldGraphEq
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Functions that read no representation have their results on the graph of the chosen members

The functions of `heldSet` (`Inox.Joined.heldOk`) select no representation of a quotient and call only
functions of `heldSet`, which holds the invariants of the sorts. Where a graph answers none of them and
no selection of a field that is no representation (`HeldBy`: the graph of the chosen members, where none
of them is answered by its results), each of their calls has on it the result that it has without a graph
(`fcall_held`). A law of such a function, which is of its results in the program, then holds of its calls
on that graph without answering it, as the encoder's `treeGet` and the invariant of its trees need where
no function is answered.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Joined

/-- The function `f` of `P` is of `heldSet`, whose functions are held (`heldOk`), and none of these is of
`A`. -/
def HeldBy (P : Program) (A : Id → Option (List Ty)) (f : Id) : Prop :=
  match P with
  | .Program fs cs ss _ _ _ => heldOk fs cs ss = true ∧ (heldSet fs cs ss).contains f = true ∧
      ∀ g, (heldSet fs cs ss).contains g = true → A g = none

/-- The decision of `HeldBy`. -/
def heldByB (P : Program) (A : Id → Option (List Ty)) (f : Id) : Bool :=
  match P with
  | .Program fs cs ss _ _ _ => heldOk fs cs ss && (heldSet fs cs ss).contains f &&
      (heldSet fs cs ss).all fun g => (A g).isNone

theorem heldByB_sound {P : Program} {A : Id → Option (List Ty)} {f : Id} (h : heldByB P A f = true) :
    HeldBy P A f := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [heldByB, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, h.1.2, fun g hg => h.2 g (List.contains_iff_mem.mp hg)⟩

theorem heldBy_none {P : Program} {A : Id → Option (List Ty)} {f : Id} (h : HeldBy P A f) : A f = none := by
  cases P with
  | Program fs cs ss is eqm ft => exact h.2.2 f h.2.1

theorem lookup_sort_named' {s : Id} {d : ADTSort} : ∀ {ss : List ADTSort},
    lookup_sort ss s = .Ok d → d ∈ ss ∧ ∃ xs inv eq, d = .Sort s xs inv eq
  | [], h => by simp [lookup_sort] at h
  | .Sort _ _ _ _ :: ss, h => by
    simp only [lookup_sort] at h
    split at h
    · next e => cases h; subst e; exact ⟨.head _, _, _, _, rfl⟩
    · exact ⟨.tail _ (lookup_sort_named' h).1, (lookup_sort_named' h).2⟩

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {eqm : FunctionEquality} {ft : FunctionTypes}

local notation "PP" => Program.Program fs cs ss is eqm ft

private theorem lookup_ctor_mem_h : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d a b :: cs, c, k, h => by
    rw [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem_h h)

/-- A field that `nonRep` accepts is no representation of a quotient. -/
theorem not_isRep_nonRep {s : Id} (h : nonRep cs ss s = true) : ¬ IsRep PP s := by
  rintro ⟨c, k, srt, T, h1, h2⟩
  have hm := lookup_ctor_mem_h h2
  simp only [sort_equality, h2] at h1
  split at h1
  · next xs inv eq hs =>
    obtain ⟨hd, _, _, _, he⟩ := lookup_sort_named' hs
    injection he with he; subst he
    simp only [nonRep, Bool.not_eq_true', List.any_eq_false] at h
    have := h _ hm
    simp only [beq_self_eq_true, Bool.true_and] at this
    exact this (List.any_eq_true.mpr ⟨_, hd, by simpa using h1⟩)
  · cases h1

/-- A function with a held body reads no representation. -/
theorem readFn_held {f : Id} (hB : heldOk fs cs ss = true)
    (hf : (heldSet fs cs ss).contains f = true) : readFn PP f = none := by
  simp only [readFn]
  split
  · next x tps pts r y sel hl =>
    have hb := held_body hB hf hl
    simp only [heldE, Bool.and_eq_true] at hb
    have hn := not_isRep_nonRep (fs := fs) (is := is) (eqm := eqm) (ft := ft) (heldIds_nonRep hb.1)
    simp [hn]
  · rfl

/-- The graph of the chosen members answers none of the held functions, where none of them is
answered by its results, and no selection of a field that is no representation. -/
theorem heldOn_classGraph {O : Oracle} {ch : Value → Value} {A : Id → Option (List Ty)}
    {F : Value → Prop} (hh : heldOk fs cs ss = true)
    (hA : ∀ g, (heldSet fs cs ss).contains g = true → A g = none) :
    HeldOn (classGraph O PP ch A F) fs cs ss := by
  refine ⟨fun f hf => ?_, fun s hs => ?_⟩
  · simp [classGraph, readGraph, resultGraph, readFn_held hh hf, hA f hf]
  · simp [classGraph, readGraph, not_isRep_nonRep (heldIds_nonRep hs)]

/-- **The calls of a held function have on a graph that answers none of them the results that they have
without a graph.** -/
theorem fcall_held {X X' : Asm} {G : Graph} {O : Oracle} (hh : heldOk fs cs ss = true)
    (hG : HeldOn G fs cs ss) {f : Id} (hf : (heldSet fs cs ss).contains f = true) (n : Int)
    (tps : List Ty) (tys : List TypeBinding) (vs : List Value) :
    fcallA X G O PP n f tps tys vs = fcallA X' noGraph O PP n f tps tys vs := by
  exact call_graph_of_eq hh hG.1 (fun _ _ => rfl)
    (fun _ e env he => held_graph_eq hh heldIds_ctors hG.1 (fun _ _ => rfl)
      (fun s hs => ⟨hG.2 s hs, rfl⟩) he) f hf tps tys vs

end

/-- The calls of a function of `HeldBy` have on the graph of the chosen members the results that they
have without a graph. -/
theorem fcall_heldBy {X X' : Asm} {O : Oracle} {P : Program} {ch : Value → Value}
    {A : Id → Option (List Ty)} {F : Value → Prop} {f : Id} (h : HeldBy P A f) (n : Int)
    (tps : List Ty) (tys : List TypeBinding) (vs : List Value) :
    fcallA X (classGraph O P ch A F) O P n f tps tys vs = fcallA X' noGraph O P n f tps tys vs := by
  cases P with
  | Program fs cs ss is eqm ft =>
  exact fcall_held h.1 (heldOn_classGraph h.1 h.2.2) h.2.1 n tps tys vs

/-- A function of `HeldBy` reads no representation. -/
theorem readFn_heldBy {P : Program} {A : Id → Option (List Ty)} {f : Id} (h : HeldBy P A f) :
    readFn P f = none := by
  cases P with
  | Program fs cs ss is eqm ft =>
  exact readFn_held h.1 h.2.1

end Inox.Quotient
