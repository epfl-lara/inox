/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Calls

@[expose] public section

/-!
# The graph of the link model answers arguments with the same normal forms alike

The functions that the graph `appGraph` answers, other than those of uninterpreted functions and of
operations on floating-point numbers, have a value at some arguments where they have one at arguments
with the same normal forms (`appGraph_same`): sets and maps with the same entries, say. `Link.graphed`
tells these functions from the tables of the link.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

/-- A function of values has a value at all arguments with the same normal forms, where it has one at
some. -/
def SameAt (f : List Value → Result Value) : Prop :=
  ∀ vs vs' v, canonDs vs = canonDs vs' → f vs = .Ok v → ∃ v', f vs' = .Ok v'

/-- A type of function values. -/
def isFnType : Option Ty → Bool
  | some (.FunctionType _ _) => true
  | _ => false

/-- The tables of the link say that its graph answers the function `g`: it applies function values or
says where their applications fail, gives the code of an interpretation, merges maps or gives constant
ones, builds function values, or is a typing symbol. -/
def Link.graphed (L : Link) (R : InputRead) (g : Id) : Bool :=
  isFnType (L.appTy R g) || (L.υ.find? (·.2 == g)).isSome || L.mg.any (·.h == g) ||
    L.mg.any (·.c == g) || (L.cs.find? (·.1 == g)).isSome || (L.lm.lookup g).isSome ||
    (L.fps.find? (·.1 == g)).isNone && ((L.lc.lookup g <|> L.lf.lookup g).isSome ||
      (L.tys.find? (·.1 == g)).isSome || (L.tysD.find? (·.1 == g)).isSome ||
      ((L.gf.find? (·.2 == g)).isNone && match L.nf.find? (·.1 == g) with
        | some p => isFnType (L.appTy R p.2)
        | none => false))

theorem sameAt_total {f : List Value → Result Value} (h : ∀ vs, ∃ v, f vs = .Ok v) : SameAt f :=
  fun _ vs' _ _ _ => h vs'

theorem canonDs_length : ∀ {vs vs' : List Value}, canonDs vs = canonDs vs' → vs.length = vs'.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [canonDs, List.cons.injEq] at h
    simp only [List.length_cons, canonDs_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [canonDs] at h

theorem sameAt_one {f : List Value → Result Value} (h1 : ∀ v, ∃ u, f [v] = .Ok u)
    (h0 : ∀ vs v, f vs = .Ok v → vs.length = 1) : SameAt f := fun vs vs' v hc hv => by
  have hl := h0 vs v hv
  rw [canonDs_length hc] at hl
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
  exact h1 w

theorem sameAt_constG {K V : Ty} : SameAt (Inox.Lowered.constG K V) :=
  sameAt_one (fun _ => ⟨_, rfl⟩) fun vs v h => by
    unfold Inox.Lowered.constG at h
    split at h
    · rfl
    · cases h

theorem sameAt_mergeG : SameAt Inox.MergeFn.mergeG := fun vs vs' v hc hv => by
  unfold Inox.MergeFn.mergeG at hv
  split at hv
  · match vs', hc with
    | [w0, w1, w2, w3], hc =>
      simp only [canonDs, List.cons.injEq, and_true] at hc
      obtain ⟨-, h1, h2, h3⟩ := hc
      cases w1 <;> simp only [canonD, reduceCtorEq] at h1
      cases w2 <;> simp only [canonD, reduceCtorEq] at h2
      cases w3 <;> simp only [canonD, reduceCtorEq] at h3
      exact ⟨_, rfl⟩
    | [], hc | [_], hc | [_, _], hc | [_, _, _], hc | _ :: _ :: _ :: _ :: _ :: _, hc =>
      simp [canonDs] at hc
  · cases hv

theorem sameAt_typingGB [Inox.Bridge.FunTyping] {opn : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes}
    {env : Env} {k : LK} {T : Ty} : SameAt (typingGB opn D O Ps K C env k T) :=
  sameAt_one (fun _ => ⟨_, rfl⟩) fun vs v h => by
    unfold typingGB at h
    split at h
    · rfl
    · cases h

theorem sameAt_typingGS [Inox.Bridge.FunTyping] {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes}
    {env : Env} {k : LK} {T : Ty} : SameAt (typingGS D O Ps K C env k T) := by
  rw [← typingGB_open]
  exact sameAt_typingGB

/-- The graph of the link model answers the functions of `Link.graphed`, and arguments with the same
normal forms alike. -/
theorem appGraph_same [Inox.Bridge.FunTyping] [ByResults] {cd : Ty → Value → Int} {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {D : List Data} {g : Id} (h : L.graphed R g = true) :
    ∃ f, appGraph cd O R L C D g = some f ∧ SameAt f := by
  unfold appGraph
  dsimp only
  split
  · exact ⟨_, rfl, fun vs vs' v hc hv =>
      ⟨v, by rw [← wrapF_congr (appFun_congr_canonD argsRel_argsW hc)]; exact hv⟩⟩
  next hT =>
  have hT : isFnType (L.appTy R g) = false := by
    unfold isFnType
    split
    · next h => exact absurd h (hT _ _)
    · rfl
  split
  · exact ⟨_, rfl, sameAt_total fun _ => ⟨_, rfl⟩⟩
  next hυ =>
  simp only [Link.graphed, hT, hυ, Option.isSome_none, Bool.false_or] at h
  unfold mergeGraph
  split
  · exact ⟨_, rfl, sameAt_mergeG⟩
  next hh =>
  split
  · exact ⟨_, rfl, sameAt_total fun _ => ⟨_, rfl⟩⟩
  next hc =>
  split
  · exact ⟨_, rfl, sameAt_constG⟩
  next hcs =>
  split
  · exact ⟨_, rfl, sameAt_total fun _ => ⟨_, rfl⟩⟩
  next hlm =>
  simp only [Bool.not_eq_true _ ▸ hh, Bool.not_eq_true _ ▸ hc, hcs, hlm, Option.isSome_none, Bool.false_or, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at h
  rw [h.1]
  replace h := h.2
  dsimp only
  split
  · exact ⟨_, rfl, sameAt_total fun _ => ⟨_, rfl⟩⟩
  next hl =>
  simp only [hl, Option.isSome_none, Bool.false_or] at h
  unfold typingGraph
  split
  · exact ⟨_, rfl, sameAt_typingGB⟩
  next hty =>
  simp only [hty, Option.isSome_none, Bool.false_or] at h
  rcases hD : L.tysD.find? (·.1 == g) with _ | ⟨_, k, T, δ⟩
  · simp only [hD, Option.isSome_none, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    unfold gfGraph nfGraph
    rw [hD, h.1]
    replace h := h.2
    split at h
    · next p hp =>
      rw [hp]
      unfold isFnType at h
      split at h
      · next Ts U hg =>
        simp only [Option.map_none, Option.or_none, Option.none_or, Option.bind_none, Option.bind_some, hg,
          Option.some_or]
        exact ⟨_, rfl, sameAt_total fun _ => ⟨_, rfl⟩⟩
      · cases h
    · cases h
  · rw [hD]
    exact ⟨_, rfl, sameAt_typingGS⟩

end Inox.Joined
