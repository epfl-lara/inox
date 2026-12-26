/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HeldGraph
public import Inox.Quotient.ConstructedTypes
import all Inox.Semantics

@[expose] public section


/-!
# The invariants of the sorts of an input with quotients

The values that a solver compares are typed whatever is assumed (`InvDet`), where the invariants of their
sorts have the same results on every value without functions. `invsFlat` checks this of the invariants of
the instances `W`, with the functions that `autoInvs` finds. A construction checks the invariant of its
sort, also where the input is read on a graph that answers other functions (`construct_holds`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge
open Inox.Quotient (InvDecls Decls checkInvs checkInvs_det checkInvs_calls hoE boolE DetFields InvDet inList
  CallsAlike InvHolds NoFn tag funs sorts ctors)

/-- The functions of `S` whose bodies satisfy `p`, given the functions that are left, by at most `n` rounds of
leaving out others. -/
def keepFns (P : Program) (p : (Id → Bool) → Expr → Bool) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, S =>
    let S' := S.filter fun f => match lookup_fun (funs P) f with
      | .Ok (.FunDef _ _ _ _ _ b) => p S.contains b
      | _ => false
    if S'.length == S.length then S else keepFns P p n S'

/-- The functions of a program that assume no propositions, and those with Boolean results, as `keepFns` finds
them. -/
def autoInvs (P : Program) : InvDecls :=
  let fs := (funs P).map fun | .FunDef f _ _ _ _ _ => f
  { ho := keepFns P (hoE true) (fs.length + 1) fs, un := keepFns P (hoE false) (fs.length + 1) fs
    bools := keepFns P boolE (fs.length + 1) fs }

/-- What `checkInvs` reads of the declarations of a program, where the values of every sort with an invariant
that is checked hold no function. -/
def invSorts (P : Program) : Decls :=
  { cmp := [], cmpS := [], sigs := [], claws := [], cons := [], ints := [], reps := [], data := [], ans := []
    inv := (sorts P).map fun | .Sort s _ _ _ => s }

/-- The sort has no invariant. -/
def noInvB (P : Program) (s : Id) : Bool :=
  match lookup_sort (sorts P) s with
  | .Ok (.Sort _ _ (some _) _) => false
  | _ => true

/-- The sorts of the instances `W` have no invariants, or ones with Boolean results that assume nothing. -/
def invsFlat (P : Program) (W : List (Id × List Ty)) : Bool :=
  W.all (fun p => noInvB P p.1) ||
    checkInvs P (invSorts P) (autoInvs P) && W.all fun p => match lookup_sort (sorts P) p.1 with
      | .Ok (.Sort _ _ (some i) _) => (autoInvs P).bools.contains i
      | _ => true

section
variable {O : Oracle} {P P0 : Program} {W : List (Id × List Ty)}

theorem noInvB_none {s n : Id} {xs : List Id} {inv eq : Option Id} (h : noInvB P s = true)
    (hl : lookup_sort (sorts P) s = .Ok (.Sort n xs inv eq)) : inv = none := by
  unfold noInvB at h
  rw [hl] at h
  cases inv <;> first | rfl | cases h

/-- Whether the invariants of the instances of `W` hold doesn't hang on what is assumed. -/
theorem invDet_flat (hO : O.SoundRest) (hT : O.TypingWF P0) (hF : DetFields O P (inList W))
    (h : invsFlat P W = true) : InvDet O P (inList W) := by
  simp only [invsFlat, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · intro s θ c k fs n ys f eq xs args tys hs _ _ hl
    cases noInvB_none (h _ (Inox.Quotient.inList_mem hs)) hl
  · refine checkInvs_det h1 hO hT hF fun s θ n xs f eq hs hl => .inl ?_
    have := h2 _ (Inox.Quotient.inList_mem hs)
    simpa only [hl] using this

/-- The calls of the invariants of the instances of `W` have the same results whatever is assumed. -/
theorem callsAlike_flat (hO : O.SoundRest) (h : invsFlat P W = true) {s n i : Id} {θ : List Ty} {xs : List Id}
    {eq : Option Id} (hs : inList W s θ = true) (hl : lookup_sort (sorts P) s = .Ok (.Sort n xs (some i) eq))
    {v : Value} (hv : NoFn v) : CallsAlike O P i θ v := by
  simp only [invsFlat, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · cases noInvB_none (h _ (Inox.Quotient.inList_mem hs)) hl
  · have h3 := h2 _ (Inox.Quotient.inList_mem hs)
    simp only [hl] at h3
    exact fun {_ _ _ _ _ _ _ _} => checkInvs_calls h1 hO (Inox.Quotient.checkInvs_sort h1 hl).1 h3 θ hv

end

/-- What is constructed on a graph that answers none of the held functions, whatever is known of what is
assumed, is the value of the constructor, whose invariant holds in the program. -/
theorem construct_holds {O : Oracle} {Gs : Graph} {A : Asm} {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    (h : heldOk fns cs ss = true) (hG : HeldOn Gs fns cs ss)
    {n : Int} {tps : List Ty} {tys : List TypeBinding}
    {vars : List Binding} {c : Id} {xs : List Value} {v : Value}
    (hv : fconstructA A Gs O (.Program fns cs ss is eqs ft) n (.Env tys vars) c tps xs = .Ok v) :
    v = .ADTV c (tag O tys tps) xs ∧ InvHolds O (.Program fns cs ss is eqs ft) c (tag O tys tps) xs := by
  simp only [heldOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [fconstructA] at hv
  simp only [env_types] at hv
  unfold InvHolds
  simp only [ctors, sorts]
  split at hv <;> try cases hv
  next c1 hc =>
  obtain ⟨k, s, fs⟩ := c1
  dsimp only at hv
  split at hv <;> try cases hv
  next d hs =>
  obtain ⟨m, ys, inv, eq⟩ := d
  cases inv with
  | none =>
    cases hv
    refine ⟨rfl, fun _ _ _ _ _ _ _ h1 h2 => ?_⟩
    rw [hc] at h1; cases h1
    rw [hs] at h2; cases h2
  | some i =>
    dsimp only at hv
    split at hv <;> try cases hv
    next r hr =>
    have e : v = .ADTV c (tag O tys tps) xs ∧ (r = .BoolV true ∨ ∃ t e, r = .PropV t e) := by
      split at hv
      · cases hv; exact ⟨rfl, .inl rfl⟩
      · cases hv; exact ⟨rfl, .inr ⟨_, _, rfl⟩⟩
      · cases hv
    refine ⟨e.1, fun _ _ _ _ _ _ _ h3 h4 => ?_⟩
    rw [hc] at h3; cases h3
    rw [hs] at h4; cases h4
    refine ⟨tps, tys, n, r, rfl, ?_, e.2⟩
    have hi := List.all_eq_true.mp h2 i (lookup_sort_inv hs)
    exact call_graph_of h1 hG.1 (fun _ _ => rfl)
      (fun _ _ _ he _ h' => held_graph h1 h2 hG.1 (fun _ _ => rfl) (fun s hs => ⟨hG.2 s hs, rfl⟩) he h') i hi tps tys _ r hr

end Inox.Joined
