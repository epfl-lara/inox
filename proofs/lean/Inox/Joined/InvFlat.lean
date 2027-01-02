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
the instances `W`, with the functions that `autoInvs` finds.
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
  let bools := keepFns P boolE (fs.length + 1) fs
  let K := Inox.Quotient.invIn P bools.contains
  { ho := keepFns P (fun S => hoE true S K) (fs.length + 1) fs
    un := keepFns P (fun S => hoE false S K) (fs.length + 1) fs
    bools := bools }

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

end Inox.Joined
