/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Equal
public import Inox.Quotient.Same
public import Inox.ClosedTyping
public import Inox.HeadEval
import all Inox.Semantics

@[expose] public section


/-!
# Invariants that hold by the constructor of a value

The invariant of a sort with several cases often only says something of the values of some of its
constructors: `case Shift(k, _) => k >= 0`, and nothing of the others. `headInvB` finds with `headE` the
constructors whose values all satisfy the invariant of their sort (`headInv_holds`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge

/-- The sort of the constructor `c` has no invariant, or one that all the values of `c` satisfy. -/
def headInvB (P : Program) (c : Id) : Bool :=
  match lookup_ctor (Quotient.ctors P) c with
  | .Ok (.Constructor _ s _) => match lookup_sort (Quotient.sorts P) s with
    | .Ok (.Sort _ _ (some i) _) => match lookup_fun (Quotient.funs P) i with
      | .Ok (.FunDef _ _ [x] _ _ b) => match headE [(x, .ctor c)] b with
        | some (.bool true) => true
        | _ => false
      | _ => false
    | .Ok _ => true
    | _ => false
  | _ => false

/-- **The values of the constructors that `headInvB` finds satisfy the invariants of their sorts.** -/
theorem headInv_holds {O : Oracle} (hO : O.Sound) {P : Program} {c : Id} (h : headInvB P c = true)
    {θ : List Ty} (hθ : erase_all θ = θ) (xs : List Value) : Quotient.InvHolds O P c θ xs := by
  intro k s fs m tparams i eq hk hs
  obtain ⟨funs, ctors, sorts, is, fe, ft⟩ := P
  simp only [headInvB, hk, hs] at h
  split at h
  · next f tps x T U b hf =>
    split at h
    · next hb =>
      obtain ⟨_, hv, rfl⟩ := headE_ok (A := asmC noGraph O (.Program funs ctors sorts is fe ft)) (G := noGraph)
        (O := O) (P := .Program funs ctors sorts is fe ft) (n := 0) b
        (env := .Env (bind_types tps θ []) [.Binding x (.ADTV c θ xs)])
        (fun y k hk => by
          rw [List.lookup_cons] at hk
          split at hk
          · next hy =>
            cases hk
            obtain rfl : y = x := by simpa using hy
            exact ⟨.ADTV c θ xs, by simp [env_vars, lookup_var], θ, xs, rfl⟩
          · cases hk) hb
      refine ⟨θ, [], 1, .BoolV true, by rw [Quotient.tag, resolve_all_empty hO, hθ], ?_, .inl rfl⟩
      simp only [Quotient.funs] at hf
      have h0 : noGraph i = none := rfl
      rw [fcallA, h0]
      simp only [hf, bind_all]
      simpa using hv
    · cases h
  · cases h

end Inox.Joined
