/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FnTyErase
public import Inox.Quotient.Contract
import all Inox.Semantics

@[expose] public section

/-!
The typing of the datatypes that hold function values in the tuples that variables of the input have as values.

* `HeldAt`: Inox types the values of the datatypes of `F` in a value of a type of tuples, at any nesting.
* `heldAt_vars`: it does so in the values of the variables of the input.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Simplified (OfTy)
variable {O : Oracle} {R : InputRead} {F : Id → List Ty → Bool}

mutual
/-- Inox types the components of datatypes of `F` of a value of a type of tuples, at any nesting, and the type arguments
of these mention no variable. -/
def HeldAt (O : Oracle) (R : InputRead) (F : Id → List Ty → Bool) : Ty → Value → Prop
  | .TupleType Ts, .TupleV vs => HeldsAt O R F Ts vs
  | .RefinementType _ T _, w => HeldAt O R F T w
  | .ADTType s Us, v => F s Us = true → (∃ n, ∀ U ∈ Us, closedIn n [] U = true) ∧
      ∃ E, O.has_type R.program (.Env [] E) v (.ADTType s Us) = true
  | _, _ => True
/-- `HeldAt` of each component. -/
def HeldsAt (O : Oracle) (R : InputRead) (F : Id → List Ty → Bool) : List Ty → List Value → Prop
  | T :: Ts, v :: vs => HeldAt O R F T v ∧ HeldsAt O R F Ts vs
  | _, _ => True
end

mutual
/-- `HeldAt` of a value that Inox types at a type that mentions no variable. -/
theorem heldAt_of_has_type (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {B : List Binding} :
    ∀ (T : Ty) (n : Nat) (v : Value), closedIn n [] T = true → O.has_type R.program (.Env [] B) v T = true →
      HeldAt O R F T v
  | .TupleType Ts, n, v, hc, h => by
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h
    simp only [HeldAt]
    cases n with
    | zero => simp [closedIn] at hc
    | succ n => exact heldsAt_of_has_type hO hTW Ts n vs (by simpa only [closedIn, List.all_eq_true] using hc) hvs
  | .ADTType s Us, n, v, hc, h => by
    simp only [HeldAt]
    cases n with
    | zero => simp [closedIn] at hc
    | succ n => exact fun _ => ⟨⟨n, by simpa only [closedIn, List.all_eq_true] using hc⟩, B, h⟩
  | .RefinementType _ T _, n, v, hc, h => by
    simp only [HeldAt]
    cases n with
    | zero => simp [closedIn] at hc
    | succ n =>
      simp only [closedIn, Bool.and_eq_true] at hc
      exact heldAt_of_has_type hO hTW T n v hc.2 ((Inox.Lowered.has_type_ref hO hTW).1 h).1
  | .IntegerType, _, _, _, _ | .BooleanType, _, _, _, _ | .UnitType, _, _, _, _ | .CharType, _, _, _, _
  | .RealType, _, _, _, _ | .StringType, _, _, _, _ | .BVType .., _, _, _, _ | .FPType .., _, _, _, _
  | .RoundingModeType, _, _, _, _ | .PropType, _, _, _, _ | .TypeParameter _, _, _, _, _ | .SetType _, _, _, _, _
  | .BagType _, _, _, _, _ | .MapType .., _, _, _, _ | .FunctionType .., _, _, _, _ | .PiType .., _, _, _, _
  | .SigmaType .., _, _, _, _ => by simp [HeldAt]
/-- `heldAt_of_has_type` of each component. -/
theorem heldsAt_of_has_type (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {B : List Binding} :
    ∀ (Ts : List Ty) (n : Nat) (vs : List Value), (∀ T ∈ Ts, closedIn n [] T = true) →
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] B) v t = true) vs Ts → HeldsAt O R F Ts vs
  | [], _, [], _, .nil => by simp [HeldsAt]
  | T :: Ts, n, v :: vs, hc, .cons h hs => by
    simp only [HeldsAt]
    exact ⟨heldAt_of_has_type hO hTW T n v (hc T (by simp)) h,
      heldsAt_of_has_type hO hTW Ts n vs (fun U hU => hc U (by simp [hU])) hs⟩
end

mutual
/-- `HeldAt` of a value that Inox types at a type with dependent tuples, at its `sigComp`, where that mentions no
variable. -/
theorem heldAt_sigComp (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) :
    ∀ (T : Ty) (n : Nat) {B : List Binding} {v : Value}, closedIn n [] (sigComp T) = true →
      O.has_type R.program (.Env [] B) v T = true → HeldAt O R F (sigComp T) v
  | .RefinementType _ T _, n, _, _, hc, h => by
    simp only [sigComp] at hc ⊢
    exact heldAt_sigComp hO hTW T n hc ((Inox.Lowered.has_type_ref hO hTW).1 h).1
  | .SigmaType ps U, n, _, _, hc, h => by
    obtain ⟨vs, rfl, hs⟩ := (Inox.Lowered.has_type_sigma hO hTW).1 h
    simp only [sigComp, HeldAt] at hc ⊢
    cases n with
    | zero => simp [closedIn] at hc
    | succ n => exact heldsAt_sigComps hO hTW ps U n (by simpa only [closedIn, List.all_eq_true] using hc) hs
  | .TupleType Ts, n, _, _, hc, h => by
    obtain ⟨vs, rfl, hs⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 h
    simp only [sigComp, HeldAt] at hc ⊢
    cases n with
    | zero => simp [closedIn] at hc
    | succ n => exact heldsAt_sigCompAll hO hTW Ts n (by simpa only [closedIn, List.all_eq_true] using hc) hs
  | .ADTType s Us, n, _, _, hc, h => by
    simp only [sigComp, plainTy] at hc ⊢
    exact heldAt_of_has_type hO hTW _ n _ hc h
  | .IntegerType, _, _, _, _, _ | .BooleanType, _, _, _, _, _ | .UnitType, _, _, _, _, _
  | .CharType, _, _, _, _, _ | .RealType, _, _, _, _, _ | .StringType, _, _, _, _, _
  | .BVType .., _, _, _, _, _ | .FPType .., _, _, _, _, _ | .RoundingModeType, _, _, _, _, _
  | .PropType, _, _, _, _, _ | .TypeParameter _, _, _, _, _, _ | .SetType _, _, _, _, _, _
  | .BagType _, _, _, _, _, _ | .MapType .., _, _, _, _, _ | .FunctionType .., _, _, _, _, _
  | .PiType .., _, _, _, _, _ => by simp [sigComp, setPlain, plainTy, HeldAt]
termination_by T => sizeOf T
/-- `heldAt_sigComp` of the components of a dependent tuple. -/
theorem heldsAt_sigComps (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) :
    ∀ (ps : List Param) (U : Ty) (n : Nat) {B : List Binding} {vs : List Value},
      (∀ T ∈ sigComps ps ++ [sigComp U], closedIn n [] T = true) →
      Inox.Lowered.SigmaTyped O R.program (.Env [] B) vs ps U → HeldsAt O R F (sigComps ps ++ [sigComp U]) vs
  | [], U, n, _, [v], hc, h => by
    simp only [sigComps, List.nil_append, HeldsAt, and_true]
    exact heldAt_sigComp hO hTW U n (hc _ (by simp)) h
  | [], _, _, _, [], _, h | [], _, _, _, _ :: _ :: _, _, h | _ :: _, _, _, _, [], _, h => by
    simp [Inox.Lowered.SigmaTyped] at h
  | .Param _ t :: ps, U, n, _, v :: vs, hc, h => by
    simp only [Inox.Lowered.SigmaTyped, env_bind] at h
    simp only [sigComps, List.cons_append, HeldsAt] at hc ⊢
    exact ⟨heldAt_sigComp hO hTW t n (hc _ (by simp)) h.1,
      heldsAt_sigComps hO hTW ps U n (fun T hT => hc T (List.mem_cons_of_mem _ hT)) h.2⟩
termination_by ps U => sizeOf ps + sizeOf U
/-- `heldAt_sigComp` of the components of a tuple. -/
theorem heldsAt_sigCompAll (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) :
    ∀ (Ts : List Ty) (n : Nat) {B : List Binding} {vs : List Value}, (∀ T ∈ sigCompAll Ts, closedIn n [] T = true) →
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] B) v t = true) vs Ts → HeldsAt O R F (sigCompAll Ts) vs
  | [], _, _, [], _, _ => by simp [sigCompAll, HeldsAt]
  | T :: Ts, n, _, v :: vs, hc, .cons h hs => by
    simp only [sigCompAll, HeldsAt] at hc ⊢
    exact ⟨heldAt_sigComp hO hTW T n (hc _ (by simp)) h,
      heldsAt_sigCompAll hO hTW Ts n (fun T hT => hc T (List.mem_cons_of_mem _ hT)) hs⟩
termination_by Ts => sizeOf Ts
end

/-- `HeldAt` of a function value. -/
theorem heldAt_fn : ∀ (T : Ty) {v : Value}, isFnTy T = true → HeldAt O R F T v
  | .RefinementType _ T _, _, h => by
    simp only [HeldAt]
    exact heldAt_fn T (by simpa only [isFnTy] using h)
  | .FunctionType .., _, _ | .PiType .., _, _ => by simp [HeldAt]
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h | .StringType, _, h
  | .BVType .., _, h | .FPType .., _, h | .RoundingModeType, _, h | .PropType, _, h | .TypeParameter _, _, h
  | .SetType _, _, h | .BagType _, _, h | .MapType .., _, h | .TupleType _, _, h | .ADTType .., _, h
  | .SigmaType .., _, h => by simp [isFnTy] at h

/-- Inox types the components of datatypes of the values of the variables of the input, typed as `InputSolution` types
them: the types of values other than function values mention no variable (`funTysOk`). -/
theorem heldAt_vars (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hR : R.funTysOk = true) {B : List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => HeldAt O R F T v) vs (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (heldAt_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := hm (x, T) (by simp)
    unfold InputRead.funTysOk at hR
    simp only [Bool.and_eq_true] at hR
    have h1 := List.all_eq_true.mp hR.1.1 (x, T) hx
    have h3 := List.all_eq_true.mp hR.2 (x, T) hx
    have ht : O.has_type R.program (Env.Env [] B) v (R.tyOf x T) = true := by
      rcases h with ⟨-, ht, -⟩ | ⟨ht, -⟩ <;> exact ht
    have hv : varTy (peelRefTy (R.tyOf x T)) = T ∨ R.tyOf x T = T := by
      unfold InputRead.tyOf
      simp only at h1
      split at h1
      · next T' hl =>
        rw [hl, varTy_peel]
        exact .inl (Inox.Lowered.tyEq_eq 100 _ _ (Bool.and_eq_true_iff.mp h1).1)
      · next hl => rw [hl]; exact .inr rfl
    rcases hv with hv | hv
    · replace ht := has_type_peel hO hTW _ ht
      have hr := @peel_not_ref _ (R.tyOf x T)
      simp only [← isFnTy_peel (R.tyOf x T)] at h3
      generalize peelRefTy (R.tyOf x T) = T' at ht hr h3 hv
      subst hv
      cases T' with
      | RefinementType x B p => exact absurd rfl hr
      | SigmaType ps U =>
        simp only [varTy] at h3 ⊢
        exact heldAt_sigComp hO hTW (.SigmaType ps U) 100 (varClosed_spec (by simpa [isFnTy] using h3)).1 ht
      | TupleType Ts =>
        simp only [varTy, plainTy] at h3 ⊢
        exact heldAt_of_has_type hO hTW _ 100 _ (varClosed_spec (by simpa [isFnTy] using h3)).1 ht
      | ADTType s Us =>
        simp only [varTy, plainTy] at h3 ⊢
        exact heldAt_of_has_type hO hTW _ 100 _ (varClosed_spec (by simpa [isFnTy] using h3)).1 ht
      | _ => simp [varTy, plainTy, HeldAt]
    · rw [hv] at ht h3
      rcases Bool.or_eq_true_iff.mp h3 with h3 | h3
      · exact heldAt_fn T h3
      · exact heldAt_of_has_type hO hTW _ 100 _ (varClosed_spec h3).1 ht

/-- The value `u` of the type `U` is `v` of the type `T`, or a component of it where `T` is a type of tuples. -/
inductive CompAt : Ty → Value → Ty → Value → Prop
  | self {T : Ty} {v : Value} : CompAt T v T v
  | head {T U : Ty} {Ts : List Ty} {v u : Value} {vs : List Value} (h : CompAt T v U u) :
      CompAt (.TupleType (T :: Ts)) (.TupleV (v :: vs)) U u
  | tail {T U : Ty} {Ts : List Ty} {v u : Value} {vs : List Value} (h : CompAt (.TupleType Ts) (.TupleV vs) U u) :
      CompAt (.TupleType (T :: Ts)) (.TupleV (v :: vs)) U u

/-- The function values in a component of a tuple are in the tuple. -/
theorem holds_compAt {T U : Ty} {v u f : Value} (h : CompAt T v U u) (hf : Inox.Quotient.Holds u f) :
    Inox.Quotient.Holds v f := by
  generalize hT : U = U' at h
  induction h with
  | self => exact hf
  | head _ ih => exact .tuple List.mem_cons_self (ih hf hT)
  | tail _ ih =>
    cases ih hf hT with
    | tuple hy hf => exact .tuple (List.mem_cons_of_mem _ hy) hf

end Inox.Joined
