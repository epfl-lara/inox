/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Mk
public import Inox.Lowered.Kinds
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


namespace Inox.Joined

set_option linter.unusedSectionVars false
universe u v
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge
open Inox.Lowered (mkClo VK VKs VR Codes CMap LK vk_any vk_data vk_code_clo)

/-!
# Function values as arguments of the functions that apply function values

In the typing `mkTyping`, the function values that the lowered program passes to a dispatcher
are closures `mkClo h ps j`, which the SMT values tell apart up to the names of their parameters
(`mkClo_same`). The graph that a dispatcher calls relates these closures to the values of the
input only through their function, code and number of parameters (`VK` at `.fn`), so it answers
arguments with the same SMT values alike (`vks_sameArgs`): the arguments are the same at plain
types, and closures of the same function and code, of distinct parameters as many, at function
types (`sameArgs_of_trV`).
-/

/-- The arguments `v` and `v'` of a dispatcher are the same, or closures `mkClo` of the same
function and code with distinct parameters as many. -/
def SameArg (v v' : Value) : Prop :=
  v = v' ∨ ∃ h ps qs j, v = mkClo h ps j ∧ v' = mkClo h qs j ∧ (param_ids ps).Nodup ∧
    (param_ids qs).Nodup ∧ (param_ids ps).length = (param_ids qs).length

theorem SameArg.symm {v v' : Value} (h : SameArg v v') : SameArg v' v := by
  rcases h with rfl | ⟨h, ps, qs, j, rfl, rfl, h1, h2, h3⟩
  · exact .inl rfl
  · exact .inr ⟨h, qs, ps, j, rfl, rfl, h2, h1, h3.symm⟩

theorem sameArgs_symm : ∀ {vs vs' : List Value}, List.Forall₂ SameArg vs vs' →
    List.Forall₂ SameArg vs' vs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.symm (sameArgs_symm hs)

/-- A value of the input that the lowering relates to a closure `mkClo h ps j`, of some kind, it
relates to every closure of the same function and code with distinct parameters as many. -/
theorem vk_mkClo {K : CMap} {C : Codes} {k : Inox.Lowered.LK} {x : Value} {h : Id}
    {ps qs : List Param} {j : Int} {CT : Inox.Lowered.DCodes} (hk : VK K C k x (mkClo h ps j) CT)
    (hnd : (param_ids qs).Nodup) (hl : (param_ids ps).length = (param_ids qs).length) :
    VK K C k x (mkClo h qs j) CT := by
  cases k with
  | fn h' n =>
    obtain ⟨j', ps', hv, he, -, hn⟩ := hk
    simp only [mkClo, Value.ClosureV.injEq, Expr.FunctionInvocation.injEq,
      List.cons.injEq, Expr.IntegerLiteral.injEq] at he
    obtain ⟨rfl, ⟨rfl, -, rfl, -⟩, -⟩ := he
    exact ⟨_, qs, hv, rfl, hnd, hl.symm.trans hn⟩
  | tuple ks => cases x <;> simp [VK, mkClo] at hk
  | mset A e => cases x <;> simp [VK, mkClo] at hk
  | mmap A B k w => cases x <;> simp [VK, mkClo] at hk
  | wrap c => simp [VK, mkClo] at hk
  | char => simp [VK, mkClo] at hk
  | unit => simp [VK, mkClo] at hk
  | sbv w => simp [VK, mkClo] at hk
  | fp e s => simp [VK, mkClo] at hk
  | rm => simp [VK, mkClo] at hk
  | truth => simp [VK, mkClo] at hk
  | tupd _ _ => cases x <;> simp [VK, mkClo] at hk
  | any =>
    cases vk_any.mp hk with
    | prim hp => exact absurd (show false = true from hp) (by decide)
    | @kind k _ _ hc h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      · cases vk_data.mp h
      · cases x <;> simp [VK, mkClo] at h
      · cases x <;> simp [VK, mkClo] at h
  | data s => cases vk_data.mp hk
  | code g => obtain ⟨_, _, _, _, _, -, h, -⟩ := vk_code_clo hk; simp [mkClo] at h
  | prim => obtain ⟨hp, rfl⟩ := hk; exact absurd (show false = true from hp) (by decide)
  | int | bool | real | bv _ _ | str =>
    obtain ⟨h1, h2⟩ := hk
    subst h2
    simp [mkClo] at h1

theorem vk_sameArg {K : CMap} {C : Codes} {CT : Inox.Lowered.DCodes} {k : Inox.Lowered.LK}
    {x v v' : Value} (hk : VK K C k x v CT) (hs : SameArg v v') : VK K C k x v' CT := by
  rcases hs with rfl | ⟨h, ps, qs, j, rfl, rfl, -, hnd, hl⟩
  · exact hk
  · exact vk_mkClo hk hnd hl

/-- Values of the input that the lowering relates to arguments, of some kinds, it relates to the
same arguments up to closures of the same function and code. -/
theorem vks_sameArgs {K : CMap} {C : Codes} {CT : Inox.Lowered.DCodes} :
    ∀ {ks : List Inox.Lowered.LK} {xs vs vs' : List Value}, VKs K C ks xs vs CT →
      List.Forall₂ SameArg vs vs' → VKs K C ks xs vs' CT
  | [], [], [], [], _, .nil => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, h, .cons hs hss => by
    simp only [VKs] at h ⊢
    exact ⟨vk_sameArg h.1 hs, vks_sameArgs h.2 hss⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ | [], [], _ :: _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ => by simp [VKs] at h

variable {Hs : List Ty → Ty → Id → Prop} {D : List Data}

/-- Arguments of the types `As` with the same SMT values, where the types are those on which the
SMT values are injective up to the equality of the semantics (`hpl`) or types of function values,
are the same up to that equality and up to closures of the same function and code. -/
theorem sameArgs_of_trV {S : List Id}
    (hpl : ∀ v v' A, qArg S A = true → @HasV (mkTyping Hs) D v A →
      @HasV (mkTyping Hs) D v' A → trV D v = trV D v' → canonD v = canonD v') :
    ∀ {vs vs' : List Value} {As : List Ty},
      (∀ A ∈ As, qArg S A = true ∨ ∃ As' B', A = .FunctionType As' B') →
      List.Forall₂ (@HasV (mkTyping Hs) D) vs As → List.Forall₂ (@HasV (mkTyping Hs) D) vs' As →
      vs.map (trV D) = vs'.map (trV D) →
      ∃ vs1, List.Forall₂ SameArg vs vs1 ∧ canonDs vs1 = canonDs vs'
  | [], [], [], _, _, _, _ => ⟨[], .nil, rfl⟩
  | v :: vs, v' :: vs', A :: As, hA, .cons h1 h1s, .cons h2 h2s, he => by
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨vs1, hs, hcs⟩ := sameArgs_of_trV hpl
      (fun A hA' => hA A (List.mem_cons_of_mem _ hA')) h1s h2s he.2
    rcases hA A List.mem_cons_self with hp | ⟨As', B', rfl⟩
    · exact ⟨v :: vs1, .cons (.inl rfl) hs, by simp only [canonDs, hpl v v' A hp h1 h2 he.1, hcs]⟩
    · obtain ⟨h, ps, j, rfl, -, hnd, hlen⟩ := mkTyping_fun h1
      obtain ⟨h', qs, k, rfl, -, hnd', hlen'⟩ := mkTyping_fun h2
      have hc : funCode (mkClo h ps j) = funCode (mkClo h' qs k) := by
        have := he.1
        simp only [mkClo, trV] at this
        injection this
      obtain ⟨rfl, rfl⟩ := mkClo_same (funCode_eq_iff.1 hc)
      exact ⟨_ :: vs1, .cons (.inr ⟨h, ps, qs, j, rfl, rfl, hnd, hnd', hlen.trans hlen'.symm⟩) hs,
        by simp only [canonDs, hcs]⟩
  | [], _ :: _, _, _, h1, h2, _ => by cases h1; cases h2
  | _ :: _, [], _, _, h1, h2, _ => by cases h1; cases h2

open Classical in
/-- A choice among the values of a property, made where some value has it, depends on the
property only. -/
theorem dite_choose_congr {α : Sort u} {β : Sort v} {p q : α → Prop} (hpq : ∀ a, p a ↔ q a) (f : α → β)
    (g : β) :
    (if h : ∃ a, p a then f h.choose else g) = (if h : ∃ a, q a then f h.choose else g) := by
  obtain rfl : p = q := funext fun a => propext (hpq a)
  rfl

end Inox.Joined
