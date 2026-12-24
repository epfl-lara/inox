/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Typing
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

/-!
# Arguments of types of integers and Booleans

Values that Inox gives types of integers and Booleans are of these types as `OfTy` types them.
-/

variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

omit [Bridge.FunTyping] in
/-- The values that Inox gives types of integers and Booleans are integers and Booleans. -/
theorem ib_of_have_types {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} :
    ∀ {vs : List Value} {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
      O.have_types P env vs Ts = true → ∀ v ∈ vs, (∃ i, v = .IntV i) ∨ (∃ c, v = .BoolV c)
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by (rw [(hTW.so hO).have_types] at h <;> try twf); cases h
  | x :: xs, T :: Ts, hT, h => by
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have hb := hT T List.mem_cons_self
      have h1 : OfTy [] [] (baseTy T) v :=
        ofTy_intOrBool hO hTW T (by cases T <;> simp_all [intOrBool, baseTy]) h.1
      revert h1 hb
      cases T <;> simp only [intOrBool, baseTy, Bool.false_eq_true, IsEmpty.forall_iff,
        forall_const] <;> intro h1 <;> cases h1
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · exact ib_of_have_types hO hTW (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h.2 v hv

omit [Bridge.FunTyping] in
/-- Integers and Booleans that are, one by one, the same values in one application are equal. -/
theorem eq_of_all_ext_ib {O : Oracle} (hO : O.Sound) {P : Program} {qa : Question → Bool} :
    ∀ (vs ws : List Value), (∀ v ∈ vs, (∃ i, v = .IntV i) ∨ (∃ c, v = .BoolV c)) →
      all_same_upto_with O qa P 1 vs ws = true → vs = ws
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [all_same_upto_with] at h
  | _ :: _, [], _, h => by simp [all_same_upto_with] at h
  | x :: xs, y :: ys, hv, h => by
    simp only [all_same_upto_with, Bool.and_eq_true] at h
    have hx := hv x List.mem_cons_self
    have e : x = y := by
      have h1 := h.1
      rw [same_upto_with.eq_def] at h1
      rcases hx with ⟨i, rfl⟩ | ⟨c, rfl⟩ <;>
      · simp only [show ¬ (1 : Int) ≤ 0 by omega, dite_false, decide_eq_true_eq] at h1
        obtain ⟨n, hn⟩ := h1
        rw [hO.value_eq] at hn
        cases y <;> simp_all
    rw [e, eq_of_all_ext_ib hO xs ys (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) h.2]

omit [Bridge.FunTyping] in
/-- A closure of integer and Boolean parameters whose results on such arguments are integers or
Booleans is congruent: equal integers and Booleans are the same. -/
theorem congruent_ib {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {ps : List Param} {b : Expr} {e : Env} {Ts : List Ty} (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hpe : erase_all (O.resolve_all (env_types e) (param_types ps)) = Ts)
    (hres : ∀ qa : Question → Bool, O.ConsistentC qa → ∀ vs fuel r,
      apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r →
      O.have_types P (.Env [] []) vs Ts = true → (∃ i, r = .IntV i) ∨ (∃ c, r = .BoolV c)) :
    O.DetC QEquiv.SQ (.congruent P (.ClosureV ps b e)) true := by
  refine hTW.step fun qa hqa => ?_
  have hqa' : ∀ r γ, O.Det r γ → qa r = γ := fun r γ h => hqa.2 _ _ (hTW.detC_of_det h)
  simp only [Oracle.rhsWith, decide_eq_true_eq, hpe]
  intro vs ws
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
  by_cases hv : qa (.have_types P (.Env [] []) vs Ts) = true
  · by_cases hl : ∀ m, all_same_upto_with O qa P m vs ws = true
    · obtain ⟨β, hβ⟩ := det_have_types_ib_any (O := O) (P := P) (env := .Env [] []) vs hTs
      have hb : β = true := by rw [← hqa' _ _ hβ]; exact hv
      subst hb
      have hvO : O.have_types P (.Env [] []) vs Ts = true := hO.det hβ
      have heq := eq_of_all_ext_ib hO vs ws (ib_of_have_types hO hTW hTs hvO) (hl 1)
      subst heq
      right
      by_cases hex : ∃ n x, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok x
      · obtain ⟨n, x, hx⟩ := hex
        right
        refine ⟨n, x, x, ?_⟩
        have hq : ∀ m, same_upto_with O qa P m x x = true := by
          intro m
          rw [same_upto_with.eq_def]
          split
          · rfl
          · rcases hres qa hqa vs n x hx hvO with ⟨i, rfl⟩ | ⟨c, rfl⟩ <;>
            · simp only [decide_eq_true_eq]; exact ⟨0, by rw [hO.value_eq]; simp⟩
        simp [hx, hq]
      · left
        intro n x
        have h1 : ¬ apply_with O qa P true n (.ClosureV ps b e) vs = .Ok x := fun h => hex ⟨n, x, h⟩
        simp [h1]
    · left; right; simp only [decide_eq_false_iff_not]; exact hl
  · left; simp [hv]


end Inox.Joined
