/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Never
public import Inox.Joined.PropLink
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


/-!
# Propositions whose truth a variable of the query names

A constraint of the input may say how the truth of a quantifier relates to other propositions
without saying whether it holds, as `(∀ x. p(x)) ⇔ b` does. The query then has a Boolean variable
`y` for the truth of the quantifier, with what follows where `y` is true, an assumption of the
quantifier, and where it is false, the quantifier's body at a counterexample.

`dets` gives the quantifiers that a proposition which holds determines: those that hold or fail
where it holds (`dets_spec`), and are not left without an answer, as an operand of a disjunction
after one that holds may be.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

/-- The quantifiers of the proposition, and the calls of functions, `n` deep, that hold or fail
where the proposition holds (`some true`), fails (`some false`), or does either (`none`). -/
def dets : Nat → Option Bool → Expr → List Expr
  | 0, _, _ => []
  | n + 1, p, e => match e with
    | .Forall _ _ | .FunctionInvocation _ _ _ => [e]
    | .PropNot a | .Not a => dets n (p.map (!·)) a
    | .PropAnd es => if p = some true then es.flatMap (dets n (some true))
      else (es.take 1).flatMap (dets n none)
    | .PropOr es => if p = some false then es.flatMap (dets n (some false))
      else (es.take 1).flatMap (dets n none)
    | .PropImplies a b => if p = some false then dets n (some true) a ++ dets n (some false) b
      else dets n none a
    | .PropEquals a b => dets n none a ++ dets n none b
    | .PropIf c _ _ => dets n none c
    | .PropAssume _ b => dets n p b
    | _ => []

section
variable {A : Asm} {O : Oracle} {P : Program} {f : Int} {env : Env}

/-- The first proposition of a conjunction or a disjunction that holds or fails does. -/
theorem ftruth_head {es : List Expr} {b : Bool}
    (h : ftruth_allA A noGraph O P f env es = .Ok b ∨ ftruth_anyA A noGraph O P f env es = .Ok b) :
    ∀ e ∈ es.take 1, ∃ c, ftruthA A noGraph O P f env e = .Ok c := by
  intro e he
  cases es with
  | nil => simp at he
  | cons a as =>
    simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at he
    subst he
    rcases h with h | h
    · rw [ftruth_allA] at h
      split at h
      · next c hc => exact ⟨c, hc⟩
      · cases h
      · cases h
    · rw [ftruth_anyA] at h
      split at h
      · next c hc => exact ⟨c, hc⟩
      · cases h
      · cases h

/-- Where a proposition holds or fails (`b`), as `p` says it does, each quantifier of `dets` holds
or fails. -/
theorem dets_spec (hO : O.Sound) (hAL : Inox.FLocal.ALocal A) :
    ∀ (n : Nat) (p : Option Bool) (q : Expr) (b : Bool), (∀ c, p = some c → c = b) →
      ftruthA A noGraph O P f env q = .Ok b →
      ∀ e ∈ dets n p q, ∃ c, ftruthA A noGraph O P f env e = .Ok c
  | 0, _, _, _, _, _, _, he => by simp [dets] at he
  | n + 1, p, q, b, hp, h, e, he => by
    have ih := dets_spec hO hAL n
    have hn : ∀ {b : Bool}, ∀ c, (none : Option Bool) = some c → c = b := fun _ h => by cases h
    simp only [dets] at he
    split at he
    · rw [List.mem_singleton.mp he]; exact ⟨b, h⟩
    · rw [List.mem_singleton.mp he]; exact ⟨b, h⟩
    · next a =>
      rw [ftruthA] at h
      split at h
      · next c hc =>
        cases h
        refine ih _ a c (fun d hd => ?_) hc e he
        cases p with
        | none => cases hd
        | some p => cases hd; rw [hp p rfl]; exact Bool.not_not c
      · cases h
      · cases h
    · next a =>
      refine ih _ a (!b) (fun d hd => ?_) (ftruth_not h) e he
      cases p with
      | none => cases hd
      | some p => cases hd; rw [hp p rfl]
    · next es =>
      rw [ftruthA] at h
      split at he
      · next hpt =>
        obtain rfl := hp true hpt
        obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
        exact ih _ a true (fun c hc => by cases hc; rfl) (by simpa using ftruth_allA_parts h a ha) e he
      · obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
        obtain ⟨c, hc⟩ := ftruth_head (.inl h) a ha
        exact ih _ a c hn hc e he
    · next es =>
      rw [ftruthA] at h
      split at he
      · next hpt =>
        obtain rfl := hp false hpt
        obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
        exact ih _ a false (fun c hc => by cases hc; rfl)
          (by simpa using ftruth_anyA_parts h a ha) e he
      · obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
        obtain ⟨c, hc⟩ := ftruth_head (.inr h) a ha
        exact ih _ a c hn hc e he
    · next l r =>
      split at he
      · next hpt =>
        obtain rfl := hp false hpt
        rcases ftruth_propImplies h with ⟨hb, -⟩ | ⟨hl, hr⟩
        · cases hb
        · rcases List.mem_append.mp he with he | he
          · exact ih _ l true (fun c hc => by cases hc; rfl) hl e he
          · exact ih _ r false (fun c hc => by cases hc; rfl) hr e he
      · rcases ftruth_propImplies h with ⟨-, hl⟩ | ⟨hl, -⟩ <;> exact ih _ l _ hn hl e he
    · next l r =>
      obtain ⟨s, t, hs, ht, -⟩ := ftruth_propEquals h
      rcases List.mem_append.mp he with he | he
      · exact ih _ l s hn hs e he
      · exact ih _ r t hn ht e he
    · next c l r =>
      obtain ⟨t, hct, -⟩ := ftruth_propIf h
      exact ih _ c t hn hct e he
    · next a r => exact ih _ r b hp (ftruth_propAssume hO hAL h).2 e he
    · simp at he

end

end Inox.Joined
