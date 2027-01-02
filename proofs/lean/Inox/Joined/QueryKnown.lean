/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Halts
public import Inox.Joined.Known
public import Inox.Joined.Never
public import Inox.Truth
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# What the constraints that hold say of the values of their expressions

A constraint that holds has evaluated the expressions that decide its truth, which therefore have
values, and those of its conditions that must then hold or fail do (`settled`, `settled_ok`).
`queryKnown` gives these for the constraints of a query (`queryKnown_ok`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.FMono

/-- The expressions that a proposition evaluates, `n` deep, where it holds (`some true`), fails
(`some false`), or does either (`none`), with their truth where this determines it. -/
def settled : Nat → Option Bool → Expr → List (Option Bool × Expr)
  | 0, _, _ => []
  | n + 1, p, e => match e with
    | .Forall _ _ => []
    | .PropNot a => settled n (p.map (!·)) a
    | .PropAnd es => if p = some true then es.flatMap (settled n (some true))
      else (es.take 1).flatMap (settled n none)
    | .PropOr es => if p = some false then es.flatMap (settled n (some false))
      else (es.take 1).flatMap (settled n none)
    | .PropImplies a b => if p = some false then settled n (some true) a ++ settled n (some false) b
      else settled n none a
    | .PropEquals a b => settled n none a ++ settled n none b
    | .PropIf c _ _ => settled n none c
    | .PropAssume _ b => settled n p b
    | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b => [(none, a), (none, b)]
    | e => [(p, e)]

/-- The values of the expression are Booleans, whatever its operands are. -/
def boolTop : Expr → Bool
  | .And _ | .Or _ | .Not _ | .Implies _ _ | .IsConstructor _ _ => true
  | _ => false

/-- What the constraints of `qs` that hold say of their expressions. -/
def queryKnown (qs : List Expr) : Known :=
  let l := qs.flatMap (settled 1000 (some true))
  { vals := (l.flatMap fun p => Inox.Halts.readAll 1000 p.2).filter fun
      | .Variable _ | .Lambda _ _ | .IntegerLiteral _ | .BooleanLiteral _ => false
      | _ => true
    trues := l.flatMap fun
      | (some b, e) => if boolTop e then truths 1000 b e else []
      | _ => [] }

section
variable {A : Asm} {O : Oracle} {P : Program} {f : Int} {env : Env}

theorem boolTop_ok {e : Expr} (he : boolTop e = true) {v : Value}
    (h : fevalA A noGraph O P f env e = .Ok v) : ∃ c, v = .BoolV c := by
  unfold boolTop at he
  split at he
  · rw [fevalA] at h; obtain ⟨c, h, -⟩ := feval_andA_bool h; exact ⟨c, h⟩
  · rw [fevalA] at h; obtain ⟨c, h, -⟩ := feval_orA_bool h; exact ⟨c, h⟩
  · rw [fevalA] at h
    split at h <;> first | (cases h; exact ⟨_, rfl⟩) | cases h
  · rw [fevalA] at h
    repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h))
  · rw [fevalA] at h
    repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h))
  · cases he

theorem ftruth_first {es : List Expr} {b : Bool}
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

/-- Where a proposition holds or fails (`b`), as `p` says it does, the expressions of `settled` have
values, and the truth that it gives. -/
theorem settled_ok (hO : O.Sound) (hAL : Inox.FLocal.ALocal A) :
    ∀ (n : Nat) (p : Option Bool) (q : Expr) (b : Bool), (∀ c, p = some c → c = b) →
      ftruthA A noGraph O P f env q = .Ok b →
      ∀ r ∈ settled n p q, ∃ v, fevalA A noGraph O P f env r.2 = .Ok v ∧
        ∀ c, r.1 = some c → boolTop r.2 = true → v = .BoolV c
  | 0, _, _, _, _, _, _, he => by simp [settled] at he
  | n + 1, p, q, b, hp, h, e, he => by
    have ih := settled_ok hO hAL n
    have hn : ∀ {b : Bool}, ∀ c, (none : Option Bool) = some c → c = b := fun _ h => by cases h
    have ext : ∀ {a c : Expr}, (∃ v, fevalA A noGraph O P f env a = .Ok v) →
        (∃ v, fevalA A noGraph O P f env c = .Ok v) → e ∈ [((none : Option Bool), a), (none, c)] →
        ∃ v, fevalA A noGraph O P f env e.2 = .Ok v ∧
          ∀ c, e.1 = some c → boolTop e.2 = true → v = .BoolV c := by
      rintro a c ⟨v, hv⟩ ⟨w, hw⟩ he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨v, hv, fun _ h => by cases h⟩
      · exact ⟨w, hw, fun _ h => by cases h⟩
    simp only [settled] at he
    split at he
    · simp at he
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
    · next es =>
      rw [ftruthA] at h
      split at he
      · next hpt =>
        obtain rfl := hp true hpt
        obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
        exact ih _ a true (fun c hc => by cases hc; rfl) (by simpa using ftruth_allA_parts h a ha) e he
      · obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
        obtain ⟨c, hc⟩ := ftruth_first (.inl h) a ha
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
        obtain ⟨c, hc⟩ := ftruth_first (.inr h) a ha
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
    · next l r =>
      refine ext ?_ ?_ he <;>
      · rw [ftruthA] at h
        repeat' (first | exact ⟨_, by assumption⟩ | split at h | cases h)
    · next l r =>
      refine ext ?_ ?_ he <;>
      · rw [ftruthA] at h
        repeat' (first | exact ⟨_, by assumption⟩ | split at h | cases h)
    · next l r =>
      refine ext ?_ ?_ he <;>
      · rw [ftruthA] at h
        repeat' (first | exact ⟨_, by assumption⟩ | split at h | cases h)
    · rw [List.mem_singleton] at he
      subst he
      obtain ⟨v, hv⟩ := ftruth_feval h
      refine ⟨v, hv, fun c hc hb => ?_⟩
      dsimp only at hc hb
      have hf : propForm q = false := by
        unfold boolTop at hb; split at hb <;> first | rfl | cases hb
      rw [leaf_bool hf h fun v hv => boolTop_ok hb hv] at hv
      cases hv
      rw [hp c hc]

/-- What `queryKnown` says holds in every environment where the constraints hold. -/
theorem queryKnown_ok {K : Ask} (hO : O.Sound) (hTW : O.Answered) {tys : List TypeBinding}
    {vs : List Binding} {qs : List Expr}
    (h : ∀ q ∈ qs, ∃ n, ftruth noGraph O P n (.Env tys vs) q = .Ok true) :
    KnownV K O P tys (queryKnown qs) vs := by
  have H : ∀ p ∈ qs.flatMap (settled 1000 (some true)), ∃ n v,
      feval noGraph O P n (.Env tys vs) p.2 = .Ok v ∧
        ∀ c, p.1 = some c → boolTop p.2 = true → v = .BoolV c := fun p hp => by
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨n, hn⟩ := h q hq
    obtain ⟨v, hv⟩ := settled_ok hO Inox.FLocal.asmC_local 1000 _ q true
      (fun c hc => by cases hc; rfl) hn p hp
    exact ⟨n, v, hv⟩
  refine ⟨fun _ _ _ hf => by simp [queryKnown] at hf, fun e he => ?_, fun p hp => ?_, fun _ _ _ _ _ _ hf => by simp [queryKnown] at hf, valuedCalls_nil, fun _ h => by simp [queryKnown] at h⟩
  · simp only [queryKnown] at he
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp (List.mem_filter.mp he).1
    obtain ⟨n, v, hv, -⟩ := H p hp
    obtain ⟨w, hw⟩ := Inox.Halts.readAll_ok hv he
    exact ⟨w, n, Inox.Truth.feval_sound_guarded hO hTW hw⟩
  · simp only [queryKnown] at hp
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨n, v, hv, ht⟩ := H q hq
    split at hp
    · next b e =>
      split at hp
      · next hb =>
        obtain rfl := ht b rfl hb
        exact ⟨n, truths_ok (Inox.Truth.feval_sound_guarded hO hTW hv) p hp⟩
      · simp at hp
    · simp at hp

end

end Inox.Joined
