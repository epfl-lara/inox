/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PropLink
public import Inox.Joined.PropQLink
import all Inox.FEval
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
# Propositions of the input lowered to propositions of the query, at a truth

The query states some propositions of the input as propositions, and not as Booleans: a quantifier
whose body is a disjunction of a quantifier and of a Boolean, say, which only holds or fails by its
truth (`ftruth`). `plowT L n γ pos p p'` checks that where the proposition `p` of the input has the
truth `pos`, the proposition `p'` of the query has it too, from some fuel on: `p'` is a leaf that `L`
lowers `p` to at that truth, a disjunction or a conjunction of the operands of `p` as a
disjunction or as a conjunction (`propParts`, which sees an implication as the disjunction of the
negation of its premise and of its conclusion, and removes double negations), a negation, or a conditional. As the
connectives of the query read their operands in order, a disjunction that holds needs the operands
before the one that holds to fail, where those of the input fail, and a conjunction that fails needs
those before the one that fails to hold: so a disjunction is lowered at `true` where its operands are
lowered at `true` and all but the last at `false` too. `plowT_sound` shows it, given that the leaves
are sound.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge

set_option linter.unusedSectionVars false

mutual
/-- Whether the proposition `p` of the input, where it has the truth `pos`, is lowered to the
proposition `p'` of the query, which then has it too: a leaf of `L`, the disjunction or the
conjunction of the operands of `p` that `propParts` gives, a negation, or a conditional, whose condition is
lowered at both truths. -/
def plowT {C : Type} (L : C → Bool → Expr → Expr → Bool) : Nat → C → Bool → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, γ, pos, p, p' => L γ pos p p' ||
    match p' with
    | .PropOr qs =>
      let ps := propParts 1000 true false p
      if pos then plowTs L n γ true ps qs && plowTs L n γ false ps.dropLast qs.dropLast
      else plowTs L n γ false ps qs
    | .PropAnd qs =>
      let ps := propParts 1000 false false p
      if pos then plowTs L n γ true ps qs
      else plowTs L n γ false ps qs && plowTs L n γ true ps.dropLast qs.dropLast
    | .PropNot a' => match p with
      | .PropNot a => plowT L n γ (!pos) a a'
      | _ => false
    | .PropIf c' a' b' => match p with
      | .IfExpr c a b | .PropIf c a b =>
        plowT L n γ true c c' && plowT L n γ false c c' && plowT L n γ pos a a' && plowT L n γ pos b b'
      | _ => false
    | _ => false
/-- `plowT` of each proposition, at the same truth. -/
def plowTs {C : Type} (L : C → Bool → Expr → Expr → Bool) : Nat → C → Bool → List Expr → List Expr → Bool
  | n, γ, pos, p :: ps, p' :: ps' => plowT L n γ pos p p' && plowTs L n γ pos ps ps'
  | _, _, _, [], [] => true
  | _, _, _, _, _ => false
end

section Sound
variable [FunTyping] [FunCodes] {A : Asm} {Gs G : Graph} {O : Oracle} {P Pq : Program} {f : Int} {env env' : Env}
  {C : Type} {L : C → Bool → Expr → Expr → Bool} {γ : C} {n : Nat} {ps : List Expr}

/-- The disjunction of the query holds where the one of the input does: the operands of the input
that come before the one that holds fail, and the query has them failing too. -/
theorem anyT_true
    (ihT : ∀ p p', p ∈ ps → plowT L n γ true p p' = true → ftruthA A Gs O P f env p = .Ok true →
      EvAt (fun m => ftruth G O Pq m env' p') true)
    (ihF : ∀ p p', p ∈ ps → plowT L n γ false p p' = true → ftruthA A Gs O P f env p = .Ok false →
      EvAt (fun m => ftruth G O Pq m env' p') false) :
    ∀ {ps0 qs : List Expr}, (∀ p ∈ ps0, p ∈ ps) → plowTs L n γ true ps0 qs = true →
      plowTs L n γ false ps0.dropLast qs.dropLast = true →
      ftruth_anyA A Gs O P f env ps0 = .Ok true →
      EvAt (fun m => ftruth_any G O Pq m env' qs) true
  | [], _, _, _, _, h => by simp [ftruth_anyA] at h
  | _ :: _, [], _, h, _, _ => by simp [plowTs] at h
  | p :: ps0, q :: qs, hsub, hT, hF, h => by
    simp only [plowTs, Bool.and_eq_true] at hT
    rw [ftruth_anyA] at h
    split at h
    · next c hc =>
      cases c
      · -- the first operand fails, so another one holds after it
        simp only [Bool.false_eq_true, dite_false] at h
        cases ps0 with
        | nil => simp [ftruth_anyA] at h
        | cons p1 ps1 =>
          cases qs with
          | nil => simp [plowTs] at hT
          | cons q1 qs1 =>
            simp only [List.dropLast_cons_cons, plowTs, Bool.and_eq_true] at hF
            obtain ⟨N, hN⟩ := (ihF p q (hsub p List.mem_cons_self) hF.1 hc).both
              (anyT_true ihT ihF (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hT.2
                (by simpa only [List.dropLast_cons_cons] using hF.2) h)
            refine ⟨N, fun m hm => ?_⟩
            obtain ⟨h1, h2⟩ := hN m hm
            beta_reduce; rw [ftruth_anyA, h1]
            simpa using h2
      · obtain ⟨N, hN⟩ := ihT p q (hsub p List.mem_cons_self) hT.1 hc
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_anyA, hN m hm]; simp⟩
    · cases h
    · cases h

/-- The disjunction of the query fails where the one of the input does: all its operands fail. -/
theorem anyT_false
    (ihF : ∀ p p', p ∈ ps → plowT L n γ false p p' = true → ftruthA A Gs O P f env p = .Ok false →
      EvAt (fun m => ftruth G O Pq m env' p') false) :
    ∀ {ps0 qs : List Expr}, (∀ p ∈ ps0, p ∈ ps) → plowTs L n γ false ps0 qs = true →
      ftruth_anyA A Gs O P f env ps0 = .Ok false →
      EvAt (fun m => ftruth_any G O Pq m env' qs) false
  | [], [], _, _, _ => ⟨0, fun m _ => by beta_reduce; rw [ftruth_anyA]⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [plowTs] at h
  | p :: ps0, q :: qs, hsub, hF, h => by
    simp only [plowTs, Bool.and_eq_true] at hF
    rw [ftruth_anyA] at h
    split at h
    · next c hc =>
      cases c
      · simp only [Bool.false_eq_true, dite_false] at h
        obtain ⟨N, hN⟩ := (ihF p q (hsub p List.mem_cons_self) hF.1 hc).both
          (anyT_false ihF (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hF.2 h)
        refine ⟨N, fun m hm => ?_⟩
        obtain ⟨h1, h2⟩ := hN m hm
        beta_reduce; rw [ftruth_anyA, h1]
        simpa using h2
      · simp at h
    · cases h
    · cases h

/-- The conjunction of the query holds where the one of the input does: all its operands hold. -/
theorem allT_true
    (ihT : ∀ p p', p ∈ ps → plowT L n γ true p p' = true → ftruthA A Gs O P f env p = .Ok true →
      EvAt (fun m => ftruth G O Pq m env' p') true) :
    ∀ {ps0 qs : List Expr}, (∀ p ∈ ps0, p ∈ ps) → plowTs L n γ true ps0 qs = true →
      ftruth_allA A Gs O P f env ps0 = .Ok true →
      EvAt (fun m => ftruth_all G O Pq m env' qs) true
  | [], [], _, _, _ => ⟨0, fun m _ => by beta_reduce; rw [ftruth_allA]⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [plowTs] at h
  | p :: ps0, q :: qs, hsub, hT, h => by
    simp only [plowTs, Bool.and_eq_true] at hT
    rw [ftruth_allA] at h
    split at h
    · next c hc =>
      cases c
      · simp at h
      · simp only [dite_true] at h
        obtain ⟨N, hN⟩ := (ihT p q (hsub p List.mem_cons_self) hT.1 hc).both
          (allT_true ihT (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hT.2 h)
        refine ⟨N, fun m hm => ?_⟩
        obtain ⟨h1, h2⟩ := hN m hm
        beta_reduce; rw [ftruth_allA, h1]
        simpa using h2
    · cases h
    · cases h

/-- The conjunction of the query fails where the one of the input does: the operands of the input
that come before the one that fails hold, and the query has them holding too. -/
theorem allT_false
    (ihT : ∀ p p', p ∈ ps → plowT L n γ true p p' = true → ftruthA A Gs O P f env p = .Ok true →
      EvAt (fun m => ftruth G O Pq m env' p') true)
    (ihF : ∀ p p', p ∈ ps → plowT L n γ false p p' = true → ftruthA A Gs O P f env p = .Ok false →
      EvAt (fun m => ftruth G O Pq m env' p') false) :
    ∀ {ps0 qs : List Expr}, (∀ p ∈ ps0, p ∈ ps) → plowTs L n γ false ps0 qs = true →
      plowTs L n γ true ps0.dropLast qs.dropLast = true →
      ftruth_allA A Gs O P f env ps0 = .Ok false →
      EvAt (fun m => ftruth_all G O Pq m env' qs) false
  | [], _, _, _, _, h => by simp [ftruth_allA] at h
  | _ :: _, [], _, h, _, _ => by simp [plowTs] at h
  | p :: ps0, q :: qs, hsub, hF, hT, h => by
    simp only [plowTs, Bool.and_eq_true] at hF
    rw [ftruth_allA] at h
    split at h
    · next c hc =>
      cases c
      · obtain ⟨N, hN⟩ := ihF p q (hsub p List.mem_cons_self) hF.1 hc
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_allA, hN m hm]; simp⟩
      · -- the first operand holds, so another one fails after it
        simp only [dite_true] at h
        cases ps0 with
        | nil => simp [ftruth_allA] at h
        | cons p1 ps1 =>
          cases qs with
          | nil => simp [plowTs] at hF
          | cons q1 qs1 =>
            simp only [List.dropLast_cons_cons, plowTs, Bool.and_eq_true] at hT
            obtain ⟨N, hN⟩ := (ihT p q (hsub p List.mem_cons_self) hT.1 hc).both
              (allT_false ihT ihF (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hF.2
                (by simpa only [List.dropLast_cons_cons] using hT.2) h)
            refine ⟨N, fun m hm => ?_⟩
            obtain ⟨h1, h2⟩ := hN m hm
            beta_reduce; rw [ftruth_allA, h1]
            simpa using h2
    · cases h
    · cases h

/-- **The lowering of propositions at a truth is sound**: where the proposition of the input has the
truth `pos`, with some fuel, the one of the query that `plowT` lowers it to has it too, from some
fuel on, given that the leaves that `L` accepts do. -/
theorem plowT_sound (hO : O.Sound) (hA : Inox.FLocal.ALocal A)
    (hL : ∀ pos e e', L γ pos e e' = true → ftruthA A Gs O P f env e = .Ok pos →
      EvAt (fun m => ftruth G O Pq m env' e') pos) :
    ∀ n pos p p', plowT L n γ pos p p' = true → ftruthA A Gs O P f env p = .Ok pos →
      EvAt (fun m => ftruth G O Pq m env' p') pos := by
  intro n
  induction n with
  | zero => intro pos p p' h; simp [plowT] at h
  | succ n ih =>
    intro pos p p' h0 hp
    unfold plowT at h0
    rcases Bool.or_eq_true_iff.mp h0 with hl | h
    · exact hL pos p p' hl hp
    split at h
    · next qs =>
      have hps := propParts_truth (A := A) (G := Gs) (O := O) (P := P) (f := f) (env := env) 1000
        (k := true) (neg := false) hp
      simp only [partsTruth, ite_true, Bool.bne_false] at hps
      have ihT := fun p0 p0' (_ : p0 ∈ propParts 1000 true false p) => ih true p0 p0'
      have ihF := fun p0 p0' (_ : p0 ∈ propParts 1000 true false p) => ih false p0 p0'
      cases pos
      · simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨N, hN⟩ := anyT_false ihF (fun _ h => h) h hps
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · simp only [ite_true, Bool.and_eq_true] at h
        obtain ⟨N, hN⟩ := anyT_true ihT ihF (fun _ h => h) h.1 h.2 hps
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
    · next qs =>
      have hps := propParts_truth (A := A) (G := Gs) (O := O) (P := P) (f := f) (env := env) 1000
        (k := false) (neg := false) hp
      simp only [partsTruth, Bool.false_eq_true, ite_false, Bool.bne_false] at hps
      have ihT := fun p0 p0' (_ : p0 ∈ propParts 1000 false false p) => ih true p0 p0'
      have ihF := fun p0 p0' (_ : p0 ∈ propParts 1000 false false p) => ih false p0 p0'
      cases pos
      · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
        obtain ⟨N, hN⟩ := allT_false ihT ihF (fun _ h => h) h.1 h.2 hps
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · simp only [ite_true] at h
        obtain ⟨N, hN⟩ := allT_true ihT (fun _ h => h) h hps
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
    · next a' =>
      split at h
      · next a =>
        rw [ftruthA] at hp
        split at hp
        · next c hc =>
          simp only [Result.Ok.injEq] at hp
          subst hp
          obtain ⟨N, hN⟩ := ih (!!c) a a' (by simpa using h) (by simpa using hc)
          beta_reduce at hN
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA, hN m hm]; simp⟩
        · cases hp
        · cases hp
      · cases h
    · next c' a' b' =>
      have hif : ∀ {c a b : Expr}, (∃ t, ftruthA A Gs O P f env c = .Ok t ∧
            ftruthA A Gs O P f env (if t then a else b) = .Ok pos) →
          (plowT L n γ true c c' && plowT L n γ false c c' && plowT L n γ pos a a' && plowT L n γ pos b b') = true →
          EvAt (fun m => ftruth G O Pq m env' (.PropIf c' a' b')) pos := by
        rintro c a b ⟨t, hc, hb⟩ h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        obtain ⟨N, hN⟩ : EvAt (fun m => ftruth G O Pq m env' c') t := by
          cases t
          · exact ih false c c' h2 hc
          · exact ih true c c' h1 hc
        obtain ⟨N', hN'⟩ : EvAt (fun m => ftruth G O Pq m env' (if t then a' else b')) pos := by
          cases t
          · exact ih pos b b' h4 (by simpa using hb)
          · exact ih pos a a' h3 (by simpa using hb)
        refine ⟨max N N', fun m hm => ?_⟩
        have e1 := hN m (by omega)
        have e2 := hN' m (by omega)
        beta_reduce at e1 e2 ⊢
        rw [ftruthA, e1]
        cases t <;> simpa using e2
      split at h
      · obtain ⟨t, hc, hb⟩ := Inox.Joined.ftruth_ite hO hA hp
        exact hif ⟨t, ftruth_of_boolA hc, hb⟩ h
      · exact hif (Inox.Joined.ftruth_propIf hp) h
      · cases h
    · cases h

end Sound

end Inox.Joined
