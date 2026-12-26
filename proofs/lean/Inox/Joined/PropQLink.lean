/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Props
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The lowering of propositions to propositions

Where the query calls predicates, its expressions are propositions, which hold or fail by their
truth (`ftruth`), and not Booleans. `plowQ L Gq` checks that a proposition of the input is lowered
to a proposition of the query of the same truth: each connective to the same connective, an
assumption to an assumption whose condition is lowered from its own or holds (`Gq`), the body of an
assumption of the input to what it is lowered to, and an assumption of the query whose condition
holds around what the proposition is lowered to; the other propositions, such as the Booleans, the
quantifiers and the calls of predicates, are left to `L`. `plowQ_sound` shows that where the
proposition of the input holds or fails, with some fuel, the one of the query does, from some fuel
on, given that the leaves that `L` accepts do and that the conditions that `Gq` accepts hold.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge

set_option linter.unusedSectionVars false

/-- `g` gives the truth `r` from some fuel on. -/
def EvAt (g : Int → Result Bool) (r : Bool) : Prop := ∃ N : Int, ∀ m, N ≤ m → g m = .Ok r

theorem EvAt.both {g g' : Int → Result Bool} {r r' : Bool} (h : EvAt g r) (h' : EvAt g' r') :
    ∃ N : Int, ∀ m, N ≤ m → g m = .Ok r ∧ g' m = .Ok r' := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  exact ⟨max N N', fun m hm => ⟨hN m (le_trans (le_max_left _ _) hm),
    hN' m (le_trans (le_max_right _ _) hm)⟩⟩

mutual
/-- Whether the proposition `e` of the input is lowered to the proposition `e'` of the query, of
the same truth, with the leaves `L` and the conditions of assumptions of the query that hold `Gq`. -/
def plowQ (L : Expr → Expr → Bool) (Gq : Expr → Bool) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, e, e' => L e e' ||
    (match e, e' with
      | .PropNot a, .PropNot a' => plowQ L Gq n a a'
      | .PropAnd ps, .PropAnd ps' => plowQs L Gq n ps ps'
      | .PropOr ps, .PropOr ps' => plowQs L Gq n ps ps'
      | .PropImplies a b, .PropImplies a' b' => plowQ L Gq n a a' && plowQ L Gq n b b'
      | .PropEquals a b, .PropEquals a' b' => plowQ L Gq n a a' && plowQ L Gq n b b'
      | .PropIf c a b, .PropIf c' a' b' =>
        plowQ L Gq n c c' && plowQ L Gq n a a' && plowQ L Gq n b b'
      | .PropAssume p b, .PropAssume p' b' => (plowQ L Gq n p p' || Gq p') && plowQ L Gq n b b'
      | _, _ => false) ||
    (match e with
      | .PropAssume _ b => plowQ L Gq n b e'
      | _ => false) ||
    (match e' with
      | .PropAssume p' b' => Gq p' && plowQ L Gq n e b'
      | _ => false)
/-- `plowQ` of each proposition. -/
def plowQs (L : Expr → Expr → Bool) (Gq : Expr → Bool) : Nat → List Expr → List Expr → Bool
  | n, e :: es, e' :: es' => plowQ L Gq n e e' && plowQs L Gq n es es'
  | _, [], [] => true
  | _, _, _ => false
end

section Truth
variable {G : Graph} {O : Oracle} {P : Program}

/-- A proposition under the assumption of a proposition that holds, with some fuel, holds or fails
as the proposition does, with one more fuel. -/
theorem ftruth_propAssume_intro (hO : O.Sound) {m : Int} (hm : 0 ≤ m) {env : Env} {p b : Expr}
    {r : Bool} (hp : ∃ m0, ftruth G O P m0 env p = .Ok true) (h : ftruth G O P m env b = .Ok r) :
    ftruth G O P (m + 1) env (.PropAssume p b) = .Ok r := by
  have has := (asmC_as_iff hO).2 hp
  have hv : feval G O P (m + 1) env (.PropAssume p b) = feval G O P (m + 1) env b := by
    rw [fevalA, has]
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, hv]
  cases hf : propForm b
  · rw [← ftruthA_leaf _ _ _ _ _ _ hf]
    exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : m ≤ m + 1) b _).ok h
  · rw [feval_propForm hf]
    have hn : ¬ (m + 1 ≤ 0) := by omega
    simp only [leafT, hn, hf, ↓reduceIte, Int.add_sub_cancel]
    rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
    exact h

theorem ftruth_not_inv {n : Int} {env : Env} {a : Expr} {r : Bool}
    (h : ftruth G O P n env (.PropNot a) = .Ok r) : ftruth G O P n env a = .Ok (!r) := by
  rw [ftruthA] at h
  split at h
  · rename_i c hc; cases h; simpa using hc
  · cases h
  · cases h

theorem ftruth_implies_inv {n : Int} {env : Env} {a b : Expr} {r : Bool}
    (h : ftruth G O P n env (.PropImplies a b) = .Ok r) :
    ∃ c, ftruth G O P n env a = .Ok c ∧ (c = true → ftruth G O P n env b = .Ok r) ∧
      (c = false → r = true) := by
  rw [ftruthA] at h
  split at h
  · rename_i c hc
    refine ⟨c, hc, fun hct => ?_, fun hcf => ?_⟩
    · subst hct; simpa using h
    · subst hcf; simp at h; exact h ▸ rfl
  · cases h
  · cases h

theorem ftruth_equals_inv {n : Int} {env : Env} {a b : Expr} {r : Bool}
    (h : ftruth G O P n env (.PropEquals a b) = .Ok r) :
    ∃ c d, ftruth G O P n env a = .Ok c ∧ ftruth G O P n env b = .Ok d ∧ r = (c == d) := by
  rw [ftruthA] at h
  split at h
  · rename_i c hc
    split at h
    · rename_i d hd; cases h; exact ⟨c, d, hc, hd, rfl⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem ftruth_if_inv {n : Int} {env : Env} {c a b : Expr} {r : Bool}
    (h : ftruth G O P n env (.PropIf c a b) = .Ok r) :
    ∃ t, ftruth G O P n env c = .Ok t ∧ ftruth G O P n env (if t then a else b) = .Ok r := by
  rw [ftruthA] at h
  split at h
  · rename_i t ht
    refine ⟨t, ht, ?_⟩
    cases t <;> simpa using h
  · cases h
  · cases h

theorem ftruth_all_inv {n : Int} {env : Env} {e : Expr} {es : List Expr} {r : Bool}
    (h : ftruth_allA (asmC G O P) G O P n env (e :: es) = .Ok r) :
    ∃ c, ftruth G O P n env e = .Ok c ∧
      (c = true → ftruth_allA (asmC G O P) G O P n env es = .Ok r) ∧ (c = false → r = false) := by
  rw [ftruth_allA] at h
  split at h
  · rename_i c hc
    refine ⟨c, hc, fun hct => ?_, fun hcf => ?_⟩
    · subst hct; simpa using h
    · subst hcf; simp at h; exact h ▸ rfl
  · cases h
  · cases h

theorem ftruth_any_inv {n : Int} {env : Env} {e : Expr} {es : List Expr} {r : Bool}
    (h : ftruth_anyA (asmC G O P) G O P n env (e :: es) = .Ok r) :
    ∃ c, ftruth G O P n env e = .Ok c ∧
      (c = false → ftruth_anyA (asmC G O P) G O P n env es = .Ok r) ∧ (c = true → r = true) := by
  rw [ftruth_anyA] at h
  split at h
  · rename_i c hc
    refine ⟨c, hc, fun hcf => ?_, fun hct => ?_⟩
    · subst hcf; simpa using h
    · subst hct; simp at h; exact h ▸ rfl
  · cases h
  · cases h

end Truth

section Sound
variable {Gs G : Graph} {O : Oracle} {P Pq : Program} {env env' : Env}
  {L : Expr → Expr → Bool} {Gq : Expr → Bool}

/-- What `plowQ` at the fuel `n` says of the truths of the propositions. -/
def PlowQOk (Gs G : Graph) (O : Oracle) (P Pq : Program) (env env' : Env)
    (L : Expr → Expr → Bool) (Gq : Expr → Bool) (n : Nat) : Prop :=
  ∀ f e e' r, plowQ L Gq n e e' = true → ftruth Gs O P f env e = .Ok r →
    EvAt (fun m => ftruth G O Pq m env' e') r

/-- The lowering of lists of propositions, given that of propositions. -/
theorem plowQs_sound_of {n : Nat} (hE : PlowQOk Gs G O P Pq env env' L Gq n) :
    ∀ ps ps', plowQs L Gq n ps ps' = true →
      (∀ f r, ftruth_allA (asmC Gs O P) Gs O P f env ps = .Ok r →
        EvAt (fun m => ftruth_allA (asmC G O Pq) G O Pq m env' ps') r) ∧
      (∀ f r, ftruth_anyA (asmC Gs O P) Gs O P f env ps = .Ok r →
        EvAt (fun m => ftruth_anyA (asmC G O Pq) G O Pq m env' ps') r)
  | [], [], _ => ⟨fun f r h => by
        rw [ftruth_allA] at h; cases h; exact ⟨0, fun m _ => by beta_reduce; rw [ftruth_allA]⟩,
      fun f r h => by
        rw [ftruth_anyA] at h; cases h; exact ⟨0, fun m _ => by beta_reduce; rw [ftruth_anyA]⟩⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [plowQs] at h
  | e :: es, e' :: es', h => by
    simp only [plowQs, Bool.and_eq_true] at h
    have ih := plowQs_sound_of hE es es' h.2
    refine ⟨fun f r hr => ?_, fun f r hr => ?_⟩
    · obtain ⟨c, hc, hT, hF⟩ := ftruth_all_inv hr
      have he := hE f e e' c h.1 hc
      cases c
      · obtain ⟨N, hN⟩ := he
        beta_reduce at hN
        rw [hF rfl]
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_allA, hN m hm]; rfl⟩
      · obtain ⟨N, hN⟩ := he.both (ih.1 f r (hT rfl))
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_allA, (hN m hm).1]; simpa using (hN m hm).2⟩
    · obtain ⟨c, hc, hF, hT⟩ := ftruth_any_inv hr
      have he := hE f e e' c h.1 hc
      cases c
      · obtain ⟨N, hN⟩ := he.both (ih.2 f r (hF rfl))
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_anyA, (hN m hm).1]; simpa using (hN m hm).2⟩
      · obtain ⟨N, hN⟩ := he
        beta_reduce at hN
        rw [hT rfl]
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_anyA, hN m hm]; rfl⟩

/-- The lowering of propositions to propositions is sound: where a proposition of the input holds
or fails with some fuel, the proposition of the query that `plowQ` lowers it to does from some fuel
on, given that the leaves that `L` accepts do and that the conditions that `Gq` accepts hold. -/
theorem plowQ_sound (hO : O.Sound)
    (hL : ∀ f e e' r, L e e' = true → ftruth Gs O P f env e = .Ok r →
      EvAt (fun m => ftruth G O Pq m env' e') r)
    (hG : ∀ p', Gq p' = true → EvAt (fun m => ftruth G O Pq m env' p') true) :
    ∀ n, PlowQOk Gs G O P Pq env env' L Gq n := by
  intro n
  induction n with
  | zero => intro f e e' r h; simp [plowQ] at h
  | succ n ih =>
    have ihs := plowQs_sound_of ih
    intro f e e' r hp hr
    unfold plowQ at hp
    simp only [Bool.or_eq_true] at hp
    rcases hp with ((hl | hc) | hd) | ha
    · exact hL f e e' r hl hr
    · split at hc
      · -- a negation
        rename_i a a'
        obtain ⟨N, hN⟩ := ih f a a' _ hc (ftruth_not_inv hr)
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from hN m hm]; simp⟩
      · -- a conjunction
        rename_i ps ps'
        rw [ftruthA] at hr
        obtain ⟨N, hN⟩ := (ihs ps ps' hc).1 f r hr
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · -- a disjunction
        rename_i ps ps'
        rw [ftruthA] at hr
        obtain ⟨N, hN⟩ := (ihs ps ps' hc).2 f r hr
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · -- an implication
        rename_i a b a' b'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨c, hca, hT, hF⟩ := ftruth_implies_inv hr
        cases c
        · obtain ⟨N, hN⟩ := ih f a a' _ hc.1 hca
          rw [hF rfl]
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from hN m hm]; simp⟩
        · obtain ⟨N, hN⟩ := (ih f a a' _ hc.1 hca).both (ih f b b' _ hc.2 (hT rfl))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
      · -- an equivalence
        rename_i a b a' b'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨c, d, hca, hcb, rfl⟩ := ftruth_equals_inv hr
        obtain ⟨N, hN⟩ := (ih f a a' _ hc.1 hca).both (ih f b b' _ hc.2 hcb)
        exact ⟨N, fun m hm => by
          beta_reduce
          rw [ftruthA, show ftruth G O Pq m env' a' = _ from (hN m hm).1,
            show ftruth G O Pq m env' b' = _ from (hN m hm).2]⟩
      · -- a conditional
        rename_i c a b c' a' b'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨t, hct, hbr⟩ := ftruth_if_inv hr
        cases t
        · obtain ⟨N, hN⟩ := (ih f c c' _ hc.1.1 hct).both (ih f b b' _ hc.2 (by simpa using hbr))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' c' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
        · obtain ⟨N, hN⟩ := (ih f c c' _ hc.1.1 hct).both (ih f a a' _ hc.1.2 (by simpa using hbr))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' c' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
      · -- an assumption lowered to an assumption
        rename_i p b p' b'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        obtain ⟨⟨m0, hp0⟩, hb⟩ := ftruth_propAssume hO hr
        have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
          hc.1.elim (fun h => ih m0 p p' true h hp0) (hG p')
        obtain ⟨Np, hNp⟩ := hpq
        obtain ⟨N, hN⟩ := ih f b b' r hc.2 hb
        refine ⟨max N 0 + 1, fun m hm => ?_⟩
        have hm' : m = (m - 1) + 1 := by omega
        beta_reduce
        rw [hm']
        exact ftruth_propAssume_intro hO (by omega) ⟨Np, hNp Np (le_refl _)⟩
          (hN _ (by omega))
      · cases hc
    · -- the body of an assumption of the input
      split at hd
      · rename_i p b
        exact ih f b e' r hd (ftruth_propAssume hO hr).2
      · cases hd
    · -- an assumption of the query whose condition holds
      split at ha
      · rename_i p' b'
        simp only [Bool.and_eq_true] at ha
        obtain ⟨Np, hNp⟩ := hG p' ha.1
        obtain ⟨N, hN⟩ := ih f e b' r ha.2 hr
        refine ⟨max N 0 + 1, fun m hm => ?_⟩
        have hm' : m = (m - 1) + 1 := by omega
        beta_reduce
        rw [hm']
        exact ftruth_propAssume_intro hO (by omega) ⟨Np, hNp Np (le_refl _)⟩
          (hN _ (by omega))
      · cases ha

end Sound

end Inox.Joined
