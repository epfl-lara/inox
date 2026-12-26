/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Evaluated
public import Inox.FnEq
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
# Failures next to negated quantifiers

In programs of partial functions, Inox lowers an instance of the body of a quantifier to a
disjunction of what the body is lowered to and of where it fails. Where the query reads function
values as such, a function says where their applications fail (`Sig.fail`), whose calls evaluation
never answers and the reading `QH` of `Inox/Bridge/Props.lean` does. Where what the body is lowered
to has a value, so has every application that it evaluates, so that the other disjuncts don't hold
in that reading (`noFailQ_false`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge
open Inox.Lowered.Evaluated

/-- Whether `m`, which says where an expression that is lowered to `b` has no value, doesn't hold in
the reading `QF` where `b` has one and `K` hold: as `noFail`, where the functions of `Sq` that say
where the applications of function values fail (`failS`) don't hold of the applications that `b`
evaluates. -/
def noFailQ (Sq : List Sig) (low : Expr → Bool) (nf : Id → Option Id) (b : Expr) :
    Nat → List Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, K, m => noFail low nf b 1000 K m || match m with
    | .And (a :: ms) => noFailQ Sq low nf b n K a ||
        condOf K b 1000 a && noFailQ Sq low nf b n (a :: K) (.And ms)
    | .Or (a :: ms) => noFailQ Sq low nf b n K a && noFailQ Sq low nf b n K (.Or ms)
    | .IfExpr c x y => condOf K b 1000 c && noFailQ Sq low nf b n (c :: K) x &&
        noFailQ Sq low nf b n (.Not c :: K) y
    | .FunctionInvocation f [] (g :: es) =>
      failS Sq f && evaluates K (.Application g es) 1000 b
    | _ => false

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {Sq : List Sig}
  {Γ : List (Id × Ty)} {env : Env}

theorem feval_or_mem {f : Int} : ∀ {es : List Expr},
    feval_orA (asmC G O P) G O P f env es = .Ok (.BoolV false) →
    ∀ e ∈ es, feval G O P f env e = .Ok (.BoolV false)
  | [], _, _, he => by cases he
  | a :: es, h, e, he => by
    rw [feval_orA] at h
    split at h
    · next c hc =>
      cases c
      · rcases List.mem_cons.mp he with rfl | he
        · exact bool_ok.mp hc
        · exact feval_or_mem (by simpa using h) e he
      · simp at h
    · cases h
    · cases h

variable [FunCodes]

/-- Where `b` has a value and `K` hold, what `noFailQ` accepts doesn't hold. -/
theorem noFailQ_false (hO : O.Sound) {low : Expr → Bool} {nf : Id → Option Id} {b : Expr}
    {v : Value} (hl : ∀ q, low q = true → Evs (asmC G O P) G O P env q (.BoolV true))
    (hnf : ∀ f g, nf f = some g → FailsOf G f g) (hv : Evs (asmC G O P) G O P env b v) :
    ∀ {n : Nat} {K : List Expr} {m : Expr},
      (∀ k ∈ K, Evs (asmC G O P) G O P env k (.BoolV true)) → noFailQ Sq low nf b n K m = true →
      ∃ B : Int, ∀ f, B ≤ f → QF G O P D Sq f Γ env m
  | 0, _, _, _, h => by cases h
  | n + 1, K, m, hK, h => by
    have hcond : ∀ c, condOf K b 1000 c = true →
        ∃ q, Evs (asmC G O P) G O P env c (.BoolV q) := by
      intro c hc
      obtain ⟨B1, h1⟩ := evs_all hK
      obtain ⟨B2, h2⟩ := hv
      obtain ⟨q, hq⟩ := condOf_ok (h2 (max B1 B2) (by omega)) (h1 (max B1 B2) (by omega)) hc
      exact ⟨q, evs_of hO hq⟩
    have hnot : ∀ c, Evs (asmC G O P) G O P env c (.BoolV false) →
        Evs (asmC G O P) G O P env (.Not c) (.BoolV true) :=
      fun c ⟨B, hB⟩ => ⟨B, fun f hf => not_ok.mpr (hB f hf)⟩
    have ih := fun {K m} => noFailQ_false hO hl hnf hv (n := n) (K := K) (m := m)
    unfold noFailQ at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨B, hB⟩ := noFail_false hO hl hnf hv hK h
      exact ⟨B, fun f hf => .bool (hB f hf)⟩
    split at h
    · next a ms =>
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨B, hB⟩ := ih hK h
        exact ⟨B, fun f hf => .and (.head _) (hB f hf)⟩
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨c, hc⟩ := hcond _ h1
        cases c with
        | false =>
          obtain ⟨B, hB⟩ := hc
          exact ⟨B, fun f hf => .and (.head _) (.bool (hB f hf))⟩
        | true =>
          obtain ⟨B', hB'⟩ := ih (List.forall_mem_cons.mpr ⟨hc, hK⟩) h2
          obtain ⟨B, hB⟩ := hc
          refine ⟨max B B', fun f hf => ?_⟩
          cases hB' f (by omega) with
          | and he h => exact .and (.tail _ he) h
          | bool hm =>
            refine .bool ?_
            simp only [fevalA] at hm ⊢
            rw [feval_andA, bool_ok.mpr (hB f (by omega))]
            simpa using hm
    · next a ms =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨B, hB⟩ := ih hK h1
      obtain ⟨B', hB'⟩ := ih hK h2
      refine ⟨max B B', fun f hf => .or fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact hB f (by omega)
      · cases hB' f (by omega) with
        | or h => exact h e he
        | bool hm => exact .bool (feval_or_mem (by simpa only [fevalA] using hm) e he)
    · next c x y =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨q, hq⟩ := hcond _ h1
      cases q with
      | true =>
        obtain ⟨B', hB'⟩ := ih (List.forall_mem_cons.mpr ⟨hq, hK⟩) h2
        obtain ⟨B, hB⟩ := hq
        exact ⟨max B B', fun f hf => .iteT (.bool (hB f (by omega))) (hB' f (by omega))⟩
      | false =>
        obtain ⟨B', hB'⟩ := ih (List.forall_mem_cons.mpr ⟨hnot _ hq, hK⟩) h3
        obtain ⟨B, hB⟩ := hq
        exact ⟨max B B', fun f hf => .iteF (.bool (hB f (by omega))) (hB' f (by omega))⟩
    · next f0 g es _ =>
      obtain ⟨hf0, he⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨s, hs, hsf⟩ : ∃ s, findSig Sq f0 = some s ∧ s.fail = true := by
        unfold failS at hf0
        split at hf0
        · exact ⟨_, ‹_›, hf0⟩
        · cases hf0
      obtain ⟨B1, h1⟩ := evs_all hK
      obtain ⟨B2, h2⟩ := hv
      obtain ⟨w, hw⟩ := evaluates_ok (h1 (max B1 B2) (by omega)) he (h2 (max B1 B2) (by omega))
      refine ⟨max B1 B2, fun f hf => ?_⟩
      replace hw := (Inox.FMono.feval_mono_all hO hf _ env).ok hw
      simp only [fevalA] at hw
      split at hw
      · next u hu =>
        split at hw
        · next us hus =>
          exact .called hs hsf (by rw [feval_listA, hu, hus]) fun hF => hF _ _ hw
        · cases hw
        · cases hw
      · cases hw
      · cases hw
    · cases h

end Inox.Joined
