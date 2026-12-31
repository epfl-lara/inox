/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.SplitProp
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
# The values of lets, in the bodies of quantifiers

A simplification may put the value of a let in the places of its variable inside of a quantifier. The
quantifier then captures other variables, so it has another value than the one before, but it holds
and fails alike. `inlineProp` does so at all terms under the connectives, quantifiers and lets of a
proposition, by `rewriteH` with the facts that the lets around a term give (`inlineProp_refines`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Closures

/-- `e` with the values that the facts `Fs` give of variables in their places, where they can take them. -/
def inlineFacts (Fs : List Fact) (e : Expr) : Expr :=
  Fs.foldl (fun e f => match f with
    | .binds x v => (substL x v 1000 e).getD e
    | _ => e) e

mutual
/-- The positions of the terms under the connectives, quantifiers and lets of `e` (`rewriteH`). -/
def propLeaves : Expr → List (List Nat)
  | .PropNot a => (propLeaves a).map (1 :: ·)
  | .Forall _ b => if Inox.FMono.propForm b then (propLeaves b).map (2 :: ·) else [[2]]
  | .PropAnd es | .PropOr es => propLeavesL 1 es
  | .PropImplies a b | .PropEquals a b | .PropAssume a b =>
    (propLeaves a).map (1 :: ·) ++ (propLeaves b).map (2 :: ·)
  | .PropIf c a b => (propLeaves c).map (1 :: ·) ++ (propLeaves a).map (2 :: ·) ++ (propLeaves b).map (3 :: ·)
  | .Assume _ a | .Let _ _ a => (propLeaves a).map (2 :: ·)
  | .IfExpr _ a b => (propLeaves a).map (2 :: ·) ++ (propLeaves b).map (3 :: ·)
  | _ => [[]]
/-- The positions of `propLeaves` in the operands `es`, the first of which is the operand `i`. -/
def propLeavesL (i : Nat) : List Expr → List (List Nat)
  | [] => []
  | e :: es => (propLeaves e).map (i :: ·) ++ propLeavesL (i + 1) es
end

/-- `e` with the values of its lets in the places of their variables. The arguments `pf`, `gp` and `gl`
are those of `rewriteH`. -/
def inlineProp {α : Type} (pf : List Fact → List Param → List Fact) (gp : α → List Param → α)
    (gl : α → Id → Expr → α) (Γ : α) (Fs : List Fact) (e : Expr) : Expr :=
  (propLeaves e).foldl (fun e p => (rewriteH pf gp gl (fun _ _ => none)
    (fun _ Fs _ e => some (inlineFacts Fs e)) (fun _ Fs _ _ e => some (inlineFacts Fs e)) Γ Fs p e).getD e) e

mutual
/-- Whether the variable `x` is free in a quantifier under the connectives and lets of `e`. -/
def inQuant (x : Id) : Expr → Bool
  | .PropNot a => inQuant x a
  | .Forall ps b => occurs_free x (.Forall ps b)
  | .PropAnd es | .PropOr es => inQuantL x es
  | .PropImplies a b | .PropEquals a b | .PropAssume a b => inQuant x a || inQuant x b
  | .PropIf c a b => inQuant x c || inQuant x a || inQuant x b
  | .Assume _ a => inQuant x a
  | .Let y _ a => y != x && inQuant x a
  | .IfExpr _ a b => inQuant x a || inQuant x b
  | _ => false
/-- `inQuant` of one of the operands. -/
def inQuantL (x : Id) : List Expr → Bool
  | [] => false
  | e :: es => inQuant x e || inQuantL x es
end

mutual
/-- The variables of the lets under the connectives and lets of `e` that are free in a quantifier of the
let's body. The lowering names the quantifier, and what it names the value of the variable is free in. -/
def quantLets : Expr → List Id
  | .Let x _ b => (if inQuant x b then [x] else []) ++ quantLets b
  | .PropNot a | .Assume _ a => quantLets a
  | .PropAnd es | .PropOr es => quantLetsL es
  | .PropImplies a b | .PropEquals a b | .PropAssume a b | .IfExpr _ a b => quantLets a ++ quantLets b
  | .PropIf c a b => quantLets c ++ quantLets a ++ quantLets b
  | _ => []
/-- `quantLets` of the operands. -/
def quantLetsL : List Expr → List Id
  | [] => []
  | e :: es => quantLets e ++ quantLetsL es
end

section
variable {O : Oracle} {P : Program}

/-- Where the facts hold, a term has the value of the one with the values in the places of variables. -/
theorem inlineFacts_eval {fuel : Int} {env : Env} :
    ∀ (Fs : List Fact) (e : Expr), (∀ f ∈ Fs, f.Holds O P fuel env) →
      feval noGraph O P fuel env (inlineFacts Fs e) = feval noGraph O P fuel env e
  | [], _, _ => rfl
  | f :: Fs, e, h => by
    refine (inlineFacts_eval Fs _ fun g hg => h g (.tail _ hg)).trans ?_
    dsimp only
    split
    · next x v =>
      cases hs : substL x v 1000 e with
      | none => rfl
      | some e' =>
        obtain ⟨w, hx, hv⟩ := h _ (.head _)
        rw [Option.getD_some, ← substL_eval Inox.FLocal.asmC_local hv 1000 e e' hs]
        obtain ⟨tys, vs⟩ := env
        refine Inox.FLocal.feval_local (fun z _ => ?_) fuel
        by_cases hz : z = x
        · subst hz; simpa [lookup_var, env_vars] using hx.symm
        · simp [lookup_var, hz]
    · rfl

/-- Terms that have the same values where the facts hold do so for `rewriteH`. -/
theorem refinesH_of_eq (hO : O.Sound) {H : Env → Prop} {Fs : List Fact} {t t' : Expr}
    (h : ∀ fuel env, (∀ f ∈ Fs, f.Holds O P fuel env) →
      feval noGraph O P fuel env t' = feval noGraph O P fuel env t) : RefinesH O P H Fs t t' :=
  fun fuel env _ hF _ ht => truth_val hO (fun _ hv => ⟨fuel, (h fuel env hF).trans hv⟩) ht

/-- Steps follow each other. -/
theorem refinesH_trans (hO : O.Sound) {H : Env → Prop} {Fs : List Fact} {a b c : Expr}
    (h1 : RefinesH O P H Fs a b) (h2 : RefinesH O P H Fs b c) : RefinesH O P H Fs a c := by
  intro fuel env r hF hH ht
  obtain ⟨m, hm⟩ := h1 fuel env r hF hH ht
  exact h2 ((fuel.toNat + m.toNat : Nat) : Int) env r
    (facts_mono hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hF) hH
    (truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm)

/-- The values of the lets take the places of their variables. -/
theorem inlineProp_refines (hO : O.Sound) {α : Type} {H : α → Env → Prop}
    {pf : List Fact → List Param → List Fact} {gp : α → List Param → α} {gl : α → Id → Expr → α}
    (hpf : ∀ Fs ps, BodyFacts O P Fs (pf Fs ps) ps) (hgp : ∀ Γ ps, BodyCtx O P (H Γ) (H (gp Γ ps)) ps)
    (hgl : ∀ Γ x v n env w, H Γ env → feval noGraph O P n env v = .Ok w →
      H (gl Γ x v) (env_bind env x w)) (Γ : α) (Fs : List Fact) (e : Expr) :
    RefinesH O P (H Γ) Fs e (inlineProp pf gp gl Γ Fs e) := by
  unfold inlineProp
  generalize propLeaves e = ps
  induction ps generalizing e with
  | nil => exact refinesH_of refinesT_refl
  | cons p ps ih =>
    refine refinesH_trans hO ?_ (ih _)
    dsimp only
    cases h : rewriteH pf gp gl (fun _ _ => none) (fun _ Fs _ e => some (inlineFacts Fs e))
      (fun _ Fs _ _ e => some (inlineFacts Fs e)) Γ Fs p e with
    | none => exact refinesH_of refinesT_refl
    | some e' =>
      have hn : ∀ {Fs : List Fact} {t : Expr} (fuel : Int) (env : Env), (∀ f ∈ Fs, f.Holds O P fuel env) →
          feval noGraph O P fuel env (.Not (inlineFacts Fs t)) = feval noGraph O P fuel env (.Not t) :=
        fun fuel env hF => by simp only [fevalA, feval_boolA, inlineFacts_eval _ _ hF]
      refine rewriteH_refines (r := fun _ _ => none)
        (fb := fun _ Fs _ e => some (inlineFacts Fs e)) (fq := fun _ Fs _ _ e => some (inlineFacts Fs e))
        hO hpf hgp hgl (fun _ _ _ h => by cases h) (fun _ Fs _ t _ h => ?_)
        (fun _ Fs _ _ t _ h => ?_) _ _ _ _ _ h
      · cases h; exact refinesH_of_eq hO fun _ _ => inlineFacts_eval _ _
      · cases h
        exact ⟨⟨refinesH_of_eq hO fun _ _ => inlineFacts_eval _ _,
            fun _ fuel env hF _ _ hs => ⟨fuel, (inlineFacts_eval _ _ hF).trans hs⟩⟩,
          refinesH_of_eq hO hn, fun _ fuel env hF _ _ hs => ⟨fuel, (hn fuel env hF).trans hs⟩⟩

end

end Inox.Joined
