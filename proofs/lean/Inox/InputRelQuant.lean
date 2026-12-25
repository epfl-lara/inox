/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelSim
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputRel

@[expose] public section

/-!
# The truth of quantifiers of related programs

A quantifier holds when its instances at all values hold, and fails when an instance at values
of its types fails (`asmC`). Of two related programs, the quantifiers of a family `Q` of pairs
(and the assumptions of a family `Qa`) have the same truth in related environments
(`asmR_asmC`), where:

* the instances are simulated for truth (`TSimR`) by any assignment of the source that relates to
  the target's truth as the theorem says (`hsim`): this is what the simulation of the bodies of
  the pairs gives, with the truth of their own quantifiers as a hypothesis;
* a value that a quantifier of `Q` binds, of the types of its parameters, is related to itself
  (`hV`), so that the source's quantifier binds it too;
* the oracle answers the questions of the types of the parameters of the quantifiers of `Q` alike
  in related environments of the two programs (`TypesQ`, which `TypesR` gives for all parameters);
* where the functions are partial, an instance that gets stuck in the source gets stuck in the
  target (`hstuck`), since such instances don't count.

The proof is by induction on the depth of the truth of quantifiers (`asmD`): the instances at a
depth are evaluated with the truth at the depths below, of which the induction gives the
hypothesis of `hsim`.
-/

namespace Inox.InputNorm
open Inox.Semantics

section
variable (R : Expr → Expr → Prop) (As As' : Asm) (O : Oracle) (P P' : Program)

/-- At the fuel `fuel`, wherever `a` has a truth (with the assumptions `As`, in `P`), `a'` has the
same truth (with the assumptions `As'`, in `P'`) in each related environment. -/
def TSimR (fuel : Int) (a a' : Expr) : Prop :=
  ∀ env env' r, REnv R env env' → ftruthA As noGraph O P fuel env a = .Ok r →
    ftruthA As' noGraph O P' fuel env' a' = .Ok r

/-- The assignment `As` relates to `As'` on the quantifiers of `Q` and the assumptions of `Qa`:
what the one says of them in an environment, the other says in each related one. -/
def AsmR (Q : List Param → Expr → Expr → Prop) (Qa : Expr → Expr → Prop) : Prop :=
  (∀ ps b b', Q ps b b' → ∀ env env' r, REnv R env env' → As env ps b = some r →
    As' env' ps b' = some r) ∧
  (∀ p p', Qa p p' → ∀ env env' r, REnv R env env' → As.as env p = some r →
    As'.as env' p' = some r)

/-- The oracle answers the questions of the types of parameters alike in related environments of
`P` and `P'`. -/
def TypesR : Prop :=
  ∀ penv penv' vs ps, REnv R penv penv' →
    (O.WFC (.params_have_types P penv vs ps) ↔ O.WFC (.params_have_types P' penv' vs ps)) ∧
      O.params_have_types P' penv' vs ps = O.params_have_types P penv vs ps

/-- `TypesR` at the parameters of the quantifiers of `Q` only. -/
def TypesQ (Q : List Param → Expr → Expr → Prop) : Prop :=
  ∀ ps b b', Q ps b b' → ∀ penv penv' vs, REnv R penv penv' →
    (O.WFC (.params_have_types P penv vs ps) ↔ O.WFC (.params_have_types P' penv' vs ps)) ∧
      O.params_have_types P' penv' vs ps = O.params_have_types P penv vs ps
end

theorem TypesR.typesQ {R : Expr → Expr → Prop} {O : Oracle} {P P' : Program}
    (h : TypesR R O P P') (Q : List Param → Expr → Expr → Prop) : TypesQ R O P P' Q :=
  fun ps _ _ _ penv penv' vs he => h penv penv' vs ps he

variable {R : Expr → Expr → Prop} {O : Oracle} {P P' : Program}

theorem tinst_sim {A A' : Asm} {m : Int} {b b' : Expr} (h : TSimR R A A' O P P' m b b')
    {env env' : Env} (he : REnv R env env') {ps : List Param} {vs vs' : List Value}
    (hv : RVs R vs vs') {r : Bool} (hm : ftinstanceA A noGraph O P m env ps vs b = .Ok r) :
    ftinstanceA A' noGraph O P' m env' ps vs' b' = .Ok r := by
  cases he with
  | env hbs =>
    simp only [ftinstanceA] at hm ⊢
    rcases e : bind_all (param_ids ps) vs with bs | _ | _ <;> simp only [e] at hm <;>
      try cases hm
    obtain ⟨bs', e', hr⟩ := hv.bindAll e
    rw [e']
    exact h _ _ _ (.env (hr.append hbs)) hm

theorem inst_stuck {A A' : Asm} {b b' : Expr} {env env' : Env} (he : REnv R env env')
    {ps : List Param} {vs vs' : List Value} (hv : RVs R vs vs')
    (hs : ∀ fuel e e', REnv R e e' → fevalA A noGraph O P fuel e b = .Stuck →
      ∃ m, fevalA A' noGraph O P' m e' b' = .Stuck)
    {m : Int} (hm : finstanceA A noGraph O P m env ps vs b = .Stuck) :
    ∃ m', finstanceA A' noGraph O P' m' env' ps vs' b' = .Stuck := by
  cases he with
  | env hbs =>
    simp only [finstanceA] at hm ⊢
    rcases e : bind_all (param_ids ps) vs with bs | _ | _ <;> simp only [e] at hm <;>
      try cases hm
    · obtain ⟨bs', e', hr⟩ := hv.bindAll e
      obtain ⟨m', hm'⟩ := hs _ _ _ (.env (hr.append hbs)) hm
      exact ⟨m', by rw [e']; exact hm'⟩
    · exact ⟨0, by rw [hv.bindStuck e]⟩

/-- The quantifiers of `Q` and the assumptions of `Qa` have the same truth in related programs,
where their instances are simulated for truth given that they do. -/
theorem asmR_asmC (hO : O.Sound) (hft : partialFns P' = partialFns P)
    {Q : List Param → Expr → Expr → Prop} {Qa : Expr → Expr → Prop} (hT : TypesQ R O P P' Q)
    (hV : ∀ ps b b', Q ps b b' → ∀ penv vs,
      (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
        RVs R vs vs)
    (hQ : ∀ ps b b', Q ps b b' → ∀ x, occurs_free x (.Forall ps b') = occurs_free x (.Forall ps b))
    (hQa : ∀ p p', Qa p p' → ∀ x, occurs_free x p' = occurs_free x p)
    (hsim : ∀ A, AsmR R A (asmC noGraph O P') Q Qa → ∀ fuel,
      (∀ ps b b', Q ps b b' → TSimR R A (asmC noGraph O P') O P P' fuel b b') ∧
      (∀ p p', Qa p p' → TSimR R A (asmC noGraph O P') O P P' fuel p p'))
    (hstuck : partialFns P = true → ∀ A, AsmR R A (asmC noGraph O P') Q Qa →
      ∀ ps b b', Q ps b b' → ∀ fuel e e', REnv R e e' → fevalA A noGraph O P fuel e b = .Stuck →
        ∃ m, fevalA (asmC noGraph O P') noGraph O P' m e' b' = .Stuck) :
    AsmR R (asmC noGraph O P) (asmC noGraph O P') Q Qa := by
  suffices h : ∀ d, AsmR R (asmD noGraph O P d) (asmC noGraph O P') Q Qa from h _
  intro d
  induction d with
  | zero =>
    refine ⟨fun _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ h => ?_⟩ <;> cases h
  | node g ih =>
    refine ⟨fun ps b b' hq env env' r he h => ?_, fun p p' hq env env' r he h => ?_⟩
    · have hc : REnv R (capture env (.Forall ps b)) (capture env' (.Forall ps b')) :=
        he.capture (hQ ps b b' hq)
      have hpc : REnv R (capture env (.Forall ps (.BooleanLiteral true)))
          (capture env' (.Forall ps (.BooleanLiteral true))) := he.capture fun _ => rfl
      rcases Inox.FMono.asmD_node_inv h with ⟨rfl, vs, hw, hv, m, hm⟩ | ⟨rfl, ht⟩
      · obtain ⟨hw', hv'⟩ := hT ps b b' hq _ _ vs hpc
        refine (Inox.FMono.asmC_false_iff hO).2 ⟨vs, hw'.1 hw, hv'.trans hv, m, ?_⟩
        exact tinst_sim ((hsim _ (ih _ _ _ _) m).1 ps b b' hq) hc (hV ps b b' hq _ vs fun _ => hv) hm
      · refine (Inox.FMono.asmC_true_iff hO).2 fun vs hvs' hns' => ?_
        obtain ⟨hw', hv'⟩ := hT ps b b' hq _ _ vs hpc
        have hvs := fun hw => hv' ▸ hvs' (hw'.1 hw)
        obtain ⟨m, hm⟩ := ht vs hvs fun hp hb ⟨m, hm⟩ => hns' (hft ▸ hp) hb
          (inst_stuck hc (hV ps b b' hq _ vs hvs)
            (hstuck hp _ (ih _ _ _ _) ps b b' hq) hm)
        exact ⟨m, tinst_sim ((hsim _ (ih _ _ _ _) m).1 ps b b' hq) hc (hV ps b b' hq _ vs hvs) hm⟩
    · obtain ⟨m, hm⟩ := Inox.FMono.asmD_node_as_inv h
      exact Inox.FMono.asmC_as_of_capture hO
        ((hsim _ (ih _ _ _ _) m).2 p p' hq _ _ r (he.capture (hQa p p' hq)) hm)

end Inox.InputNorm
