/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.Sound
public import Inox.Justified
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
# The instances of the axioms

An `Instance` rule of kind `axiom` instantiates the body of a quantification `q` that holds where
its path does, at terms that its matchers matched, under an enabler `e` that implies that path: its
clause is `(=> e φ)`, where `φ` is an instance of `q`. It holds wherever `e` implies `q`.

The enabler implies `q` through the counterexample of `q`: the template of the expression where
`q` is has a local symbol `c` for its value, which the counterexample instance defines as the
instance `ψ` of `q` at a counterexample (`skolemsJ`), and `e` is defined from `c`. Where the
counterexample is one (`CxOkJ`), `ψ` implies `q`. So the check (`axiomB`) is that `(=> e ψ)`
holds once the definitions that the clauses before it state are put in place (`defsOf`): those of
the fresh-symbol steps, such as the definition of `e`, and those that the facts before it state,
such as `c` being the negated instance that `e` is defined from, with the guarded definitions of
the counterexamples where the base clauses make their guards true.
-/

namespace Inox.Sources

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Justified
open Inox.Model
open Inox.Semantics

/-- The definitions that the clauses `A` state: `(= v D)` (`defBinding`), and `(=> g (= v D))`
whose guard the literals `K` make true. -/
def defsOf (K : List (SmtTerm × Bool)) (A : List Term) :
    List (native_String × SmtType × SmtTerm) :=
  A.filterMap fun a => match a with
    | .Apply (.Apply (.UOp .imp) g) d =>
      if red K (__eo_to_smt g) = .Boolean true then defBinding d else none
    | a => defBinding a

/-- `t` with the definitions `σ` put in place `n` times. -/
def substIter (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => substIter σ n (substSmt σ t)

/-- `t` and what each of the `n` substitutions makes of it have no binder. -/
def substIterB (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → Bool
  | 0, t => noBinder t
  | n + 1, t => noBinder t && substIterB σ n (substSmt σ t)

/-- The clause `t` of an instance of an axiom, `(=> e φ)`, is an instance `φ` of the quantifier
`q` of a counterexample, and the enabler `e` implies the instance `ψ` of `q` at the counterexample,
with the definitions `σ` in place, under the literals of the base clauses. -/
def axiomB (r : TermSteps) (σ : List (native_String × SmtType × SmtTerm)) (t : Term) : Bool :=
  match t with
  | .Apply (.Apply (.UOp .imp) e) φ =>
    decide (__smtx_typeof (__eo_to_smt t) = .Bool) &&
      (skolemsJ r).any fun (_, _, q, ψ) =>
        Instantiate.instanceOf q φ &&
          substIterB σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)) &&
          verify [] r.baseLits (substIter σ 3 (.imp (__eo_to_smt e) (__eo_to_smt ψ)))
  | _ => false

/-- The definitions that the clauses of the steps and the facts before `t` state. -/
def axiomSubst (r : TermSteps) (t : Term) : List (native_String × SmtType × SmtTerm) :=
  defsOf r.baseLits (extend r.base r.fresh ++ r.facts.takeWhile fun x => !decide (x = t))

/-- `axiomB` with the definitions of `axiomSubst`. -/
def axiomAt (r : TermSteps) (t : Term) : Bool := axiomB r (axiomSubst r t) t

/-- `axiomAt`, which reads the definitions only where `t` has an instance of the quantifier of a
counterexample. -/
def axiomAtLazy (r : TermSteps) (t : Term) : Bool :=
  match t with
  | .Apply (.Apply (.UOp .imp) e) φ =>
    let Q := (skolemsJ r).filter fun s => Instantiate.instanceOf s.2.2.1 φ
    !Q.isEmpty && (decide (__smtx_typeof (__eo_to_smt t) = .Bool) &&
      let σ := axiomSubst r t
      Q.any fun s =>
        substIterB σ 3 (.imp (__eo_to_smt e) (__eo_to_smt s.2.2.2)) &&
          verify [] r.baseLits (substIter σ 3 (.imp (__eo_to_smt e) (__eo_to_smt s.2.2.2))))
  | _ => false

@[csimp] theorem axiomAt_eq_lazy : @axiomAt = @axiomAtLazy := by
  funext r t
  unfold axiomAt axiomB axiomAtLazy
  split
  · simp only [List.any_filter, Bool.and_assoc]
    cases h : ((skolemsJ r).filter fun s => Instantiate.instanceOf s.2.2.1 _).isEmpty with
    | false => rfl
    | true =>
      have h := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp h)
      simp only [Bool.not_true, Bool.false_and, Bool.and_eq_false_iff]
      refine .inr (List.any_eq_false.mpr fun s hs => ?_)
      simp [h s hs]
  · rfl

/-! ## Soundness -/

theorem defsOf_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {A : List Term}
    (hA : ∀ a ∈ A, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) :
    ∀ e ∈ defsOf K A, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  intro e he
  simp only [defsOf, List.mem_filterMap] at he
  obtain ⟨a, ha, hb⟩ := he
  have hae := hA a ha
  split at hb
  · next g d =>
    split at hb
    · next hg =>
      have hge : __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean true := by
        rw [← eval_red hty hwf hK, hg]; rfl
      have hae' : __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt g))
          (__smtx_model_eval M (__eo_to_smt d)) = SmtValue.Boolean true := hae
      rw [hge] at hae'
      rcases imp_true hae' with h0 | h0
      · cases h0
      · exact defBinding_sound hty hwf hb h0
    · cases hb
  · exact defBinding_sound hty hwf hb hae

theorem eval_substIter {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm), substIterB σ n t = true →
      __smtx_model_eval M (substIter σ n t) = __smtx_model_eval M t
  | 0, _, _ => rfl
  | n + 1, t, h => by
    simp only [substIterB, Bool.and_eq_true] at h
    have hself : setConsts M (bindingValues M σ) = M := by
      apply setConsts_self
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (hσ e' he').2
    rw [substIter, eval_substIter hσ n _ h.2, eval_subst (fun e he => (hσ e he).1) M _ h.1, hself]

/-- A clause that `axiomB` accepts holds where the counterexamples are ones, the literals of the
base clauses have their values and the definitions `σ` hold. -/
theorem axiomB_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    (hcx : CxOkJ r M) (hK : KSound M r.baseLits) {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2)
    {t : Term} (h : axiomB r σ t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold axiomB at h
  split at h
  · next e φ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨htb, h⟩ := h
    rw [List.any_eq_true] at h
    obtain ⟨⟨c, k, q, ψ⟩, hmem, h⟩ := h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hi, hb⟩, hv⟩ := h
    have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
    have himp := verify_sound hty hgood hwf _ hK hv
    rw [eval_substIter hσ 3 _ hb] at himp
    obtain ⟨hgb, hφb⟩ := typeof_imp_bool (x := __eo_to_smt e) (y := __eo_to_smt φ) htb
    show __smtx_model_eval_imp _ _ = _
    obtain ⟨b, hbe⟩ := eval_bool hty hwf hgb
    cases b
    · rw [hbe]
      exact imp_false_left (eval_bool hty hwf hφb)
    · have himp' : __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt e))
          (__smtx_model_eval M (__eo_to_smt ψ)) = SmtValue.Boolean true := himp
      rw [hbe] at himp'
      have hψ : __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
        rcases imp_true himp' with h0 | h0
        · cases h0
        · exact h0
      rw [Instantiate.instanceOf_sound hwf hi (hcx c k q ψ hmem hψ)]
      exact imp_true_right (eval_bool hty hwf hgb)
  · simp at h

/-- A fact that `axiomB` accepts, given the steps and the facts before its first occurrence,
holds in the models where those hold and the counterexamples of the query are ones. -/
theorem holds_axiom (hty : LogosTyping) {r : TermSteps} {Good : SmtModel → Prop}
    (hcx : ∀ M, Good M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) → CxOk r M)
    {t : Term}
    (h : axiomB r (axiomSubst r t) t = true) {assums : List Term}
    (hsub : ∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)),
      a ∈ assums) :
    Holds Good assums t := by
  intro M hG hsat
  have hA : ∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)),
      __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true :=
    fun a ha => hsat.2 a (hsub a ha)
  have hext : ∀ a ∈ extend r.base r.fresh, a ∈ assums :=
    fun a ha => hsub a (List.mem_append_left _ ha)
  have hK : KSound M r.baseLits :=
    kSound_baseLits hty hsat.1 fun a ha => hsat.2 a (hext a ha)
  exact axiomB_sound hty hsat.1
    (cxOkJ_of (hcx M hG hsat.1 fun a ha => hsat.2 a (hext a (mem_extend ha))) hsat.2 hext) hK
    (defsOf_sound hty hsat.1 hK hA) h

end Inox.Sources
