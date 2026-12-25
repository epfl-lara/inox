/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Steps
public import Inox.Rules.Complete
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Facts under a blocker, with the definitions that hold there in place

The root of the template of a query that negates a quantifier, `(=> start (not inst))`, says that
the instance `inst` of the quantifier at its counterexample is false. The instance is defined under
`start`, `(=> start (= inst (=> tp (or e (or fails false)))))`, and its parts under the blockers of
the paths of the body, which hold where `start` does: the value `e` of the body, the failures `fail`
of its selections, and the failures `fails` of its calls, defined by those of the unfoldings of the
calls, `(=> d (= fails (and b fails')))`, down to the failure of a call that no unfolding reaches,
which the intended model reads as false (`Inox.Rules.Silent`).

`reachedSubst ent t` puts in place in `t = (=> g φ)` the definitions of the steps that hold where `g`
does: those without a guard, and those whose guard `ent` shows to hold under `g`, `(=> g h)`, as
often as there are such definitions. It then shows the result by its parts (`splitNeg`): a negated
disjunction `(not (or a b))` by `(not a)` and `(not b)`, a negated implication `(not (=> a b))` by
`a` and `(not b)`, a conjunction by its operands, each of them under `g` by `ent`. With the source
query, which states that the body is false at the counterexample, and with the clauses that the
expressions of the query have values (`noFailClauses`), which state that the selections of the
body don't fail there, `ent` shows each part.

`reachedSubst_sound` proves that what it accepts holds in the models of the clauses of the steps
where what `ent` accepts holds.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- The definitions of the steps of `fresh` that hold where `g` does, as bindings: those without a
guard, and those whose guard `h` holds under `g`, as `ent` shows of `(=> g h)`. -/
def reachedBindings (fresh : List Step) (ent : SmtTerm → Bool) (g : Term) :
    List (native_String × SmtType × SmtTerm) :=
  fresh.filterMap fun st => match st with
    | .defineGuarded c h u =>
      if ent (.imp (__eo_to_smt g) (__eo_to_smt h)) then defBinding (Extend.mkEq c u) else none
    | .define c u => defBinding (Extend.mkEq c u)
    | _ => none

/-- Whether `st` defines one of the constants `s`, or something else than a constant. -/
def definesIn (s : Std.HashSet Nat) : Step → Bool
  | .define c _ | .defineGuarded c _ _ => (constNumber c).all s.contains
  | _ => false

/-- The definitions of `fresh` that putting definitions in place in a term with the constants `s` may
use: those of `s`, and of the constants that these are defined with, up to `n` levels down. -/
def defsFor (fresh : List Step) : Nat → Std.HashSet Nat → List Step
  | 0, _ => fresh
  | n + 1, s =>
    let s' := fresh.foldl (fun s st => match st with
      | .define _ u | .defineGuarded _ _ u => if definesIn s st then uconsts s u else s
      | _ => s) s
    if s'.size = s.size then fresh.filter (definesIn s) else defsFor fresh n s'

theorem mem_of_defsFor {fresh : List Step} {st : Step} : ∀ {n : Nat} {s : Std.HashSet Nat},
    st ∈ defsFor fresh n s → st ∈ fresh
  | 0, _, h => h
  | n + 1, s, h => by
    unfold defsFor at h
    dsimp only at h
    split at h
    · exact List.mem_of_mem_filter h
    · exact mem_of_defsFor h

/-- `φ` is shown by `leaf`, or by its parts, `n` levels down: a negated disjunction by the negations
of its operands, a negated implication by its premise and the negation of its conclusion, a
conjunction by its operands, a double negation by its operand. -/
def splitNeg (leaf : SmtTerm → Bool) : Nat → SmtTerm → Bool
  | 0, φ => leaf φ
  | n + 1, φ => leaf φ || match φ with
    | .Boolean true => true
    | .not (.Boolean false) => true
    | .not (.not a) => splitNeg leaf n a
    | .not (.or a b) => splitNeg leaf n (.not a) && splitNeg leaf n (.not b)
    | .not (.imp a b) => splitNeg leaf n a && splitNeg leaf n (.not b)
    | .and a b => splitNeg leaf n a && splitNeg leaf n b
    | _ => false

/-- The fact `(=> g φ)` holds by the parts of `φ` under `g` (`splitNeg`, by `ent` of `(=> g ψ)`),
once the definitions that hold where `g` does are in place (`reachedBindings`), of those that `φ` may
use (`defsFor`). -/
def reachedSubst (fresh : List Step) (ent : SmtTerm → Bool) (n : Nat) : Term → Bool
  | .Apply (.Apply (.UOp .imp) g) φ =>
    decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt φ) = .Bool) &&
      let σ := reachedBindings (defsFor fresh 64 (uconsts {} φ)) ent g
      substNB σ (σ.length + 1) (__eo_to_smt φ) &&
      splitNeg (fun ψ => ent (.imp (__eo_to_smt g) ψ)) n
        (substN σ (σ.length + 1) (__eo_to_smt φ))
  | _ => false

section Sound

variable {M : SmtModel}

/-- What `splitNeg` accepts is true, where what `leaf` accepts is. -/
theorem splitNeg_sound {leaf : SmtTerm → Bool}
    (hleaf : ∀ ψ, leaf ψ = true → __smtx_model_eval M ψ = .Boolean true) :
    ∀ (n : Nat) (φ : SmtTerm), splitNeg leaf n φ = true → __smtx_model_eval M φ = .Boolean true
  | 0, φ, h => hleaf φ h
  | n + 1, φ, h => by
    simp only [splitNeg, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hleaf φ h
    split at h
    · rfl
    · simp only [__smtx_model_eval, __smtx_model_eval_not, native_not]; rfl
    · next a =>
      have ha := splitNeg_sound hleaf n a h
      exact (Inox.Rules.eval_not_true_iff M _).mpr ((Inox.Rules.eval_not_false_iff M a).mpr ha)
    · next a b =>
      simp only [Bool.and_eq_true] at h
      have ha := (Inox.Rules.eval_not_true_iff M a).mp (splitNeg_sound hleaf n _ h.1)
      have hb := (Inox.Rules.eval_not_true_iff M b).mp (splitNeg_sound hleaf n _ h.2)
      exact (Inox.Rules.eval_not_true_iff M _).mpr ((Inox.Rules.eval_or_false_iff M a b).mpr ⟨ha, hb⟩)
    · next a b =>
      simp only [Bool.and_eq_true] at h
      have ha := splitNeg_sound hleaf n a h.1
      have hb := (Inox.Rules.eval_not_true_iff M b).mp (splitNeg_sound hleaf n _ h.2)
      refine (Inox.Rules.eval_not_true_iff M _).mpr ?_
      simp only [__smtx_model_eval, ha, hb, __smtx_model_eval_imp, __smtx_model_eval_not,
        __smtx_model_eval_or, native_not, native_or]
      rfl
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact (Inox.Rules.eval_and_true_iff M a b).mpr
        ⟨splitNeg_sound hleaf n a h.1, splitNeg_sound hleaf n b h.2⟩
    · cases h

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

/-- What `reachedSubst` accepts holds in the models of the clauses of the steps where what `ent`
accepts is true. -/
theorem reachedSubst_sound (hty : LogosTyping) {r : TermSteps} {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums) {ent : SmtTerm → Bool}
    (hent : ∀ ψ, ent ψ = true → __smtx_model_eval M ψ = .Boolean true) {n : Nat} {t : Term}
    (h : reachedSubst r.fresh ent n t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold reachedSubst at h
  split at h
  · next g φ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hφ⟩, hnb, hs⟩ := h
    obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hg
    obtain ⟨bφ, hbφ⟩ := eval_bool hty hsat.1 hφ
    show __smtx_model_eval M (__eo_to_smt (mkImp g φ)) = _
    rw [eo_to_smt_mkImp]
    cases bg
    · simp only [__smtx_model_eval, hbg, hbφ]
      cases bφ <;> rfl
    · have hleaf : ∀ ψ, ent (.imp (__eo_to_smt g) ψ) = true →
          __smtx_model_eval M ψ = .Boolean true := by
        intro ψ hψ
        have he := hent _ hψ
        simp only [__smtx_model_eval, hbg] at he
        rcases imp_true he with h' | h'
        · cases h'
        · exact h'
      have hσ : ∀ e ∈ reachedBindings (defsFor r.fresh 64 (uconsts {} φ)) ent g,
          (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
          M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
        intro e he'
        obtain ⟨st, hd, hb⟩ := List.mem_filterMap.mp he'
        have hst := mem_of_defsFor hd
        clear hd
        cases st <;> simp only [reduceCtorEq] at hb
        · rename_i c u
          exact defBinding_sound hty hsat.1 hb
            (hsat.2 _ (hsub (clause_mem_extend (t := Extend.mkEq c u) hst
              (List.mem_singleton.mpr rfl))))
        · rename_i c g' u
          split at hb
          · next hgg =>
            have hg' := hleaf _ hgg
            have hcl := hsat.2 _ (hsub (clause_mem_extend
              (t := Extend.mkImp g' (Extend.mkEq c u)) hst (List.mem_singleton.mpr rfl)))
            rw [eo_to_smt_mkImp] at hcl
            simp only [__smtx_model_eval, hg'] at hcl
            rcases imp_true hcl with h' | h'
            · cases h'
            · exact defBinding_sound hty hsat.1 hb (by rw [eo_to_smt_mkEq]; exact h')
          · cases hb
      have hs' := splitNeg_sound hleaf n _ hs
      rw [eval_substN hσ _ _ hnb] at hs'
      simp only [__smtx_model_eval, hbg, hs']
      rfl
  · cases h

end Sound

end Inox.Rules.Coverage
