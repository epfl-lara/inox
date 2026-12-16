/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEq
import Inox.FLocal
import Inox.QEquiv
import Inox.Bridge.AnswerMono

/-!
# Completeness of the evaluator of the proofs

Where determination by class (`Oracle.DetC QEquiv.SQ`) says that a question is `true`, the
evaluator of the proofs says so too, with some fuel: an expression determined to hold holds in the
truth evaluator (`ftruth`), one determined to fail fails in it, and an assumption determined to
hold is one that the truth of quantifiers (`asmC`) says holds.

The proof goes by induction on determination (`Oracle.DetC.induct`). At a step, the definition of
the question gives `true` with all the answers that respect the classes of questions and agree
with a relation `E` below the induction's motive. It does with the answers that say `true` only of
the classes that `E` says `true` of (`cons E`), and those say no more of the assumptions of
propositions than the truth of quantifiers does (`ansLe_cons`). Evaluation is monotone in those
answers (`Inox.AnswerMono.eval_mono`), and the evaluator of the proofs is evaluation with the
answers of the truth of quantifiers (`Inox.FMono.feval_eq_asmC`), so what evaluates with `cons E`
evaluates alike in the evaluator of the proofs.
-/

namespace Inox.Complete

open Inox.Semantics Inox.FMono Inox.AnswerMono Inox.QEquiv Inox.Equivalent

/-! ## Answers that say `true` only of what a relation says is `true` -/

/-- The answers that agree with `E` on the classes of its questions, and are `false` elsewhere. -/
noncomputable def cons (E : Question → Bool → Prop) : Question → Bool :=
  classAnswers SQ E (fun _ _ => False)

theorem cons_spec {E : Question → Bool → Prop} (hE : ClassFun SQ E) :
    Respecting SQ (cons E) ∧ ∀ r β, E r β → cons E r = β :=
  let h := classAnswers_spec sq_equivalence hE (fun _ _ _ _ _ e _ => e.elim)
    (fun _ _ _ _ _ _ e => e.elim)
  ⟨h.1, h.2.1⟩

theorem cons_true {E : Question → Bool → Prop} {r : Question} (h : cons E r = true) :
    ∃ r0, SQ r0 r ∧ E r0 true := by
  unfold cons classAnswers at h
  split at h
  · next hx =>
    obtain ⟨hs, he⟩ := Classical.choose_spec (Classical.choose_spec hx)
    exact ⟨Classical.choose hx, hs, h ▸ he⟩
  · split at h
    · next hx => exact (Classical.choose_spec (Classical.choose_spec hx)).2.elim
    · cases h

/-! ## What the evaluator of the proofs says of a question -/

/-- What the evaluator of the proofs says of a question that is `true`. -/
def Good (O : Oracle) : Question → Prop
  | .holds Q env e => ∃ n, ftruth noGraph O Q n env e = .Ok true
  | .fails Q env e => ∃ n, ftruth noGraph O Q n env e = .Ok false
  | .prop_holds Q env t => propForm t = true ∧
      ∃ n, ftruth noGraph O Q n (capture env t) t = .Ok true
  | .prop_fails Q env t => propForm t = true ∧
      ∃ n, ftruth noGraph O Q n (capture env t) t = .Ok false
  | .assumption_holds Q env p => (asmC noGraph O Q).as env p = some true
  | .assumption_fails Q env p => (asmC noGraph O Q).as env p = some false
  | _ => True

section
variable {O : Oracle} {P : Program} {E : Question → Bool → Prop}
  (hO : O.Sound) (hG : ∀ r, cons E r = true → Good O r)
include hO hG

/-- The answers `cons E` say no more of the assumptions than the truth of quantifiers. -/
theorem ansLe_cons : AnsLe P (cons E) (qaOf (asmC noGraph O P)) := by
  intro env p
  refine ⟨fun h => ?_, fun _ h2 => ?_⟩
  · have hg : (asmC noGraph O P).as env p = some true := hG _ h
    simp [qaOf, hg]
  · have hg : (asmC noGraph O P).as env p = some false := hG _ h2
    simp [qaOf, hg]

/-- What evaluates with the answers `cons E` evaluates alike in the evaluator of the proofs. -/
theorem feval_of_cons {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_with O (cons E) P true n env e = .Ok v) : feval noGraph O P n env e = .Ok v := by
  rw [feval_eq_asmC]
  exact (eval_mono hO (ansLe_cons hO hG) (Int.le_refl n) e env).ok h

/-- What gets stuck with the answers `cons E` gets stuck in the evaluator of the proofs. -/
theorem feval_stuck_of_cons {n : Int} {env : Env} {e : Expr}
    (h : eval_with O (cons E) P true n env e = .Stuck) : feval noGraph O P n env e = .Stuck := by
  rw [feval_eq_asmC]
  exact (eval_mono hO (ansLe_cons hO hG) (Int.le_refl n) e env).stuck h

/-- The truth of a proposition, with more fuel. -/
theorem truth_mono {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {r : Bool}
    (h : ftruth noGraph O P n env e = .Ok r) : ftruth noGraph O P m env e = .Ok r :=
  (ftruth_mono_allA hO (Asm.Le.refl _) hnm e env).ok h

omit hG in
/-- An expression whose value is a proposition that holds or fails, holds or fails alike. -/
theorem ftruth_of_prop {n k : Int} {env : Env} {e t : Expr} {penv : Env} {r : Bool}
    (hv : feval noGraph O P n env e = .Ok (.PropV t penv)) (ht : propForm t = true)
    (hk : ftruth noGraph O P k (capture penv t) t = .Ok r) :
    ∃ m, ftruth noGraph O P m env e = .Ok r := by
  by_cases hf : propForm e = false
  · refine ⟨max n (max (k + 1) 1), ?_⟩
    have hv' := (feval_mono_allA hO (Asm.Le.refl _)
      (show n ≤ max n (max (k + 1) 1) by omega) e env).ok hv
    rw [ftruthA_leaf _ _ _ _ _ _ hf, hv']
    simp only [leafT, ht, if_true, show ¬ max n (max (k + 1) 1) ≤ 0 by omega, if_false]
    rw [← Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
    exact (ftruth_mono_allA hO (Asm.Le.refl _) (show k ≤ max n (max (k + 1) 1) - 1 by omega)
      t _).ok hk
  · have hpe : propForm e = true := by simpa using hf
    rw [feval_propForm hpe] at hv
    cases hv
    refine ⟨k, ?_⟩
    rw [capture_idem, Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hk
    exact hk

/-- An expression whose value holds with the answers `cons E` holds in the truth evaluator. -/
theorem ftruth_of_holds {n : Int} {env : Env} {e : Expr} {v : Value}
    (hv : eval_with O (cons E) P true n env e = .Ok v)
    (hh : value_holds_with O (cons E) P v = true) :
    ∃ m, ftruth noGraph O P m env e = .Ok true := by
  have hv := feval_of_cons hO hG hv
  cases v with
  | BoolV b =>
    simp only [value_holds_with] at hh
    subst hh
    exact ⟨n, ftruth_of_bool hv⟩
  | PropV t penv =>
    simp only [value_holds_with] at hh
    obtain ⟨ht, k, hk⟩ := hG _ hh
    exact ftruth_of_prop hO hv ht hk
  | _ => simp [value_holds_with] at hh

/-- An expression whose value fails with the answers `cons E` fails in the truth evaluator. -/
theorem ftruth_of_fails {n : Int} {env : Env} {e : Expr} {v : Value}
    (hv : eval_with O (cons E) P true n env e = .Ok v)
    (hh : value_fails_with O (cons E) P v = true) :
    ∃ m, ftruth noGraph O P m env e = .Ok false := by
  have hv := feval_of_cons hO hG hv
  cases v with
  | BoolV b =>
    simp only [value_fails_with, Bool.not_eq_true'] at hh
    subst hh
    exact ⟨n, ftruth_of_bool hv⟩
  | PropV t penv =>
    simp only [value_fails_with] at hh
    obtain ⟨ht, k, hk⟩ := hG _ hh
    exact ftruth_of_prop hO hv ht hk
  | _ => simp [value_fails_with] at hh

/-- An expression that holds with the answers `cons E` holds in the truth evaluator. -/
theorem holds_good {env : Env} {e : Expr}
    (h : O.rhsWith (cons E) (.holds P env e) = true) : Good O (.holds P env e) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨n, v, hv, hh⟩ := h
  exact ftruth_of_holds hO hG (by simpa using hv) hh

/-- An expression that fails with the answers `cons E` fails in the truth evaluator. -/
theorem fails_good {env : Env} {e : Expr}
    (h : O.rhsWith (cons E) (.fails P env e) = true) : Good O (.fails P env e) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨n, v, hv, hh⟩ := h
  exact ftruth_of_fails hO hG (by simpa using hv) hh

end

/-! ## Assumptions -/

section
variable {O : Oracle} {P : Program} {qa : Question → Bool} (hR : O.Respects)
  (hqa : Respecting SQ qa)
include hR hqa

theorem holds_ev {t u : Expr} {e1 e2 : Env} (h : EV (.PropV t e1) (.PropV u e2)) (pos : Bool) :
    O.rhsWith qa (if pos then .holds P (capture e1 t) t else .fails P (capture e1 t) t) =
      O.rhsWith qa (if pos then .holds P (capture e2 u) u else .fails P (capture e2 u) u) := by
  cases pos
  · exact rhs_fails hR hqa (capture_env h)
  · exact rhs_holds hR hqa (capture_env h)

/-- Propositions that a chain of equivalences joins hold, or fail, alike. -/
theorem holds_chain (pos : Bool) : ∀ {vs : List Value} {t u : Expr} {e1 e2 : Env},
    equiv_chain (.PropV t e1) vs (.PropV u e2) = true →
    O.rhsWith qa (if pos then .holds P (capture e1 t) t else .fails P (capture e1 t) t) =
      O.rhsWith qa (if pos then .holds P (capture e2 u) u else .fails P (capture e2 u) u)
  | [], t, u, e1, e2, h => by
    simp only [equiv_chain, Bool.or_eq_true] at h
    rcases h with h | h
    · exact holds_ev hR hqa h pos
    · exact (holds_ev hR hqa h pos).symm
  | w :: rest, t, u, e1, e2, h => by
    simp only [equiv_chain, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases h1 with h1 | h1
    · obtain ⟨t', e', rfl⟩ := ev_prop_right h1
      exact (holds_ev hR hqa h1 pos).trans (holds_chain pos h2)
    · obtain ⟨t', e', rfl⟩ := ev_prop_left h1
      exact (holds_ev hR hqa h1 pos).symm.trans (holds_chain pos h2)

end

/-- The assumption of a proposition that holds with the answers `cons E` is one that the truth of
quantifiers says holds. -/
theorem assumption_holds_good {O : Oracle} {P : Program} {E : Question → Bool → Prop}
    (hO : O.Sound) (hR : O.Respects) (hE : ClassFun SQ E)
    (hG : ∀ r, cons E r = true → Good O r) {env : Env} {p : Expr}
    (h : O.rhsWith (cons E) (.assumption_holds P env p) = true) :
    Good O (.assumption_holds P env p) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨vs, env2, q, n, v, hc, hv, hh⟩ := h
  have hq : O.rhsWith (cons E) (.holds P (capture env2 q) q) = true := by
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨n, v, ?_, hh⟩
    rw [Inox.Local.eval_with_capture (fun _ h => h)]
    simpa using hv
  have hp := (holds_chain hR (cons_spec hE).1 true hc).trans hq
  obtain ⟨m, hm⟩ := holds_good hO hG hp
  exact asmC_as_of_capture hO hm

/-- The assumption of a proposition that fails with the answers `cons E` is one that the truth of
quantifiers says fails. -/
theorem assumption_fails_good {O : Oracle} {P : Program} {E : Question → Bool → Prop}
    (hO : O.Sound) (hR : O.Respects) (hE : ClassFun SQ E)
    (hG : ∀ r, cons E r = true → Good O r) {env : Env} {p : Expr}
    (h : O.rhsWith (cons E) (.assumption_fails P env p) = true) :
    Good O (.assumption_fails P env p) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨vs, env2, q, n, v, hc, hv, hh⟩ := h
  have hq : O.rhsWith (cons E) (.fails P (capture env2 q) q) = true := by
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨n, v, ?_, hh⟩
    rw [Inox.Local.eval_with_capture (fun _ h => h)]
    simpa using hv
  have hp := (holds_chain hR (cons_spec hE).1 false hc).trans hq
  obtain ⟨m, hm⟩ := fails_good hO hG hp
  exact asmC_as_of_capture hO hm

end Inox.Complete
