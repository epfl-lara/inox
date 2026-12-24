/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEq
public import Inox.FLocal
public import Inox.QEquiv
public import Inox.Bridge.AnswerMono
public import Inox.ExtCoherent
import all Inox.Semantics

@[expose] public section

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

/-- The questions of the program `P`, among those that `Good` says something of. -/
def OnP (P : Program) : Question → Prop
  | .holds Q _ _ | .fails Q _ _ | .prop_holds Q _ _ | .prop_fails Q _ _
  | .assumption_holds Q _ _ | .assumption_fails Q _ _ => Q = P
  | _ => True

section
variable {O : Oracle} {P : Program} {qa : Question → Bool}
  (hO : O.Sound) (hG : ∀ r, ¬ r.IsExt → OnP P r → qa r = true → Good O r)
include hO hG

omit hO in
/-- Such answers say no more of the assumptions than the truth of quantifiers. -/
theorem ansLe_good : AnsLe P qa (qaOf (asmC noGraph O P)) := by
  intro env p
  refine ⟨fun h => ?_, fun _ h2 => ?_⟩
  · have hg : (asmC noGraph O P).as (capture env p) p = some true := hG _ (by simp [Question.IsExt]) (by exact rfl) h
    simp [qaOf, hg]
  · have hg : (asmC noGraph O P).as (capture env p) p = some false := hG _ (by simp [Question.IsExt]) (by exact rfl) h2
    simp [qaOf, hg]

/-- What evaluates with such answers evaluates alike in the evaluator of the proofs. -/
theorem feval_of_cons {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_with O qa P true n env e = .Ok v) : feval noGraph O P n env e = .Ok v := by
  rw [feval_eq_asmC]
  exact (eval_mono hO (ansLe_good hG) (Int.le_refl n) e env).ok h

/-- What gets stuck with such answers gets stuck in the evaluator of the proofs. -/
theorem feval_stuck_of_cons {n : Int} {env : Env} {e : Expr}
    (h : eval_with O qa P true n env e = .Stuck) : feval noGraph O P n env e = .Stuck := by
  rw [feval_eq_asmC]
  exact (eval_mono hO (ansLe_good hG) (Int.le_refl n) e env).stuck h

omit hG in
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
    simp only [leafT, ht, ite_true, show ¬ max n (max (k + 1) 1) ≤ 0 by omega, ite_false]
    rw [← Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
    exact (ftruth_mono_allA hO (Asm.Le.refl _) (show k ≤ max n (max (k + 1) 1) - 1 by omega)
      t _).ok hk
  · have hpe : propForm e = true := by simpa using hf
    rw [feval_propForm hpe] at hv
    cases hv
    refine ⟨k, ?_⟩
    rw [capture_idem, Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hk
    exact hk

/-- An expression whose value holds with such answers holds in the truth evaluator. -/
theorem ftruth_of_holds {n : Int} {env : Env} {e : Expr} {v : Value}
    (hv : eval_with O qa P true n env e = .Ok v)
    (hh : value_holds_with O qa P v = true) :
    ∃ m, ftruth noGraph O P m env e = .Ok true := by
  have hv := feval_of_cons hO hG hv
  cases v with
  | BoolV b =>
    simp only [value_holds_with] at hh
    subst hh
    exact ⟨n, ftruth_of_bool hv⟩
  | PropV t penv =>
    simp only [value_holds_with] at hh
    obtain ⟨ht, k, hk⟩ := hG _ (by simp [Question.IsExt]) (by exact rfl) hh
    exact ftruth_of_prop hO hv ht hk
  | _ => simp [value_holds_with] at hh

/-- An expression whose value fails with such answers fails in the truth evaluator. -/
theorem ftruth_of_fails {n : Int} {env : Env} {e : Expr} {v : Value}
    (hv : eval_with O qa P true n env e = .Ok v)
    (hh : value_fails_with O qa P v = true) :
    ∃ m, ftruth noGraph O P m env e = .Ok false := by
  have hv := feval_of_cons hO hG hv
  cases v with
  | BoolV b =>
    simp only [value_fails_with, Bool.not_eq_true'] at hh
    subst hh
    exact ⟨n, ftruth_of_bool hv⟩
  | PropV t penv =>
    simp only [value_fails_with] at hh
    obtain ⟨ht, k, hk⟩ := hG _ (by simp [Question.IsExt]) (by exact rfl) hh
    exact ftruth_of_prop hO hv ht hk
  | _ => simp [value_fails_with] at hh

/-- An expression that holds with such answers holds in the truth evaluator. -/
theorem holds_good {env : Env} {e : Expr}
    (h : O.rhsWith qa (.holds P env e) = true) : Good O (.holds P env e) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨n, v, hv, hh⟩ := h
  exact ftruth_of_holds hO hG (by simpa using hv) hh

/-- An expression that fails with such answers fails in the truth evaluator. -/
theorem fails_good {env : Env} {e : Expr}
    (h : O.rhsWith qa (.fails P env e) = true) : Good O (.fails P env e) := by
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

/-- The assumption of a proposition that holds with such answers is one that the truth of
quantifiers says holds. -/
theorem assumption_holds_good {O : Oracle} {P : Program} {qa : Question → Bool}
    (hO : O.Sound) (hR : O.Respects) (hqa : Respecting SQ qa)
    (hG : ∀ r, ¬ r.IsExt → OnP P r → qa r = true → Good O r) {env : Env} {p : Expr}
    (h : O.rhsWith qa (.assumption_holds P env p) = true) :
    Good O (.assumption_holds P env p) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨vs, env2, q, n, v, hc, hv, hh⟩ := h
  have hq : O.rhsWith qa (.holds P (capture env2 q) q) = true := by
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨n, v, ?_, hh⟩
    rw [Inox.Local.eval_with_capture (fun _ h => h)]
    simpa using hv
  have hp := (holds_chain hR hqa true hc).trans hq
  obtain ⟨m, hm⟩ := holds_good hO hG hp
  exact asmC_as_of_capture hO hm

/-- The assumption of a proposition that fails with such answers is one that the truth of
quantifiers says fails. -/
theorem assumption_fails_good {O : Oracle} {P : Program} {qa : Question → Bool}
    (hO : O.Sound) (hR : O.Respects) (hqa : Respecting SQ qa)
    (hG : ∀ r, ¬ r.IsExt → OnP P r → qa r = true → Good O r) {env : Env} {p : Expr}
    (h : O.rhsWith qa (.assumption_fails P env p) = true) :
    Good O (.assumption_fails P env p) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨vs, env2, q, n, v, hc, hv, hh⟩ := h
  have hq : O.rhsWith qa (.fails P (capture env2 q) q) = true := by
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨n, v, ?_, hh⟩
    rw [Inox.Local.eval_with_capture (fun _ h => h)]
    simpa using hv
  have hp := (holds_chain hR hqa false hc).trans hq
  obtain ⟨m, hm⟩ := fails_good hO hG hp
  exact asmC_as_of_capture hO hm

/-! ## Propositional connectives -/

section
variable {O : Oracle} {P : Program} {qa : Question → Bool}
  (hO : O.Sound) (hG : ∀ r, ¬ r.IsExt → OnP P r → qa r = true → Good O r)
include hO hG

omit hO in
theorem tr_h {env : Env} {e : Expr} (h : qa (.holds P env e) = true) :
    ∃ n, ftruth noGraph O P n env e = .Ok true :=
  hG _ (by simp [Question.IsExt]) (by exact rfl) h

omit hO in
theorem tr_f {env : Env} {e : Expr} (h : qa (.fails P env e) = true) :
    ∃ n, ftruth noGraph O P n env e = .Ok false :=
  hG _ (by simp [Question.IsExt]) (by exact rfl) h

omit hG in
/-- Truths of two propositions with a common fuel. -/
theorem both {env1 env2 : Env} {e1 e2 : Expr} {r1 r2 : Bool}
    (h1 : ∃ n, ftruth noGraph O P n env1 e1 = .Ok r1)
    (h2 : ∃ n, ftruth noGraph O P n env2 e2 = .Ok r2) :
    ∃ n, ftruth noGraph O P n env1 e1 = .Ok r1 ∧ ftruth noGraph O P n env2 e2 = .Ok r2 :=
  let ⟨n1, h1⟩ := h1
  let ⟨n2, h2⟩ := h2
  ⟨max n1 n2, (ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_left n1 n2) e1 env1).ok h1,
    (ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_right n1 n2) e2 env2).ok h2⟩

theorem and_true {env : Env} : ∀ {es : List Expr}, all_hold_with O qa P env es = true →
    ∃ n, ftruth noGraph O P n env (.PropAnd es) = .Ok true
  | [], _ => ⟨0, by rw [ftruthA, ftruth_allA]⟩
  | e :: rest, h => by
    simp only [all_hold_with, Bool.and_eq_true] at h
    obtain ⟨n, h1, h2⟩ := both hO (tr_h hG h.1) (and_true h.2)
    refine ⟨n, ?_⟩
    rw [ftruthA] at h2 ⊢
    rw [ftruth_allA, h1]
    simpa using h2

theorem and_false {env : Env} : ∀ {es : List Expr}, some_fails_with O qa P env es = true →
    ∃ n, ftruth noGraph O P n env (.PropAnd es) = .Ok false
  | [], h => by simp [some_fails_with] at h
  | e :: rest, h => by
    simp only [some_fails_with, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨n, hn⟩ := tr_f hG h
      refine ⟨n, ?_⟩
      rw [ftruthA, ftruth_allA, hn]
      simp
    · obtain ⟨n, h1, h2⟩ := both hO (tr_h hG h1) (and_false h2)
      refine ⟨n, ?_⟩
      rw [ftruthA] at h2 ⊢
      rw [ftruth_allA, h1]
      simpa using h2

theorem or_true {env : Env} : ∀ {es : List Expr}, some_holds_with O qa P env es = true →
    ∃ n, ftruth noGraph O P n env (.PropOr es) = .Ok true
  | [], h => by simp [some_holds_with] at h
  | e :: rest, h => by
    simp only [some_holds_with, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨n, hn⟩ := tr_h hG h
      refine ⟨n, ?_⟩
      rw [ftruthA, ftruth_anyA, hn]
      simp
    · obtain ⟨n, h1, h2⟩ := both hO (tr_f hG h1) (or_true h2)
      refine ⟨n, ?_⟩
      rw [ftruthA] at h2 ⊢
      rw [ftruth_anyA, h1]
      simpa using h2

theorem or_false {env : Env} : ∀ {es : List Expr}, all_fail_with O qa P env es = true →
    ∃ n, ftruth noGraph O P n env (.PropOr es) = .Ok false
  | [], _ => ⟨0, by rw [ftruthA, ftruth_anyA]⟩
  | e :: rest, h => by
    simp only [all_fail_with, Bool.and_eq_true] at h
    obtain ⟨n, h1, h2⟩ := both hO (tr_f hG h.1) (or_false h.2)
    refine ⟨n, ?_⟩
    rw [ftruthA] at h2 ⊢
    rw [ftruth_anyA, h1]
    simpa using h2

end

/-! ## Extensional propositions -/

theorem member_with_true {O : Oracle} {P : Program} {qa : Question → Bool} {a : Value} :
    ∀ {xs : List Value}, ext_member_with O qa P xs a = true →
      ∃ x ∈ xs, qa (.ext_equal P a x) = true
  | [], h => by simp [ext_member_with] at h
  | x :: xs, h => by
    simp only [ext_member_with, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h⟩ := member_with_true h
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem member_with_false {O : Oracle} {P : Program} {qa : Question → Bool} {a : Value} :
    ∀ {xs : List Value}, ext_member_with O qa P xs a = false →
      ∀ x ∈ xs, qa (.ext_equal P a x) = false
  | [], _, _, hx => by cases hx
  | y :: xs, h, x, hx => by
    simp only [ext_member_with, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact member_with_false h.2 x hx

theorem subset_with_true {O : Oracle} {P : Program} {qa : Question → Bool} {ys : List Value} :
    ∀ {xs : List Value}, ext_subset_with O qa P xs ys = true →
      ∀ x ∈ xs, ext_member_with O qa P ys x = true
  | [], _, _, hx => by cases hx
  | y :: xs, h, x, hx => by
    simp only [ext_subset_with, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact subset_with_true h.2 x hx

theorem subset_with_false {O : Oracle} {P : Program} {qa : Question → Bool} {ys : List Value} :
    ∀ {xs : List Value}, ext_subset_with O qa P xs ys = false →
      ∃ x ∈ xs, ext_member_with O qa P ys x = false
  | [], h => by simp [ext_subset_with] at h
  | x :: xs, h => by
    simp only [ext_subset_with, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h⟩ := subset_with_false h
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem member_false {O : Oracle} {P : Program} {a : Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.ext_equal P a x = false) → ext_member O P xs a = false
  | [], _ => rfl
  | x :: xs, h => by
    simp only [ext_member, h x List.mem_cons_self, Bool.false_or]
    exact member_false fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem subset_true {O : Oracle} {P : Program} {ys : List Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ext_member O P ys x = true) → ext_subset O P xs ys = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [ext_subset, h x List.mem_cons_self, Bool.true_and]
    exact subset_true fun y hy => h y (List.mem_cons_of_mem _ hy)

/-! ## Propositions other than quantifiers -/

section
variable {O : Oracle} {P : Program} {qa : Question → Bool} {PW : Program}
  (hO : O.Sound) (hT : O.TypingWF PW) (hG : ∀ r, ¬ r.IsExt → OnP P r → qa r = true → Good O r)
include hO hT hG

omit hO hG in
theorem ext_answer {a b : Value} {β : Bool} (h : O.DetC SQ (.ext_equal P a b) β) :
    O.ext_equal P a b = β :=
  hT.detC _ _ h

/-- A proposition other than a quantifier that holds with such answers, where they say `true` of
an extensional equality only where it is determined to be `true`, holds in the truth evaluator. -/
theorem prop_holds_good {env : Env} {t : Expr} (hnf : ∀ ps b, t ≠ .Forall ps b)
    (hX : ∀ a b, qa (.ext_equal P a b) = true → O.DetC SQ (.ext_equal P a b) true)
    (h : O.rhsWith qa (.prop_holds P env t) = true) : Good O (.prop_holds P env t) := by
  cases t with
  | Forall ps b => exact absurd rfl (hnf ps b)
  | PropAnd es =>
    simp only [Oracle.rhsWith] at h
    exact ⟨rfl, and_true hO hG h⟩
  | PropOr es =>
    simp only [Oracle.rhsWith] at h
    exact ⟨rfl, or_true hO hG h⟩
  | PropImplies l r =>
    simp only [Oracle.rhsWith, Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨rfl, ?_⟩
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨n, hn⟩ := tr_f hG h
      exact ⟨n, by rw [ftruthA, hn]; simp⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_h hG h1) (tr_h hG h2)
      exact ⟨n, by rw [ftruthA, h1]; simpa using h2⟩
  | PropNot a =>
    simp only [Oracle.rhsWith] at h
    obtain ⟨n, hn⟩ := tr_f hG h
    exact ⟨rfl, n, by rw [ftruthA, hn]; rfl⟩
  | PropEquals l r =>
    simp only [Oracle.rhsWith, Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨rfl, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_h hG h1) (tr_h hG h2)
      exact ⟨n, by rw [ftruthA, h1, h2]; rfl⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_f hG h1) (tr_f hG h2)
      exact ⟨n, by rw [ftruthA, h1, h2]; rfl⟩
  | PropIf c a b =>
    simp only [Oracle.rhsWith, Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨rfl, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_h hG h1) (tr_h hG h2)
      exact ⟨n, by rw [ftruthA, h1]; simpa using h2⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_f hG h1) (tr_h hG h2)
      exact ⟨n, by rw [ftruthA, h1]; simpa using h2⟩
  | ExtEquals l r =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨n, a, b, ⟨ha, hb⟩, hq⟩ := h
    have ha := feval_of_cons hO hG (by simpa using ha)
    have hb := feval_of_cons hO hG (by simpa using hb)
    have hd := hX a b hq
    refine ⟨rfl, n, ?_⟩
    rw [ftruthA, ha, hb]
    simp only
    rw [dite_eq_left (Or.inr ⟨true, hd⟩), ext_answer hT hd]
  | ExtElementOfSet l r =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨n, a, base, xs, ⟨ha, hb⟩, hm⟩ := h
    have ha := feval_of_cons hO hG (by simpa using ha)
    have hb := feval_of_cons hO hG (by simpa using hb)
    obtain ⟨x, hx, hq⟩ := member_with_true hm
    have hd := hX a x hq
    have he := ext_answer hT hd
    refine ⟨rfl, n, ?_⟩
    rw [ftruthA, ha, hb]
    simp only
    rw [dite_eq_left (show ExtMemDet O P xs a from Or.inr (Or.inl ⟨x, hx, ⟨true, hd⟩, he⟩)),
      ext_member_true hx he]
  | ExtSubsetOf l r =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨n, b1, xs, b2, ys, ⟨ha, hb⟩, hm⟩ := h
    have ha := feval_of_cons hO hG (by simpa using ha)
    have hb := feval_of_cons hO hG (by simpa using hb)
    have hmem : ∀ x ∈ xs, ExtMemDet O P ys x ∧ ext_member O P ys x = true := by
      intro x hx
      obtain ⟨y, hy, hq⟩ := member_with_true (subset_with_true hm x hx)
      have hd := hX x y hq
      have he := ext_answer hT hd
      exact ⟨Or.inr (Or.inl ⟨y, hy, ⟨true, hd⟩, he⟩), ext_member_true hy he⟩
    refine ⟨rfl, n, ?_⟩
    rw [ftruthA, ha, hb]
    simp only
    rw [dite_eq_left (show ExtSubDet O P xs ys from Or.inl fun x hx => (hmem x hx).1),
      subset_true fun x hx => (hmem x hx).2]
  | _ => simp [Oracle.rhsWith] at h

/-- A proposition other than a quantifier that fails with such answers, where they say `false` of
an extensional equality only where it is determined to be `false`, fails in the truth evaluator. -/
theorem prop_fails_good {env : Env} {t : Expr} (hnf : ∀ ps b, t ≠ .Forall ps b)
    (hX : ∀ a b, qa (.ext_equal P a b) = false → O.DetC SQ (.ext_equal P a b) false)
    (h : O.rhsWith qa (.prop_fails P env t) = true) : Good O (.prop_fails P env t) := by
  cases t with
  | Forall ps b => exact absurd rfl (hnf ps b)
  | PropAnd es =>
    simp only [Oracle.rhsWith] at h
    exact ⟨rfl, and_false hO hG h⟩
  | PropOr es =>
    simp only [Oracle.rhsWith] at h
    exact ⟨rfl, or_false hO hG h⟩
  | PropImplies l r =>
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    obtain ⟨n, h1, h2⟩ := both hO (tr_h hG h.1) (tr_f hG h.2)
    exact ⟨rfl, n, by rw [ftruthA, h1]; simpa using h2⟩
  | PropNot a =>
    simp only [Oracle.rhsWith] at h
    obtain ⟨n, hn⟩ := tr_h hG h
    exact ⟨rfl, n, by rw [ftruthA, hn]; rfl⟩
  | PropEquals l r =>
    simp only [Oracle.rhsWith, Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨rfl, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_h hG h1) (tr_f hG h2)
      exact ⟨n, by rw [ftruthA, h1, h2]; rfl⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_f hG h1) (tr_h hG h2)
      exact ⟨n, by rw [ftruthA, h1, h2]; rfl⟩
  | PropIf c a b =>
    simp only [Oracle.rhsWith, Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨rfl, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_h hG h1) (tr_f hG h2)
      exact ⟨n, by rw [ftruthA, h1]; simpa using h2⟩
    · obtain ⟨n, h1, h2⟩ := both hO (tr_f hG h1) (tr_f hG h2)
      exact ⟨n, by rw [ftruthA, h1]; simpa using h2⟩
  | ExtEquals l r =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨n, a, b, ⟨ha, hb⟩, hq⟩ := h
    have ha := feval_of_cons hO hG (by simpa using ha)
    have hb := feval_of_cons hO hG (by simpa using hb)
    have hd := hX a b hq
    refine ⟨rfl, n, ?_⟩
    rw [ftruthA, ha, hb]
    simp only
    rw [dite_eq_left (Or.inr ⟨false, hd⟩), ext_answer hT hd]
  | ExtElementOfSet l r =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨n, a, base, xs, ⟨ha, hb⟩, hm⟩ := h
    have ha := feval_of_cons hO hG (by simpa using ha)
    have hb := feval_of_cons hO hG (by simpa using hb)
    have hd : ∀ x ∈ xs, O.DetC SQ (.ext_equal P a x) false := fun x hx =>
      hX a x (member_with_false hm x hx)
    refine ⟨rfl, n, ?_⟩
    rw [ftruthA, ha, hb]
    simp only
    rw [dite_eq_left (show ExtMemDet O P xs a from Or.inr (Or.inr fun x hx => ⟨false, hd x hx⟩)),
      member_false fun x hx => ext_answer hT (hd x hx)]
  | ExtSubsetOf l r =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨n, b1, xs, b2, ys, ⟨ha, hb⟩, hm⟩ := h
    have ha := feval_of_cons hO hG (by simpa using ha)
    have hb := feval_of_cons hO hG (by simpa using hb)
    obtain ⟨x, hx, hmx⟩ := subset_with_false hm
    have hd : ∀ y ∈ ys, O.DetC SQ (.ext_equal P x y) false := fun y hy =>
      hX x y (member_with_false hmx y hy)
    have hf : ext_member O P ys x = false := member_false fun y hy => ext_answer hT (hd y hy)
    refine ⟨rfl, n, ?_⟩
    rw [ftruthA, ha, hb]
    simp only
    rw [dite_eq_left (show ExtSubDet O P xs ys from
        Or.inr ⟨x, hx, Or.inr (Or.inr fun y hy => ⟨false, hd y hy⟩), hf⟩),
      ext_subset_false hx hf]
  | _ => simp [Oracle.rhsWith] at h

end

/-! ## Quantifiers -/

section
variable {O : Oracle} {P : Program} {qa : Question → Bool}
  (hO : O.Sound) (hG : ∀ r, ¬ r.IsExt → OnP P r → qa r = true → Good O r)
include hO hG

/-- A quantifier that fails with such answers, where they say `true` of the types of values only
where these are determined, fails in the truth evaluator. -/
theorem forall_fails_good {env : Env} {ps : List Param} {b : Expr}
    (hP : ∀ vs, qa (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) = true →
      O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧
        O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true)
    (h : O.rhsWith qa (.prop_fails P env (.Forall ps b)) = true) :
    Good O (.prop_fails P env (.Forall ps b)) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨vs, hq, hb⟩ := h
  refine ⟨rfl, 0, (ftruth_forall _ _ _ _ _ _ _ _).2 ((asmC_false_iff hO).2 ?_)⟩
  rw [capture_params]
  refine ⟨vs, (hP vs hq).1, (hP vs hq).2, ?_⟩
  rw [capture_idem]
  generalize capture env (.Forall ps b) = cenv at hb ⊢
  cases cenv with
  | Env tys vars =>
    simp only at hb
    split at hb
    · next bs hbs =>
      obtain ⟨m, hm⟩ := (hG _ (by simp [Question.IsExt]) (by exact rfl) hb : Good O (.fails P _ b))
      exact ⟨m, by simp only [ftinstanceA, hbs]; exact hm⟩
    · cases hb

/-- A quantifier that holds with such answers, for functions that are total, where they say `true`
of the types of all values not determined to be of other types, holds in the truth evaluator. -/
theorem forall_holds_good_total {env : Env} {ps : List Param} {b : Expr}
    {c d f g h' : _} (hP_eq : P = .Program c d f g h' .TotalFunctions)
    (hP : ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
        O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
      qa (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) = true)
    (h : O.rhsWith qa (.prop_holds P env (.Forall ps b)) = true) :
    Good O (.prop_holds P env (.Forall ps b)) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq] at h
  refine ⟨rfl, 0, (ftruth_forall _ _ _ _ _ _ _ _).2 ((asmC_true_iff hO).2 ?_)⟩
  rw [capture_params]
  intro vs hvs _
  have hi := h vs 0 (.BoolV true)
  rw [hP vs hvs] at hi
  rw [capture_idem]
  generalize capture env (.Forall ps b) = cenv at hi ⊢
  cases cenv with
  | Env tys vars =>
    simp only [Bool.not_true, Bool.false_or] at hi
    split at hi
    · next bs hbs =>
      subst hP_eq
      simp only [Bool.and_eq_true] at hi
      obtain ⟨m, hm⟩ := (hG _ (by simp [Question.IsExt]) (by exact rfl) hi.2 : Good O (.holds _ _ b))
      exact ⟨m, by simp only [ftinstanceA, hbs]; exact hm⟩
    · cases hi

/-- A quantifier that holds with such answers, for functions that are partial, where they say
`true` of the types of all values not determined to be of other types, holds in the truth
evaluator: an instance either gets stuck, which the truth of quantifiers skips under partial
functions, or evaluates to a value that holds. -/
theorem forall_holds_good_partial {env : Env} {ps : List Param} {b : Expr}
    {c d f g h' : _} (hP_eq : P = .Program c d f g h' .PartialFunctions)
    (hP : ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
        O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
      qa (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) = true)
    (h : O.rhsWith qa (.prop_holds P env (.Forall ps b)) = true) :
    Good O (.prop_holds P env (.Forall ps b)) := by
  simp only [Oracle.rhsWith, decide_eq_true_eq] at h
  refine ⟨rfl, 0, (ftruth_forall _ _ _ _ _ _ _ _).2 ((asmC_true_iff hO).2 ?_)⟩
  rw [capture_params]
  intro vs hvs hns
  have hq := hP vs hvs
  have hall : ∀ fuel r, _ := fun fuel r => h vs fuel r
  simp only [hq, Bool.not_true, Bool.false_or] at hall
  rw [capture_idem] at hns ⊢
  generalize capture env (.Forall ps b) = cenv at hall hns ⊢
  subst hP_eq
  cases cenv with
  | Env tys vars =>
    rcases hbs : bind_all (param_ids ps) vs with bs | _ | _
    · have hall' := fun fuel r => hall fuel r
      simp only [hbs, Bool.and_eq_true, decide_eq_true_eq] at hall'
      obtain ⟨n, hn⟩ := (hall' 0 (.BoolV true)).2
      rcases hr : eval_with O qa (.Program c d f g h' .PartialFunctions) true n
          (Env.Env tys (append_env bs vars)) b with r | _ | _
      · have hh : value_holds_with O qa (.Program c d f g h' .PartialFunctions) r = true := by
          have := (hall' n r).1
          simpa [hr] using this
        obtain ⟨m, hm⟩ := ftruth_of_holds hO hG hr hh
        exact ⟨m, by simp only [ftinstanceA, hbs]; exact hm⟩
      · exact absurd ⟨n, by simp only [finstanceA, hbs]; exact feval_stuck_of_cons hO hG hr⟩
          (hns rfl ⟨bs, hbs⟩)
      · simp [hr] at hn
    · have := hall 0 (.BoolV true); simp [hbs] at this
    · have := hall 0 (.BoolV true); simp [hbs] at this

end

/-! ## Answers liberal on a kind of questions -/

/-- The answers that agree with `E` on the classes of its questions, and are `true` elsewhere on
the questions of a kind `K` that no question of their class is `false` in `E`. -/
noncomputable def lib (K : Question → Prop) (E : Question → Bool → Prop) : Question → Bool :=
  classAnswers SQ E (fun r γ => K r ∧ γ = true ∧ ¬ ∃ r0, SQ r0 r ∧ E r0 false)

section
variable {K : Question → Prop} {E : Question → Bool → Prop}
  (hK : ∀ r r', SQ r r' → (K r ↔ K r')) (hE : ClassFun SQ E)

include hE in
theorem lib_spec : Respecting SQ (lib K E) ∧ ∀ r β, E r β → lib K E r = β := by
  have h := classAnswers_spec sq_equivalence hE
    (E' := fun r γ => K r ∧ γ = true ∧ ¬ ∃ r0, SQ r0 r ∧ E r0 false)
    (fun _ _ _ _ _ ⟨_, h1, _⟩ ⟨_, h2, _⟩ => h1.trans h2.symm)
    (fun r r' β γ hs he ⟨_, hγ, hn⟩ => by
      subst hγ
      cases β
      · exact absurd ⟨r, hs, he⟩ hn
      · rfl)
  exact ⟨h.1, h.2.1⟩

include hE in
theorem lib_false {r : Question} (hr : K r) (h : lib K E r = false) :
    ∃ r0, SQ r0 r ∧ E r0 false := by
  have h' := classAnswers_spec sq_equivalence hE
    (E' := fun r γ => K r ∧ γ = true ∧ ¬ ∃ r0, SQ r0 r ∧ E r0 false)
    (fun _ _ _ _ _ ⟨_, h1, _⟩ ⟨_, h2, _⟩ => h1.trans h2.symm)
    (fun r r' β γ hs he ⟨_, hγ, hn⟩ => by
      subst hγ
      cases β
      · exact absurd ⟨r, hs, he⟩ hn
      · rfl)
  refine Classical.byContradiction fun hn => ?_
  have := h'.2.2 r true ⟨hr, rfl, hn⟩
  unfold lib at h
  rw [h] at this
  cases this

include hK in
theorem lib_true {r : Question} (h : lib K E r = true) :
    (∃ r0, SQ r0 r ∧ E r0 true) ∨ K r := by
  unfold lib classAnswers at h
  split at h
  · next hx =>
    obtain ⟨hs, he⟩ := Classical.choose_spec (Classical.choose_spec hx)
    exact .inl ⟨Classical.choose hx, hs, h ▸ he⟩
  · split at h
    · next hx =>
      obtain ⟨hs, hk, -⟩ := Classical.choose_spec (Classical.choose_spec hx)
      exact .inr ((hK _ _ hs).1 hk)
    · cases h

end

/-- The questions of the types of values at parameters. -/
def IsPht : Question → Prop
  | .params_have_types .. => True
  | _ => False

theorem sq_isPht {r r' : Question} (h : SQ r r') : IsPht r ↔ IsPht r' := by
  rcases h with rfl | h
  · exact Iff.rfl
  induction h with
  | step h => cases h <;> simp [IsPht]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Completeness -/

/-- The motive of the induction: a question determined to be `β` is, with its class, and those of
a program whose functions are total that are determined `true` are as the evaluator says. -/
def Mot (O : Oracle) (q : Question) (β : Bool) : Prop :=
  ∀ q', SQ q q' → O.DetC SQ q' β ∧
    (β = true → ∀ P, OnP P q' → Good O q')

section
variable {O : Oracle} {PW : Program} (hO : O.Sound) (hR : O.Respects) (hT : O.TypingWF PW)
include hO hR hT

theorem mot_step (q : Question) (β : Bool) (hst : O.stepC SQ (Mot O) q β) : Mot O q β := by
  obtain ⟨E, hEM, hf, hs⟩ := hst
  have hD : ∀ r γ, E r γ → O.DetC SQ r γ := fun r γ e => (hEM r γ e r (.inl rfl)).1
  have detq : O.DetC SQ q β := Oracle.DetC.closed ⟨E, hD, hf, hs⟩
  intro q' hq
  refine ⟨Oracle.DetC.inv hT.rhs_sq detq hq, fun hβ P hon => ?_⟩
  subst hβ
  have hs' : ∀ qa, Respecting SQ qa → (∀ r γ, E r γ → qa r = γ) → O.rhsWith qa q' = true :=
    fun qa hr he => (hT.rhs_sq q q' qa hq hr).symm.trans (hs qa hr he)
  have hDet : ∀ r0 r γ, E r0 γ → SQ r0 r → O.DetC SQ r γ :=
    fun r0 r γ e hr => (hEM r0 γ e r hr).1
  have hGood : ∀ r0 r, E r0 true → SQ r0 r →
      OnP P r → Good O r :=
    fun r0 r e hr hon => (hEM r0 true e r hr).2 rfl P hon
  have hcons := cons_spec hf
  have hGc : ∀ r, ¬ r.IsExt → OnP P r → cons E r = true →
      Good O r := fun r _ hon hr =>
    let ⟨r0, hr0, e⟩ := cons_true hr
    hGood r0 r e hr0 hon
  have hlib := lib_spec (K := IsPht) hf
  have hGl : ∀ r, ¬ r.IsExt → OnP P r → lib IsPht E r = true →
      Good O r := fun r _ hon hr => by
    rcases lib_true (fun _ _ h => sq_isPht h) hr with ⟨r0, hr0, e⟩ | hk
    · exact hGood r0 r e hr0 hon
    · cases r <;> simp only [IsPht] at hk; trivial
  have hlibE : Respecting SQ (lib (fun r => r.IsExt) E) ∧ ∀ r β, E r β → lib (fun r => r.IsExt) E r = β :=
    lib_spec hf
  have hGx : ∀ r, ¬ r.IsExt → OnP P r →
      lib (fun r => r.IsExt) E r = true → Good O r := fun r hx hon hr => by
    rcases lib_true (fun _ _ h => Inox.Semantics.sq_isExt h) hr with ⟨r0, hr0, e⟩ | hk
    · exact hGood r0 r e hr0 hon
    · exact absurd hk hx
  cases q' with
  | holds Q env e =>
    simp only [OnP] at hon; subst hon
    exact holds_good hO hGc (hs' _ hcons.1 hcons.2)
  | fails Q env e =>
    simp only [OnP] at hon; subst hon
    exact fails_good hO hGc (hs' _ hcons.1 hcons.2)
  | assumption_holds Q env p =>
    simp only [OnP] at hon; subst hon
    exact assumption_holds_good hO hR hcons.1 hGc (hs' _ hcons.1 hcons.2)
  | assumption_fails Q env p =>
    simp only [OnP] at hon; subst hon
    exact assumption_fails_good hO hR hcons.1 hGc (hs' _ hcons.1 hcons.2)
  | prop_holds Q env t =>
    simp only [OnP] at hon; subst hon
    have hX : ∀ a b, cons E (.ext_equal Q a b) = true →
        O.DetC SQ (.ext_equal Q a b) true := fun a b hx => by
      obtain ⟨r0, hr0, e⟩ := cons_true hx
      exact hDet r0 _ true e hr0
    cases t with
    | Forall ps b =>
      have hpht : ∀ vs, (O.WFC (.params_have_types Q (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
          O.params_have_types Q (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
          lib IsPht E (.params_have_types Q (capture env (.Forall ps (.BooleanLiteral true))) vs ps) =
            true := fun vs hvs => by
        cases hl : lib IsPht E (.params_have_types _ _ vs ps) with
      | true => rfl
      | false =>
        obtain ⟨r0, hr0, e⟩ := lib_false hf (by simp [IsPht]) hl
        have hd := hDet r0 _ false e hr0
        have := hvs ⟨false, hd⟩
        rw [show O.params_have_types _ _ vs ps = O.answer (.params_have_types _ _ vs ps) from rfl,
          hT.detC _ _ hd] at this
        cases this
      obtain ⟨c, d, f, g, h, fm⟩ := Q
      cases fm with
      | PartialFunctions =>
        exact forall_holds_good_partial hO hGl rfl hpht (hs' _ hlib.1 hlib.2)
      | TotalFunctions =>
        exact forall_holds_good_total hO hGl rfl hpht (hs' _ hlib.1 hlib.2)
    | _ => exact prop_holds_good hO hT hGc (fun _ _ h => by cases h) hX (hs' _ hcons.1 hcons.2)
  | prop_fails Q env t =>
    simp only [OnP] at hon; subst hon
    have hX : ∀ a b, lib (fun r => r.IsExt) E (.ext_equal Q a b) = false →
        O.DetC SQ (.ext_equal Q a b) false := fun a b hx => by
      obtain ⟨r0, hr0, e⟩ := lib_false hf (by simp [Question.IsExt]) hx
      exact hDet r0 _ false e hr0
    cases t with
    | Forall ps b =>
      refine forall_fails_good hO hGc (fun vs hvs => ?_) (hs' _ hcons.1 hcons.2)
      obtain ⟨r0, hr0, e⟩ := cons_true hvs
      have hd := hDet r0 _ true e hr0
      exact ⟨⟨true, hd⟩, hT.detC _ _ hd⟩
    | _ => exact prop_fails_good hO hT hGx (fun _ _ h => by cases h) hX (hs' _ hlibE.1 hlibE.2)
  | _ => trivial

/-- A question determined by class to be `true`, of a program whose functions are total, is as
the evaluator of the proofs says: an expression determined to hold holds in the truth evaluator,
with some fuel, and so on. -/
theorem good_of_detC {q : Question} (h : O.DetC SQ q true) {P : Program}
    (hon : OnP P q) : Good O q :=
  (Oracle.DetC.induct (Mot O) (mot_step hO hR hT) h q (.inl rfl)).2 rfl P hon

/-- An expression determined by class to hold, in a program whose functions are total, holds in
the truth evaluator of the proofs, with some fuel. -/
theorem ftruth_of_detC_holds {P : Program} {env : Env} {e : Expr}
    (h : O.DetC SQ (.holds P env e) true) :
    ∃ n, ftruth noGraph O P n env e = .Ok true :=
  good_of_detC hO hR hT h (q := .holds _ env e) rfl

/-- An expression that has a value in the semantics has it in the evaluator of the proofs, with the
same fuel. -/
theorem feval_of_eval {P : Program} {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval O P true n env e = .Ok v) : feval noGraph O P n env e = .Ok v :=
  feval_of_cons hO (qa := O.answer)
    (fun r hx hon hr => good_of_detC hO hR hT (hT.true_detC r hx hr) hon)
    (by rw [eval_with_answer]; exact h)

/-- An expression determined by class to fail, in a program whose functions are total, fails in
the truth evaluator of the proofs, with some fuel. -/
theorem ftruth_of_detC_fails {P : Program} {env : Env} {e : Expr}
    (h : O.DetC SQ (.fails P env e) true) :
    ∃ n, ftruth noGraph O P n env e = .Ok false :=
  good_of_detC hO hR hT h (q := .fails _ env e) rfl

end

/-- The evaluator of the proofs is complete for the expressions of `P` that hold: where
determination by class says that one holds, it holds in the truth evaluator, with some fuel. -/
def HoldsComplete (O : Oracle) (P : Program) : Prop :=
  ∀ env e, O.DetC SQ (.holds P env e) true → ∃ n, ftruth noGraph O P n env e = .Ok true

/-- The evaluator of the proofs is complete, for programs of total and of partial functions. -/
theorem holdsComplete {O : Oracle} {PW : Program} (hO : O.Sound) (hR : O.Respects)
    (hT : O.TypingWF PW) (P : Program) : HoldsComplete O P :=
  fun _ _ hd => ftruth_of_detC_holds hO hR hT hd

end Inox.Complete
