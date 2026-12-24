/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FSound
public import Inox.MonoWith
public import Inox.Equivalent
public import Inox.TypingClass
public import Inox.QEquiv
public import Inox.FEq
public import Inox.Bridge.AnswerMono
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The truth of the proofs is the truth of the oracle

The evaluator of the proofs reads whether a proposition holds or fails with `ftruth`
(`Inox/FEval.lean`), where the truth of a quantifier is `asmC`. The semantics leaves it to the
oracle: `holds` and `fails` of an expression, and `prop-holds` and `prop-fails` of the term of a
proposition value, whose equations `Oracle.Sound` states on the well-founded questions only
(`Inox/Founded.lean`).

Where `ftruth` gives an answer, with any fuel, the definitions of these questions determine the
same answer with answers that answer equivalent questions alike (`Oracle.DetC`, `ftruth_det`): an
oracle of `Oracle.TypingWF` answers them as `ftruth` does (`ftruth_holds`, `ftruth_fails`, `ftruth_prop`). The evaluator of the proofs goes
through the assumption of a proposition only where it holds, and its values are those of the
semantics (`feval_sound`), which has one value at most whatever the fuel; the connectives of
propositions read their operands as their definitions do; and a quantifier holds where its
instances at the values of the types of its parameters hold, which, by induction on the depth of
the truth of quantifiers (`asmD`), are determined to hold.

So where `ftruth` decides an expression, it holds in the semantics exactly where `ftruth` says it
does (`holds_iff_ftruth`), and the constraints of an input that `ftruth` decides have a
solution of the proofs exactly where they have one of the semantics.
-/

namespace Inox.Truth
open Inox.Semantics Inox.FMono

/-- The questions whether `e` holds and whether it fails in `env` are determined, as `r` and
`!r`. -/
def TD (O : Oracle) (P : Program) (env : Env) (e : Expr) (r : Bool) : Prop :=
  O.DetC QEquiv.SQ (.holds P env e) r ∧ O.DetC QEquiv.SQ (.fails P env e) (!r)

/-- The questions whether the proposition `t` of the environment `env` holds and whether it fails
are determined, as `r` and `!r`. -/
def PD (O : Oracle) (P : Program) (env : Env) (t : Expr) (r : Bool) : Prop :=
  O.DetC QEquiv.SQ (.prop_holds P env t) r ∧ O.DetC QEquiv.SQ (.prop_fails P env t) (!r)

/-- The value `v` holds as `r` and fails as `!r`, with all answers that agree with
determination. -/
def VD (O : Oracle) (P : Program) (v : Value) (r : Bool) : Prop :=
  ∀ qa, O.ConsistentC qa → value_holds_with O qa P v = r ∧ value_fails_with O qa P v = !r

section
open Classical
variable {O : Oracle} {P : Program} {qa : Question → Bool} {P' : Program}

theorem vd_bool (b : Bool) : VD O P (.BoolV b) b := fun _ _ => ⟨rfl, rfl⟩

theorem vd_prop {t : Expr} {env : Env} {r : Bool} (h : PD O P env t r) :
    VD O P (.PropV t env) r :=
  fun _ hqa => ⟨hqa.2 _ _ h.1, hqa.2 _ _ h.2⟩

/-- Whether a value of an evaluation that has one has a property: whether its value has it. -/
theorem ex_eval_eq (hO : O.Sound) {n : Int} {env : Env} {e : Expr} {v : Value}
    (hv : eval_with O qa P true n env e = .Ok v) (f : Value → Bool) :
    decide (∃ (fuel : Int) (w : Value),
      (decide (eval_with O qa P true fuel env e = .Ok w) && f w) = true) = f v := by
  have key : (∃ (fuel : Int) (w : Value),
      (decide (eval_with O qa P true fuel env e = .Ok w) && f w) = true) ↔ f v = true := by
    constructor
    · rintro ⟨fuel, w, h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      have := Inox.BridgeWith.eval_det hO (by rw [h1]; simp) (by rw [hv]; simp)
      rw [h1, hv] at this
      cases this
      exact h2
    · intro h
      exact ⟨n, v, by simp [hv, h]⟩
  cases hf : f v
  · exact decide_eq_false fun h => by rw [key.1 h] at hf; cases hf
  · exact decide_eq_true (key.2 hf)

/-- Whether the values of two evaluations that have one, at a common fuel, have a property:
whether their values have it. -/
theorem ex_eval2_eq (hO : O.Sound) {n : Int} {env : Env} {l r : Expr} {a b : Value}
    (hl : eval_with O qa P true n env l = .Ok a) (hr : eval_with O qa P true n env r = .Ok b) (f : Value → Value → Bool) :
    decide (∃ (fuel : Int) (x : Value) (y : Value),
      ((decide (eval_with O qa P true fuel env l = .Ok x) && decide (eval_with O qa P true fuel env r = .Ok y)) && f x y)
        = true) = f a b := by
  have key : (∃ (fuel : Int) (x : Value) (y : Value),
      ((decide (eval_with O qa P true fuel env l = .Ok x) && decide (eval_with O qa P true fuel env r = .Ok y)) && f x y)
        = true) ↔ f a b = true := by
    constructor
    · rintro ⟨fuel, x, y, h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have e1 := Inox.BridgeWith.eval_det hO (by rw [h1]; simp) (by rw [hl]; simp)
      have e2 := Inox.BridgeWith.eval_det hO (by rw [h2]; simp) (by rw [hr]; simp)
      rw [h1, hl] at e1
      rw [h2, hr] at e2
      cases e1
      cases e2
      exact h3
    · intro h
      exact ⟨n, a, b, by simp [hl, hr, h]⟩
  cases hf : f a b
  · exact decide_eq_false fun h => by rw [key.1 h] at hf; cases hf
  · exact decide_eq_true (key.2 hf)

/-- Whether the value of an expression is in the set of another, for evaluations that have
values: whether that value is in that set. -/
theorem ex_eval_set_eq (hO : O.Sound) {n : Int} {env : Env} {l r : Expr} {a : Value} {base : Ty}
    {xs : List Value} (hl : eval_with O qa P true n env l = .Ok a) (hr : eval_with O qa P true n env r = .Ok (.SetV base xs))
    (f : List Value → Value → Bool) :
    decide (∃ (fuel : Int) (x : Value) (b : Ty) (ys : List Value),
      ((decide (eval_with O qa P true fuel env l = .Ok x) && decide (eval_with O qa P true fuel env r = .Ok (.SetV b ys))) &&
        f ys x) = true) = f xs a := by
  have key : (∃ (fuel : Int) (x : Value) (b : Ty) (ys : List Value),
      ((decide (eval_with O qa P true fuel env l = .Ok x) && decide (eval_with O qa P true fuel env r = .Ok (.SetV b ys))) &&
        f ys x) = true) ↔ f xs a = true := by
    constructor
    · rintro ⟨fuel, x, b, ys, h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have e1 := Inox.BridgeWith.eval_det hO (by rw [h1]; simp) (by rw [hl]; simp)
      have e2 := Inox.BridgeWith.eval_det hO (by rw [h2]; simp) (by rw [hr]; simp)
      rw [h1, hl] at e1
      rw [h2, hr] at e2
      cases e1
      cases e2
      exact h3
    · intro h
      exact ⟨n, a, base, xs, by simp [hl, hr, h]⟩
  cases hf : f xs a
  · exact decide_eq_false fun h => by rw [key.1 h] at hf; cases hf
  · exact decide_eq_true (key.2 hf)

/-- Whether the value of an expression, a set, is a subset of the set of another, for evaluations
that have these values: whether that set is a subset of that one. -/
theorem ex_eval_sets_eq (hO : O.Sound) {n : Int} {env : Env} {l r : Expr} {b1 b2 : Ty}
    {xs ys : List Value} (hl : eval_with O qa P true n env l = .Ok (.SetV b1 xs))
    (hr : eval_with O qa P true n env r = .Ok (.SetV b2 ys)) (f : List Value → List Value → Bool) :
    decide (∃ (fuel : Int) (c1 : Ty) (xs' : List Value) (c2 : Ty) (ys' : List Value),
      ((decide (eval_with O qa P true fuel env l = .Ok (.SetV c1 xs')) &&
        decide (eval_with O qa P true fuel env r = .Ok (.SetV c2 ys'))) && f xs' ys') = true) = f xs ys := by
  have key : (∃ (fuel : Int) (c1 : Ty) (xs' : List Value) (c2 : Ty) (ys' : List Value),
      ((decide (eval_with O qa P true fuel env l = .Ok (.SetV c1 xs')) &&
        decide (eval_with O qa P true fuel env r = .Ok (.SetV c2 ys'))) && f xs' ys') = true) ↔
      f xs ys = true := by
    constructor
    · rintro ⟨fuel, c1, xs', c2, ys', h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have e1 := Inox.BridgeWith.eval_det hO (by rw [h1]; simp) (by rw [hl]; simp)
      have e2 := Inox.BridgeWith.eval_det hO (by rw [h2]; simp) (by rw [hr]; simp)
      rw [h1, hl] at e1
      rw [h2, hr] at e2
      cases e1
      cases e2
      exact h3
    · intro h
      exact ⟨n, b1, xs, b2, ys, by simp [hl, hr, h]⟩
  cases hf : f xs ys
  · exact decide_eq_false fun h => by rw [key.1 h] at hf; cases hf
  · exact decide_eq_true (key.2 hf)

/-- Answers that agree with determination by class give the oracle's answer to a question that
is so determined. -/
theorem wfc_qa (hT : O.TypingWF P') {qa : Question → Bool} (hqa : O.ConsistentC qa)
    {q : Question} (h : O.WFC q) : qa q = O.answer q :=
  let ⟨_, hβ⟩ := h; (hqa.2 _ _ hβ).trans (hT.detC _ _ hβ).symm

/-- An extensional equality whose answer is determined, or determined by class, is determined by
class to be the oracle's answer. -/
theorem detC_ext (hT : O.TypingWF P') {a b : Value}
    (h : O.Det (.ext_equal P a b) (O.ext_equal P a b) ∨ O.WFC (.ext_equal P a b)) :
    O.DetC QEquiv.SQ (.ext_equal P a b) (O.ext_equal P a b) :=
  h.elim hT.detC_of_det fun ⟨β, hβ⟩ => by
    have : O.ext_equal P a b = β := hT.detC _ _ hβ
    rw [this]; exact hβ

theorem ext_member_with_of {qa : Question → Bool} {a : Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, qa (.ext_equal P a x) = O.ext_equal P a x) →
      ext_member_with O qa P xs a = ext_member O P xs a
  | [], _ => rfl
  | x :: xs, h => by
    simp only [ext_member_with, ext_member]
    rw [h x (.head _), ext_member_with_of fun y hy => h y (.tail _ hy)]

theorem ext_member_with_true {qa : Question → Bool} {a x : Value} {xs : List Value} (hx : x ∈ xs)
    (h : qa (.ext_equal P a x) = true) : ext_member_with O qa P xs a = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [ext_member_with]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · simp [ih hx]

theorem ext_subset_with_false {qa : Question → Bool} {xs ys : List Value} {x : Value} (hx : x ∈ xs)
    (h : ext_member_with O qa P ys x = false) : ext_subset_with O qa P xs ys = false := by
  induction xs with
  | nil => cases hx
  | cons y zs ih =>
    rw [ext_subset_with]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · simp [ih hx]

/-- Membership in a set by extensional equality, read with answers that agree with
determination by class, is membership by the oracle's answers, where it is decided. -/
theorem ext_member_with_consistent (hT : O.TypingWF P') {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (xs : List Value) (a : Value) (hd : ExtMemDet O P xs a) :
    ext_member_with O qa P xs a = ext_member O P xs a := by
  rcases hd with hd | ⟨x, hx, hw, ht⟩ | hd
  · exact ext_member_with_of fun x hx => hqa.2 _ _ (hT.detC_of_det (hd x hx))
  · rw [ext_member_true hx ht, ext_member_with_true hx ((wfc_qa hT hqa hw).trans ht)]
  · exact ext_member_with_of fun x hx => wfc_qa hT hqa (hd x hx)

/-- Inclusion of sets by extensional equality, read with answers that agree with determination by
class, is inclusion by the oracle's answers, where it is decided. -/
theorem ext_subset_with_consistent (hT : O.TypingWF P') {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (xs ys : List Value) (hd : ExtSubDet O P xs ys) :
    ext_subset_with O qa P xs ys = ext_subset O P xs ys := by
  rcases hd with hd | ⟨x, hx, hm, hf⟩
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [ext_subset_with, ext_subset]
      rw [ext_member_with_consistent hT hqa ys x (hd x (.head _)),
        ih (fun y hy => hd y (.tail _ hy))]
  · rw [ext_subset_false hx hf,
      ext_subset_with_false hx ((ext_member_with_consistent hT hqa ys x hm).trans hf)]

/-- A proposition is determined in an environment as it is in what it captures of it, which its
definition reads. -/
theorem pd_capture {env : Env} {t : Expr} {r : Bool} (h : PD O P env t r) :
    PD O P (capture env t) t r :=
  ⟨h.1.of_rhs fun qa => by cases t <;> simp only [Oracle.rhsWith, capture_idem, capture_params],
    h.2.of_rhs fun qa => by cases t <;> simp only [Oracle.rhsWith, capture_idem, capture_params]⟩

/-- An expression whose free variables are free in `e` is determined in what `e` captures of an
environment as it is in the environment. -/
theorem td_capture {env : Env} {e a : Expr} {r : Bool}
    (hs : ∀ z, occurs_free z a = true → occurs_free z e = true) (h : TD O P env a r) :
    TD O P (capture env e) a r :=
  ⟨h.1.of_rhs fun qa => by simp only [Oracle.rhsWith, Inox.Local.eval_with_capture hs],
    h.2.of_rhs fun qa => by simp only [Oracle.rhsWith, Inox.Local.eval_with_capture hs]⟩

/-- The assumption of a proposition is determined to hold where the proposition is, in what the
proposition captures of the environment: the proposition is of its own class. -/
theorem asm_of_td {env : Env} {p : Expr} (h : TD O P env p true) :
    O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) true :=
  (td_capture (e := p) (fun _ hz => hz) h).1.of_rhs_true fun _ hr => by
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at hr ⊢
    obtain ⟨fuel, v, he, hv⟩ := hr
    exact ⟨[], _, p, fuel, v, by simp [equiv_chain, Inox.Equivalent.eqv_refl], he, hv⟩

/-- Propositions that a chain of equivalences joins hold, or fail, alike, with answers that
answer equivalent questions alike. -/
theorem holds_chain (hT : O.TypingWF P') {qa : Question → Bool}
    (hqa : Respecting QEquiv.SQ qa) (pos : Bool) : ∀ {vs : List Value} {t u : Expr} {e1 e2 : Env},
    equiv_chain (.PropV t e1) vs (.PropV u e2) = true →
    O.rhsWith qa (if pos then .holds P (capture e1 t) t else .fails P (capture e1 t) t) =
      O.rhsWith qa (if pos then .holds P (capture e2 u) u else .fails P (capture e2 u) u) := by
  have hev : ∀ {t u : Expr} {e1 e2 : Env}, Inox.Equivalent.EV (.PropV t e1) (.PropV u e2) →
      O.rhsWith qa (if pos then .holds P (capture e1 t) t else .fails P (capture e1 t) t) =
        O.rhsWith qa (if pos then .holds P (capture e2 u) u else .fails P (capture e2 u) u) :=
    fun h => by
      cases pos
      · exact hT.rhs_sq _ _ qa (.inr (.step (.fails (QEquiv.capture_env h)))) hqa
      · exact hT.rhs_sq _ _ qa (.inr (.step (.holds (QEquiv.capture_env h)))) hqa
  intro vs
  induction vs with
  | nil =>
    intro t u e1 e2 h
    simp only [equiv_chain, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hev h
    · exact (hev h).symm
  | cons w rest ih =>
    intro t u e1 e2 h
    simp only [equiv_chain, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases h1 with h1 | h1
    · obtain ⟨t', e', rfl⟩ := QEquiv.ev_prop_right h1
      exact (hev h1).trans (ih h2)
    · obtain ⟨t', e', rfl⟩ := QEquiv.ev_prop_left h1
      exact (hev h1).symm.trans (ih h2)

/-- The assumption of a proposition is determined not to hold, and to fail, where the proposition
is determined to fail, in what the proposition captures of the environment: no proposition
equivalent to it holds. -/
theorem asm_false_of_td (hT : O.TypingWF P') {env : Env} {p : Expr} (h : TD O P env p false) :
    O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) false ∧
      O.DetC QEquiv.SQ (.assumption_fails P (capture env p) p) true := by
  have hc := td_capture (e := p) (fun _ hz => hz) h
  refine ⟨?_, hc.2.of_rhs_true fun _ hr => ?_⟩
  · obtain ⟨E, hE, hf, hs⟩ := hc.1.unfold
    refine Oracle.DetC.closed ⟨E, hE, hf, fun qa hr he => ?_⟩
    have hh := hs qa hr he
    simp only [Oracle.rhsWith, decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨vs, env2, q, fuel, v, hch, hv, hvh⟩
    have hq : O.rhsWith qa (.holds P (capture env2 q) q) = true := by
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
      refine ⟨fuel, v, ?_, hvh⟩
      rw [Inox.Local.eval_with_capture (fun _ h => h)]
      simpa using hv
    have := (holds_chain hT hr true hch).trans hq
    simp only [ite_true, capture_idem] at this
    rw [hh] at this
    cases this
  · simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at hr ⊢
    obtain ⟨fuel, v, he, hv⟩ := hr
    exact ⟨[], _, p, fuel, v, by simp [equiv_chain, Inox.Equivalent.eqv_refl], he, hv⟩

/-- An expression whose value, with all answers that agree with determination, holds as `r` is
determined to hold as `r`. -/
theorem td_of_eval (hO : O.Sound) (hT : O.TypingWF P') {n : Int} {env : Env} {e : Expr} {v : Value} {r : Bool}
    (he : ∀ qa, O.ConsistentC qa → eval_with O qa P true n env e = .Ok v) (hd : VD O P v r) :
    TD O P env e r := by
  refine ⟨hT.step fun qa hqa => ?_, hT.step fun qa hqa => ?_⟩
  · simp only [Oracle.rhsWith]
    rw [ex_eval_eq hO (he qa hqa)]
    exact (hd qa hqa).1
  · simp only [Oracle.rhsWith]
    rw [ex_eval_eq hO (he qa hqa)]
    exact (hd qa hqa).2

/-- An expression whose value holds as `r` is determined to hold as `r`, where the assumptions
that its evaluation goes through are determined to hold. -/
theorem td_of_feval (hO : O.Sound) (hT : O.TypingWF P') {A : Asm} {n : Int} {env : Env} {e : Expr} {v : Value}
    {r : Bool} (hv : fevalA A noGraph O P n env e = .Ok v)
    (hG : ∀ qa, O.ConsistentC qa → GuardOk A O qa P) (hd : VD O P v r) :
    TD O P env e r :=
  td_of_eval hO hT (fun qa hqa => feval_sound_with (fun _ => hG qa hqa) hv) hd

theorem eval_with_propForm {n : Int} {env : Env} {e : Expr} (h : propForm e = true) :
    eval_with O qa P true n env e = .Ok (.PropV e (capture env e)) := by
  cases e <;> simp [propForm] at h <;> rw [eval_with]

/-- A proposition is determined to hold as its term is. -/
theorem td_of_pd (hO : O.Sound) (hT : O.TypingWF P') {env : Env} {e : Expr} {r : Bool} (hp : propForm e = true)
    (h : PD O P env e r) : TD O P env e r :=
  td_of_eval hO hT (n := 0) (fun _ _ => eval_with_propForm hp) (vd_prop (pd_capture h))

/-- A conjunction holds and fails as the truth of its operands says. -/
theorem all_det {A : Asm} {n : Int} {env env' : Env} :
    ∀ {es : List Expr} {r : Bool},
      (∀ e ∈ es, ∀ r, ftruthA A noGraph O P n env e = .Ok r → TD O P env' e r) →
      ftruth_allA A noGraph O P n env es = .Ok r → ∀ qa, O.ConsistentC qa →
        all_hold_with O qa P env' es = r ∧ some_fails_with O qa P env' es = !r
  | [], r, _, h, qa, _ => by rw [ftruth_allA] at h; cases h; exact ⟨rfl, rfl⟩
  | e :: es, r, ih, h, qa, hqa => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      have hd := ih e (List.mem_cons_self ..) b hb
      have q1 := hqa.2 _ _ hd.1
      have q2 := hqa.2 _ _ hd.2
      simp only [all_hold_with, some_fails_with, q1, q2]
      cases b
      · simp at h; subst h; simp
      · simp only at h
        have := all_det (fun e he => ih e (List.mem_cons_of_mem _ he)) h qa hqa
        simp [this.1, this.2]
    · cases h
    · cases h

/-- A disjunction holds and fails as the truth of its operands says. -/
theorem any_det {A : Asm} {n : Int} {env env' : Env} :
    ∀ {es : List Expr} {r : Bool},
      (∀ e ∈ es, ∀ r, ftruthA A noGraph O P n env e = .Ok r → TD O P env' e r) →
      ftruth_anyA A noGraph O P n env es = .Ok r → ∀ qa, O.ConsistentC qa →
        some_holds_with O qa P env' es = r ∧ all_fail_with O qa P env' es = !r
  | [], r, _, h, qa, _ => by rw [ftruth_anyA] at h; cases h; exact ⟨rfl, rfl⟩
  | e :: es, r, ih, h, qa, hqa => by
    rw [ftruth_anyA] at h
    split at h
    · next b hb =>
      have hd := ih e (List.mem_cons_self ..) b hb
      have q1 := hqa.2 _ _ hd.1
      have q2 := hqa.2 _ _ hd.2
      simp only [some_holds_with, all_fail_with, q1, q2]
      cases b
      · simp only [Bool.false_eq_true] at h
        have := any_det (fun e he => ih e (List.mem_cons_of_mem _ he)) h qa hqa
        simp [this.1, this.2]
      · simp at h; subst h; simp
    · cases h
    · cases h

/-- The statement of `truth_step`: what `ftruthA A` says of an expression is determined. -/
def TruthDet (O : Oracle) (P : Program) (A : Asm) (n : Int) : Prop :=
  ∀ e env r, ftruthA A noGraph O P n env e = .Ok r →
    TD O P env e r ∧ (propForm e = true → PD O P env e r)

set_option maxHeartbeats 1000000 in
/-- One step of the proof that the truth of propositions is determined, at a fuel, given it with
one unit of fuel less, for an assignment of quantifiers whose truth is determined. -/
theorem truth_step (hO : O.Sound) (hT : O.TypingWF P') {A : Asm}
    (hA : ∀ env ps b r, A env ps b = some r → PD O P env (.Forall ps b) r)
    (hAs : ∀ env p, A.as env p = some true →
      O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) true) {n : Int}
    (hpred : 0 < n → ∀ m, m < n → TruthDet O P A m) : TruthDet O P A n := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env r,
      ftruthA A noGraph O P n env e = .Ok r →
        TD O P env e r ∧ (propForm e = true → PD O P env e r) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env r h
    -- The assumptions that evaluations go through are determined to hold.
    have hG : ∀ qa : Question → Bool, O.ConsistentC qa → GuardOk A O qa P :=
      fun qa hqa env p hp => hqa.2 _ _ (hAs env p hp)
    by_cases hf : propForm e = false
    · refine ⟨?_, fun hp => by rw [hf] at hp; cases hp⟩
      rw [ftruthA_leaf _ _ _ _ _ _ hf] at h
      cases hv : fevalA A noGraph O P n env e with
      | Ok v =>
        rw [hv] at h
        cases v with
        | BoolV b =>
          simp only [leafT] at h
          cases h
          exact td_of_feval hO hT hv hG (vd_bool _)
        | PropV t penv =>
          simp only [leafT] at h
          split at h
          · cases h
          · next hn =>
            split at h
            · next ht =>
              exact td_of_feval hO hT hv hG (vd_prop ((hpred (by omega) (n - 1) (by omega) t penv r h).2 ht))
            · cases h
        | _ => simp [leafT] at h
      | Stuck => rw [hv] at h; cases h
      | OutOfFuel => rw [hv] at h; cases h
    · have hp : propForm e = true := by simpa using hf
      suffices hpd : PD O P env e r from ⟨td_of_pd hO hT hp hpd, fun _ => hpd⟩
      have ihT : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          ∀ r, ftruthA A noGraph O P n env a = .Ok r → TD O P (capture env e) a r :=
        fun a ha hs r h => td_capture hs (ih a ha env r h).1
      cases e <;> simp [propForm] at hp <;> simp at hs
      case Forall ps b =>
        rw [ftruthA] at h
        split at h
        · next r' hr => cases h; exact hA env ps b _ hr
        · cases h
      case PropAnd es =>
        rw [ftruthA] at h
        have hl : ∀ a ∈ es, ∀ r, ftruthA A noGraph O P n env a = .Ok r →
            TD O P (capture env (.PropAnd es)) a r :=
          fun a ha => ihT a (by have := List.sizeOf_lt_of_mem ha; omega)
            fun z hz => by simp only [occurs_free]; exact Inox.Local.occurs_exprs_mem ha hz
        exact ⟨hT.step fun qa hqa => by
            simp only [Oracle.rhsWith]; exact (all_det hl h qa hqa).1,
          hT.step fun qa hqa => by
            simp only [Oracle.rhsWith]; exact (all_det hl h qa hqa).2⟩
      case PropOr es =>
        rw [ftruthA] at h
        have hl : ∀ a ∈ es, ∀ r, ftruthA A noGraph O P n env a = .Ok r →
            TD O P (capture env (.PropOr es)) a r :=
          fun a ha => ihT a (by have := List.sizeOf_lt_of_mem ha; omega)
            fun z hz => by simp only [occurs_free]; exact Inox.Local.occurs_exprs_mem ha hz
        exact ⟨hT.step fun qa hqa => by
            simp only [Oracle.rhsWith]; exact (any_det hl h qa hqa).1,
          hT.step fun qa hqa => by
            simp only [Oracle.rhsWith]; exact (any_det hl h qa hqa).2⟩
      case PropNot a =>
        rw [ftruthA] at h
        split at h
        · next b hb =>
          cases h
          have hd := ihT a (by omega) (fun z hz => by simp [occurs_free, hz]) b hb
          exact ⟨hT.step fun qa hqa => by
              simp only [Oracle.rhsWith]; exact hqa.2 _ _ hd.2,
            hT.step fun qa hqa => by
              simp only [Oracle.rhsWith, Bool.not_not]; exact hqa.2 _ _ hd.1⟩
        · cases h
        · cases h
      case PropImplies l q =>
        rw [ftruthA] at h
        split at h
        · next b hb =>
          have hd := ihT l (by omega) (fun z hz => by simp [occurs_free, hz]) b hb
          cases b
          · simp only [Bool.false_eq_true, dite_false] at h
            cases h
            exact ⟨hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.2]; simp,
              hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1]; simp⟩
          · simp only [dite_true] at h
            have hd' := ihT q (by omega) (fun z hz => by simp [occurs_free, hz]) r h
            exact ⟨hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1, hqa.2 _ _ hd.2, hqa.2 _ _ hd'.1]; simp,
              hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1, hqa.2 _ _ hd'.2]; simp⟩
        · cases h
        · cases h
      case PropEquals l q =>
        rw [ftruthA] at h
        split at h
        · next b hb =>
          split at h
          · next c hc =>
            cases h
            have hd := ihT l (by omega) (fun z hz => by simp [occurs_free, hz]) b hb
            have hd' := ihT q (by omega) (fun z hz => by simp [occurs_free, hz]) c hc
            exact ⟨hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1, hqa.2 _ _ hd.2, hqa.2 _ _ hd'.1,
                  hqa.2 _ _ hd'.2]
                cases b <;> cases c <;> rfl,
              hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1, hqa.2 _ _ hd.2, hqa.2 _ _ hd'.1,
                  hqa.2 _ _ hd'.2]
                cases b <;> cases c <;> rfl⟩
          · cases h
          · cases h
        · cases h
        · cases h
      case PropIf c a b =>
        rw [ftruthA] at h
        split at h
        · next x hx =>
          have hd := ihT c (by omega) (fun z hz => by simp [occurs_free, hz]) x hx
          cases x
          · simp only [Bool.false_eq_true, dite_false] at h
            have hd' := ihT b (by omega) (fun z hz => by simp [occurs_free, hz]) r h
            exact ⟨hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1, hqa.2 _ _ hd.2, hqa.2 _ _ hd'.1]; simp,
              hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1, hqa.2 _ _ hd.2, hqa.2 _ _ hd'.2]; simp⟩
          · simp only [dite_true] at h
            have hd' := ihT a (by omega) (fun z hz => by simp [occurs_free, hz]) r h
            exact ⟨hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1, hqa.2 _ _ hd.2, hqa.2 _ _ hd'.1]; simp,
              hT.step fun qa hqa => by
                simp only [Oracle.rhsWith, hqa.2 _ _ hd.1, hqa.2 _ _ hd.2, hqa.2 _ _ hd'.2]; simp⟩
        · cases h
        · cases h
      case ExtEquals l q =>
        rw [ftruthA] at h
        split at h
        · next a ha =>
          split at h
          · next b hb =>
            split at h
            · next hd =>
              cases h
              have hl := fun qa hqa => (Inox.Local.eval_with_capture (e := .ExtEquals l q)
                (fun z hz => by simp [occurs_free, hz]) _ _).trans
                (feval_sound_with (fun _ => hG qa hqa) ha)
              have hr := fun qa hqa => (Inox.Local.eval_with_capture (e := .ExtEquals l q)
                (fun z hz => by simp [occurs_free, hz]) _ _).trans
                (feval_sound_with (fun _ => hG qa hqa) hb)
              exact ⟨hT.step fun qa hqa => by
                  simp only [Oracle.rhsWith]
                  rw [ex_eval2_eq hO (hl qa hqa) (hr qa hqa)]
                  exact hqa.2 _ _ (detC_ext hT hd),
                hT.step fun qa hqa => by
                  simp only [Oracle.rhsWith]
                  rw [ex_eval2_eq hO (hl qa hqa) (hr qa hqa), hqa.2 _ _ (detC_ext hT hd)]⟩
            · cases h
          · cases h
          · cases h
        · cases h
        · cases h
      case ExtElementOfSet l q =>
        rw [ftruthA] at h
        split at h
        · next a ha =>
          split at h
          · next base xs hb =>
            split at h
            · next hd =>
              cases h
              have hl := fun qa hqa => (Inox.Local.eval_with_capture (e := .ExtElementOfSet l q)
                (fun z hz => by simp [occurs_free, hz]) _ _).trans
                (feval_sound_with (fun _ => hG qa hqa) ha)
              have hr := fun qa hqa => (Inox.Local.eval_with_capture (e := .ExtElementOfSet l q)
                (fun z hz => by simp [occurs_free, hz]) _ _).trans
                (feval_sound_with (fun _ => hG qa hqa) hb)
              exact ⟨hT.step fun qa hqa => by
                  simp only [Oracle.rhsWith]
                  rw [ex_eval_set_eq hO (hl qa hqa) (hr qa hqa)]
                  exact ext_member_with_consistent hT hqa xs a hd,
                hT.step fun qa hqa => by
                  simp only [Oracle.rhsWith]
                  rw [ex_eval_set_eq hO (hl qa hqa) (hr qa hqa), ext_member_with_consistent hT hqa xs a hd]⟩
            · cases h
          all_goals cases h
        all_goals cases h
      case ExtSubsetOf l q =>
        rw [ftruthA] at h
        split at h
        · next b1 xs ha =>
          split at h
          · next b2 ys hb =>
            split at h
            · next hd =>
              cases h
              have hl := fun qa hqa => (Inox.Local.eval_with_capture (e := .ExtSubsetOf l q)
                (fun z hz => by simp [occurs_free, hz]) _ _).trans
                (feval_sound_with (fun _ => hG qa hqa) ha)
              have hr := fun qa hqa => (Inox.Local.eval_with_capture (e := .ExtSubsetOf l q)
                (fun z hz => by simp [occurs_free, hz]) _ _).trans
                (feval_sound_with (fun _ => hG qa hqa) hb)
              exact ⟨hT.step fun qa hqa => by
                  simp only [Oracle.rhsWith]
                  rw [ex_eval_sets_eq hO (hl qa hqa) (hr qa hqa)]
                  exact ext_subset_with_consistent hT hqa xs ys hd,
                hT.step fun qa hqa => by
                  simp only [Oracle.rhsWith]
                  rw [ex_eval_sets_eq hO (hl qa hqa) (hr qa hqa), ext_subset_with_consistent hT hqa xs ys hd]⟩
            · cases h
          all_goals cases h
        all_goals cases h

theorem truth_det_k (hO : O.Sound) (hT : O.TypingWF P') {A : Asm}
    (hA : ∀ env ps b r, A env ps b = some r → PD O P env (.Forall ps b) r)
    (hAs : ∀ env p, A.as env p = some true →
      O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) true) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → TruthDet O P A n
  | 0 => fun _ hn => truth_step hO hT hA hAs fun h => absurd h (by omega)
  | k + 1 => fun _ hn => truth_step hO hT hA hAs fun _ m hm => truth_det_k hO hT hA hAs k m (by omega)

/-- What `ftruthA A` says is determined, for an assignment of quantifiers whose truth is. -/
theorem truth_det (hO : O.Sound) (hT : O.TypingWF P') {A : Asm}
    (hA : ∀ env ps b r, A env ps b = some r → PD O P env (.Forall ps b) r)
    (hAs : ∀ env p, A.as env p = some true →
      O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) true) (n : Int) :
    TruthDet O P A n :=
  truth_det_k hO hT hA hAs _ n (Nat.le_refl _)

/-- An expression that gets stuck, with some fuel, with all answers that agree with determination,
is determined neither to fail nor to hold. -/
theorem stuck_det (hO : O.Sound) (hT : O.TypingWF P') {env : Env} {e : Expr}
    (h : ∀ qa, O.ConsistentC qa → ∃ m, eval_with O qa P true m env e = .Stuck) :
    O.DetC QEquiv.SQ (.fails P env e) false ∧ O.DetC QEquiv.SQ (.holds P env e) false := by
  have hcf : ClassFun QEquiv.SQ (fun r γ => O.DetC QEquiv.SQ r γ) :=
    fun _ _ _ _ hs h1 h2 => Oracle.DetC.classFun QEquiv.sq_equivalence hT.rhs_sq h1 hs h2
  have hno : ∀ qa, O.ConsistentC qa → ∀ n v, eval_with O qa P true n env e ≠ .Ok v := by
    intro qa hqa n v hv
    obtain ⟨m, hm⟩ := h qa hqa
    have h1 := (Inox.AnswerMono.eval_mono hO (Inox.AnswerMono.AnsLe.refl P qa)
      (Int.le_max_left n m) e env).ok hv
    have h2 := (Inox.AnswerMono.eval_mono hO (Inox.AnswerMono.AnsLe.refl P qa)
      (Int.le_max_right n m) e env).stuck hm
    rw [h1] at h2; cases h2
  refine ⟨Oracle.DetC.closed ⟨_, fun _ _ h => h, hcf, fun qa hr he => ?_⟩,
    Oracle.DetC.closed ⟨_, fun _ _ h => h, hcf, fun qa hr he => ?_⟩⟩
  · simp only [Oracle.rhsWith]
    refine decide_eq_false fun ⟨n, v, hv⟩ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hno qa ⟨hr, he⟩ n v hv.1
  · simp only [Oracle.rhsWith]
    refine decide_eq_false fun ⟨n, v, hv⟩ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hno qa ⟨hr, he⟩ n v hv.1

/-- The truth of quantifiers and of assumptions at each depth is determined: by induction on the
depth, the truth of their instances and of the assumed propositions is. -/
theorem asmD_pd_as3 (hO : O.Sound) (hT : O.TypingWF P') :
    ∀ (d : Depth),
      (∀ (env : Env) (ps : List Param) (b : Expr) (r : Bool),
        asmD noGraph O P d env ps b = some r → PD O P env (.Forall ps b) r) ∧
      (∀ env p, (asmD noGraph O P d).as env p = some true →
        O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) true) ∧
      (∀ env p, (asmD noGraph O P d).as env p = some false →
        O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) false ∧
          O.DetC QEquiv.SQ (.assumption_fails P (capture env p) p) true)
  | .zero => ⟨fun _ _ _ _ h => by simp [asmD] at h, fun _ _ h => by simp [asmD] at h,
      fun _ _ h => by simp [asmD] at h⟩
  | .node g => ⟨fun env0 ps b r h => by
    have hc := asmD_node_inv h
    obtain ⟨penv, hpe⟩ : ∃ penv, capture env0 (.Forall ps (.BooleanLiteral true)) = penv :=
      ⟨_, rfl⟩
    obtain ⟨env, he⟩ : ∃ env, capture env0 (.Forall ps b) = env := ⟨_, rfl⟩
    rw [hpe] at hc
    rw [he] at hc
    -- An answer `true` to a question of types that agrees with determination is not determined
    -- otherwise.
    have hopen : ∀ vs qa, O.ConsistentC qa → qa (.params_have_types P penv vs ps) = true →
        O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true :=
      fun vs qa hqa hq ⟨β, hw⟩ => by
        have := hqa.2 _ _ hw
        rw [hq] at this
        exact (hT.detC _ _ hw).trans this.symm
    -- The answers of the assumptions at the depth of an instance say no more than any answers
    -- that agree with determination.
    have hans : ∀ vs qa, O.ConsistentC qa →
        Inox.AnswerMono.AnsLe P (qaOf (asmD noGraph O P (g env ps b vs))) qa := by
      intro vs qa hqa env1 p
      have IH := asmD_pd_as3 hO hT (g env ps b vs)
      refine ⟨fun h => ?_, fun _ h2 => ?_⟩
      · have ha : (asmD noGraph O P (g env ps b vs)).as (capture env1 p) p = some true := by
          simpa [qaOf] using h
        have := IH.2.1 _ _ ha
        rw [capture_idem] at this
        exact hqa.2 _ _ this
      · have ha : (asmD noGraph O P (g env ps b vs)).as (capture env1 p) p = some false := by
          simpa [qaOf] using h2
        obtain ⟨h1, h2⟩ := IH.2.2 _ _ ha
        rw [capture_idem] at h1 h2
        exact ⟨hqa.2 _ _ h1, hqa.2 _ _ h2⟩
    -- An instance that gets stuck gets stuck with any answers that agree with determination.
    have hstuck : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → ∀ tys vars, env = .Env tys vars →
        ∀ m, finstanceA (asmD noGraph O P (g env ps b vs)) noGraph O P m env ps vs b = .Stuck →
        ∀ qa, O.ConsistentC qa →
          eval_with O qa P true m (.Env tys (append_env bs vars)) b = .Stuck := by
      intro vs bs hbs tys vars hE m hm qa hqa
      subst hE
      unfold finstanceA at hm
      simp only [hbs] at hm
      rw [feval_eq (asmD_as_capture _)] at hm
      exact (Inox.AnswerMono.eval_mono hO (hans vs qa hqa) (Int.le_refl m) b _).stuck hm
    -- What an instance says is determined, by the induction hypothesis.
    have hinst : ∀ vs m x, ftinstanceA (asmD noGraph O P (g env ps b vs)) noGraph O P m env ps
        vs b = .Ok x → ∃ tys vars bs, env = .Env tys vars ∧
          bind_all (param_ids ps) vs = .Ok bs ∧ TD O P (.Env tys (append_env bs vars)) b x := by
      intro vs m x hm
      cases env with
      | Env tys vars =>
        unfold ftinstanceA at hm
        dsimp only at hm
        split at hm
        · next bs hbs =>
          exact ⟨tys, vars, bs, rfl, hbs,
            (truth_det hO hT (asmD_pd_as3 hO hT (g (.Env tys vars) ps b vs)).1
              (asmD_pd_as3 hO hT (g (.Env tys vars) ps b vs)).2.1 m b _ x hm).1⟩
        · cases hm
        · cases hm
    rcases hc with ⟨rfl, vs, hwv, hvs, m, hm⟩ | ⟨rfl, ht⟩
    · obtain ⟨tys, vars, bs, rfl, hbs, hd⟩ := hinst vs m false hm
      have hq : ∀ qa, O.ConsistentC qa → qa (.params_have_types P penv vs ps) = true :=
        fun qa hqa => by
          obtain ⟨β, hw⟩ := hwv
          rw [hqa.2 _ _ hw]; exact (hT.detC _ _ hw).symm.trans hvs
      refine ⟨hT.step fun qa hqa => ?_, hT.step fun qa hqa => ?_⟩
      · simp only [Oracle.rhsWith, hpe, he]
        refine decide_eq_false fun hall => ?_
        -- The instance fails: it has a value that fails, which doesn't hold.
        have h1 := hd.1.rhs hqa
        have h2 := hd.2.rhs hqa
        simp only [Oracle.rhsWith] at h1 h2
        obtain ⟨fuel, v, hv⟩ := of_decide_eq_true h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        have hh : value_holds_with O qa P v = false := by
          cases hx : value_holds_with O qa P v
          · rfl
          · exact absurd ⟨fuel, v, by simp [hv.1, hx]⟩ (of_decide_eq_false h1)
        have := hall vs fuel v
        simp [hq qa hqa, hbs, hv.1, hh] at this
      · simp only [Oracle.rhsWith, hpe, he]
        refine decide_eq_true ⟨vs, ?_⟩
        simp [hq qa hqa, hbs, hqa.2 _ _ hd.2]
    · refine ⟨hT.step fun qa hqa => ?_, hT.step fun qa hqa => ?_⟩
      · simp only [Oracle.rhsWith, hpe, he]
        refine decide_eq_true fun vs fuel r => ?_
        cases hvs : qa (.params_have_types P penv vs ps)
        · simp
        · by_cases hst : partialFns P = true ∧ (∃ bs, bind_all (param_ids ps) vs = .Ok bs) ∧
              ∃ m, finstanceA (asmD noGraph O P (g env ps b vs)) noGraph O P m env ps vs b = .Stuck
          · -- The instance gets stuck, with any fuel from some on: it doesn't count.
            obtain ⟨hp, ⟨bs, hbs⟩, m, hm⟩ := hst
            cases env with
            | Env tys vars =>
            have hev := hstuck vs bs hbs tys vars rfl m hm qa hqa
            have hno : eval_with O qa P true fuel (.Env tys (append_env bs vars)) b ≠ .Ok r := by
              intro he
              have h1 := (Inox.AnswerMono.eval_mono hO (Inox.AnswerMono.AnsLe.refl P qa)
                (Int.le_max_left fuel m) b (.Env tys (append_env bs vars))).ok he
              have h2 := (Inox.AnswerMono.eval_mono hO (Inox.AnswerMono.AnsLe.refl P qa)
                (Int.le_max_right fuel m) b (.Env tys (append_env bs vars))).stuck hev
              rw [h1] at h2; cases h2
            simp only [Bool.not_true, Bool.false_or, hbs]
            refine Bool.and_eq_true_iff.2 ⟨by simp [hno], ?_⟩
            cases P with
            | Program a1 a2 a3 a4 a5 ft =>
              cases ft
              · exact decide_eq_true ⟨m, by simp [hev]⟩
              · simp [partialFns] at hp
          obtain ⟨m, hm⟩ := ht vs (hopen vs qa hqa hvs) fun hp hb hs => hst ⟨hp, hb, hs⟩
          obtain ⟨tys, vars, bs, rfl, hbs, hd⟩ := hinst vs m true hm
          -- The instance holds: it has a value that holds, which is its value at any fuel.
          have h1 := hd.1.rhs hqa
          simp only [Oracle.rhsWith] at h1
          obtain ⟨fuel0, v0, hv0⟩ := of_decide_eq_true h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv0
          have hr : eval_with O qa P true fuel (.Env tys (append_env bs vars)) b = .Ok r →
              value_holds_with O qa P r = true := by
            intro he
            have := Inox.BridgeWith.eval_det hO (by rw [he]; simp) (by rw [hv0.1]; simp)
            rw [he, hv0.1] at this
            cases this
            exact hv0.2
          simp only [Bool.not_true, Bool.false_or, hbs]
          refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
          · by_cases he : eval_with O qa P true fuel (.Env tys (append_env bs vars)) b = .Ok r
            · simp [he, hr he]
            · simp [he]
          · split
            · exact decide_eq_true ⟨fuel0, by simp [hv0.1]⟩
            · exact hqa.2 _ _ hd.1
      · simp only [Oracle.rhsWith, Bool.not_true, hpe, he]
        refine decide_eq_false fun ⟨vs, hex⟩ => ?_
        cases hvs : qa (.params_have_types P penv vs ps)
        · rw [hvs] at hex; cases hex
        · by_cases hst : partialFns P = true ∧ (∃ bs, bind_all (param_ids ps) vs = .Ok bs) ∧
              ∃ m, finstanceA (asmD noGraph O P (g env ps b vs)) noGraph O P m env ps vs b = .Stuck
          · -- The instance gets stuck: it doesn't fail.
            obtain ⟨-, ⟨bs, hbs⟩, m, hm⟩ := hst
            cases env with
            | Env tys vars =>
            have hf := (stuck_det hO hT fun qa' hqa' =>
              ⟨m, hstuck vs bs hbs tys vars rfl m hm qa' hqa'⟩).1
            simp [hvs, hbs, hqa.2 _ _ hf] at hex
          obtain ⟨m, hm⟩ := ht vs (hopen vs qa hqa hvs) fun hp hb hs => hst ⟨hp, hb, hs⟩
          obtain ⟨tys, vars, bs, rfl, hbs, hd⟩ := hinst vs m true hm
          simp [hvs, hbs, hqa.2 _ _ hd.2] at hex,
    fun env0 p h => by
      obtain ⟨m, hm⟩ := asmD_node_as_inv h
      have := asm_of_td (truth_det hO hT (asmD_pd_as3 hO hT (g (capture env0 p) [] p [])).1
        (asmD_pd_as3 hO hT (g (capture env0 p) [] p [])).2.1 m p _ true hm).1
      rwa [capture_idem] at this,
    fun env0 p h => by
      obtain ⟨m, hm⟩ := asmD_node_as_inv h
      have := asm_false_of_td hT (truth_det hO hT (asmD_pd_as3 hO hT (g (capture env0 p) [] p [])).1
        (asmD_pd_as3 hO hT (g (capture env0 p) [] p [])).2.1 m p _ false hm).1
      rwa [capture_idem] at this⟩

theorem asmD_pd_as (hO : O.Sound) (hT : O.TypingWF P') (d : Depth) :
    (∀ (env : Env) (ps : List Param) (b : Expr) (r : Bool),
        asmD noGraph O P d env ps b = some r → PD O P env (.Forall ps b) r) ∧
      (∀ env p, (asmD noGraph O P d).as env p = some true →
        O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) true) :=
  ⟨(asmD_pd_as3 hO hT d).1, (asmD_pd_as3 hO hT d).2.1⟩


/-- The truth of quantifiers is determined. -/
theorem asmC_pd (hO : O.Sound) (hT : O.TypingWF P') {env : Env} {ps : List Param} {b : Expr} {r : Bool}
    (h : asmC noGraph O P env ps b = some r) : PD O P env (.Forall ps b) r :=
  (asmD_pd_as hO hT _).1 env ps b r h

/-- The assumptions that the evaluator of the proofs goes through are determined to hold. -/
theorem asmC_as (hO : O.Sound) (hT : O.TypingWF P') {env : Env} {p : Expr}
    (h : (asmC noGraph O P).as env p = some true) :
    O.DetC QEquiv.SQ (.assumption_holds P (capture env p) p) true :=
  (asmD_pd_as hO hT _).2 env p h

/-- What `ftruth` says of an expression is what its definitions in the semantics determine: it
holds as `ftruth` says, and fails as it doesn't, and so does its term if it is a proposition. -/
theorem ftruth_det (hO : O.Sound) (hT : O.TypingWF P') {n : Int} {env : Env} {e : Expr} {r : Bool}
    (h : ftruth noGraph O P n env e = .Ok r) :
    TD O P env e r ∧ (propForm e = true → PD O P env e r) :=
  truth_det hO hT (fun _ _ _ _ => asmC_pd hO hT) (fun _ _ => asmC_as hO hT) n e env r h

/-- Where `ftruth` gives an answer, the question whether the expression holds is well-founded,
and a sound oracle answers it as `ftruth` does. -/
theorem ftruth_holds (hO : O.Sound) (hT : O.TypingWF P') {n : Int} {env : Env} {e : Expr} {r : Bool}
    (h : ftruth noGraph O P n env e = .Ok r) :
    O.WFC (.holds P env e) ∧ O.holds P env e = r :=
  ⟨⟨_, (ftruth_det hO hT h).1.1⟩, hT.detC _ _ (ftruth_det hO hT h).1.1⟩

/-- Where `ftruth` gives an answer, the question whether the expression fails is well-founded,
and a sound oracle answers it as the negation of what `ftruth` says. -/
theorem ftruth_fails (hO : O.Sound) (hT : O.TypingWF P') {n : Int} {env : Env} {e : Expr} {r : Bool}
    (h : ftruth noGraph O P n env e = .Ok r) :
    O.WFC (.fails P env e) ∧ O.fails P env e = !r :=
  ⟨⟨_, (ftruth_det hO hT h).1.2⟩, hT.detC _ _ (ftruth_det hO hT h).1.2⟩

/-- Where `ftruth` gives an answer of a proposition, the oracle's `prop-holds` and `prop-fails`
are well-founded on it, and answer as `ftruth` does. -/
theorem ftruth_prop (hO : O.Sound) (hT : O.TypingWF P') {n : Int} {env : Env} {e : Expr} {r : Bool}
    (hp : propForm e = true) (h : ftruth noGraph O P n env e = .Ok r) :
    O.WFC (.prop_holds P env e) ∧ O.prop_holds P env e = r ∧
      O.WFC (.prop_fails P env e) ∧ O.prop_fails P env e = !r :=
  have hd := (ftruth_det hO hT h).2 hp
  ⟨⟨_, hd.1⟩, hT.detC _ _ hd.1, ⟨_, hd.2⟩, hT.detC _ _ hd.2⟩

/-- Where `ftruth` decides an expression, with some fuel, the expression holds in the semantics
exactly where `ftruth` says it does. -/
theorem holds_iff_ftruth (hO : O.Sound) (hT : O.TypingWF P') {env : Env} {e : Expr}
    (hdec : ∃ n r, ftruth noGraph O P n env e = .Ok r) :
    O.holds P env e = true ↔ ∃ n, ftruth noGraph O P n env e = .Ok true := by
  obtain ⟨n, r, h⟩ := hdec
  constructor
  · intro ht
    rw [(ftruth_holds hO hT h).2] at ht
    exact ⟨n, ht ▸ h⟩
  · rintro ⟨m, hm⟩
    exact (ftruth_holds hO hT hm).2

/-- The answers that agree with determination say that the propositions that `ftruth` says hold
hold: guarded evaluation goes through the assumptions that the evaluator of the proofs goes
through. -/
theorem guardOk_consistent (hO : O.Sound) (hT : O.TypingWF P') {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    GuardOk (asmC noGraph O P) O qa P :=
  fun _ _ h => hqa.2 _ _ (asmC_as hO hT h)

/-- The answers of the evaluator of the proofs to the assumptions of propositions say no more
than any answers that agree with determination. -/
theorem ansLe_asmC (hO : O.Sound) (hT : O.TypingWF P') {qa : Question → Bool}
    (hqa : O.ConsistentC qa) : Inox.AnswerMono.AnsLe P (qaOf (asmC noGraph O P)) qa := by
  intro env1 p
  have IH := asmD_pd_as3 (P := P) hO hT (dstar noGraph O P)
  refine ⟨fun h => ?_, fun _ h2 => ?_⟩
  · have ha : (asmC noGraph O P).as (capture env1 p) p = some true := by
      simpa [qaOf] using h
    have := IH.2.1 _ _ ha
    rw [capture_idem] at this
    exact hqa.2 _ _ this
  · have ha : (asmC noGraph O P).as (capture env1 p) p = some false := by
      simpa [qaOf] using h2
    obtain ⟨h1, h2⟩ := IH.2.2 _ _ ha
    rw [capture_idem] at h1 h2
    exact ⟨hqa.2 _ _ h1, hqa.2 _ _ h2⟩

/-- Without a graph, an application that the evaluator of the proofs gets stuck on gets stuck in
guarded evaluation, with any answers that agree with determination. -/
theorem fapply_stuck_guarded_with (hO : O.Sound) (hT : O.TypingWF P') {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {n : Int} {f : Value} {vs : List Value}
    (h : fapplyA (asmC noGraph O P) noGraph O P n f vs = .Stuck) :
    apply_with O qa P true n f vs = .Stuck := by
  rw [feq_apply (fun _ env e => feval_eq_asmC O P (n - 1) env e)] at h
  exact (Inox.AnswerMono.le_apply_of (Int.le_refl n) (fun _ e env =>
    Inox.AnswerMono.eval_mono hO (ansLe_asmC hO hT hqa) (Int.le_refl _) e env) f vs).stuck h

/-- Without a graph, an application that the evaluator of the proofs gets stuck on has no value
in guarded evaluation, whatever the fuel. -/
theorem fapply_stuck_no_apply (hO : O.Sound) (hT : O.TypingWF P') {n : Int} {f : Value}
    {vs : List Value} (h : fapplyA (asmC noGraph O P) noGraph O P n f vs = .Stuck) (m : Int)
    (r : Value) : apply O P true m f vs ≠ .Ok r := by
  intro hm
  have hs := fapply_stuck_guarded_with hO hT hT.consistentC h
  rw [← apply_with_answer'] at hm
  have h1 := (Inox.BridgeWith.apply_mono_all (O := O) (P := P) (qa := O.answer) hO
    (Int.le_max_left m n) f vs).ok hm
  have h2 := (Inox.BridgeWith.apply_mono_all (O := O) (P := P) (qa := O.answer) hO
    (Int.le_max_right m n) f vs).stuck hs
  rw [h1] at h2
  cases h2

/-- Without a graph, a value of the evaluator of the proofs is the value of guarded evaluation,
with any answers that agree with determination. -/
theorem feval_sound_guarded_with (hO : O.Sound) (hT : O.TypingWF P') {qa : Question → Bool} (hqa : O.ConsistentC qa)
    {n : Int} {env : Env} {e : Expr} {v : Value} (h : feval noGraph O P n env e = .Ok v) :
    eval_with O qa P true n env e = .Ok v :=
  feval_sound_with (fun _ => guardOk_consistent hO hT hqa) h

/-- Without a graph, a value of the evaluator of the proofs is the value of guarded evaluation. -/
theorem feval_sound_guarded (hO : O.Sound) (hT : O.TypingWF P') {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : feval noGraph O P n env e = .Ok v) : eval O P true n env e = .Ok v := by
  have := feval_sound_guarded_with hO hT hT.consistentC h
  rwa [eval_with_answer] at this

theorem fapply_sound_guarded_with (hO : O.Sound) (hT : O.TypingWF P') {qa : Question → Bool} (hqa : O.ConsistentC qa)
    {n : Int} {f : Value} {vs : List Value} {v : Value}
    (h : fapplyA (asmC noGraph O P) noGraph O P n f vs = .Ok v) :
    apply_with O qa P true n f vs = .Ok v :=
  fapply_sound_with (fun _ => guardOk_consistent hO hT hqa) h

theorem fapply_sound_guarded (hO : O.Sound) (hT : O.TypingWF P') {n : Int} {f : Value} {vs : List Value} {v : Value}
    (h : fapplyA (asmC noGraph O P) noGraph O P n f vs = .Ok v) :
    apply O P true n f vs = .Ok v := by
  have := fapply_sound_guarded_with hO hT hT.consistentC h
  rwa [apply_with_answer'] at this

end

end Inox.Truth
