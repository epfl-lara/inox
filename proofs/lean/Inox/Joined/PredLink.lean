/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PropQLink
public import Inox.Encoded
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The truth of the calls of linked predicates

A predicate of the input (a function whose body is a proposition) can be linked to a predicate of
the query, or its calls unfolded into its body in the query. `PredLow` lowers the propositions of
the input to those of the query as `plowQ` does, with two kinds of leaves: the leaves `L` whose
truths agree by themselves (Booleans, quantifiers), and the calls of predicates `Lc`, whose truths
agree where the body of the predicate is lowered to an expression of the query whose truth gives
that of the leaf of the query: the body of the linked predicate, at the values of the lowered
arguments, or the unfolded body itself. `PredLow.sound` shows that where a proposition of the input
holds or fails with some fuel, the one of the query does from some fuel on.

An assumption of the input holds where its condition holds with some fuel, which can be more than
the fuel of the assumption, so the fuel alone does not decrease along the calls. The proof reads
the assumptions at the depths of `asmD` (`PredLow.at_depth`), which are well founded, and the
calls by induction on the fuel at each depth (`PredLow.fuel_at`): a call holds or fails as the body
of its predicate does with one fuel less.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

/-- Propositions under assumptions of propositions (`pcondsE`): the bodies of the predicates whose
calls `PredLow` reads. -/
def pchain : Expr → Bool
  | .PropAssume _ b => pchain b
  | e => propForm e

/-- Propositions under assumptions of propositions (`pcondsE`), as `pchain` says, or calls of
functions of no type arguments under them: the forms of the expressions of the query that are
propositions. A call of a predicate holds as the proposition of its body does (`ftruthA`). -/
def qchain : Expr → Bool
  | .PropAssume _ b => qchain b
  | .FunctionInvocation _ [] _ => true
  | e => propForm e

theorem pchain_cases {b : Expr} (h : pchain b = true) :
    propForm b = true ∨ ∃ p c, b = .PropAssume p c ∧ pchain c = true := by
  cases b
  case PropAssume p c => exact .inr ⟨p, c, rfl, h⟩
  all_goals exact .inl h

/-- The truth of a call of the function `f` at the type arguments `tps`, with the assignment `A`:
that of the proposition that it evaluates to. `ptruth` is the one with no type arguments. -/
noncomputable def ctruthA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (n : Int) (f : Id)
    (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) : Result Bool :=
  leafT (fcallA A G O P n f tps tenv vs) fun t penv =>
    if n ≤ 0 then .OutOfFuel else if propForm t then ftruthA A G O P (n - 1) penv t else .Stuck

section Truth
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem ptruth_eq_ctruthA (n : Int) (f : Id) (tenv : List TypeBinding) (vs : List Value) :
    ptruth G O P n f tenv vs = ctruthA (asmC G O P) G O P n f [] tenv vs := rfl

/-- A call holds or fails as the function that it calls does at the values of its arguments. -/
theorem ftruthA_call (n : Int) (env : Env) (f : Id) (tps : List Ty) (args : List Expr) :
    ftruthA A G O P n env (.FunctionInvocation f tps args) =
      match feval_listA A G O P n env args with
      | .Ok vs => ctruthA A G O P n f tps (env_types env) vs
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA]
  cases feval_listA A G O P n env args <;> rfl

theorem fcallA_inv' {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (hc : fcallA A G O Q fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      fevalA A G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf), hG] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

theorem fcallA_fun' {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel)
    (tps : List Ty) (tenv : List TypeBinding) {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    fcallA A G O Q fuel f tps tenv vs =
      fevalA A G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hG]
  simp only [h, hbs]

/-- An assumption of a proposition that holds or fails, with the assignment `A`, assumes a
proposition that `A` says holds, and holds or fails as its body does with the same fuel. -/
theorem ftruthA_propAssume_inv (hO : O.Sound) (hAL : Inox.FLocal.ALocal A) {n : Int} {env : Env}
    {p b : Expr} {r : Bool} (h : ftruthA A G O P n env (.PropAssume p b) = .Ok r) :
    A.as env p = some true ∧ ftruthA A G O P n env b = .Ok r := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl] at h
  cases hv : fevalA A G O P n env (.PropAssume p b) with
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h
  | Ok v =>
    rw [hv] at h
    have hv' := hv
    rw [fevalA] at hv'
    split at hv'
    · next hc =>
      refine ⟨hc, ?_⟩
      cases hf : propForm b
      · rw [ftruthA_leaf _ _ _ _ _ _ hf, hv']; exact h
      · rw [feval_propForm hf] at hv'
        cases hv'
        simp only [leafT] at h
        by_cases hn : n ≤ 0
        · simp only [hn, ↓reduceIte] at h; cases h
        simp only [hn, hf, ↓reduceIte] at h
        rw [Inox.FLocal.ftruth_capture hAL] at h
        exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : n - 1 ≤ n) b _).ok h
    · cases hv'
    · cases hv'

/-- An assumption of a proposition that evaluates to a value assumes a proposition that `A` says
holds, and its body evaluates to that value. -/
theorem fevalA_propAssume_inv {n : Int} {env : Env} {p b : Expr} {v : Value}
    (h : fevalA A G O P n env (.PropAssume p b) = .Ok v) :
    A.as env p = some true ∧ fevalA A G O P n env b = .Ok v := by
  rw [fevalA] at h
  split at h
  · next hc => exact ⟨hc, h⟩
  · cases h
  · cases h

/-- The truth of an expression, read from its value with the same fuel: what holds or fails, holds
or fails so. -/
theorem ftruthA_read (hO : O.Sound) (hAL : Inox.FLocal.ALocal A) {k : Int} {env : Env} {e : Expr}
    {r : Bool} (h : ftruthA A G O P k env e = .Ok r) :
    leafT (fevalA A G O P k env e)
      (fun t penv => if propForm t then ftruthA A G O P k penv t else .Stuck) = .Ok r := by
  cases hf : propForm e
  · rw [ftruthA_leaf _ _ _ _ _ _ hf] at h
    cases hv : fevalA A G O P k env e with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok v =>
      rw [hv] at h
      cases v with
      | BoolV c => simpa [leafT] using h
      | PropV t penv =>
        simp only [leafT] at h ⊢
        by_cases hk : k ≤ 0
        · simp [hk] at h
        · simp only [hk, ↓reduceIte] at h
          by_cases ht : propForm t = true
          · simp only [ht, ↓reduceIte] at h ⊢
            exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : k - 1 ≤ k) t penv).ok h
          · simp [ht] at h
      | _ => simp [leafT] at h
  · rw [feval_propForm hf]
    simp only [leafT, hf, ↓reduceIte]
    rw [Inox.FLocal.ftruth_capture hAL]
    exact h

/-- An expression whose value holds or fails, read with the fuel `k`, holds or fails so with one
fuel more. -/
theorem ftruthA_of_read (hO : O.Sound) {A' : Asm} (hA : A.Le A') {k : Int} (hk : 0 ≤ k) {env : Env}
    {e : Expr} (hf : propForm e = false) {v : Value} {r : Bool}
    (hv : fevalA A G O P k env e = .Ok v)
    (h : leafT (.Ok v) (fun t penv => if propForm t then ftruthA A G O P k penv t else .Stuck) =
      .Ok r) :
    ftruthA A' G O P (k + 1) env e = .Ok r := by
  rw [ftruthA_leaf _ _ _ _ _ _ hf, (feval_mono_allA hO hA (by omega : k ≤ k + 1) e env).ok hv]
  cases v with
  | BoolV c => simpa [leafT] using h
  | PropV t penv =>
    simp only [leafT] at h ⊢
    simp only [show ¬ (k + 1 ≤ 0) by omega, ↓reduceIte, Int.add_sub_cancel]
    by_cases ht : propForm t = true
    · simp only [ht, ↓reduceIte] at h ⊢
      exact (ftruth_mono_allA hO hA (le_refl k) t penv).ok h
    · simp [ht] at h
  | _ => simp [leafT] at h

theorem ftruthA_not_inv {n : Int} {env : Env} {a : Expr} {r : Bool}
    (h : ftruthA A G O P n env (.PropNot a) = .Ok r) : ftruthA A G O P n env a = .Ok (!r) := by
  rw [ftruthA] at h
  split at h
  · rename_i c hc; cases h; simpa using hc
  · cases h
  · cases h

theorem ftruthA_implies_inv {n : Int} {env : Env} {a b : Expr} {r : Bool}
    (h : ftruthA A G O P n env (.PropImplies a b) = .Ok r) :
    ∃ c, ftruthA A G O P n env a = .Ok c ∧ (c = true → ftruthA A G O P n env b = .Ok r) ∧
      (c = false → r = true) := by
  rw [ftruthA] at h
  split at h
  · rename_i c hc
    refine ⟨c, hc, fun hct => ?_, fun hcf => ?_⟩
    · subst hct; simpa using h
    · subst hcf; simp at h; exact h ▸ rfl
  · cases h
  · cases h

theorem ftruthA_equals_inv {n : Int} {env : Env} {a b : Expr} {r : Bool}
    (h : ftruthA A G O P n env (.PropEquals a b) = .Ok r) :
    ∃ c d, ftruthA A G O P n env a = .Ok c ∧ ftruthA A G O P n env b = .Ok d ∧ r = (c == d) := by
  rw [ftruthA] at h
  split at h
  · rename_i c hc
    split at h
    · rename_i d hd; cases h; exact ⟨c, d, hc, hd, rfl⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem ftruthA_if_inv {n : Int} {env : Env} {c a b : Expr} {r : Bool}
    (h : ftruthA A G O P n env (.PropIf c a b) = .Ok r) :
    ∃ t, ftruthA A G O P n env c = .Ok t ∧
      ftruthA A G O P n env (if t then a else b) = .Ok r := by
  rw [ftruthA] at h
  split at h
  · rename_i t ht
    refine ⟨t, ht, ?_⟩
    cases t <;> simpa using h
  · cases h
  · cases h

theorem ftruthA_all_inv {n : Int} {env : Env} {e : Expr} {es : List Expr} {r : Bool}
    (h : ftruth_allA A G O P n env (e :: es) = .Ok r) :
    ∃ c, ftruthA A G O P n env e = .Ok c ∧
      (c = true → ftruth_allA A G O P n env es = .Ok r) ∧ (c = false → r = false) := by
  rw [ftruth_allA] at h
  split at h
  · rename_i c hc
    refine ⟨c, hc, fun hct => ?_, fun hcf => ?_⟩
    · subst hct; simpa using h
    · subst hcf; simp at h; exact h ▸ rfl
  · cases h
  · cases h

theorem ftruthA_any_inv {n : Int} {env : Env} {e : Expr} {es : List Expr} {r : Bool}
    (h : ftruth_anyA A G O P n env (e :: es) = .Ok r) :
    ∃ c, ftruthA A G O P n env e = .Ok c ∧
      (c = false → ftruth_anyA A G O P n env es = .Ok r) ∧ (c = true → r = true) := by
  rw [ftruth_anyA] at h
  split at h
  · rename_i c hc
    refine ⟨c, hc, fun hcf => ?_, fun hct => ?_⟩
    · subst hcf; simpa using h
    · subst hct; simp at h; exact h ▸ rfl
  · cases h
  · cases h

end Truth

/-! ## The lowering with an assignment, up to some fuel -/

section LowA
variable {Gs G : Graph} {O : Oracle} {P Pq : Program} {env env' : Env}
  {L : Expr → Expr → Bool} {Gq : Expr → Bool} {A : Asm} {k : Int}

/-- What `plowQ` at the fuel `n` says of the truths of the propositions with the assignment `A`,
up to the fuel `k`. -/
def LowAt (Gs G : Graph) (O : Oracle) (P Pq : Program) (A : Asm) (k : Int) (env env' : Env)
    (L : Expr → Expr → Bool) (Gq : Expr → Bool) (n : Nat) : Prop :=
  ∀ f e e' r, plowQ L Gq n e e' = true → f ≤ k → ftruthA A Gs O P f env e = .Ok r →
    EvAt (fun m => ftruth G O Pq m env' e') r

theorem lowsAt_of {n : Nat} (hE : LowAt Gs G O P Pq A k env env' L Gq n) :
    ∀ ps ps', plowQs L Gq n ps ps' = true →
      (∀ f r, f ≤ k → ftruth_allA A Gs O P f env ps = .Ok r →
        EvAt (fun m => ftruth_allA (asmC G O Pq) G O Pq m env' ps') r) ∧
      (∀ f r, f ≤ k → ftruth_anyA A Gs O P f env ps = .Ok r →
        EvAt (fun m => ftruth_anyA (asmC G O Pq) G O Pq m env' ps') r)
  | [], [], _ => ⟨fun f r _ h => by
        rw [ftruth_allA] at h; cases h; exact ⟨0, fun m _ => by beta_reduce; rw [ftruth_allA]⟩,
      fun f r _ h => by
        rw [ftruth_anyA] at h; cases h; exact ⟨0, fun m _ => by beta_reduce; rw [ftruth_anyA]⟩⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [plowQs] at h
  | e :: es, e' :: es', h => by
    simp only [plowQs, Bool.and_eq_true] at h
    have ih := lowsAt_of hE es es' h.2
    refine ⟨fun f r hf hr => ?_, fun f r hf hr => ?_⟩
    · obtain ⟨c, hc, hT, hF⟩ := ftruthA_all_inv hr
      have he := hE f e e' c h.1 hf hc
      cases c
      · obtain ⟨N, hN⟩ := he
        beta_reduce at hN
        rw [hF rfl]
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_allA, hN m hm]; rfl⟩
      · obtain ⟨N, hN⟩ := he.both (ih.1 f r hf (hT rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_allA, (hN m hm).1]; simpa using (hN m hm).2⟩
    · obtain ⟨c, hc, hF, hT⟩ := ftruthA_any_inv hr
      have he := hE f e e' c h.1 hf hc
      cases c
      · obtain ⟨N, hN⟩ := he.both (ih.2 f r hf (hF rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_anyA, (hN m hm).1]; simpa using (hN m hm).2⟩
      · obtain ⟨N, hN⟩ := he
        beta_reduce at hN
        rw [hT rfl]
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_anyA, hN m hm]; rfl⟩

/-- `plowQ_sound` with an assignment `A` of the input, up to the fuel `k`: where a proposition
of the input holds or fails with the fuel `k` or less, the one of the query does from some fuel on,
given that the leaves do, with that fuel, that the conditions that `Gq` accepts hold, and that the
conditions of assumptions of the input that `A` says hold are lowered to ones that hold. -/
theorem plowQ_soundA (hO : O.Sound) (hAL : Inox.FLocal.ALocal A)
    (hL : ∀ f e e' r, L e e' = true → f ≤ k → ftruthA A Gs O P f env e = .Ok r →
      EvAt (fun m => ftruth G O Pq m env' e') r)
    (hG : ∀ p', Gq p' = true → EvAt (fun m => ftruth G O Pq m env' p') true)
    (hAs : ∀ n p p', plowQ L Gq n p p' = true → A.as env p = some true →
      EvAt (fun m => ftruth G O Pq m env' p') true) :
    ∀ n, LowAt Gs G O P Pq A k env env' L Gq n := by
  intro n
  induction n with
  | zero => intro f e e' r h; simp [plowQ] at h
  | succ n ih =>
    have ihs := lowsAt_of ih
    intro f e e' r hp hf hr
    unfold plowQ at hp
    simp only [Bool.or_eq_true] at hp
    rcases hp with ((hl | hc) | hd) | ha
    · exact hL f e e' r hl hf hr
    · split at hc
      · -- a negation
        rename_i a a'
        obtain ⟨N, hN⟩ := ih f a a' _ hc hf (ftruthA_not_inv hr)
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from hN m hm]; simp⟩
      · -- a conjunction
        rename_i ps ps'
        rw [ftruthA] at hr
        obtain ⟨N, hN⟩ := (ihs ps ps' hc).1 f r hf hr
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · -- a disjunction
        rename_i ps ps'
        rw [ftruthA] at hr
        obtain ⟨N, hN⟩ := (ihs ps ps' hc).2 f r hf hr
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · -- an implication
        rename_i a b a' b'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨c, hca, hT, hF⟩ := ftruthA_implies_inv hr
        cases c
        · obtain ⟨N, hN⟩ := ih f a a' _ hc.1 hf hca
          rw [hF rfl]
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from hN m hm]; simp⟩
        · obtain ⟨N, hN⟩ := (ih f a a' _ hc.1 hf hca).both (ih f b b' _ hc.2 hf (hT rfl))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
      · -- an equivalence
        rename_i a b a' b'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨c, d, hca, hcb, rfl⟩ := ftruthA_equals_inv hr
        obtain ⟨N, hN⟩ := (ih f a a' _ hc.1 hf hca).both (ih f b b' _ hc.2 hf hcb)
        exact ⟨N, fun m hm => by
          beta_reduce
          rw [ftruthA, show ftruth G O Pq m env' a' = _ from (hN m hm).1,
            show ftruth G O Pq m env' b' = _ from (hN m hm).2]⟩
      · -- a conditional
        rename_i c a b c' a' b'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨t, hct, hbr⟩ := ftruthA_if_inv hr
        cases t
        · obtain ⟨N, hN⟩ := (ih f c c' _ hc.1.1 hf hct).both
            (ih f b b' _ hc.2 hf (by simpa using hbr))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' c' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
        · obtain ⟨N, hN⟩ := (ih f c c' _ hc.1.1 hf hct).both
            (ih f a a' _ hc.1.2 hf (by simpa using hbr))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' c' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
      · -- an assumption lowered to an assumption
        rename_i p b p' b'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        obtain ⟨has, hb⟩ := ftruthA_propAssume_inv hO hAL hr
        have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
          hc.1.elim (fun h => hAs n p p' h has) (hG p')
        obtain ⟨Np, hNp⟩ := hpq
        obtain ⟨N, hN⟩ := ih f b b' r hc.2 hf hb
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
        exact ih f b e' r hd hf (ftruthA_propAssume_inv hO hAL hr).2
      · cases hd
    · -- an assumption of the query whose condition holds
      split at ha
      · rename_i p' b'
        simp only [Bool.and_eq_true] at ha
        obtain ⟨Np, hNp⟩ := hG p' ha.1
        obtain ⟨N, hN⟩ := ih f e b' r ha.2 hf hr
        refine ⟨max N 0 + 1, fun m hm => ?_⟩
        have hm' : m = (m - 1) + 1 := by omega
        beta_reduce
        rw [hm']
        exact ftruth_propAssume_intro hO (by omega) ⟨Np, hNp Np (le_refl _)⟩
          (hN _ (by omega))
      · cases ha

/-- What `plowQ` accepts of an assumption of the input: a leaf, an assumption of the query whose
condition is lowered from its own or holds, its body, or an assumption of the query whose condition
holds. -/
theorem plowQ_assume_inv {n : Nat} {p c e' : Expr} (h : plowQ L Gq (n + 1) (.PropAssume p c) e' = true) :
    L (.PropAssume p c) e' = true ∨
      (∃ p' c', e' = .PropAssume p' c' ∧ (plowQ L Gq n p p' = true ∨ Gq p' = true) ∧
        plowQ L Gq n c c' = true) ∨
      plowQ L Gq n c e' = true ∨
      (∃ p' c', e' = .PropAssume p' c' ∧ Gq p' = true ∧
        plowQ L Gq n (.PropAssume p c) c' = true) := by
  unfold plowQ at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((hl | hc) | hd) | ha
  · exact .inl hl
  · cases e' with
    | PropAssume p' c' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      exact .inr (.inl ⟨p', c', rfl, hc.1, hc.2⟩)
    | _ => simp at hc
  · exact .inr (.inr (.inl hd))
  · cases e' with
    | PropAssume p' c' =>
      simp only [Bool.and_eq_true] at ha
      exact .inr (.inr (.inr ⟨p', c', rfl, ha.1, ha.2⟩))
    | _ => simp at ha

end LowA

/-! ## Predicate calls -/

/-- The lowering of the propositions of the input to those of the query, in contexts of type `C`
that relate the environments of the input and of the query (`Inv`): leaves whose truths agree by
themselves (`L`), calls of predicates (`Lc`), and conditions of assumptions of the query that hold
(`Gq`). -/
structure PredLow (C : Type) where
  Inv : C → Env → Env → Prop
  L : C → Expr → Expr → Bool
  Lc : C → Expr → Expr → Bool
  Gq : C → Expr → Bool

namespace PredLow
variable {C : Type} (K : PredLow C)

/-- The leaves of the lowering in the context `γ`. -/
def leaf (γ : C) (e e' : Expr) : Bool := K.L γ e e' || K.Lc γ e e'

/-- The lowering in the context `γ`, with the fuel `n` of `plowQ`. -/
def low (γ : C) (n : Nat) (e e' : Expr) : Bool := plowQ (K.leaf γ) (K.Gq γ) n e e'

/-- What makes the lowering sound. The leaves of `L` hold or fail as the propositions of the input
do, and the conditions of `Gq` hold, in the environments that the context relates. A call of a
predicate that `Lc` accepts calls a function `f` of the input whose body `b` is a proposition
under assumptions, and at the values `vs` of its arguments, `b` is lowered in a context `γb` to an
expression `b''` of the query whose truth, in the environment `env''` that `γb` relates to the
environments of the body, gives that of the lowered call: the body of the linked predicate, where
`env''` binds its parameters to the lowered values (`call_of_body`), or the call unfolded into its
body in the query, where `env''` is the environment of the call. -/
structure Ok (Gs G : Graph) (O : Oracle) (P Pq : Program) : Prop where
  leafOk : ∀ γ env env', K.Inv γ env env' → ∀ e e', K.L γ e e' = true → ∀ f r,
    ftruth Gs O P f env e = .Ok r → EvAt (fun m => ftruth G O Pq m env' e') r
  condOk : ∀ γ env env', K.Inv γ env env' → ∀ p', K.Gq γ p' = true →
    EvAt (fun m => ftruth G O Pq m env' p') true
  callOk : ∀ γ env env', K.Inv γ env env' → ∀ e e', K.Lc γ e e' = true →
    ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
      ∃ tparams params b, FunIn f tparams params b P ∧ pchain b = true ∧
      ∀ fuel vs, feval_list Gs O P fuel env args = .Ok vs →
        ∃ γb N b'' env'', (∀ tys bs, bind_all params vs = .Ok bs → K.Inv γb (.Env tys bs) env'') ∧
          K.low γb N b b'' = true ∧
          ∀ r, EvAt (fun m => ftruth G O Pq m env'' b'') r →
            EvAt (fun m => ftruth G O Pq m env' e') r

/-- The lowering is sound with the assignment `A`, up to the fuel `k`. -/
def At (Gs G : Graph) (O : Oracle) (P Pq : Program) (A : Asm) (k : Int) : Prop :=
  ∀ γ env env', K.Inv γ env env' → ∀ n e e' f r, K.low γ n e e' = true → f ≤ k →
    ftruthA A Gs O P f env e = .Ok r → EvAt (fun m => ftruth G O Pq m env' e') r

/-- The conditions of the assumptions of the input that `A` says hold are lowered to ones that
hold. -/
def AsOk (_Gs G : Graph) (O : Oracle) (_P Pq : Program) (A : Asm) : Prop :=
  ∀ γ env env', K.Inv γ env env' → ∀ n p p', K.low γ n p p' = true → A.as env p = some true →
    EvAt (fun m => ftruth G O Pq m env' p') true

variable {K} {Gs G : Graph} {O : Oracle} {P Pq : Program}

/-- The body of a predicate, a proposition under assumptions, whose value holds or fails when read
with the fuel `k`, is lowered to an expression of the query that holds or fails so from some fuel
on, where the lowering is sound up to the fuel `k`. -/
theorem body_sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A)
    {k : Int} (hk : 0 ≤ k) (ih : K.At Gs G O P Pq A k) {γ : C} {env env' : Env}
    (hI : K.Inv γ env env') :
    ∀ (n : Nat) {b b'' : Expr}, K.low γ n b b'' = true → pchain b = true → ∀ {v : Value} {r : Bool},
      fevalA A Gs O P k env b = .Ok v →
      leafT (.Ok v) (fun t penv => if propForm t then ftruthA A Gs O P k penv t else .Stuck) =
        .Ok r →
      EvAt (fun m => ftruth G O Pq m env' b'') r := by
  intro n
  induction n with
  | zero => intro b b'' h; simp [low, plowQ] at h
  | succ n ihn =>
    intro b b'' hlow hch v r hv hr
    rcases pchain_cases hch with hpf | ⟨p, c, rfl, hcc⟩
    · rw [feval_propForm hpf] at hv
      cases hv
      simp only [leafT, hpf, ↓reduceIte] at hr
      rw [Inox.FLocal.ftruth_capture hAL] at hr
      exact ih γ env env' hI (n + 1) b b'' k r hlow (le_refl k) hr
    · obtain ⟨has, hvc⟩ := fevalA_propAssume_inv hv
      rcases plowQ_assume_inv hlow with hl | ⟨p', c', rfl, hpp, hc⟩ | hd | ⟨p', c', rfl, hg, ha⟩
      · -- a leaf: not a call, so one whose truth agrees
        simp only [leaf, Bool.or_eq_true] at hl
        rcases hl with hl | hl
        · exact hK.leafOk γ env env' hI _ _ hl (k + 1) r
            (ftruthA_of_read hO hAle hk rfl hv hr)
        · obtain ⟨_, _, _, he, _⟩ := hK.callOk γ env env' hI _ _ hl
          cases he
      · -- an assumption lowered to an assumption
        have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
          hpp.elim (fun h => hAs γ env env' hI n p p' h has) (hK.condOk γ env env' hI p')
        obtain ⟨Np, hNp⟩ := hpq
        obtain ⟨N, hN⟩ := ihn hc hcc hvc hr
        refine ⟨max N 0 + 1, fun m hm => ?_⟩
        have hm' : m = (m - 1) + 1 := by omega
        beta_reduce
        rw [hm']
        exact ftruth_propAssume_intro hO (by omega) ⟨Np, hNp Np (le_refl _)⟩ (hN _ (by omega))
      · -- the body of the assumption
        exact ihn hd hcc hvc hr
      · -- an assumption of the query whose condition holds
        obtain ⟨Np, hNp⟩ := hK.condOk γ env env' hI p' hg
        obtain ⟨N, hN⟩ := ihn ha hch hv hr
        refine ⟨max N 0 + 1, fun m hm => ?_⟩
        have hm' : m = (m - 1) + 1 := by omega
        beta_reduce
        rw [hm']
        exact ftruth_propAssume_intro hO (by omega) ⟨Np, hNp Np (le_refl _)⟩ (hN _ (by omega))

/-- A call of a function whose body is a proposition under assumptions holds or fails as its body,
read with one fuel less, does. -/
theorem ctruthA_body {A : Asm} {f : Id} {tparams params : List Id} {b : Expr} (hGf : Gs f = none)
    (hFI : FunIn f tparams params b P) {n : Int} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {r : Bool} (h : ctruthA A Gs O P n f tps tenv vs = .Ok r) :
    0 < n ∧ ∃ bs v, bind_all params vs = .Ok bs ∧
      fevalA A Gs O P (n - 1) (.Env (bind_types tparams tps tenv) bs) b = .Ok v ∧
      leafT (.Ok v)
        (fun t penv => if propForm t then ftruthA A Gs O P (n - 1) penv t else .Stuck) = .Ok r := by
  unfold ctruthA at h
  cases hcv : fcallA A Gs O P n f tps tenv vs with
  | Stuck => rw [hcv] at h; cases h
  | OutOfFuel => rw [hcv] at h; cases h
  | Ok v =>
    rw [hcv] at h
    obtain ⟨hpos, bs, hbs, hbody⟩ := fcallA_inv' hGf hFI hcv
    refine ⟨hpos, bs, v, hbs, hbody, ?_⟩
    simpa only [show ¬ n ≤ 0 by omega, ↓reduceIte] using h

/-- The calls of predicates that `Lc` accepts are sound with the assignment `A` up to the fuel `k`,
where the lowering is sound up to the fuel `k - 1`. -/
theorem call_at (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A)
    {k : Int} (ih : 0 < k → K.At Gs G O P Pq A (k - 1)) :
    ∀ γ env env', K.Inv γ env env' → ∀ e e', K.Lc γ e e' = true → ∀ f r, f ≤ k →
      ftruthA A Gs O P f env e = .Ok r → EvAt (fun m => ftruth G O Pq m env' e') r := by
  intro γ env env' hI e e' hc f r hf hr
  obtain ⟨fn, tps, args, rfl, hGf, tparams, params, b, hFI, hch, hargs⟩ :=
    hK.callOk γ env env' hI e e' hc
  rw [ftruthA_call] at hr
  split at hr
  · next vs hvs =>
    have hvs' : feval_list Gs O P f env args = .Ok vs :=
      (le_list (fun a _ => feval_mono_allA hO hAle (le_refl f) a env)).ok hvs
    obtain ⟨γb, N, b'', env'', hInv, hlow, hwrap⟩ := hargs f vs hvs'
    apply hwrap
    obtain ⟨hpos, bs, v, hbs, hbody, hread⟩ := ctruthA_body hGf hFI hr
    have ihk : K.At Gs G O P Pq A (f - 1) := fun γ' e1 e2 hI' n x y f' r' hl hf' hx =>
      ih (by omega) γ' e1 e2 hI' n x y f' r' hl (by omega) hx
    exact body_sound hO hK hAle hAL hAs (by omega) ihk (hInv _ bs hbs) N hlow hch hbody hread
  · cases hr
  · cases hr

/-- The lowering is sound with the assignment `A` at each fuel, where the conditions of the
assumptions that `A` says hold are lowered to ones that hold: by induction on the fuel. -/
theorem fuel_at (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A) :
    ∀ k : Nat, K.At Gs G O P Pq A k := by
  have step : ∀ k : Int, (0 < k → K.At Gs G O P Pq A (k - 1)) → K.At Gs G O P Pq A k := by
    intro k ih γ env env' hI n e e' f r hl hf hr
    exact plowQ_soundA hO hAL
      (fun f e e' r hl hf hr => by
        simp only [leaf, Bool.or_eq_true] at hl
        rcases hl with hl | hl
        · exact hK.leafOk γ env env' hI e e' hl f r
            ((ftruth_mono_allA hO hAle (le_refl f) e env).ok hr)
        · exact call_at hO hK hAle hAL hAs ih γ env env' hI e e' hl f r hf hr)
      (hK.condOk γ env env' hI) (hAs γ env env' hI) n f e e' r hl hf hr
  intro k
  induction k with
  | zero => exact step 0 (fun h => absurd h (by omega))
  | succ k ih =>
    exact step _ (fun _ => by
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this]; exact ih)

theorem asOk_zero : K.AsOk Gs G O P Pq (asmD Gs O P .zero) := by
  intro γ env env' _ n p p' _ h
  simp [asmD] at h

theorem asOk_node {g : Env → List Param → Expr → List Value → Depth}
    (ih : ∀ a b c d, ∀ k : Nat, K.At Gs G O P Pq (asmD Gs O P (g a b c d)) k) :
    K.AsOk Gs G O P Pq (asmD Gs O P (.node g)) := by
  intro γ env env' hI n p p' hl h
  obtain ⟨m, hm⟩ := asmD_node_as_inv h
  rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
  exact ih _ _ _ _ m.toNat γ env env' hI n p p' m true hl (Int.self_le_toNat m) hm

/-- The lowering is sound at each depth of the assignments of the input, by induction on the
depth, and at each fuel. -/
theorem at_depth (hO : O.Sound) (hK : K.Ok Gs G O P Pq) :
    ∀ d : Depth, ∀ k : Nat, K.At Gs G O P Pq (asmD Gs O P d) k := by
  intro d
  induction d with
  | zero => exact fuel_at hO hK (asmD_le_asmC hO _) (Inox.FLocal.asmD_local _) asOk_zero
  | node g ih =>
    exact fuel_at hO hK (asmD_le_asmC hO _) (Inox.FLocal.asmD_local _) (asOk_node ih)

theorem asOk_asmC (hO : O.Sound) (hK : K.Ok Gs G O P Pq) : K.AsOk Gs G O P Pq (asmC Gs O P) := by
  show K.AsOk Gs G O P Pq (asmD Gs O P (dstar Gs O P))
  unfold dstar
  exact asOk_node (fun _ _ _ _ k => at_depth hO hK _ k)

/-- The lowering of propositions with calls of predicates is sound: where a proposition of the
input holds or fails with some fuel, the one of the query that it is lowered to does from some fuel
on. -/
theorem sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {γ : C} {env env' : Env}
    (hI : K.Inv γ env env') {n : Nat} {e e' : Expr} (hl : K.low γ n e e' = true) {f : Int}
    {r : Bool} (h : ftruth Gs O P f env e = .Ok r) :
    EvAt (fun m => ftruth G O Pq m env' e') r :=
  at_depth hO hK (dstar Gs O P) f.toNat γ env env' hI n e e' f r hl (Int.self_le_toNat f) h

/-- The leaf of `plowQ` for the calls of predicates: a call that `Lc` accepts holds or fails as
the call of the input does. -/
theorem call_leaf (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {γ : C} {env env' : Env}
    (hI : K.Inv γ env env') {e e' : Expr} (hl : K.Lc γ e e' = true) {f : Int} {r : Bool}
    (h : ftruth Gs O P f env e = .Ok r) : EvAt (fun m => ftruth G O Pq m env' e') r :=
  sound hO hK hI (n := 1) (by unfold low plowQ; simp [leaf, hl]) h

/-- A call of a predicate of the input, at any values, holds or fails as the expression of the
query that its body is lowered to does, in an environment that the context relates to those of the
body: the truths of the calls of linked predicates agree, whatever the values of their arguments
are lowered from (such as the refinements of the values of the input). -/
theorem ctruth_sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {f : Id} {tparams params : List Id}
    {b : Expr} (hGf : Gs f = none) (hFI : FunIn f tparams params b P) (hch : pchain b = true)
    {vs : List Value} {γb : C} {N : Nat} {b'' : Expr} {env'' : Env}
    (hInv : ∀ tys bs, bind_all params vs = .Ok bs → K.Inv γb (.Env tys bs) env'')
    (hlow : K.low γb N b b'' = true) {n : Int} {tps : List Ty} {tenv : List TypeBinding}
    {r : Bool} (h : ctruthA (asmC Gs O P) Gs O P n f tps tenv vs = .Ok r) :
    EvAt (fun m => ftruth G O Pq m env'' b'') r := by
  obtain ⟨hpos, bs, v, hbs, hbody, hread⟩ := ctruthA_body hGf hFI h
  have ihk : K.At Gs G O P Pq (asmC Gs O P) (n - 1) := fun γ' e1 e2 hI' n' x y f' r' hl hf' hx =>
    at_depth hO hK (dstar Gs O P) (n - 1).toNat γ' e1 e2 hI' n' x y f' r' hl (by omega) hx
  exact body_sound hO hK (Asm.Le.refl _) Inox.FLocal.asmC_local (asOk_asmC hO hK) (by omega) ihk
    (hInv _ bs hbs) N hlow hch hbody hread

end PredLow

/-! ## The calls of the query -/

section Query
variable {G : Graph} {O : Oracle} {Pq : Program}

/-- A call of a function of the query holds or fails as its body does, from some fuel on. -/
theorem ctruth_of_body (hO : O.Sound) {g : Id} {tparams params : List Id} {b : Expr}
    (hG : G g = none) (hFI : FunIn g tparams params b Pq) {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {bs : List Binding} (hbs : bind_all params vs = .Ok bs) {r : Bool}
    (h : EvAt (fun m => ftruth G O Pq m (.Env (bind_types tparams tps tenv) bs) b) r) :
    EvAt (fun m => ctruthA (asmC G O Pq) G O Pq m g tps tenv vs) r := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 0 + 1, fun m hm => ?_⟩
  beta_reduce
  unfold ctruthA
  rw [fcallA_fun' hG hFI (by omega) tps tenv hbs]
  have hr := ftruthA_read hO Inox.FLocal.asmC_local (hN (m - 1) (by omega))
  simpa only [show ¬ m ≤ 0 by omega, ↓reduceIte] using hr

/-- A call of a function of the query, at arguments that evaluate to the values `vs` from some
fuel on, holds or fails as its body does at these values, from some fuel on. -/
theorem call_of_body (hO : O.Sound) {g : Id} {tparams params : List Id} {b : Expr}
    (hG : G g = none) (hFI : FunIn g tparams params b Pq) {tps : List Ty} {env' : Env}
    {args : List Expr} {vs : List Value}
    (hargs : ∃ N : Int, ∀ m, N ≤ m → feval_list G O Pq m env' args = .Ok vs) {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) {r : Bool}
    (h : EvAt (fun m =>
      ftruth G O Pq m (.Env (bind_types tparams tps (env_types env')) bs) b) r) :
    EvAt (fun m => ftruth G O Pq m env' (.FunctionInvocation g tps args)) r := by
  obtain ⟨N1, h1⟩ := hargs
  obtain ⟨N2, h2⟩ := ctruth_of_body hO hG hFI hbs h
  refine ⟨max N1 N2, fun m hm => ?_⟩
  beta_reduce
  rw [ftruthA_call, h1 m (le_trans (le_max_left _ _) hm)]
  exact h2 m (le_trans (le_max_right _ _) hm)

end Query

end Inox.Joined
