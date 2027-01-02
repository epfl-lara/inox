/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.HigherOrder
import all Inox.Semantics

@[expose] public section


/-!
# Propositions that hold alike for all oracles

The result of an invariant may be a proposition, as that of a quantifier. Whether it holds is asked
of the oracle, whose answer only follows from its definition where the propositions that it asks for
in turn are simpler. The code of an expression bounds how deep its propositions nest (`propE`): the
body of a proposition may only call functions whose propositions nest less deep, so that no function
calls itself from inside its propositions.

A proposition of such code, whose quantifiers range over values that have their types for all oracles
or for none, holds for all oracles or for none, and fails alike, whatever the types that its variables
have (`node_both`). So do the invariants with such results (`invDet_props`), so that these sorts
can be quantified over in turn.

Limits: the types of quantified variables have no type parameters, as an instance of a sort may be
given types with refinements there, and propositions don't compare functions or sets by extension.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.Joined
open Inox.Equivalent (RR scalar)
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## How deep the propositions of an expression nest -/

section
variable (Q : Ty → Bool) (S B : Id → Bool) (L : Id → Option Nat) (K : Id → Bool)

mutual
/-- The results of the expression are Booleans, or propositions that nest at most `k` deep, whose
code only assumes no proposition and calls functions of `S`. Quantifiers range over types of `Q`. The
functions of `B` have Boolean results, and the propositions of the others nest as deep as `L` says. -/
def propE : Expr → Nat → Bool
  | .Forall ps b, k => match k with
    | 0 => false
    | j + 1 => (param_types ps).all Q && hoE true S K b && propE b j
  | .PropAnd es, k | .PropOr es, k => match k with
    | 0 => false
    | j + 1 => hoEs true S K es && propEs es j
  | .PropNot a, k => match k with
    | 0 => false
    | j + 1 => hoE true S K a && propE a j
  | .PropImplies a b, k | .PropEquals a b, k => match k with
    | 0 => false
    | j + 1 => hoE true S K a && propE a j && (hoE true S K b && propE b j)
  | .PropIf a b c, k => match k with
    | 0 => false
    | j + 1 => hoE true S K a && propE a j && (hoE true S K b && propE b j) && (hoE true S K c && propE c j)
  | .Let _ _ b, k | .Assume _ b, k => propE b k
  | .IfExpr _ a b, k => propE a k && propE b k
  | .FunctionInvocation f _ _, k => B f || (match L f with | some j => decide (j ≤ k) | none => false)
  | e, _ => boolE B e
def propEs : List Expr → Nat → Bool
  | [], _ => true
  | e :: es, k => propE e k && propEs es k
end

/-- The expression is a proposition of `propE`. -/
def isProp : Expr → Bool
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropNot _ | .PropImplies _ _ | .PropEquals _ _
  | .PropIf _ _ _ => true
  | _ => false

/-- The propositions of the functions nest as deep as `L` says. -/
def Props (P : Program) : Prop := ∀ f g xs ps pt r b k, L f = some k →
  lookup_fun (funs P) f = .Ok (.FunDef g xs ps pt r b) → propE Q S B L K b k = true

/-- A Boolean, or a proposition that nests at most `k` deep. -/
def PropR (k : Nat) (r : Value) : Prop :=
  (∃ b, r = .BoolV b) ∨ ∃ p env, r = .PropV p env ∧ isProp p = true ∧ propE Q S B L K p k = true
end

section
variable {Q : Ty → Bool} {S B : Id → Bool} {L : Id → Option Nat} {K : Id → Bool}

mutual
theorem propE_mono : ∀ {e : Expr} {k k' : Nat}, k ≤ k' → propE Q S B L K e k = true →
    propE Q S B L K e k' = true := by
  intro e k k' hk h
  cases e
  case Let x a b | Assume a b => simp only [propE] at h ⊢; exact propE_mono hk h
  case IfExpr a b c =>
    simp only [propE, Bool.and_eq_true] at h ⊢; exact ⟨propE_mono hk h.1, propE_mono hk h.2⟩
  case FunctionInvocation f _ _ =>
    simp only [propE, Bool.or_eq_true] at h ⊢
    refine h.imp id fun h => ?_
    split at h
    · simp only [decide_eq_true_eq] at h ⊢; omega
    · cases h
  case Forall ps b =>
    cases k <;> cases k' <;> simp only [propE, Bool.false_eq_true, Bool.and_eq_true] at h ⊢
    · omega
    · exact ⟨h.1, propE_mono (by omega) h.2⟩
  case PropAnd es | PropOr es =>
    cases k <;> cases k' <;> simp only [propE, Bool.false_eq_true, Bool.and_eq_true] at h ⊢
    · omega
    · exact ⟨h.1, propEs_mono (by omega) h.2⟩
  case PropNot a =>
    cases k <;> cases k' <;> simp only [propE, Bool.false_eq_true, Bool.and_eq_true] at h ⊢
    · omega
    · exact ⟨h.1, propE_mono (by omega) h.2⟩
  case PropImplies a b | PropEquals a b =>
    cases k <;> cases k' <;> simp only [propE, Bool.false_eq_true, Bool.and_eq_true] at h ⊢
    · omega
    · exact ⟨⟨h.1.1, propE_mono (by omega) h.1.2⟩, h.2.1, propE_mono (by omega) h.2.2⟩
  case PropIf a b c =>
    cases k <;> cases k' <;> simp only [propE, Bool.false_eq_true, Bool.and_eq_true] at h ⊢
    · omega
    · exact ⟨⟨⟨h.1.1.1, propE_mono (by omega) h.1.1.2⟩, h.1.2.1, propE_mono (by omega) h.1.2.2⟩,
        h.2.1, propE_mono (by omega) h.2.2⟩
  all_goals simpa only [propE] using h
theorem propEs_mono : ∀ {es : List Expr} {k k' : Nat}, k ≤ k' → propEs Q S B L K es k = true →
    propEs Q S B L K es k' = true
  | [], _, _, _, _ => by simp only [propEs]
  | e :: es, _, _, hk, h => by
    simp only [propEs, Bool.and_eq_true] at h ⊢; exact ⟨propE_mono hk h.1, propEs_mono hk h.2⟩
end

theorem propEs_mem {k : Nat} : ∀ {es : List Expr}, propEs Q S B L K es k = true →
    ∀ e ∈ es, propE Q S B L K e k = true
  | [], _, _, m => by cases m
  | _ :: _, h, e, m => by
    simp only [propEs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact propEs_mem h.2 e m

theorem PropR.mono {k k' : Nat} (hk : k ≤ k') {r : Value} : PropR Q S B L K k r → PropR Q S B L K k' r :=
  Or.imp id fun ⟨p, env, h1, h2, h3⟩ => ⟨p, env, h1, h2, propE_mono hk h3⟩

/-! ## The results of evaluation -/

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int} {t : List TypeBinding}
  (hB : Bools P B) (hL : Props Q S B L K P)
include hB hL

theorem call_props (hpred : 0 < n → ∀ e k env r, propE Q S B L K e k = true →
      eval_with O qa P true (n - 1) env e = .Ok r → PropR Q S B L K k r) {f : Id} {k : Nat}
    (hf : B f = true ∨ ∃ j, L f = some j ∧ j ≤ k) {tps : List Ty} {vs : List Value} {r : Value}
    (h : call_with O qa P true n f tps t vs = .Ok r) : PropR Q S B L K k r := by
  rcases hf with hf | ⟨j, hf, hj⟩
  · exact .inl (call_boolean hB (fun _ e env r he h => eval_boolean hB he h) hf h)
  rw [call_with] at h
  split at h
  · cases h
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only at h
  split at h
  · next d hl =>
    obtain ⟨g, xs, ps, pt, u, b⟩ := d
    dsimp only at h
    split at h
    · exact (hpred (by omega) b _ _ r (hL f g xs ps pt u b j hf hl) h).mono hj
    all_goals cases h
  all_goals cases h

theorem eval_props_step (hpred : 0 < n → ∀ e k env r, propE Q S B L K e k = true →
      eval_with O qa P true (n - 1) env e = .Ok r → PropR Q S B L K k r) : ∀ (e : Expr) (k : Nat)
    (env : Env) (r : Value), propE Q S B L K e k = true → eval_with O qa P true n env e = .Ok r →
      PropR Q S B L K k r := by
  intro e k env r hb h
  have node : isProp e = true → eval_with O qa P true n env e = .Ok (.PropV e (capture env e)) →
      PropR Q S B L K k r := fun h1 h2 => by
    rw [h2] at h; cases h; exact .inr ⟨_, _, rfl, h1, hb⟩
  cases e
  case Let x a b | Assume a b =>
    simp only [propE] at hb
    rw [eval_with] at h
    repeat' split at h
    all_goals first | (cases h) | exact eval_props_step hpred b k _ r hb h
  case IfExpr c a b =>
    simp only [propE, Bool.and_eq_true] at hb
    rw [eval_with] at h
    repeat' split at h
    all_goals first
      | (cases h)
      | exact eval_props_step hpred a k _ r hb.1 ‹_›
      | exact eval_props_step hpred b k _ r hb.2 ‹_›
  case FunctionInvocation f tps es =>
    simp only [propE, Bool.or_eq_true] at hb
    rw [eval_with] at h
    split at h
    · refine call_props hB hL hpred (hb.imp id fun hb => ?_) h
      split at hb
      · exact ⟨_, ‹_›, by simpa using hb⟩
      · cases hb
    all_goals cases h
  case Forall | PropAnd | PropOr | PropNot | PropImplies | PropEquals | PropIf =>
    exact node rfl (by rw [eval_with])
  all_goals exact .inl (eval_boolean hB (by simpa only [propE] using hb) h)
termination_by e => sizeOf e

theorem eval_props_k : ∀ (m : Nat) (n : Int), n.toNat ≤ m → ∀ (e : Expr) (k : Nat) (env : Env)
    (r : Value), propE Q S B L K e k = true → eval_with O qa P true n env e = .Ok r → PropR Q S B L K k r
  | 0, _, hk => eval_props_step hB hL fun hn => absurd hk (by omega)
  | m + 1, n, hk => eval_props_step hB hL fun _ => eval_props_k m (n - 1) (by omega)

/-- The propositions that the expression builds nest as its code does. -/
theorem eval_props {e : Expr} {k : Nat} {env : Env} {r : Value} (he : propE Q S B L K e k = true)
    (h : eval_with O qa P true n env e = .Ok r) : PropR Q S B L K k r :=
  eval_props_k hB hL _ n (Nat.le_refl _) e k env r he h

end
end

/-! ## Values without functions -/

section
variable {R : Value → Value → Prop}

theorem rvs_self : ∀ {xs : List Value}, (∀ x ∈ xs, R x x) → RVs R xs xs
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (rvs_self fun x m => h x (.tail _ m))

theorem rbs_self : ∀ {xs : List BagEntry}, (∀ x n, BagEntry.BagEntry x n ∈ xs → R x x) → RBs R xs xs
  | [], _ => .nil
  | .BagEntry _ _ :: _, h => .cons (h _ _ (.head _)) (rbs_self fun x n m => h x n (.tail _ m))

theorem rms_self : ∀ {xs : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ xs → R x x) →
    (∀ x v, MapEntry.MapEntry x v ∈ xs → R v v) → RMs R xs xs
  | [], _, _ => .nil
  | .MapEntry _ _ :: _, h, h' => .cons (h _ _ (.head _)) (h' _ _ (.head _))
      (rms_self (fun x n m => h x n (.tail _ m)) fun x n m => h' x n (.tail _ m))

theorem renv_self : ∀ {vs : List Binding}, (∀ x v, Binding.Binding x v ∈ vs → R v v) → REnv R vs vs
  | [], _ => .nil
  | .Binding _ _ :: _, h => .cons (h _ _ (.head _)) (renv_self fun x n m => h x n (.tail _ m))

end

/-- A value without functions is related to itself. -/
theorem NoFn.vr {H : Expr → Prop} {v : Value} (h : NoFn v) : VR H v v := by
  induction h with
  | scalar h => exact .scalar h
  | tup _ ih => exact .tup (rvs_self ih)
  | set _ ih => exact .set (rvs_self ih)
  | bag _ ih => exact .bag (rbs_self ih)
  | map _ _ _ i1 i2 i3 => exact .map (rms_self i1 i2) i3 rfl
  | adt _ ih => exact .adt (rvs_self ih)

theorem NoFnEnv.vr {H : Expr → Prop} {vs : List Binding} (h : NoFnEnv vs) : REnv (VR H) vs vs :=
  renv_self fun x v m => (h x v m).vr

/-- The values of fields of data hold no function. -/
theorem noFn_params {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.SoundRest)
    {W : Id → List Ty → Bool} (hW : DetFields O P W) {tys : List TypeBinding} :
    ∀ {vs : List Value} {ps : List Param} {bs : List Binding},
      O.params_have_types P (.Env tys bs) vs ps = true →
        (∀ t ∈ param_types ps, detB W (erase (resolveT tys t)) = true) → ∀ v ∈ vs, NoFn v
  | [], _, _, _, _, _, m => by cases m
  | v :: vs, ps, bs, h, hd, w, m => by
    rw [(hT.sound hO).params_have_types _ _ _ _ (hT.wf (q := .params_have_types ..) h)] at h
    cases ps with
    | nil => cases h
    | cons p ps =>
      obtain ⟨x, t⟩ := p
      simp only [Bool.and_eq_true, env_bind] at h
      rcases List.mem_cons.1 m with rfl | m
      · exact noFn_typed hT hO hW h.1 (hd t (.head _))
      · exact noFn_params hT hO hW h.2 (fun t m => hd t (.tail _ m)) w m

/-! ## Propositions of equal answers -/

section
variable {O O' : Oracle} {P P0 P0' : Program} (hT : O.TypingWF P0) (hT' : O'.TypingWF P0')
  (hr : SameRest O O') (hO : O.SoundRest) {S U B K : Id → Bool} (hS : Clean P true S K)
  (hU : Clean P false U K) (hE : EqsIn P U) (hSU : ∀ f, S f = true → U f = true)
include hr hO hS hU hE hSU

/-- The evaluations of an expression with both oracles have related results, whatever is assumed. -/
theorem evals_vr (qa qa' : Question → Bool) (n : Int) {t t' : List TypeBinding}
    {vs ws : List Binding} {e : Expr} (he : hoE true S K e = true) (hv : REnv (VRg true S K) vs ws) :
    RR (VRg true S K) (eval_with O qa P true n (.Env t vs) e)
      (eval_with O' qa' P true n (.Env t' ws) e) := by
  rw [← hr.evals, eval_with_eq, eval_with_eq]
  exact eval_vr (Oracle.soundRest_withAnswers hO qa) (Oracle.soundRest_withAnswers hO qa')
    hU hE hS hSU n he hv

open Classical in
/-- Something holds of a result of the expression for both oracles or for none, if it holds alike of
related results. -/
theorem evals_same {φ ψ : Value → Bool} {qa qa' : Question → Bool} {t t' : List TypeBinding}
    {vs ws : List Binding} {e : Expr} (he : hoE true S K e = true) (hv : REnv (VRg true S K) vs ws)
    (h : ∀ n r r', eval_with O qa P true n (.Env t vs) e = .Ok r → VRg true S K r r' → φ r = ψ r') :
    (∃ (n : Int) (r : Value), (decide (eval_with O qa P true n (.Env t vs) e = .Ok r) && φ r) = true) ↔
      ∃ (n : Int) (r : Value),
        (decide (eval_with O' qa' P true n (.Env t' ws) e = .Ok r) && ψ r) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n, r, h1, h2⟩
    obtain ⟨r', h3, h4⟩ := (evals_vr hr hO hS hU hE hSU qa qa' n he hv).ok h1
    exact ⟨n, r', h3, h n r r' h1 h4 ▸ h2⟩
  · rintro ⟨n, r', h1, h2⟩
    have := evals_vr hr hO hS hU hE hSU qa qa' n (t := t) (t' := t') he hv
    rw [h1] at this
    cases h3 : eval_with O qa P true n (.Env t vs) e with
    | Ok r => rw [h3] at this; exact ⟨n, r, h3, (h n r r' h3 this).symm ▸ h2⟩
    | _ => rw [h3] at this; exact this.elim

variable {Q : Ty → Bool} {L : Id → Option Nat} (hB : Bools P B) (hL : Props Q S B L K P)

omit hr hO hS hU hE hSU in
/-- Both oracles answer alike whether related propositions that nest `k` deep hold, and fail. -/
def NodeBoth (O O' : Oracle) (P : Program) (Q : Ty → Bool) (S B : Id → Bool) (L : Id → Option Nat) (K : Id → Bool)
    (k : Nat) : Prop :=
  ∀ {p : Expr} {t t' : List TypeBinding} {vs ws : List Binding}, isProp p = true →
    propE Q S B L K p k = true → REnv (VRg true S K) vs ws →
      BothAt O O' (.prop_holds P (.Env t vs) p) (.prop_holds P (.Env t' ws) p) ∧
        BothAt O O' (.prop_fails P (.Env t vs) p) (.prop_fails P (.Env t' ws) p)

omit hr hO hS hU hE hSU in
/-- The same of expressions whose results are such propositions. -/
def HoldsBoth (O O' : Oracle) (P : Program) (Q : Ty → Bool) (S B : Id → Bool) (L : Id → Option Nat) (K : Id → Bool)
    (k : Nat) : Prop :=
  ∀ {e : Expr} {t t' : List TypeBinding} {vs ws : List Binding}, hoE true S K e = true →
    propE Q S B L K e k = true → REnv (VRg true S K) vs ws →
      BothAt O O' (.holds P (.Env t vs) e) (.holds P (.Env t' ws) e) ∧
        BothAt O O' (.fails P (.Env t vs) e) (.fails P (.Env t' ws) e)

omit hr hO hS hU hE hSU in
/-- Related results hold and fail alike. -/
theorem results_same {k : Nat} (h : NodeBoth O O' P Q S B L K k) {qa qa' : Question → Bool}
    (h1 : O.ConsistentC qa) (h2 : O'.ConsistentC qa') {r r' : Value} (hr : PropR Q S B L K k r)
    (hv : VRg true S K r r') : value_holds_with O qa P r = value_holds_with O' qa' P r' ∧
      value_fails_with O qa P r = value_fails_with O' qa' P r' := by
  rcases hr with ⟨b, rfl⟩ | ⟨p, env, rfl, hp, hk⟩
  · cases hv; exact ⟨rfl, rfl⟩
  · cases hv with
    | scalar h => cases h
    | prop hv =>
      obtain ⟨a, b⟩ := h hp hk hv
      exact ⟨a.eq h1 h2, b.eq h1 h2⟩

include hT hT' hB hL

theorem holds_both {k : Nat} (h : NodeBoth O O' P Q S B L K k) : HoldsBoth O O' P Q S B L K k := by
  intro e t t' vs ws he hk hv
  constructor
  · refine both_dep hT hT' fun qa qa' h1 h2 => ?_
    simp only [Oracle.rhsWith, decide_eq_decide]
    exact evals_same hr hO hS hU hE hSU he hv fun n r r' h3 h4 =>
      (results_same h h1 h2 (eval_props hB hL hk h3) h4).1
  · refine both_dep hT hT' fun qa qa' h1 h2 => ?_
    simp only [Oracle.rhsWith, decide_eq_decide]
    exact evals_same hr hO hS hU hE hSU he hv fun n r r' h3 h4 =>
      (results_same h h1 h2 (eval_props hB hL hk h3) h4).2

omit hT hT' hr hO hS hU hE hSU hB hL in
theorem list_same {k : Nat} (h : HoldsBoth O O' P Q S B L K k) {qa qa' : Question → Bool}
    (h1 : O.ConsistentC qa) (h2 : O'.ConsistentC qa') {t t' : List TypeBinding} {vs ws : List Binding}
    (hv : REnv (VRg true S K) vs ws) : ∀ {es : List Expr}, hoEs true S K es = true →
      propEs Q S B L K es k = true →
        (all_hold_with O qa P (.Env t vs) es = all_hold_with O' qa' P (.Env t' ws) es ∧
          some_holds_with O qa P (.Env t vs) es = some_holds_with O' qa' P (.Env t' ws) es) ∧
        some_fails_with O qa P (.Env t vs) es = some_fails_with O' qa' P (.Env t' ws) es ∧
          all_fail_with O qa P (.Env t vs) es = all_fail_with O' qa' P (.Env t' ws) es
  | [], _, _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | e :: es, he, hk => by
    simp only [hoEs, propEs, Bool.and_eq_true] at he hk
    obtain ⟨a, b⟩ := h (t := t) (t' := t') he.1 hk.1 hv
    obtain ⟨⟨i1, i2⟩, i3, i4⟩ := list_same h h1 h2 hv (t := t) (t' := t') he.2 hk.2
    rw [all_hold_with, some_holds_with, some_fails_with, all_fail_with, all_hold_with,
      some_holds_with, some_fails_with, all_fail_with, i1, i2, i3, i4, a.eq h1 h2, b.eq h1 h2]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

variable {W : Id → List Ty → Bool} (hW : DetFields O P W) (hI : InvDet O P W)
  (hQ : ∀ t, Q t = true → closedT t = true ∧ detB W t = true)
include hW hI hQ

omit hS hU hE hSU hB hL in
/-- Quantifiers of `Q` range over the same values for both oracles. -/
theorem bound_both {ps : List Param} (hp : (param_types ps).all Q = true) {t t' : List TypeBinding}
    {vs ws : List Binding} {xs : List Value} : BothAt O O' (.params_have_types P (.Env t vs) xs ps)
      (.params_have_types P (.Env t' ws) xs ps) := by
  rw [List.all_eq_true] at hp
  have hc : closedA (param_types ps) = true := by
    generalize param_types ps = ts at hp
    induction ts with
    | nil => rfl
    | cons u ts ih =>
      simp only [closedA, Bool.and_eq_true]
      exact ⟨(hQ _ (hp _ (.head _))).1, ih fun t m => hp t (.tail _ m)⟩
  have hs : simpleA (param_types ps) = true := by
    generalize param_types ps = ts at hp
    induction ts with
    | nil => rfl
    | cons u ts ih =>
      simp only [simpleA, Bool.and_eq_true]
      exact ⟨detB_simple (hQ _ (hp _ (.head _))).2, ih fun t m => hp t (.tail _ m)⟩
  obtain ⟨β, d, d'⟩ := both_params hT hT' (P := P) (tys := []) (vs := xs) (ps := ps) (bs := [])
    (fun v _ t m bs _ => both_det hT hT' hr hO hW hI (hQ t (hp t m)).2)
    (fun v _ t m bs h => noFn_typed hT hO hW h (by
      have := (hQ t (hp t m)).2
      rwa [env_types, resolveT_nil, erase_simple _ (detB_simple this)])) .nil
  have q : ∀ (t : List TypeBinding) vs, SQ (.params_have_types P (.Env [] []) xs ps)
      (.params_have_types P (.Env t vs) xs ps) := fun t vs =>
    sq_bound (by rwa [closed_resolveA hc]) (by rw [closed_resolveA hc, closed_resolveA hc])
  exact ⟨β, d.inv hT.rhs_sq (q _ _), d'.inv hT'.rhs_sq (q _ _)⟩

/-- Related propositions that nest one level deeper than those that both oracles answer alike are
answered alike. -/
theorem node_step {k : Nat} (h0 : NodeBoth O O' P Q S B L K k) : NodeBoth O O' P Q S B L K (k + 1) := by
  have h : HoldsBoth O O' P Q S B L K k := holds_both hT hT' hr hO hS hU hE hSU hB hL h0
  intro p t t' vs ws hp hk hv
  have cap : ∀ e, ∃ vs' ws', capture (.Env t vs) e = .Env t vs' ∧
      capture (.Env t' ws) e = .Env t' ws' ∧ REnv (VRg true S K) vs' ws' :=
    fun e => ⟨_, _, rfl, rfl, renv_sort (renv_trim e [] hv)⟩
  cases p <;> simp only [isProp, Bool.false_eq_true] at hp <;>
    simp only [propE, Bool.and_eq_true] at hk
  case PropAnd es | PropOr es =>
    constructor <;> refine both_dep hT hT' fun qa qa' h1 h2 => ?_ <;>
      simp only [Oracle.rhsWith] <;> obtain ⟨_, _, c1, c2, hv'⟩ := cap _ <;> rw [c1, c2]
    all_goals
      have := list_same h h1 h2 hv' (t := t) (t' := t') hk.1 hk.2
      first | exact this.1.1 | exact this.1.2 | exact this.2.1 | exact this.2.2
  case PropNot a =>
    constructor <;> refine both_dep hT hT' fun qa qa' h1 h2 => ?_ <;>
      simp only [Oracle.rhsWith] <;> obtain ⟨_, _, c1, c2, hv'⟩ := cap _ <;> rw [c1, c2] <;>
      have ⟨a, b⟩ := h (t := t) (t' := t') hk.1 hk.2 hv'
    · exact b.eq h1 h2
    · exact a.eq h1 h2
  case PropImplies a b | PropEquals a b =>
    constructor <;> refine both_dep hT hT' fun qa qa' h1 h2 => ?_ <;>
      simp only [Oracle.rhsWith] <;> obtain ⟨_, _, c1, c2, hv'⟩ := cap _ <;> rw [c1, c2] <;>
      have ⟨a, b⟩ := h (t := t) (t' := t') hk.1.1 hk.1.2 hv' <;>
      have ⟨a', b'⟩ := h (t := t) (t' := t') hk.2.1 hk.2.2 hv' <;>
      simp only [a.eq h1 h2, b.eq h1 h2, a'.eq h1 h2, b'.eq h1 h2]
  case PropIf a b c =>
    constructor <;> refine both_dep hT hT' fun qa qa' h1 h2 => ?_ <;>
      simp only [Oracle.rhsWith] <;> obtain ⟨_, _, c1, c2, hv'⟩ := cap _ <;> rw [c1, c2] <;>
      have ⟨a, b⟩ := h (t := t) (t' := t') hk.1.1.1 hk.1.1.2 hv' <;>
      have ⟨a', b'⟩ := h (t := t) (t' := t') hk.1.2.1 hk.1.2.2 hv' <;>
      have ⟨a'', b''⟩ := h (t := t) (t' := t') hk.2.1 hk.2.2 hv' <;>
      simp only [a.eq h1 h2, b.eq h1 h2, a'.eq h1 h2, b'.eq h1 h2, a''.eq h1 h2, b''.eq h1 h2]
  case Forall ps b =>
    have bd : ∀ xs, BothAt O O'
        (.params_have_types P (capture (.Env t vs) (.Forall ps (.BooleanLiteral true))) xs ps)
        (.params_have_types P (capture (.Env t' ws) (.Forall ps (.BooleanLiteral true))) xs ps) :=
      fun xs => bound_both hT hT' hr hO hW hI hQ hk.1.1
    have self : ∀ {xs}, O.params_have_types P (capture (.Env t vs) (.Forall ps (.BooleanLiteral true)))
        xs ps = true → RVs (VRg true S K) xs xs := fun {xs} hx =>
      rvs_self fun v m => (noFn_params hT hO hW (tys := t) hx (fun u hu => by
        have := hQ u (List.all_eq_true.1 hk.1.1 u hu)
        rw [closed_resolve this.1, erase_simple _ (detB_simple this.2)]; exact this.2) v m).vr
    obtain ⟨vs', ws', c1, c2, hv'⟩ := cap (.Forall ps b)
    constructor
    · refine both_dep hT hT' fun qa qa' h1 h2 => ?_
      simp only [Oracle.rhsWith, c1, c2, decide_eq_decide]
      refine forall_congr' fun xs => ?_
      obtain ⟨β, d, d'⟩ := bd xs
      rw [h1.2 _ _ d, h2.2 _ _ d']
      cases β with
      | false => simp
      | true =>
        have hx := renv_bind_all (param_ids ps) (self (hT.detC _ _ d))
        simp only [Bool.not_true, Bool.false_or]
        cases hb : bind_all (param_ids ps) xs with
        | Ok bs =>
          rw [hb] at hx
          have hv2 := renv_append hx hv'
          have ev := fun n => evals_vr hr hO hS hU hE hSU qa qa' n (t := t) (t' := t') hk.1.2 hv2
          obtain ⟨a, -⟩ := h (t := t) (t' := t') hk.1.2 hk.2 hv2
          have e1 := not_congr (evals_same hr hO hS hU hE hSU (φ := fun r => !value_holds_with O qa P r)
            (ψ := fun r => !value_holds_with O' qa' P r) (qa := qa) (qa' := qa') (t := t) (t' := t')
            hk.1.2 hv2 fun n r r' h3 h4 => by
              rw [(results_same h0 h1 h2 (eval_props hB hL hk.2 h3) h4).1])
          have e2 : ∀ n, eval_with O qa P true n (.Env t (append_env bs vs')) b = .OutOfFuel ↔
              eval_with O' qa' P true n (.Env t' (append_env bs ws')) b = .OutOfFuel := fun n => by
            have := ev n
            revert this
            cases eval_with O qa P true n (.Env t (append_env bs vs')) b <;>
              cases eval_with O' qa' P true n (.Env t' (append_env bs ws')) b <;> simp [RR]
          cases P with | Program fs cs ss is eqm ft =>
          cases ft <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_exists,
            not_and, Bool.not_eq_false, Bool.or_eq_true, decide_eq_false_iff_not, forall_and,
            forall_const, e2, a.eq h1 h2] at e1 ⊢ <;>
            simp only [Classical.or_iff_not_imp_left, Classical.not_not, e1]
        | _ => simp
    · refine both_dep hT hT' fun qa qa' h1 h2 => ?_
      simp only [Oracle.rhsWith, c1, c2, decide_eq_decide]
      refine exists_congr fun xs => ?_
      obtain ⟨β, d, d'⟩ := bd xs
      rw [h1.2 _ _ d, h2.2 _ _ d']
      cases β with
      | false => simp
      | true =>
        have hx := renv_bind_all (param_ids ps) (self (hT.detC _ _ d))
        cases hb : bind_all (param_ids ps) xs with
        | Ok bs =>
          rw [hb] at hx
          obtain ⟨-, b⟩ := h (t := t) (t' := t') hk.1.2 hk.2 (renv_append hx hv')
          simp only [b.eq h1 h2]
        | _ => simp

theorem node_both : ∀ k, NodeBoth O O' P Q S B L K k
  | 0 => by
    intro hp hk _
    rename_i p _ _ _ _ _
    cases p <;> simp only [isProp, Bool.false_eq_true] at hp <;>
      simp only [propE, Bool.false_eq_true] at hk
  | k + 1 => node_step hT hT' hr hO hS hU hE hSU hB hL hW hI hQ (node_both k)

/-- The invariants with such results hold for both oracles or for none, of values without
functions. -/
theorem inv_both {f : Id} (hf : S f = true) (hf' : B f = true ∨ ∃ k, L f = some k) {tps tps' : List Ty}
    {tys tys' : List TypeBinding} {v : Value} (hv : NoFn v) :
    BothAt O O' (.invariant_holds P f tps tys v) (.invariant_holds P f tps' tys' v) := by
  refine both_dep hT hT' fun qa qa' h1 h2 => ?_
  obtain ⟨k, hk⟩ : ∃ k, B f = true ∨ ∃ j, L f = some j ∧ j ≤ k := by
    rcases hf' with h | ⟨k, h⟩
    · exact ⟨0, .inl h⟩
    · exact ⟨k, .inr ⟨k, h, Nat.le_refl _⟩⟩
  have ev := fun n => call_vr (gd := true) (gd' := true) (n := n) (t := tys) (t' := tys') hS
    (fun _ => eval_vr (Oracle.soundRest_withAnswers hO qa) (Oracle.soundRest_withAnswers hO qa')
      hU hE hS hSU (n - 1)) hf (tps := tps) (tps' := tps')
    (.cons (hv.vr (H := fun b => hoE true S K b = true)) .nil)
  simp only [← call_with_eq] at ev
  have val : ∀ {n r r'}, call_with O qa P true n f tps tys [v] = .Ok r → VRg true S K r r' →
      value_holds_with O qa P r = value_holds_with O' qa' P r' := fun h3 h4 =>
    (results_same (node_both hT hT' hr hO hS hU hE hSU hB hL hW hI hQ k) h1 h2
      (call_props hB hL (fun _ _ _ _ _ he h => eval_props hB hL he h) hk h3) h4).1
  simp only [Oracle.rhsWith, ← hr.calls, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n, r, h3, h4⟩
    obtain ⟨r', h5, h6⟩ := (ev n).ok h3
    exact ⟨n, r', h5, val h3 h6 ▸ h4⟩
  · rintro ⟨n, r', h3, h4⟩
    have := ev n
    rw [h3] at this
    cases h5 : call_with O qa P true n f tps tys [v] with
    | Ok r => rw [h5] at this; exact ⟨n, r, h5, (val h5 this).symm ▸ h4⟩
    | _ => rw [h5] at this; exact this.elim

end

/-- The invariants whose results are Booleans, or propositions that nest at most as deep as `L` says
and quantify over types of `Q`, hold for all oracles or for none, if those of the sorts of these types
do. -/
theorem invDet_props {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.SoundRest)
    {S U B : Id → Bool} (hS : Clean P true S K) (hU : Clean P false U K) (hE : EqsIn P U)
    (hSU : ∀ f, S f = true → U f = true) {Q : Ty → Bool} {L : Id → Option Nat} (hB : Bools P B)
    (hL : Props Q S B L K P) {W V : Id → List Ty → Bool} (hW : DetFields O P W) (hI : InvDet O P W)
    (hQ : ∀ t, Q t = true → closedT t = true ∧ detB W t = true) (hV : DetFields O P V)
    (hf : ∀ s θ n xs f eq, V s θ = true → lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq) →
      B f = true ∨ ∃ k, L f = some k) : InvDet O P V := by
  intro s θ c k fs n ys f eq xs args tys hw _ hc hl _ _ hθ hd
  have ht : O.params_have_types P (.Env (bind_types ys args tys) []) xs fs = true := hT.detC _ _ hd
  have hv : NoFn (.ADTV c θ xs) := .adt (noFn_params hT hO hV ht fun t m => by
    have := (hV s θ c k fs hw hc).2 (erase_all (resolveA (bind_types ys args tys) (param_types fs))) (by
      rw [Intended.soundRest_resolve_all_eq hO] at hθ
      rw [erase_bindA, hθ]
      cases P; simp only [ctors, sorts] at hc hl
      simp only [fieldTys, hc, hl])
    exact detBs_mem this _ (erase_all_mem (resolveA_mem m)))
  intro O' P1 P0' tps tps' tys tys' h1 h2 hr _ _
  exact inv_both h1 h2 hr hO hS hU hE hSU hB hL hW hI hQ (hS.inv _ _ _ _ _ hl)
    (hf _ _ _ _ _ _ hw hl) hv

end Inox.Quotient
