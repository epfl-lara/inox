/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NameLams
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Lets around propositions that a variable names

Where a variable `x` has the value of an expression, a proposition and the one that has the bodies of the
lets of the expression to `x` in their places hold and fail alike, with some fuel (`Naming.lets_truth`). The lets
may be around quantifiers and connectives, and in the bodies of quantifiers. `Naming.prop` leaves the lets of
propositions, as the truth of such a let takes more fuel than that of its body.
-/

namespace Inox

open Inox.Semantics Inox.Subst Inox.FMono

mutual
/-- The proposition with the bodies of the lets that `N` names in their places, those around propositions too. -/
def Naming.lets (N : Naming) : Expr → Expr
  | .Forall ps b => .Forall ps (if (param_ids ps).any N.binds then b else N.lets b)
  | .PropAnd es => .PropAnd (N.letsL es)
  | .PropOr es => .PropOr (N.letsL es)
  | .PropImplies a b => .PropImplies (N.lets a) (N.lets b)
  | .PropNot a => .PropNot (N.lets a)
  | .PropEquals a b => .PropEquals (N.lets a) (N.lets b)
  | .PropIf c a b => .PropIf (N.lets c) (N.lets a) (N.lets b)
  | .Let y a b =>
    if y == N.x && Inox.Lowered.exprEq 1000 a N.lam then N.lets b
    else .Let y (N.expr a) (if N.binds y then b else N.lets b)
  | .PropAssume p b => .PropAssume (N.lets p) (N.lets b)
  | e => N.prop e
/-- `Naming.lets` of each proposition. -/
def Naming.letsL (N : Naming) : List Expr → List Expr
  | [] => []
  | e :: es => N.lets e :: N.letsL es
end

section
variable {G : Graph} {O : Oracle} {P : Program}

/-- `e'` holds, and fails, with some fuel where `e` does. -/
def TruthTo (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) (env' : Env) (e' : Expr) : Prop :=
  ∀ r, (∃ m, ftruth G O P m env e = .Ok r) → ∃ m, ftruth G O P m env' e' = .Ok r

/-- `e'` gets stuck with some fuel where `e` does. -/
def StuckTo (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) (env' : Env) (e' : Expr) : Prop :=
  (∃ m, feval G O P m env e = .Stuck) → ∃ m, feval G O P m env' e' = .Stuck

/-- The two hold, fail and get stuck alike, with some fuel. -/
structure Alike (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) (env' : Env) (e' : Expr) : Prop where
  truthTo : TruthTo G O P env e env' e'
  truthOf : TruthTo G O P env' e' env e
  stuckTo : StuckTo G O P env e env' e'
  stuckOf : StuckTo G O P env' e' env e

theorem Alike.rfl {env : Env} {e : Expr} : Alike G O P env e env e :=
  ⟨fun _ h => h, fun _ h => h, fun h => h, fun h => h⟩

theorem Alike.symm {env env' : Env} {e e' : Expr} (h : Alike G O P env e env' e') : Alike G O P env' e' env e :=
  ⟨h.truthOf, h.truthTo, h.stuckOf, h.stuckTo⟩

theorem Alike.trans {env env' env'' : Env} {e e' e'' : Expr} (h : Alike G O P env e env' e')
    (h' : Alike G O P env' e' env'' e'') : Alike G O P env e env'' e'' :=
  ⟨fun r a => h'.truthTo r (h.truthTo r a), fun r a => h.truthOf r (h'.truthOf r a), fun a => h'.stuckTo (h.stuckTo a),
    fun a => h.stuckOf (h'.stuckOf a)⟩

/-- Propositions get stuck alike: they are their values. -/
theorem Alike.of_props {env env' : Env} {e e' : Expr} (h : propForm e = true) (h' : propForm e' = true)
    (ht : TruthTo G O P env e env' e') (ho : TruthTo G O P env' e' env e) : Alike G O P env e env' e' :=
  ⟨ht, ho, fun ⟨m, hm⟩ => (by rw [feval_propForm h] at hm; cases hm),
    fun ⟨m, hm⟩ => (by rw [feval_propForm h'] at hm; cases hm)⟩

theorem truth_up (hO : O.Sound) {n m : Int} (h : n ≤ m) {env : Env} {e : Expr} {r : Bool}
    (hn : ftruth G O P n env e = .Ok r) : ftruth G O P m env e = .Ok r :=
  (ftruth_mono_allA hO (Asm.Le.refl _) h _ _).ok hn

/-- The two are alike where they have the same values with enough fuel. -/
theorem Alike.of_feval (hO : O.Sound) {env env' : Env} {e e' : Expr} {m0 : Int}
    (h : ∀ n, m0 ≤ n → feval G O P n env e = feval G O P n env' e') : Alike G O P env e env' e' := by
  have key : ∀ {env env' : Env} {e e' : Expr}, (∀ n, m0 ≤ n → feval G O P n env e = feval G O P n env' e') →
      TruthTo G O P env e env' e' := by
    intro env env' e e' h r ⟨m, hm⟩
    have hm := truth_up hO (Int.le_max_left m m0) hm
    have he := h (max m m0) (Int.le_max_right _ _)
    generalize max m m0 = k at hm he
    by_cases hp : propForm e = true
    · rw [feval_propForm hp] at he
      by_cases hp' : propForm e' = true
      · rw [feval_propForm hp'] at he
        simp only [Result.Ok.injEq, Value.PropV.injEq] at he
        obtain ⟨rfl, hc⟩ := he
        refine ⟨k, ?_⟩
        rw [← Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hm ⊢
        rw [← hc]; exact hm
      · refine ⟨max k 0 + 1, ?_⟩
        have hk : feval G O P (max k 0 + 1) env' e' = .Ok (.PropV e (capture env e)) :=
          (feval_mono_all hO (by omega) _ _).ok he.symm
        rw [show ftruth G O P (max k 0 + 1) env' e' = _ from ftruthA_leaf _ _ _ _ _ _ (by simpa using hp'), hk]
        simp only [leafT, hp, ite_true]
        rw [ite_eq_right (by omega), show max k 0 + 1 - 1 = max k 0 by omega]
        rw [← Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hm
        exact truth_up hO (Int.le_max_left _ _) hm
    · rw [show ftruth G O P k env e = _ from ftruthA_leaf _ _ _ _ _ _ (by simpa using hp), he] at hm
      by_cases hp' : propForm e' = true
      · rw [feval_propForm hp'] at hm
        simp only [leafT, hp', ite_true] at hm
        split at hm
        · cases hm
        · refine ⟨k - 1, ?_⟩
          rw [← Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
          exact hm
      · exact ⟨k, by
          rw [show ftruth G O P k env' e' = _ from ftruthA_leaf _ _ _ _ _ _ (by simpa using hp')]; exact hm⟩
  have stuck : ∀ {env env' : Env} {e e' : Expr}, (∀ n, m0 ≤ n → feval G O P n env e = feval G O P n env' e') →
      StuckTo G O P env e env' e' := fun h ⟨m, hm⟩ =>
    ⟨max m m0, by rw [← h _ (Int.le_max_right _ _)]; exact (feval_mono_all hO (Int.le_max_left _ _) _ _).stuck hm⟩
  exact ⟨key h, key fun n hn => (h n hn).symm, stuck h, stuck fun n hn => (h n hn).symm⟩

/-- A let is its body where the variable has the value that it binds. -/
theorem Alike.let_body (hO : O.Sound) {tys : List TypeBinding} {vs : List Binding} {y : Id} {a b : Expr}
    {v : Value} {m0 : Int} (h : ∀ n, m0 ≤ n → feval G O P n (.Env tys vs) a = .Ok v) :
    Alike G O P (.Env tys vs) (.Let y a b) (.Env tys (.Binding y v :: vs)) b :=
  .of_feval hO (m0 := m0) fun n hn => by rw [fevalA, h n hn]; rfl

/-- Lets of one expression are alike where their bodies are at its value, if it has one. -/
theorem Alike.let_congr (hO : O.Sound) {tys : List TypeBinding} {vs : List Binding} {y : Id} {a b b' : Expr}
    (h : ∀ v, Alike G O P (.Env tys (.Binding y v :: vs)) b (.Env tys (.Binding y v :: vs)) b') :
    Alike G O P (.Env tys vs) (.Let y a b) (.Env tys vs) (.Let y a b') := by
  by_cases ha : ∃ m v, feval G O P m (.Env tys vs) a = .Ok v
  · obtain ⟨m, v, hv⟩ := ha
    have hv : ∀ n, m ≤ n → feval G O P n (.Env tys vs) a = .Ok v := fun n hn =>
      (feval_mono_all hO hn _ _).ok hv
    exact (Alike.let_body hO hv).trans ((h v).trans (Alike.let_body hO hv).symm)
  · refine .of_feval hO (m0 := 0) fun n _ => ?_
    rw [fevalA, fevalA]
    cases he : feval G O P n (.Env tys vs) a with
    | Ok v => exact absurd ⟨n, v, he⟩ ha
    | Stuck => rfl
    | OutOfFuel => rfl

theorem TruthTo.not {env env' : Env} {a a' : Expr} (h : TruthTo G O P env a env' a') :
    TruthTo G O P env (.PropNot a) env' (.PropNot a') := by
  intro r ⟨m, hm⟩
  rw [ftruthA] at hm
  split at hm
  · next b hb =>
    obtain ⟨k, hk⟩ := h b ⟨m, hb⟩
    exact ⟨k, by rw [ftruthA, hk]; exact hm⟩
  · cases hm
  · cases hm

theorem TruthTo.implies (hO : O.Sound) {env env' : Env} {a a' b b' : Expr} (h : TruthTo G O P env a env' a')
    (h' : TruthTo G O P env b env' b') :
    TruthTo G O P env (.PropImplies a b) env' (.PropImplies a' b') := by
  intro r ⟨m, hm⟩
  rw [ftruthA] at hm
  split at hm
  · next c hc =>
    obtain ⟨k, hk⟩ := h c ⟨m, hc⟩
    split at hm
    · next ht =>
      obtain ⟨k', hk'⟩ := h' r ⟨m, hm⟩
      exact ⟨max k k', by
        rw [ftruthA, truth_up hO (Int.le_max_left k k') hk, truth_up hO (Int.le_max_right k k') hk']
        simp [ht]⟩
    · next ht => exact ⟨k, by rw [ftruthA, hk]; simp only [ht]; exact hm⟩
  · cases hm
  · cases hm

theorem TruthTo.equals (hO : O.Sound) {env env' : Env} {a a' b b' : Expr} (h : TruthTo G O P env a env' a')
    (h' : TruthTo G O P env b env' b') :
    TruthTo G O P env (.PropEquals a b) env' (.PropEquals a' b') := by
  intro r ⟨m, hm⟩
  rw [ftruthA] at hm
  split at hm
  · next c hc =>
    split at hm
    · next d hd =>
      obtain ⟨k, hk⟩ := h c ⟨m, hc⟩
      obtain ⟨k', hk'⟩ := h' d ⟨m, hd⟩
      exact ⟨max k k', by
        rw [ftruthA, truth_up hO (Int.le_max_left k k') hk, truth_up hO (Int.le_max_right k k') hk']
        exact hm⟩
    · cases hm
    · cases hm
  · cases hm
  · cases hm

theorem TruthTo.ite (hO : O.Sound) {env env' : Env} {c c' a a' b b' : Expr} (hc : TruthTo G O P env c env' c')
    (ha : TruthTo G O P env a env' a') (hb : TruthTo G O P env b env' b') :
    TruthTo G O P env (.PropIf c a b) env' (.PropIf c' a' b') := by
  intro r ⟨m, hm⟩
  rw [ftruthA] at hm
  split at hm
  · next d hd =>
    obtain ⟨k, hk⟩ := hc d ⟨m, hd⟩
    split at hm
    · next ht =>
      obtain ⟨k', hk'⟩ := ha r ⟨m, hm⟩
      exact ⟨max k k', by
        rw [ftruthA, truth_up hO (Int.le_max_left k k') hk, truth_up hO (Int.le_max_right k k') hk']
        simp [ht]⟩
    · next ht =>
      obtain ⟨k', hk'⟩ := hb r ⟨m, hm⟩
      exact ⟨max k k', by
        rw [ftruthA, truth_up hO (Int.le_max_left k k') hk, truth_up hO (Int.le_max_right k k') hk']
        simp [ht]⟩
  · cases hm
  · cases hm

theorem truth_all_up (hO : O.Sound) {n m : Int} (h : n ≤ m) {env : Env} : ∀ {es : List Expr} {r : Bool},
    ftruth_all G O P n env es = .Ok r → ftruth_all G O P m env es = .Ok r :=
  fun hn => (le_tall fun a _ => ftruth_mono_allA hO (Asm.Le.refl _) h a env).ok hn

theorem truth_any_up (hO : O.Sound) {n m : Int} (h : n ≤ m) {env : Env} : ∀ {es : List Expr} {r : Bool},
    ftruth_any G O P n env es = .Ok r → ftruth_any G O P m env es = .Ok r :=
  fun hn => (le_tany fun a _ => ftruth_mono_allA hO (Asm.Le.refl _) h a env).ok hn

theorem TruthTo.all (hO : O.Sound) {env env' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (TruthTo G O P env · env' ·) es es' → ∀ r, (∃ m, ftruth_all G O P m env es = .Ok r) →
      ∃ m, ftruth_all G O P m env' es' = .Ok r
  | [], _, .nil, r, ⟨m, hm⟩ => ⟨m, by rw [ftruth_allA] at hm; rw [ftruth_allA]; exact hm⟩
  | e :: es, _ :: _, .cons h hs, r, ⟨m, hm⟩ => by
    rw [ftruth_allA] at hm
    split at hm
    · next c hc =>
      obtain ⟨k, hk⟩ := h c ⟨m, hc⟩
      split at hm
      · next ht =>
        obtain ⟨k', hk'⟩ := TruthTo.all hO hs r ⟨m, hm⟩
        exact ⟨max k k', by
          rw [ftruth_allA, truth_up hO (Int.le_max_left k k') hk, truth_all_up hO (Int.le_max_right k k') hk']
          simp [ht]⟩
      · next ht => exact ⟨k, by rw [ftruth_allA, hk]; simp only [ht]; exact hm⟩
    · cases hm
    · cases hm

theorem TruthTo.any (hO : O.Sound) {env env' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (TruthTo G O P env · env' ·) es es' → ∀ r, (∃ m, ftruth_any G O P m env es = .Ok r) →
      ∃ m, ftruth_any G O P m env' es' = .Ok r
  | [], _, .nil, r, ⟨m, hm⟩ => ⟨m, by rw [ftruth_anyA] at hm; rw [ftruth_anyA]; exact hm⟩
  | e :: es, _ :: _, .cons h hs, r, ⟨m, hm⟩ => by
    rw [ftruth_anyA] at hm
    split at hm
    · next c hc =>
      obtain ⟨k, hk⟩ := h c ⟨m, hc⟩
      split at hm
      · next ht => exact ⟨k, by rw [ftruth_anyA, hk]; simp only [ht]; exact hm⟩
      · next ht =>
        obtain ⟨k', hk'⟩ := TruthTo.any hO hs r ⟨m, hm⟩
        exact ⟨max k k', by
          rw [ftruth_anyA, truth_up hO (Int.le_max_left k k') hk, truth_any_up hO (Int.le_max_right k k') hk']
          simp [ht]⟩
    · cases hm
    · cases hm

/-- `N.Holds` with enough fuel. -/
def Naming.HoldsUp (N : Naming) (G : Graph) (O : Oracle) (P : Program) (tys : List TypeBinding)
    (vs : List Binding) : Prop :=
  ∃ m, ∀ n, m ≤ n → N.Holds G O P n tys vs

set_option maxHeartbeats 1000000 in
theorem Naming.lets_s (hO : O.Sound) {N : Naming} : ∀ s, ∀ e : Expr, sizeOf e < s →
    ∀ tys vs, N.HoldsUp G O P tys vs → Alike G O P (.Env tys vs) e (.Env tys vs) (N.lets e) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs tys vs hv
    have hprop : Alike G O P (.Env tys vs) e (.Env tys vs) (N.prop e) := by
      obtain ⟨m0, hm⟩ := id hv
      have ht : ∀ r n, ftruth G O P n (.Env tys vs) e = .Ok r ∨ ftruth G O P n (.Env tys vs) (N.prop e) = .Ok r →
          ftruth G O P (max n m0) (.Env tys vs) e = .Ok r ∧
            ftruth G O P (max n m0) (.Env tys vs) (N.prop e) = .Ok r := by
        intro r n hn
        rw [← Naming.prop_truth hO (hm _ (Int.le_max_right n m0)) e, and_self]
        rcases hn with hn | hn
        · exact truth_up hO (Int.le_max_left _ _) hn
        · rw [Naming.prop_truth hO (hm _ (Int.le_max_right n m0)) e]
          exact truth_up hO (Int.le_max_left _ _) hn
      by_cases hp : propForm e = true
      · exact .of_props hp (by cases e <;> first | (simp [propForm] at hp; done) | (rw [Naming.prop]; rfl))
          (fun r ⟨n, hn⟩ => ⟨_, (ht r n (.inl hn)).2⟩) fun r ⟨n, hn⟩ => ⟨_, (ht r n (.inr hn)).1⟩
      · rw [N.prop_leaf (by simpa using hp)]
        exact .of_feval hO fun n hn => Naming.expr_eval hO (hm n hn) e
    have ihL : ∀ es : List Expr, (∀ a ∈ es, sizeOf a < s) →
        List.Forall₂ (TruthTo G O P (.Env tys vs) · (.Env tys vs) ·) es (N.letsL es) ∧
          List.Forall₂ (TruthTo G O P (.Env tys vs) · (.Env tys vs) ·) (N.letsL es) es := by
      intro es
      induction es with
      | nil => intro _; rw [Naming.letsL]; exact ⟨.nil, .nil⟩
      | cons a es ihs =>
        intro h
        have ha := ih a (h a (.head _)) tys vs hv
        have := ihs fun b hb => h b (.tail _ hb)
        rw [Naming.letsL]; exact ⟨.cons ha.truthTo this.1, .cons ha.truthOf this.2⟩
    cases e
    case Forall ps b =>
      simp only [Expr.Forall.sizeOf_spec] at hs
      rw [Naming.lets]
      split
      · exact .rfl
      next hb =>
      have hi : ∀ {us bs}, bind_all (param_ids ps) us = .Ok bs → Alike G O P (.Env tys (append_env bs vs)) b
          (.Env tys (append_env bs vs)) (N.lets b) := fun hbs =>
        ih b (by omega) _ _ (hv.imp fun _ h n hn => (h n hn).append (by simpa using hb) hbs)
      have hA : asmC G O P (.Env tys vs) ps b = asmC G O P (.Env tys vs) ps (N.lets b) := by
        refine asmC_congr hO (fun us r => ?_) fun us => ?_
        · simp only [ftinstanceA]
          cases hbs : bind_all (param_ids ps) us with
          | Stuck => simp
          | OutOfFuel => simp
          | Ok bs => exact ⟨(hi hbs).truthTo r, (hi hbs).truthOf r⟩
        · simp only [finstanceA]
          cases hbs : bind_all (param_ids ps) us with
          | Stuck => simp
          | OutOfFuel => simp
          | Ok bs => exact ⟨(hi hbs).stuckTo, (hi hbs).stuckOf⟩
      have he : ∀ n, ftruth G O P n (.Env tys vs) (.Forall ps b) =
          ftruth G O P n (.Env tys vs) (.Forall ps (N.lets b)) := fun n => by rw [ftruthA, ftruthA, hA]
      exact .of_props rfl rfl (fun r ⟨n, hn⟩ => ⟨n, he n ▸ hn⟩) fun r ⟨n, hn⟩ => ⟨n, he n ▸ hn⟩
    case PropAnd es =>
      simp only [Expr.PropAnd.sizeOf_spec] at hs
      have h := ihL es fun a ha => by have := List.sizeOf_lt_of_mem ha; omega
      rw [Naming.lets]
      exact .of_props rfl rfl
        (fun r ⟨m, hm⟩ => by
          rw [ftruthA] at hm
          exact (TruthTo.all hO h.1 r ⟨m, hm⟩).imp fun _ hk => by rw [ftruthA]; exact hk)
        fun r ⟨m, hm⟩ => by
          rw [ftruthA] at hm
          exact (TruthTo.all hO h.2 r ⟨m, hm⟩).imp fun _ hk => by rw [ftruthA]; exact hk
    case PropOr es =>
      simp only [Expr.PropOr.sizeOf_spec] at hs
      have h := ihL es fun a ha => by have := List.sizeOf_lt_of_mem ha; omega
      rw [Naming.lets]
      exact .of_props rfl rfl
        (fun r ⟨m, hm⟩ => by
          rw [ftruthA] at hm
          exact (TruthTo.any hO h.1 r ⟨m, hm⟩).imp fun _ hk => by rw [ftruthA]; exact hk)
        fun r ⟨m, hm⟩ => by
          rw [ftruthA] at hm
          exact (TruthTo.any hO h.2 r ⟨m, hm⟩).imp fun _ hk => by rw [ftruthA]; exact hk
    case PropImplies a b =>
      simp only [Expr.PropImplies.sizeOf_spec] at hs
      have ha := ih a (by omega) tys vs hv
      have hb := ih b (by omega) tys vs hv
      rw [Naming.lets]
      exact .of_props rfl rfl (ha.truthTo.implies hO hb.truthTo) (ha.truthOf.implies hO hb.truthOf)
    case PropNot a =>
      simp only [Expr.PropNot.sizeOf_spec] at hs
      have ha := ih a (by omega) tys vs hv
      rw [Naming.lets]
      exact .of_props rfl rfl ha.truthTo.not ha.truthOf.not
    case PropEquals a b =>
      simp only [Expr.PropEquals.sizeOf_spec] at hs
      have ha := ih a (by omega) tys vs hv
      have hb := ih b (by omega) tys vs hv
      rw [Naming.lets]
      exact .of_props rfl rfl (ha.truthTo.equals hO hb.truthTo) (ha.truthOf.equals hO hb.truthOf)
    case PropIf c a b =>
      simp only [Expr.PropIf.sizeOf_spec] at hs
      have hc := ih c (by omega) tys vs hv
      have ha := ih a (by omega) tys vs hv
      have hb := ih b (by omega) tys vs hv
      rw [Naming.lets]
      exact .of_props rfl rfl (hc.truthTo.ite hO ha.truthTo hb.truthTo) (hc.truthOf.ite hO ha.truthOf hb.truthOf)
    case Let y a b =>
      simp only [Expr.Let.sizeOf_spec] at hs
      rw [Naming.lets]
      obtain ⟨m0, hm⟩ := id hv
      split
      · next h =>
        -- the variable has the value that the let binds it to
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, he⟩ := h
        obtain ⟨v, h1, h2⟩ := hm _ Int.le_rfl
        have h2 := h2 m0 (.inl rfl)
        refine ((Alike.of_feval hO (m0 := m0) fun n hn => ?_).trans (ih b (by omega) tys vs hv))
        rw [fevalA, Inox.Lowered.exprEq_eq _ _ _ he, (feval_mono_all hO hn _ _).ok h2]
        refine Inox.FLocal.feval_local (fun z _ => ?_) n
        rw [lookup_var]
        split
        · next hz => rw [hz, h1]
        · rfl
      · refine (Alike.of_feval hO (m0 := m0) (e' := .Let y (N.expr a) b) fun n hn => by
          rw [fevalA, fevalA, Naming.expr_eval hO (hm n hn) a]).trans (Alike.let_congr hO fun v => ?_)
        split
        · exact .rfl
        · next hy => exact ih b (by omega) _ _ ⟨m0, fun n hn => (hm n hn).cons (by simpa using hy) v⟩
    case PropAssume p b =>
      simp only [Expr.PropAssume.sizeOf_spec] at hs
      have hp := ih p (by omega) tys vs hv
      have hb := ih b (by omega) tys vs hv
      have ha := asmC_as_congr hO fun r => ⟨hp.truthTo r, hp.truthOf r⟩
      rw [Naming.lets]
      by_cases ht : (asmC G O P).as (.Env tys vs) p = some true
      · refine (Alike.of_feval hO (m0 := 0) fun n _ => ?_).trans (hb.trans
          (Alike.of_feval hO (m0 := 0) fun n _ => ?_).symm)
        · rw [fevalA, ht]
        · rw [fevalA, ← ha, ht]
      · refine Alike.of_feval hO (m0 := 0) fun n _ => ?_
        rw [fevalA, fevalA, ← ha]
        split
        · next h => exact absurd h ht
        · rfl
        · rfl
    all_goals exact hprop

/-- A proposition holds, and fails, where the one with the lets that the variable names replaced does. -/
theorem Naming.lets_truth (hO : O.Sound) {N : Naming} {tys : List TypeBinding} {vs : List Binding}
    (h : N.HoldsUp G O P tys vs) (e : Expr) (r : Bool) :
    (∃ m, ftruth G O P m (.Env tys vs) e = .Ok r) ↔ ∃ m, ftruth G O P m (.Env tys vs) (N.lets e) = .Ok r :=
  have h := Naming.lets_s hO _ e (Nat.lt_succ_self _) tys vs h
  ⟨h.truthTo r, h.truthOf r⟩

end

end Inox
