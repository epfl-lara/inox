/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SplitCheck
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
# Logical steps of propositions, by the cases of their atoms

`propCases` compares two propositions as `SplitCheck.byCases` compares terms: it evaluates the
connectives of propositions from left to right, and tells the cases of an atom apart only where they
are needed. An atom is a Boolean operand (`isB`), with the result of its value, or another
proposition such as a quantifier, which holds, fails, or does neither. So it accepts De Morgan's laws
and the like for conjunctions and disjunctions of any length, and under conditionals, assumptions and
lets.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Closures
open Inox.Simplified (Fact Res4 res4 res4_bool)
open Inox.FMono (propForm leafT)

/-- What the evaluation of the proposition `e` under the lets of `C` finds of whether it holds, given
the results `ρ` of atoms (`atomRes`). `isB` tells the terms whose values are Booleans. -/
def sevT (isB : Expr → Bool) (ρ : List (Expr × Res4)) : Nat → List (Id × Expr) → Expr → Out
  | 0, C, e => .need (.PropNot (wrapLets C e))
  | n + 1, C, e =>
    match e with
    | .PropNot a => (sevT isB ρ n C a).neg
    | .PropAnd [] => .res (.val true)
    | .PropAnd (a :: es) => (sevT isB ρ n C a).cond (sevT isB ρ n C (.PropAnd es)) (.res (.val false))
    | .PropOr [] => .res (.val false)
    | .PropOr (a :: es) => (sevT isB ρ n C a).cond (.res (.val true)) (sevT isB ρ n C (.PropOr es))
    | .PropImplies a b => (sevT isB ρ n C a).cond (sevT isB ρ n C b) (.res (.val true))
    | .PropIf c a b => (sevT isB ρ n C c).cond (sevT isB ρ n C a) (sevT isB ρ n C b)
    | .PropEquals a b => (sevT isB ρ n C a).cond (sevT isB ρ n C b) (sevT isB ρ n C b).neg
    | .Let x v a =>
      let d := wrapLets C (.Let x v (.BooleanLiteral true))
      (atomOut ρ d).cond (sevT isB ρ n ((x, v) :: C) a) (.need d)
    | .IfExpr c a b => (sev ρ n true C c).cond (sevT isB ρ n C a) (sevT isB ρ n C b)
    | .Assume p a => (sev ρ n true C p).cond (sevT isB ρ n C a) (.res .stuck)
    | e => if isB (wrapLets C e) then sev ρ n true C e else atomOut ρ (.PropNot (wrapLets C e))

/-- Whether `t'` holds and fails where `t` does and the facts `Fs` hold, by the cases of their
atoms. -/
def propCases (poss : Expr → List Res4) (isB : Expr → Bool) (Fs : List Expr) (t t' : Expr) : Bool :=
  (casesFrom poss (fun ρ => (sevT isB ρ 1000 [] t).sameAs false (sevT isB ρ 1000 [] t'))
    (fun ρ => factLeaf (sev ρ 1000 true []) Fs) 200 [] 4000).isSome

section
variable {O : Oracle} {P : Program}

/-- Whether `e` holds with enough fuel. -/
def Truth (O : Oracle) (P : Program) (env : Env) (e : Expr) (r : Res4) : Prop :=
  ∃ K, ∀ k, K ≤ k → truth4 (ftruth noGraph O P k env e) = r

theorem truth4_ok {r : Result Bool} {b : Bool} : truth4 r = .val b ↔ r = .Ok b := by
  cases r <;> simp [truth4]

theorem truth4_stuck {r : Result Bool} : truth4 r = .stuck ↔ r = .Stuck := by
  cases r <;> simp [truth4]

theorem truth4_oof {r : Result Bool} : truth4 r = .oof ↔ r = .OutOfFuel := by
  cases r <;> simp [truth4]

/-- A term whose value is that of `a` holds where `a` does. -/
theorem truth_leaf {E E' : Env} {d a : Expr} (hd : propForm d = false)
    (h : ∃ K, ∀ k, K ≤ k → feval noGraph O P k E d = feval noGraph O P k E' a) (r : Res4) :
    Truth O P E d r ↔ Truth O P E' a r := by
  obtain ⟨K, hK⟩ := h
  have e1 : ∀ k, K ≤ k → 0 < k → ftruth noGraph O P k E d =
      if propForm a then ftruth noGraph O P (k - 1) E' a else ftruth noGraph O P k E' a := by
    intro k hk h0
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hd, hK k hk]
    by_cases ha : propForm a = true
    · have h0 : ¬ k ≤ 0 := by omega
      rw [ite_eq_left ha, Inox.FMono.feval_propForm ha]
      simp only [leafT, ha, h0, ↓reduceIte]
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
    · rw [ite_eq_right ha, Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simpa using ha)]
  constructor <;> rintro ⟨N, hN⟩
  · refine ⟨max (max K N) 1, fun k hk => ?_⟩
    cases ha : propForm a
    · have := hN k (by omega)
      rwa [e1 k (by omega) (by omega), ha] at this
    · have := hN (k + 1) (by omega)
      rw [e1 (k + 1) (by omega) (by omega), ha] at this
      simpa using this
  · refine ⟨max (max K N) 1 + 1, fun k hk => ?_⟩
    rw [e1 k (by omega) (by omega)]
    split
    · exact hN _ (by omega)
    · exact hN _ (by omega)

/-- A value of a proposition holds, or fails: a Boolean value, or a proposition that does in its
environment. -/
def ValT (O : Oracle) (P : Program) (v : Value) (r : Bool) : Prop :=
  match v with
  | .BoolV b => b = r
  | .PropV p env => propForm p = true ∧ ∃ m, ftruth noGraph O P m env p = .Ok r
  | _ => False

/-- What holds or fails has a value, which does. -/
theorem valT_of_truth {E : Env} {t : Expr} {n : Int} {r : Bool}
    (h : ftruth noGraph O P n E t = .Ok r) : ∃ v, feval noGraph O P n E t = .Ok v ∧ ValT O P v r := by
  cases hp : propForm t with
  | true => exact ⟨_, Inox.FMono.feval_propForm hp, hp, n, by
      rwa [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]⟩
  | false =>
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp] at h
    cases hv : feval noGraph O P n E t with
    | Ok v =>
      refine ⟨v, rfl, ?_⟩
      rw [hv] at h
      cases v with
      | BoolV b => cases h; rfl
      | PropV p env =>
        simp only [leafT] at h
        split at h
        · cases h
        · split at h
          · next hq => exact ⟨hq, _, h⟩
          · cases h
      | _ => cases h
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h

/-- What has a value that holds or fails does. -/
theorem truth_of_valT (hO : O.Sound) {E : Env} {t : Expr} {n : Int} {v : Value} {r : Bool}
    (h : feval noGraph O P n E t = .Ok v) (hv : ValT O P v r) :
    ∃ m, ftruth noGraph O P m E t = .Ok r := by
  cases hp : propForm t with
  | true =>
    rw [Inox.FMono.feval_propForm hp] at h
    cases h
    obtain ⟨-, m, hm⟩ := hv
    exact ⟨m, by rwa [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hm⟩
  | false =>
    cases v with
    | BoolV b => cases hv; exact ⟨n, by rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp, h]; rfl⟩
    | PropV p env =>
      obtain ⟨hq, m, hm⟩ := hv
      refine ⟨max n (max m 0 + 1), ?_⟩
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp,
        (Inox.FMono.feval_mono_all hO (Int.le_max_left _ _) _ _).ok h]
      simp only [leafT]
      rw [ite_eq_right (by omega), ite_eq_left hq]
      exact truth_up hO (by omega) hm
    | _ => exact hv.elim

/-- A term that has the value of `t` holds and fails where `t` does. -/
theorem truth_val (hO : O.Sound) {E E' : Env} {t t' : Expr} {n : Int} {r : Bool}
    (hv : ∀ v, feval noGraph O P n E t = .Ok v → ∃ m, feval noGraph O P m E' t' = .Ok v)
    (ht : ftruth noGraph O P n E t = .Ok r) : ∃ m, ftruth noGraph O P m E' t' = .Ok r := by
  obtain ⟨v, h, hr⟩ := valT_of_truth ht
  obtain ⟨m, hm⟩ := hv v h
  exact truth_of_valT hO hm hr

/-- What the evaluation finds of whether `e` holds is right. -/
def Out.Tells (O : Oracle) (P : Program) (env : Env) (e : Expr) : Out → Prop
  | .need _ => True
  | .term _ => False
  | .res q => Truth O P env e q

/-- The terms under the lets of `C` have in `env` the results that they have in `env'`, with enough
fuel. -/
structure LetsT (O : Oracle) (P : Program) (env env' : Env) (C : List (Id × Expr)) : Prop where
  val : ∃ K, ∀ k, K ≤ k → UnderLets O P k env env' C
  truth : ∀ e r, Truth O P env (wrapLets C e) r → Truth O P env' e r

theorem truth_and {E : Env} {a : Expr} {es : List Expr} {c : Bool} (h : Truth O P E a (.val c))
    {r : Res4} (hr : if c then Truth O P E (.PropAnd es) r else r = .val false) :
    Truth O P E (.PropAnd (a :: es)) r := by
  obtain ⟨K, hK⟩ := h
  cases c
  · refine ⟨K, fun k hk => ?_⟩
    simp only [ftruthA, ftruth_allA, truth4_ok.1 (hK k hk)]
    rw [show r = .val false by simpa using hr]
    rfl
  · obtain ⟨N, hN⟩ : Truth O P E (.PropAnd es) r := by simpa using hr
    refine ⟨max K N, fun k hk => ?_⟩
    have := hN k (by omega)
    simp only [ftruthA] at this
    simp only [ftruthA, ftruth_allA, truth4_ok.1 (hK k (by omega)), ↓reduceDIte]
    exact this

theorem truth_or {E : Env} {a : Expr} {es : List Expr} {c : Bool} (h : Truth O P E a (.val c))
    {r : Res4} (hr : if c then r = .val true else Truth O P E (.PropOr es) r) :
    Truth O P E (.PropOr (a :: es)) r := by
  obtain ⟨K, hK⟩ := h
  cases c
  · obtain ⟨N, hN⟩ : Truth O P E (.PropOr es) r := by simpa using hr
    refine ⟨max K N, fun k hk => ?_⟩
    have := hN k (by omega)
    simp only [ftruthA] at this
    simp only [ftruthA, ftruth_anyA, truth4_ok.1 (hK k (by omega)), Bool.false_eq_true, ↓reduceDIte]
    exact this
  · refine ⟨K, fun k hk => ?_⟩
    simp only [ftruthA, ftruth_anyA, truth4_ok.1 (hK k hk), ↓reduceDIte]
    rw [show r = .val true by simpa using hr]
    rfl

/-- What the evaluation finds after a condition that holds or fails, or does neither. -/
theorem tells_cond {E : Env} {a e : Expr} {o tt ff : Out} (h : o.Tells O P E a)
    (h1 : Truth O P E a (.val true) → tt.Tells O P E e)
    (h2 : Truth O P E a (.val false) → ff.Tells O P E e)
    (h3 : ∀ k, ftruth noGraph O P k E a = .Stuck → ftruth noGraph O P k E e = .Stuck)
    (h4 : ∀ k, ftruth noGraph O P k E a = .OutOfFuel → ftruth noGraph O P k E e = .OutOfFuel) :
    (o.cond tt ff).Tells O P E e := by
  cases o with
  | need a => trivial
  | term a => trivial
  | res q =>
    cases q with
    | val b => cases b; exact h2 h; exact h1 h
    | stuck =>
      obtain ⟨K, hK⟩ := h
      exact ⟨K, fun k hk => truth4_stuck.2 (h3 k (truth4_stuck.1 (hK k hk)))⟩
    | oof =>
      obtain ⟨K, hK⟩ := h
      exact ⟨K, fun k hk => truth4_oof.2 (h4 k (truth4_oof.1 (hK k hk)))⟩

/-- What the evaluation finds after a Boolean condition. -/
theorem tells_condB {E : Env} {c e : Expr} {o tt ff : Out} {K : Int} (hp : propForm e = false)
    (hc : ∀ q, o = .res q → ∀ k, K ≤ k → res4 (feval noGraph O P k E c) = q)
    (h1 : (∀ k, K ≤ k → feval_bool noGraph O P k E c = .Ok true) → tt.Tells O P E e)
    (h2 : (∀ k, K ≤ k → feval_bool noGraph O P k E c = .Ok false) → ff.Tells O P E e)
    (h3 : ∀ k, feval_bool noGraph O P k E c = .Stuck → feval noGraph O P k E e = .Stuck)
    (h4 : ∀ k, feval_bool noGraph O P k E c = .OutOfFuel → feval noGraph O P k E e = .OutOfFuel) :
    (o.cond tt ff).Tells O P E e := by
  have hb : ∀ q, o = .res q → ∀ k, K ≤ k → (match feval_bool noGraph O P k E c with
      | .Ok b => Res4.val b
      | .Stuck => .stuck
      | .OutOfFuel => .oof) = q := fun q ho k hk => by
    have := hc q ho k hk
    rw [res4_bool] at this
    exact this
  cases o with
  | need a => trivial
  | term a => trivial
  | res q =>
    have hb := hb q rfl
    cases q with
    | val b =>
      have : ∀ k, K ≤ k → feval_bool noGraph O P k E c = .Ok b := fun k hk => by
        have := hb k hk
        cases hv : feval_bool noGraph O P k E c <;> simp_all
      cases b; exact h2 this; exact h1 this
    | stuck =>
      refine ⟨K, fun k hk => ?_⟩
      have := hb k hk
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp, h3 k (by
        cases hv : feval_bool noGraph O P k E c <;> simp_all)]
      rfl
    | oof =>
      refine ⟨K, fun k hk => ?_⟩
      have := hb k hk
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp, h4 k (by
        cases hv : feval_bool noGraph O P k E c <;> simp_all)]
      rfl

theorem tells_neg {E : Env} {a e : Expr} {o : Out} (h : o.Tells O P E a)
    (hr : ∃ K, ∀ k, K ≤ k → truth4 (ftruth noGraph O P k E e) = (truth4 (ftruth noGraph O P k E a)).not) :
    o.neg.Tells O P E e := by
  cases o with
  | need a => trivial
  | term a => trivial
  | res q =>
    obtain ⟨K, hK⟩ := h
    obtain ⟨N, hN⟩ := hr
    exact ⟨max K N, fun k hk => by rw [hN k (by omega), hK k (by omega)]⟩

/-- A result that the evaluation of `e` finds is that of a term which holds where `e` does. -/
theorem Out.Tells.imp {E E' : Env} {a e : Expr} {o : Out} (h : o.Tells O P E a)
    (hr : ∀ q, Truth O P E a q → Truth O P E' e q) : o.Tells O P E' e := by
  cases o with
  | need a => trivial
  | term a => exact h
  | res q => exact hr q h

theorem sevT_tells (hO : O.Sound) {isB : Expr → Bool} {ρ : List (Expr × Res4)} {env : Env}
    (hρ : ∀ p ∈ ρ, SettlesTo O P env p.1 p.2)
    (hB : ∀ e, isB e = true → ∀ k v, feval noGraph O P k env e = .Ok v → ∃ b, v = .BoolV b) :
    ∀ (n : Nat) (C : List (Id × Expr)) (e : Expr) (env' : Env), LetsT O P env env' C →
      (sevT isB ρ n C e).Tells O P env' e := by
  obtain ⟨K0, hK0⟩ := settles_all hρ
  -- Boolean conditions
  have bool : ∀ (n : Nat) (C : List (Id × Expr)) (c : Expr) (env' : Env), LetsT O P env env' C →
      ∃ K, ∀ q, sev ρ n true C c = .res q → ∀ k, K ≤ k → res4 (feval noGraph O P k env' c) = q := by
    intro n C c env' hC
    obtain ⟨K, hK⟩ := hC.val
    refine ⟨max K0 K, fun q hq k hk => ?_⟩
    have := sev_good (hK0 k (by omega)) n true C c env' (hK k (by omega))
    rw [hq] at this
    simpa [Out.Good] using this
  have noTerm : ∀ {n : Nat} {C : List (Id × Expr)} {c : Expr} {env' : Env}, LetsT O P env env' C →
      ∀ d, sev ρ n true C c ≠ .term d := by
    intro n C c env' hC d hd
    obtain ⟨K, hK⟩ := hC.val
    have := sev_good (hK0 (max K0 K) (by omega)) n true C c env' (hK _ (by omega))
    rw [hd] at this
    exact absurd this.1 (by simp)
  intro n
  induction n with
  | zero => intro C e env' _; trivial
  | succ n ih =>
    intro C e env' hC
    unfold sevT
    split
    · next a =>
      refine tells_neg (ih C a env' hC) ⟨0, fun k _ => ?_⟩
      simp only [ftruthA]
      cases ftruth noGraph O P k env' a <;> rfl
    · exact ⟨0, fun k _ => by simp [ftruthA, ftruth_allA, truth4]⟩
    · next a es =>
      refine tells_cond (ih C a env' hC) (fun h => (ih C (.PropAnd es) env' hC).imp fun q hq =>
        truth_and h (by simpa using hq)) (fun h => truth_and h (by simp)) (fun k h => ?_) fun k h => ?_ <;>
        simp only [ftruthA, ftruth_allA, h]
    · exact ⟨0, fun k _ => by simp [ftruthA, ftruth_anyA, truth4]⟩
    · next a es =>
      refine tells_cond (ih C a env' hC) (fun h => truth_or h (by simp)) (fun h =>
        (ih C (.PropOr es) env' hC).imp fun q hq => truth_or h (by simpa using hq))
        (fun k h => ?_) fun k h => ?_ <;>
        simp only [ftruthA, ftruth_anyA, h]
    · next a b =>
      refine tells_cond (ih C a env' hC) (fun h => (ih C b env' hC).imp fun q hq => ?_) (fun h => ?_)
        (fun k h => ?_) fun k h => ?_
      · obtain ⟨K, hK⟩ := h
        obtain ⟨N, hN⟩ := hq
        exact ⟨max K N, fun k hk => by
          simp only [ftruthA, truth4_ok.1 (hK k (by omega)), ↓reduceDIte]; exact hN k (by omega)⟩
      · obtain ⟨K, hK⟩ := h
        exact ⟨K, fun k hk => by
          simp only [ftruthA, truth4_ok.1 (hK k hk), Bool.false_eq_true, ↓reduceDIte]; rfl⟩
      all_goals simp only [ftruthA, h]
    · next c a b =>
      refine tells_cond (ih C c env' hC) (fun h => (ih C a env' hC).imp fun q hq => ?_)
        (fun h => (ih C b env' hC).imp fun q hq => ?_) (fun k h => ?_) fun k h => ?_
      · obtain ⟨K, hK⟩ := h
        obtain ⟨N, hN⟩ := hq
        exact ⟨max K N, fun k hk => by
          simp only [ftruthA, truth4_ok.1 (hK k (by omega)), ↓reduceDIte]; exact hN k (by omega)⟩
      · obtain ⟨K, hK⟩ := h
        obtain ⟨N, hN⟩ := hq
        exact ⟨max K N, fun k hk => by
          simp only [ftruthA, truth4_ok.1 (hK k (by omega)), Bool.false_eq_true, ↓reduceDIte]
          exact hN k (by omega)⟩
      all_goals simp only [ftruthA, h]
    · next a b =>
      refine tells_cond (ih C a env' hC) (fun h => (ih C b env' hC).imp fun q hq => ?_)
        (fun h => tells_neg (ih C b env' hC) ?_) (fun k h => ?_) fun k h => ?_
      · obtain ⟨K, hK⟩ := h
        obtain ⟨N, hN⟩ := hq
        refine ⟨max K N, fun k hk => ?_⟩
        rw [← hN k (by omega)]
        simp only [ftruthA, truth4_ok.1 (hK k (by omega))]
        cases ftruth noGraph O P k env' b <;> simp [truth4]
      · obtain ⟨K, hK⟩ := h
        refine ⟨K, fun k hk => ?_⟩
        simp only [ftruthA, truth4_ok.1 (hK k hk)]
        cases ftruth noGraph O P k env' b <;> simp [truth4, Res4.not]
      all_goals simp only [ftruthA, h]
    · next x v a =>
      -- the value of the let is defined or not
      dsimp only
      obtain ⟨K, hK⟩ := hC.val
      have hd := fun k (hk : max K0 K ≤ k) => atom_good (hK0 k (by omega))
        (a := wrapLets C (.Let x v (.BooleanLiteral true))) (wrapLets_neg rfl)
      generalize hod : atomOut ρ (wrapLets C (.Let x v (.BooleanLiteral true))) = od at hd ⊢
      have hd' : ∀ q, od = .res q → ∀ k, max K0 K ≤ k →
          res4 (feval noGraph O P k env' (.Let x v (.BooleanLiteral true))) = q := by
        intro q hq k hk
        have := hd k hk
        subst hq
        rw [hK k (by omega)] at this
        simpa [Out.Good] using this
      cases od with
      | need a => trivial
      | term a => trivial
      | res q =>
        have hd := hd' q rfl
        cases q with
        | val c =>
          cases c
          · trivial
          · have hv : ∀ k, max K0 K ≤ k → ∃ w, feval noGraph O P k env' v = .Ok w := by
              intro k hk
              have := hd k hk
              simp only [fevalA] at this
              cases hv : feval noGraph O P k env' v with
              | Ok w => exact ⟨w, rfl⟩
              | Stuck => rw [hv] at this; cases this
              | OutOfFuel => rw [hv] at this; cases this
            obtain ⟨w, hw⟩ := hv _ (Int.le_refl _)
            have hconst : ∀ k, max K0 K ≤ k → feval noGraph O P k env' v = .Ok w := fun k hk =>
              (Inox.FMono.feval_mono_allA hO (Asm.Le.refl _) hk _ _).ok hw
            have hlet : ∀ b, ∀ k, max K0 K ≤ k → feval noGraph O P k env' (.Let x v b) =
                feval noGraph O P k (env_bind env' x w) b := fun b k hk => by
              simp only [fevalA, hconst k hk]
            refine Out.Tells.imp (ih ((x, v) :: C) a (env_bind env' x w) ⟨⟨max K0 K, fun k hk e => ?_⟩,
              fun e r h => ?_⟩) fun q hq => (truth_leaf rfl ⟨_, hlet a⟩ q).2 hq
            · simp only [wrapLets]
              rw [hK k (by omega), bindIn_eval (hconst k hk)]
            · refine (truth_leaf rfl ⟨_, hlet e⟩ r).1 ?_
              have h := hC.truth _ r h
              have hb : ∀ k, max K0 K ≤ k → feval noGraph O P k env' (.Let x v e) =
                  feval noGraph O P k env' (bindIn x v e) := fun k hk => by
                rw [hlet e k hk, bindIn_eval (hconst k hk)]
              exact (truth_leaf rfl ⟨_, hb⟩ r).2 h
        | stuck =>
          refine ⟨max K0 K, fun k hk => ?_⟩
          have := hd k hk
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl]
          simp only [fevalA] at this ⊢
          cases hv : feval noGraph O P k env' v <;> rw [hv] at this <;> first | rfl | cases this
        | oof =>
          refine ⟨max K0 K, fun k hk => ?_⟩
          have := hd k hk
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl]
          simp only [fevalA] at this ⊢
          cases hv : feval noGraph O P k env' v <;> rw [hv] at this <;> first | rfl | cases this
    · next c a b =>
      obtain ⟨K, hK⟩ := bool n C c env' hC
      refine tells_condB (K := K) rfl hK (fun h => (ih C a env' hC).imp fun q hq =>
          (truth_leaf rfl ⟨K, fun k hk => ?_⟩ q).2 hq)
        (fun h => (ih C b env' hC).imp fun q hq => (truth_leaf rfl ⟨K, fun k hk => ?_⟩ q).2 hq)
        (fun k h => ?_) fun k h => ?_
      · simp only [fevalA, h k hk, ↓reduceDIte]
      · simp only [fevalA, h k hk, Bool.false_eq_true, ↓reduceDIte]
      all_goals simp only [fevalA, h]
    · next p a =>
      obtain ⟨K, hK⟩ := bool n C p env' hC
      refine tells_condB (K := K) rfl hK (fun h => (ih C a env' hC).imp fun q hq =>
          (truth_leaf rfl ⟨K, fun k hk => ?_⟩ q).2 hq) (fun h => ⟨K, fun k hk => ?_⟩)
        (fun k h => ?_) fun k h => ?_
      · simp only [fevalA, h k hk, ↓reduceDIte]
      · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl]
        simp only [fevalA, h k hk, Bool.false_eq_true, ↓reduceDIte]
        rfl
      all_goals simp only [fevalA, h]
    · split
      · next hb =>
        obtain ⟨K, hK⟩ := bool n C e env' hC
        obtain ⟨N, hN⟩ := hC.val
        have hs := noTerm (n := n) (c := e) hC
        cases ho : sev ρ n true C e with
        | need a => trivial
        | term a => exact hs a ho
        | res q =>
          refine ⟨max K N, fun k hk => ?_⟩
          rw [Inox.Closures.truth4_of_bool fun v hv => hB _ hb k v (by rw [hN k (by omega) e]; exact hv)]
          exact hK q ho k (by omega)
      · unfold atomOut
        split
        · next p hp =>
          have he := Inox.Lowered.exprEq_eq _ _ _ (by simpa using List.find?_some hp)
          obtain ⟨K, hK⟩ := hρ p (List.mem_of_find?_eq_some hp)
          rw [he] at hK
          exact hC.truth e _ ⟨K, hK⟩
        · trivial

/-- `t'` holds and fails where `t` does. -/
theorem propCases_sound (hO : O.Sound) {poss : Expr → List Res4} {isB : Expr → Bool}
    {Fs : List Expr} {t t' : Expr} {env : Env} (hp : ∀ a r, SettlesTo O P env a r → r ∈ poss a)
    (hB : ∀ e, isB e = true → ∀ k v, feval noGraph O P k env e = .Ok v → ∃ b, v = .BoolV b)
    (hF : ∀ f ∈ Fs, ∃ K, ∀ k, K ≤ k → feval noGraph O P k env f = .Ok (.BoolV true))
    (h : propCases poss isB Fs t t' = true) {n : Int} {r : Bool}
    (ht : ftruth noGraph O P n env t = .Ok r) : ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  have hC : LetsT O P env env [] := ⟨⟨0, fun _ _ _ => rfl⟩, fun _ _ h => h⟩
  refine casesFrom_sound hO hp (fun ρ hρ h => ?_) (fun ρ hρ h => ?_) 200 [] 4000 m
    (fun _ h => by cases h) hm
  · have h1 := sevT_tells hO hρ hB 1000 [] t env hC
    have h2 := sevT_tells hO hρ hB 1000 [] t' env hC
    revert h h1 h2
    generalize sevT isB ρ 1000 [] t = o
    generalize sevT isB ρ 1000 [] t' = o'
    intro h h1 h2
    have up : ∀ k, n ≤ k → ftruth noGraph O P k env t = .Ok r := fun k hk => truth_up hO hk ht
    unfold Out.sameAs at h
    split at h
    · cases h
    · obtain ⟨K, hK⟩ := h1
      have := hK (max K n) (by omega)
      rw [up _ (by omega)] at this; cases this
    · obtain ⟨K, hK⟩ := h1
      have := hK (max K n) (by omega)
      rw [up _ (by omega)] at this; cases this
    · next v =>
      obtain ⟨K, hK⟩ := h1
      have h1 := hK (max K n) (by omega)
      rw [up _ (by omega)] at h1
      cases h1
      split at h
      · cases h
      · split at h
        · next hvw =>
          subst hvw
          obtain ⟨N, hN⟩ := h2
          exact ⟨N, truth4_ok.1 (hN N (Int.le_refl _))⟩
        · cases h
      · cases h
    · exact absurd h1 id
  · exfalso
    obtain ⟨f, hf, r, hr, hne⟩ := factLeaf_ok h
    obtain ⟨K, hK⟩ := settles_all hρ
    obtain ⟨K', hK'⟩ := hF f hf
    have h1 := sev_good (hK (max K K') (Int.le_max_left _ _)) 1000 true [] f env fun _ => rfl
    rw [hr, hK' _ (Int.le_max_right _ _)] at h1
    exact hne h1.symm

end

end Inox.Joined
