/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PredLink
public import Inox.Simplified
public import Inox.Joined.Truth
public import Inox.Joined.TruthTo
public import Inox.Joined.NeverFails
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The lowering of propositions by polarity

`PredLow` lowers a proposition of the input to one of the query of the same truth, both ways.
Where the query is simplified, it often only keeps the truth one way: an expression that holds where
the input's does (positive), or that fails where it does (negative). `PolLow.low n γ b e e'` checks
that the proposition `e` of the input, where it holds (`b = true`) or fails (`b = false`), is lowered
to a proposition `e'` of the query that does the same, in the context `γ`. The connectives take the
polarities of their operands (a negation swaps them, the premise of an implication is read both
ways); an assumption only needs its condition to hold; an assumption of `true` in the query holds
where its condition does (positive). Bindings (`Let`) of the input, of the query, or of both change
the context (`extI`, `extQ`, `extB`), and a binding of the input whose body is its variable, or
assumes it, is read as its value. The leaves are left to `L`, by polarity, and the calls of
predicates to `Lc`, whose bodies are lowered at the polarity of the call. `PolLow.sound`: where the
proposition of the input holds or fails with some fuel, the one of the query does so from some fuel
on. The proof goes as for `PredLow`: by the depths of the assumptions of the input, and the fuel of
the calls at each depth.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

/-- The body of a binding of `x` that is its value: `x`, or `x` under the assumption that `x` holds. -/
def aliasBody (x : Id) : Expr → Bool
  | .Variable y => y == x
  | .PropAssume (.Variable y) (.Variable z) => y == x && z == x
  | _ => false

/-- The body of a binding of `x` that is `x`. -/
def varBody (x : Id) : Expr → Bool
  | .Variable y => y == x
  | _ => false

/-- The literal `true`. -/
def trueLitP : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

section Truth
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem fevalA_let_inv {n : Int} {env : Env} {x : Id} {v c : Expr} {u : Value}
    (h : fevalA A G O P n env (.Let x v c) = .Ok u) :
    ∃ w, fevalA A G O P n env v = .Ok w ∧ fevalA A G O P n (env_bind env x w) c = .Ok u := by
  rw [fevalA] at h
  split at h
  · next w hw => exact ⟨w, hw, h⟩
  · cases h
  · cases h

/-- A binding that holds or fails binds its variable to a value, and its body holds or fails so
with the same fuel. -/
theorem ftruthA_let_inv (hO : O.Sound) (hAL : Inox.FLocal.ALocal A) {n : Int} {env : Env} {x : Id}
    {v c : Expr} {r : Bool} (h : ftruthA A G O P n env (.Let x v c) = .Ok r) :
    ∃ w, fevalA A G O P n env v = .Ok w ∧ ftruthA A G O P n (env_bind env x w) c = .Ok r := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl] at h
  cases hv : fevalA A G O P n env (.Let x v c) with
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h
  | Ok u =>
    rw [hv] at h
    obtain ⟨w, hw, hc⟩ := fevalA_let_inv hv
    refine ⟨w, hw, ?_⟩
    cases hf : propForm c
    · rw [ftruthA_leaf _ _ _ _ _ _ hf, hc]; exact h
    · rw [feval_propForm hf] at hc
      cases hc
      simp only [leafT] at h
      by_cases hn : n ≤ 0
      · simp only [hn, ↓reduceIte] at h; cases h
      simp only [hn, hf, ↓reduceIte] at h
      rw [Inox.FLocal.ftruth_capture hAL] at h
      exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : n - 1 ≤ n) c _).ok h

/-- A binding whose body is its variable, or assumes it, holds or fails as its value does, with
the same fuel or less. -/
theorem ftruthA_alias_inv (hO : O.Sound) (hAL : Inox.FLocal.ALocal A) {n : Int} {env : Env}
    {x : Id} {v c : Expr} (hc : aliasBody x c = true) {r : Bool}
    (h : ftruthA A G O P n env (.Let x v c) = .Ok r) :
    ∃ n', n' ≤ n ∧ ftruthA A G O P n' env v = .Ok r := by
  obtain ⟨w, hw, hb⟩ := ftruthA_let_inv hO hAL h
  have hvar : ftruthA A G O P n (env_bind env x w) (.Variable x) = .Ok r := by
    cases c with
    | Variable y =>
      simp only [aliasBody, beq_iff_eq] at hc; subst hc; exact hb
    | PropAssume p z =>
      cases p with
      | Variable y =>
        cases z with
        | Variable z =>
          simp only [aliasBody, Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact (ftruthA_propAssume_inv hO hAL hb).2
        | _ => simp [aliasBody] at hc
      | _ => simp [aliasBody] at hc
    | _ => simp [aliasBody] at hc
  have hl : fevalA A G O P n (env_bind env x w) (.Variable x) = .Ok w := by
    rw [fevalA]; cases env; simp [env_bind, env_vars, lookup_var]
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, hl] at hvar
  cases hf : propForm v
  · exact ⟨n, le_refl n, by rw [ftruthA_leaf _ _ _ _ _ _ hf, hw]; exact hvar⟩
  · rw [feval_propForm hf] at hw
    cases hw
    simp only [leafT] at hvar
    by_cases hn : n ≤ 0
    · simp only [hn, ↓reduceIte] at hvar; cases hvar
    simp only [hn, hf, ↓reduceIte] at hvar
    rw [Inox.FLocal.ftruth_capture hAL] at hvar
    exact ⟨n - 1, by omega, hvar⟩

/-- A binding whose body is its variable, or assumes it, has the value of the variable. -/
theorem fevalA_alias_inv {n : Int} {env : Env} {x : Id} {v c : Expr} (hc : aliasBody x c = true)
    {u : Value} (h : fevalA A G O P n env (.Let x v c) = .Ok u) : fevalA A G O P n env v = .Ok u := by
  obtain ⟨w, hw, hb⟩ := fevalA_let_inv h
  have hl : fevalA A G O P n (env_bind env x w) (.Variable x) = .Ok w := by
    rw [fevalA]; cases env; simp [env_bind, env_vars, lookup_var]
  have hvar : fevalA A G O P n (env_bind env x w) (.Variable x) = .Ok u := by
    unfold aliasBody at hc
    split at hc
    · rw [beq_iff_eq] at hc; subst hc; exact hb
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact (fevalA_propAssume_inv hb).2
    · cases hc
  rw [hl] at hvar
  rw [hw, hvar]

/-- A binding whose variable isn't free in its body has the value of its body. -/
theorem fevalA_let_unused (hAL : Inox.FLocal.ALocal A) {n : Int} {env : Env} {x : Id} {v c : Expr}
    (hx : occurs_free x c = false) {u : Value} (h : fevalA A G O P n env (.Let x v c) = .Ok u) :
    fevalA A G O P n env c = .Ok u := by
  obtain ⟨w, -, hb⟩ := fevalA_let_inv h
  cases env with
  | Env tys vars =>
    rw [← hb]
    refine ((Inox.FLocal.flocal_all hAL _).1 c (Nat.lt_succ_self _) n tys _ _ ?_).symm
    intro z hz
    show lookup_var (.Binding x w :: vars) z = lookup_var vars z
    rw [lookup_var]
    split
    · next hzx => subst hzx; simp [hx] at hz
    · rfl

/-- A binding of the query holds or fails as its body does, where its value is that of the
variable. -/
theorem ftruth_let_intro (hO : O.Sound) {m : Int} (hm : 0 < m) {env : Env} {x : Id} {v c : Expr}
    {w : Value} {r : Bool} (hv : feval G O P m env v = .Ok w)
    (h : ftruth G O P (m - 1) (env_bind env x w) c = .Ok r) :
    ftruth G O P m env (.Let x v c) = .Ok r := by
  have hr := ftruthA_read hO Inox.FLocal.asmC_local h
  rw [ftruthA_leaf _ _ _ _ _ _ rfl]
  have hfe : fevalA (asmC G O P) G O P m env (.Let x v c) =
      fevalA (asmC G O P) G O P m (env_bind env x w) c := by
    rw [fevalA, hv]
  rw [hfe]
  cases hc : fevalA (asmC G O P) G O P (m - 1) (env_bind env x w) c with
  | Stuck => rw [hc] at hr; cases hr
  | OutOfFuel => rw [hc] at hr; cases hr
  | Ok u =>
    rw [hc] at hr
    rw [(feval_mono_all hO (by omega : m - 1 ≤ m) c _).ok hc]
    simpa only [show ¬ m ≤ 0 by omega, ↓reduceIte] using hr

theorem ftruth_true_lit {m : Int} {env : Env} :
    ftruth G O P m env (.BooleanLiteral true) = .Ok true := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA]; rfl

theorem ftruth_lit {m : Int} {env : Env} {l : Bool} :
    ftruth G O P m env (.BooleanLiteral l) = .Ok l := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA]; rfl

/-- An expression whose value is a Boolean holds or fails as that Boolean, with the same fuel. -/
theorem ftruthA_of_bool {n : Int} {env : Env} {e : Expr} {t : Bool}
    (h : fevalA A G O P n env e = .Ok (.BoolV t)) : ftruthA A G O P n env e = .Ok t := by
  cases hf : propForm e
  · rw [ftruthA_leaf _ _ _ _ _ _ hf, h]; rfl
  · rw [feval_propForm hf] at h; cases h

/-- A conditional that evaluates to a value: its condition evaluates to a Boolean, and the branch
that it chooses to that value, with the same fuel. -/
theorem fevalA_ifExpr_inv {n : Int} {env : Env} {c a d : Expr} {v : Value}
    (h : fevalA A G O P n env (.IfExpr c a d) = .Ok v) :
    ∃ t, fevalA A G O P n env c = .Ok (.BoolV t) ∧
      fevalA A G O P n env (if t then a else d) = .Ok v := by
  rw [fevalA] at h
  unfold feval_boolA at h
  cases hc : fevalA A G O P n env c with
  | Stuck => rw [hc] at h; cases h
  | OutOfFuel => rw [hc] at h; cases h
  | Ok w =>
    rw [hc] at h
    cases w with
    | BoolV t =>
      refine ⟨t, rfl, ?_⟩
      cases t <;> simpa using h
    | _ => cases h

/-- An assumption that evaluates to `v` has a condition that is `true` and a body that evaluates
to `v`. -/
theorem fevalA_assume_inv {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {a b : Expr} {v : Value} (h : fevalA A G O P n env (.Assume a b) = .Ok v) :
    fevalA A G O P n env a = .Ok (.BoolV true) ∧ fevalA A G O P n env b = .Ok v := by
  simp only [fevalA] at h
  unfold feval_boolA at h
  cases ha : fevalA A G O P n env a with
  | Ok va =>
    rw [ha] at h
    cases va with
    | BoolV ba =>
      cases ba with
      | true => simp only [↓reduceDIte] at h; exact ⟨rfl, h⟩
      | false => simp at h
    | _ => simp at h
  | Stuck => rw [ha] at h; cases h
  | OutOfFuel => rw [ha] at h; cases h

/-- A call that evaluates to a value has positive fuel, and its arguments evaluate to values. -/
theorem fevalA_call_inv {n : Int} {env : Env} {f : Id} {tps : List Ty} {args : List Expr}
    {v : Value} (h : fevalA A G O P n env (.FunctionInvocation f tps args) = .Ok v) :
    ∃ vs, feval_listA A G O P n env args = .Ok vs ∧
      fcallA A G O P n f tps (env_types env) vs = .Ok v := by
  rw [fevalA] at h
  split at h
  · next vs hvs => exact ⟨vs, hvs, h⟩
  · cases h
  · cases h

end Truth

/-- The forms of the query read as conditionals `(c', a', d')`, of the truth of `if c' then a' else
d'`: `PropIf c' a' d'`, `PropImplies c' a'` and `PropOr [PropNot c', a']` (where `d'` is `true`),
`PropAnd [c', a']` (where `d'` is `false`), and `PropOr [c', a']` (where `a'` is `true`). -/
def qIf : Expr → Option (Expr × Expr × Expr)
  | .PropIf c a d => some (c, a, d)
  | .PropImplies c a => some (c, a, .BooleanLiteral true)
  | .PropOr [.PropNot c, a] => some (c, a, .BooleanLiteral true)
  | .PropOr [.Not c, a] => if Inox.Simplified.boolShaped 1000 c then some (c, a, .BooleanLiteral true)
      else some (.Not c, .BooleanLiteral true, a)
  | .PropAnd [c, a] => some (c, a, .BooleanLiteral false)
  | .PropOr [c, a] => some (c, .BooleanLiteral true, a)
  | _ => none

section QIf
variable {G : Graph} {O : Oracle} {P : Program}

theorem evAt_lit_inv {env : Env} {l b : Bool}
    (h : EvAt (fun m => ftruth G O P m env (.BooleanLiteral l)) b) : b = l := by
  obtain ⟨N, hN⟩ := h
  have := hN N (le_refl _)
  beta_reduce at this
  rw [ftruth_lit] at this
  cases this; rfl

/-- The negation of an expression of Boolean shape holds where the expression fails, and fails
where it holds. -/
theorem ftruth_not_of {A : Asm} {m : Int} {env : Env} {c : Expr} {t : Bool}
    (hs : Inox.Simplified.boolShaped 1000 c = true) (h : ftruthA A G O P m env c = .Ok t) :
    ftruthA A G O P m env (.Not c) = .Ok (!t) := by
  have hf : Inox.FMono.propForm c = false := by
    cases c <;> first | rfl | (exfalso; simp [Inox.Simplified.boolShaped] at hs)
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf] at h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (e := .Not c) rfl]
  cases hv : fevalA A G O P m env c with
  | Ok v =>
    obtain ⟨x, rfl⟩ := Inox.Simplified.boolShaped_bool m env 1000 c hs hv
    rw [hv] at h
    simp only [Inox.FMono.leafT] at h
    cases h
    simp [fevalA, feval_boolA, hv, Inox.FMono.leafT]
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h

/-- A form of the query read as a conditional holds or fails as the branch that its condition
chooses does. -/
theorem qIf_sound {e' c' a' d' : Expr} {env : Env} (h : qIf e' = some (c', a', d')) {t b : Bool}
    (hc : EvAt (fun m => ftruth G O P m env c') t)
    (hbr : EvAt (fun m => ftruth G O P m env (if t then a' else d')) b) :
    EvAt (fun m => ftruth G O P m env e') b := by
  obtain ⟨N, hN⟩ := hc.both hbr
  have key : ∀ m, N ≤ m → ftruth G O P m env c' = .Ok t ∧
      ftruth G O P m env (if t then a' else d') = .Ok b := hN
  unfold qIf at h
  split at h <;> (try split at h) <;> cases h
  · -- PropIf
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, (key m hm).1]; cases t <;> simpa using (key m hm).2⟩
  · -- PropImplies
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, (key m hm).1]
      cases t
      · have := (key m hm).2; simp only [Bool.false_eq_true, ↓reduceIte, ftruth_lit] at this
        cases this; rfl
      · simpa using (key m hm).2⟩
  · -- PropOr [PropNot c', a']
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, ftruth_anyA, ftruthA, (key m hm).1]
      cases t
      · have := (key m hm).2; simp only [Bool.false_eq_true, ↓reduceIte, ftruth_lit] at this
        cases this; rfl
      · have h2 := (key m hm).2
        simp only [↓reduceIte] at h2
        simp only [Bool.not_true]
        rw [ftruth_anyA, h2, ftruth_anyA]; cases b <;> rfl⟩
  · -- PropOr [Not c', a'], where c' is of Boolean shape
    rename_i hs
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, ftruth_anyA, ftruth_not_of hs (key m hm).1]
      cases t
      · have := (key m hm).2; simp only [Bool.false_eq_true, ↓reduceIte, ftruth_lit] at this
        cases this; rfl
      · have h2 := (key m hm).2
        simp only [↓reduceIte] at h2
        simp only [Bool.not_true]
        rw [ftruth_anyA, h2, ftruth_anyA]; cases b <;> rfl⟩
  · -- PropOr [Not c', a'], otherwise
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, ftruth_anyA, (key m hm).1]
      cases t
      · have h2 := (key m hm).2
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        rw [ftruth_anyA, h2, ftruth_anyA]; cases b <;> rfl
      · have := (key m hm).2; simp only [↓reduceIte, ftruth_lit] at this
        cases this; rfl⟩
  · -- PropAnd [c', a']
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, ftruth_allA, (key m hm).1]
      cases t
      · have := (key m hm).2; simp only [Bool.false_eq_true, ↓reduceIte, ftruth_lit] at this
        cases this; rfl
      · have h2 := (key m hm).2
        simp only [↓reduceIte] at h2
        rw [ftruth_allA, h2, ftruth_allA]; cases b <;> rfl⟩
  · -- PropOr [c', a']
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, ftruth_anyA, (key m hm).1]
      cases t
      · have h2 := (key m hm).2
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        rw [ftruth_anyA, h2, ftruth_anyA]; cases b <;> rfl
      · have := (key m hm).2; simp only [↓reduceIte, ftruth_lit] at this
        cases this; rfl⟩

end QIf

/-- The lowering of propositions by polarity, in contexts of type `C` that relate the environments
of the input and of the query (`Inv`): leaves of each polarity (`L`), calls of predicates (`Lc`),
conditions of assumptions of the query that hold (`Gq`), the contexts under bindings of the
input (`extI`), of the query (`extQ`) and of both (`extB`), the calls that the query unfolds
(`U`: the context of the parameters of the function that the call calls, and its body), and the
conditions of assumptions of the input that the lowering may drop (`Di`, all by default). -/
structure PolLow (C : Type) where
  Inv : C → Env → Env → Prop
  L : C → Bool → Expr → Expr → Bool
  Lc : C → Bool → Expr → Expr → Bool
  Gq : C → Expr → Bool
  extI : C → Id → Expr → Option C
  extQ : C → Id → Expr → Option C
  extB : C → Id → Expr → Id → Expr → Option C
  U : C → Expr → Option (C × Expr) := fun _ _ => none
  Di : C → Expr → Bool := fun _ _ => true

namespace PolLow
variable {C : Type}

mutual
/-- Whether the proposition `e` of the input, where it holds (`b`) or fails (`!b`), is lowered to
the proposition `e'` of the query, which does so too, in the context `γ`. A call that `U` unfolds
is lowered as its body is (`blow`), with less fuel. An assumption of the input may be lowered to the
conjunction of its condition and its body, and a binding of the input whose variable its body
doesn't read as its body. -/
def low (K : PolLow C) : Nat → C → Bool → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, γ, b, e, e' => K.L γ b e e' ||
    (K.Lc γ b e e' || (match K.U γ e with
      | some q => blow K n q.1 b q.2 e'
      | none => false)) ||
    (match e, e' with
      | .PropNot a, .PropNot a' => low K n γ (!b) a a'
      -- a negation that fails, as the Boolean negation of the assumption of what holds
      | .PropNot a, .Not (.PropAssume p' c') => !b && trueLitP c' && low K n γ true a p'
      | .PropAnd ps, .PropAnd ps' =>
        lows K n γ true ps ps' && (b || lows K n γ false ps ps')
      | .PropOr ps, .PropOr ps' =>
        lows K n γ false ps ps' && (!b || lows K n γ true ps ps')
      | .PropImplies a c, .PropImplies a' c' =>
        low K n γ true a a' && low K n γ b c c' && (!b || low K n γ false a a')
      | .PropEquals a c, .PropEquals a' c' =>
        low K n γ true a a' && low K n γ false a a' && low K n γ true c c' &&
          low K n γ false c c'
      | .PropIf c a d, .PropIf c' a' d' =>
        low K n γ true c c' && low K n γ false c c' && low K n γ b a a' && low K n γ b d d'
      | .PropAssume p c, .PropAssume p' c' =>
        (low K n γ true p p' || K.Gq γ p') && low K n γ b c c'
      | .Let x v c, .Let x' v' c' => match K.extB γ x v x' v' with
        | some γ' => low K n γ' b c c'
        | none => false
      | _, _ => false) ||
    (match e with
      | .PropAssume p c => (K.Di γ p && low K n γ b c e') || (match e' with
          | .PropAnd [p', c'] => low K n γ true p p' && low K n γ b c c'
          | _ => false)
      | .Let x v c => (aliasBody x c && (b || varBody x c || K.Di γ v) && low K n γ b v e') ||
          (!occurs_free x c && low K n γ b c e') || (match K.extI γ x v with
          | some γ' => low K n γ' b c e'
          | none => false)
      | _ => false) ||
    (match e' with
      | .PropAssume p' c' => (K.Gq γ p' && low K n γ b e c') ||
          (b && trueLitP c' && low K n γ true e p')
      | .Let x' v' c' => match K.extQ γ x' v' with
        | some γ' => low K n γ' b e c'
        | none => false
      | _ => false)
/-- `low` of each proposition, at the same polarity. -/
def lows (K : PolLow C) : Nat → C → Bool → List Expr → List Expr → Bool
  | n, γ, b, e :: es, e' :: es' => low K n γ b e e' && lows K n γ b es es'
  | _, _, _, [], [] => true
  | _, _, _, _, _ => false
/-- Whether the body `e` of a predicate, where its value holds (`b`) or fails (`!b`), is lowered to
the proposition `e'` of the query, which does so too, in the context `γ`: a proposition under
assumptions lowered by `low`, a leaf of `L`, a call of `Lc` or that `U` unfolds, a Boolean literal
lowered to the same literal, an assumption of a proposition or of a Boolean, also lowered to a conjunction, a binding whose body is its variable
or doesn't read it, a conditional lowered to a
form of the query read as a conditional (`qIf`), whose condition is lowered at both polarities and
branches at that of the conditional, or under an assumption or a binding of the query, or, where the
value holds, the condition of an assumption of `true`. Nothing is asked
where a body fails that never does (`neverFails`), as that of a lemma, which assumes what it proves. -/
def blow (K : PolLow C) : Nat → C → Bool → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, γ, b, e, e' => (!b && neverFails e) || (pchain e && low K n γ b e e') || K.L γ b e e' ||
    (match e with
      | .FunctionInvocation _ _ _ => K.Lc γ b e e' || (match K.U γ e with
        | some q => blow K n q.1 b q.2 e'
        | none => false)
      | .BooleanLiteral l => (match e' with
        | .BooleanLiteral l' => l == l'
        | _ => false)
      | .PropAssume p c => (match e' with
        | .PropAssume p' c' => (low K n γ true p p' || K.Gq γ p') && blow K n γ b c c'
        | .PropAnd [p', c'] => low K n γ true p p' && blow K n γ b c c'
        | _ => false) || (K.Di γ p && blow K n γ b c e')
      | .Assume p c => (match e' with
        | .PropAssume p' c' => (low K n γ true p p' || K.Gq γ p') && blow K n γ b c c'
        | .PropAnd [p', c'] => low K n γ true p p' && blow K n γ b c c'
        | _ => false) || (K.Di γ p && blow K n γ b c e')
      | .Let x v c => (aliasBody x c && blow K n γ b v e') || (!occurs_free x c && blow K n γ b c e')
      | .IfExpr c a d => (match qIf e' with
        | some q => !propForm c && low K n γ true c q.1 && low K n γ false c q.1 &&
            blow K n γ b a q.2.1 &&
            blow K n γ b d q.2.2
        | none => false)
      | _ => false) ||
    (match e' with
      | .PropAssume p' c' => (K.Gq γ p' && blow K n γ b e c') ||
          (b && trueLitP c' && blow K n γ true e p')
      | .Let x' v' c' => match K.extQ γ x' v' with
        | some γ' => blow K n γ' b e c'
        | none => false
      | _ => false)
end

/-- The calls that the lowering accepts: those of `Lc`, and those that `U` unfolds whose bodies are
lowered with the fuel `n`. -/
def callB (K : PolLow C) (n : Nat) (γ : C) (b : Bool) (e e' : Expr) : Bool :=
  K.Lc γ b e e' || (match K.U γ e with
    | some q => blow K n q.1 b q.2 e'
    | none => false)

/-- A proposition under assumptions lowered by `low` is lowered by `blow` with one fuel more. -/
theorem blow_of_low {K : PolLow C} {n : Nat} {γ : C} {b : Bool} {e e' : Expr}
    (hch : pchain e = true) (h : K.low n γ b e e' = true) : K.blow (n + 1) γ b e e' = true := by
  unfold blow; simp [hch, h]

variable (K : PolLow C)

/-- What makes the lowering sound: the leaves of `L` hold or fail as the propositions of the input
do, at their polarity, and the conditions of `Gq` hold, in the environments that the context
relates; the contexts of bindings relate the environments that bind the variables to the values of
the bindings, where the binding of the query has a value from some fuel on; a call of a predicate
that `Lc` accepts at a polarity calls a function of the input whose body, or one that keeps its truth
(`TruthTo`), is lowered at that polarity (`blow`) to an expression whose truth, in an environment that
the context relates to those of the body, gives that of the call of the query; and a call that `U` unfolds calls a function of the
input whose body it gives, in a context that relates the environments of the body to that of the
query. -/
structure Ok (Gs G : Graph) (O : Oracle) (P Pq : Program) : Prop where
  leafOk : ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.L γ b e e' = true → ∀ f,
    ftruth Gs O P f env e = .Ok b → EvAt (fun m => ftruth G O Pq m env' e') b
  condOk : ∀ γ env env', K.Inv γ env env' → ∀ p', K.Gq γ p' = true →
    EvAt (fun m => ftruth G O Pq m env' p') true
  extIOk : ∀ γ env env', K.Inv γ env env' → ∀ x v γ', K.extI γ x v = some γ' → ∀ f w,
    feval Gs O P f env v = .Ok w → K.Inv γ' (env_bind env x w) env'
  extQOk : ∀ γ env env', K.Inv γ env env' → ∀ x' v' γ', K.extQ γ x' v' = some γ' →
    ∃ w' N, (∀ m, N ≤ m → feval G O Pq m env' v' = .Ok w') ∧ K.Inv γ' env (env_bind env' x' w')
  extBOk : ∀ γ env env', K.Inv γ env env' → ∀ x v x' v' γ', K.extB γ x v x' v' = some γ' →
    ∀ f w, feval Gs O P f env v = .Ok w →
      ∃ w' N, (∀ m, N ≤ m → feval G O Pq m env' v' = .Ok w') ∧
        K.Inv γ' (env_bind env x w) (env_bind env' x' w')
  callOk : ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.Lc γ b e e' = true →
    ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
      ∃ tparams params body, FunIn f tparams params body P ∧
      ∀ fuel vs, feval_list Gs O P fuel env args = .Ok vs →
        ∃ γb N body1 b'' env'', (∀ tys bs, bind_all params vs = .Ok bs →
            K.Inv γb (.Env tys bs) env'' ∧ TruthTo Gs O P (.Env tys bs) body body1) ∧
          K.blow N γb b body1 b'' = true ∧
          (EvAt (fun m => ftruth G O Pq m env'' b'') b →
            EvAt (fun m => ftruth G O Pq m env' e') b)
  unfOk : ∀ γ env env', K.Inv γ env env' → ∀ e γb body, K.U γ e = some (γb, body) →
    ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
      ∃ tparams params, FunIn f tparams params body P ∧
      ∀ fuel vs, feval_list Gs O P fuel env args = .Ok vs →
        ∀ tys bs, bind_all params vs = .Ok bs → K.Inv γb (.Env tys bs) env'

/-- The lowering is sound with the assignment `A`, up to the fuel `k`. -/
def At (Gs G : Graph) (O : Oracle) (P Pq : Program) (A : Asm) (k : Int) : Prop :=
  ∀ n γ env env', K.Inv γ env env' → ∀ b e e' f, K.low n γ b e e' = true → f ≤ k →
    ftruthA A Gs O P f env e = .Ok b → EvAt (fun m => ftruth G O Pq m env' e') b

/-- The conditions of the assumptions of the input that `A` says hold are lowered, positively, to
ones that hold. -/
def AsOk (_Gs G : Graph) (O : Oracle) (_P Pq : Program) (A : Asm) : Prop :=
  ∀ n γ env env', K.Inv γ env env' → ∀ p p', K.low n γ true p p' = true →
    A.as env p = some true → EvAt (fun m => ftruth G O Pq m env' p') true

variable {K} {Gs G : Graph} {O : Oracle} {P Pq : Program}

/-- A proposition under the assumption of `true` in the query holds where its condition does. -/
theorem evAt_assume_true (hO : O.Sound) {env' : Env} {p' : Expr}
    (h : EvAt (fun m => ftruth G O Pq m env' p') true) :
    EvAt (fun m => ftruth G O Pq m env' (.PropAssume p' (.BooleanLiteral true))) true := by
  obtain ⟨N, hN⟩ := h
  refine ⟨1, fun m hm => ?_⟩
  beta_reduce
  have hm' : m = (m - 1) + 1 := by omega
  rw [hm']
  exact ftruth_propAssume_intro hO (by omega) ⟨N, hN N (le_refl _)⟩ ftruth_true_lit

/-- A conjunction of a condition that holds and of a proposition holds or fails as the latter. -/
theorem evAt_and (_hO : O.Sound) {env' : Env} {p' c' : Expr} {b : Bool}
    (hp : EvAt (fun m => ftruth G O Pq m env' p') true)
    (h : EvAt (fun m => ftruth G O Pq m env' c') b) :
    EvAt (fun m => ftruth G O Pq m env' (.PropAnd [p', c'])) b := by
  obtain ⟨N, hN⟩ := hp.both h
  exact ⟨N, fun m hm => by
    beta_reduce
    rw [ftruthA, ftruth_allA, (hN m hm).1]
    simp only [↓reduceDIte]
    rw [ftruth_allA, (hN m hm).2]
    cases b <;> simp [ftruth_allA]⟩

/-- A proposition under the assumption of a proposition of the query that holds. -/
theorem evAt_assume (hO : O.Sound) {env' : Env} {p' c' : Expr} {b : Bool}
    (hp : EvAt (fun m => ftruth G O Pq m env' p') true)
    (h : EvAt (fun m => ftruth G O Pq m env' c') b) :
    EvAt (fun m => ftruth G O Pq m env' (.PropAssume p' c')) b := by
  obtain ⟨Np, hNp⟩ := hp
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 0 + 1, fun m hm => ?_⟩
  have hm' : m = (m - 1) + 1 := by omega
  beta_reduce
  rw [hm']
  exact ftruth_propAssume_intro hO (by omega) ⟨Np, hNp Np (le_refl _)⟩ (hN _ (by omega))

/-- A binding of the query whose value is `w'` from some fuel on. -/
theorem evAt_let (hO : O.Sound) {env' : Env} {x' : Id} {v' c' : Expr} {w' : Value} {b : Bool}
    {Nv : Int} (hv : ∀ m, Nv ≤ m → feval G O Pq m env' v' = .Ok w')
    (h : EvAt (fun m => ftruth G O Pq m (env_bind env' x' w') c') b) :
    EvAt (fun m => ftruth G O Pq m env' (.Let x' v' c')) b := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max (max N 0 + 1) Nv, fun m hm => ?_⟩
  beta_reduce
  exact ftruth_let_intro hO (by omega) (hv m (by omega)) (hN _ (by omega))

/-- The lowering of lists of propositions, given that of propositions. -/
theorem lows_sound {A : Asm} {k : Int} {n : Nat} {γ : C} {env env' : Env}
    (hE : ∀ b e e' f, K.low n γ b e e' = true → f ≤ k → ftruthA A Gs O P f env e = .Ok b →
      EvAt (fun m => ftruth G O Pq m env' e') b) :
    ∀ ps ps', ∀ f, f ≤ k →
      (K.lows n γ true ps ps' = true → ftruth_allA A Gs O P f env ps = .Ok true →
        EvAt (fun m => ftruth_allA (asmC G O Pq) G O Pq m env' ps') true) ∧
      (K.lows n γ true ps ps' = true → K.lows n γ false ps ps' = true →
        ftruth_allA A Gs O P f env ps = .Ok false →
        EvAt (fun m => ftruth_allA (asmC G O Pq) G O Pq m env' ps') false) ∧
      (K.lows n γ false ps ps' = true → K.lows n γ true ps ps' = true →
        ftruth_anyA A Gs O P f env ps = .Ok true →
        EvAt (fun m => ftruth_anyA (asmC G O Pq) G O Pq m env' ps') true) ∧
      (K.lows n γ false ps ps' = true → ftruth_anyA A Gs O P f env ps = .Ok false →
        EvAt (fun m => ftruth_anyA (asmC G O Pq) G O Pq m env' ps') false)
  | [], [], f, _ => by
    refine ⟨fun _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
    · exact ⟨0, fun m _ => by beta_reduce; rw [ftruth_allA]⟩
    · rw [ftruth_allA] at h; cases h
    · rw [ftruth_anyA] at h; cases h
    · exact ⟨0, fun m _ => by beta_reduce; rw [ftruth_anyA]⟩
  | [], _ :: _, f, _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [lows]
  | _ :: _, [], f, _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [lows]
  | e :: es, e' :: es', f, hf => by
    have ih := lows_sound hE es es' f hf
    have hcons : ∀ b, K.lows n γ b (e :: es) (e' :: es') = true →
        K.low n γ b e e' = true ∧ K.lows n γ b es es' = true := by
      intro b h; simpa only [lows, Bool.and_eq_true] using h
    refine ⟨fun hT hr => ?_, fun hT hF hr => ?_, fun hF hT hr => ?_, fun hF hr => ?_⟩
    · obtain ⟨c, hc, hcT, hcF⟩ := ftruthA_all_inv hr
      cases c
      · cases hcF rfl
      · obtain ⟨N, hN⟩ := (hE true e e' f (hcons true hT).1 hf hc).both
          (ih.1 (hcons true hT).2 (hcT rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_allA, (hN m hm).1]; simpa using (hN m hm).2⟩
    · obtain ⟨c, hc, hcT, _⟩ := ftruthA_all_inv hr
      cases c
      · obtain ⟨N, hN⟩ := hE false e e' f (hcons false hF).1 hf hc
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_allA, hN m hm]; rfl⟩
      · obtain ⟨N, hN⟩ := (hE true e e' f (hcons true hT).1 hf hc).both
          (ih.2.1 (hcons true hT).2 (hcons false hF).2 (hcT rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_allA, (hN m hm).1]; simpa using (hN m hm).2⟩
    · obtain ⟨c, hc, hcF, _⟩ := ftruthA_any_inv hr
      cases c
      · obtain ⟨N, hN⟩ := (hE false e e' f (hcons false hF).1 hf hc).both
          (ih.2.2.1 (hcons false hF).2 (hcons true hT).2 (hcF rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_anyA, (hN m hm).1]; simpa using (hN m hm).2⟩
      · obtain ⟨N, hN⟩ := hE true e e' f (hcons true hT).1 hf hc
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_anyA, hN m hm]; rfl⟩
    · obtain ⟨c, hc, hcF, hcT⟩ := ftruthA_any_inv hr
      cases c
      · obtain ⟨N, hN⟩ := (hE false e e' f (hcons false hF).1 hf hc).both
          (ih.2.2.2 (hcons false hF).2 (hcF rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_anyA, (hN m hm).1]; simpa using (hN m hm).2⟩
      · cases hcT rfl

/-- The lowering is sound with the assignment `A` up to the fuel `k`, given that the calls of
predicates are, and that the conditions of the assumptions that `A` says hold are lowered to ones
that hold. -/
theorem lowA_sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A)
    {k : Int}
    (hcall : ∀ n γ env env', K.Inv γ env env' → ∀ b e e', K.callB n γ b e e' = true → ∀ f,
      f ≤ k → ftruthA A Gs O P f env e = .Ok b → EvAt (fun m => ftruth G O Pq m env' e') b) :
    K.At Gs G O P Pq A k := by
  intro n
  induction n with
  | zero => intro γ env env' _ b e e' f h; simp [low] at h
  | succ n ih =>
    intro γ env env' hI b e e' f hp hf hr
    have ihs := lows_sound (fun b e e' f h hf hr => ih γ env env' hI b e e' f h hf hr)
    have hup : ∀ {e : Expr} {f : Int} {r : Bool}, ftruthA A Gs O P f env e = .Ok r →
        ftruth Gs O P f env e = .Ok r :=
      fun {e f r} h => (ftruth_mono_allA hO hAle (le_refl f) e env).ok h
    unfold low at hp
    simp only [Bool.or_eq_true] at hp
    rcases hp with ((((hl | hlc) | hc) | hd) | ha)
    · exact hK.leafOk γ env env' hI b e e' hl f (hup hr)
    · have hcb : K.callB n γ b e e' = true := by
        unfold callB; rcases hlc with h | h <;> simp [h]
      exact hcall n γ env env' hI b e e' hcb f hf hr
    · split at hc
      · -- a negation
        rename_i a a'
        obtain ⟨N, hN⟩ := ih γ env env' hI (!b) a a' f hc hf (ftruthA_not_inv hr)
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from hN m hm]; simp⟩
      · -- a negation that fails, as the Boolean negation of the assumption of what holds
        rename_i a p' c'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨rfl, htl⟩, hc⟩ := hc
        obtain rfl : c' = .BooleanLiteral true := by
          cases c' with
          | BooleanLiteral t => cases t <;> simp_all [trueLitP]
          | _ => simp [trueLitP] at htl
        obtain ⟨N, hN⟩ := ih γ env env' hI true a p' f hc hf (by simpa using ftruthA_not_inv hr)
        refine ⟨N, fun m hm => ?_⟩
        beta_reduce
        have hpa : feval G O Pq m env' (.PropAssume p' (.BooleanLiteral true)) = .Ok (.BoolV true) := by
          rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨m, hN m hm⟩]
          rw [fevalA]
        rw [ftruthA_leaf _ _ _ _ _ _ (by simp [propForm])]
        simp [fevalA, feval_boolA, hpa, leafT]
      · -- a conjunction
        rename_i ps ps'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rw [ftruthA] at hr
        cases b
        · obtain ⟨N, hN⟩ := (ihs ps ps' f hf).2.1 hc.1 (hc.2.resolve_left (by simp)) hr
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
        · obtain ⟨N, hN⟩ := (ihs ps ps' f hf).1 hc.1 hr
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · -- a disjunction
        rename_i ps ps'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rw [ftruthA] at hr
        cases b
        · obtain ⟨N, hN⟩ := (ihs ps ps' f hf).2.2.2 hc.1 hr
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
        · obtain ⟨N, hN⟩ := (ihs ps ps' f hf).2.2.1 hc.1 (hc.2.resolve_left (by simp)) hr
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · -- an implication
        rename_i a c a' c'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        obtain ⟨⟨haT, hcb⟩, haF⟩ := hc
        obtain ⟨t, hta, hT, hF⟩ := ftruthA_implies_inv hr
        cases t
        · -- the premise fails: the implication holds
          have hb : b = true := hF rfl
          subst hb
          obtain ⟨N, hN⟩ := ih γ env env' hI false a a' f (haF.resolve_left (by simp)) hf hta
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from hN m hm]; simp⟩
        · obtain ⟨N, hN⟩ := (ih γ env env' hI true a a' f haT hf hta).both
            (ih γ env env' hI b c c' f hcb hf (hT rfl))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
      · -- an equivalence
        rename_i a c a' c'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨haT, haF⟩, hcT⟩, hcF⟩ := hc
        obtain ⟨s, t, hsa, htc, hst⟩ := ftruthA_equals_inv hr
        have ha : EvAt (fun m => ftruth G O Pq m env' a') s := by
          cases s
          · exact ih γ env env' hI false a a' f haF hf hsa
          · exact ih γ env env' hI true a a' f haT hf hsa
        have hc' : EvAt (fun m => ftruth G O Pq m env' c') t := by
          cases t
          · exact ih γ env env' hI false c c' f hcF hf htc
          · exact ih γ env env' hI true c c' f hcT hf htc
        obtain ⟨N, hN⟩ := ha.both hc'
        exact ⟨N, fun m hm => by
          beta_reduce
          rw [ftruthA, show ftruth G O Pq m env' a' = _ from (hN m hm).1,
            show ftruth G O Pq m env' c' = _ from (hN m hm).2, hst]⟩
      · -- a conditional
        rename_i c a d c' a' d'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨hcT, hcF⟩, ha⟩, hd⟩ := hc
        obtain ⟨t, hct, hbr⟩ := ftruthA_if_inv hr
        have hcq : EvAt (fun m => ftruth G O Pq m env' c') t := by
          cases t
          · exact ih γ env env' hI false c c' f hcF hf hct
          · exact ih γ env env' hI true c c' f hcT hf hct
        cases t
        · obtain ⟨N, hN⟩ := hcq.both (ih γ env env' hI b d d' f hd hf (by simpa using hbr))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' c' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
        · obtain ⟨N, hN⟩ := hcq.both (ih γ env env' hI b a a' f ha hf (by simpa using hbr))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' c' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
      · -- an assumption lowered to an assumption
        rename_i p c p' c'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        obtain ⟨has, hb⟩ := ftruthA_propAssume_inv hO hAL hr
        have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
          hc.1.elim (fun h => hAs n γ env env' hI p p' h has) (hK.condOk γ env env' hI p')
        exact evAt_assume hO hpq (ih γ env env' hI b c c' f hc.2 hf hb)
      · -- bindings of both
        rename_i x v c x' v' c'
        split at hc
        · next γ' hγ =>
          obtain ⟨w, hw, hcb⟩ := ftruthA_let_inv hO hAL hr
          obtain ⟨w', Nv, hv', hI'⟩ := hK.extBOk γ env env' hI x v x' v' γ' hγ f w
            ((feval_mono_allA hO hAle (le_refl f) v env).ok hw)
          exact evAt_let hO hv' (ih γ' _ _ hI' b c c' f hc hf hcb)
        · cases hc
      · cases hc
    · split at hd
      · -- the body of an assumption of the input
        rename_i p c
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
        rcases hd with ⟨-, hd⟩ | hd
        · exact ih γ env env' hI b c e' f hd hf (ftruthA_propAssume_inv hO hAL hr).2
        · -- an assumption of the input lowered to a conjunction of its condition and its body
          split at hd
          · next p' c' =>
            simp only [Bool.and_eq_true] at hd
            obtain ⟨has, hb⟩ := ftruthA_propAssume_inv hO hAL hr
            obtain ⟨N, hN⟩ := (hAs n γ env env' hI p p' hd.1 has).both
              (ih γ env env' hI b c c' f hd.2 hf hb)
            exact ⟨N, fun m hm => by
              beta_reduce
              rw [ftruthA, ftruth_allA, (hN m hm).1]
              simp only [↓reduceDIte]
              rw [ftruth_allA, (hN m hm).2]
              cases b <;> simp [ftruth_allA]⟩
          · cases hd
      · -- a binding of the input
        rename_i x v c
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
        rcases hd with (⟨⟨hal, -⟩, hv⟩ | ⟨hx, hd⟩) | hd
        · obtain ⟨f', hf', hr'⟩ := ftruthA_alias_inv hO hAL hal hr
          exact ih γ env env' hI b v e' f' hv (le_trans hf' hf) hr'
        · -- a binding whose variable the body doesn't read
          exact ih γ env env' hI b c e' f hd hf
            (ftruth_let_unused hO hAL (by simpa using hx) hr)
        · split at hd
          · next γ' hγ =>
            obtain ⟨w, hw, hcb⟩ := ftruthA_let_inv hO hAL hr
            have hI' := hK.extIOk γ env env' hI x v γ' hγ f w
              ((feval_mono_allA hO hAle (le_refl f) v env).ok hw)
            exact ih γ' _ _ hI' b c e' f hd hf hcb
          · cases hd
      · cases hd
    · split at ha
      · -- an assumption of the query
        rename_i p' c'
        simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
        rcases ha with ⟨hg, hc⟩ | ⟨⟨hb, htl⟩, hp⟩
        · exact evAt_assume hO (hK.condOk γ env env' hI p' hg) (ih γ env env' hI b e c' f hc hf hr)
        · subst hb
          cases c' with
          | BooleanLiteral t =>
            cases t
            · simp [trueLitP] at htl
            · exact evAt_assume_true hO (ih γ env env' hI true e p' f hp hf hr)
          | _ => simp [trueLitP] at htl
      · -- a binding of the query
        rename_i x' v' c'
        split at ha
        · next γ' hγ =>
          obtain ⟨w', Nv, hv', hI'⟩ := hK.extQOk γ env env' hI x' v' γ' hγ
          exact evAt_let hO hv' (ih γ' _ _ hI' b e c' f ha hf hr)
        · cases ha
      · cases ha

/-- What `low` accepts of an assumption of the input. -/
theorem low_assume_inv {n : Nat} {γ : C} {b : Bool} {p c e' : Expr}
    (h : K.low (n + 1) γ b (.PropAssume p c) e' = true) :
    K.L γ b (.PropAssume p c) e' = true ∨ K.callB n γ b (.PropAssume p c) e' = true ∨
      (∃ p' c', e' = .PropAssume p' c' ∧ (K.low n γ true p p' = true ∨ K.Gq γ p' = true) ∧
        K.low n γ b c c' = true) ∨
      (K.low n γ b c e' = true ∨ ∃ p' c', e' = .PropAnd [p', c'] ∧ K.low n γ true p p' = true ∧
        K.low n γ b c c' = true) ∨
      (∃ p' c', e' = .PropAssume p' c' ∧
        ((K.Gq γ p' = true ∧ K.low n γ b (.PropAssume p c) c' = true) ∨
          (b = true ∧ c' = .BooleanLiteral true ∧ K.low n γ true (.PropAssume p c) p' = true))) ∨
      (∃ x' v' c' γ', e' = .Let x' v' c' ∧ K.extQ γ x' v' = some γ' ∧
        K.low n γ' b (.PropAssume p c) c' = true) := by
  unfold low at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((hl | hlc) | hc) | hd) | ha)
  · exact .inl hl
  · exact .inr (.inl (by unfold callB; rcases hlc with h | h <;> simp [h]))
  · cases e' with
    | PropAssume p' c' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      exact .inr (.inr (.inl ⟨p', c', rfl, hc.1, hc.2⟩))
    | _ => simp at hc
  · simp only [Bool.and_eq_true] at hd
    rcases hd with ⟨-, hd⟩ | hd
    · exact .inr (.inr (.inr (.inl (.inl hd))))
    · split at hd
      · next p' c' =>
        simp only [Bool.and_eq_true] at hd
        exact .inr (.inr (.inr (.inl (.inr ⟨p', c', rfl, hd.1, hd.2⟩))))
      · cases hd
  · cases e' with
    | PropAssume p' c' =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
      refine .inr (.inr (.inr (.inr (.inl ⟨p', c', rfl, ?_⟩))))
      rcases ha with ha | ⟨⟨hb, htl⟩, hp⟩
      · exact .inl ha
      · refine .inr ⟨hb, ?_, hp⟩
        cases c' with
        | BooleanLiteral t => cases t <;> simp_all [trueLitP]
        | _ => simp [trueLitP] at htl
    | Let x' v' c' =>
      simp only at ha
      split at ha
      · next γ' hγ => exact .inr (.inr (.inr (.inr (.inr ⟨x', v', c', γ', rfl, hγ, ha⟩))))
      · cases ha
    | _ => simp at ha

/-- The calls that the lowering accepts call functions of the input whose bodies are lowered to
expressions of the query whose truths give those of the calls of the query. -/
theorem callB_ok (hK : K.Ok Gs G O P Pq) {γ : C} {env env' : Env} (hI : K.Inv γ env env')
    {n : Nat} {b : Bool} {e e' : Expr} (h : K.callB n γ b e e' = true) :
    ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
      ∃ tparams params body, FunIn f tparams params body P ∧
      ∀ fuel vs, feval_list Gs O P fuel env args = .Ok vs →
        ∃ γb N body1 b'' env'', (∀ tys bs, bind_all params vs = .Ok bs →
            K.Inv γb (.Env tys bs) env'' ∧ TruthTo Gs O P (.Env tys bs) body body1) ∧
          K.blow N γb b body1 b'' = true ∧
          (EvAt (fun m => ftruth G O Pq m env'' b'') b →
            EvAt (fun m => ftruth G O Pq m env' e') b) := by
  unfold callB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hK.callOk γ env env' hI b e e' h
  · split at h
    · next q hq =>
      rcases q with ⟨γb, body⟩
      obtain ⟨f, tps, args, rfl, hGf, tparams, params, hFI, hInv⟩ :=
        hK.unfOk γ env env' hI e γb body hq
      exact ⟨f, tps, args, rfl, hGf, tparams, params, body, hFI,
        fun fuel vs hvs => ⟨γb, n, body, e', env',
          fun tys bs hbs => ⟨hInv fuel vs hvs tys bs hbs, .refl _⟩, h, id⟩⟩
    · cases h

/-- The body of a predicate, a proposition under assumptions, whose value holds or fails when read
with the fuel `k`, is lowered at that polarity to an expression of the query that does so from some
fuel on, where the lowering is sound up to the fuel `k`. -/
theorem chain_sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A)
    {k : Int} (hk : 0 ≤ k) (ih : K.At Gs G O P Pq A k) :
    ∀ (n : Nat) {γ : C} {env env' : Env}, K.Inv γ env env' → ∀ {b : Bool} {e e' : Expr},
      K.low n γ b e e' = true → pchain e = true → ∀ {v : Value},
      fevalA A Gs O P k env e = .Ok v →
      leafT (.Ok v) (fun t penv => if propForm t then ftruthA A Gs O P k penv t else .Stuck) =
        .Ok b →
      EvAt (fun m => ftruth G O Pq m env' e') b := by
  intro n
  induction n with
  | zero => intro γ env env' _ b e e' h; simp [low] at h
  | succ n ihn =>
    intro γ env env' hI b e e' hlow hch v hv hr
    rcases pchain_cases hch with hpf | ⟨p, c, rfl, hcc⟩
    · rw [feval_propForm hpf] at hv
      cases hv
      simp only [leafT, hpf, ↓reduceIte] at hr
      rw [Inox.FLocal.ftruth_capture hAL] at hr
      exact ih (n + 1) γ env env' hI b e e' k hlow (le_refl k) hr
    · obtain ⟨has, hvc⟩ := fevalA_propAssume_inv hv
      rcases low_assume_inv hlow with hl | hl | ⟨p', c', rfl, hpp, hc⟩ | (hd | ⟨p', c', rfl, hpp, hc⟩) |
          ⟨p', c', rfl, ⟨hg, ha⟩ | ⟨rfl, rfl, hp⟩⟩ | ⟨x', v', c', γ', rfl, hγ, hq⟩
      · exact hK.leafOk γ env env' hI _ _ _ hl (k + 1) (ftruthA_of_read hO hAle hk rfl hv hr)
      · obtain ⟨_, _, _, he, _⟩ := callB_ok hK hI hl
        cases he
      · have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
          hpp.elim (fun h => hAs n γ env env' hI p p' h has) (hK.condOk γ env env' hI p')
        exact evAt_assume hO hpq (ihn hI hc hcc hvc hr)
      · exact ihn hI hd hcc hvc hr
      · obtain ⟨N, hN⟩ := (hAs n γ env env' hI p p' hpp has).both (ihn hI hc hcc hvc hr)
        exact ⟨N, fun m hm => by
          beta_reduce
          rw [ftruthA, ftruth_allA, (hN m hm).1]
          simp only [↓reduceDIte]
          rw [ftruth_allA, (hN m hm).2]
          cases b <;> simp [ftruth_allA]⟩
      · exact evAt_assume hO (hK.condOk γ env env' hI p' hg) (ihn hI ha hch hv hr)
      · exact evAt_assume_true hO (ihn hI hp hch hv hr)
      · obtain ⟨w', Nv, hv', hI'⟩ := hK.extQOk γ env env' hI x' v' γ' hγ
        exact evAt_let hO hv' (ihn hI' hq hch hv hr)

/-- The value of an expression evaluated with the fuel `j`, that holds or fails when read with the
fuel `r`, from `j` on: the expression holds or fails so with one fuel more. -/
theorem read_ftruth (hO : O.Sound) {A : Asm} (hAle : A.Le (asmC Gs O P))
    (hAL : Inox.FLocal.ALocal A) {j r : Int} (hj : j ≤ r) (hr0 : 0 ≤ r) {env : Env} {e : Expr}
    {v : Value} {b : Bool} (hv : fevalA A Gs O P j env e = .Ok v)
    (h : leafT (.Ok v) (fun t penv => if propForm t then ftruthA A Gs O P r penv t else .Stuck) =
      .Ok b) :
    ftruth Gs O P (r + 1) env e = .Ok b := by
  have hv' : fevalA A Gs O P r env e = .Ok v := (feval_mono_allA hO (Asm.Le.refl _) hj e env).ok hv
  cases hf : propForm e
  · exact ftruthA_of_read hO hAle hr0 hf hv' h
  · rw [feval_propForm hf] at hv'
    cases hv'
    simp only [leafT, hf, ↓reduceIte] at h
    rw [Inox.FLocal.ftruth_capture hAL] at h
    exact (ftruth_mono_allA hO hAle (by omega : r ≤ r + 1) e env).ok h

/-- The calls that the lowering accepts are sound where their value, evaluated with the fuel `j`,
is read with the fuel `r`, as in a branch of a conditional of a body that is read with the fuel of
the call that it is the body of. -/
def CallAt (K : PolLow C) (Gs G : Graph) (O : Oracle) (P Pq : Program) (A : Asm) (r j : Int) :
    Prop :=
  ∀ n γ env env', K.Inv γ env env' → ∀ b e e', K.callB n γ b e e' = true → ∀ v,
    fevalA A Gs O P j env e = .Ok v →
    leafT (.Ok v) (fun t penv => if propForm t then ftruthA A Gs O P r penv t else .Stuck) =
      .Ok b →
    EvAt (fun m => ftruth G O Pq m env' e') b

/-- A body whose value, evaluated with the fuel `jb`, holds or fails when read with the fuel `r`,
is lowered by `blow` to an expression of the query that holds or fails so from some fuel on, where
the lowering is sound up to a fuel `R` from both on and the calls that it accepts, evaluated with the
fuel `jb` or less, are when read with the fuel `r`. -/
theorem body_at (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A)
    {r R : Int} (hr0 : 0 ≤ r) (hrR : r ≤ R) (ih : K.At Gs G O P Pq A R) :
    ∀ (N : Nat) {γ : C} {env env' : Env}, K.Inv γ env env' → ∀ {b : Bool} {e e' : Expr},
      K.blow N γ b e e' = true → ∀ {jb : Int} {v : Value}, jb ≤ R →
      (∀ j', j' ≤ jb → K.CallAt Gs G O P Pq A r j') →
      fevalA A Gs O P jb env e = .Ok v →
      leafT (.Ok v) (fun t penv => if propForm t then ftruthA A Gs O P r penv t else .Stuck) =
        .Ok b →
      EvAt (fun m => ftruth G O Pq m env' e') b := by
  intro N
  induction N with
  | zero => intro γ env env' _ b e e' h; simp [blow] at h
  | succ N ihn =>
    intro γ env env' hI b e e' hlow jb v hjb hc hv hr
    unfold blow at hlow
    simp only [Bool.or_eq_true] at hlow
    rcases hlow with ((((hnf | hl) | hL) | hm) | hq)
    · -- a body that never fails
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnf
      obtain ⟨rfl, hnf⟩ := hnf
      exact (neverFails_sound hO hnf (read_ftruth hO hAle hAL hjb (by omega) hv (read_up hO hrR hr))).elim
    · -- a proposition under assumptions
      simp only [Bool.and_eq_true] at hl
      have hv' : fevalA A Gs O P R env e = .Ok v :=
        (feval_mono_allA hO (Asm.Le.refl _) hjb e env).ok hv
      exact chain_sound hO hK hAle hAL hAs (by omega) ih N hI hl.2 hl.1 hv' (read_up hO hrR hr)
    · -- a leaf
      exact hK.leafOk γ env env' hI b e e' hL (R + 1)
        (read_ftruth hO hAle hAL hjb (by omega) hv (read_up hO hrR hr))
    · split at hm
      · -- a call
        exact hc jb (le_refl _) N γ env env' hI b _ e' hm v hv hr
      · -- a Boolean literal
        rename_i l
        rw [fevalA] at hv
        cases hv
        simp only [leafT] at hr
        cases hr
        split at hm
        · rename_i l'
          simp only [beq_iff_eq] at hm
          subst hm
          exact ⟨0, fun m _ => ftruth_lit⟩
        · cases hm
      · -- an assumption of the input
        rename_i p c
        obtain ⟨has, hvc⟩ := fevalA_propAssume_inv hv
        simp only [Bool.or_eq_true] at hm
        rcases hm with hm | hm
        · split at hm
          · rename_i p' c'
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hm
            have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
              hm.1.elim (fun h => hAs N γ env env' hI p p' h has) (hK.condOk γ env env' hI p')
            exact evAt_assume hO hpq (ihn hI hm.2 hjb hc hvc hr)
          · rename_i p' c'
            simp only [Bool.and_eq_true] at hm
            exact evAt_and hO (hAs N γ env env' hI p p' hm.1 has) (ihn hI hm.2 hjb hc hvc hr)
          · cases hm
        · simp only [Bool.and_eq_true] at hm
          exact ihn hI hm.2 hjb hc hvc hr
      · -- an assumption of a Boolean of the input, whose condition holds where it is evaluated
        rename_i p c
        obtain ⟨hp, hvc⟩ := fevalA_assume_inv hv
        have hpt := ftruthA_of_bool hp
        simp only [Bool.or_eq_true] at hm
        rcases hm with hm | hm
        · split at hm
          · rename_i p' c'
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hm
            have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
              hm.1.elim (fun h => ih N γ env env' hI true p p' jb h hjb hpt)
                (hK.condOk γ env env' hI p')
            exact evAt_assume hO hpq (ihn hI hm.2 hjb hc hvc hr)
          · rename_i p' c'
            simp only [Bool.and_eq_true] at hm
            exact evAt_and hO (ih N γ env env' hI true p p' jb hm.1 hjb hpt)
              (ihn hI hm.2 hjb hc hvc hr)
          · cases hm
        · simp only [Bool.and_eq_true] at hm
          exact ihn hI hm.2 hjb hc hvc hr
      · -- a binding of the input
        rename_i x w c
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
        rcases hm with ⟨hal, hm⟩ | ⟨hx, hm⟩
        · exact ihn hI hm hjb hc (fevalA_alias_inv hal hv) hr
        · exact ihn hI hm hjb hc (fevalA_let_unused hAL (by simpa using hx) hv) hr
      · -- a conditional
        rename_i c a d
        obtain ⟨t, hct, hbr⟩ := fevalA_ifExpr_inv hv
        split at hm
        · next q hq =>
          rcases q with ⟨c', a', d'⟩
          simp only [Bool.and_eq_true] at hm
          obtain ⟨⟨⟨⟨-, hcT⟩, hcF⟩, ha⟩, hd⟩ := hm
          have hct' := ftruthA_of_bool hct
          cases t
          · exact qIf_sound hq (ih N γ env env' hI false c c' jb hcF hjb hct')
              (by simpa using ihn hI hd hjb hc (by simpa using hbr) hr)
          · exact qIf_sound hq (ih N γ env env' hI true c c' jb hcT hjb hct')
              (by simpa using ihn hI ha hjb hc (by simpa using hbr) hr)
        · cases hm
      · cases hm
    · split at hq
      · -- an assumption of the query
        rename_i p' c'
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hq
        rcases hq with ⟨hg, hq⟩ | ⟨⟨hb, htl⟩, hq⟩
        · exact evAt_assume hO (hK.condOk γ env env' hI p' hg) (ihn hI hq hjb hc hv hr)
        · subst hb
          cases c' with
          | BooleanLiteral t =>
            cases t
            · simp [trueLitP] at htl
            · exact evAt_assume_true hO (ihn hI hq hjb hc hv hr)
          | _ => simp [trueLitP] at htl
      · -- a binding of the query
        rename_i x' v' c'
        split at hq
        · next γ' hγ =>
          obtain ⟨w', Nv, hv', hI'⟩ := hK.extQOk γ env env' hI x' v' γ' hγ
          exact evAt_let hO hv' (ihn hI' hq hjb hc hv hr)
        · cases hq
      · cases hq

/-- No call evaluates to a value without fuel. -/
theorem callAt_nonpos (hK : K.Ok Gs G O P Pq) {A : Asm} {r j : Int} (hj : j ≤ 0) :
    K.CallAt Gs G O P Pq A r j := by
  intro n γ env env' hI b e e' hcb v hv _
  obtain ⟨f, tps, args, rfl, hGf, tparams, params, body, hFI, _⟩ := callB_ok hK hI hcb
  obtain ⟨vs, _, hcall⟩ := fevalA_call_inv hv
  have := (fcallA_inv' hGf hFI hcall).1
  omega

/-- A call evaluated with the fuel `j` and read with the fuel `r`, from `j - 1` on: its body is
evaluated with the fuel `j - 1`, and the calls of the body, or of one that keeps its truth, with less
or read with less. -/
theorem callAt_step (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm} (hL : Lv Gs O P A)
    (hAs : K.AsOk Gs G O P Pq A)
    {r R j : Int} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hj : j ≤ r + 1) (ih : K.At Gs G O P Pq A R)
    (ihc : ∀ r' j', Below r (j - 1) r' j' → ∀ j'', j'' ≤ j' → K.CallAt Gs G O P Pq A r' j'') :
    K.CallAt Gs G O P Pq A r j := by
  have hAle := hL.le hO
  intro n γ env env' hI b e e' hcb v hv hr
  obtain ⟨f, tps, args, rfl, hGf, tparams, params, body, hFI, hargs⟩ := callB_ok hK hI hcb
  obtain ⟨vs, hvs, hcall⟩ := fevalA_call_inv hv
  have hvs' : feval_list Gs O P j env args = .Ok vs :=
    (le_list (fun a _ => feval_mono_allA hO hAle (le_refl j) a env)).ok hvs
  obtain ⟨γb, N, body1, b'', env'', hInv, hlow, hwrap⟩ := hargs j vs hvs'
  obtain ⟨_, bs, hbs, hbody⟩ := fcallA_inv' hGf hFI hcall
  obtain ⟨hI', hT⟩ := hInv _ bs hbs
  obtain ⟨r', j', hB, hb⟩ := hT A hL r (j - 1) b hr0 (by omega) (.of_val hbody hr)
  obtain ⟨v1, hv1, hr1⟩ := hb.val
  have hB' := hB
  obtain ⟨h1, h2, h3, h4⟩ := hB'
  have hjR : j' ≤ R := by
    by_cases he : r' = r
    · have := h4 he; omega
    · omega
  exact hwrap (body_at hO hK hAle (hL.local hO) hAs h1 (le_trans h2 hrR) ih N hI' hlow hjR
    (ihc r' j' hB) hv1 hr1)

/-- The calls that the lowering accepts, evaluated with any fuel up to `r + 1` and read with the
fuel `r`, are sound where the lowering is sound up to a fuel from `r` on: by induction on the fuel of
the reading and then on that of the evaluation. -/
theorem callAt_all (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm} (hL : Lv Gs O P A)
    (hAs : K.AsOk Gs G O P Pq A) {R : Int} (ih : K.At Gs G O P Pq A R) :
    ∀ r, 0 ≤ r → r ≤ R → ∀ j, j ≤ r + 1 → K.CallAt Gs G O P Pq A r j := by
  suffices h : ∀ a : Nat, (a : Int) ≤ R → ∀ (c : Nat) (j : Int), j ≤ c → j ≤ a + 1 →
      K.CallAt Gs G O P Pq A a j from fun r hr hrR j hj => by
    have := h r.toNat (by omega) j.toNat j (Int.self_le_toNat j) (by omega)
    rwa [Int.toNat_of_nonneg hr] at this
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro haR c
  induction c with
  | zero => intro j hj _; exact callAt_nonpos hK (by omega)
  | succ c ihc =>
    intro j hj hja
    refine callAt_step hO hK hL hAs (by omega) haR hja ih (fun r' j' hB j'' hj'' => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := hB
    by_cases he : r' = a
    · subst he
      have := h4 rfl
      exact ihc j'' (by omega) (by omega)
    · have := iha r'.toNat (by omega) (by omega) j''.toNat j'' (Int.self_le_toNat j'') (by omega)
      rwa [Int.toNat_of_nonneg h1] at this

/-- The lowering is sound with the assignment `A` at each fuel, by induction on the fuel: a call
with the fuel `k` is evaluated with the fuel `k` and read with the fuel `k - 1`. -/
theorem fuel_at (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm} (hL : Lv Gs O P A)
    (hAs : K.AsOk Gs G O P Pq A) : ∀ k : Nat, K.At Gs G O P Pq A k := by
  have hAle := hL.le hO
  have hAL := hL.local hO
  have step : ∀ k : Int, (0 < k → K.At Gs G O P Pq A (k - 1)) → K.At Gs G O P Pq A k := by
    intro k ih
    refine lowA_sound hO hK hAle hAL hAs (fun n γ env env' hI b e e' hcb f hf hr => ?_)
    obtain ⟨fn, tps, args, rfl, hGf, tparams, params, body, hFI, _⟩ := callB_ok hK hI hcb
    rw [ftruthA_leaf _ _ _ _ _ _ rfl] at hr
    cases hv : fevalA A Gs O P f env (.FunctionInvocation fn tps args) with
    | Stuck => rw [hv] at hr; cases hr
    | OutOfFuel => rw [hv] at hr; cases hr
    | Ok v =>
      rw [hv] at hr
      obtain ⟨vs, _, hcall⟩ := fevalA_call_inv hv
      have hpos := (fcallA_inv' hGf hFI hcall).1
      have hr' : leafT (.Ok v)
          (fun t penv => if propForm t then ftruthA A Gs O P (f - 1) penv t else .Stuck) =
          .Ok b := by
        simpa only [show ¬ f ≤ 0 by omega, ↓reduceIte] using hr
      have ihf : K.At Gs G O P Pq A (f - 1) := fun n' γ' e1 e2 hI' b' x y f' hl hf' hx =>
        ih (by omega) n' γ' e1 e2 hI' b' x y f' hl (by omega) hx
      exact callAt_all hO hK hL hAs ihf (f - 1) (by omega) (le_refl _) f (by omega) n γ env env' hI b _ e' hcb
        v hv hr'
  intro k
  induction k with
  | zero => exact step 0 (fun h => absurd h (by omega))
  | succ k ih =>
    exact step _ (fun _ => by
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this]; exact ih)

/-- The conditions of the assumptions that a level says hold do so at one below it. -/
theorem asOk_mk (hO : O.Sound) {L : Asm → Prop} (hL : ∀ B, L B → Lv Gs O P B)
    (ih : ∀ B, L B → ∀ k : Nat, K.At Gs G O P Pq B k) : K.AsOk Gs G O P Pq (asmL Gs O P L) := by
  intro n γ env env' hI p p' hl h
  obtain ⟨B, hB, m, hm⟩ := (asmL_as_iff hO fun B hB => (hL B hB).le hO).1 h
  exact ih B hB m.toNat n γ env env' hI true p p' m hl (Int.self_le_toNat m) hm

/-- The lowering is sound at each level of the truth of the quantifiers and of the assumptions of the
input, and at each fuel. -/
theorem at_level (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm} (hL : Lv Gs O P A) :
    ∀ k : Nat, K.At Gs G O P Pq A k := by
  induction hL with
  | zero => exact fuel_at hO hK .zero fun n γ env env' _ p p' _ h => by cases h
  | mk L hL hbe hdir ih => exact fuel_at hO hK (.mk L hL hbe hdir) (asOk_mk hO hL ih)

theorem asOk_level (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm} (hL : Lv Gs O P A) :
    K.AsOk Gs G O P Pq A := by
  cases hL with
  | zero => exact fun n γ env env' _ p p' _ h => by cases h
  | mk L hL _ _ => exact asOk_mk hO hL fun B hB => at_level hO hK (hL B hB)

/-- The lowering by polarity is sound: where a proposition of the input holds (`b`) or fails
(`!b`) with some fuel, the one of the query that it is lowered to at that polarity does so from
some fuel on. -/
theorem sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {γ : C} {env env' : Env}
    (hI : K.Inv γ env env') {n : Nat} {b : Bool} {e e' : Expr} (hl : K.low n γ b e e' = true)
    {f : Int} (h : ftruth Gs O P f env e = .Ok b) :
    EvAt (fun m => ftruth G O Pq m env' e') b :=
  at_level hO hK (.asmC hO) f.toNat n γ env env' hI b e e' f hl (Int.self_le_toNat f) h

/-- The two-way lowering: where a proposition of the input holds or fails, the one of the query
that it is lowered to at both polarities does so too. -/
theorem sound2 (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {γ : C} {env env' : Env}
    (hI : K.Inv γ env env') {n : Nat} {e e' : Expr} (hT : K.low n γ true e e' = true)
    (hF : K.low n γ false e e' = true) {f : Int} {r : Bool} (h : ftruth Gs O P f env e = .Ok r) :
    EvAt (fun m => ftruth G O Pq m env' e') r := by
  cases r
  · exact sound hO hK hI hF h
  · exact sound hO hK hI hT h

/-- A call of a predicate of the input, at any values, holds or fails as the expression of the
query that its body is lowered to at that polarity (`blow`) does, in an environment that the
context relates to those of the body. -/
theorem ctruth_sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {f : Id} {tparams params : List Id}
    {body : Expr} (hGf : Gs f = none) (hFI : FunIn f tparams params body P) {vs : List Value}
    {γb : C} {N : Nat} {b : Bool} {b'' : Expr} {env'' : Env}
    (hInv : ∀ tys bs, bind_all params vs = .Ok bs → K.Inv γb (.Env tys bs) env'')
    (hlow : K.blow N γb b body b'' = true) {n : Int} {tps : List Ty} {tenv : List TypeBinding}
    (h : ctruthA (asmC Gs O P) Gs O P n f tps tenv vs = .Ok b) :
    EvAt (fun m => ftruth G O Pq m env'' b'') b := by
  obtain ⟨hpos, bs, v, hbs, hbody, hread⟩ := PredLow.ctruthA_body hGf hFI h
  have ihk : K.At Gs G O P Pq (asmC Gs O P) (n - 1) := fun n' γ' e1 e2 hI' b' x y f' hl hf' hx =>
    at_level hO hK (.asmC hO) (n - 1).toNat n' γ' e1 e2 hI' b' x y f' hl (by omega) hx
  have hAs := asOk_level hO hK (.asmC hO)
  exact body_at hO hK (Asm.Le.refl _) Inox.FLocal.asmC_local hAs (by omega) (le_refl _) ihk N (hInv _ bs hbs)
    hlow (le_refl _)
    (fun j' hj' => callAt_all hO hK (.asmC hO) hAs ihk (n - 1) (by omega) (le_refl _) j'
      (by omega))
    hbody hread

/-- `ctruth_sound` where the body that the lowering reads is one of the same truth as that of the
predicate (`TruthTo`), as `PolLow.Ok.callOk` gives it. -/
theorem ctruth_soundT (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {f : Id} {tparams params : List Id}
    {body : Expr} (hGf : Gs f = none) (hFI : FunIn f tparams params body P) {vs : List Value}
    {γb : C} {N : Nat} {b : Bool} {body1 b'' : Expr} {env'' : Env}
    (hInv : ∀ tys bs, bind_all params vs = .Ok bs →
      K.Inv γb (.Env tys bs) env'' ∧ TruthTo Gs O P (.Env tys bs) body body1)
    (hlow : K.blow N γb b body1 b'' = true) {n : Int} {tps : List Ty} {tenv : List TypeBinding}
    (h : ctruthA (asmC Gs O P) Gs O P n f tps tenv vs = .Ok b) :
    EvAt (fun m => ftruth G O Pq m env'' b'') b := by
  obtain ⟨hpos, bs, v, hbs, hbody, hread⟩ := PredLow.ctruthA_body hGf hFI h
  obtain ⟨hI', hT⟩ := hInv _ bs hbs
  have hL : Lv Gs O P (asmC Gs O P) := .asmC hO
  obtain ⟨r', j', hB, hb⟩ := hT _ hL (n - 1) (n - 1) b (by omega) (by omega) (.of_val hbody hread)
  obtain ⟨v1, hv1, hr1⟩ := hb.val
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hjR : j' ≤ n - 1 := by
    by_cases he : r' = n - 1
    · have := h4 he; omega
    · omega
  have ihk : K.At Gs G O P Pq (asmC Gs O P) (n - 1) := fun n' γ' e1 e2 hI' b' x y f' hl hf' hx =>
    at_level hO hK (.asmC hO) (n - 1).toNat n' γ' e1 e2 hI' b' x y f' hl (by omega) hx
  have hAs := asOk_level hO hK (.asmC hO)
  exact body_at hO hK (Asm.Le.refl _) Inox.FLocal.asmC_local hAs h1 h2 ihk N hI' hlow hjR
    (fun j'' hj'' => callAt_all hO hK (.asmC hO) hAs ihk r' h1 h2 j'' (by omega)) hv1 hr1

end PolLow

end Inox.Joined
