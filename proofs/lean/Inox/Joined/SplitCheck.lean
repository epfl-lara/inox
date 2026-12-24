/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.FreeVars
public import Inox.Joined.SimStep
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
# Logical steps, by the results of the atoms

`byCases` compares two terms by the results of the atoms of their conditions: a Boolean value,
stuck, or divergence. It evaluates the first term as the semantics does, from left to right, and
tells the cases of the results of an atom apart only where the evaluation needs that atom. So a
disjunction of `n` atoms has about `n` cases, not all assignments to them. In each case, the second
term has the value that the first has, and, with `keep`, it gets stuck where the first does, or one
of the facts doesn't hold.

The same cases tell propositions apart, by whether they hold (`SplitProp.lean`).

The terms are of any type: connectives, conditionals, assumptions and lets are evaluated, and the
results of other terms of types other than Booleans are the same only if the terms are. An atom under
lets is the term of these lets of it, and whether the value of a let is defined is an atom too.

`poss` gives the results that an atom may have. It leaves out those that the types of the variables
exclude.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge
open Inox.Closures (truth4)
open Inox.Simplified (Res4 res4 res4_bool)
open Inox.Lowered (exprEq exprEq_eq)

/-- What the evaluation of a term finds: that it needs the result of an atom, the result, or that the
result is that of another term. -/
inductive Out where
  | need (a : Expr)
  | res (r : Res4)
  | term (d : Expr)

/-- What the evaluation finds after a condition. -/
def Out.cond (o tt ff : Out) : Out :=
  match o with
  | .res (.val true) => tt
  | .res (.val false) => ff
  | .res r => .res r
  | .need a | .term a => .need a

/-- What the evaluation finds of the negation. -/
def Out.neg : Out → Out
  | .res r => .res r.not
  | .need a | .term a => .need a

/-- What the cases of the results of atoms need: another atom, nothing, or another way. -/
inductive Compared where
  | need (a : Expr)
  | ok
  | fail

/-- Whether what the evaluation of a term finds is right for what that of a term before it finds:
the same value and, with `keep`, stuck where it is. -/
def Out.sameAs (keep : Bool) : Out → Out → Compared
  | .need a, _ => .need a
  | .res .oof, _ => .ok
  | .res .stuck, o => if keep then (match o with
    | .need a => .need a
    | .res .stuck => .ok
    | _ => .fail) else .ok
  | .res (.val v), o => match o with
    | .need a => .need a
    | .res (.val w) => if v = w then .ok else .fail
    | _ => .fail
  | .term d, o => match o with
    | .need a => .need a
    | .term d' => if exprEq 1000 d d' then .ok else .fail
    | _ => .fail

/-- Whether `a` is a negation of propositions, whose atom is whether it holds. -/
def isNeg : Expr → Bool
  | .PropNot _ => true
  | _ => false

/-- The term `e` with `v` in the place of `x`, or under the let of `x` where it can't take the place. -/
def bindIn (x : Id) (v e : Expr) : Expr :=
  if x ∉ fvE e then e else
  match Inox.Simplified.substL x v 1000 e with
  | some e' => if isNeg e' then .Let x v e else e'
  | none => .Let x v e

/-- `e` under the lets of `C`, the last of them first, with their values in the places of their
variables where these can take them. -/
def wrapLets : List (Id × Expr) → Expr → Expr
  | [], e => e
  | (x, v) :: C, e => wrapLets C (bindIn x v e)

/-- The result of the atom `a`, if `ρ` has it. -/
def atomOut (ρ : List (Expr × Res4)) (a : Expr) : Out :=
  match ρ.find? fun p => exprEq 1000 p.1 a with
  | some p => .res p.2
  | none => .need a

/-- What the evaluation of `e` under the lets of `C` finds, given the results `ρ` of atoms: with
`b` the results of Booleans, and otherwise the terms whose results it has. -/
def sev (ρ : List (Expr × Res4)) : Nat → Bool → List (Id × Expr) → Expr → Out
  | 0, b, C, e => if b then .need (wrapLets C e) else .term (wrapLets C e)
  | n + 1, b, C, e =>
    match e, b with
    | .Let x v a, b =>
      let d := wrapLets C (.Let x v (.BooleanLiteral true))
      (atomOut ρ d).cond (sev ρ n b ((x, v) :: C) a) (.need d)
    | .IfExpr c x y, b => (sev ρ n true C c).cond (sev ρ n b C x) (sev ρ n b C y)
    | .Assume p x, b => (sev ρ n true C p).cond (sev ρ n b C x) (.res .stuck)
    | .BooleanLiteral v, true => .res (.val v)
    | .Not a, true => (sev ρ n true C a).neg
    | .And [], true => .res (.val true)
    | .And (a :: es), true => (sev ρ n true C a).cond (sev ρ n true C (.And es)) (.res (.val false))
    | .Or [], true => .res (.val false)
    | .Or (a :: es), true => (sev ρ n true C a).cond (.res (.val true)) (sev ρ n true C (.Or es))
    | .Implies a c, true => (sev ρ n true C a).cond (sev ρ n true C c) (.res (.val true))
    | .LessThan a c, true => (atomOut ρ (wrapLets C (.GreaterEquals a c))).neg
    | .LessEquals a c, true => (atomOut ρ (wrapLets C (.GreaterThan a c))).neg
    | .PropNot _, true => .res .stuck
    | e, true => atomOut ρ (wrapLets C e)
    | e, false => .term (wrapLets C e)

/-- That one of the facts, which `ev` evaluates, doesn't hold, or an atom that one of them needs. -/
def factLeaf (ev : Expr → Out) (Fs : List Expr) : Compared :=
  if Fs.any (fun f => match ev f with
    | .res r => r != .val true
    | _ => false) then .ok
  else ((Fs.findSome? fun f => match ev f with
    | .need a => some a
    | _ => none).map .need).getD .fail

/-- Whether `f` accepts all of the list, where each call takes some of the budget. -/
def allBudget {α : Type} (f : α → Nat → Option Nat) : List α → Nat → Option Nat
  | [], m => some m
  | a :: as, m => (f a m).bind (allBudget f as)

/-- Whether in all cases of the results of the atoms `leaf` accepts them, or `facts` finds that a
fact doesn't hold: the cases with the results `ρ`, up to `n` more atoms and as many cases as the
budget, which it returns without those it took. -/
def casesFrom (poss : Expr → List Res4) (leaf facts : List (Expr × Res4) → Compared) :
    Nat → List (Expr × Res4) → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, ρ, m =>
    if m = 0 then none
    else
      let split := fun a =>
        allBudget (fun r => casesFrom poss leaf facts n ((a, r) :: ρ)) (poss a) (m - 1)
      match leaf ρ with
      | .ok => some (m - 1)
      | .need a => split a
      | .fail => match facts ρ with
        | .ok => some (m - 1)
        | .need a => split a
        | .fail => none

/-- Whether `t'` has the value of `t` where the facts hold and, with `keep`, gets stuck where `t`
does. With `b`, the terms are Booleans. -/
def byCases (keep b : Bool) (poss : Expr → List Res4) (Fs : List Expr) (t t' : Expr) : Bool :=
  (casesFrom poss (fun ρ => (sev ρ 1000 b [] t).sameAs keep (sev ρ 1000 b [] t'))
    (fun ρ => factLeaf (sev ρ 1000 true []) Fs) 200 [] 4000).isSome

/-! ## Soundness -/

section
variable {O : Oracle} {P : Program}

/-- The result of the atom `a`: that of its value as a Boolean, or, of `(pnot a)`, whether `a` holds
or fails. -/
noncomputable def atomRes (O : Oracle) (P : Program) (k : Int) (env : Env) : Expr → Res4
  | .PropNot a => truth4 (ftruth noGraph O P k env a)
  | a => res4 (feval noGraph O P k env a)

theorem atomRes_of {k : Int} {env : Env} {a : Expr} (h : isNeg a = false) :
    atomRes O P k env a = res4 (feval noGraph O P k env a) := by
  cases a <;> first | rfl | simp [isNeg] at h

theorem wrapLets_neg : ∀ {C : List (Id × Expr)} {e : Expr}, isNeg e = false →
    isNeg (wrapLets C e) = false
  | [], _, h => h
  | (x, v) :: C, e, h => wrapLets_neg (C := C) (by
    unfold bindIn; split
    · exact h
    split
    · split
      · rfl
      · next hn => simpa using hn
    · rfl)

/-- What the evaluation finds is right for the result `r` of the term. -/
def Out.Good (O : Oracle) (P : Program) (k : Int) (env : Env) (b : Bool) (o : Out)
    (r : Result Value) : Prop :=
  match o with
  | .need _ => True
  | .res q => if b then res4 r = q else (q = .stuck ∧ r = .Stuck) ∨ (q = .oof ∧ r = .OutOfFuel)
  | .term d => b = false ∧ r = feval noGraph O P k env d

theorem good_cond {k : Int} {env env' : Env} {b : Bool} {o tt ff : Out} {c : Expr}
    {r : Result Value} (h : o.Good O P k env true (feval noGraph O P k env' c))
    (h1 : feval_bool noGraph O P k env' c = .Ok true → tt.Good O P k env b r)
    (h2 : feval_bool noGraph O P k env' c = .Ok false → ff.Good O P k env b r)
    (h3 : feval_bool noGraph O P k env' c = .Stuck → r = .Stuck)
    (h4 : feval_bool noGraph O P k env' c = .OutOfFuel → r = .OutOfFuel) :
    (o.cond tt ff).Good O P k env b r := by
  cases o with
  | need a => trivial
  | term a => exact trivial
  | res q =>
    simp only [Out.Good, ite_true] at h
    rw [res4_bool] at h
    cases hc : feval_bool noGraph O P k env' c with
    | Ok v =>
      rw [hc] at h; subst h
      cases v
      · exact h2 hc
      · exact h1 hc
    | Stuck =>
      rw [hc] at h; subst h
      rw [h3 hc]
      cases b <;> simp [Out.cond, Out.Good, res4]
    | OutOfFuel =>
      rw [hc] at h; subst h
      rw [h4 hc]
      cases b <;> simp [Out.cond, Out.Good, res4]

/-- Where the value of the let is defined, the term under it has the value of the term where `x` has
this value. -/
theorem bindIn_eval {k : Int} {env : Env} {x : Id} {v e : Expr} {w : Value}
    (hw : feval noGraph O P k env v = .Ok w) :
    feval noGraph O P k env (bindIn x v e) = feval noGraph O P k (env_bind env x w) e := by
  unfold bindIn
  split
  · next hx =>
    obtain ⟨tys, vs⟩ := env
    refine Inox.FLocal.feval_local (fun z hz => ?_) k
    have hzx : z ≠ x := fun h => hx (h ▸ fvE_sound e hz)
    simp only [lookup_var, hzx, dite_false]
  split
  · next e' he =>
    split
    · simp only [fevalA, hw]
    · exact (Inox.Simplified.substL_eval Inox.FLocal.asmC_local hw 1000 e e' he).symm
  · simp only [fevalA, hw]

/-- Terms under the lets of `C` have in `env` the results that they have in `env'`. -/
def UnderLets (O : Oracle) (P : Program) (k : Int) (env env' : Env) (C : List (Id × Expr)) : Prop :=
  ∀ e, feval noGraph O P k env (wrapLets C e) = feval noGraph O P k env' e

theorem atom_good {ρ : List (Expr × Res4)} {k : Int} {env : Env}
    (hρ : ∀ p ∈ ρ, atomRes O P k env p.1 = p.2) {a : Expr} (ha : isNeg a = false) :
    (atomOut ρ a).Good O P k env true (feval noGraph O P k env a) := by
  unfold atomOut
  split
  · next p hp =>
    have he := exprEq_eq _ _ _ (by simpa using List.find?_some hp)
    simp only [Out.Good, ite_true]
    rw [← atomRes_of ha, ← he]
    exact hρ p (List.mem_of_find?_eq_some hp)
  · trivial

theorem neg_good {k : Int} {env : Env} {o : Out} {r r' : Result Value}
    (h : o.Good O P k env true r) (hr : res4 r' = (res4 r).not) :
    o.neg.Good O P k env true r' := by
  cases o with
  | need a => trivial
  | term a => trivial
  | res q =>
    simp only [Out.Good, ite_true] at h
    simp only [Out.neg, Out.Good, ite_true]
    rw [hr, h]

theorem sev_good {ρ : List (Expr × Res4)} {k : Int} {env : Env}
    (hρ : ∀ p ∈ ρ, atomRes O P k env p.1 = p.2) :
    ∀ (n : Nat) (b : Bool) (C : List (Id × Expr)) (e : Expr) (env' : Env), UnderLets O P k env env' C →
      (sev ρ n b C e).Good O P k env b (feval noGraph O P k env' e) := by
  have atom : ∀ (C : List (Id × Expr)) (e : Expr) (env' : Env), isNeg e = false →
      UnderLets O P k env env' C →
      (atomOut ρ (wrapLets C e)).Good O P k env true (feval noGraph O P k env' e) := by
    intro C e env' he hC
    rw [← hC e]; exact atom_good hρ (wrapLets_neg he)
  intro n
  induction n with
  | zero =>
    intro b C e env' hC
    cases b
    · exact ⟨rfl, (hC e).symm⟩
    · trivial
  | succ n ih =>
    intro b C e env' hC
    unfold sev
    split
    · next x v a =>
      have hd := atom C (.Let x v (.BooleanLiteral true)) env' rfl hC
      refine good_cond hd (fun h => ?_) (fun _ => trivial) (fun h => ?_) fun h => ?_
      · rw [Inox.Simplified.eval_bool_ok] at h
        simp only [fevalA] at h ⊢
        split at h
        · next w hw =>
          refine ih b ((x, v) :: C) a _ fun e => ?_
          simp only [wrapLets]
          rw [hC, bindIn_eval hw]
        all_goals cases h
      all_goals
        simp only [feval_boolA, fevalA] at h ⊢
        cases hv : feval noGraph O P k env' v <;> simp_all
    · next c x y =>
      refine good_cond (ih true C c env' hC) (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_ <;>
        simp only [fevalA, h, ↓reduceDIte, Bool.false_eq_true]
      · exact ih b C x env' hC
      · exact ih b C y env' hC
    · next p x =>
      refine good_cond (ih true C p env' hC) (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_ <;>
        simp only [fevalA, h, ↓reduceDIte, Bool.false_eq_true]
      · exact ih b C x env' hC
      · cases b <;> simp [Out.Good, res4]
    · next v => simp [Out.Good, fevalA, res4]
    · next a =>
      refine neg_good (ih true C a env' hC) ?_
      rw [res4_bool k env' a]
      simp only [fevalA]
      cases feval_bool noGraph O P k env' a <;> rfl
    · simp [Out.Good, fevalA, feval_andA, res4]
    · next a es =>
      have hes := ih true C (.And es) env' hC
      simp only [fevalA] at hes ⊢
      rw [feval_andA]
      refine good_cond (ih true C a env' hC) (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_ <;>
        simp only [h, ↓reduceDIte, Bool.false_eq_true]
      · exact hes
      · simp [Out.Good, res4]
    · simp [Out.Good, fevalA, feval_orA, res4]
    · next a es =>
      have hes := ih true C (.Or es) env' hC
      simp only [fevalA] at hes ⊢
      rw [feval_orA]
      refine good_cond (ih true C a env' hC) (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_ <;>
        simp only [h, ↓reduceDIte, Bool.false_eq_true]
      · simp [Out.Good, res4]
      · exact hes
    · next a c =>
      refine good_cond (ih true C a env' hC) (fun h => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_ <;>
        simp only [fevalA, h, ↓reduceDIte, Bool.false_eq_true]
      · have hc := ih true C c env' hC
        cases ho : sev ρ n true C c with
        | need a => trivial
        | term a => rw [ho] at hc; exact absurd hc.1 (by simp)
        | res q =>
          rw [ho] at hc
          simp only [Out.Good, ite_true] at hc ⊢
          rw [res4_bool] at hc
          rw [← hc]
          cases feval_bool noGraph O P k env' c <;> rfl
      · simp [Out.Good, res4]
    · next a c =>
      refine neg_good (atom C (.GreaterEquals a c) env' rfl hC) ?_
      simp only [fevalA, arith_le]
      cases feval noGraph O P k env' a with
      | Ok va =>
        cases feval noGraph O P k env' c with
        | Ok vb => cases hx : arith_lt va vb <;> simp [res4, Res4.not, hx]
        | _ => simp [res4, Res4.not]
      | _ => simp [res4, Res4.not]
    · next a c =>
      refine neg_good (atom C (.GreaterThan a c) env' rfl hC) ?_
      simp only [fevalA, arith_le]
      cases feval noGraph O P k env' a with
      | Ok va =>
        cases feval noGraph O P k env' c with
        | Ok vb => cases hx : arith_lt vb va <;> simp [res4, Res4.not, hx]
        | _ => simp [res4, Res4.not]
      | _ => simp [res4, Res4.not]
    · simp [Out.Good, fevalA, res4]
    · next hn =>
      refine atom C e env' ?_ hC
      cases e <;> first | rfl | exact absurd rfl (hn _)
    · exact ⟨rfl, (hC _).symm⟩

/-- The result of the atom `a` with enough fuel. -/
def SettlesTo (O : Oracle) (P : Program) (env : Env) (a : Expr) (r : Res4) : Prop :=
  ∃ K, ∀ k, K ≤ k → atomRes O P k env a = r

/-- What each fuel gives, more of it gives too, so there is a result with enough. -/
theorem settles_of_le {α : Type} {f : Int → Result α} {g : Result α → Res4}
    (hf : ∀ {n m : Int}, n ≤ m → Le (f n) (f m)) : ∃ r K, ∀ k, K ≤ k → g (f k) = r := by
  by_cases h : ∃ k, f k ≠ .OutOfFuel
  · obtain ⟨k, hk⟩ := h
    refine ⟨g (f k), k, fun m hm => ?_⟩
    have := hf hm
    cases hr : f k with
    | Ok v => rw [this.ok hr]
    | Stuck => rw [this.stuck hr]
    | OutOfFuel => exact absurd hr hk
  · refine ⟨g .OutOfFuel, 0, fun m _ => ?_⟩
    have := fun h' => h ⟨m, h'⟩
    rw [Classical.not_not.mp this]

/-- Every atom has a result with enough fuel. -/
theorem settles_some (hO : O.Sound) (env : Env) (a : Expr) : ∃ r, SettlesTo O P env a r := by
  unfold SettlesTo atomRes
  split
  · exact settles_of_le (f := fun k => ftruth noGraph O P k env _) (g := truth4)
      fun h => Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) h _ env
  · exact settles_of_le (f := fun k => feval noGraph O P k env a) (g := res4)
      fun h => Inox.FMono.feval_mono_allA hO (Asm.Le.refl _) h _ env

theorem settles_all {env : Env} : ∀ {ρ : List (Expr × Res4)}, (∀ p ∈ ρ, SettlesTo O P env p.1 p.2) →
    ∃ K, ∀ k, K ≤ k → ∀ p ∈ ρ, atomRes O P k env p.1 = p.2
  | [], _ => ⟨0, fun _ _ p hp => by cases hp⟩
  | q :: ρ, h => by
    obtain ⟨K, hK⟩ := settles_all fun p hp => h p (.tail _ hp)
    obtain ⟨K', hK'⟩ := h q (.head _)
    refine ⟨max K K', fun k hk p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hK' k (Int.le_trans (Int.le_max_right _ _) hk)
    · exact hK k (Int.le_trans (Int.le_max_left _ _) hk) p hp

theorem allBudget_mem {α : Type} {f : α → Nat → Option Nat} : ∀ {l : List α} {m m' : Nat},
    allBudget f l m = some m' → ∀ a ∈ l, ∃ i j, f a i = some j
  | [], _, _, _, a, ha => by cases ha
  | b :: l, m, m', h, a, ha => by
    simp only [allBudget, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, h⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨m, i, hi⟩
    · exact allBudget_mem h a ha

/-- What `leaf` and `facts` give in the case of the results that the atoms have, the check of all
cases gives. -/
theorem casesFrom_sound (hO : O.Sound) {poss : Expr → List Res4}
    {leaf facts : List (Expr × Res4) → Compared} {env : Env} {Q : Prop}
    (hp : ∀ a r, SettlesTo O P env a r → r ∈ poss a)
    (h1 : ∀ ρ, (∀ p ∈ ρ, SettlesTo O P env p.1 p.2) → leaf ρ = .ok → Q)
    (h2 : ∀ ρ, (∀ p ∈ ρ, SettlesTo O P env p.1 p.2) → facts ρ = .ok → Q) :
    ∀ (n : Nat) (ρ : List (Expr × Res4)) (m m' : Nat), (∀ p ∈ ρ, SettlesTo O P env p.1 p.2) →
      casesFrom poss leaf facts n ρ m = some m' → Q := by
  intro n
  induction n with
  | zero => intro ρ m m' _ h; simp [casesFrom] at h
  | succ n ih =>
    intro ρ m m' hρ h
    have split : ∀ a i j, allBudget (fun r => casesFrom poss leaf facts n ((a, r) :: ρ))
        (poss a) i = some j → Q := by
      intro a i j h
      obtain ⟨r, hr⟩ := settles_some hO env a
      obtain ⟨i', j', h'⟩ := allBudget_mem h r (hp a r hr)
      refine ih _ i' j' (fun p hp => ?_) h'
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hr
      · exact hρ p hp
    unfold casesFrom at h
    split at h
    · cases h
    dsimp only at h
    split at h
    · next ho => exact h1 ρ hρ ho
    · exact split _ _ _ h
    · split at h
      · next ho => exact h2 ρ hρ ho
      · exact split _ _ _ h
      · cases h

/-- A fact that `factLeaf` finds not to hold. -/
theorem factLeaf_ok {ev : Expr → Out} {Fs : List Expr} (h : factLeaf ev Fs = .ok) :
    ∃ f ∈ Fs, ∃ r, ev f = .res r ∧ r ≠ .val true := by
  unfold factLeaf at h
  split at h
  · next hany =>
    obtain ⟨f, hf, hr⟩ := List.any_eq_true.mp hany
    split at hr
    · next r hr' => exact ⟨f, hf, r, hr', by simpa using hr⟩
    · cases hr
  · generalize List.findSome? _ Fs = o at h
    cases o <;> cases h

/-- `t'` has the value of `t` and, with `keep`, gets stuck where `t` does, with enough fuel. With
`b`, the results are compared as those of Booleans. -/
def CasesKeep (O : Oracle) (P : Program) (keep b : Bool) (env : Env) (t t' : Expr) : Prop :=
  ∃ K, ∀ k, K ≤ k →
    let r := feval noGraph O P k env t
    let r' := feval noGraph O P k env t'
    if b then (∀ v, res4 r = .val v → res4 r' = .val v) ∧
      (keep = true → res4 r = .stuck → res4 r' = .stuck)
    else (∀ v, r = .Ok v → r' = .Ok v) ∧ (keep = true → r = .Stuck → r' = .Stuck)

theorem byCases_sound (hO : O.Sound)
    {keep b : Bool} {poss : Expr → List Res4} {Fs : List Expr} {t t' : Expr} {env : Env}
    (hp : ∀ a r, SettlesTo O P env a r → r ∈ poss a)
    (hF : ∀ f ∈ Fs, ∃ K, ∀ k, K ≤ k → feval noGraph O P k env f = .Ok (.BoolV true))
    (h : byCases keep b poss Fs t t' = true) : CasesKeep O P keep b env t t' := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  refine casesFrom_sound hO hp (fun ρ hρ h => ?_) (fun ρ hρ h => ?_) 200 [] 4000 m
    (fun _ h => by cases h) hm <;> obtain ⟨K, hK⟩ := settles_all hρ
  · refine ⟨K, fun k hk => ?_⟩
    have h1 := sev_good (hK k hk) 1000 b [] t env fun _ => rfl
    have h2 := sev_good (hK k hk) 1000 b [] t' env fun _ => rfl
    revert h h1 h2
    generalize sev ρ 1000 b [] t = o
    generalize sev ρ 1000 b [] t' = o'
    intro h h1 h2
    unfold Out.sameAs at h
    split at h
    · cases h
    · cases b <;> simp only [Out.Good, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq,
        false_and, true_and, false_or] at h1 ⊢ <;> simp [h1]
    · split at h
      · split at h
        · cases h
        · cases b <;> simp only [Out.Good, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq,
            false_and, true_and, or_false] at h1 h2 ⊢ <;> simp [h1, h2]
        · cases h
      · next hkeep =>
        cases b <;> simp only [Out.Good, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq,
          false_and, true_and, or_false] at h1 ⊢ <;> simp [h1, hkeep]
    · split at h
      · cases h
      · split at h
        · next hvw =>
          subst hvw
          cases b <;> simp only [Out.Good, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq,
            false_and, or_false] at h1 h2 ⊢
          simp [h1, h2]
        · cases h
      · cases h
    · split at h
      · cases h
      · split at h
        · next hd =>
          have hd := exprEq_eq _ _ _ hd
          subst hd
          obtain ⟨rfl, h1⟩ := h1
          simp only [Bool.false_eq_true, ite_false]
          rw [h1, h2.2]
          exact ⟨fun _ h => h, fun _ h => h⟩
        · cases h
      · cases h
  · exfalso
    obtain ⟨f, hf, r, hr, hne⟩ := factLeaf_ok h
    obtain ⟨K', hK'⟩ := hF f hf
    have h1 := sev_good (hK (max K K') (Int.le_max_left _ _)) 1000 true [] f env fun _ => rfl
    rw [hr, hK' _ (Int.le_max_right _ _)] at h1
    exact hne h1.symm

end

end Inox.Joined
