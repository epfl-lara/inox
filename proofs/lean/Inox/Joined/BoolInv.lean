/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Typing
import Inox.FSound
import Inox.Joined.HeldExpr

/-! Invariants that are Boolean.

An invariant of a datatype holds of a value where its call evaluates to `true` or to a
proposition that holds. The checks of the certificate are Boolean: they assume that the
invariants of the values of the input evaluate to `true`. That holds of the invariants that never
evaluate to a proposition, which `invsBool` checks syntactically: what each invariant returns,
and what each function it returns the result of returns, is a Boolean operation. -/

namespace Inox.Joined

open Inox.Semantics

/-- The expression `e` gives a Boolean, where its result is that of a call, of a function of
`B`. -/
def boolRes (B : List Id) : Expr → Bool
  | .BooleanLiteral _ | .And _ | .Or _ | .Implies _ _ | .Not _ | .Equals _ _
  | .IsConstructor _ _ | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _
  | .GreaterEquals _ _ | .ElementOfSet _ _ => true
  | .IfExpr _ a b => boolRes B a && boolRes B b
  | .Let _ _ b => boolRes B b
  | .Assume _ b => boolRes B b
  | .FunctionInvocation f _ _ => B.contains f
  | _ => false

/-- The functions whose calls give the result of `e`. -/
def resCalls : Expr → List Id
  | .IfExpr _ a b => resCalls a ++ resCalls b
  | .Let _ _ b => resCalls b
  | .Assume _ b => resCalls b
  | .FunctionInvocation f _ _ => [f]
  | _ => []

/-- The bodies of the functions of `B` give Booleans, where the functions of `B` do. -/
def boolFunsOk (fs : List FunDef) (B : List Id) : Bool :=
  B.all fun f => match lookup_fun fs f with
    | .Ok (.FunDef _ _ _ body) => boolRes B body
    | _ => true

/-- The functions of `B` and those whose calls give their results. -/
def growB (fs : List FunDef) (B : List Id) : List Id :=
  (B ++ B.flatMap fun f => match lookup_fun fs f with
    | .Ok (.FunDef _ _ _ body) => resCalls body
    | _ => []).eraseDups

/-- `growB` `n` times. -/
def growN (fs : List FunDef) : Nat → List Id → List Id
  | 0, B => B
  | n + 1, B => growN fs n (growB fs B)

/-- The invariants of the sorts `ss` give Booleans, with the functions whose calls give their
results. -/
def invsBool (fs : List FunDef) (ss : List ADTSort) : Bool :=
  let B := growN fs (fs.length + 1) (invNames ss)
  boolFunsOk fs B && (invNames ss).all B.contains

/-- The expression `e` gives a Boolean, with the functions whose calls give its result. -/
def boolExpr (fs : List FunDef) (e : Expr) : Bool :=
  let B := growN fs (fs.length + 1) (resCalls e)
  boolRes B e && boolFunsOk fs B

/-- Every call of `f` that gives a value gives a Boolean. -/
def BoolFn (O : Oracle) (P : Program) (f : Id) : Prop :=
  ∀ fuel tps tenv vs r, call O P fuel f tps tenv vs = .Ok r → ∃ b, r = .BoolV b

/-- The invariants of the sorts of the program give Booleans. -/
def InvsBool (O : Oracle) : Program → Prop
  | P@(.Program _ _ ss _ _ _) => ∀ s s0 tps f eq,
      lookup_sort ss s = .Ok (.Sort s0 tps (some f) eq) → BoolFn O P f

/-- The invariants of the sorts of the program have, in the evaluator of the proofs, the values
that they have in the semantics: their evaluations go through no assumption of a proposition
that doesn't hold. -/
def InvsHeld (O : Oracle) : Program → Prop
  | P@(.Program _ _ ss _ _ _) => ∀ s s0 tps f eq,
      lookup_sort ss s = .Ok (.Sort s0 tps (some f) eq) → ∀ fuel targs tenv vs r,
        call O P fuel f targs tenv vs = .Ok r → fcall noGraph O P fuel f targs tenv vs = .Ok r

/-- The predicates of the refinements that values are of, where they are held with the functions
of `B` (`heldE`), have, in the evaluator of the proofs, the values that they have in the
semantics. A predicate that isn't held may go through the assumption of a proposition that
fails, which the semantics goes through and the evaluator of the proofs doesn't
(`not_refsHeldAll`). -/
def RefsHeld (O : Oracle) (P : Program) (B : List Id) : Prop :=
  ∀ E y U p v, O.has_type P E v (.RefinementType y U p) = true → heldE B p = true → ∀ fuel w,
    eval O P fuel (env_bind E y v) p = .Ok w → feval noGraph O P fuel (env_bind E y v) p = .Ok w

variable {O : Oracle}

theorem eval_and_bool {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, eval_and O P fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_and] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [eval_and] at h
    split at h
    · split at h
      · exact eval_and_bool h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem eval_or_bool {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, eval_or O P fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_or] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [eval_or] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact eval_or_bool h
    · cases h
    · cases h

/-- An expression of `boolRes` evaluates to a Boolean, where the calls of the functions of `B`
with the fuel give Booleans. -/
theorem eval_boolRes (hO : O.Sound) {P : Program} {B : List Id} {fuel : Int}
    (ihc : ∀ f, B.contains f = true → ∀ tps tenv vs r,
      call O P fuel f tps tenv vs = .Ok r → ∃ b, r = .BoolV b) :
    ∀ (e : Expr) (env : Env) (v : Value), boolRes B e = true → eval O P fuel env e = .Ok v →
      ∃ b, v = .BoolV b
  | .BooleanLiteral _, _, _, _, he => by rw [eval] at he; cases he; exact ⟨_, rfl⟩
  | .And _, _, _, _, he => by rw [eval] at he; exact eval_and_bool he
  | .Or _, _, _, _, he => by rw [eval] at he; exact eval_or_bool he
  | .IfExpr c a b, env, v, h, he => by
    simp only [boolRes, Bool.and_eq_true] at h
    rw [eval] at he
    split at he
    · split at he
      · exact eval_boolRes hO ihc a env v h.1 he
      · exact eval_boolRes hO ihc b env v h.2 he
    · cases he
    · cases he
  | .Let x e b, env, v, h, he => by
    simp only [boolRes] at h
    rw [eval] at he
    split at he
    · exact eval_boolRes hO ihc b _ v h he
    · cases he
    · cases he
  | .Assume c b, env, v, h, he => by
    simp only [boolRes] at h
    rw [eval] at he
    split at he
    · split at he
      · exact eval_boolRes hO ihc b env v h he
      · cases he
    · cases he
    · cases he
  | .FunctionInvocation f tps args, env, v, h, he => by
    simp only [boolRes] at h
    rw [eval] at he
    split at he
    · exact ihc f h _ _ _ _ he
    · cases he
    · cases he
  | .Implies _ _, _, _, _, he
  | .Not _, _, _, _, he
  | .Equals _ _, _, _, _, he
  | .IsConstructor _ _, _, _, _, he
  | .LessThan _ _, _, _, _, he
  | .GreaterThan _ _, _, _, _, he
  | .LessEquals _ _, _, _, _, he
  | .GreaterEquals _ _, _, _, _, he
  | .ElementOfSet _ _, _, _, _, he => by
    rw [eval] at he
    repeat' (first | split at he | (cases he; exact ⟨_, rfl⟩) | (simp at he; done))

/-- The calls of the functions of `B` give Booleans, where their bodies are of `boolRes`. -/
theorem call_boolRes (hO : O.Sound) {fs : List FunDef} {cs ss is eqs ft} {B : List Id}
    (hB : boolFunsOk fs B = true) :
    ∀ (k : Nat) (fuel : Int), fuel.toNat ≤ k → ∀ f, B.contains f = true → ∀ tps tenv vs r,
      call O (.Program fs cs ss is eqs ft) fuel f tps tenv vs = .Ok r → ∃ b, r = .BoolV b
  | k, fuel, hk, f, hf, tps, tenv, vs, r, h => by
    rw [call] at h
    split at h
    · cases h
    · simp only at h
      split at h
      · next fd hfd =>
        rcases fd with ⟨g, tparams, params, body⟩
        simp only at h
        split at h
        · have hb : boolRes B body = true := by
            have := List.all_eq_true.mp hB f (List.contains_iff_mem.mp hf)
            simpa [hfd] using this
          match k with
          | 0 => omega
          | k + 1 =>
            exact eval_boolRes hO (fun g hg _ _ _ _ hc =>
              call_boolRes hO hB k (fuel - 1) (by omega) g hg _ _ _ _ hc) body _ r hb h
        · cases h
        · cases h
      · cases h
      · cases h

theorem growB_iter_mem {fs : List FunDef} {f : Id} :
    ∀ (n : Nat) {B : List Id}, f ∈ B → f ∈ growN fs n B
  | 0, _, h => h
  | n + 1, B, h => by
    simp only [growN]
    exact growB_iter_mem n (by simp [growB, List.mem_eraseDups, h])

theorem lookup_sort_inv {ss : List ADTSort} {s s0 f : Id} {tps : List Id} {eq : Option Id}
    (h : lookup_sort ss s = .Ok (.Sort s0 tps (some f) eq)) : f ∈ invNames ss := by
  induction ss with
  | nil => simp [lookup_sort] at h
  | cons srt rest ih =>
    rw [lookup_sort] at h
    rcases srt with ⟨t, tps', inv, eq'⟩
    simp only at h
    split at h
    · cases h; simp [invNames]
    · have := ih h
      simp only [invNames, List.mem_filterMap] at this ⊢
      obtain ⟨a, ha, hfa⟩ := this
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

/-- `invsBool` makes the invariants of the program give Booleans. -/
theorem invsBool_sound (hO : O.Sound) {fs : List FunDef} {cs ss is eqs ft}
    (h : invsBool fs ss = true) : InvsBool O (.Program fs cs ss is eqs ft) := by
  simp only [invsBool, Bool.and_eq_true] at h
  intro s s0 tps f eq hs fuel tps' tenv vs r hc
  exact call_boolRes hO h.1 fuel.toNat fuel (Nat.le_refl _) f
    (List.contains_iff_mem.mpr (growB_iter_mem _ (lookup_sort_inv hs))) _ _ _ _ hc

/-- A predicate on a value that is not a proposition evaluates to a value that is not one
either. -/
theorem eval_pure_noprop {O : Oracle} {Q : Program} {x : Id} {v : Value} {p : Expr}
    (h : Inox.Typing.PureExpr x p) (hv : ∀ t e, v ≠ .PropV t e) {fuel : Int}
    {tys : List TypeBinding} {vs : List Binding} :
    ∀ {w : Value}, eval O Q fuel (.Env tys (.Binding x v :: vs)) p = .Ok w →
      ∀ t e, w ≠ .PropV t e := by
  induction h with
  | var => intro w he; simp [eval, env_vars, lookup_var] at he; subst he; exact hv
  | not _ _ =>
    intro w he t e hw; subst hw; simp only [eval] at he
    revert he; cases eval_bool O Q fuel _ _ <;> simp
  | _ =>
    intro w he t e hw; subst hw; simp only [eval] at he
    repeat' (first | split at he | (simp at he; done))
    all_goals
      rename_i a _ _ b _
      revert he
      cases a <;> cases b <;> simp [arith_plus, arith_minus, arith_lt, arith_le, real, bv] <;>
        (repeat' split) <;> (try simp)

/-- An expression of `boolExpr` evaluates to a Boolean. -/
theorem boolExpr_eval (hO : O.Sound) {fs : List FunDef} {cs ss is eqs ft} {e : Expr}
    (h : boolExpr fs e = true) {fuel : Int} {env : Env} {v : Value}
    (he : eval O (.Program fs cs ss is eqs ft) fuel env e = .Ok v) : ∃ b, v = .BoolV b := by
  simp only [boolExpr, Bool.and_eq_true] at h
  exact eval_boolRes hO (fun f hf _ _ _ _ hc =>
    call_boolRes hO h.2 fuel.toNat fuel (Nat.le_refl _) f hf _ _ _ _ hc) e env v h.1 he

/-- A value that holds and is not a proposition is `true`. -/
theorem holds_true {P : Program} {w : Value} (hnp : ∀ a b, w ≠ .PropV a b)
    (hw : value_holds O P w = true) : w = .BoolV true := by
  cases w with
  | BoolV b => simp only [value_holds] at hw; rw [hw]
  | PropV a b => exact absurd rfl (hnp a b)
  | _ => simp [value_holds] at hw

/-- A Boolean that holds is `true`. -/
theorem holds_bool {P : Program} {w : Value} (hb : ∃ b, w = .BoolV b)
    (hw : value_holds O P w = true) : w = .BoolV true := by
  obtain ⟨b, rfl⟩ := hb
  simp only [value_holds] at hw
  rw [hw]

end Inox.Joined
