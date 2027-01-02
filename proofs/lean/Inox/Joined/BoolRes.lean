/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section

/-! Expressions with Boolean results.

What an expression returns, and what each function that it returns the result of returns, is a
Boolean operation (`boolRes`, `boolExpr`). An invariant of `boolInv` thus never evaluates to a
proposition, whatever the answers to the assumptions (`boolInv_call_with`). -/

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
    | .Ok (.FunDef _ _ _ _ _ body) => boolRes B body
    | _ => true

/-- The functions of `B` and those whose calls give their results. -/
def growB (fs : List FunDef) (B : List Id) : List Id :=
  (B ++ B.flatMap fun f => match lookup_fun fs f with
    | .Ok (.FunDef _ _ _ _ _ body) => resCalls body
    | _ => []).eraseDups

/-- `growB` `n` times. -/
def growN (fs : List FunDef) : Nat → List Id → List Id
  | 0, B => B
  | n + 1, B => growN fs n (growB fs B)

/-- The expression `e` gives a Boolean, with the functions whose calls give its result. -/
def boolExpr (fs : List FunDef) (e : Expr) : Bool :=
  let B := growN fs (fs.length + 1) (resCalls e)
  boolRes B e && boolFunsOk fs B

/-- The invariant `f` gives Booleans, with the functions whose calls give its results. -/
def boolInv (fs : List FunDef) (f : Id) : Bool := boolExpr fs (.FunctionInvocation f [] [])

/-- The functions whose calls give the results of the invariant `f`, with `f`, as `boolInv` finds them. -/
def boolSet (fs : List FunDef) (f : Id) : List Id := growN fs (fs.length + 1) [f]

/-- The invariants of the sorts `ss` give Booleans (`boolInv`). -/
def invsBool (fs : List FunDef) (ss : List ADTSort) : Bool :=
  ss.all fun | .Sort _ _ (some i) _ => boolInv fs i | _ => true

theorem invsBool_lookup {fs : List FunDef} (h : invsBool fs ss = true) {s s' : Id} {tps : List Id} {i : Id}
    {eq : Option Id} (hs : lookup_sort ss s = .Ok (.Sort s' tps (some i) eq)) : boolInv fs i = true := by
  induction ss with
  | nil => simp [lookup_sort] at hs
  | cons srt rest ih =>
    obtain ⟨t, a, b, c⟩ := srt
    simp only [invsBool, List.all_cons, Bool.and_eq_true] at h
    simp only [lookup_sort] at hs
    split at hs
    · cases hs; simpa using h.1
    · exact ih h.2 hs

/-! ## In guarded evaluation, with any answers -/

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int}

theorem and_with_bool {env : Env} : ∀ {es : List Expr} {v : Value},
    eval_and_with O qa P g n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_and_with] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [eval_and_with] at h
    split at h
    · split at h
      · exact and_with_bool h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem or_with_bool {env : Env} : ∀ {es : List Expr} {v : Value},
    eval_or_with O qa P g n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_or_with] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [eval_or_with] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact or_with_bool h
    · cases h
    · cases h

/-- An expression of `boolRes` evaluates to a Boolean, where the calls of the functions of `B` at the fuel do. -/
theorem eval_with_boolRes {B : List Id}
    (ihc : ∀ f, B.contains f = true → ∀ tps tenv vs r,
      call_with O qa P g n f tps tenv vs = .Ok r → ∃ b, r = .BoolV b) :
    ∀ (e : Expr) (env : Env) (v : Value), boolRes B e = true → eval_with O qa P g n env e = .Ok v →
      ∃ b, v = .BoolV b
  | .BooleanLiteral _, _, _, _, he => by rw [eval_with] at he; cases he; exact ⟨_, rfl⟩
  | .And _, _, _, _, he => by rw [eval_with] at he; exact and_with_bool he
  | .Or _, _, _, _, he => by rw [eval_with] at he; exact or_with_bool he
  | .IfExpr c a b, env, v, h, he => by
    simp only [boolRes, Bool.and_eq_true] at h
    rw [eval_with] at he
    split at he
    · split at he
      · exact eval_with_boolRes ihc a env v h.1 he
      · exact eval_with_boolRes ihc b env v h.2 he
    · cases he
    · cases he
  | .Let x e b, env, v, h, he => by
    simp only [boolRes] at h
    rw [eval_with] at he
    split at he
    · exact eval_with_boolRes ihc b _ v h he
    · cases he
    · cases he
  | .Assume c b, env, v, h, he => by
    simp only [boolRes] at h
    rw [eval_with] at he
    split at he
    · split at he
      · exact eval_with_boolRes ihc b env v h he
      · cases he
    · cases he
    · cases he
  | .FunctionInvocation f tps args, env, v, h, he => by
    simp only [boolRes] at h
    rw [eval_with] at he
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
    rw [eval_with] at he
    repeat' (first | split at he | (cases he; exact ⟨_, rfl⟩) | (simp at he))
end

/-- The calls of the functions of `B` give Booleans, with any answers, where their bodies are of
`boolRes`. -/
theorem call_with_boolRes {O : Oracle} {qa : Question → Bool} {g : Bool}
    {fs : List FunDef} {cs ss is eqs ft} {B : List Id} (hB : boolFunsOk fs B = true) :
    ∀ (k : Nat) (fuel : Int), fuel.toNat ≤ k → ∀ f, B.contains f = true → ∀ tps tenv vs r,
      call_with O qa (.Program fs cs ss is eqs ft) g fuel f tps tenv vs = .Ok r → ∃ b, r = .BoolV b
  | k, fuel, hk, f, hf, tps, tenv, vs, r, h => by
    rw [call_with] at h
    split at h
    · cases h
    · simp only at h
      split at h
      · next fd hfd =>
        rcases fd with ⟨g', tparams, params, pts, rt, body⟩
        simp only at h
        split at h
        · have hb : boolRes B body = true := by
            have := List.all_eq_true.mp hB f (List.contains_iff_mem.mp hf)
            simpa [hfd] using this
          match k with
          | 0 => omega
          | k + 1 =>
            exact eval_with_boolRes (fun g hg _ _ _ _ hc =>
              call_with_boolRes hB k (fuel - 1) (by omega) g hg _ _ _ _ hc) body _ r hb h
        · cases h
        · cases h
      · cases h
      · cases h

/-- The calls of an invariant of `boolInv` give Booleans, with any answers. -/
theorem boolInv_call_with {O : Oracle} {qa : Question → Bool} {g : Bool} {fs : List FunDef} {cs ss is eqs ft}
    {f : Id} (h : boolInv fs f = true) {fuel : Int} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value}
    {r : Value} (hc : call_with O qa (.Program fs cs ss is eqs ft) g fuel f tps tenv vs = .Ok r) :
    ∃ b, r = .BoolV b := by
  simp only [boolInv, boolExpr, boolRes, resCalls, Bool.and_eq_true] at h
  exact call_with_boolRes h.2 fuel.toNat fuel (Nat.le_refl _) f h.1 _ _ _ _ hc

end Inox.Joined
