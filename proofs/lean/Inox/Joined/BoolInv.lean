/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Typing
public import Inox.FSound
public import Inox.Joined.HeldExpr
public import Inox.Joined.NfTy
public import Inox.Joined.BoolRes
import all Inox.Semantics

@[expose] public section


/-! Invariants that are Boolean.

An invariant of a datatype holds of a value where its call evaluates to `true` or to a
proposition that holds. The checks of the certificate that read the calls of the invariants of the
values of the input are Boolean: they assume that these evaluate to `true`. That holds of the invariants
that never evaluate to a proposition, which `boolInv` checks syntactically: what the invariant returns,
and what each function it returns the result of returns, is a Boolean operation. `boolSorts` are the
sorts of a program with these invariants only. An invariant that is a proposition, such as a
quantifier, is read as part of the typing of the values of its sort. -/

namespace Inox.Joined

open Inox.Semantics

/-- The sorts `ss` without the invariants that may give a proposition. -/
def boolSorts (fs : List FunDef) (ss : List ADTSort) : List ADTSort :=
  ss.map fun | .Sort s tps inv eq => .Sort s tps (inv.filter (boolInv fs)) eq

theorem lookup_boolSorts {fs : List FunDef} {s s0 : Id} {tps : List Id} {inv eq : Option Id} :
    ∀ {ss : List ADTSort}, lookup_sort (boolSorts fs ss) s = .Ok (.Sort s0 tps inv eq) →
      ∃ inv', lookup_sort ss s = .Ok (.Sort s0 tps inv' eq) ∧ inv = inv'.filter (boolInv fs)
  | [], h => by simp [boolSorts, lookup_sort] at h
  | .Sort t tps' i e :: ss, h => by
    simp only [boolSorts, List.map_cons, lookup_sort] at h ⊢
    split at h
    · next ht => cases h; exact ⟨i, by rw [dite_eq_left ht], rfl⟩
    · next ht =>
      obtain ⟨inv', h', he⟩ := lookup_boolSorts (ss := ss) h
      exact ⟨inv', by rw [dite_eq_right ht]; exact h', he⟩

/-- An invariant of a sort of `boolSorts` is that of the sort, and gives Booleans. -/
theorem lookup_boolSorts_inv {fs : List FunDef} {ss : List ADTSort} {s s0 f : Id} {tps : List Id}
    {eq : Option Id} (h : lookup_sort (boolSorts fs ss) s = .Ok (.Sort s0 tps (some f) eq)) :
    lookup_sort ss s = .Ok (.Sort s0 tps (some f) eq) ∧ boolInv fs f = true := by
  obtain ⟨inv', h', he⟩ := lookup_boolSorts h
  obtain ⟨hi, hf⟩ := Option.filter_eq_some_iff.mp he.symm
  exact ⟨by rw [h', hi], hf⟩

theorem lookup_boolSorts_of {fs : List FunDef} {s s0 : Id} {tps : List Id} {inv eq : Option Id} :
    ∀ {ss : List ADTSort}, lookup_sort ss s = .Ok (.Sort s0 tps inv eq) →
      lookup_sort (boolSorts fs ss) s = .Ok (.Sort s0 tps (inv.filter (boolInv fs)) eq)
  | [], h => by simp [lookup_sort] at h
  | .Sort t tps' i e :: ss, h => by
    simp only [boolSorts, List.map_cons, lookup_sort] at h ⊢
    split at h
    · next ht => cases h; rw [dite_eq_left ht]
    · next ht => rw [dite_eq_right ht]; exact lookup_boolSorts_of (ss := ss) h

/-- `boolSorts` of the functions and the sorts of a program. -/
def progBoolSorts : Program → List ADTSort
  | .Program fs _ ss _ _ _ => boolSorts fs ss

/-- Every call of `f` that gives a value gives a Boolean. -/
def BoolFn (O : Oracle) (P : Program) (f : Id) : Prop :=
  ∀ fuel tps tenv vs r, call O P true fuel f tps tenv vs = .Ok r → ∃ b, r = .BoolV b

/-- The invariants of `boolSorts` of the program give Booleans. -/
def InvsBool (O : Oracle) : Program → Prop
  | P@(.Program fs _ ss _ _ _) => ∀ s s0 tps f eq,
      lookup_sort (boolSorts fs ss) s = .Ok (.Sort s0 tps (some f) eq) → BoolFn O P f

/-- The invariants of the sorts of the program have, in the evaluator of the proofs, the values
that they have in the semantics (`invsHeld`). -/
def InvsHeld (O : Oracle) : Program → Prop
  | P@(.Program _ _ ss _ _ _) => ∀ s s0 tps f eq,
      lookup_sort ss s = .Ok (.Sort s0 tps (some f) eq) → ∀ fuel targs tenv vs r,
        call O P true fuel f targs tenv vs = .Ok r → fcall noGraph O P fuel f targs tenv vs = .Ok r

/-- An invariant that isn't held (`heldSet`) reads representations of quotients. Those of the invariants of the
sorts give Booleans (`boolInv`) and are of sorts whose values hold no function but those of their type
arguments (`nfSorts`), so that what the solver assumes of the quotients says what they read
(`Inox.Joined.InvsRead`). -/
def readInvsOk (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Bool :=
  invsHeldB fs cs ss || ss.all fun
    | .Sort s _ (some i) _ => (heldSet fs cs ss).contains i || boolInv fs i && (nfSorts (fun _ => true) cs ss).contains s
    | _ => true

/-- The call of the invariant `i` at the type arguments `θ` is known to have the same value on the graph of a
program with quotients: the invariant is held, or the type arguments hold no function. -/
def invArgsOk : Program → Id → List Ty → Bool
  | .Program fs cs ss _ _ _, i, θ => θ.isEmpty || ss.all (fun | .Sort _ _ _ eq => eq.isNone) ||
      nfTys (nfSorts (fun _ => true) cs ss) θ || (heldSet fs cs ss).contains i

theorem invArgsOk_nil (P : Program) (i : Id) : invArgsOk P i [] = true := by
  cases P; rfl

/-- The invariants of the sorts of the program hold on the graph `Gs` of the typed values that they hold of in
the semantics (`invArgsOk`). -/
def InvsOn (Gs : Graph) (O : Oracle) : Program → Prop
  | P@(.Program _ _ ss _ _ _) => ∀ s s0 tps f eq,
      lookup_sort ss s = .Ok (.Sort s0 tps (some f) eq) → ∀ fuel targs E v,
        invArgsOk P f (O.resolve_all (env_types E) targs) = true → O.has_type P E v (.ADTType s targs) = true →
        call O P true fuel f targs (env_types E) [v] = .Ok (.BoolV true) →
          ∃ m, fcall Gs O P m f targs (env_types E) [v] = .Ok (.BoolV true)

theorem invsOn_noGraph {O : Oracle} {P : Program} (h : InvsHeld O P) : InvsOn noGraph O P := by
  cases P
  exact fun s s0 tps f eq hs fuel targs E v _ _ hr => ⟨fuel, h s s0 tps f eq hs _ _ _ _ _ hr⟩

/-- The predicates of refinements have, in the evaluator of the proofs and in any environment, the
values that they have in the semantics (`refsHeld`). -/
def RefsHeld (O : Oracle) (P : Program) : Prop :=
  ∀ E p fuel w,
    eval O P true fuel E p = .Ok w → feval noGraph O P fuel E p = .Ok w

variable {O : Oracle}

theorem eval_and_bool {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, eval_and O P true fuel env es = .Ok v → ∃ b, v = .BoolV b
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
    ∀ {es : List Expr} {v : Value}, eval_or O P true fuel env es = .Ok v → ∃ b, v = .BoolV b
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
      call O P true fuel f tps tenv vs = .Ok r → ∃ b, r = .BoolV b) :
    ∀ (e : Expr) (env : Env) (v : Value), boolRes B e = true → eval O P true fuel env e = .Ok v →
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
    repeat' (first | split at he | (cases he; exact ⟨_, rfl⟩) | (simp at he))

/-- The calls of the functions of `B` give Booleans, where their bodies are of `boolRes`. -/
theorem call_boolRes (hO : O.Sound) {fs : List FunDef} {cs ss is eqs ft} {B : List Id}
    (hB : boolFunsOk fs B = true) :
    ∀ (k : Nat) (fuel : Int), fuel.toNat ≤ k → ∀ f, B.contains f = true → ∀ tps tenv vs r,
      call O (.Program fs cs ss is eqs ft) true fuel f tps tenv vs = .Ok r → ∃ b, r = .BoolV b
  | k, fuel, hk, f, hf, tps, tenv, vs, r, h => by
    rw [call] at h
    split at h
    · cases h
    · simp only at h
      split at h
      · next fd hfd =>
        rcases fd with ⟨g, tparams, params, pts, rt, body⟩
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

/-- The invariants of `boolSorts` give Booleans. -/
theorem invsBool_sound (hO : O.Sound) {fs : List FunDef} {cs ss is eqs ft} :
    InvsBool O (.Program fs cs ss is eqs ft) := by
  intro s s0 tps f eq hs fuel tps' tenv vs r hc
  have h := (lookup_boolSorts_inv hs).2
  simp only [boolInv, boolExpr, boolRes, Bool.and_eq_true] at h
  exact call_boolRes hO h.2 fuel.toNat fuel (Nat.le_refl _) f h.1 _ _ _ _ hc

/-- A predicate on a value that is not a proposition evaluates to a value that is not one
either. -/
theorem eval_pure_noprop {O : Oracle} {Q : Program} {x : Id} {v : Value} {p : Expr}
    (h : Inox.Typing.PureExpr x p) (hv : ∀ t e, v ≠ .PropV t e) {fuel : Int}
    {tys : List TypeBinding} {vs : List Binding} :
    ∀ {w : Value}, eval O Q true fuel (.Env tys (.Binding x v :: vs)) p = .Ok w →
      ∀ t e, w ≠ .PropV t e :=
  fun he => Inox.Typing.eval_pure_np h hv he

/-- An expression of `boolExpr` evaluates to a Boolean. -/
theorem boolExpr_eval (hO : O.Sound) {fs : List FunDef} {cs ss is eqs ft} {e : Expr}
    (h : boolExpr fs e = true) {fuel : Int} {env : Env} {v : Value}
    (he : eval O (.Program fs cs ss is eqs ft) true fuel env e = .Ok v) : ∃ b, v = .BoolV b := by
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

/-! ## In the evaluator of the proofs -/

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int}

theorem fand_bool {env : Env} : ∀ {es : List Expr} {v : Value},
    feval_andA A Gr O P n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [feval_andA] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [feval_andA] at h
    split at h
    · split at h
      · exact fand_bool h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem for_bool {env : Env} : ∀ {es : List Expr} {v : Value},
    feval_orA A Gr O P n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [feval_orA] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [feval_orA] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact for_bool h
    · cases h
    · cases h

/-- An expression of `boolRes` evaluates to a Boolean, where the calls of the functions of `B` at the fuel do. -/
theorem feval_boolRes {B : List Id}
    (ihc : ∀ f, B.contains f = true → ∀ tps tenv vs r,
      fcallA A Gr O P n f tps tenv vs = .Ok r → ∃ b, r = .BoolV b) :
    ∀ (e : Expr) (env : Env) (v : Value), boolRes B e = true → fevalA A Gr O P n env e = .Ok v →
      ∃ b, v = .BoolV b
  | .BooleanLiteral _, _, _, _, he => by rw [fevalA] at he; cases he; exact ⟨_, rfl⟩
  | .And _, _, _, _, he => by rw [fevalA] at he; exact fand_bool he
  | .Or _, _, _, _, he => by rw [fevalA] at he; exact for_bool he
  | .IfExpr c a b, env, v, h, he => by
    simp only [boolRes, Bool.and_eq_true] at h
    rw [fevalA] at he
    split at he
    · split at he
      · exact feval_boolRes ihc a env v h.1 he
      · exact feval_boolRes ihc b env v h.2 he
    · cases he
    · cases he
  | .Let x e b, env, v, h, he => by
    simp only [boolRes] at h
    rw [fevalA] at he
    split at he
    · exact feval_boolRes ihc b _ v h he
    · cases he
    · cases he
  | .Assume c b, env, v, h, he => by
    simp only [boolRes] at h
    rw [fevalA] at he
    split at he
    · split at he
      · exact feval_boolRes ihc b env v h he
      · cases he
    · cases he
    · cases he
  | .FunctionInvocation f tps args, env, v, h, he => by
    simp only [boolRes] at h
    rw [fevalA] at he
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
    rw [fevalA] at he
    repeat' (first | split at he | (cases he; exact ⟨_, rfl⟩) | (simp at he))
end

/-- The calls of the functions of `B` give Booleans, where their bodies are of `boolRes` and no graph answers
calls. -/
theorem fcall_boolRes {A : Asm} {Gr : Graph} {O : Oracle} {B : List Id}
    (hGn : ∀ f, B.contains f = true → Gr.call f = none)
    {fs : List FunDef} {cs ss is eqs ft} (hB : boolFunsOk fs B = true) :
    ∀ (k : Nat) (fuel : Int), fuel.toNat ≤ k → ∀ f, B.contains f = true → ∀ tps tenv vs r,
      fcallA A Gr O (.Program fs cs ss is eqs ft) fuel f tps tenv vs = .Ok r → ∃ b, r = .BoolV b
  | k, fuel, hk, f, hf, tps, tenv, vs, r, h => by
    rw [fcallA] at h
    split at h
    · cases h
    · have hg : Gr f = none := hGn f hf
      rw [hg] at h
      simp only at h
      split at h
      · next fd hfd =>
        rcases fd with ⟨g, tparams, params, pts, rt, body⟩
        simp only at h
        split at h
        · have hb : boolRes B body = true := by
            have := List.all_eq_true.mp hB f (List.contains_iff_mem.mp hf)
            simpa [hfd] using this
          match k with
          | 0 => omega
          | k + 1 =>
            exact feval_boolRes (fun g hg _ _ _ _ hc =>
              fcall_boolRes hGn hB k (fuel - 1) (by omega) g hg _ _ _ _ hc) body _ r hb h
        · cases h
        · cases h
      · cases h
      · cases h

/-- The calls of an invariant of `boolInv` give Booleans, where the graph answers none of the functions of
`boolSet`. -/
theorem boolInv_fcall {A : Asm} {Gr : Graph} {O : Oracle} {fs : List FunDef} {g : Id}
    (hGn : ∀ f, (boolSet fs g).contains f = true → Gr.call f = none)
    {cs ss is eqs ft} (h : boolInv fs g = true) {fuel : Int}
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {r : Value}
    (hc : fcallA A Gr O (.Program fs cs ss is eqs ft) fuel g tps tenv vs = .Ok r) : ∃ b, r = .BoolV b := by
  simp only [boolInv, boolExpr, boolRes, resCalls, Bool.and_eq_true] at h
  exact fcall_boolRes hGn h.2 fuel.toNat fuel (Nat.le_refl _) g h.1 _ _ _ _ hc

end Inox.Joined
