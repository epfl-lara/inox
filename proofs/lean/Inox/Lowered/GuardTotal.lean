/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
public import Inox.FMono
public import Inox.Truth
public import Inox.ClosedTyping
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Predicates whose evaluation never runs out of fuel

The refinements of the types of the query are predicates of the input, such as `pre(x)` or
`x != 0`. Where such a predicate is of a small fragment, of integers and Booleans, with calls of
functions of the input that are of the fragment too and call each other without recursion, its
evaluation never runs out of fuel once the fuel exceeds a bound that the fragment gives: it is
stuck, or it has a value of its kind (`tk_done`). Then the lowering of the predicate has a value
only where the predicate does (with `lowers_eval` and `lowers_stuck`), which is what relates the
typing symbols of refined types to the guards that unfold them.

`tk asm fk Γ e` is the kind of `e` and the bound of its fuel, where `Γ` gives the kinds of the
variables, and `fk` the kinds of the parameters and of the result of the functions that `e` may
call, with the bound of the fuel of their calls, which `fkOk` checks against their bodies. Only
assumptions get stuck, which the fragment has where `asm` says so: without them, each predicate of
it has a value (`tk_total`).
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The kinds of the fragment: the integers, the Booleans, and the tuples of values of kinds, of no
component or of one before those of the kind of a tuple. -/
inductive SK where
  | int
  | bool
  | nil
  | cons (k ks : SK)
  deriving DecidableEq, Repr

/-- The kinds of the integers and the Booleans. -/
def SK.prim : SK → Bool
  | .int | .bool => true
  | _ => false

/-- The kind of the tuples of values of the kinds. -/
def SK.ofL : List SK → SK
  | [] => .nil
  | k :: ks => .cons k (SK.ofL ks)

/-- The kind of the component of the tuples of a kind that has `i` before it. -/
def SK.sel : SK → Nat → Option SK
  | .cons k _, 0 => some k
  | .cons _ ks, i + 1 => ks.sel i
  | _, _ => none

/-- The values of a kind. -/
def SK.has : SK → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .nil, v => v = .TupleV []
  | .cons k ks, v => ∃ a as, v = .TupleV (a :: as) ∧ k.has a ∧ ks.has (.TupleV as)

/-- Values of their kinds. -/
def SK.hasL : List SK → List Value → Prop
  | [], [] => True
  | k :: ks, v :: vs => k.has v ∧ SK.hasL ks vs
  | _, _ => False

theorem SK.has_ofL : ∀ {ks : List SK} {vs : List Value}, SK.hasL ks vs → (SK.ofL ks).has (.TupleV vs)
  | [], [], _ => rfl
  | _ :: _, v :: vs, ⟨h, hs⟩ => ⟨v, vs, rfl, h, SK.has_ofL hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The component of a tuple is of the kind that the kind of the tuple says. -/
theorem SK.sel_has : ∀ {k k' : SK} {i : Nat} {v : Value}, k.has v → k.sel i = some k' →
    ∃ vs a, v = .TupleV vs ∧ nth vs (i + 1) = .Ok a ∧ k'.has a
  | .cons _ _, _, 0, _, ⟨a, as, hv, ha, _⟩, h => by
    cases h; exact ⟨_, a, hv, by simp [nth], ha⟩
  | .cons _ ks, _, i + 1, _, ⟨a, as, hv, _, has⟩, h => by
    obtain ⟨vs, b, hvs, hb, hkb⟩ := SK.sel_has has h
    cases hvs
    refine ⟨_, b, hv, ?_, hkb⟩
    rw [nth]
    rw [dite_eq_right (by omega), show ((i + 1 : Nat) : Int) + 1 - 1 = i + 1 by omega]
    exact hb
  | .int, _, _, _, _, h | .bool, _, _, _, _, h | .nil, _, _, _, _, h => by simp [SK.sel] at h

theorem SK.prim_cases {k : SK} (h : k.prim = true) : k = .int ∨ k = .bool := by
  cases k <;> simp_all [SK.prim]

/-- A result that is no lack of fuel: a value of the kind `k`, or stuck, which only assumptions
are, where the fragment has them (`asm`). -/
def SK.Done (asm : Bool) (k : SK) (r : Result Value) : Prop :=
  (asm = true ∧ r = .Stuck) ∨ ∃ v, r = .Ok v ∧ k.has v

/-- The functions that the fragment may call: their name, the kinds of their parameters and of
their result, and the bound of the fuel of their calls. -/
abbrev GFK := List (Id × List SK × SK × Nat)

/-- Two operands of integers. -/
def tkII (ra rb : Option (SK × Nat)) (k : SK) : Option (SK × Nat) :=
  match ra, rb with
  | some (.int, na), some (.int, nb) => some (k, max na nb)
  | _, _ => none

mutual
/-- The kind of `e` and the bound of its fuel, where it is of the fragment. -/
def tk (asm : Bool) (fk : GFK) (Γ : List (Id × SK)) : Expr → Option (SK × Nat)
  | .IntegerLiteral _ => some (.int, 0)
  | .BooleanLiteral _ => some (.bool, 0)
  | .Variable x => (Γ.lookup x).map (·, 0)
  | .Equals a b =>
    match tk asm fk Γ a, tk asm fk Γ b with
    | some (ka, na), some (kb, nb) => if ka = kb ∧ ka.prim = true then some (.bool, max na nb) else none
    | _, _ => none
  | .Tuple es => (tkL asm fk Γ es).map fun (ks, n) => (SK.ofL ks, n)
  | .TupleSelect a i =>
    match tk asm fk Γ a with
    | some (k, n) => if 1 ≤ i then (k.sel (i - 1).toNat).map (·, n) else none
    | none => none
  | .Not a =>
    match tk asm fk Γ a with
    | some (.bool, n) => some (.bool, n)
    | _ => none
  | .And es => (tkB asm fk Γ es).map (.bool, ·)
  | .Or es => (tkB asm fk Γ es).map (.bool, ·)
  | .Implies a b =>
    match tk asm fk Γ a, tk asm fk Γ b with
    | some (.bool, na), some (.bool, nb) => some (.bool, max na nb)
    | _, _ => none
  | .IfExpr c a b =>
    match tk asm fk Γ c, tk asm fk Γ a, tk asm fk Γ b with
    | some (.bool, nc), some (ka, na), some (kb, nb) =>
      if ka = kb then some (ka, max nc (max na nb)) else none
    | _, _, _ => none
  | .Assume p b =>
    match tk asm fk Γ p, tk asm fk Γ b with
    | some (.bool, np), some (kb, nb) => if asm then some (kb, max np nb) else none
    | _, _ => none
  | .Let x v b =>
    match tk asm fk Γ v with
    | some (kv, nv) =>
      match tk asm fk ((x, kv) :: Γ) b with
      | some (kb, nb) => some (kb, max nv nb)
      | none => none
    | none => none
  | .LessThan a b => tkII (tk asm fk Γ a) (tk asm fk Γ b) .bool
  | .LessEquals a b => tkII (tk asm fk Γ a) (tk asm fk Γ b) .bool
  | .GreaterThan a b => tkII (tk asm fk Γ a) (tk asm fk Γ b) .bool
  | .GreaterEquals a b => tkII (tk asm fk Γ a) (tk asm fk Γ b) .bool
  | .Plus a b => tkII (tk asm fk Γ a) (tk asm fk Γ b) .int
  | .Minus a b => tkII (tk asm fk Γ a) (tk asm fk Γ b) .int
  | .Times a b => tkII (tk asm fk Γ a) (tk asm fk Γ b) .int
  | .FunctionInvocation f tps args =>
    match fk.lookup f, tkL asm fk Γ args with
    | some (ks, k, d), some (ks', na) => if ks = ks' ∧ Inox.Local.tysClosed tps = true then some (k, max d na) else none
    | _, _ => none
  | _ => none

/-- Operands of Booleans: the bound of their fuel. -/
def tkB (asm : Bool) (fk : GFK) (Γ : List (Id × SK)) : List Expr → Option Nat
  | [] => some 0
  | e :: es =>
    match tk asm fk Γ e, tkB asm fk Γ es with
    | some (.bool, n), some m => some (max n m)
    | _, _ => none

/-- The kinds of a list of operands, and the bound of their fuel. -/
def tkL (asm : Bool) (fk : GFK) (Γ : List (Id × SK)) : List Expr → Option (List SK × Nat)
  | [] => some ([], 0)
  | e :: es =>
    match tk asm fk Γ e, tkL asm fk Γ es with
    | some (k, n), some (ks, m) => some (k :: ks, max n m)
    | _, _ => none
end

/-- The functions of `fk` are those of the program, of the fragment, with bodies whose bound of
the fuel is below that of their calls (so that they don't call each other recursively). -/
def fkOk (asm : Bool) (P : Program) (fk : GFK) : Bool :=
  fk.all fun (f, ks, k, d) =>
    match P with
    | .Program fs _ _ _ _ _ =>
      match lookup_fun fs f with
      | .Ok (.FunDef _ _ params _ _ body) =>
        params.length == ks.length &&
        match tk asm fk (params.zip ks) body with
        | some (k', n) => k' == k && n + 1 ≤ d
        | none => false
      | _ => false

/-- The variables of `Γ` have values of their kinds. -/
def EnvK (Γ : List (Id × SK)) (env : Env) : Prop :=
  ∀ x k, Γ.lookup x = some k → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ k.has v

theorem envK_bind {Γ : List (Id × SK)} {env : Env} (h : EnvK Γ env) {x : Id} {k : SK} {v : Value}
    (hv : k.has v) : EnvK ((x, k) :: Γ) (env_bind env x v) := by
  intro y k' hy
  cases env with
  | Env tys vars =>
  simp only [env_bind, env_vars, lookup_var]
  by_cases hyx : y = x
  · subst hyx
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hy
    subst hy
    exact ⟨v, by simp, hv⟩
  · have : (y == x) = false := by simpa using hyx
    simp only [List.lookup_cons, this] at hy
    simpa [hyx, env_vars] using h y k' hy

theorem envK_bind_all : ∀ {params : List Id} {ks : List SK} {vs : List Value},
    SK.hasL ks vs → params.length = ks.length →
    ∃ bs, bind_all params vs = .Ok bs ∧ ∀ tys, EnvK (params.zip ks) (.Env tys bs)
  | [], [], [], _, _ => ⟨[], by simp [bind_all], fun _ x k h => by simp at h⟩
  | x :: xs, k :: ks, v :: vs, ⟨hv, hr⟩, hl => by
    obtain ⟨bs, hb, hE⟩ := envK_bind_all (params := xs) hr (by simpa using hl)
    refine ⟨.Binding x v :: bs, by simp [bind_all, hb], fun tys => ?_⟩
    have := envK_bind (hE tys) (x := x) hv
    simpa [env_bind] using this
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | [], [], _ :: _, h, _ => h.elim
  | _ :: _, _ :: _, [], h, _ => h.elim

section
variable {asm : Bool} {A : Asm} {G : Graph} {O : Oracle} {P : Program}

end

/-- Lists of operands that are stuck, or have values of their kinds. -/
def doneL (asm : Bool) (ks : List SK) (r : Result (List Value)) : Prop :=
  (asm = true ∧ r = .Stuck) ∨ ∃ vs, r = .Ok vs ∧ SK.hasL ks vs

theorem lookup_mem : ∀ {fk : GFK} {f : Id} {x : List SK × SK × Nat}, fk.lookup f = some x → (f, x) ∈ fk
  | [], _, _, h => by simp at h
  | (g, y) :: fk, f, x, h => by
    by_cases hfg : f = g
    · subst hfg
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have : (f == g) = false := by simpa using hfg
      simp only [List.lookup_cons, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-- What `tk_done` says of the bound `N`. -/
def TkDone (asm : Bool) (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fk : GFK) (N : Nat) : Prop :=
  ∀ e Γ k n, tk asm fk Γ e = some (k, n) → n ≤ N → ∀ env, EnvK Γ env → ∀ fuel : Int, (n : Int) ≤ fuel →
    k.Done asm (fevalA A G O P fuel env e)

theorem done_bool {asm : Bool} {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {e : Expr}
    (h : SK.bool.Done asm (fevalA A G O P fuel env e)) :
    (asm = true ∧ feval_boolA A G O P fuel env e = .Stuck) ∨ ∃ b, feval_boolA A G O P fuel env e = .Ok b := by
  rw [feval_boolA]
  rcases h with ⟨hs, h⟩ | ⟨v, h, b, rfl⟩ <;> rw [h]
  · exact .inl ⟨hs, rfl⟩
  · exact .inr ⟨b, rfl⟩

section
variable {asm : Bool} {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fk : GFK}

mutual
theorem tk_go (hO : O.Sound) (hG : ∀ f x, fk.lookup f = some x → G f = none) (hP : fkOk asm P fk = true)
    (N : Nat) (ih : ∀ N' < N, TkDone asm A G O P fk N') (e : Expr) (Γ : List (Id × SK))
    (k : SK) (n : Nat) (h : tk asm fk Γ e = some (k, n)) (hN : n ≤ N) (env : Env) (hE : EnvK Γ env)
    (fuel : Int) (hf : (n : Int) ≤ fuel) : k.Done asm (fevalA A G O P fuel env e) := by
  cases e
  case IntegerLiteral i =>
    simp only [tk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨_, by rw [fevalA], i, rfl⟩
  case BooleanLiteral b =>
    simp only [tk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨_, by rw [fevalA], b, rfl⟩
  case Variable x =>
    simp only [tk, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨k', hk, rfl, rfl⟩ := h
    obtain ⟨v, hv, hk⟩ := hE x k' hk
    exact .inr ⟨v, by rw [fevalA]; exact hv, hk⟩
  case Plus a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl ⟨hs, rfl⟩
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    dsimp only; simp only [arith_plus]; exact .inr ⟨_, rfl, _, rfl⟩
  case Minus a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl ⟨hs, rfl⟩
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    dsimp only; simp only [arith_minus]; exact .inr ⟨_, rfl, _, rfl⟩
  case Times a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl ⟨hs, rfl⟩
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    dsimp only; simp only [arith_times]; exact .inr ⟨_, rfl, _, rfl⟩
  case LessThan a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl ⟨hs, rfl⟩
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    simp only [arith_lt]; exact .inr ⟨_, rfl, _, rfl⟩
  case GreaterThan a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl ⟨hs, rfl⟩
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    simp only [arith_lt]; exact .inr ⟨_, rfl, _, rfl⟩
  case LessEquals a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl ⟨hs, rfl⟩
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    simp only [arith_le]; exact .inr ⟨_, rfl, _, rfl⟩
  case GreaterEquals a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl ⟨hs, rfl⟩
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    simp only [arith_le]; exact .inr ⟨_, rfl, _, rfl⟩
  case Equals a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, hx, hy] at h <;> try contradiction
    have hk : ka = kb ∧ ka.prim = true :=
      Classical.byContradiction fun hk => by rw [ite_eq_right hk] at h; cases h
    rw [ite_eq_left hk] at h
    obtain ⟨rfl, hpr⟩ := hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl ⟨hs, rfl⟩
    rcases SK.prim_cases hpr with rfl | rfl
    · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      have : O.value_eq P fuel (.IntV i) (.IntV j) = .Ok (decide (i = j)) := by
        rw [hO.value_eq]; simp
      dsimp only; rw [this]; exact .inr ⟨_, rfl, _, rfl⟩
    · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      have : O.value_eq P fuel (.BoolV i) (.BoolV j) = .Ok (decide (i = j)) := by
        rw [hO.value_eq]; simp
      dsimp only; rw [this]; exact .inr ⟨_, rfl, _, rfl⟩
  case Tuple es =>
    rcases hx : tkL asm fk Γ es with _ | ⟨ks, m⟩ <;> simp only [tk, hx, Option.map] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_goL hO hG hP N ih es Γ _ _ hx hN env hE fuel hf with ⟨hs, h1⟩ | ⟨vs, h1, hvs⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    · exact .inr ⟨_, rfl, SK.has_ofL hvs⟩
  case TupleSelect a i =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> simp only [tk, hx] at h <;> try contradiction
    have hi : 1 ≤ i := Classical.byContradiction fun hi => by rw [ite_eq_right hi] at h; cases h
    rw [ite_eq_left hi] at h
    obtain ⟨k', hk, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx hN env hE fuel hf with ⟨hs, h1⟩ | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    obtain ⟨vs, b, rfl, hb, hkb⟩ := SK.sel_has ha hk
    rw [show ((i - 1).toNat : Int) + 1 = i by omega] at hb
    exact .inr ⟨b, hb, hkb⟩
  case Not a =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> simp only [tk, hx] at h <;> try contradiction
    cases ka <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases done_bool (tk_go hO hG hP N ih a Γ _ _ hx hN env hE fuel hf) with ⟨hs, h1⟩ | ⟨b, h1⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    · exact .inr ⟨_, rfl, _, rfl⟩
  case Implies a b =>
    rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases done_bool (tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega)) with ⟨hs, h1⟩ | ⟨c, h1⟩ <;>
      rw [h1]
    · exact .inl ⟨hs, rfl⟩
    · cases c
      · exact .inr ⟨_, rfl, _, rfl⟩
      · rcases done_bool (tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega)) with ⟨hs, h2⟩ | ⟨d, h2⟩
        · exact .inl ⟨hs, by simp only [h2]; rfl⟩
        · exact .inr ⟨_, by simp only [h2]; rfl, _, rfl⟩
  case IfExpr c a b =>
    rcases hz : tk asm fk Γ c with _ | ⟨kc, nc⟩ <;> rcases hx : tk asm fk Γ a with _ | ⟨ka, na⟩ <;>
      rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, hx, hy, hz] at h <;> try contradiction
    cases kc <;> simp only [reduceCtorEq] at h
    have hk : ka = kb := Classical.byContradiction fun hk => by rw [ite_eq_right hk] at h; cases h
    rw [ite_eq_left hk] at h
    subst hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases done_bool (tk_go hO hG hP N ih c Γ _ _ hz (by omega) env hE fuel (by omega)) with ⟨hs, h1⟩ | ⟨d, h1⟩ <;>
      rw [h1]
    · exact .inl ⟨hs, rfl⟩
    · cases d
      · exact tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega)
      · exact tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega)
  case Assume p b =>
    rcases hx : tk asm fk Γ p with _ | ⟨ka, na⟩ <;> rcases hy : tk asm fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, hx, hy] at h <;> try contradiction
    cases ka <;> simp only [reduceCtorEq] at h
    have ha : asm = true := Classical.byContradiction fun ha => by
      rw [ite_eq_right ha] at h; cases h
    rw [ite_eq_left ha] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases done_bool (tk_go hO hG hP N ih p Γ _ _ hx (by omega) env hE fuel (by omega)) with ⟨-, h1⟩ | ⟨d, h1⟩ <;>
      rw [h1]
    · exact .inl ⟨ha, rfl⟩
    · cases d
      · exact .inl ⟨ha, rfl⟩
      · exact tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega)
  case Let x v b =>
    rcases hx : tk asm fk Γ v with _ | ⟨kv, nv⟩ <;> simp only [tk, hx] at h <;> try contradiction
    rcases hy : tk asm fk ((x, kv) :: Γ) b with _ | ⟨kb, nb⟩ <;> simp only [hy] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih v Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨w, h1, hw⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    · exact tk_go hO hG hP N ih b _ _ _ hy (by omega) _ (envK_bind hE hw) fuel (by omega)
  case And es =>
    rcases hx : tkB asm fk Γ es with _ | m <;> simp only [tk, hx, Option.map] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    exact (tk_goB hO hG hP N ih es Γ _ hx hN env hE fuel hf).1
  case Or es =>
    rcases hx : tkB asm fk Γ es with _ | m <;> simp only [tk, hx, Option.map] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    exact (tk_goB hO hG hP N ih es Γ _ hx hN env hE fuel hf).2
  case FunctionInvocation f tps args =>
    rcases hl : fk.lookup f with _ | ⟨ks, k0, d⟩ <;> rcases hx : tkL asm fk Γ args with _ | ⟨ks', na⟩ <;>
      simp only [tk, hl, hx] at h <;> try contradiction
    have hk : ks = ks' ∧ Inox.Local.tysClosed tps = true :=
      Classical.byContradiction fun hk => by rw [ite_eq_right hk] at h; cases h
    rw [ite_eq_left hk] at h
    obtain ⟨hk, -⟩ := hk
    subst hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hent := List.all_eq_true.mp hP _ (lookup_mem hl)
    rw [fevalA]
    rcases tk_goL hO hG hP N ih args Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨vs, h1, hvs⟩ <;>
      rw [h1]
    · exact .inl ⟨hs, rfl⟩
    · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      simp only at hent
      split at hent
      · next f0 tparams params ptys res body hlf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hent
        obtain ⟨hlen, hb⟩ := hent
        split at hb
        · next k' nb hbody =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
          obtain ⟨rfl, hnb⟩ := hb
          obtain ⟨bs, hbs, hE'⟩ := envK_bind_all (params := params) hvs hlen
          have hd : (1 : Int) ≤ fuel := by omega
          unfold fcallA
          dsimp only
          rw [dite_eq_right (show ¬ fuel ≤ 0 by omega), hG f _ hl]
          simp only [hlf, hbs]
          exact ih nb (by omega) body _ _ _ hbody (Nat.le_refl _) _ (hE' _) (fuel - 1) (by omega)
        · cases hb
      · cases hent
  all_goals (simp only [tk, reduceCtorEq] at h)

theorem tk_goB (hO : O.Sound) (hG : ∀ f x, fk.lookup f = some x → G f = none) (hP : fkOk asm P fk = true)
    (N : Nat) (ih : ∀ N' < N, TkDone asm A G O P fk N') :
    ∀ (es : List Expr) Γ n, tkB asm fk Γ es = some n → n ≤ N → ∀ env, EnvK Γ env → ∀ fuel : Int,
      (n : Int) ≤ fuel → SK.bool.Done asm (feval_andA A G O P fuel env es) ∧
        SK.bool.Done asm (feval_orA A G O P fuel env es)
  | [], Γ, n, h, _, env, _, fuel, _ => by
    rw [feval_andA, feval_orA]
    exact ⟨.inr ⟨_, rfl, _, rfl⟩, .inr ⟨_, rfl, _, rfl⟩⟩
  | e :: es, Γ, n, h, hN, env, hE, fuel, hf => by
    rcases hx : tk asm fk Γ e with _ | ⟨ke, ne⟩ <;> rcases hy : tkB asm fk Γ es with _ | m <;>
      simp only [tkB, hx, hy] at h <;> try contradiction
    cases ke <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    have ihr := tk_goB hO hG hP N ih es Γ m hy (by omega) env hE fuel (by omega)
    rw [feval_andA, feval_orA]
    rcases done_bool (tk_go hO hG hP N ih e Γ _ _ hx (by omega) env hE fuel (by omega)) with ⟨hs, h1⟩ | ⟨b, h1⟩ <;>
      rw [h1]
    · exact ⟨.inl ⟨hs, rfl⟩, .inl ⟨hs, rfl⟩⟩
    · cases b
      · exact ⟨.inr ⟨_, rfl, _, rfl⟩, ihr.2⟩
      · exact ⟨ihr.1, .inr ⟨_, rfl, _, rfl⟩⟩

theorem tk_goL (hO : O.Sound) (hG : ∀ f x, fk.lookup f = some x → G f = none) (hP : fkOk asm P fk = true)
    (N : Nat) (ih : ∀ N' < N, TkDone asm A G O P fk N') :
    ∀ (es : List Expr) Γ ks n, tkL asm fk Γ es = some (ks, n) → n ≤ N → ∀ env, EnvK Γ env →
      ∀ fuel : Int, (n : Int) ≤ fuel → doneL asm ks (feval_listA A G O P fuel env es)
  | [], Γ, ks, n, h, _, env, _, fuel, _ => by
    simp only [tkL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [feval_listA]
    exact .inr ⟨[], rfl, trivial⟩
  | e :: es, Γ, ks, n, h, hN, env, hE, fuel, hf => by
    rcases hx : tk asm fk Γ e with _ | ⟨ke, ne⟩ <;> rcases hy : tkL asm fk Γ es with _ | ⟨ks', m⟩ <;>
      simp only [tkL, hx, hy] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [feval_listA]
    rcases tk_go hO hG hP N ih e Γ _ _ hx (by omega) env hE fuel (by omega) with ⟨hs, h1⟩ | ⟨v, h1, hv⟩ <;> rw [h1]
    · exact .inl ⟨hs, rfl⟩
    · rcases tk_goL hO hG hP N ih es Γ _ _ hy (by omega) env hE fuel (by omega) with ⟨hs, h2⟩ | ⟨vs, h2, hvs⟩ <;>
        rw [h2]
      · exact .inl ⟨hs, rfl⟩
      · exact .inr ⟨_, rfl, hv, hvs⟩
end

end

/-- The fragment never runs out of fuel past its bound. -/
theorem tk_done {asm : Bool} {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fk : GFK} (hO : O.Sound)
    (hG : ∀ f x, fk.lookup f = some x → G f = none) (hP : fkOk asm P fk = true) (N : Nat) :
    TkDone asm A G O P fk N := by
  induction N using Nat.strongRecOn with
  | _ N ih => exact fun e Γ k n h hN env hE fuel hf => tk_go hO hG hP N ih e Γ k n h hN env hE fuel hf

/-- A predicate of the fragment without assumptions has a value. -/
theorem tk_total {O : Oracle} {Ps : Program} {fk : GFK} (hO : O.Sound)
    (hP : fkOk false Ps fk = true) {Γ : List (Id × SK)} {env : Env} {e : Expr} {k : SK} {n : Nat}
    (hT : tk false fk Γ e = some (k, n)) (hE : EnvK Γ env) :
    ∃ v, feval noGraph O Ps n env e = .Ok v ∧ k.has v := by
  rcases tk_done (A := asmC noGraph O Ps) (G := noGraph) hO (fun _ _ _ => rfl) hP n e Γ k n hT
      (Nat.le_refl _) env hE n (Int.le_refl _) with ⟨h, -⟩ | h
  · cases h
  · exact h

/-- The predicate holds as its value says. -/
theorem holds_of_feval {O : Oracle} {Ps PW : Program} (hO : O.Sound) (hTW : O.TypingWF PW)
    {env : Env} {e : Expr} {fuel : Int} {b : Bool}
    (h : feval noGraph O Ps fuel env e = .Ok (.BoolV b)) : O.holds Ps env e = b :=
  (Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool h)).2

/-- The kind of the fragment of a type. -/
def skOf : Ty → Option SK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | _ => none

/-- One pass over the functions `fs`: those of the fragment whose calls the bodies of `fk` may
make, added with the bound of their fuel. -/
def fkStep (asm : Bool) (fs : List FunDef) (fk : GFK) : GFK :=
  fs.foldl (fun acc fd => match fd with
    | .FunDef f _ params ptys _ body =>
      if (acc.lookup f).isSome then acc else
      match ptys.mapM skOf with
      | some ks =>
        if params.length = ks.length then
          match tk asm acc (params.zip ks) body with
          | some (k, n) => acc ++ [(f, ks, k, n + 1)]
          | none => acc
        else acc
      | none => acc) fk

/-- The functions of the program of the fragment, as many passes as there are functions, so that
each one that only calls those of the fragment is found; checked by `fkOk`. -/
def fkOf (asm : Bool) (P : Program) : GFK :=
  match P with
  | .Program fs _ _ _ _ _ =>
    let fk := Nat.repeat (fkStep asm fs) fs.length []
    if fkOk asm P fk then fk else []

theorem fkOf_ok (asm : Bool) (P : Program) : fkOk asm P (fkOf asm P) = true := by
  unfold fkOf
  split
  next fs _ _ _ _ _ =>
    simp only
    split
    · assumption
    · rfl

end Inox.Lowered
