/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval
import Inox.FMono
import Inox.Truth

/-!
# Predicates whose evaluation never runs out of fuel

The refinements of the types of the query are predicates of the input, such as `pre(x)` or
`x != 0`. Where such a predicate is of a small fragment, of integers and Booleans, with calls of
functions of the input that are of the fragment too and call each other without recursion, its
evaluation never runs out of fuel once the fuel exceeds a bound that the fragment gives: it is
stuck, or it has a value of its kind (`tk_done`). Then the lowering of the predicate has a value
only where the predicate does (with `lowers_eval` and `lowers_stuck`), which is what relates the
typing symbols of refined types to the guards that unfold them.

`tk fk Γ e` is the kind of `e` and the bound of its fuel, where `Γ` gives the kinds of the
variables, and `fk` the kinds of the parameters and of the result of the functions that `e` may
call, with the bound of the fuel of their calls, which `fkOk` checks against their bodies.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The kinds of the fragment. -/
inductive SK where
  | int
  | bool
  deriving DecidableEq, Repr

/-- The values of a kind. -/
def SK.has : SK → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b

/-- Values of their kinds. -/
def SK.hasL : List SK → List Value → Prop
  | [], [] => True
  | k :: ks, v :: vs => k.has v ∧ SK.hasL ks vs
  | _, _ => False

/-- A result that is no lack of fuel: stuck, or a value of the kind `k`. -/
def SK.Done (k : SK) (r : Result Value) : Prop := r = .Stuck ∨ ∃ v, r = .Ok v ∧ k.has v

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
def tk (fk : GFK) (Γ : List (Id × SK)) : Expr → Option (SK × Nat)
  | .IntegerLiteral _ => some (.int, 0)
  | .BooleanLiteral _ => some (.bool, 0)
  | .Variable x => (Γ.lookup x).map (·, 0)
  | .Equals a b =>
    match tk fk Γ a, tk fk Γ b with
    | some (ka, na), some (kb, nb) => if ka = kb then some (.bool, max na nb) else none
    | _, _ => none
  | .Not a =>
    match tk fk Γ a with
    | some (.bool, n) => some (.bool, n)
    | _ => none
  | .And es => (tkB fk Γ es).map (.bool, ·)
  | .Or es => (tkB fk Γ es).map (.bool, ·)
  | .Implies a b =>
    match tk fk Γ a, tk fk Γ b with
    | some (.bool, na), some (.bool, nb) => some (.bool, max na nb)
    | _, _ => none
  | .IfExpr c a b =>
    match tk fk Γ c, tk fk Γ a, tk fk Γ b with
    | some (.bool, nc), some (ka, na), some (kb, nb) =>
      if ka = kb then some (ka, max nc (max na nb)) else none
    | _, _, _ => none
  | .Assume p b =>
    match tk fk Γ p, tk fk Γ b with
    | some (.bool, np), some (kb, nb) => some (kb, max np nb)
    | _, _ => none
  | .Let x v b =>
    match tk fk Γ v with
    | some (kv, nv) =>
      match tk fk ((x, kv) :: Γ) b with
      | some (kb, nb) => some (kb, max nv nb)
      | none => none
    | none => none
  | .LessThan a b => tkII (tk fk Γ a) (tk fk Γ b) .bool
  | .LessEquals a b => tkII (tk fk Γ a) (tk fk Γ b) .bool
  | .GreaterThan a b => tkII (tk fk Γ a) (tk fk Γ b) .bool
  | .GreaterEquals a b => tkII (tk fk Γ a) (tk fk Γ b) .bool
  | .Plus a b => tkII (tk fk Γ a) (tk fk Γ b) .int
  | .Minus a b => tkII (tk fk Γ a) (tk fk Γ b) .int
  | .Times a b => tkII (tk fk Γ a) (tk fk Γ b) .int
  | .FunctionInvocation f _ args =>
    match fk.lookup f, tkL fk Γ args with
    | some (ks, k, d), some (ks', na) => if ks = ks' then some (k, max d na) else none
    | _, _ => none
  | _ => none

/-- Operands of Booleans: the bound of their fuel. -/
def tkB (fk : GFK) (Γ : List (Id × SK)) : List Expr → Option Nat
  | [] => some 0
  | e :: es =>
    match tk fk Γ e, tkB fk Γ es with
    | some (.bool, n), some m => some (max n m)
    | _, _ => none

/-- The kinds of a list of operands, and the bound of their fuel. -/
def tkL (fk : GFK) (Γ : List (Id × SK)) : List Expr → Option (List SK × Nat)
  | [] => some ([], 0)
  | e :: es =>
    match tk fk Γ e, tkL fk Γ es with
    | some (k, n), some (ks, m) => some (k :: ks, max n m)
    | _, _ => none
end

/-- The functions of `fk` are those of the program, of the fragment, with bodies whose bound of
the fuel is below that of their calls (so that they don't call each other recursively). -/
def fkOk (P : Program) (fk : GFK) : Bool :=
  fk.all fun (f, ks, k, d) =>
    match P with
    | .Program fs _ _ _ _ _ =>
      match lookup_fun fs f with
      | .Ok (.FunDef _ _ params _ _ body) =>
        params.length == ks.length &&
        match tk fk (params.zip ks) body with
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
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem done_mono {k : SK} {r : Result Value} (h : k.Done r) : r ≠ .OutOfFuel := by
  rcases h with h | ⟨v, h, -⟩ <;> rw [h] <;> simp

theorem arith_plus_done {a b : Value} (ha : SK.int.has a) (hb : SK.int.has b) :
    SK.int.Done (arith_plus a b) := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  exact .inr ⟨.IntV (i + j), by simp [arith_plus], i + j, rfl⟩

theorem arith_minus_done {a b : Value} (ha : SK.int.has a) (hb : SK.int.has b) :
    SK.int.Done (arith_minus a b) := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  exact .inr ⟨.IntV (i - j), by simp [arith_minus], i - j, rfl⟩

theorem arith_times_done {a b : Value} (ha : SK.int.has a) (hb : SK.int.has b) :
    SK.int.Done (arith_times a b) := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  exact .inr ⟨.IntV (i * j), by simp [arith_times], i * j, rfl⟩

end

/-- Lists of operands that are stuck, or have values of their kinds. -/
def doneL (ks : List SK) (r : Result (List Value)) : Prop :=
  r = .Stuck ∨ ∃ vs, r = .Ok vs ∧ SK.hasL ks vs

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
def TkDone (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fk : GFK) (N : Nat) : Prop :=
  ∀ e Γ k n, tk fk Γ e = some (k, n) → n ≤ N → ∀ env, EnvK Γ env → ∀ fuel : Int, (n : Int) ≤ fuel →
    k.Done (fevalA A G O P fuel env e)

theorem done_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {e : Expr}
    (h : SK.bool.Done (fevalA A G O P fuel env e)) :
    feval_boolA A G O P fuel env e = .Stuck ∨ ∃ b, feval_boolA A G O P fuel env e = .Ok b := by
  rw [feval_boolA]
  rcases h with h | ⟨v, h, b, rfl⟩ <;> rw [h]
  · exact .inl rfl
  · exact .inr ⟨b, rfl⟩

theorem bin_done {ra rb : Result Value} {k1 k2 k : SK} (h1 : k1.Done ra) (h2 : k2.Done rb)
    (op : Value → Value → Result Value) (hop : ∀ a b, k1.has a → k2.has b → k.Done (op a b)) :
    k.Done (match ra with
      | .Ok a => (match rb with | .Ok b => op a b | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
  rcases h1 with h1 | ⟨a, h1, ha⟩ <;> subst h1
  · exact .inl rfl
  · rcases h2 with h2 | ⟨b, h2, hb⟩ <;> subst h2
    · exact .inl rfl
    · exact hop a b ha hb

theorem un_done {ra : Result Value} {k1 k : SK} (h1 : k1.Done ra)
    (op : Value → Result Value) (hop : ∀ a, k1.has a → k.Done (op a)) :
    k.Done (match ra with | .Ok a => op a | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
  rcases h1 with h1 | ⟨a, h1, ha⟩ <;> subst h1
  · exact .inl rfl
  · exact hop a ha

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fk : GFK}

mutual
theorem tk_go (hO : O.Sound) (hG : ∀ f x, fk.lookup f = some x → G f = none) (hP : fkOk P fk = true)
    (N : Nat) (ih : ∀ N' < N, TkDone A G O P fk N') (e : Expr) (Γ : List (Id × SK))
    (k : SK) (n : Nat) (h : tk fk Γ e = some (k, n)) (hN : n ≤ N) (env : Env) (hE : EnvK Γ env)
    (fuel : Int) (hf : (n : Int) ≤ fuel) : k.Done (fevalA A G O P fuel env e) := by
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
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl rfl
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl rfl
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    dsimp only; simp only [arith_plus]; exact .inr ⟨_, rfl, _, rfl⟩
  case Minus a b =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl rfl
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl rfl
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    dsimp only; simp only [arith_minus]; exact .inr ⟨_, rfl, _, rfl⟩
  case Times a b =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl rfl
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl rfl
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    dsimp only; simp only [arith_times]; exact .inr ⟨_, rfl, _, rfl⟩
  case LessThan a b =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl rfl
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl rfl
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    simp only [arith_lt]; exact .inr ⟨_, rfl, _, rfl⟩
  case GreaterThan a b =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl rfl
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl rfl
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    simp only [arith_lt]; exact .inr ⟨_, rfl, _, rfl⟩
  case LessEquals a b =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl rfl
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl rfl
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    simp only [arith_le]; exact .inr ⟨_, rfl, _, rfl⟩
  case GreaterEquals a b =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, tkII, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl rfl
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl rfl
    obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
    simp only [arith_le]; exact .inr ⟨_, rfl, _, rfl⟩
  case Equals a b =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, hx, hy] at h <;> try contradiction
    have hk : ka = kb := Classical.byContradiction fun hk => by rw [ite_eq_right hk] at h; cases h
    rw [ite_eq_left hk] at h
    subst hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨va, h1, ha⟩ <;> rw [h1]
    · exact .inl rfl
    rcases tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vb, h2, hb⟩ <;> rw [h2]
    · exact .inl rfl
    cases ka
    · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      have : O.value_eq P fuel (.IntV i) (.IntV j) = .Ok (decide (i = j)) := by
        rw [hO.value_eq]; simp
      dsimp only; rw [this]; exact .inr ⟨_, rfl, _, rfl⟩
    · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
      have : O.value_eq P fuel (.BoolV i) (.BoolV j) = .Ok (decide (i = j)) := by
        rw [hO.value_eq]; simp
      dsimp only; rw [this]; exact .inr ⟨_, rfl, _, rfl⟩
  case Not a =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> simp only [tk, hx] at h <;> try contradiction
    cases ka <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases done_bool (tk_go hO hG hP N ih a Γ _ _ hx hN env hE fuel hf) with h1 | ⟨b, h1⟩ <;> rw [h1]
    · exact .inl rfl
    · exact .inr ⟨_, rfl, _, rfl⟩
  case Implies a b =>
    rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, hx, hy] at h <;> try contradiction
    cases ka <;> cases kb <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases done_bool (tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega)) with h1 | ⟨c, h1⟩ <;>
      rw [h1]
    · exact .inl rfl
    · cases c
      · exact .inr ⟨_, rfl, _, rfl⟩
      · rcases done_bool (tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega)) with h2 | ⟨d, h2⟩
        · exact .inl (by simp only [h2]; rfl)
        · exact .inr ⟨_, by simp only [h2]; rfl, _, rfl⟩
  case IfExpr c a b =>
    rcases hz : tk fk Γ c with _ | ⟨kc, nc⟩ <;> rcases hx : tk fk Γ a with _ | ⟨ka, na⟩ <;>
      rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, hx, hy, hz] at h <;> try contradiction
    cases kc <;> simp only [reduceCtorEq] at h
    have hk : ka = kb := Classical.byContradiction fun hk => by rw [ite_eq_right hk] at h; cases h
    rw [ite_eq_left hk] at h
    subst hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases done_bool (tk_go hO hG hP N ih c Γ _ _ hz (by omega) env hE fuel (by omega)) with h1 | ⟨d, h1⟩ <;>
      rw [h1]
    · exact .inl rfl
    · cases d
      · exact tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega)
      · exact tk_go hO hG hP N ih a Γ _ _ hx (by omega) env hE fuel (by omega)
  case Assume p b =>
    rcases hx : tk fk Γ p with _ | ⟨ka, na⟩ <;> rcases hy : tk fk Γ b with _ | ⟨kb, nb⟩ <;>
      simp only [tk, hx, hy] at h <;> try contradiction
    cases ka <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases done_bool (tk_go hO hG hP N ih p Γ _ _ hx (by omega) env hE fuel (by omega)) with h1 | ⟨d, h1⟩ <;>
      rw [h1]
    · exact .inl rfl
    · cases d
      · exact .inl rfl
      · exact tk_go hO hG hP N ih b Γ _ _ hy (by omega) env hE fuel (by omega)
  case Let x v b =>
    rcases hx : tk fk Γ v with _ | ⟨kv, nv⟩ <;> simp only [tk, hx] at h <;> try contradiction
    rcases hy : tk fk ((x, kv) :: Γ) b with _ | ⟨kb, nb⟩ <;> simp only [hy] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    rcases tk_go hO hG hP N ih v Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨w, h1, hw⟩ <;> rw [h1]
    · exact .inl rfl
    · exact tk_go hO hG hP N ih b _ _ _ hy (by omega) _ (envK_bind hE hw) fuel (by omega)
  case And es =>
    rcases hx : tkB fk Γ es with _ | m <;> simp only [tk, hx, Option.map] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    exact (tk_goB hO hG hP N ih es Γ _ hx hN env hE fuel hf).1
  case Or es =>
    rcases hx : tkB fk Γ es with _ | m <;> simp only [tk, hx, Option.map] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [fevalA]
    exact (tk_goB hO hG hP N ih es Γ _ hx hN env hE fuel hf).2
  case FunctionInvocation f tps args =>
    rcases hl : fk.lookup f with _ | ⟨ks, k0, d⟩ <;> rcases hx : tkL fk Γ args with _ | ⟨ks', na⟩ <;>
      simp only [tk, hl, hx] at h <;> try contradiction
    have hk : ks = ks' := Classical.byContradiction fun hk => by rw [ite_eq_right hk] at h; cases h
    rw [ite_eq_left hk] at h
    subst hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hent := List.all_eq_true.mp hP _ (lookup_mem hl)
    rw [fevalA]
    rcases tk_goL hO hG hP N ih args Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨vs, h1, hvs⟩ <;>
      rw [h1]
    · exact .inl rfl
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

theorem tk_goB (hO : O.Sound) (hG : ∀ f x, fk.lookup f = some x → G f = none) (hP : fkOk P fk = true)
    (N : Nat) (ih : ∀ N' < N, TkDone A G O P fk N') :
    ∀ (es : List Expr) Γ n, tkB fk Γ es = some n → n ≤ N → ∀ env, EnvK Γ env → ∀ fuel : Int,
      (n : Int) ≤ fuel → SK.bool.Done (feval_andA A G O P fuel env es) ∧
        SK.bool.Done (feval_orA A G O P fuel env es)
  | [], Γ, n, h, _, env, _, fuel, _ => by
    rw [feval_andA, feval_orA]
    exact ⟨.inr ⟨_, rfl, _, rfl⟩, .inr ⟨_, rfl, _, rfl⟩⟩
  | e :: es, Γ, n, h, hN, env, hE, fuel, hf => by
    rcases hx : tk fk Γ e with _ | ⟨ke, ne⟩ <;> rcases hy : tkB fk Γ es with _ | m <;>
      simp only [tkB, hx, hy] at h <;> try contradiction
    cases ke <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    have ihr := tk_goB hO hG hP N ih es Γ m hy (by omega) env hE fuel (by omega)
    rw [feval_andA, feval_orA]
    rcases done_bool (tk_go hO hG hP N ih e Γ _ _ hx (by omega) env hE fuel (by omega)) with h1 | ⟨b, h1⟩ <;>
      rw [h1]
    · exact ⟨.inl rfl, .inl rfl⟩
    · cases b
      · exact ⟨.inr ⟨_, rfl, _, rfl⟩, ihr.2⟩
      · exact ⟨ihr.1, .inr ⟨_, rfl, _, rfl⟩⟩

theorem tk_goL (hO : O.Sound) (hG : ∀ f x, fk.lookup f = some x → G f = none) (hP : fkOk P fk = true)
    (N : Nat) (ih : ∀ N' < N, TkDone A G O P fk N') :
    ∀ (es : List Expr) Γ ks n, tkL fk Γ es = some (ks, n) → n ≤ N → ∀ env, EnvK Γ env →
      ∀ fuel : Int, (n : Int) ≤ fuel → doneL ks (feval_listA A G O P fuel env es)
  | [], Γ, ks, n, h, _, env, _, fuel, _ => by
    simp only [tkL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [feval_listA]
    exact .inr ⟨[], rfl, trivial⟩
  | e :: es, Γ, ks, n, h, hN, env, hE, fuel, hf => by
    rcases hx : tk fk Γ e with _ | ⟨ke, ne⟩ <;> rcases hy : tkL fk Γ es with _ | ⟨ks', m⟩ <;>
      simp only [tkL, hx, hy] at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [feval_listA]
    rcases tk_go hO hG hP N ih e Γ _ _ hx (by omega) env hE fuel (by omega) with h1 | ⟨v, h1, hv⟩ <;> rw [h1]
    · exact .inl rfl
    · rcases tk_goL hO hG hP N ih es Γ _ _ hy (by omega) env hE fuel (by omega) with h2 | ⟨vs, h2, hvs⟩ <;>
        rw [h2]
      · exact .inl rfl
      · exact .inr ⟨_, rfl, hv, hvs⟩
end

end

/-- The fragment never runs out of fuel past its bound. -/
theorem tk_done {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fk : GFK} (hO : O.Sound)
    (hG : ∀ f x, fk.lookup f = some x → G f = none) (hP : fkOk P fk = true) (N : Nat) :
    TkDone A G O P fk N := by
  induction N using Nat.strongRecOn with
  | _ N ih => exact fun e Γ k n h hN env hE fuel hf => tk_go hO hG hP N ih e Γ k n h hN env hE fuel hf

/-- A predicate of the fragment whose lowering `e'` evaluates to a Boolean evaluates to it, where the
lowering has the values of the predicate where it has one (`lowers_eval`), and gets stuck where it
does (`lowers_stuck`): the predicate never runs out of fuel past its bound, so it has a value or
gets stuck. -/
theorem lowered_agree {G : Graph} {O : Oracle} {P Ps : Program} {fk : GFK} (hO : O.Sound)
    (hP : fkOk Ps fk = true) {Γ : List (Id × SK)} {env env' : Env} {e e' : Expr} {n : Nat}
    (hT : tk fk Γ e = some (.bool, n)) (hE : EnvK Γ env)
    (hEv : ∀ fuel r, feval noGraph O Ps fuel env e = .Ok (.BoolV r) →
      ∃ B : Int, ∀ f, B ≤ f → feval G O P f env' e' = .Ok (.BoolV r))
    (hSt : ∀ fuel, feval noGraph O Ps fuel env e = .Stuck → ∃ m, feval G O P m env' e' = .Stuck)
    {m : Int} {b : Bool} (hm : feval G O P m env' e' = .Ok (.BoolV b)) :
    feval noGraph O Ps n env e = .Ok (.BoolV b) := by
  rcases tk_done (A := asmC noGraph O Ps) (G := noGraph) hO (fun _ _ _ => rfl) hP n e Γ _ n hT
      (Nat.le_refl _) env hE n (Int.le_refl _) with h | ⟨v, h, r, rfl⟩
  · obtain ⟨m', hm'⟩ := hSt _ h
    have h1 := Inox.Bridge.Le.ok (Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (P := P) hO (Int.le_max_left m m') e' env') hm
    have h2 := Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (P := P) hO (Int.le_max_right m m') e' env'
    rcases h2 with h2 | h2
    · rw [hm'] at h2; cases h2
    · rw [h1, hm'] at h2; cases h2
  · obtain ⟨B, hB⟩ := hEv _ _ h
    have h1 := Inox.Bridge.Le.ok (Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (P := P) hO (Int.le_max_left m B) e' env') hm
    have h2 := hB _ (Int.le_max_right m B)
    rw [show feval G O P (max m B) env' e' = fevalA (asmC G O P) G O P (max m B) env' e' from rfl] at h2
    rw [h1] at h2
    cases h2
    exact h

/-- The predicate holds as its value says. -/
theorem holds_of_feval {O : Oracle} {Ps PW : Program} (hO : O.Sound) (hTW : O.TypingWF PW)
    {env : Env} {e : Expr} {fuel : Int} {b : Bool}
    (h : feval noGraph O Ps fuel env e = .Ok (.BoolV b)) : O.holds Ps env e = b :=
  (Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool h)).2

end Inox.Lowered
