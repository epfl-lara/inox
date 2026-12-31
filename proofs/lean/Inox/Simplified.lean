/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ArgVals
public import Inox.Lowered
public import Inox.Lowered.SubstA
public import Inox.ClosedTyping
public import Inox.ReadsDeclared
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The steps of the simplifications

Before it lowers an expression, Inox simplifies it, and the certificate records each step of the
simplification: its rule, the position of the subterm that it rewrites, and what the subterm
becomes. A step may only refine its subterm: wherever the subterm has a value, what it becomes
has the same value (`Refines`), under the facts that hold where evaluation reaches the position.

Rewriting a subterm into one that refines it refines the whole expression (`rewriteAt_refines`),
so that a sequence of steps of which each refines its subterm refines the expression that it
starts from (`stepsApply_refines`). The facts of a position are the conditions that hold where
evaluation reaches it, and in the body of a let, that its variable has the value of its binding.
A quantifier evaluates to itself, so a step under one only keeps whether it holds: such steps are
checked in `Inox/Closures.lean` (`rewriteT`). In the body of a lambda that is an operand of an
equality, a step must keep the results of what it rewrites, so that the body has the same results
as the one that it is rewritten from (`revCheck`, `rewriteAt_equiv`). The Boolean equality of the semantics is stuck
on closures, whose equality is a proposition, so such an equality has no value either way
(`equiv_EqLam`).

The rules that are checked here:
- `logic`, three-valued propositional reasoning over the atoms of the subterm, under the facts
  of the path to it (`logicCheck`): the atoms are the operands of the connectives that are not
  connectives themselves, `(< a b)` is the negation of `(>= a b)` and `(<= a b)` that of
  `(> a b)`, and every value of the atoms (`true`, `false` or no value) where the facts hold,
  and where the subterm has a value, gives what it becomes the same value. The variables of the
  lets around the subterm are first their values (`unlet`, by `subst_eval`). A conditional
  whose branches are the same is its branch.
- `select`, the selection of a field of a construction is the argument of the field.
- `bind`, a let of a subterm that the term always evaluates, to a variable that it doesn't
  mention.
- `expand`, a variable is the value of its let.
- `arith`, a product with a factor `0` is `0`, a sum with an operand `0`, a difference with a
  right operand `0` and a product with a factor `1` are the other operand, and an equality of an
  expression with itself is `true` where its value is of a primitive type, which the equality of
  the semantics compares by identity (`value_eq_refl`): a literal, an arithmetic operation, an
  equality, or a free variable of the input (a fact `prim`), and an equality of a variable of
  a datatype without an equality of its own with itself is `true` (`typed_refl`).
- `evaluate`, a ground term of literals, arithmetic, comparisons, negations, conditionals and
  concatenations of strings is its value, two lambdas of a parameter of the integers are
  different where their bodies are different values at an integer around their literals
  (`lamNeCheck`), and two lambdas whose bodies are the same up to the name of their parameter,
  of the integers or the Booleans, of a primitive value, are equal (`alphaCheck`).
- `eta`, the construction of the fields of a variable of a datatype, in their order, is the
  variable, where its first field is of no other constructor: a free variable of the input has a
  value of its type (a fact `typed`), and the selections of its fields are its fields.

`unused`, a quantifier of a ground body is the body, is defined here (`unusedCheck`) and checked
in `Inox/Closures.lean`, as it keeps the truth of the quantifier and not its value.
-/

namespace Inox.Simplified

open Inox.Semantics
open Inox.Lowered (exprEq exprEq_eq pick pick_eval pick_eq fpick_eq construct_ok fconstruct_ok)

theorem mem_of_lookup {α : Type} {x : Id} {a : α} : ∀ {xs : List (Id × α)}, xs.lookup x = some a → (x, a) ∈ xs
  | [], h => by cases h
  | (y, b) :: xs, h => by
    rw [List.lookup_cons] at h
    split at h
    · next he => cases h; rw [beq_iff_eq.mp he]; exact .head _
    · exact .tail _ (mem_of_lookup h)

/-- A fact that holds where evaluation reaches a position: an expression is `true`, the
variable `x` has the value of the expression `v`, that of its let, the variable `x` has a
value of a primitive type, the variable `x` has a value of the type `T`, as a free variable
of the input does, or `t'` has the value of `t` wherever `t` has one. -/
inductive Fact where
  | holds (e : Expr)
  | binds (x : Id) (v : Expr)
  | prim (x : Id)
  | typed (x : Id) (T : Ty)
  /-- `e` is `true`, from outside of a let around the position: the cost of `logicCheck` and
  `equivCheck` is exponential in their atoms, so they only take it where it says something of the
  atoms of the step (`outerFacts`) -/
  | outer (e : Expr)
  /-- the variables of `xs` have values of their kinds, where `K` gives the datatypes of the
  constructors and the kinds of their fields, and the results of the function values -/
  | kinded (K : KindTab) (xs : List (Id × Lowered.LK))
  /-- the calls of the function `f` that have values have Boolean ones -/
  | boolFn (f : Id)
  /-- no type argument binds a type parameter: the type parameters are uninterpreted sorts -/
  | noTys
  /-- the variable `x` has a value that is equal to itself with any fuel that decides it, in the program
  too, whose sorts may have equalities of their own -/
  | self (x : Id)
  | refines (t t' : Expr)
  /-- the type parameters have the types `Θ` -/
  | tyArgs (Θ : List (Id × Ty))
  /-- the variable `x` has a value of the type `T` for `ArgV`, as a parameter of a quantifier does -/
  | arg (x : Id) (T : Ty)

/-- The expression of a fact that an expression is `true`. -/
def Fact.expr? : Fact → Option Expr
  | .holds e => some e
  | _ => none

/-- A value of a primitive type, which the equality of the semantics compares by identity. -/
def primValue : Value → Bool
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ => true
  | _ => false

section
variable (O : Oracle) (P : Program)

/-- The fact holds in `env`. -/
def Fact.Holds (fuel : Int) (env : Env) (f : Fact) (A : Asm := asmC noGraph O P) : Prop :=
  match f with
  | .holds e => fevalA A noGraph O P fuel env e = .Ok (.BoolV true)
  | .binds x v => ∃ w, lookup_var (env_vars env) x = .Ok w ∧ fevalA A noGraph O P fuel env v = .Ok w
  | .prim x => ∃ w, lookup_var (env_vars env) x = .Ok w ∧ primValue w = true
  | .typed x T => ∃ w, lookup_var (env_vars env) x = .Ok w ∧ OfTy (ctorsOf P) (sortsOf P) T w
  | .outer e => fevalA A noGraph O P fuel env e = .Ok (.BoolV true)
  | .kinded K xs => ∃ Cd : Lowered.Vals, (∀ p ∈ xs, ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
        Lowered.Has K.kinds Cd p.2 w) ∧ Results K Cd noGraph O P A ∧
      ∀ c s tps ks, K.kinds c tps = some (s, ks) → K.targs s = tps ∧
        ∃ s' fs, lookup_ctor (ctorsOf P) c = .Ok (.Constructor c s' fs)
  | .boolFn f => ∀ n tps tenv vs v, fcallA A noGraph O P n f tps tenv vs = .Ok v →
      ∃ b, v = .BoolV b
  | .noTys => env_types env = []
  | .tyArgs Θ => Lowered.TyOk O Θ env
  | .arg x T => ∃ w, lookup_var (env_vars env) x = .Ok w ∧ ArgV O P T w
  | .self x => ∃ w, lookup_var (env_vars env) x = .Ok w ∧
      ∀ n s, O.value_eq P n w w = .Ok s → s = true
  | .refines t t' => (∀ m env' e v, fuel ≤ m → fevalA A noGraph O P fuel env' e = .Ok v →
        fevalA A noGraph O P m env' e = .Ok v) ∧
      ∀ m v, fuel ≤ m → fevalA A noGraph O P m env t = .Ok v → fevalA A noGraph O P m env t' = .Ok v

/-- `t'` refines `t` under the facts `Fs`: in every environment where the facts hold, wherever
`t` has a value, `t'` has the same value with the same fuel. -/
def Refines (Fs : List Fact) (t t' : Expr) (A : Asm := asmC noGraph O P) : Prop :=
  ∀ (fuel : Int) (env : Env) (v : Value), (∀ f ∈ Fs, f.Holds (A := A) O P fuel env) →
    fevalA A noGraph O P fuel env t = .Ok v → fevalA A noGraph O P fuel env t' = .Ok v

end

/-! ## Three-valued logic -/

/-- The Boolean that a result is, if it is one. -/
def boolOf : Result Value → Option Bool
  | .Ok (.BoolV b) => some b
  | _ => none

/-- The value of a proposition, where `ρ` gives those of its atoms: `some none` where it has
none, and `none` where `n` is not deep enough. -/
def aeval (ρ : Expr → Option Bool) : Nat → Expr → Option (Option Bool)
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .BooleanLiteral b => some (some b)
    | .Not a => (aeval ρ n a).map (·.map (!·))
    | .And [] => some (some true)
    | .And (a :: es) =>
      match aeval ρ n a with
      | some (some true) => aeval ρ n (.And es)
      | some (some false) => some (some false)
      | some none => some none
      | none => none
    | .Or [] => some (some false)
    | .Or (a :: es) =>
      match aeval ρ n a with
      | some (some true) => some (some true)
      | some (some false) => aeval ρ n (.Or es)
      | some none => some none
      | none => none
    | .Implies a b =>
      match aeval ρ n a with
      | some (some true) => aeval ρ n b
      | some (some false) => some (some true)
      | some none => some none
      | none => none
    | .IfExpr c a b =>
      match aeval ρ n c with
      | some (some true) => aeval ρ n a
      | some (some false) => aeval ρ n b
      | some none => some none
      | none => none
    | .Assume p a =>
      match aeval ρ n p with
      | some (some true) => aeval ρ n a
      | some (some false) => some none
      | some none => some none
      | none => none
    | .LessThan a b => some ((ρ (.GreaterEquals a b)).map (!·))
    | .LessEquals a b => some ((ρ (.GreaterThan a b)).map (!·))
    | e => some (ρ e)

/-- The atoms that `aeval` gives values to in `e`, `n` deep. -/
def atoms : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e =>
    match e with
    | .BooleanLiteral _ => []
    | .Not a => atoms n a
    | .And [] => []
    | .And (a :: es) => atoms n a ++ atoms n (.And es)
    | .Or [] => []
    | .Or (a :: es) => atoms n a ++ atoms n (.Or es)
    | .Implies a b => atoms n a ++ atoms n b
    | .IfExpr c a b => atoms n c ++ atoms n a ++ atoms n b
    | .Assume p a => atoms n p ++ atoms n a
    | .LessThan a b => [.GreaterEquals a b]
    | .LessEquals a b => [.GreaterThan a b]
    | e => [e]

theorem aeval_congr {ρ ρ' : Expr → Option Bool} :
    ∀ n e, (∀ a ∈ atoms n e, ρ a = ρ' a) → aeval ρ n e = aeval ρ' n e
  | 0, _, _ => rfl
  | n + 1, e, h => by
    have ih := aeval_congr (ρ := ρ) (ρ' := ρ') n
    unfold atoms at h
    unfold aeval
    split <;> simp_all

theorem ok_of_boolOf {r : Result Value} {b : Bool} (h : boolOf r = some b) :
    r = .Ok (.BoolV b) := by
  rcases r with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _) <;>
    simp_all [boolOf]

section
variable {As : Asm} {O : Oracle} {P : Program}

/-- What `aeval` gives a proposition where its atoms have their values in `env` is its value. -/
theorem aeval_sound (fuel : Int) (env : Env) :
    ∀ n e r, aeval (fun a => boolOf (fevalA As noGraph O P fuel env a)) n e = some r →
      boolOf (fevalA As noGraph O P fuel env e) = r
  | 0, _, _, h => by simp [aeval] at h
  | n + 1, e, r, h => by
    have ih := aeval_sound fuel env n
    unfold aeval at h
    split at h
    · cases h; simp [fevalA, boolOf]
    · next a =>
      obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [← ih a r0 h0]
      simp only [fevalA, feval_boolA]
      cases fevalA As noGraph O P fuel env a with
      | Ok v => cases v <;> simp [boolOf]
      | Stuck => simp [boolOf]
      | OutOfFuel => simp [boolOf]
    · cases h; simp [fevalA, feval_andA, boolOf]
    · next a es =>
      split at h
      · next h1 =>
        have hr := ih (.And es) r h
        simp only [fevalA] at hr ⊢
        rw [feval_andA]
        simp only [feval_boolA, ok_of_boolOf (ih a _ h1)]
        simpa using hr
      · next h1 =>
        cases h
        simp only [fevalA]
        rw [feval_andA]
        simp [feval_boolA, ok_of_boolOf (ih a _ h1), boolOf]
      · next h1 =>
        cases h
        have ha := ih a _ h1
        simp only [fevalA]
        rw [feval_andA]
        simp only [feval_boolA]
        revert ha
        cases fevalA As noGraph O P fuel env a with
        | Ok v => cases v <;> simp [boolOf]
        | Stuck => simp [boolOf]
        | OutOfFuel => simp [boolOf]
      · cases h
    · cases h; simp [fevalA, feval_orA, boolOf]
    · next a es =>
      split at h
      · next h1 =>
        cases h
        simp only [fevalA]
        rw [feval_orA]
        simp [feval_boolA, ok_of_boolOf (ih a _ h1), boolOf]
      · next h1 =>
        have hr := ih (.Or es) r h
        simp only [fevalA] at hr ⊢
        rw [feval_orA]
        simp only [feval_boolA, ok_of_boolOf (ih a _ h1)]
        simpa using hr
      · next h1 =>
        cases h
        have ha := ih a _ h1
        simp only [fevalA]
        rw [feval_orA]
        simp only [feval_boolA]
        revert ha
        cases fevalA As noGraph O P fuel env a with
        | Ok v => cases v <;> simp [boolOf]
        | Stuck => simp [boolOf]
        | OutOfFuel => simp [boolOf]
      · cases h
    · next a b =>
      split at h
      · next h1 =>
        have hb := ih b r h
        simp only [fevalA, feval_boolA, ok_of_boolOf (ih a _ h1)]
        revert hb
        cases fevalA As noGraph O P fuel env b with
        | Ok v => cases v <;> simp [boolOf]
        | Stuck => simp [boolOf]
        | OutOfFuel => simp [boolOf]
      · next h1 =>
        cases h
        simp [fevalA, feval_boolA, ok_of_boolOf (ih a _ h1), boolOf]
      · next h1 =>
        cases h
        have ha := ih a _ h1
        simp only [fevalA, feval_boolA]
        revert ha
        cases fevalA As noGraph O P fuel env a with
        | Ok v => cases v <;> simp [boolOf]
        | Stuck => simp [boolOf]
        | OutOfFuel => simp [boolOf]
      · cases h
    · next c a b =>
      split at h
      · next h1 =>
        simp only [fevalA, feval_boolA, ok_of_boolOf (ih c _ h1)]
        simpa using ih a r h
      · next h1 =>
        simp only [fevalA, feval_boolA, ok_of_boolOf (ih c _ h1)]
        simpa using ih b r h
      · next h1 =>
        cases h
        have hc := ih c _ h1
        simp only [fevalA, feval_boolA]
        revert hc
        cases fevalA As noGraph O P fuel env c with
        | Ok v => cases v <;> simp [boolOf]
        | Stuck => simp [boolOf]
        | OutOfFuel => simp [boolOf]
      · cases h
    · next p a =>
      split at h
      · next h1 =>
        simp only [fevalA, feval_boolA, ok_of_boolOf (ih p _ h1)]
        simpa using ih a r h
      · next h1 =>
        cases h
        simp [fevalA, feval_boolA, ok_of_boolOf (ih p _ h1), boolOf]
      · next h1 =>
        cases h
        have hp := ih p _ h1
        simp only [fevalA, feval_boolA]
        revert hp
        cases fevalA As noGraph O P fuel env p with
        | Ok v => cases v <;> simp [boolOf]
        | Stuck => simp [boolOf]
        | OutOfFuel => simp [boolOf]
      · cases h
    · next a b =>
      cases h
      simp only [fevalA, arith_le]
      cases fevalA As noGraph O P fuel env a with
      | Ok va =>
        cases fevalA As noGraph O P fuel env b with
        | Ok vb =>
          cases hx : arith_lt va vb <;> simp [boolOf, hx]
        | Stuck => simp [boolOf]
        | OutOfFuel => simp [boolOf]
      | Stuck => simp [boolOf]
      | OutOfFuel => simp [boolOf]
    · next a b =>
      cases h
      simp only [fevalA, arith_le]
      cases fevalA As noGraph O P fuel env a with
      | Ok va =>
        cases fevalA As noGraph O P fuel env b with
        | Ok vb =>
          cases hx : arith_lt vb va <;> simp [boolOf, hx]
        | Stuck => simp [boolOf]
        | OutOfFuel => simp [boolOf]
      | Stuck => simp [boolOf]
      | OutOfFuel => simp [boolOf]
    · cases h; rfl

end

/-- Whether every value of `e` is a Boolean, `n` deep. -/
def boolShaped : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e with
    | .BooleanLiteral _ => true
    | .Not _ => true
    | .And _ => true
    | .Or _ => true
    | .Implies _ _ => true
    | .LessThan _ _ => true
    | .GreaterThan _ _ => true
    | .LessEquals _ _ => true
    | .GreaterEquals _ _ => true
    | .Equals _ _ => true
    | .IsConstructor _ _ => true
    | .ElementOfSet _ _ => true
    | .SubsetOf _ _ => true
    | .IfExpr _ a b => boolShaped n a && boolShaped n b
    | .Assume _ a => boolShaped n a
    | _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem eval_and_bool {Gs : Graph} (fuel : Int) (env : Env) :
    ∀ (es : List Expr) {v : Value}, feval_andA As Gs O P fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by simp [feval_andA] at h; exact ⟨true, h.symm⟩
  | a :: es, v, h => by
    rw [feval_andA] at h
    split at h
    · split at h
      · exact eval_and_bool fuel env es h
      · cases h; exact ⟨false, rfl⟩
    · cases h
    · cases h

theorem eval_or_bool {Gs : Graph} (fuel : Int) (env : Env) :
    ∀ (es : List Expr) {v : Value}, feval_orA As Gs O P fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by simp [feval_orA] at h; exact ⟨false, h.symm⟩
  | a :: es, v, h => by
    rw [feval_orA] at h
    split at h
    · split at h
      · cases h; exact ⟨true, rfl⟩
      · exact eval_or_bool fuel env es h
    · cases h
    · cases h

/-- The values of an expression of Boolean shape are Booleans. -/
theorem boolShaped_bool {Gs : Graph} (fuel : Int) (env : Env) :
    ∀ n e {v : Value}, boolShaped n e = true → fevalA As Gs O P fuel env e = .Ok v → ∃ b, v = .BoolV b
  | 0, _, _, h, _ => by simp [boolShaped] at h
  | n + 1, e, v, h, hv => by
    have ih := boolShaped_bool (Gs := Gs) fuel env n
    unfold boolShaped at h
    split at h
    · simp only [fevalA] at hv; cases hv; exact ⟨_, rfl⟩
    · simp only [fevalA] at hv
      repeat' (split at hv)
      all_goals first | (cases hv; exact ⟨_, rfl⟩) | cases hv
    · simp only [fevalA] at hv; exact eval_and_bool fuel env _ hv
    · simp only [fevalA] at hv; exact eval_or_bool fuel env _ hv
    all_goals try (simp only [fevalA] at hv
                   repeat' (split at hv)
                   all_goals first | (cases hv; exact ⟨_, rfl⟩) | cases hv)
    · next c a b =>
      simp only [Bool.and_eq_true] at h
      simp only [fevalA] at hv
      split at hv
      · split at hv
        · exact ih a h.1 hv
        · exact ih b h.2 hv
      · cases hv
      · cases hv
    · next p a =>
      simp only [fevalA] at hv
      split at hv
      · split at hv
        · exact ih a h hv
        · cases hv
      · cases hv
      · cases hv
    · cases h

end

/-- All the lists of `k` values of atoms. -/
def assigns : Nat → List (List (Option Bool))
  | 0 => [[]]
  | k + 1 => (assigns k).flatMap fun l => [none :: l, some true :: l, some false :: l]

theorem mem_assigns : ∀ (vals : List (Option Bool)), vals ∈ assigns vals.length
  | [] => by simp [assigns]
  | v :: vs => by
    simp only [assigns, List.length_cons, List.mem_flatMap]
    refine ⟨vs, mem_assigns vs, ?_⟩
    rcases v with _ | _ | _ <;> simp

/-- The value of the atom `a` in `A`, those of the atoms that `A` lists. -/
def lookupAtom (A : List (Expr × Option Bool)) (a : Expr) : Option Bool :=
  match A.find? (fun p => exprEq 1000 p.1 a) with
  | some p => p.2
  | none => none

/-- `l` without the expressions that it has before. -/
def dedup (l : List Expr) : List Expr :=
  l.foldl (fun acc a => if acc.any (exprEq 1000 · a) then acc else acc ++ [a]) []

/-- Whether `t'` refines `t` under the facts `Fs` in three-valued logic: `t` is of Boolean shape,
the atoms of the terms are told apart, and wherever the atoms have values under which the facts
are `true` and `t` has a value, `t'` has the same. -/
def logicCheck (Fs : List Expr) (t t' : Expr) : Bool :=
  let all := Fs.flatMap (atoms 1000) ++ atoms 1000 t ++ atoms 1000 t'
  let A := dedup all
  boolShaped 1000 t &&
  all.all (fun a => A.any fun b => exprEq 1000 b a) &&
  (assigns A.length).all fun vals =>
    let ρ := lookupAtom (A.zip vals)
    match aeval ρ 1000 t with
    | some (some b) =>
      Fs.all (fun f => (aeval ρ 1000 f).isSome) &&
        (!(Fs.all fun f => aeval ρ 1000 f == some (some true)) ||
          aeval ρ 1000 t' == some (some b))
    | some none => true
    | none => false

theorem zip_map_self (f : Expr → Option Bool) :
    ∀ A : List Expr, A.zip (A.map f) = A.map fun a => (a, f a)
  | [] => rfl
  | a :: A => by simp [zip_map_self f A]

theorem lookupAtom_zip {f : Expr → Option Bool} {A : List Expr} {a : Expr}
    (h : A.any (fun b => exprEq 1000 b a) = true) : lookupAtom (A.zip (A.map f)) a = f a := by
  unfold lookupAtom
  rw [zip_map_self]
  split
  · next p hp =>
    have hm := List.mem_of_find?_eq_some hp
    have he := exprEq_eq _ _ _ (by simpa using List.find?_some hp)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    simp only at he ⊢
    rw [he]
  · next hn =>
    exfalso
    obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
    have := List.find?_eq_none.mp hn (b, f b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
    simp_all

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem logicCheck_refines {Gs : List Fact} {t t' : Expr}
    (h : logicCheck (Gs.filterMap Fact.expr?) t t' = true) : Refines (A := As) O P Gs t t' := by
  intro fuel env v hGs hv
  generalize hFs' : Gs.filterMap Fact.expr? = Fs at h
  have hFs : ∀ f ∈ Fs, fevalA As noGraph O P fuel env f = .Ok (.BoolV true) := by
    intro f hf
    rw [← hFs'] at hf
    obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp hf
    cases g with
    | holds e => cases he; exact hGs _ hg
    | binds _ _ => cases he
    | prim _ => cases he
    | typed _ _ => cases he
    | arg _ _ => cases he
    | outer _ => cases he
    | kinded _ _ => cases he
    | boolFn _ => cases he
    | noTys => cases he
    | tyArgs _ => cases he
    | self _ => cases he
    | refines _ _ => cases he
  unfold logicCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hshape, hall⟩, hvals⟩ := h
  obtain ⟨b, rfl⟩ := boolShaped_bool fuel env _ _ hshape hv
  generalize hL : Fs.flatMap (atoms 1000) ++ atoms 1000 t ++ atoms 1000 t' = L at hall hvals
  generalize hA : dedup L = A at hall hvals
  let val := fun a => boolOf (fevalA As noGraph O P fuel env a)
  have hρ : ∀ a ∈ L, lookupAtom (A.zip (A.map val)) a = val a :=
    fun a ha => lookupAtom_zip (hall a ha)
  have hc := hvals (A.map val) (by have := mem_assigns (A.map val); rwa [List.length_map] at this)
  have ht : aeval (lookupAtom (A.zip (A.map val))) 1000 t = aeval val 1000 t :=
    aeval_congr _ _ fun a ha => hρ a (by rw [← hL]; simp [ha])
  have ht' : aeval (lookupAtom (A.zip (A.map val))) 1000 t' = aeval val 1000 t' :=
    aeval_congr _ _ fun a ha => hρ a (by rw [← hL]; simp [ha])
  have hf : ∀ f ∈ Fs, aeval (lookupAtom (A.zip (A.map val))) 1000 f = aeval val 1000 f := by
    intro f hf
    refine aeval_congr _ _ fun a ha => hρ a ?_
    rw [← hL]
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨f, hf, ha⟩)
  simp only [ht] at hc
  have hb : boolOf (fevalA As noGraph O P fuel env t) = some b := by rw [hv]; rfl
  split at hc
  · next b' hb' =>
    have := aeval_sound fuel env _ _ _ hb'
    rw [hb] at this
    cases this
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
      beq_iff_eq] at hc
    obtain ⟨hsome, hc⟩ := hc
    rcases hc with hc | hc
    · exfalso
      obtain ⟨f, hfm, hne⟩ := List.all_eq_false.mp hc
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hsome f hfm)
      rw [hf f hfm] at hr
      have := aeval_sound fuel env _ _ _ hr
      rw [hFs f hfm] at this
      rw [hf f hfm, hr, ← this] at hne
      simp [boolOf] at hne
    · rw [ht'] at hc
      exact ok_of_boolOf (aeval_sound fuel env _ _ _ hc)
  · next hn =>
    have := aeval_sound fuel env _ _ _ hn
    rw [hb] at this
    cases this
  · cases hc

end

/-! ## Four-valued logic

The steps in the bodies of lambdas that are compared by their values must keep the results of
the subterms that they rewrite, not just their values: comparing closures diverges where one of
them does, so a step must not turn a body that diverges into one that gets stuck. -/

/-- What a proposition evaluates to: a Boolean, or no value, stuck or out of fuel. -/
inductive Res4 where
  | val (b : Bool)
  | stuck
  | oof
  deriving DecidableEq

/-- The `Res4` of a result. -/
def res4 : Result Value → Res4
  | .Ok (.BoolV b) => .val b
  | .Ok _ => .stuck
  | .Stuck => .stuck
  | .OutOfFuel => .oof

/-- The negation of a `Res4`. -/
def Res4.not : Res4 → Res4
  | .val b => .val (!b)
  | r => r

/-- The result of a proposition, where `ρ` gives those of its atoms, or `none` where `n` is not
deep enough. -/
def reval (ρ : Expr → Res4) : Nat → Expr → Option Res4
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .BooleanLiteral b => some (.val b)
    | .Not a => (reval ρ n a).map Res4.not
    | .And [] => some (.val true)
    | .And (a :: es) =>
      match reval ρ n a with
      | some (.val true) => reval ρ n (.And es)
      | some (.val false) => some (.val false)
      | r => r
    | .Or [] => some (.val false)
    | .Or (a :: es) =>
      match reval ρ n a with
      | some (.val true) => some (.val true)
      | some (.val false) => reval ρ n (.Or es)
      | r => r
    | .Implies a b =>
      match reval ρ n a with
      | some (.val true) => reval ρ n b
      | some (.val false) => some (.val true)
      | r => r
    | .IfExpr c a b =>
      match reval ρ n c with
      | some (.val true) => reval ρ n a
      | some (.val false) => reval ρ n b
      | r => r
    | .Assume p a =>
      match reval ρ n p with
      | some (.val true) => reval ρ n a
      | some (.val false) => some .stuck
      | r => r
    | .LessThan a b => some (ρ (.GreaterEquals a b)).not
    | .LessEquals a b => some (ρ (.GreaterThan a b)).not
    | e => some (ρ e)

theorem reval_congr {ρ ρ' : Expr → Res4} :
    ∀ n e, (∀ a ∈ atoms n e, ρ a = ρ' a) → reval ρ n e = reval ρ' n e
  | 0, _, _ => rfl
  | n + 1, e, h => by
    have ih := reval_congr (ρ := ρ) (ρ' := ρ') n
    unfold atoms at h
    unfold reval
    split <;> simp_all

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem res4_bool (fuel : Int) (env : Env) (a : Expr) :
    res4 (fevalA As noGraph O P fuel env a) = match feval_boolA As noGraph O P fuel env a with
      | .Ok b => .val b
      | .Stuck => .stuck
      | .OutOfFuel => .oof := by
  unfold feval_boolA
  cases fevalA As noGraph O P fuel env a with
  | Ok v => cases v <;> rfl
  | Stuck => rfl
  | OutOfFuel => rfl

/-- What `reval` gives a proposition where its atoms have their results in `env` is its result. -/
theorem reval_sound (fuel : Int) (env : Env) :
    ∀ n e r, reval (fun a => res4 (fevalA As noGraph O P fuel env a)) n e = some r →
      res4 (fevalA As noGraph O P fuel env e) = r
  | 0, _, _, h => by simp [reval] at h
  | n + 1, e, r, h => by
    have ih := reval_sound fuel env n
    have hb : ∀ a r, reval (fun a => res4 (fevalA As noGraph O P fuel env a)) n a = some r →
        (match feval_boolA As noGraph O P fuel env a with
          | .Ok b => Res4.val b
          | .Stuck => .stuck
          | .OutOfFuel => .oof) = r := fun a r h => by rw [← res4_bool]; exact ih a r h
    unfold reval at h
    split at h
    · cases h; simp [fevalA, res4]
    · next a =>
      obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      have := hb a r0 h0
      simp only [fevalA]
      revert this
      cases feval_boolA As noGraph O P fuel env a <;> (intro h; subst h; rfl)
    · cases h; simp [fevalA, feval_andA, res4]
    · next a es =>
      have hr := hb a
      simp only [fevalA]
      rw [feval_andA]
      split at h
      · next h1 =>
        have := hr _ h1
        have hes := ih (.And es) r h
        simp only [fevalA] at hes
        revert this
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x => cases x <;> simp_all
        | _ => simp
      · next h1 =>
        cases h
        have := hr _ h1
        revert this
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x => cases x <;> simp [res4]
        | _ => simp
      · next r0 hr1 hr2 =>
        have := hr _ h
        revert this
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x => cases x <;> (intro h'; subst h'; first | exact absurd h hr1 | exact absurd h hr2)
        | Stuck => intro h; subst h; rfl
        | OutOfFuel => intro h; subst h; rfl
    · cases h; simp [fevalA, feval_orA, res4]
    · next a es =>
      have hr := hb a
      simp only [fevalA]
      rw [feval_orA]
      split at h
      · next h1 =>
        cases h
        have := hr _ h1
        revert this
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x => cases x <;> simp [res4]
        | _ => simp
      · next h1 =>
        have := hr _ h1
        have hes := ih (.Or es) r h
        simp only [fevalA] at hes
        revert this
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x => cases x <;> simp_all
        | _ => simp
      · next r0 hr1 hr2 =>
        have := hr _ h
        revert this
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x => cases x <;> (intro h'; subst h'; first | exact absurd h hr1 | exact absurd h hr2)
        | Stuck => intro h; subst h; rfl
        | OutOfFuel => intro h; subst h; rfl
    · next a b =>
      have hr := hb a
      simp only [fevalA]
      split at h
      · next h1 =>
        have := hr _ h1
        have hbb := hb b r h
        revert this hbb
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x =>
          cases x
          · simp
          · cases feval_boolA As noGraph O P fuel env b <;> (intro _ h; subst h; rfl)
        | _ => simp
      · next h1 =>
        cases h
        have := hr _ h1
        revert this
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x => cases x <;> simp [res4]
        | _ => simp
      · next r0 hr1 hr2 =>
        have := hr _ h
        revert this
        cases feval_boolA As noGraph O P fuel env a with
        | Ok x => cases x <;> (intro h'; subst h'; first | exact absurd h hr1 | exact absurd h hr2)
        | Stuck => intro h; subst h; rfl
        | OutOfFuel => intro h; subst h; rfl
    · next c a b =>
      have hr := hb c
      simp only [fevalA]
      split at h
      · next h1 =>
        have := hr _ h1
        have ha := ih a r h
        revert this
        cases feval_boolA As noGraph O P fuel env c with
        | Ok x => cases x <;> simp_all
        | _ => simp
      · next h1 =>
        have := hr _ h1
        have ha := ih b r h
        revert this
        cases feval_boolA As noGraph O P fuel env c with
        | Ok x => cases x <;> simp_all
        | _ => simp
      · next r0 hr1 hr2 =>
        have := hr _ h
        revert this
        cases feval_boolA As noGraph O P fuel env c with
        | Ok x => cases x <;> (intro h'; subst h'; first | exact absurd h hr1 | exact absurd h hr2)
        | Stuck => intro h; subst h; rfl
        | OutOfFuel => intro h; subst h; rfl
    · next p a =>
      have hr := hb p
      simp only [fevalA]
      split at h
      · next h1 =>
        have := hr _ h1
        have ha := ih a r h
        revert this
        cases feval_boolA As noGraph O P fuel env p with
        | Ok x => cases x <;> simp_all
        | _ => simp
      · next h1 =>
        cases h
        have := hr _ h1
        revert this
        cases feval_boolA As noGraph O P fuel env p with
        | Ok x => cases x <;> simp [res4]
        | _ => simp
      · next r0 hr1 hr2 =>
        have := hr _ h
        revert this
        cases feval_boolA As noGraph O P fuel env p with
        | Ok x => cases x <;> (intro h'; subst h'; first | exact absurd h hr1 | exact absurd h hr2)
        | Stuck => intro h; subst h; rfl
        | OutOfFuel => intro h; subst h; rfl
    · next a b =>
      cases h
      simp only [fevalA, arith_le]
      cases fevalA As noGraph O P fuel env a with
      | Ok va =>
        cases fevalA As noGraph O P fuel env b with
        | Ok vb =>
          cases hx : arith_lt va vb with
          | Ok x => simp [res4, Res4.not, hx]
          | Stuck => simp [res4, Res4.not, hx]
          | OutOfFuel => simp [res4, Res4.not, hx]
        | Stuck => simp [res4, Res4.not]
        | OutOfFuel => simp [res4, Res4.not]
      | Stuck => simp [res4, Res4.not]
      | OutOfFuel => simp [res4, Res4.not]
    · next a b =>
      cases h
      simp only [fevalA, arith_le]
      cases fevalA As noGraph O P fuel env a with
      | Ok va =>
        cases fevalA As noGraph O P fuel env b with
        | Ok vb =>
          cases hx : arith_lt vb va with
          | Ok x => simp [res4, Res4.not, hx]
          | Stuck => simp [res4, Res4.not, hx]
          | OutOfFuel => simp [res4, Res4.not, hx]
        | Stuck => simp [res4, Res4.not]
        | OutOfFuel => simp [res4, Res4.not]
      | Stuck => simp [res4, Res4.not]
      | OutOfFuel => simp [res4, Res4.not]
    · cases h; rfl

/-- Results of expressions of Boolean shape that are alike as `Res4`s are the same. -/
theorem res4_eq (fuel : Int) (env : Env) {t t' : Expr} (h : boolShaped 1000 t = true)
    (h' : boolShaped 1000 t' = true)
    (he : res4 (fevalA As noGraph O P fuel env t) = res4 (fevalA As noGraph O P fuel env t')) :
    fevalA As noGraph O P fuel env t = fevalA As noGraph O P fuel env t' := by
  have hb : ∀ v, fevalA As noGraph O P fuel env t = .Ok v → ∃ b, v = .BoolV b :=
    fun _ hv => boolShaped_bool fuel env 1000 t h hv
  have hb' : ∀ v, fevalA As noGraph O P fuel env t' = .Ok v → ∃ b, v = .BoolV b :=
    fun _ hv => boolShaped_bool fuel env 1000 t' h' hv
  revert he hb hb'
  cases fevalA As noGraph O P fuel env t with
  | Ok v =>
    cases fevalA As noGraph O P fuel env t' with
    | Ok v' =>
      intro he hb hb'
      obtain ⟨b, rfl⟩ := hb _ rfl
      obtain ⟨b', rfl⟩ := hb' _ rfl
      simp only [res4, Res4.val.injEq] at he
      rw [he]
    | Stuck =>
      intro he hb _
      obtain ⟨b, rfl⟩ := hb _ rfl
      simp [res4] at he
    | OutOfFuel =>
      intro he hb _
      obtain ⟨b, rfl⟩ := hb _ rfl
      simp [res4] at he
  | Stuck =>
    cases fevalA As noGraph O P fuel env t' with
    | Ok v' =>
      intro he _ hb'
      obtain ⟨b, rfl⟩ := hb' _ rfl
      simp [res4] at he
    | Stuck => intros; rfl
    | OutOfFuel => intro he; simp [res4] at he
  | OutOfFuel =>
    cases fevalA As noGraph O P fuel env t' with
    | Ok v' =>
      intro he _ hb'
      obtain ⟨b, rfl⟩ := hb' _ rfl
      simp [res4] at he
    | Stuck => intro he; simp [res4] at he
    | OutOfFuel => intros; rfl

end

/-- All the lists of `k` results of atoms. -/
def assigns4 : Nat → List (List Res4)
  | 0 => [[]]
  | k + 1 => (assigns4 k).flatMap fun l =>
    [.stuck :: l, .oof :: l, .val true :: l, .val false :: l]

theorem mem_assigns4 : ∀ (vals : List Res4), vals ∈ assigns4 vals.length
  | [] => by simp [assigns4]
  | v :: vs => by
    simp only [assigns4, List.length_cons, List.mem_flatMap]
    refine ⟨vs, mem_assigns4 vs, ?_⟩
    rcases v with (_ | _) | _ | _ <;> simp

/-- The result of the atom `a` in `A`, those of the atoms that `A` lists. -/
def lookupAtom4 (A : List (Expr × Res4)) (a : Expr) : Res4 :=
  match A.find? (fun p => exprEq 1000 p.1 a) with
  | some p => p.2
  | none => .stuck

theorem zip_map_self4 (f : Expr → Res4) :
    ∀ A : List Expr, A.zip (A.map f) = A.map fun a => (a, f a)
  | [] => rfl
  | a :: A => by simp [zip_map_self4 f A]

theorem lookupAtom4_zip {f : Expr → Res4} {A : List Expr} {a : Expr}
    (h : A.any (fun b => exprEq 1000 b a) = true) : lookupAtom4 (A.zip (A.map f)) a = f a := by
  unfold lookupAtom4
  rw [zip_map_self4]
  split
  · next p hp =>
    have hm := List.mem_of_find?_eq_some hp
    have he := exprEq_eq _ _ _ (by simpa using List.find?_some hp)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    simp only at he ⊢
    rw [he]
  · next hn =>
    exfalso
    obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
    have := List.find?_eq_none.mp hn (b, f b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
    simp_all

/-- Whether `t` and `t'`, of Boolean shape, have the same results under the facts `Fs`, in
four-valued logic: wherever their atoms have results under which the facts are `true`, so do
they. -/
def equivCheck (Fs : List Expr) (t t' : Expr) : Bool :=
  let all := Fs.flatMap (atoms 1000) ++ atoms 1000 t ++ atoms 1000 t'
  let A := dedup all
  boolShaped 1000 t && boolShaped 1000 t' &&
  all.all (fun a => A.any fun b => exprEq 1000 b a) &&
  (assigns4 A.length).all fun vals =>
    let ρ := lookupAtom4 (A.zip vals)
    Fs.all (fun f => (reval ρ 1000 f).isSome) &&
      (!(Fs.all fun f => decide (reval ρ 1000 f = some (.val true))) ||
        ((reval ρ 1000 t).isSome && decide (reval ρ 1000 t = reval ρ 1000 t')))

section
variable (O : Oracle) (P : Program)

/-- `t'` has the result of `t` wherever the facts `Fs` hold, for every fuel: the same value, or
no value in the same way, stuck or out of fuel. -/
def Equiv (Fs : List Fact) (t t' : Expr) (A : Asm := asmC noGraph O P) : Prop :=
  ∀ (fuel : Int) (env : Env), (∀ f ∈ Fs, f.Holds (A := A) O P fuel env) →
    fevalA A noGraph O P fuel env t = fevalA A noGraph O P fuel env t'

end

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem equivCheck_equiv {Gs : List Fact} {t t' : Expr}
    (h : equivCheck (Gs.filterMap Fact.expr?) t t' = true) : Equiv (A := As) O P Gs t t' := by
  intro fuel env hGs
  generalize hFs' : Gs.filterMap Fact.expr? = Fs at h
  have hFs : ∀ f ∈ Fs, fevalA As noGraph O P fuel env f = .Ok (.BoolV true) := by
    intro f hf
    rw [← hFs'] at hf
    obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp hf
    cases g with
    | holds e => cases he; exact hGs _ hg
    | binds _ _ => cases he
    | prim _ => cases he
    | typed _ _ => cases he
    | arg _ _ => cases he
    | outer _ => cases he
    | kinded _ _ => cases he
    | boolFn _ => cases he
    | noTys => cases he
    | tyArgs _ => cases he
    | self _ => cases he
    | refines _ _ => cases he
  unfold equivCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hshape, hshape'⟩, hall⟩, hvals⟩ := h
  generalize hL : Fs.flatMap (atoms 1000) ++ atoms 1000 t ++ atoms 1000 t' = L at hall hvals
  generalize hA : dedup L = A at hall hvals
  let val := fun a => res4 (fevalA As noGraph O P fuel env a)
  have hρ : ∀ a ∈ L, lookupAtom4 (A.zip (A.map val)) a = val a :=
    fun a ha => lookupAtom4_zip (hall a ha)
  have hc := hvals (A.map val)
    (by have := mem_assigns4 (A.map val); rwa [List.length_map] at this)
  have ht : reval (lookupAtom4 (A.zip (A.map val))) 1000 t = reval val 1000 t :=
    reval_congr _ _ fun a ha => hρ a (by rw [← hL]; simp [ha])
  have ht' : reval (lookupAtom4 (A.zip (A.map val))) 1000 t' = reval val 1000 t' :=
    reval_congr _ _ fun a ha => hρ a (by rw [← hL]; simp [ha])
  have hf : ∀ f ∈ Fs, reval (lookupAtom4 (A.zip (A.map val))) 1000 f = reval val 1000 f := by
    intro f hf
    refine reval_congr _ _ fun a ha => hρ a ?_
    rw [← hL]
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨f, hf, ha⟩)
  simp only [ht, ht', Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hc
  obtain ⟨hsome, hc⟩ := hc
  rcases hc with hc | ⟨hs, he⟩
  · exfalso
    obtain ⟨f, hfm, hne⟩ := List.all_eq_false.mp hc
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hsome f hfm)
    rw [hf f hfm] at hr
    have := reval_sound fuel env _ _ _ hr
    rw [hFs f hfm] at this
    rw [hf f hfm, hr, ← this] at hne
    simp [res4] at hne
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
    have h1 := reval_sound fuel env _ _ _ hr
    rw [he] at hr
    have h2 := reval_sound fuel env _ _ _ hr
    exact res4_eq fuel env hshape hshape' (h1.trans h2.symm)

end

/-! ## Substitution -/

theorem env_types_bind (env : Env) (x : Id) (v : Value) :
    env_types (env_bind env x v) = env_types env := by
  cases env; rfl

section
variable {As : Asm} {O : Oracle} {P : Program}

/-- Where the variables of `env'` are those of `env`, other than `x`, which is the value of `w`
in `env`, an expression has in `env'` the value of the expression where `x` is `w` in `env`. -/
theorem subst_eval_gen {Gs : Graph} {x : Id} {w : Expr} {fuel : Int} {env env' : Env}
    (htys : env_types env' = env_types env)
    (hvar : ∀ y, fevalA As Gs O P fuel env' (.Variable y) =
      fevalA As Gs O P fuel env (if y = x then w else .Variable y))
    (n : Nat) (e e' : Expr) (h : subst x w n e = some e') :
    fevalA As Gs O P fuel env' e = fevalA As Gs O P fuel env e' :=
  subst_eval_genA (by simp) n htys hvar (by simp) e e' h

/-- Where `w` has the value `vw`, an expression where the variable `x` is `vw` has the value of
the expression where `x` is `w`. -/
theorem subst_eval {x : Id} {w : Expr} {fuel : Int} {env : Env} {vw : Value}
    (hw : fevalA As Gs O P fuel env w = .Ok vw) (n : Nat) (e e' : Expr)
    (h : subst x w n e = some e') :
    fevalA As Gs O P fuel (env_bind env x vw) e = fevalA As Gs O P fuel env e' :=
  subst_evalA hw n e e' h

/-- `subst_eval` where also lambdas are substituted in. -/
theorem substL_eval (hA : Inox.FLocal.ALocal As) {x : Id} {w : Expr} {fuel : Int} {env : Env}
    {vw : Value} (hw : fevalA As noGraph O P fuel env w = .Ok vw) (n : Nat) (e e' : Expr)
    (h : substL x w n e = some e') :
    fevalA As noGraph O P fuel (env_bind env x vw) e = fevalA As noGraph O P fuel env e' :=
  substL_evalA hA hw n e e' h

end

/-! ## Rewriting at a position -/

/-- Whether `e` doesn't mention `x`, by the substitution of `v` for it. -/
def letAvoids (x : Id) (v e : Expr) : Bool := (substL x v 1000 e).any (exprEq 1000 · e)

/-- The fact in the body of `(let ((x v)) b)`, where it doesn't mention the variable `x`, which
the let rebinds. -/
def Fact.keep (x : Id) (v : Expr) : Fact → Option Fact
  | .holds e | .outer e => if letAvoids x v e then some (.outer e) else none
  | .binds y w => if y != x && letAvoids x v w then some (.binds y w) else none
  | .prim y => if y != x then some (.prim y) else none
  | .typed y T => if y != x then some (.typed y T) else none
  | .arg y T => if y != x then some (.arg y T) else none
  | .kinded K ys => some (.kinded K (ys.filter fun p => p.1 != x))
  | .boolFn f => some (.boolFn f)
  | .noTys => some .noTys
  | .tyArgs Θ => some (.tyArgs Θ)
  | .self y => if y != x then some (.self y) else none
  | .refines t t' => if letAvoids x v t && letAvoids x v t' then some (.refines t t') else none

/-- The facts in the body of `(let ((x v)) b)`, where `Fs` hold around it: that `x` has the value
of `v`, where `v` doesn't mention `x`, and those of `Fs` that don't mention `x`. -/
def letFacts (Fs : List Fact) (x : Id) (v : Expr) : List Fact :=
  (if letAvoids x v v then [.binds x v] else []) ++ Fs.filterMap (Fact.keep x v)

/-- The facts of the parameters of a quantifier, where their names are distinct: those of
integers and booleans have primitive values. -/
def paramFacts (ps : List Param) : List Fact :=
  if (param_ids ps).Nodup then ps.filterMap fun
    | .Param x .IntegerType | .Param x .BooleanType => some (.prim x)
    | _ => none
  else []

/-- `e` where the subterm at the position `p` is what `r` makes of it, under the facts `Fs` that
hold in the environment of `e`, with those of the path to the position. The positions are those
of the S-expressions that the certificate writes: the operands of an application are at `1` and
after, and the value of `(let ((x v)) b)` is at `1 0 1`. -/
def rewriteAt (r : List Fact → Expr → Option Expr) (qr : List Fact → Expr → Expr → Bool) :
    List Fact → List Nat → Expr → Option Expr
  | Fs, [], e => r Fs e
  | Fs, i :: p, e =>
    match i, e with
    | 1, .Not a => (rewriteAt r qr Fs p a).map .Not
    | 1, .Plus a b => (rewriteAt r qr Fs p a).map (.Plus · b)
    | 2, .Plus a b => (rewriteAt r qr Fs p b).map (.Plus a ·)
    | 1, .Minus a b => (rewriteAt r qr Fs p a).map (.Minus · b)
    | 2, .Minus a b => (rewriteAt r qr Fs p b).map (.Minus a ·)
    | 1, .Times a b => (rewriteAt r qr Fs p a).map (.Times · b)
    | 2, .Times a b => (rewriteAt r qr Fs p b).map (.Times a ·)
    | 1, .Division a b => (rewriteAt r qr Fs p a).map (.Division · b)
    | 2, .Division a b => (rewriteAt r qr Fs p b).map (.Division a ·)
    | 1, .Remainder a b => (rewriteAt r qr Fs p a).map (.Remainder · b)
    | 2, .Remainder a b => (rewriteAt r qr Fs p b).map (.Remainder a ·)
    | 1, .Modulo a b => (rewriteAt r qr Fs p a).map (.Modulo · b)
    | 2, .Modulo a b => (rewriteAt r qr Fs p b).map (.Modulo a ·)
    | 1, .LessThan a b => (rewriteAt r qr Fs p a).map (.LessThan · b)
    | 2, .LessThan a b => (rewriteAt r qr Fs p b).map (.LessThan a ·)
    | 1, .GreaterThan a b => (rewriteAt r qr Fs p a).map (.GreaterThan · b)
    | 2, .GreaterThan a b => (rewriteAt r qr Fs p b).map (.GreaterThan a ·)
    | 1, .LessEquals a b => (rewriteAt r qr Fs p a).map (.LessEquals · b)
    | 2, .LessEquals a b => (rewriteAt r qr Fs p b).map (.LessEquals a ·)
    | 1, .GreaterEquals a b => (rewriteAt r qr Fs p a).map (.GreaterEquals · b)
    | 2, .GreaterEquals a b => (rewriteAt r qr Fs p b).map (.GreaterEquals a ·)
    | 1, .Equals (.Lambda ps b) c =>
      match _hp : p with
      | 2 :: p' =>
        (rewriteAt (fun Fs t => (r Fs t).filter (qr Fs t)) qr (paramFacts ps) p' b).map fun b' =>
          .Equals (.Lambda ps b') c
      | _ => (rewriteAt r qr Fs p (.Lambda ps b)).map (.Equals · c)
    | 1, .Equals a b => (rewriteAt r qr Fs p a).map (.Equals · b)
    | 2, .Equals a b => (rewriteAt r qr Fs p b).map (.Equals a ·)
    | 1, .UMinus a => (rewriteAt r qr Fs p a).map .UMinus
    | 1, .IsConstructor a c => (rewriteAt r qr Fs p a).map (.IsConstructor · c)
    | 1, .ADTSelector a f => (rewriteAt r qr Fs p a).map (.ADTSelector · f)
    | 1, .Implies a b => (rewriteAt r qr Fs p a).map (.Implies · b)
    | 2, .Implies a b => (rewriteAt r qr (Fs ++ [.holds a]) p b).map (.Implies a ·)
    | 1, .IfExpr c a b => (rewriteAt r qr Fs p c).map (.IfExpr · a b)
    | 2, .IfExpr c a b => (rewriteAt r qr (Fs ++ [.holds c]) p a).map (.IfExpr c · b)
    | 3, .IfExpr c a b => (rewriteAt r qr (Fs ++ [.holds (.Not c)]) p b).map (.IfExpr c a ·)
    | 1, .Assume q a => (rewriteAt r qr Fs p q).map (.Assume · a)
    | 2, .Assume q a => (rewriteAt r qr (Fs ++ [.holds q]) p a).map (.Assume q ·)
    | 2, .Let x v b => (rewriteAt r qr (letFacts Fs x v) p b).map (.Let x v ·)
    | 1, .Let x v b =>
      match p with
      | 0 :: 1 :: p' => (rewriteAt r qr Fs p' v).map (.Let x · b)
      | _ => none
    | i + 1, .And es =>
      match es.drop i with
      | t :: post =>
        (rewriteAt r qr (Fs ++ (es.take i).map .holds) p t).map fun t' =>
          .And (es.take i ++ t' :: post)
      | [] => none
    | i + 1, .Or es =>
      match es.drop i with
      | t :: post =>
        (rewriteAt r qr (Fs ++ (es.take i).map fun e => .holds (.Not e)) p t).map fun t' =>
          .Or (es.take i ++ t' :: post)
      | [] => none
    | i + 1, .FunctionInvocation f tps es =>
      match es.drop i with
      | t :: post =>
        (rewriteAt r qr Fs p t).map fun t' => .FunctionInvocation f tps (es.take i ++ t' :: post)
      | [] => none
    | i + 1, .UninterpretedCall f tps es =>
      match es.drop i with
      | t :: post =>
        (rewriteAt r qr Fs p t).map fun t' => .UninterpretedCall f tps (es.take i ++ t' :: post)
      | [] => none
    | 1, .Application g es => (rewriteAt r qr Fs p g).map (.Application · es)
    | i + 2, .Application g es =>
      match es.drop i with
      | t :: post => (rewriteAt r qr Fs p t).map fun t' => .Application g (es.take i ++ t' :: post)
      | [] => none
    | i + 1, .ADT c tps es =>
      match es.drop i with
      | t :: post => (rewriteAt r qr Fs p t).map fun t' => .ADT c tps (es.take i ++ t' :: post)
      | [] => none
    | 1, .FPEquals a b => (rewriteAt r qr Fs p a).map (.FPEquals · b)
    | 2, .FPEquals a b => (rewriteAt r qr Fs p b).map (.FPEquals a ·)
    | 1, .FPLessThan a b => (rewriteAt r qr Fs p a).map (.FPLessThan · b)
    | 2, .FPLessThan a b => (rewriteAt r qr Fs p b).map (.FPLessThan a ·)
    | 1, .FPGreaterThan a b => (rewriteAt r qr Fs p a).map (.FPGreaterThan · b)
    | 2, .FPGreaterThan a b => (rewriteAt r qr Fs p b).map (.FPGreaterThan a ·)
    | 1, .FPLessEquals a b => (rewriteAt r qr Fs p a).map (.FPLessEquals · b)
    | 2, .FPLessEquals a b => (rewriteAt r qr Fs p b).map (.FPLessEquals a ·)
    | 1, .FPGreaterEquals a b => (rewriteAt r qr Fs p a).map (.FPGreaterEquals · b)
    | 2, .FPGreaterEquals a b => (rewriteAt r qr Fs p b).map (.FPGreaterEquals a ·)
    | 1, .FPMax a b => (rewriteAt r qr Fs p a).map (.FPMax · b)
    | 2, .FPMax a b => (rewriteAt r qr Fs p b).map (.FPMax a ·)
    | 1, .FPMin a b => (rewriteAt r qr Fs p a).map (.FPMin · b)
    | 2, .FPMin a b => (rewriteAt r qr Fs p b).map (.FPMin a ·)
    | 1, .FPUMinus a => (rewriteAt r qr Fs p a).map .FPUMinus
    | 1, .FPAbs a => (rewriteAt r qr Fs p a).map .FPAbs
    | 1, .FPToReal a => (rewriteAt r qr Fs p a).map .FPToReal
    | 1, .FPIsZero a => (rewriteAt r qr Fs p a).map .FPIsZero
    | 1, .FPIsInfinite a => (rewriteAt r qr Fs p a).map .FPIsInfinite
    | 1, .FPIsNaN a => (rewriteAt r qr Fs p a).map .FPIsNaN
    | 1, .FPIsNegative a => (rewriteAt r qr Fs p a).map .FPIsNegative
    | 1, .FPIsPositive a => (rewriteAt r qr Fs p a).map .FPIsPositive
    | 1, .FPIsNormal a => (rewriteAt r qr Fs p a).map .FPIsNormal
    | 1, .FPIsSubnormal a => (rewriteAt r qr Fs p a).map .FPIsSubnormal
    | 2, .FPAdd m a b => (rewriteAt r qr Fs p a).map (.FPAdd m · b)
    | 3, .FPAdd m a b => (rewriteAt r qr Fs p b).map (.FPAdd m a ·)
    | 2, .FPSub m a b => (rewriteAt r qr Fs p a).map (.FPSub m · b)
    | 3, .FPSub m a b => (rewriteAt r qr Fs p b).map (.FPSub m a ·)
    | 2, .FPMul m a b => (rewriteAt r qr Fs p a).map (.FPMul m · b)
    | 3, .FPMul m a b => (rewriteAt r qr Fs p b).map (.FPMul m a ·)
    | 2, .FPDiv m a b => (rewriteAt r qr Fs p a).map (.FPDiv m · b)
    | 3, .FPDiv m a b => (rewriteAt r qr Fs p b).map (.FPDiv m a ·)
    | 2, .FPFMA m a b c => (rewriteAt r qr Fs p a).map (.FPFMA m · b c)
    | 3, .FPFMA m a b c => (rewriteAt r qr Fs p b).map (.FPFMA m a · c)
    | 4, .FPFMA m a b c => (rewriteAt r qr Fs p c).map (.FPFMA m a b ·)
    | 2, .FPRound m a => (rewriteAt r qr Fs p a).map (.FPRound m ·)
    | 2, .Sqrt m a => (rewriteAt r qr Fs p a).map (.Sqrt m ·)
    | 2, .FPCast ei si m a => (rewriteAt r qr Fs p a).map (.FPCast ei si m ·)
    | 1, .FPFromBinary ei si a => (rewriteAt r qr Fs p a).map (.FPFromBinary ei si ·)
    | _, _ => none
termination_by _ p _ => p.length

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem eval_bool_ok {fuel : Int} {env : Env} {a : Expr} {b : Bool} :
    feval_boolA As noGraph O P fuel env a = .Ok b ↔ fevalA As noGraph O P fuel env a = .Ok (.BoolV b) := by
  unfold feval_boolA
  cases fevalA As noGraph O P fuel env a with
  | Ok v => cases v <;> simp
  | Stuck => simp
  | OutOfFuel => simp

theorem bool_refines {Fs : List Fact} {a a' : Expr} (h : Refines (A := As) O P Fs a a') {fuel : Int}
    {env : Env} (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) {b : Bool}
    (ha : feval_boolA As noGraph O P fuel env a = .Ok b) : feval_boolA As noGraph O P fuel env a' = .Ok b :=
  eval_bool_ok.mpr (h fuel env _ hF (eval_bool_ok.mp ha))

theorem facts_append {fuel : Int} {env : Env} {Fs Gs : List Fact}
    (h1 : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) (h2 : ∀ f ∈ Gs, f.Holds (A := As) O P fuel env) :
    ∀ f ∈ Fs ++ Gs, f.Holds (A := As) O P fuel env := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h1 f hf
  · exact h2 f hf

theorem refines_Plus_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Plus a b) (.Plus a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Plus_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.Plus a b) (.Plus a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_Minus_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Minus a b) (.Minus a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Minus_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.Minus a b) (.Minus a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_Times_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Times a b) (.Times a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Times_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.Times a b) (.Times a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_Division_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Division a b) (.Division a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Division_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.Division a b) (.Division a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_Remainder_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Remainder a b) (.Remainder a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Remainder_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.Remainder a b) (.Remainder a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_Modulo_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Modulo a b) (.Modulo a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Modulo_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.Modulo a b) (.Modulo a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_LessThan_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.LessThan a b) (.LessThan a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_LessThan_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.LessThan a b) (.LessThan a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_GreaterThan_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.GreaterThan a b) (.GreaterThan a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_GreaterThan_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.GreaterThan a b) (.GreaterThan a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_LessEquals_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.LessEquals a b) (.LessEquals a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_LessEquals_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.LessEquals a b) (.LessEquals a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_GreaterEquals_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.GreaterEquals a b) (.GreaterEquals a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_GreaterEquals_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.GreaterEquals a b) (.GreaterEquals a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_Equals_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Equals a b) (.Equals a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Equals_2 {Fs : List Fact} {a b b' : Expr} (h : Refines (A := As) O P Fs b b') :
    Refines (A := As) O P Fs (.Equals a b) (.Equals a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => rw [h fuel env vb hF hb]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_UMinus {Fs : List Fact} {a a' : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.UMinus a) (.UMinus a') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_IsConstructor {Fs : List Fact} {a a' : Expr} {c : Id} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.IsConstructor a c) (.IsConstructor a' c) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_ADTSelector {Fs : List Fact} {a a' : Expr} {f : Id} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.ADTSelector a f) (.ADTSelector a' f) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [h fuel env va hF ha]; exact hv
  · cases hv
  · cases hv

/-- The congruence of refinement through an operand `x` of a floating-point operation, whose
evaluation goes through the operand's result. -/
local macro "fp_cong " h:term ", " x:term : tactic => `(tactic| (
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  rcases hx : fevalA As noGraph O P fuel env $x with vx | _ | _
  · rw [hx] at hv; rw [$h fuel env vx hF hx]; exact hv
  all_goals (simp only [hx] at hv; repeat' (first | (cases hv; done) | split at hv))))

theorem refines_FPEquals_1 {Fs : List Fact} {a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPEquals a b) (.FPEquals a' b) := by
  fp_cong h, a

theorem refines_FPEquals_2 {Fs : List Fact} {a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPEquals a b) (.FPEquals a b') := by
  fp_cong h, b

theorem refines_FPLessThan_1 {Fs : List Fact} {a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPLessThan a b) (.FPLessThan a' b) := by
  fp_cong h, a

theorem refines_FPLessThan_2 {Fs : List Fact} {a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPLessThan a b) (.FPLessThan a b') := by
  fp_cong h, b

theorem refines_FPGreaterThan_1 {Fs : List Fact} {a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPGreaterThan a b) (.FPGreaterThan a' b) := by
  fp_cong h, a

theorem refines_FPGreaterThan_2 {Fs : List Fact} {a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPGreaterThan a b) (.FPGreaterThan a b') := by
  fp_cong h, b

theorem refines_FPLessEquals_1 {Fs : List Fact} {a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPLessEquals a b) (.FPLessEquals a' b) := by
  fp_cong h, a

theorem refines_FPLessEquals_2 {Fs : List Fact} {a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPLessEquals a b) (.FPLessEquals a b') := by
  fp_cong h, b

theorem refines_FPGreaterEquals_1 {Fs : List Fact} {a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPGreaterEquals a b) (.FPGreaterEquals a' b) := by
  fp_cong h, a

theorem refines_FPGreaterEquals_2 {Fs : List Fact} {a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPGreaterEquals a b) (.FPGreaterEquals a b') := by
  fp_cong h, b

theorem refines_FPMax_1 {Fs : List Fact} {a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPMax a b) (.FPMax a' b) := by
  fp_cong h, a

theorem refines_FPMax_2 {Fs : List Fact} {a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPMax a b) (.FPMax a b') := by
  fp_cong h, b

theorem refines_FPMin_1 {Fs : List Fact} {a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPMin a b) (.FPMin a' b) := by
  fp_cong h, a

theorem refines_FPMin_2 {Fs : List Fact} {a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPMin a b) (.FPMin a b') := by
  fp_cong h, b

theorem refines_FPUMinus_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPUMinus a) (.FPUMinus a') := by
  fp_cong h, a

theorem refines_FPAbs_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPAbs a) (.FPAbs a') := by
  fp_cong h, a

theorem refines_FPToReal_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPToReal a) (.FPToReal a') := by
  fp_cong h, a

theorem refines_FPIsZero_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPIsZero a) (.FPIsZero a') := by
  fp_cong h, a

theorem refines_FPIsInfinite_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPIsInfinite a) (.FPIsInfinite a') := by
  fp_cong h, a

theorem refines_FPIsNaN_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPIsNaN a) (.FPIsNaN a') := by
  fp_cong h, a

theorem refines_FPIsNegative_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPIsNegative a) (.FPIsNegative a') := by
  fp_cong h, a

theorem refines_FPIsPositive_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPIsPositive a) (.FPIsPositive a') := by
  fp_cong h, a

theorem refines_FPIsNormal_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPIsNormal a) (.FPIsNormal a') := by
  fp_cong h, a

theorem refines_FPIsSubnormal_1 {Fs : List Fact} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPIsSubnormal a) (.FPIsSubnormal a') := by
  fp_cong h, a

theorem refines_FPAdd_2 {Fs : List Fact} {m a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPAdd m a b) (.FPAdd m a' b) := by
  fp_cong h, a

theorem refines_FPAdd_3 {Fs : List Fact} {m a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPAdd m a b) (.FPAdd m a b') := by
  fp_cong h, b

theorem refines_FPSub_2 {Fs : List Fact} {m a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPSub m a b) (.FPSub m a' b) := by
  fp_cong h, a

theorem refines_FPSub_3 {Fs : List Fact} {m a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPSub m a b) (.FPSub m a b') := by
  fp_cong h, b

theorem refines_FPMul_2 {Fs : List Fact} {m a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPMul m a b) (.FPMul m a' b) := by
  fp_cong h, a

theorem refines_FPMul_3 {Fs : List Fact} {m a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPMul m a b) (.FPMul m a b') := by
  fp_cong h, b

theorem refines_FPDiv_2 {Fs : List Fact} {m a b a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPDiv m a b) (.FPDiv m a' b) := by
  fp_cong h, a

theorem refines_FPDiv_3 {Fs : List Fact} {m a b b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPDiv m a b) (.FPDiv m a b') := by
  fp_cong h, b

theorem refines_FPFMA_2 {Fs : List Fact} {m a b c a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPFMA m a b c) (.FPFMA m a' b c) := by
  fp_cong h, a

theorem refines_FPFMA_3 {Fs : List Fact} {m a b c b' : Expr}
    (h : Refines (A := As) O P Fs b b') : Refines (A := As) O P Fs (.FPFMA m a b c) (.FPFMA m a b' c) := by
  fp_cong h, b

theorem refines_FPFMA_4 {Fs : List Fact} {m a b c c' : Expr}
    (h : Refines (A := As) O P Fs c c') : Refines (A := As) O P Fs (.FPFMA m a b c) (.FPFMA m a b c') := by
  fp_cong h, c

theorem refines_FPRound_2 {Fs : List Fact} {m a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPRound m a) (.FPRound m a') := by
  fp_cong h, a

theorem refines_Sqrt_2 {Fs : List Fact} {m a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.Sqrt m a) (.Sqrt m a') := by
  fp_cong h, a

theorem refines_FPCast_2 {Fs : List Fact} {ei : Int} {si : Int} {m a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPCast ei si m a) (.FPCast ei si m a') := by
  fp_cong h, a

theorem refines_FPFromBinary_1 {Fs : List Fact} {ei : Int} {si : Int} {a a' : Expr}
    (h : Refines (A := As) O P Fs a a') : Refines (A := As) O P Fs (.FPFromBinary ei si a) (.FPFromBinary ei si a') := by
  fp_cong h, a

theorem refines_Not {Fs : List Fact} {a a' : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Not a) (.Not a') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [bool_refines h hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Implies_1 {Fs : List Fact} {a a' b : Expr} (h : Refines (A := As) O P Fs a a') :
    Refines (A := As) O P Fs (.Implies a b) (.Implies a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [bool_refines h hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_IfExpr_1 {Fs : List Fact} {c c' a b : Expr} (h : Refines (A := As) O P Fs c c') :
    Refines (A := As) O P Fs (.IfExpr c a b) (.IfExpr c' a b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [bool_refines h hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Assume_1 {Fs : List Fact} {q q' a : Expr} (h : Refines (A := As) O P Fs q q') :
    Refines (A := As) O P Fs (.Assume q a) (.Assume q' a) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next va ha => rw [bool_refines h hF ha]; exact hv
  · cases hv
  · cases hv

theorem refines_Implies_2 {Fs : List Fact} {a b b' : Expr}
    (h : Refines (A := As) O P (Fs ++ [.holds a]) b b') :
    Refines (A := As) O P Fs (.Implies a b) (.Implies a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x ha =>
    split at hv
    · next hx =>
      subst hx
      have hF' :=
        facts_append (Gs := [.holds a]) hF (by simpa [Fact.Holds] using eval_bool_ok.mp ha)
      simp only [dite_true] at hv ⊢
      split at hv
      · next y hb => rw [bool_refines h hF' hb]; exact hv
      · cases hv
      · cases hv
    · next hx => simp only [hx] at hv ⊢; exact hv
  · cases hv
  · cases hv

theorem refines_IfExpr_2 {Fs : List Fact} {c a a' b : Expr}
    (h : Refines (A := As) O P (Fs ++ [.holds c]) a a') :
    Refines (A := As) O P Fs (.IfExpr c a b) (.IfExpr c a' b) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x hc =>
    split at hv
    · next hx =>
      subst hx
      simp only [dite_true] at hv ⊢
      exact h fuel env v (facts_append hF (by simpa [Fact.Holds] using eval_bool_ok.mp hc)) hv
    · next hx => simp only [hx] at hv ⊢; exact hv
  · cases hv
  · cases hv

theorem refines_IfExpr_3 {Fs : List Fact} {c a b b' : Expr}
    (h : Refines (A := As) O P (Fs ++ [.holds (.Not c)]) b b') :
    Refines (A := As) O P Fs (.IfExpr c a b) (.IfExpr c a b') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x hc =>
    split at hv
    · next hx => subst hx; simp only [dite_true] at hv ⊢; exact hv
    · next hx =>
      have hx' : x = false := by simpa using hx
      subst hx'
      simp only [Bool.false_eq_true, dite_false] at hv ⊢
      refine h fuel env v (facts_append hF ?_) hv
      intro f hf
      simp only [List.mem_singleton] at hf
      subst hf
      simp [Fact.Holds, fevalA, hc]
  · cases hv
  · cases hv

theorem refines_Assume_2 {Fs : List Fact} {q a a' : Expr}
    (h : Refines (A := As) O P (Fs ++ [.holds q]) a a') :
    Refines (A := As) O P Fs (.Assume q a) (.Assume q a') := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x hq =>
    split at hv
    · next hx =>
      subst hx
      simp only [dite_true] at hv ⊢
      exact h fuel env v (facts_append hF (by simpa [Fact.Holds] using eval_bool_ok.mp hq)) hv
    · cases hv
  · cases hv
  · cases hv

theorem letAvoids_eval (hA : Inox.FLocal.ALocal As) {fuel : Int} {env : Env} {x : Id} {v e : Expr} {vv : Value}
    (hvv : fevalA As noGraph O P fuel env v = .Ok vv) (h : letAvoids x v e = true) :
    fevalA As noGraph O P fuel (env_bind env x vv) e = fevalA As noGraph O P fuel env e := by
  unfold letAvoids at h
  cases hs : substL x v 1000 e with
  | none => simp [hs] at h
  | some e' =>
    simp only [hs, Option.any_some] at h
    rw [substL_eval hA hvv 1000 e e' hs, exprEq_eq _ _ _ h]

theorem keep_hold (hA : Inox.FLocal.ALocal As) {fuel : Int} {env : Env} {x : Id} {v : Expr} {vv : Value}
    (hvv : fevalA As noGraph O P fuel env v = .Ok vv) {f f' : Fact} (h : f.keep x v = some f')
    (hf : f.Holds (A := As) O P fuel env) : f'.Holds (A := As) O P fuel (env_bind env x vv) := by
  have hl : ∀ {y : Id} {w : Value}, y ≠ x → lookup_var (env_vars env) y = .Ok w →
      lookup_var (env_vars (env_bind env x vv)) y = .Ok w := by
    intro y w hy hw; cases env; simpa [env_bind, env_vars, lookup_var, hy] using hw
  cases f <;> simp only [Fact.keep, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, bne_iff_ne] at h
  case holds e => obtain ⟨h, rfl⟩ := h; exact (letAvoids_eval hA hvv h).trans hf
  case outer e => obtain ⟨h, rfl⟩ := h; exact (letAvoids_eval hA hvv h).trans hf
  case binds y w =>
    obtain ⟨⟨hy, h⟩, rfl⟩ := h
    obtain ⟨u, h1, h2⟩ := hf
    exact ⟨u, hl hy h1, (letAvoids_eval hA hvv h).trans h2⟩
  case refines t t' =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    refine ⟨hf.1, fun m w hle hw => ?_⟩
    have hvv' := hf.1 m env v vv hle hvv
    rw [letAvoids_eval hA hvv' h1] at hw
    rw [letAvoids_eval hA hvv' h2]
    exact hf.2 m w hle hw
  case prim y => obtain ⟨hy, rfl⟩ := h; obtain ⟨u, h1, h2⟩ := hf; exact ⟨u, hl hy h1, h2⟩
  case typed y T => obtain ⟨hy, rfl⟩ := h; obtain ⟨u, h1, h2⟩ := hf; exact ⟨u, hl hy h1, h2⟩
  case arg y T => obtain ⟨hy, rfl⟩ := h; obtain ⟨u, h1, h2⟩ := hf; exact ⟨u, hl hy h1, h2⟩
  case kinded K ys =>
    subst h
    obtain ⟨Cd, h1, h2⟩ := hf
    refine ⟨Cd, fun p hp => ?_, h2⟩
    obtain ⟨hp, hy⟩ := List.mem_filter.mp hp
    obtain ⟨u, h3, h4⟩ := h1 p hp
    exact ⟨u, hl (by simpa using hy) h3, h4⟩
  case boolFn f => subst h; exact hf
  case noTys => subst h; cases env; exact hf
  case tyArgs Θ => subst h; cases env; exact hf
  case self y => obtain ⟨hy, rfl⟩ := h; obtain ⟨u, h1, h2⟩ := hf; exact ⟨u, hl hy h1, h2⟩

theorem letFacts_hold (hA : Inox.FLocal.ALocal As) {Fs : List Fact} {fuel : Int} {env : Env} {x : Id} {v : Expr} {vv : Value}
    (hvv : fevalA As noGraph O P fuel env v = .Ok vv)
    (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∀ f ∈ letFacts Fs x v, f.Holds (A := As) O P fuel (env_bind env x vv) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · split at hf
    · next hs =>
      cases List.mem_singleton.mp hf
      refine ⟨vv, ?_, (letAvoids_eval hA hvv hs).trans hvv⟩
      cases env; simp [env_bind, env_vars, lookup_var]
    · cases hf
  · obtain ⟨g, hg, hk⟩ := List.mem_filterMap.mp hf
    exact keep_hold hA hvv hk (hF g hg)

theorem refines_Let_2 (hA : Inox.FLocal.ALocal As) {Fs : List Fact} {x : Id} {v b b' : Expr}
    (h : Refines (A := As) O P (letFacts Fs x v) b b') :
    Refines (A := As) O P Fs (.Let x v b) (.Let x v b') := by
  intro fuel env w hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vv hvv => exact h fuel _ w (letFacts_hold hA hvv hF) hv
  · cases hv
  · cases hv

theorem refines_Let_1 {Fs : List Fact} {x : Id} {v v' b : Expr} (h : Refines (A := As) O P Fs v v') :
    Refines (A := As) O P Fs (.Let x v b) (.Let x v' b) := by
  intro fuel env w hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vv hvv => rw [h fuel env vv hF hvv]; exact hv
  · cases hv
  · cases hv

theorem refines_list {Fs : List Fact} {t t' : Expr} {post : List Expr} (h : Refines (A := As) O P Fs t t')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∀ (pre : List Expr) {vs : List Value}, feval_listA As noGraph O P fuel env (pre ++ t :: post) = .Ok vs →
      feval_listA As noGraph O P fuel env (pre ++ t' :: post) = .Ok vs
  | [], vs, hv => by
    simp only [List.nil_append] at hv ⊢
    rw [feval_listA] at hv ⊢
    split at hv
    · next vt ht => rw [h fuel env vt hF ht]; exact hv
    · cases hv
    · cases hv
  | q :: pre, vs, hv => by
    simp only [List.cons_append] at hv ⊢
    rw [feval_listA] at hv ⊢
    split at hv
    · next vq hq =>
      split at hv
      · next ws hws => rw [refines_list h hF pre hws]; exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

theorem refines_call {Fs : List Fact} {t t' : Expr} {f : Id} {tps : List Ty} {pre post : List Expr}
    (h : Refines (A := As) O P Fs t t') :
    Refines (A := As) O P Fs (.FunctionInvocation f tps (pre ++ t :: post))
      (.FunctionInvocation f tps (pre ++ t' :: post)) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vs hvs => rw [refines_list h hF pre hvs]; exact hv
  · cases hv
  · cases hv

theorem refines_uninterpreted {Fs : List Fact} {t t' : Expr} {f : Id} {tps : List Ty} {pre post : List Expr}
    (h : Refines (A := As) O P Fs t t') :
    Refines (A := As) O P Fs (.UninterpretedCall f tps (pre ++ t :: post))
      (.UninterpretedCall f tps (pre ++ t' :: post)) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vs hvs => rw [refines_list h hF pre hvs]; exact hv
  · cases hv
  · cases hv

theorem refines_callee {Fs : List Fact} {g g' : Expr} {es : List Expr}
    (h : Refines (A := As) O P Fs g g') :
    Refines (A := As) O P Fs (.Application g es) (.Application g' es) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next fv hfv => rw [h fuel env fv hF hfv]; exact hv
  · cases hv
  · cases hv

theorem refines_app {Fs : List Fact} {t t' : Expr} {g : Expr} {pre post : List Expr}
    (h : Refines (A := As) O P Fs t t') :
    Refines (A := As) O P Fs (.Application g (pre ++ t :: post)) (.Application g (pre ++ t' :: post)) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next fv hfv =>
    split at hv
    · next vs hvs => rw [refines_list h hF pre hvs]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem refines_adt {Fs : List Fact} {t t' : Expr} {c : Id} {tps : List Ty} {pre post : List Expr}
    (h : Refines (A := As) O P Fs t t') :
    Refines (A := As) O P Fs (.ADT c tps (pre ++ t :: post)) (.ADT c tps (pre ++ t' :: post)) := by
  intro fuel env v hF hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vs hvs => rw [refines_list h hF pre hvs]; exact hv
  · cases hv
  · cases hv

theorem refines_And {t t' : Expr} {post : List Expr} :
    ∀ (pre : List Expr) (Fs : List Fact), Refines (A := As) O P (Fs ++ pre.map .holds) t t' →
      Refines (A := As) O P Fs (.And (pre ++ t :: post)) (.And (pre ++ t' :: post))
  | [], Fs, h => by
    intro fuel env v hF hv
    simp only [fevalA, List.nil_append] at hv ⊢
    rw [feval_andA] at hv ⊢
    split at hv
    · next x ht => rw [bool_refines h (by simpa using hF) ht]; exact hv
    · cases hv
    · cases hv
  | q :: pre, Fs, h => by
    intro fuel env v hF hv
    simp only [fevalA, List.cons_append] at hv ⊢
    rw [feval_andA] at hv ⊢
    split at hv
    · next x hq =>
      split at hv
      · next hx =>
        subst hx
        simp only [dite_true] at hv ⊢
        have ih := refines_And (post := post) pre (Fs ++ [.holds q]) (by simpa using h)
        have := ih fuel env v (facts_append hF (by simpa [Fact.Holds] using eval_bool_ok.mp hq))
          (by simpa only [fevalA] using hv)
        simpa only [fevalA] using this
      · next hx => simp only [hx] at hv ⊢; exact hv
    · cases hv
    · cases hv

theorem refines_Or {t t' : Expr} {post : List Expr} :
    ∀ (pre : List Expr) (Fs : List Fact),
      Refines (A := As) O P (Fs ++ pre.map fun e => .holds (.Not e)) t t' →
      Refines (A := As) O P Fs (.Or (pre ++ t :: post)) (.Or (pre ++ t' :: post))
  | [], Fs, h => by
    intro fuel env v hF hv
    simp only [fevalA, List.nil_append] at hv ⊢
    rw [feval_orA] at hv ⊢
    split at hv
    · next x ht => rw [bool_refines h (by simpa using hF) ht]; exact hv
    · cases hv
    · cases hv
  | q :: pre, Fs, h => by
    intro fuel env v hF hv
    simp only [fevalA, List.cons_append] at hv ⊢
    rw [feval_orA] at hv ⊢
    split at hv
    · next x hq =>
      split at hv
      · next hx => subst hx; simp only [dite_true] at hv ⊢; exact hv
      · next hx =>
        have hx' : x = false := by simpa using hx
        subst hx'
        simp only [Bool.false_eq_true, dite_false] at hv ⊢
        have ih := refines_Or (post := post) pre (Fs ++ [.holds (.Not q)]) (by simpa using h)
        have hn : ∀ f ∈ [Fact.holds (.Not q)], f.Holds (A := As) O P fuel env := by
          intro f hf
          simp only [List.mem_singleton] at hf
          subst hf
          simp [Fact.Holds, fevalA, hq]
        have := ih fuel env v (facts_append hF hn) (by simpa only [fevalA] using hv)
        simpa only [fevalA] using this
    · cases hv
    · cases hv

end

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem refines_of_equiv {Fs : List Fact} {t t' : Expr} (h : Equiv (A := As) O P Fs t t') :
    Refines (A := As) O P Fs t t' := fun fuel env _ hF hv => (h fuel env hF) ▸ hv

theorem equiv_list {Fs : List Fact} {t t' : Expr} {post : List Expr} (h : Equiv (A := As) O P Fs t t')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∀ pre : List Expr, feval_listA As noGraph O P fuel env (pre ++ t :: post) =
      feval_listA As noGraph O P fuel env (pre ++ t' :: post)
  | [] => by simp only [List.nil_append]; rw [feval_listA, feval_listA, h fuel env hF]
  | q :: pre => by simp only [List.cons_append]; rw [feval_listA, feval_listA, equiv_list h hF pre]

theorem equiv_And {t t' : Expr} {post : List Expr} :
    ∀ (pre : List Expr) (Fs : List Fact), Equiv (A := As) O P (Fs ++ pre.map .holds) t t' →
      Equiv (A := As) O P Fs (.And (pre ++ t :: post)) (.And (pre ++ t' :: post))
  | [], Fs, h => by
    intro fuel env hF
    simp only [fevalA, List.nil_append]
    rw [feval_andA, feval_andA]
    simp only [feval_boolA, h fuel env (by simpa using hF)]
  | q :: pre, Fs, h => by
    intro fuel env hF
    simp only [fevalA, List.cons_append]
    rw [feval_andA, feval_andA]
    cases hq : feval_boolA As noGraph O P fuel env q with
    | Ok x =>
      cases x
      · simp
      · have ih := equiv_And (post := post) pre (Fs ++ [.holds q]) (by simpa using h)
        simpa only [fevalA, dite_true] using
          ih fuel env (facts_append hF (by simpa [Fact.Holds] using eval_bool_ok.mp hq))
    | _ => simp

theorem equiv_Or {t t' : Expr} {post : List Expr} :
    ∀ (pre : List Expr) (Fs : List Fact), Equiv (A := As) O P (Fs ++ pre.map fun e => .holds (.Not e)) t t' →
      Equiv (A := As) O P Fs (.Or (pre ++ t :: post)) (.Or (pre ++ t' :: post))
  | [], Fs, h => by
    intro fuel env hF
    simp only [fevalA, List.nil_append]
    rw [feval_orA, feval_orA]
    simp only [feval_boolA, h fuel env (by simpa using hF)]
  | q :: pre, Fs, h => by
    intro fuel env hF
    simp only [fevalA, List.cons_append]
    rw [feval_orA, feval_orA]
    cases hq : feval_boolA As noGraph O P fuel env q with
    | Ok x =>
      cases x
      · have ih := equiv_Or (post := post) pre (Fs ++ [.holds (.Not q)]) (by simpa using h)
        have hn : Fact.Holds (A := As) O P fuel env (.holds (.Not q)) := by
          simp [Fact.Holds, fevalA, hq]
        simpa only [fevalA, Bool.false_eq_true, dite_false] using
          ih fuel env (facts_append hF (by simpa using hn))
      · simp
    | _ => simp

/-- What `cond` gives a fact of in an environment, where it evaluates to `b`. -/
theorem holds_cond {fuel : Int} {env : Env} {c : Expr} {b : Bool}
    (h : feval_boolA As noGraph O P fuel env c = .Ok b) :
    Fact.Holds (A := As) O P fuel env (.holds (if b then c else .Not c)) := by
  cases b
  · simp [Fact.Holds, fevalA, h]
  · simpa [Fact.Holds] using eval_bool_ok.mp h

/-- Closures are not compared by `value_eq`: their equality is a proposition. -/
theorem value_eq_closure (hO : O.Sound) {ps : List Param} {b : Expr} {env : Env} {d : Value} :
    O.value_eq P fuel (.ClosureV ps b env) d = .Stuck := by
  rw [hO.value_eq]

/-- An equality of a lambda, whose body has the same results as another, has the result of the
equality of the lambda of the other. -/
theorem equiv_EqLam (hO : O.Sound) {Fs : List Fact} {ps : List Param} {b b' c : Expr}
    (_h : Equiv (A := As) O P (paramFacts ps) b b') :
    Equiv (A := As) O P Fs (.Equals (.Lambda ps b) c) (.Equals (.Lambda ps b') c) := by
  intro fuel env _
  simp only [fevalA]
  cases fevalA As noGraph O P fuel env c with
  | Ok d => simp only [value_eq_closure hO]
  | _ => rfl

theorem filter_some {o : Option Expr} {f : Expr → Bool} {t' : Expr} (h : o.filter f = some t') :
    o = some t' ∧ f t' = true := by
  cases o with
  | none => simp at h
  | some a =>
    simp only [Option.filter] at h
    split at h
    · next hf => cases h; exact ⟨rfl, hf⟩
    · cases h

set_option maxHeartbeats 2000000 in
/-- Rewriting the subterm at a position into one with the same results keeps the results. -/
theorem rewriteAt_equiv (hO : O.Sound) (hA : Inox.FLocal.ALocal As) {r : List Fact → Expr → Option Expr}
    {q : List Fact → Expr → Expr → Bool} (hr : ∀ Fs t t', r Fs t = some t' → Equiv (A := As) O P Fs t t') :
    ∀ (Fs : List Fact) (p : List Nat) (e e' : Expr), rewriteAt r q Fs p e = some e' →
      Equiv (A := As) O P Fs e e'
  | Fs, [], e, e', h => hr Fs e e' (by simpa [rewriteAt] using h)
  | Fs, i :: p, e, e', h => by
    unfold rewriteAt at h
    split at h
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, feval_boolA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · next ps b c =>
      split at h
      · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact equiv_EqLam hO (rewriteAt_equiv hO hA (fun Fs t t' h => hr Fs t t' (filter_some h).1)
          _ _ _ _ hb)
      · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
        exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, feval_boolA, ih fuel env hF]
    · next a b =>
      obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      intro fuel env hF
      simp only [fevalA]
      cases hc : feval_boolA As noGraph O P fuel env a with
      | Ok x =>
        cases x
        · simp
        · simp only [dite_true, feval_boolA, ih fuel env
            (facts_append hF (by simpa [Fact.Holds] using eval_bool_ok.mp hc))]
      | _ => simp
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, feval_boolA, ih fuel env hF]
    · next c a b =>
      obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      intro fuel env hF
      simp only [fevalA]
      cases hc : feval_boolA As noGraph O P fuel env c with
      | Ok x =>
        cases x
        · simp
        · simp only [dite_true, ih fuel env
            (facts_append hF (by simpa [Fact.Holds] using eval_bool_ok.mp hc))]
      | _ => simp
    · next c a b =>
      obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      intro fuel env hF
      simp only [fevalA]
      cases hc : feval_boolA As noGraph O P fuel env c with
      | Ok x =>
        cases x
        · simp only [Bool.false_eq_true, dite_false,
            ih fuel env (facts_append hF (by simpa using holds_cond (b := false) hc))]
        · simp
      | _ => simp
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, feval_boolA, ih fuel env hF]
    · next q a =>
      obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      intro fuel env hF
      simp only [fevalA]
      cases hc : feval_boolA As noGraph O P fuel env q with
      | Ok x =>
        cases x
        · simp
        · simp only [dite_true, ih fuel env
            (facts_append hF (by simpa [Fact.Holds] using eval_bool_ok.mp hc))]
      | _ => simp
    · next x v b =>
      obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      intro fuel env hF
      simp only [fevalA]
      cases hvv : fevalA As noGraph O P fuel env v with
      | Ok vv => exact ih fuel _ (letFacts_hold hA hvv hF)
      | _ => rfl
    · next x v b =>
      split at h
      · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
        exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
      · cases h
    · next j es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have := equiv_And (post := post) (es.take j) Fs (rewriteAt_equiv hO hA hr _ _ _ _ ht)
        rwa [← hes] at this
      · cases h
    · next j es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have := equiv_Or (post := post) (es.take j) Fs (rewriteAt_equiv hO hA hr _ _ _ _ ht)
        rwa [← hes] at this
      · cases h
    · next j f tps es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
        intro fuel env hF
        conv => lhs; rw [hes]
        simp only [fevalA, equiv_list ih hF]
      · cases h
    · next j f tps es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
        intro fuel env hF
        conv => lhs; rw [hes]
        simp only [fevalA, equiv_list ih hF]
      · cases h
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · next j g es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
        intro fuel env hF
        conv => lhs; rw [hes]
        simp only [fevalA, equiv_list ih hF]
      · cases h
    · next j c tps es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
        intro fuel env hF
        conv => lhs; rw [hes]
        simp only [fevalA, equiv_list ih hF]
      · cases h
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := rewriteAt_equiv hO hA hr _ _ _ _ ht
      exact fun fuel env hF => by simp only [fevalA, ih fuel env hF]
    · cases h

set_option maxHeartbeats 2000000 in
/-- Rewriting the subterm at a position into one that refines it refines the expression. -/
theorem rewriteAt_refines (hO : O.Sound) (hA : Inox.FLocal.ALocal As) {r : List Fact → Expr → Option Expr}
    {q : List Fact → Expr → Expr → Bool} (hr : ∀ Fs t t', r Fs t = some t' → Refines (A := As) O P Fs t t')
    (hq : ∀ Fs t t', r Fs t = some t' → q Fs t t' = true → Equiv (A := As) O P Fs t t') :
    ∀ (Fs : List Fact) (p : List Nat) (e e' : Expr), rewriteAt r q Fs p e = some e' →
      Refines (A := As) O P Fs e e'
  | Fs, [], e, e', h => hr Fs e e' (by simpa [rewriteAt] using h)
  | Fs, i :: p, e, e', h => by
    unfold rewriteAt at h
    split at h
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Not (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Plus_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Plus_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Minus_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Minus_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Times_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Times_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Division_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Division_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Remainder_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Remainder_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Modulo_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Modulo_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_LessThan_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_LessThan_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_GreaterThan_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_GreaterThan_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_LessEquals_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_LessEquals_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_GreaterEquals_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_GreaterEquals_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · next ps b c =>
      split at h
      · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact refines_of_equiv (equiv_EqLam hO (rewriteAt_equiv hO hA
          (fun Fs t t' h => hq Fs t t' (filter_some h).1 (filter_some h).2) _ _ _ _ hb))
      · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        exact refines_Equals_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Equals_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Equals_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_UMinus (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_IsConstructor (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_ADTSelector (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Implies_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Implies_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_IfExpr_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_IfExpr_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_IfExpr_3 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Assume_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Assume_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Let_2 hA (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · next x v b =>
      split at h
      · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        exact refines_Let_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
      · cases h
    · next j es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have := refines_And (post := post) (es.take j) Fs (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
        rwa [← hes] at this
      · cases h
    · next j es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have := refines_Or (post := post) (es.take j) Fs (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
        rwa [← hes] at this
      · cases h
    · next j f tps es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have := refines_call (f := f) (tps := tps) (pre := es.take j) (post := post)
          (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
        rwa [← hes] at this
      · cases h
    · next j f tps es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have := refines_uninterpreted (f := f) (tps := tps) (pre := es.take j) (post := post)
          (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
        rwa [← hes] at this
      · cases h
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_callee (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · next j g es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have := refines_app (g := g) (pre := es.take j) (post := post)
          (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
        rwa [← hes] at this
      · cases h
    · next j c tps es =>
      split at h
      · next t post hd =>
        obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
        have hes : es = es.take j ++ t :: post := by rw [← hd, List.take_append_drop]
        have := refines_adt (c := c) (tps := tps) (pre := es.take j) (post := post)
          (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
        rwa [← hes] at this
      · cases h
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPEquals_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPEquals_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPLessThan_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPLessThan_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPGreaterThan_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPGreaterThan_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPLessEquals_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPLessEquals_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPGreaterEquals_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPGreaterEquals_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPMax_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPMax_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPMin_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPMin_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPUMinus_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPAbs_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPToReal_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPIsZero_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPIsInfinite_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPIsNaN_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPIsNegative_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPIsPositive_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPIsNormal_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPIsSubnormal_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPAdd_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPAdd_3 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPSub_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPSub_3 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPMul_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPMul_3 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPDiv_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPDiv_3 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPFMA_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPFMA_3 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPFMA_4 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPRound_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_Sqrt_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPCast_2 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refines_FPFromBinary_1 (rewriteAt_refines hO hA hr hq _ _ _ _ ht)
    · cases h

theorem refines_trans {Fs : List Fact} {a b c : Expr} (h1 : Refines (A := As) O P Fs a b)
    (h2 : Refines (A := As) O P Fs b c) : Refines (A := As) O P Fs a c :=
  fun fuel env v hF hv => h2 fuel env v hF (h1 fuel env v hF hv)

theorem refines_refl {Fs : List Fact} {a : Expr} : Refines (A := As) O P Fs a a :=
  fun _ _ _ _ hv => hv

end

section
variable {As : Asm} {O : Oracle} {P : Program}

/-- A let without its binding, where its body has the value of the binding for the variable,
`n` lets deep. -/
def unlet : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    match e with
    | .Let x v b =>
      match subst x v 1000 b with
      | some b' => unlet n b'
      | none => e
    | _ => e

theorem unlet_refines {Fs : List Fact} : ∀ n e, Refines (A := As) O P Fs e (unlet n e)
  | 0, e => refines_refl
  | n + 1, e => by
    unfold unlet
    split
    · next x v b =>
      split
      · next b' hb =>
        intro fuel env r hF hr
        refine unlet_refines n b' fuel env r hF ?_
        simp only [fevalA] at hr
        split at hr
        · next vv hv => rw [← subst_eval hv 1000 b b' hb]; exact hr
        · cases hr
        · cases hr
      · exact refines_refl
    · exact refines_refl

end

/-! ## The rules -/

/-- `select`: the selection of a field of a construction is the argument of the field, and the
selection of a component of a tuple that is constructed is the component. -/
def selectCheck (cs : List Constructor) (t t' : Expr) : Bool :=
  match t with
  | .ADTSelector (.ADT c _ args) sel =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ _ fields) => (pick fields args sel).any (exprEq 1000 · t')
    | _ => false
  | .TupleSelect (.Tuple args) i => (Inox.Lowered.nthE args i).any (exprEq 1000 · t')
  | _ => false

/-- The operands that an expression always evaluates. -/
def strictKids : Expr → List Expr
  | .Not a => [a]
  | .UMinus a => [a]
  | .IsConstructor a _ => [a]
  | .ADTSelector a _ => [a]
  | .Plus a b => [a, b]
  | .Minus a b => [a, b]
  | .Times a b => [a, b]
  | .Division a b => [a, b]
  | .Remainder a b => [a, b]
  | .Modulo a b => [a, b]
  | .LessThan a b => [a, b]
  | .GreaterThan a b => [a, b]
  | .LessEquals a b => [a, b]
  | .GreaterEquals a b => [a, b]
  | .Equals a b => [a, b]
  | .Implies a _ => [a]
  | .IfExpr c _ _ => [c]
  | .Assume p _ => [p]
  | .Let _ v _ => [v]
  | .And (a :: _) => [a]
  | .Or (a :: _) => [a]
  | .FunctionInvocation _ _ es => es
  | .UninterpretedCall _ _ es => es
  | .ADT _ _ es => es
  | _ => []

/-- Whether `e` always evaluates `a`, `n` deep. -/
def evaluated (a : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => exprEq 1000 a e || (strictKids e).any (evaluated a n)

/-- `bind`: binding a subterm that the term always evaluates, to a variable that it doesn't
mention. -/
def bindCheck (t t' : Expr) : Bool :=
  match t' with
  | .Let x a b => exprEq 1000 b t && evaluated a 1000 t && (subst x a 1000 t).any (exprEq 1000 · t)
  | _ => false

/-- `expand`: a variable is the value of its let. -/
def expandCheck (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Variable x => Fs.any fun
    | .binds y v => y == x && exprEq 1000 v t'
    | _ => false
  | _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem eval_list_ok {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {vs : List Value}, feval_listA As noGraph O P fuel env es = .Ok vs →
      ∀ k ∈ es, ∃ vk, fevalA As noGraph O P fuel env k = .Ok vk
  | [], _, _, k, hk => by simp at hk
  | a :: es, vs, h, k, hk => by
    rw [feval_listA] at h
    split at h
    · next va ha =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨va, ha⟩
        · exact eval_list_ok es hws k hk
      · cases h
      · cases h
    · cases h
    · cases h

theorem strictKids_eval {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hv : fevalA As noGraph O P fuel env e = .Ok v) :
    ∀ k ∈ strictKids e, ∃ vk, fevalA As noGraph O P fuel env k = .Ok vk := by
  intro k hk
  unfold strictKids at hk
  split at hk
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, eval_bool_ok.mp ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [fevalA] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb => rcases hk with rfl | rfl; exact ⟨_, ha⟩; exact ⟨_, hb⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, eval_bool_ok.mp ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, eval_bool_ok.mp ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, eval_bool_ok.mp ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    split at hv
    · exact ⟨_, ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    rw [feval_andA] at hv
    split at hv
    · exact ⟨_, eval_bool_ok.mp ‹_›⟩
    · cases hv
    · cases hv
  · simp only [List.mem_singleton] at hk; subst hk
    simp only [fevalA] at hv
    rw [feval_orA] at hv
    split at hv
    · exact ⟨_, eval_bool_ok.mp ‹_›⟩
    · cases hv
    · cases hv
  · simp only [fevalA] at hv
    split at hv
    · exact eval_list_ok _ ‹_› k hk
    · cases hv
    · cases hv
  · simp only [fevalA] at hv
    split at hv
    · exact eval_list_ok _ ‹_› k hk
    · cases hv
    · cases hv
  · simp only [fevalA] at hv
    split at hv
    · exact eval_list_ok _ ‹_› k hk
    · cases hv
    · cases hv
  · simp at hk

theorem evaluated_eval {fuel : Int} {env : Env} {a : Expr} :
    ∀ n e {v : Value}, evaluated a n e = true → fevalA As noGraph O P fuel env e = .Ok v →
      ∃ va, fevalA As noGraph O P fuel env a = .Ok va
  | 0, _, _, h, _ => by simp [evaluated] at h
  | n + 1, e, v, h, hv => by
    simp only [evaluated, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨k, hk, hka⟩
    · rw [exprEq_eq _ _ _ h]; exact ⟨v, hv⟩
    · obtain ⟨vk, hvk⟩ := strictKids_eval hv k hk
      exact evaluated_eval n k hka hvk

/-- The component at the position `i` of a tuple that evaluates is the value of the expression
at that position. -/
theorem nthE_eval {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {vs : List Value} {i : Int} {e : Expr} {v : Value},
      feval_listA As noGraph O P fuel env es = .Ok vs → Inox.Lowered.nthE es i = some e → nth vs i = .Ok v →
        fevalA As noGraph O P fuel env e = .Ok v
  | [], _, _, _, _, _, he, _ => by simp [Inox.Lowered.nthE] at he
  | a :: es, vs, i, e, v, hl, he, hn => by
    rw [feval_listA] at hl
    split at hl
    · next w hw =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [Inox.Lowered.nthE] at he
        rw [nth] at hn
        by_cases hi : i = 1
        · simp only [hi, ↓reduceIte, Option.some.injEq, ↓reduceDIte, Result.Ok.injEq] at he hn
          subst he; subst hn; exact hw
        · simp only [hi, ↓reduceIte, ↓reduceDIte] at he hn
          exact nthE_eval es hws he hn
      all_goals cases hl
    all_goals cases hl

theorem selectCheck_refines {cs : List Constructor} {Fs : List Fact} {t t' : Expr}
    (hP : ∃ fs ss is eqm ft, P = .Program fs cs ss is eqm ft) (h : selectCheck cs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  obtain ⟨fs, ss, is, eqm, ft, rfl⟩ := hP
  intro fuel env v _ hv
  unfold selectCheck at h
  split at h
  · next c tps args sel =>
    split at h
    · next d s fields hl =>
      obtain ⟨a, hp, he⟩ : ∃ a, pick fields args sel = some a ∧ exprEq 1000 a t' = true := by
        cases hp : pick fields args sel with
        | none => simp [hp] at h
        | some a => simp only [hp, Option.any_some] at h; exact ⟨a, rfl, h⟩
      rw [← exprEq_eq _ _ _ he]
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        rw [fevalA] at hw
        split at hw
        · next vs hvs =>
          obtain ⟨tps', rfl⟩ := fconstruct_ok hw
          simp only [hl] at hv
          exact Inox.Lowered.fpick_eval fields args vs sel hv hvs hp
        · cases hw
        · cases hw
      · cases hv
      · cases hv
    · cases h
  · next args i =>
    obtain ⟨a, hp, he⟩ : ∃ a, Inox.Lowered.nthE args i = some a ∧ exprEq 1000 a t' = true := by
      cases hp : Inox.Lowered.nthE args i with
      | none => simp [hp] at h
      | some a => simp only [hp, Option.any_some] at h; exact ⟨a, rfl, h⟩
    rw [← exprEq_eq _ _ _ he]
    rw [fevalA] at hv
    split at hv
    · next w hw =>
      split at hv
      · next vs =>
        rw [fevalA] at hw
        split at hw
        · next vs' hvs => cases hw; exact nthE_eval args hvs hp hv
        · cases hw
        · cases hw
      · cases hv
    · cases hv
    · cases hv
  · cases h

theorem bindCheck_refines {Fs : List Fact} {t t' : Expr} (h : bindCheck t t' = true) :
    Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold bindCheck at h
  split at h
  · next x a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hb, hev⟩, hs⟩ := h
    rw [exprEq_eq _ _ _ hb]
    obtain ⟨va, hva⟩ := evaluated_eval 1000 t hev hv
    obtain ⟨t0, ht0, he⟩ : ∃ t0, subst x a 1000 t = some t0 ∧ exprEq 1000 t0 t = true := by
      cases hs' : subst x a 1000 t with
      | none => simp [hs'] at hs
      | some t0 => simp only [hs', Option.any_some] at hs; exact ⟨t0, rfl, hs⟩
    simp only [fevalA, hva]
    rw [subst_eval hva 1000 t t0 ht0, exprEq_eq _ _ _ he, hv]
  · cases h

theorem expandCheck_refines {Fs : List Fact} {t t' : Expr} (h : expandCheck Fs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  intro fuel env v hF hv
  unfold expandCheck at h
  split at h
  · next x =>
    obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp h
    cases f with
    | holds _ => simp at hm
    | prim _ => simp at hm
    | typed _ _ => simp at hm
    | arg _ _ => simp at hm
    | outer _ => simp at hm
    | kinded _ _ => simp at hm
    | boolFn _ => simp at hm
    | noTys => simp at hm
    | tyArgs _ => simp at hm
    | self _ => simp at hm
    | refines _ _ => simp at hm
    | binds y w =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, he⟩ := hm
      obtain ⟨u, hu, hw⟩ := hF _ hf
      rw [← exprEq_eq _ _ _ he, hw]
      simp only [fevalA, hu] at hv
      rw [hv]
  · cases h

end

/-! ## Arithmetic -/

/-- `e` is the integer literal `i`. -/
def isInt : Expr → Int → Bool
  | .IntegerLiteral j, i => j == i
  | _, _ => false

/-- `e` is the literal `true`. -/
def isTrue : Expr → Bool
  | .BooleanLiteral b => b
  | _ => false

/-- The value of `e`, if it has one, is of a primitive type, under the facts `Fs`. -/
def primShaped (Fs : List Fact) : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ | .StringLiteral _ | .BVLiteral _ _ _ | .CharLiteral _
  | .FractionLiteral _ _ | .UnitLiteral | .Equals _ _ | .Plus _ _ | .Minus _ _ | .Times _ _ | .LessThan _ _
  | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _ | .Not _ => true
  | .Variable x => Fs.any fun
    | .prim y => y == x
    | _ => false
  | _ => false

/-- `arith`: a product with a factor `0` is `0`, a sum with an operand `0`, a difference with a
right operand `0` and a product with a factor `1` are their other operand, and an equality of an
expression of a primitive type with itself is `true`. -/
def arithCheck (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Times a b => (isInt t' 0 && (isInt a 0 || isInt b 0)) ||
      (isInt a 1 && exprEq 1000 b t') || (isInt b 1 && exprEq 1000 a t')
  | .Plus a b => (isInt a 0 && exprEq 1000 b t') || (isInt b 0 && exprEq 1000 a t')
  | .Minus a b => isInt b 0 && exprEq 1000 a t'
  | .Equals a b => isTrue t' && exprEq 1000 a b && primShaped Fs a
  | _ => false

theorem isInt_eq {e : Expr} {i : Int} (h : isInt e i = true) : e = .IntegerLiteral i := by
  unfold isInt at h
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

theorem isTrue_eq {e : Expr} (h : isTrue e = true) : e = .BooleanLiteral true := by
  unfold isTrue at h
  split at h
  · rw [h]
  · cases h

theorem value_eq_refl {O : Oracle} (hO : O.Sound) (P : Program) {v : Value}
    (h : primValue v = true) : O.value_eq P fuel v v = .Ok true := by
  rw [hO.value_eq]
  cases v <;> simp_all [primValue]

theorem real_prim {n d : Int} {v : Value} (h : real n d = .Ok v) : primValue v = true := by
  unfold real at h
  split at h
  · cases h
  · cases h; rfl

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem eval_plus_ok {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    (h : fevalA As noGraph O P fuel env (.Plus a b) = .Ok v) :
    ∃ x y, fevalA As noGraph O P fuel env a = .Ok x ∧ fevalA As noGraph O P fuel env b = .Ok y ∧ arith_plus x y = .Ok v := by
  rw [fevalA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy => exact ⟨x, y, hx, hy, h⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem eval_minus_ok {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    (h : fevalA As noGraph O P fuel env (.Minus a b) = .Ok v) :
    ∃ x y, fevalA As noGraph O P fuel env a = .Ok x ∧ fevalA As noGraph O P fuel env b = .Ok y ∧ arith_minus x y = .Ok v := by
  rw [fevalA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy => exact ⟨x, y, hx, hy, h⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem eval_times_ok {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    (h : fevalA As noGraph O P fuel env (.Times a b) = .Ok v) :
    ∃ x y, fevalA As noGraph O P fuel env a = .Ok x ∧ fevalA As noGraph O P fuel env b = .Ok y ∧ arith_times x y = .Ok v := by
  rw [fevalA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy => exact ⟨x, y, hx, hy, h⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem eval_equals_ok {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    (h : fevalA As noGraph O P fuel env (.Equals a b) = .Ok v) :
    ∃ x y s, fevalA As noGraph O P fuel env a = .Ok x ∧ fevalA As noGraph O P fuel env b = .Ok y ∧
      O.value_eq P fuel x y = .Ok s ∧ v = .BoolV s := by
  rw [fevalA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy =>
      split at h
      · next s hs => cases h; exact ⟨x, y, s, hx, hy, hs, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

theorem eval_int {fuel : Int} {env : Env} {i : Int} {v : Value}
    (h : fevalA As noGraph O P fuel env (.IntegerLiteral i) = .Ok v) : v = .IntV i := by
  rw [fevalA] at h; cases h; rfl

theorem arith_prim {x y v : Value} {f : Value → Value → Result Value}
    (hf : f = arith_plus ∨ f = arith_minus ∨ f = arith_times) (h : f x y = .Ok v) :
    primValue v = true := by
  rcases hf with rfl | rfl | rfl
  all_goals
    cases x <;> cases y <;> simp only [arith_plus, arith_minus, arith_times] at h <;>
      first
      | (cases h; rfl)
      | exact real_prim h
      | (split at h <;> cases h; rfl)
      | cases h

theorem primShaped_prim {Fs : List Fact} {fuel : Int} {env : Env} {a : Expr} {v : Value}
    (hs : primShaped Fs a = true) (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env)
    (hv : fevalA As noGraph O P fuel env a = .Ok v) : primValue v = true := by
  cases a
  case Variable x =>
    obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hs
    cases f with
    | prim y =>
      simp only [beq_iff_eq] at hm
      subst hm
      obtain ⟨w, hw, hp⟩ := hF _ hf
      rw [fevalA] at hv
      rw [hv] at hw; cases hw; exact hp
    | _ => simp at hm
  case Equals => obtain ⟨x, y, s, -, -, -, rfl⟩ := eval_equals_ok hv; rfl
  case Plus => obtain ⟨x, y, -, -, h⟩ := eval_plus_ok hv; exact arith_prim (.inl rfl) h
  case Minus => obtain ⟨x, y, -, -, h⟩ := eval_minus_ok hv; exact arith_prim (.inr (.inl rfl)) h
  case Times => obtain ⟨x, y, -, -, h⟩ := eval_times_ok hv; exact arith_prim (.inr (.inr rfl)) h
  case LessThan | GreaterThan | LessEquals | GreaterEquals =>
    rw [fevalA] at hv
    repeat' split at hv
    all_goals first | (cases hv; rfl) | cases hv
  case Not =>
    rw [fevalA] at hv
    repeat' split at hv
    all_goals first | (cases hv; rfl) | cases hv
  case FractionLiteral => rw [fevalA] at hv; exact real_prim hv
  all_goals first
    | (rw [fevalA] at hv; cases hv; rfl)
    | simp [primShaped] at hs

theorem arithCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : arithCheck Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v hF hv
  unfold arithCheck at h
  split at h
  · next a b =>
    obtain ⟨x, y, hx, hy, hxy⟩ := eval_times_ok hv
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨h0, h | h⟩ | ⟨h1, he⟩) | ⟨h1, he⟩
    · rw [isInt_eq h0]; rw [isInt_eq h] at hx; rw [eval_int hx] at hxy
      cases y <;> simp [arith_times] at hxy
      subst hxy; simp [fevalA]
    · rw [isInt_eq h0]; rw [isInt_eq h] at hy; rw [eval_int hy] at hxy
      cases x <;> simp [arith_times] at hxy
      · subst hxy; simp [fevalA]
    · rw [← exprEq_eq _ _ _ he, hy]; rw [isInt_eq h1] at hx; rw [eval_int hx] at hxy
      cases y <;> simp [arith_times] at hxy
      rw [← hxy]
    · rw [← exprEq_eq _ _ _ he, hx]; rw [isInt_eq h1] at hy; rw [eval_int hy] at hxy
      cases x <;> simp [arith_times] at hxy
      · rw [← hxy]
  · next a b =>
    obtain ⟨x, y, hx, hy, hxy⟩ := eval_plus_ok hv
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h0, he⟩ | ⟨h0, he⟩
    · rw [← exprEq_eq _ _ _ he, hy]; rw [isInt_eq h0] at hx; rw [eval_int hx] at hxy
      cases y <;> simp [arith_plus] at hxy
      rw [← hxy]
    · rw [← exprEq_eq _ _ _ he, hx]; rw [isInt_eq h0] at hy; rw [eval_int hy] at hxy
      cases x <;> simp [arith_plus] at hxy
      · rw [← hxy]
  · next a b =>
    obtain ⟨x, y, hx, hy, hxy⟩ := eval_minus_ok hv
    simp only [Bool.and_eq_true] at h
    obtain ⟨h0, he⟩ := h
    rw [← exprEq_eq _ _ _ he, hx]; rw [isInt_eq h0] at hy; rw [eval_int hy] at hxy
    cases x <;> simp [arith_minus] at hxy
    · rw [← hxy]
  · next a b =>
    obtain ⟨x, y, s, hx, hy, hs, rfl⟩ := eval_equals_ok hv
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ht, he⟩, hp⟩ := h
    rw [← exprEq_eq _ _ _ he, hx] at hy
    cases hy
    rw [value_eq_refl hO P (primShaped_prim hp hF hx)] at hs
    cases hs
    rw [isTrue_eq ht]; simp [fevalA]
  · cases h

end

/-! ## Ground terms -/

/-- The value of a result, if it has one. -/
def okOf : Result Value → Option Value
  | .Ok v => some v
  | _ => none

/-- The Boolean of a result, if it has one. -/
def okB : Result Bool → Option Bool
  | .Ok b => some b
  | _ => none

/-- The integer of a result, if it has one. -/
def okI : Result Int → Option Int
  | .Ok i => some i
  | _ => none

/-- Whether two values are equal, where the first is an integer or a Boolean, which the
semantics compares by their equality, and the second of the same kind. -/
def eqLit : Value → Value → Option Value
  | .IntV a, .IntV b => some (.BoolV (a == b))
  | .BoolV a, .BoolV b => some (.BoolV (a == b))
  | .StringV a, .StringV b => some (.BoolV (decide (a = b)))
  | .BVV s w x, .BVV s' w' x' => some (.BoolV (decide (s = s') && (decide (w = w') && decide (x = x'))))
  | _, _ => none

/-- The value of a ground term of literals, arithmetic, comparisons, conditionals and
concatenations of strings, which it has in every environment, `n` deep. -/
def geval : Nat → Expr → Option Value
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .IntegerLiteral i => some (.IntV i)
    | .BooleanLiteral b => some (.BoolV b)
    | .StringLiteral cs => some (.StringV cs)
    | .BVLiteral s w x => some (.BVV s w x)
    | .CharLiteral c => some (.CharV c)
    | .UnitLiteral => some .UnitV
    | .Plus a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (arith_plus x y)
    | .Minus a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (arith_minus x y)
    | .Times a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (arith_times x y)
    | .Division a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (arith_div x y)
    | .Remainder a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (arith_rem x y)
    | .Modulo a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (arith_mod x y)
    | .UMinus a => (geval n a).bind fun x => okOf (arith_neg x)
    | .StringConcat a b =>
      (geval n a).bind fun
        | .StringV x => (geval n b).bind fun
          | .StringV y => some (.StringV (append_chars x y))
          | _ => none
        | _ => none
    | .Not a => (geval n a).bind fun
      | .BoolV b => some (.BoolV !b)
      | _ => none
    | .Equals a b => (geval n a).bind fun x => (geval n b).bind fun y => eqLit x y
    | .LessThan a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => (okB (arith_lt x y)).map .BoolV
    | .GreaterThan a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => (okB (arith_lt y x)).map .BoolV
    | .LessEquals a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => (okB (arith_le x y)).map .BoolV
    | .GreaterEquals a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => (okB (arith_le y x)).map .BoolV
    | .IfExpr c a b => (geval n c).bind fun
      | .BoolV true => geval n a
      | .BoolV false => geval n b
      | _ => none
    | .FPLiteral e s x => some (.FPV e s (fp_canonical e s x))
    | .RoundNearestTiesToEven => some (.RoundingModeV .RNE)
    | .RoundNearestTiesToAway => some (.RoundingModeV .RNA)
    | .RoundTowardPositive => some (.RoundingModeV .RTP)
    | .RoundTowardNegative => some (.RoundingModeV .RTN)
    | .RoundTowardZero => some (.RoundingModeV .RTZ)
    | .FPEquals a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_rel .FPEqRel x y)
    | .FPLessThan a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_rel .FPLtRel x y)
    | .FPGreaterThan a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_rel .FPLtRel y x)
    | .FPLessEquals a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_rel .FPLeRel x y)
    | .FPGreaterEquals a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_rel .FPLeRel y x)
    | .FPIsZero a => (geval n a).bind fun x => okOf (fp_class .ZeroClass x)
    | .FPIsInfinite a => (geval n a).bind fun x => okOf (fp_class .InfiniteClass x)
    | .FPIsNaN a => (geval n a).bind fun x => okOf (fp_class .NaNClass x)
    | .FPIsNegative a => (geval n a).bind fun x => okOf (fp_class .NegativeClass x)
    | .FPIsPositive a => (geval n a).bind fun x => okOf (fp_class .PositiveClass x)
    | .FPIsNormal a => (geval n a).bind fun x => okOf (fp_class .NormalClass x)
    | .FPIsSubnormal a => (geval n a).bind fun x => okOf (fp_class .SubnormalClass x)
    | .FPAdd rm a b => (geval n rm).bind fun
      | .RoundingModeV m =>
        (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_binary .FPAddOp m x y)
      | _ => none
    | .FPSub rm a b => (geval n rm).bind fun
      | .RoundingModeV m =>
        (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_binary .FPSubOp m x y)
      | _ => none
    | .FPMul rm a b => (geval n rm).bind fun
      | .RoundingModeV m =>
        (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_binary .FPMulOp m x y)
      | _ => none
    | .FPDiv rm a b => (geval n rm).bind fun
      | .RoundingModeV m =>
        (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_binary .FPDivOp m x y)
      | _ => none
    | .FPMax a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_binary .FPMaxOp .RNE x y)
    | .FPMin a b =>
      (geval n a).bind fun x => (geval n b).bind fun y => okOf (fp_binary .FPMinOp .RNE x y)
    | .FPUMinus a => (geval n a).bind fun
      | .FPV e s x => some (.FPV e s (fp_neg e s x))
      | _ => none
    | .FPAbs a => (geval n a).bind fun
      | .FPV e s x => some (.FPV e s (fp_abs e s x))
      | _ => none
    | .FPRound rm a => (geval n rm).bind fun
      | .RoundingModeV m => (geval n a).bind fun
        | .FPV e s x => some (.FPV e s (fp_round_integral m e s x))
        | _ => none
      | _ => none
    | .Sqrt rm a => (geval n rm).bind fun
      | .RoundingModeV m => (geval n a).bind fun
        | .FPV e s x => some (.FPV e s (fp_sqrt m e s x))
        | _ => none
      | _ => none
    | .FPCast e s rm a => (geval n rm).bind fun
      | .RoundingModeV m => (geval n a).bind fun x => (okI (fp_cast m e s x)).map (.FPV e s)
      | _ => none
    | .FPFromBinary e s a => (geval n a).bind fun
      | .BVV _ w x => if w = e + s then some (.FPV e s (fp_canonical e s x)) else none
      | _ => none
    | .FPFMA rm a b c => (geval n rm).bind fun
      | .RoundingModeV m => (geval n a).bind fun x => (geval n b).bind fun y =>
        (geval n c).bind fun z =>
          match x, y, z with
          | .FPV e s x, .FPV e2 s2 y, .FPV e3 s3 z =>
            if (e = e2 ∧ s = s2) ∧ (e = e3 ∧ s = s3) then some (.FPV e s (fp_fma m e s x y z))
            else none
          | _, _, _ => none
      | _ => none
    | .FPToReal a => (geval n a).bind fun
      | .FPV e s x =>
        if fp_nan e s x = true ∨ fp_inf e s x = true then none
        else match fp_rat e s x with
          | .Rat p d => okOf (real p d)
      | _ => none
    | .FractionLiteral p d => okOf (real p d)
    | .FPToBV w sg rm a => (geval n rm).bind fun
      | .RoundingModeV m => (geval n a).bind fun
        | .FPV e s x =>
          let lo := if _h : sg = true then (0 : Int) - pow2 (w - 1) else 0
          let hi := if _h : sg = true then pow2 (w - 1) - 1 else pow2 w - 1
          some (bv sg w (fp_to_int m e s x lo hi))
        | _ => none
      | _ => none
    | .BVNot a => (geval n a).bind fun
      | .BVV s w x => some (.BVV s w ((pow2 w - 1) - x))
      | _ => none
    | .BVAnd a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (bv_binary .AndOp x y)
    | .BVOr a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (bv_binary .OrOp x y)
    | .BVXor a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (bv_binary .XorOp x y)
    | .BVShiftLeft a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (bv_binary .ShiftLeftOp x y)
    | .BVAShiftRight a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (bv_binary .AShiftRightOp x y)
    | .BVLShiftRight a b => (geval n a).bind fun x => (geval n b).bind fun y => okOf (bv_binary .LShiftRightOp x y)
    | .BVNarrowingCast a w => (geval n a).bind fun x => okOf (bv_cast x w)
    | .BVWideningCast a w => (geval n a).bind fun x => okOf (bv_cast x w)
    | _ => none

/-- Two values of literals that are the same. -/
def litEq : Value → Value → Bool
  | .IntV a, .IntV b => a == b
  | .BoolV a, .BoolV b => a == b
  | .StringV a, .StringV b => a == b
  | .BVV s w x, .BVV s' w' x' => s == s' && w == w' && x == x'
  | .FPV e s x, .FPV e' s' x' => e == e' && s == s' && x == x'
  | .RealV a b, .RealV a' b' => a == a' && b == b'
  | .CharV a, .CharV b => a == b
  | .UnitV, .UnitV => true
  | _, _ => false

/-- `evaluate`: a ground term is its value. -/
def evaluateCheck (t t' : Expr) : Bool :=
  match geval 100 t, geval 100 t' with
  | some v, some w => litEq v w
  | _, _ => false

theorem okOf_eq {r : Result Value} {v : Value} (h : okOf r = some v) : r = .Ok v := by
  unfold okOf at h; split at h <;> cases h; rfl

theorem litEq_eq {v w : Value} (h : litEq v w = true) : v = w := by
  unfold litEq at h
  split at h <;> simp_all

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem geval_not {n : Nat} {a : Expr} {b : Bool} (h : geval n a = some (.BoolV b)) :
    geval (n + 1) (.Not a) = some (.BoolV !b) := by
  simp [geval, h]

theorem okB_eq {r : Result Bool} {b : Bool} (h : okB r = some b) : r = .Ok b := by
  unfold okB at h; split at h <;> cases h; rfl

theorem okI_eq {r : Result Int} {i : Int} (h : okI r = some i) : r = .Ok i := by
  unfold okI at h; split at h <;> cases h; rfl

theorem geval_eval (hO : O.Sound) {fuel : Int} {env : Env} :
    ∀ n e {v : Value}, geval n e = some v → fevalA As noGraph O P fuel env e = .Ok v
  | 0, _, _, h => by simp [geval] at h
  | n + 1, e, v, h => by
    have ih := @geval_eval hO fuel env n
    unfold geval at h
    split at h
    all_goals try (cases h; rw [fevalA])
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · next a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · next cs =>
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · next ds =>
          cases h
          rw [fevalA]
          simp only [feval_stringA, ih _ hx, ih _ hy]
        · cases h
      · cases h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        rw [fevalA]
        simp [feval_boolA, ih _ hx]
      · cases h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]
      cases x <;> cases y <;> simp [eqLit] at h <;> subst h <;> simp [hO.value_eq] <;> rfl
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [okB_eq hb]
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [okB_eq hb]
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [okB_eq hb]
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [okB_eq hb]
    · next c a b =>
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rw [fevalA]; simp [feval_boolA, ih _ hx, ih _ h]
      · rw [fevalA]; simp [feval_boolA, ih _ hx, ih _ h]
      · cases h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
          simpa only [Option.bind_eq_some_iff] using h
        rw [fevalA]; simp only [feval_rmA, ih _ hr, ih _ hx, ih _ hy]; exact okOf_eq h
      · cases h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
          simpa only [Option.bind_eq_some_iff] using h
        rw [fevalA]; simp only [feval_rmA, ih _ hr, ih _ hx, ih _ hy]; exact okOf_eq h
      · cases h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
          simpa only [Option.bind_eq_some_iff] using h
        rw [fevalA]; simp only [feval_rmA, ih _ hr, ih _ hx, ih _ hy]; exact okOf_eq h
      · cases h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
          simpa only [Option.bind_eq_some_iff] using h
        rw [fevalA]; simp only [feval_rmA, ih _ hr, ih _ hx, ih _ hy]; exact okOf_eq h
      · cases h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h; rw [fevalA]; simp only [ih _ hx]
      · cases h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h; rw [fevalA]; simp only [ih _ hx]
      · cases h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h; rw [fevalA]; simp only [feval_rmA, ih _ hr, ih _ hx]
        · cases h
      · cases h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h; rw [fevalA]; simp only [feval_rmA, ih _ hr, ih _ hx]
        · cases h
      · cases h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [fevalA]; simp only [feval_rmA, ih _ hr, ih _ hx, okI_eq hi]
      · cases h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split at h
        · next hw => cases h; rw [fevalA]; simp only [ih _ hx, hw, dite_true]
        · cases h
      · cases h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · split at h
          · next hc =>
            cases h
            obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hc
            rw [fevalA]
            simp only [feval_rmA, ih _ hr, ih _ hx, ih _ hy, ih _ hz, and_self, dite_true]
          · cases h
        · cases h
      · cases h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · split at h
        · cases h
        · next hn =>
          rw [fevalA]; simp only [ih _ hx, hn, dite_false]
          revert h; generalize fp_rat _ _ _ = q; cases q; exact okOf_eq
      · cases h
    · rw [fevalA]; exact okOf_eq h
    · obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h; rw [fevalA]; simp only [feval_rmA, ih _ hr, ih _ hx]
        · cases h
      · cases h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h; rw [fevalA]; simp only [ih _ hx]
      · cases h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, y, hy, h⟩ : ∃ x, geval n _ = some x ∧ ∃ y, geval n _ = some y ∧ _ := by
        simpa only [Option.bind_eq_some_iff] using h
      rw [fevalA, ih _ hx, ih _ hy]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fevalA, ih _ hx]; exact okOf_eq h
    · cases h

theorem evaluateCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : evaluateCheck t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold evaluateCheck at h
  split at h
  · next v0 w h1 h2 =>
    rw [geval_eval hO _ _ h1] at hv
    cases hv
    rw [geval_eval hO _ _ h2, litEq_eq h]
  · cases h

end

/-! ## Lambdas that differ at a witness -/

/-- The integer literals of `e`, `n` deep. -/
def intLits : Nat → Expr → List Int
  | 0, _ => []
  | _ + 1, .IntegerLiteral i => [i]
  | n + 1, e => match Inox.Lowered.kids e with
    | some (_, es) => es.flatMap (intLits n)
    | none => []

/-- Two values that the semantics compares as different: integers or Booleans. -/
def distinctLits : Value → Value → Bool
  | .IntV a, .IntV b => a != b
  | .BoolV a, .BoolV b => a != b
  | _, _ => false

/-- The body `b` of a lambda of the parameter `x` is the ground value `v` at the integer `i`. -/
def bodyAt (x : Id) (b : Expr) (i : Int) : Option Value :=
  (subst x (.IntegerLiteral i) 100 b).bind (geval 100)

/-- `evaluate`: two lambdas of a parameter of the integers are different where their bodies
are different values at an integer, which is looked for around the literals of the bodies. -/
def lamNeCheck (t t' : Expr) : Bool :=
  match t, t' with
  | .Equals (.Lambda [.Param x .IntegerType] b) (.Lambda [.Param y .IntegerType] b'),
      .BooleanLiteral false =>
    ((0 :: intLits 100 b ++ intLits 100 b').flatMap fun i => [i - 1, i, i + 1]).any fun i =>
      match bodyAt x b i, bodyAt y b' i with
      | some v, some w => distinctLits v w
      | _, _ => false
  | _, _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem lamNeCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : lamNeCheck t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold lamNeCheck at h
  split at h
  · simp [fevalA, value_eq_closure hO] at hv
  · cases h

end

/-! ## Lambdas that are the same up to the names of their parameters -/

/-- `evaluate`: two lambdas of a parameter of the integers or the Booleans whose bodies are the
same up to the name of the parameter, of a primitive value, are equal. -/
def alphaCheck (t t' : Expr) : Bool :=
  match t, t' with
  | .Equals (.Lambda [.Param x T] b) (.Lambda [.Param y T'] b'), .BooleanLiteral true =>
    (match T with
      | .IntegerType | .BooleanType => true
      | _ => false) && Inox.Lowered.tyEq 100 T T' && primShaped [.prim x] b &&
      (subst x (.Variable y) 100 b).any (exprEq 1000 · b') &&
      (subst y (.Variable x) 100 b).any (exprEq 1000 · b)
  | _, _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem alphaCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : alphaCheck t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold alphaCheck at h
  split at h
  · simp [fevalA, value_eq_closure hO] at hv
  · cases h

end

/-! ## Quantifiers over variables that the body doesn't mention -/

/-- Parameters of the types `Ts`. -/
def witParams : List Ty → List Param
  | [] => []
  | T :: Ts => .Param "w" T :: witParams Ts

/-- An expression whose value is of the type `T`: an `inert_expr` literal. -/
def baseWitness : Ty → Option Expr
  | .IntegerType => some (.IntegerLiteral 0)
  | .BooleanType => some (.BooleanLiteral true)
  | .UnitType => some .UnitLiteral
  | _ => none

/-- An expression whose value is of the type `T`: a literal, an empty set or bag, or a constant
function returning a `baseWitness` type. -/
def witness : Ty → Option Expr
  | .FunctionType Ts U => (baseWitness U).map (.Lambda (witParams Ts))
  | .PropType => some (.BooleanLiteral true)
  | .CharType => some (.CharLiteral 0)
  | .StringType => some (.StringLiteral [])
  | .RoundingModeType => some .RoundNearestTiesToEven
  | .RealType => some (.FractionLiteral 0 1)
  | .BVType s w => some (.BVLiteral s w 0)
  | .FPType e s => some (.FPLiteral e s 0)
  | .SetType u => some (.FiniteSet [] u)
  | .BagType u => some (.FiniteBag [] u)
  | T => baseWitness T

/-- The types of the parameters have values. -/
def inhabited : List Param → Bool
  | [] => true
  | .Param _ T :: ps => (witness T).isSome && inhabited ps

/-- `unused`: a quantifier, universal or existential, of a ground Boolean body, is the body, over
parameters whose types have values, or where the body is the value that the quantifier has over
no values (`true` for a universal one, `false` for an existential one). An existential quantifier
is the negation of the universal quantifier of the negation of its body. -/
def unusedCheck (t t' : Expr) : Bool :=
  match t with
  | .Forall ps b =>
    exprEq 1000 b t' &&
      match geval 1000 b with
      | some (.BoolV x) => inhabited ps || x
      | _ => false
  | .PropNot (.Forall ps (.Not b)) =>
    exprEq 1000 b t' &&
      match geval 1000 b with
      | some (.BoolV x) => inhabited ps || !x
      | _ => false
  | _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem param_types_wit : ∀ Ts : List Ty, param_types (witParams Ts) = Ts
  | [] => by simp [witParams, param_types]
  | T :: Ts => by simp [witParams, param_types, param_types_wit Ts]

theorem have_types_length (hO : O.Sound) {env : Env} {vs : List Value} {Ts : List Ty}
    (h : O.have_types P env vs Ts = true) : vs.length = Ts.length :=
  Inox.Typing.have_types_length hO vs Ts h

theorem params_length (hO : O.Sound) {env : Env} {vs : List Value} {ps : List Param}
    (h : O.params_have_types P env vs ps = true) : vs.length = ps.length :=
  Inox.Typing.params_have_types_length hO vs ps h

theorem bind_of_length : ∀ (ids : List Id) (vs : List Value), vs.length = ids.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | x :: ids, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_of_length ids vs (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hbs]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem param_ids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length ps]

theorem witParams_length : ∀ Ts : List Ty, (witParams Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => by simp [witParams, witParams_length Ts]

private theorem pow2_pos_aux' : ∀ (k : Nat) (n : Int), n.toNat = k → 0 < pow2 n
  | 0, n, h => by unfold pow2; simp [show n ≤ 0 by omega]
  | k + 1, n, h => by
    have := pow2_pos_aux' k (n - 1) (by omega)
    unfold pow2
    simp [show ¬n ≤ 0 by omega]
    omega

private theorem pow2_pos_aux (n : Int) : 0 < pow2 n := pow2_pos_aux' _ n rfl

theorem baseWitness_typed (hO : O.Sound) {T : Ty} {w : Expr} (h : baseWitness T = some w)
    (fuel : Int) (env : Env) :
    ∃ v, fevalA As noGraph O P fuel env w = .Ok v ∧ ∀ env', O.Det (.has_type P env' v T) true := by
  have _ := hO
  unfold baseWitness at h
  split at h
  · cases h; exact ⟨.IntV 0, by simp only [fevalA], fun env' => Oracle.Det.leaf fun _ _ => rfl⟩
  · cases h; exact ⟨.BoolV true, by simp only [fevalA], fun env' => Oracle.Det.leaf fun _ _ => rfl⟩
  · cases h; exact ⟨.UnitV, by simp only [fevalA], fun env' => Oracle.Det.leaf fun _ _ => rfl⟩
  · cases h

theorem baseWitness_eval_with {T : Ty} {w : Expr} (h : baseWitness T = some w)
    (qa : Question → Bool) (fuel : Int) (env : Env) :
    eval_with O qa P true fuel env w = eval O P true fuel env w := by
  unfold baseWitness at h
  split at h <;> cases h <;> simp only [eval_with, eval]

theorem baseWitness_typed' (hO : O.Sound) {T : Ty} {w : Expr} (h : baseWitness T = some w)
    (fuel : Int) (env : Env) :
    ∃ v, eval O P true fuel env w = .Ok v ∧ ∀ Q env', O.Det (.has_type Q env' v T) true := by
  have _ := hO
  unfold baseWitness at h
  split at h
  · cases h; exact ⟨.IntV 0, by simp only [eval], fun _ env' => Oracle.Det.leaf fun _ _ => rfl⟩
  · cases h; exact ⟨.BoolV true, by simp only [eval], fun _ env' => Oracle.Det.leaf fun _ _ => rfl⟩
  · cases h; exact ⟨.UnitV, by simp only [eval], fun _ env' => Oracle.Det.leaf fun _ _ => rfl⟩
  · cases h

open Classical in
/-- A witness has a value of its type, where the type parameters stand for what they do where it
is evaluated. -/
theorem witness_typed (hO : O.Sound) {T : Ty} {w : Expr} (h : witness T = some w)
    (tys : List TypeBinding) :
    ∃ v, ∀ env', env_types env' = tys → O.Det (.has_type P env' v T) true := by
  unfold witness at h
  split at h
  · next Ts U =>
    obtain ⟨wu, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    let Ts' := erase_all (O.resolve_all tys Ts)
    have hlen : Ts'.length = Ts.length := by
      have h1 : ∀ ts : List Ty, (erase_all ts).length = ts.length := fun ts => by
        induction ts with
        | nil => rfl
        | cons _ ts ih => simp [erase_all, ih]
      have h2 : ∀ ts : List Ty, (O.resolve_all tys ts).length = ts.length := fun ts => by
        induction ts with
        | nil => rw [hO.resolve_all]
        | cons _ ts ih => rw [hO.resolve_all]; simp [ih]
      simp only [Ts', h1, h2]
    refine ⟨.ClosureV (witParams Ts') wu (.Env [] []), fun env' henv => ?_⟩
    have hft : O.Det (.function_terminates P env' (.ClosureV (witParams Ts') wu (.Env [] [])) Ts) true :=
      Inox.Typing.function_terminates_of_body_det ((witParams_length Ts').trans hlen) fun qa env'' =>
        have h0 := baseWitness_typed' (P := P) hO hu 0 env''
        ⟨0, Int.le_refl 0, h0.choose, (baseWitness_eval_with hu qa 0 env'').trans h0.choose_spec.1⟩
    have hpl : erase U = U := by
      cases U <;> simp [baseWitness] at hu <;> first | rfl
    have hfh : O.Det (.function_has_type P env' (.ClosureV (witParams Ts') wu (.Env [] [])) Ts U) true := by
      apply Oracle.Det.step; intro qa hqa
      simp only [Oracle.rhsWith]
      refine decide_eq_true (fun vs fuel' r => ?_)
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases ha : apply_with O qa P true fuel' (.ClosureV (witParams Ts') wu (.Env [] [])) vs = .Ok r
      · right
        simp only [apply_with, baseWitness_eval_with hu] at ha
        split at ha
        · cases ha
        · split at ha
          · next bs hbs =>
            obtain ⟨r', hr, hrt⟩ :=
              baseWitness_typed' (P := P) hO hu (fuel' - 1) (Env.Env [] (append_env bs []))
            rw [hr] at ha
            cases ha
            have hg : erase (O.resolve (env_types env') U) = U := by
              cases U <;> simp [baseWitness] at hu <;> rw [hO.resolve] <;> rfl
            rw [hg]
            have hq := hqa _ _ (hrt P env')
            have hq0 := hqa _ _ (hrt P (.Env [] (env_vars env')))
            exact ⟨.inr hq0, .inr hq⟩
          · cases ha
          · cases ha
      · left; exact ha
    apply Oracle.Det.step; intro qa hqa
    have hP : erase_all (O.resolve_all (env_types (Env.Env [] [])) (param_types (witParams Ts'))) =
        erase_all (O.resolve_all tys Ts) := by
      simp only [env_types, param_types_wit, Inox.Bridge.resolve_all_empty hO, Ts',
        Inox.Semantics.erase_all_erase_all]
    have hadm0 : admissible O P (O.lambdas P) (O.resolve tys (.FunctionType Ts U))
        (.ClosureV (witParams Ts') wu (.Env [] [])) = true := by
      unfold admissible
      refine decide_eq_true ⟨.ClosureV (witParams Ts') wu (.Env [] []), [], ?_⟩
      rw [Inox.Equivalent.eqv_refl, Bool.true_and]
      have hwt : ∀ sub ctx, type_of P [] sub ctx wu = some U := by
        intro sub ctx; cases U <;> simp [baseWitness] at hu <;> subst hu <;> (unfold type_of; rfl)
      have hpu : ∀ ss, pure_expr ss wu = true := by
        intro ss; cases U <;> simp [baseWitness] at hu <;> subst hu <;> rfl
      have hU : O.resolve tys U = U := by
        rw [hO.resolve]; cases U <;> simp [baseWitness] at hu <;> rfl
      rw [hO.resolve]
      have hrd : ∀ ss, reads_declared ss (witParams Ts') wu = true := fun ss =>
        reads_declared_of_closed (fun x => by
          cases U <;> simp [baseWitness] at hu <;> subst hu <;> rfl) _
      simp only [instances_ok, erase, value_checks, no_type_bindings, param_types_wit, hpu, hrd, hU, hpl, Bool.true_and,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rw [erase_subst_resolve_all hO [] Ts', Inox.Bridge.resolve_all_empty hO]
      exact ⟨by simp only [Ts', Inox.Semantics.erase_all_erase_all],
        .inl ⟨[], by simp [ctx_bound, ctx_covers, captured_typed, declared_params, hwt, is_type]⟩⟩
    have hadm : admitted O P (O.resolve tys (.FunctionType Ts U))
        (.ClosureV (witParams Ts') wu (.Env [] [])) = true :=
      admitted_of_inert hadm0 (by cases U <;> simp [baseWitness] at hu <;> subst hu <;> rfl)
    have hcg := hqa _ _ (Inox.Typing.congruent_of_inert_det hO (P := P) (ps := witParams Ts') (body := wu)
      (cenv := .Env [] [])
      (by cases U <;> simp [baseWitness] at hu <;> subst hu <;> rfl))
    simp only [Oracle.rhsWith, henv, hP, decide_true, Bool.true_and,
      hqa _ _ hfh, hqa _ _ hft, hcg, hadm]
  · exact ⟨.BoolV true, fun _ _ => Oracle.Det.leaf fun _ _ => rfl⟩
  · exact ⟨.CharV 0, fun _ _ => Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type]⟩
  · exact ⟨.StringV [], fun _ _ => Oracle.Det.leaf fun _ _ => rfl⟩
  · exact ⟨.RoundingModeV .RNE, fun _ _ => Oracle.Det.leaf fun _ _ => rfl⟩
  · refine ⟨.RealV 0 1, fun _ _ => Oracle.Det.leaf fun _ _ => ?_⟩
    have ha : abs (0 : Int) = 0 := by decide
    have hg1 : gcd (1 : Int) 0 = 1 := by unfold gcd; simp
    have hg : gcd (0 : Int) 1 = 1 := by unfold gcd; simp [hg1]
    simp [Oracle.rhsWith, prim_has_type, ha, hg]
  · next s ws =>
    exact ⟨.BVV s ws 0, fun _ _ => Oracle.Det.leaf fun _ _ => by
      simp [Oracle.rhsWith, prim_has_type, pow2_pos_aux]⟩
  · next e s =>
    exact ⟨.FPV e s 0, fun _ _ => Oracle.Det.leaf fun _ _ => by
      simp [Oracle.rhsWith, prim_has_type, fp_canonical, fp_nan, fp_frac, pow2_pos_aux]⟩
  · next u =>
    refine ⟨.SetV (O.resolve tys u) [], fun env' henv => Oracle.Det.step fun qa hqa => ?_⟩
    have h0 : O.Det (.all_have_type P env' [] u) true := Oracle.Det.leaf fun _ _ => rfl
    have hdis : ∃ fuel : Int, decide (distinct_values O P fuel [] = .Ok true) = true :=
      ⟨0, by simp [distinct_values]⟩
    simp only [Oracle.rhsWith, henv, hqa _ _ h0, decide_eq_true hdis, decide_true, Bool.and_self]
  · next u =>
    refine ⟨.BagV (O.resolve tys u) [], fun env' henv => Oracle.Det.step fun qa hqa => ?_⟩
    have h0 : O.Det (.bag_has_type P env' [] u) true := Oracle.Det.leaf fun _ _ => rfl
    have hdis : ∃ fuel : Int,
        decide (distinct_values O P fuel (bag_elems []) = .Ok true) = true :=
      ⟨0, by simp [bag_elems, distinct_values]⟩
    simp only [Oracle.rhsWith, henv, hqa _ _ h0, decide_eq_true hdis, decide_true, Bool.and_self]
  · obtain ⟨v, _, ht⟩ := baseWitness_typed (As := asmC noGraph O P) (P := P) hO h 0 (.Env tys [])
    exact ⟨v, fun env' _ => ht env'⟩

/-- Parameters whose types have values have values of their types. -/
theorem inhabited_vals_det (hO : O.Sound) : ∀ (ps : List Param), inhabited ps = true →
    ∀ env, ∃ vs, O.Det (.params_have_types P env vs ps) true
  | [], _, env => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | .Param x T :: ps, h, env => by
    simp only [inhabited, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨w, hw⟩, hps⟩ := h
    obtain ⟨v, hv⟩ := witness_typed (P := P) hO hw (env_types env)
    obtain ⟨vs, hvs⟩ := inhabited_vals_det hO ps hps (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ (hv env rfl), hqa _ _ hvs, Bool.and_self]⟩

theorem inhabited_vals (hO : O.Sound) (ps : List Param) (h : inhabited ps = true) (env : Env) :
    ∃ vs, O.params_have_types P env vs ps = true :=
  let ⟨vs, hvs⟩ := inhabited_vals_det (P := P) hO ps h env; ⟨vs, hO.det hvs⟩

end

/-! ## Values of datatypes -/

/-- The variable `x` has a value of a type, under the facts `Fs`. -/
def typedVar (Fs : List Fact) (x : Id) : Bool :=
  Fs.any fun
    | .typed y _ => y == x
    | _ => false

mutual
/-- The type has no types of function values, and its datatypes are of `W`: its values are compared by
`value_eq` without comparing closures. -/
def noFnTy (W : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ | .TypeParameter _ => true
  | .ADTType s args => W.contains s && noFnTys W args
  | .RefinementType _ T _ => noFnTy W T
  | .TupleType Ts => noFnTys W Ts
  | _ => false
/-- `noFnTy` of each type. -/
def noFnTys (W : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => noFnTy W T && noFnTys W Ts
end

/-- The fields of the constructors of `W` have no types of function values, nor datatypes that aren't of
`W`. -/
def ctorsNoFn (W : List Id) (cs : List Constructor) : Bool :=
  cs.all fun | .Constructor _ s fs => !W.contains s || fs.all fun | .Param _ T => noFnTy W T

/-- No datatype of `W` has an equality of its own. -/
def noEqOf (W : List Id) (ss : List ADTSort) : Bool :=
  ss.all fun | .Sort s _ _ eq => !W.contains s || eq.isNone

/-- The datatypes of `S` that `ctorsNoFn` and `noEqOf` hold of, after `n` rounds of leaving out others. -/
def plainSortsOf (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter fun s => (ss.all fun | .Sort t _ _ eq => t != s || eq.isNone) &&
      cs.all fun | .Constructor _ t fs => t != s || fs.all fun | .Param _ T => noFnTy S T
    if S'.length == S.length then S else plainSortsOf cs ss n S'

/-- The datatypes whose values the semantics compares by their fields. -/
def plainSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  plainSortsOf cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)

/-- `x` has a type without types of function values in the facts. -/
def typedVarNF (W : List Id) (Fs : List Fact) (x : Id) : Bool :=
  Fs.any fun
    | .typed y T => y == x && noFnTy W T
    | _ => false

theorem noFn_lookup_zip {W : List Id} : ∀ {xs : List Id} {Ts : List Ty} {a : Id} {U : Ty},
    noFnTys W Ts = true → (xs.zip Ts).lookup a = some U → noFnTy W U = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, T :: Ts, a, U, hT, h => by
    simp only [noFnTys, Bool.and_eq_true] at hT
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact hT.1
    · exact noFn_lookup_zip hT.2 h

theorem noFnTys_params {W : List Id} : ∀ {Ts : List Ty}, noFnTys W Ts = true →
    (Ts.map (Param.Param "")).all (fun | .Param _ T => noFnTy W T) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [noFnTys, Bool.and_eq_true] at h
    simp only [List.map_cons, List.all_cons, h.1, noFnTys_params h.2, Bool.and_self]

mutual
theorem noFn_substTy {W : List Id} {σ : List (Id × Ty)} (hσ : ∀ a U, σ.lookup a = some U → noFnTy W U = true) :
    ∀ T : Ty, noFnTy W T = true → noFnTy W (substTy σ T) = true
  | .TypeParameter a, _ => by
    simp only [substTy]
    cases h : σ.lookup a with
    | none => rfl
    | some U => exact hσ a U h
  | .ADTType s args, h => by
    simp only [substTy, noFnTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noFn_substTys hσ args h.2⟩
  | .TupleType Ts, h => by
    simp only [substTy, noFnTy] at h ⊢
    exact noFn_substTys hσ Ts h
  | .RefinementType _ T _, h => by
    simp only [substTy, noFnTy] at h ⊢
    exact noFn_substTy hσ T h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .PropType, h => by
    simpa only [substTy] using h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PiType _ _, h | .SigmaType _ _, h => by
    simp [noFnTy] at h
theorem noFn_substTys {W : List Id} {σ : List (Id × Ty)} (hσ : ∀ a U, σ.lookup a = some U → noFnTy W U = true) :
    ∀ Ts : List Ty, noFnTys W Ts = true → noFnTys W (substTys σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [noFnTys, Bool.and_eq_true, substTys] at h ⊢
    exact ⟨noFn_substTy hσ T h.1, noFn_substTys hσ Ts h.2⟩
end

/-- No datatype of `ss` has an equality of its own. -/
def noEq (ss : List ADTSort) : Bool :=
  ss.all fun | .Sort _ _ _ eq => eq.isNone

/-- The datatype `s` of `ss` has no invariant. -/
def noInvOf (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ [] none _) => true
  | _ => false

/-- The name of a field. -/
def fieldName : Param → Id
  | .Param f _ => f

/-- `e` selects the field `p` of the variable `x`. -/
def isSel (x : Id) (p : Param) (e : Expr) : Bool :=
  match e with
  | .ADTSelector (.Variable y) f => y == x && f == fieldName p
  | _ => false

/-- `eta`: the construction of the fields of a variable of a datatype, in their order, is the
variable, where the first field is of no other constructor. -/
def etaCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) :
    Bool :=
  match t, t' with
  | .ADT c [] es, .Variable x =>
    typedVar Fs x &&
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s fs) =>
      noInvOf ss s && decide (fs.map fieldName).Nodup && es.length == fs.length &&
        (es.zip fs).all (fun (e, p) => isSel x p e) &&
        match fs with
        | [] => false
        | p :: _ => cs.all fun
          | .Constructor d _ gs => d == c || !((gs.map fieldName).contains (fieldName p))
    | _ => false
  | _, _ => false

theorem lookup_sort_mem : ∀ {ss : List ADTSort} {s : Id} {srt : ADTSort},
    lookup_sort ss s = .Ok srt → srt ∈ ss
  | [], _, _, h => by simp [lookup_sort] at h
  | .Sort t a b c :: ss, s, srt, h => by
    rw [lookup_sort] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_sort_mem h)

private theorem lookup_sort_id : ∀ {ss : List ADTSort} {s t : Id} {tps : List Id} {inv eq : Option Id},
    lookup_sort ss s = .Ok (.Sort t tps inv eq) → t = s
  | [], _, _, _, _, _, h => by simp [lookup_sort] at h
  | .Sort u a b c :: ss, s, t, tps, inv, eq, h => by
    rw [lookup_sort] at h
    split at h
    · next hc => cases h; exact hc.symm
    · exact lookup_sort_id h

theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs ∧ ∃ s fs, k = .Constructor c s fs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d a b :: cs, c, k, h => by
    rw [lookup_ctor] at h
    split at h
    · next hc => cases h; subst hc; exact ⟨List.mem_cons_self, a, b, rfl⟩
    · obtain ⟨hm, hk⟩ := lookup_ctor_mem h
      exact ⟨List.mem_cons_of_mem _ hm, hk⟩

theorem sort_equality_none {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (h : noEq ss = true) (c : Id) :
    sort_equality (.Program fs cs ss is eqm ft) c = none := by
  simp only [sort_equality]
  repeat' split
  all_goals first
    | rfl
    | (rename_i hs
       have := List.all_eq_true.mp h _ (lookup_sort_mem hs)
       simpa using this)

section
variable {As : Asm} {O : Oracle} {P : Program}

mutual
theorem typed_refl (hO : O.Sound) {W : List Id} {cs : List Constructor} {ss : List ADTSort}
    (hEq : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → W.contains s = true → sort_equality P c = none)
    (hcs : ctorsNoFn W cs = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → noFnTy W T = true → O.value_eq P fuel v v = .Ok true
  | _, _, .int _, _ => by rw [hO.value_eq]; simp
  | _, _, .bool _, _ => by rw [hO.value_eq]; simp
  | _, _, .real _, _ => by rw [hO.value_eq]; simp
  | _, _, .bv _, _ => by rw [hO.value_eq]; simp
  | _, _, .char _, _ => by rw [hO.value_eq]; simp
  | _, _, .unit, _ => by rw [hO.value_eq]; simp
  | _, _, .fp _ _ _, hT | _, _, .rm _, hT => by simp [noFnTy] at hT
  | _, _, .str _, _ => by rw [hO.value_eq]; simp
  | _, _, .tparam _ _, _ => by rw [hO.value_eq]; simp
  | _, _, .fn, hT | _, _, .pi, hT | _, _, .sigma _, hT => by simp [noFnTy] at hT
  | _, _, .refine h, hT => typed_refl hO hEq hcs h (by simpa [noFnTy] using hT)
  | _, _, .tuple h, hT => by
    rw [hO.value_eq]
    refine fields_refl hO hEq hcs h ?_
    simp only [noFnTy] at hT
    exact noFnTys_params hT
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams _ _ hc _ _ hvs _ _, hT => by
    rw [hO.value_eq]
    simp only [noFnTy, Bool.and_eq_true] at hT
    obtain ⟨hs, hT⟩ := hT
    simp only [hEq _ _ _ hc hs, dite_true]
    refine fields_refl hO hEq hcs hvs ?_
    have hfs : ∀ p ∈ fs, (match p with | .Param _ T => noFnTy W T) = true := by
      obtain ⟨hm, -⟩ := lookup_ctor_mem hc
      have := List.all_eq_true.mp hcs _ hm
      simp only [hs, Bool.not_true, Bool.false_or, List.all_eq_true] at this
      exact this
    clear hvs hc
    induction fs with
    | nil => rfl
    | cons q fs ih =>
      cases q with
      | Param f T =>
      simp only [substParams, List.all_cons, Bool.and_eq_true]
      exact ⟨noFn_substTy (fun a U h => noFn_lookup_zip hT h) T (hfs _ List.mem_cons_self),
        ih fun p hp => hfs p (List.mem_cons_of_mem _ hp)⟩
theorem fields_refl (hO : O.Sound) {W : List Id} {cs : List Constructor} {ss : List ADTSort}
    (hEq : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → W.contains s = true → sort_equality P c = none)
    (hcs : ctorsNoFn W cs = true) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      fs.all (fun | .Param _ T => noFnTy W T) = true → O.values_eq P fuel vs vs = .Ok true
  | _, _, .nil, _ => by rw [hO.values_eq]
  | _, _, .cons h hr, hT => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    rw [hO.values_eq]
    simp only [typed_refl hO hEq hcs h hT.1, dite_true]
    exact fields_refl hO hEq hcs hr hT.2
end

/-- A value of a type is of a type that isn't a refinement type: the type that it refines, if
it is one. -/
theorem ofTy_base {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v →
      ∃ T0, OfTy cs ss T0 v ∧ (T0 matches .RefinementType _ _ _) = false
  | _, _, .refine h => ofTy_base h
  | _, _, h@(.int _) | _, _, h@(.bool _) | _, _, h@(.real _) | _, _, h@(.bv _)
  | _, _, h@(.char _) | _, _, h@.unit | _, _, h@(.str _) | _, _, h@(.fp _ _ _) | _, _, h@(.rm _)
  | _, _, h@(.tparam _ _) | _, _, h@.fn | _, _, h@.pi | _, _, h@.prop => ⟨_, h, rfl⟩
  | _, _, .sigma h => ⟨_, .sigma h, rfl⟩
  | _, _, .bag h => ⟨_, .bag h, rfl⟩
  | _, _, .adt hc hs hl hvs he => ⟨_, .adt hc hs hl hvs he, rfl⟩
  | _, _, .set h he hn => ⟨_, .set h he hn, rfl⟩
  | _, _, .map hk hw hd hek hew hn => ⟨_, .map hk hw hd hek hew hn, rfl⟩
  | _, _, .tuple h => ⟨_, .tuple h, rfl⟩

theorem fields_length {cs : List Constructor} {ss : List ADTSort} :
    ∀ {fs : List Param} {vs : List Value},
    OfTys cs ss fs vs → vs.length = fs.length
  | _, _, .nil => rfl
  | _, _, .cons _ hr => by simp [fields_length hr]

theorem select_mem : ∀ {fs : List Param} {vs : List Value} {f : Id} {v : Value},
    select_field fs vs f = .Ok v → f ∈ fs.map fieldName
  | [], _, _, _, h => by simp [select_field] at h
  | .Param g _ :: fs, [], f, v, h => by simp [select_field] at h
  | .Param g _ :: fs, w :: vs, f, v, h => by
    simp only [select_field] at h
    split at h
    · next he => subst he; simp [fieldName]
    · exact List.mem_cons_of_mem _ (select_mem h)

theorem select_app : ∀ {pre : List Param} {vpre : List Value} {f : Id} {T : Ty}
    {suf : List Param} {v : Value} {vsuf : List Value}, pre.length = vpre.length →
    f ∉ pre.map fieldName →
      select_field (pre ++ .Param f T :: suf) (vpre ++ v :: vsuf) f = .Ok v
  | [], [], _, _, _, _, _, _, _ => by simp [select_field]
  | .Param g _ :: pre, w :: vpre, f, T, suf, v, vsuf, hl, hf => by
    simp only [List.map_cons, List.mem_cons, not_or, fieldName] at hf
    simp only [List.cons_append, select_field, Ne.symm hf.1, dite_false]
    exact select_app (by simpa using hl) hf.2
  | [], _ :: _, _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, hl, _ => by simp at hl

theorem eval_sels {fuel : Int} {env : Env} {x c s : Id} {fs : List Param} {w : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c [] w))
    (hcs : lookup_ctor (ctorsOf P) c = .Ok (.Constructor c s fs))
    (hnd : (fs.map fieldName).Nodup) (hlen : w.length = fs.length) :
    ∀ (pre suf : List Param) (vpre vsuf : List Value) (es : List Expr), fs = pre ++ suf →
      w = vpre ++ vsuf → pre.length = vpre.length → es.length = suf.length →
      (es.zip suf).all (fun (e, p) => isSel x p e) = true →
        feval_listA As noGraph O P fuel env es = .Ok vsuf
  | _, [], _, [], [], _, _, _, _, _ => by rw [feval_listA]
  | pre, .Param f T :: suf, vpre, v :: vsuf, e :: es, hfs, hw, hl, hle, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨he, hall⟩ := hall
    unfold isSel at he
    split at he
    · next y g =>
      simp only [Bool.and_eq_true, beq_iff_eq, fieldName] at he
      obtain ⟨rfl, rfl⟩ := he
      have hnd' : g ∉ pre.map fieldName := by
        rw [hfs] at hnd
        simp only [List.map_append, List.map_cons, fieldName] at hnd
        exact fun hm => (List.nodup_append.mp hnd).2.2 _ hm _ List.mem_cons_self rfl
      have hsel : fevalA As noGraph O P fuel env (.ADTSelector (.Variable y) g) = .Ok v := by
        cases P with
        | Program fns cs ss is eqm _ =>
        simp only [ctorsOf] at hcs
        rw [fevalA]
        simp only [fevalA, hx, hcs]
        rw [hfs, hw]
        exact select_app hl hnd'
      rw [feval_listA, hsel]
      simp only
      rw [eval_sels hx hcs hnd hlen (pre ++ [.Param g T]) suf (vpre ++ [v]) vsuf es (by simp [hfs])
        (by simp [hw]) (by simp [hl]) (by simpa using hle) hall]
    · cases he
  | _, [], _, _ :: _, _, hfs, hw, hl, _, _ => by
    subst hfs hw; simp at hlen; omega
  | _, _ :: _, _, [], _, hfs, hw, hl, _, _ => by
    subst hfs hw; simp at hlen; omega
  | _, [], _, [], _ :: _, _, _, _, hle, _ => by simp at hle
  | _, _ :: _, _, _ :: _, [], _, _, _, hle, _ => by simp at hle

theorem typedVar_holds {Fs : List Fact} {x : Id} {fuel : Int} {env : Env}
    (h : typedVar Fs x = true) (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∃ T w, lookup_var (env_vars env) x = .Ok w ∧ OfTy (ctorsOf P) (sortsOf P) T w := by
  obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp h
  cases f with
  | typed y T =>
    simp only [beq_iff_eq] at hm
    subst hm
    obtain ⟨w, hw, ht⟩ := hF _ hf
    exact ⟨T, w, hw, ht⟩
  | _ => simp at hm

theorem typedVarNF_holds {W : List Id} {Fs : List Fact} {x : Id} {fuel : Int} {env : Env}
    (h : typedVarNF W Fs x = true) (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∃ T w, lookup_var (env_vars env) x = .Ok w ∧ OfTy (ctorsOf P) (sortsOf P) T w ∧
      noFnTy W T = true := by
  obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp h
  cases f with
  | typed y T =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨rfl, hT⟩ := hm
    obtain ⟨w, hw, ht⟩ := hF _ hf
    exact ⟨T, w, hw, ht, hT⟩
  | _ => simp at hm

theorem noInvOf_eq {ss : List ADTSort} {s : Id} (h : noInvOf ss s = true) :
    ∃ t eq, lookup_sort ss s = .Ok (.Sort t [] none eq) := by
  unfold noInvOf at h
  split at h
  · next t eq hs => exact ⟨t, eq, hs⟩
  · cases h

/-- A fact says that the value of the variable `x` is equal to itself (`Fact.self`). -/
def selfVar (Fs : List Fact) (x : Id) : Bool :=
  Fs.any fun | .self y => y == x | _ => false

/-- `arith` on the equality of a variable with itself, which is `true` where a fact says so, or where its
type has no datatype with an equality of its own, at any depth. -/
def reflCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) :
    Bool :=
  match t with
  | .Equals a b =>
    let W := plainSorts cs ss
    isTrue t' && exprEq 1000 a b && match a with
      | .Variable x => selfVar Fs x || (noEqOf W ss && ctorsNoFn W cs && typedVarNF W Fs x)
      | _ => false
  | _ => false

theorem reflCheck_refines (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : reflCheck cs ss Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v hF hv
  unfold reflCheck at h
  split at h
  · next a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ht, he⟩, hx⟩ := h
    subst hP
    split at hx
    · next x =>
      rcases Bool.or_eq_true_iff.mp hx with hx | hx
      · obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hx
        cases f with
        | self y =>
          simp only [beq_iff_eq] at hm
          subst hm
          obtain ⟨w, hw, hs⟩ := hF _ hf
          obtain ⟨x1, y1, s1, hx1, hy1, hs1, rfl⟩ := eval_equals_ok hv
          rw [← exprEq_eq _ _ _ he, hx1] at hy1
          cases hy1
          rw [fevalA, hw] at hx1
          cases hx1
          rw [hs _ _ hs1, isTrue_eq ht]; simp [fevalA]
        | _ => simp at hm
      simp only [Bool.and_eq_true] at hx
      obtain ⟨⟨hq, hcs⟩, hx⟩ := hx
      obtain ⟨T, w, hw, hty, hT⟩ := typedVarNF_holds hx hF
      obtain ⟨x1, y1, s1, hx1, hy1, hs1, rfl⟩ := eval_equals_ok hv
      rw [← exprEq_eq _ _ _ he, hx1] at hy1
      cases hy1
      rw [fevalA] at hx1
      rw [hw] at hx1
      cases hx1
      have hEq : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
          (plainSorts cs ss).contains s = true →
          sort_equality (.Program fns cs ss is eqm ft) c = none := by
        intro c s fs hc hs
        simp only [sort_equality, hc]
        split
        · next hl =>
          have := List.all_eq_true.mp hq _ (lookup_sort_mem hl)
          cases lookup_sort_id hl
          simp only [hs, Bool.not_true, Bool.false_or] at this
          simpa using this
        · rfl
      rw [typed_refl hO hEq hcs hty hT] at hs1
      cases hs1
      rw [isTrue_eq ht]; simp [fevalA]
    · cases hx
  · cases h

theorem etaCheck_refines (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : etaCheck cs ss Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  subst hP
  intro fuel env v hF hv
  unfold etaCheck at h
  split at h
  · next c es x =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨htv, h⟩ := h
    obtain ⟨T, w, hx, ht⟩ := typedVar_holds htv hF
    split at h
    · next c1 s fs hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hinv, hnd⟩, hle⟩, hall⟩, hu⟩ := h
      cases fs with
      | nil => simp at hu
      | cons p fs' =>
      cases es with
      | nil => simp at hle
      | cons e0 es' =>
      have hall' := hall
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall'
      have hsel0 := hall'.1
      rw [fevalA] at hv
      split at hv
      · next ws hws =>
        obtain ⟨w0, hw0⟩ := eval_list_ok _ hws e0 List.mem_cons_self
        unfold isSel at hsel0
        split at hsel0
        · next y g =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hsel0
          obtain ⟨rfl, rfl⟩ := hsel0
          rw [fevalA] at hw0
          simp only [fevalA, hx] at hw0
          obtain ⟨T0, ht, hnr⟩ := ofTy_base ht
          cases ht with
          | refine _ => simp at hnr
          | int _ => simp at hw0
          | bool _ => simp at hw0
          | real _ => simp at hw0
          | bv _ => simp at hw0
          | char _ => simp at hw0
          | unit => simp at hw0
          | fp _ _ => simp at hw0
          | rm _ => simp at hw0
          | str _ => simp at hw0
          | tparam _ _ => simp at hw0
          | fn => simp at hw0
          | pi => simp at hw0
          | sigma _ => simp at hw0
          | set _ _ _ => simp at hw0
          | map _ _ _ _ _ _ => simp at hw0
          | tuple _ => simp at hw0
          | bag _ => simp at hw0
          | prop => simp at hw0
          | @adt c0 s0 tps0 fs0 vs0 tparams0 inv0 eq0 hc0 hs0 hl0 hvs0 vtps0 he0 =>
            simp only [ctorsOf] at hc0
            simp only [hc0] at hw0
            have hm := select_mem hw0
            have hcc : c0 = c := by
              have := List.all_eq_true.mp hu _ (lookup_ctor_mem hc0).1
              simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
              rcases this with h1 | h1
              · exact h1
              · exact absurd hm (by simpa using h1)
            subst hcc
            rw [hc0] at hc
            cases hc
            obtain ⟨t0, eq0', hs0'⟩ := noInvOf_eq hinv
            simp only [sortsOf] at hs0
            rw [hs0'] at hs0
            cases hs0
            cases tps0 with
            | cons _ _ => simp at hl0
            | nil =>
            cases he0
            simp only [List.zip_nil_left, substParams_nil] at hvs0
            have hl := eval_sels (As := As) (O := O) (P := .Program fns cs ss is eqm ft) (fuel := fuel) hx hc0
              hnd (fields_length hvs0) [] (p :: fs') [] vs0 _ rfl rfl rfl hle hall
            rw [hl] at hws
            cases hws
            simp only [fconstructA, hc0, hs0', hO.resolve_all] at hv
            cases hv
            rw [fevalA]
            exact hx
        · simp at hsel0
      · cases hv
      · cases hv
    · cases h
  · cases h

end

/-- `logic` on a conditional whose branches are the same, which is its branch. -/
def iteCheck (t t' : Expr) : Bool :=
  match t with
  | .IfExpr _ a b => exprEq 1000 a b && exprEq 1000 a t'
  | _ => false

theorem iteCheck_refines {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : iteCheck t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold iteCheck at h
  split at h
  · next c a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hab, ha⟩ := h
    rw [← exprEq_eq _ _ _ ha]
    rw [← exprEq_eq _ _ _ hab] at hv
    rw [fevalA] at hv
    split at hv
    · split at hv <;> exact hv
    · cases hv
    · cases hv
  · cases h

/-! ## The steps -/

/-- `e` where the quantifiers of its propositional structure over a double negation are over what
it negates, as the reading of an existential quantifier of a negation has them, `n` deep. -/
def qnorm : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    match e with
    | .Not a => .Not (qnorm n a)
    | .And es => .And (es.map (qnorm n))
    | .Or es => .Or (es.map (qnorm n))
    | .Implies a b => .Implies (qnorm n a) (qnorm n b)
    | e => e

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem eval_and_map {fuel : Int} {env : Env} {f : Expr → Expr}
    (hf : ∀ e, fevalA As noGraph O P fuel env (f e) = fevalA As noGraph O P fuel env e) :
    ∀ es : List Expr, feval_andA As noGraph O P fuel env (es.map f) = feval_andA As noGraph O P fuel env es
  | [] => by simp only [List.map_nil]
  | e :: es => by
    simp only [List.map_cons]
    rw [feval_andA, feval_andA, feval_boolA, feval_boolA, hf, eval_and_map hf es]

theorem eval_or_map {fuel : Int} {env : Env} {f : Expr → Expr}
    (hf : ∀ e, fevalA As noGraph O P fuel env (f e) = fevalA As noGraph O P fuel env e) :
    ∀ es : List Expr, feval_orA As noGraph O P fuel env (es.map f) = feval_orA As noGraph O P fuel env es
  | [] => by simp only [List.map_nil]
  | e :: es => by
    simp only [List.map_cons]
    rw [feval_orA, feval_orA, feval_boolA, feval_boolA, hf, eval_or_map hf es]

/-- `qnorm` keeps the values. -/
theorem qnorm_eval (hO : O.Sound) :
    ∀ (n : Nat) (fuel : Int) (env : Env) (e : Expr),
      fevalA As noGraph O P fuel env (qnorm n e) = fevalA As noGraph O P fuel env e
  | 0, _, _, _ => rfl
  | n + 1, fuel, env, e => by
    have ih := qnorm_eval hO n fuel env
    unfold qnorm
    split
    · simp only [fevalA, feval_boolA, ih]
    · simp only [fevalA]; exact eval_and_map ih _
    · simp only [fevalA]; exact eval_or_map ih _
    · simp only [fevalA, feval_boolA, ih]
    · rfl

theorem qnorm_refines (hO : O.Sound) {Fs : List Fact} {n : Nat} {t t' : Expr}
    (h : Refines (A := As) O P Fs (qnorm n t) (qnorm n t')) : Refines (A := As) O P Fs t t' := by
  intro fuel env v hF hv
  rw [← qnorm_eval hO n] at hv ⊢
  exact h fuel env v hF hv

end

/-- A step of a simplification: its rule, the position of the subterm that it rewrites, and what
the subterm becomes. -/
structure Step where
  rule : String
  pos : List Nat
  result : Expr

/-- `e` selects the component `i` of the variable `x`. -/
def isTupSel (x : Id) (i : Int) : Expr → Bool
  | .TupleSelect (.Variable y) j => y == x && j == i
  | _ => false

/-- The expressions `es` select the components of the variable `x` from the position `i` on, in
their order. -/
def selsFrom (x : Id) : Int → List Expr → Bool
  | _, [] => true
  | i, e :: es => isTupSel x i e && selsFrom x (i + 1) es

/-- The types of the components of the variable `x` of a type of tuples, by the facts. -/
def tupTyOf (Fs : List Fact) (x : Id) : Option (List Ty) :=
  Fs.findSome? fun
    | .typed y (.TupleType Ts) => if y == x then some Ts else none
    | _ => none

/-- `tuple`: the tuple of the components of a variable of a type of tuples, in their order, is
the variable. -/
def tupleEtaCheck (Fs : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Tuple es, .Variable x => match tupTyOf Fs x with
    | some Ts => es.length == Ts.length && selsFrom x 1 es
    | none => false
  | _, _ => false

theorem tupTyOf_holds {Fs : List Fact} {x : Id} {Ts : List Ty} {fuel : Int} {env : Env}
    (h : tupTyOf Fs x = some Ts) (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∃ w, lookup_var (env_vars env) x = .Ok w ∧ OfTy (ctorsOf P) (sortsOf P) (.TupleType Ts) w := by
  obtain ⟨f, hf, hm⟩ := List.exists_of_findSome?_eq_some h
  split at hm
  · next y Ts' =>
    split at hm
    · next hy =>
      cases hm
      simp only [beq_iff_eq] at hy
      subst hy
      exact hF _ hf
    · cases hm
  · cases hm

theorem nth_drop : ∀ {W : List Value} {k : Nat} {w : Value} {rest : List Value},
    W.drop k = w :: rest → nth W ((k : Int) + 1) = .Ok w
  | [], _, _, _, h => by simp at h
  | a :: W, 0, w, rest, h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [nth]; simp
  | a :: W, k + 1, w, rest, h => by
    simp only [List.drop_succ_cons] at h
    rw [nth]
    have hk : ¬ (((k + 1 : Nat) : Int) + 1 = 1) := by omega
    simp only [hk, ↓reduceDIte]
    have := nth_drop (k := k) h
    rw [show ((k + 1 : Nat) : Int) + 1 - 1 = (k : Int) + 1 by omega]
    exact this

theorem sels_eval {fuel : Int} {env : Env} {x : Id} {W : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.TupleV W)) :
    ∀ (es : List Expr) (k : Nat) {vs : List Value}, selsFrom x ((k : Int) + 1) es = true →
      feval_listA As noGraph O P fuel env es = .Ok vs → es.length = (W.drop k).length → vs = W.drop k
  | [], k, vs, _, hl, hn => by
    rw [feval_listA] at hl
    cases hl
    simp only [List.length_nil] at hn
    exact (List.eq_nil_of_length_eq_zero hn.symm).symm
  | e :: es, k, vs, hs, hl, hn => by
    simp only [selsFrom, Bool.and_eq_true] at hs
    obtain ⟨he, hs⟩ := hs
    cases hW : W.drop k with
    | nil => rw [hW] at hn; simp at hn
    | cons w rest =>
      rw [hW] at hn
      unfold isTupSel at he
      split at he
      · next y j =>
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [feval_listA] at hl
        split at hl
        · next v hv =>
          split at hl
          · next vs' hvs =>
            cases hl
            simp only [fevalA, hx] at hv
            rw [nth_drop hW] at hv
            cases hv
            have hd : W.drop (k + 1) = rest := by
              rw [← List.drop_drop, hW]; rfl
            have := sels_eval hx es (k + 1) (by
              rw [show ((k + 1 : Nat) : Int) + 1 = (k : Int) + 1 + 1 by omega]; exact hs) hvs
              (by rw [hd]; simpa using hn)
            rw [this, hd]
          all_goals cases hl
        all_goals cases hl
      · cases he

theorem tupleEtaCheck_refines {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : tupleEtaCheck Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  subst hP
  intro fuel env v hF hv
  unfold tupleEtaCheck at h
  split at h
  · next es x =>
    split at h
    · next Ts hT =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hle, hs⟩ := h
      obtain ⟨w, hx, hw⟩ := tupTyOf_holds hT hF
      cases hw with
      | @tuple _ W hW =>
      have hWl := fields_length hW
      simp only [List.length_map] at hWl
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        cases hv
        have := sels_eval hx es 0 (by simpa using hs) hvs (by simp [hle, hWl])
        simp only [List.drop_zero] at this
        subst this
        simp only [fevalA, hx]
      all_goals cases hv
    · cases h
  · cases h

/-- The conditions among `Fs` that share atoms with those of `A`, with a condition that does, and
so on, as long as there are at most `k` atoms. The others say nothing of the atoms of `A`. -/
def nearFacts (k : Nat) : Nat → List Expr → List Fact → List Fact
  | 0, _, _ => []
  | n + 1, A, Fs =>
    let near : Fact → Bool
      | .holds e | .outer e => (atoms 1000 e).any fun a => A.any (exprEq 1000 a)
      | _ => false
    let new := (Fs.filter near).filterMap fun
      | .holds e | .outer e => some e
      | _ => none
    let A' := dedup (A ++ new.flatMap (atoms 1000))
    if new.isEmpty || k < A'.length then []
    else new.map .holds ++ nearFacts k n A' (Fs.filter (!near ·))

/-- The conditions that `logic` takes from outside of the lets and lambdas around `t`, where there
are any: those that say something of the atoms of `t` and `t'`. -/
def outerFacts (k : Nat) (Fs : List Fact) (t t' : Expr) : List Fact :=
  if Fs.any (fun | .outer _ => true | _ => false) then
    nearFacts k Fs.length (dedup (atoms 1000 t ++ atoms 1000 t')) Fs
  else []

theorem nearFacts_hold {As : Asm} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {k : Nat} :
    ∀ (n : Nat) (A : List Expr) (Fs : List Fact), (∀ f ∈ Fs, f.Holds (A := As) O P fuel env) →
      ∀ f ∈ nearFacts k n A Fs, f.Holds (A := As) O P fuel env
  | 0, _, _, _, f, hf => by simp [nearFacts] at hf
  | n + 1, A, Fs, h, f, hf => by
    rw [nearFacts] at hf
    simp only at hf
    split at hf
    · simp at hf
    · rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
        obtain ⟨g, hg, he⟩ := List.mem_filterMap.1 he
        have hg := h g (List.mem_filter.1 hg).1
        cases g <;> simp only [Option.some.injEq, reduceCtorEq] at he
        all_goals subst he; exact hg
      · exact nearFacts_hold n _ _ (fun g hg => h g (List.mem_filter.1 hg).1) f hf

theorem outerFacts_hold {As : Asm} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {k : Nat}
    {Fs : List Fact} {t t' : Expr} (h : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) :
    ∀ f ∈ outerFacts k Fs t t', f.Holds (A := As) O P fuel env := by
  unfold outerFacts
  split
  · exact nearFacts_hold _ _ _ h
  · intro f hf; simp at hf

/-- Whether the step of the rule `rule` that rewrites `t` into `t'` under the facts `Fs` holds,
for the rules that are checked, in a program whose constructors are `cs`. A step of `logic`
first binds the variables of the lets around its subterm to their values. -/
def ruleCheck (cs : List Constructor) (ss : List ADTSort) :
    String → List Fact → Expr → Expr → Bool
  | "logic", Fs, t, t' =>
    exprEq 1000 (unlet 100 t) t' || logicCheck (Fs.filterMap Fact.expr?) (unlet 100 t) t' ||
      iteCheck t t' ||
      logicCheck (Fs.filterMap Fact.expr?) (qnorm 100 (unlet 100 t)) (qnorm 100 t') ||
      match outerFacts 10 Fs (unlet 100 t) t' with
      | [] => false
      | Gs => logicCheck (Gs.filterMap Fact.expr?) (unlet 100 t) t'
  | "select", _, t, t' => selectCheck cs t t'
  | "bind", _, t, t' => bindCheck t t'
  | "expand", Fs, t, t' => expandCheck Fs t t'
  | "arith", Fs, t, t' => arithCheck Fs t t' || reflCheck cs ss Fs t t'
  | "eta", Fs, t, t' => etaCheck cs ss Fs t t'
  | "evaluate", _, t, t' => evaluateCheck t t' || lamNeCheck t t' || alphaCheck t t'
  | "tuple", Fs, t, t' => tupleEtaCheck Fs t t'
  | _, _, _, _ => false

theorem ruleCheck_refines {As : Asm} {O : Oracle} {P : Program} {cs : List Constructor}
    {ss : List ADTSort} (hO : O.Sound) (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft)
    {rule : String} {Fs : List Fact} {t t' : Expr} (h : ruleCheck cs ss rule Fs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  obtain ⟨fns, is, eqm, ft, hP'⟩ := hP
  unfold ruleCheck at h
  split at h
  · simp only [Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact refines_trans (unlet_refines 100 t) (by rw [exprEq_eq _ _ _ h]; exact refines_refl)
    · exact refines_trans (unlet_refines 100 t) (logicCheck_refines h)
    · exact iteCheck_refines h
    · exact refines_trans (unlet_refines 100 t) (qnorm_refines hO (logicCheck_refines h))
    · split at h
      · cases h
      · exact refines_trans (unlet_refines 100 t) fun fuel env v hF hv =>
          logicCheck_refines h fuel env v (outerFacts_hold hF) hv
  · exact selectCheck_refines ⟨fns, ss, is, eqm, ft, hP'⟩ h
  · exact bindCheck_refines h
  · exact expandCheck_refines h
  · simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact arithCheck_refines hO h
    · exact reflCheck_refines hO hP' h
  · exact etaCheck_refines hO hP' h
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact evaluateCheck_refines hO h
    · exact lamNeCheck_refines hO h
    · exact alphaCheck_refines hO h
  · exact tupleEtaCheck_refines hP' h
  · cases h

/-! ## Steps that keep the values both ways -/

/-- An expression that always has the same value: a literal, or a construction of them of a sort
without invariants, `n` deep. -/
def closedLit (cs : List Constructor) (ss : List ADTSort) : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .IntegerLiteral _ | _ + 1, .BooleanLiteral _ => true
  | n + 1, .ADT c _ es => (match lookup_ctor cs c with
      | .Ok (.Constructor _ s _) => noInvOf ss s
      | _ => false) && es.all (closedLit cs ss n)
  | _ + 1, _ => false

/-- `select`, where the subterm also has a value wherever the selected argument has: the other
arguments always have values, and the sort has no invariant. -/
def selectRev (cs : List Constructor) (ss : List ADTSort) (t t' : Expr) : Bool :=
  match t with
  | .ADTSelector (.ADT c _ args) sel =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s fields) =>
      noInvOf ss s && (pick fields args sel).any (exprEq 1000 · t') &&
        args.all fun a => exprEq 1000 a t' || closedLit cs ss 100 a
    | _ => false
  | _ => false

/-- Whether the step of the rule `rule` that rewrites `t` into `t'` keeps the result of `t`, as
the steps in the bodies of lambdas need: `t` has the value of `t'` wherever `t'` has one, and
where neither has one, both get stuck or both run out of fuel. -/
def revCheck (cs : List Constructor) (ss : List ADTSort) :
    String → List Fact → Expr → Expr → Bool
  | "logic", Fs, t, t' => exprEq 1000 t t' || equivCheck (Fs.filterMap Fact.expr?) t t' ||
      match outerFacts 5 Fs t t' with
      | [] => false
      | Gs => equivCheck (Gs.filterMap Fact.expr?) t t'
  | "select", _, t, t' => selectRev cs ss t t'
  | _, _, _, _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem eval_list_all {fuel : Int} {env : Env} : ∀ (es : List Expr),
    (∀ a ∈ es, ∃ v, fevalA As noGraph O P fuel env a = .Ok v) → ∃ vs, feval_listA As noGraph O P fuel env es = .Ok vs
  | [], _ => ⟨[], by rw [feval_listA]⟩
  | a :: es, h => by
    obtain ⟨v, hv⟩ := h a List.mem_cons_self
    obtain ⟨vs, hvs⟩ := eval_list_all es fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨v :: vs, by rw [feval_listA, hv, hvs]⟩

theorem closedLit_eval {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {fuel : Int} {env : Env} :
    ∀ n e, closedLit cs ss n e = true →
      ∃ v, fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env e = .Ok v
  | 0, _, h => by simp [closedLit] at h
  | n + 1, e, h => by
    cases e
    case IntegerLiteral => exact ⟨_, by rw [fevalA]⟩
    case BooleanLiteral => exact ⟨_, by rw [fevalA]⟩
    case ADT c tps es =>
      simp only [closedLit, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hc, hes⟩ := h
      split at hc
      · next d s fs hl =>
        obtain ⟨t0, eq0, hs⟩ := noInvOf_eq hc
        obtain ⟨vs, hvs⟩ := eval_list_all (O := O) (P := .Program fns cs ss is eqm ft) (fuel := fuel)
          (env := env) es fun a ha => closedLit_eval n a (hes a ha)
        refine ⟨.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs, ?_⟩
        rw [fevalA, hvs]
        simp only [fconstructA, hl, hs]
      · cases hc
    all_goals simp [closedLit] at h

theorem selectRev_refines {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {Fs : List Fact} {t t' : Expr}
    (hP : P = .Program fns cs ss is eqm ft) (h : selectRev cs ss t t' = true) :
    Refines (A := As) O P Fs t' t := by
  subst hP
  intro fuel env v _ hv
  unfold selectRev at h
  split at h
  · next c tps args sel =>
    split at h
    · next d s fields hl =>
      simp only [Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hinv, a, hp, he⟩, hall⟩ := h
      rw [exprEq_eq _ _ _ he] at hp
      obtain ⟨vs, hvs⟩ := eval_list_all (O := O) (P := .Program fns cs ss is eqm ft) (fuel := fuel)
        (env := env) args fun b hb => by
          rcases hall b hb with hb' | hb'
          · rw [exprEq_eq _ _ _ hb']; exact ⟨v, hv⟩
          · exact closedLit_eval 100 b hb'
      obtain ⟨t0, eq0, hs⟩ := noInvOf_eq hinv
      have hsel := fpick_eq fields args vs sel hvs hp
      rw [hv] at hsel
      rw [fevalA, fevalA, hvs]
      simp only [fconstructA, hl, hs, ← hsel]
    · cases h
  · cases h

theorem pick_mem : ∀ (fields : List Param) (args : List Expr) (sel : Id) {a : Expr},
    pick fields args sel = some a → a ∈ args
  | .Param f _ :: fs, b :: bs, sel, a, h => by
    simp only [pick] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pick_mem fs bs sel h)
  | [], _, _, _, h => by simp [pick] at h
  | _ :: _, [], _, _, h => by simp [pick] at h

theorem eval_list_noval {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {fuel : Int} {env : Env} {t' : Expr} :
    ∀ (args : List Expr), (∀ a ∈ args, exprEq 1000 a t' = true ∨ closedLit cs ss 100 a = true) →
      t' ∈ args →
      (fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env t' = .Stuck →
        feval_listA As noGraph O (.Program fns cs ss is eqm ft) fuel env args = .Stuck) ∧
      (fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env t' = .OutOfFuel →
        feval_listA As noGraph O (.Program fns cs ss is eqm ft) fuel env args = .OutOfFuel)
  | [], _, hm => by simp at hm
  | a :: args, hall, hm => by
    rcases hall a List.mem_cons_self with ha | hc
    · rw [exprEq_eq _ _ _ ha]
      constructor
      · intro h; rw [feval_listA, h]
      · intro h; rw [feval_listA, h]
    · obtain ⟨v, hv⟩ := closedLit_eval (O := O) (fns := fns) (is := is) (eqm := eqm) (fuel := fuel)
        (env := env) 100 a hc
      rcases List.mem_cons.mp hm with he | hm'
      · subst he
        constructor
        · intro h; rw [h] at hv; cases hv
        · intro h; rw [h] at hv; cases hv
      · obtain ⟨ih1, ih2⟩ := eval_list_noval args (fun b hb => hall b (List.mem_cons_of_mem _ hb))
          hm'
        constructor
        · intro h; rw [feval_listA, hv, ih1 h]
        · intro h; rw [feval_listA, hv, ih2 h]

theorem selectRev_equiv {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {Fs : List Fact} {t t' : Expr}
    (hP : P = .Program fns cs ss is eqm ft) (hf : Refines (A := As) O P Fs t t')
    (h : selectRev cs ss t t' = true) : Equiv (A := As) O P Fs t t' := by
  have hb := selectRev_refines (As := As) (O := O) (Fs := Fs) hP h
  subst hP
  intro fuel env hF
  unfold selectRev at h
  split at h
  · next c tps args sel =>
    split at h
    · next d s fields hl =>
      simp only [Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨_, a, hp, he⟩, hall⟩ := h
      rw [exprEq_eq _ _ _ he] at hp
      obtain ⟨h1, h2⟩ := eval_list_noval (As := As) (O := O) (fns := fns) (is := is) (eqm := eqm) (ft := ft)
        (fuel := fuel) (env := env) args hall (pick_mem fields args sel hp)
      cases ht : fevalA As noGraph O (.Program fns cs ss is eqm ft) fuel env t' with
      | Ok v => exact hb fuel env v hF ht
      | Stuck => simp only [fevalA, h1 ht]
      | OutOfFuel => simp only [fevalA, h2 ht]
    · cases h
  · cases h

theorem revCheck_equiv {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm ft)
    {rule : String} {Fs : List Fact} {t t' : Expr} (hf : Refines (A := As) O P Fs t t')
    (h : revCheck cs ss rule Fs t t' = true) : Equiv (A := As) O P Fs t t' := by
  unfold revCheck at h
  split at h
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · rw [exprEq_eq _ _ _ h]; exact fun _ _ _ => rfl
    · exact equivCheck_equiv h
    · split at h
      · cases h
      · exact fun fuel env hF => equivCheck_equiv h fuel env (outerFacts_hold hF)
  · exact selectRev_equiv hP hf h
  · cases h

end

/-- `e` after the steps `ss`, if each of them holds, in a program whose constructors are
`cs`, where the facts `Fs` hold. -/
def stepsApply (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) :
    List Step → Expr → Option Expr
  | [], e => some e
  | s :: steps, e =>
    (rewriteAt (fun Fs t => if ruleCheck cs ss s.rule Fs t s.result then some s.result else none)
      (fun Fs t t' => revCheck cs ss s.rule Fs t t') Fs s.pos e).bind (stepsApply cs ss Fs steps)

/-- The steps that hold refine the expression that they start from. -/
theorem stepsApply_refines {As : Asm} {O : Oracle} {P : Program} {cs : List Constructor}
    {ss : List ADTSort} (hO : O.Sound) (hA : Inox.FLocal.ALocal As)
    (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft)
    (Fs : List Fact) :
    ∀ (steps : List Step) (e e' : Expr), stepsApply cs ss Fs steps e = some e' →
      Refines (A := As) O P Fs e e'
  | [], e, e', h => by simp [stepsApply] at h; subst h; exact refines_refl
  | s :: steps, e, e', h => by
    simp only [stepsApply, Option.bind_eq_some_iff] at h
    obtain ⟨e1, h1, h2⟩ := h
    refine refines_trans (rewriteAt_refines hO hA ?_ ?_ Fs s.pos e e1 h1)
      (stepsApply_refines hO hA hP Fs steps e1 e' h2)
    · intro Fs t t' ht
      split at ht
      · next hc => cases ht; exact ruleCheck_refines hO hP hc
      · cases ht
    · intro Fs t t' ht hq
      have hP0 := hP
      obtain ⟨fns, is, eqm, ft, hP'⟩ := hP
      split at ht
      · next hc => cases ht; exact revCheck_equiv hP' (ruleCheck_refines hO hP0 hc) hq
      · cases ht

end Inox.Simplified
