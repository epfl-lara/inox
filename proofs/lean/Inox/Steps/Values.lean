/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Steps.Apply
public import Inox.Steps.Eta
public import Inox.Steps.Exact
public import Inox.Steps.Table
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Terms that have a value, and steps on them

A step that keeps the value of a term keeps its result where the term always has a value, as the
facts say and as `valOf` tells from its shape: arithmetic on integers, connectives of Booleans,
constructions of sorts without invariants, lambdas, propositions and variables. So does the
selection of an argument of a construction whose other arguments have values (`selectKeep`).
So do the binding of an operand that is evaluated after others that have values (`bindKeep`), and a
let of a value that nothing reads (`dropKeep`). `keepCheck` puts these together with the checks of `Steps.Both` for applications and calls.
-/

namespace Inox.Steps.Values

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Exact

/-- What is known of a value: an integer, a Boolean, or nothing. -/
inductive VK where
  | int
  | bool
  | any
  deriving DecidableEq

/-- What `VK` says of a value. -/
def VK.Of : VK → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .any, _ => True

/-- What a kind says of a value. -/
def ofKind : LK → VK
  | .int => .int
  | .bool => .bool
  | _ => .any

/-- What a type says of a value. -/
def ofType : Ty → VK
  | .IntegerType => .int
  | .BooleanType => .bool
  | _ => .any

/-- What a fact says of the variable `x`, if it says that `x` has a value. -/
def factVK (x : Id) : Fact → Option VK
  | .binds y _ | .prim y | .self y => if y == x then some .any else none
  | .typed y T => if y == x then some (ofType T) else none
  | .kinded _ xs => (xs.lookup x).map ofKind
  | _ => none

/-- Whether a variable is bound to the value of `e`, as the facts say. -/
def bound (Fs : List Fact) (e : Expr) : Bool :=
  Fs.any fun
    | .binds _ v => exprEq 1000 v e
    | _ => false

/-- What is known of the value of `e`, if it has one wherever the facts `Fs` hold, `n` deep. -/
def valOf (cs : List Constructor) (ss : List ADTSort) : Nat → List Fact → Expr → Option VK
  | 0, _, _ => none
  | n + 1, Fs, e =>
    let is := fun k e => decide (valOf cs ss n Fs e = some k)
    Option.or (match e with
    | .IntegerLiteral _ => some .int
    | .BooleanLiteral _ => some .bool
    | .Lambda _ _ => some .any
    | .Variable x => ((Fs.filterMap (factVK x)).find? (decide <| · ≠ .any)).or ((Fs.filterMap (factVK x)).head?)
    | .ADTSelector _ _ => (kindOf cs Fs 1000 e).map (ofKind ·.2)
    | .ADT c _ es =>
      if Inox.Closures.noInvCtor cs ss c && es.all fun e => (valOf cs ss n Fs e).isSome then some .any else none
    | .Tuple es => if es.all fun e => (valOf cs ss n Fs e).isSome then some .any else none
    | .Plus a b | .Minus a b | .Times a b => if is .int a && is .int b then some .int else none
    | .UMinus a => if is .int a then some .int else none
    | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
      if is .int a && is .int b then some .bool else none
    | .Not a => if is .bool a then some .bool else none
    | .And es | .Or es => if es.all (is .bool) then some .bool else none
    | .Implies a b => if is .bool a && is .bool b then some .bool else none
    | .IfExpr c a b =>
      match is .bool c, valOf cs ss n Fs a, valOf cs ss n Fs b with
      | true, some k, some k' => some (if k = k' then k else .any)
      | _, _, _ => none
    | .Let x v b => if (valOf cs ss n Fs v).isSome then valOf cs ss n (letFacts Fs x v) b else none
    | e => if Inox.FMono.propForm e then some .any else none)
      (if bound Fs e then some .any else none)

/-- `select`, where the construction or its other arguments have values, and its sort no
invariant. -/
def selectKeep (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .ADTSelector (.ADT c tps args) sel =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ _ fields) =>
      Inox.Closures.noInvCtor cs ss c && (pick fields args sel).any (exprEq 1000 · t') &&
        ((valOf cs ss 100 Fs (.ADT c tps args)).isSome || args.all fun a => exprEq 1000 a t' || (valOf cs ss 100 Fs a).isSome)
    | _ => false
  | _ => false

/-- The operands that the evaluation of an expression starts with, in their order. -/
def firstKids : Expr → List Expr
  | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ | .IfExpr a _ _
  | .Let _ a _ | .Assume a _ => [a]
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b => [a, b]
  | .ADT _ _ es | .Tuple es | .FunctionInvocation _ _ es => es
  | .Application f es => f :: es
  | _ => []

mutual
/-- Whether the evaluation of an expression evaluates `a`, after operands that have values: it gets
stuck then, or runs out of fuel, where `a` does. -/
def startsAt (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (a : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => exprEq 1000 e a || startsIn cs ss Fs a n (firstKids e)
termination_by n _ => (n, 0)

/-- `startsAt` of one of the operands `es`, those before which have values. -/
def startsIn (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (a : Expr) :
    Nat → List Expr → Bool
  | _, [] => false
  | n, e :: es => startsAt cs ss Fs a n e || (valOf cs ss 100 Fs e).isSome && startsIn cs ss Fs a n es
termination_by n es => (n, es.length + 1)
end

/-- `bind`, of a value, or of a subterm that the term evaluates after others that have values, to a
variable that is not free in it. -/
def bindKeep (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) : Bool :=
  match t' with
  | .Let x a b => exprEq 1000 b t && ((valOf cs ss 100 Fs a).isSome || startsAt cs ss Fs a 100 t) && !occurs_free x t
  | _ => false

/-- Whether the construction `e` has a value where `u` has one, `n` deep. -/
def valWith (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (u : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => exprEq 1000 e u || (valOf cs ss 100 Fs e).isSome || match e with
    | .ADT c _ es => Inox.Closures.noInvCtor cs ss c && es.all (valWith cs ss Fs u n)
    | .Tuple es => es.all (valWith cs ss Fs u n)
    | _ => false

/-- The subterms of the construction `e` that are not known to have values, `n` deep. -/
def unvalued (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => if (valOf cs ss 100 Fs e).isSome then [] else match e with
    | .ADT _ _ es | .Tuple es => es.flatMap (unvalued cs ss Fs n)
    | e => [e]

/-- The body of a let, where the variable is not free in it and is bound to a value, or to one that
fails only as the body does, or what the variable is bound to, where it is the body. -/
def dropKeep (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Let x a b => exprEq 1000 b (.Variable x) && exprEq 1000 a t' ||
    exprEq 1000 b t' && ((valOf cs ss 100 Fs a).isSome || ((unvalued cs ss Fs 100 a).head?).any fun u =>
      valWith cs ss Fs u 100 a && startsAt cs ss Fs u 100 a && startsAt cs ss Fs u 100 b) &&
      !occurs_free x b
  | _ => false

/-- A let of a term that has a value, whose body is `t'` where the variable is the term. -/
def inlineKeep (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Let x v b => (valOf cs ss 100 Fs v).isSome && (subst x v 1000 b).any (exprEq 1000 · t')
  | _ => false

/-- The checks of the steps that keep the result both ways with some fuel, whatever their rule. A
step that keeps the value of `t` (`keeps`) keeps the result where `t` has a value. -/
def keepCheck (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (keeps : Bool)
    (Fs : List Fact) (t t' : Expr) : Bool :=
  Inox.Steps.Apply.applyCheck fns Fs t t' || selectKeep cs ss Fs t t' || bindKeep cs ss Fs t t' ||
    dropKeep cs ss Fs t t' || inlineKeep cs ss Fs t t' ||
    keeps && (valOf cs ss 100 Fs t).isSome

/-- Whether the step of the rule `rule` that rewrites `t` into `t'` keeps the value, as its rule
says. -/
def valCheck (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (rule : String)
    (Fs : List Fact) (t t' : Expr) : Bool :=
  ruleCheck cs ss rule Fs t t' || Inox.Steps.stepCheck rule Fs t t' ||
    rule == "eta" && Inox.Steps.Eta.etaE fns cs ss false Fs t t'

/-- Whether it keeps the result both ways, as its rule or the shape of `t` says. -/
def bothCheck (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (rule : String)
    (Fs : List Fact) (t t' : Expr) : Bool :=
  rule == "eta" && Inox.Steps.Eta.etaE fns cs ss true Fs t t' ||
    keepCheck fns cs ss (valCheck fns cs ss rule Fs t t') Fs t t'

section
variable {A : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}

local notation "PP" => Program.Program fns cs ss is eqm ft

theorem ofKind_of {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {k : LK} {v : Value}
    (h : Has T Cd k v) : (ofKind k).Of v := by
  cases k <;> simp only [ofKind, VK.Of] <;> cases h <;> exact ⟨_, rfl⟩

theorem ofType_of {T : Ty} {v : Value} (h : OfTy cs ss T v) : (ofType T).Of v := by
  cases T <;> simp only [ofType, VK.Of] <;> cases h <;> exact ⟨_, rfl⟩

theorem factVK_ok {n : Int} {env : Env} {x : Id} {f : Fact} {k : VK} (h : factVK x f = some k)
    (hF : f.Holds (A := A) O PP n env) : ∃ v, lookup_var (env_vars env) x = .Ok v ∧ k.Of v := by
  cases f <;> simp only [factVK, reduceCtorEq] at h
  case kinded K xs =>
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨Cd, hxs, -⟩ := hF
    obtain ⟨w, hw, hh⟩ := hxs _ (Inox.Simplified.mem_of_lookup hk)
    exact ⟨w, hw, ofKind_of hh⟩
  all_goals
    split at h
    · next hx =>
      cases h
      obtain rfl := beq_iff_eq.mp hx
      obtain ⟨w, hw, hh⟩ := hF
      first
        | exact ⟨w, hw, trivial⟩
        | exact ⟨w, hw, ofType_of hh⟩
    · cases h

theorem construct_ok {c : Id} (h : Inox.Closures.noInvCtor cs ss c = true) (tps : List Ty) (n : Int)
    (env : Env) (vs : List Value) : fconstructA A noGraph O PP n env c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  unfold Inox.Closures.noInvCtor at h
  split at h
  · next hc =>
    split at h
    · next hs => simp only [fconstructA, hc, hs]
    · cases h
  · cases h

theorem list_ok {n : Int} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ v, fevalA A noGraph O PP n env e = .Ok v) →
      ∃ vs, feval_listA A noGraph O PP n env es = .Ok vs
  | [], _ => ⟨[], by rw [feval_listA]⟩
  | e :: es, h => by
    obtain ⟨v, hv⟩ := h e List.mem_cons_self
    obtain ⟨vs, hvs⟩ := list_ok fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨v :: vs, by rw [feval_listA, hv, hvs]⟩

theorem and_or_ok {n : Int} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, feval_boolA A noGraph O PP n env e = .Ok b) →
      (∃ b, feval_andA A noGraph O PP n env es = .Ok (.BoolV b)) ∧
        ∃ b, feval_orA A noGraph O PP n env es = .Ok (.BoolV b)
  | [], _ => ⟨⟨true, by rw [feval_andA]⟩, false, by rw [feval_orA]⟩
  | e :: es, h => by
    obtain ⟨b, hb⟩ := h e List.mem_cons_self
    obtain ⟨⟨x, hx⟩, y, hy⟩ := and_or_ok fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [feval_andA, feval_orA, hb]
    cases b <;> simp [hx, hy]

/-- **A term that `valOf` tells has a value of what it says**, where the facts hold. -/
theorem valOf_ok (hA : Inox.FLocal.ALocal A) {n : Int} : ∀ (m : Nat) (Fs : List Fact) (e : Expr) {k : VK} {env : Env},
    valOf cs ss m Fs e = some k → (∀ f ∈ Fs, f.Holds (A := A) O PP n env) →
      ∃ v, fevalA A noGraph O PP n env e = .Ok v ∧ k.Of v
  | 0, _, _, _, _, h, _ => by simp [valOf] at h
  | m + 1, Fs, e, k, env, h, hF => by
    have ih := fun Fs e {k env} => valOf_ok hA (n := n) m Fs e (k := k) (env := env)
    have hi : ∀ {a}, valOf cs ss m Fs a = some .int → ∃ i, fevalA A noGraph O PP n env a = .Ok (.IntV i) :=
      fun h => by obtain ⟨_, hv, i, rfl⟩ := ih _ _ h hF; exact ⟨i, hv⟩
    have hb : ∀ {a}, valOf cs ss m Fs a = some .bool → ∃ b, feval_boolA A noGraph O PP n env a = .Ok b :=
      fun h => by obtain ⟨_, hv, i, rfl⟩ := ih _ _ h hF; exact ⟨i, eval_bool_ok.mpr hv⟩
    have hl : ∀ {es : List Expr}, (es.all fun e => (valOf cs ss m Fs e).isSome) = true →
        ∃ vs, feval_listA A noGraph O PP n env es = .Ok vs := fun h => list_ok fun e he => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h e he)
      obtain ⟨v, hv, -⟩ := ih _ _ hk hF
      exact ⟨v, hv⟩
    unfold valOf at h
    dsimp only at h
    replace h := Option.or_eq_some_iff.mp h
    rcases h with h | ⟨-, h⟩
    swap
    · split at h
      · next hb =>
        cases h
        obtain ⟨f, hf, hb⟩ := List.any_eq_true.mp hb
        cases f <;> simp only [Bool.false_eq_true] at hb
        obtain ⟨w, -, hw⟩ := hF _ hf
        rw [exprEq_eq _ _ _ hb] at hw
        exact ⟨w, hw, trivial⟩
      · cases h
    split at h
    · cases h; exact ⟨_, by rw [fevalA], _, rfl⟩
    · cases h; exact ⟨_, by rw [fevalA], _, rfl⟩
    · cases h; exact ⟨_, by rw [fevalA], trivial⟩
    · next x =>
      have hm : k ∈ Fs.filterMap (factVK x) := by
        rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
        · exact List.mem_of_find?_eq_some h
        · exact List.mem_of_head? h
      obtain ⟨f, hf, hk⟩ := List.mem_filterMap.mp hm
      obtain ⟨v, hv, ho⟩ := factVK_ok hk (hF f hf)
      exact ⟨v, by rw [fevalA]; exact hv, ho⟩
    · obtain ⟨⟨K, k'⟩, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, hv, ⟨Cd, hh, -⟩, -⟩ := kindOf_eval hF _ _ hk
      exact ⟨v, hv, ofKind_of hh⟩
    · next c tps es =>
      split at h
      · next hc =>
        cases h
        rw [Bool.and_eq_true] at hc
        obtain ⟨vs, hvs⟩ := hl hc.2
        exact ⟨_, by simp only [fevalA, hvs]; exact construct_ok hc.1 _ _ _ _, trivial⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        obtain ⟨vs, hvs⟩ := hl hc
        exact ⟨.TupleV vs, by simp only [fevalA, hvs], trivial⟩
      · cases h
    -- integers and comparisons
    iterate 3
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨i, hi1⟩ := hi hc.1
        obtain ⟨j, hj⟩ := hi hc.2
        simp only [fevalA, hi1, hj]
        exact ⟨_, rfl, _, rfl⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        obtain ⟨i, hi1⟩ := hi (of_decide_eq_true hc)
        simp only [fevalA, hi1]
        exact ⟨_, rfl, _, rfl⟩
      · cases h
    iterate 4
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨i, hi1⟩ := hi hc.1
        obtain ⟨j, hj⟩ := hi hc.2
        simp only [fevalA, hi1, hj]
        exact ⟨_, rfl, _, rfl⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        obtain ⟨b, hb⟩ := hb (of_decide_eq_true hc)
        simp only [fevalA, hb]
        exact ⟨_, rfl, _, rfl⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        obtain ⟨⟨b, h⟩, -⟩ := and_or_ok (A := A) (O := O) (fns := fns) (cs := cs) (ss := ss) (is := is) (eqm := eqm)
          (ft := ft) fun e he => hb (of_decide_eq_true (List.all_eq_true.mp hc e he))
        exact ⟨_, by rw [fevalA]; exact h, _, rfl⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        obtain ⟨-, b, h⟩ := and_or_ok (A := A) (O := O) (fns := fns) (cs := cs) (ss := ss) (is := is) (eqm := eqm)
          (ft := ft) fun e he => hb (of_decide_eq_true (List.all_eq_true.mp hc e he))
        exact ⟨_, by rw [fevalA]; exact h, _, rfl⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨x, hx⟩ := hb hc.1
        obtain ⟨y, hy⟩ := hb hc.2
        simp only [fevalA, hx, hy]
        cases x
        · exact ⟨_, rfl, _, rfl⟩
        · exact ⟨_, rfl, _, rfl⟩
      · cases h
    · next c a b =>
      split at h
      · next k1 k2 hc ha hb' =>
        cases h
        obtain ⟨x, hx⟩ := hb (of_decide_eq_true hc)
        obtain ⟨v, hv, h1⟩ := ih _ _ ha hF
        obtain ⟨w, hw, h2⟩ := ih _ _ hb' hF
        simp only [fevalA, hx, hv, hw]
        cases x
        · refine ⟨w, by simp, ?_⟩
          split
          · next hk => rw [hk]; exact h2
          · trivial
        · refine ⟨v, by simp, ?_⟩
          split
          · exact h1
          · trivial
      · cases h
    · next x v b =>
      split at h
      · next hs =>
        obtain ⟨k', hk⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨w, hw, -⟩ := ih _ _ hk hF
        obtain ⟨u, hu, ho⟩ := ih _ _ h (letFacts_hold hA hw hF)
        exact ⟨u, by simp only [fevalA, hw]; exact hu, ho⟩
      · cases h
    · split at h
      · next hp => cases h; exact ⟨_, Inox.FMono.feval_propForm hp, trivial⟩
      · cases h

/-- A list of arguments that have values but for those that are `t'` gets stuck, or runs out of
fuel, as `t'` does. -/
theorem list_noval (hA : Inox.FLocal.ALocal A) {n : Int} {env : Env} {Fs : List Fact} {t' : Expr}
    (hF : ∀ f ∈ Fs, f.Holds (A := A) O PP n env) : ∀ (args : List Expr),
      (∀ a ∈ args, exprEq 1000 a t' = true ∨ (valOf cs ss 100 Fs a).isSome = true) → t' ∈ args →
      (fevalA A noGraph O PP n env t' = .Stuck → feval_listA A noGraph O PP n env args = .Stuck) ∧
      (fevalA A noGraph O PP n env t' = .OutOfFuel → feval_listA A noGraph O PP n env args = .OutOfFuel)
  | [], _, hm => by simp at hm
  | a :: args, hall, hm => by
    by_cases ha : a = t'
    · subst ha
      exact ⟨fun h => by rw [feval_listA, h], fun h => by rw [feval_listA, h]⟩
    · have hv := (hall a List.mem_cons_self).resolve_left fun h => ha (exprEq_eq _ _ _ h)
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hv
      obtain ⟨v, hv, -⟩ := valOf_ok (O := O) hA _ _ _ hk hF
      obtain ⟨h1, h2⟩ := list_noval hA hF args (fun b hb => hall b (List.mem_cons_of_mem _ hb))
        ((List.mem_cons.mp hm).resolve_left fun h => ha h.symm)
      exact ⟨fun h => by rw [feval_listA, hv, h1 h], fun h => by rw [feval_listA, hv, h2 h]⟩

theorem inlineKeep_equiv (hA : Inox.FLocal.ALocal A) {Fs : List Fact} {t t' : Expr}
    (h : inlineKeep cs ss Fs t t' = true) : Equiv (A := A) O PP Fs t t' := by
  intro n env hF
  unfold inlineKeep at h
  split at h
  · next x v b =>
    rw [Bool.and_eq_true] at h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w, hw, -⟩ := valOf_ok hA _ _ _ hk hF
    cases hs : subst x v 1000 b with
    | none => simp [hs] at h
    | some b' =>
      simp only [hs, Option.any_some] at h
      simp only [fevalA, hw]
      rw [subst_eval hw 1000 b b' hs, exprEq_eq _ _ _ h.2]
  · cases h

theorem selectKeep_equiv (hA : Inox.FLocal.ALocal A) {Fs : List Fact} {t t' : Expr}
    (h : selectKeep cs ss Fs t t' = true) : Equiv (A := A) O PP Fs t t' := by
  intro n env hF
  unfold selectKeep at h
  split at h
  · next c tps args sel =>
    split at h
    · next d s fields hl =>
      simp only [Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hc, a, hp, he⟩, hall⟩ := h
      rw [exprEq_eq _ _ _ he] at hp
      rcases hall with hall | hall
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hall
        obtain ⟨w, hw, -⟩ := valOf_ok (O := O) hA _ _ _ hk hF
        cases hvs : feval_listA A noGraph O PP n env args with
        | Ok vs =>
          have hsel := fpick_eq fields args vs sel hvs hp
          simp only [fevalA, hvs, construct_ok hc, hl, ← hsel]
        | Stuck => simp only [fevalA, hvs, reduceCtorEq] at hw
        | OutOfFuel => simp only [fevalA, hvs, reduceCtorEq] at hw
      obtain ⟨h1, h2⟩ := list_noval (O := O) (fns := fns) (is := is) (eqm := eqm) (ft := ft) hA hF args hall
        (pick_mem fields args sel hp)
      cases ht : fevalA A noGraph O PP n env t' with
      | Ok v =>
        obtain ⟨vs, hvs⟩ := list_ok (A := A) (O := O) (fns := fns) (cs := cs) (ss := ss) (is := is) (eqm := eqm)
            (ft := ft) (n := n) (env := env) (es := args) fun b hb => by
          rcases hall b hb with h | h
          · rw [exprEq_eq _ _ _ h]; exact ⟨v, ht⟩
          · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
            obtain ⟨w, hw, -⟩ := valOf_ok (O := O) hA _ _ _ hk hF
            exact ⟨w, hw⟩
        have hsel := fpick_eq fields args vs sel hvs hp
        rw [ht] at hsel
        simp only [fevalA, hvs, construct_ok hc, hl, ← hsel]
      | Stuck => simp only [fevalA, h1 ht]
      | OutOfFuel => simp only [fevalA, h2 ht]
    · cases h
  · cases h

/-- The results of an expression where those of an operand are no values. -/
def Fails (A : Asm) (O : Oracle) (P : Program) (n : Int) (env : Env) (a e : Expr) : Prop :=
  (fevalA A noGraph O P n env a = .Stuck → fevalA A noGraph O P n env e = .Stuck) ∧
    (fevalA A noGraph O P n env a = .OutOfFuel → fevalA A noGraph O P n env e = .OutOfFuel)

theorem startsAt_fails (hA : Inox.FLocal.ALocal A) {n : Int} {env : Env} {Fs : List Fact} {a : Expr}
    (hF : ∀ f ∈ Fs, f.Holds (A := A) O PP n env) : ∀ (m : Nat) (e : Expr),
      startsAt cs ss Fs a m e = true → Fails A O PP n env a e
  | 0, _, h => by simp [startsAt] at h
  | m + 1, e, h => by
    have ih := startsAt_fails (a := a) hA hF m
    -- the first operand that is evaluated to no value gives the result
    have hl : ∀ es : List Expr, startsIn cs ss Fs a m es = true →
        (fevalA A noGraph O PP n env a = .Stuck → feval_listA A noGraph O PP n env es = .Stuck) ∧
        (fevalA A noGraph O PP n env a = .OutOfFuel → feval_listA A noGraph O PP n env es = .OutOfFuel) := by
      intro es
      induction es with
      | nil => intro h; simp [startsIn] at h
      | cons e es il =>
        intro h
        rw [startsIn, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | ⟨hv, h⟩
        · exact ⟨fun hs => by rw [feval_listA, (ih e h).1 hs], fun hs => by rw [feval_listA, (ih e h).2 hs]⟩
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hv
          obtain ⟨v, hv, -⟩ := valOf_ok (O := O) hA _ _ _ hk hF
          exact ⟨fun hs => by rw [feval_listA, hv, (il h).1 hs], fun hs => by rw [feval_listA, hv, (il h).2 hs]⟩
    rw [startsAt, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [exprEq_eq _ _ _ h]; exact ⟨id, id⟩
    have hl := hl _ h
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hl := hl.1 hs
      cases e <;> simp only [firstKids, feval_listA, reduceCtorEq] at hl <;>
        simp only [fevalA, feval_boolA] <;>
        grind
    · have hl := hl.2 hs
      cases e <;> simp only [firstKids, feval_listA, reduceCtorEq] at hl <;>
        simp only [fevalA, feval_boolA] <;>
        grind

theorem let_free (hA : Inox.FLocal.ALocal A) {n : Int} {env : Env} {x : Id} {v : Value} {b : Expr}
    (hx : occurs_free x b = false) :
    fevalA A noGraph O PP n (env_bind env x v) b = fevalA A noGraph O PP n env b := by
  obtain ⟨tys, vars⟩ := env
  refine (Inox.FLocal.flocal_all hA _).1 b (Nat.lt_succ_self _) n tys _ vars fun z hz => ?_
  have hne : x ≠ z := fun h => by rw [← h, hx] at hz; cases hz
  simp only [lookup_var]
  rw [dite_eq_right (Ne.symm hne)]

theorem bindKeep_equiv (hA : Inox.FLocal.ALocal A) {Fs : List Fact} {t t' : Expr}
    (h : bindKeep cs ss Fs t t' = true) : Equiv (A := A) O PP Fs t t' := by
  intro n env hF
  unfold bindKeep at h
  split at h
  · next x a b =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hb, hs⟩, hx⟩ := h
    rw [exprEq_eq _ _ _ hb]
    rcases hs with hs | hs
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨v, hv, -⟩ := valOf_ok (O := O) hA _ _ _ hk hF
      simp only [fevalA, hv]
      exact (let_free hA hx).symm
    have hf := startsAt_fails (O := O) hA hF _ _ hs
    simp only [fevalA]
    cases ha : fevalA A noGraph O PP n env a with
    | Ok v => exact (let_free hA hx).symm
    | Stuck => exact hf.1 ha
    | OutOfFuel => exact hf.2 ha
  · cases h

theorem valWith_ok (hA : Inox.FLocal.ALocal A) {n : Int} {env : Env} {Fs : List Fact} {u : Expr}
    (hF : ∀ f ∈ Fs, f.Holds (A := A) O PP n env) {w : Value} (hu : fevalA A noGraph O PP n env u = .Ok w) :
    ∀ (m : Nat) (e : Expr), valWith cs ss Fs u m e = true → ∃ v, fevalA A noGraph O PP n env e = .Ok v
  | 0, _, h => by simp [valWith] at h
  | m + 1, e, h => by
    have ih := valWith_ok hA hF hu m
    unfold valWith at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · rw [exprEq_eq _ _ _ h]; exact ⟨w, hu⟩
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v, hv, -⟩ := valOf_ok (O := O) hA _ _ _ hk hF
      exact ⟨v, hv⟩
    split at h
    · simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨vs, hvs⟩ := list_ok fun a ha => ih a (h.2 a ha)
      exact ⟨_, by simp only [fevalA, hvs]; exact construct_ok h.1 _ _ _ _⟩
    · obtain ⟨vs, hvs⟩ := list_ok fun a ha => ih a (List.all_eq_true.mp h a ha)
      exact ⟨.TupleV vs, by simp only [fevalA, hvs]⟩
    · cases h

theorem dropKeep_equiv (hA : Inox.FLocal.ALocal A) {Fs : List Fact} {t t' : Expr}
    (h : dropKeep cs ss Fs t t' = true) : Equiv (A := A) O PP Fs t t' := by
  intro n env hF
  unfold dropKeep at h
  split at h
  · next x a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hb, ha⟩ | ⟨⟨hb, hs⟩, hx⟩
    · rw [exprEq_eq _ _ _ hb, ← exprEq_eq _ _ _ ha]
      obtain ⟨tys, vars⟩ := env
      simp only [fevalA]
      cases fevalA A noGraph O PP n (.Env tys vars) a <;> simp [env_bind, env_vars, lookup_var]
    rw [← exprEq_eq _ _ _ hb]
    rcases hs with hs | hs
    swap
    · simp only [Option.any_eq_true, Bool.and_eq_true] at hs
      obtain ⟨u, -, ⟨hw, ha⟩, hb⟩ := hs
      have ha := startsAt_fails (O := O) hA hF _ _ ha
      have hb := startsAt_fails (O := O) hA hF _ _ hb
      cases hu : fevalA A noGraph O PP n env u with
      | Ok w =>
        obtain ⟨v, hv⟩ := valWith_ok (O := O) hA hF hu _ _ hw
        simp only [fevalA, hv]
        exact let_free hA hx
      | Stuck => rw [hb.1 hu]; simp only [fevalA, ha.1 hu]
      | OutOfFuel => rw [hb.2 hu]; simp only [fevalA, ha.2 hu]
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨v, hv, -⟩ := valOf_ok (O := O) hA _ _ _ hk hF
    simp only [fevalA, hv]
    exact let_free hA hx
  · cases h

theorem keepCheck_both (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {keeps : Bool} {Fs : List Fact} {t t' : Expr}
    (hk : keeps = true → Refines (A := A) O PP Fs t t') (h : keepCheck fns cs ss keeps Fs t t' = true) :
    Both A O PP Fs t t' := by
  simp only [keepCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | ⟨h, hv⟩
  · exact Inox.Steps.Apply.applyCheck_both hO hA rfl h
  · exact both_of_equiv (selectKeep_equiv hA h)
  · exact both_of_equiv (bindKeep_equiv hA h)
  · exact both_of_equiv (dropKeep_equiv hA h)
  · exact both_of_equiv (inlineKeep_equiv hA h)
  · obtain ⟨k, hv⟩ := Option.isSome_iff_exists.mp hv
    exact both_of_val hO (hk h) fun n env hF =>
      let ⟨v, hv, _⟩ := valOf_ok hA _ _ _ hv hF
      ⟨n, v, Int.le_refl _, hv⟩

theorem valCheck_refines (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {rule : String} {Fs : List Fact}
    {t t' : Expr} (h : valCheck fns cs ss rule Fs t t' = true) : Refines (A := A) O PP Fs t t' := by
  simp only [valCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · exact ruleCheck_refines hO ⟨_, _, _, _, rfl⟩ h
  · exact Inox.Steps.stepCheck_refines hO hA h
  · exact (Inox.Steps.Eta.etaE_both (As := A) (is := is) (eqm := eqm) (ft := ft) hO hA rfl h.2).1

theorem bothCheck_both (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {rule : String} {Fs : List Fact}
    {t t' : Expr} (h : bothCheck fns cs ss rule Fs t t' = true) : Both A O PP Fs t t' := by
  simp only [bothCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact both_of_equiv
      ((Inox.Steps.Eta.etaE_both (As := A) (is := is) (eqm := eqm) (ft := ft) hO hA rfl h.2).2 rfl)
  · exact keepCheck_both hO hA (valCheck_refines hO hA) h

end

end Inox.Steps.Values
