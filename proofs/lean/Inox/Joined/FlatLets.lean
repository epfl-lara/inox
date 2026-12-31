/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BodySteps
public import Inox.Lowered.Relation
public import Inox.Lowered.Values
public import Inox.Lowered.SubstA
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Lets of the body of a function, put in place

The equation of the query that a function is lowered to has the values of the lets of its body in place.
Under partial functions, such a value may fail or not terminate, as that of a call does, and the body
then does what the value does only where it evaluates the value first. `flatLets` puts in place the lets
whose values the body evaluates before anything that may fail or not terminate (`firstB`), such as those
of
```
if (t.is(Node)) {
  val v1 = get(x, t.left)
  val v2 = get(x, t.right)
  if (t.op == Union) v1 + v2 else if (v1 <= v2) v1 else v2
} else ...
```
where the comparison of `t.op` always has a value: `t` is a `Node` there, whose fields are of the kinds
that its parameter has (`totK`). The results of the body are the same, with the same fuel and with every
graph that answers the selections of the fields of quotients only (`flatLets_eval`), so that the body with
its lets in place may stand for that of the definition next to quotients too (`flatLets_to`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- What `flatLets` reads of the program: its constructors, the kinds of the values of its datatypes,
the constructors of sorts without an equality of their own and of those without an invariant, and the fields that the graph may answer. -/
structure FlatSig where
  cs : List Constructor
  K : KindTab
  ne : Id → Bool
  ni : Id → Bool
  sel : Id → Bool

/-- What is known where an expression is evaluated: the kinds of the values of variables, and the
constructors that they are of. -/
abbrev FlatCtx := List (Id × LK) × List (Id × Id)

/-- What is known of the variables other than `x`. -/
def FlatCtx.drop (Γ : FlatCtx) (x : Id) : FlatCtx :=
  (Γ.1.filter (·.1 != x), Γ.2.filter (·.1 != x))

/-- What is known where the variable `x` is bound: that it has a value. -/
def FlatCtx.bind (Γ : FlatCtx) (x : Id) : FlatCtx :=
  ((x, .any) :: (Γ.drop x).1, (Γ.drop x).2)

/-- What is known where `c` holds. -/
def FlatCtx.given (Γ : FlatCtx) : Expr → FlatCtx
  | .IsConstructor (.Variable y) c => (Γ.1, (y, c) :: Γ.2)
  | .And (.IsConstructor (.Variable y) c :: _) => (Γ.1, (y, c) :: Γ.2)
  | _ => Γ

/-- No constructor of the instance `s` is of a sort with an equality of its own. -/
def FlatSig.plain (F : FlatSig) (s : Id) : Bool :=
  F.cs.all fun | .Constructor c _ _ => (F.K.at c s).isNone || F.ne c

/-- The only constructor of the instance `s`, if it has one constructor. -/
def FlatSig.only (F : FlatSig) (s : Id) : Option Id :=
  match F.cs.filterMap fun | .Constructor c _ _ => if (F.K.at c s).isSome then some c else none with
  | [c] => some c
  | _ => none

/-- The constructor that the values of `e`, of the instance `s`, are of, if it is known. -/
def FlatSig.ctorAt (F : FlatSig) (Γ : FlatCtx) (s : Id) : Expr → Option Id
  | .Variable y => (Γ.2.lookup y).or (F.only s)
  | _ => F.only s

/-- The kind of the values of `e`, where the values of the variables are as `Γ` says and `e` then always
has one, `n` deep. -/
def totK (F : FlatSig) (Γ : FlatCtx) : Nat → Expr → Option LK
  | 0, _ => none
  | n + 1, e => match e with
    | .Variable x => Γ.1.lookup x
    | .IntegerLiteral _ => some .int
    | .BooleanLiteral _ => some .bool
    | .ADTSelector a f => match totK F Γ n a with
      | some (.data s) => match F.ctorAt Γ s a with
        | some c => match lookup_ctor F.cs c, F.K.at c s with
          | .Ok (.Constructor _ _ fs), some ks => if F.sel f then none else Inox.Steps.Exact.fieldKind f fs ks
          | _, _ => none
        | none => none
      | _ => none
    | .IsConstructor a _ => match totK F Γ n a with
      | some (.data _) => some .bool
      | _ => none
    | .Equals a (.ADT c _ []) => match totK F Γ n a with
      | some (.data s) => if F.ni c && F.plain s && (F.K.at c s).all (·.isEmpty) then some .bool else none
      | _ => none
    | .Equals a b => match totK F Γ n a, totK F Γ n b with
      | some .int, some .int | some .bool, some .bool => some .bool
      | _, _ => none
    | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
      match totK F Γ n a, totK F Γ n b with
      | some .int, some .int => some .bool
      | _, _ => none
    | .Plus a b | .Minus a b | .Times a b => match totK F Γ n a, totK F Γ n b with
      | some .int, some .int => some .int
      | _, _ => none
    | .Not a => match totK F Γ n a with
      | some .bool => some .bool
      | _ => none
    | .And [a, b] | .Or [a, b] => match totK F Γ n a, totK F Γ n b with
      | some .bool, some .bool => some .bool
      | _, _ => none
    | _ => none

/-- Whether `e` always has a value, `n` deep: also a construction of a datatype without an invariant, of
operands that have. -/
def totB (F : FlatSig) (Γ : FlatCtx) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (totK F Γ 1000 e).isSome || match e with
    | .ADT c _ es => F.ni c && es.all (totB F Γ n)
    | .Tuple es => es.all (totB F Γ n)
    | _ => false

mutual

/-- Whether `e` evaluates `a` before anything that may fail or not terminate. -/
def firstB (F : FlatSig) (Γ : FlatCtx) (a : Expr) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => exprEq 1000 a e || match e with
    | .Not b | .UMinus b | .ADTSelector b _ | .IsConstructor b _ | .TupleSelect b _
    | .Implies b _ | .Let _ b _ | .Assume b _ | .And (b :: _) | .Or (b :: _) => firstB F Γ a n b
    | .Plus b c | .Minus b c | .Times b c | .Division b c | .Remainder b c | .Modulo b c
    | .LessThan b c | .GreaterThan b c | .LessEquals b c | .GreaterEquals b c | .Equals b c =>
      firstB F Γ a n b || (totK F Γ 1000 b).isSome && firstB F Γ a n c
    | .IfExpr c b d =>
      firstB F Γ a n c || (totK F Γ 1000 c matches some .bool) && firstB F Γ a n b && firstB F Γ a n d
    | .FunctionInvocation _ _ es | .ADT _ _ es | .Tuple es => firstL F Γ a n es
    | .Application f es => firstL F Γ a n (f :: es)
    | _ => false

/-- `firstB` of operands that are evaluated in turn. -/
def firstL (F : FlatSig) (Γ : FlatCtx) (a : Expr) : Nat → List Expr → Bool
  | 0, _ => false
  | _, [] => false
  | n + 1, e :: es => firstB F Γ a n e || totB F Γ 1000 e && firstL F Γ a n es

end

/-- An expression that has no value where `a` has none, for the same reason, `n` deep: the only operand
of a construction that may have none. -/
def lone (F : FlatSig) (Γ : FlatCtx) : Nat → Expr → Expr
  | 0, a => a
  | n + 1, a => match a with
    | .ADT c _ es => if F.ni c then
        match es.filter fun e => !totB F Γ 1000 e with
        | [v] => lone F Γ n v
        | _ => a
      else a
    | .Tuple es => match es.filter fun e => !totB F Γ 1000 e with
      | [v] => lone F Γ n v
      | _ => a
    | a => a

/-- The value of the first let among the operands of the constructions of `e`, `n` deep. -/
def firstLet : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e => match e with
    | .Let _ v _ => some v
    | .ADT _ _ es | .Tuple es => es.findSome? (firstLet n)
    | _ => none

/-- `e` with the lets of the value `a` in place among the operands of its constructions, `n` deep. -/
def placeLets (a : Expr) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e with
    | .ADT c tps es => .ADT c tps (es.map (placeLets a n))
    | .Tuple es => .Tuple (es.map (placeLets a n))
    | .Let x v b => if exprEq 1000 a v then
        match substL x a 1000 b with
        | some b' => placeLets a n b'
        | none => e
      else e
    | e => e

mutual

/-- Whether neither of the constructions `e` and `e1` has a value where `a` has none, for the same reason:
both evaluate `a` before anything else that may fail or not terminate (`firstB`), or before anything else
but operands that they share, such as a call. -/
def failsAlike (F : FlatSig) (Γ : FlatCtx) (a : Expr) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, e, e1 => firstB F Γ a 1000 e && firstB F Γ a 1000 e1 || match e, e1 with
    | .ADT c tps es, .ADT c1 tps1 es1 => decide (c = c1) && tysEqB tps tps1 && failsAlikeL F Γ a n es es1
    | .Tuple es, .Tuple es1 => failsAlikeL F Γ a n es es1
    | _, _ => false

/-- `failsAlike` of operands that are evaluated in turn. -/
def failsAlikeL (F : FlatSig) (Γ : FlatCtx) (a : Expr) : Nat → List Expr → List Expr → Bool
  | 0, _, _ => false
  | n + 1, e :: es, e1 :: es1 => failsAlike F Γ a n e e1 || exprEq 1000 e e1 && failsAlikeL F Γ a n es es1
  | _, _, _ => false

end

/-- The construction `e` with the lets among its operands in place whose values it evaluates first, or after
operands that have no lets, with these lets and without them (`failsAlike`). -/
def flatArgs (F : FlatSig) (Γ : FlatCtx) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match firstLet 1000 e with
    | some a =>
      let e1 := placeLets a 1000 e
      if failsAlike F Γ a 1000 e e1 then flatArgs F Γ n e1 else e
    | none => e

/-- `e` with the lets in place whose values the body evaluates first, `n` deep. -/
def flatLets (F : FlatSig) : Nat → FlatCtx → Expr → Expr
  | 0, _, e => e
  | n + 1, Γ, e => match e with
    | .IfExpr c a b => .IfExpr c (flatLets F n (Γ.given c) a) (flatLets F n Γ b)
    | .Assume p b => .Assume p (flatLets F n Γ b)
    | .PropAssume p b => .PropAssume p (flatLets F n Γ b)
    | .Let x a b =>
      let b1 := flatLets F n (Γ.bind x) b
      match substL x a 1000 b1 with
      | some b2 =>
        if totB F Γ 1000 a || firstB F Γ a 1000 b2 || firstB F Γ (lone F Γ 1000 a) 1000 b2 then b2
        else .Let x a b1
      | none => .Let x a b1
    | e => flatArgs F Γ 1000 e

section
variable {As : Asm} {G : Graph} {O : Oracle} {fns : List FunDef} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : _} {F : FlatSig} {Cd : Vals}

local notation "Pr" => Program.Program fns F.cs ss is eqm ft

/-- What `flatLets` reads is so of the program and the graph. -/
structure FlatSig.Ok (F : FlatSig) (G : Graph) (P : Program) : Prop where
  ctor : ∀ c s tps ks, F.K.kinds c tps = some (s, ks) → F.K.targs s = tps ∧
    ∃ s' fs, lookup_ctor F.cs c = .Ok (.Constructor c s' fs)
  ne : ∀ c, F.ne c = true → sort_equality P c = none
  ni : ∀ c, F.ni c = true → ∃ fs, CtorOf c fs P
  sel : ∀ f, F.sel f = false → G.sel f = none

/-- The variables have values as `Γ` says. -/
def FlatCtx.Holds (Γ : FlatCtx) (K : KindTab) (Cd : Vals) (env : Env) : Prop :=
  (∀ x k, Γ.1.lookup x = some k → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has K.kinds Cd k v) ∧
    ∀ y c, (y, c) ∈ Γ.2 → ∃ tps vs, lookup_var (env_vars env) y = .Ok (.ADTV c tps vs)

theorem lookup_filter_ne {β : Type} {x y : Id} {b : β} : ∀ {l : List (Id × β)},
    (l.filter (·.1 != x)).lookup y = some b → l.lookup y = some b ∧ y ≠ x
  | [], h => by simp at h
  | (z, c) :: l, h => by
    by_cases hz : z = x
    · subst hz
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨h1, h2⟩ := lookup_filter_ne h
      refine ⟨?_, h2⟩
      rw [List.lookup_cons, show (y == z) = false by simpa using h2]
      exact h1
    · rw [List.filter_cons, ite_eq_left (by simpa using hz), List.lookup_cons] at h
      rw [List.lookup_cons]
      split at h
      · next he => cases h; exact ⟨rfl, by simpa [eq_of_beq he] using hz⟩
      · exact lookup_filter_ne h

theorem FlatCtx.Holds.drop {Γ : FlatCtx} {K : KindTab} {env : Env} (h : Γ.Holds K Cd env) (x : Id)
    (v : Value) : (Γ.drop x).Holds K Cd (env_bind env x v) := by
  cases env with | Env tys vars =>
  refine ⟨fun y k hy => ?_, fun y c hy => ?_⟩
  · obtain ⟨hl, hne⟩ := lookup_filter_ne hy
    obtain ⟨w, hw, hk⟩ := h.1 y k hl
    exact ⟨w, by simpa [env_bind, env_vars, lookup_var, hne] using hw, hk⟩
  · obtain ⟨hm, hne⟩ := List.mem_filter.mp hy
    replace hne : y ≠ x := by simpa using hne
    obtain ⟨tps, vs, hw⟩ := h.2 y c hm
    exact ⟨tps, vs, by simpa [env_bind, env_vars, lookup_var, hne] using hw⟩

theorem FlatCtx.Holds.bind {Γ : FlatCtx} {K : KindTab} {env : Env} (h : Γ.Holds K Cd env) (x : Id)
    (v : Value) : (Γ.bind x).Holds K Cd (env_bind env x v) := by
  refine ⟨fun y k hy => ?_, (h.drop x v).2⟩
  simp only [FlatCtx.bind, List.lookup_cons] at hy
  split at hy
  · next he =>
    cases hy
    cases env with | Env tys vars =>
    exact ⟨v, by simp [env_bind, env_vars, lookup_var, eq_of_beq he], .any v⟩
  · exact (h.drop x v).1 y k hy

theorem isCtor_var {fuel : Int} {env : Env} {y c : Id} {P : Program}
    (h : fevalA As G O P fuel env (.IsConstructor (.Variable y) c) = .Ok (.BoolV true)) :
    ∃ tps vs, lookup_var (env_vars env) y = .Ok (.ADTV c tps vs) := by
  simp only [fevalA] at h
  split at h
  · next v hv =>
    split at h
    · next d tps vs =>
      simp only [Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq] at h
      subst h
      exact ⟨tps, vs, hv⟩
    · cases h
  · cases h
  · cases h

theorem FlatCtx.Holds.given {Γ : FlatCtx} {K : KindTab} {env : Env} {P : Program}
    (h : Γ.Holds K Cd env) {fuel : Int} {c : Expr} (hc : feval_boolA As G O P fuel env c = .Ok true) :
    (Γ.given c).Holds K Cd env := by
  have hc' : fevalA As G O P fuel env c = .Ok (.BoolV true) := by
    simp only [feval_boolA] at hc
    split at hc
    · split at hc
      · cases hc; assumption
      · cases hc
    · cases hc
    · cases hc
  have key : ∀ y d, fevalA As G O P fuel env (.IsConstructor (.Variable y) d) = .Ok (.BoolV true) →
      FlatCtx.Holds (Γ.1, (y, d) :: Γ.2) K Cd env := fun y d hd =>
    ⟨h.1, fun z e hz => by
      rcases List.mem_cons.mp hz with he | hz
      · cases he; exact isCtor_var hd
      · exact h.2 z e hz⟩
  unfold FlatCtx.given
  split
  · exact key _ _ hc'
  · refine key _ _ ?_
    rw [fevalA, feval_andA] at hc'
    split at hc'
    · next b hb =>
      cases b with
      | false => simp at hc'
      | true =>
        simp only [feval_boolA] at hb
        split at hb
        · split at hb
          · cases hb; assumption
          · cases hb
        · cases hb
        · cases hb
    · cases hc'
    · cases hc'
  · exact h

/-- The comparison of a value of a datatype whose constructors have no equality of their own with a
construction without fields always has a result. -/
theorem value_eq_const (hO : O.Sound) {P : Program} (hF : F.Ok G P) {s c : Id}
    (hp : F.plain s = true) (hc : (F.K.at c s).all (·.isEmpty) = true) {v : Value}
    (hv : Has F.K.kinds Cd (.data s) v) (tps : List Ty) (fuel : Int) :
    ∃ b, O.value_eq P fuel v (.ADTV c tps []) = .Ok b := by
  cases hv with
  | @data _ d vtps ks vs hd hvs =>
    obtain ⟨ht, s', fs, hl⟩ := hF.ctor _ _ _ _ hd
    have ha := KindTab.at_of hd ht
    have hne : sort_equality P d = none := by
      refine hF.ne d ?_
      have := List.all_eq_true.mp hp _ (lookup_ctor_mem hl).1
      simpa [ha] using this
    rw [hO.value_eq]
    dsimp only
    rw [hne]
    dsimp only
    by_cases hcd : d = c
    · subst hcd
      rw [ha] at hc
      simp only [Option.all_some, List.isEmpty_iff] at hc
      subst hc
      cases hvs
      rw [dite_eq_left rfl]
      exact ⟨_, hO.values_eq P fuel [] []⟩
    · rw [dite_eq_right hcd]; exact ⟨_, rfl⟩

/-- `FlatSig.ctorAt`: the value is of the constructor. -/
theorem FlatSig.Ok.ctorAt (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env} (hΓ : Γ.Holds F.K Cd env)
    {fuel : Int} {a : Expr} {s c : Id} {v : Value} (hv : fevalA As G O Pr fuel env a = .Ok v)
    (hk : Has F.K.kinds Cd (.data s) v) (h : F.ctorAt Γ s a = some c) : ∃ tps vs, v = .ADTV c tps vs := by
  have ho : F.only s = some c → ∃ tps vs, v = .ADTV c tps vs := fun h => by
    cases hk with
    | @data _ d vtps ks vs hd _ =>
      obtain ⟨ht, s', fs, hl⟩ := hF.ctor _ _ _ _ hd
      have hm : d ∈ F.cs.filterMap fun
          | .Constructor c _ _ => if (F.K.at c s).isSome then some c else none :=
        List.mem_filterMap.mpr ⟨_, (lookup_ctor_mem hl).1, by simp [KindTab.at_of hd ht]⟩
      unfold FlatSig.only at h
      split at h
      · next c' hc =>
        cases h
        rw [hc] at hm
        cases List.mem_singleton.mp hm
        exact ⟨_, _, rfl⟩
      · cases h
  unfold FlatSig.ctorAt at h
  split at h
  · next y =>
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨tps, vs, hv'⟩ := hΓ.2 y c (Lowered.mem_of_lookup h)
      rw [fevalA] at hv
      cases hv.symm.trans hv'
      exact ⟨_, _, rfl⟩
    · exact ho h
  · exact ho h

/-- `totK`: the expression has a value, of the kind. -/
theorem totK_eval (hO : O.Sound) (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env}
    (hΓ : Γ.Holds F.K Cd env) (fuel : Int) : ∀ (n : Nat) (e : Expr) {k : LK}, totK F Γ n e = some k →
      ∃ v, fevalA As G O Pr fuel env e = .Ok v ∧ Has F.K.kinds Cd k v
  | 0, _, _, h => by simp [totK] at h
  | n + 1, e, k, h => by
    have ih := fun e {k} (h : totK F Γ n e = some k) => totK_eval hO hF hΓ fuel n e h
    unfold totK at h
    split at h
    · next x =>
      obtain ⟨v, hv, hk⟩ := hΓ.1 x k h
      exact ⟨v, by rw [fevalA]; exact hv, hk⟩
    · cases h; exact ⟨_, by rw [fevalA], .int _⟩
    · cases h; exact ⟨_, by rw [fevalA], .bool _⟩
    · next a f =>
      split at h
      swap
      · cases h
      next s ha =>
      split at h
      swap
      · cases h
      next c hc =>
      obtain ⟨v, hv, hk⟩ := ih a ha
      obtain ⟨tps, vs, rfl⟩ := hF.ctorAt hΓ hv hk hc
      split at h
      · next c0 s0 fs ks hl hks =>
        split at h
        · cases h
        · next hs =>
          cases hk with
          | @data _ _ _ ks' _ hd hvs =>
            obtain ⟨ht, -⟩ := hF.ctor _ _ _ _ hd
            cases (KindTab.at_of hd ht).symm.trans hks
            obtain ⟨w, hw, hkw⟩ := Inox.Steps.Exact.fieldKind_select h hvs
            refine ⟨w, ?_, hkw⟩
            rw [fevalA_select, hv]
            simp only [Graph.select, hF.sel f (by simpa using hs), selectField, hl, hw]
      · cases h
    · next a c =>
      split at h
      · next s ha =>
        cases h
        obtain ⟨v, hv, hk⟩ := ih a ha
        cases hk
        exact ⟨_, by rw [fevalA]; simp only [hv]; rfl, .bool _⟩
      · cases h
    · next a c tps =>
      split at h
      · next s ha =>
        split at h
        · next hp =>
          cases h
          simp only [Bool.and_eq_true] at hp
          obtain ⟨⟨hi, hp⟩, hc⟩ := hp
          obtain ⟨fs, hfs⟩ := hF.ni c hi
          obtain ⟨v, hv, hk⟩ := ih a ha
          obtain ⟨b, hb⟩ := value_eq_const hO hF hp hc hk (erase_all (O.resolve_all (env_types env) tps)) fuel
          refine ⟨.BoolV b, ?_, .bool _⟩
          rw [fevalA, hv, fevalA, feval_listA]
          simp only [construct_of hfs, hb]
        · cases h
      · cases h
    · next a b _ =>
      split at h
      · next ha hb =>
        cases h
        obtain ⟨v, hv, hk⟩ := ih a ha; obtain ⟨w, hw, hk'⟩ := ih b hb
        cases hk; cases hk'
        exact ⟨_, by rw [fevalA]; simp only [hv, hw, hO.value_eq]; rfl, .bool _⟩
      · next ha hb =>
        cases h
        obtain ⟨v, hv, hk⟩ := ih a ha; obtain ⟨w, hw, hk'⟩ := ih b hb
        cases hk; cases hk'
        exact ⟨_, by rw [fevalA]; simp only [hv, hw, hO.value_eq]; rfl, .bool _⟩
      · cases h
    all_goals first
      | (next a b =>
          split at h
          · next ha hb =>
            cases h
            obtain ⟨v, hv, hk⟩ := ih a ha; obtain ⟨w, hw, hk'⟩ := ih b hb
            cases hk; cases hk'
            exact ⟨_, by rw [fevalA]; simp only [hv, hw, arith_lt, arith_le, arith_plus, arith_minus,
              arith_times]; rfl, by constructor⟩
          · cases h)
      | (next a =>
          split at h
          · next ha =>
            cases h
            obtain ⟨v, hv, hk⟩ := ih a ha
            cases hk
            exact ⟨_, by rw [fevalA]; simp only [feval_boolA, hv]; rfl, .bool _⟩
          · cases h)
      | (next a b =>
          split at h
          · next ha hb =>
            cases h
            obtain ⟨v, hv, hk⟩ := ih a ha; obtain ⟨w, hw, hk'⟩ := ih b hb
            cases hk with | bool x => cases hk' with | bool y =>
            cases x <;> cases y <;>
              exact ⟨_, by rw [fevalA]; simp [feval_andA, feval_orA, feval_boolA, hv, hw]; rfl, .bool _⟩
          · cases h)
      | cases h

/-- `totB`: the expression has a value. -/
theorem totB_eval (hO : O.Sound) (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env}
    (hΓ : Γ.Holds F.K Cd env) (fuel : Int) : ∀ (n : Nat) (e : Expr), totB F Γ n e = true →
      ∃ v, fevalA As G O Pr fuel env e = .Ok v
  | 0, _, h => by simp [totB] at h
  | n + 1, e, h => by
    have ihL : ∀ es : List Expr, es.all (totB F Γ n) = true →
        ∃ vs, feval_listA As G O Pr fuel env es = .Ok vs := fun es => by
      induction es with
      | nil => exact fun _ => ⟨_, by rw [feval_listA]⟩
      | cons e es ih =>
        intro h
        rw [List.all_cons, Bool.and_eq_true] at h
        obtain ⟨v, hv⟩ := totB_eval hO hF hΓ fuel n e h.1
        obtain ⟨vs, hvs⟩ := ih h.2
        exact ⟨v :: vs, by simp only [feval_listA, hv, hvs]⟩
    unfold totB at h
    replace h := Bool.or_eq_true_iff.mp h
    rcases h with h | h
    · obtain ⟨_, hk⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v, hv, _⟩ := totK_eval (As := As) hO hF hΓ fuel 1000 _ hk
      exact ⟨v, hv⟩
    split at h
    · next c tps es =>
      rw [Bool.and_eq_true] at h
      obtain ⟨fs, hfs⟩ := hF.ni c h.1
      obtain ⟨vs, hvs⟩ := ihL es h.2
      exact ⟨_, by rw [fevalA, hvs]; exact construct_of hfs _ _ _ _⟩
    · next es =>
      obtain ⟨vs, hvs⟩ := ihL es h
      exact ⟨_, by rw [fevalA, hvs]⟩
    · cases h

/-- The result of an expression that fails, or that runs out of fuel. -/
def noVal {α : Type} : Bool → Result α
  | true => .Stuck
  | false => .OutOfFuel

set_option maxHeartbeats 400000 in
mutual

/-- Where `a` has no value, an expression that evaluates it first has none either, for the same
reason. -/
theorem firstB_eval (hO : O.Sound) (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env}
    (hΓ : Γ.Holds F.K Cd env) {fuel : Int} {a : Expr} {r : Bool}
    (ha : fevalA As G O Pr fuel env a = noVal r) : ∀ (n : Nat) (e : Expr), firstB F Γ a n e = true →
      fevalA As G O Pr fuel env e = noVal r
  | 0, _, h => by simp [firstB] at h
  | n + 1, e, h => by
    unfold firstB at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [← exprEq_eq _ _ _ h]; exact ha
    have ih := fun b hb => firstB_eval hO hF hΓ ha n b hb
    have ihL := fun es hb => firstL_eval hO hF hΓ ha n es hb
    have tot : ∀ {b : Expr}, (totK F Γ 1000 b).isSome = true →
        ∃ v, fevalA As G O Pr fuel env b = .Ok v := fun hb =>
      let ⟨_, hk⟩ := Option.isSome_iff_exists.mp hb
      let ⟨v, hv, _⟩ := totK_eval hO hF hΓ fuel 1000 _ hk
      ⟨v, hv⟩
    cases r <;> simp only [noVal] at ih ihL ⊢ <;> split at h
    all_goals
      first
      | (cases h)
      | (have h1 := ih _ h
         first
         | (rw [fevalA]; simp only [h1])
         | (rw [fevalA]; simp only [feval_boolA, h1])
         | (rw [fevalA, feval_andA]; simp only [feval_boolA, h1])
         | (rw [fevalA, feval_orA]; simp only [feval_boolA, h1]))
      | (have h1 := ihL _ h
         rw [fevalA]; simp only [h1])
      | (have h1 := ihL _ h
         rename_i f es
         rw [feval_listA] at h1
         rw [fevalA]
         cases hf : fevalA As G O Pr fuel env f with
         | Ok v =>
           cases he : feval_listA As G O Pr fuel env es with
           | Ok vs => simp only [hf, he] at h1; cases h1
           | Stuck => simp only [hf, he] at h1; first | rfl | cases h1
           | OutOfFuel => simp only [hf, he] at h1; first | rfl | cases h1
         | Stuck => simp only [hf] at h1; first | rfl | cases h1
         | OutOfFuel => simp only [hf] at h1; first | rfl | cases h1)
      | (simp only [Bool.or_eq_true, Bool.and_eq_true] at h
         rcases h with h | ⟨h, h2⟩
         · have h1 := ih _ h
           first
           | (rw [fevalA]; simp only [h1])
           | (rw [fevalA]; simp only [feval_boolA, h1])
         · first
           | (obtain ⟨v, hv⟩ := tot h
              have h1 := ih _ h2
              rw [fevalA]; simp only [hv, h1]; done)
           | (obtain ⟨h, h3⟩ := h
              split at h
              · next hk =>
                obtain ⟨v, hv, hk⟩ := totK_eval hO hF hΓ fuel 1000 _ hk
                have h1 := ih _ h2
                have h4 := ih _ h3
                cases hk; rename_i b
                rw [fevalA, feval_boolA, hv]
                cases b
                · simpa using h1
                · simpa using h4
              · cases h))

theorem firstL_eval (hO : O.Sound) (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env}
    (hΓ : Γ.Holds F.K Cd env) {fuel : Int} {a : Expr} {r : Bool}
    (ha : fevalA As G O Pr fuel env a = noVal r) : ∀ (n : Nat) (es : List Expr),
      firstL F Γ a n es = true → feval_listA As G O Pr fuel env es = noVal r
  | 0, _, h => by simp [firstL] at h
  | _ + 1, [], h => by simp [firstL] at h
  | n + 1, e :: es, h => by
    simp only [firstL, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h2⟩
    · rw [feval_listA, firstB_eval hO hF hΓ ha n e h]; cases r <;> rfl
    · obtain ⟨v, hv⟩ := totB_eval (As := As) hO hF hΓ fuel 1000 _ h
      rw [feval_listA, hv, firstL_eval hO hF hΓ ha n es h2]; cases r <;> rfl

end

/-- The only one of the expressions that may have no value has none where one of them has none, for the
same reason. -/
theorem lone_list (hO : O.Sound) (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env}
    (hΓ : Γ.Holds F.K Cd env) {fuel : Int} {r : Bool} {v : Expr} : ∀ {es : List Expr},
      (es.filter fun e => !totB F Γ 1000 e) = [v] → feval_listA As G O Pr fuel env es = noVal r →
      fevalA As G O Pr fuel env v = noVal r
  | [], h, _ => by cases h
  | e :: es, h, he => by
    rw [List.filter_cons] at h
    split at h
    · next ht =>
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have hes : ∃ vs, feval_listA As G O Pr fuel env es = .Ok vs := by
        clear he ht
        induction es with
        | nil => exact ⟨_, by rw [feval_listA]⟩
        | cons a es ih =>
          rw [List.filter_cons] at h
          split at h
          · cases h
          · next ha =>
            obtain ⟨w, hw⟩ := totB_eval (As := As) hO hF hΓ fuel 1000 a (by simpa using ha)
            obtain ⟨vs, hvs⟩ := ih h
            exact ⟨w :: vs, by simp only [feval_listA, hw, hvs]⟩
      obtain ⟨vs, hvs⟩ := hes
      cases hv : fevalA As G O Pr fuel env e <;> cases r <;>
        simp only [feval_listA, hv, hvs, noVal, reduceCtorEq] at he ⊢
    · next ht =>
      obtain ⟨w, hw⟩ := totB_eval (As := As) hO hF hΓ fuel 1000 e (by simpa using ht)
      refine lone_list hO hF hΓ h ?_
      cases hvs : feval_listA As G O Pr fuel env es <;> cases r <;>
        simp only [feval_listA, hw, hvs, noVal, reduceCtorEq] at he ⊢

/-- `lone`: the expression has no value where `a` has none, for the same reason. -/
theorem lone_eval (hO : O.Sound) (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env}
    (hΓ : Γ.Holds F.K Cd env) {fuel : Int} {r : Bool} : ∀ (n : Nat) (a : Expr),
      fevalA As G O Pr fuel env a = noVal r → fevalA As G O Pr fuel env (lone F Γ n a) = noVal r
  | 0, _, h => h
  | n + 1, a, h => by
    unfold lone
    split
    · next c tps es =>
      split
      · next hi =>
        split
        · next v hv =>
          refine lone_eval hO hF hΓ n v (lone_list hO hF hΓ hv ?_)
          obtain ⟨fs, hfs⟩ := hF.ni c hi
          rw [fevalA] at h
          cases hvs : feval_listA As G O Pr fuel env es <;> cases r <;>
            simp only [hvs, construct_of hfs, noVal, reduceCtorEq] at h ⊢
        · exact h
      · exact h
    · next es =>
      split
      · next v hv =>
        refine lone_eval hO hF hΓ n v (lone_list hO hF hΓ hv ?_)
        rw [fevalA] at h
        cases hvs : feval_listA As G O Pr fuel env es <;> cases r <;>
          simp only [hvs, noVal, reduceCtorEq] at h ⊢
      · exact h
    · exact h

/-- `placeLets`, where the value of the lets has one. -/
theorem placeLets_eval (hA : Inox.FLocal.ALocal As) {P : Program} {fuel : Int} {env : Env} {a : Expr}
    {w : Value} (ha : fevalA As G O P fuel env a = .Ok w) : ∀ (n : Nat) (e : Expr),
      fevalA As G O P fuel env (placeLets a n e) = fevalA As G O P fuel env e
  | 0, _ => rfl
  | n + 1, e => by
    have hL : ∀ es : List Expr, feval_listA As G O P fuel env (es.map (placeLets a n)) =
        feval_listA As G O P fuel env es := fun es => by
      induction es with
      | nil => rfl
      | cons e es ih => rw [List.map_cons, feval_listA, feval_listA, placeLets_eval hA ha n e, ih]
    unfold placeLets
    split
    · rw [fevalA, fevalA, hL]
    · rw [fevalA, fevalA, hL]
    · next x v b =>
      split
      · next hv =>
        cases exprEq_eq _ _ _ hv
        split
        · next b' hs =>
          rw [placeLets_eval hA ha n b', ← substL_evalA hA ha _ _ _ hs, fevalA, ha]
        · rfl
      · rfl
    · rfl

mutual

/-- Two constructions of `failsAlike` have the same result where `a` has no value, which isn't a value. -/
theorem failsAlike_eval (hO : O.Sound) (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env}
    (hΓ : Γ.Holds F.K Cd env) {fuel : Int} {a : Expr} {r : Bool}
    (ha : fevalA As G O Pr fuel env a = noVal r) : ∀ (n : Nat) (e e1 : Expr), failsAlike F Γ a n e e1 = true →
      fevalA As G O Pr fuel env e = fevalA As G O Pr fuel env e1 ∧ ∀ v, fevalA As G O Pr fuel env e ≠ .Ok v
  | 0, _, _, h => by simp [failsAlike] at h
  | n + 1, e, e1, h => by
    unfold failsAlike at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      rw [firstB_eval hO hF hΓ ha _ _ h.1, firstB_eval hO hF hΓ ha _ _ h.2]
      exact ⟨rfl, fun v => by cases r <;> simp [noVal]⟩
    · split at h
      · next c tps es c1 tps1 es1 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ht⟩, h⟩ := h
        obtain ⟨he, hn⟩ := failsAlikeL_eval hO hF hΓ ha n es es1 h
        cases tysEqB_eq ht
        refine ⟨by rw [fevalA, fevalA, he], fun v hv => ?_⟩
        rw [fevalA] at hv
        cases hl : feval_listA As G O Pr fuel env es with
        | Ok vs => exact hn vs hl
        | Stuck => simp [hl] at hv
        | OutOfFuel => simp [hl] at hv
      · next es es1 =>
        obtain ⟨he, hn⟩ := failsAlikeL_eval hO hF hΓ ha n es es1 h
        refine ⟨by rw [fevalA, fevalA, he], fun v hv => ?_⟩
        rw [fevalA] at hv
        cases hl : feval_listA As G O Pr fuel env es with
        | Ok vs => exact hn vs hl
        | Stuck => simp [hl] at hv
        | OutOfFuel => simp [hl] at hv
      · cases h

theorem failsAlikeL_eval (hO : O.Sound) (hF : F.Ok G Pr) {Γ : FlatCtx} {env : Env}
    (hΓ : Γ.Holds F.K Cd env) {fuel : Int} {a : Expr} {r : Bool}
    (ha : fevalA As G O Pr fuel env a = noVal r) : ∀ (n : Nat) (es es1 : List Expr),
      failsAlikeL F Γ a n es es1 = true →
      feval_listA As G O Pr fuel env es = feval_listA As G O Pr fuel env es1 ∧
        ∀ vs, feval_listA As G O Pr fuel env es ≠ .Ok vs
  | 0, _, _, h => by simp [failsAlikeL] at h
  | _ + 1, [], _, h => by simp [failsAlikeL] at h
  | _ + 1, _ :: _, [], h => by simp [failsAlikeL] at h
  | n + 1, e :: es, e1 :: es1, h => by
    simp only [failsAlikeL, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h2⟩
    · obtain ⟨he, hn⟩ := failsAlike_eval hO hF hΓ ha n e e1 h
      rw [feval_listA, feval_listA, ← he]
      cases hv : fevalA As G O Pr fuel env e with
      | Ok v => exact absurd hv (hn v)
      | Stuck => exact ⟨rfl, fun _ => by simp⟩
      | OutOfFuel => exact ⟨rfl, fun _ => by simp⟩
    · cases exprEq_eq _ _ _ h
      obtain ⟨he, hn⟩ := failsAlikeL_eval hO hF hΓ ha n es es1 h2
      refine ⟨by rw [feval_listA, feval_listA, he], fun vs hv => ?_⟩
      rw [feval_listA] at hv
      cases hl : feval_listA As G O Pr fuel env es with
      | Ok ws => exact hn ws hl
      | Stuck => cases hx : fevalA As G O Pr fuel env e <;> simp [hx, hl] at hv
      | OutOfFuel => cases hx : fevalA As G O Pr fuel env e <;> simp [hx, hl] at hv

end

/-- `flatArgs` has the results of the construction. -/
theorem flatArgs_eval (hO : O.Sound) (hA : Inox.FLocal.ALocal As) (hF : F.Ok G Pr) {Γ : FlatCtx}
    {env : Env} (hΓ : Γ.Holds F.K Cd env) {fuel : Int} : ∀ (n : Nat) (e : Expr),
      fevalA As G O Pr fuel env (flatArgs F Γ n e) = fevalA As G O Pr fuel env e
  | 0, _ => rfl
  | n + 1, e => by
    unfold flatArgs
    split
    · next a _ =>
      simp only
      split
      · next h =>
        rw [flatArgs_eval hO hA hF hΓ n]
        have hn : ∀ r, fevalA As G O Pr fuel env a = noVal r →
            fevalA As G O Pr fuel env (placeLets a 1000 e) = fevalA As G O Pr fuel env e := fun r ha =>
          (failsAlike_eval hO hF hΓ ha _ _ _ h).1.symm
        cases ha : fevalA As G O Pr fuel env a with
        | Ok w => exact placeLets_eval hA ha _ _
        | Stuck => exact hn true ha
        | OutOfFuel => exact hn false ha
      · rfl
    · rfl

/-- The body with its lets in place has the results of the body. -/
theorem flatLets_eval (hO : O.Sound) (hA : Inox.FLocal.ALocal As) (hF : F.Ok G Pr) {fuel : Int} :
    ∀ (n : Nat) (Γ : FlatCtx) (env : Env) (e : Expr), Γ.Holds F.K Cd env →
      fevalA As G O Pr fuel env (flatLets F n Γ e) = fevalA As G O Pr fuel env e
  | 0, _, _, _, _ => rfl
  | n + 1, Γ, env, e, hΓ => by
    unfold flatLets
    split
    · next c a b =>
      rw [fevalA, fevalA]
      cases hc : feval_boolA As G O Pr fuel env c with
      | Ok v =>
        cases v
        · simp [flatLets_eval hO hA hF n Γ env b hΓ]
        · simp [flatLets_eval hO hA hF n _ env a (hΓ.given hc)]
      | Stuck => rfl
      | OutOfFuel => rfl
    · next p b => rw [fevalA, fevalA, flatLets_eval hO hA hF n Γ env b hΓ]
    · next p b => rw [fevalA, fevalA, flatLets_eval hO hA hF n Γ env b hΓ]
    · next x a b =>
      have hb : ∀ v, fevalA As G O Pr fuel (env_bind env x v) (flatLets F n (Γ.bind x) b) =
          fevalA As G O Pr fuel (env_bind env x v) b := fun v =>
        flatLets_eval hO hA hF n _ _ b (hΓ.bind x v)
      have hL : fevalA As G O Pr fuel env (.Let x a (flatLets F n (Γ.bind x) b)) =
          fevalA As G O Pr fuel env (.Let x a b) := by
        rw [fevalA, fevalA]
        split
        · exact hb _
        · rfl
        · rfl
      simp only
      split
      · next b2 hs =>
        split
        · next hf =>
          rw [← hL]
          have hn : ∀ r, fevalA As G O Pr fuel env a = noVal r →
              fevalA As G O Pr fuel env b2 = noVal r := fun r ha => by
            simp only [Bool.or_eq_true] at hf
            rcases hf with (hf | hf) | hf
            · obtain ⟨v, hv⟩ := totB_eval (As := As) hO hF hΓ fuel 1000 a hf
              rw [hv] at ha
              cases r <;> cases ha
            · exact firstB_eval hO hF hΓ ha _ _ hf
            · exact firstB_eval hO hF hΓ (lone_eval hO hF hΓ _ _ ha) _ _ hf
          cases ha : fevalA As G O Pr fuel env a with
          | Ok v => rw [← substL_evalA hA ha _ _ _ hs, fevalA, ha]
          | Stuck => rw [hn true ha, fevalA, ha]; rfl
          | OutOfFuel => rw [hn false ha, fevalA, ha]; rfl
        · exact hL
      · exact hL
    · exact flatArgs_eval hO hA hF hΓ _ _

/-- The body with its lets in place may stand for that of the definition. -/
theorem flatLets_to (hO : O.Sound) {S : LSig} {Θ : List (Id × Ty)} {params : List Id} {ks : List LK}
    {k : LK} {b b1 : Expr} (hK : F.K = S.tab) (hne : ∀ c, F.ne c = true → sort_equality Pr c = none)
    (hni : ∀ c, F.ni c = true → ∃ fs, CtorOf c fs Pr) (hsel : ∀ f, F.sel f = false → G.sel f = none)
    (n : Nat) (h : BodyTo G O Pr S Θ params ks k b b1) :
    BodyTo G O Pr S Θ params ks k b (flatLets F n (params.zip ks, []) b1) := by
  intro A hA hl hc Cd hPr tys vs bs hv hb hT fuel
  have hF : F.Ok G Pr := ⟨fun c s tps ks h => by
    rw [hK] at h ⊢
    obtain ⟨h1, fs, s', h2⟩ := hc c s tps ks h
    exact ⟨h1, s', fs, h2⟩, hne, hni, hsel⟩
  have hΓ : FlatCtx.Holds (params.zip ks, []) F.K Cd (.Env tys bs) :=
    ⟨fun x k hx => by
      obtain ⟨v, h1, h2⟩ := bind_kind hv hb hx
      exact ⟨v, h1, by rw [hK]; exact h2⟩, fun _ _ h => by cases h⟩
  rw [flatLets_eval (As := A) hO hl hF n _ _ _ hΓ]
  exact h A hA hl hc Cd hPr tys vs bs hv hb hT fuel

end

end Inox.Joined
