/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TotalOps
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
# The invariants of the datatypes of the input, as the typing functions of the query state them

An invariant is a function of the input of one value of its datatype. The typing function of the
datatype states it, for each constructor, in terms of the selections of the fields of the value:
`invGen` gives this expression from the body of the invariant, whose calls are inlined, and whose
tests of the constructor of the value have the truth that the constructor gives them. Both have
the same value (`invGen_eval`), which also says that both have one: the conjunct of the typing
function is total, and the invariant holds where the conjunct does.
-/

namespace Inox.Joined

open Inox.Semantics

/-- What a variable of the body of an invariant stands for: the value of the datatype, or a value of
a kind, that an expression of the query gives. -/
inductive ISrc where
  | self
  | prim (e : Expr) (k : ValK)

/-- `e` is the literal `b`. -/
def isLitB (b : Bool) : Expr → Bool
  | .BooleanLiteral c => c == b
  | _ => false

theorem isLitB_eq {b : Bool} {e : Expr} (h : isLitB b e = true) : e = .BooleanLiteral b := by
  cases e <;> simp_all [isLitB]

/-- The conjunction of `es`: `true` where there are none, and `e` where it is alone. -/
def invConj : List Expr → Expr
  | [] => .BooleanLiteral true
  | [e] => e
  | es => .And es

/-- The disjunction of `es`: `false` where there are none, and `e` where it is alone. -/
def invDisj : List Expr → Expr
  | [] => .BooleanLiteral false
  | [e] => e
  | es => .Or es

/-- What `e` stands for, if it is a variable. -/
def invSrc (σ : Id → Option ISrc) : Expr → Option ISrc
  | .Variable x => σ x
  | _ => none

mutual
/-- The expression of the query for the expression `e` of an invariant and its kind: its variables are
those of `σ`, `fl` gives the selections of the value of the datatype and `ts` whether it is of a constructor. The
calls of functions of `fs` are inlined, `n` deep. The operands that a literal decides aren't read. -/
def invGen (fs : List FunDef) (fl : Id → Option (Expr × ValK)) (ts : Id → Bool) :
    Nat → (Id → Option ISrc) → Expr → Option (Expr × ValK)
  | _, σ, .Variable x => match σ x with
    | some (.prim e k) => some (e, k)
    | _ => none
  | _, _, .IntegerLiteral i => some (.IntegerLiteral i, .int)
  | _, _, .BooleanLiteral b => some (.BooleanLiteral b, .bool)
  | _, σ, .ADTSelector (.Variable x) f => match σ x with
    | some .self => fl f
    | _ => none
  | _, σ, .IsConstructor (.Variable x) d => match σ x with
    | some .self => some (.BooleanLiteral (ts d), .bool)
    | _ => none
  | n, σ, .Plus a b => match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.num then some (.Plus a' b', ka) else none
    | _, _ => none
  | n, σ, .Minus a b => match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.num then some (.Minus a' b', ka) else none
    | _, _ => none
  | n, σ, .Times a b => match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.num then some (.Times a' b', ka) else none
    | _, _ => none
  | n, σ, .LessThan a b => match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.ord then some (.LessThan a' b', .bool) else none
    | _, _ => none
  | n, σ, .GreaterThan a b => match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.ord then some (.GreaterThan a' b', .bool) else none
    | _, _ => none
  | n, σ, .LessEquals a b => match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.ord then some (.LessEquals a' b', .bool) else none
    | _, _ => none
  | n, σ, .GreaterEquals a b => match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.ord then some (.GreaterEquals a' b', .bool) else none
    | _, _ => none
  | n, σ, .Equals a b => match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
    | some (a', ka), some (b', kb) =>
      if ka = kb ∧ ka ≠ .other then some (.Equals a' b', .bool) else none
    | _, _ => none
  | n, σ, .Not a => match invGen fs fl ts n σ a with
    | some (.BooleanLiteral b, .bool) => some (.BooleanLiteral !b, .bool)
    | some (a', .bool) => some (.Not a', .bool)
    | _ => none
  | n, σ, .Implies a b => match invGen fs fl ts n σ a with
    | some (a', .bool) =>
      if isLitB false a' then some (.BooleanLiteral true, .bool) else
      match invGen fs fl ts n σ b with
      | some (b', .bool) => some (if isLitB true a' then b' else .Implies a' b', .bool)
      | _ => none
    | _ => none
  | n, σ, .IfExpr c a b => match invGen fs fl ts n σ c with
    | some (c', .bool) =>
      if isLitB true c' then invGen fs fl ts n σ a
      else if isLitB false c' then invGen fs fl ts n σ b
      else match invGen fs fl ts n σ a, invGen fs fl ts n σ b with
      | some (a', ka), some (b', kb) => if ka = kb then some (.IfExpr c' a' b', ka) else none
      | _, _ => none
    | _ => none
  | n, σ, .And es => (invAnd fs fl ts n σ es).map fun es' => (invConj es', .bool)
  | n, σ, .Or es => (invOr fs fl ts n σ es).map fun es' => (invDisj es', .bool)
  | n + 1, σ, .FunctionInvocation f _ as => match lookup_fun fs f with
    | .Ok (.FunDef _ _ ps _ _ body) => match invArgs fs fl ts (n + 1) σ as with
      | some srcs => if ps.length = srcs.length then
          invGen fs fl ts n (fun x => (ps.zip srcs).lookup x) body
        else none
      | none => none
    | _ => none
  | _, _, _ => none
termination_by n _ e => (n, sizeOf e)

/-- The conjuncts of the query for the conjuncts `es` (`invGen`), up to one that is `false`. -/
def invAnd (fs : List FunDef) (fl : Id → Option (Expr × ValK)) (ts : Id → Bool) :
    Nat → (Id → Option ISrc) → List Expr → Option (List Expr)
  | _, _, [] => some []
  | n, σ, e :: es => match invGen fs fl ts n σ e with
    | some (e', .bool) =>
      if isLitB false e' then some [.BooleanLiteral false] else
      (invAnd fs fl ts n σ es).map fun es' => if isLitB true e' then es' else e' :: es'
    | _ => none
termination_by n _ es => (n, sizeOf es)

/-- The disjuncts of the query for the disjuncts `es` (`invGen`), up to one that is `true`. -/
def invOr (fs : List FunDef) (fl : Id → Option (Expr × ValK)) (ts : Id → Bool) :
    Nat → (Id → Option ISrc) → List Expr → Option (List Expr)
  | _, _, [] => some []
  | n, σ, e :: es => match invGen fs fl ts n σ e with
    | some (e', .bool) =>
      if isLitB true e' then some [.BooleanLiteral true] else
      (invOr fs fl ts n σ es).map fun es' => if isLitB false e' then es' else e' :: es'
    | _ => none
termination_by n _ es => (n, sizeOf es)

/-- What the arguments `es` of a call stand for. -/
def invArgs (fs : List FunDef) (fl : Id → Option (Expr × ValK)) (ts : Id → Bool) :
    Nat → (Id → Option ISrc) → List Expr → Option (List ISrc)
  | _, _, [] => some []
  | n, σ, e :: es =>
    match invSrc σ e, invArgs fs fl ts n σ es with
    | some s, some ss => some (s :: ss)
    | none, some ss => match invGen fs fl ts n σ e with
      | some (e', k) => some (.prim e' k :: ss)
      | none => none
    | _, none => none
termination_by n _ es => (n, sizeOf es)
end

section Eval
variable {A : Asm} {G : Graph} {O : Oracle} {Q Ps : Program} {fs : List FunDef}
  {fl : Id → Option (Expr × ValK)} {ts : Id → Bool} {env : Env} {v : Value}

/-- The expression `e'` of the query gives `w`, of the kind `k`, whatever the fuel. -/
def LowV (A : Asm) (G : Graph) (O : Oracle) (Q : Program) (env : Env) (e' : Expr) (k : ValK)
    (w : Value) : Prop := k.has w ∧ ∀ fuel, fevalA A G O Q fuel env e' = .Ok w

/-- The value `w` is what `s` stands for, where the value of the datatype is `v`. -/
def SrcV (A : Asm) (G : Graph) (O : Oracle) (Q : Program) (env : Env) (v : Value) :
    ISrc → Value → Prop
  | .self, w => w = v
  | .prim e k, w => LowV A G O Q env e k w

/-- The variables of `E` have the values that `σ` says that they stand for. -/
def InvEnv (A : Asm) (G : Graph) (O : Oracle) (Q : Program) (env : Env) (v : Value)
    (σ : Id → Option ISrc) (E : Env) : Prop :=
  ∀ x s, σ x = some s → ∃ w, lookup_var (env_vars E) x = .Ok w ∧ SrcV A G O Q env v s w

theorem value_eq_kinds (hO : O.Sound) {k : ValK} (hk : k ≠ .other) {a b : Value} (ha : k.has a)
    (hb : k.has b) : ∃ r, ∀ P fuel, O.value_eq P fuel a b = .Ok r := by
  cases k <;> first
    | exact absurd rfl hk
    | (obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb
       exact ⟨_, fun P fuel => by rw [hO.value_eq]⟩)
    | (obtain ⟨_, _, rfl, _⟩ := ha; obtain ⟨_, _, rfl, _⟩ := hb
       exact ⟨_, fun P fuel => by rw [hO.value_eq]⟩)

/-- What `invGen_eval` says of an expression: the values of the query and of the input are the same. -/
def GenV (A : Asm) (G : Graph) (O : Oracle) (Q Ps : Program) (env E : Env) (e e' : Expr)
    (k : ValK) : Prop :=
  ∃ w, LowV A G O Q env e' k w ∧
    ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel → eval_with O qa Ps true fuel E e = .Ok w

theorem genV_bool {E : Env} {e e' : Expr} (h : GenV A G O Q Ps env E e e' .bool) :
    ∃ b, (∀ fuel, fevalA A G O Q fuel env e' = .Ok (.BoolV b)) ∧
      ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
        eval_with O qa Ps true fuel E e = .Ok (.BoolV b) := by
  obtain ⟨_, ⟨⟨b, rfl⟩, h1⟩, h2⟩ := h
  exact ⟨b, h1, h2⟩

theorem genV_mk {E : Env} {e e' : Expr} {b : Bool}
    (h1 : ∀ fuel, fevalA A G O Q fuel env e' = .Ok (.BoolV b)) {N : Int}
    (h2 : ∀ (qa : Question → Bool) fuel, N ≤ fuel →
      eval_with O qa Ps true fuel E e = .Ok (.BoolV b)) : GenV A G O Q Ps env E e e' .bool :=
  ⟨_, ⟨⟨b, rfl⟩, h1⟩, N, h2⟩

theorem lit_val {b c : Bool} {e : Expr} (h : isLitB b e = true)
    (he : ∀ fuel, fevalA A G O Q fuel env e = .Ok (.BoolV c)) : c = b := by
  cases isLitB_eq h
  have := he 0
  simpa [fevalA] using this.symm

theorem feval_invConj {es : List Expr} {b : Bool}
    (h : ∀ fuel, feval_andA A G O Q fuel env es = .Ok (.BoolV b)) :
    ∀ fuel, fevalA A G O Q fuel env (invConj es) = .Ok (.BoolV b) := by
  intro fuel
  have h := h fuel
  match es with
  | [] => simpa [invConj, feval_andA, fevalA] using h
  | [e] =>
    simp only [invConj]
    simp only [feval_andA, feval_boolA] at h
    cases hv : fevalA A G O Q fuel env e with
    | Ok v =>
      rw [hv] at h
      cases v <;> simp only [reduceCtorEq] at h
      split at h <;> simp_all
    | _ => rw [hv] at h; simp at h
  | e1 :: e2 :: es => simpa only [invConj, fevalA] using h

theorem feval_invDisj {es : List Expr} {b : Bool}
    (h : ∀ fuel, feval_orA A G O Q fuel env es = .Ok (.BoolV b)) :
    ∀ fuel, fevalA A G O Q fuel env (invDisj es) = .Ok (.BoolV b) := by
  intro fuel
  have h := h fuel
  match es with
  | [] => simpa [invDisj, feval_orA, fevalA] using h
  | [e] =>
    simp only [invDisj]
    simp only [feval_orA, feval_boolA] at h
    cases hv : fevalA A G O Q fuel env e with
    | Ok v =>
      rw [hv] at h
      cases v <;> simp only [reduceCtorEq] at h
      split at h <;> simp_all
    | _ => rw [hv] at h; simp at h
  | e1 :: e2 :: es => simpa only [invDisj, fevalA] using h

/-- Two operands of one kind. -/
theorem genV_two {E : Env} {a b a' b' : Expr} {k : ValK} (ha : GenV A G O Q Ps env E a a' k)
    (hb : GenV A G O Q Ps env E b b' k) : ∃ wa wb, k.has wa ∧ k.has wb ∧
      (∀ fuel, fevalA A G O Q fuel env a' = .Ok wa ∧ fevalA A G O Q fuel env b' = .Ok wb) ∧
      ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
        eval_with O qa Ps true fuel E a = .Ok wa ∧ eval_with O qa Ps true fuel E b = .Ok wb := by
  obtain ⟨wa, ⟨ka, la⟩, Na, ea⟩ := ha
  obtain ⟨wb, ⟨kb, lb⟩, Nb, eb⟩ := hb
  exact ⟨wa, wb, ka, kb, fun f => ⟨la f, lb f⟩, max Na Nb, fun qa f hf =>
    ⟨ea qa f (by omega), eb qa f (by omega)⟩⟩

theorem bind_srcs : ∀ {ps : List Id} {srcs : List ISrc} {ws : List Value},
    ps.length = srcs.length → List.Forall₂ (SrcV A G O Q env v) srcs ws →
    ∃ bs, bind_all ps ws = .Ok bs ∧ ∀ x s, (ps.zip srcs).lookup x = some s →
      ∃ w, lookup_var bs x = .Ok w ∧ SrcV A G O Q env v s w
  | [], [], _, _, .nil => ⟨[], rfl, fun _ _ h => by simp at h⟩
  | p :: ps, s :: srcs, _, hl, .cons (b := w) (l₂ := ws) hs hss => by
    obtain ⟨bs, hb, h⟩ := bind_srcs (ps := ps) (by simpa using hl) hss
    refine ⟨.Binding p w :: bs, by simp only [bind_all, hb], fun x s' hx => ?_⟩
    simp only [List.zip_cons_cons, List.lookup_cons] at hx
    simp only [lookup_var]
    by_cases hxp : x = p
    · subst hxp
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      subst hx
      exact ⟨w, by simp, hs⟩
    · rw [show (x == p) = false by simpa using hxp] at hx
      obtain ⟨w', h1, h2⟩ := h x s' hx
      exact ⟨w', by simpa [hxp] using h1, h2⟩

mutual
/-- The expression `e` of the input and that of the query (`invGen`) have the same value, with enough
fuel, where the variables of the input have the values that `σ` says. -/
theorem invGen_eval (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hfl : ∀ f e k, fl f = some (e, k) → ∃ w, LowV A G O Q env e k w ∧
      ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.ADTSelector (.Variable x) f) = .Ok w)
    (hts : ∀ d (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.IsConstructor (.Variable x) d) =
        .Ok (.BoolV (ts d))) :
    ∀ (n : Nat) (σ : Id → Option ISrc) (e e' : Expr) (k : ValK) (E : Env),
      InvEnv A G O Q env v σ E → invGen fs fl ts n σ e = some (e', k) →
        GenV A G O Q (.Program fs cs ss is eqm ft) env E e e' k
  | n, σ, e, e', k, E, hE, h => by
    have ih := fun (a : Expr) (_ : sizeOf a < sizeOf e) a' k' =>
      invGen_eval hO hfl hts n σ a a' k' E hE
    have ihA := fun (es : List Expr) (_ : sizeOf es < sizeOf e) srcs =>
      invArgs_eval hO hfl hts n σ es srcs E hE
    have ihB := fun (m : Nat) (_ : m < n) => invGen_eval hO hfl hts m
    cases e
    case Variable x =>
      simp only [invGen] at h
      split at h
      · next hs =>
        cases h
        obtain ⟨w, hw, hl⟩ := hE x _ hs
        exact ⟨w, hl, 0, fun qa f _ => by simpa only [eval_with] using hw⟩
      · cases h
    case IntegerLiteral i =>
      simp only [invGen, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, ⟨⟨i, rfl⟩, fun f => by simp only [fevalA]⟩, 0, fun qa f _ => by simp only [eval_with]⟩
    case BooleanLiteral i =>
      simp only [invGen, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, ⟨⟨i, rfl⟩, fun f => by simp only [fevalA]⟩, 0, fun qa f _ => by simp only [eval_with]⟩
    case ADTSelector a f =>
      cases a <;> simp only [invGen, reduceCtorEq] at h
      split at h
      · next hs =>
        obtain ⟨w, hw, rfl⟩ := hE _ _ hs
        obtain ⟨w', hl, he⟩ := hfl _ _ _ h
        exact ⟨w', hl, 0, fun qa f _ => he qa f E _ hw⟩
      · cases h
    case IsConstructor a d =>
      cases a <;> simp only [invGen, reduceCtorEq] at h
      split at h
      · next hs =>
        obtain ⟨w, hw, rfl⟩ := hE _ _ hs
        cases h
        exact ⟨_, ⟨⟨_, rfl⟩, fun f => by simp only [fevalA]⟩, 0, fun qa f _ => hts d qa f E _ hw⟩
      · cases h
    case Plus a b =>
      simp only [invGen] at h
      split at h
      · next a' ka b' kb h1 h2 =>
        split at h
        · next hk =>
          obtain ⟨rfl, hk⟩ := hk
          cases h
          obtain ⟨wa, wb, ka, kb, hl, N, he⟩ :=
            genV_two (ih a (by simp; omega) _ _ h1) (ih b (by simp) _ _ h2)
          obtain ⟨w, hw, hkw⟩ := (pk_num hk ka kb).1
          exact ⟨w, ⟨hkw, fun f => by simp only [fevalA, hl f, hw]⟩, N, fun qa f hf => by
            simp only [eval_with, he qa f hf, hw]⟩
        · cases h
      · cases h
    case Minus a b =>
      simp only [invGen] at h
      split at h
      · next a' ka b' kb h1 h2 =>
        split at h
        · next hk =>
          obtain ⟨rfl, hk⟩ := hk
          cases h
          obtain ⟨wa, wb, ka, kb, hl, N, he⟩ :=
            genV_two (ih a (by simp; omega) _ _ h1) (ih b (by simp) _ _ h2)
          obtain ⟨w, hw, hkw⟩ := (pk_num hk ka kb).2.1
          exact ⟨w, ⟨hkw, fun f => by simp only [fevalA, hl f, hw]⟩, N, fun qa f hf => by
            simp only [eval_with, he qa f hf, hw]⟩
        · cases h
      · cases h
    case Times a b =>
      simp only [invGen] at h
      split at h
      · next a' ka b' kb h1 h2 =>
        split at h
        · next hk =>
          obtain ⟨rfl, hk⟩ := hk
          cases h
          obtain ⟨wa, wb, ka, kb, hl, N, he⟩ :=
            genV_two (ih a (by simp; omega) _ _ h1) (ih b (by simp) _ _ h2)
          obtain ⟨w, hw, hkw⟩ := (pk_num hk ka kb).2.2
          exact ⟨w, ⟨hkw, fun f => by simp only [fevalA, hl f, hw]⟩, N, fun qa f hf => by
            simp only [eval_with, he qa f hf, hw]⟩
        · cases h
      · cases h
    case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
      simp only [invGen] at h
      split at h
      · next a' ka b' kb h1 h2 =>
        split at h
        · next hk =>
          obtain ⟨rfl, hk⟩ := hk
          cases h
          obtain ⟨wa, wb, ka, kb, hl, N, he⟩ :=
            genV_two (ih a (by simp; omega) _ _ h1) (ih b (by simp) _ _ h2)
          obtain ⟨r1, w1⟩ := pk_ord hk ka kb
          obtain ⟨r2, w2⟩ := pk_ord hk kb ka
          refine ⟨_, ⟨⟨_, rfl⟩, fun f => by simp only [fevalA, hl f, arith_le, w1, w2]; rfl⟩, N,
            fun qa f hf => by simp only [eval_with, he qa f hf, arith_le, w1, w2]⟩
        · cases h
      · cases h
    case Equals a b =>
      simp only [invGen] at h
      split at h
      · next a' ka b' kb h1 h2 =>
        split at h
        · next hk =>
          obtain ⟨rfl, hk⟩ := hk
          cases h
          obtain ⟨wa, wb, ka, kb, hl, N, he⟩ :=
            genV_two (ih a (by simp; omega) _ _ h1) (ih b (by simp) _ _ h2)
          obtain ⟨r, hr⟩ := value_eq_kinds hO hk ka kb
          exact ⟨_, ⟨⟨r, rfl⟩, fun f => by simp only [fevalA, hl f, hr]⟩, N,
            fun qa f hf => by simp only [eval_with, he qa f hf, hr]⟩
        · cases h
      · cases h
    case Not a =>
      simp only [invGen] at h
      split at h
      · next b h1 =>
        cases h
        obtain ⟨c, h2, N, h3⟩ := genV_bool (ih a (by simp) _ _ h1)
        cases lit_val (b := b) (by simp [isLitB]) h2
        exact genV_mk (b := !b) (fun f => by simp only [fevalA]) (N := N) fun qa f hf => by
          simp only [eval_with, eval_bool_with, h3 qa f hf]
      · next a' h1 =>
        cases h
        obtain ⟨c, h2, N, h3⟩ := genV_bool (ih a (by simp) _ _ h1)
        exact genV_mk (b := !c) (fun f => by simp only [fevalA, feval_boolA, h2]) (N := N) fun qa f hf => by
          simp only [eval_with, eval_bool_with, h3 qa f hf]
      · cases h
    case Implies a b =>
      simp only [invGen] at h
      split at h
      · next a' h1 =>
        obtain ⟨c, h2, N, h3⟩ := genV_bool (ih a (by simp; omega) _ _ h1)
        split at h
        · next hl =>
          cases h
          cases lit_val hl h2
          exact genV_mk (b := true) (fun f => by simp only [fevalA]) (N := N) fun qa f hf => by
            simp [eval_with, eval_bool_with, h3 qa f hf]
        · split at h
          · next b' h4 =>
            cases h
            obtain ⟨d, h5, M, h6⟩ := genV_bool (ih b (by simp) _ _ h4)
            split
            · next hl =>
              cases lit_val hl h2
              exact genV_mk h5 (N := max N M) fun qa f hf => by
                simp [eval_with, eval_bool_with, h3 qa f (by omega), h6 qa f (by omega)]
            · cases c
              · exact genV_mk (b := true) (fun f => by simp [fevalA, feval_boolA, h2]) (N := N)
                  fun qa f hf => by simp [eval_with, eval_bool_with, h3 qa f hf]
              · exact genV_mk (b := d) (fun f => by simp [fevalA, feval_boolA, h2, h5]) (N := max N M)
                  fun qa f hf => by
                    simp [eval_with, eval_bool_with, h3 qa f (by omega), h6 qa f (by omega)]
          · cases h
      · cases h
    case IfExpr c a b =>
      simp only [invGen] at h
      split at h
      · next c' h1 =>
        obtain ⟨d, h2, N, h3⟩ := genV_bool (ih c (by simp; omega) _ _ h1)
        split at h
        · next hl =>
          cases lit_val hl h2
          obtain ⟨w, h5, M, h6⟩ := ih a (by simp; omega) _ _ h
          exact ⟨w, h5, max N M, fun qa f hf => by
            simp [eval_with, eval_bool_with, h3 qa f (by omega), h6 qa f (by omega)]⟩
        · split at h
          · next hl =>
            cases lit_val hl h2
            obtain ⟨w, h5, M, h6⟩ := ih b (by simp) _ _ h
            exact ⟨w, h5, max N M, fun qa f hf => by
              simp [eval_with, eval_bool_with, h3 qa f (by omega), h6 qa f (by omega)]⟩
          · split at h
            · next a' ka b' kb h4 h5 =>
              split at h
              · next hk =>
                subst hk
                cases h
                obtain ⟨wa, wb, ka, kb, hl, M, he⟩ :=
                  genV_two (ih a (by simp; omega) _ _ h4) (ih b (by simp) _ _ h5)
                cases d
                · exact ⟨wb, ⟨kb, fun f => by simp [fevalA, feval_boolA, h2, hl f]⟩, max N M,
                    fun qa f hf => by
                      simp [eval_with, eval_bool_with, h3 qa f (by omega), he qa f (by omega)]⟩
                · exact ⟨wa, ⟨ka, fun f => by simp [fevalA, feval_boolA, h2, hl f]⟩, max N M,
                    fun qa f hf => by
                      simp [eval_with, eval_bool_with, h3 qa f (by omega), he qa f (by omega)]⟩
              · cases h
            · cases h
      · cases h
    case And es =>
      simp only [invGen, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨es', h1, rfl, rfl⟩ := h
      obtain ⟨b, h2, N, h3⟩ := invAnd_eval hO hfl hts n σ es es' E hE h1
      exact genV_mk (feval_invConj h2) (N := N) fun qa f hf => by simp only [eval_with, h3 qa f hf]
    case Or es =>
      simp only [invGen, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨es', h1, rfl, rfl⟩ := h
      obtain ⟨b, h2, N, h3⟩ := invOr_eval hO hfl hts n σ es es' E hE h1
      exact genV_mk (feval_invDisj h2) (N := N) fun qa f hf => by simp only [eval_with, h3 qa f hf]
    case FunctionInvocation f tps as =>
      cases n with
      | zero => simp [invGen] at h
      | succ n =>
        simp only [invGen] at h
        split at h
        · next f0 tparams ps pts r body hlf =>
          split at h
          · next srcs hsr =>
            split at h
            · next hlen =>
              obtain ⟨ws, h1, N, h2⟩ := ihA as (by simp) srcs hsr
              obtain ⟨bs, hb, hbs⟩ : ∃ bs, bind_all ps ws = .Ok bs ∧
                  ∀ x s, (ps.zip srcs).lookup x = some s →
                    ∃ w, lookup_var bs x = .Ok w ∧ SrcV A G O Q env v s w := bind_srcs hlen h1
              obtain ⟨w, h3, M, h4⟩ := ihB n (by omega) _ body e' k
                (.Env (bind_types tparams tps (env_types E)) bs)
                (fun x s hs => by simpa only [env_vars] using hbs x s hs) h
              refine ⟨w, h3, max (max N (M + 1)) 1, fun qa fuel hf => ?_⟩
              simp only [eval_with, h2 qa fuel (by omega)]
              unfold call_with
              rw [dite_eq_right (by omega)]
              simp only [hlf, hb]
              exact h4 qa (fuel - 1) (by omega)
            · cases h
          · cases h
        · cases h
    all_goals simp [invGen] at h
termination_by n _ e => (n, sizeOf e)

theorem invAnd_eval (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hfl : ∀ f e k, fl f = some (e, k) → ∃ w, LowV A G O Q env e k w ∧
      ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.ADTSelector (.Variable x) f) = .Ok w)
    (hts : ∀ d (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.IsConstructor (.Variable x) d) =
        .Ok (.BoolV (ts d))) :
    ∀ (n : Nat) (σ : Id → Option ISrc) (es es' : List Expr) (E : Env),
      InvEnv A G O Q env v σ E → invAnd fs fl ts n σ es = some es' →
        ∃ b, (∀ fuel, feval_andA A G O Q fuel env es' = .Ok (.BoolV b)) ∧
          ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
            eval_and_with O qa (.Program fs cs ss is eqm ft) true fuel E es = .Ok (.BoolV b)
  | n, σ, [], es', E, hE, h => by
    simp only [invAnd, Option.some.injEq] at h
    subst h
    exact ⟨true, fun f => by simp only [feval_andA], 0, fun qa f _ => by simp only [eval_and_with]⟩
  | n, σ, e :: es, es', E, hE, h => by
    simp only [invAnd] at h
    split at h
    · next e' h1 =>
      obtain ⟨c, h2, N, h3⟩ := genV_bool (invGen_eval hO hfl hts n σ e e' _ E hE h1)
      split at h
      · next hl =>
        cases h
        cases lit_val hl h2
        exact ⟨false, fun f => by simp [feval_andA, feval_boolA, fevalA], N, fun qa f hf => by
          simp [eval_and_with, eval_bool_with, h3 qa f hf]⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨es1, h4, rfl⟩ := h
        obtain ⟨b, h5, M, h6⟩ := invAnd_eval hO hfl hts n σ es es1 E hE h4
        split
        · next hl =>
          cases lit_val hl h2
          exact ⟨b, h5, max N M, fun qa f hf => by
            simp [eval_and_with, eval_bool_with, h3 qa f (by omega), h6 qa f (by omega)]⟩
        · cases c
          · exact ⟨false, fun f => by simp [feval_andA, feval_boolA, h2], N, fun qa f hf => by
              simp [eval_and_with, eval_bool_with, h3 qa f hf]⟩
          · exact ⟨b, fun f => by simp [feval_andA, feval_boolA, h2, h5], max N M, fun qa f hf => by
              simp [eval_and_with, eval_bool_with, h3 qa f (by omega), h6 qa f (by omega)]⟩
    · cases h
termination_by n _ es => (n, sizeOf es)

theorem invOr_eval (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hfl : ∀ f e k, fl f = some (e, k) → ∃ w, LowV A G O Q env e k w ∧
      ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.ADTSelector (.Variable x) f) = .Ok w)
    (hts : ∀ d (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.IsConstructor (.Variable x) d) =
        .Ok (.BoolV (ts d))) :
    ∀ (n : Nat) (σ : Id → Option ISrc) (es es' : List Expr) (E : Env),
      InvEnv A G O Q env v σ E → invOr fs fl ts n σ es = some es' →
        ∃ b, (∀ fuel, feval_orA A G O Q fuel env es' = .Ok (.BoolV b)) ∧
          ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
            eval_or_with O qa (.Program fs cs ss is eqm ft) true fuel E es = .Ok (.BoolV b)
  | n, σ, [], es', E, hE, h => by
    simp only [invOr, Option.some.injEq] at h
    subst h
    exact ⟨false, fun f => by simp only [feval_orA], 0, fun qa f _ => by simp only [eval_or_with]⟩
  | n, σ, e :: es, es', E, hE, h => by
    simp only [invOr] at h
    split at h
    · next e' h1 =>
      obtain ⟨c, h2, N, h3⟩ := genV_bool (invGen_eval hO hfl hts n σ e e' _ E hE h1)
      split at h
      · next hl =>
        cases h
        cases lit_val hl h2
        exact ⟨true, fun f => by simp [feval_orA, feval_boolA, fevalA], N, fun qa f hf => by
          simp [eval_or_with, eval_bool_with, h3 qa f hf]⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨es1, h4, rfl⟩ := h
        obtain ⟨b, h5, M, h6⟩ := invOr_eval hO hfl hts n σ es es1 E hE h4
        split
        · next hl =>
          cases lit_val hl h2
          exact ⟨b, h5, max N M, fun qa f hf => by
            simp [eval_or_with, eval_bool_with, h3 qa f (by omega), h6 qa f (by omega)]⟩
        · cases c
          · exact ⟨b, fun f => by simp [feval_orA, feval_boolA, h2, h5], max N M, fun qa f hf => by
              simp [eval_or_with, eval_bool_with, h3 qa f (by omega), h6 qa f (by omega)]⟩
          · exact ⟨true, fun f => by simp [feval_orA, feval_boolA, h2], N, fun qa f hf => by
              simp [eval_or_with, eval_bool_with, h3 qa f hf]⟩
    · cases h
termination_by n _ es => (n, sizeOf es)

theorem invArgs_eval (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hfl : ∀ f e k, fl f = some (e, k) → ∃ w, LowV A G O Q env e k w ∧
      ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.ADTSelector (.Variable x) f) = .Ok w)
    (hts : ∀ d (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.IsConstructor (.Variable x) d) =
        .Ok (.BoolV (ts d))) :
    ∀ (n : Nat) (σ : Id → Option ISrc) (es : List Expr) (srcs : List ISrc) (E : Env),
      InvEnv A G O Q env v σ E → invArgs fs fl ts n σ es = some srcs →
        ∃ ws, List.Forall₂ (SrcV A G O Q env v) srcs ws ∧
          ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
            eval_list_with O qa (.Program fs cs ss is eqm ft) true fuel E es = .Ok ws
  | n, σ, [], srcs, E, hE, h => by
    simp only [invArgs, Option.some.injEq] at h
    subst h
    exact ⟨[], .nil, 0, fun qa f _ => by simp only [eval_list_with]⟩
  | n, σ, e :: es, srcs, E, hE, h => by
    have key : ∀ s ss1, invArgs fs fl ts n σ es = some ss1 → srcs = s :: ss1 →
        (∃ w, SrcV A G O Q env v s w ∧ ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
          eval_with O qa (.Program fs cs ss is eqm ft) true fuel E e = .Ok w) →
        ∃ ws, List.Forall₂ (SrcV A G O Q env v) srcs ws ∧
          ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
            eval_list_with O qa (.Program fs cs ss is eqm ft) true fuel E (e :: es) = .Ok ws := by
      rintro s ss1 h1 rfl ⟨w, hw, N, h2⟩
      obtain ⟨ws, h3, M, h4⟩ := invArgs_eval hO hfl hts n σ es ss1 E hE h1
      exact ⟨w :: ws, .cons hw h3, max N M, fun qa f hf => by
        simp only [eval_list_with, h2 qa f (by omega), h4 qa f (by omega)]⟩
    simp only [invArgs] at h
    split at h
    · next s ss1 h1 h2 =>
      cases h
      refine key _ _ h2 rfl ?_
      unfold invSrc at h1
      split at h1
      · next x =>
        obtain ⟨w, hw, hs⟩ := hE x _ h1
        exact ⟨w, hs, 0, fun qa f _ => by simpa only [eval_with] using hw⟩
      · cases h1
    · next ss1 h1 h2 =>
      split at h
      · next e' k h3 =>
        cases h
        obtain ⟨w, hw, N, h4⟩ := invGen_eval hO hfl hts n σ e e' k E hE h3
        exact key _ _ h2 rfl ⟨w, hw, N, h4⟩
      · cases h
    · cases h
termination_by n _ es => (n, sizeOf es)
end

end Eval

end Inox.Joined
