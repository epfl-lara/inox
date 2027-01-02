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

/-- The selection `ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)` of components of tuples
from a field `f` of the value of `x`, as `(x, f, ix)`. -/
def selOf : Expr → Option (Id × Id × List Int)
  | .ADTSelector (.Variable x) f => some (x, f, [])
  | .TupleSelect a i => (selOf a).map fun (x, f, ix) => (x, f, ix ++ [i])
  | _ => none

theorem selOf_eq (a : Expr) {x f : Id} {ix : List Int} (h : selOf a = some (x, f, ix)) :
    a = ix.foldl .TupleSelect (.ADTSelector (.Variable x) f) := by
  cases a
  case ADTSelector b g =>
    cases b <;> simp only [selOf, reduceCtorEq] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  case TupleSelect b i =>
    simp only [selOf, Option.map_eq_some_iff] at h
    obtain ⟨⟨x', f', ix'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    rw [selOf_eq b h1, List.foldl_append]; rfl
  all_goals simp [selOf] at h
termination_by sizeOf a

/-- The kinds of the sets and maps that fields hold, of values of kinds. -/
inductive CollK where
  | set (k : ValK)
  | map (k w : ValK)

/-- The values of a kind of collections. -/
def CollK.has : CollK → Value → Prop
  | .set k, v => ∃ T es, v = .SetV T es ∧ ∀ e ∈ es, k.has e
  | .map k w, v => ∃ K V ents d, v = .MapV K V ents d ∧ w.has d ∧
      ∀ e ∈ ents, ∃ a b, e = .MapEntry a b ∧ k.has a ∧ w.has b

/-- The collections of a kind of collections, whatever their members. -/
def CollK.shape : CollK → Value → Prop
  | .set _, v => ∃ T es, v = .SetV T es
  | .map _ _, v => ∃ K V ents d, v = .MapV K V ents d

theorem CollK.shape_of_has {k : CollK} {v : Value} (h : k.has v) : k.shape v := by
  cases k
  · obtain ⟨T, es, rfl, -⟩ := h; exact ⟨T, es, rfl⟩
  · obtain ⟨K, V, ents, d, rfl, -⟩ := h; exact ⟨K, V, ents, d, rfl⟩

/-- The expression of the query for the set or map `e` of an invariant, with its kind: a selection
`fc` of the value of the datatype, or of a component of a tuple that it holds. -/
def invColl (fc : Id → List Int → Option (Expr × CollK)) (σ : Id → Option ISrc) (e : Expr) :
    Option (Expr × CollK) :=
  match selOf e with
  | some (x, f, ix) => match σ x with
    | some .self => fc f ix
    | _ => none
  | none => none

mutual
/-- The expression of the query for the expression `e` of an invariant and its kind: its variables are
those of `σ`, `fl` gives the selections of the value of the datatype and `ts` whether it is of a constructor. The
calls of functions of `fs` are inlined, `n` deep. The operands that a literal decides aren't read. The
sets and maps that fields hold are read by `fc` (`invColl`), in tests of membership and in
applications of maps. -/
def invGen (fs : List FunDef) (fl : Id → List Int → Option (Expr × ValK))
    (fc : Id → List Int → Option (Expr × CollK)) (ts : Id → Bool) :
    Nat → (Id → Option ISrc) → Expr → Option (Expr × ValK)
  | _, σ, .Variable x => match σ x with
    | some (.prim e k) => some (e, k)
    | _ => none
  | _, _, .IntegerLiteral i => some (.IntegerLiteral i, .int)
  | _, _, .BooleanLiteral b => some (.BooleanLiteral b, .bool)
  | _, σ, .ADTSelector (.Variable x) f => match σ x with
    | some .self => fl f []
    | _ => none
  | _, σ, .TupleSelect a i => match selOf a with
    | some (x, f, ix) => match σ x with
      | some .self => fl f (ix ++ [i])
      | _ => none
    | none => none
  | _, σ, .IsConstructor (.Variable x) d => match σ x with
    | some .self => some (.BooleanLiteral (ts d), .bool)
    | _ => none
  | n, σ, .Plus a b => match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.num then some (.Plus a' b', ka) else none
    | _, _ => none
  | n, σ, .Minus a b => match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.num then some (.Minus a' b', ka) else none
    | _, _ => none
  | n, σ, .Times a b => match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.num then some (.Times a' b', ka) else none
    | _, _ => none
  | n, σ, .LessThan a b => match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.ord then some (.LessThan a' b', .bool) else none
    | _, _ => none
  | n, σ, .GreaterThan a b => match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.ord then some (.GreaterThan a' b', .bool) else none
    | _, _ => none
  | n, σ, .LessEquals a b => match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.ord then some (.LessEquals a' b', .bool) else none
    | _, _ => none
  | n, σ, .GreaterEquals a b => match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
    | some (a', ka), some (b', kb) => if ka = kb ∧ ka.ord then some (.GreaterEquals a' b', .bool) else none
    | _, _ => none
  | n, σ, .Equals a b => match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
    | some (a', ka), some (b', kb) =>
      if ka = kb ∧ ka ≠ .other then some (.Equals a' b', .bool) else none
    | _, _ => none
  | n, σ, .Not a => match invGen fs fl fc ts n σ a with
    | some (.BooleanLiteral b, .bool) => some (.BooleanLiteral !b, .bool)
    | some (a', .bool) => some (.Not a', .bool)
    | _ => none
  | n, σ, .Implies a b => match invGen fs fl fc ts n σ a with
    | some (a', .bool) =>
      if isLitB false a' then some (.BooleanLiteral true, .bool) else
      match invGen fs fl fc ts n σ b with
      | some (b', .bool) => some (if isLitB true a' then b' else .Implies a' b', .bool)
      | _ => none
    | _ => none
  | n, σ, .IfExpr c a b => match invGen fs fl fc ts n σ c with
    | some (c', .bool) =>
      if isLitB true c' then invGen fs fl fc ts n σ a
      else if isLitB false c' then invGen fs fl fc ts n σ b
      else match invGen fs fl fc ts n σ a, invGen fs fl fc ts n σ b with
      | some (a', ka), some (b', kb) => if ka = kb then some (.IfExpr c' a' b', ka) else none
      | _, _ => none
    | _ => none
  | n, σ, .And es => (invAnd fs fl fc ts n σ es).map fun es' => (invConj es', .bool)
  | n, σ, .Or es => (invOr fs fl fc ts n σ es).map fun es' => (invDisj es', .bool)
  | n, σ, .ElementOfSet a t => match invGen fs fl fc ts n σ a, invColl fc σ t with
    | some (a', ka), some (t', .set k) =>
      if ka = k ∧ k ≠ .other then some (.ElementOfSet a' t', .bool) else none
    | _, _ => none
  | n, σ, .MapApply m x => match invColl fc σ m, invGen fs fl fc ts n σ x with
    | some (m', .map k w), some (x', kx) =>
      if kx = k ∧ k ≠ .other then some (.MapApply m' x', w) else none
    | _, _ => none
  | n + 1, σ, .FunctionInvocation f _ as => match lookup_fun fs f with
    | .Ok (.FunDef _ _ ps _ _ body) => match invArgs fs fl fc ts (n + 1) σ as with
      | some srcs => if ps.length = srcs.length then
          invGen fs fl fc ts n (fun x => (ps.zip srcs).lookup x) body
        else none
      | none => none
    | _ => none
  | _, _, _ => none
termination_by n _ e => (n, sizeOf e)

/-- The conjuncts of the query for the conjuncts `es` (`invGen`), up to one that is `false`. -/
def invAnd (fs : List FunDef) (fl : Id → List Int → Option (Expr × ValK))
    (fc : Id → List Int → Option (Expr × CollK)) (ts : Id → Bool) :
    Nat → (Id → Option ISrc) → List Expr → Option (List Expr)
  | _, _, [] => some []
  | n, σ, e :: es => match invGen fs fl fc ts n σ e with
    | some (e', .bool) =>
      if isLitB false e' then some [.BooleanLiteral false] else
      (invAnd fs fl fc ts n σ es).map fun es' => if isLitB true e' then es' else e' :: es'
    | _ => none
termination_by n _ es => (n, sizeOf es)

/-- The disjuncts of the query for the disjuncts `es` (`invGen`), up to one that is `true`. -/
def invOr (fs : List FunDef) (fl : Id → List Int → Option (Expr × ValK))
    (fc : Id → List Int → Option (Expr × CollK)) (ts : Id → Bool) :
    Nat → (Id → Option ISrc) → List Expr → Option (List Expr)
  | _, _, [] => some []
  | n, σ, e :: es => match invGen fs fl fc ts n σ e with
    | some (e', .bool) =>
      if isLitB true e' then some [.BooleanLiteral true] else
      (invOr fs fl fc ts n σ es).map fun es' => if isLitB false e' then es' else e' :: es'
    | _ => none
termination_by n _ es => (n, sizeOf es)

/-- What the arguments `es` of a call stand for. -/
def invArgs (fs : List FunDef) (fl : Id → List Int → Option (Expr × ValK))
    (fc : Id → List Int → Option (Expr × CollK)) (ts : Id → Bool) :
    Nat → (Id → Option ISrc) → List Expr → Option (List ISrc)
  | _, _, [] => some []
  | n, σ, e :: es =>
    match invSrc σ e, invArgs fs fl fc ts n σ es with
    | some s, some ss => some (s :: ss)
    | none, some ss => match invGen fs fl fc ts n σ e with
      | some (e', k) => some (.prim e' k :: ss)
      | none => none
    | _, none => none
termination_by n _ es => (n, sizeOf es)
end

section Eval
variable {A : Asm} {G : Graph} {O : Oracle} {Q Ps : Program} {fs : List FunDef}
  {fl : Id → List Int → Option (Expr × ValK)}
  {fc : Id → List Int → Option (Expr × CollK)} {ts : Id → Bool} {env : Env} {v : Value}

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

/-- The expression `e'` of the query gives the collection `w`, a set or a map as `k` says, whatever
the fuel. -/
def CollLowV (A : Asm) (G : Graph) (O : Oracle) (Q : Program) (env : Env) (e' : Expr) (k : CollK)
    (w : Value) : Prop := k.shape w ∧ ∀ fuel, fevalA A G O Q fuel env e' = .Ok w

/-- The elements of a set, or the entries and the default of a map. -/
def mapValParts : Value → Option (List MapEntry × Value)
  | .MapV _ _ xs d => some (xs, d)
  | _ => none

/-- The collection `u` of the input, of the kind `k`, reads as `w` of the query: they have the same
members of the kind of the elements, or the same values at the keys of the kind of the keys, whatever
the program and the fuel. The order of the elements and the types of the collections may differ. -/
def CollSame (O : Oracle) (k : CollK) (u w : Value) : Prop :=
  k.has u ∧ match k with
  | .set e => ∀ x, e.has x → ∀ P fuel,
      O.set_contains P fuel (set_elems u) x = O.set_contains P fuel (set_elems w) x
  | .map e _ => ∀ x, e.has x → ∀ P fuel,
      ((mapValParts u).map fun (xs, d) => O.map_get P fuel xs x d) =
        (mapValParts w).map fun (xs, d) => O.map_get P fuel xs x d

theorem CollSame.refl {O : Oracle} {k : CollK} {w : Value} (h : k.has w) : CollSame O k w w :=
  ⟨h, by cases k <;> exact fun _ _ _ _ => rfl⟩

/-- The set or map `e` of the input reads as that of the query (`invColl`). -/
theorem invColl_eval {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hfc : ∀ f ix e k, fc f ix = some (e, k) → ∃ w, CollLowV A G O Q env e k w ∧
      ∃ u, CollSame O k u w ∧ ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok u)
    {σ : Id → Option ISrc} {E : Env} (hE : InvEnv A G O Q env v σ E) {e e' : Expr} {k : CollK}
    (h : invColl fc σ e = some (e', k)) :
    ∃ w, CollLowV A G O Q env e' k w ∧ ∃ u, CollSame O k u w ∧ ∀ (qa : Question → Bool) fuel,
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E e = .Ok u := by
  unfold invColl at h
  split at h
  · next x f ix hsel =>
    split at h
    · next hs =>
      obtain ⟨w, hw, rfl⟩ := hE _ _ hs
      obtain ⟨w', hl, u, hu, he⟩ := hfc _ _ _ _ h
      refine ⟨w', hl, u, hu, fun qa fuel => ?_⟩
      rw [selOf_eq _ hsel]
      exact he qa fuel E _ hw
    · cases h
  · cases h

theorem set_contains_kind (hO : O.Sound) {k : ValK} (hk : k ≠ .other) {v : Value} (hv : k.has v) :
    ∀ {es : List Value}, (∀ e ∈ es, k.has e) → ∃ b, ∀ P fuel, O.set_contains P fuel es v = .Ok b
  | [], _ => ⟨false, fun P fuel => by rw [hO.set_contains]⟩
  | e :: es, hes => by
    obtain ⟨r, hr⟩ := value_eq_kinds hO hk (hes e (by simp)) hv
    obtain ⟨b, hb⟩ := set_contains_kind hO hk hv (es := es) fun a ha => hes a (by simp [ha])
    cases r
    · exact ⟨b, fun P fuel => by rw [hO.set_contains]; simp [hr, hb]⟩
    · exact ⟨true, fun P fuel => by rw [hO.set_contains]; simp [hr]⟩

theorem map_get_kind (hO : O.Sound) {k w : ValK} (hk : k ≠ .other) {x d : Value} (hx : k.has x)
    (hd : w.has d) : ∀ {ents : List MapEntry}, (∀ e ∈ ents, ∃ a b, e = .MapEntry a b ∧ k.has a ∧ w.has b) →
      ∃ r, w.has r ∧ ∀ P fuel, O.map_get P fuel ents x d = .Ok r
  | [], _ => ⟨d, hd, fun P fuel => by rw [hO.map_get]⟩
  | e :: ents, hes => by
    obtain ⟨a, b, rfl, ha, hb⟩ := hes e (by simp)
    obtain ⟨r, hr⟩ := value_eq_kinds hO hk ha hx
    obtain ⟨r', hr', hg⟩ := map_get_kind hO hk hx hd (ents := ents) fun a ha => hes a (by simp [ha])
    cases r
    · exact ⟨r', hr', fun P fuel => by rw [hO.map_get]; simp [hr, hg]⟩
    · exact ⟨b, hb, fun P fuel => by rw [hO.map_get]; simp [hr]⟩

open Classical in
/-- Values of one kind are equal to `value_eq` when they are equal. -/
theorem value_eq_kinds_dec (hO : O.Sound) {k : ValK} (hk : k ≠ .other) {a b : Value} (ha : k.has a)
    (hb : k.has b) (P : Program) (fuel : Int) : O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  cases k <;> first
    | exact absurd rfl hk
    | (obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rw [hO.value_eq])
    | (obtain ⟨_, _, rfl, _⟩ := ha; obtain ⟨_, _, rfl, _⟩ := hb; rw [hO.value_eq])

open Classical in
/-- A value of a kind is in a set of values of that kind when it is one of them. -/
theorem set_contains_dec (hO : O.Sound) {k : ValK} (hk : k ≠ .other) {v : Value} (hv : k.has v)
    (P : Program) (fuel : Int) :
    ∀ {es : List Value}, (∀ e ∈ es, k.has e) → O.set_contains P fuel es v = .Ok (decide (v ∈ es))
  | [], _ => by rw [hO.set_contains]; simp
  | e :: es, hes => by
    rw [hO.set_contains]
    simp only
    rw [value_eq_kinds_dec hO hk (hes e (by simp)) hv]
    have ih := set_contains_dec hO hk hv P fuel (es := es) fun a ha => hes a (by simp [ha])
    by_cases h : e = v
    · subst h; simp
    · simp [h, ih, Ne.symm h]

/-- Sets of values of a kind with the same members of that kind read the same. -/
theorem collSame_set (hO : O.Sound) {k : ValK} (hk : k ≠ .other) {u w : Value}
    (hu : (CollK.set k).has u) (hw : (CollK.set k).has w)
    (h : ∀ x, k.has x → (x ∈ set_elems u ↔ x ∈ set_elems w)) : CollSame O (.set k) u w := by
  refine ⟨hu, fun x hx P fuel => ?_⟩
  obtain ⟨_, xs, rfl, hxs⟩ := hu
  obtain ⟨_, ys, rfl, hys⟩ := hw
  simp only [set_elems]
  rw [set_contains_dec hO hk hx P fuel hxs, set_contains_dec hO hk hx P fuel hys]
  have := h x hx
  simp only [set_elems] at this
  simp [this]

mutual
/-- The expression `e` of the input and that of the query (`invGen`) have the same value, with enough
fuel, where the variables of the input have the values that `σ` says. -/
theorem invGen_eval (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hfl : ∀ f ix e k, fl f ix = some (e, k) → ∃ w, LowV A G O Q env e k w ∧
      ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok w)
    (hfc : ∀ f ix e k, fc f ix = some (e, k) → ∃ w, CollLowV A G O Q env e k w ∧
      ∃ u, CollSame O k u w ∧ ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok u)
    (hts : ∀ d (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.IsConstructor (.Variable x) d) =
        .Ok (.BoolV (ts d))) :
    ∀ (n : Nat) (σ : Id → Option ISrc) (e e' : Expr) (k : ValK) (E : Env),
      InvEnv A G O Q env v σ E → invGen fs fl fc ts n σ e = some (e', k) →
        GenV A G O Q (.Program fs cs ss is eqm ft) env E e e' k
  | n, σ, e, e', k, E, hE, h => by
    have ih := fun (a : Expr) (_ : sizeOf a < sizeOf e) a' k' =>
      invGen_eval hO hfl hfc hts n σ a a' k' E hE
    have ihA := fun (es : List Expr) (_ : sizeOf es < sizeOf e) srcs =>
      invArgs_eval hO hfl hfc hts n σ es srcs E hE
    have ihB := fun (m : Nat) (_ : m < n) => invGen_eval hO hfl hfc hts m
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
        obtain ⟨w', hl, he⟩ := hfl _ _ _ _ h
        exact ⟨w', hl, 0, fun qa f _ => he qa f E _ hw⟩
      · cases h
    case TupleSelect a i =>
      simp only [invGen] at h
      split at h
      · next x f ix hsel =>
        split at h
        · next hs =>
          obtain ⟨w, hw, rfl⟩ := hE _ _ hs
          obtain ⟨w', hl, he⟩ := hfl _ _ _ _ h
          refine ⟨w', hl, 0, fun qa fuel _ => ?_⟩
          have := he qa fuel E _ hw
          rwa [List.foldl_append, ← selOf_eq _ hsel] at this
        · cases h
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
      obtain ⟨b, h2, N, h3⟩ := invAnd_eval hO hfl hfc hts n σ es es' E hE h1
      exact genV_mk (feval_invConj h2) (N := N) fun qa f hf => by simp only [eval_with, h3 qa f hf]
    case Or es =>
      simp only [invGen, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨es', h1, rfl, rfl⟩ := h
      obtain ⟨b, h2, N, h3⟩ := invOr_eval hO hfl hfc hts n σ es es' E hE h1
      exact genV_mk (feval_invDisj h2) (N := N) fun qa f hf => by simp only [eval_with, h3 qa f hf]
    case ElementOfSet a t =>
      simp only [invGen] at h
      split at h
      · next a' ka t' k h1 h2 =>
        split at h
        · next hk =>
          obtain ⟨rfl, hk⟩ := hk
          cases h
          obtain ⟨wa, ⟨hka, la⟩, N, ea⟩ := ih a (by simp; omega) _ _ h1
          obtain ⟨wt, ⟨⟨T, es, rfl⟩, lt⟩, u, ⟨⟨U, us, rfl, hus⟩, hsame⟩, et⟩ :=
            invColl_eval hfc hE h2
          obtain ⟨b', hb'⟩ := set_contains_kind hO hk hka hus
          have hb := fun P fuel => (hsame wa hka P fuel).symm.trans (hb' P fuel)
          simp only [set_elems] at hb
          exact genV_mk (b := b') (fun f => by simp only [fevalA, feval_setA, la f, lt f, set_elems, hb])
            (N := N) fun qa f hf => by
              simp only [eval_with, eval_set_with, ea qa f hf, et qa f, set_elems, hb']
        · cases h
      · cases h
    case MapApply m x =>
      simp only [invGen] at h
      split at h
      · next m' k w x' kx h1 h2 =>
        split at h
        · next hk =>
          obtain ⟨rfl, hk⟩ := hk
          cases h
          obtain ⟨wm, ⟨⟨K, V, ents, d, rfl⟩, lm⟩, u,
            ⟨⟨K', V', ents', d', rfl, hd, hents⟩, hsame⟩, em⟩ := invColl_eval hfc hE h1
          obtain ⟨wx, ⟨hkx, lx⟩, N, ex⟩ := ih x (by simp) _ _ h2
          obtain ⟨r, hr, hg'⟩ := map_get_kind hO hk hkx hd hents
          have hg : ∀ P fuel, O.map_get P fuel ents wx d = .Ok r := fun P fuel => by
            have := hsame wx hkx P fuel
            simp only [mapValParts, Option.map_some, Option.some.injEq] at this
            rw [← this, hg']
          exact ⟨r, ⟨hr, fun f => by simp only [fevalA, lm f, lx f, hg]⟩, N, fun qa f hf => by
            simp only [eval_with, em qa f, ex qa f hf, hg']⟩
        · cases h
      · cases h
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
    (hfl : ∀ f ix e k, fl f ix = some (e, k) → ∃ w, LowV A G O Q env e k w ∧
      ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok w)
    (hfc : ∀ f ix e k, fc f ix = some (e, k) → ∃ w, CollLowV A G O Q env e k w ∧
      ∃ u, CollSame O k u w ∧ ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok u)
    (hts : ∀ d (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.IsConstructor (.Variable x) d) =
        .Ok (.BoolV (ts d))) :
    ∀ (n : Nat) (σ : Id → Option ISrc) (es es' : List Expr) (E : Env),
      InvEnv A G O Q env v σ E → invAnd fs fl fc ts n σ es = some es' →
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
      obtain ⟨c, h2, N, h3⟩ := genV_bool (invGen_eval hO hfl hfc hts n σ e e' _ E hE h1)
      split at h
      · next hl =>
        cases h
        cases lit_val hl h2
        exact ⟨false, fun f => by simp [feval_andA, feval_boolA, fevalA], N, fun qa f hf => by
          simp [eval_and_with, eval_bool_with, h3 qa f hf]⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨es1, h4, rfl⟩ := h
        obtain ⟨b, h5, M, h6⟩ := invAnd_eval hO hfl hfc hts n σ es es1 E hE h4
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
    (hfl : ∀ f ix e k, fl f ix = some (e, k) → ∃ w, LowV A G O Q env e k w ∧
      ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok w)
    (hfc : ∀ f ix e k, fc f ix = some (e, k) → ∃ w, CollLowV A G O Q env e k w ∧
      ∃ u, CollSame O k u w ∧ ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok u)
    (hts : ∀ d (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.IsConstructor (.Variable x) d) =
        .Ok (.BoolV (ts d))) :
    ∀ (n : Nat) (σ : Id → Option ISrc) (es es' : List Expr) (E : Env),
      InvEnv A G O Q env v σ E → invOr fs fl fc ts n σ es = some es' →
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
      obtain ⟨c, h2, N, h3⟩ := genV_bool (invGen_eval hO hfl hfc hts n σ e e' _ E hE h1)
      split at h
      · next hl =>
        cases h
        cases lit_val hl h2
        exact ⟨true, fun f => by simp [feval_orA, feval_boolA, fevalA], N, fun qa f hf => by
          simp [eval_or_with, eval_bool_with, h3 qa f hf]⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨es1, h4, rfl⟩ := h
        obtain ⟨b, h5, M, h6⟩ := invOr_eval hO hfl hfc hts n σ es es1 E hE h4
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
    (hfl : ∀ f ix e k, fl f ix = some (e, k) → ∃ w, LowV A G O Q env e k w ∧
      ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok w)
    (hfc : ∀ f ix e k, fc f ix = some (e, k) → ∃ w, CollLowV A G O Q env e k w ∧
      ∃ u, CollSame O k u w ∧ ∀ (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
        eval_with O qa (.Program fs cs ss is eqm ft) true fuel E
          (ix.foldl .TupleSelect (.ADTSelector (.Variable x) f)) = .Ok u)
    (hts : ∀ d (qa : Question → Bool) fuel E x, lookup_var (env_vars E) x = .Ok v →
      eval_with O qa (.Program fs cs ss is eqm ft) true fuel E (.IsConstructor (.Variable x) d) =
        .Ok (.BoolV (ts d))) :
    ∀ (n : Nat) (σ : Id → Option ISrc) (es : List Expr) (srcs : List ISrc) (E : Env),
      InvEnv A G O Q env v σ E → invArgs fs fl fc ts n σ es = some srcs →
        ∃ ws, List.Forall₂ (SrcV A G O Q env v) srcs ws ∧
          ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
            eval_list_with O qa (.Program fs cs ss is eqm ft) true fuel E es = .Ok ws
  | n, σ, [], srcs, E, hE, h => by
    simp only [invArgs, Option.some.injEq] at h
    subst h
    exact ⟨[], .nil, 0, fun qa f _ => by simp only [eval_list_with]⟩
  | n, σ, e :: es, srcs, E, hE, h => by
    have key : ∀ s ss1, invArgs fs fl fc ts n σ es = some ss1 → srcs = s :: ss1 →
        (∃ w, SrcV A G O Q env v s w ∧ ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
          eval_with O qa (.Program fs cs ss is eqm ft) true fuel E e = .Ok w) →
        ∃ ws, List.Forall₂ (SrcV A G O Q env v) srcs ws ∧
          ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
            eval_list_with O qa (.Program fs cs ss is eqm ft) true fuel E (e :: es) = .Ok ws := by
      rintro s ss1 h1 rfl ⟨w, hw, N, h2⟩
      obtain ⟨ws, h3, M, h4⟩ := invArgs_eval hO hfl hfc hts n σ es ss1 E hE h1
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
        obtain ⟨w, hw, N, h4⟩ := invGen_eval hO hfl hfc hts n σ e e' k E hE h3
        exact key _ _ h2 rfl ⟨w, hw, N, h4⟩
      · cases h
    · cases h
termination_by n _ es => (n, sizeOf es)
end

end Eval

end Inox.Joined
