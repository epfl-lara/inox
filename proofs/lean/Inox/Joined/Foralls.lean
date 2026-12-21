/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FLocal
import Inox.LocalTyping
import Inox.Joined.Witnesses
import Inox.Joined.Typings
import Inox.Subst
import Inox.Joined.PropKinds
import Inox.Joined.FalseProps
import Inox.Joined.WitDefs
import Inox.Truth
import Inox.Lowered.Conjuncts
import Inox.ArgTyping
import Inox.Lowered.Split
import Inox.Rules.LamCheck
import Inox.Joined.LamTy

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## Universal quantifiers that hold -/

/-- Whether a witness of the type `T'` is of the type `T`. -/
def witTyEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | _, _ => false

theorem tup_hasV {D : List Data} {Ts : List Ty} (hT : ∀ U ∈ Ts, U = .IntegerType ∨ U = .BooleanType)
    (hf : (findTuple D (trTs D Ts)).isSome) {vs : List Value}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : HasV D (.TupleV vs) (.TupleType Ts) := by
  simp only [HasV, FragTy]
  have hF : ∀ {Us : List Ty}, (∀ U ∈ Us, U = .IntegerType ∨ U = .BooleanType) → FragTys D Us := by
    intro Us hU
    induction Us with
    | nil => trivial
    | cons U Us ih =>
      rcases hU U (by simp) with rfl | rfl <;>
        exact ⟨trivial, ih fun V hV => hU V (List.mem_cons_of_mem _ hV)⟩
  refine ⟨⟨hF hT, hf⟩, ?_⟩
  clear hF hf
  induction h with
  | nil => trivial
  | @cons v U vs Us h1 _ ih =>
    refine ⟨?_, ih fun V hV => hT V (List.mem_cons_of_mem _ hV)⟩
    rcases hT U (by simp) with rfl | rfl <;> cases v <;> simp_all [WitV.WitV0, HasV]

theorem witTyEq_eq {T' T : Ty} (h : witTyEq T' T = true) :
    T' = T ∧ (T = .IntegerType ∨ T = .BooleanType) := by
  unfold witTyEq at h
  split at h <;> simp_all

/-- A variable of the query of the type `T` witnesses a parameter of the type `T'` of tuples of
integers or Booleans, which Logos has a datatype of. -/
def witTupOk (D : List Data) : Ty → Ty → Bool
  | .TupleType Ts', .TupleType Ts => Ts'.length == Ts.length &&
      (Ts'.zip Ts).all (fun p => witTyEq p.1 p.2) &&
      Ts.all (fun T => T matches .IntegerType || T matches .BooleanType) &&
      (findTuple D (trTs D Ts)).isSome
  | _, _ => false

theorem witTupOk_spec {D : List Data} {T' T : Ty} (h : witTupOk D T' T = true) :
    T' = T ∧ ∃ Ts, T = .TupleType Ts ∧
      (∀ U ∈ Ts, U = .IntegerType ∨ U = .BooleanType) ∧ (findTuple D (trTs D Ts)).isSome := by
  unfold witTupOk at h
  split at h
  · next Ts' Ts =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hl, h1⟩, h2⟩, h3⟩ := h
    have h1 : Ts' = Ts := Inox.Lowered.list_eq_of_all (fun _ _ h => (witTyEq_eq h).1) hl h1
    subst h1
    refine ⟨rfl, Ts', rfl, fun U hU => ?_, h3⟩
    have := h2 U hU
    cases U <;> simp_all
  · cases h


/-- The kinds of the components of a tuple of integers or Booleans. -/
def tupKinds : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match witKind T, tupKinds Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- Whether a variable of the query of the type `T'` of tuples of integers or Booleans is of the
type `T`. -/
def witTupEq : Ty → Ty → Bool
  | .TupleType Ts', .TupleType Ts => Ts'.length == Ts.length &&
      (Ts'.zip Ts).all (fun p => witTyEq p.1 p.2)
  | _, _ => false

theorem zip_self_mem {α : Type} : ∀ {l : List α} {a : α}, a ∈ l → (a, a) ∈ l.zip l
  | x :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (zip_self_mem h)

theorem witTupEq_spec {T' T : Ty} (h : witTupEq T' T = true) :
    T' = T ∧ ∃ Ts, T = .TupleType Ts ∧ ∀ U ∈ Ts, U = .IntegerType ∨ U = .BooleanType := by
  unfold witTupEq at h
  split at h
  · next Ts' Ts =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨hl, h1⟩ := h
    have h2 := h1
    have h1 : Ts' = Ts := Inox.Lowered.list_eq_of_all (fun _ _ h => (witTyEq_eq h).1) hl h1
    subst h1
    exact ⟨rfl, Ts', rfl, fun U hU => (witTyEq_eq (h2 (U, U) (zip_self_mem hU))).2⟩
  · cases h

theorem tupKinds_of {Ts : List Ty} (hT : ∀ U ∈ Ts, U = .IntegerType ∨ U = .BooleanType) :
    (tupKinds Ts).isSome = true := by
  induction Ts with
  | nil => rfl
  | cons U Us ih =>
    have ih := ih fun V hV => hT V (List.mem_cons_of_mem _ hV)
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp ih
    rcases hT U (by simp) with rfl | rfl <;> simp [tupKinds, witKind, hks]

theorem tupKinds_spec {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} :
    ∀ {Ts : List Ty} {ks : List LK} {vs : List Value}, tupKinds Ts = some ks →
      List.Forall₂ WitV.WitV0 vs Ts → Has T Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs vs CT
  | [], ks, [], hk, _ => by
    simp only [tupKinds, Option.some.injEq] at hk
    subst hk
    exact ⟨.tupleNil, by simp [VKs]⟩
  | U :: Us, ks, v :: vs, hk, .cons h1 h2 => by
    simp only [tupKinds] at hk
    split at hk
    · next k ks' hk1 hk2 =>
      simp only [Option.some.injEq] at hk
      subst hk
      obtain ⟨b2, b3⟩ := tupKinds_spec (T := T) (Cd := Cd) (K := K) (C := C) hk2 h2
      have : Has T Cd k v ∧ VK K C k v v CT := by
        cases U <;> simp [witKind] at hk1 <;> subst hk1 <;> cases v <;> simp [WitV.WitV0] at h1
        · exact ⟨.int _, vk_prim rfl rfl⟩
        · exact ⟨.prim rfl, vk_prim rfl rfl⟩
      exact ⟨.tupleCons this.1 b2, by simp only [VKs]; exact ⟨this.2, b3⟩⟩
    · cases hk

/-- `Γ` where the variables `ys` of the query, which a quantifier of the query binds, are
shadowed. -/
def shadow (Γ : Id → Option (Expr × LK)) (ys : List Id) : Id → Option (Expr × LK) := fun z =>
  match Γ z with
  | some (.Variable y, k) => if y ∈ ys then none else some (.Variable y, k)
  | some (.IntegerLiteral i, k) => some (.IntegerLiteral i, k)
  | _ => none

/-- The name and the type of a parameter. -/
def pparam : Param → Id × Ty
  | .Param x T => (x, T)

/-- The kind of the values of a parameter of a universal quantifier that a variable of the query
may stand for: the integers, the Booleans, or a sort without type arguments. -/
def uwitKind : Ty → Option LK
  | .ADTType s [] => some (.data s)
  | .TupleType Ts => (tupKinds Ts).map .tuple
  | T => witKind T

/-- The kind of the values of a parameter of the type `T` of a universal quantifier of the input
that a variable of the query may stand for: those of `uwitKind`, or the wrappers that `W` gives
of a type parameter. -/
def pwitKind (W : Id → Option (Id × Id)) : Ty → Option LK
  | .TypeParameter a => (W a).map fun (c, _) => .wrap c
  | .ADTType s (_ :: _) => some (.data s)
  | T => uwitKind T

/-- The variable of the query that `ω` matches with the parameter `x` of the type `T` of a
universal quantifier, where it may stand for it, with its kind. -/
def uwitVar (W : Id → Option (Id × Id)) (ω : List (Id × Id)) (x : Id) (T : Ty) :
    Option (Id × LK) :=
  match ω.lookup x, pwitKind W T with
  | some y, some k => some (y, k)
  | _, _ => none

/-- `Γ` under the parameters `ps` of a universal quantifier: each is the variable of the query
that stands for it, or isn't lowered. -/
def uwctx (Γ : Id → Option (Expr × LK)) (W : Id → Option (Id × Id)) (ω : List (Id × Id)) :
    List Param → Id → Option (Expr × LK)
  | [] => Γ
  | .Param x T :: ps =>
    bindCtx (uwctx Γ W ω ps) x ((uwitVar W ω x T).map fun (y, k) => (.Variable y, k))

/-- Whether a variable of the query of the type `T'` may stand for a parameter of the type
parameter `T`: `T'` is the datatype that `W` gives of its wrappers. -/
def wrapTyOk (W : Id → Option (Id × Id)) : Ty → Ty → Bool
  | .ADTType s' [], .TypeParameter a => match W a with
    | some (_, s) => s == s'
    | none => false
  | _, _ => false

/-- The integer that a value of a wrapper wraps. -/
def unwrapV : Value → Value
  | .ADTV _ _ [v] => v
  | v => v

/-- Whether a variable of the query of the sort `T'` may stand for a parameter of the sort `T`:
`M` matches them. -/
def dataTyOk (M : List (Id × List Ty × Id)) : Ty → Ty → Bool
  | .ADTType s' [], .ADTType s Ts =>
    M.any fun (a, Us, b) => a == s && tyEq 100 (.ADTType s Ts) (.ADTType a Us) && b == s'
  | _, _ => false

/-- Whether a type that is looked up is that of a variable of the query that may stand for a
parameter of the type `T`: the same integers or Booleans, or a sort that `M` matches with it. -/
def tyOk (M : List (Id × List Ty × Id)) (W : Id → Option (Id × Id)) (o : Option Ty) (T : Ty) :
    Bool :=
  match o with
  | some T' => witTyEq T' T || dataTyOk M T' T || wrapTyOk W T' T || witTupEq T' T
  | none => false

/-- A value of the type `T`, of the integers or the Booleans. -/
def dflt : Ty → Value
  | .IntegerType => .IntV 0
  | _ => .BoolV false

/-- The values of the parameters `ps` of a quantifier of the input: the values of the input that
`up` gives of the variables of the query that `ω` matches with them, in `vars`, or defaults. -/
def pick (up : Value → Value) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (vars : List Binding) : List Param → List Value
  | [] => []
  | .Param x T :: ps =>
    (match uwitVar W ω x T with
      | some (y, k) => match lookup_var vars y with
        | .Ok v => if k matches .wrap _ then unwrapV v else up v
        | _ => dflt T
      | none => dflt T) :: pick up W ω vars ps

/-- Whether the parameter `p` of a quantifier of the input is of the integers, the Booleans or a
sort, and matched with a variable of `tps` that may stand for it, which a parameter of a sort
must be. -/
def pickOk (M : List (Id × List Ty × Id)) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) (p : Param) : Bool :=
  (pwitKind W (pparam p).2).isSome && match uwitVar W ω (pparam p).1 (pparam p).2 with
    | some (y, _) => tyOk M W (tps.lookup y) (pparam p).2
    | none => (witKind (pparam p).2).isSome

/-- Whether `e` is the literal `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

theorem isTrueLit_eq {e : Expr} (h : isTrueLit e = true) : e = .BooleanLiteral true := by
  unfold isTrueLit at h; split at h <;> first | rfl | cases h

/-- A chain of refinements of the integers or the Booleans: its base and its refinements,
innermost first. -/
def refChainB : Ty → Option (Ty × List (Id × Expr))
  | .IntegerType => some (.IntegerType, [])
  | .BooleanType => some (.BooleanType, [])
  | .RefinementType y t p => (refChainB t).map fun r => (r.1, r.2 ++ [(y, p)])
  | _ => none

/-- The variables that a predicate of a domain of tuples sees, in order: its name, the index of
its component, from one, and whether it is a Boolean. -/
abbrev Binds := List (Id × Nat × Bool)

/-- Whether a base is the Booleans. -/
def isBoolTy : Ty → Bool
  | .BooleanType => true
  | _ => false

/-- The bases of the components `cs` of a domain of tuples, from the index `i`, and the predicates
of their refinements, with the variables that they see: the names `names` of the components
before them, then their own variable. -/
def domParts (names : Binds) (i : Nat) : List (Option Id × Ty) →
    Option (List Ty × List (Binds × Expr))
  | [] => some ([], [])
  | (n, T) :: cs => match refChainB T with
    | some (b, rs) =>
      match domParts (match n with
          | some y => names ++ [(y, i, isBoolTy b)]
          | none => names) (i + 1) cs with
      | some (bs, parts) =>
        some (b :: bs, rs.map (fun r => (names ++ [(r.1, i, isBoolTy b)], r.2)) ++ parts)
      | none => none
    | none => none

/-- The bases of the components of a type of tuples, maybe dependent, whose components are
refinements of the integers or the Booleans, and the predicates of their refinements
(`domParts`). -/
def tupDom : Ty → Option (List Ty × List (Binds × Expr))
  | .TupleType Ts => domParts [] 1 (Ts.map fun T => (none, T))
  | .SigmaType ps U => domParts [] 1 (ps.map (fun | .Param y T => (some y, T)) ++ [(none, U)])
  | _ => none

/-- The index and the kind of the variable `z` among `bs`, the last one of that name. -/
def bindOf (z : Id) : Binds → Option (Nat × Bool)
  | [] => none
  | (y, i, b) :: bs => match bindOf z bs with
    | some r => some r
    | none => if y == z then some (i, b) else none

/-- `Γ` where the variables `bs` are the selections of their components from the variable `k`
of the query. -/
def selCtx (Γ : Id → Option (Expr × LK)) (k : Id) : Binds → Id → Option (Expr × LK)
  | [] => Γ
  | (y, i, b) :: bs =>
    selCtx (bindCtx Γ y (some (.TupleSelect (.Variable k) (i : Int), if b then .prim else .int)))
      k bs

/-- `env` where the variables `bs` are their components of `vs`. -/
def bindsEnv (env : Env) (vs : List Value) : Binds → Env
  | [] => env
  | (y, i, _) :: bs => bindsEnv (env_bind env y ((vs[i - 1]?).getD (.IntV 0))) vs bs

/-- Whether the variables `bs` are of components of the bases `Ts`, of their kinds. -/
def bindsOk (Ts : List Ty) (bs : Binds) : Bool :=
  bs.all fun (_, i, b) => 1 ≤ i && match Ts[i - 1]? with
    | some .IntegerType => !b
    | some .BooleanType => b
    | _ => false

/-- The kind of the values of a predicate on the variables of the kinds `kd` (`some true` for
the Booleans, `some false` for the integers): `some true` where they are Booleans, `some false`
where they are integers, and `none` where they may be neither. -/
def pureKindL (kd : Id → Option Bool) : Expr → Option Bool
  | .Variable z => kd z
  | .IntegerLiteral _ => some false
  | .BooleanLiteral _ => some true
  | .Plus a b | .Minus a b | .Times a b =>
    if pureKindL kd a == some false && pureKindL kd b == some false then some false else none
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    if pureKindL kd a == some false && pureKindL kd b == some false then some true else none
  | .Equals a b => match pureKindL kd a, pureKindL kd b with
    | some κ, some κ' => if κ == κ' then some true else none
    | _, _ => none
  | .Not a => if pureKindL kd a == some true then some true else none
  | .Implies a b =>
    if pureKindL kd a == some true && pureKindL kd b == some true then some true else none
  | .IfExpr c a b => if pureKindL kd c == some true then
      match pureKindL kd a, pureKindL kd b with
      | some κ, some κ' => if κ == κ' then some κ else none
      | _, _ => none
    else none
  | .And es | .Or es => if es.all (fun e => pureKindL kd e == some true) then some true else none
  | _ => none

mutual
/-- `e`, a predicate of arithmetic and logic, where its variables are renamed by `τ`. -/
def renV (τ : Id → Option Id) : Expr → Option Expr
  | .Variable x => (τ x).map .Variable
  | .IntegerLiteral i => some (.IntegerLiteral i)
  | .BooleanLiteral b => some (.BooleanLiteral b)
  | .Plus a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Plus a' b') | _, _ => none
  | .Minus a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Minus a' b') | _, _ => none
  | .Times a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Times a' b') | _, _ => none
  | .LessThan a b => match renV τ a, renV τ b with
    | some a', some b' => some (.LessThan a' b') | _, _ => none
  | .GreaterThan a b => match renV τ a, renV τ b with
    | some a', some b' => some (.GreaterThan a' b') | _, _ => none
  | .LessEquals a b => match renV τ a, renV τ b with
    | some a', some b' => some (.LessEquals a' b') | _, _ => none
  | .GreaterEquals a b => match renV τ a, renV τ b with
    | some a', some b' => some (.GreaterEquals a' b') | _, _ => none
  | .Equals a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Equals a' b') | _, _ => none
  | .Implies a b => match renV τ a, renV τ b with
    | some a', some b' => some (.Implies a' b') | _, _ => none
  | .Not a => (renV τ a).map .Not
  | .IfExpr c a b => match renV τ c, renV τ a, renV τ b with
    | some c', some a', some b' => some (.IfExpr c' a' b') | _, _, _ => none
  | .And es => (renVL τ es).map .And
  | .Or es => (renVL τ es).map .Or
  | _ => none
def renVL (τ : Id → Option Id) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => match renV τ e, renVL τ es with
    | some e', some es' => some (e' :: es') | _, _ => none
end

/-- The kind of an argument of a call, a variable of the kinds `kd` or an integer literal. -/
def argKd (kd : Id → Option Bool) : Expr → Option Bool
  | .Variable x => kd x
  | .IntegerLiteral _ => some false
  | _ => none

/-- The parameter of `ps` that the variable `x` is passed to, among the arguments `es`. -/
def paramOf (ps : List Id) (es : List Expr) (x : Id) : Option Id :=
  ps.find? fun p => match (ps.zip es).lookup p with
    | some (.Variable y) => y == x
    | _ => false

/-- The kind of the values of `e`, where its variables are of the kinds `kd` and the predicates
`as` hold: a predicate of `pureKindL`, an assumption of one of `as`, or a call, without type
arguments, of a function whose arguments are variables or integer literals and whose body is
of a kind, where its parameters are of the kinds of the arguments and those of `as` that are of
its arguments hold. -/
def evalsB (S : LSig) : Nat → (Id → Option Bool) → List Expr → Expr → Option Bool
  | 0, _, _, _ => none
  | n + 1, kd, as, e => match pureKindL kd e with
    | some κ => some κ
    | none => match e with
      | .Assume c b => if as.any (exprEq 1000 c) then evalsB S n kd as b else none
      | .FunctionInvocation f [] es => match S.inl f with
        | some (ps, body) =>
          if ps.length == es.length && es.all (fun e => (argKd kd e).isSome) then
            evalsB S n (fun p => ((ps.zip es).lookup p).bind (argKd kd))
              (as.filterMap (renV (paramOf ps es))) body
          else none
        | none => none
      | _ => none

/-- Whether the predicate `p` of a refinement, whose variables are of the kinds `kd`, where the
predicates `as` hold, is lowered to the guard `g`, of the same value: one that has a value
(`evalsB`) is lowered to what it is lowered to (`lowersCheck`), and an assumption `assume c b`,
which is `b` where `c` holds, to `(ite c' b' false)`, as the typings of the script define it. -/
def gcheck (S : LSig) (kd : Id → Option Bool) (Γ : Id → Option (Expr × LK)) (as : List Expr)
    (p g : Expr) : Bool :=
  (evalsB S 8 kd as p == some true && lowersCheck S 1000 Γ p g .prim) ||
  (match p, g with
  | .Assume c b, .IfExpr c' b' (.BooleanLiteral false) =>
    gcheck S kd Γ as c c' && gcheck S kd Γ (c :: as) b b'
  | _, _ => false) ||
  -- an assumption of one of `as`, which Inox asserts on its own, lowered to its body
  match p with
  | .Assume c b => as.any (exprEq 1000 c) && gcheck S kd Γ as b g
  | _ => false

/-- The predicate `p` of a refinement, of the variable `z`, as one of the variable `y`. -/
def renTo (y : Id) (zp : Id × Expr) : Option Expr :=
  renV (fun x => if x = zp.1 then some y else none) zp.2

/-- Whether the predicates of a chain of refinements of the integers are lowered to their guards
(`gcheck`), each where the predicates `pre` before it hold, of which their guards `pg` are, where
the guard of each may be checked only where these guards hold (`unwrapGuard`). -/
def chainCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (W : Id → Option (Id × Id))
    (ω : List (Id × Id))
    (k : Id) : List (Id × Expr) → List Expr → List ((Id × Expr) × Expr) → Bool
  | _, _, [] => true
  | pre, pg, ((y, p), gi) :: rest =>
    gcheck S (fun z => if z = y then some false else none)
      (uwctx Γ W ((y, k) :: ω) [.Param y .IntegerType]) (pre.filterMap (renTo y)) p
      (unwrapGuard pg gi) &&
    chainCheck S Γ W ω k (pre ++ [(y, p)]) (pg ++ [gi]) rest

/-- The types `T'` and `T` are the same up to the names of their bound variables, and have no free
variables. -/
def pairNil (T' T : Ty) : Bool :=
  match Inox.Rules.pairTypeFuel 200 [] T' T with
  | some (some []) => true
  | _ => false

/-- Whether `e`, where it holds, is lowered to `b'`, which then holds, where the variables `tps`
of the query, which its quantifiers bind, are the parameters of the quantifiers of `e` that `ω`
matches with them. A quantifier of one parameter may also be lowered to `(=> true b')`, where
`b'` is its body at a variable of `tps`, as Inox lowers a quantifier to its instance at a
skolem, and a call of a function without type arguments to what its body is lowered to. -/
def trueCheck (S : LSig) (M : List (Id × List Ty × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, b' => lowersCheck S 1000 Γ e b' .prim ||
    (match e, b' with
      | .Forall [.Param x _] _, .Implies (.BooleanLiteral true) b'' =>
        tps.any fun (k, _) => trueCheck S M ((x, k) :: ω) tps n Γ e b''
      | .FunctionInvocation f [] es, b' => match S.inl f with
        | some (ps, body) => S.tenv.isEmpty && ps.length == es.length &&
          trueCheck S M ω tps n (inlineCtx Γ ps es) body b'
        | none => false
      | _, _ => false) ||
    (match e, b' with
    | .Forall ps body, b' =>
      ps.all (pickOk M S.wraps ω tps) && trueCheck S M ω tps n (uwctx Γ S.wraps ω ps) body b'
    | .Implies p q, .Or [na, b''] =>
      lowersCheck S 1000 Γ (.Not p) na .any && trueCheck S M ω tps n Γ q b''
    | .Or [a, q], .Or [a', b''] =>
      lowersCheck S 1000 Γ a a' .any && trueCheck S M ω tps n Γ q b''
    | _, _ => false) ||
    -- a quantifier over a refinement of the integers, lowered to one over the integers whose
    -- body is guarded by what the predicate of the refinement is lowered to
    (match e, b' with
    | .Forall [.Param x T] body, .Implies g b'' =>
      match ω.lookup x, refChain T with
      | some k, some rs => pickOk M S.wraps ω tps (.Param x .IntegerType) && !rs.isEmpty &&
          (chainGuards rs g).length == rs.length &&
          chainCheck S Γ S.wraps ω k [] [] (rs.zip (chainGuards rs g)) &&
          trueCheck S M ω tps n (uwctx Γ S.wraps ω [.Param x .IntegerType]) body b''
      | _, _ => false
    | _, _ => false) ||
    -- a quantifier over a refinement of the integers, lowered to one over the integers whose
    -- body is guarded by the typing symbol of its type
    (match e, b' with
    | .Forall [.Param x T] body, .Implies (.FunctionInvocation t [] [.Variable k']) b'' =>
      match ω.lookup x, S.tysI t with
      | some k, some T' => k' == k && (refChain T').isSome && pairNil T' T &&
          pickOk M S.wraps ω tps (.Param x .IntegerType) &&
          trueCheck S M ω tps n (uwctx Γ S.wraps ω [.Param x .IntegerType]) body b''
      | _, _ => false
    | _, _ => false) ||
    -- a quantifier over an instance of a datatype with refined type arguments, lowered to one
    -- over its datatype of Logos whose body is guarded by the call of its typing function
    (match e, b' with
    | .Forall [.Param x T] body, .Implies (.FunctionInvocation g [] [.Variable k']) b'' =>
      match ω.lookup x, typFnOf S.typFns T with
      | some k, some (g0, s') => k' == k && g == g0 &&
          (match tps.lookup k with
            | some T' => tyEq 100 T' (.ADTType s' [])
            | none => false) &&
          (T matches .ADTType _ (_ :: _)) &&
          trueCheck S M ω tps n (uwctx Γ S.wraps ω [.Param x T]) body b''
      | _, _ => false
    | _, _ => false) ||
    -- a quantifier over refinements of the integers by `true`, lowered to one over the integers
    -- without a guard
    (match e with
    | .Forall [.Param x T] body =>
      match ω.lookup x, refChain T with
      | some _, some rs => pickOk M S.wraps ω tps (.Param x .IntegerType) &&
          rs.all (fun a => isTrueLit a.2) &&
          trueCheck S M ω tps n (uwctx Γ S.wraps ω [.Param x .IntegerType]) body b'
      | _, _ => false
    | _ => false) ||
    -- a quantifier over a type of tuples, maybe dependent, of refinements of the integers or the
    -- Booleans, lowered to one over the tuples whose body is guarded by what the predicates of
    -- the refinements are lowered to, at the selections of the components
    (match e, b' with
    | .Forall [.Param x T] body, .Implies g b'' =>
      match ω.lookup x, tupDom T with
      | some k, some (bs, parts) =>
        pickOk M S.wraps ω tps (.Param x (.TupleType bs)) && !parts.isEmpty &&
          (chainGuards parts g).length == parts.length &&
          (parts.zip (chainGuards parts g)).all (fun a => bindsOk bs a.1.1 &&
            gcheck S (fun z => (bindOf z a.1.1).map (·.2)) (selCtx Γ k a.1.1) [] a.1.2 a.2) &&
          trueCheck S M ω tps n (uwctx Γ S.wraps ω [.Param x (.TupleType bs)]) body b''
      | _, _ => false
    | _, _ => false) ||
    -- one whose predicates are `true`, lowered to one over the tuples without a guard
    (match e with
    | .Forall [.Param x T] body =>
      match ω.lookup x, tupDom T with
      | some _, some (bs, parts) =>
        pickOk M S.wraps ω tps (.Param x (.TupleType bs)) && parts.all (fun a => isTrueLit a.2) &&
          trueCheck S M ω tps n (uwctx Γ S.wraps ω [.Param x (.TupleType bs)]) body b'
      | _, _ => false
    | _ => false) ||
    -- a quantifier a parameter of which `ω` doesn't match, as one where it matches a variable
    -- of `tps`, at which it holds (one reached through the inlined body of a call)
    match e with
    | .Forall ps _ => match (param_ids ps).find? (fun x => (ω.lookup x).isNone) with
      | some x => tps.any fun (k, _) => trueCheck S M ((x, k) :: ω) tps n Γ e b'
      | none => false
    | _ => false

/-- An integer is of a chain of refinements of the integers where it satisfies each of their
predicates. -/
theorem refChain_has_type {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {Ps : Program} {env : Env} {i : Int} :
    ∀ (T : Ty) (rs : List (Id × Expr)), refChain T = some rs →
      (∀ a ∈ rs, O.DetC QEquiv.SQ (.holds Ps (env_bind env a.1 (.IntV i)) a.2) true) →
      O.DetC QEquiv.SQ (.has_type Ps env (.IntV i) T) true
  | T, rs, h, hall => by
    cases T with
    | IntegerType => exact hTW.detC_of_det Oracle.Det.int
    | RefinementType y t p =>
      simp only [refChain] at h
      cases ht : refChain t with
      | none => simp [ht] at h
      | some rs' =>
        simp only [ht, Option.map_some, Option.some.injEq] at h
        subst h
        have ih := refChain_has_type hTW t rs' ht fun a ha => hall a (List.mem_append_left _ ha)
        have hd := hall (y, p) (by simp)
        exact hTW.step fun qa hqa => by
          simp only [Oracle.rhsWith, hqa.2 _ _ ih, hqa.2 _ _ hd, Bool.and_self]
    | _ => simp [refChain] at h

/-- A conjunction of Boolean expressions that each eventually have a value eventually has their
conjunction as value. -/
theorem andA_eval {α : Type} {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env}
    {Q : α → Prop} : ∀ (L : List (α × Expr)),
    (∀ a ∈ L, ∃ c N, (∀ f, N ≤ f → feval_boolA A G O P f env a.2 = .Ok c) ∧ (c = true → Q a.1)) →
    ∃ c N, (∀ f, N ≤ f → feval_andA A G O P f env (L.map Prod.snd) = .Ok (.BoolV c)) ∧
      (c = true → ∀ a ∈ L, Q a.1)
  | [], _ => ⟨true, 0, fun f _ => by simp [feval_andA], by simp⟩
  | a :: L, h => by
    obtain ⟨c, N, hc, hq⟩ := h a (by simp)
    cases c with
    | false => exact ⟨false, N, fun f hf => by rw [List.map_cons, feval_andA]; simp [hc f hf], by simp⟩
    | true =>
      obtain ⟨c', N', hc', hq'⟩ := andA_eval L fun b hb => h b (by simp [hb])
      refine ⟨c', max N N', fun f hf => ?_, fun h1 => ?_⟩
      · rw [List.map_cons, feval_andA]
        simp [hc f (by omega), hc' f (by omega)]
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hq rfl
        · exact hq' h1 b hb

/-- The guard of a quantifier over a chain of refinements eventually has a value, which is true
only where each of the guards of the refinements is. -/
theorem chainGuard_eval {α : Type} {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env}
    {Q : α → Prop} {rs : List α} {g : Expr} (hne : rs ≠ [])
    (hlen : (chainGuards rs g).length = rs.length)
    (h : ∀ a ∈ rs.zip (chainGuards rs g),
      ∃ c N, (∀ f, N ≤ f → feval_boolA A G O P f env a.2 = .Ok c) ∧ (c = true → Q a.1)) :
    ∃ c N, (∀ f, N ≤ f → feval_boolA A G O P f env g = .Ok c) ∧ (c = true → ∀ a ∈ rs, Q a) := by
  by_cases h1 : rs.length = 1
  · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 h1
    have hg : chainGuards [r] g = [g] := by simp [chainGuards]
    rw [hg] at h
    obtain ⟨c, N, hc, hq⟩ := h (r, g) (by simp)
    exact ⟨c, N, hc, fun h2 a ha => by simp at ha; subst ha; exact hq h2⟩
  · have hg : chainGuards rs g = chainAnds g := by simp [chainGuards, h1]
    rw [hg] at h hlen
    obtain ⟨c, N, hc, hq⟩ := andA_eval _ h
    have hsnd : (rs.zip (chainAnds g)).map Prod.snd = chainAnds g := List.map_snd_zip (by omega)
    have hfst : (rs.zip (chainAnds g)).map Prod.fst = rs := List.map_fst_zip (by omega)
    refine ⟨c, N, fun f hf => ?_, fun h2 a ha => ?_⟩
    · rw [hsnd] at hc
      cases g with
      | And gs => simp only [chainAnds] at hc; simp [feval_boolA, fevalA, hc f hf]
      | _ => simp [chainAnds] at hlen; exact absurd (List.length_eq_zero_iff.1 hlen.symm) hne
    · rw [← hfst] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hq h2 b hb

/-- A quantifier that holds has instances, at values of the types of its parameters, that
hold. -/
theorem forall_true {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {ps : List Param} {body : Expr}
    (h : ftruth G O P fuel env (.Forall ps body) = .Ok true) :
    ∀ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h
  exact fun vs hvs => (Inox.FLocal.asmC_true_iff hO).1 h vs fun _ => hvs

/-- A universal quantifier holds where its body does at the values of the types of its
parameters, where the typing of its parameters is determined. -/
theorem forall_of_all {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {env : Env} {ps : List Param} {body : Expr}
    (hw : ∀ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps))
    (h : ∀ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true) (fuel : Int) :
    ftruth G O P fuel env (.Forall ps body) = .Ok true :=
  (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2
    ((Inox.FLocal.asmC_true_iff hO).2 fun vs hvs => h vs (hvs (hw vs)))

/-- A quantifier whose instances are total is two-valued: where each instance of its body, at
values of the types of its parameters, holds or fails, the quantifier holds or fails, where the
typing of its parameters is determined. -/
theorem forall_two_valued {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {env : Env} {ps : List Param} {body : Expr}
    (hw : ∀ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps))
    (h : ∀ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
      ∃ m r, ftinstance G O P m env ps vs body = .Ok r) (fuel : Int) :
    ∃ r, ftruth G O P fuel env (.Forall ps body) = .Ok r := by
  by_cases hall : ∀ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true
  · exact ⟨true, forall_of_all hO hw hall fuel⟩
  · simp only [not_forall] at hall
    obtain ⟨vs, hvs, hn⟩ := hall
    obtain ⟨m, r, hm⟩ := h vs hvs
    cases r with
    | true => exact absurd ⟨m, hm⟩ hn
    | false =>
      exact ⟨false, (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2
        ((Inox.FLocal.asmC_false_iff hO).2 ⟨vs, hw vs, hvs, m, hm⟩)⟩

/-- The typing of values at parameters of the integers or the Booleans is determined. -/
theorem wf_params_wit {O : Oracle} {P : Program} :
    ∀ (ps : List Param) (env : Env) (vs : List Value),
      ps.all (fun p => (witKind (pparam p).2).isSome) = true →
      O.WF (.params_have_types P env vs ps)
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, _, [], _ => by wf_leaf
  | .Param x T :: ps, env, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true, pparam] at h
    have h1 : O.Det (.has_type P env v T) (prim_has_type v T) := by
      cases T <;> simp [witKind] at h <;> exact Oracle.Det.leaf fun _ _ => rfl
    exact wf_params_cons h1 fun _ => wf_params_wit ps _ vs h.2

/-- Whether `T` is a sort of the query, without type arguments, whose typing `qd` says is
well-founded. -/
def qdTy (qd : Id → Bool) : Ty → Bool
  | .ADTType s [] => qd s
  | _ => false

/-- Whether `T` is a type of tuples of integers or Booleans. -/
def tupTy : Ty → Bool
  | .TupleType Ts => (tupKinds Ts).isSome
  | _ => false

theorem wf_tupTys {O : Oracle} {P : Program} :
    ∀ (Ts : List Ty) (env : Env) (vs : List Value), (tupKinds Ts).isSome = true →
      O.WF (.have_types P env vs Ts)
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, _, [], _ => by wf_leaf
  | T :: Ts, env, v :: vs, h => by
    simp only [tupKinds] at h
    split at h
    · next k ks hk1 hk2 =>
      have h1 : O.Det (.has_type P env v T) (prim_has_type v T) := by
        cases T <;> simp [witKind] at hk1 <;> exact Oracle.Det.leaf fun _ _ => rfl
      exact wf_have_types_cons h1 fun _ => wf_tupTys Ts env vs (by simp [hk2])
    · simp at h

theorem wf_tupTy {O : Oracle} {P : Program} {env : Env} {v : Value} {T : Ty}
    (hT : tupTy T = true) : O.WF (.has_type P env v T) := by
  cases T <;> simp only [tupTy, Bool.false_eq_true] at hT
  rename_i Ts
  cases v
  case TupleV vs =>
    have h := wf_tupTys (O := O) (P := P) Ts env vs hT
    exact Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]
      rw [h.agree hqa Oracle.consistent_detAnswer]
  all_goals wf_leaf

/-- The typing of values of parameters of integers, Booleans or sorts whose typing is
well-founded is well-founded. -/
theorem wf_params_qd {O : Oracle} (hO : O.Sound) {P : Program} {qd : Id → Bool}
    (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) :
    ∀ (ps : List Param) (env : Env) (vs : List Value),
      ps.all (fun p => (witKind (pparam p).2).isSome || qdTy qd (pparam p).2 ||
        tupTy (pparam p).2) = true →
      O.WF (.params_have_types P env vs ps)
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, _, [], _ => by wf_leaf
  | .Param x T :: ps, env, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, pparam] at h
    have hw : O.WF (.has_type P env v T) := by
      rcases h.1 with (hk | hq) | ht
      · cases T <;> simp [witKind] at hk <;> wf_leaf
      · cases T <;> simp only [qdTy, Bool.false_eq_true] at hq
        rename_i s args
        cases args with
        | nil => exact hQW s hq env v
        | cons _ _ => simp at hq
      · exact wf_tupTy ht
    exact wf_params_cons (hO.det_answer hw) fun _ => wf_params_qd hO hQW ps _ vs h.2

theorem feval_implies_bool {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} (h : feval G O P fuel env (.Implies a b) = .Ok v) :
    ∃ c, v = .BoolV c := by
  simp only [fevalA] at h
  repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h))

theorem witV0_det {O : Oracle} {Q : Program} {E : Env} {v : Value} {T : Ty}
    (h : WitV.WitV0 v T) : O.Det (.has_type Q E v T) true := by
  unfold WitV.WitV0 at h
  split at h <;> exact Oracle.Det.leaf fun _ _ => by simp_all [Oracle.rhsWith]

theorem witV0_has {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : WitV.WitV0 v T) : O.has_type Q E v T = true := hO.has_type_of_det (witV0_det h)

theorem witV_has {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (_hTW : O.TypingWF Q) {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type Q E v T = true := by
  refine hO.has_type_of_det ?_
  unfold WitV at h
  split at h
  · exact Oracle.Det.leaf fun _ _ => rfl
  · exact Oracle.Det.leaf fun _ _ => rfl
  · next vs Ts =>
    have hd : O.Det (.have_types Q E vs Ts) true := by
      induction h with
      | nil => exact Oracle.Det.have_types_nil
      | cons h1 _ ih => exact Oracle.Det.have_types_cons (witV0_det h1) ih
    exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith]; exact hqa _ _ hd
  · cases h

theorem has_witV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (witKind T).isSome = true) : WitV v T := by
  cases T <;> simp [witKind] at hk <;> (rw [hO.has_type] at h <;> try wf_leaf) <;> cases v <;>
    simp_all [WitV]

theorem dflt_witV {T : Ty} (hk : (witKind T).isSome = true) : WitV (dflt T) T := by
  cases T <;> simp [witKind] at hk <;> simp [dflt, WitV]

/-- The default values of the components of a tuple that witnesses a parameter. -/
def dfltT : Ty → Value
  | .TupleType Ts => .TupleV (Ts.map dflt)
  | T => dflt T

theorem tup_dflt {Ts : List Ty} (hT : ∀ U ∈ Ts, U = .IntegerType ∨ U = .BooleanType) :
    List.Forall₂ WitV.WitV0 (Ts.map dflt) Ts := by
  induction Ts with
  | nil => exact .nil
  | cons U Us ih =>
    refine .cons ?_ (ih fun V hV => hT V (List.mem_cons_of_mem _ hV))
    rcases hT U (by simp) with rfl | rfl <;> simp [dflt, WitV.WitV0]

/-- A value of the type `T` of a variable of the query that a universal quantifier binds: of the
integers or the Booleans, or of a sort without type arguments that the program `Q` types it of. -/
def UWitV (O : Oracle) (Q : Program) (v : Value) (T : Ty) : Prop :=
  WitV v T ∨ ∃ s', T = .ADTType s' [] ∧ ∃ E, O.has_type Q E v T = true

/-- The values of the input that `up` gives of values of the query: primitive values are
themselves, and a value of a sort of the program `P` of the query that `M` matches with a sort of
the input is lowered from one of that sort, of its kind. -/
structure UpOk (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (up : Value → Value) (M : List (Id × List Ty × Id))
    (CT : DCodes := DCodes.all) : Prop where
  prim : ∀ v, IsPrim v = true → up v = v
  data : ∀ v' s Ts s' E E', (s, Ts, s') ∈ M → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    O.has_type Ps E (up v') (.ADTType s Ts) = true ∧ VR S.ctors C (up v') v' ∧
      Has S.kinds Cd (fieldKindOfTy (.ADTType s Ts)) (up v') ∧
      (CT.plain = true ∨ DF CT (fieldKindOfTy (.ADTType s Ts)) (up v') v')
  /-- a value of the query of the datatype of the wrappers of a type parameter wraps an
  integer -/
  wrap : ∀ v' a c s' E', S.wraps a = some (c, s') → O.has_type P E' v' (.ADTType s' []) = true →
    ∃ i, v' = .ADTV c [] [.IntV i]
  /-- tuples are themselves -/
  tuple : ∀ vs, up (.TupleV vs) = .TupleV vs
  /-- the calls of the typing functions at values of their datatypes have Boolean values -/
  total : ∀ v' T g s' E tenv, (T, g, s') ∈ S.typFns → O.has_type P E v' (.ADTType s' []) = true →
    ∃ b f0, ∀ f, f0 ≤ f → fcall G O P f g [] tenv [v'] = .Ok (.BoolV b)
  /-- a value of the datatype of a typing function that holds of it is lowered from one of the
  type of the typing function -/
  guarded : ∀ v' T g s' E E', (T, g, s') ∈ S.typFns → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    (∃ f tenv, fcall G O P f g [] tenv [v'] = .Ok (.BoolV true)) →
    O.has_type Ps E (up v') T = true ∧ VR S.ctors C (up v') v' ∧
      Has S.kinds Cd (fieldKindOfTy T) (up v') ∧
      (CT.plain = true ∨ DF CT (fieldKindOfTy T) (up v') v')

/-- The values `vs` of the parameters `ps` are of the kinds of the variables of the query that
stand for them, in `vars`, and lowered to their values. -/
def UOk (K : Id → Option Id) (C : Codes) (T : Id → Option (Id × List Ty × List LK))
    (Cd : Id → Value → Prop) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (vars : List Binding) (CT : DCodes) : List Param → List Value → Prop
  | .Param x U :: ps, v :: vs => (∀ y k, uwitVar W ω x U = some (y, k) → Has T Cd k v ∧
      ∃ v', VK K C k v v' CT ∧ lookup_var vars y = .Ok v') ∧ UOk K C T Cd W ω vars CT ps vs
  | _, _ => True

theorem pick_spec {G : Graph} {O : Oracle} {Ps Q : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hU : UpOk G O Ps Q S C Cd up M CT) {ω : List (Id × Id)}
    {tps : List (Id × Ty)} {vars : List Binding}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var vars y = .Ok v ∧ UWitV O Q v T) :
    ∀ {ps : List Param} {E : Env}, env_types E = [] → ps.all (pickOk M S.wraps ω tps) = true →
      O.params_have_types Ps E (pick up S.wraps ω vars ps) ps = true ∧
        UOk S.ctors C S.kinds Cd S.wraps ω vars CT ps (pick up S.wraps ω vars ps)
  | [], E, _, _ => ⟨hO.params_of_det Oracle.Det.params_nil, by simp [UOk]⟩
  | .Param x T :: ps, E, hty, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp, hr⟩ := h
    simp only [pickOk, pparam, Bool.and_eq_true] at hp
    obtain ⟨-, hw⟩ := hp
    -- the value of the parameter, of its type, and what it stands for
    have hhead : ∃ v, pick up S.wraps ω vars (.Param x T :: ps) = v :: pick up S.wraps ω vars ps ∧
        O.has_type Ps E v T = true ∧ ∀ y k, uwitVar S.wraps ω x T = some (y, k) →
          Has S.kinds Cd k v ∧ ∃ v', VK S.ctors C k v v' CT ∧ lookup_var vars y = .Ok v' := by
      cases hv : uwitVar S.wraps ω x T with
      | none =>
        rw [hv] at hw
        exact ⟨dflt T, by simp [pick, hv], witV_has hO hTW (dflt_witV hw), fun _ _ h => by cases h⟩
      | some yk =>
        obtain ⟨y, k⟩ := yk
        rw [hv] at hw
        have hvx := hv
        unfold uwitVar at hvx
        split at hvx
        · next y1 k1 hy1 hk1 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hvx
          obtain ⟨rfl, rfl⟩ := hvx
          cases heq : tps.lookup y1 with
          | none => simp [tyOk, heq] at hw
          | some T' =>
          simp only [tyOk, heq, Bool.or_eq_true] at hw
          rcases hw with ((hw | hw) | hw) | hw
          · obtain ⟨rfl, hT⟩ := witTyEq_eq hw
            obtain ⟨v, hl, hwv⟩ := htps y1 T' heq (by rcases hT with rfl | rfl <;> rfl)
            have hwv' : WitV v T' := by
              rcases hwv with hwv | ⟨s', he, _⟩
              · exact hwv
              · rcases hT with rfl | rfl <;> cases he
            have hp : IsPrim v = true := by
              rcases hT with rfl | rfl <;> cases v <;> simp [WitV] at hwv' <;> rfl
            have hk : k1 = .int ∨ k1 = .prim := by
              rcases hT with rfl | rfl <;> simp [pwitKind, uwitKind, witKind] at hk1 <;>
                simp [← hk1]
            refine ⟨v, ?_, witV_has hO hTW hwv', fun y' k' h => ?_⟩
            · rcases hk with rfl | rfl <;> simp [pick, hv, hl, hU.prim v hp]
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rcases hT with rfl | rfl <;> simp [pwitKind, uwitKind, witKind] at hk1 <;> subst hk1 <;>
              cases v <;> simp [WitV] at hwv'
            · exact ⟨.int _, _, vk_prim rfl rfl, hl⟩
            · exact ⟨.prim rfl, _, vk_prim rfl rfl, hl⟩
          · unfold dataTyOk at hw
            split at hw
            · next s' s Ts =>
              obtain ⟨v, hl, hwv⟩ := htps y1 (.ADTType s' []) heq (by simp [uwitKind])
              rcases hwv with hwv | ⟨s'', he, E', ht⟩
              · cases v <;> simp [WitV] at hwv
              cases he
              have hm : (s, Ts, s') ∈ M := by
                simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
                obtain ⟨⟨a, Us, b⟩, hm, ⟨rfl, he⟩, rfl⟩ := hw
                have := Inox.Lowered.tyEq_eq _ _ _ he
                simp only [Ty.ADTType.injEq] at this
                obtain ⟨-, rfl⟩ := this
                exact hm
              obtain ⟨a, b, c, d⟩ := hU.data v s Ts s' E E' hm hty ht
              have hk : k1 = fieldKindOfTy (.ADTType s Ts) := by
                cases Ts <;> simp [pwitKind, uwitKind, fieldKindOfTy] at hk1 ⊢ <;> exact hk1.symm
              subst hk
              have hnw : ¬ (fieldKindOfTy (.ADTType s Ts) matches .wrap _) := by
                cases Ts <;> simp [fieldKindOfTy]
              refine ⟨up v, by simp [pick, hv, hl, hnw], a, fun y' k' h => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨c, v, vk_of_vr_df (fieldKindOfTy_plain _) b d, hl⟩
            · cases hw
          · unfold wrapTyOk at hw
            split at hw
            · next s' a =>
              cases hW : S.wraps a with
              | none => simp [hW] at hw
              | some cs =>
                obtain ⟨c, s0⟩ := cs
                simp only [hW, beq_iff_eq] at hw
                subst hw
                simp only [pwitKind, hW, Option.map_some, Option.some.injEq] at hk1
                subst hk1
                obtain ⟨v, hl, hwv⟩ := htps y1 (.ADTType s0 []) heq (by simp [uwitKind])
                rcases hwv with hwv | ⟨s'', he, E', ht⟩
                · cases v <;> simp [WitV] at hwv
                cases he
                obtain ⟨i, rfl⟩ := hU.wrap _ a c s0 E' hW ht
                refine ⟨.IntV i, by simp [pick, hv, hl, unwrapV], ?_, fun y' k' h => ?_⟩
                · have hl : lookup_type (env_types E) a = none := by rw [hty]; rfl
                  exact hO.has_type_of_det (Oracle.Det.leaf fun qa _ => by
                    rw [Oracle.rhsWith_tparam_none qa hl])
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨.wrap i, _, ⟨i, [], rfl, rfl⟩, hl⟩
            · cases hw
          · obtain ⟨rfl, Ts, rfl, hT⟩ := witTupEq_spec hw
            simp only [pwitKind, uwitKind, Option.map_eq_some_iff] at hk1
            obtain ⟨ks, hks, rfl⟩ := hk1
            obtain ⟨v, hl, hwv⟩ := htps y1 (.TupleType Ts) heq (by simp [uwitKind, hks])
            have hwv' : WitV v (.TupleType Ts) := by
              rcases hwv with hwv | ⟨s', he, _⟩
              · exact hwv
              · cases he
            have hhas := witV_has (Q := Ps) (E := E) hO hTW hwv'
            cases v <;> simp only [WitV] at hwv'
            rename_i vs
            obtain ⟨hH, hV⟩ := tupKinds_spec (T := S.kinds) (Cd := Cd) (K := S.ctors) (C := C)
              hks hwv'
            refine ⟨.TupleV vs, by simp [pick, hv, hl, hU.tuple], hhas, fun y' k' h => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hH, _, by simpa only [VK] using hV, hl⟩
        · cases hvx
    obtain ⟨v, hpick, hv, hl⟩ := hhead
    obtain ⟨ih1, ih2⟩ := pick_spec (E := env_bind E x v) hO hTW hU htps
      (by cases E; simpa [env_bind, env_types] using hty) hr
    rw [hpick]
    refine ⟨?_, hl, ih2⟩
    exact hTW.params_cons_up hO hv ih1

theorem envOk_uwctx {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {W : Id → Option (Id × Id)} {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} :
    ∀ {ps : List Param} {vs : List Value} {bs vars : List Binding},
    EnvOk G O P K C T Cd B Γ (.Env tys vars) env' CT →
    bind_all (param_ids ps) vs = .Ok bs → UOk K C T Cd W ω (env_vars env') CT ps vs →
    EnvOk G O P K C T Cd B (uwctx Γ W ω ps) (.Env tys (append_env bs vars)) env' CT
  | [], vs, bs, vars, h, hb, _ => by
    cases vs with
    | nil =>
      simp only [param_ids, bind_all, Result.Ok.injEq] at hb
      subst hb
      exact h
    | cons _ _ => simp [param_ids, bind_all] at hb
  | .Param _ _ :: _, [], _, _, _, hb, _ => by simp [param_ids, bind_all] at hb
  | .Param x U :: ps, v :: vs, bs, vars, h, hb, hn => by
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      have ih := envOk_uwctx h hbs' hn.2
      intro z y k hz
      simp only [uwctx, bindCtx] at hz
      by_cases hzx : z = x
      · subst hzx
        simp only [ite_true] at hz
        obtain ⟨⟨y0, k0⟩, hw, he⟩ := Option.map_eq_some_iff.mp hz
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hk, v', hvk, hl⟩ := hn.1 y0 _ hw
        exact ⟨v, by simp [env_vars, append_env, lookup_var], hk, v', hvk,
          fun _ _ => by simp only [fevalA]; exact hl⟩
      · simp only [hzx, ite_false] at hz
        obtain ⟨w, h1, h2, w', h3, h4⟩ := ih z y k hz
        refine ⟨w, ?_, h2, w', h3, h4⟩
        simp only [env_vars, append_env, lookup_var, hzx, dite_false] at h1 ⊢
        exact h1
    · cases hb
    · cases hb

theorem pht_len {O : Oracle} {Q : Program} (hO : O.Sound) :
    ∀ {ps : List Param} {ws : List Value} {E : Env}, O.params_have_types Q E ws ps = true →
      (param_ids ps).length = ws.length := fun h => by
  rw [Inox.Encoded.param_ids_length, Inox.Typing.params_have_types_length hO _ _ h]

/-- The components of a tuple of integers or Booleans that the oracle types are values of their
types. -/
theorem tupWit_of {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (hTW : O.TypingWF Q) :
    ∀ {Ts : List Ty} {vs : List Value}, (tupKinds Ts).isSome = true →
      O.have_types Q E vs Ts = true → List.Forall₂ WitV.WitV0 vs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using h))] at h; simp at h
  | _ :: _, [], _, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using h))] at h; simp at h
  | T :: Ts, v :: vs, hk, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using h))] at h
    simp only [Bool.and_eq_true] at h
    simp only [tupKinds] at hk
    split at hk
    · next k ks hk1 hk2 =>
      refine .cons ?_ (tupWit_of hO hTW (by simp [hk2]) h.2)
      have := has_witV hO h.1 (by simp [hk1])
      cases T <;> simp [witKind] at hk1 <;> cases v <;> simp_all [WitV, WitV.WitV0]
    · simp at hk

theorem has_uwitV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (hTW : O.TypingWF Q)
    {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (uwitKind T).isSome = true) : UWitV O Q v T := by
  cases T with
  | ADTType s args =>
    cases args with
    | nil => exact .inr ⟨s, rfl, E, h⟩
    | cons _ _ => simp [uwitKind, witKind] at hk
  | TupleType Ts =>
    simp only [uwitKind, Option.isSome_map] at hk
    refine .inl ?_
    have h' := h
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using h))] at h'
    cases v <;> simp at h'
    simp only [WitV]
    exact tupWit_of hO hTW hk h'
  | _ => exact .inl (has_witV hO h (by simpa [uwitKind] using hk))

theorem tps_spec {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.TypingWF Q) (vars : List Binding) :
    ∀ {ps : List Param} {ws : List Value} {bs : List Binding} {E : Env},
      O.params_have_types Q E ws ps = true → bind_all (param_ids ps) ws = .Ok bs →
      ∀ y T, (ps.map pparam).lookup y = some T → (uwitKind T).isSome = true →
        ∃ v, lookup_var (append_env bs vars) y = .Ok v ∧ UWitV O Q v T
  | [], _, _, _, _, _, y, T, h, _ => by simp at h
  | .Param _ _ :: _, [], _, _, h, _, _, _, _, _ => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param x U :: ps, w :: ws, bs, E, h, hb, y, T, hl, hk => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      by_cases hyx : y = x
      · subst hyx
        simp only [List.map_cons, pparam, List.lookup, beq_self_eq_true,
          Option.some.injEq] at hl
        subst hl
        exact ⟨w, by simp [append_env, lookup_var], has_uwitV hO hTW h.1 hk⟩
      · have hl' : (ps.map pparam).lookup y = some T := by
          have hne : (y == x) = false := by simp [hyx]
          simp only [List.map_cons, pparam, List.lookup, hne] at hl
          exact hl
        obtain ⟨v, h1, h2⟩ := tps_spec hO hTW vars h.2 hbs' y T hl' hk
        exact ⟨v, by simpa [append_env, lookup_var, hyx] using h1, h2⟩
    · cases hb
    · cases hb

theorem envOk_shadow {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)} {env : Env}
    {tys : List TypeBinding} {vars : List Binding} {ids : List Id} {ws : List Value}
    {bs : List Binding} (h : EnvOk G O P K C T Cd B Γ env (.Env tys vars) CT)
    (hb : bind_all ids ws = .Ok bs) :
    EnvOk G O P K C T Cd B (shadow Γ ids) env (.Env tys (append_env bs vars)) CT := by
  intro z y k hz
  unfold shadow at hz
  split at hz
  · next y0 k0 hΓz =>
    split at hz
    · cases hz
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
      refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
      have := h4 f hf
      simp only [fevalA, env_vars] at this ⊢
      rw [lookup_bind_not vars hb hy]
      exact this
  · next i k0 hΓz =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
    refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
    have := h4 f hf
    simp only [fevalA] at this ⊢
    exact this
  · cases hz

/-- A conjunction or a disjunction of Booleans is a Boolean. -/
theorem andA_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ es : List Expr, (∀ e ∈ es, ∃ c, fevalA A G O P fuel env e = .Ok (.BoolV c)) →
      (∃ c, feval_andA A G O P fuel env es = .Ok (.BoolV c)) ∧
      (∃ c, feval_orA A G O P fuel env es = .Ok (.BoolV c))
  | [], _ => ⟨⟨true, by simp [feval_andA]⟩, ⟨false, by simp [feval_orA]⟩⟩
  | e :: es, h => by
    obtain ⟨c, hc⟩ := h e (.head _)
    obtain ⟨ih1, ih2⟩ := andA_bool es fun e' he => h e' (.tail _ he)
    refine ⟨?_, ?_⟩
    · cases c
      · exact ⟨false, by simp [feval_andA, feval_boolA, hc]⟩
      · obtain ⟨c', h'⟩ := ih1; exact ⟨c', by simp [feval_andA, feval_boolA, hc, h']⟩
    · cases c
      · obtain ⟨c', h'⟩ := ih2; exact ⟨c', by simp [feval_orA, feval_boolA, hc, h']⟩
      · exact ⟨true, by simp [feval_orA, feval_boolA, hc]⟩

/-- A predicate of `pureKindL` has a value of its kind, where its variables are of theirs. -/
theorem pureKindL_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {kd : Id → Option Bool} (hO : O.Sound)
    (hy : ∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧
      (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)) :
    ∀ (e : Expr) (κ : Bool), pureKindL kd e = some κ → ∃ w, feval G O P fuel env e = .Ok w ∧
      (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)
  | e, κ, h => by
    cases e with
    | Variable z =>
      simp only [pureKindL] at h
      obtain ⟨w, hw, h1, h2⟩ := hy z κ h
      exact ⟨w, by simp only [fevalA, hw], h1, h2⟩
    | IntegerLiteral n =>
      simp only [pureKindL, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp only [fevalA], by simp, fun _ => ⟨n, rfl⟩⟩
    | BooleanLiteral b =>
      simp only [pureKindL, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp only [fevalA], fun _ => ⟨b, rfl⟩, by simp⟩
    | Plus a b | Minus a b | Times a b =>
      simp only [pureKindL] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨wa, ha, -, ha'⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy a false hc.1
        obtain ⟨wb, hb, -, hb'⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy b false hc.2
        obtain ⟨j1, rfl⟩ := ha' rfl
        obtain ⟨j2, rfl⟩ := hb' rfl
        exact ⟨_, by simp only [fevalA, ha, hb]; rfl, by simp, fun _ => ⟨_, rfl⟩⟩
      · cases h
    | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
      simp only [pureKindL] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨wa, ha, -, ha'⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy a false hc.1
        obtain ⟨wb, hb, -, hb'⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy b false hc.2
        obtain ⟨j1, rfl⟩ := ha' rfl
        obtain ⟨j2, rfl⟩ := hb' rfl
        exact ⟨_, by simp only [fevalA, ha, hb]; rfl, fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | Equals a b =>
      simp only [pureKindL] at h
      split at h
      · next κa κb hka hkb =>
        split at h
        · next hκ =>
          cases h
          simp only [beq_iff_eq] at hκ
          subst hκ
          obtain ⟨wa, ha, ha1, ha2⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy a κa hka
          obtain ⟨wb, hb, hb1, hb2⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy b κa hkb
          cases κa
          · obtain ⟨j1, rfl⟩ := ha2 rfl
            obtain ⟨j2, rfl⟩ := hb2 rfl
            exact ⟨_,
              by simp only [fevalA, ha, hb, hO.value_eq]; rfl, fun _ => ⟨_, rfl⟩, by simp⟩
          · obtain ⟨j1, rfl⟩ := ha1 rfl
            obtain ⟨j2, rfl⟩ := hb1 rfl
            exact ⟨_,
              by simp only [fevalA, ha, hb, hO.value_eq]; rfl, fun _ => ⟨_, rfl⟩, by simp⟩
        · cases h
      · cases h
    | Not a =>
      simp only [pureKindL] at h
      split at h
      · next hc =>
        cases h
        simp only [beq_iff_eq] at hc
        obtain ⟨wa, ha, ha', -⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy a true hc
        obtain ⟨c, rfl⟩ := ha' rfl
        exact ⟨.BoolV (!c), by simp [fevalA, feval_boolA, ha], fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | Implies a b =>
      simp only [pureKindL] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨wa, ha, ha', -⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy a true hc.1
        obtain ⟨wb, hb, hb', -⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy b true hc.2
        obtain ⟨c1, rfl⟩ := ha' rfl
        obtain ⟨c2, rfl⟩ := hb' rfl
        cases c1
        · exact ⟨.BoolV true, by simp [fevalA, feval_boolA, ha], fun _ => ⟨_, rfl⟩, by simp⟩
        · exact ⟨.BoolV c2, by simp [fevalA, feval_boolA, ha, hb], fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | IfExpr c a b =>
      simp only [pureKindL] at h
      split at h
      · next hc =>
        simp only [beq_iff_eq] at hc
        obtain ⟨wc, hcv, hc', -⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy c true hc
        obtain ⟨cc, rfl⟩ := hc' rfl
        cases hka : pureKindL kd a <;> cases hkb : pureKindL kd b <;> simp only [hka, hkb, reduceCtorEq] at h
        rename_i κa κb
        split at h
        · next hκ =>
          cases h
          simp only [beq_iff_eq] at hκ
          subst hκ
          obtain ⟨wa, ha, ha1, ha2⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy a _ hka
          obtain ⟨wb, hb, hb1, hb2⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy b _ hkb
          cases cc
          · exact ⟨wb, by simp [fevalA, feval_boolA, hcv, hb], hb1, hb2⟩
          · exact ⟨wa, by simp [fevalA, feval_boolA, hcv, ha], ha1, ha2⟩
        · cases h
      · cases h
    | And es =>
      simp only [pureKindL] at h
      split at h
      · next hc =>
        cases h
        simp only [List.all_eq_true, beq_iff_eq] at hc
        have hs : ∀ e ∈ es, ∃ c, feval G O P fuel env e = .Ok (.BoolV c) := fun e he => by
          obtain ⟨w, hw, hw', -⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy e true (hc e he)
          obtain ⟨c, rfl⟩ := hw' rfl
          exact ⟨c, hw⟩
        obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := andA_bool es hs
        exact ⟨.BoolV c1, by simp only [fevalA, h1], fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | Or es =>
      simp only [pureKindL] at h
      split at h
      · next hc =>
        cases h
        simp only [List.all_eq_true, beq_iff_eq] at hc
        have hs : ∀ e ∈ es, ∃ c, feval G O P fuel env e = .Ok (.BoolV c) := fun e he => by
          obtain ⟨w, hw, hw', -⟩ := pureKindL_eval (G := G) (O := O) (P := P) (fuel := fuel) hO hy e true (hc e he)
          obtain ⟨c, rfl⟩ := hw' rfl
          exact ⟨c, hw⟩
        obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := andA_bool es hs
        exact ⟨.BoolV c2, by simp only [fevalA, h2], fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | _ => simp [pureKindL] at h

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {envC envR : Env}
  {τ : Id → Option Id}

mutual
theorem renV_eval (hτ : ∀ x p, τ x = some p →
      lookup_var (env_vars envC) p = lookup_var (env_vars envR) x) :
    ∀ e e', renV τ e = some e' → fevalA A G O P fuel envC e' = fevalA A G O P fuel envR e
  | e, e', h => by
    cases e with
    | Variable x =>
      simp only [renV, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      simp only [fevalA, hτ x p hp]
    | IntegerLiteral i => simp only [renV, Option.some.injEq] at h; subst h; simp only [fevalA]
    | BooleanLiteral b => simp only [renV, Option.some.injEq] at h; subst h; simp only [fevalA]
    | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
    | GreaterEquals a b | Equals a b | Implies a b =>
      simp only [renV] at h
      split at h
      · next a' b' ha hb =>
        cases h
        simp only [fevalA, feval_boolA, renV_eval hτ a a' ha, renV_eval hτ b b' hb]
      · cases h
    | Not a =>
      simp only [renV, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      simp only [fevalA, feval_boolA, renV_eval hτ a a' ha]
    | IfExpr c a b =>
      simp only [renV] at h
      split at h
      · next c' a' b' hc ha hb =>
        cases h
        simp only [fevalA, feval_boolA, renV_eval hτ c c' hc, renV_eval hτ a a' ha,
          renV_eval hτ b b' hb]
      · cases h
    | And es =>
      simp only [renV, Option.map_eq_some_iff] at h
      obtain ⟨es', hs, rfl⟩ := h
      simp only [fevalA, (renVL_eval hτ es es' hs).1]
    | Or es =>
      simp only [renV, Option.map_eq_some_iff] at h
      obtain ⟨es', hs, rfl⟩ := h
      simp only [fevalA, (renVL_eval hτ es es' hs).2]
    | _ => simp [renV] at h
theorem renVL_eval (hτ : ∀ x p, τ x = some p →
      lookup_var (env_vars envC) p = lookup_var (env_vars envR) x) :
    ∀ es es', renVL τ es = some es' →
      feval_andA A G O P fuel envC es' = feval_andA A G O P fuel envR es ∧
      feval_orA A G O P fuel envC es' = feval_orA A G O P fuel envR es
  | [], es', h => by
    simp only [renVL, Option.some.injEq] at h; subst h; simp only [feval_andA, feval_orA, and_self]
  | e :: es, es', h => by
    simp only [renVL] at h
    split at h
    · next e' es'' he hs =>
      cases h
      have h1 := renV_eval hτ e e' he
      have h2 := renVL_eval hτ es es'' hs
      constructor
      · rw [feval_andA, feval_andA]; simp only [feval_boolA, h1, h2.1]
      · rw [feval_orA, feval_orA]; simp only [feval_boolA, h1, h2.2]
    · cases h
end
end

theorem argValsK {O : Oracle} {Ps : Program} {env : Env} {kd : Id → Option Bool}
    (hy : ∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧
      (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)) :
    ∀ es : List Expr, es.all (fun e => (argKd kd e).isSome) = true →
      ∃ vs, vs.length = es.length ∧ ∀ f, feval_list noGraph O Ps f env es = .Ok vs
  | [], _ => ⟨[], rfl, fun f => by simp [feval_listA]⟩
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, hl, hvs⟩ := argValsK (O := O) (Ps := Ps) hy es h.2
    have hw : ∃ w, ∀ f, feval noGraph O Ps f env e = .Ok w := by
      cases e with
      | Variable x =>
        simp only [argKd, Option.isSome_iff_exists] at h
        obtain ⟨κ, hκ⟩ := h.1
        obtain ⟨w, hw, -⟩ := hy x κ hκ
        exact ⟨w, fun f => by simp only [fevalA, hw]⟩
      | IntegerLiteral i => exact ⟨.IntV i, fun f => by simp only [fevalA]⟩
      | _ => simp [argKd] at h
    obtain ⟨w, hw⟩ := hw
    exact ⟨w :: vs, by simp [hl], fun f => by simp [feval_listA, hw, hvs]⟩

theorem bind_all_len : ∀ (ps : List Id) (vs : List Value), ps.length = vs.length →
    ∃ bs, bind_all ps vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | p :: ps, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_len ps vs (by simpa using h)
    exact ⟨Binding.Binding p v :: bs, by simp [bind_all, hbs]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem zipLookup_mem {e : Expr} : ∀ {ps : List Id} {es : List Expr} {p : Id},
    (ps.zip es).lookup p = some e → e ∈ es
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | q :: ps, a :: es, p, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (zipLookup_mem h)

theorem paramOf_spec {ps : List Id} {es : List Expr} {x p : Id} (h : paramOf ps es x = some p) :
    (ps.zip es).lookup p = some (.Variable x) := by
  have := List.find?_some h
  split at this
  · next y hy => simp only [beq_iff_eq] at this; subst this; exact hy
  · cases this

/-- An expression of `evalsB` has a value of its kind, at each fuel from some on, where its
variables are of their kinds and the predicates `as` hold. -/
theorem evalsB_eval {O : Oracle} {Ps : Program} {S : LSig} (hO : O.Sound)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams) :
    ∀ (n : Nat) (kd : Id → Option Bool) (as : List Expr) (env : Env) (e : Expr) (κ : Bool),
      evalsB S n kd as e = some κ →
      (∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧
        (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)) →
      (∀ a ∈ as, ∃ fa, feval noGraph O Ps fa env a = .Ok (.BoolV true)) →
      ∃ fu w, (∀ f, fu ≤ f → feval noGraph O Ps f env e = .Ok w) ∧
        (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)
  | 0, _, _, _, _, _, h, _, _ => by simp [evalsB] at h
  | n + 1, kd, as, env, e, κ, h, hy, has => by
    unfold evalsB at h
    cases hk : pureKindL kd e with
    | some κ' =>
      simp only [hk, Option.some.injEq] at h
      subst h
      obtain ⟨w, hev, h1, h2⟩ := pureKindL_eval (G := noGraph) (O := O) (P := Ps) (fuel := 0)
        hO hy e _ hk
      exact ⟨0, w, fun f hf => (Inox.FMono.feval_mono_all hO hf _ _).ok hev, h1, h2⟩
    | none =>
      simp only [hk] at h
      cases e with
      | Assume c b =>
        simp only at h
        split at h
        · next hc =>
          obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp hc
          obtain rfl := exprEq_eq _ _ _ heq
          obtain ⟨fa, hfa⟩ := has c ha
          obtain ⟨fu, w, hw, h1, h2⟩ := evalsB_eval hO hInl n kd as env b κ h hy has
          refine ⟨max fa fu, w, fun f hf => ?_, h1, h2⟩
          have hc' := (Inox.FMono.feval_mono_all hO (show fa ≤ f by omega) _ _).ok hfa
          simp only [fevalA, feval_boolA, hc', hw f (by omega)]
          simp
        · cases h
      | FunctionInvocation f tps es =>
        cases tps
        case cons => simp at h
        simp only at h
        split at h
        · next ps body hinl =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
            obtain ⟨vs, hl, hvs⟩ := argValsK (O := O) (Ps := Ps) hy es hc.2
            obtain ⟨bs, hbs⟩ := bind_all_len ps vs (by omega)
            let envC := Env.Env (bind_types tparams [] (env_types env)) bs
            have hlk : ∀ p e, (ps.zip es).lookup p = some e → ∃ w,
                lookup_var (env_vars envC) p = .Ok w ∧ ∀ f, feval noGraph O Ps f env e = .Ok w := by
              intro p e hp
              obtain ⟨w, h1, h2⟩ := zip_lookup_eval (fuel := 0) ps es (hvs 0) hbs p e hp
              refine ⟨w, h1, fun f => ?_⟩
              cases e with
              | Variable x => simpa only [fevalA] using h2
              | IntegerLiteral i => simpa only [fevalA] using h2
              | _ =>
                have := List.all_eq_true.mp hc.2 _ (zipLookup_mem hp)
                simp [argKd] at this
            have hy' : ∀ z κ, ((ps.zip es).lookup z).bind (argKd kd) = some κ →
                ∃ w, lookup_var (env_vars envC) z = .Ok w ∧
                  (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j) := by
              intro z κ hz
              simp only [Option.bind_eq_some_iff] at hz
              obtain ⟨e, he, hk⟩ := hz
              obtain ⟨w, h1, h2⟩ := hlk z e he
              refine ⟨w, h1, ?_⟩
              cases e with
              | Variable x =>
                simp only [argKd] at hk
                obtain ⟨w', hw', k1, k2⟩ := hy x κ hk
                have := h2 0
                simp only [fevalA, hw', Result.Ok.injEq] at this
                subst this
                exact ⟨k1, k2⟩
              | IntegerLiteral i =>
                simp only [argKd, Option.some.injEq] at hk
                subst hk
                have := h2 0
                simp only [fevalA, Result.Ok.injEq] at this
                subst this
                exact ⟨by simp, fun _ => ⟨i, rfl⟩⟩
              | _ => simp [argKd] at hk
            have hτ : ∀ x p, paramOf ps es x = some p →
                lookup_var (env_vars envC) p = lookup_var (env_vars env) x := by
              intro x p hp
              obtain ⟨w, h1, h2⟩ := hlk p _ (paramOf_spec hp)
              have := h2 0
              simp only [fevalA] at this
              rw [h1, this]
            have has' : ∀ a ∈ as.filterMap (renV (paramOf ps es)), ∃ fa,
                feval noGraph O Ps fa envC a = .Ok (.BoolV true) := by
              intro a' ha'
              obtain ⟨a, ha, hr⟩ := List.mem_filterMap.mp ha'
              obtain ⟨fa, hfa⟩ := has a ha
              exact ⟨fa, by rw [renV_eval hτ a a' hr]; exact hfa⟩
            obtain ⟨fu, w, hw, h1, h2⟩ := evalsB_eval hO hInl n _ _ envC body κ h hy' has'
            refine ⟨max fu 0 + 1, w, fun f' hf => ?_, h1, h2⟩
            simp only [fevalA, hvs f']
            rw [fcall_fun (by rfl) hFS (by omega) [] (env_types env) hbs]
            exact hw _ (by omega)
          · cases h
        · cases h
      | _ => simp at h

/-- A guard that `gcheck` relates to a predicate has a value, and where it is true, so is the
predicate. -/
theorem gcheck_eval {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hS0 : S.tenv = [])
    {B : Int} {Γ : Id → Option (Expr × LK)} {env' : Env} {kd : Id → Option Bool} :
    ∀ (env : Env) (as : List Expr) (p g : Expr),
      (∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧
        (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)) →
      EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT → env_types env = [] →
      (∀ a ∈ as, ∃ fa, feval noGraph O Ps fa env a = .Ok (.BoolV true)) →
      gcheck S kd Γ as p g = true →
      ∃ c N, (∀ f, N ≤ f → feval G O P f env' g = .Ok (.BoolV c)) ∧
        (c = true → ∃ fuel, feval noGraph O Ps fuel env p = .Ok (.BoolV true))
  | env, as, p, g, hy, hE, hty, has, h => by
    unfold gcheck at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨hκ, hlow⟩ | h) | h
    · obtain ⟨fu, w, hw, hwb, -⟩ := evalsB_eval hO hInl 8 kd as env p true hκ hy has
      obtain ⟨c, rfl⟩ := hwb rfl
      have hev := hw (max fu 0) (le_max_left _ _)
      obtain ⟨-, v', rv, N0, hm⟩ :=
        lowers_eval0N hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0
          (max fu 0).toNat ((lowers_sound _ 1000).1 _ _ _ _ hlow) B _ env' hE (.inl hty) (max fu 0)
          (Int.self_le_toNat _) _ hev
      rw [vr_bool rv] at hm
      exact ⟨c, _, hm, fun hc => ⟨_, hc ▸ hev⟩⟩
    · split at h
      · next c b c' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨cc, N1, h1, hq1⟩ := gcheck_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
          hMerge hBase hNT hDk hS0 env as c c' hy hE hty has h.1
        cases cc with
        | false =>
          exact ⟨false, N1, fun f hf => by simp [fevalA, feval_boolA, h1 f hf], by simp⟩
        | true =>
          obtain ⟨f1, e1⟩ := hq1 rfl
          have has' : ∀ a ∈ c :: as, ∃ fa, feval noGraph O Ps fa env a = .Ok (.BoolV true) := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact ⟨f1, e1⟩
            · exact has a ha
          obtain ⟨cb, N2, h2, hq2⟩ := gcheck_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
            hMerge hBase hNT hDk hS0 env (c :: as) b b' hy hE hty has' h.2
          refine ⟨cb, max N1 N2, fun f hf => ?_, fun hc => ?_⟩
          · simp [fevalA, feval_boolA, h1 f (by omega), h2 f (by omega)]
          · obtain ⟨f2, e2⟩ := hq2 hc
            have e1' := (Inox.FMono.feval_mono_all hO (le_max_left f1 f2) _ _).ok e1
            have e2' := (Inox.FMono.feval_mono_all hO (le_max_right f1 f2) _ _).ok e2
            exact ⟨max f1 f2, by simp [fevalA, feval_boolA, e1', e2']⟩
      · simp at h
    · split at h
      · next c b =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hc, hb⟩ := h
        obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp hc
        obtain rfl := exprEq_eq _ _ _ heq
        obtain ⟨fa, hfa⟩ := has c ha
        obtain ⟨cb, N, h2, hq2⟩ := gcheck_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
          hMerge hBase hNT hDk hS0 env as b g hy hE hty has hb
        refine ⟨cb, N, h2, fun hcb => ?_⟩
        obtain ⟨f2, e2⟩ := hq2 hcb
        have e1' := (Inox.FMono.feval_mono_all hO (le_max_left fa f2) _ _).ok hfa
        have e2' := (Inox.FMono.feval_mono_all hO (le_max_right fa f2) _ _).ok e2
        exact ⟨max fa f2, by simp [fevalA, feval_boolA, e1', e2']⟩
      · simp at h

/-- The guards of a chain of refinements of the integers that `chainCheck` relates to their
predicates eventually have a conjunction, which is true only where each of the predicates holds,
at the value `i` of the parameter, where each guard is related to its predicate as
`gcheck_eval` says (`hpart`). -/
theorem chainCheck_eval {S : LSig} {Γ : Id → Option (Expr × LK)} {W : Id → Option (Id × Id)}
    {ω : List (Id × Id)} {k : Id} {G : Graph} {O : Oracle} {P Ps : Program} {env' : Env}
    {tys : List TypeBinding} {vars0 : List Binding} {i : Int} (hO : O.Sound)
    (hpart : ∀ (y : Id) (p g : Expr) (as : List Expr),
      gcheck S (fun z => if z = y then some false else none)
        (uwctx Γ W ((y, k) :: ω) [.Param y .IntegerType]) as p g = true →
      (∀ a ∈ as, ∃ fa, feval noGraph O Ps fa
        (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) a = .Ok (.BoolV true)) →
      ∃ c N, (∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok c) ∧
        (c = true → ∃ fu, feval noGraph O Ps fu
          (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) p = .Ok (.BoolV true))) :
    ∀ (pre : List (Id × Expr)) (pg : List Expr) (zs : List ((Id × Expr) × Expr)),
      chainCheck S Γ W ω k pre pg zs = true →
      (∀ a ∈ pre, ∃ fu, feval noGraph O Ps fu
        (Env.Env tys (Binding.Binding a.1 (.IntV i) :: vars0)) a.2 = .Ok (.BoolV true)) →
      (∀ g ∈ pg, ∃ N, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok true) →
      ∃ c N, (∀ f, N ≤ f →
          feval_andA (asmC G O P) G O P f env' (zs.map Prod.snd) = .Ok (.BoolV c)) ∧
        (c = true → ∀ a ∈ zs, ∃ fu, feval noGraph O Ps fu
          (Env.Env tys (Binding.Binding a.1.1 (.IntV i) :: vars0)) a.1.2 = .Ok (.BoolV true))
  | _, _, [], _, _, _ => ⟨true, 0, fun f _ => by simp [feval_andA], by simp⟩
  | pre, pg, ((y, p), gi) :: rest, h, hpre, hpg => by
    simp only [chainCheck, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have has : ∀ a ∈ pre.filterMap (renTo y), ∃ fa, feval noGraph O Ps fa
        (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) a = .Ok (.BoolV true) := by
      intro a ha
      obtain ⟨b, hb, hr⟩ := List.mem_filterMap.mp ha
      obtain ⟨fa, hfa⟩ := hpre b hb
      refine ⟨fa, ?_⟩
      rw [renV_eval (envR := Env.Env tys (Binding.Binding b.1 (.IntV i) :: vars0)) ?_ _ _ hr]
      · exact hfa
      · intro x q hq
        split at hq
        · next hx =>
          cases hq
          subst hx
          simp [env_vars, lookup_var]
        · cases hq
    obtain ⟨c1, N1, e1, hq1⟩ := hpart y p _ _ h1 has
    obtain ⟨N0, e0⟩ := unwrap_eval hpg gi
    cases c1 with
    | false =>
      exact ⟨false, max N0 N1, fun f hf => by
        rw [List.map_cons, feval_andA]
        simp [e0 f (by omega), e1 f (by omega)], by simp⟩
    | true =>
      obtain ⟨fu, hfu⟩ := hq1 rfl
      obtain ⟨c2, N2, e2, hq2⟩ := chainCheck_eval hO hpart (pre ++ [(y, p)]) (pg ++ [gi]) rest h2
        (fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · exact hpre a ha
          · simp at ha; subst ha; exact ⟨fu, hfu⟩)
        (fun g hg => by
          rcases List.mem_append.mp hg with hg | hg
          · exact hpg g hg
          · simp at hg; subst hg
            exact ⟨max N0 N1, fun f hf => by rw [e0 f (by omega)]; exact e1 f (by omega)⟩)
      refine ⟨c2, max (max N0 N1) N2, fun f hf => ?_, fun hc a ha => ?_⟩
      · rw [List.map_cons, feval_andA]
        simp [e0 f (by omega), e1 f (by omega), e2 f (by omega)]
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨fu, hfu⟩
        · exact hq2 hc a ha

/-- A value of the base of a chain of refinements that satisfies each of their predicates is of
the chain. -/
theorem refChainB_has_type {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {Ps : Program} {env : Env} {v : Value} :
    ∀ (T b : Ty) (rs : List (Id × Expr)), refChainB T = some (b, rs) → WitV.WitV0 v b →
      (∀ a ∈ rs, O.DetC QEquiv.SQ (.holds Ps (env_bind env a.1 v) a.2) true) →
      O.DetC QEquiv.SQ (.has_type Ps env v T) true
  | T, b, rs, h, hv, hall => by
    cases T with
    | IntegerType =>
      simp only [refChainB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hTW.detC_of_det (witV0_det hv)
    | BooleanType =>
      simp only [refChainB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hTW.detC_of_det (witV0_det hv)
    | RefinementType y t p =>
      simp only [refChainB] at h
      cases ht : refChainB t with
      | none => simp [ht] at h
      | some r =>
        obtain ⟨b', rs'⟩ := r
        simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := refChainB_has_type hTW t b' rs' ht hv fun a ha => hall a (List.mem_append_left _ ha)
        have hd := hall (y, p) (by simp)
        exact hTW.step fun qa hqa => by
          simp only [Oracle.rhsWith, hqa.2 _ _ ih, hqa.2 _ _ hd, Bool.and_self]
    | _ => simp [refChainB] at h

theorem bindsEnv_append {vs : List Value} :
    ∀ (a b : Binds) (env : Env), bindsEnv env vs (a ++ b) = bindsEnv (bindsEnv env vs a) vs b
  | [], _, _ => rfl
  | (y, i, c) :: a, b, env => by
    simp only [List.cons_append, bindsEnv]
    exact bindsEnv_append a b _

theorem bindsEnv_types {vs : List Value} :
    ∀ (bs : Binds) (env : Env), env_types (bindsEnv env vs bs) = env_types env
  | [], _ => rfl
  | (y, i, c) :: bs, env => by
    simp only [bindsEnv]
    rw [bindsEnv_types bs]
    cases env; rfl

theorem drop_cons_spec {full us : List Value} {v : Value} {i : Nat} (hi : 1 ≤ i)
    (hd : full.drop (i - 1) = v :: us) : full[i - 1]? = some v ∧ full.drop (i + 1 - 1) = us := by
  constructor
  · have := congrArg List.head? hd
    simpa [List.head?_drop] using this
  · have := congrArg List.tail hd
    simp only [List.tail_drop, List.tail_cons] at this
    rw [show i + 1 - 1 = i - 1 + 1 by omega]
    exact this

/-- The components of a tuple of the bases of a domain of tuples that satisfy the predicates of
their refinements are of their types. -/
theorem domParts_tuple {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {Ps : Program} {env : Env} {full : List Value} :
    ∀ (Ts : List Ty) (i : Nat) (us : List Value) (bs : List Ty) (parts : List (Binds × Expr)),
      domParts [] i (Ts.map fun T => (none, T)) = some (bs, parts) → 1 ≤ i →
      full.drop (i - 1) = us → List.Forall₂ WitV.WitV0 us bs →
      (∀ a ∈ parts, O.DetC QEquiv.SQ (.holds Ps (bindsEnv env full a.1) a.2) true) →
      O.DetC QEquiv.SQ (.have_types Ps env us Ts) true
  | [], i, us, bs, parts, h, _, _, hw, _ => by
    simp only [List.map_nil, domParts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hw
    exact hTW.detC_of_det Oracle.Det.have_types_nil
  | T :: Ts, i, us, bs, parts, h, hi, hd, hw, hall => by
    simp only [List.map_cons, domParts] at h
    split at h
    · next b rs hT =>
      split at h
      · next bs' parts' hrest =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hw with
        | @cons v b0 us' bs0 hv hw' =>
          obtain ⟨hfull, hd'⟩ := drop_cons_spec hi hd
          have h1 := refChainB_has_type (Ps := Ps) (env := env) hTW T b rs hT hv fun a ha => by
            have := hall ([] ++ [(a.1, i, isBoolTy b)], a.2)
              (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
            simpa [bindsEnv, hfull] using this
          have ih := domParts_tuple hTW Ts (i + 1) us' bs' parts' hrest
            (by omega) hd' hw' fun a ha => hall a (List.mem_append_right _ ha)
          exact hTW.step fun qa hqa => by
            simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ ih, Bool.and_self]
      · cases h
    · cases h

/-- The components of a dependent tuple of the bases of a domain of tuples that satisfy the
predicates of their refinements are of their types. -/
theorem domParts_sigma {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {Ps : Program} {env : Env} {full : List Value} (U : Ty) :
    ∀ (ps : List Param) (names : Binds) (i : Nat) (us : List Value) (bs : List Ty)
      (parts : List (Binds × Expr)),
      domParts names i (ps.map (fun | .Param y T => (some y, T)) ++ [(none, U)]) =
        some (bs, parts) → 1 ≤ i → full.drop (i - 1) = us → List.Forall₂ WitV.WitV0 us bs →
      (∀ a ∈ parts, O.DetC QEquiv.SQ (.holds Ps (bindsEnv env full a.1) a.2) true) →
      O.DetC QEquiv.SQ (.sigma_has_type Ps (bindsEnv env full names) us ps U) true
  | [], names, i, us, bs, parts, h, hi, hd, hw, hall => by
    simp only [List.map_nil, List.nil_append, domParts] at h
    split at h
    · next b rs hT =>
      simp only [Option.some.injEq, Prod.mk.injEq, List.append_nil] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hw with
      | @cons v b0 us' bs0 hv hw' =>
        cases hw'
        obtain ⟨hfull, -⟩ := drop_cons_spec hi hd
        have h1 := refChainB_has_type (Ps := Ps) (env := bindsEnv env full names) hTW U b rs hT hv
          fun a ha => by
            have := hall (names ++ [(a.1, i, isBoolTy b)], a.2) (List.mem_map.mpr ⟨a, ha, rfl⟩)
            simpa [bindsEnv_append, bindsEnv, hfull] using this
        exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1]
    · cases h
  | .Param y T :: ps, names, i, us, bs, parts, h, hi, hd, hw, hall => by
    simp only [List.map_cons, List.cons_append, domParts] at h
    split at h
    · next b rs hT =>
      split at h
      · next bs' parts' hrest =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hw with
        | @cons v b0 us' bs0 hv hw' =>
          obtain ⟨hfull, hd'⟩ := drop_cons_spec hi hd
          have h1 := refChainB_has_type (Ps := Ps) (env := bindsEnv env full names) hTW T b rs hT hv
            fun a ha => by
              have := hall (names ++ [(a.1, i, isBoolTy b)], a.2)
                (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
              simpa [bindsEnv_append, bindsEnv, hfull] using this
          have h2 := domParts_sigma hTW U ps (names ++ [(y, i, isBoolTy b)]) (i + 1) us' bs' parts'
            hrest (by omega) hd' hw' fun a ha => hall a (List.mem_append_right _ ha)
          simp only [bindsEnv_append, bindsEnv, hfull, Option.getD_some] at h2
          exact hTW.step fun qa hqa => by
            simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]
      · cases h
    · cases h

/-- A tuple of the bases of a domain of tuples that satisfies the predicates of their refinements
is of the domain. -/
theorem tupDom_has_type {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {Ps : Program} {env : Env} {T : Ty} {bs : List Ty}
    {parts : List (Binds × Expr)} {vs : List Value} (h : tupDom T = some (bs, parts))
    (hw : List.Forall₂ WitV.WitV0 vs bs)
    (hall : ∀ a ∈ parts, O.DetC QEquiv.SQ (.holds Ps (bindsEnv env vs a.1) a.2) true) :
    O.DetC QEquiv.SQ (.has_type Ps env (.TupleV vs) T) true := by
  cases T
  case TupleType Ts =>
    simp only [tupDom] at h
    have := domParts_tuple (O := O) (Ps := Ps) (env := env) (full := vs) hTW Ts 1 vs bs parts h
      le_rfl (by simp) hw hall
    exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ this]
  case SigmaType ps U =>
    simp only [tupDom] at h
    have := domParts_sigma (O := O) (Ps := Ps) (env := env) (full := vs) hTW U ps [] 1 vs bs parts h
      le_rfl (by simp) hw hall
    simp only [bindsEnv] at this
    exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ this]
  all_goals simp [tupDom] at h

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ (n : Nat) (b : β), l2[n]? = some b →
      ∃ a, l1[n]? = some a ∧ R a b
  | [], [], _, n, b, h => by simp at h
  | a :: l1, b' :: l2, .cons h1 h2, n, b, h => by
    cases n with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨a, rfl, h1⟩
    | succ m => simpa using forall₂_getElem? h2 m b (by simpa using h)

theorem nth_of_getElem? : ∀ (vs : List Value) (i : Nat) (v : Value), 1 ≤ i → vs[i - 1]? = some v →
    nth vs (i : Int) = .Ok v
  | [], _, _, _, h => by simp at h
  | w :: vs, i, v, hi, h => by
    unfold nth
    by_cases h1 : i = 1
    · subst h1; simp at h; simp [h]
    · have hne : ((i : Int) = 1) = False := by simp; omega
      simp only [hne, dite_false]
      have := nth_of_getElem? vs (i - 1) v (by omega) (by
        rw [show i - 1 = (i - 1 - 1) + 1 by omega] at h; simpa using h)
      rw [show ((i : Int) - 1) = ((i - 1 : Nat) : Int) by omega]
      exact this

theorem bindOf_mem {z : Id} : ∀ {bs : Binds} {i : Nat} {b : Bool}, bindOf z bs = some (i, b) →
    (z, i, b) ∈ bs
  | [], _, _, h => by simp [bindOf] at h
  | (y, j, c) :: bs, i, b, h => by
    simp only [bindOf] at h
    cases hb : bindOf z bs with
    | some r =>
      rw [hb] at h
      cases h
      exact List.mem_cons_of_mem _ (bindOf_mem hb)
    | none =>
      rw [hb] at h
      simp only at h
      split at h
      · next hyz =>
        simp only [beq_iff_eq] at hyz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst hyz
        exact List.mem_cons_self
      · cases h

theorem lookup_bindsEnv_none {vs : List Value} {z : Id} :
    ∀ (bs : Binds) (env : Env), bindOf z bs = none →
      lookup_var (env_vars (bindsEnv env vs bs)) z = lookup_var (env_vars env) z
  | [], _, _ => rfl
  | (y, j, c) :: bs, env, h => by
    simp only [bindOf] at h
    cases hb : bindOf z bs with
    | some r => rw [hb] at h; cases h
    | none =>
      rw [hb] at h
      simp only at h
      split at h
      · cases h
      · next hyz =>
        simp only [beq_iff_eq] at hyz
        simp only [bindsEnv]
        rw [lookup_bindsEnv_none bs _ hb]
        cases env
        simp [env_bind, env_vars, lookup_var, Ne.symm hyz]

theorem lookup_bindsEnv {vs : List Value} {z : Id} :
    ∀ (bs : Binds) (env : Env) (i : Nat) (b : Bool), bindOf z bs = some (i, b) →
      lookup_var (env_vars (bindsEnv env vs bs)) z = .Ok ((vs[i - 1]?).getD (.IntV 0))
  | [], _, _, _, h => by simp [bindOf] at h
  | (y, j, c) :: bs, env, i, b, h => by
    simp only [bindOf] at h
    cases hb : bindOf z bs with
    | some r =>
      rw [hb] at h
      cases h
      exact lookup_bindsEnv bs _ i b hb
    | none =>
      rw [hb] at h
      simp only at h
      split at h
      · next hyz =>
        simp only [beq_iff_eq] at hyz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst hyz
        simp only [bindsEnv]
        rw [lookup_bindsEnv_none bs _ hb]
        cases env
        simp [env_bind, env_vars, lookup_var]
      · cases h

/-- The variables of a part of a domain of tuples are of their kinds. -/
theorem bindsEnv_kinds {vs : List Value} {Ts : List Ty} (hw : List.Forall₂ WitV.WitV0 vs Ts)
    {bs : Binds} (hok : bindsOk Ts bs = true) (env : Env) :
    ∀ z κ, (bindOf z bs).map (·.2) = some κ → ∃ w,
      lookup_var (env_vars (bindsEnv env vs bs)) z = .Ok w ∧
      (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j) := by
  intro z κ h
  obtain ⟨⟨i, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := bindOf_mem hb
  simp only [bindsOk, List.all_eq_true] at hok
  have hk := hok _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hi, hT⟩ := hk
  cases hTi : Ts[i - 1]? with
  | none => simp [hTi] at hT
  | some U =>
    obtain ⟨v, hv, hwv⟩ := forall₂_getElem? hw (i - 1) U hTi
    refine ⟨v, by rw [lookup_bindsEnv bs env i b hb, hv]; rfl, ?_⟩
    rw [hTi] at hT
    cases U <;> simp at hT <;> subst hT <;> cases v <;> simp [WitV.WitV0] at hwv <;> simp

/-- The lowering context of a part of a domain of tuples relates its variables to the selections
of their components from the variable of the query. -/
theorem envOk_selCtx {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {B : Int} {env' : Env}
    {k : Id} {vs : List Value} {Ts : List Ty} (hw : List.Forall₂ WitV.WitV0 vs Ts)
    (hk : lookup_var (env_vars env') k = .Ok (.TupleV vs)) :
    ∀ (bs : Binds) (Γ : Id → Option (Expr × LK)) (env : Env), bindsOk Ts bs = true →
      EnvOk G O P K C T Cd B Γ env env' CT →
      EnvOk G O P K C T Cd B (selCtx Γ k bs) (bindsEnv env vs bs) env' CT
  | [], Γ, env, _, h => h
  | (y, i, b) :: bs, Γ, env, hok, h => by
    simp only [bindsOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hi, hT⟩, hrest⟩ := hok
    simp only [selCtx, bindsEnv]
    refine envOk_selCtx hw hk bs _ _ (by simpa [bindsOk] using hrest) ?_
    cases hTi : Ts[i - 1]? with
    | none => simp [hTi] at hT
    | some U =>
      obtain ⟨v, hv, hwv⟩ := forall₂_getElem? hw (i - 1) U hTi
      rw [hTi] at hT
      have he : ∀ fuel : Int, B ≤ fuel →
          feval G O P fuel env' (.TupleSelect (.Variable k) (i : Int)) = .Ok v := by
        intro fuel _
        simp only [fevalA, hk]
        exact nth_of_getElem? vs i v hi hv
      rw [hv]
      cases U <;> simp at hT <;> subst hT <;> cases v <;> simp [WitV.WitV0] at hwv
      · exact envOk_letIn h (.int _) (vk_prim rfl rfl) he
      · exact envOk_letIn h (.prim rfl) (vk_prim rfl rfl) he

/-- The components of a tuple of integers or Booleans are lowered only to themselves. -/
theorem vks_prims {K : Id → Option Id} {C : Codes} :
    ∀ {Ts : List Ty} {ks : List LK} {vs vs' : List Value}, tupKinds Ts = some ks →
      List.Forall₂ WitV.WitV0 vs Ts → VKs K C ks vs vs' CT → vs' = vs
  | [], ks, [], vs', hk, _, h => by
    simp only [tupKinds, Option.some.injEq] at hk
    subst hk
    cases vs' with
    | nil => rfl
    | cons _ _ => simp [VKs] at h
  | U :: Us, ks, v :: vs, vs', hk, .cons h1 h2, h => by
    simp only [tupKinds] at hk
    split at hk
    · next k ks' hk1 hk2 =>
      simp only [Option.some.injEq] at hk
      subst hk
      cases vs' with
      | nil => simp [VKs] at h
      | cons v' vs' =>
        simp only [VKs] at h
        have hp : k.plain = true := by
          cases U <;> simp [witKind] at hk1 <;> subst hk1 <;> rfl
        rw [vr_prim (vr_of_vk hp h.1) (witV0_prim h1), vks_prims hk2 h2 h.2]
    · cases hk

/-- The value that `pick` gives a parameter of a type of tuples of integers or Booleans, which a
variable of the query of that type stands for, is the value of that variable. -/
theorem tup_pick {G : Graph} {O : Oracle} {Ps Q : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound)
    (hTW : O.TypingWF Ps) (hU : UpOk G O Ps Q S C Cd up M CT) {ω : List (Id × Id)}
    {tps : List (Id × Ty)} {vars : List Binding}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var vars y = .Ok v ∧ UWitV O Q v T)
    {E : Env} (hty : env_types E = []) {x k : Id} {bs : List Ty} (hk : ω.lookup x = some k)
    (hpk : pickOk M S.wraps ω tps (.Param x (.TupleType bs)) = true) :
    ∃ vs ks, tupKinds bs = some ks ∧ List.Forall₂ WitV.WitV0 vs bs ∧
      uwitVar S.wraps ω x (.TupleType bs) = some (k, .tuple ks) ∧
      O.params_have_types Ps E [.TupleV vs] [.Param x (.TupleType bs)] = true ∧
      UOk S.ctors C S.kinds Cd S.wraps ω vars CT [.Param x (.TupleType bs)] [.TupleV vs] ∧
      lookup_var vars k = .Ok (.TupleV vs) := by
  have hall1 : [Param.Param x (.TupleType bs)].all (pickOk M S.wraps ω tps) = true := by
    simp [hpk]
  obtain ⟨hp1, hn1⟩ := pick_spec (E := E) hO hTW hU htps hty hall1
  obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps ω vars [Param.Param x (.TupleType bs)] = [v] :=
    ⟨_, rfl⟩
  rw [hv] at hp1 hn1
  have hpw := hpk
  simp only [pickOk, pparam, Bool.and_eq_true] at hpw
  have hks : (tupKinds bs).isSome = true := by
    simpa [pwitKind, uwitKind] using hpw.1
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp hks
  have hux : uwitVar S.wraps ω x (.TupleType bs) = some (k, .tuple ks) := by
    simp [uwitVar, hk, pwitKind, uwitKind, hks]
  have hp1' := hp1
  rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using hp1)),
    Bool.and_eq_true] at hp1'
  have hwv := has_uwitV hO hTW hp1'.1 (by simp [uwitKind, hks])
  have hwv' : WitV v (.TupleType bs) := by
    rcases hwv with hwv | ⟨s', he, _⟩
    · exact hwv
    · cases he
  cases v <;> simp only [WitV] at hwv'
  rename_i vs
  obtain ⟨-, v', hvk, hl⟩ := hn1.1 k (.tuple ks) hux
  obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv hvk
  rw [vks_prims hks hwv' hvks] at hl
  exact ⟨vs, ks, hks, hwv', hux, hp1, hn1, hl⟩

/-- Typings at types that are the same up to the names of their bound variables, and have no free
variables, are equivalent questions, whatever the environments. -/
theorem sq_has_type_alpha {P : Program} {tys : List TypeBinding} {v1 v2 : List Binding}
    {v : Value} {T' T : Ty} (h : pair_type tys tys [] T' T = some []) :
    QEquiv.SQ (.has_type P (.Env tys v1) v T') (.has_type P (.Env tys v2) v T) :=
  .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, tys, v1, v2, [], rfl, rfl, [], h,
    fun x y qs hq hm => by
      simp only [pair_var, Option.some.injEq] at hq
      subst hq
      exact absurd (hm _ List.mem_cons_self) (by simp)⟩))

/-- Where `e` holds, what `trueCheck` lowers it to holds, where the variables of the query that
its quantifiers bind are of values of their types. -/
theorem true_sound {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hS0 : S.tenv = [])
    (hTI : ∀ t T, S.tysI t = some T → (refChain T).isSome → ∃ gt, G t = some gt ∧ ∀ i, ∃ b,
      gt [.IntV i] = .Ok (.BoolV b) ∧ (b = true → O.has_type Ps (.Env [] []) (.IntV i) T = true))
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int),
      env_types env = [] → EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      trueCheck S M ω tps n Γ e b' = true →
      ftruth noGraph O Ps fuel env e = .Ok true →
      ∃ N : Int, ∀ f, N ≤ f → feval G O P f env' b' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, _, _, h, _ => by simp [trueCheck] at h
  | n + 1, Γ, env, e, b', fuel, hty, hE, h, he => by
    unfold trueCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
      obtain ⟨hh, v', rv, N0, hm⟩ :=
        lowers_eval0N hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat ((lowers_sound
            _ 1000).1 _ _ _
            _ h)
        B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vr_bool rv] at hm
      exact ⟨_, hm⟩
    · split at h
      · next x T0 body0 b'' =>
        obtain ⟨⟨k, T1⟩, -, hk⟩ := List.any_eq_true.mp h
        obtain ⟨N, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hTI hU
          (ω := (x, k) :: ω) htps n Γ env _ b'' fuel hty hE hk he
        exact ⟨N, fun f hf => by simp [fevalA, feval_boolA, e2 f hf]⟩
      · next b0 f es =>
        split at h
        · next ps body hinl =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨h0, hl⟩, hb⟩ := h
          obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
          obtain ⟨v, he, hvt⟩ := Inox.Closures.ftruth_vt he
          simp only [fevalA] at he
          split at he
          · next vs hvs =>
            obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS he
            have hE' : EnvOk G O P S.ctors C S.kinds Cd B (inlineCtx Γ ps es)
                (Env.Env (bind_types tparams [] (env_types env)) bs) env' CT := by
              intro p y k' hp
              unfold inlineCtx at hp
              split at hp
              · next x hx =>
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
                obtain ⟨u, h1, h2, u', h3, h4⟩ := hE x y k' hp
                simp only [fevalA, h1, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
              · next i hx =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
                simp only [fevalA, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, .int i, _, .prim rfl,
                  fun _ _ => by simp only [fevalA]⟩
              · cases hp
            have hty' : env_types (Env.Env (bind_types tparams [] (env_types env)) bs) = [] := by
              cases tparams <;> rfl
            obtain ⟨m, hm⟩ := Inox.Closures.vt_ftruth hO hbody hvt
            exact true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hTI hU
              (ω := ω) htps n _ _ body _ m hty' hE' hb hm
          · cases he
          · cases he
        · cases h
      · cases h
    · split at h
      · next _ ps body =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hall, hr⟩ := h
        obtain ⟨hp, hn⟩ := pick_spec (E := env) hO hTW hU htps hty hall
        obtain ⟨m, hm⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hp)
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hm
        have hE' := envOk_uwctx (ω := ω) hE hbs hn
        rw [hx] at hb
        exact true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hTI hU htps n _ _ body b'
            m
          (by simpa [env_types] using hty) hE' hr hb
      · next p q na b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hna, hq⟩ := h
        have he := Inox.FMono.ftruth_bool he (fun _ hv => feval_implies_bool hv)
        simp only [fevalA] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, N1, e1⟩ :=
            lowers_eval0N hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ hna)
            B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ (not_of (Lowered.eval_bool_ok hc))
          rw [vr_bool r1] at e1
          cases c with
          | true =>
            simp only [dite_true] at he
            split at he
            · next d hd =>
              cases he
              obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hTI hU htps n Γ
                  env q b'' fuel
                  hty hE hq
                (Inox.FMono.ftruth_of_bool (Lowered.eval_bool_ok hd))
              refine ⟨max N1 N2, fun f hf => ?_⟩
              have e2 := e2 f (by omega)
              have e1 := e1 f (by omega)
              simp only [fevalA]
              rw [feval_orA, feval_orA]
              simp [feval_boolA, e1, e2]
            · cases he
            · cases he
          | false =>
            simp only [Bool.false_eq_true, dite_false] at he
            refine ⟨N1, fun f hf => ?_⟩
            simp only [fevalA]
            rw [feval_orA]
            simp [feval_boolA, e1 f hf]
        · cases he
        · cases he
      · next a q a' b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hq⟩ := h
        have he := Inox.FMono.ftruth_bool he (fun _ hv => by
          simp only [fevalA] at hv; exact Inox.Lowered.feval_or_bool _ hv)
        simp only [fevalA] at he
        rw [feval_orA] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, N1, e1⟩ :=
            lowers_eval0N hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ ha)
            B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ (Lowered.eval_bool_ok hc)
          rw [vr_bool r1] at e1
          cases c with
          | true =>
            refine ⟨N1, fun f hf => ?_⟩
            simp only [fevalA]
            rw [feval_orA]
            simp [feval_boolA, e1 f hf]
          | false =>
            simp only [Bool.false_eq_true, dite_false] at he
            rw [feval_orA] at he
            split at he
            · next d hd =>
              cases d with
              | true =>
                obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hTI hU htps n
                    Γ env q b'' fuel hty hE hq
                    (Inox.FMono.ftruth_of_bool (Lowered.eval_bool_ok hd))
                refine ⟨max N1 N2, fun f hf => ?_⟩
                have e2 := e2 f (by omega)
                have e1 := e1 f (by omega)
                simp only [fevalA]
                rw [feval_orA, feval_orA]
                simp [feval_boolA, e1, e2]
              | false =>
                simp only [Bool.false_eq_true, dite_false] at he
                rw [feval_orA] at he
                cases he
            · cases he
            · cases he
        · cases he
        · cases he
      · cases h
    · split at h
      · next x T body g b'' =>
        split at h
        · next k rs hk hrs =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
          obtain ⟨⟨⟨⟨hpk, hne⟩, hlen⟩, hcomp⟩, hb⟩ := h
          have hux : uwitVar S.wraps ω x .IntegerType = some (k, .int) := by
            simp [uwitVar, hk, pwitKind, uwitKind, witKind]
          have hall1 : [Param.Param x .IntegerType].all (pickOk M S.wraps ω tps) = true := by
            simp [hpk]
          obtain ⟨hp1, hn1⟩ := pick_spec (E := env) hO hTW hU htps hty hall1
          obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps ω (env_vars env') [Param.Param x .IntegerType] =
              [v] := ⟨_, rfl⟩
          rw [hv] at hp1 hn1
          -- the value of the parameter is an integer
          have hvi : ∃ i, v = .IntV i := by
            have hw : O.WF (.params_have_types Ps env [v] [.Param x .IntegerType]) :=
              Oracle.WF.params_cons (by wf_leaf) (by wf_leaf)
            rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wfc hw), Bool.and_eq_true] at hp1
            have h1 := hp1.1
            rw [(hTW.so hO).has_type _ _ _ _ (by wfc_leaf)] at h1
            cases v <;> simp [prim_has_type] at h1 ⊢
          obtain ⟨i, rfl⟩ := hvi
          obtain ⟨tys, vars0⟩ := env
          -- each predicate of the chain is lowered to a guard of the same value, where those
          -- before it hold
          have hpart : ∀ (y : Id) (p gy : Expr) (as : List Expr),
              gcheck S (fun z => if z = y then some false else none)
                (uwctx Γ S.wraps ((y, k) :: ω) [.Param y .IntegerType]) as p gy = true →
              (∀ a ∈ as, ∃ fa, feval noGraph O Ps fa
                (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) a = .Ok (.BoolV true)) →
              ∃ c N, (∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' gy = .Ok c) ∧
                (c = true → ∃ fu, feval noGraph O Ps fu
                  (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) p = .Ok (.BoolV true)) := by
            intro y p gy as hgc has
            have huy : uwitVar S.wraps ((y, k) :: ω) y .IntegerType = some (k, .int) := by
              simp [uwitVar, pwitKind, uwitKind, witKind]
            have hall2 : [Param.Param y .IntegerType].all (pickOk M S.wraps ((y, k) :: ω) tps) =
                true := by
              simp only [pickOk, pparam, hux, Bool.and_eq_true] at hpk
              simp only [List.all_cons, List.all_nil, Bool.and_true, pickOk, pparam, huy,
                Bool.and_eq_true]
              exact hpk
            have hpick : pick up S.wraps ((y, k) :: ω) (env_vars env') [Param.Param y .IntegerType] =
                pick up S.wraps ω (env_vars env') [Param.Param x .IntegerType] := by
              simp only [pick, hux, huy]
            obtain ⟨-, hn2⟩ := pick_spec (E := Env.Env tys vars0) hO hTW hU htps hty hall2
            rw [hpick, hv] at hn2
            have hEy := envOk_uwctx (ω := (y, k) :: ω) (ps := [Param.Param y .IntegerType])
              (vs := [.IntV i]) (bs := [Binding.Binding y (.IntV i)]) hE
              (by simp [param_ids, bind_all]) hn2
            simp only [append_env] at hEy
            have htyy : env_types (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) = [] := by
              simpa [env_types] using hty
            obtain ⟨c, N, hm, hq⟩ := gcheck_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0
              (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) as p gy
              (kd := fun z => if z = y then some false else none)
              (fun z κ h => by
                split at h
                · next hz =>
                  cases h
                  subst hz
                  exact ⟨.IntV i, by simp [env_vars, lookup_var], by simp, fun _ => ⟨i, rfl⟩⟩
                · cases h) hEy htyy has hgc
            exact ⟨c, N, fun f hf => by simp [feval_boolA, hm f hf], hq⟩
          obtain ⟨c, N1, hand, hq0⟩ := chainCheck_eval hO hpart [] [] _ hcomp (by simp) (by simp)
          have hsnd : (rs.zip (chainGuards rs g)).map Prod.snd = chainGuards rs g :=
            List.map_snd_zip (by omega)
          have hfst : (rs.zip (chainGuards rs g)).map Prod.fst = rs :=
            List.map_fst_zip (by omega)
          rw [hsnd] at hand
          have hg1 : ∀ f, N1 ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok c := by
            intro f hf
            have ha := hand f hf
            by_cases h1 : rs.length = 1
            · rw [show chainGuards rs g = [g] by simp [chainGuards, h1], feval_andA] at ha
              split at ha
              · next b hb =>
                split at ha
                · next hbt =>
                  subst hbt
                  simp [feval_andA] at ha
                  rw [hb, ha]
                · next hbt =>
                  simp only [Result.Ok.injEq, Value.BoolV.injEq] at ha
                  subst ha
                  rw [hb]
                  simp only [Bool.not_eq_true] at hbt
                  rw [hbt]
              · cases ha
              · cases ha
            · rw [show chainGuards rs g = chainAnds g by simp [chainGuards, h1]] at ha hlen
              cases g with
              | And gs => simp only [chainAnds] at ha; simp [feval_boolA, fevalA, ha]
              | _ => simp [chainAnds] at hlen; exact absurd (List.length_eq_zero_iff.1 hlen.symm) hne
          have hq : c = true → ∀ a ∈ rs,
              O.DetC QEquiv.SQ (.holds Ps (env_bind (Env.Env tys vars0) a.1 (.IntV i)) a.2) true := by
            intro hc a ha
            rw [← hfst] at ha
            obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
            obtain ⟨fu, hev⟩ := hq0 hc b hb
            obtain ⟨hhw, hhv⟩ := Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool hev)
            exact hTW.det hO hhv
          cases c with
          | false =>
            exact ⟨N1, fun f hf => by simp [fevalA, hg1 f hf]⟩
          | true =>
            -- the parameter is of the chain of refinements, so the instance of the quantifier
            -- holds
            have hrt := refChain_has_type (env := Env.Env tys vars0) hTW T rs hrs (hq rfl)
            have hpr : O.params_have_types Ps (Env.Env tys vars0) [.IntV i]
                [.Param x T] = true :=
              hTW.params_cons_up hO (hTW.detC _ _ hrt) (hO.params_of_det Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
            obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x .IntegerType]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge
              hBase hNT hDk hS0 hTI hU htps n _ _ body b'' m (by simpa [env_types] using hty) hE' hb hb2
            exact ⟨max N1 N2, fun f hf => by
              simp [fevalA, hg1 f (by omega), feval_boolA, e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next x T body t k' b'' =>
        split at h
        · next k T' hk htI =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨hkk, hrc⟩, hTT⟩, hpk⟩, hb⟩ := h
          subst k'
          have hpe : pair_type [] [] [] T' T = some [] := by
            unfold pairNil at hTT
            split at hTT
            · next h' => exact Inox.Rules.pairTypeFuel_eq h'
            · cases hTT
          have hux : uwitVar S.wraps ω x .IntegerType = some (k, .int) := by
            simp [uwitVar, hk, pwitKind, uwitKind, witKind]
          have hall1 : [Param.Param x .IntegerType].all (pickOk M S.wraps ω tps) = true := by
            simp [hpk]
          obtain ⟨hp1, hn1⟩ := pick_spec (E := env) hO hTW hU htps hty hall1
          obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps ω (env_vars env') [Param.Param x .IntegerType] =
              [v] := ⟨_, rfl⟩
          rw [hv] at hp1 hn1
          -- the value of the parameter is an integer
          have hvi : ∃ i, v = .IntV i := by
            have hw : O.WF (.params_have_types Ps env [v] [.Param x .IntegerType]) :=
              Oracle.WF.params_cons (by wf_leaf) (by wf_leaf)
            rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wfc hw), Bool.and_eq_true] at hp1
            have h1 := hp1.1
            rw [(hTW.so hO).has_type _ _ _ _ (by wfc_leaf)] at h1
            cases v <;> simp [prim_has_type] at h1 ⊢
          obtain ⟨i, rfl⟩ := hvi
          -- the variable of the query has its value
          obtain ⟨-, v', rv, hl⟩ := hn1.1 k .int hux
          have hv' : v' = .IntV i := vk_primLike_eq rfl rfl rv
          subst hv'
          obtain ⟨gt, hgt, hgtv⟩ := hTI t T' htI hrc
          obtain ⟨c, hc, hcT⟩ := hgtv i
          have hcall : ∀ f, 1 ≤ f →
              feval_boolA (asmC G O P) G O P f env' (.FunctionInvocation t [] [.Variable k]) =
                .Ok c := by
            intro f hf
            simp only [feval_boolA, fevalA, feval_listA, hl]
            rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
            simp only [hc]
          cases c with
          | false =>
            exact ⟨1, fun f hf => by simp [fevalA, hcall f hf]⟩
          | true =>
            -- the typing symbol holds, so the parameter is of its type, whose refinements have
            -- no free variables, and the instance of the quantifier at it holds
            obtain ⟨tys, vars0⟩ := env
            simp only [env_types] at hty
            subst hty
            have hty1 : O.has_type Ps (.Env [] vars0) (.IntV i) T = true := by
              have := hTW.respecting _ _ (sq_has_type_alpha (P := Ps) (v := .IntV i)
                (tys := []) (v1 := []) (v2 := vars0) hpe)
              simp only [Oracle.answer] at this
              rw [← this]; exact hcT rfl
            have hpr : O.params_have_types Ps (Env.Env [] vars0) [.IntV i] [.Param x T] = true :=
              hTW.params_cons_up hO hty1 (hO.params_of_det Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
            obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x .IntegerType]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge
              hBase hNT hDk hS0 hTI hU htps n _ _ body b'' m (by simp [env_types]) hE' hb hb2
            exact ⟨max 1 N2, fun f hf => by
              simp [fevalA, hcall f (by omega), feval_boolA, e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next x T body g k' b'' =>
        split at h
        · next k g0 s' hk htf =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨hkk, hgg⟩, htk⟩, hpw⟩, hb⟩ := h
          subst k' g0
          have hmem := typFnOf_mem htf
          -- the value of the variable of the query, of the datatype of the typing function
          obtain ⟨T', hlk, hT'⟩ : ∃ T', tps.lookup k = some T' ∧ T' = .ADTType s' [] := by
            cases hlk : tps.lookup k with
            | none => simp [hlk] at htk
            | some T' => simp only [hlk] at htk; exact ⟨T', rfl, Inox.Lowered.tyEq_eq _ _ _ htk⟩
          subst hT'
          obtain ⟨v', hl, hwv⟩ := htps k _ hlk (by simp [uwitKind])
          rcases hwv with hwv | ⟨s'', he', E', ht⟩
          · cases v' <;> simp [WitV] at hwv
          cases he'
          obtain ⟨b, f0, hb0⟩ := hU.total v' T g s' E' (env_types env') hmem ht
          cases b with
          | false =>
            exact ⟨f0, fun f hf => by simp [fevalA, feval_boolA, feval_listA, hl, hb0 f hf]⟩
          | true =>
            -- the typing function holds, so the value of the input is of the type, and the
            -- instance of the quantifier at it holds
            obtain ⟨hty1, hvr, hhas, hdf⟩ :=
              hU.guarded v' T g s' env E' hmem hty ht ⟨f0, _, hb0 f0 (le_refl _)⟩
            have hpr : O.params_have_types Ps env [up v'] [.Param x T] = true :=
              hTW.params_cons_up hO hty1 (hO.params_of_det Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
            obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hux : uwitVar S.wraps ω x T = some (k, fieldKindOfTy T) := by
              cases T with
              | ADTType s0 Ts =>
                cases Ts with
                | nil => simp at hpw
                | cons => simp [uwitVar, hk, pwitKind, fieldKindOfTy]
              | _ => simp at hpw
            have hn1 : UOk S.ctors C S.kinds Cd S.wraps ω (env_vars env') CT [.Param x T] [up v'] := by
              simp only [UOk, and_true]
              intro y k1 h1
              rw [hux] at h1
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              exact ⟨hhas, v', vk_of_vr_df (fieldKindOfTy_plain _) hvr hdf, hl⟩
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x T]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge
              hBase hNT hDk hS0 hTI hU htps n _ _ body b'' m (by simpa [env_types] using hty) hE' hb hb2
            exact ⟨max f0 N2, fun f hf => by
              simp [fevalA, feval_boolA, feval_listA, hl, hb0 f (by omega), e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next x T body =>
        split at h
        · next k rs hk hrs =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨hpk, htriv⟩, hb⟩ := h
          have hux : uwitVar S.wraps ω x .IntegerType = some (k, .int) := by
            simp [uwitVar, hk, pwitKind, uwitKind, witKind]
          have hall1 : [Param.Param x .IntegerType].all (pickOk M S.wraps ω tps) = true := by
            simp [hpk]
          obtain ⟨hp1, hn1⟩ := pick_spec (E := env) hO hTW hU htps hty hall1
          obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps ω (env_vars env') [Param.Param x .IntegerType] =
              [v] := ⟨_, rfl⟩
          rw [hv] at hp1 hn1
          have hvi : ∃ i, v = .IntV i := by
            have hw : O.WF (.params_have_types Ps env [v] [.Param x .IntegerType]) :=
              Oracle.WF.params_cons (by wf_leaf) (by wf_leaf)
            rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wfc hw), Bool.and_eq_true] at hp1
            have h1 := hp1.1
            rw [(hTW.so hO).has_type _ _ _ _ (by wfc_leaf)] at h1
            cases v <;> simp [prim_has_type] at h1 ⊢
          obtain ⟨i, rfl⟩ := hvi
          obtain ⟨tys, vars0⟩ := env
          -- the predicates are `true`, so the parameter is of the refinements
          have hrt := refChain_has_type (env := Env.Env tys vars0) (i := i) hTW T rs hrs
            fun a ha => by
              obtain ⟨y, p⟩ := a
              have hp : p = .BooleanLiteral true := isTrueLit_eq (htriv _ ha)
              subst hp
              have hev : feval noGraph O Ps fuel
                  (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) (.BooleanLiteral true) =
                  .Ok (.BoolV true) := by simp [fevalA]
              obtain ⟨hhw, hhv⟩ := Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool hev)
              exact hTW.det hO hhv
          have hpr : O.params_have_types Ps (Env.Env tys vars0) [.IntV i]
              [.Param x T] = true :=
            hTW.params_cons_up hO (hTW.detC _ _ hrt) (hO.params_of_det Oracle.Det.params_nil)
          obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
          obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
          cases heq
          have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x .IntegerType]) hE
            (by simpa [param_ids] using hbs) hn1
          rw [hx] at hb2
          exact true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge
            hBase hNT hDk hS0 hTI hU htps n _ _ body b' m (by simpa [env_types] using hty) hE' hb hb2
        · cases h
      · cases h
    · split at h
      · next x T body g b'' =>
        split at h
        · next k bs parts hk hdom =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.all_eq_true] at h
          obtain ⟨⟨⟨⟨hpk, hne⟩, hlen⟩, hcomp⟩, hb⟩ := h
          obtain ⟨vs, ks, hks, hwv', hux, hp1, hn1, hl⟩ :=
            tup_pick hO hTW hU htps hty hk hpk
          obtain ⟨tys, vars0⟩ := env
          -- each predicate is lowered to a guard of the same value
          have hgs : ∀ a ∈ parts.zip (chainGuards parts g), ∃ c N,
              (∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' a.2 = .Ok c) ∧
              (c = true → O.DetC QEquiv.SQ (.holds Ps (bindsEnv (Env.Env tys vars0) vs a.1.1) a.1.2)
                true) := by
            rintro ⟨⟨bnd, p⟩, gy⟩ ha
            obtain ⟨hbok, hgc⟩ := hcomp _ ha
            have hEy := envOk_selCtx (G := G) (O := O) (P := P) (K := S.ctors) (C := C)
              (T := S.kinds) (Cd := Cd) (B := B) hwv' hl bnd Γ (Env.Env tys vars0) hbok hE
            have htyy : env_types (bindsEnv (Env.Env tys vars0) vs bnd) = [] := by
              rw [bindsEnv_types]; exact hty
            obtain ⟨c, N, hm, hq⟩ := gcheck_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0
              _ [] p gy (bindsEnv_kinds hwv' hbok (Env.Env tys vars0)) hEy htyy (by simp) hgc
            refine ⟨c, N, fun f hf => by simp [feval_boolA, hm f hf], fun hc => ?_⟩
            obtain ⟨fu, hev⟩ := hq hc
            obtain ⟨hhw, hhv⟩ := Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool hev)
            exact hTW.det hO hhv
          obtain ⟨c, N1, hg1, hq⟩ := chainGuard_eval (Q := fun a : Binds × Expr =>
              O.DetC QEquiv.SQ (.holds Ps (bindsEnv (Env.Env tys vars0) vs a.1) a.2) true)
            hne hlen hgs
          cases c with
          | false =>
            exact ⟨N1, fun f hf => by simp [fevalA, hg1 f hf]⟩
          | true =>
            -- the tuple is of the domain, so the instance of the quantifier holds
            have hrt := tupDom_has_type (O := O) (Ps := Ps) (env := Env.Env tys vars0) hTW hdom hwv'
              (hq rfl)
            have hpr : O.params_have_types Ps (Env.Env tys vars0) [.TupleV vs]
                [.Param x T] = true :=
              hTW.params_cons_up hO (hTW.detC _ _ hrt) (hO.params_of_det Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
            obtain ⟨hb2, tys', vars', bs', heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x (.TupleType bs)]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge
              hBase hNT hDk hS0 hTI hU htps n _ _ body b'' m (by simpa [env_types] using hty) hE' hb hb2
            exact ⟨max N1 N2, fun f hf => by
              simp [fevalA, hg1 f (by omega), feval_boolA, e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next x T body =>
        split at h
        · next k bs parts hk hdom =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨hpk, htriv⟩, hb⟩ := h
          obtain ⟨vs, ks, hks, hwv', hux, hp1, hn1, hl⟩ :=
            tup_pick hO hTW hU htps hty hk hpk
          obtain ⟨tys, vars0⟩ := env
          -- the predicates are `true`, so the tuple is of the domain
          have hrt := tupDom_has_type (O := O) (Ps := Ps) (env := Env.Env tys vars0) hTW hdom hwv'
            fun a ha => by
              obtain ⟨bnd, p⟩ := a
              have hp : p = .BooleanLiteral true := isTrueLit_eq (htriv _ ha)
              subst hp
              have hev : feval noGraph O Ps fuel (bindsEnv (Env.Env tys vars0) vs bnd)
                  (.BooleanLiteral true) = .Ok (.BoolV true) := by simp [fevalA]
              obtain ⟨hhw, hhv⟩ := Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool hev)
              exact hTW.det hO hhv
          have hpr : O.params_have_types Ps (Env.Env tys vars0) [.TupleV vs]
              [.Param x T] = true :=
            hTW.params_cons_up hO (hTW.detC _ _ hrt) (hO.params_of_det Oracle.Det.params_nil)
          obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
          obtain ⟨hb2, tys', vars', bs', heq, hbs, hx⟩ := finst_ok hm2
          cases heq
          have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x (.TupleType bs)]) hE
            (by simpa [param_ids] using hbs) hn1
          rw [hx] at hb2
          exact true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge
            hBase hNT hDk hS0 hTI hU htps n _ _ body b' m (by simpa [env_types] using hty) hE' hb hb2
        · cases h
      · cases h
    · split at h
      · split at h
        · next x _ =>
          obtain ⟨⟨k, T1⟩, -, hk⟩ := List.any_eq_true.mp h
          exact true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hTI hU
            (ω := (x, k) :: ω) htps n Γ env _ b' fuel hty hE hk he
        · cases h
      · cases h


/-- Whether the values of `e` are Booleans: a call of a function without type arguments that is
inlined, whose body is one. -/
def boolShaped (S : LSig) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .FunctionInvocation f [] es => match S.inl f with
    | some (ps, body) => S.tenv.isEmpty && ps.length == es.length && boolShaped S n body
    | none => false
  | _ + 1, _ => false

theorem boolShaped_bool {O : Oracle} {Ps : Program} {S : LSig}
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams) :
    ∀ (n : Nat) (env : Env) (e : Expr) (fuel : Int) (v : Value), boolShaped S n e = true →
      feval noGraph O Ps fuel env e = .Ok v → ∃ b, v = .BoolV b
  | 0, _, _, _, _, h, _ => by simp [boolShaped] at h
  | n + 1, env, e, fuel, v, h, he => by
    cases e with
    | FunctionInvocation f tps es =>
      cases tps with
      | cons => simp [boolShaped] at h
      | nil =>
      simp only [boolShaped] at h
      cases hinl : S.inl f with
      | none => simp [hinl] at h
      | some pb =>
        obtain ⟨ps, body⟩ := pb
        simp only [hinl, Bool.and_eq_true] at h
        obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
        simp only [fevalA] at he
        split at he
        · next vs hvs =>
          obtain ⟨-, bs, -, hbody⟩ := fcall_inv rfl hFS he
          exact boolShaped_bool hInl n _ body _ v h.2 hbody
        · cases he
        · cases he
    | _ => simp [boolShaped] at h

/-- The variables that are conjuncts of `qs`. -/
def varConjs (qs : List Expr) : List Id := qs.filterMap fun
  | .Variable y => some y
  | _ => none

/-- Whether the constraint `q`, where it holds, is lowered to `q'`, which then holds, through the
`let`s of `Δ`: a variable `x` of `Δ`, bound to `a` where `Γx` lowers the variables, is lowered to
what `trueCheck` lowers `a` to where `x` holds, as where it is a conjunct, and an equality of two
of them, one of which holds, as the variables `K`, which are conjuncts, do, to the equality of
what `trueCheck` lowers them to. -/
def letsCheck (S : LSig) (M : List (Id × List Ty × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) :
    Nat → (Id → Option (Expr × LK)) → List (Id × (Id → Option (Expr × LK)) × Expr) →
      List Id → Expr → Expr → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, Γ, Δ, K, q, q' =>
    lowersCheck S 1000 Γ q q' .prim ||
    match q, q' with
    | .Let x a b, q' =>
      letsCheck S M ω tps n (bindCtx Γ x none) ((x, Γ, a) :: Δ.filter (·.1 != x))
        (K.filter (· != x)) b q'
    | .And qs, .And qs' => qs.length == qs'.length &&
      (qs.zip qs').all fun (a, a') => letsCheck S M ω tps n Γ Δ (K ++ varConjs qs) a a'
    | .Variable x, q' => match Δ.find? (·.1 == x) with
      | some (_, Γx, a) => trueCheck S M ω tps 1000 Γx a q'
      | none => false
    | _, _ => false

/-- The conjuncts of a conjunction. -/
def andArgs : Expr → Option (List Expr)
  | .And qs => some qs
  | _ => none

/-- The parameters of the quantifier `q` of the input matched with those, `ps'`, of the
quantifier of the query that it is lowered to, in order. -/
def fwits : Expr → List Param → List (Id × Id)
  | .Forall ps _, ps' => (param_ids ps).zip (param_ids ps')
  | _, _ => []

/-- Whether the constraint `q` of the input is lowered to the expression `q'` of the query where
it holds: as an expression (`lowersCheck`), as the assumption that it holds, `(assume q' true)`,
conjunct by conjunct, or, the negation of an implication, as the conjunction of its premise and
of the negation of its conclusion, or as a conjunction of what expressions that hold where it
does (`conjs`) are lowered to. A disjunction is lowered to a disjunction whose disjuncts before
the last are what those of `q` are lowered to, and whose last is lowered from the last of `q` where
it holds; anything that holds, a call of a function whose body is a quantifier among them, may be
lowered to a quantifier (`trueCheck`). The query may also assume what an expression of `T`, which
holds, is lowered to. -/
def holdsCheck (S : LSig) (Pi : Program) (qd : Id → Bool) (M : List (Id × List Ty × Id)) (Γ : Id → Option (Expr × LK))
    (T : List Expr) (cg : List (Ty × Id)) (ω : List (Id × Id)) (X : List Expr) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, q, q' =>
    lowersCheck S 1000 Γ q q' .prim ||
    (andArgs q').any (fun qs' =>
      qs'.all fun a' => (conjs 1000 q).any fun a => holdsCheck S Pi qd M Γ T cg ω X n a a') ||
    match q, q' with
    | q, .Assume p (.BooleanLiteral true) => holdsCheck S Pi qd M Γ T cg ω X n q p
    | q, .Assume p b' =>
      holdsCheck S Pi qd M Γ T cg ω X n q b' && T.any fun e => lowersCheck S 1000 Γ e p .prim
    | .And qs, .And qs' =>
      qs.length == qs'.length && (qs.zip qs').all fun (a, a') => holdsCheck S Pi qd M Γ T cg ω X n a a'
    | .Or [a], .Or [a'] => holdsCheck S Pi qd M Γ T cg ω X n a a'
    | .Or (a :: qs), .Or (a' :: qs') =>
      lowersCheck S 1000 Γ a a' .any && holdsCheck S Pi qd M Γ T cg ω X n (.Or qs) (.Or qs')
    | .Not (.Implies a b), .And [a', b'] =>
      holdsCheck S Pi qd M Γ T cg ω X n a a' && holdsCheck S Pi qd M Γ T cg ω X n (.Not b) b'
    | .IfExpr c a b, .IfExpr c' a' b' =>
      lowersCheck S 1000 Γ c c' .any && holdsCheck S Pi qd M Γ T cg ω X n a a' &&
        holdsCheck S Pi qd M Γ T cg ω X n b b'
    | q, .PropAssume (.Forall ps' b') (.BooleanLiteral true) =>
      ps'.all (fun p => (witKind (pparam p).2).isSome || qdTy qd (pparam p).2 ||
        tupTy (pparam p).2) &&
        trueCheck S M (fwits q ps' ++ ω) (ps'.map pparam) 1000 (shadow Γ (param_ids ps')) q b'
    | .PropNot (.Forall ps body), .Not b' =>
      X.any (Inox.Lowered.exprEq 1000 (.Forall ps body)) &&
        falseCheck S Pi cg ω 1000 Γ (.Forall ps body) b'
    | .Not (.FunctionInvocation f [] es), .Not b' =>
      X.any (Inox.Lowered.exprEq 1000 (.FunctionInvocation f [] es)) && match S.inl f with
        | some (ps, body) =>
          ps.length == es.length && falseCheck S Pi cg ω 1000 (inlineCtx Γ ps es) body b'
        | none => false
    | .Let x a b, .And [.Equals a1 a2, b'] =>
      (Inox.Simplified.subst x a 1000 b).any (Inox.Lowered.exprEq 1000 · b) &&
        Inox.Lowered.exprEq 1000 a1 a2 &&
        (lowersCheck S 1000 Γ a a1 .int || lowersCheck S 1000 Γ a a1 .prim) &&
        holdsCheck S Pi qd M Γ T cg ω X n b b'
    -- a quantifier of a conjunction, as the conjunction of the quantifiers of its conjuncts
    | .Forall ps (.And bs), .And qs' =>
      bs.length == qs'.length &&
        (bs.zip qs').all fun (b, a') => holdsCheck S Pi qd M Γ T cg ω X n (.Forall ps b) a'
    | _, _ => false


/-- The variables of the query that witness the parameters of those, with their types. -/
def Link.wkeys (L : Link) (R : InputRead) : List (Id × Ty) :=
  (Link.exs R).flatMap (witKeysC R.funs (L.wg R) L.ω)

/-- The quantifiers whose negations are conjuncts of `q`, `n` deep: those that are false where
`q` holds. -/
def conjNegs : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, q => match q with
    | .PropAnd qs => qs.flatMap (conjNegs n)
    | .PropNot (.Forall ps b) => [.Forall ps b]
    | _ => []

theorem conjNegs_topEx : ∀ {n : Nat} {q e : Expr}, e ∈ conjNegs n q → e ∈ topEx n q
  | 0, _, _, h => by simp [conjNegs] at h
  | n + 1, q, e, h => by
    simp only [conjNegs] at h
    split at h
    · next qs =>
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp h
      simp only [topEx]
      exact List.mem_flatMap.mpr ⟨a, ha, conjNegs_topEx he⟩
    · next ps b =>
      simp only [List.mem_singleton] at h
      subst h
      simp [topEx]
    · simp at h

/-- The names of the witnesses that the query leaves out (`ωg`), with their types. -/
def Link.gkeys (L : Link) (R : InputRead) : List (Id × Ty) :=
  (Link.exs R).flatMap (witKeysC R.funs (L.wg R) L.ωg)

/-- Whether the variable `y` of the query, which witnesses a parameter of a sort, witnesses one
of a negated quantifier that is a conjunct of a constraint of the input, which then has a
witness. -/
def adtWitOk (R : InputRead) (L : Link) (y : Id) : Bool :=
  R.final.any fun q => (conjNegs 1000 q).any fun
    | .Forall ps _ => (keysOf (L.wg R) L.ω ps).any (·.1 == y)
    | _ => false

/-- Whether the variable `y` of the query is negated in `Qt`. -/
def negated (Qt : List Expr) (y : Id) : Bool :=
  Qt.any fun | .Not (.Variable z) => z == y | _ => false

/-- An expression of the query that no constraint of the input is lowered to, but that values of
the variables of the query make true whatever the values of those of the input: `true`, or a
Boolean variable of the query that is matched with no variable of the input, or its negation,
when the variable isn't also negated, in which case it is false. -/
def litOk (L : Link) (W : List (Id × Ty)) (Γt : List (Id × Ty)) (Qt : List Expr) :
    Expr → Bool
  | .BooleanLiteral true => true
  | .Variable y => L.pre y == none && (W.lookup y).isNone && Γt.any (·.1 == y) && !negated Qt y &&
    (Γt.lookup y matches some .BooleanType)
  | .Not (.Variable y) => L.pre y == none && (W.lookup y).isNone && Γt.any (·.1 == y) &&
    (Γt.lookup y matches some .BooleanType)
  | .Equals (.Variable y) (.Variable y') => y == y' && Γt.any (·.1 == y) &&
    (Γt.lookup y matches some .IntegerType)
  | _ => false

/-- An expression of the query that defines a Boolean variable `d` of its own as whether two
function values `a` and `b` differ at a point `w`, both variables of the query that are matched
with no variable of the input: the values of `d` and `w` make it true. -/
def witOk (L : Link) (W : List (Id × Ty)) (Γt : List (Id × Ty)) (Qt : List Expr) : Expr → Bool
  | .Equals (.Variable d) (.Not (.Equals (.Application (.Variable a) [.Variable w])
      (.Application (.Variable b) [.Variable w']))) =>
    w == w' && L.pre d == none && (W.lookup d).isNone && (Γt.lookup d matches some .BooleanType) &&
      L.pre w == none && (W.lookup w).isNone && (Γt.lookup w).isSome &&
      Qt.all (fun q => match q with
        | .Variable z | .Not (.Variable z) => z != d && z != w
        | _ => true) &&
      (Γt.lookup a matches some (.FunctionType _ _)) && (Γt.lookup b matches some (.FunctionType _ _))
  | _ => false

/-- The variables of the query of the integers that are matched with no variable of the input,
which may be the skolems of quantifiers of the input that hold (`letsCheck`). -/
def skolemVars (L : Link) (Γt : List (Id × Ty)) : List (Id × Ty) :=
  Γt.filter fun (y, T) => L.pre y == none && (T matches .IntegerType)

/-- The expression `e` of the input with the constructors, the fields and the functions that `κ`,
`σ` and `φ` match, `n` deep, and without type arguments. -/
def renameE (fs : List FunDef) (κ σ φ : List (Id × Id)) (d : Nat) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r := renameE fs κ σ φ d n
    match e with
    | .IsConstructor a c => .IsConstructor (r a) ((κ.lookup c).getD c)
    | .ADT c _ es => .ADT ((κ.lookup c).getD c) [] (es.map r)
    | .ADTSelector a f => .ADTSelector (r a) ((σ.lookup f).getD f)
    | .FunctionInvocation f _ es =>
      let call := .FunctionInvocation ((φ.lookup f).getD f) [] (es.map r)
      -- a function of the input that no function of Logos is matched with is inlined, as the
      -- lowering checks inline it (`Inox.Lowered.LSig.inl`), `d` deep
      match d, φ.lookup f, lookup_fun fs f with
      | d + 1, none, .Ok (.FunDef _ [] ps _ _ b) =>
        if ps.length == es.length then
          match (ps.zip es).foldlM (m := Option)
              (fun e (x, a) => Inox.Simplified.subst x a 1000 e) b with
          | some b' => renameE fs κ σ φ d n b'
          | none => call
        else call
      | _, _, _ => call
    | .Assume a b => .Assume (r a) (r b)
    | .IfExpr c a b => .IfExpr (r c) (r a) (r b)
    | .Not a => .Not (r a)
    | .And es => .And (es.map r)
    | .Or es => .Or (es.map r)
    | .Implies a b => .Implies (r a) (r b)
    | .Equals a b => .Equals (r a) (r b)
    | .Let x a b => .Let x (r a) (r b)
    | .Plus a b => .Plus (r a) (r b)
    | .Minus a b => .Minus (r a) (r b)
    | .Times a b => .Times (r a) (r b)
    | .LessThan a b => .LessThan (r a) (r b)
    | .GreaterThan a b => .GreaterThan (r a) (r b)
    | .LessEquals a b => .LessEquals (r a) (r b)
    | .GreaterEquals a b => .GreaterEquals (r a) (r b)
    | e => e

/-- `e` with the calls of functions of the input without type parameters that `φ` doesn't match
with functions of the query, at variables that aren't their parameters, in place of their bodies
at the variables, as the lowering inlines them. -/
def inlineE (funs : List FunDef) (φ : List (Id × Id)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r := inlineE funs φ n
    match e with
    | .FunctionInvocation f tps es =>
      let es' := es.map r
      if (φ.lookup f).isSome || !tps.isEmpty then .FunctionInvocation f tps es' else
      match lookup_fun funs f with
      | .Ok (.FunDef _ [] ps _ _ b) =>
        let xs := ps
        let vs := es'.filterMap fun | .Variable y => some y | _ => none
        if xs.length == es'.length && vs.length == es'.length && vs.all (!xs.contains ·) then
          match (xs.zip vs).foldlM (m := Option)
            (fun e (x, y) => Inox.Simplified.subst x (.Variable y) 1000 e) b with
          | some b' => r b'
          | none => .FunctionInvocation f tps es'
        else .FunctionInvocation f tps es'
      | _ => .FunctionInvocation f tps es'
    | .IfExpr c a b => .IfExpr (r c) (r a) (r b)
    | .Not a => .Not (r a)
    | .And es => .And (es.map r)
    | .Or es => .Or (es.map r)
    | .Implies a b => .Implies (r a) (r b)
    | .Equals a b => .Equals (r a) (r b)
    | .Assume a b => .Assume (r a) (r b)
    | e => e

/-- The body of the function of the program of Logos that the function `s` of the query, which
no equation defines, is: that of the function of the input that is matched with it, with the
parameters named after those of `s` and the names that `L` matches (`renameE`), and the
functions that no function of Logos is matched with inlined. -/
def freeBodyRen (R : InputRead) (L : Link) (s : Sig) : Option Expr :=
  match L.φ.find? (·.2 == s.name) with
  | some (f, _) => match lookup_fun R.funs f with
    | .Ok (.FunDef _ _ ps _ _ b) =>
      if ps.length == s.params.length then
        ((ps.zip s.params).foldlM (m := Option)
          (fun e (x, y, _) => Inox.Simplified.subst x (.Variable y) 1000 e)
          b).map (renameE R.funs L.κ L.σ L.φ 8 1000)
      else none
    | _ => none
  | none => none

/-- The body of the function of the program of Logos that the function `s` of the query, which
no equation defines, is: the body of `freeBodyRen` where the body of the function of the input is
lowered to it, and otherwise the lowering of that body (`lower`), with its lets inlined and its
lambdas named by the constants of the link. Neither depends on the refinements of the results of
calls of the link (`Link.ur`, `Link.rf`), which the lowering doesn't read. -/
def freeBody (R : InputRead) (L : Link) (s : Sig) : Option Expr :=
  let L0 : Link := { L with ur := [], rf := [] }
  let lc : List Param → Expr → Option Id := fun ps b => ((L0.lm ++ L0.lc).find? fun m =>
    Inox.Lowered.paramsEq 1000 m.2.1 ps && Inox.Lowered.exprEq 1000 m.2.2.1 b).map (·.1)
  match L0.φ.find? (·.2 == s.name) with
  | some (f, _) => match lookup_fun R.funs f, (L0.sig R).funs f with
    | .Ok (.FunDef _ tp ps _ _ b), some (_, ks, k) =>
      if ps.length == s.params.length && ks.length == ps.length then
        let S := (L0.sig R).scope f tp
        let Γ := paramsCtx ps (s.params.map Prod.fst) ks
        let low : Option Expr := match k with
          | .sbv w => match atK (lower S lc 1000 Γ b) (.bv true w) with
            | some (.BVUnsignedToSigned b') => some b'
            | _ => none
          | k => atK (lower S lc 1000 Γ b) k
        match freeBodyRen R L0 s with
        | some b' =>
          let ok := match k with
            | .sbv w => lowersCheck S 1000 Γ b (.BVUnsignedToSigned b') (.bv true w)
            | k => lowersCheck S 1000 Γ b b' k
          if ok then some b' else low <|> some b'
        | none => low
      else freeBodyRen R L0 s
    | _, _ => freeBodyRen R L0 s
  | none => none

/-- The body of a free function of the result type `T` that the input gives none: a literal of
the integers where `T` is, and `true` otherwise. -/
def dfltBody : Ty → Expr
  | .IntegerType => .IntegerLiteral 0
  | _ => .BooleanLiteral true

/-- The bodies of the functions of the query that no equation defines. -/
def freeBodies (R : InputRead) (r : TermSteps) (L : Link) : List Expr :=
  (freeSigs r).map fun s => ((freeBody R L s).getD (dfltBody s.ret))

/-- The variable of the lowering of an invariant. -/
def invVar : Id := "inv$x"

/-- The context of the lowering of an invariant: its variable, of the kind `k`. -/
def invGamma (k : LK) : Id → Option (Expr × LK) := fun z =>
  if z = invVar then some (.Variable invVar, k) else none

/-- The kind of the values of the sort `s` of the input: that of the datatype of the sort where
the values of the sort are of it (`dsorts`, without type arguments), and otherwise any kind. -/
def invKind (R : InputRead) (L : Link) (s : Id) : LK :=
  if (L.sig R).dsorts s && ((L.sig R).dtargs s).isEmpty then .data s else .any

/-- The function of Logos that holds of the lowerings of the values of the sort `s` of the input:
the function that the invariant of the sort is lowered to, of a parameter of a kind that the
values of the sort are of (`invKind`) and a result of a primitive kind, where it is total in the equations of the certificate (`totalFns`)
and of a parameter of the type that the sort is lowered to. -/
def invLowFn (R : InputRead) (r : TermSteps) (L : Link) (s : Id) : Option Id :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort _ [] (some i) _) => match (L.sig R).funs i, (L.sig R).finst i with
    | some (g, [k1], k0), none =>
      if Sub (invKind R L s) k1 && Sub k0 .prim && (totalFns (dataOf r) (funEqs r)).contains g &&
          ((sigsR r).find? (·.name == g)).any (fun sg => match sg.params.map Prod.snd with
            | [B] => fieldTyOk L.μ (.ADTType s []) B
            | _ => false)
      then some g else none
    | _, _ => none
  | _ => none

/-- The refinements of the fields of the constructors of Logos: those of the fields of the
constructors of the input that `κ` and `σ` match with them, at the type arguments of the values
that are lowered to them (`targs`). -/
def Link.refinements (L : Link) (R : InputRead) : List Refinement :=
  R.ctors.flatMap fun
    | .Constructor c s fs => match L.κ.lookup c with
      | some c' =>
        -- the fields at the type arguments of the values lowered to `c'`, whose refinements
        -- may come from the type arguments, as that of `head : A` at `A = {y | y > 0}`
        let tps := match lookup_sort R.sorts s with
          | .Ok (.Sort _ tps _ _) => tps
          | _ => []
        fs.filterMap fun
        | .Param f T => match Inox.Simplified.substTy (tps.zip (L.targs R c')) T with
          -- (of a chain of refinements, the conjunction of their predicates, with their
          -- assumptions as conjunctions)
          | .RefinementType y U p =>
            (L.σ.lookup f).map fun f' => (c', f', y, normTop (chainPred R.funs y U p))
          -- a field of a sort with an invariant, which holds of its values
          | .ADTType s' [] => if L.iv.contains s' then match lookup_sort R.sorts s' with
            | .Ok (.Sort _ [] (some i) _) => match L.φ.lookup i, L.σ.lookup f with
              | some g, some f' => some (c', f', "inv$y", .FunctionInvocation g [] [.Variable "inv$y"])
              | _, _ => none
            | _ => none else none
          | _ => none
      | none => []

/-- The program of Logos, with the functions that no equation defines lowered from the input,
and the equality of functions of the input. -/
def linkProgram (R : InputRead) (r : TermSteps) (L : Link) : Program :=
  programWithR (dataOf r) (L.refinements R) r.equations
    (freeDefs (freeSigs r) (freeBodies R r L)) .NoFunctionEquality

/-- The sorts of the query whose typing is well-founded: those of Logos whose fields, as those of
the sorts they reach, are of integers, Booleans, strings, bit vectors, sorts or tuples
(`Inox.Bridge.simpleNames`), refined only by predicates of `PureExpr`, such as `y > 0`. -/
def qdOf (R : InputRead) (r : TermSteps) (L : Link) (s : Id) : Bool :=
  (L.refinements R).all (fun r => Inox.Input.pureExprCheck r.2.2.1 r.2.2.2) &&
    Inox.Bridge.simpleDataN (Inox.Bridge.simpleNames (dataOf r)) (dataOf r) &&
    (Inox.Bridge.simpleNames (dataOf r)).contains s && (findData (dataOf r) s).isSome

/-- The body `b` is lowered to the body `b'` of the kind of the result `k`: a signed bit-vector
to the unsigned bits of its signed view. -/
def funBodyCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (b b' : Expr) : LK → Bool
  | .sbv w => lowersCheck S 1000 Γ b (.BVUnsignedToSigned b') (.bv true w)
  | k => lowersCheck S 1000 Γ b b' k

theorem funBodyCheck_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {b b' : Expr} {k : LK}
    (h : funBodyCheck S Γ b b' k = true) : Lowers S Γ b b' k := by
  cases k
  case sbv w => exact .sbvOf ((lowers_sound _ 1000).1 _ _ _ _ h)
  all_goals exact (lowers_sound _ 1000).1 _ _ _ _ h

/-- The function `f` of the input is lowered to the function `g` of `P`. -/
def funCheck (S : LSig) (fs P : List FunDef) (f g : Id) (ks : List LK) (k : LK) : Bool :=
  match lookup_fun fs f, lookup_fun P g with
  | .Ok (.FunDef f0 tp ps _ _ b), .Ok (.FunDef g0 tp' ps' _ _ b') =>
    f0 == f && g0 == g && tp'.isEmpty && decide ps'.Nodup &&
      ps.length == ks.length && ps'.length == ks.length &&
      funBodyCheck (S.scope f tp) (paramsCtx ps ps' ks) b b' k
  | _, _ => false

/-- The fields `fs'` are those of `F` of the fields `fs`, position by position. -/
def fieldsOkB (F : Id → Option Id) : List Id → List Id → Bool
  | [], [] => true
  | f :: fs, f' :: fs' => F f == some f' && fieldsOkB F fs fs'
  | _, _ => false

theorem fieldsOk_of {F : Id → Option Id} : ∀ {fs fs' : List Id}, fieldsOkB F fs fs' = true →
    FieldsOk F fs fs'
  | [], [], _ => trivial
  | f :: fs, f' :: fs', h => by
    simp only [fieldsOkB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, fieldsOk_of h.2⟩
  | [], _ :: _, h => by simp [fieldsOkB] at h
  | _ :: _, [], h => by simp [fieldsOkB] at h

/-- The sort `s` of the sorts `ss` has no invariant. -/
def noInv (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort s0 _ none _) => s0 == s
  | _ => false

/-- The constructor `c` of the input is the constructor `c'` of `cs'`, with the fields of `S`
at the same positions, both of sorts without invariants. -/
def ctorCheck (S : LSig) (cs : List Constructor) (_ss : List ADTSort) (cs' : List Constructor)
    (ss' : List ADTSort) (c c' : Id) : Bool :=
  match lookup_ctor cs c, lookup_ctor cs' c' with
  | .Ok (.Constructor c0 _s fs), .Ok (.Constructor c1 s' fs') =>
    c0 == c && c1 == c' && noInv ss' s' &&
      fieldsOkB S.fields (fieldNames fs) (fieldNames fs')
  | _, _ => false

theorem fieldKinds_of {F : Id → Option (Id × LK)} {K : Param → LK} {s : Id} :
    ∀ {fs : List Param}, fs.all (fieldKindOk F K s) = true → FieldKinds F s fs (fs.map K)
  | [], _ => trivial
  | .Param f T :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨fieldKindOk_eq h.1, fieldKinds_of h.2⟩

theorem fieldKinds_subst {F : Id → Option (Id × LK)} {s : Id} (σ : List (Id × Ty)) :
    ∀ {fs : List Param} {ks : List LK},
      FieldKinds F s (Inox.Simplified.substParams σ fs) ks → FieldKinds F s fs ks
  | [], [], _ => trivial
  | .Param _ _ :: _, _ :: _, h => ⟨h.1, fieldKinds_subst σ h.2⟩
  | [], _ :: _, h | .Param _ _ :: _, [], h => h.elim

theorem fieldKinds_instFields {L : Link} {R : InputRead} {F : Id → Option (Id × LK)} {s : Id}
    {fs : List Param} {ks : List LK} (h : FieldKinds F s (L.instFields R s fs) ks) :
    FieldKinds F s fs ks := by
  unfold Link.instFields at h
  split at h
  · exact fieldKinds_subst _ h
  · exact h

theorem ctorOf_of {cs : List Constructor} {ss : List ADTSort} {c s : Id} {fs : List Param}
    {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs)) (hs : noInv ss s = true) :
    CtorOf c fs (.Program fns cs ss is eqm ft) := by
  unfold noInv at hs
  split at hs
  · next s0 tps eq h =>
    simp only [beq_iff_eq] at hs
    subst hs
    exact ⟨s0, tps, eq, hc, h⟩
  · cases hs

/-- The uninterpreted functions that definitions call and the query calls, without type
parameters, have the functions of no parameters `υ` gives, distinct, which give integers, which
no equation defines and the lowering doesn't call otherwise, and the functions that `ψ` gives,
which `appCheck` checks. -/
def unintsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  decide (L.υ.map Prod.snd).Nodup &&
  L.υ.all fun (f, c) =>
    (R.unintTys.find? (·.1 == f)).any (fun (_, tps, T) => (match L.θs.lookup f with
      | none => tps.isEmpty
      | some θ => θ.length == tps.length && (L.fieldFnTy R f).isNone) &&
      (!R.total || totalFnTy (tyAt (tps.zip ((L.θs.lookup f).getD [])) T))) &&
    (R.vars.lookup f).isNone && (L.ψ.lookup f).isSome &&
    (sigsOf r.equations).all (·.name != c) && L.φ.all (·.2 != c) && L.ψ.all (·.2 != c) &&
    L.ψr.all (·.2 != c) && L.gt.all (·.1 != c) &&
    (freeSigs r).any fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType

/-- The link `L` without the variables that the query doesn't have, and without the constructors
and the uninterpreted functions that the check of their own entries refuses, which the input then
doesn't use: a witness names
every constructor and uninterpreted function of the input, which the constraints may not need. -/
def Link.prune (R : InputRead) (r : TermSteps) (L : Link) : Link :=
  let S := L.sig R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  { L with
    ρ := L.ρ.filter fun (_, y) => Γt.any (·.1 == y)
    -- the functions of the query that neither an equation defines nor are free functions with
    -- bodies (those that only facts of evaluated calls mention) aren't linked
    φ := L.φ.filter fun (_, g) => (sigsOf r.equations).any (·.name == g) ||
      (freeSigs r).any fun s => s.name == g && !s.app && !s.fail
    κ := L.κ.filter fun (c, _) => match S.ctors c with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) c c'
      | none => true
    υ := L.υ.filter fun (f, c) =>
      (R.unintTys.find? (·.1 == f)).any (fun (_, tps, T) => (match L.θs.lookup f with
        | none => tps.isEmpty
        | some θ => θ.length == tps.length && (L.fieldFnTy R f).isNone) &&
        (!R.total || totalFnTy (tyAt (tps.zip ((L.θs.lookup f).getD [])) T))) &&
      (R.vars.lookup f).isNone && (L.ψ.lookup f).isSome &&
      (sigsOf r.equations).all (·.name != c) && L.φ.all (·.2 != c) && L.ψ.all (·.2 != c) &&
      (freeSigs r).any fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType }

/-- The functions of the equations that merge maps, with the free functions that their bodies call
and the key and value types of the maps they merge. -/
def mergesOf (r : TermSteps) : List MergeEntry :=
  (r.equations.map funOf).filterMap fun fd => match fd with
    | .FunDef g _ _ _ _ _ => (Inox.MergeFn.mergeShape fd).bind fun (h, c, _, _, _, _, keyTy) =>
      match (freeSigs r).find? (·.name == h) with
      | some s => match s.ret with
        | .MapType _ valTy => some { g, h, c, keyTy, valTy }
        | _ => none
      | none => none

/-- Whether a lowered type `K` is a valid key type of a map-merge function: a primitive key type
(integers, Booleans, reals, bit-vectors) or a nullary datatype whose constructors each take a
single integer field in both `D` and `cs`. -/
def mergeKeyCheck (D : List Data) (cs : List Constructor) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ => true
  | .ADTType k [] =>
    D.all (fun d => d.name != k || d.ctors.all fun cf => cf.2 matches [(_, .IntegerType)]) &&
    cs.all (fun | .Constructor _ s ps => s != k || ps matches [.Param _ .IntegerType])
  | _ => false

/-- The function `m.g` of the equations merges maps, with `m.h` and `m.c`: its body is
`Inox.MergeFn.mergeBody` over key type `m.keyTy`, `m.keyTy` passes `mergeKeyCheck`, `m.h` is a
free function of a code, a set and two maps of keys `m.keyTy` and values `m.valTy` to a map of
their types, `m.c` is a free function of no parameters of an integer, and nothing else gives them
graphs or bodies. -/
def mergeCheck (R : InputRead) (r : TermSteps) (L : Link) (m : MergeEntry) : Bool :=
  let D := dataOf r
  (sigsOf r.equations).any (·.name == m.g) &&
  (match lookup_fun (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) m.g with
   | .Ok (.FunDef g0 tps ps pts rt b) => g0 == m.g &&
     match Inox.MergeFn.mergeShape (.FunDef g0 tps ps pts rt b) with
     | some (h', c', p1, p2, p3, x, K) =>
       h' == m.h && c' == m.c && Inox.Lowered.tyEq 100 K m.keyTy &&
       x != p1 && x != p2 && x != p3 && p1 != p2 && p1 != p3 && p2 != p3 &&
       mergeKeyCheck D (D.flatMap (ctorsOfDataR (L.refinements R))) m.keyTy &&
       (freeSigs r).any (fun s => s.name == m.h && match s.params.map Prod.snd, s.ret with
         | [.IntegerType, .SetType K1, .MapType K2 B1, .MapType K3 B2], .MapType K4 B3 =>
           Inox.Lowered.tyEq 100 K1 m.keyTy && Inox.Lowered.tyEq 100 K2 m.keyTy &&
             Inox.Lowered.tyEq 100 K3 m.keyTy && Inox.Lowered.tyEq 100 K4 m.keyTy &&
             Inox.Lowered.tyEq 100 B1 m.valTy && Inox.Lowered.tyEq 100 B2 m.valTy &&
             Inox.Lowered.tyEq 100 B3 m.valTy
         | _, _ => false)
     | none => false
   | _ => false) &&
  (freeSigs r).any (fun s => s.name == m.c && s.params.isEmpty && s.ret matches .IntegerType) &&
  m.h != m.c && (L.appTy R m.h).isNone && (L.appTy R m.c).isNone &&
  L.υ.all (fun p => p.2 != m.h && p.2 != m.c) && L.mg.all (·.h != m.c) &&
  L.φ.all (fun p => p.2 != m.h && p.2 != m.c) &&
  (sigsOf r.equations).all (fun s => s.name != m.h && s.name != m.c)

/-- The free function `g` of the query is one that constant maps of keys of the type `K` and
values of the type `V` are lowered to calls of: a function of a value of `V` to a map of these
types, of the fragment, that nothing else gives a graph or a body. -/
def constCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Ty × Ty → Bool
  | (g, K, V) =>
  (freeSigs r).any (fun s => s.name == g &&
    (match s.params.map Prod.snd with
      | [V'] => Inox.Lowered.tyEq 100 V' V
      | _ => false) &&
    match s.ret with
    | .MapType K' V' => Inox.Lowered.tyEq 100 K' K && Inox.Lowered.tyEq 100 V' V
    | _ => false) &&
  (kind (dataOf r) (.MapType K V)).isSome && (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.h != g && m.c != g) && L.φ.all (·.2 != g) &&
  (sigsOf r.equations).all (·.name != g)

/-- The kinds relate values alike (`VK`): they are the same, or each is `.any` or `.data`. -/
def vkSame (a b : LK) : Bool :=
  Inox.Lowered.lkEqB a b || (a matches .any | .data _) && (b matches .any | .data _)

/-- The typing symbol `g` of the link holds of the variable `q` of the query, a function value:
`q` is the lowering of a variable of the input of a closed type of function values, to its code
(`.code`), and `g` is the typing symbol of that type at the kind `.prim`, whose values are codes. -/
def fnTypedAsm (R : InputRead) (L : Link) (g q : Id) : Bool :=
  R.vars.any fun (x, _) => match R.vars.lookup x with
    | some T => isFnTy (R.tyOf x T) && closedIn 100 [] (R.tyOf x T) &&
      (match L.ctx R x with
        | some (.Variable q', .code _) => q' == q
        | _ => false) &&
      (match L.tys.find? (·.1 == g) with
        | some (_, .prim, T') => Inox.Lowered.tyEq 100 T' (R.tyOf x T)
        | _ => false)
    | none => false

/-- The variables of the query that typing symbols of the link type: `(q, g)` where the input
variable `x`, whose type `R.tyOf x T` is no function type, is the variable `q` of the query at the kind
`k` (`Link.ctx`), and the first entry of `g` in `tys` is `(g, k', R.tyOf x T)`, the type of `x` with
its refinements, at a kind `k'` that relates values as `k` does (`vkSame`); or, where it is a
closed type of function values, `g` is the first typing symbol of the link of that type that holds
of the code `q` of `x` (`fnTypedAsm`). -/
def Link.typedVars (L : Link) (R : InputRead) : List (Id × Id) :=
  R.vars.filterMap fun (x, _) =>
    match R.vars.lookup x, L.ctx R x with
    | some T, some (.Variable q, k) =>
      if isFnTy (R.tyOf x T) then (L.tys.find? fun t => fnTypedAsm R L t.1 q).map fun t => (q, t.1)
      else
      match L.tys.find? (fun t => vkSame t.2.1 k && Inox.Lowered.tyEq 100 t.2.2 (R.tyOf x T)) with
      | some (g, _, _) =>
        match L.tys.find? (·.1 == g) with
        | some (_, k', T') =>
          if vkSame k' k && Inox.Lowered.tyEq 100 T' (R.tyOf x T) then some (q, g) else none
        | none => none
      | none => none
    | _, _ => none

/-- A type without the refinements of the elements of its sets and maps, as the link lowers
its values (`smKind`, `lowerQ`). -/
def stripRefs : Ty → Ty
  | .RefinementType _ U _ => stripRefs U
  | T => T

/-- `stripRefs` at the elements of a set or the keys and values of a map. -/
def smBase : Ty → Ty
  | .SetType A => .SetType (stripRefs A)
  | .MapType A B => .MapType (stripRefs A) (stripRefs B)
  | T => T

/-- A sort of sets of primitive values (`set_guard`). -/
def primSetSort : Ty → Bool
  | .SetType .IntegerType | .SetType .BooleanType | .SetType (.BVType _ _)
  | .SetType .StringType => true
  | _ => false

theorem primSetSort_spec {A : Ty} (h : primSetSort A = true) :
    ∃ E, A = .SetType E ∧ Inox.Bridge.QPrimTy E := by
  unfold primSetSort at h
  split at h
  · exact ⟨_, rfl, .inl rfl⟩
  · exact ⟨_, rfl, .inr (.inl rfl)⟩
  · exact ⟨_, rfl, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
  · exact ⟨_, rfl, .inr (.inr (.inr rfl))⟩
  · cases h

/-- `k` is the kind of the set or map type `T` (`smKind`). -/
def smKindIs (τ : List (Id × Id)) (ds : Id → Bool) (T : Ty) (k : LK) : Bool :=
  match smKind τ ds T, k with
  | some (.set e), .set e' => e == e'
  | some (.map a b), .map a' b' => a == a' && b == b'
  | _, _ => false

theorem smKindIs_eq {τ : List (Id × Id)} {ds : Id → Bool} {T : Ty} {k : LK}
    (h : smKindIs τ ds T k = true) : smKind τ ds T = some k := by
  unfold smKindIs at h
  split at h
  · simp only [beq_iff_eq] at h; subst h; assumption
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; assumption
  · cases h

/-- A typing symbol of the kind of the wrapper `c` of a type parameter, whose parameter is the
datatype `s` of `c`, which wraps the integers (`wrapOk`) and whose field has no refinement. -/
def wrapSymOk (R : InputRead) (r : TermSteps) (L : Link) (k : LK) (A : Ty) : Bool :=
  match k, A with
  | .wrap c, .ADTType s [] => wrapOk (dataOf r) c s && (L.refinements R).all (·.1 != c)
  | _, _ => false

/-- The typing symbol `g` of the link is a free function of the query of one parameter to the
Booleans, of the sort that lowers its type (`fieldTyOk`, or a sort of sets of primitive values for a set
at its kind) or, for a type of functions, of the integers of their codes, which no other table of the
graph answers, and no function of the input or equation of the query is: the graph answers it
with the typing of its type (`typingGraph`). -/
def tysCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × LK × Ty → Bool
  | (g, k, T) =>
  (k.plain || smKindIs L.τ (L.elemData R) (smBase T) k || k matches .wrap _) &&
  (freeSigs r).all (fun s => s.name != g ||
    s.params.length == 1 && (s.ret matches .BooleanType) && !s.app && !s.fail &&
      (match s.params.map Prod.snd with
        | [A] => k.plain && (fieldTyOk L.μ T A || isFnTy T && (A matches .IntegerType)) ||
          smKindIs L.τ (L.elemData R) (smBase T) k && primSetSort A ||
          wrapSymOk R r L k A
        | _ => false)) &&
  (freeSigs r).any (·.name == g) &&
  (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.h != g && m.c != g) && L.cs.all (·.1 != g) && L.fps.all (·.1 != g) &&
  (L.lm.lookup g).isNone && (L.lc.lookup g).isNone && L.φ.all (·.2 != g) &&
  r.equations.all (fun e => (sigOf e).name != g)

/-- What the link checks of a function `f` of the input whose calls are lowered to calls of the
free function `g` of the query, which the graph answers by the evaluation of the uninterpreted
function that the body of `f` calls (`gfInfo`): the free functions of the query named `g` are of
the types of `f`, no other table of the graph answers `g`, and `g` is no function of the input
and no equation of the query. -/
def gfCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Id → Bool
  | (f, g) =>
  (match gfInfo R f with
    | some (_, Ts, U) => (freeSigs r).all (fun s => s.name != g ||
        !s.app && !s.fail && tysEqB (s.params.map Prod.snd) Ts && tyEq 100 s.ret (baseTy U))
    | none => false) &&
  (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.h != g && m.c != g) && L.cs.all (·.1 != g) && L.fps.all (·.1 != g) &&
  (L.lm.lookup g).isNone && (L.lc.lookup g).isNone && L.tys.all (·.1 != g) &&
  L.φ.all (·.2 != g) && r.equations.all (fun e => (sigOf e).name != g)

/-- The comparison of floating-point numbers of an operation of SMT-LIB, by its name. -/
def fpCmpOf : String → Option Inox.Lowered.FpCmp
  | "eq" => some .eq
  | "lt" => some .lt
  | "gt" => some .gt
  | "leq" => some .le
  | "geq" => some .ge
  | _ => none

/-- The class of floating-point numbers of a test of SMT-LIB, by its name. -/
def fpClassOf : String → Option FPClass
  | "isZero" => some .ZeroClass
  | "isInfinite" => some .InfiniteClass
  | "isNaN" => some .NaNClass
  | "isNegative" => some .NegativeClass
  | "isPositive" => some .PositiveClass
  | "isNormal" => some .NormalClass
  | "isSubnormal" => some .SubnormalClass
  | _ => none

/-- The operation without a rounding mode on a floating-point number of an operation of SMT-LIB,
by its name. -/
def fpUnOf : String → Option Inox.Lowered.FpU
  | "neg" => some .neg
  | "abs" => some .abs
  | _ => none

/-- The operation without a rounding mode on two floating-point numbers of an operation of
SMT-LIB, by its name. -/
def fpBinOf : String → Option Inox.Lowered.FpB
  | "min" => some .min
  | "max" => some .max
  | _ => none

/-- The operation with a rounding mode on a floating-point number of an operation of SMT-LIB, by
its name. -/
def fpRUnOf : String → Option Inox.Lowered.FpRU
  | "sqrt" => some .sqrt
  | "roundToIntegral" => some .rti
  | _ => none

/-- The operation with a rounding mode on two floating-point numbers of an operation of SMT-LIB,
by its name. -/
def fpRBinOf : String → Option Inox.Lowered.FpRB
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .div
  | _ => none

/-- The operation on floating-point numbers that a function that the checker declares stands for,
by its name and its number of parameters (`Inox/Opaque.lean`): `inox.fp.lt!8!24!8!24` for `fp.lt`
on `Float32`, whose operands are all of one format, which the rounding mode adds nothing to, and
`inox.to_fp!11!53!8!24` for the conversion of a `Float32` to `Float64`, whose first two indices are
those of its result. -/
def fpFnOf (n : String) (arity : Nat) : Option Inox.Lowered.FpFn :=
  if n.startsWith "inox.fp." then
    match ((n.drop 8).toString.splitOn "!") with
    | [op, e, s] => match e.toInt?, s.toInt? with
      | some e, some s =>
        ((fpClassOf op).map fun c => .cls c e s).orElse fun _ =>
        ((fpUnOf op).map fun u => .un u e s).orElse fun _ =>
        ((fpRUnOf op).map fun u => .run u e s).orElse fun _ =>
        if op == "to_real" then some (.toReal e s) else none
      | _, _ => none
    | [op, w, e, s] =>
      -- the conversion to the bit-vectors of the width `w`
      match w.toInt?, e.toInt?, s.toInt? with
      | some w, some e, some s =>
        if op == "to_sbv" then some (.toBv true w e s)
        else if op == "to_ubv" then some (.toBv false w e s) else none
      | _, _, _ => none
    | [op, e, s, e', s'] =>
      if e == e' && s == s' then
        match e.toInt?, s.toInt? with
        | some e, some s =>
          ((fpCmpOf op).map fun c => .cmp c e s).orElse fun _ =>
          ((fpBinOf op).map fun o => .bin o e s).orElse fun _ =>
          (fpRBinOf op).map fun o => .rbin o e s
        | _, _ => none
      else none
    | [op, e, s, e', s', e'', s''] =>
      if op == "fma" && e == e' && s == s' && e == e'' && s == s'' then
        match e.toInt?, s.toInt? with
        | some e, some s => some (.fma e s)
        | _, _ => none
      else none
    | _ => none
  else if n.startsWith "inox.to_fp_unsigned!" then
    match ((n.drop 20).toString.splitOn "!") with
    | [e, s, w] => match e.toInt?, s.toInt?, ((w.drop 2).toString).toInt? with
      | some e, some s, some w' =>
        if w.startsWith "bv" && arity == 2 then some (.ofBv false w' e s) else none
      | _, _, _ => none
    | _ => none
  else if n.startsWith "inox.to_fp!" then
    match ((n.drop 11).toString.splitOn "!") with
    | [e, s, "Real"] => match e.toInt?, s.toInt? with
      | some e, some s => if arity == 2 then some (.ofReal e s) else none
      | _, _ => none
    | [e, s, w] => match e.toInt?, s.toInt?, ((w.drop 2).toString).toInt? with
      | some e, some s, some w' =>
        if !w.startsWith "bv" then none
        else if arity == 2 then some (.ofBv true w' e s)
        else if arity == 1 && w' == e + s then some (.fromBits e s)
        else none
      | _, _, _ => none
    | [e, s, e2, s2] => match e.toInt?, s.toInt?, e2.toInt?, s2.toInt? with
      | some e, some s, some e2, some s2 => if arity == 2 then some (.cast e s e2 s2) else none
      | _, _, _, _ => none
    | _ => none
  else none

/-- The free function `g` of the query is one that an operation `o` on floating-point numbers is
lowered to calls of: a function of the bit-vectors of the bits of its operands to the type of
its result (`Inox.Lowered.FpFn.params`, `Inox.Lowered.FpFn.ret`), that nothing else gives a graph
or a body. -/
def fpCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Inox.Lowered.FpFn → Bool
  | (g, o) =>
  (freeSigs r).any (fun s => s.name == g && !s.app && !s.fail &&
    (s.params.map Prod.snd).length == o.params.length &&
    ((s.params.map Prod.snd).zip o.params).all (fun p => Inox.Lowered.tyEq 100 p.1 p.2) &&
    Inox.Lowered.tyEq 100 s.ret o.ret) &&
  (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.h != g && m.c != g) && L.cs.all (·.1 != g) &&
  (L.lm.lookup g).isNone && L.φ.all (·.2 != g) &&
  (sigsOf r.equations).all (·.name != g)

/-- The instances of datatypes of the input with refined type arguments that its quantifiers
are over, with those of the fields of their constructors at these type arguments, `n` deep. -/
def typCands (R : InputRead) : List Ty :=
  let keep (U : Ty) : Bool := (U matches .ADTType _ (_ :: _)) && hasRef U
  let add (acc : List Ty) (U : Ty) : List Ty :=
    if acc.any (tyEq 100 U) then acc else acc ++ [U]
  let base := (((R.final ++ R.query).flatMap (qParams 1000)).map Prod.snd).filter keep
  (List.range 8).foldl (fun acc _ => (acc.flatMap fun
      | .ADTType s Ts => match lookup_sort R.sorts s with
        | .Ok (.Sort _ tps _ _) => (instCtors R s).flatMap fun
          | .Constructor _ _ fs => fs.filterMap fun
            | .Param _ U =>
              let U' := Inox.Simplified.substTy (tps.zip Ts) U
              if keep U' then some U' else none
        | _ => []
      | _ => []).foldl add acc) (base.foldl add [])

/-- The typing functions of the certificate, with their datatypes of Logos: the functions of
the equations of the names `ns` that Logos reads them with (`typingFunNames`), of one parameter
of a datatype. -/
def typingSigs (r : TermSteps) (ns : List String) : List (Id × Id) :=
  (sigsOf r.equations).filterMap fun sg =>
    if ns.contains sg.name then match sg.params with
      | [(_, .ADTType s' [])] => some (sg.name, s')
      | _ => none
    else none

/-- The typing functions of the link `L`: the instances of `typCands` with the typing functions
of their datatypes of Logos whose bodies are theirs (`typFnEntryOk`), with their own calls and
those of the fields of the previous round, `8` rounds. -/
def chooseTypFns (R : InputRead) (r : TermSteps) (ns : List String) (L : Link) :
    List (Ty × Id × Id) :=
  let Q := linkProgram R r L
  let M := if dataLinkCheck R L Q L.sortPairs then L.sortPairs else []
  let A0 := (typingSigs r ns).flatMap fun (g, s') => (typCands R).map fun T => (T, g, s')
  (List.range 8).foldl (fun A _ => A0.filter fun e => typFnEntryOk R L Q M (e :: A) e) []

/-- The types of the parameters of function values of a type. -/
def fnParamTys : Ty → List Ty
  | .FunctionType Ts _ => Ts
  | _ => []

/-- A name without its index: `x` for `x!11`. -/
def idBase (x : Id) : String := (x.splitOn "!").headD x

/-- The parameters `xs` with the variables of the query that witness the parameters of the first
run of entries of `ω` with the same names, up to their indices, in the same order. -/
def windowOf (xs : List Id) : List (Id × Id) → List (Id × Id)
  | [] => []
  | ω@(_ :: rest) =>
    let w := ω.take xs.length
    if w.length == xs.length && (xs.zip w).all (fun (x, y, _) => idBase x == idBase y) then
      xs.zip (w.map (·.2))
    else windowOf xs rest

/-- The parameters of the quantifiers that are the bodies of the functions whose calls the
constraints negate, with the variables of the query that witness them: where `ω` names none of
them, those that witness the parameters of a quantifier of the certificate with the same names up
to their indices, which the simplification renames. -/
def negWits (R : InputRead) (ω : List (Id × Id)) : List (Id × Id) :=
  (Link.exs R).flatMap fun
    | .FunctionInvocation f _ _ => match lookup_fun R.funs f with
      | .Ok (.FunDef _ _ _ _ _ (.Forall qs _)) =>
        if (param_ids qs).all (fun x => (ω.lookup x).isNone) then windowOf (param_ids qs) ω
        else []
      | _ => []
    | _ => []

/-- The types of the parameters of the quantifiers of `e`, within `n` levels. -/
def quantTys : Nat → Expr → List Ty
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall ps b => ps.map (fun | .Param _ T => T) ++ quantTys n b
    | .PropAnd es | .PropOr es | .And es | .Or es => es.flatMap (quantTys n)
    | .PropNot a | .Not a => quantTys n a
    | .PropImplies a b | .Implies a b | .PropAssume a b | .Assume a b => quantTys n a ++ quantTys n b
    | _ => []

/-- The types that `T` is made of, `T` first. -/
partial def subTys (T : Ty) : List Ty :=
  T :: match T with
  | .RefinementType _ B _ => subTys B
  | .FunctionType Ts U => (Ts ++ [U]).flatMap subTys
  | .TupleType Ts | .ADTType _ Ts => Ts.flatMap subTys
  | .PiType ps U | .SigmaType ps U => (ps.flatMap fun | .Param _ A => subTys A) ++ subTys U
  | .SetType A | .BagType A => subTys A
  | .MapType A B => subTys A ++ subTys B
  | _ => []

/-- The unfolded typings of sets in the expression `e` of the query, within `n` levels of
assumptions and conjunctions: `(ite (= q ∅) true (assume (= q (∪ {e} rest)) b))`, as the variable `q`
of the set, its element `e` and its rest `rest`. -/
def sdOf : Nat → Expr → List (Id × Id × Id)
  | 0, _ => []
  | _ + 1, .IfExpr (.Equals (.Variable q) (.FiniteSet [] _)) (.BooleanLiteral true)
      (.Assume (.Equals (.Variable q') (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e))
        (.Variable rest))) _) => if q' == q then [(q, e, rest)] else []
  | n + 1, .Assume a b => sdOf n a ++ sdOf n b
  | n + 1, .And es => es.flatMap (sdOf n)
  | _ + 1, _ => []

mutual
/-- The type of the input that a type of the query stands for: the sorts of the query that `μ`
gives to types of the input are those types. -/
def unTyμ (μ : List (Ty × Id)) : Ty → Ty
  | .ADTType s [] => match μ.find? (·.2 == s) with
    | some (T, _) => T
    | none => .ADTType s []
  | .FunctionType Ts U => .FunctionType (unTysμ μ Ts) (unTyμ μ U)
  | .TupleType Ts => .TupleType (unTysμ μ Ts)
  | T => T

/-- `unTyμ` of each type. -/
def unTysμ (μ : List (Ty × Id)) : List Ty → List Ty
  | [] => []
  | T :: Ts => unTyμ μ T :: unTysμ μ Ts
end


/-- The calls of functions in `e`, with their type arguments at the instance `Θ` of the type
parameters, `n` deep. -/
def callInsts (Θ : List (Id × Ty)) : Nat → Expr → List (Id × List Ty)
  | 0, _ => []
  | n + 1, e =>
    let inst (T : Ty) : Ty := match T with
      | .TypeParameter a => (Θ.lookup a).getD T
      | T => T
    let go (es : List Expr) : List (Id × List Ty) := es.flatMap (callInsts Θ n)
    match e with
    | .FunctionInvocation f tps es => (f, tps.map inst) :: go es
    | .UninterpretedCall _ _ es => go es
    | .Let _ v b => go [v, b]
    | .Lambda _ b => go [b]
    | .Forall _ b => go [b]
    | .Application g es => go (g :: es)
    | .ADT _ _ es => go es
    | .IsConstructor a _ => go [a]
    | .ADTSelector a _ => go [a]
    | .TupleSelect a _ => go [a]
    | .MapApply m k => go [m, k]
    | .MapUpdated m k v => go [m, k, v]
    | .ElementOfSet a b => go [a, b]
    | .SetAdd a b => go [a, b]
    | .SetUnion a b => go [a, b]
    | .SubsetOf a b => go [a, b]
    | .PropAnd es => go es
    | .PropOr es => go es
    | .PropNot a => go [a]
    | .PropImplies a b => go [a, b]
    | .PropIf a b c => go [a, b, c]
    | .PropEquals a b => go [a, b]
    | .PropAssume a b => go [a, b]
    | e => match kids e with
      | some (_, es) => go es
      | none => []

/-- The instances of the functions of the input with type parameters that the query calls them
at, through the bodies of the functions it calls, `n` times: each function that all its calls call
at the same integers and Booleans. They are only candidates, which the check of the lowering
checks. -/
@[irreducible] def funInsts (R : InputRead) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, θs => θs
  | n + 1, θs =>
    let cs := R.query.flatMap (callInsts [] 10000) ++ θs.flatMap fun (f, θ) =>
      match lookup_fun R.funs f with
      | .Ok (.FunDef _ tps _ _ _ b) => callInsts (tps.zip θ) 10000 b
      | _ => []
    let θs' := (cs.map (·.1)).eraseDups.filterMap fun f =>
      match cs.filter (·.1 == f) with
      | (_, θ) :: rest =>
        match lookup_fun R.funs f with
        | .Ok (.FunDef _ tps _ _ _ _) =>
          if !θ.isEmpty && θ.length == tps.length && θ.all atomTy &&
              rest.all (fun (_, θ') => Inox.Lowered.tysEqB θ' θ) then some (f, θ) else none
        | _ => none
      | [] => none
    funInsts R n θs'

/-- The graphs of their own of the lambdas `lams` named by integers that no function variable of
the input compares (those not in `known`), one for each type without refinements, which only they
apply, with the entries of `lc` that compare these lambdas through them. -/
@[irreducible] def lamCodeGraphs (R : InputRead) (L : Link) (lams : List (Id × List Param × Expr))
    (known : List Id) : List (Id × List Param × Expr × Id) × List (Id × Ty) :=
  let capTy (x : Id) : Ty := match L.ψ.lookup x with
    | none => .IntegerType
    | some g => ((L.appTy R g).filter fun
        | .FunctionType Ts U => Ts.all intOrBool && intOrBool U && (L.fnT.lookup g).isNone
        | _ => false).getD .IntegerType
  let lcTy (ps : List Param) (b : Expr) : Option Ty :=
    let Ts := param_types ps
    let xs := (L.ω ++ L.ωg).filter fun (x, _) => occurs_free x (.Lambda ps b)
    (ibTy (ibCtx (param_ids ps) Ts ++ xs.map fun (x, _) => (x, capTy x)) b).map
      (.FunctionType Ts ·)
  lams.foldl (fun (acc, wc) (y, ps, b) =>
    if known.contains y || acc.any (·.1 == y) then (acc, wc)
    else match lcTy ps b with
      | none => (acc, wc)
      | some T => match wc.find? (fun (_, U) => tyEq 100 (erase U) (erase T)) with
        | some (g, _) => (acc ++ [(y, ps, b, g)], wc)
        | none =>
          let g := "lamC$" ++ toString wc.length
          (acc ++ [(y, ps, b, g)], wc ++ [(g, T)])) ([], [])

/-- The graphs of their own of the types of the parameters of function values of the functions
of `φ`, at their instances, of integers and Booleans, that no graph of `L` applies (`fnTyGraph`),
one for each type without refinements. -/
@[irreducible] def paramCodeGraphs (R : InputRead) (L : Link) : List (Id × Ty) :=
  L.φ.foldl (fun acc (f, _) =>
    match lookup_fun R.funs f with
    | .Ok (.FunDef _ tps _ pts _ _) =>
      pts.foldl (fun acc T =>
        match Inox.Joined.tyAt (tps.zip ((L.θs.lookup f).getD [])) T with
        | .FunctionType As B =>
          let T := erase (.FunctionType As B)
          if !(As.all intOrBool && intOrBool B) ||
              (fnTyGraph (L.fg ++ L.cg R ++ L.wg R) T).isSome ||
              acc.any (fun (_, U) => tyEq 100 U T) then acc
          else acc ++ [("lamP$" ++ toString acc.length, T)]
        | _ => acc) acc
    | _ => acc) []

/-- The link that the checks are of: that of the certificate's lowering witness where it has
one, and the one that `pairs` finds otherwise, with the witnesses of the parameters of quantifiers
that the certificate gives (`readWitnesses`) in place of those that `pairs` finds. Any link will do for the theorem
(`no_input_solution`): a wrong one makes the checks fail. -/
def Link.choose (certificate : Sexp) (checked : Checked) (R : InputRead) (r : TermSteps) : Link :=
  -- the witnesses of the parameters of quantifiers that the certificate gives, before those that
  -- `pairs` finds
  let T := readWitnesses certificate checked
  let F := Link.found R r
  let F := { F with vars := T ++ F.vars.filter fun (x, _) => T.all (·.1 != x) }
  let L := match readLowering certificate checked with
    | some W => Link.prune R r (Link.ofWitness R r W F)
    | none => Link.ofNames R r F
  -- the instances of the functions with type parameters that the lowering lowers them at
  let L := { L with θs := if L.θs.isEmpty then funInsts R (R.funs.length + 1) [] else L.θs }
  -- the free functions that Logos reads the constant arrays with
  let cs := (freeSigs r).filterMap fun s =>
    if (constFunNames checked).contains s.name then
      match s.params.map Prod.snd, s.ret with
      | [V], .MapType K _ => some (s.name, K, V)
      | _, _ => none
    else none
  -- the free functions that Logos reads the operations on floating-point numbers with
  let fps := (freeSigs r).filterMap fun s =>
    (((fpFunNames checked).lookup s.name).bind (fpFnOf · s.params.length)).map (s.name, ·)
  -- the types of the datatypes of the variables of the query that witness parameters of sorts
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let μw := (L.wkeys R).filterMap fun (y, T) => match T, Γt.lookup y with
    | .ADTType s tps, some (.ADTType s' []) =>
      if L.μ.any (fun (U, _) => tyEq 100 U T) then none else some (.ADTType s tps, s')
    | _, _ => none
  -- the witnesses of parameters that are not variables of the query, as where the query leaves
  -- out the negated quantifier, are left out
  let gone := (L.wkeys R).filter fun (y, _) => !Γt.any (·.1 == y)
  let ω := L.ω.filter fun (_, y) => !gone.any (·.1 == y)
  -- and the parameters of the bodies of the functions whose calls are negated
  let ω := ω ++ negWits R ω
  -- the integer witnesses that the query leaves out, which lambdas may capture
  let ωg := L.ω.filter fun (_, y) => gone.any fun (y', T) => y' == y && T matches .IntegerType
  -- the function variables whose applications call a function of Logos that applies typed
  -- function values (the reading with the hints) call the graph of their variable of the query
  let ψ := L.ψ.map fun (x, g) =>
    if (freeSigs r).any (fun s => s.name == g && s.app) then
      match L.ρ.lookup x with
      | some y => (x, fnGraph y)
      | none => (x, g)
    else (x, g)
  -- the function variables that the query passes as codes but doesn't apply are applied
  -- through graphs of their own, which no function of the query is, so that the parameters of
  -- their types take their codes (`cg`)
  let ψ := ψ ++ L.ρ.filterMap fun (x, y) =>
    if ψ.any (·.1 == x) then none else
    match R.vars.lookup x, Γt.lookup y with
    | some T, some .IntegerType => if isFunTy T then some (x, "app$" ++ x) else none
    | _, _ => none
  -- a parameter of a quantifier that a variable of the query witnesses is no function variable of
  -- the input, even where the matching pairs its applications with those of the function that
  -- applies its witness: that function applies the code of the witness (`wa`)
  let ψ := ψ.filter fun (x, _) => R.vars.any (·.1 == x) || !ω.any (·.1 == x)
  let L := { L with ψ }
  -- the lambdas that the query names by integers (the codes of their closures), and the
  -- function variables that the query has as integers and doesn't apply, which are compared
  -- with them through the graphs of their variables of the query
  let lamsC := F.lams.filter fun (y, _, _) => Γt.lookup y matches some .IntegerType
  let lamsF := F.lams.filter fun (y, _, _) => !(Γt.lookup y matches some .IntegerType)
  let ψc := if lamsC.isEmpty then [] else R.vars.filterMap fun (x, T) =>
    if isFunTy T && (L.ψ.lookup x).isNone then
      (L.ρ.lookup x).bind fun y =>
        if Γt.lookup y matches some .IntegerType then some (x, fnGraph y) else none
    else none
  let L := { L with ψ := L.ψ ++ ψc }
  -- the graphs of the applications of typed function variables, which are no functions of Logos,
  -- of variables that the query has as function values (a variable that the query has as a code
  -- is applied through its dispatcher, even where the query doesn't apply it)
  let fnT := L.ψ.eraseDups.filterMap fun (x, h) =>
    if (sigsR r).any (·.name == h) ||
      (L.ρ.lookup x).any (fun y => (Γt.lookup y).any (!· matches .FunctionType _ _)) then none
    else match L.xTy R x with
      | some (.FunctionType Ts _) => some (h, Ts.length)
      | _ => none
  -- the closed lambdas that variables of the query name, applied through the graphs of their
  -- variables
  -- the graphs of the types of function values of parameters of typed function variables and
  -- of the lambdas, one for each type without refinements, which apply all their function values;
  -- the variables read as codes pass their function values as codes
  let gTys : List Ty := (L.ψ.flatMap fun (x, g) =>
      if (fnT.lookup g).isNone then [] else match L.xTy R x with
      | some (.FunctionType Ts _) => (Ts.filter (· matches .FunctionType _ _)).map plainTy
      | _ => []) ++ lamsF.filterMap fun (y, _, _) => (Γt.lookup y).map (unTyμ L.μ)
  let gTys := gTys.foldl (fun acc T =>
    if acc.any (fun U => tyEq 100 (erase U) (erase T)) then acc else acc ++ [T]) []
  let gt := gTys.zipIdx.map fun (T, i) => ("fnT$" ++ toString i, T)
  let fg := gt.map fun (h, T) => (erase T, h)
  -- the closures of a lambda are applied through the graph of a typed function variable of its
  -- type, where there is one, so that their function values are equal where they are
  -- extensionally
  let fnVarGraph (y : Id) : Option Id := ((Γt.lookup y).map (unTyμ L.μ)).bind fun T =>
    (L.ψ.find? fun (x, g) => (fnT.lookup g).isSome &&
      (L.xTy R x).any fun U => tyEq 100 (erase U) (erase T)).map (·.2)
  let lm := lamsF.foldl (fun acc (y, ps, b) =>
    if L.lm.any (·.1 == y) || acc.any (·.1 == y) then acc
    else acc ++ [(y, ps, b, (fnVarGraph y).getD
      (((Γt.lookup y).bind (fnTyGraph fg ∘ unTyμ L.μ)).getD (fnGraph y)))]) []
  let fnT := fnT ++ gt.filterMap fun (h, T) => match T with
    | .FunctionType Ts _ => some (h, Ts.length)
    | _ => none
  -- the functions that the certificate states apply function values, which nothing else owns
  let wa := (readApps certificate checked).filter fun (g, _) =>
    L.ψ.all (·.2 != g) && L.ψr.all (·.2 != g) && gt.all (·.1 != g) &&
    (freeSigs r).all (fun s => s.name != g || !s.app && !s.fail)
  -- the lambdas that capture parameters of false quantifiers, which the call of their variable
  -- takes the witnesses of
  -- the lambdas named by integers are compared through the graph of a function variable of
  -- their parameters' types that the query has as integers, or, where the input has none, as
  -- where the lambda is only passed to a function, through a function that the certificate
  -- states applies function values of their parameters' types
  let lc := lamsC.foldl (fun acc (y, ps, b) =>
    if L.lc.any (·.1 == y) || acc.any (·.1 == y) then acc
    else match L.ψ.find? (fun (x, g) => (fnT.lookup g).isNone &&
        (L.xTy R x).any fun U => tysEqB (erase_all (param_types ps)) (erase_all (fnParamTys U))) with
      | some (_, g) => acc ++ [(y, ps, b, g)]
      | none => match wa.find? (fun (_, U) =>
          tysEqB (erase_all (param_types ps)) (erase_all (fnParamTys U))) with
        | some (g, _) => acc ++ [(y, ps, b, g)]
        | none => acc) []
  -- the lambdas named by integers that no such function variable compares are compared through
  -- graphs of their own, one for each type without refinements, which only they apply
  let (lc', wc) := lamCodeGraphs R { L with ω, ωg, fnT, gt } lamsC (L.lc.map (·.1) ++ lc.map (·.1))
  let lc := lc ++ lc'
  let wa := wa ++ wc
  -- the parameters of function values of the functions of the link, at their instances, of a
  -- type that no graph applies, are codes that graphs of their own apply
  let wa := wa ++ paramCodeGraphs R { L with ω, ωg, fnT, gt, wa }
  let la := (L.lm ++ lm ++ L.lc ++ lc).filterMap fun (y, ps, b, _) =>
    let xs := (ω ++ ωg).filter fun (x, _) => occurs_free x (.Lambda ps b)
    if xs.isEmpty then none else some (y, xs)
  let L := { L with mg := mergesOf r, cs, μ := L.μ ++ μw, ω, fnT, lm := L.lm ++ lm, lc := L.lc ++ lc, la, gt, fps, wa, ωg }
  -- the datatypes of Logos of instances guarded by typing functions are matched with their
  -- instances without refinements, as their fields have none
  let ns := typingFunNames checked
  let ts := (typingSigs r ns).map Prod.snd
  let μ := (L.μ.map fun (T, s') => if ts.contains s' then (erase T, s') else (T, s')).foldl
    (fun acc (T, s') => if acc.any (fun (U, s'') => s'' == s' && tyEq 100 U T) then acc
      else acc ++ [(T, s')]) []
  let L := { L with μ }
  let L := { L with typFns := chooseTypFns R r ns L }
  -- the sorts whose invariants refine the fields of their sort: those whose invariants are
  -- lowered to total functions of Logos
  let L := { L with iv := R.sorts.filterMap fun (d : ADTSort) => match d with
    | .Sort s [] (some _) _ => if (invLowFn R r L s).isSome then some s else none
    | _ => none }
  -- the typing symbols of the query, with the types of the input that they are the typings of,
  -- which the graph answers by the typing of these types (`typingGraph`)
  let tys := (typingSymbolNames checked).filterMap fun (g, n) => do
    let txt ← Inox.typingSymbolType n
    let .ok s := Logos.Sexp.Parser.sexp.run txt | none
    let T ← R.sortTy s
    -- the type of a variable, a field or a parameter of a quantifier of the input, or one they
    -- are made of, that is the same up to the names of its refinements and parameters
    -- (`alphaTy`), which the name of the symbol doesn't keep
    let cands := (R.vars.map (fun (x, U) => R.tyOf x U) ++
      R.ctors.flatMap (fun (c : Constructor) => match c with
        | .Constructor _ _ fs => fs.map fun (p : Param) => match p with | .Param _ U => U) ++
      R.final.flatMap (quantTys 20)).flatMap subTys
    let T := (cands.find? fun U => (alphaTy 100 0 U).any (tyEq 100 · T)).getD T
    let k := match wrapTy L.τ T with
      | some c => .wrap c
      | none => (smKind L.τ (L.elemData R) (smBase T)).getD (kindOfTy T)
    pure (g, k, T)
  let L := { L with tys := tys.filter (tysCheck R r L) }
  -- the element and the rest of the unfolded typings of the sets of the input in the query
  let sd := ((queryOf r.tuples (appIds r) r.query).flatMap (sdOf 8)).filterMap fun (q, e, rest) =>
    (R.vars.find? fun (x, _) => match L.ctx R x with
      | some (.Variable q', _) => q' == q
      | _ => false).map fun (x, _) => (x, e, rest)
  let L : Link := { L with sd := sd.foldl (fun acc t =>
      if acc.any (fun u => u.2.1 == t.2.1 || u.2.2 == t.2.2) then acc else acc ++ [t]) [] }
  -- the functions of the input whose bodies call uninterpreted functions, matched with free
  -- functions of the query: the graph answers the calls of these by the evaluation of the
  -- uninterpreted functions (`gfCheck`), as the query has no code of their interpretations
  let gf := L.φ.filter fun (f, g) => (gfInfo R f).isSome &&
    (freeSigs r).any (·.name == g) && r.equations.all (fun e => (sigOf e).name != g)
  { L with gf, φ := L.φ.filter fun (_, g) => !gf.any (·.2 == g) }

/-- The function `s` of Logos applies the function values of a type (a dispatcher of the
reading with the hints for function values): the link answers it with no graph, its parameters
are a function value and its arguments, of plain types or function values, and its result is the
function values'.
The typing of function values that the link theorem picks (`mkTyping`, `linkHs`) then makes it a dispatcher
(`AppSig`). -/
def appSigOk (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  !(L.ψ.any (·.2 == s.name)) && !(L.ψr.any (·.2 == s.name)) && !(L.υ.any (·.2 == s.name)) &&
  !(L.mg.any (fun m => m.h == s.name || m.c == s.name)) && !(L.cs.any (·.1 == s.name)) &&
  !(L.fps.any (·.1 == s.name)) &&
  let SD := plainDatas (dataOf r)
  SD.all (plainData (dataOf r) SD) &&
  match s.params.map Prod.snd with
  | .FunctionType As B :: As' => tysEqB As As' && tyEq 100 B s.ret &&
    As.all (fun A => plainQField SD A || A matches .FunctionType _ _)
  | _ => false

/-- The function `s` of Logos says where the applications of the function values of a type fail
(the reading with the hints for function values): the link answers it with no graph, it is of
Booleans, and its parameters are a function value and its arguments, of plain types or function
values. The typing
of function values that the link theorem picks (`mkTyping`, `linkHs`) then makes it say where
they fail (`FailSig`). -/
def failSigOk (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  (s.ret matches .BooleanType) && !s.app &&
  !(L.ψ.any (·.2 == s.name)) && !(L.ψr.any (·.2 == s.name)) && !(L.υ.any (·.2 == s.name)) &&
  !(L.mg.any (fun m => m.h == s.name || m.c == s.name)) && !(L.cs.any (·.1 == s.name)) &&
  !(L.fps.any (·.1 == s.name)) &&
  let SD := plainDatas (dataOf r)
  SD.all (plainData (dataOf r) SD) &&
  match s.params.map Prod.snd with
  | .FunctionType As _ :: As' => tysEqB As As' &&
    As.all (fun A => plainQField SD A || A matches .FunctionType _ _)
  | _ => false

/-- The variable `c` of the query that names the closures of a lambda is no function that the
graph or the query already has. -/
def lamFree (R : InputRead) (r : TermSteps) (L : Link) (c : Id) : Bool :=
  (match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c with
    | some (.FunctionType _ _) => true
    | _ => false) &&
  (L.pre c).isNone && ((L.wkeys R).lookup c).isNone && (L.appTy R c).isNone && L.υ.all (·.2 != c) && L.mg.all (fun m => m.h != c && m.c != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (freeSigs r).all (·.name != c) &&
    -- the variables that the call takes the values of are integer witnesses of the query, of
    -- distinct variables of the input
    ((L.la.lookup c).getD []).all (fun p => (L.pre p.2).isNone &&
      ((L.wkeys R).lookup p.2 matches some .IntegerType) &&
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome ||
      L.ωg.any (·.2 == p.2) && ((L.gkeys R).lookup p.2 matches some .IntegerType)) &&
    decide (((L.la.lookup c).getD []).map Prod.fst).Nodup

theorem laOk_spec {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Id}
    (h : ((L.pre p.2).isNone && ((L.wkeys R).lookup p.2 matches some .IntegerType) &&
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome ||
      L.ωg.any (·.2 == p.2) && ((L.gkeys R).lookup p.2 matches some .IntegerType)) = true) :
    (L.pre p.2 = none ∧ (L.wkeys R).lookup p.2 = some .IntegerType ∧
      ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
      (∃ q ∈ L.ωg, q.2 = p.2) ∧ (L.gkeys R).lookup p.2 = some .IntegerType := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true,
    beq_iff_eq] at h
  rcases h with ⟨⟨ha, hb⟩, hc⟩ | ⟨hq, hb⟩
  · refine .inl ⟨ha, ?_, Option.isSome_iff_exists.mp hc⟩
    revert hb
    cases (L.wkeys R).lookup p.2 with
    | none => simp
    | some T => cases T <;> simp
  · refine .inr ⟨hq, ?_⟩
    revert hb
    cases (L.gkeys R).lookup p.2 with
    | none => simp
    | some T => cases T <;> simp

theorem lamFree_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id}
    (h : lamFree R r L c = true) :
    (∃ As B, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c =
      some (.FunctionType As B)) ∧ L.pre c = none ∧ (L.wkeys R).lookup c = none ∧
    L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ s ∈ freeSigs r, s.name ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], (L.pre p.2 = none ∧
      (L.wkeys R).lookup p.2 = some .IntegerType ∧
      ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
      (∃ q ∈ L.ωg, q.2 = p.2) ∧ (L.gkeys R).lookup p.2 = some .IntegerType) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup := by
  simp only [lamFree, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, h0⟩, h00⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨?_, h0, h00, h1, h2, h3, h4, h5, h6, h7, fun p hp => laOk_spec (h8 p hp), h9⟩
  split at hv
  · next As B hl => exact ⟨As, B, hl⟩
  · cases hv

/-- The variable of the query of the type `T` witnesses a parameter of the function values of
the type `T'`: it is an integer, the code of the closure, which the function of `cg` of the type
applies (`witFnKind`). -/
def witFnTyOk (cg : List (Ty × Id)) (T' T : Ty) : Bool :=
  (T matches .IntegerType) && (witFnKind cg T').isSome

/-- The function `s` of the query, if it is `g`, is a function that the applications of the
function values of the type `.FunctionType Ts U` call (the reading without the hints for function
values, where the query applies `g`): no dispatcher or function that says where applications
fail, whose parameters are the code of the function value and its arguments, of types whose
values that are the same SMT values are the same, whose result is of the type of the results of
the function values (`resOk`), and that applies function values of kinds (`funKinds`). The
model gives it the graph of the applications (`appGraph`), as to the functions of `ψ`. -/
def waFree (R : InputRead) (r : TermSteps) (L : Link) (Ts : List Ty) (U : Ty) (g : Id)
    (s : Sig) : Bool :=
  s.name != g || !s.app && !s.fail && resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret &&
    (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) &&
    (match s.params.map Prod.snd with
      | .IntegerType :: Ts' => Ts'.all (plainQField (plainDatas (dataOf r)))
      | _ => false) &&
    (funKinds L.τ (L.elemData R) L.fg (L.cg R) (.FunctionType Ts U)).isSome

theorem waFree_spec {R : InputRead} {r : TermSteps} {L : Link} {Ts : List Ty} {U : Ty} {g : Id}
    {s : Sig} (h : waFree R r L Ts U g s = true) (hn : s.name = g) :
    s.app = false ∧ s.fail = false ∧ resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret = true ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      (∃ Ts', s.params.map Prod.snd = .IntegerType :: Ts' ∧
        ∀ T ∈ Ts', plainQField (plainDatas (dataOf r)) T = true) ∧
      (funKinds L.τ (L.elemData R) L.fg (L.cg R) (.FunctionType Ts U)).isSome = true := by
  unfold waFree at h
  simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨ha, hf⟩, hr⟩, hSD⟩, hp⟩, hk⟩ := h
  refine ⟨ha, hf, hr, hSD, ?_, hk⟩
  split at hp
  · next Ts' hps => exact ⟨Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
  · cases hp

/-- The function `p.1` that the certificate states applies the function values of the type `p.2`
does as the functions of `ψ` do (`appCheck`), of arguments of `argL` and a result of `resOk`: it
is a function of the query whose parameters are the code of the function value and its
arguments, and no function that the link names otherwise. -/
def waCheck (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  match p.2 with
  | .FunctionType Ts U =>
    let S := L.plainSorts R
    S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
    Ts.all (argL S (L.instTargs R) L.τ) &&
    [Ty.IntegerType, .BooleanType].any (resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U) &&
    (freeSigs r).all (waFree R r L Ts U p.1) &&
    L.ψ.all (·.2 != p.1) && L.ψr.all (·.2 != p.1) && L.υ.all (·.2 != p.1) &&
    L.mg.all (fun m => m.h != p.1 && m.c != p.1) && L.cs.all (·.1 != p.1) &&
    L.φ.all (·.2 != p.1) && r.equations.all (fun e => (sigOf e).name != p.1) &&
    (L.lm.lookup p.1).isNone && (L.gt.lookup p.1).isNone && (L.fnT.lookup p.1).isNone
  | _ => false

/-- The graph `p.1` of `gt` applies the function values of the type `p.2`, of parameters of
`argL` and of a result that `resOk` reads as integers or Booleans: `fnT` gives it the number of
parameters of the type, and it is no function of Logos and no function that the link names
otherwise. -/
def gtCheck (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  match p.2 with
  | .FunctionType Ts U =>
    let S := L.plainSorts R
    S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
    Ts.all (argL S (L.instTargs R) L.τ) &&
    [Ty.IntegerType, .BooleanType].any (resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U) &&
    L.fnT.lookup p.1 == some Ts.length &&
    L.ψ.all (·.2 != p.1) && L.ψr.all (·.2 != p.1) && L.υ.all (·.2 != p.1) &&
    L.mg.all (fun m => m.h != p.1 && m.c != p.1) && L.cs.all (·.1 != p.1) &&
    L.φ.all (·.2 != p.1) && r.equations.all (fun e => (sigOf e).name != p.1) &&
    (freeSigs r).all (·.name != p.1) && (L.lm.lookup p.1).isNone &&
    (L.gt.filter (·.1 == p.1)).length == 1
  | _ => false

theorem gtCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : gtCheck R r L p = true) : ∃ Ts U, p.2 = .FunctionType Ts U ∧
    (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
    (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T) ∧
    (∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s = true) ∧ L.fnT.lookup p.1 = some Ts.length ∧
    (∀ q ∈ L.ψ, q.2 ≠ p.1) ∧ (∀ q ∈ L.ψr, q.2 ≠ p.1) ∧ (∀ q ∈ L.υ, q.2 ≠ p.1) ∧
    (∀ m ∈ L.mg, m.h ≠ p.1 ∧ m.c ≠ p.1) ∧ (∀ q ∈ L.cs, q.1 ≠ p.1) ∧
    (∀ q ∈ L.φ, q.2 ≠ p.1) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    (∀ s ∈ freeSigs r, s.name ≠ p.1) ∧ L.lm.lookup p.1 = none ∧
    (L.gt.filter (·.1 == p.1)).length = 1 := by
  unfold gtCheck at h
  split at h
  · next Ts U hp =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hTs⟩, hres⟩, hfn⟩, hψ⟩, hψr⟩, hυ⟩, hmg⟩, hcs⟩, hφ⟩, he⟩, hf⟩,
      hlm⟩, hu⟩ := h
    obtain ⟨s, -, hs⟩ := List.any_eq_true.mp hres
    exact ⟨Ts, U, hp, List.all_eq_true.mpr hS, fun T hT => argL_spec (hTs T hT), ⟨s, hs⟩, hfn,
      hψ, hψr, hυ, hmg, hcs, hφ, he, hf, hlm, hu⟩
  · cases h

theorem lookup_of_unique {β : Type} : ∀ {l : List (Id × β)} {h : Id} {b : β}, (h, b) ∈ l →
    (l.filter (·.1 == h)).length = 1 → l.lookup h = some b
  | [], _, _, hm, _ => by cases hm
  | (k, c) :: l, h, b, hm, hu => by
    by_cases hk : k = h
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true]
      rcases List.mem_cons.mp hm with he | hm
      · cases he; rfl
      · simp only [List.filter_cons, beq_self_eq_true, ite_true, List.length_cons,
          Nat.add_eq_right, List.length_eq_zero_iff, List.filter_eq_nil_iff, beq_iff_eq] at hu
        exact absurd rfl (hu _ hm)
    · have hkh : (h == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
      simp only [List.lookup_cons, hkh]
      rcases List.mem_cons.mp hm with he | hm
      · cases he; exact absurd rfl hk
      · simp only [List.filter_cons, show (k == h) = false from beq_eq_false_iff_ne.mpr hk] at hu
        exact lookup_of_unique hm (by simpa using hu)

/-- The graph that `fg` gives the function values of a type is one of `gt`, of a type with the
same erasure. -/
theorem fnTyGraph_gt {R : InputRead} {r : TermSteps} {L : Link}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) {T : Ty} {h : Id}
    (hf : fnTyGraph L.fg T = some h) :
    ∃ T', L.appTy R h = some T' ∧ erase T' = erase T ∧ gtCheck R r L (h, T') = true := by
  unfold fnTyGraph Link.fg at hf
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hpe := List.find?_some hp
  obtain ⟨⟨h', T'⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
  have he := Inox.Lowered.tyEq_eq _ _ _ hpe
  have hc := hgt _ hm
  obtain ⟨-, -, -, -, -, -, -, hψ, hψr, -, -, -, -, -, -, -, hu⟩ := gtCheck_spec hc
  refine ⟨T', ?_, he, hc⟩
  unfold Link.appTy
  rw [List.find?_eq_none.mpr fun q hq hqe => hψ q hq (by simpa using hqe),
    List.find?_eq_none.mpr fun q hq hqe => hψr q hq (by simpa using hqe)]
  simp only [lookup_of_unique hm hu]

theorem gtCheck_names {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : gtCheck R r L p = true) : (∀ q ∈ L.φ, q.2 ≠ p.1) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧ (∀ s ∈ freeSigs r, s.name ≠ p.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hφ, he, hf, -, -⟩ := gtCheck_spec h
  exact ⟨hφ, he, hf⟩

theorem waCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : waCheck R r L p = true) : ∃ Ts U, p.2 = .FunctionType Ts U ∧
    (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
    (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T) ∧
    (∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s = true) ∧ (∀ s ∈ freeSigs r, waFree R r L Ts U p.1 s = true) ∧
    (∀ q ∈ L.ψ, q.2 ≠ p.1) ∧ (∀ q ∈ L.ψr, q.2 ≠ p.1) ∧ (∀ q ∈ L.υ, q.2 ≠ p.1) ∧
    (∀ m ∈ L.mg, m.h ≠ p.1 ∧ m.c ≠ p.1) ∧ (∀ q ∈ L.cs, q.1 ≠ p.1) ∧
    (∀ q ∈ L.φ, q.2 ≠ p.1) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    L.lm.lookup p.1 = none ∧ L.gt.lookup p.1 = none ∧ L.fnT.lookup p.1 = none := by
  unfold waCheck at h
  split at h
  · next Ts U hp =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,       Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hTs⟩, hres⟩, hf⟩, hψ⟩, hψr⟩, hυ⟩, hmg⟩, hcs⟩, hφ⟩, he⟩,
      hlm⟩, hgt⟩, hfn⟩ := h
    obtain ⟨s, -, hs⟩ := List.any_eq_true.mp hres
    exact ⟨Ts, U, hp, List.all_eq_true.mpr hS, fun T hT => argL_spec (hTs T hT), ⟨s, hs⟩, hf,
      hψ, hψr, hυ, hmg, hcs, hφ, he, hlm, hgt, hfn⟩
  · cases h

theorem waCheck_names {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : waCheck R r L p = true) : (∀ q ∈ L.φ, q.2 ≠ p.1) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    ∀ s ∈ freeSigs r, s.name = p.1 → s.app = false ∧ s.fail = false := by
  obtain ⟨Ts, U, -, -, -, -, hf, -, -, -, -, -, hφ, he, -, -, -⟩ := waCheck_spec h
  exact ⟨hφ, he, fun s hs hn => ⟨(waFree_spec (hf s hs) hn).1, (waFree_spec (hf s hs) hn).2.1⟩⟩

/-- The graphs of `gt` and the functions of `wa` are no functions that the link names
otherwise, and no dispatchers or functions that say where applications fail. -/
theorem gtwa_names {R : InputRead} {r : TermSteps} {L : Link}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    {p : Id × Ty} (hp : p ∈ L.gt ++ L.wa) : (∀ q ∈ L.φ, q.2 ≠ p.1) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    ∀ s ∈ freeSigs r, s.name = p.1 → s.app = false ∧ s.fail = false := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h1, h2, h3⟩ := gtCheck_names (hgt p hp)
    exact ⟨h1, h2, fun s hs hn => absurd hn (h3 s hs)⟩
  · exact waCheck_names (hwa p hp)

/-- A key of a list of pairs has a value in it. -/
private theorem wa_lookup_of_mem :
    ∀ {l : List (Id × Ty)} {p : Id × Ty}, p ∈ l → ∃ b, l.lookup p.1 = some b ∧ (p.1, b) ∈ l
  | (a, b) :: l, p, h => by
    by_cases hp : p.1 = a
    · refine ⟨b, ?_, ?_⟩
      · simp [List.lookup, hp]
      · rw [hp]; exact List.mem_cons_self
    · have h' : p ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [h]) hp
        · exact h
      obtain ⟨b', hb, hm⟩ := wa_lookup_of_mem h'
      refine ⟨b', ?_, List.mem_cons_of_mem _ hm⟩
      simp only [List.lookup]
      split
      · next he => exact absurd (beq_iff_eq.mp he) hp
      · exact hb

/-- The function `p.1` of `wa` applies the function values of the type of its first entry,
which `waCheck` checks too. -/
theorem wa_appTy {R : InputRead} {r : TermSteps} {L : Link}
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {p : Id × Ty} (hp : p ∈ L.wa) :
    ∃ T, L.appTy R p.1 = some T ∧ (p.1, T) ∈ L.wa := by
  obtain ⟨-, -, -, -, -, -, -, hψ, hψr, -, -, -, -, -, -, hgt, -⟩ := waCheck_spec (hwa p hp)
  obtain ⟨T, hT, hm⟩ := wa_lookup_of_mem hp
  refine ⟨T, ?_, hm⟩
  unfold Link.appTy
  rw [List.find?_eq_none.mpr fun q hq hqe => hψ q hq (by simpa using hqe),
    List.find?_eq_none.mpr fun q hq hqe => hψr q hq (by simpa using hqe)]
  simp only [hgt, hT]

/-- A function of `wa` that is a function of the query applies function values of kinds. -/
theorem wa_apps {R : InputRead} {r : TermSteps} {L : Link}
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {p : Id × Ty} (hp : p ∈ L.wa) {s : Sig}
    (hs : s ∈ freeSigs r) (hn : s.name = p.1) : ((L.sig R).apps p.1).isSome = true := by
  obtain ⟨T, hT, hm⟩ := wa_appTy hwa hp
  obtain ⟨Ts, U, hTU, -, -, -, hf, -⟩ := waCheck_spec (hwa _ hm)
  simp only at hTU
  subst hTU
  obtain ⟨-, -, -, -, -, hk⟩ := waFree_spec (hf s hs) hn
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  show ((L.appTy R p.1).bind fun T => (funKinds L.τ (L.elemData R) L.fg (L.cg R) T).map fun (ks, k) =>
    (ks, ((L.resCode p.1).map LK.code).getD k)).isSome = true
  rw [hT]
  simp [hk]

/-- No function of `wa` is the function of an interpretation of `υ`. -/
theorem wa_not_unint {R : InputRead} {r : TermSteps} {L : Link}
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {f c : Id} (hm : (f, c) ∈ L.υ) :
    ∀ p ∈ L.wa, p.1 ≠ c := by
  intro p hp he
  obtain ⟨-, -, -, -, -, -, -, -, -, hυ, -⟩ := waCheck_spec (hwa p hp)
  exact hυ _ hm he.symm
/-- The typing functions of the link are those of their instances (`typFnOk`), defined by
equations of the certificate, and the typing symbols and the free functions answered by
uninterpreted functions of the link are those that `tysCheck` and `gfCheck` accept. -/
def typFnsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  typFnOk R L (linkProgram R r L) M L.typFns &&
    (L.typFns.all (fun (_, g, _) => r.equations.any fun e => (sigOf e).name == g) &&
      (L.tys.all (tysCheck R r L) &&
        (decide (L.gf.map Prod.snd).Nodup && L.gf.all (gfCheck R r L))))

/-- The code of the lambda `ps ↦ b` that the link names. -/
def Link.lamCode (L : Link) (ps : List Param) (b : Expr) : Option Id :=
  ((L.lm ++ L.lc).find? fun m =>
    Inox.Lowered.paramsEq 1000 m.2.1 ps && Inox.Lowered.exprEq 1000 m.2.2.1 b).map (·.1)

/-- An expression under the assumptions that it is printed with. -/
def assumedBody : Expr → Expr
  | .Assume _ a => assumedBody a
  | e => e

/-- The names of the parameters of a quantifier that an expression of the query assumes
(`passume (forall …) true`). A conjunction stands for a quantifier that the query splits at its
conjuncts, whose names `splitRf` reads off each of them: no names are given to the lowerings of
`lowerHolds`, which then don't apply. -/
def quantNames : Expr → Option (List Id)
  | .PropAssume (.Forall ps _) _ => some (param_ids ps)
  | .And _ => some []
  | _ => none

/-- The expression of the query `q'` at the position of the operand `e` of the constraint `c` of
the input. -/
def Link.operand (c q' : Expr) (e : Expr) : Option Expr :=
  let pairs := match c, assumedBody q' with
    | .PropAnd es, .And qs => es.zip qs
    | c, q => [(c, q)]
  (pairs.find? fun p => Inox.Lowered.exprEq 1000 p.1 e).map Prod.snd

/-- The names that the expression `q'` of the query gives to the parameters of the quantifiers
of the operands of the constraint `c` of the input, at the same positions: the certificate's
names, which the lowering takes as data, since any names do. -/
def Link.binders (c q' : Expr) (e : Expr) : Option (List Id) :=
  (Link.operand c q' e).bind quantNames

/-- The predicate `p` of a refinement, whose variables are of the kinds `kd`, where the predicates
`as` hold, lowered to a guard: where it has a value (`evalsB`), its lowering, and an assumption
`assume c b` as `(ite c' b' false)`. -/
def lowerPred (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat) (kd : Id → Option Bool)
    (Γ : Id → Option (Expr × LK)) : List Expr → Expr → Option Expr
  | as, .Assume c b => do
    let c' ← lowerPred S lc n kd Γ as c
    let b' ← lowerPred S lc n kd Γ (c :: as) b
    pure (.IfExpr c' b' (.BooleanLiteral false))
  | as, p => if evalsB S 8 kd as p == some true then atK (lower S lc n Γ p) .prim else none

/-- The predicates `rs` of a chain of refinements of the integers, lowered to guards at the
variable `x'` of the query (`lowerPred`), each where the predicates `pre` before it hold. -/
def chainPreds (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat)
    (Γ : Id → Option (Expr × LK)) (x' : Id) : List (Id × Expr) → List (Id × Expr) → Option (List Expr)
  | _, [] => some []
  | pre, (y, p) :: rest => do
    let g ← lowerPred S lc n (fun z => if z = y then some false else none)
      (forallCtx Γ y x' .int) (pre.filterMap (renTo y)) p
    let gs ← chainPreds S lc n Γ x' (pre ++ [(y, p)]) rest
    pure (g :: gs)

/-- A quantifier of the input over a chain of refinements of the integers, lowered to the
quantifier of the query over the integers, with the name `x'`, whose Boolean body is guarded by
the predicates of the chain (`chainPreds`). -/
def lowerForallR (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat)
    (Γ : Id → Option (Expr × LK)) : List Param → Expr → List Id → Option Expr
  | [.Param x T], b, [x'] =>
    if S.urefs.isEmpty && S.tenv.isEmpty then
      match refChain T with
      | some rs => if rs.isEmpty then none else do
        let gs ← chainPreds S lc n Γ x' [] rs
        let b' ← atK (lower S lc n (forallCtx Γ x x' .int) b) .prim
        pure (.Forall [.Param x' .IntegerType] (.Implies (andOfE gs) b'))
      | none => none
    else none
  | _, _, _ => none

/-- The typing symbol `g` of `tys` is one of the type `T`, at a kind of the integers. -/
def tyGuard (tys : List (Id × LK × Ty)) (T : Ty) (g : Id) : Bool :=
  match tys.find? (·.1 == g) with
  | some (_, .int, T') => Inox.Lowered.tyEq 100 T' T
  | _ => false

/-- A quantifier of one parameter of a closed chain of refinements of the integers, lowered to
one over the integers whose body is guarded by the call of a typing symbol of `tys` of the type
of the parameter at the parameter, as Inox states it (`lowerForallR` guards it by the predicates
of the refinements instead). -/
def lowerForallT (tys : List (Id × LK × Ty)) (S : LSig) (lc : List Param → Expr → Option Id)
    (n : Nat) (Γ : Id → Option (Expr × LK)) : List Param → Expr → List Id → Option Expr
  | [.Param x T], b, [x'] =>
    if S.urefs.isEmpty && S.tenv.isEmpty && (refChain T).isSome && closedIn 100 [] T then
      match (tys.map (·.1)).find? (tyGuard tys T) with
      | some g => do
        let b' ← atK (lower S lc n (forallCtx Γ x x' .int) b) .prim
        pure (.Forall [.Param x' .IntegerType] (.Implies (.FunctionInvocation g [] [.Variable x']) b'))
      | none => none
    else none
  | _, _, _ => none

/-- The lowering of a quantifier by `rf`, or else by `rf'`. -/
def orRf (rf rf' : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (Γ : Id → Option (Expr × LK)) (qs : List Param) (b : Expr) (xs : List Id) : Option Expr :=
  (rf Γ qs b xs).or (rf' Γ qs b xs)

/-- The pairs of datatypes of the input and sorts of Logos that the lowering of a quantifier
may take for one another (`lowerForallD`): those of the link, where their data agree, whose sorts
have a well-founded typing in the program of Logos (`qdOf`). -/
def lowM (R : InputRead) (r : TermSteps) (L : Link) : List (Id × List Ty × Id) :=
  (if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []).filter
    fun (_, _, s') => qdOf R r L s'

/-- The constraints of the input that the query assumes: the first, and the others that are
Booleans. The query needn't assume the others, such as the quantifier that a variable of a set of
refined elements gives (`refinedVars`), for which it has the typing of the variable instead. -/
def lowerInputs (R : InputRead) : List Expr :=
  match R.final with
  | [] => []
  | c :: cs => c :: cs.filter (boolExpr R.funs)

theorem lowerInputs_head (R : InputRead) : (lowerInputs R).head? = R.final.head? := by
  unfold lowerInputs; split <;> simp_all

theorem lowerInputs_tail {R : InputRead} {p : Expr} (h : p ∈ (lowerInputs R).tail) :
    p ∈ R.final.tail ∧ boolExpr R.funs p = true := by
  unfold lowerInputs at h
  split at h
  · simp at h
  · next c cs hf => rw [hf]; simpa using List.mem_filter.mp h

/-- The quantifiers that the lowering of the constraints lowers besides those of `lowerHolds`:
those over chains of refinements (`lowerForallR`), and those that the query `q'` splits at their
conjuncts (`splitRf`), whose guards are those that `q'` has. -/
def lowerRf (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) :
    (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr :=
  splitRf (L.sig R) L.lamCode M (lowerForallR (L.sig R) L.lamCode 1000) (boolExpr R.funs) 1000
    (Link.operand (R.final.headD (.BooleanLiteral true)) q')
    (fun e q => Inox.Lowered.exprEq 1000 e (lamSub L q))

/-- The calls of functions whose body is a quantifier, lowered at the instance and in the
environment of the call (`callRc`): over datatypes, over refinements (`lowerForallR`), or split at
the conjuncts of the body, with the operand of the query at the call. -/
def lowerRc (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) :
    LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr :=
  callRc L.lamCode M (fun S => lowerForallR S L.lamCode 1000) (boolExpr R.funs) 1000
    (Link.operand (R.final.headD (.BooleanLiteral true)) q')
    (fun e q => Inox.Lowered.exprEq 1000 e (lamSub L q))

/-- The expression `q'` of the query is the conjunct that the constraints of the input are
lowered to, under the typings of its variables (`lowerC`), where the operands of the first
constraint are Booleans or calls of functions whose bodies are quantifiers, and the other
constraints that are Booleans are assumptions (`lowerInputs`). -/
def lowerOk (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) : Bool :=
  match Inox.Lowered.lowerC (L.sig R) L.lamCode M (lowerRf R L M q') (lowerRc R L M q')
      (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
      (fun qs Γ => wctx Γ (L.wg R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) with
    | some c' => Inox.Lowered.exprEq 1000 c' (lamSub L q')
    | none => false

/-- The call `g` of a typing symbol of the link at the variable `w`. -/
def symGuard (L : Link) (w : Id) : Expr → Bool
  | .FunctionInvocation g [] [.Variable w'] => w' == w && (L.tys.find? (·.1 == g)).isSome
  | _ => false

/-- An expression whose value, if any, is a Boolean. -/
def boolHead : Expr → Bool
  | .Equals _ _ | .Not _ | .Implies _ _ => true
  | _ => false

/-- The conjunct `q` of the query is the lowering `c` of the input up to the guards of its
quantifiers: `c` itself, a conjunction of conjuncts that are those of `c` up to their guards, or
the assumption of a quantifier of one parameter whose body, of a Boolean value, is guarded in `q`
by the call of a typing symbol of the link at the parameter. -/
def weakOk (L : Link) : Nat → Expr → Expr → Bool
  | 0, c, q => Inox.Lowered.exprEq 1000 c q
  | n + 1, c, q => Inox.Lowered.exprEq 1000 c q || match c, q with
    | .And cs, .And qs => cs.length == qs.length && (cs.zip qs).all fun (c, q) => weakOk L n c q
    | .PropAssume (.Forall ps b) t, .PropAssume (.Forall ps' (.Implies g b')) t' =>
      Inox.Lowered.exprEq 1000 (.PropAssume (.Forall ps b) t) (.PropAssume (.Forall ps' b') t') && boolHead b &&
        (match ps with
          | [.Param w _] => symGuard L w g
          | _ => false)
    | _, _ => false

/-- `lowerOk` up to the guards of the quantifiers of the query (`weakOk`). -/
def lowerOkWBy (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) : Bool :=
  match Inox.Lowered.lowerC (L.sig R) L.lamCode M
      (splitRf (L.sig R) L.lamCode M rf (boolExpr R.funs) 1000
        (Link.operand (R.final.headD (.BooleanLiteral true)) q') (fun e q => weakOk L 4 e (lamSub L q)))
      (callRc L.lamCode M (fun S => lowerForallR S L.lamCode 1000) (boolExpr R.funs) 1000
        (Link.operand (R.final.headD (.BooleanLiteral true)) q') (fun e q => weakOk L 4 e (lamSub L q)))
      (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
      (fun qs Γ => wctx Γ (L.wg R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) with
  | some c' => weakOk L 4 c' (lamSub L q')
  | none => false

/-- `lowerOkWBy` with quantifiers over refinements guarded by their predicates (`lowerForallR`),
or by the typing symbols of their types where the link has them (`lowerForallT`). -/
def lowerOkW (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) : Bool :=
  lowerOkWBy (lowerForallR (L.sig R) L.lamCode 1000) R L M q' ||
    lowerOkWBy (orRf (lowerForallT L.tys (L.sig R) L.lamCode 1000)
      (lowerForallR (L.sig R) L.lamCode 1000)) R L M q'

/-- The conjunct `c` is the predicate of one of the refinements of the type `T` (`refsOf`), with
its variable bound to the lowering of `es`, lowered (`lowersCheck`): where `es` has a value of
`T`, the predicates of all its refinements hold of it, those of the functions that the
evaluators agree on (`heldE`). -/
def refTypingOk (R : InputRead) (L : Link) (es : Expr) (T : Ty) (c : Expr) : Bool :=
  let rs := refsOf 100 T
  rs.all (fun r => heldE (L.sig R).held r.2.2) &&
  match Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) es with
  | some (e', k) => rs.any fun r =>
    lowersCheck (L.sig R) 1000 (bindCtx (fun _ => none) r.1 (some (e', k))) r.2.2 c .prim
  | none => false

/-- The type of a field of the declared type `U` of a datatype at the type arguments that `σ`
binds to its type parameters: the type argument of a type parameter, `U` itself where the
datatype has no type arguments, or `U` with its type parameters replaced by their type arguments
where it is plain over the sorts of `ok` (`Inox.Local.plainTy`). -/
def fieldTyAt (ok : Id → Bool) (σ : List (Id × Ty)) : Ty → Option Ty
  | .TypeParameter a => σ.lookup a
  | U => if σ.isEmpty then some U
    else if Inox.Local.plainTy ok (fun a => (σ.lookup a).isSome) U then
      some (Inox.Local.tsubst (fun a => σ.lookup a) U)
    else none

/-- The sorts of the input without invariants whose fields are plain over them, up to `n` rounds
of removing those whose fields are not. -/
def plainSortsN (cs : List Constructor) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S => plainSortsN cs n (S.filter fun s => cs.all fun
      | .Constructor _ s' fs => s' != s || Inox.Local.plainPs (S.contains ·) fs)

/-- The sorts over which the types of the fields of the unfolded typings may be plain: those that
`plainSortsCheck` accepts, or none. -/
def plainOk (R : InputRead) : Id → Bool :=
  let S := plainSortsN R.ctors R.sorts.length
    (R.sorts.filterMap fun | .Sort s _ inv _ => if inv.isNone then some s else none)
  if Inox.Local.plainSortsCheck R.sorted S then (S.contains ·) else fun _ => false

/-- A conjunct `c` of the typing of the variable `x` of the input, a construction of a constructor
of the fields `fs` of a datatype at the type arguments of `σ`, unfolded, at a field `sel` of type
`T` at these type arguments (`fieldTyAt`): the call of the typing symbol of `T`, a closed type, at
the kind `.any`, on the lowering of the selection of `sel` from `x`, or, where `T` is
`{z: B | p}` with `p` a pure predicate on `z` (`pureExprCheck`), `p` at that selection, lowered,
or the predicate of one of the refinements of `T` (`refTypingOk`), or, where `T` is a datatype
with an invariant, the call of the invariant at the selection, lowered. -/
def fieldTypingOk (R : InputRead) (L : Link) (x : Id) (σ : List (Id × Ty)) (fs : List Param)
    (c : Expr) : Bool :=
  fs.any fun
    | .Param sel _ => match (fieldTy fs sel).bind (fieldTyAt (plainOk R) σ) with
      | some T =>
        let es := Expr.ADTSelector (.Variable x) sel
        (match c with
          | .FunctionInvocation g [] [e'] =>
            closedIn 100 [] T &&
            (match Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) es with
              | some (e'', k) => Inox.Lowered.exprEq 1000 e'' e' && vkSame .any k
              | none => false) &&
            (match L.tys.find? (·.1 == g) with
              | some (_, .any, T') => Inox.Lowered.tyEq 100 T' T
              | _ => false)
          | _ => false) ||
        (match T with
        | .RefinementType z B p =>
          intOrBool B && Inox.Input.pureExprCheck z p &&
            (Inox.Lowered.atK (Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R)
              (substVar z es p)) .any).any (Inox.Lowered.exprEq 1000 · c)
        | _ => false) ||
        refTypingOk R L es T c ||
        (match T with
        | .ADTType s' tps' => match lookup_sort R.sorts s' with
          | .Ok (.Sort _ _ (some f) _) =>
            (Inox.Lowered.atK (Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R)
              (.FunctionInvocation f tps' [es])) .any).any (Inox.Lowered.exprEq 1000 · c)
          | _ => false
        | _ => false)
      | none => false

/-- The sets of refined integers of the input: a variable `x` of a set of integers whose members
the input constrains, `(forall ((y Int)) (=> (member y x) e))` (`refinedVars` in `readInput`), with
`y` and the predicate `e` of `y` that `pevalE` evaluates (`pShape`, of no other variable). -/
def setPredsOf (R : InputRead) : List (Id × Id × Expr) :=
  R.query.filterMap fun q => match q with
    | .Forall [.Param y .IntegerType] (.Implies (.ElementOfSet (.Variable y') (.Variable x)) e) =>
      if decide (y' = y) && decide (x ≠ y) && pShape e && (pVars e).all (· == y) &&
          (R.vars.lookup x matches some (.SetType .IntegerType)) then some (x, y, e)
      else none
    | _ => none

/-- The predicate `p` of `pShape` with its variable `y` renamed to `z`. -/
def pRen (y z : Id) : Expr → Expr
  | .Variable x => .Variable (if x == y then z else x)
  | .LessThan a b => .LessThan (pRen y z a) (pRen y z b)
  | .GreaterThan a b => .GreaterThan (pRen y z a) (pRen y z b)
  | .LessEquals a b => .LessEquals (pRen y z a) (pRen y z b)
  | .GreaterEquals a b => .GreaterEquals (pRen y z a) (pRen y z b)
  | .Not a => .Not (pRen y z a)
  | e => e

/-- The conjunct `c` is the predicate of one of the refinements of the type `T` (`refsOf`), with
its variable bound to the expression `e'` of the query, of the kind `k`, lowered
(`lowersCheck`), and the predicates of all its refinements are of the functions that the
evaluators agree on (`heldE`). -/
def refTypingAt (R : InputRead) (L : Link) (e' : Expr) (k : LK) (T : Ty) (c : Expr) : Bool :=
  let rs := refsOf 100 T
  rs.all (fun r => heldE (L.sig R).held r.2.2) &&
  rs.any fun r => lowersCheck (L.sig R) 1000 (bindCtx (fun _ => none) r.1 (some (e', k))) r.2.2 c .prim

/-- The type `U` is that of the integers, refined. -/
def intRefTy : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .IntegerType => true
  | n + 1, .RefinementType _ B _ => intRefTy n B
  | _ + 1, _ => false

/-- The typing of a variable `x` of the input of a set of integers, refined, unfolded at its
element `e` and its rest `rest` that `L.sd` names for it, and that the variables of the query
`Γs` type: `(ite (= x' ∅) true (assume (= x' (∪ {e} rest)) b))`, where `x'` is the lowering of
`x`, and each conjunct of `b` is the predicate of a refinement of the type of the elements at `e`
(`refTypingAt`) or of a constraint of the input on the members of `x` (`setPredsOf`), or the call
of the typing symbol of the type of `x` on `rest`, or of the set of the integers that such a
constraint refines. -/
def setTypingAsm (R : InputRead) (L : Link) (Γs : List (Id × Ty)) : Expr → Bool
  | .IfExpr (.Equals (.Variable q) (.FiniteSet [] _)) (.BooleanLiteral true)
      (.Assume (.Equals (.Variable q') (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e))
        (.Variable rest))) b) =>
    q' == q && e != rest &&
    (Γs.lookup e matches some .IntegerType) && (Γs.lookup rest matches some (.SetType .IntegerType)) &&
    L.pre e == none && L.pre rest == none && ((L.wkeys R).lookup e).isNone &&
    ((L.wkeys R).lookup rest).isNone && (L.lc.lookup e).isNone && (L.lm.lookup rest).isNone &&
    match L.sd.find? (·.2.1 == e), L.sd.find? (·.2.2 == rest) with
    | some (x, _, rest0), some (x', _, _) => rest0 == rest && x' == x &&
      match R.vars.lookup x with
      | some T => match R.tyOf x T with
        | .SetType U => intRefTy 100 U &&
          (match L.ctx R x with
            | some (.Variable q0, .set (.prim .int)) => q0 == q
            | _ => false) &&
          (conjsOf b).all fun c => refTypingAt R L (.Variable e) .int U c ||
            (setPredsOf R).any (fun (x', y, p) => x' == x && Inox.Lowered.exprEq 1000 (pRen y e p) c) ||
            (match c with
              | .FunctionInvocation g [] [.Variable rest'] => rest' == rest &&
                (match L.tys.find? (·.1 == g) with
                  | some (_, .set (.prim .int), T') => Inox.Lowered.tyEq 100 T' (.SetType U) ||
                    (U matches .IntegerType) && (match T' with
                      | .SetType (.RefinementType z .IntegerType p') => (setPredsOf R).any fun (x', y, p) =>
                        x' == x && Inox.Lowered.exprEq 1000 (pRen y z p) p'
                      | _ => false)
                  | _ => false)
              | _ => false)
        | _ => false
      | none => false
    | _, _ => false
  | _ => false

/-- An assumption of the query that holds where its variables are the lowerings of those of a
solution of the input: the call of a typing symbol on a variable that it types
(`Link.typedVars`, `fnTypedAsm`), or the typing of a variable `x` of the input of a datatype
unfolded at a constructor `c'` of Logos, `(ite ((_ is c') x') (and cs) true)`, or
`(ite ((_ is c') x') c true)` with a single conjunct (`conjsOf`), where each conjunct is one of
the typing of the fields of each constructor of the input that `c'` lowers, at the type
arguments of the type of `x` (`fieldTypingOk`). -/
def typedAsm (R : InputRead) (L : Link) (Γs : List (Id × Ty)) : Expr → Bool
  | .FunctionInvocation g [] [.Variable q] => (L.typedVars R).contains (q, g) || fnTypedAsm R L g q
  | .IfExpr (.IsConstructor y' c') b (.BooleanLiteral true) =>
    let cs := conjsOf b
    R.vars.any fun (x, _) =>
      match R.vars.lookup x with
      | some T => match R.tyOf x T with
        | .ADTType s tps =>
          (match L.ctx R x with
            | some (e, k) => Inox.Lowered.exprEq 1000 e y' && vkSame .any k
            | none => false) &&
          R.ctors.all fun
            | .Constructor cI _ fs => (L.sig R).ctors cI != some c' ||
              cs.all (fieldTypingOk R L x (sortSub R.sorts s tps) fs)
        | _ => false
      | none => false
  | a => setTypingAsm R L Γs a

/-- The expression `q'` of the query is accepted by `ok` under assumptions that hold
(`typedAsm`), within `n` of them: an assumption that holds, or the conjunction of one with
another assumption `c`, `(assume (and a c) b)`, which holds where `(assume c b)` does. -/
def typedAsmsOk (R : InputRead) (L : Link) (Γs : List (Id × Ty)) (ok : Expr → Bool) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .Assume a b => typedAsm R L Γs a && (ok b || typedAsmsOk R L Γs ok n b) ||
    (match a with
      | .And [a1, c] => typedAsm R L Γs a1 && (ok (.Assume c b) || typedAsmsOk R L Γs ok n (.Assume c b))
      | _ => false)
  | _ + 1, _ => false

/-- The ways an expression `q'` of the query may come from the input that `linkCheckAt` accepts:
the conjunct that the constraints are lowered to (`lowerOk`), a literal of the solver (`litOk`),
a conjunct that a constraint entails (`holdsCheck`, `letsCheck`), a proposition (`plowP`) or the
definition of a witness (`witDefOk`), or the conjunct that the constraints are lowered to under
assumptions of the typings of the variables (`typedAsmsOk`), or a conjunct that a constraint
entails under such assumptions. -/
def qArms (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  lowerOk R L (lowM R r L) q' || litOk L W Γt Qt q' ||
    (R.final.any fun q =>
      holdsCheck S R.sorted (qdOf R r L) M Γ (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 q (lamSub L q') ||
      S.urefs.isEmpty && letsCheck S M L.ω (skolemVars L Γt) 1000 Γ [] [] q (lamSub L q')) ||
    ((Inox.Bridge.hasFnEq D (sigsR r) Γt q' || evalShape true q') && R.extEq ||
      !Inox.Bridge.hasFnEq D (sigsR r) Γt q' && evalShape true q') &&
    (R.query.any fun q => Inox.PropRead.isPropE q &&
      plowP S Γ (fun e e' =>
          holdsCheck S R.sorted (qdOf R r L) M Γ (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 e (lamSub L e'))
        (fun e e' => R.extEq && (Link.exs R).any (exprEq 1000 e) &&
          falseQ S R L D (sigsR r) Γt (L.wg R) (L.ω ++ L.ωg) 1000 Γ [] e e' &&
          (L.gkeys R).all fun (y, _) => !occurs_free y e')
        (boolExpr R.funs) (fkX R L D (sigsR r) Γt) (fkX R L D (sigsR r) Γt) 1000 q q') ||
    R.extEq && witDefOk R L W Γt Qt q' ||
    typedAsmsOk R L Γt (fun b => lowerOkW R L (lowM R r L) b || R.final.any fun q =>
      holdsCheck S R.sorted (qdOf R r L) M Γ (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 q
        (lamSub L b)) 4 q'

/-- The input is lowered to the program and the query that Logos reads from the certificate:
the equations define every function that the query calls, each expression of the query is
accepted by `qOk`, the functions that they call are lowered to those of the program, and each
variable of the query is a variable of the input of its type, matched with no other, or a
Boolean. -/
def linkCheckWith (qOk : Expr → Bool) (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  dataLinkCheck R L (linkProgram R r L) M &&
  ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => if s.fail then failSigOk r L s else
    if s.app then appSigOk r L s else
    (S.apps s.name).isSome ||
    L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.h == s.name || m.c == s.name) ||
      L.cs.any (·.1 == s.name) || L.fps.any (·.1 == s.name) ||
      (kind D s.ret).isSome && infer D (sigsR r) s.params b == kind D s.ret) &&
    R.vars.all (fun p => isPrimTy p.2 || isDataTy p.2 || isFunTy p.2 ||
      (smKind L.τ (L.elemData R) p.2).isSome || isTupTy p.2 || isConvTy p.2) &&
    Qt.all qOk &&
    L.φ.all (fun (f, _) => match S.funs f with
      | some (g, ks, k) => funCheck S R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true) &&
    Γt.all (fun (y, T) => match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => primEq T' T || fieldTyOk L.μ T' T ||
            (isFunTy T' && (T matches .IntegerType &&
              (L.ψ.lookup x).all (fun g => (L.fnT.lookup g).isNone) || L.typedVar R r x T)) ||
            (match wrapTy L.τ T', T with
              | some c, .ADTType s [] => wrapOk D c s
              | _, _ => false) ||
            smTyOk D L.τ L.τs (L.elemData R) L.μ T' T || tupTyOk D L.μ T' T ||
            convEq D L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T ||
            witFnTyOk (L.wg R) T' T
        | none => if (L.lm.lookup y).isSome then L.lamVar R r y T else (match Γt.lookup y with
          | some .IntegerType => (T matches .IntegerType)
          | some (.SetType .IntegerType) => L.sd.any (·.2.2 == y) && (T matches .SetType .IntegerType)
          | _ => (T matches .BooleanType))) &&
    L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γt.any (·.1 == y)
        | none => true
      | _ => true) &&
    L.κ.all (fun (c, _) => match S.ctors c with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) c c'
      | none => true) &&
    L.κ.all (fun (c, _) => L.κ.all fun (d, _) => !(S.ctors c == S.ctors d) || c == d) &&
    L.σ.all (fun (f, _) => L.σ.all fun (g, _) => !(S.fields f == S.fields g) || f == g) &&
    L.κ.all (fun (c, _) => match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ s fs) =>
        (L.instFields R s fs).all (fieldKindOk S.fieldKinds (L.fieldKind R) s)
      | _ => true) &&
    dataMapOk R.ctors R.sorts S.ctors (dataOf r) L.μ &&
    L.ψ.all (fun (x, g) => appCheckL R r L x g) &&
    L.ψr.all (fun (x, g) => rappCheck R r L x g) &&
    unintsCheck R r L &&
    decide (W.map Prod.fst).Nodup &&
    W.all (fun (y, _) => L.pre y == none && Γt.any (·.1 == y)) &&
    wrapLinkCheck L (linkProgram R r L) &&
    L.φ.all (fun (f, _) => match S.rfuns f with
      | some (g, ks, k) => funCheck S.base R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true) &&
    L.mg.all (mergeCheck R r L) &&
    (L.cs.all (constCheck R r L) && L.fps.all (fpCheck R r L)) &&
    invsBool R.funs R.sorts &&
    L.lm.all (fun p => lamFree R r L p.1) &&
    L.gt.all (gtCheck R r L) &&
    L.wa.all (waCheck R r L) &&
    (heldOk R.funs R.sorts && typFnsCheck R r L) &&
    (decide ((L.wkeys R ++ L.gkeys R).map Prod.fst).Nodup &&
      (L.gkeys R).all fun (y, T) => (T matches .IntegerType) && !Γt.any (·.1 == y))

/-- `linkCheckWith` where each expression of the query comes from the input in one of the ways
of `qArms`. -/
def linkCheckAt (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckWith (qArms R r L) R r L

/-- `linkCheckWith` is monotone in the ways it accepts expressions of the query. -/
theorem linkCheckWith_mono {A B : Expr → Bool} (hAB : ∀ q, A q = true → B q = true)
    {R : InputRead} {r : TermSteps} {L : Link} :
    linkCheckWith A R r L = true → linkCheckWith B R r L = true := by
  unfold linkCheckWith
  simp only [Bool.and_eq_true, List.all_eq_true]
  intro h
  repeat (first
    | (refine ⟨?_, h.2⟩; replace h := h.1)
    | (refine ⟨?_, fun q hq => hAB q (h.2 q hq)⟩; replace h := h.1))
  exact h

/-- The functions of `φ` whose bodies are lowered without assuming refinements of results of
calls, where those of `rf` are: those that remain where the others are left out, `n` times. -/
def Link.rfreeOf (R : InputRead) (r : TermSteps) : Nat → Link → List Id
  | 0, L => L.rf
  | n + 1, L =>
    let S := L.sig R
    let rf := L.rf.filter fun f => match S.rfuns f with
      | some (g, ks, k) => funCheck S.base R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => false
    if rf.length == L.rf.length then rf else Link.rfreeOf R r n { L with rf }
/-- `L` where the lowering assumes the refinements of the results of calls of the uninterpreted
functions of `refsOf`. -/
def Link.withRefs (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let L0 := { L with ur := L.refsOf R, rf := L.φ.map Prod.fst }
  { L0 with rf := Link.rfreeOf R r (L.φ.length + 1) L0 }

/-- The witnesses of the reached calls that two function values differ are those of definitions
of the query that the check takes, at the link `L`. -/
def witsAt (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  ((witsOf r (dataOf r) (sigsR r) Γt).filter (·.1.fail)).all (fun w =>
      Qt.any (witDefinesAt R L (L.wkeys R) Γt Qt w.2.1.1 w.2.2.1.1 w.2.2.2.2.1
        (w.2.2.2.1.map Prod.fst))) &&
    (wits0Of r (dataOf r) Γt).all fun w => Qt.any (witDefines R L (L.wkeys R) Γt Qt w.2.2.1)

/-- Whether the reached calls read the witnesses that two function values differ (`wit`): where
each is that of a definition of the query that the check takes, at the link and at the link with
the refinements of results, which `linkCheck` may hold of instead. -/
def witFlag (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  witsAt R r { L with ur := [] } && witsAt R r (L.withRefs R r)

theorem withRefs_refinements {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).refinements R = L.refinements R := rfl

theorem withRefs_ctors {R : InputRead} {r : TermSteps} (L : Link) :
    ((L.withRefs R r).sig R).ctors = (L.sig R).ctors := rfl

theorem withRefs_ur {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).ur = (L.withRefs R r).refsOf R := rfl

/-- `linkCheckAt` of the link `L`, or of it where the lowering assumes the refinements of results
of calls (`Link.withRefs`), which universal quantifiers can't be lowered with. -/
def linkCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckAt R r { L with ur := [] } || (!(L.refsOf R).isEmpty && linkCheckAt R r (L.withRefs R r))

/-- An expression of the query that `lowerCheck` accepts: the conjunct that the constraints of
the input are lowered to (`lowerOk`), or a literal of the solver that values of the variables of
the query make true whatever those of the input (`litOk`). -/
def lowerLit (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  lowerOk R L (lowM R r L) q' ||
    litOk L (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) q'

/-- The query is the lowering of the input: each of its expressions is the conjunct that the
constraints of the input are lowered to, or a literal of the solver (`lowerLit`), and nothing
else of `qArms`; the rest of `linkCheckWith` names the functions and the variables of the query. -/
def lowerCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckWith (lowerLit R r { L with ur := [] }) R r { L with ur := [] } ||
    (!(L.refsOf R).isEmpty && linkCheckWith (lowerLit R r (L.withRefs R r)) R r (L.withRefs R r))

end Inox.Joined
