/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BodySteps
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
# The calls in the bodies of the functions of the input, as their bodies

The body of a function of the input may call a function that the query has no function for, as
none of its terms mentions it: the invariant `p.v > 0` of a datatype may be the call
`isPositive(p.v)`. `inlBody` reads such a call as the body of the function that it calls, where the
arguments are given names: `let x = p.v; x > 0`, and where the type parameters of the function are
the type arguments of the call (`tyInst`): the body of `::[Int](l, x)` is `Cons[Int](x, l)`. It
evaluates as the call does, with less fuel (`inlE_le`), and so stands for the body (`inlBody_to`),
with any graph that answers no call: next to quotients, the graph answers selections, which both
evaluate alike.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.FMono
open Inox.Bridge (Le Le.ok Le.stuck Le.refl)

/-- The lets of the names `ys` for the expressions `as` around `e`. -/
def argLets : List Id → List Expr → Expr → Expr
  | y :: ys, a :: as, e => .Let y a (argLets ys as e)
  | _, _, e => e

/-- `n` names for the arguments of the call of a function of the parameters `xs`, none of `used`. -/
def argNames (n : Nat) (used : List Id) (xs : List Id) : Option (List Id) :=
  let ys := xs.map fun x => x ++ "$" ++ toString n
  if ys.Nodup ∧ ∀ y ∈ ys, y ∉ used then some ys else none

mutual
/-- The type `t` with its type parameters replaced by the types that `l` gives them: `none` where
it has one that `l` gives none, or refinements or dependent types. -/
def tyInst (l : List (Id × Ty)) : Ty → Option Ty
  | .TypeParameter x => l.lookup x
  | .TupleType ts => (tyInsts l ts).map .TupleType
  | .SetType u => (tyInst l u).map .SetType
  | .BagType u => (tyInst l u).map .BagType
  | .MapType u w => (tyInst l u).bind fun u' => (tyInst l w).map (.MapType u')
  | .FunctionType ts u => (tyInsts l ts).bind fun ts' => (tyInst l u).map (.FunctionType ts')
  | .ADTType s ts => (tyInsts l ts).map (.ADTType s)
  | .RefinementType _ _ _ => none
  | .PiType _ _ => none
  | .SigmaType _ _ => none
  | .IntegerType => some .IntegerType
  | .BooleanType => some .BooleanType
  | .UnitType => some .UnitType
  | .CharType => some .CharType
  | .RealType => some .RealType
  | .StringType => some .StringType
  | .BVType s w => some (.BVType s w)
  | .FPType e s => some (.FPType e s)
  | .RoundingModeType => some .RoundingModeType
  | .PropType => some .PropType

/-- `tyInst` of each type. -/
def tyInsts (l : List (Id × Ty)) : List Ty → Option (List Ty)
  | [] => some []
  | t :: ts => (tyInst l t).bind fun u => (tyInsts l ts).map (u :: ·)
end

/-- The type `t` at the instance `τ`: itself where there is none (`none`), else `tyInst`. -/
def inlTyAt : Option (List (Id × Ty)) → Ty → Option Ty
  | none, t => some t
  | some l, t => tyInst l t

/-- `inlTyAt` of each type. -/
def inlTysAt : Option (List (Id × Ty)) → List Ty → Option (List Ty)
  | none, ts => some ts
  | some l, ts => tyInsts l ts

/-- The constructor `c` is of a sort without invariant. -/
def ctorPlain (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | _ => false
  | _ => false

mutual
/-- The expression `e` at the names that `σ` gives its variables and the types that `τ` gives its
type parameters (`inlTyAt`), in which the calls of the functions of `fs` are their bodies, `n` deep,
but for those that `keep` accepts: `none` where `e` has other constructs than those of predicates on
the fields of values, of constructions, tuples, sets, bags and maps. Within a body (`τ` some instance),
the calls that `keep` accepts and the constructions of sorts with invariants (of the constructors
`cs` of the sorts `ss`) have no type arguments. -/
def inlE (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (keep : Id → Bool) :
    Nat → Option (List (Id × Ty)) → List (Id × Id) → Expr → Option Expr
  | _, _, σ, .Variable x => (σ.lookup x).map .Variable
  | _, _, _, .IntegerLiteral i => some (.IntegerLiteral i)
  | _, _, _, .BooleanLiteral b => some (.BooleanLiteral b)
  | _, _, _, .StringLiteral s => some (.StringLiteral s)
  | _, _, _, .BVLiteral s w x => some (.BVLiteral s w x)
  | n, τ, σ, .ADTSelector a f => (inlE fs cs ss keep n τ σ a).map (.ADTSelector · f)
  | n, τ, σ, .IsConstructor a c => (inlE fs cs ss keep n τ σ a).map (.IsConstructor · c)
  | n, τ, σ, .Not a => (inlE fs cs ss keep n τ σ a).map .Not
  | n, τ, σ, .UMinus a => (inlE fs cs ss keep n τ σ a).map .UMinus
  | n, τ, σ, .Plus a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Plus a')
  | n, τ, σ, .Minus a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Minus a')
  | n, τ, σ, .Times a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Times a')
  | n, τ, σ, .Division a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Division a')
  | n, τ, σ, .Remainder a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Remainder a')
  | n, τ, σ, .Modulo a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Modulo a')
  | n, τ, σ, .LessThan a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.LessThan a')
  | n, τ, σ, .GreaterThan a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.GreaterThan a')
  | n, τ, σ, .LessEquals a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.LessEquals a')
  | n, τ, σ, .GreaterEquals a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.GreaterEquals a')
  | n, τ, σ, .Equals a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Equals a')
  | n, τ, σ, .Implies a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Implies a')
  | n, τ, σ, .Assume a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.Assume a')
  | n, τ, σ, .IfExpr c a b => (inlE fs cs ss keep n τ σ c).bind fun c' =>
      (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.IfExpr c' a')
  | n, τ, σ, .And es => (inlL fs cs ss keep n τ σ es).map .And
  | n, τ, σ, .Or es => (inlL fs cs ss keep n τ σ es).map .Or
  | n, τ, σ, .ADT c tps es => (inlL fs cs ss keep n τ σ es).bind fun es' =>
      (inlTysAt τ tps).bind fun tps' =>
        if τ.isNone || tps.isEmpty || ctorPlain cs ss c then some (.ADT c tps' es') else none
  | n, τ, σ, .Tuple es => (inlL fs cs ss keep n τ σ es).map .Tuple
  | n, τ, σ, .TupleSelect a i => (inlE fs cs ss keep n τ σ a).map (.TupleSelect · i)
  | n, τ, σ, .FiniteSet es base => (inlL fs cs ss keep n τ σ es).bind fun es' =>
      (inlTyAt τ base).map (.FiniteSet es')
  | n, τ, σ, .SetAdd a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.SetAdd a')
  | n, τ, σ, .ElementOfSet a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.ElementOfSet a')
  | n, τ, σ, .SubsetOf a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.SubsetOf a')
  | n, τ, σ, .SetUnion a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.SetUnion a')
  | n, τ, σ, .SetIntersection a b => (inlE fs cs ss keep n τ σ a).bind fun a' =>
      (inlE fs cs ss keep n τ σ b).map (.SetIntersection a')
  | n, τ, σ, .SetDifference a b => (inlE fs cs ss keep n τ σ a).bind fun a' =>
      (inlE fs cs ss keep n τ σ b).map (.SetDifference a')
  | n, τ, σ, .MapApply a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.MapApply a')
  | n, τ, σ, .MapUpdated a b c => (inlE fs cs ss keep n τ σ a).bind fun a' =>
      (inlE fs cs ss keep n τ σ b).bind fun b' => (inlE fs cs ss keep n τ σ c).map (.MapUpdated a' b')
  | n, τ, σ, .FiniteMap ps dflt kt vt => (inlP fs cs ss keep n τ σ ps).bind fun ps' =>
      (inlE fs cs ss keep n τ σ dflt).bind fun d' => (inlTyAt τ kt).bind fun kt' =>
        (inlTyAt τ vt).map (.FiniteMap ps' d' kt')
  | n, τ, σ, .FiniteBag ps base => (inlP fs cs ss keep n τ σ ps).bind fun ps' =>
      (inlTyAt τ base).map (.FiniteBag ps')
  | n, τ, σ, .BagAdd a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.BagAdd a')
  | n, τ, σ, .MultiplicityInBag a b => (inlE fs cs ss keep n τ σ a).bind fun a' =>
      (inlE fs cs ss keep n τ σ b).map (.MultiplicityInBag a')
  | n, τ, σ, .BagIntersection a b => (inlE fs cs ss keep n τ σ a).bind fun a' =>
      (inlE fs cs ss keep n τ σ b).map (.BagIntersection a')
  | n, τ, σ, .BagUnion a b =>
    (inlE fs cs ss keep n τ σ a).bind fun a' => (inlE fs cs ss keep n τ σ b).map (.BagUnion a')
  | n, τ, σ, .BagDifference a b => (inlE fs cs ss keep n τ σ a).bind fun a' =>
      (inlE fs cs ss keep n τ σ b).map (.BagDifference a')
  | n, τ, σ, .FunctionInvocation f tps es => match inlL fs cs ss keep n τ σ es with
    | none => none
    | some es' =>
      if keep f then
        if tps.isEmpty then some (.FunctionInvocation f [] es')
        else if τ.isNone then some (.FunctionInvocation f tps es') else none
      else match n, lookup_fun fs f, inlTysAt τ tps with
        | n + 1, .Ok (.FunDef _ tparams ps _ _ body), some tps' =>
          if ps.length = es'.length then
            match argNames n (σ.map Prod.snd) ps with
            | some ys =>
              (inlE fs cs ss keep n (some (tparams.zip tps')) (ps.zip ys) body).map (argLets ys es')
            | none => none
          else none
        | _, _, _ => none
  | _, _, _, _ => none
termination_by n _ _ e => (n, sizeOf e)

/-- `inlE` of each expression. -/
def inlL (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (keep : Id → Bool) :
    Nat → Option (List (Id × Ty)) → List (Id × Id) → List Expr → Option (List Expr)
  | _, _, _, [] => some []
  | n, τ, σ, e :: es => match inlE fs cs ss keep n τ σ e, inlL fs cs ss keep n τ σ es with
    | some e', some es' => some (e' :: es')
    | _, _ => none
termination_by n _ _ es => (n, sizeOf es)

/-- `inlE` of both expressions of each pair. -/
def inlP (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (keep : Id → Bool) :
    Nat → Option (List (Id × Ty)) → List (Id × Id) → List ExprPair → Option (List ExprPair)
  | _, _, _, [] => some []
  | n, τ, σ, .ExprPair k v :: ps =>
    match inlE fs cs ss keep n τ σ k, inlE fs cs ss keep n τ σ v, inlP fs cs ss keep n τ σ ps with
    | some k', some v', some ps' => some (.ExprPair k' v' :: ps')
    | _, _, _ => none
termination_by n _ _ ps => (n, sizeOf ps)
end
/-- The variables that `σ` names have the same values in `v1` as their names in `v2`. -/
def SameVars (σ : List (Id × Id)) (v1 v2 : List Binding) : Prop :=
  ∀ x y, σ.lookup x = some y → lookup_var v1 x = lookup_var v2 y

theorem lookup_snd_mem {σ : List (Id × Id)} {x y : Id} (h : σ.lookup x = some y) :
    y ∈ σ.map Prod.snd := by
  induction σ with
  | nil => simp at h
  | cons p σ ih =>
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- A new name doesn't change the values of the others. -/
theorem SameVars.bind {σ : List (Id × Id)} {v1 v2 : List Binding} (h : SameVars σ v1 v2) {y : Id}
    (hy : y ∉ σ.map Prod.snd) (v : Value) : SameVars σ v1 (.Binding y v :: v2) := by
  intro x z hz
  have hne : z ≠ y := fun e => hy (e ▸ lookup_snd_mem hz)
  rw [h x z hz, lookup_var, dite_eq_right hne]

variable {A : Asm} {O : Oracle} {P : Program} {n m : Int}

/-- The values `vs` bound to the names `ys`, the last one first. -/
def bindNames : List Id → List Value → List Binding → List Binding
  | y :: ys, w :: vs, bs => bindNames ys vs (.Binding y w :: bs)
  | _, _, bs => bs

theorem bindNames_other : ∀ {ys : List Id} {vs : List Value} {bs : List Binding} {y : Id}, y ∉ ys →
    lookup_var (bindNames ys vs bs) y = lookup_var bs y
  | [], _, _, _, _ => by simp [bindNames]
  | _ :: _, [], _, _, _ => by simp [bindNames]
  | z :: ys, w :: vs, bs, y, h => by
    simp only [List.mem_cons, not_or] at h
    rw [bindNames, bindNames_other h.2, lookup_var, dite_eq_right h.1]

/-- The names of the values that a call binds to its parameters have these values. -/
theorem bindNames_params : ∀ {xs ys : List Id} {vs : List Value} {bs v2 : List Binding}, ys.Nodup →
    xs.length = ys.length → bind_all xs vs = .Ok bs → SameVars (xs.zip ys) bs (bindNames ys vs v2)
  | [], _, _, _, _, _, _, _ => fun _ _ h => by simp at h
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, hb => by simp [bind_all] at hb
  | a :: xs, b :: ys, v :: vs, bs, v2, hn, hl, hb => by
    intro x y h
    have hn := List.nodup_cons.mp hn
    rw [bind_all] at hb
    split at hb
    · next bs1 hbs =>
      cases hb
      rw [List.zip_cons_cons, List.lookup_cons] at h
      rw [bindNames, lookup_var]
      by_cases hx : x = a
      · subst hx
        simp only [BEq.rfl, Option.some.injEq] at h
        subst h
        rw [bindNames_other hn.1]
        simp [lookup_var]
      · rw [show (x == a) = false by simpa using hx] at h
        rw [dite_eq_right hx]
        exact bindNames_params hn.2 (by simpa using hl) hbs x y h
    · cases hb
    · cases hb


/-! ## Types at an instance -/

/-- The types of `τ` resolve in `t2` as the type parameters do in `t1`; where there is no instance
(`none`), the two environments are the same. -/
def TyRel (O : Oracle) : Option (List (Id × Ty)) → List TypeBinding → List TypeBinding → Prop
  | none, t1, t2 => t1 = t2
  | some l, t1, t2 => ∀ x u, l.lookup x = some u → O.resolve t2 u = O.resolve t1 (.TypeParameter x)

mutual
/-- A type at an instance resolves as the type does. -/
theorem tyInst_resolve (hO : O.Sound) {l : List (Id × Ty)} {t1 t2 : List TypeBinding}
    (hl : ∀ x u, l.lookup x = some u → O.resolve t2 u = O.resolve t1 (.TypeParameter x)) :
    ∀ (t u : Ty), tyInst l t = some u → O.resolve t2 u = O.resolve t1 t
  | .TypeParameter x, u, h => hl x u h
  | .TupleType ts, u, h => by
    simp only [tyInst, Option.map_eq_some_iff] at h
    obtain ⟨ts', h, rfl⟩ := h
    rw [hO.resolve t2, hO.resolve t1]
    simp only [tyInsts_resolve hO hl ts ts' h]
  | .SetType w, u, h => by
    simp only [tyInst, Option.map_eq_some_iff] at h
    obtain ⟨w', h, rfl⟩ := h
    rw [hO.resolve t2, hO.resolve t1]
    simp only [tyInst_resolve hO hl w w' h]
  | .BagType w, u, h => by
    simp only [tyInst, Option.map_eq_some_iff] at h
    obtain ⟨w', h, rfl⟩ := h
    rw [hO.resolve t2, hO.resolve t1]
    simp only [tyInst_resolve hO hl w w' h]
  | .MapType a b, u, h => by
    simp only [tyInst, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [hO.resolve t2, hO.resolve t1]
    simp only [tyInst_resolve hO hl a a' ha, tyInst_resolve hO hl b b' hb]
  | .FunctionType ts b, u, h => by
    simp only [tyInst, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨ts', ha, b', hb, rfl⟩ := h
    rw [hO.resolve t2, hO.resolve t1]
    simp only [tyInsts_resolve hO hl ts ts' ha, tyInst_resolve hO hl b b' hb]
  | .ADTType s ts, u, h => by
    simp only [tyInst, Option.map_eq_some_iff] at h
    obtain ⟨ts', h, rfl⟩ := h
    rw [hO.resolve t2, hO.resolve t1]
    simp only [tyInsts_resolve hO hl ts ts' h]
  | .RefinementType _ _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [tyInst] at h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .PropType, _, h => by
    simp only [tyInst, Option.some.injEq] at h
    subst h
    rw [hO.resolve t2, hO.resolve t1]

theorem tyInsts_resolve (hO : O.Sound) {l : List (Id × Ty)} {t1 t2 : List TypeBinding}
    (hl : ∀ x u, l.lookup x = some u → O.resolve t2 u = O.resolve t1 (.TypeParameter x)) :
    ∀ (ts us : List Ty), tyInsts l ts = some us →
    O.resolve_all t2 us = O.resolve_all t1 ts
  | [], us, h => by
    simp only [tyInsts, Option.some.injEq] at h
    subst h
    rw [hO.resolve_all t2, hO.resolve_all t1]
  | t :: ts, us, h => by
    simp only [tyInsts, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, us', hus, rfl⟩ := h
    rw [hO.resolve_all t2, hO.resolve_all t1]
    simp only [tyInst_resolve hO hl t u hu, tyInsts_resolve hO hl ts us' hus]
end

theorem inlTyAt_resolve (hO : O.Sound) {τ : Option (List (Id × Ty))} {t1 t2 : List TypeBinding}
    (hT : TyRel O τ t1 t2) {t u : Ty} (h : inlTyAt τ t = some u) : O.resolve t2 u = O.resolve t1 t := by
  cases τ with
  | none =>
    simp only [inlTyAt, Option.some.injEq, TyRel] at h hT
    subst h hT; rfl
  | some l => exact tyInst_resolve hO hT t u h

theorem inlTysAt_resolve (hO : O.Sound) {τ : Option (List (Id × Ty))} {t1 t2 : List TypeBinding}
    (hT : TyRel O τ t1 t2) {ts us : List Ty} (h : inlTysAt τ ts = some us) :
    O.resolve_all t2 us = O.resolve_all t1 ts := by
  cases τ with
  | none =>
    simp only [inlTysAt, Option.some.injEq, TyRel] at h hT
    subst h hT; rfl
  | some l => exact tyInsts_resolve hO hT ts us h

theorem inlTysAt_nil {τ : Option (List (Id × Ty))} {us : List Ty} (h : inlTysAt τ [] = some us) :
    us = [] := by
  cases τ <;> simp only [inlTysAt, tyInsts, Option.some.injEq] at h <;> exact h.symm

theorem inlTysAt_cons {τ : Option (List (Id × Ty))} {t : Ty} {ts us : List Ty}
    (h : inlTysAt τ (t :: ts) = some us) :
    ∃ u us', us = u :: us' ∧ inlTyAt τ t = some u ∧ inlTysAt τ ts = some us' := by
  cases τ with
  | none =>
    simp only [inlTysAt, Option.some.injEq] at h
    exact ⟨t, ts, h.symm, rfl, rfl⟩
  | some l =>
    simp only [inlTysAt, tyInsts, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, us', hus, rfl⟩ := h
    exact ⟨u, us', rfl, hu, hus⟩

/-- The type parameters of a function, bound to the type arguments of a call, are the types of
these at the instance. -/
theorem tyRel_bind (hO : O.Sound) {τ : Option (List (Id × Ty))} {t1 t2 : List TypeBinding}
    (hT : TyRel O τ t1 t2) : ∀ {tparams : List Id} {tps tps' : List Ty}, inlTysAt τ tps = some tps' →
      TyRel O (some (tparams.zip tps')) (bind_types tparams tps t1) t2
  | [], _, _, _ => fun x u h => by simp at h
  | _ :: _, [], _, h => by
    obtain rfl := inlTysAt_nil h
    intro x u h; simp at h
  | y :: ids, t :: ts, _, h => by
    obtain ⟨u0, us, rfl, hu0, hus⟩ := inlTysAt_cons h
    intro x u hx
    rw [List.zip_cons_cons, List.lookup_cons] at hx
    rw [hO.resolve (bind_types _ _ t1) (.TypeParameter x)]
    simp only [bind_types, lookup_type]
    by_cases hxy : x = y
    · subst hxy
      simp only [BEq.rfl, Option.some.injEq] at hx
      subst hx
      simp only [dite_true]
      exact inlTyAt_resolve hO hT hu0
    · rw [show (x == y) = false by simpa using hxy] at hx
      rw [dite_eq_right hxy]
      have := tyRel_bind hO hT (tparams := ids) hus x u hx
      rw [this, hO.resolve (bind_types ids ts t1) (.TypeParameter x)]

/-- A construction at more fuel. -/
theorem fconstruct_mono {G : Graph} (hO : O.Sound) (hnm : n ≤ m) (env : Env) (c : Id) (tps : List Ty)
    (vs : List Value) :
    Le (fconstructA A G O P n env c tps vs) (fconstructA A G O P m env c tps vs) := by
  rw [fconstructA, fconstructA]
  repeat' (first | exact Le.refl _ | le_step (fcall_mono_all hO hnm _ _ _ _) | split)

/-- A construction at the types of an instance is the one at the types that these stand for. -/
theorem construct_inst {G : Graph} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} (hP : ∃ is eq ft, P = .Program fs cs ss is eq ft)
    {τ : Option (List (Id × Ty))} {t1 t2 : List TypeBinding} (hT : TyRel O τ t1 t2) {c : Id}
    {tps tps' : List Ty} (htps : inlTysAt τ tps = some tps')
    (hc : (τ.isNone || tps.isEmpty || ctorPlain cs ss c) = true) (k : Int) (v1 v2 : List Binding)
    (vs : List Value) :
    fconstructA A G O P k (.Env t2 v2) c tps' vs = fconstructA A G O P k (.Env t1 v1) c tps vs := by
  obtain ⟨is, eq, ft, rfl⟩ := hP
  cases τ with
  | none =>
    simp only [inlTysAt, Option.some.injEq, TyRel] at htps hT
    subst htps hT
    simp only [fconstructA, env_types]
  | some l =>
    have hr := inlTysAt_resolve hO hT htps
    simp only [Option.isNone_some, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff] at hc
    simp only [fconstructA, env_types, hr]
    rcases hc with rfl | hc
    · obtain rfl := inlTysAt_nil htps
      cases hlc : lookup_ctor cs c with
      | Ok k' =>
        obtain ⟨c0, s, fds⟩ := k'
        dsimp only
        cases hls : lookup_sort ss s with
        | Ok srt =>
          obtain ⟨s0, tp, inv, eqf⟩ := srt
          cases inv with
          | none => dsimp only
          | some inv =>
            dsimp only
            rw [Inox.Lowered.fcall_nil_tenv inv t1, Inox.Lowered.fcall_nil_tenv inv t2]
        | Stuck => rfl
        | OutOfFuel => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    · unfold ctorPlain at hc
      split at hc
      · next c0 s fds hlc =>
        split at hc
        · next s0 tp eqf hls => simp only [hlc, hls]
        · cases hc
      · cases hc

variable {G : Graph}

/-- The lets of names for the arguments of a call evaluate them, as the call does, and bind them. -/
theorem lets_le {t1 t2 : List TypeBinding} {v1 : List Binding} {σ : List (Id × Id)} {e' : Expr} :
    ∀ {es es' : List Expr} {ys : List Id} {v2 : List Binding} {k : List Value → Result Value},
      es.length = es'.length →
      ys.length = es'.length → SameVars σ v1 v2 → (∀ y ∈ ys, y ∉ σ.map Prod.snd) →
      (∀ p ∈ es.zip es', ∀ v2, SameVars σ v1 v2 →
        Le (fevalA A G O P n (.Env t1 v1) p.1) (fevalA A G O P m (.Env t2 v2) p.2)) →
      (∀ vs, vs.length = ys.length →
        Le (k vs) (fevalA A G O P m (.Env t2 (bindNames ys vs v2)) e')) →
      Le (match feval_listA A G O P n (.Env t1 v1) es with
        | .Ok vs => k vs | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        (fevalA A G O P m (.Env t2 v2) (argLets ys es' e'))
  | [], [], [], v2, _, _, _, _, _, _, hk => by
    simp only [feval_listA, argLets]
    exact hk [] rfl
  | [], [], _ :: _, _, _, _, hl, _, _, _, _ => by simp at hl
  | [], _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | e :: es, a :: es', y :: ys, v2, k, hl, hl', hS, hf, he, hk => by
    rw [feval_listA, argLets, fevalA]
    rcases he (e, a) (by simp) v2 hS with h | h
    · simp only at h; rw [h]; exact .inl rfl
    · simp only at h; rw [h]
      cases hv : fevalA A G O P n (.Env t1 v1) e with
      | Stuck => exact Le.refl _
      | OutOfFuel => exact Le.refl _
      | Ok v =>
        have := lets_le (t1 := t1) (t2 := t2) (v1 := v1) (σ := σ) (e' := e') (k := fun vs => k (v :: vs))
          (es := es) (es' := es') (ys := ys) (v2 := .Binding y v :: v2) (by simpa using hl)
          (by simpa using hl') (hS.bind (hf y (by simp)) v)
          (fun z hz => hf z (List.mem_cons_of_mem _ hz))
          (fun p hp => he p (by simp [hp])) (fun vs hvs => hk (v :: vs) (by simp [hvs]))
        simp only [env_bind]
        cases hvs : feval_listA A G O P n (.Env t1 v1) es with
        | Ok vs => rw [hvs] at this; exact this
        | Stuck => rw [hvs] at this; exact this
        | OutOfFuel => exact .inl rfl

theorem inlL_length {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {keep : Id → Bool} {d : Nat} {τ : Option (List (Id × Ty))} {σ : List (Id × Id)} :
    ∀ {es es' : List Expr}, inlL fs cs ss keep d τ σ es = some es' → es.length = es'.length
  | [], _, h => by simp only [inlL, Option.some.injEq] at h; subst h; rfl
  | e :: es, _, h => by
    rw [inlL] at h
    split at h
    · next hs => cases h; simp [inlL_length hs]
    · cases h

theorem inlL_zip {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {keep : Id → Bool} {d : Nat} {τ : Option (List (Id × Ty))} {σ : List (Id × Id)} :
    ∀ {es es' : List Expr}, inlL fs cs ss keep d τ σ es = some es' → ∀ p ∈ es.zip es',
      inlE fs cs ss keep d τ σ p.1 = some p.2
  | [], _, h, p, hp => by simp at hp
  | e :: es, _, h, p, hp => by
    rw [inlL] at h
    split at h
    · next he hs =>
      cases h
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact he
      · exact inlL_zip hs p hp
    · cases h

theorem inl_list_le {E1 E2 : Env} : ∀ {es es' : List Expr}, es.length = es'.length →
    (∀ p ∈ es.zip es', Le (fevalA A G O P n E1 p.1) (fevalA A G O P m E2 p.2)) →
    Le (feval_listA A G O P n E1 es) (feval_listA A G O P m E2 es')
  | [], [], _, _ => by simp only [feval_listA]; exact Le.refl _
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | e :: es, a :: es', hl, h => by
    rw [feval_listA, feval_listA]
    le_step (h (e, a) (by simp))
    le_step (inl_list_le (by simpa using hl) fun p hp => h p (by simp [hp]))
    exact Le.refl _

theorem inl_bool_le {E1 E2 : Env} {a b : Expr}
    (h : Le (fevalA A G O P n E1 a) (fevalA A G O P m E2 b)) :
    Le (feval_boolA A G O P n E1 a) (feval_boolA A G O P m E2 b) := by
  rw [feval_boolA, feval_boolA]; le_step h; exact Le.refl _

theorem inl_and_le {E1 E2 : Env} : ∀ {es es' : List Expr}, es.length = es'.length →
    (∀ p ∈ es.zip es', Le (fevalA A G O P n E1 p.1) (fevalA A G O P m E2 p.2)) →
    Le (feval_andA A G O P n E1 es) (feval_andA A G O P m E2 es')
  | [], [], _, _ => by simp only [feval_andA]; exact Le.refl _
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | e :: es, a :: es', hl, h => by
    rw [feval_andA, feval_andA]
    le_step (inl_bool_le (h (e, a) (by simp)))
    split
    · exact inl_and_le (by simpa using hl) fun p hp => h p (by simp [hp])
    · exact Le.refl _

theorem inl_or_le {E1 E2 : Env} : ∀ {es es' : List Expr}, es.length = es'.length →
    (∀ p ∈ es.zip es', Le (fevalA A G O P n E1 p.1) (fevalA A G O P m E2 p.2)) →
    Le (feval_orA A G O P n E1 es) (feval_orA A G O P m E2 es')
  | [], [], _, _ => by simp only [feval_orA]; exact Le.refl _
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | e :: es, a :: es', hl, h => by
    rw [feval_orA, feval_orA]
    le_step (inl_bool_le (h (e, a) (by simp)))
    split
    · exact Le.refl _
    · exact inl_or_le (by simpa using hl) fun p hp => h p (by simp [hp])

theorem inl_set_le {E1 E2 : Env} {a b : Expr}
    (h : Le (fevalA A G O P n E1 a) (fevalA A G O P m E2 b)) :
    Le (feval_setA A G O P n E1 a) (feval_setA A G O P m E2 b) := by
  rw [feval_setA, feval_setA]; le_step h; exact Le.refl _

theorem inl_bag_le {E1 E2 : Env} {a b : Expr}
    (h : Le (fevalA A G O P n E1 a) (fevalA A G O P m E2 b)) :
    Le (feval_bagA A G O P n E1 a) (feval_bagA A G O P m E2 b) := by
  rw [feval_bagA, feval_bagA]; le_step h; exact Le.refl _

theorem inl_int_le {E1 E2 : Env} {a b : Expr}
    (h : Le (fevalA A G O P n E1 a) (fevalA A G O P m E2 b)) :
    Le (feval_intA A G O P n E1 a) (feval_intA A G O P m E2 b) := by
  rw [feval_intA, feval_intA]; le_step h; exact Le.refl _

/-- The pairs of a finite map or bag are those of `inlP`, pair by pair. -/
def PairsLe (R : Expr → Expr → Prop) : List ExprPair → List ExprPair → Prop
  | [], [] => True
  | .ExprPair k v :: ps, .ExprPair k' v' :: ps' => R k k' ∧ R v v' ∧ PairsLe R ps ps'
  | _, _ => False

theorem inlP_pairs {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {keep : Id → Bool} {d : Nat} {τ : Option (List (Id × Ty))} {σ : List (Id × Id)} {s : Nat}
    {R : Expr → Expr → Prop}
    (hR : ∀ {a a' : Expr}, sizeOf a < s → inlE fs cs ss keep d τ σ a = some a' → R a a') :
    ∀ {ps ps' : List ExprPair}, sizeOf ps < s → inlP fs cs ss keep d τ σ ps = some ps' →
      PairsLe R ps ps'
  | [], _, _, h => by simp only [inlP, Option.some.injEq] at h; subst h; trivial
  | .ExprPair k v :: ps, _, hs, h => by
    rw [inlP] at h
    split at h
    · next k' v' ps' hk hv hps =>
      cases h
      simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
      exact ⟨hR (by omega) hk, hR (by omega) hv, inlP_pairs hR (by omega) hps⟩
    · cases h

theorem inl_map_entries_le (hve : ∀ a b, Inox.Bridge.VeLe O P n m a b) {E1 E2 : Env} :
    ∀ {ps ps' : List ExprPair} (acc : List MapEntry),
      PairsLe (fun a a' => Le (fevalA A G O P n E1 a) (fevalA A G O P m E2 a')) ps ps' →
      Le (feval_map_entriesA A G O P n E1 acc ps) (feval_map_entriesA A G O P m E2 acc ps')
  | [], [], acc, _ => by rw [feval_map_entriesA, feval_map_entriesA]; exact Le.refl _
  | .ExprPair k v :: ps, .ExprPair k' v' :: ps', acc, ⟨hk, hv, hps⟩ => by
    rw [feval_map_entriesA, feval_map_entriesA]
    le_step hk
    le_step hv
    le_step (Inox.Bridge.le_map_put hve)
    exact inl_map_entries_le hve _ hps
  | [], .ExprPair _ _ :: _, _, h | .ExprPair _ _ :: _, [], _, h => False.elim h

theorem inl_bag_entries_le (hve : ∀ a b, Inox.Bridge.VeLe O P n m a b) {E1 E2 : Env} :
    ∀ {ps ps' : List ExprPair} (acc : List BagEntry),
      PairsLe (fun a a' => Le (fevalA A G O P n E1 a) (fevalA A G O P m E2 a')) ps ps' →
      Le (feval_bag_entriesA A G O P n E1 acc ps) (feval_bag_entriesA A G O P m E2 acc ps')
  | [], [], acc, _ => by rw [feval_bag_entriesA, feval_bag_entriesA]; exact Le.refl _
  | .ExprPair k v :: ps, .ExprPair k' v' :: ps', acc, ⟨hk, hv, hps⟩ => by
    rw [feval_bag_entriesA, feval_bag_entriesA]
    le_step hk
    le_step (inl_int_le hv)
    le_step (Inox.Bridge.le_bag_set hve)
    exact inl_bag_entries_le hve _ hps
  | [], .ExprPair _ _ :: _, _, h | .ExprPair _ _ :: _, [], _, h => False.elim h

theorem PairsLe.flip {R : Expr → Expr → Prop} :
    ∀ {ps ps' : List ExprPair}, PairsLe R ps ps' → PairsLe (fun a' a => R a a') ps' ps
  | [], [], _ => trivial
  | .ExprPair _ _ :: _, .ExprPair _ _ :: _, ⟨hk, hv, hps⟩ => ⟨hk, hv, PairsLe.flip hps⟩
  | [], .ExprPair _ _ :: _, h | .ExprPair _ _ :: _, [], h => False.elim h

theorem bind_all_some : ∀ {xs : List Id} {vs : List Value}, xs.length = vs.length →
    ∃ bs, bind_all xs vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: xs, v :: vs, h => by
    obtain ⟨bs, hb⟩ := bind_all_some (xs := xs) (vs := vs) (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hb]⟩

theorem argNames_spec {d : Nat} {used xs ys : List Id} (h : argNames d used xs = some ys) :
    ys.Nodup ∧ (∀ y ∈ ys, y ∉ used) ∧ ys.length = xs.length := by
  unfold argNames at h
  dsimp only at h
  split at h
  · next hc => cases h; exact ⟨hc.1, hc.2, by simp⟩
  · cases h


set_option maxHeartbeats 4000000 in
/-- An expression evaluates as the one of `inlE`, up to the fuel, with any graph that answers no
call of a function that it inlines (that `keep` doesn't accept), where the types of the instance resolve as the type parameters (`TyRel`). -/
theorem inlE_le (hO : O.Sound) {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} (hP : ∃ is eq ft, P = .Program fs cs ss is eq ft)
    {keep : Id → Bool} (hG : ∀ f, keep f = false → G.call f = none) :
    ∀ (d s : Nat) (e : Expr), sizeOf e < s → ∀ {τ : Option (List (Id × Ty))} {σ : List (Id × Id)}
      {e' : Expr}, inlE fs cs ss keep d τ σ e = some e' → ∀ {n m : Int}, n ≤ m →
        ∀ {t1 t2 : List TypeBinding} {v1 v2 : List Binding}, TyRel O τ t1 t2 → SameVars σ v1 v2 →
        Le (fevalA A G O P n (.Env t1 v1) e) (fevalA A G O P m (.Env t2 v2) e') := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
  intro s
  induction s with
  | zero => intro e h; omega
  | succ s ih =>
  intro e hs τ σ e' h n m hnm t1 t2 v1 v2 hT hS
  have hle := hnm
  have hl : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs cs ss keep d τ σ es = some es' →
      ∀ p ∈ es.zip es', ∀ v2, SameVars σ v1 v2 →
        Le (fevalA A G O P n (.Env t1 v1) p.1) (fevalA A G O P m (.Env t2 v2) p.2) := by
    intro es es' hes hi p hp v2 hS
    have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).1
    exact ih p.1 (by omega) (inlL_zip hi p hp) hnm hT hS
  have ie : ∀ {a a' : Expr}, sizeOf a < s → inlE fs cs ss keep d τ σ a = some a' →
      Le (fevalA A G O P n (.Env t1 v1) a) (fevalA A G O P m (.Env t2 v2) a') :=
    fun ha hi => ih _ ha hi hnm hT hS
  have il : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs cs ss keep d τ σ es = some es' →
      Le (feval_listA A G O P n (.Env t1 v1) es) (feval_listA A G O P m (.Env t2 v2) es') :=
    fun hes hi => inl_list_le (inlL_length hi) fun p hp => hl hes hi p hp v2 hS
  have iand : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs cs ss keep d τ σ es = some es' →
      Le (feval_andA A G O P n (.Env t1 v1) es) (feval_andA A G O P m (.Env t2 v2) es') :=
    fun hes hi => inl_and_le (inlL_length hi) fun p hp => hl hes hi p hp v2 hS
  have ior : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs cs ss keep d τ σ es = some es' →
      Le (feval_orA A G O P n (.Env t1 v1) es) (feval_orA A G O P m (.Env t2 v2) es') :=
    fun hes hi => inl_or_le (inlL_length hi) fun p hp => hl hes hi p hp v2 hS
  have hve : ∀ a b, Inox.Bridge.VeLe O P n m a b := Inox.Bridge.value_eq_mono_all hO hnm
  cases e <;> simp only [inlE, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
    Option.some.injEq, Option.ite_none_right_eq_some] at h

  case FunctionInvocation f tps es =>
    simp only [Expr.FunctionInvocation.sizeOf_spec] at hs
    split at h
    · cases h
    next es' hes =>
    have hlen := inlL_length hes
    have hz := hl (by omega) hes
    split at h
    · split at h
      · next ht =>
        cases h
        obtain rfl : tps = [] := by simpa using ht
        rw [fevalA, fevalA]
        le_step (il (by omega) hes)
        simp only [env_types]
        rw [Inox.Lowered.fcall_nil_tenv f t1, Inox.Lowered.fcall_nil_tenv f t2]
        exact fcall_mono_all hO hle _ _ _ _
      · split at h
        · next hτ =>
          cases h
          cases τ with
          | some => simp at hτ
          | none =>
            simp only [TyRel] at hT
            subst hT
            rw [fevalA, fevalA]
            le_step (il (by omega) hes)
            simp only [env_types]
            exact fcall_mono_all hO hle _ _ _ _
        · cases h
    · next hk =>
      split at h
      · next d f0 tparams ps pts rt body tps' hf htps =>
        split at h
        · next hps =>
          split at h
          · next ys hys =>
            obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hn, hfr, hyl⟩ := argNames_spec hys
            rw [fevalA]
            refine lets_le hlen (hyl.trans hps) hS hfr hz ?_
            intro vs hvs
            by_cases h0 : n ≤ 0
            · rw [fcallA, dite_eq_left_of_eq_true (eq_true h0)]; exact .inl rfl
            · obtain ⟨is, eq, ft, rfl⟩ := hP
              rw [fcallA, dite_eq_right_of_eq_false (eq_false h0)]
              simp only [hG f (by simpa using hk), hf, env_types]
              cases hbs : bind_all ps vs with
              | Ok bs =>
                exact ihd d (Nat.lt_succ_self d) _ body (Nat.lt_succ_self _) hb' (by omega)
                  (tyRel_bind hO hT htps) (bindNames_params hn hyl.symm hbs)
              | Stuck =>
                exact absurd hbs (by
                  obtain ⟨bs, h⟩ := bind_all_some (hvs.trans hyl).symm
                  rw [h]; simp)
              | OutOfFuel => exact .inl rfl
          · cases h
        · cases h
      · cases h

  case Variable x =>
    obtain ⟨y, hy, rfl⟩ := h
    rw [fevalA, fevalA]
    simp only [env_vars]
    rw [hS x y hy]
    exact Le.refl _
  case And es =>
    simp only [Expr.And.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    exact iand (by omega) hes
  case Or es =>
    simp only [Expr.Or.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    exact ior (by omega) hes
  case Tuple es =>
    simp only [Expr.Tuple.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (il (by omega) hes)
    exact Le.refl _
  case ADT c tps es =>
    simp only [Expr.ADT.sizeOf_spec] at hs
    obtain ⟨es', hes, tps', htps, hc, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (il (by omega) hes)
    rw [construct_inst hO hP hT htps hc]
    exact fconstruct_mono hO hle _ _ _ _
  case FiniteSet es base =>
    simp only [Expr.FiniteSet.sizeOf_spec] at hs
    obtain ⟨es', hes, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (il (by omega) hes)
    le_step (Inox.Bridge.le_set_insert_all hO hve)
    simp only [env_types]
    rw [inlTyAt_resolve hO hT hb]
    exact Le.refl _
  case FiniteMap ps dflt kt vt =>
    simp only [Expr.FiniteMap.sizeOf_spec] at hs
    obtain ⟨ps', hps, d', hd, kt', hkt, vt', hvt, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_map_entries_le hve _ (inlP_pairs ie (by omega) hps))
    le_step (ie (by omega) hd)
    simp only [env_types]
    rw [inlTyAt_resolve hO hT hkt, inlTyAt_resolve hO hT hvt]
    exact Le.refl _
  case FiniteBag ps base =>
    simp only [Expr.FiniteBag.sizeOf_spec] at hs
    obtain ⟨ps', hps, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_entries_le hve _ (inlP_pairs ie (by omega) hps))
    simp only [env_types]
    rw [inlTyAt_resolve hO hT hb]
    exact Le.refl _
  case BagAdd a b =>
    simp only [Expr.BagAdd.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_le (ie (by omega) ha))
    le_step (ie (by omega) hb)
    le_step (Inox.Bridge.le_bag_get' hO hve)
    le_step (Inox.Bridge.le_bag_set hve)
    exact Le.refl _
  case MultiplicityInBag a b =>
    simp only [Expr.MultiplicityInBag.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (inl_bag_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_bag_get' hO hve)
    exact Le.refl _
  case BagIntersection a b =>
    simp only [Expr.BagIntersection.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_le (ie (by omega) ha))
    le_step (inl_bag_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_bag_merge hO hve)
    exact Le.refl _
  case BagUnion a b =>
    simp only [Expr.BagUnion.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_le (ie (by omega) ha))
    le_step (inl_bag_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_bag_add_all hO hve)
    exact Le.refl _
  case BagDifference a b =>
    simp only [Expr.BagDifference.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_le (ie (by omega) ha))
    le_step (inl_bag_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_bag_merge hO hve)
    exact Le.refl _
  case IfExpr c a b =>
    simp only [Expr.IfExpr.sizeOf_spec] at hs
    obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ie (by omega) hc))
    split
    · exact ie (by omega) ha
    · exact ie (by omega) hb
  case MapUpdated a b c =>
    simp only [Expr.MapUpdated.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, c', hc, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (ie (by omega) hb)
    le_step (ie (by omega) hc)
    split
    · le_step (Inox.Bridge.le_map_put hve)
      exact Le.refl _
    · exact Le.refl _
  case IntegerLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case BooleanLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case StringLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case BVLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case ADTSelector a f =>
    simp only [Expr.ADTSelector.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    exact Le.refl _
  case UMinus a =>
    simp only [Expr.UMinus.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    exact Le.refl _
  case TupleSelect a i =>
    simp only [Expr.TupleSelect.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    exact Le.refl _
  case IsConstructor a c =>
    simp only [Expr.IsConstructor.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    exact Le.refl _
  case Not a =>
    simp only [Expr.Not.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ie (by omega) ha))
    exact Le.refl _
  case Implies a b =>
    simp only [Expr.Implies.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ie (by omega) ha))
    split
    · le_step (inl_bool_le (ie (by omega) hb))
      exact Le.refl _
    · exact Le.refl _
  case Assume a b =>
    simp only [Expr.Assume.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ie (by omega) ha))
    split
    · exact ie (by omega) hb
    · exact Le.refl _
  case SetAdd a b =>
    simp only [Expr.SetAdd.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (ie (by omega) hb)
    le_step (Inox.Bridge.le_set_insert hO hve)
    exact Le.refl _
  case ElementOfSet a b =>
    simp only [Expr.ElementOfSet.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_set_contains' hO hve)
    exact Le.refl _
  case SubsetOf a b =>
    simp only [Expr.SubsetOf.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_subset' hO hve)
    exact Le.refl _
  case SetUnion a b =>
    simp only [Expr.SetUnion.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_set_insert_all hO hve)
    exact Le.refl _
  case SetIntersection a b =>
    simp only [Expr.SetIntersection.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_set_filter hO hve)
    exact Le.refl _
  case SetDifference a b =>
    simp only [Expr.SetDifference.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_set_filter hO hve)
    exact Le.refl _
  case MapApply a b =>
    simp only [Expr.MapApply.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (ie (by omega) hb)
    split
    · exact Inox.Bridge.le_map_get' hO hve
    · exact Le.refl _
  case Equals a b =>
    simp only [Expr.Equals.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (ie (by omega) hb)
    le_step (hve _ _)
    exact Le.refl _
  all_goals
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Expr.Plus.sizeOf_spec, Expr.Minus.sizeOf_spec, Expr.Times.sizeOf_spec,
      Expr.Division.sizeOf_spec, Expr.Remainder.sizeOf_spec, Expr.Modulo.sizeOf_spec,
      Expr.LessThan.sizeOf_spec, Expr.GreaterThan.sizeOf_spec, Expr.LessEquals.sizeOf_spec,
      Expr.GreaterEquals.sizeOf_spec] at hs
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (ie (by omega) hb)
    exact Le.refl _

/-- As `lets_le`, the other way around. -/
theorem lets_ge {t1 t2 : List TypeBinding} {v1 : List Binding} {σ : List (Id × Id)} {e' : Expr} :
    ∀ {es es' : List Expr} {ys : List Id} {v2 : List Binding} {k : List Value → Result Value},
      es.length = es'.length →
      ys.length = es'.length → SameVars σ v1 v2 → (∀ y ∈ ys, y ∉ σ.map Prod.snd) →
      (∀ p ∈ es.zip es', ∀ v2, SameVars σ v1 v2 →
        Le (fevalA A G O P m (.Env t2 v2) p.2) (fevalA A G O P n (.Env t1 v1) p.1)) →
      (∀ vs, vs.length = ys.length →
        Le (fevalA A G O P m (.Env t2 (bindNames ys vs v2)) e') (k vs)) →
      Le (fevalA A G O P m (.Env t2 v2) (argLets ys es' e'))
        (match feval_listA A G O P n (.Env t1 v1) es with
        | .Ok vs => k vs | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
  | [], [], [], v2, _, _, _, _, _, _, hk => by
    simp only [feval_listA, argLets]
    exact hk [] rfl
  | [], [], _ :: _, _, _, _, hl, _, _, _, _ => by simp at hl
  | [], _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | e :: es, a :: es', y :: ys, v2, k, hl, hl', hS, hf, he, hk => by
    rw [feval_listA, argLets, fevalA]
    rcases he (e, a) (by simp) v2 hS with h | h
    · simp only at h; rw [h]; exact .inl rfl
    · simp only at h; rw [h]
      cases hv : fevalA A G O P m (.Env t2 v2) a with
      | Stuck => exact Le.refl _
      | OutOfFuel => exact Le.refl _
      | Ok v =>
        have := lets_ge (t1 := t1) (t2 := t2) (v1 := v1) (σ := σ) (e' := e') (k := fun vs => k (v :: vs))
          (es := es) (es' := es') (ys := ys) (v2 := .Binding y v :: v2) (by simpa using hl)
          (by simpa using hl') (hS.bind (hf y (by simp)) v)
          (fun z hz => hf z (List.mem_cons_of_mem _ hz))
          (fun p hp => he p (by simp [hp])) (fun vs hvs => hk (v :: vs) (by simp [hvs]))
        simp only [env_bind]
        cases hvs : feval_listA A G O P n (.Env t1 v1) es with
        | Ok vs => rw [hvs] at this; exact this
        | Stuck => rw [hvs] at this; exact this
        | OutOfFuel => rw [hvs] at this; exact this

theorem mem_zip_flip {α β : Type} {xs : List α} {ys : List β} {p : β × α} (h : p ∈ ys.zip xs) :
    (p.2, p.1) ∈ xs.zip ys := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zip] at he
  subst he
  exact List.mem_iff_getElem.mpr ⟨i, by
    rw [List.length_zip] at hi ⊢; omega, by simp⟩


set_option maxHeartbeats 4000000 in
/-- The expression of `inlE` evaluates as the one that it is of, with the fuel of the calls that it has
as bodies. -/
theorem inlE_ge (hO : O.Sound) {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} (hP : ∃ is eq ft, P = .Program fs cs ss is eq ft)
    {keep : Id → Bool} (hG : ∀ f, keep f = false → G.call f = none) :
    ∀ (d s : Nat) (e : Expr), sizeOf e < s → ∀ {τ : Option (List (Id × Ty))} {σ : List (Id × Id)}
      {e' : Expr}, inlE fs cs ss keep d τ σ e = some e' → ∀ {n m : Int}, 0 ≤ m → m + d ≤ n →
        ∀ {t1 t2 : List TypeBinding} {v1 v2 : List Binding}, TyRel O τ t1 t2 → SameVars σ v1 v2 →
        Le (fevalA A G O P m (.Env t2 v2) e') (fevalA A G O P n (.Env t1 v1) e) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
  intro s
  induction s with
  | zero => intro e h; omega
  | succ s ih =>
  intro e hs τ σ e' h n m hm0 hnm t1 t2 v1 v2 hT hS
  have hl : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs cs ss keep d τ σ es = some es' →
      ∀ p ∈ es.zip es', ∀ v2, SameVars σ v1 v2 →
        Le (fevalA A G O P m (.Env t2 v2) p.2) (fevalA A G O P n (.Env t1 v1) p.1) := by
    intro es es' hes hi p hp v2 hS
    have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).1
    exact ih p.1 (by omega) (inlL_zip hi p hp) hm0 hnm hT hS
  have hle : m ≤ n := by omega
  have ie : ∀ {a a' : Expr}, sizeOf a < s → inlE fs cs ss keep d τ σ a = some a' →
      Le (fevalA A G O P m (.Env t2 v2) a') (fevalA A G O P n (.Env t1 v1) a) :=
    fun ha hi => ih _ ha hi hm0 hnm hT hS
  have il : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs cs ss keep d τ σ es = some es' →
      Le (feval_listA A G O P m (.Env t2 v2) es') (feval_listA A G O P n (.Env t1 v1) es) :=
    fun hes hi => inl_list_le (inlL_length hi).symm fun p hp => hl hes hi _ (mem_zip_flip hp) v2 hS
  have iand : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs cs ss keep d τ σ es = some es' →
      Le (feval_andA A G O P m (.Env t2 v2) es') (feval_andA A G O P n (.Env t1 v1) es) :=
    fun hes hi => inl_and_le (inlL_length hi).symm fun p hp => hl hes hi _ (mem_zip_flip hp) v2 hS
  have ior : ∀ {es es' : List Expr}, sizeOf es < s → inlL fs cs ss keep d τ σ es = some es' →
      Le (feval_orA A G O P m (.Env t2 v2) es') (feval_orA A G O P n (.Env t1 v1) es) :=
    fun hes hi => inl_or_le (inlL_length hi).symm fun p hp => hl hes hi _ (mem_zip_flip hp) v2 hS
  have hve : ∀ a b, Inox.Bridge.VeLe O P m n a b := Inox.Bridge.value_eq_mono_all hO hle
  cases e <;> simp only [inlE, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
    Option.some.injEq, Option.ite_none_right_eq_some] at h

  case FunctionInvocation f tps es =>
    simp only [Expr.FunctionInvocation.sizeOf_spec] at hs
    split at h
    · cases h
    next es' hes =>
    have hlen := inlL_length hes
    have hz := hl (by omega) hes
    split at h
    · split at h
      · next ht =>
        cases h
        obtain rfl : tps = [] := by simpa using ht
        rw [fevalA, fevalA]
        le_step (il (by omega) hes)
        simp only [env_types]
        rw [Inox.Lowered.fcall_nil_tenv f t1, Inox.Lowered.fcall_nil_tenv f t2]
        exact fcall_mono_all hO hle _ _ _ _
      · split at h
        · next hτ =>
          cases h
          cases τ with
          | some => simp at hτ
          | none =>
            simp only [TyRel] at hT
            subst hT
            rw [fevalA, fevalA]
            le_step (il (by omega) hes)
            simp only [env_types]
            exact fcall_mono_all hO hle _ _ _ _
        · cases h
    · next hk =>
      split at h
      · next d f0 tparams ps pts rt body tps' hf htps =>
        split at h
        · next hps =>
          split at h
          · next ys hys =>
            obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hn, hfr, hyl⟩ := argNames_spec hys
            rw [fevalA]
            refine lets_ge hlen (hyl.trans hps) hS hfr hz ?_
            intro vs hvs
            have h0 : ¬ n ≤ 0 := by push_cast at hnm; omega
            obtain ⟨is, eq, ft, rfl⟩ := hP
            rw [fcallA, dite_eq_right_of_eq_false (eq_false h0)]
            simp only [hG f (by simpa using hk), hf, env_types]
            cases hbs : bind_all ps vs with
            | Ok bs =>
              exact ihd d (Nat.lt_succ_self d) _ body (Nat.lt_succ_self _) hb' hm0
                (by push_cast at hnm; omega) (tyRel_bind hO hT htps) (bindNames_params hn hyl.symm hbs)
            | Stuck =>
              exact absurd hbs (by
                obtain ⟨bs, h⟩ := bind_all_some (hvs.trans hyl).symm
                rw [h]; simp)
            | OutOfFuel =>
              exact absurd hbs (by
                obtain ⟨bs, h⟩ := bind_all_some (hvs.trans hyl).symm
                rw [h]; simp)
          · cases h
        · cases h
      · cases h

  case Variable x =>
    obtain ⟨y, hy, rfl⟩ := h
    rw [fevalA, fevalA]
    simp only [env_vars]
    rw [hS x y hy]
    exact Le.refl _
  case And es =>
    simp only [Expr.And.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    exact iand (by omega) hes
  case Or es =>
    simp only [Expr.Or.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    exact ior (by omega) hes
  case Tuple es =>
    simp only [Expr.Tuple.sizeOf_spec] at hs
    obtain ⟨es', hes, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (il (by omega) hes)
    exact Le.refl _
  case ADT c tps es =>
    simp only [Expr.ADT.sizeOf_spec] at hs
    obtain ⟨es', hes, tps', htps, hc, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (il (by omega) hes)
    rw [construct_inst hO hP hT htps hc]
    exact fconstruct_mono hO hle _ _ _ _
  case FiniteSet es base =>
    simp only [Expr.FiniteSet.sizeOf_spec] at hs
    obtain ⟨es', hes, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (il (by omega) hes)
    le_step (Inox.Bridge.le_set_insert_all hO hve)
    simp only [env_types]
    rw [inlTyAt_resolve hO hT hb]
    exact Le.refl _
  case FiniteMap ps dflt kt vt =>
    simp only [Expr.FiniteMap.sizeOf_spec] at hs
    obtain ⟨ps', hps, d', hd, kt', hkt, vt', hvt, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_map_entries_le hve _ (PairsLe.flip (inlP_pairs ie (by omega) hps)))
    le_step (ie (by omega) hd)
    simp only [env_types]
    rw [inlTyAt_resolve hO hT hkt, inlTyAt_resolve hO hT hvt]
    exact Le.refl _
  case FiniteBag ps base =>
    simp only [Expr.FiniteBag.sizeOf_spec] at hs
    obtain ⟨ps', hps, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_entries_le hve _ (PairsLe.flip (inlP_pairs ie (by omega) hps)))
    simp only [env_types]
    rw [inlTyAt_resolve hO hT hb]
    exact Le.refl _
  case BagAdd a b =>
    simp only [Expr.BagAdd.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_le (ie (by omega) ha))
    le_step (ie (by omega) hb)
    le_step (Inox.Bridge.le_bag_get' hO hve)
    le_step (Inox.Bridge.le_bag_set hve)
    exact Le.refl _
  case MultiplicityInBag a b =>
    simp only [Expr.MultiplicityInBag.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (inl_bag_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_bag_get' hO hve)
    exact Le.refl _
  case BagIntersection a b =>
    simp only [Expr.BagIntersection.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_le (ie (by omega) ha))
    le_step (inl_bag_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_bag_merge hO hve)
    exact Le.refl _
  case BagUnion a b =>
    simp only [Expr.BagUnion.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_le (ie (by omega) ha))
    le_step (inl_bag_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_bag_add_all hO hve)
    exact Le.refl _
  case BagDifference a b =>
    simp only [Expr.BagDifference.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bag_le (ie (by omega) ha))
    le_step (inl_bag_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_bag_merge hO hve)
    exact Le.refl _
  case IfExpr c a b =>
    simp only [Expr.IfExpr.sizeOf_spec] at hs
    obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ie (by omega) hc))
    split
    · exact ie (by omega) ha
    · exact ie (by omega) hb
  case MapUpdated a b c =>
    simp only [Expr.MapUpdated.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, c', hc, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (ie (by omega) hb)
    le_step (ie (by omega) hc)
    split
    · le_step (Inox.Bridge.le_map_put hve)
      exact Le.refl _
    · exact Le.refl _
  case IntegerLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case BooleanLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case StringLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case BVLiteral => subst h; rw [fevalA, fevalA]; exact Le.refl _
  case ADTSelector a f =>
    simp only [Expr.ADTSelector.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    exact Le.refl _
  case UMinus a =>
    simp only [Expr.UMinus.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    exact Le.refl _
  case TupleSelect a i =>
    simp only [Expr.TupleSelect.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    exact Le.refl _
  case IsConstructor a c =>
    simp only [Expr.IsConstructor.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    exact Le.refl _
  case Not a =>
    simp only [Expr.Not.sizeOf_spec] at hs
    obtain ⟨a', ha, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ie (by omega) ha))
    exact Le.refl _
  case Implies a b =>
    simp only [Expr.Implies.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ie (by omega) ha))
    split
    · le_step (inl_bool_le (ie (by omega) hb))
      exact Le.refl _
    · exact Le.refl _
  case Assume a b =>
    simp only [Expr.Assume.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_bool_le (ie (by omega) ha))
    split
    · exact ie (by omega) hb
    · exact Le.refl _
  case SetAdd a b =>
    simp only [Expr.SetAdd.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (ie (by omega) hb)
    le_step (Inox.Bridge.le_set_insert hO hve)
    exact Le.refl _
  case ElementOfSet a b =>
    simp only [Expr.ElementOfSet.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_set_contains' hO hve)
    exact Le.refl _
  case SubsetOf a b =>
    simp only [Expr.SubsetOf.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_subset' hO hve)
    exact Le.refl _
  case SetUnion a b =>
    simp only [Expr.SetUnion.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_set_insert_all hO hve)
    exact Le.refl _
  case SetIntersection a b =>
    simp only [Expr.SetIntersection.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_set_filter hO hve)
    exact Le.refl _
  case SetDifference a b =>
    simp only [Expr.SetDifference.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (inl_set_le (ie (by omega) ha))
    le_step (inl_set_le (ie (by omega) hb))
    le_step (Inox.Bridge.le_set_filter hO hve)
    exact Le.refl _
  case MapApply a b =>
    simp only [Expr.MapApply.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (ie (by omega) hb)
    split
    · exact Inox.Bridge.le_map_get' hO hve
    · exact Le.refl _
  case Equals a b =>
    simp only [Expr.Equals.sizeOf_spec] at hs
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (ie (by omega) hb)
    le_step (hve _ _)
    exact Le.refl _
  all_goals
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Expr.Plus.sizeOf_spec, Expr.Minus.sizeOf_spec, Expr.Times.sizeOf_spec,
      Expr.Division.sizeOf_spec, Expr.Remainder.sizeOf_spec, Expr.Modulo.sizeOf_spec,
      Expr.LessThan.sizeOf_spec, Expr.GreaterThan.sizeOf_spec, Expr.LessEquals.sizeOf_spec,
      Expr.GreaterEquals.sizeOf_spec] at hs
    rw [fevalA, fevalA]
    le_step (ie (by omega) ha)
    le_step (ie (by omega) hb)
    exact Le.refl _


/-- The body `b` of a function of the parameters `params`, in which the calls of functions of `fs` but
for those that `keep` accepts are their bodies (`inlE`), if it is one that `inlE` reads. -/
def inlBody (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (keep : Id → Bool)
    (params : List Id) (b : Expr) : Expr :=
  (inlE fs cs ss keep 20 none (params.map fun x => (x, x)) b).getD b

theorem lookup_diag {xs : List Id} {x y : Id} (h : (xs.map fun x => (x, x)).lookup x = some y) :
    y = x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.map_cons, List.lookup_cons] at h
    split at h
    · next hx => cases h; exact (eq_of_beq hx).symm
    · exact ih h

/-- Where `b1` stands for the body of a function, so does it with its calls inlined, with a graph that
answers no call of the functions that it inlines. -/
theorem inlBody_to (hO : O.Sound) {Gs : Graph} {S : LSig} {Θ : List (Id × Ty)}
    {params ps : List Id} {ks : List LK} {k : LK} {b b1 : Expr} {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} (hP : ∃ is eq ft, P = .Program fs cs ss is eq ft)
    (keep : Id → Bool) (hG : ∀ f, keep f = false → Gs.call f = none) (h : BodyTo Gs O P S Θ params ks k b b1) :
    BodyTo Gs O P S Θ params ks k b (inlBody fs cs ss keep ps b1) := by
  unfold inlBody
  cases hi : inlE fs cs ss keep 20 none (ps.map fun x => (x, x)) b1 with
  | none => exact h
  | some b2 =>
    intro A hA hl hK Cd hPr tys vs bs hv hb hT fuel
    obtain ⟨h1, h2⟩ := h A hA hl hK Cd hPr tys vs bs hv hb hT fuel
    have hle := inlE_le (A := A) hO hP hG 20 _ b1 (Nat.lt_succ_self _) hi (Int.le_refl fuel)
      (t1 := tys) (t2 := tys) (v1 := bs) (v2 := bs) rfl fun x y hxy => by rw [lookup_diag hxy]
    refine ⟨fun v hv => let ⟨v1, hv1, hs⟩ := h1 v hv; ⟨v1, hle.ok hv1, hs⟩,
      fun hp => ⟨fun hs => hle.stuck ((h2 hp).1 hs), fun h0 hf => ?_⟩⟩
    have hge := inlE_ge (A := A) hO hP hG 20 _ b1 (Nat.lt_succ_self _) hi h0
      (Int.le_refl (fuel + (20 : Nat))) (t1 := tys) (t2 := tys) (v1 := bs) (v2 := bs) rfl
      fun x y hxy => by rw [lookup_diag hxy]
    obtain ⟨m, hm, hr⟩ := ((h A hA hl hK Cd hPr tys vs bs hv hb hT (fuel + (20 : Nat))).2 hp).2
      (by omega) (by rw [hge.resolve_left hf]; exact hf)
    exact ⟨m, hm, hr⟩

/-- The function `f` of `fs` is the selection of a field of its one parameter, as the functions that
read the representations of the values of quotients are: next to quotients, the graph of the input
answers the calls of these (`Inox.Quotient.readGraph`), and `inlBody` keeps them. -/
def selFn (fs : List FunDef) (f : Id) : Bool :=
  match lookup_fun fs f with
  | .Ok (.FunDef _ _ [_] _ _ (.ADTSelector (.Variable _) _)) => true
  | _ => false

end Inox.Joined
