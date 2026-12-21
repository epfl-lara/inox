/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics
import Inox.MonoAll

/-!
# Types whose values are the same in two programs

The values of a type of integers, booleans, sorts, maps from integers to integers or booleans,
and refinements of these by predicates on integers and booleans are typed in a program by the
definitions of its sorts and the meaning of the predicates alone. Two programs that define these
sorts alike type their values alike (`has_type_same`), whatever else they define and whatever the
values of the variables.
-/

namespace Inox.Semantics

/-! The erasure of the refinements of types, which the type arguments of ADT values go through. -/

@[simp] theorem erase_all_nil : erase_all [] = [] := rfl
@[simp] theorem erase_all_cons (t : Ty) (ts : List Ty) :
    erase_all (t :: ts) = erase t :: erase_all ts := rfl
@[simp] theorem erase_int : erase .IntegerType = .IntegerType := rfl
@[simp] theorem erase_bool : erase .BooleanType = .BooleanType := rfl
@[simp] theorem erase_tparam (x : Id) : erase (.TypeParameter x) = .TypeParameter x := rfl
@[simp] theorem erase_refinement (x : Id) (u : Ty) (p : Expr) :
    erase (.RefinementType x u p) = erase u := rfl
@[simp] theorem erase_adt (s : Id) (ts : List Ty) :
    erase (.ADTType s ts) = .ADTType s (erase_all ts) := rfl
@[simp] theorem erase_params_nil : erase_params [] = [] := rfl
@[simp] theorem erase_params_cons (x : Id) (t : Ty) (ps : List Param) :
    erase_params (.Param x t :: ps) = erase t :: erase_params ps := rfl

theorem erase_all_append : ∀ (ts us : List Ty),
    erase_all (append_types ts us) = append_types (erase_all ts) (erase_all us)
  | [], _ => rfl
  | t :: ts, us => by
    show erase t :: erase_all (append_types ts us) = erase t :: _
    rw [erase_all_append ts us]

mutual
/-- Erasing the refinements of a type twice erases them once. -/
theorem erase_erase : ∀ t : Ty, erase (erase t) = erase t
  | .TupleType ts => by
    show Ty.TupleType (erase_all (erase_all ts)) = _; rw [erase_all_erase_all ts]; rfl
  | .SetType u => by show Ty.SetType (erase (erase u)) = _; rw [erase_erase u]; rfl
  | .BagType u => by show Ty.BagType (erase (erase u)) = _; rw [erase_erase u]; rfl
  | .MapType u w => by
    show Ty.MapType (erase (erase u)) (erase (erase w)) = _; rw [erase_erase u, erase_erase w]; rfl
  | .FunctionType ts u => by
    show Ty.FunctionType (erase_all (erase_all ts)) (erase (erase u)) = _
    rw [erase_all_erase_all ts, erase_erase u]; rfl
  | .ADTType s ts => by
    show Ty.ADTType s (erase_all (erase_all ts)) = _; rw [erase_all_erase_all ts]; rfl
  | .RefinementType _ u _ => by show erase (erase u) = erase u; exact erase_erase u
  | .PiType ps u => by
    show Ty.FunctionType (erase_all (erase_params ps)) (erase (erase u)) = _
    rw [erase_all_erase_params ps, erase_erase u]; rfl
  | .SigmaType ps u => by
    show Ty.TupleType (erase_all (append_types (erase_params ps) [erase u])) = _
    rw [erase_all_append, erase_all_erase_params ps]
    show Ty.TupleType (append_types (erase_params ps) [erase (erase u)]) = _
    rw [erase_erase u]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .TypeParameter _ => rfl
theorem erase_all_erase_all : ∀ ts : List Ty, erase_all (erase_all ts) = erase_all ts
  | [] => rfl
  | t :: ts => by
    show erase (erase t) :: erase_all (erase_all ts) = _
    rw [erase_erase t, erase_all_erase_all ts]; rfl
theorem erase_all_erase_params : ∀ ps : List Param, erase_all (erase_params ps) = erase_params ps
  | [] => rfl
  | .Param _ t :: ps => by
    show erase (erase t) :: erase_all (erase_params ps) = _
    rw [erase_erase t, erase_all_erase_params ps]; rfl
end
/-- The closures admitted at a type, under a well-founded typing, are those that type check
there. -/
theorem Oracle.TypingWF.admitted {O : Oracle} {P : Program} (hT : O.TypingWF P) (t : Ty)
    (ps : List Param) (b : Expr) (e : Env) :
    Inox.Semantics.admitted O P t (.ClosureV ps b e) = Inox.Semantics.admissible O P t (.ClosureV ps b e) := by
  simp [Inox.Semantics.admitted, hT.admits]


/-- The substitution of the check, of the types of type parameters, gives them the types that
`resolve` gives them. -/
theorem ctx_type_env_subst {O : Oracle} : ∀ (tys : List TypeBinding) (x : Id),
    ctx_type (env_subst O tys) x =
      (lookup_type tys x).map (fun b => match b with | .TypeBinding _ u uenv => O.resolve uenv u)
  | [], _ => rfl
  | .TypeBinding y u uenv :: tys, x => by
    by_cases h : x = y
    · subst h; simp [env_subst, ctx_type, lookup_type]
    · simp [env_subst, ctx_type, lookup_type, h, ctx_type_env_subst tys x]

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

mutual
/-- The substitution of the check erases to what `resolve` does. -/
theorem erase_subst_resolve : ∀ t : Ty,
    erase (subst_type (env_subst O tys) t) = erase (O.resolve tys t)
  | .TypeParameter x => by
    rw [hO.resolve]
    simp only [subst_type, ctx_type_env_subst]
    cases lookup_type tys x with
    | none => rfl
    | some b => cases b; rfl
  | .TupleType ts => by
    rw [hO.resolve]; simp only [subst_type, erase, erase_subst_resolve_all ts]
  | .SetType u => by rw [hO.resolve]; simp only [subst_type, erase, erase_subst_resolve u]
  | .BagType u => by rw [hO.resolve]; simp only [subst_type, erase, erase_subst_resolve u]
  | .MapType u w => by
    rw [hO.resolve]; simp only [subst_type, erase, erase_subst_resolve u, erase_subst_resolve w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [subst_type, erase, erase_subst_resolve_all ts, erase_subst_resolve u]
  | .ADTType _ ts => by
    rw [hO.resolve]; simp only [subst_type, erase, erase_subst_resolve_all ts]
  | .RefinementType _ u _ => by
    rw [hO.resolve]; simp only [subst_type, erase]; exact erase_subst_resolve u
  | .PiType ps u => by
    rw [hO.resolve]
    simp only [subst_type, erase, erase_subst_resolve_params ps, erase_subst_resolve u]
  | .SigmaType ps u => by
    rw [hO.resolve]
    simp only [subst_type, erase, erase_all_append, erase_subst_resolve_params ps, erase_all,
      erase_subst_resolve u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by
    rw [hO.resolve]; simp only [subst_type]
theorem erase_subst_resolve_all : ∀ ts : List Ty,
    erase_all (subst_types (env_subst O tys) ts) = erase_all (O.resolve_all tys ts)
  | [] => by rw [hO.resolve_all]; rfl
  | t :: ts => by
    rw [hO.resolve_all]
    simp only [subst_types, erase_all, erase_subst_resolve t, erase_subst_resolve_all ts]
theorem erase_subst_resolve_params : ∀ ps : List Param,
    erase_all (subst_params (env_subst O tys) ps) = erase_params (O.resolve_params tys ps)
  | [] => by rw [hO.resolve_params]; rfl
  | .Param _ t :: ps => by
    rw [hO.resolve_params]
    simp only [subst_params, erase_all, erase_params, erase_subst_resolve t,
      erase_subst_resolve_params ps]
end
end


end Inox.Semantics

namespace Inox.Typing

open Inox.Semantics

/-- The expressions that evaluate to no tuple, datatype, set, bag, map, closure or proposition:
literals, arithmetic, comparisons and connectives. -/
def scalarOut : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ | .Plus _ _ | .Minus _ _ | .Times _ _ | .LessThan _ _
  | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _ | .Not _ | .Implies _ _
  | .Equals _ _ => true
  | _ => false

/-- A value that is no tuple, datatype, set, bag, map, closure or proposition. -/
def ScalarV : Value → Prop
  | .TupleV _ | .ADTV _ _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .ClosureV _ _ _
  | .PropV _ _ => False
  | _ => True

/-- The equality of values, one of which is of `ScalarV`, is that of any program. -/
theorem value_eq_scalar {O : Oracle} (hO : O.Sound) {P P' : Program} {fuel : Int} {a b : Value}
    (h : ScalarV a ∨ ScalarV b) : O.value_eq P fuel a b = O.value_eq P' fuel a b := by
  rw [hO.value_eq, hO.value_eq]
  cases a <;> cases b <;> simp_all [ScalarV]

/-- The predicates on the variable `x` alone, of integers and booleans. -/
inductive PureExpr (x : Id) : Expr → Prop where
  | var : PureExpr x (.Variable x)
  | int (n : Int) : PureExpr x (.IntegerLiteral n)
  | bool (b : Bool) : PureExpr x (.BooleanLiteral b)
  | plus {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.Plus a b)
  | minus {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.Minus a b)
  | lt {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.LessThan a b)
  | gt {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.GreaterThan a b)
  | le {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.LessEquals a b)
  | ge {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.GreaterEquals a b)
  | not {a : Expr} : PureExpr x a → PureExpr x (.Not a)
  | times {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.Times a b)
  | implies {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.Implies a b)
  /-- an equality of which a side is of `scalarOut`, so that it compares no values of datatypes,
  which the equalities of programs may define -/
  | eq {a b : Expr} : PureExpr x a → PureExpr x b → scalarOut a = true ∨ scalarOut b = true →
      PureExpr x (.Equals a b)
  | assume {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.Assume a b)

variable {O : Oracle} {I : Id → Option Id}

/-- An expression of `scalarOut` evaluates to a value of `ScalarV`. -/
theorem eval_scalarOut {Q : Program} {env : Env} {fuel : Int} {e : Expr} (h : scalarOut e = true)
    {w : Value} (hw : eval O Q true fuel env e = .Ok w) : ScalarV w := by
  cases e <;> (simp [scalarOut] at h)
  all_goals
    simp only [eval, eval_bool] at hw
    revert hw
    repeat' split
    all_goals (try simp only [arith_plus, arith_minus, arith_times, real, bv])
    all_goals (repeat' split)
    all_goals first
      | (intro hw; injection hw with hw; subst hw; trivial)
      | (intro hw; cases hw)
     

/-- A predicate on `x` evaluates alike in any program, whatever the other variables. -/
theorem eval_pure (hO : O.Sound) {Q Q' : Program} {x : Id} {v : Value} {p : Expr}
    (h : PureExpr x p) (fuel : Int) (t t' : List TypeBinding) (vs vs' : List Binding) :
    eval O Q true fuel (.Env t (.Binding x v :: vs)) p =
      eval O Q' true fuel (.Env t' (.Binding x v :: vs')) p := by
  induction h with
  | var => simp [eval, env_vars, lookup_var]
  | int n => simp [eval]
  | bool b => simp [eval]
  | plus _ _ iha ihb => simp only [eval, iha, ihb]
  | minus _ _ iha ihb => simp only [eval, iha, ihb]
  | times _ _ iha ihb => simp only [eval, iha, ihb]
  | lt _ _ iha ihb => simp only [eval, iha, ihb]
  | gt _ _ iha ihb => simp only [eval, iha, ihb]
  | le _ _ iha ihb => simp only [eval, iha, ihb]
  | ge _ _ iha ihb => simp only [eval, iha, ihb]
  | not _ iha => simp only [eval, eval_bool, iha]
  | implies _ _ iha ihb => simp only [eval, eval_bool, iha, ihb]
  | assume _ _ iha ihb => simp only [eval, eval_bool, iha, ihb]
  | @eq a b _ _ hs iha ihb =>
    simp only [eval, ← iha, ← ihb]
    cases ha : eval O Q true fuel (.Env t (.Binding x v :: vs)) a with
    | Ok wa =>
      cases hb : eval O Q true fuel (.Env t (.Binding x v :: vs)) b with
      | Ok wb =>
        simp only
        rw [value_eq_scalar hO (P' := Q') (by
          rcases hs with hs | hs
          · exact .inl (eval_scalarOut hs ha)
          · exact .inr (eval_scalarOut hs hb))]
      | _ => rfl
    | _ => rfl

/-- A predicate on `x` that is not a suspended proposition evaluates to no suspended
proposition. -/
theorem eval_pure_np {Q : Program} {x : Id} {v : Value} {p : Expr} (h : PureExpr x p)
    (hv : ∀ t e, v ≠ .PropV t e) {fuel : Int} {t : List TypeBinding} {vs : List Binding}
    {w : Value} (hw : eval O Q true fuel (.Env t (.Binding x v :: vs)) p = .Ok w) :
    ∀ t e, w ≠ .PropV t e := by
  induction h generalizing w with
  | var => simp [eval, env_vars, lookup_var] at hw; subst hw; exact hv
  | not _ | implies _ _ | eq _ _ _ =>
    simp only [eval, eval_bool] at hw
    repeat' split at hw
    all_goals (cases hw)
    all_goals (intro _ _ h; cases h)
  | assume _ _ _ ihb =>
    simp only [eval, eval_bool] at hw
    repeat' split at hw
    all_goals (try cases hw)
    exact ihb hw
  | _ =>
    simp only [eval, arith_plus, arith_minus, arith_times] at hw
    repeat' split at hw
    all_goals (try cases hw)
    all_goals (try (simp only [real] at hw; repeat' split at hw) <;> cases hw)
    all_goals (intro _ _ h; cases h)

/-- A predicate on `x` asks no question as it evaluates. -/
theorem eval_with_pure {Q : Program} {x : Id} {p : Expr} (h : PureExpr x p) (qa : Question → Bool)
    (g : Bool) (fuel : Int) (env : Env) : eval_with O qa Q g fuel env p = eval O Q g fuel env p := by
  induction h <;>
    simp only [eval_with, eval, eval_bool_with, eval_bool, *]

/-- Sorts: their type parameters and their constructors, with their fields. -/
abbrev Sorts := Id → Option (List Id × List (Id × List Param))

def paramTy : Param → Ty
  | .Param _ t => t

/-- The types of primitive values other than integers and booleans, whose values are typed
alike in any program. -/
inductive PrimTy : Ty → Prop where
  | unit : PrimTy .UnitType
  | char : PrimTy .CharType
  | real : PrimTy .RealType
  | string : PrimTy .StringType
  | bv (s : Bool) (w : Int) : PrimTy (.BVType s w)
  | fp (e s : Int) : PrimTy (.FPType e s)
  | rm : PrimTy .RoundingModeType

/-- The types of integers, booleans, other primitive values and refinements of these. -/
inductive FlatTy : Ty → Prop where
  | int : FlatTy .IntegerType
  | bool : FlatTy .BooleanType
  | prim {t : Ty} (h : PrimTy t) : FlatTy t
  | refine {x : Id} {t : Ty} {p : Expr} (ht : FlatTy t) : FlatTy (.RefinementType x t p)

mutual
/-- The variables that a predicate mentions, for the shapes of the predicates that the checker
accepts. -/
def predVars : Expr → List Id
  | .Variable x => [x]
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Implies a b | .Equals a b | .Assume a b => predVars a ++ predVars b
  | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ => predVars a
  | .IfExpr c a b => predVars c ++ predVars a ++ predVars b
  | .FunctionInvocation _ _ es | .And es | .Or es => predVarsList es
  | _ => []
def predVarsList : List Expr → List Id
  | [] => []
  | e :: es => predVars e ++ predVarsList es
end

/-- The variables that bindings bind. -/
def bindIds : List Binding → List Id
  | [] => []
  | .Binding x _ :: bs => x :: bindIds bs

/-- The values that are no suspended propositions and whose constructors, through the fields
of constructors, satisfy `A`: those whose fields predicates may select alike in two programs
that define the constructors of `A` alike. -/
inductive Good (A : Id → Prop) : Value → Prop where
  | adt {c : Id} {tps : List Ty} {vs : List Value} (hc : A c) (h : ∀ w ∈ vs, Good A w) :
      Good A (.ADTV c tps vs)
  | other {v : Value} (ha : ∀ c tps vs, v ≠ .ADTV c tps vs) (hp : ∀ t e, v ≠ .PropV t e) :
      Good A v

theorem Good.np {A : Id → Prop} {v : Value} : Good A v → ∀ t e, v ≠ .PropV t e
  | .adt _ _ => fun _ _ h => by cases h
  | .other _ hp => hp

/-- The values of the bindings are of `Good A`. -/
def NPL (A : Id → Prop) (bs : List Binding) : Prop := ∀ y v, Binding.Binding y v ∈ bs → Good A v

/-- A type without its refinement at the top, if it has one. -/
def baseTy : Ty → Ty
  | .RefinementType _ t _ => t
  | t => t

/-- The predicate of the refinement at the top of a component of a dependent tuple is of `R`, on
the component and the components before it, `X`. -/
def SigPred (R : Id → Expr → Prop) (X : List Id) : Ty → Prop
  | .RefinementType y _ p => R y p ∧ ∀ z ∈ predVars p, z = y ∨ z ∈ X
  | _ => True

/-- The predicates at the top of the components of a dependent tuple `ps` and `u`, after the
components `X`. -/
def SigOk (R : Id → Expr → Prop) : List Id → List Param → Ty → Prop
  | X, [], u => SigPred R X u
  | X, .Param x t :: ps, u => SigPred R X t ∧ SigOk R (x :: X) ps u

/-- The types of integers, booleans, the other primitive values, the type parameters `B`, sorts of `D` with arguments of
these that satisfy `ok`, maps from integers to integers or booleans, and refinements of these
by predicates on integers and booleans. -/
inductive PureTy (D : Sorts) (ok : Ty → Prop) (R : Id → Expr → Prop) : List Id → Ty → Prop where
  | int (B : List Id) : PureTy D ok R B .IntegerType
  | bool (B : List Id) : PureTy D ok R B .BooleanType
  | prim (B : List Id) {t : Ty} (h : PrimTy t) : PureTy D ok R B t
  | tuple {B : List Id} {ts : List Ty} (ht : ∀ t ∈ ts, PureTy D ok R B t) :
      PureTy D ok R B (.TupleType ts)
  | set {B : List Id} {t : Ty} (ht : PureTy D ok R B t) (hf : FlatTy t) :
      PureTy D ok R B (.SetType t)
  | tparam {B : List Id} {a : Id} (h : a ∈ B) : PureTy D ok R B (.TypeParameter a)
  | adt {B : List Id} {s : Id} {args : List Ty} {tps : List Id}
      {ctors : List (Id × List Param)} (hs : D s = some (tps, ctors))
      (hl : args.length = tps.length) (ha : ∀ t ∈ args, PureTy D ok R B t)
      (hok : ∀ t ∈ args, ok t) : PureTy D ok R B (.ADTType s args)
  | refine {B : List Id} {x : Id} {t : Ty} {p : Expr} (ht : PureTy D ok R B t)
      (hp : R x p) (hc : ∀ z ∈ predVars p, z = x) : PureTy D ok R B (.RefinementType x t p)
  /-- Dependent tuples, whose components, but for the predicates at their tops, are of these
  types, and whose predicates may mention the components before them. -/
  | sigma {B : List Id} {ps : List Param} {u : Ty}
      (hps : ∀ p ∈ ps, PureTy D ok R B (baseTy (paramTy p))) (hu : PureTy D ok R B (baseTy u))
      (hs : SigOk R [] ps u) : PureTy D ok R B (.SigmaType ps u)
  | map {B : List Id} {k t : Ty} (hk : PureTy D ok R B k) (hkf : FlatTy k)
      (ht : PureTy D ok R B t) (hf : FlatTy t) : PureTy D ok R B (.MapType k t)

/-- The fields of the sorts are of these types, of their type parameters. -/
def SortsWF (D : Sorts) (ok : Ty → Prop) (R : Id → Expr → Prop) : Prop :=
  ∀ s tps ctors, D s = some (tps, ctors) → ∀ c ps, (c, ps) ∈ ctors → ∀ p ∈ ps,
    PureTy D ok R tps (paramTy p)

/-- The program defines the sorts as `D` does, with the invariants `I` and without equalities.
-/
def SortsIn (D : Sorts) (I : Id → Option Id) : Program → Prop
  | .Program _ cs ss _ _ _ => ∀ s tps ctors, D s = some (tps, ctors) →
      lookup_sort ss s = .Ok (.Sort s tps (I s) none) ∧
      (∀ c ps, (c, ps) ∈ ctors → lookup_ctor cs c = .Ok (.Constructor c s ps)) ∧
      (∀ c c' ps, lookup_ctor cs c = .Ok (.Constructor c' s ps) → (c, ps) ∈ ctors)

/-- The invariant of a sort of the program. -/
def sortInv : Program → Id → Option Id
  | .Program _ _ ss _ _ _, s =>
    match lookup_sort ss s with
    | .Ok (.Sort _ _ inv _) => inv
    | _ => none

theorem sortInv_of {D : Sorts} {I : Id → Option Id} {Q : Program} (hQ : SortsIn D I Q) {s : Id}
    {tps : List Id} {ctors : List (Id × List Param)} (hs : D s = some (tps, ctors)) :
    sortInv Q s = I s := by
  cases Q with
  | Program _ _ ss _ _ _ => simp [sortInv, (hQ s tps ctors hs).1]

/-- The constructors of the sorts of `D`. -/
def DCtor (D : Sorts) (c : Id) : Prop :=
  ∃ s tps ctors fs, D s = some (tps, ctors) ∧ (c, fs) ∈ ctors

/-- The type parameters `B` are bound alike in `tenv` and `tenv'`, to types of `PureTy`, up to
`n` bindings deep. -/
def Cond (D : Sorts) (ok : Ty → Prop) (R : Id → Expr → Prop) : Nat → List Id → List TypeBinding → List TypeBinding →
    Prop
  | 0, B, _, _ => B = []
  | n + 1, B, tenv, tenv' => ∀ a ∈ B, ∃ y u uenv uenv' B', lookup_type tenv a =
      some (.TypeBinding y u uenv) ∧ lookup_type tenv' a = some (.TypeBinding y u uenv') ∧
      PureTy D ok R B' u ∧ ok u ∧ Cond D ok R n B' uenv uenv'

theorem lookup_bind : ∀ (tps : List Id) (args : List Ty) (a : Id),
    a ∈ tps → args.length = tps.length →
      ∃ t ∈ args, ∀ tenv', lookup_type (bind_types tps args tenv') a =
        some (.TypeBinding a t tenv')
  | [], _, a, h, _ => by simp at h
  | b :: tps, [], a, _, hl => by simp at hl
  | b :: tps, t :: args, a, h, hl => by
    by_cases hab : a = b
    · subst hab
      exact ⟨t, by simp, fun tenv' => by simp [bind_types, lookup_type]⟩
    · have h' : a ∈ tps := by simpa [hab] using h
      obtain ⟨t', ht', e⟩ := lookup_bind tps args a h' (by simpa using hl)
      exact ⟨t', by simp [ht'], fun tenv' => by simp [bind_types, lookup_type, hab, e tenv']⟩

theorem cond_bind {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {n : Nat} {B tps : List Id} {args : List Ty}
    {tenv tenv' : List TypeBinding} (ha : ∀ t ∈ args, PureTy D ok R B t) (hok : ∀ t ∈ args, ok t)
    (hl : args.length = tps.length) (hC : Cond D ok R n B tenv tenv') :
    Cond D ok R (n + 1) tps (bind_types tps args tenv) (bind_types tps args tenv') := by
  intro a hab
  obtain ⟨t, ht, e⟩ := lookup_bind tps args a hab hl
  exact ⟨a, t, tenv, tenv', B, e tenv, e tenv', ha t ht, hok t ht, hC⟩

/-- Types of `PureTy` resolve alike where their type parameters are bound alike. -/
theorem resolve_same (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} :
    ∀ (n : Nat) {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding}, PureTy D ok R B T →
      Cond D ok R n B tenv tenv' → O.resolve tenv T = O.resolve tenv' T := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' hT
  induction hT generalizing tenv tenv' with
  | int => intro _; rw [hO.resolve, hO.resolve]
  | bool => intro _; rw [hO.resolve, hO.resolve]
  | prim h => intro _; cases h <;> rw [hO.resolve, hO.resolve]
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, _, hC'⟩ := hC a h
      rw [hO.resolve, hO.resolve]
      simp only []
      rw [h1, h2]
      exact ihn m (Nat.lt_succ_self m) hu hC'
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [Ty.ADTType.injEq, true_and]
    have : ∀ ts : List Ty, (∀ t ∈ ts, O.resolve tenv t = O.resolve tenv' t) →
        O.resolve_all tenv ts = O.resolve_all tenv' ts := by
      intro ts h
      induction ts with
      | nil => rw [hO.resolve_all, hO.resolve_all]
      | cons t ts ih =>
        rw [hO.resolve_all, hO.resolve_all (ts := t :: ts)]
        simp only [h t (by simp), ih (fun t' ht' => h t' (by simp [ht']))]
    exact this args (fun t ht => iha t ht hC)
  | refine _ _ _ ih =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [ih hC]
  | @sigma ps u hps hu hs ihps ihu =>
    intro hC
    have hb : ∀ t, O.resolve tenv (baseTy t) = O.resolve tenv' (baseTy t) →
        O.resolve tenv t = O.resolve tenv' t := by
      intro t h
      cases t <;> simp only [baseTy] at h <;>
        first | exact h | (rw [hO.resolve, hO.resolve (tenv := tenv')]; simp only [h])
    have hp : ∀ qs : List Param, (∀ p ∈ qs, p ∈ ps) →
        O.resolve_params tenv qs = O.resolve_params tenv' qs := by
      intro qs h
      induction qs with
      | nil => rw [hO.resolve_params, hO.resolve_params]
      | cons q qs ih =>
        cases q with
        | Param x t =>
        rw [hO.resolve_params, hO.resolve_params (ps := _ :: qs)]
        have h1 := hb t (by simpa [paramTy] using ihps (.Param x t) (h _ (by simp)) hC)
        simp only []
        rw [h1, ih (fun p hp => h p (by simp [hp]))]
    rw [hO.resolve, hO.resolve]
    simp only [hp ps (fun _ h => h), hb u (ihu hC)]
  | set _ _ ih =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [ih hC]
  | @tuple ts ht iht =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [Ty.TupleType.injEq]
    have : ∀ us : List Ty, (∀ t ∈ us, O.resolve tenv t = O.resolve tenv' t) →
        O.resolve_all tenv us = O.resolve_all tenv' us := by
      intro us h
      induction us with
      | nil => rw [hO.resolve_all, hO.resolve_all]
      | cons t us ih =>
        rw [hO.resolve_all, hO.resolve_all (ts := t :: us)]
        simp only [h t (by simp), ih (fun t' ht' => h t' (by simp [ht']))]
    exact this ts (fun t ht' => iht t ht' hC)
  | map _ _ _ _ ihk ih =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [ih hC, ihk hC]

theorem mem_of_lookup' {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: rest, c, v, h => by
    by_cases hcd : c = d
    · subst hcd
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp
    · have hb : (c == d) = false := by simpa using hcd
      have h' : rest.lookup c = some v := by simpa only [List.lookup, hb] using h
      exact List.mem_cons_of_mem _ (mem_of_lookup' h')

theorem lookup_of_mem' {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    (c, v) ∈ l → ∃ w, l.lookup c = some w
  | [], _, _, h => by simp at h
  | (d, w) :: rest, c, v, h => by
    by_cases hcd : c = d
    · subst hcd
      exact ⟨w, by simp [List.lookup]⟩
    · have h' : (c, v) ∈ rest := by
        rcases List.mem_cons.1 h with h | h
        · simp at h; exact absurd h.1 hcd
        · exact h
      obtain ⟨w', e⟩ := lookup_of_mem' h'
      have hb : (c == d) = false := by simpa using hcd
      exact ⟨w', by simp only [List.lookup, hb, e]⟩

open Classical in
/-- How a value of a sort of `D` is typed in a program that defines the sorts of `D`. -/
theorem has_type_adt (hO : O.Sound) {D : Sorts} {Q : Program} (hQ : SortsIn D I Q) {s : Id}
    {tps : List Id} {ctors : List (Id × List Param)} (hs : D s = some (tps, ctors))
    (tenv : List TypeBinding) (vars : List Binding) (c : Id) (vtps : List Ty)
    (vs : List Value) (args : List Ty)
    (hw : O.WF (.has_type Q (.Env tenv vars) (.ADTV c vtps vs) (.ADTType s args))) :
    O.has_type Q (.Env tenv vars) (.ADTV c vtps vs) (.ADTType s args) = true ↔
      ∃ fs, ctors.lookup c = some fs ∧ vtps = erase_all (O.resolve_all tenv args) ∧
        O.params_have_types Q (.Env (bind_types tps args tenv) []) vs fs = true ∧
        ∀ f, I s = some f → O.invariant_holds Q f args tenv (.ADTV c vtps vs) = true := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨hsort, hctor, hcompl⟩ := hQ s tps ctors hs
  rw [hO.has_type _ _ _ _ hw]
  cases hl : ctors.lookup c with
  | some fs =>
    have hc := hctor c fs (mem_of_lookup' hl)
    cases hI : I s with
    | none =>
      simp [hc, hsort, hI, env_types]
      intros; exact decide_eq_true_iff
    | some f =>
      simp [hc, hsort, hI, env_types]
      intros; exact decide_eq_true_iff
  | none =>
    cases hc : lookup_ctor cs c with
    | Ok k =>
      cases k with
      | Constructor c1 s2 fs =>
      by_cases hss : s = s2
      · subst hss
        obtain ⟨w, hw⟩ := lookup_of_mem' (hcompl c c1 fs hc)
        rw [hw] at hl
        cases hl
      · simp [hc, hsort, hss]
    | Stuck => simp [hc]
    | OutOfFuel => simp [hc]

/-- Lists of integers have distinct values in any program alike, at any fuel. -/
theorem distinct_ints (hO : O.Sound) {Q Q' : Program} {f f' : Int} :
    ∀ {ks : List Value}, (∀ k ∈ ks, ∃ n, k = .IntV n) →
      distinct_values O Q f ks = distinct_values O Q' f' ks
  | [], _ => by simp [distinct_values]
  | k :: ks, h => by
    have hc : ∀ (rest : List Value), (∀ k ∈ rest, ∃ n, k = .IntV n) → ∀ n,
        O.set_contains Q f rest (.IntV n) = O.set_contains Q' f' rest (.IntV n) := by
      intro rest hr n
      induction rest with
      | nil => rw [hO.set_contains, hO.set_contains]
      | cons x rest ih =>
        obtain ⟨m, rfl⟩ := hr x List.mem_cons_self
        rw [hO.set_contains, hO.set_contains (P := Q')]
        simp only [hO.value_eq, ih (fun k hk => hr k (List.mem_cons_of_mem _ hk))]
    obtain ⟨n, rfl⟩ := h k List.mem_cons_self
    have hks : ∀ k ∈ ks, ∃ n, k = .IntV n := fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [distinct_values]
    rw [hc ks hks n, distinct_ints hO hks]

/-- Lists of integers have distinct values or not, at any fuel. -/
theorem distinct_ints_ok (hO : O.Sound) {Q : Program} {f : Int} :
    ∀ {ks : List Value}, (∀ k ∈ ks, ∃ n, k = .IntV n) → ∃ b, distinct_values O Q f ks = .Ok b
  | [], _ => ⟨true, by simp [distinct_values]⟩
  | k :: ks, h => by
    have hc : ∀ (rest : List Value), (∀ k ∈ rest, ∃ n, k = .IntV n) → ∀ n,
        ∃ b, O.set_contains Q f rest (.IntV n) = .Ok b := by
      intro rest hr n
      induction rest with
      | nil => rw [hO.set_contains]; exact ⟨_, rfl⟩
      | cons x rest ih =>
        obtain ⟨m, rfl⟩ := hr x List.mem_cons_self
        obtain ⟨b, hb⟩ := ih (fun k hk => hr k (List.mem_cons_of_mem _ hk))
        rw [hO.set_contains]
        simp only [hO.value_eq, hb]
        split <;> simp
    obtain ⟨n, rfl⟩ := h k List.mem_cons_self
    have hks : ∀ k ∈ ks, ∃ n, k = .IntV n := fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨b, hb⟩ := hc ks hks n
    obtain ⟨b', hb'⟩ := distinct_ints_ok hO (Q := Q) (f := f) hks
    simp only [distinct_values, has_closure, Bool.false_eq_true, dite_false, hb, hb']
    cases b <;> simp

/-- Lists of values of `ScalarV` have distinct values alike in any program. -/
theorem distinct_scalars (hO : O.Sound) {Q Q' : Program} {f : Int} :
    ∀ {ks : List Value}, (∀ k ∈ ks, ScalarV k) →
      distinct_values O Q f ks = distinct_values O Q' f ks
  | [], _ => by simp [distinct_values]
  | k :: ks, h => by
    have hk := h k List.mem_cons_self
    have hc : ∀ (rest : List Value),
        O.set_contains Q f rest k = O.set_contains Q' f rest k := by
      intro rest
      induction rest with
      | nil => rw [hO.set_contains, hO.set_contains]
      | cons x rest ih =>
        rw [hO.set_contains, hO.set_contains (P := Q')]
        simp only [value_eq_scalar hO (P := Q) (P' := Q') (Or.inr hk), ih]
    have hks : ∀ k ∈ ks, ScalarV k := fun k hk => h k (List.mem_cons_of_mem _ hk)
    have hnc : has_closure k = false := by cases k <;> simp_all [ScalarV, has_closure]
    simp only [distinct_values, hnc, Bool.false_eq_true, dite_false]
    rw [hc ks, distinct_scalars hO hks]

theorem map_keys_int (hO : O.Sound) {Q : Program} {env : Env} {t : Ty} :
    ∀ {xs : List MapEntry}, O.WF (.map_has_type Q env xs .IntegerType t) →
      O.map_has_type Q env xs .IntegerType t = true → ∀ k ∈ map_keys xs, ∃ n, k = .IntV n
  | [], _, _ => by simp [map_keys]
  | .MapEntry k v :: xs, hwf, h => by
    have h0 := h
    rw [hO.map_has_type _ _ _ _ _ hwf] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hk, hv⟩, hr⟩ := h
    have hwr : O.WF (.map_has_type Q env xs .IntegerType t) := hO.wf_sub hwf _ (by
      rw [show O.rhsWith O.answer _ = O.answer _ from (hO.answer hwf).symm]
      simp [Oracle.rhsWith, Oracle.answer, flipAt, hk, hv, hr, h0])
    intro w hw
    simp only [map_keys, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hk
      cases w <;> simp [prim_has_type] at hk
      exact ⟨_, rfl⟩
    · exact map_keys_int hO hwr hr w hw

theorem Cond.symm {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} : ∀ {n : Nat} {B : List Id}
    {tenv tenv' : List TypeBinding}, Cond D ok R n B tenv tenv' → Cond D ok R n B tenv' tenv
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => fun a ha =>
    let ⟨y, u, uenv, uenv', B', h1, h2, hu, hok, hC⟩ := h a ha
    ⟨y, u, uenv', uenv, B', h2, h1, hu, hok, Cond.symm hC⟩

/-- A suspended proposition has no type of `PureTy`. -/
theorem has_type_prop_det {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program} (t : Expr)
    (e : Env) : ∀ (n : Nat) {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding}
      (vars : List Binding), PureTy D ok R B T → Cond D ok R n B tenv tenv' →
        O.Det (.has_type Q (.Env tenv vars) (.PropV t e) T) false := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' vars hT
  induction hT generalizing tenv tenv' vars with
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, _, hC'⟩ := hC a h
      exact Oracle.Det.tparam (env := .Env tenv vars) h1 (ihn m (Nat.lt_succ_self m) [] hu hC')
  | refine ht hp _ ih =>
    intro hC
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    rw [hqa _ _ (ih vars hC)]
    rfl
  | prim h => intro _; cases h <;> exact Oracle.Det.step fun qa _ => rfl
  | _ => intro _; exact Oracle.Det.step fun qa _ => rfl

theorem has_type_prop (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program} (t : Expr)
    (e : Env) (n : Nat) {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding}
    (vars : List Binding) (hT : PureTy D ok R B T) (hC : Cond D ok R n B tenv tenv') :
    O.has_type Q (.Env tenv vars) (.PropV t e) T = false ∧
      O.has_type Q (.Env tenv' vars) (.PropV t e) T = false :=
  ⟨hO.det (has_type_prop_det t e n vars hT hC), hO.det (has_type_prop_det t e n vars hT hC.symm)⟩


open Classical in
/-- A value that is not of `Good (DCtor D)` has no type of `PureTy`. -/
theorem has_type_bad_det {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ¬ Good (DCtor D) v → ∀ (n : Nat) {B : List Id}
      {T : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding), PureTy D ok R B T →
        Cond D ok R n B tenv tenv' → O.Det (.has_type Q (.Env tenv vars) v T) false := by
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv hg
  have hparams : ∀ (n : Nat) {B : List Id} {tenv tenv' : List TypeBinding} (vs : List Value)
      (fs : List Param) (vars : List Binding), (∀ w ∈ vs, sizeOf w < sz) →
      (∃ w ∈ vs, ¬ Good (DCtor D) w) → (∀ p ∈ fs, PureTy D ok R B (paramTy p)) →
      Cond D ok R n B tenv tenv' → O.Det (.params_have_types Q (.Env tenv vars) vs fs) false := by
    intro n B tenv tenv' vs
    induction vs with
    | nil => intro fs vars _ hb; obtain ⟨w, hw, _⟩ := hb; cases hw
    | cons w rest ih =>
      intro fs vars hsz hb hfs hC
      cases fs with
      | nil => exact Oracle.Det.step fun qa _ => rfl
      | cons p more =>
        cases p with
        | Param x t =>
        apply Oracle.Det.step; intro qa hqa
        simp only [Oracle.rhsWith, env_bind]
        by_cases hw : Good (DCtor D) w
        · have hr : ∃ w' ∈ rest, ¬ Good (DCtor D) w' := by
            obtain ⟨w', hw', hn⟩ := hb
            rcases List.mem_cons.1 hw' with rfl | hw'
            · exact absurd hw hn
            · exact ⟨w', hw', hn⟩
          rw [hqa _ _ (ih more _ (fun w h => hsz w (by simp [h])) hr
            (fun p hp => hfs p (by simp [hp])) hC)]
          simp
        · rw [hqa _ _ (ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) hw n vars
            (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC)]
          simp
  cases v with
  | PropV t e => intro n B T tenv tenv' vars hT hC; exact has_type_prop_det t e n vars hT hC
  | ADTV c vtps vs =>
    have hb : ¬ DCtor D c ∨ ∃ w ∈ vs, ¬ Good (DCtor D) w := by
      by_cases hc : DCtor D c
      · refine .inr (Classical.byContradiction fun h => ?_)
        exact hg (.adt hc fun w hw => Classical.byContradiction fun hn => h ⟨w, hw, hn⟩)
      · exact .inl hc
    have hsz : ∀ w ∈ vs, sizeOf w < sz := by
      intro w hw
      have := List.sizeOf_lt_of_mem hw
      simp only [Value.ADTV.sizeOf_spec] at hv
      omega
    intro n
    induction n using Nat.strongRecOn with
    | _ n ihn =>
    intro B T tenv tenv' vars hT
    induction hT generalizing tenv tenv' vars with
    | @tparam a h =>
      intro hC
      cases n with
      | zero => simp only [Cond] at hC; subst hC; simp at h
      | succ m =>
        obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, _, hC'⟩ := hC a h
        exact Oracle.Det.tparam (env := .Env tenv vars) h1 (ihn m (Nat.lt_succ_self m) [] hu hC')
    | refine ht hp _ ih =>
      intro hC
      apply Oracle.Det.step; intro qa hqa
      simp only [Oracle.rhsWith]
      rw [hqa _ _ (ih vars hC)]
      rfl
    | @adt s args tps ctors hs hl ha hok iha =>
      intro hC
      apply Oracle.Det.step; intro qa hqa
      simp only [Oracle.rhsWith]
      cases Q with
      | Program fns cs ss is eqs _ =>
      obtain ⟨hsort, hctor, hcompl⟩ := hQ s tps ctors hs
      cases hlk : ctors.lookup c with
      | some fs =>
        have hcm := mem_of_lookup' hlk
        have hc := hctor c fs hcm
        have hbad : ∃ w ∈ vs, ¬ Good (DCtor D) w :=
          hb.resolve_left fun h => h ⟨s, tps, ctors, fs, hs, hcm⟩
        have hd := hqa _ _ (hparams (n + 1) vs fs [] hsz hbad (hW s tps ctors hs c fs hcm)
          (cond_bind ha hok hl hC))
        simp [hc, hsort, env_types, hd]
      | none =>
        cases hlc : lookup_ctor cs c with
        | Ok k =>
          cases k with
          | Constructor c1 s2 fs =>
          by_cases hss : s = s2
          · subst hss
            obtain ⟨w, hw⟩ := lookup_of_mem' (hcompl c c1 fs hlc)
            rw [hw] at hlk
            cases hlk
          · simp [hsort, hss]
        | Stuck => simp
        | OutOfFuel => simp
    | prim h => intro _; cases h <;> exact Oracle.Det.step fun qa _ => rfl
    | _ => intro _; exact Oracle.Det.step fun qa _ => rfl
  | _ => exact absurd (.other (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)) hg

theorem has_type_bad {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hO : O.Sound) (hQ : SortsIn D I Q) (hW : SortsWF D ok R) {v : Value} (n : Nat) {B : List Id}
    {T : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding) (hT : PureTy D ok R B T)
    (hC : Cond D ok R n B tenv tenv') (h : O.has_type Q (.Env tenv vars) v T = true) :
    Good (DCtor D) v :=
  Classical.byContradiction fun hg => by
    have h0 : O.has_type Q (.Env tenv vars) v T = false :=
      hO.det (has_type_bad_det hQ hW _ v (Nat.le_refl _) hg n vars hT hC)
    rw [h0] at h
    cases h

/-- Values one of which is not of `Good (DCtor D)` have no types of fields of `PureTy`. -/
theorem params_bad_det {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (n : Nat) {B : List Id}
    {tenv tenv' : List TypeBinding} (hC : Cond D ok R n B tenv tenv') :
    ∀ (vs : List Value) (fs : List Param) (vars : List Binding),
      (∃ w ∈ vs, ¬ Good (DCtor D) w) → (∀ p ∈ fs, PureTy D ok R B (paramTy p)) →
        O.Det (.params_have_types Q (.Env tenv vars) vs fs) false
  | [], _, _, hb, _ => by obtain ⟨w, hw, _⟩ := hb; cases hw
  | _ :: _, [], _, _, _ => Oracle.Det.step fun qa _ => rfl
  | w :: rest, .Param x t :: more, vars, hb, hfs => by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith, env_bind]
    by_cases hw : Good (DCtor D) w
    · have hr : ∃ w' ∈ rest, ¬ Good (DCtor D) w' := by
        obtain ⟨w', hw', hn⟩ := hb
        rcases List.mem_cons.1 hw' with rfl | hw'
        · exact absurd hw hn
        · exact ⟨w', hw', hn⟩
      rw [hqa _ _ (params_bad_det hQ hW n hC rest more _ hr (fun p hp => hfs p (by simp [hp])))]
      simp
    · rw [hqa _ _ (has_type_bad_det hQ hW _ w (Nat.le_refl _) hw n vars
        (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC)]
      simp

/-- Values with types of fields of `PureTy` are of `Good (DCtor D)`. -/
theorem params_good {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hO : O.Sound) (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (n : Nat) {B : List Id}
    {tenv tenv' : List TypeBinding} (hC : Cond D ok R n B tenv tenv') {vs : List Value}
    {fs : List Param} {vars : List Binding} (hfs : ∀ p ∈ fs, PureTy D ok R B (paramTy p))
    (h : O.params_have_types Q (.Env tenv vars) vs fs = true) : ∀ w ∈ vs, Good (DCtor D) w :=
  fun w hw => Classical.byContradiction fun hg => by
    have h0 : O.params_have_types Q (.Env tenv vars) vs fs = false :=
      hO.det (params_bad_det hQ hW n hC vs fs vars ⟨w, hw, hg⟩ hfs)
    rw [h0] at h
    cases h

theorem params_good_det {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (n : Nat) {B : List Id}
    {tenv tenv' : List TypeBinding} (hC : Cond D ok R n B tenv tenv') {vs : List Value}
    {fs : List Param} {vars : List Binding} (hfs : ∀ p ∈ fs, PureTy D ok R B (paramTy p))
    (h : O.Det (.params_have_types Q (.Env tenv vars) vs fs) true) : ∀ w ∈ vs, Good (DCtor D) w :=
  fun w hw => Classical.byContradiction fun hg => by
    cases Oracle.Det.functional _ _ _ h (params_bad_det hQ hW n hC vs fs vars ⟨w, hw, hg⟩ hfs)

open Classical in
/-- The truth of a predicate on `x`, of a value that is not a suspended proposition, is
well-founded: its evaluation gives no proposition. -/
theorem holds_pure_wf (_hO : O.Sound) {Q : Program} {x : Id} {v : Value} {p : Expr}
    (hp : PureExpr x p) (hv : ∀ t e, v ≠ .PropV t e) (t : List TypeBinding)
    (vs : List Binding) : O.WF (.holds Q (.Env t (.Binding x v :: vs)) p) :=
  Oracle.WF.intro fun qa _ => by
    have key : ∀ (qa' : Question → Bool) (fuel : Int) (w : Value),
        (decide (eval O Q true fuel (.Env t (.Binding x v :: vs)) p = .Ok w) &&
          value_holds_with O qa' Q w) =
        (decide (eval O Q true fuel (.Env t (.Binding x v :: vs)) p = .Ok w) &&
          value_holds O Q w) := by
      intro qa' fuel w
      by_cases he : eval O Q true fuel (.Env t (.Binding x v :: vs)) p = .Ok w
      · have hnw := eval_pure_np hp hv he
        cases w <;> first | rfl | exact absurd rfl (hnw _ _)
      · simp [he]
    simp only [Oracle.rhsWith, eval_with_pure hp, key]

/-- The predicates of `R` on `x`, of values that are not suspended propositions, have a
well-founded truth in `Q`. -/
def PredWF (O : Oracle) (D : Sorts) (R : Id → Expr → Prop) (Q : Program) : Prop :=
  (∀ x p, R x p → ∀ v, Good (DCtor D) v → ∀ (pre : List Binding),
    (∀ z ∈ predVars p, z = x ∨ z ∈ bindIds pre) → NPL (DCtor D) pre →
    ∀ (t : List TypeBinding) (vs : List Binding),
      O.WF (.holds Q (.Env t (.Binding x v :: (pre ++ vs))) p)) ∧
  -- the invariants of the sorts of `D` have a well-founded truth on these values
  ∀ s tps ctors, D s = some (tps, ctors) → ∀ f, sortInv Q s = some f →
    ∀ args tenv v, Good (DCtor D) v → O.WF (.invariant_holds Q f args tenv v)

/-- The predicates of `R` on `x`, of values that are not suspended propositions, hold alike in
`Ps` and `P`, whatever the other variables. -/
def PredSame (O : Oracle) (D : Sorts) (R : Id → Expr → Prop) (Ps P : Program) : Prop :=
  (∀ x p, R x p → ∀ v, Good (DCtor D) v → ∀ (pre : List Binding),
    (∀ z ∈ predVars p, z = x ∨ z ∈ bindIds pre) → NPL (DCtor D) pre →
    ∀ (t t' : List TypeBinding) (vs vs' : List Binding),
      O.holds Ps (.Env t (.Binding x v :: (pre ++ vs))) p =
        O.holds P (.Env t' (.Binding x v :: (pre ++ vs'))) p) ∧
  -- the invariants of the sorts of `D` hold alike on these values
  ∀ s tps ctors, D s = some (tps, ctors) → ∀ f, sortInv Ps s = some f → sortInv P s = some f →
    ∀ args t t' v, Good (DCtor D) v →
      O.invariant_holds Ps f args t v = O.invariant_holds P f args t' v

/-- The predicates of `PureExpr` have a well-founded truth in any program. -/
theorem pureExpr_wf (hO : O.Sound) (D : Sorts) (Q : Program)
    (hI : ∀ s tps ctors, D s = some (tps, ctors) → sortInv Q s = none) : PredWF O D PureExpr Q :=
  ⟨fun _ _ hp _ hv pre _ _ t vs => holds_pure_wf hO hp hv.np t (pre ++ vs),
    fun s tps ctors hs f h => by rw [hI s tps ctors hs] at h; cases h⟩

/-- A suspended proposition has no type whose base is of `PureTy`. -/
theorem comp_prop_det {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (a : Expr) (e : Env) (n : Nat) {B : List Id} {tenv tenv' : List TypeBinding}
    (vars : List Binding) (hC : Cond D ok R n B tenv tenv') :
    ∀ {t : Ty}, PureTy D ok R B (baseTy t) →
      O.Det (.has_type Q (.Env tenv vars) (.PropV a e) t) false
  | .RefinementType y t0 q, hb => by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    rw [hqa _ _ (has_type_prop_det (T := t0) a e n vars (by simpa [baseTy] using hb) hC)]
    rfl
  | .IntegerType, hb | .BooleanType, hb | .UnitType, hb | .CharType, hb | .RealType, hb
  | .StringType, hb | .BVType _ _, hb | .FPType _ _, hb | .RoundingModeType, hb
  | .TypeParameter _, hb | .TupleType _, hb | .SetType _, hb | .BagType _, hb | .MapType _ _, hb
  | .FunctionType _ _, hb | .ADTType _ _, hb | .PropType, hb | .PiType _ _, hb
  | .SigmaType _ _, hb => has_type_prop_det a e n vars hb hC

/-- A value that is not of `Good (DCtor D)` has no type whose base is of `PureTy`. -/
theorem comp_bad_det {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) {v : Value} (hv : ¬ Good (DCtor D) v) (n : Nat)
    {B : List Id} {tenv tenv' : List TypeBinding} (vars : List Binding)
    (hC : Cond D ok R n B tenv tenv') :
    ∀ {t : Ty}, PureTy D ok R B (baseTy t) →
      O.Det (.has_type Q (.Env tenv vars) v t) false
  | .RefinementType y t0 q, hb => by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    rw [hqa _ _ (has_type_bad_det (T := t0) hQ hW _ v (Nat.le_refl _) hv n vars
      (by simpa [baseTy] using hb) hC)]
    rfl
  | .IntegerType, hb | .BooleanType, hb | .UnitType, hb | .CharType, hb | .RealType, hb
  | .StringType, hb | .BVType _ _, hb | .FPType _ _, hb | .RoundingModeType, hb
  | .TypeParameter _, hb | .TupleType _, hb | .SetType _, hb | .BagType _, hb | .MapType _ _, hb
  | .FunctionType _ _, hb | .ADTType _ _, hb | .PropType, hb | .PiType _ _, hb
  | .SigmaType _ _, hb => has_type_bad_det hQ hW _ v (Nat.le_refl _) hv n vars hb hC

/-- The typing of a component of a dependent tuple is well-founded where that of its base is. -/
theorem comp_wf {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R)
    (hR : PredWF O D R Q) (n : Nat) {B : List Id} {tenv tenv' : List TypeBinding}
    (hC : Cond D ok R n B tenv tenv') (pre vars : List Binding) (hN : NPL (DCtor D) pre) (w : Value)
    {t : Ty} (hb : PureTy D ok R B (baseTy t)) (hs : SigPred R (bindIds pre) t)
    (hw : O.WF (.has_type Q (.Env tenv (pre ++ vars)) w (baseTy t))) :
    O.WF (.has_type Q (.Env tenv (pre ++ vars)) w t) := by
  cases t with
  | RefinementType y t0 q =>
    obtain ⟨β, d⟩ := hw
    simp only [SigPred] at hs
    refine wf_refinement d fun hβ => hR.1 y q hs.1 w (Classical.byContradiction fun hg => ?_) pre
      hs.2 hN tenv vars
    subst hβ
    cases Oracle.Det.functional _ _ _ d
      (has_type_bad_det hQ hW _ w (Nat.le_refl _) hg n (pre ++ vars) (by simpa [baseTy] using hb) hC)
  | _ => exact hw

/-- The typing of the components of a dependent tuple is well-founded. -/
theorem sigma_wf_of {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) (n : Nat) {B : List Id} {tenv tenv' : List TypeBinding}
    (hC : Cond D ok R n B tenv tenv') (good : Value → Prop)
    (hw : ∀ w, good w → ∀ t, PureTy D ok R B (baseTy t) → ∀ vars,
      O.WF (.has_type Q (.Env tenv vars) w (baseTy t)))
    (vars : List Binding) (u : Ty) (hu : PureTy D ok R B (baseTy u)) :
    ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
      (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) → (∀ w ∈ ws, good w) →
      SigOk R (bindIds pre) qs u → NPL (DCtor D) pre →
        O.WF (.sigma_has_type Q (.Env tenv (pre ++ vars)) ws qs u)
  | [], [], _, _, _, _, _ => Oracle.WF.leaf fun _ _ => rfl
  | [], [w], pre, _, hg, hs, hN => by
    have w1 := comp_wf hQ hW hR n hC pre vars hN w hu hs (hw w (hg w (by simp)) u hu _)
    exact Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]
      exact w1.agree hqa Oracle.consistent_detAnswer
  | [], _ :: _ :: _, _, _, _, _, _ => Oracle.WF.leaf fun _ _ => rfl
  | .Param x t :: qs, [], _, _, _, _, _ => Oracle.WF.leaf fun _ _ => rfl
  | .Param x t :: qs, w :: ws, pre, hq, hg, hs, hN => by
    simp only [SigOk] at hs
    have hb : PureTy D ok R B (baseTy t) := by simpa [paramTy] using hq (.Param x t) (by simp)
    obtain ⟨β, d⟩ := comp_wf hQ hW hR n hC pre vars hN w hb hs.1 (hw w (hg w (by simp)) t hb _)
    refine Oracle.WF.intro fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [d.agree hqa, d.agree Oracle.consistent_detAnswer]
    cases β
    · rfl
    · have hnp : Good (DCtor D) w := Classical.byContradiction fun hg' => by
        cases Oracle.Det.functional _ _ _ d (comp_bad_det hQ hW hg' n (pre ++ vars) hC hb)
      have hN' : NPL (DCtor D) (.Binding x w :: pre) := by
        intro y v hm
        rcases List.mem_cons.1 hm with he | hm
        · cases he; exact hnp
        · exact hN y v hm
      have w2 := sigma_wf_of hQ hW hR n hC good hw vars u hu qs ws (.Binding x w :: pre)
        (fun p hp => hq p (by simp [hp])) (fun w h => hg w (by simp [h])) hs.2 hN'
      simp only [env_bind]
      exact w2.agree hqa Oracle.consistent_detAnswer

/-- The typing of the values of a type of `PureTy` is well-founded. -/
theorem pure_wf_k (_hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv tenv' : List TypeBinding} (vars : List Binding), PureTy D ok R B T →
        Cond D ok R n B tenv tenv' → O.WF (.has_type Q (.Env tenv vars) v T) := by
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' vars hT
  induction hT generalizing tenv tenv' vars with
  | int => intro _; wf_leaf
  | bool => intro _; wf_leaf
  | prim h => intro _; cases h <;> wf_leaf
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, _, hu, _, hC'⟩ := hC a h
      have w := ihn m (Nat.lt_succ_self m) (tenv := uenv) [] hu hC'
      obtain ⟨β, d⟩ := w
      exact ⟨β, Oracle.Det.tparam (env := .Env tenv vars) h1 d⟩
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC
    cases v
    case ADTV c vtps vs =>
      have hC2 := cond_bind (tenv := tenv) (tenv' := tenv') ha hok hl hC
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      have hfields : ∀ (fs : List Param) (vars0 : List Binding),
          (∀ p ∈ fs, PureTy D ok R tps (paramTy p)) →
          O.WF (.params_have_types Q (.Env (bind_types tps args tenv) vars0) vs fs) := by
        intro fs vars0 hfs
        clear hv ihn iha
        induction vs generalizing fs vars0 with
        | nil => cases fs <;> wf_leaf
        | cons w rest ih =>
          cases fs with
          | nil => wf_leaf
          | cons p fs =>
            cases p with
            | Param x t =>
            exact Oracle.WF.params_cons
              (ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) (n + 1) vars0
                (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC2)
              (ih (fun w hw => hsz w (by simp [hw])) fs (.Binding x w :: vars0)
                (fun p hp => hfs p (by simp [hp])))
      cases Q with
      | Program fns cs ss is eqs ft =>
      obtain ⟨hss, _, hcs'⟩ := hQ s tps ctors hs
      refine wf_adt fun c1 s2 fields s3 tparams inv eqf hc hs' hss2 _ => ?_
      rw [hss] at hs'
      cases hs'
      subst hss2
      have hfs' := fun p hp => hW s tps ctors hs c fields (hcs' c c1 fields hc) p hp
      obtain ⟨β, hβ⟩ := hfields fields [] hfs'
      refine ⟨β, hβ, fun hβt f hf => hR.2 s tps ctors hs f (by simp [sortInv, hss, hf]) args _ _
        (.adt ⟨s, tps, ctors, fields, hs, hcs' c c1 fields hc⟩ ?_)⟩
      subst hβt
      exact params_good_det hQ hW (n + 1) hC2 hfs' hβ
    all_goals wf_leaf
  | @tuple ts ht iht =>
    intro hC
    cases v
    case TupleV vs =>
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      have hall : ∀ (us : List Ty) (ws : List Value), (∀ t ∈ us, t ∈ ts) →
          (∀ w ∈ ws, sizeOf w < sz) → O.WF (.have_types Q (.Env tenv vars) ws us) := by
        intro us ws hus hws
        induction ws generalizing us with
        | nil => cases us <;> wf_leaf
        | cons w ws ih =>
          cases us with
          | nil => wf_leaf
          | cons u us =>
            exact Oracle.WF.have_types_cons
              (ihs (sizeOf w) (hws w (by simp)) w (Nat.le_refl _) n vars
                (ht u (hus u (by simp))) hC)
              (ih us (fun t h => hus t (by simp [h])) (fun w h => hws w (by simp [h])))
      have w := hall ts vs (fun _ h => h) hsz
      exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]
        exact w.agree hqa Oracle.consistent_detAnswer
    all_goals wf_leaf
  | @set t ht hf ih =>
    intro hC
    cases v
    case SetV base xs =>
      have hsz : ∀ w ∈ xs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv
        omega
      have hm : ∀ ys : List Value, (∀ w ∈ ys, sizeOf w < sz) →
          O.WF (.all_have_type Q (.Env tenv vars) ys t) := by
        intro ys hys
        induction ys with
        | nil => wf_leaf
        | cons w ys ihy =>
          have ww := ihs (sizeOf w) (hys w (by simp)) w (Nat.le_refl _) n vars ht hC
          have wr := ihy (fun w hw => hys w (by simp [hw]))
          wf_of [ww, wr]
      have wm := hm xs hsz
      wf_of [wm]
    all_goals wf_leaf
  | @refine x t p ht hp hc ih =>
    intro hC
    obtain ⟨β, d⟩ := ih vars hC
    refine wf_refinement d fun hβ => hR.1 _ _ hp _ (Classical.byContradiction fun hg => ?_) []
      (fun z hz => .inl (hc z hz)) (fun _ _ h => by cases h) tenv vars
    subst hβ
    cases Oracle.Det.functional _ _ _ d (has_type_bad_det hQ hW _ v (Nat.le_refl _) hg n vars ht hC)
  | @map kt0 t hk hkf ht hf ihk ih =>
    intro hC
    cases v
    case MapV kt vt xs d =>
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < sz ∧ sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      have wd := ihs (sizeOf d) hsz.1 d (Nat.le_refl _) n vars ht hC
      have hm : ∀ ys : List MapEntry, (∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < sz ∧ sizeOf w < sz) →
          O.WF (.map_has_type Q (.Env tenv vars) ys kt0 t) := by
        intro ys hys
        induction ys with
        | nil => wf_leaf
        | cons e ys ihy =>
          cases e with
          | MapEntry k w =>
          have wk := ihs (sizeOf k) (hys k w (by simp)).1 k (Nat.le_refl _) n vars hk hC
          have ww := ihs (sizeOf w) (hys k w (by simp)).2 w (Nat.le_refl _) n vars ht hC
          have wr := ihy (fun k w hw => hys k w (by simp [hw]))
          wf_of [wk, ww, wr]
      have wm := hm xs hsz.2
      wf_of [wd, wm]
    all_goals wf_leaf
  | @sigma ps u hps hu hs ihps ihu =>
    intro hC
    cases v
    case TupleV vs =>
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      have w := sigma_wf_of hQ hW hR n hC (fun w => sizeOf w < sz)
        (fun w hw t hb vars => ihs (sizeOf w) hw w (Nat.le_refl _) n vars hb hC) vars u hu ps vs
        [] hps hsz hs (fun _ _ h => by cases h)
      exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]
        exact w.agree hqa Oracle.consistent_detAnswer
    all_goals wf_leaf

/-- The typing of the values of a type of `PureTy` is well-founded. -/
theorem pure_wf (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) {n : Nat} {B : List Id}
    {T : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding) (hT : PureTy D ok R B T)
    (hC : Cond D ok R n B tenv tenv') (v : Value) : O.WF (.has_type Q (.Env tenv vars) v T) :=
  pure_wf_k hO hQ hW hR _ v (Nat.le_refl _) n vars hT hC

/-- The values of a type of `FlatTy` are of `ScalarV`. -/
theorem flat_scalar (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    {Q : Program} (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) {n : Nat}
    {B : List Id} {tenv tenv' : List TypeBinding} (vars : List Binding)
    (hC : Cond D ok R n B tenv tenv') {t : Ty} (hf : FlatTy t) :
    PureTy D ok R B t → ∀ v, O.has_type Q (.Env tenv vars) v t = true → ScalarV v := by
  induction hf with
  | int =>
    intro _ v h
    rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
    cases v <;> simp_all [ScalarV, prim_has_type]
  | bool =>
    intro _ v h
    rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
    cases v <;> simp_all [ScalarV, prim_has_type]
  | prim hp =>
    intro _ v h
    cases hp <;> (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h) <;>
      (cases v <;> simp_all [ScalarV, prim_has_type])
  | refine _ ih =>
    intro ht v h
    cases ht with
    | refine ht hp hc =>
      rw [hO.has_type _ _ _ _ (pure_wf hO hQ hW hR vars (.refine ht hp hc) hC v)] at h
      simp only [Bool.and_eq_true] at h
      exact ih ht v h.1
    | prim h => cases h

/-- The typing of values of parameters of types of `PureTy` is well-founded. -/
theorem params_pure_wf (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) {n : Nat} {B : List Id}
    {tenv tenv' : List TypeBinding} (hC : Cond D ok R n B tenv tenv') :
    ∀ (vs : List Value) (fs : List Param) (vars : List Binding),
      (∀ p ∈ fs, PureTy D ok R B (paramTy p)) →
        O.WF (.params_have_types Q (.Env tenv vars) vs fs) := by
  intro vs
  induction vs with
  | nil => intro fs vars _; cases fs <;> wf_leaf
  | cons w rest ih =>
    intro fs vars hfs
    cases fs with
    | nil => wf_leaf
    | cons p fs =>
      cases p with
      | Param x t =>
      exact Oracle.WF.params_cons
        (pure_wf hO hQ hW hR vars (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC w)
        (ih fs (.Binding x w :: vars) (fun p hp => hfs p (by simp [hp])))

/-- The typing of the entries of maps from integers to values of a type of `PureTy` is
well-founded. -/
theorem map_pure_wf (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}
    (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) {n : Nat} {B : List Id} {kt t : Ty}
    {tenv tenv' : List TypeBinding} (vars : List Binding) (hk : PureTy D ok R B kt)
    (ht : PureTy D ok R B t) (hC : Cond D ok R n B tenv tenv') (xs : List MapEntry) :
    O.WF (.map_has_type Q (.Env tenv vars) xs kt t) := by
  induction xs with
  | nil => wf_leaf
  | cons e ys ihy =>
    cases e with
    | MapEntry k w =>
    have wk := pure_wf hO hQ hW hR vars hk hC k
    have ww := pure_wf hO hQ hW hR vars ht hC w
    wf_of [wk, ww, ihy]

/-- The typing of values of a list of types of `PureTy` is well-founded. -/
theorem have_types_pure_wf (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    {Q : Program} (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) {n : Nat}
    {B : List Id} {tenv tenv' : List TypeBinding} (vars : List Binding)
    (hC : Cond D ok R n B tenv tenv') :
    ∀ (us : List Ty) (ws : List Value), (∀ t ∈ us, PureTy D ok R B t) →
      O.WF (.have_types Q (.Env tenv vars) ws us) := by
  intro us ws hus
  induction ws generalizing us with
  | nil => cases us <;> wf_leaf
  | cons w ws ih =>
    cases us with
    | nil => wf_leaf
    | cons u us =>
      exact Oracle.WF.have_types_cons (pure_wf hO hQ hW hR vars (hus u (by simp)) hC w)
        (ih us (fun t h => hus t (by simp [h])))

/-- The typing of the elements of sets of values of a type of `PureTy` is well-founded. -/
theorem all_pure_wf (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    {Q : Program} (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) {n : Nat}
    {B : List Id} {t : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding)
    (ht : PureTy D ok R B t) (hC : Cond D ok R n B tenv tenv') (xs : List Value) :
    O.WF (.all_have_type Q (.Env tenv vars) xs t) := by
  induction xs with
  | nil => wf_leaf
  | cons w ys ihy =>
    have ww := pure_wf hO hQ hW hR vars ht hC w
    wf_of [ww, ihy]

/-- The elements of a set of values of a type of `FlatTy` are of `ScalarV`. -/
theorem all_scalar (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    {Q : Program} (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) {n : Nat}
    {B : List Id} {t : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding)
    (ht : PureTy D ok R B t) (hf : FlatTy t) (hC : Cond D ok R n B tenv tenv') :
    ∀ (xs : List Value), O.all_have_type Q (.Env tenv vars) xs t = true → ∀ x ∈ xs, ScalarV x
  | [], _ => by simp
  | x :: xs, h => by
    rw [hO.all_have_type _ _ _ _ (all_pure_wf hO hQ hW hR vars ht hC _)] at h
    simp only [Bool.and_eq_true] at h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact flat_scalar hO hQ hW hR vars hC hf ht y h.1
    · exact all_scalar hO hQ hW hR vars ht hf hC xs h.2 y hy

/-- The keys of a map from values of a type of `FlatTy` are of `ScalarV`. -/
theorem map_keys_scalar (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    {Q : Program} (hQ : SortsIn D I Q) (hW : SortsWF D ok R) (hR : PredWF O D R Q) {n : Nat}
    {B : List Id} {kt t : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding)
    (hk : PureTy D ok R B kt) (hkf : FlatTy kt) (ht : PureTy D ok R B t)
    (hC : Cond D ok R n B tenv tenv') :
    ∀ (xs : List MapEntry), O.map_has_type Q (.Env tenv vars) xs kt t = true →
      ∀ x ∈ map_keys xs, ScalarV x
  | [], _ => by simp [map_keys]
  | .MapEntry k w :: xs, h => by
    rw [hO.map_has_type _ _ _ _ _ (map_pure_wf hO hQ hW hR vars hk ht hC _)] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hkk, _⟩, hr⟩ := h
    intro y hy
    simp only [map_keys, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact flat_scalar hO hQ hW hR vars hC hkf hk y hkk
    · exact map_keys_scalar hO hQ hW hR vars hk hkf ht hC xs hr y hy

macro "pty" : tactic => `(tactic| first | assumption | exact Cond.symm ‹_› | exact PureTy.int _ | exact PureTy.bool _ | exact PureTy.tparam ‹_› | exact PureTy.adt ‹_› ‹_› ‹_› ‹_› | exact PureTy.map ‹_› ‹_› ‹_› ‹_› | exact PureTy.refine ‹_› ‹_› ‹_› | exact PureTy.sigma ‹_› ‹_› ‹_› | exact PureTy.tuple ‹_› | exact PureTy.set ‹_› ‹_›)

macro "pcond" : tactic => `(tactic| first | assumption | exact Cond.symm ‹_›)

/-- Discharges the well-foundedness of a question of the typing of `PureTy` types. -/
macro "pwf" : tactic => `(tactic| first | wf_leaf | assumption | exact pure_wf ‹_› ‹_› ‹_› ‹_› _ (by pty) (by pcond) _ | exact params_pure_wf ‹_› ‹_› ‹_› ‹_› (by pcond) _ _ _ ‹_› | exact map_pure_wf ‹_› ‹_› ‹_› ‹_› _ (by pty) (by pty) (by pcond) _ | exact holds_pure_wf ‹_› ‹_› ‹_› _ _ | exact ‹PredWF _ _ _ _›.1 _ _ ‹_› _ ‹_› _ ‹_› ‹_› _ _ | exact all_pure_wf ‹_› ‹_› ‹_› ‹_› _ (by pty) (by pcond) _)

/-- Values of types of `PureTy` are typed alike in two programs that define the sorts alike,
where the type parameters are bound alike, whatever the values of the variables. -/
theorem has_type_same (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Ps P : Program}
    (hS : SortsIn D I Ps) (hP : SortsIn D I P) (hW : SortsWF D ok R) (hRs : PredWF O D R Ps)
    (hRp : PredWF O D R P) (hR : PredSame O D R Ps P) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv tenv' : List TypeBinding} (vars vars' : List Binding), PureTy D ok R B T →
        Cond D ok R n B tenv tenv' →
          O.has_type Ps (.Env tenv vars) v T = O.has_type P (.Env tenv' vars') v T := by
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' vars vars' hT
  induction hT generalizing tenv tenv' vars vars' with
  | int => intro _; (rw [hO.has_type, hO.has_type] <;> pwf)
  | bool => intro _; (rw [hO.has_type, hO.has_type] <;> pwf)
  | prim h => intro _; cases h <;> (rw [hO.has_type, hO.has_type] <;> pwf)
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, _, hC'⟩ := hC a h
      rw [hO.has_type _ _ _ _ (pure_wf hO hS hW hRs _ (.tparam h) hC _),
        hO.has_type _ _ _ _ (pure_wf hO hP hW hRp _ (.tparam h) hC.symm _)]
      simp only [env_types]
      rw [h1, h2]
      exact ihn m (Nat.lt_succ_self m) [] [] hu hC'
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC
    cases v
    case ADTV c vtps vs =>
      have hres : O.resolve_all tenv args = O.resolve_all tenv' args := by
        have : ∀ ts : List Ty, (∀ t ∈ ts, PureTy D ok R B t) →
            O.resolve_all tenv ts = O.resolve_all tenv' ts := by
          intro ts h
          induction ts with
          | nil => rw [hO.resolve_all, hO.resolve_all]
          | cons t ts ih =>
            rw [hO.resolve_all, hO.resolve_all (ts := t :: ts)]
            simp only [resolve_same hO n (h t (by simp)) hC,
              ih (fun t' ht' => h t' (by simp [ht']))]
        exact this args ha
      have hC2 := cond_bind (tenv := tenv) (tenv' := tenv') ha hok hl hC
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      have hfields : ∀ fs, ctors.lookup c = some fs →
          O.params_have_types Ps (.Env (bind_types tps args tenv) []) vs fs =
            O.params_have_types P (.Env (bind_types tps args tenv') []) vs fs := by
        intro fs hlc
        have hfs : ∀ p ∈ fs, PureTy D ok R tps (paramTy p) :=
          hW s tps ctors hs c fs (mem_of_lookup' hlc)
        generalize ([] : List Binding) = vars0
        clear hlc hv ihn iha
        induction vs generalizing fs vars0 with
        | nil =>
          cases fs <;> (rw [hO.params_have_types, hO.params_have_types] <;> pwf)
        | cons w rest ih =>
          cases fs with
          | nil => (rw [hO.params_have_types, hO.params_have_types] <;> pwf)
          | cons p fs =>
            cases p with
            | Param x t =>
            (rw [hO.params_have_types, hO.params_have_types] <;> try pwf)
            simp only [env_bind]
            rw [ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) (n + 1) vars0 vars0
                (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC2,
              ih (fun w hw => hsz w (by simp [hw])) fs (fun p hp => hfs p (by simp [hp]))]
      rw [Bool.eq_iff_iff, has_type_adt hO hS hs _ _ _ _ _ _ (by pwf), has_type_adt hO hP hs _ _ _ _ _ _ (by pwf)]
      have hinv : ∀ fs, ctors.lookup c = some fs → ∀ f, I s = some f →
          (∀ w ∈ vs, Good (DCtor D) w) →
          O.invariant_holds Ps f args tenv (.ADTV c vtps vs) =
            O.invariant_holds P f args tenv' (.ADTV c vtps vs) := by
        intro fs h1 f hf hg
        exact hR.2 s tps ctors hs f ((sortInv_of hS hs).trans hf) ((sortInv_of hP hs).trans hf)
          args tenv tenv' _ (.adt ⟨s, tps, ctors, fs, hs, mem_of_lookup' h1⟩ hg)
      constructor
      · rintro ⟨fs, h1, h2, h3, h4⟩
        have hg := params_good hO hS hW (n + 1) hC2 (hW s tps ctors hs c fs (mem_of_lookup' h1)) h3
        exact ⟨fs, h1, hres ▸ h2, (hfields fs h1) ▸ h3,
          fun f hf => (hinv fs h1 f hf hg) ▸ h4 f hf⟩
      · rintro ⟨fs, h1, h2, h3, h4⟩
        have hg := params_good hO hP hW (n + 1) hC2.symm
          (hW s tps ctors hs c fs (mem_of_lookup' h1)) h3
        exact ⟨fs, h1, hres ▸ h2, (hfields fs h1) ▸ h3,
          fun f hf => (hinv fs h1 f hf hg) ▸ h4 f hf⟩
    all_goals (rw [hO.has_type, hO.has_type] <;> pwf)
  | @map kt0 t hk hkf ht hf ihk ih =>
    intro hC
    cases v
    case MapV kt vt xs d =>
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < sz ∧ sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      have hd := ihs (sizeOf d) hsz.1 d (Nat.le_refl _) n vars vars' ht hC
      have hm : ∀ ys : List MapEntry, (∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < sz ∧ sizeOf w < sz) →
          O.map_has_type Ps (.Env tenv vars) ys kt0 t =
            O.map_has_type P (.Env tenv' vars') ys kt0 t := by
        intro ys hys
        induction ys with
        | nil => (rw [hO.map_has_type, hO.map_has_type] <;> pwf)
        | cons e ys ihy =>
          cases e with
          | MapEntry k w =>
          (rw [hO.map_has_type, hO.map_has_type (P := P)] <;> try pwf)
          simp only [ihs (sizeOf k) (hys k w (by simp)).1 k (Nat.le_refl _) n vars vars' hk hC,
            ihs (sizeOf w) (hys k w (by simp)).2 w (Nat.le_refl _) n vars vars' ht hC,
            ihy (fun k w hw => hys k w (by simp [hw]))]
      (rw [hO.has_type, hO.has_type (P := P)] <;> try pwf)
      have e1 : O.resolve (env_types (.Env tenv vars)) kt0 =
          O.resolve (env_types (.Env tenv' vars')) kt0 := resolve_same hO n hk hC
      have e2 : O.resolve (env_types (.Env tenv vars)) t =
          O.resolve (env_types (.Env tenv' vars')) t := resolve_same hO n ht hC
      simp only [hd, hm xs hsz.2]
      rw [e1, e2]
      cases hmt : O.map_has_type P (.Env tenv' vars') xs kt0 t
      · simp
      · have hs := map_keys_scalar hO hP hW hRp vars' hk hkf ht hC.symm xs hmt
        have hd' : ∀ f, distinct_values O Ps f (map_keys xs) = distinct_values O P f (map_keys xs) :=
          fun f => distinct_scalars hO hs
        classical
        have he : (∃ f, decide (distinct_values O Ps f (map_keys xs) = .Ok true) = true) ↔
            (∃ f, decide (distinct_values O P f (map_keys xs) = .Ok true) = true) := by
          simp only [hd']
        simp only [Bool.true_and, decide_eq_decide.mpr he]
    all_goals (rw [hO.has_type, hO.has_type] <;> pwf)
  | @tuple ts ht iht =>
    intro hC
    cases v
    case TupleV vs =>
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      have hall : ∀ (us : List Ty) (ws : List Value), (∀ t ∈ us, t ∈ ts) →
          (∀ w ∈ ws, sizeOf w < sz) →
            O.have_types Ps (.Env tenv vars) ws us = O.have_types P (.Env tenv' vars') ws us := by
        intro us ws hus hws
        clear iht
        induction ws generalizing us with
        | nil =>
          cases us <;> (rw [hO.have_types, hO.have_types] <;> wf_leaf)
        | cons w ws ih =>
          cases us with
          | nil => (rw [hO.have_types, hO.have_types] <;> wf_leaf)
          | cons u us =>
            have hu : PureTy D ok R B u := ht u (hus u (by simp))
            rw [hO.have_types _ _ _ _ (have_types_pure_wf hO hS hW hRs vars hC _ _
                (fun t h => ht t (hus t h))),
              hO.have_types _ _ _ _ (have_types_pure_wf hO hP hW hRp vars' hC.symm _ _
                (fun t h => ht t (hus t h)))]
            simp only []
            rw [ihs (sizeOf w) (hws w (by simp)) w (Nat.le_refl _) n vars vars' hu hC,
              ih us (fun t h => hus t (by simp [h])) (fun w h => hws w (by simp [h]))]
      rw [hO.has_type _ _ _ _ (by pwf), hO.has_type _ _ _ _ (by pwf)]
      simp only []
      exact hall ts vs (fun _ h => h) hsz
    all_goals (rw [hO.has_type, hO.has_type] <;> pwf)
  | @set t ht hf ih =>
    intro hC
    cases v
    case SetV base xs =>
      have hsz : ∀ w ∈ xs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv
        omega
      have hm : ∀ ys : List Value, (∀ w ∈ ys, sizeOf w < sz) →
          O.all_have_type Ps (.Env tenv vars) ys t = O.all_have_type P (.Env tenv' vars') ys t := by
        intro ys hys
        induction ys with
        | nil => (rw [hO.all_have_type, hO.all_have_type] <;> pwf)
        | cons w ys ihy =>
          rw [hO.all_have_type _ _ _ _ (by pwf), hO.all_have_type (P := P) _ _ _ (by pwf)]
          simp only [ihs (sizeOf w) (hys w (by simp)) w (Nat.le_refl _) n vars vars' ht hC,
            ihy (fun w hw => hys w (by simp [hw]))]
      rw [hO.has_type _ _ _ _ (by pwf), hO.has_type (P := P) _ _ _ (by pwf)]
      have e2 : O.resolve (env_types (.Env tenv vars)) t =
          O.resolve (env_types (.Env tenv' vars')) t := resolve_same hO n ht hC
      simp only [hm xs hsz]
      rw [e2]
      cases hmt : O.all_have_type P (.Env tenv' vars') xs t
      · simp
      · have hs := all_scalar hO hP hW hRp vars' ht hf hC.symm xs hmt
        have hd : ∀ f, distinct_values O Ps f xs = distinct_values O P f xs :=
          fun f => distinct_scalars hO hs
        classical
        have he : (∃ f, decide (distinct_values O Ps f xs = .Ok true) = true) ↔
            (∃ f, decide (distinct_values O P f xs = .Ok true) = true) := by
          simp only [hd]
        simp only [Bool.true_and, decide_eq_decide.mpr he]
    all_goals (rw [hO.has_type, hO.has_type] <;> pwf)
  | @sigma ps u hps hu hs ihps ihu =>
    intro hC
    cases v
    case TupleV vs =>
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      have comp : ∀ (pre : List Binding) (w : Value) (t : Ty), sizeOf w < sz →
          PureTy D ok R B (baseTy t) → SigPred R (bindIds pre) t → NPL (DCtor D) pre →
            O.has_type Ps (.Env tenv (pre ++ vars)) w t =
              O.has_type P (.Env tenv' (pre ++ vars')) w t := by
        intro pre w t hw hb hsp hN
        have hbase := ihs (sizeOf w) hw w (Nat.le_refl _) n (pre ++ vars) (pre ++ vars') hb hC
        cases t with
        | RefinementType y t0 q =>
          have w1 := comp_wf hS hW hRs n hC pre vars hN w hb hsp (pure_wf hO hS hW hRs _ hb hC w)
          have w2 := comp_wf hP hW hRp n hC.symm pre vars' hN w hb hsp
            (pure_wf hO hP hW hRp _ hb hC.symm w)
          simp only [SigPred] at hsp
          simp only [baseTy] at hb hbase
          rw [hO.has_type _ _ _ _ w1, hO.has_type _ _ _ _ w2]
          simp only [hbase, env_bind]
          cases hvt : O.has_type P (.Env tenv' (pre ++ vars')) w t0
          · simp
          have hnp : Good (DCtor D) w := has_type_bad hO hP hW n (pre ++ vars') hb hC.symm hvt
          have h := hR.1 y q hsp.1 w hnp pre hsp.2 hN tenv tenv' vars vars'
          simp only [h]
        | _ => exact hbase
      have wS : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) → SigOk R (bindIds pre) qs u → NPL (DCtor D) pre →
            O.WF (.sigma_has_type Ps (.Env tenv (pre ++ vars)) ws qs u) :=
        fun qs ws pre hq hsg hN => sigma_wf_of hS hW hRs n hC (fun _ => True)
          (fun w _ t hb vars => pure_wf hO hS hW hRs vars hb hC w) vars u hu qs ws pre hq
          (fun _ _ => trivial) hsg hN
      have wP : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) → SigOk R (bindIds pre) qs u → NPL (DCtor D) pre →
            O.WF (.sigma_has_type P (.Env tenv' (pre ++ vars')) ws qs u) :=
        fun qs ws pre hq hsg hN => sigma_wf_of hP hW hRp n hC.symm (fun _ => True)
          (fun w _ t hb vars => pure_wf hO hP hW hRp vars hb hC.symm w) vars' u hu qs ws pre hq
          (fun _ _ => trivial) hsg hN
      have sig : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) → (∀ w ∈ ws, sizeOf w < sz) →
            SigOk R (bindIds pre) qs u → NPL (DCtor D) pre →
              O.sigma_has_type Ps (.Env tenv (pre ++ vars)) ws qs u =
                O.sigma_has_type P (.Env tenv' (pre ++ vars')) ws qs u := by
        intro qs
        induction qs with
        | nil =>
          intro ws pre hq hw hsg hN
          rw [hO.sigma_has_type _ _ _ _ _ (wS [] ws pre hq hsg hN),
            hO.sigma_has_type _ _ _ _ _ (wP [] ws pre hq hsg hN)]
          match ws, hw with
          | [], _ => rfl
          | [w], hw => exact comp pre w u (hw w (by simp)) hu hsg hN
          | _ :: _ :: _, _ => rfl
        | cons q qs ih =>
          intro ws pre hq hw hsg hN
          rw [hO.sigma_has_type _ _ _ _ _ (wS (q :: qs) ws pre hq hsg hN),
            hO.sigma_has_type _ _ _ _ _ (wP (q :: qs) ws pre hq hsg hN)]
          cases q with
          | Param x t =>
          cases ws with
          | nil => rfl
          | cons w ws =>
            simp only [SigOk] at hsg
            have hb : PureTy D ok R B (baseTy t) := by
              simpa [paramTy] using hq (.Param x t) (by simp)
            have e1 := comp pre w t (hw w (by simp)) hb hsg.1 hN
            simp only []
            rw [e1]
            cases hvt : O.has_type P (.Env tenv' (pre ++ vars')) w t
            · simp
            · have hnp : Good (DCtor D) w := Classical.byContradiction fun hg => by
                have h0 : O.has_type P (.Env tenv' (pre ++ vars')) w t = false :=
                  hO.det (comp_bad_det hP hW hg n (pre ++ vars') hC.symm hb)
                rw [h0] at hvt
                cases hvt
              have hN' : NPL (DCtor D) (.Binding x w :: pre) := by
                intro y v hm
                rcases List.mem_cons.1 hm with he | hm
                · cases he; exact hnp
                · exact hN y v hm
              have e2 := ih ws (.Binding x w :: pre) (fun p hp => hq p (by simp [hp]))
                (fun w h => hw w (by simp [h])) hsg.2 hN'
              simp only [List.cons_append] at e2
              simp only [env_bind, e2]
      rw [hO.has_type _ _ _ _ (by pwf), hO.has_type _ _ _ _ (by pwf)]
      simp only []
      have := sig ps vs [] hps hsz hs (fun _ _ h => by cases h)
      simpa using this
    all_goals (rw [hO.has_type, hO.has_type] <;> pwf)
  | @refine x t p ht hp hc ih =>
    intro hC
    (rw [hO.has_type, hO.has_type] <;> try pwf)
    simp only [ih vars vars' hC, env_bind]
    cases hvt : O.has_type P (.Env tenv' vars') v t
    · simp
    have hnp : Good (DCtor D) v := has_type_bad hO hP hW n vars' ht hC.symm hvt
    have h := hR.1 x p hp v hnp [] (fun z hz => .inl (hc z hz)) (fun _ _ h => by cases h) tenv tenv'
      vars vars'
    simp only [List.nil_append] at h
    simp only [h]

/-- The predicates of `PureExpr` hold alike in any two programs. -/
theorem pureExpr_same (hO : O.Sound) (D : Sorts) (Ps P : Program)
    (hI : ∀ s tps ctors, D s = some (tps, ctors) → sortInv Ps s = none) :
    PredSame O D PureExpr Ps P := by
  refine ⟨?_, fun s tps ctors hs f h => by rw [hI s tps ctors hs] at h; cases h⟩
  intro x p hp v hg pre _ _ tenv tenv' vars vars'
  have hnp := hg.np
  have e := fun fuel => eval_pure (O := O) (Q := Ps) (Q' := P) (v := v) hO hp fuel tenv tenv'
    (pre ++ vars) (pre ++ vars')
  rw [Bool.eq_iff_iff, hO.holds _ _ _ (holds_pure_wf hO hp hnp _ _),
    hO.holds _ _ _ (holds_pure_wf hO hp hnp _ _)]
  simp only [decide_eq_true_eq]
  refine exists_congr fun fuel => exists_congr fun w => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [e fuel]
  refine and_congr_right fun hw => ?_
  have := eval_pure_np hp hnp hw
  cases w <;> simp_all [value_holds]

/-! The termination that `TotalFunctions` puts in the types of functions. -/

/-- Values that aren't as many as the types don't have them. -/
theorem have_types_len_det {P : Program} {env : Env} :
    ∀ (vs : List Value) (Ts : List Ty), vs.length ≠ Ts.length →
      O.Det (.have_types P env vs Ts) false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Oracle.Det.step fun _ _ => rfl
  | _ :: _, [], _ => Oracle.Det.step fun _ _ => rfl
  | _ :: vs, _ :: Ts, h => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [hqa _ _ (have_types_len_det vs Ts (by simpa using h))]
    simp

theorem params_have_types_len_det {P : Program} :
    ∀ {env : Env} (vs : List Value) (ps : List Param), vs.length ≠ ps.length →
      O.Det (.params_have_types P env vs ps) false
  | _, [], [], h => absurd rfl h
  | _, [], _ :: _, _ => Oracle.Det.step fun _ _ => rfl
  | _, _ :: _, [], _ => Oracle.Det.step fun _ _ => rfl
  | _, _ :: vs, .Param _ _ :: ps, h => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [hqa _ _ (params_have_types_len_det vs ps (by simpa using h))]
    simp

theorem have_types_length (hO : O.Sound) {P : Program} {env : Env} (vs : List Value)
    (Ts : List Ty) (h : O.have_types P env vs Ts = true) : vs.length = Ts.length :=
  Classical.byContradiction fun hl => by
    rw [show O.have_types P env vs Ts = false from hO.det (have_types_len_det vs Ts hl)] at h
    cases h

theorem params_have_types_length (hO : O.Sound) {P : Program} {env : Env} (vs : List Value)
    (ps : List Param) (h : O.params_have_types P env vs ps = true) : vs.length = ps.length :=
  Classical.byContradiction fun hl => by
    rw [show O.params_have_types P env vs ps = false from
      hO.det (params_have_types_len_det vs ps hl)] at h
    cases h

theorem bind_all_of_length : ∀ (ids : List Id) (vs : List Value), vs.length = ids.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | x :: ids, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_of_length ids vs (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hbs]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem param_ids_length' : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length' ps]

/-- A closure whose body has a value in every environment, with some fuel, has a value on every
list of arguments as long as its parameters. -/
theorem apply_ok_of_body {P : Program} {ps : List Param} {body : Expr} {cenv : Env}
    (hb : ∀ (qa : Question → Bool) env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval_with O qa P true fuel env' body = .Ok r)
    (qa : Question → Bool) {vs : List Value} (hlen : vs.length = ps.length) :
    ∃ fuel r, apply_with O qa P true fuel (.ClosureV ps body cenv) vs = .Ok r := by
  obtain ⟨bs, hbs⟩ := bind_all_of_length (param_ids ps) vs (by rw [param_ids_length']; exact hlen)
  obtain ⟨tys, vars⟩ := cenv
  obtain ⟨fuel, hf, r, hr⟩ := hb qa (.Env tys (append_env bs vars))
  refine ⟨fuel + 1, r, ?_⟩
  have h1 : ¬ fuel + 1 ≤ 0 := by omega
  simp only [apply_with, h1, dite_false, hbs, Int.add_sub_cancel]
  exact hr

/-- Such a closure is of the termination of any type of functions with as many parameters. -/
theorem function_terminates_of_body_det {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {Ts : List Ty} (hlen : ps.length = Ts.length)
    (hb : ∀ (qa : Question → Bool) env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval_with O qa P true fuel env' body = .Ok r) :
    O.Det (.function_terminates P env (.ClosureV ps body cenv) Ts) true := by
  apply Oracle.Det.step; intro qa hqa
  simp only [Oracle.rhsWith]
  split
  · rfl
  · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    intro vs
    by_cases hl : vs.length = Ts.length
    · obtain ⟨fuel, r, h⟩ := apply_ok_of_body hb qa (vs := vs) (by rw [hl, hlen])
      exact .inr ⟨fuel, r, by simpa using h⟩
    · exact .inl (hqa _ _ (have_types_len_det vs Ts hl))

theorem function_terminates_of_body (hO : O.Sound) {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {Ts : List Ty} (hlen : ps.length = Ts.length)
    (hb : ∀ (qa : Question → Bool) env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval_with O qa P true fuel env' body = .Ok r) :
    O.function_terminates P env (.ClosureV ps body cenv) Ts = true :=
  hO.det (function_terminates_of_body_det hlen hb)

/-- Such a closure is of the termination of any dependent type of functions with as many
parameters. -/
theorem pi_terminates_of_body_det {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {qs : List Param} (hlen : ps.length = qs.length)
    (hb : ∀ (qa : Question → Bool) env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval_with O qa P true fuel env' body = .Ok r) :
    O.Det (.pi_terminates P env (.ClosureV ps body cenv) qs) true := by
  apply Oracle.Det.step; intro qa hqa
  simp only [Oracle.rhsWith]
  split
  · rfl
  · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    intro vs
    by_cases hl : vs.length = qs.length
    · obtain ⟨fuel, r, h⟩ := apply_ok_of_body hb qa (vs := vs) (by rw [hl, hlen])
      exact .inr ⟨fuel, r, by simpa using h⟩
    · exact .inl (hqa _ _ (params_have_types_len_det vs qs hl))

theorem pi_terminates_of_body (hO : O.Sound) {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {qs : List Param} (hlen : ps.length = qs.length)
    (hb : ∀ (qa : Question → Bool) env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval_with O qa P true fuel env' body = .Ok r) :
    O.pi_terminates P env (.ClosureV ps body cenv) qs = true :=
  hO.det (pi_terminates_of_body_det hlen hb)

/-- Whether the function types of a program are partial (`PartialFunctions`), so that a function
type has values whatever its result type. -/
def PartialFns : Program → Prop
  | .Program _ _ _ _ _ ft => ft = .PartialFunctions

theorem function_terminates_of_partial_det {P : Program} (hP : PartialFns P)
    {env : Env} {f : Value} {Ts : List Ty} : O.Det (.function_terminates P env f Ts) true := by
  obtain ⟨_, _, _, _, _, ft⟩ := P
  cases hP
  exact Oracle.Det.step fun _ _ => rfl

theorem function_terminates_of_partial (hO : O.Sound) {P : Program} (hP : PartialFns P)
    {env : Env} {f : Value} {Ts : List Ty} : O.function_terminates P env f Ts = true :=
  hO.det (function_terminates_of_partial_det hP)

theorem function_terminates_congr (hO : O.Sound) {P : Program} {env1 env2 : Env} {f : Value}
    {Ts : List Ty} (hw1 : O.WF (.function_terminates P env1 f Ts))
    (hw2 : O.WF (.function_terminates P env2 f Ts))
    (h : ∀ vs, O.have_types P env1 vs Ts = O.have_types P env2 vs Ts) :
    O.function_terminates P env1 f Ts = O.function_terminates P env2 f Ts := by
  rw [hO.function_terminates _ _ _ _ hw1, hO.function_terminates _ _ _ _ hw2]
  obtain ⟨_, _, _, _, _, _ | _⟩ := P
  · rfl
  · exact decide_eq_decide.mpr (forall_congr' fun vs => by rw [h vs])

theorem pi_terminates_congr (hO : O.Sound) {P : Program} {env1 env2 : Env} {f : Value}
    {ps : List Param} (hw1 : O.WF (.pi_terminates P env1 f ps))
    (hw2 : O.WF (.pi_terminates P env2 f ps))
    (h : ∀ vs, O.params_have_types P env1 vs ps = O.params_have_types P env2 vs ps) :
    O.pi_terminates P env1 f ps = O.pi_terminates P env2 f ps := by
  rw [hO.pi_terminates _ _ _ _ hw1, hO.pi_terminates _ _ _ _ hw2]
  obtain ⟨_, _, _, _, _, _ | _⟩ := P
  · rfl
  · exact decide_eq_decide.mpr (forall_congr' fun vs => by rw [h vs])


end Inox.Typing
