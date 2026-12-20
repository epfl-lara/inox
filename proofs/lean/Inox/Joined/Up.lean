/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Names
import Inox.Lowered.TypingOf

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

/-- `p` with `s` in place of the variable `y`. -/
def substVar (y : Id) (s : Expr) : Expr → Expr
  | .Variable z => if z = y then s else .Variable z
  | .Plus a b => .Plus (substVar y s a) (substVar y s b)
  | .Minus a b => .Minus (substVar y s a) (substVar y s b)
  | .LessThan a b => .LessThan (substVar y s a) (substVar y s b)
  | .GreaterThan a b => .GreaterThan (substVar y s a) (substVar y s b)
  | .LessEquals a b => .LessEquals (substVar y s a) (substVar y s b)
  | .GreaterEquals a b => .GreaterEquals (substVar y s a) (substVar y s b)
  | .Not a => .Not (substVar y s a)
  | .Times a b => .Times (substVar y s a) (substVar y s b)
  | .Implies a b => .Implies (substVar y s a) (substVar y s b)
  | .Assume a b => .Assume (substVar y s a) (substVar y s b)
  | .Equals a b => .Equals (substVar y s a) (substVar y s b)
  | e => e

/-- The variable `y0` of the predicate `c` on `y0` renamed `y`: it evaluates, where `y` is `v`, as
`c` does where `y0` is. -/
theorem eval_substVar_var {O : Oracle} {Q : Program} {fuel : Int} {y0 y : Id} {v : Value}
    {c : Expr} (h : Inox.Typing.PureExpr y0 c) (t t' : List TypeBinding) (vs vs' : List Binding) :
    eval O Q true fuel (.Env t (.Binding y v :: vs)) (substVar y0 (.Variable y) c) =
      eval O Q true fuel (.Env t' (.Binding y0 v :: vs')) c := by
  induction h with
  | var => simp [substVar, eval, env_vars, lookup_var]
  | int n => simp [substVar, eval]
  | bool b => simp [substVar, eval]
  | plus _ _ iha ihb => simp only [substVar, eval, iha, ihb]
  | minus _ _ iha ihb => simp only [substVar, eval, iha, ihb]
  | lt _ _ iha ihb => simp only [substVar, eval, iha, ihb]
  | gt _ _ iha ihb => simp only [substVar, eval, iha, ihb]
  | le _ _ iha ihb => simp only [substVar, eval, iha, ihb]
  | ge _ _ iha ihb => simp only [substVar, eval, iha, ihb]
  | not _ iha => simp only [substVar, eval, eval_bool, iha]
  | times _ _ iha ihb => simp only [substVar, eval, iha, ihb]
  | implies _ _ iha ihb => simp only [substVar, eval, eval_bool, iha, ihb]
  | assume _ _ iha ihb => simp only [substVar, eval, eval_bool, iha, ihb]
  | eq _ _ _ iha ihb => simp only [substVar, eval, iha, ihb]

theorem scalarOut_substVar_var {y0 y : Id} : ∀ (a : Expr),
    Inox.Typing.scalarOut (substVar y0 (.Variable y) a) = Inox.Typing.scalarOut a := by
  intro a
  cases a <;> simp only [substVar] <;> (try split) <;> rfl

/-- A predicate on `y0` renamed `y` is a predicate on `y`. -/
theorem pure_substVar_var {y0 y : Id} {c : Expr} (h : Inox.Typing.PureExpr y0 c) :
    Inox.Typing.PureExpr y (substVar y0 (.Variable y) c) := by
  induction h with
  | var => simp only [substVar]; exact .var
  | int n => exact .int n
  | bool b => exact .bool b
  | plus _ _ iha ihb => exact .plus iha ihb
  | minus _ _ iha ihb => exact .minus iha ihb
  | lt _ _ iha ihb => exact .lt iha ihb
  | gt _ _ iha ihb => exact .gt iha ihb
  | le _ _ iha ihb => exact .le iha ihb
  | ge _ _ iha ihb => exact .ge iha ihb
  | not _ iha => exact .not iha
  | times _ _ iha ihb => exact .times iha ihb
  | implies _ _ iha ihb => exact .implies iha ihb
  | assume _ _ iha ihb => exact .assume iha ihb
  | eq _ _ hs iha ihb =>
    exact .eq iha ihb (by simpa only [scalarOut_substVar_var] using hs)

/-- The predicate `e` on `y`, of which a call of a function of `fs` of one parameter at `y` is
inlined: the body of the function at `y`, inlined in turn, `n` deep. It is `e` itself where `e` is
a predicate on `y` alone (`pureExprCheck`), and none where neither. -/
def inlCall (fs : List FunDef) : Nat → Id → Expr → Option Expr
  | n + 1, y, .FunctionInvocation f [] [.Variable z] =>
    if z = y then
      match lookup_fun fs f with
      | .Ok (.FunDef _ [] [a] _ _ body) => (inlCall fs n a body).map (substVar a (.Variable y))
      | _ => none
    else none
  | _, y, e => if Inox.Input.pureExprCheck y e then some e else none

theorem inlCall_pure {fs : List FunDef} {n : Nat} {y : Id} {e e' : Expr}
    (h : inlCall fs n y e = some e') : Inox.Typing.PureExpr y e' := by
  fun_induction inlCall fs n y e generalizing e' with
  | case1 n f y fid a _ _ body hl ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    exact pure_substVar_var (ih hb)
  | _ =>
    first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h; exact Inox.Input.pureExprCheck_sound ‹_›)

/-- A predicate that evaluates in the program of the functions `fns` evaluates alike once its
calls are inlined (`inlCall`), in any program, wherever the other variables. -/
theorem eval_inlCall_of {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {n : Nat} {y : Id} {e e' : Expr} (h : inlCall fns n y e = some e') :
    ∀ {fuel : Int} {t : List TypeBinding} {vs : List Binding} {v w : Value},
      eval O (.Program fns cs ss is eqm ft) true fuel (.Env t (.Binding y v :: vs)) e = .Ok w →
      ∀ (Q : Program) t' vs', eval O Q true fuel (.Env t' (.Binding y v :: vs')) e' = .Ok w := by
  fun_induction inlCall fns n y e generalizing e' with
  | case1 n f y fid a _ _ body hl ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    intro fuel t vs v w he Q t' vs'
    simp only [eval, eval_list, env_vars, lookup_var, dite_true] at he
    rw [call] at he
    split at he
    · cases he
    · simp only [hl, bind_all] at he
      rw [eval_substVar_var (inlCall_pure hb) t' t' vs' vs']
      exact (eval_mono_all hO (by omega) _ _).ok (ih hb he Q t' vs')
  | _ =>
    first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h
       intro fuel t vs v w he Q t' vs'
       rw [Inox.Typing.eval_pure hO (Q' := .Program fns cs ss is eqm ft)
         (Inox.Input.pureExprCheck_sound ‹_›) fuel t' t vs' vs]
       exact he)

/-- A predicate whose calls are inlined (`inlCall`) evaluates alike in the program of the functions
`fns`, with enough fuel, wherever the other variables. -/
theorem eval_of_inlCall {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {n : Nat} {y : Id} {e e' : Expr} (h : inlCall fns n y e = some e') :
    ∀ {Q : Program} {fuel : Int} {t' : List TypeBinding} {vs' : List Binding} {v w : Value},
      eval O Q true fuel (.Env t' (.Binding y v :: vs')) e' = .Ok w →
      ∀ (qa : Question → Bool) t vs, ∃ fuel',
        eval_with O qa (.Program fns cs ss is eqm ft) true fuel' (.Env t (.Binding y v :: vs)) e =
          .Ok w := by
  fun_induction inlCall fns n y e generalizing e' with
  | case1 n f y fid a _ _ body hl ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    intro Q fuel t' vs' v w he qa t vs
    rw [eval_substVar_var (inlCall_pure hb) t' t' vs' vs'] at he
    obtain ⟨f1, hf1⟩ := ih hb he qa [] []
    refine ⟨max f1 0 + 1, ?_⟩
    simp only [eval_with, eval_list_with, env_vars, lookup_var, dite_true]
    rw [call_with]
    split
    · omega
    · simp only [hl, bind_all, bind_types]
      exact (Inox.BridgeWith.eval_mono_all hO (by omega) _ _).ok hf1
  | _ =>
    first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h
       intro Q fuel t' vs' v w he qa t vs
       refine ⟨fuel, ?_⟩
       rw [Inox.Typing.eval_with_pure (Inox.Input.pureExprCheck_sound ‹_›),
         Inox.Typing.eval_pure hO (Q' := Q) (Inox.Input.pureExprCheck_sound ‹_›) fuel t t' vs vs']
       exact he)

/-- The predicate `p` on `y` with the calls of the functions of `fs` of one parameter at `y`
inlined (`inlCall`), where they are, or `p` itself. -/
def inlPred (fs : List FunDef) (y : Id) (p : Expr) : Expr := (inlCall fs 8 y p).getD p

/-- The predicate on `y` of the refinement `{y | p}` of `T`, after those of the refinements that
`T` is a chain of, renamed `y`: their conjunction, as `¬(a → ¬b)`, with the calls of the functions
of `fs` inlined (`inlPred`). A value of the integers or the Booleans is of the chain where it
holds. -/
def chainPred (fs : List FunDef) (y : Id) : Ty → Expr → Expr
  | .RefinementType y0 T p0, p =>
    .Not (.Implies (substVar y0 (.Variable y) (chainPred fs y0 T p0)) (.Not (inlPred fs y p)))
  | _, p => inlPred fs y p

/-- `{y | p}` of `T` is a chain of refinements of the integers or the Booleans by predicates on
the value alone, once the calls of the functions of `fs` are inlined (`inlCall`). -/
def chainPure (fs : List FunDef) (y : Id) : Ty → Expr → Bool
  | .RefinementType y0 T p0, p => (inlCall fs 8 y p).isSome && chainPure fs y0 T p0
  | .IntegerType, p | .BooleanType, p => (inlCall fs 8 y p).isSome
  | _, _ => false

theorem chainPred_other {fs : List FunDef} {y : Id} {T : Ty} {p : Expr}
    (h : ∀ y0 T0 p0, T ≠ .RefinementType y0 T0 p0) : chainPred fs y T p = inlPred fs y p := by
  unfold chainPred
  split
  · next y0 T0 p0 => exact absurd rfl (h y0 T0 p0)
  · rfl

theorem inlPred_some {fs : List FunDef} {y : Id} {p : Expr} (h : (inlCall fs 8 y p).isSome = true) :
    inlCall fs 8 y p = some (inlPred fs y p) := by
  unfold inlPred
  cases hc : inlCall fs 8 y p with
  | none => simp [hc] at h
  | some e => rfl

theorem inlPred_pure {fs : List FunDef} {y : Id} {p : Expr}
    (h : (inlCall fs 8 y p).isSome = true) : Inox.Typing.PureExpr y (inlPred fs y p) :=
  inlCall_pure (inlPred_some h)

theorem chainPred_pure {fs : List FunDef} : ∀ {T : Ty} {y : Id} {p : Expr},
    chainPure fs y T p = true → Inox.Typing.PureExpr y (chainPred fs y T p)
  | .RefinementType y0 T p0, y, p, h => by
    simp only [chainPure, Bool.and_eq_true] at h
    simp only [chainPred]
    exact .not (.implies (pure_substVar_var (chainPred_pure h.2)) (.not (inlPred_pure h.1)))
  | .IntegerType, _, _, h | .BooleanType, _, _, h => by
    simp only [chainPure] at h; simp only [chainPred]; exact inlPred_pure h
  | .UnitType, _, _, h | .CharType, _, _, h | .RealType, _, _, h | .StringType, _, _, h
  | .ADTType _ _, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .TupleType _, _, _, h | .SetType _, _, _, h
  | .BagType _, _, _, h | .MapType _ _, _, _, h | .FunctionType _ _, _, _, h | .PropType, _, _, h
  | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h | .TypeParameter _, _, _, h => by
    simp [chainPure] at h

/-- `¬(a → ¬b)` evaluates to `true` where both `a` and `b` do. -/
theorem eval_conj_true {O : Oracle} {Q : Program} {fuel : Int} {env : Env} {a b : Expr} :
    eval O Q true fuel env (.Not (.Implies a (.Not b))) = .Ok (.BoolV true) ↔
      eval O Q true fuel env a = .Ok (.BoolV true) ∧ eval O Q true fuel env b = .Ok (.BoolV true) := by
  simp only [eval, eval_bool]
  cases eval O Q true fuel env a with
  | Ok wa =>
    cases wa <;> simp
    rename_i ba
    cases ba <;> simp
    cases eval O Q true fuel env b with
    | Ok wb => cases wb <;> simp
    | _ => simp
  | _ => simp


/-! ## Values of datatypes of the query, and the values of the input they lower -/

/-- The constructor of the input that `κ` matches with the constructor `c'` of Logos. -/
def Link.ctorPre (L : Link) (c' : Id) : Option Id := (L.κ.find? (·.2 == c')).map (·.1)

mutual
/-- The value of the input that is lowered to the value `v` of the query: its constructors are
those that `κ` matches with those of `v`, of the type arguments that `A` gives of them. -/
def upV (L : Link) (A : Id → List Ty) : Value → Value
  | .ADTV c' _ vs => .ADTV ((L.ctorPre c').getD c') (erase_all (A c')) (upVs L A vs)
  | v => v
/-- `upV` of each value. -/
def upVs (L : Link) (A : Id → List Ty) : List Value → List Value
  | [] => []
  | v :: vs => upV L A v :: upVs L A vs
end


/-- The predicate `e`, where it is a conjunction or an assumption, with its assumptions as
conjunctions, `¬(a → ¬b)`: it holds where `e` does (`eval_normTop`), and Logos takes conjunctions
of its fields' refinements (`pIntKind`), not assumptions. -/
def normTop : Expr → Expr
  | .Assume a b => .Not (.Implies a (.Not (normTop b)))
  | .Not (.Implies a (.Not b)) => .Not (.Implies (normTop a) (.Not (normTop b)))
  | e => e

theorem normTop_other {e : Expr} (h1 : ∀ a b, e ≠ .Assume a b)
    (h2 : ∀ a b, e ≠ .Not (.Implies a (.Not b))) : normTop e = e := by
  unfold normTop
  split
  · next a b => exact absurd rfl (h1 a b)
  · next a b => exact absurd rfl (h2 a b)
  · rfl

theorem eval_normTop {O : Oracle} {Q : Program} {fuel : Int} {env : Env} (e : Expr) :
    eval O Q true fuel env (normTop e) = .Ok (.BoolV true) ↔ eval O Q true fuel env e = .Ok (.BoolV true) := by
  by_cases h1 : ∃ a b, e = .Assume a b
  · obtain ⟨a, b, rfl⟩ := h1
    simp only [normTop]
    rw [eval_conj_true, eval_normTop b]
    simp only [eval, eval_bool]
    cases eval O Q true fuel env a with
    | Ok wa =>
      cases wa <;> simp
      rename_i ba
      cases ba <;> simp
    | _ => simp
  by_cases h2 : ∃ a b, e = .Not (.Implies a (.Not b))
  · obtain ⟨a, b, rfl⟩ := h2
    simp only [normTop]
    rw [eval_conj_true, eval_conj_true, eval_normTop a, eval_normTop b]
  rw [normTop_other (fun a b h => h1 ⟨a, b, h⟩) (fun a b h => h2 ⟨a, b, h⟩)]
termination_by sizeOf e

theorem normTop_pure {y : Id} : ∀ {e : Expr}, Inox.Typing.PureExpr y e →
    Inox.Typing.PureExpr y (normTop e)
  | e, h => by
    by_cases h1 : ∃ a b, e = .Assume a b
    · obtain ⟨a, b, rfl⟩ := h1; cases h with
      | assume ha hb => simp only [normTop]; exact .not (.implies ha (.not (normTop_pure hb)))
    by_cases h2 : ∃ a b, e = .Not (.Implies a (.Not b))
    · obtain ⟨a, b, rfl⟩ := h2; cases h with
      | not h => cases h with
        | implies ha hb => cases hb with
          | not hb => simp only [normTop]; exact .not (.implies (normTop_pure ha) (.not (normTop_pure hb)))
    rw [normTop_other (fun a b h => h1 ⟨a, b, h⟩) (fun a b h => h2 ⟨a, b, h⟩)]; exact h
termination_by e => sizeOf e

/-- The types of the members of the sets of fields: primitive types, whose values the lowering
keeps as they are. -/
def setElemTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | _ => false

/-- The types of the members of the sets of a field of the input and of the field of Logos it is
matched with: one type of `setElemTy`. -/
def setElemPair : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType
  | .StringType, .StringType => true
  | .BVType sg w, .BVType sg' w' => sg == sg' && w == w'
  | _, _ => false

/-- The type `T` of a field of the input, of which the type parameters are the type arguments, and
the type `T'` of the field of Logos it is matched with: both the same primitive type, sets of the
same primitive type (`setElemTy`), maps of the same primitive types, a sort of type arguments and a sort that `M` matches, or
refinements of the integers or the Booleans by the same predicate on the value alone. -/
def fieldPair (F : List FunDef) (M : List (Id × List Ty × Id)) : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | .RealType, .RealType | .StringType, .StringType => true
  | .BVType sg w, .BVType sg' w' => sg == sg' && w == w'
  | .SetType A, .SetType A' => setElemPair A A'
  | .MapType A B, .MapType A' B' => setElemPair A A' && setElemPair B B'
  | .ADTType s Ts, .ADTType s' [] =>
    M.any fun (a, Us, b) => a == s && tyEq 100 (.ADTType s Ts) (.ADTType a Us) && b == s'
  | .RefinementType y T p, .RefinementType y' T' p' =>
    y == y' && Inox.Lowered.exprEq 100 p p' && Inox.Input.pureExprCheck y p &&
      (T matches .IntegerType || T matches .BooleanType) && fieldPair F M T T' ||
    -- a refinement, maybe of a chain of refinements, matched with a refinement of its base by the
    -- conjunction of their predicates, with their assumptions as conjunctions
    -- (and the calls of the functions of `F` in the predicates inlined)
    y == y' && (inlCall F 8 y p).isSome && Inox.Input.pureExprCheck y p' &&
      (T' matches .IntegerType || T' matches .BooleanType) &&
      Inox.Lowered.exprEq 100 (normTop (chainPred F y T p)) p' && match T with
      | .RefinementType y0 T0 p0 => chainPure F y0 T0 p0 &&
        fieldPair F M T (.RefinementType y0 T' (chainPred F y0 T0 p0))
      | _ => fieldPair F M T T'
  | _, _ => false

/-- The type arguments of the value of the input that is lowered to a value of the constructor
`c'` of Logos: those of the first sort of the input that `μ` matches with a datatype of Logos, of
the constructor that `κ` matches with `c'`. -/
def Link.targs (L : Link) (R : InputRead) (c' : Id) : List Ty :=
  match L.ctorPre c' with
  | some c => match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s _) => match L.sortPairs.find? (·.1 == s) with
      | some (_, Ts, _) => Ts
      | none => []
    | _ => []
  | none => []

/-- The constructors of the datatype `s'` of the program `P` of Logos are the constructor `c`, of a
single integer field. -/
def wrapCtorsOk (P : Program) (c s' : Id) : Bool :=
  (Inox.Simplified.ctorsOf P).all fun
    | .Constructor c1 s1 fs => s1 != s' || (c1 == c && fs matches [.Param _ .IntegerType])

/-- The datatypes of the wrappers of the type parameters of the input have only these wrappers
as constructors. -/
def wrapLinkCheck (L : Link) (P : Program) : Bool :=
  L.τ.all fun (a, c) => match L.τs.lookup a with
    | some s' => wrapCtorsOk P c s'
    | none => true

/-- The sorts of the input that `M` matches with sorts of the program `P` of Logos, at type
arguments of `argTys`, have as many type parameters and no invariants, those of `P` have no type
parameters, and each constructor of a sort of `P` is matched by `κ` with a constructor of the
sort of the input, of these type arguments (`targs`), with fields of the types that `fieldPair`
matches with theirs once the type parameters are the type arguments. -/
def dataLinkCheck (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    Bool :=
  M.all fun (s, Ts, s') =>
    argTys Ts &&
    (match lookup_sort (Inox.Simplified.sortsOf P) s' with
      | .Ok (.Sort s0 tps _ _) => s0 == s' && tps.isEmpty
      | _ => false) &&
    match lookup_sort R.sorts s with
    | .Ok (.Sort s0 tps none _) => s0 == s && tps.length == Ts.length &&
      (Inox.Simplified.ctorsOf P).all fun
        | .Constructor c'' s2 fs' => s2 != s' || match L.ctorPre c'' with
          | some c => L.κ.lookup c == some c'' &&
            tyEq 100 (.ADTType s (L.targs R c'')) (.ADTType s Ts) &&
            match lookup_ctor R.ctors c with
            | .Ok (.Constructor c0 s0 fs) => c0 == c && s0 == s && fs.length == fs'.length &&
              (fs.zip fs').all fun
                | (.Param _ T, .Param _ T') =>
                  instTy T && fieldPair R.funs M (Inox.Simplified.substTy (tps.zip Ts) T) T'
            | _ => false
          | none => false
    | _ => false

theorem refBase_erase_nfn : ∀ {V : Ty}, refBase V = true → isArrow (erase V) = false
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .RefinementType _ T _, h => by
    rw [erase_refinement]
    exact refBase_erase_nfn (by simpa [refBase] using h)
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .ADTType _ _, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .TypeParameter _, h => by simp [refBase] at h

theorem argTy_erase_nfn : ∀ {V : Ty}, argTy V = true → isArrow (erase V) = false
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType _ _, _ => by simp [erase_adt, isArrow]
  | .RefinementType _ T _, h => by
    rw [erase_refinement]
    exact refBase_erase_nfn (by simpa [argTy] using h)
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .TypeParameter _, h => by simp [argTy] at h

theorem erase_all_mem : ∀ {Vs : List Ty} {U : Ty}, U ∈ erase_all Vs → ∃ V ∈ Vs, U = erase V
  | [], _, h => by simp [erase_all] at h
  | V :: Vs, U, h => by
    rw [erase_all] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨V, by simp, rfl⟩
    · obtain ⟨W, hW, rfl⟩ := erase_all_mem h
      exact ⟨W, by simp [hW], rfl⟩

theorem argTys_mem : ∀ {Vs : List Ty} {V : Ty}, argTys Vs = true → V ∈ Vs → argTy V = true
  | [], _, _, h => by simp at h
  | W :: Vs, V, h, hm => by
    simp only [argTys, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact argTys_mem h.2 hm

theorem sortTargs_argTys (L : Link) (s : Id) : argTys (L.sortTargs s) = true := by
  unfold Link.sortTargs
  split
  · next a Ts b hf =>
    have hm := List.mem_of_find?_eq_some hf
    unfold Link.sortPairs at hm
    obtain ⟨⟨T, s'⟩, _, he⟩ := List.mem_filterMap.mp hm
    split at he
    · split at he
      · next h => cases he; exact h
      · cases he
    · cases he
  · rfl

theorem lookup_zip_mem' : ∀ {tps : List Id} {Us : List Ty} {a : Id} {U : Ty},
    (tps.zip Us).lookup a = some U → U ∈ Us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | b :: tps, V :: Us, a, U, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (lookup_zip_mem' h)

theorem instTy_of_zip {X : Ty → Ty → Bool} : ∀ {fs fs' : List Param}, fs.length = fs'.length →
    ((fs.zip fs').all fun
      | (.Param _ T, .Param _ T') => instTy T && X T T') = true →
    ∀ f T, Param.Param f T ∈ fs → instTy T = true
  | [], _, _, _, f, T, hm => by simp at hm
  | .Param g U :: fs, .Param _ _ :: fs', hl, h, f, T, hm => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1.1
    · exact instTy_of_zip (by simpa using hl) h.2 f T hm
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- The fields of types of `instTy`, where the type parameters are types other than of function
values, have no function types. -/
theorem subst_nfn {tps : List Id} {Us : List Ty} (hU : ∀ U ∈ Us, isArrow U = false) :
    ∀ {fs : List Param}, (∀ f T, Param.Param f T ∈ fs → instTy T = true) →
      noFnParams (Inox.Simplified.substParams (tps.zip Us) fs)
  | [], _ => by intro f T hm; simp [Inox.Simplified.substParams] at hm
  | .Param g T0 :: fs, hfs => by
    intro f T hm
    simp only [Inox.Simplified.substParams, List.mem_cons, Param.Param.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · have hi := hfs f T0 (by simp)
      cases T0 with
      | TypeParameter a =>
        simp only [Inox.Simplified.substTy]
        cases hl : (tps.zip Us).lookup a with
        | none => rfl
        | some U => exact hU U (lookup_zip_mem' hl)
      | _ => first | rfl | simp [instTy] at hi
    · exact subst_nfn hU (fun f T h => hfs f T (by simp [h])) f T hm

theorem instTargs_nfn (L : Link) (s : Id) :
    ∀ U ∈ erase_all (L.sortTargs s), isArrow U = false := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := erase_all_mem hU
  exact argTy_erase_nfn (argTys_mem (sortTargs_argTys L s) hV)

section Up
variable {O : Oracle} {R : InputRead} {L : Link} {M : List (Id × List Ty × Id)}
  {C : Codes} {Cd : Id → Value → Prop}

theorem upV_prim {A : Id → List Ty} {v : Value} (h : IsPrim v = true) : upV L A v = v := by
  cases v <;> simp_all [IsPrim, upV]

theorem fieldPair_adt {F : List FunDef} {s : Id} {Ts : List Ty} {T' : Ty}
    (h : fieldPair F M (.ADTType s Ts) T' = true) : ∃ s', T' = .ADTType s' [] ∧ (s, Ts, s') ∈ M := by
  cases T' with
  | ADTType s' args =>
    cases args with
    | nil =>
      simp only [fieldPair, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨a, Us, b⟩, hm, ⟨rfl, he⟩, rfl⟩ := h
      have := Inox.Lowered.tyEq_eq _ _ _ he
      simp only [Ty.ADTType.injEq] at this
      obtain ⟨-, rfl⟩ := this
      exact ⟨_, rfl, hm⟩
    | cons _ _ => simp [fieldPair] at h
  | _ => simp [fieldPair] at h

theorem resolve_refBase (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {T : Ty}, refBase T = true → O.resolve tenv T = T
  | .IntegerType, _ | .BooleanType, _ => by rw [hO.resolve]
  | .RefinementType x T p, h => by
    rw [hO.resolve]
    simp only [refBase] at h
    simp only [resolve_refBase hO tenv h]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h | .ADTType _ _, h => by simp [refBase] at h

mutual
theorem resolve_argTy (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {T : Ty}, argTy T = true → O.resolve tenv T = T
  | .IntegerType, _ | .BooleanType, _ => by rw [hO.resolve]
  | .ADTType s Ts, h => by
    rw [hO.resolve]
    simp only [argTy] at h
    simp only [resolve_argTys hO tenv h]
  | .RefinementType x T p, h => by
    rw [hO.resolve]
    simp only [argTy] at h
    simp only [resolve_refBase hO tenv h]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [argTy] at h
theorem resolve_argTys (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, argTys Ts = true → O.resolve_all tenv Ts = Ts
  | [], _ => by rw [hO.resolve_all]
  | T :: Ts, h => by
    simp only [argTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    simp only [resolve_argTy hO tenv h.1, resolve_argTys hO tenv h.2]
end

theorem lookup_bind (hO : O.Sound) (tenv : List TypeBinding) (a : Id) :
    ∀ (tps : List Id) (args : List Ty),
      (match lookup_type (bind_types tps args tenv) a with
        | some (.TypeBinding _ u uenv) => O.resolve uenv u
        | none => .TypeParameter a) =
      ((tps.zip (O.resolve_all tenv args)).lookup a).getD (.TypeParameter a)
  | [], _ => by simp [bind_types, lookup_type]
  | _ :: _, [] => by simp [bind_types, lookup_type, hO.resolve_all]
  | x :: xs, t :: ts => by
    rw [hO.resolve_all]
    simp only [bind_types, lookup_type, List.zip_cons_cons, List.lookup]
    by_cases hx : a = x
    · subst hx
      simp
    · have : (a == x) = false := by simpa using hx
      simp only [hx, ↓reduceDIte, this]
      exact lookup_bind hO tenv a xs ts

mutual
/-- A type of a field, in the environment that binds the type parameters `tps` to `args`, resolves
to the type where they are the types that `args` resolve to. -/
theorem resolve_inst (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ {T : Ty}, instTy T = true →
      O.resolve (bind_types tps args tenv) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T
  | .IntegerType, _ | .BooleanType, _ => by rw [hO.resolve]; rfl
  | .TypeParameter a, _ => by
    rw [hO.resolve]
    exact lookup_bind hO tenv a tps args
  | .ADTType s Ts, h => by
    rw [hO.resolve]
    simp only [instTy] at h
    simp only [Inox.Simplified.substTy, resolve_insts hO tps args tenv h]
  | .RefinementType x T p, h => by
    rw [hO.resolve]
    simp only [instTy] at h
    cases T <;> simp [intOrBool] at h <;> simp [hO.resolve, Inox.Simplified.substTy]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [instTy] at h
theorem resolve_insts (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, instTys Ts = true →
      O.resolve_all (bind_types tps args tenv) Ts =
        Inox.Simplified.substTys (tps.zip (O.resolve_all tenv args)) Ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | T :: Ts, h => by
    simp only [instTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    simp only [resolve_inst hO tps args tenv h.1, resolve_insts hO tps args tenv h.2]
    rfl
end

theorem lookup_type_size2 : ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y u uenv) →
      sizeOf u + sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
      omega
    · have := lookup_type_size2 h
      simp only [List.cons.sizeOf_spec] at *
      omega

/-- The kind of a field, of its type resolved in `tenv`. -/
def fieldKindIn (O : Oracle) (tenv : List TypeBinding) : Param → LK
  | .Param _ T => fieldKindOfTy (O.resolve tenv T)

theorem fieldKindOfTy_erase : ∀ U : Ty, fieldKindOfTy (erase U) = fieldKindOfTy U
  | .RefinementType x u p => by
    simp only [erase_refinement, fieldKindOfTy]
    exact fieldKindOfTy_erase u
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .TypeParameter _ | .ADTType _ _ => rfl

theorem lookup_zip_erase : ∀ (tps : List Id) (Ts : List Ty) (a : Id),
    (tps.zip (erase_all Ts)).lookup a = ((tps.zip Ts).lookup a).map erase
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: tps, T :: Ts, a => by
    simp only [erase_all_cons, List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_zip_erase tps Ts a

theorem fieldKindOfTy_subst_erase (tps : List Id) (Ts : List Ty) (T : Ty) :
    fieldKindOfTy (Inox.Simplified.substTy (tps.zip (erase_all Ts)) T) =
      fieldKindOfTy (Inox.Simplified.substTy (tps.zip Ts) T) := by
  cases T <;> simp only [Inox.Simplified.substTy, fieldKindOfTy]
  next a =>
    rw [lookup_zip_erase]
    cases (tps.zip Ts).lookup a <;> simp [fieldKindOfTy_erase]

/-- The kinds of the fields `fs`, of types of `instTy`, in the environment that binds the type
parameters `tps` to `args`, are those of the fields at the type arguments that `args` resolve to,
without their refinements. -/
theorem fieldKinds_inst (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding)
    {X : Ty → Ty → Bool} :
    ∀ (fs fs' : List Param), fs.length = fs'.length →
      ((fs.zip fs').all fun
        | (.Param _ T, .Param _ T') => instTy T && X T T') = true →
      fs.map (fieldKindIn O (bind_types tps args tenv)) =
        (Inox.Simplified.substParams (tps.zip (erase_all (O.resolve_all tenv args))) fs).map
          fieldKindOf
  | [], _, _, _ => rfl
  | .Param f T :: fs, .Param _ _ :: fs', hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, Inox.Simplified.substParams, fieldKindIn, fieldKindOf,
      resolve_inst hO tps args tenv h.1.1, fieldKindOfTy_subst_erase]
    rw [fieldKinds_inst hO tps args tenv fs fs' (by simpa using hl) h.2]
  | _ :: _, [], hl, _ => by simp at hl

/-- The induction hypothesis of `up_field`: values of the query of smaller sizes of a sort that
`M` matches are lowered from their `upV`, of the sort of the input at the type arguments. -/
def UpIH (O : Oracle) (R : InputRead) (L : Link) (M : List (Id × List Ty × Id))
    (C : Codes) (Cd : Id → Value → Prop) (Q : Program) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ s Ts s' E E' args, (s, Ts, s') ∈ M →
    O.resolve_all (env_types E) args = Ts → O.has_type Q E' v (.ADTType s' []) = true →
      O.has_type R.program E (upV L (L.targs R) v) (.ADTType s args) = true ∧
      VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
      Has (L.sig R).kinds Cd (fieldKindOfTy (.ADTType s args)) (upV L (L.targs R) v) ∧
      has_closure (upV L (L.targs R) v) = false

theorem resolve_setElemTy (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {T : Ty}, setElemTy T = true → O.resolve tenv T = T := by
  intro T hT
  cases T <;> simp [setElemTy] at hT <;> rw [hO.resolve]

theorem isPrim_of_setElemTy (hO : O.Sound) {Q : Program} (hTQ : O.TypingWF Q) {E : Env} {v : Value}
    {T : Ty} (hT : setElemTy T = true) (h : O.has_type Q E v T = true) : IsPrim v = true := by
  cases T <;> simp [setElemTy] at hT <;> (rw [(hTQ.so hO).has_type] at h <;> try twf) <;>
    cases v <;> simp_all [IsPrim]

/-- The distinctness of primitive values is that of any program. -/
theorem distinct_values_prims (hO : O.Sound) {P P' : Program} {fuel : Int} :
    ∀ {xs : List Value}, (∀ x ∈ xs, IsPrim x = true) →
      distinct_values O P fuel xs = distinct_values O P' fuel xs
  | [], _ => by simp [distinct_values]
  | x :: xs, h => by
    have hc : ∀ ys : List Value, (∀ y ∈ ys, IsPrim y = true) →
        O.set_contains P fuel ys x = O.set_contains P' fuel ys x := by
      intro ys hys
      induction ys with
      | nil => rw [hO.set_contains, hO.set_contains]
      | cons y ys ih =>
        have hy : Inox.Typing.ScalarV y := by
          have := hys y (by simp); cases y <;> simp_all [IsPrim, Inox.Typing.ScalarV]
        rw [hO.set_contains, hO.set_contains]
        simp only [Inox.Typing.value_eq_scalar hO (P := P) (P' := P') (a := y) (b := x) (.inl hy),
          ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))]
    have hxs : ∀ z ∈ xs, IsPrim z = true := fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [distinct_values]
    rw [hc xs hxs, distinct_values_prims hO hxs]

theorem setElemPair_spec {U U' : Ty} (h : setElemPair U U' = true) :
    U = U' ∧ setElemTy U' = true := by
  cases U <;> simp only [setElemPair] at h <;> cases U' <;> simp_all [setElemPair, setElemTy]

theorem fieldPair_of_setElemTy {F : List FunDef} {U : Ty} (h : setElemTy U = true) :
    fieldPair F M U U = true := by
  cases U <;> simp_all [setElemTy, fieldPair]

theorem map_keys_prims : ∀ {xs : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ xs → IsPrim a = true) → ∀ x ∈ map_keys xs, IsPrim x = true
  | [], _, x, hx => by simp [map_keys] at hx
  | .MapEntry a b :: xs, h, x, hx => by
    simp only [map_keys, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h _ b (by simp)
    · exact map_keys_prims (fun a' b' hm => h a' b' (List.mem_cons_of_mem _ hm)) x hx

theorem up_field (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) {n : Nat} (ih : UpIH O R L M C Cd Q n) :
    ∀ (m : Nat) (T T' : Ty) (v : Value) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
      sizeOf v < n → fieldPair R.funs M (O.resolve (env_types E) T) T' = true →
      O.has_type Q E' v T' = true →
        O.has_type R.program E (upV L (L.targs R) v) T = true ∧
          VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
          Has (L.sig R).kinds Cd (fieldKindOfTy (O.resolve (env_types E) T)) (upV L (L.targs R) v) ∧
          has_closure (upV L (L.targs R) v) = false
  | 0, _, _, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, T', v, E, E', hm, hsz, hp, h => by
    rw [hO.resolve] at hp
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact ⟨by (rw [(hTW.so hO).has_type] <;> try (first | twf | rfl)) <;> rfl, .prim rfl, (by rw [hO.resolve]; exact .int _), by simp [upV, has_closure]⟩
    | BooleanType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact ⟨by (rw [(hTW.so hO).has_type] <;> try (first | twf | rfl)) <;> rfl, .prim rfl, (by rw [hO.resolve]; exact .bool _), by simp [upV, has_closure]⟩
    | RealType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      refine ⟨?_, .prim rfl, ?_, by simp [upV, has_closure]⟩
      · (rw [(hTW.so hO).has_type] <;> try twf)
        simpa [upV] using h
      · rw [hO.resolve]
        exact .real (by simpa using h)
    | StringType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      refine ⟨?_, .prim rfl, ?_, by simp [upV, has_closure]⟩
      · (rw [(hTW.so hO).has_type] <;> try twf)
        simpa [upV] using h
      · rw [hO.resolve]
        exact .any _
    | BVType sg w =>
      cases T' <;> simp [fieldPair] at hp
      obtain ⟨rfl, rfl⟩ := hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      refine ⟨?_, .prim rfl, ?_, by simp [upV, has_closure]⟩
      · (rw [(hTW.so hO).has_type] <;> try twf)
        simpa [upV] using h
      · rw [hO.resolve]
        exact .any _
    | SetType A0 =>
      simp only at hp
      cases T' with
      | SetType A' =>
        simp only [fieldPair] at hp
        obtain ⟨hA0, hA⟩ := setElemPair_spec hp
        have hfp : fieldPair R.funs M (O.resolve (env_types E) A0) A' = true := by
          rw [hA0]; exact fieldPair_of_setElemTy hA
        obtain ⟨b, xs, rfl, hb, hxs, hd⟩ := (Inox.Lowered.has_type_set hO hTQ).1 h
        have hA' : setElemTy A' = true := hA
        have hx : ∀ x ∈ xs, IsPrim x = true ∧ O.has_type R.program E x A0 = true := by
          intro x hx'
          have hq := hxs x hx'
          have hpx := isPrim_of_setElemTy hO hTQ hA' hq
          have hsx : sizeOf x < sizeOf xs := List.sizeOf_lt_of_mem hx'
          obtain ⟨a, -, -, -⟩ := up_field hO hTW hTQ ih m A0 A' x E E'
            (by simp only [Ty.SetType.sizeOf_spec] at hm; omega)
            (by simp only [Value.SetV.sizeOf_spec] at hsz; omega)
            hfp hq
          rw [upV_prim hpx] at a
          exact ⟨hpx, a⟩
        have hup : upV L (L.targs R) (.SetV b xs) = .SetV b xs := by simp [upV]
        rw [hup]
        refine ⟨?_, .set rfl (fun x hx' => (hx x hx').1), ?_, by simp [has_closure]⟩
        · refine (Inox.Lowered.has_type_set hO hTW).2 ⟨b, xs, rfl, ?_, fun x hx' => (hx x hx').2, ?_⟩
          · rw [hb, resolve_setElemTy hO _ hA', hA0]
          · obtain ⟨fuel, hf⟩ := hd
            exact ⟨fuel, by rw [distinct_values_prims hO (P' := Q) (fun x hx' => (hx x hx').1)]; exact hf⟩
        · rw [hO.resolve]; exact .any _
      | _ => simp [fieldPair] at hp
    | MapType A0 B0 =>
      simp only at hp
      cases T' with
      | MapType A' B' =>
        simp only [fieldPair, Bool.and_eq_true] at hp
        obtain ⟨hpa, hpb⟩ := hp
        obtain ⟨hA0, hA⟩ := setElemPair_spec hpa
        obtain ⟨hB0, hB⟩ := setElemPair_spec hpb
        have hfa : fieldPair R.funs M (O.resolve (env_types E) A0) A' = true := by
          rw [hA0]; exact fieldPair_of_setElemTy hA
        have hfb : fieldPair R.funs M (O.resolve (env_types E) B0) B' = true := by
          rw [hB0]; exact fieldPair_of_setElemTy hB
        obtain ⟨kt, vt, xs, d, rfl, hu, hw, hd, hxs, hdist⟩ :=
          (Inox.Lowered.has_type_map hO hTQ).1 h
        -- a key, a value or the default: a primitive value, typed alike in the input
        have up1 : ∀ (U U' : Ty) (x : Value), sizeOf U < sizeOf (Ty.MapType A0 B0) →
            sizeOf x < n → fieldPair R.funs M (O.resolve (env_types E) U) U' = true →
            setElemTy U' = true → O.has_type Q E' x U' = true →
            IsPrim x = true ∧ O.has_type R.program E x U = true := by
          intro U U' x hU hx hf hs hq
          have hpx := isPrim_of_setElemTy hO hTQ hs hq
          obtain ⟨a, -, -, -⟩ := up_field hO hTW hTQ ih m U U' x E E' (by omega) hx hf hq
          rw [upV_prim hpx] at a
          exact ⟨hpx, a⟩
        have hsA : sizeOf A0 < sizeOf (Ty.MapType A0 B0) := by
          simp only [Ty.MapType.sizeOf_spec]; omega
        have hsB : sizeOf B0 < sizeOf (Ty.MapType A0 B0) := by
          simp only [Ty.MapType.sizeOf_spec]; omega
        simp only [Value.MapV.sizeOf_spec] at hsz
        have hx : ∀ a b, MapEntry.MapEntry a b ∈ xs →
            (IsPrim a = true ∧ O.has_type R.program E a A0 = true) ∧
              (IsPrim b = true ∧ O.has_type R.program E b B0 = true) := by
          intro a b hab
          have hs := List.sizeOf_lt_of_mem hab
          simp only [MapEntry.MapEntry.sizeOf_spec] at hs
          exact ⟨up1 A0 A' a hsA (by omega) hfa hA (hxs a b hab).1,
            up1 B0 B' b hsB (by omega) hfb hB (hxs a b hab).2⟩
        have hdd := up1 B0 B' d hsB (by omega) hfb hB hd
        have hup : upV L (L.targs R) (.MapV kt vt xs d) = .MapV kt vt xs d := by simp [upV]
        rw [hup]
        refine ⟨?_, .map rfl rfl (fun a b hab => ⟨(hx a b hab).1.1, (hx a b hab).2.1⟩) hdd.1, ?_,
          by simp [has_closure]⟩
        · refine (Inox.Lowered.has_type_map hO hTW).2 ⟨kt, vt, xs, d, rfl, ?_, ?_, hdd.2,
            fun a b hab => ⟨(hx a b hab).1.2, (hx a b hab).2.2⟩, ?_⟩
          · rw [hu, resolve_setElemTy hO _ hA, hA0]
          · rw [hw, resolve_setElemTy hO _ hB, hB0]
          · obtain ⟨fuel, hf⟩ := hdist
            exact ⟨fuel, by
              rw [distinct_values_prims hO (P' := Q)
                (map_keys_prims fun a b hab => (hx a b hab).1.1)]
              exact hf⟩
        · rw [hO.resolve]; exact .any _
      | _ => simp [fieldPair] at hp
    | TypeParameter a =>
      simp only at hp
      split at hp
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        obtain ⟨h1, h2, h3, h4⟩ := up_field hO hTW hTQ ih m u T' v (.Env uenv []) E'
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) hsz hp h
        refine ⟨?_, h2, (by rw [hO.resolve]; simp only [hl]; exact h3), h4⟩
        exact hTW.detC _ _ ((hTW.det_has_type hO h1).of_rhs fun qa =>
          Oracle.rhsWith_tparam qa (env := E) hl)
      · cases T' <;> simp [fieldPair] at hp
    | ADTType s args =>
      simp only at hp
      obtain ⟨s', rfl, hmem⟩ := fieldPair_adt hp
      obtain ⟨a, c, d, e⟩ := ih v hsz s _ s' E E' args hmem rfl h
      exact ⟨a, c, (by rw [hO.resolve]; simpa only [fieldKindOfTy] using d), e⟩
    | RefinementType y U p =>
      simp only at hp
      cases T' with
      | RefinementType y' T'' p' =>
        simp only [fieldPair, Bool.or_eq_true] at hp
        rcases hp with hp | hp
        swap
        · -- a refinement, maybe of a chain of refinements, of the conjunction of their
          -- predicates in Logos
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hp
          obtain ⟨⟨⟨⟨⟨rfl, hpure⟩, hpure'⟩, hT''⟩, he⟩, hc⟩ := hp
          have := Inox.Lowered.exprEq_eq _ _ _ he
          subst this
          (rw [(hTW.so hO).has_type] at h <;> try twf)
          simp only [Bool.and_eq_true] at h
          obtain ⟨h1, h2⟩ := h
          have hprim : IsPrim v = true := by
            have h1' := h1
            rcases hT'' with hb | hb <;> (cases T'' <;> simp at hb) <;>
              (rw [(hTW.so hO).has_type] at h1' <;> try twf) <;> cases v <;> simp_all [IsPrim]
          have hnp : ∀ a b, v ≠ .PropV a b := by
            intro a b hv; subst hv; simp [IsPrim] at hprim
          rw [(hTW.so hO).holds _ _ _ (hTQ.wf h2)] at h2
          simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
          obtain ⟨fuel, w, hf, hw⟩ := h2
          cases E' with
          | Env t' vs' =>
          simp only [env_bind] at hf
          have hw' := holds_true
            (eval_pure_noprop (Inox.Input.pureExprCheck_sound hpure') hnp hf) hw
          subst hw'
          rw [eval_normTop] at hf
          -- the value is of the type that is refined, and the predicate of the refinement holds
          have key : O.has_type R.program E (upV L (L.targs R) v) U = true ∧
              VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
              Has (L.sig R).kinds Cd (fieldKindOfTy (O.resolve (env_types E) U))
                (upV L (L.targs R) v) ∧
              eval O Q true fuel (.Env t' (.Binding y v :: vs')) (inlPred R.funs y p) =
                .Ok (.BoolV true) := by
            split at hc
            · next y0 T0 p0 hU =>
              simp only [Bool.and_eq_true] at hc
              obtain ⟨hc0, hp0⟩ := hc
              rw [hU] at hf
              simp only [chainPred] at hf
              obtain ⟨ha, hb⟩ := eval_conj_true.mp hf
              rw [eval_substVar_var (chainPred_pure hc0) t' t' vs' vs'] at ha
              -- the value is of the refinement of the base by the predicates of the inner chain
              have hQ0 : O.has_type Q (.Env t' vs') v
                  (.RefinementType y0 T'' (chainPred R.funs y0 T0 p0)) = true := by
                have hholds : O.Det (.holds Q (env_bind (.Env t' vs') y0 v)
                    (chainPred R.funs y0 T0 p0)) true :=
                  Oracle.Det.leaf fun qa _ => by
                    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
                    exact ⟨fuel, .BoolV true, by
                      rw [Inox.Typing.eval_with_pure (chainPred_pure hc0)]; simp [env_bind, ha],
                      by simp [value_holds_with]⟩
                exact hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => by
                  simp only [Oracle.rhsWith, hqa.2 _ _ (hTQ.det_has_type hO h1), hqa.2 _ _ (hTW.detC_of_det hholds),
                    Bool.and_self])
              obtain ⟨a, c, d, -⟩ := up_field hO hTW hTQ ih m U _ v E (.Env t' vs')
                (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hp0 hQ0
              exact ⟨a, c, d, hb⟩
            · next hU =>
              rw [chainPred_other hU] at hf
              obtain ⟨a, c, d, -⟩ := up_field hO hTW hTQ ih m U T'' v E (.Env t' vs')
                (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hc h1
              exact ⟨a, c, d, hf⟩
          obtain ⟨a, c, d, hb⟩ := key
          rw [upV_prim hprim] at a c d ⊢
          refine ⟨?_, c, (by rw [hO.resolve, fieldKindOfTy]; exact d),
          by revert hprim; cases v <;> simp [IsPrim, has_closure]⟩
          -- the predicate, with its calls inlined, holds in Logos, and so it does in the input
          have hf' : ∀ qa : Question → Bool, ∃ fuel',
              eval_with O qa R.program true fuel' (env_bind E y v) p = .Ok (.BoolV true) := by
            intro qa
            cases E with
            | Env t vs =>
            simp only [env_bind]
            exact eval_of_inlCall (fns := R.funs) (cs := R.ctors) (ss := R.sorts) (is := R.interps)
              hO (inlPred_some hpure) hb qa t vs
          have hholds : O.Det (.holds R.program (env_bind E y v) p) true :=
            Oracle.Det.leaf fun qa _ => by
              obtain ⟨fuel', hf'⟩ := hf' qa
              simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
              exact ⟨fuel', .BoolV true, by simp [hf'], by simp [value_holds_with]⟩
          exact hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => by
            simp only [Oracle.rhsWith, hqa.2 _ _ (hTW.det_has_type hO a), hqa.2 _ _ (hTW.detC_of_det hholds),
              Bool.and_self])
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hp
        obtain ⟨⟨⟨⟨rfl, he⟩, hpure⟩, hU⟩, hp⟩ := hp
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨a, c, d, -⟩ := up_field hO hTW hTQ ih m U T'' v E E'
          (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hp h1
        have hprim : IsPrim v = true := by
          have key : ∀ U0 T0,
              ((U0 matches .IntegerType) = true ∨ (U0 matches .BooleanType) = true) →
              fieldPair R.funs M U0 T0 = true → T0 = .IntegerType ∨ T0 = .BooleanType := by
            intro U0 T0 hU hp
            cases U0 <;> simp at hU <;> cases T0 <;> simp_all [fieldPair]
          (rw [(hTW.so hO).has_type] at h1 <;> try twf)
          rcases key _ _ hU hp with rfl | rfl <;> cases v <;> simp_all [IsPrim]
        rw [upV_prim hprim] at a c d ⊢
        refine ⟨?_, c, (by rw [hO.resolve, fieldKindOfTy]; exact d),
          by revert hprim; cases v <;> simp [IsPrim, has_closure]⟩
        rw [(hTW.so hO).holds _ _ _ (hTQ.wf h2)] at h2
        simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
        obtain ⟨fuel, w, hf, hw⟩ := h2
        have hnp : ∀ t e, w ≠ .PropV t e := by
          intro t0 e0 hw0
          subst hw0
          cases E' with
          | Env t' vs' =>
          exact eval_pure_noprop (Inox.Input.pureExprCheck_sound hpure)
            (by intro t e h; subst h; simp [IsPrim] at hprim) hf t0 e0 rfl
        have hf' : eval O R.program true fuel (env_bind E y v) p = .Ok w := by
          cases E with
          | Env t vs =>
          cases E' with
          | Env t' vs' =>
          simp only [env_bind] at hf ⊢
          rw [Inox.Typing.eval_pure hO (Q' := Q) (Inox.Input.pureExprCheck_sound hpure) fuel t t' vs vs']
          simpa using hf
        have hholds : O.Det (.holds R.program (env_bind E y v) p) true :=
          Oracle.Det.leaf fun qa _ => by
            simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
            refine ⟨fuel, w, by
              rw [Inox.Typing.eval_with_pure (Inox.Input.pureExprCheck_sound hpure)]; simp [hf'], ?_⟩
            cases w with
            | BoolV b => simpa [value_holds_with, value_holds] using hw
            | PropV t e => exact absurd rfl (hnp t e)
            | _ => simp [value_holds] at hw
        exact hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => by
          simp only [Oracle.rhsWith, hqa.2 _ _ (hTW.det_has_type hO a), hqa.2 _ _ (hTW.detC_of_det hholds), Bool.and_self])
      | _ => simp [fieldPair] at hp
    | _ => cases T' <;> simp [fieldPair] at hp

theorem up_fields (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) {n : Nat} (ih : UpIH O R L M C Cd Q n) :
    ∀ (fs fs' : List Param) (vs : List Value) (E E' : Env), (∀ v ∈ vs, sizeOf v < n) →
      fs.length = fs'.length →
      ((fs.zip fs').all fun
        | (.Param _ T, .Param _ T') => fieldPair R.funs M (O.resolve (env_types E) T) T') = true →
      O.params_have_types Q E' vs fs' = true →
        O.params_have_types R.program E (upVs L (L.targs R) vs) fs = true ∧
        VRs (fun c => L.κ.lookup c) C (upVs L (L.targs R) vs) vs ∧
        Has (L.sig R).kinds Cd (.tuple (fs.map (fieldKindIn O (env_types E))))
          (.TupleV (upVs L (L.targs R) vs)) ∧
        any_has_closure (upVs L (L.targs R) vs) = false
  | [], [], [], _, _, _, _, _, _ => by
    refine ⟨?_, .nil, .tupleNil, by simp [upVs, any_has_closure]⟩
    simp only [upVs]
    exact hO.params_of_det Oracle.Det.params_nil
  | [], [], _ :: _, _, _, _, _, _, h => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, .Param f' T' :: fs', v :: vs, E, E', hsz, hl, hp, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hp
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, c, d, e⟩ := up_field hO hTW hTQ ih (sizeOf (env_types E) + sizeOf T + 1) T T' v E E'
      (by omega) (hsz v (by simp)) hp.1 h.1
    obtain ⟨a', c', d', e'⟩ := up_fields hO hTW hTQ ih fs fs' vs (env_bind E f (upV L (L.targs R) v))
      (env_bind E' f' v) (fun w hw => hsz w (by simp [hw])) (by simpa using hl)
      (by simpa only [Inox.Simplified.env_types_bind] using hp.2) h.2
    rw [Inox.Simplified.env_types_bind] at d'
    refine ⟨?_, .cons c c', .tupleCons d d', by simp [upVs, any_has_closure, e, e']⟩
    simp only [upVs]
    exact hTW.params_cons_up hO a a'
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | [], _ :: _, _, _, _, _, hl, _, _ | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl

/-- A value of the datatype `s'` whose only constructor is `c`, of an integer field, wraps an
integer. -/
theorem wrap_typed {O : Oracle} (hO : O.Sound) {Q : Program} (hTQ : O.TypingWF Q) {c s' : Id}
    (hc : wrapCtorsOk Q c s' = true) {E : Env} {v : Value}
    (h : O.has_type Q E v (.ADTType s' []) = true) : ∃ i, v = .ADTV c [] [.IntV i] := by
  cases Q with
  | Program fns cs ss is eqs ft =>
  (rw [(hTQ.so hO).has_type] at h <;> try twf)
  cases v with
  | ADTV c'' tps vs =>
    simp only at h
    split at h
    · next c1 s2 fields' hlc =>
      split at h
      · next s3 tparams inv eq hls =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
        obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
        cases hk
        have hcc := List.all_eq_true.mp hc _ hmem
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hcc
        obtain ⟨rfl, hfs⟩ := hcc
        split at hfs
        · (rw [(hTQ.so hO).params_have_types] at hpv <;> try twf)
          cases vs with
          | nil => simp at hpv
          | cons w ws =>
            cases ws with
            | cons _ _ =>
              simp only [Bool.and_eq_true] at hpv
              have h2 := hpv.2
              (rw [(hTQ.so hO).params_have_types] at h2 <;> try twf)
              simp at h2
            | nil =>
              simp only [Bool.and_eq_true] at hpv
              have hw := hpv.1
              (rw [(hTQ.so hO).has_type] at hw <;> try twf)
              cases w <;> simp at hw
              next i => exact ⟨i, by simp [hO.resolve_all]⟩
        · cases hfs
      · cases h
    · cases h
  | _ => simp at h

/-- The typing of the values of the datatype `s'` whose only constructor is `c`, of an integer
field, is well-founded, where the sorts of the program are those of datatypes `D`, without
invariants. -/
theorem wrap_wf {O : Oracle} (hO : O.Sound) {D : List Data} {Q : Program} (hPD : ProgData D Q)
    {c s' : Id} (hc : wrapCtorsOk Q c s' = true) (E : Env) (v : Value) :
    O.WF (.has_type Q E v (.ADTType s' [])) := by
  cases v
  case ADTV c0 tps vs =>
    cases Q with
    | Program fns cs ss is eqs ft =>
    apply wf_adt
    intro c1 s2 fields s3 tparams inv eqf hl hsort hs _
    subst hs
    obtain ⟨d, i, fs, hfc⟩ := hPD.2 c0 _ hl
    obtain ⟨⟨ps, hlc, -⟩, hls⟩ := hPD.1 c0 d i fs hfc
    rw [hlc] at hl
    cases hl
    rw [hls] at hsort
    cases hsort
    obtain ⟨hmem, -⟩ := Inox.Simplified.lookup_ctor_mem hlc
    have hcc := List.all_eq_true.mp hc _ hmem
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hcc
    obtain ⟨-, hfs⟩ := hcc
    split at hfs
    · next x =>
      have hw : O.WF (.params_have_types (.Program fns cs ss is eqs ft)
          (.Env (bind_types [] [] (env_types E)) []) vs [.Param x .IntegerType]) := by
        cases vs with
        | nil => wf_leaf
        | cons w ws =>
          exact wf_params_cons (hO.det_answer (by wf_leaf)) fun _ => by
            cases ws <;> wf_leaf
      exact ⟨_, hO.det_answer hw, fun _ f hf => by cases hf⟩
    · cases hfs
  all_goals wf_leaf

/-- A value of a sort of the program of Logos that its program types is lowered from its `upV`,
which is of the sort of the input that `M` matches with it, at type arguments that resolve to
those that `M` gives. -/
theorem up_typed (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) (hM : dataLinkCheck R L Q M = true) :
    ∀ n, UpIH O R L M C Cd Q n
  | 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, s, Ts, s', E, E', args, hm, hres, h => by
    have hc := List.all_eq_true.mp hM _ hm
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨-, hsQ⟩, hsI⟩ := hc
    cases Q with
    | Program fns cs ss is eqs ft =>
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ADTV c'' tps' vs =>
      simp only at h
      split at h
      · next c1 s2 fields' hlc =>
        split at h
        · next s3 tparams inv eq hls =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
          simp only [Inox.Simplified.sortsOf, hls, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at hsQ
          obtain ⟨-, rfl⟩ := hsQ
          obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
          cases hk
          split at hsI
          · next s4 tps4 eq4 hls4 =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsI
            obtain ⟨⟨rfl, hlen⟩, hcs⟩ := hsI
            have hcc := hcs _ hmem
            simp only [bne_self_eq_false, Bool.false_or] at hcc
            split at hcc
            · next c hpre =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcc
              obtain ⟨⟨hκ, hA⟩, hcc⟩ := hcc
              have hA' := Inox.Lowered.tyEq_eq _ _ _ hA
              simp only [Ty.ADTType.injEq, true_and] at hA'
              split at hcc
              · next c0 s0 fs hlc0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                obtain ⟨⟨⟨rfl, rfl⟩, hl⟩, hfs⟩ := hcc
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                have hfs' : ((fs.zip fields').all fun
                    | (.Param _ T, .Param _ T') =>
                      fieldPair R.funs M (O.resolve (env_types
                        (.Env (bind_types tps4 args (env_types E)) [])) T) T') = true := by
                  rw [List.all_eq_true]
                  intro p hp
                  have := List.all_eq_true.mp hfs p hp
                  obtain ⟨⟨_, T⟩, ⟨_, T'⟩⟩ := p
                  simp only [Bool.and_eq_true] at this ⊢
                  show fieldPair R.funs M (O.resolve (bind_types tps4 args (env_types E)) T) T' = true
                  rw [resolve_inst hO tps4 args (env_types E) this.1, hres]
                  exact this.2
                obtain ⟨a, c, d, e⟩ := up_fields hO hTW hTQ (Q := .Program fns cs ss is eqs ft)
                  (up_typed hO hTW hTQ hM n) fs fields' vs
                  (.Env (bind_types tps4 args (env_types E)) []) (.Env [] [])
                  hvs (by simpa using hl) hfs'
                  (by simpa [bind_types] using hpv)
                simp only [upV, hpre, Option.getD_some]
                refine ⟨?_, .adt hκ c, ?_, by simp only [has_closure]; exact e⟩
                · simp only [InputRead.program] at a ⊢
                  refine hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => ?_)
                  have ha := hqa.2 _ _ (hTW.det_params hO a)
                  simp [Oracle.rhsWith, hlc0, hls4, hA', hres, ha]
                · have hT : L.sortTargs s0 = Ts := by
                    rw [← hA']
                    simp [Link.targs, Link.sortTargs, hpre, hlc0]
                    rfl
                  have hK : (L.sig R).kinds c0 = some (s0, erase_all Ts,
                      (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs).map
                        fieldKindOf) := by
                    have hn : noFnParams
                        (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs) :=
                      subst_nfn (by rw [← hT]; exact instTargs_nfn L s0)
                        (instTy_of_zip (by simpa using hl) hfs)
                    simp only [Link.sig, hκ, hlc0, Link.instTargs, Link.instFields, hls4, hT]
                    rw [← fieldKinds_nfn L R hn]
                    cases tps4 with
                    | nil =>
                      cases Ts with
                      | nil => rfl
                      | cons => simp at hlen
                    | cons => rfl
                  rw [show env_types (Env.Env (bind_types tps4 args (env_types E)) []) =
                      bind_types tps4 args (env_types E) from rfl,
                    fieldKinds_inst hO tps4 args (env_types E) fs fields' (by simpa using hl) hfs,
                    hres] at d
                  rw [hA']
                  exact .data hK d
              · cases hcc
            · cases hcc
          · cases hsI
        · cases h
      · cases h
    | _ => simp at h
end Up

end Inox.Joined
