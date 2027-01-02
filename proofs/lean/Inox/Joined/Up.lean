/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ElemLow
public import Inox.Joined.PurePred
public import Inox.Lowered.TypingOf
public import Inox.Lowered.Typed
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


namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

theorem prim_noClo {v : Value} (h : IsPrim v = true) : contains_function v = false := by
  cases v <;> simp_all [IsPrim, contains_function]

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
of `fs` inlined (`inlPred`). A value of the innermost type is of the chain where it
holds. -/
def chainPred (fs : List FunDef) (y : Id) : Ty → Expr → Expr
  | .RefinementType y0 T p0, p =>
    .Not (.Implies (substVar y0 (.Variable y) (chainPred fs y0 T p0)) (.Not (inlPred fs y p)))
  | _, p => inlPred fs y p

/-- `{y | p}` of `T` is a chain of refinements of a type of `npTy` by predicates on the value
alone, once the calls of the functions of `fs` are inlined (`inlCall`). -/
def chainPure (fs : List FunDef) (y : Id) : Ty → Expr → Bool
  | .RefinementType y0 T p0, p => (inlCall fs 8 y p).isSome && chainPure fs y0 T p0
  | T, p => npTy false T && (inlCall fs 8 y p).isSome

theorem chainPure_inl {fs : List FunDef} {y : Id} {T : Ty} {p : Expr}
    (h : chainPure fs y T p = true) : (inlCall fs 8 y p).isSome = true := by
  unfold chainPure at h
  split at h <;> simp only [Bool.and_eq_true] at h
  · exact h.1
  · exact h.2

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
  | T, y, p, h => by
    by_cases hT : ∃ y0 T0 p0, T = .RefinementType y0 T0 p0
    · obtain ⟨y0, T0, p0, rfl⟩ := hT
      simp only [chainPure, Bool.and_eq_true] at h
      simp only [chainPred]
      exact .not (.implies (pure_substVar_var (chainPred_pure h.2)) (.not (inlPred_pure h.1)))
    · rw [chainPred_other fun y0 T0 p0 h => hT ⟨y0, T0, p0, h⟩]
      exact inlPred_pure (chainPure_inl h)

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

/-- The constructor of the input, and the instance of its sort, that `κ` matches with the constructor
`c'` of Logos. -/
def Link.ctorPre (L : Link) (c' : Id) : Option (Id × Id) := (L.κ.find? (·.2 == c')).map (·.1)

mutual
/-- The value of the input that is lowered to the value `v` of the query: its constructors are
those that `κ` matches with those of `v`, of the type arguments that `A` gives of them. -/
def upV (L : Link) (A : Id → List Ty) : Value → Value
  | .ADTV c' _ vs => .ADTV (((L.ctorPre c').map Prod.fst).getD c') (erase_all (A c')) (upVs L A vs)
  | v => v
/-- `upV` of each value. -/
def upVs (L : Link) (A : Id → List Ty) : List Value → List Value
  | [] => []
  | v :: vs => upV L A v :: upVs L A vs
end


/-- The predicate `e`, where it is a conjunction or an assumption, with its assumptions as
conjunctions, `¬(a → ¬b)`: it holds where `e` does (`eval_normTop`), and Logos takes conjunctions
of its fields' refinements, not assumptions. -/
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

/-- The types of the components of tuples of a field of the input and of the field of Logos it is
matched with: each the same primitive type (`setElemPair`), or tuples of such types, at any depth.
The lowering keeps the values of these tuples as they are. -/
def scalarTupPairs : List Ty → List Ty → Bool
  | [], [] => true
  | .TupleType As :: Ts, .TupleType As' :: Ts' => scalarTupPairs As As' && scalarTupPairs Ts Ts'
  | T :: Ts, T' :: Ts' => setElemPair T T' && scalarTupPairs Ts Ts'
  | _, _ => false

/-- The type `T` of a field of the input, of which the type parameters are the type arguments, and
the type `T'` of the field of Logos it is matched with: both the same primitive type, sets of the
same primitive type (`setElemTy`), maps of the same primitive types, tuples of such
components (`scalarTupPairs`), a sort of type arguments and a sort that `M` matches, or
refinements of such types by the same predicate on the value alone. -/
def fieldPair (F : List FunDef) (M : List (Id × List Ty × Id)) : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | .RealType, .RealType | .StringType, .StringType => true
  | .BVType sg w, .BVType sg' w' => sg == sg' && w == w'
  | .SetType A, .SetType A' => setElemPair A A'
  | .MapType A B, .MapType A' B' => setElemPair A A' && setElemPair B B'
  | .TupleType Ts, .TupleType Ts' => scalarTupPairs Ts Ts'
  | .ADTType s Ts, .ADTType s' [] =>
    M.any fun (a, Us, b) => a == s && tyEq 100 (.ADTType s Ts) (.ADTType a Us) && b == s'
  | .RefinementType y T p, .RefinementType y' T' p' =>
    y == y' && Inox.Lowered.exprEq 100 p p' && Inox.Input.pureExprCheck y p &&
      fieldPair F M T T' ||
    -- a refinement, maybe of a chain of refinements, matched with a refinement of its base by the
    -- conjunction of their predicates, with their assumptions as conjunctions
    -- (and the calls of the functions of `F` in the predicates inlined)
    y == y' && (inlCall F 8 y p).isSome && Inox.Input.pureExprCheck y p' &&
      Inox.Lowered.exprEq 100 (normTop (chainPred F y T p)) p' && match T with
      | .RefinementType y0 T0 p0 => chainPure F y0 T0 p0 &&
        fieldPair F M T (.RefinementType y0 T' (chainPred F y0 T0 p0))
      | _ => fieldPair F M T T'
  | _, _ => false

/-- The type arguments of the value of the input that is lowered to a value of the constructor
`c'` of Logos: those of the instance that `κ` matches with `c'`. -/
def Link.targs (L : Link) (c' : Id) : List Ty :=
  match L.ctorPre c' with
  | some (_, i) => L.sortTargs i
  | none => []

/-- The constructors of the datatype `s'` of the program `P` of Logos are the constructor `c`, of a
single integer field. -/
def wrapCtorsOk (P : Program) (c s' : Id) : Bool :=
  (Inox.Simplified.ctorsOf P).all fun
    | .Constructor c1 s1 fs => s1 != s' || (c1 == c && fs matches [.Param _ .IntegerType])

/-- Each datatype that wraps the integers of a type parameter has a constructor that wraps the
integers in `P`, so that `P` counts no number of its values (`noCount_wrapKeys`). -/
def wrapKeysCheck (L : Link) (P : Program) : Bool :=
  L.τs.all fun (_, s) => (Inox.Simplified.ctorsOf P).any fun
    | .Constructor _ s1 fs => s1 == s && fs matches [.Param _ .IntegerType]

theorem noCount_wrapKeys {L : Link} {P : Program} (h : wrapKeysCheck L P = true) {s : Id}
    (hs : L.τs.any (·.2 == s) = true) (tps : List Ty) : NoCount P (.ADTType s tps) := by
  obtain ⟨⟨a, s0⟩, hm, he⟩ := List.any_eq_true.mp hs
  simp only [beq_iff_eq] at he; subst he
  have h1 := List.all_eq_true.mp h _ hm
  obtain ⟨⟨c, s1, fs⟩, hc, hf⟩ := List.any_eq_true.mp h1
  cases P with
  | Program fns cs ss is fe ft =>
  simp only [Inox.Simplified.ctorsOf] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨rfl, hf⟩ := hf
  split at hf
  · exact noCount_wrap hc
  · cases hf

/-- The datatypes of the wrappers of the type parameters of the input have only these wrappers
as constructors. -/
def wrapCtorsCheck (L : Link) (P : Program) : Bool :=
  L.τ.all fun (a, c) => match L.τs.lookup a with
    | some s' => wrapCtorsOk P c s'
    | none => true

/-- The datatypes of the wrappers of the type parameters of the input have only these wrappers
as constructors (`wrapCtorsCheck`), and have them (`wrapKeysCheck`). -/
def wrapLinkCheck (L : Link) (P : Program) : Bool :=
  wrapCtorsCheck L P && wrapKeysCheck L P

theorem wrapLinkCheck.ctors {L : Link} {P : Program} (h : wrapLinkCheck L P = true) :
    wrapCtorsCheck L P = true := by
  simp only [wrapLinkCheck, Bool.and_eq_true] at h; exact h.1

theorem wrapLinkCheck.keys {L : Link} {P : Program} (h : wrapLinkCheck L P = true) :
    wrapKeysCheck L P = true := by
  simp only [wrapLinkCheck, Bool.and_eq_true] at h; exact h.2

/-- The sort `s` of the input, at the type arguments `Ts`, of `argTys`, is lowered to the sort `s'` of
the program `P` of Logos: it has as many type parameters, `s'` has none, and each constructor of `s'`
is matched by `κ` with a constructor of `s`, of these type arguments (`targs`), with fields of the
types that `fieldPair` matches with theirs once the type parameters are the type arguments, and of the
kinds of the names of these types. The sort may have an invariant, which the values of `s'` may not
satisfy. -/
def dataEntry (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    Id × List Ty × Id → Bool
  | (s, Ts, s') =>
    argTys Ts &&
    (match lookup_sort (Inox.Simplified.sortsOf P) s' with
      | .Ok (.Sort s0 tps _ _) => s0 == s' && tps.isEmpty
      | _ => false) &&
    match lookup_sort R.sorts s with
    | .Ok (.Sort s0 tps _ _) => s0 == s && tps.length == Ts.length &&
      (Inox.Simplified.ctorsOf P).all fun
        | .Constructor c'' s2 fs' => s2 != s' || match L.ctorPre c'' with
          | some (c, i) => L.κ.lookup (c, i) == some c'' &&
            L.nm s (erase_all Ts) == i && L.srt i == s &&
            tyEq 100 (.ADTType s (L.targs c'')) (.ADTType s Ts) &&
            match lookup_ctor R.ctors c with
            | .Ok (.Constructor c0 s0 fs) => c0 == c && s0 == s && fs.length == fs'.length &&
              L.plainKinds i (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs) &&
              (fs.zip fs').all fun
                | (.Param _ T, .Param _ T') =>
                  fieldPair R.funs M (Inox.Simplified.substTy (tps.zip Ts) T) T'
            | _ => false
          | none => false
    | _ => false

/-- The invariant of the sort `s` of the input, or none where it has none. -/
def invFnOf (R : InputRead) (s : Id) : Option Id :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort _ _ inv _) => inv
  | _ => none

/-- The sort of the input of `q` has no invariant, and is lowered to a sort of the program `P` of Logos
(`dataEntry`). -/
def dataPairOk (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id))
    (q : Id × List Ty × Id) : Bool :=
  dataEntry R L P M q && (invFnOf R q.1).isNone

/-- The type `T` of the input is a sort with the invariant `f`, whose values are lowered to those of the
sort `s'` of the program `P` of Logos (`dataEntry`), with fields of the sorts of `M`. -/
def invSortOk (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    Ty × Id × Id → Bool
  | (.ADTType s Ts, f, s') => invFnOf R s == some f && dataEntry R L P M (s, Ts, s')
  | _ => false

/-- `dataPairOk` of each sort of `M`. -/
def dataLinkCheck (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    Bool :=
  M.all (dataPairOk R L P M)

/-- The sorts of the input among `M` whose values are those of their datatypes of Logos: all of them, or
else those that remain once those that `dataPairOk` refuses are dropped, and in turn those whose fields are
of these, such as a datatype with an invariant and the lists of its values. -/
def keptPairs (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    List (Id × List Ty × Id) :=
  if dataLinkCheck R L P M then M else
  let M' := (List.range 8).foldl (fun M _ => M.filter (dataPairOk R L P M)) M
  if dataLinkCheck R L P M' then M' else []

theorem keptPairs_ok (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    dataLinkCheck R L P (keptPairs R L P M) = true := by
  unfold keptPairs
  split
  · assumption
  · simp only []
    split
    · assumption
    · rfl

theorem erase_all_mem : ∀ {Vs : List Ty} {U : Ty}, U ∈ erase_all Vs → ∃ V ∈ Vs, U = erase V
  | [], _, h => by simp [erase_all] at h
  | V :: Vs, U, h => by
    rw [erase_all] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨V, by simp, rfl⟩
    · obtain ⟨W, hW, rfl⟩ := erase_all_mem h
      exact ⟨W, by simp [hW], rfl⟩

theorem fieldPair_nfn {F : List FunDef} {M : List (Id × List Ty × Id)} : ∀ {T T' : Ty},
    fieldPair F M T T' = true → isFnTy T = false
  | .RefinementType _ T _, T', h => by
    cases T' with
    | RefinementType _ T' _ =>
      simp only [isFnTy]
      simp only [fieldPair, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · exact fieldPair_nfn h.2
      · have h := h.2
        split at h
        · rw [Bool.and_eq_true] at h
          exact fieldPair_nfn h.2
        · exact fieldPair_nfn h
    | _ => simp [fieldPair] at h
  | .FunctionType _ _, T', h | .PiType _ _, T', h => by cases T' <;> simp [fieldPair] at h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .TypeParameter _, _, _ | .TupleType _, _, _ | .SetType _, _, _
  | .BagType _, _, _ | .MapType _ _, _, _ | .ADTType _ _, _, _ | .PropType, _, _
  | .SigmaType _ _, _, _ => rfl

/-- Fields that `fieldPair` matches with those of Logos have no function types. -/
theorem noFnParams_of_zip {F : List FunDef} {M : List (Id × List Ty × Id)} {σ : List (Id × Ty)} :
    ∀ {fs fs' : List Param}, fs.length = fs'.length →
    ((fs.zip fs').all fun
      | (.Param _ T, .Param _ T') => fieldPair F M (Inox.Simplified.substTy σ T) T') = true →
    noFnParams (Inox.Simplified.substParams σ fs)
  | [], _, _, _, f, T, hm => by simp [Inox.Simplified.substParams] at hm
  | .Param g U :: fs, .Param _ _ :: fs', hl, h, f, T, hm => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [Inox.Simplified.substParams, List.mem_cons, Param.Param.injEq] at hm
    rcases hm with ⟨-, rfl⟩ | hm
    · exact fieldPair_nfn h.1
    · exact noFnParams_of_zip (by simpa using hl) h.2 f T hm
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- The refinements of the type arguments don't change which fields are of function types. -/
theorem noFnParams_erase {tps : List Id} {Us : List Ty} : ∀ {fs : List Param},
    noFnParams (Inox.Simplified.substParams (tps.zip Us) fs) →
      noFnParams (Inox.Simplified.substParams (tps.zip (erase_all Us)) fs)
  | [], _, _, _, hm => by simp [Inox.Simplified.substParams] at hm
  | .Param g U :: fs, h, f, T, hm => by
    simp only [Inox.Simplified.substParams] at h hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      rw [isFnTy_substTy_erase]
      exact h g _ (.head _)
    · exact noFnParams_erase (fun f T hm => h f T (.tail _ hm)) f T hm

theorem isArrow_erase : ∀ {T : Ty}, isFnTy T = false → isArrow (erase T) = false
  | .RefinementType _ T _, h => by
    rw [erase_refinement]; exact isArrow_erase (by simpa [isFnTy] using h)
  | .FunctionType _ _, h | .PiType _ _, h => by simp [isFnTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _
  | .TypeParameter _, _ | .ADTType _ _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _
  | .MapType _ _, _ | .SigmaType _ _, _ => by simp [erase, isArrow]

section Up
variable {O : Oracle} {R : InputRead} {L : Link} {M : List (Id × List Ty × Id)}
  {C : Codes} {Cd : Vals}

theorem upV_prim {A : Id → List Ty} {v : Value} (h : IsPrim v = true) : upV L A v = v := by
  cases v <;> simp_all [IsPrim, upV]

/-- The types of Logos that `fieldPair` matches have no propositions. -/
theorem fieldPair_np {F : List FunDef} : ∀ {T T' : Ty}, fieldPair F M T T' = true →
    npTy false T' = true
  | T, .RefinementType y' T' p', h => by
    cases T with
    | RefinementType y T p =>
      simp only [fieldPair, Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [Bool.and_eq_true] at h
        simpa only [npTy] using fieldPair_np h.2
      · simp only [Bool.and_eq_true] at h
        have h := h.2
        split at h
        · simp only [Bool.and_eq_true] at h
          have := fieldPair_np h.2
          simpa only [npTy] using this
        · simpa only [npTy] using fieldPair_np h
    | _ => simp [fieldPair] at h
  | T, .PropType, h | T, .TypeParameter _, h => by cases T <;> simp [fieldPair] at h
  | _, .IntegerType, _ | _, .BooleanType, _ | _, .UnitType, _ | _, .CharType, _ | _, .RealType, _
  | _, .StringType, _ | _, .BVType _ _, _ | _, .FPType _ _, _ | _, .RoundingModeType, _
  | _, .ADTType _ _, _ | _, .TupleType _, _ | _, .SetType _, _ | _, .BagType _, _
  | _, .MapType _ _, _ | _, .FunctionType _ _, _ | _, .PiType _ _, _ | _, .SigmaType _ _, _ => rfl

/-- A value of the query is the same to a predicate as the value of the input that is lowered to
it. -/
theorem upV_alike {A : Id → List Ty} {v : Value} : Alike (upV L A v) v := by
  cases v <;> first
    | (refine .inl ?_; simp only [upV]; done)
    | (refine .inr ⟨?_, trivial⟩; simp only [upV]; trivial)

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

/-- Type arguments of `argTys` resolve to themselves at the top of the input, where no type
binding binds their type parameters. -/
theorem resolve_argTys (hO : O.Sound) {Ts : List Ty}
    (h : argTys Ts = true) : O.resolve_all [] Ts = Ts :=
  Inox.Lowered.resolve_all_unbound_nil hO (argTys_unbound h)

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
/-- A type, in the environment that binds the type parameters `tps` to `args`, resolves to the type
where they are the types that `args` resolve to. -/
theorem resolve_inst (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ T : Ty, O.resolve (bind_types tps args tenv) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T
  | .TypeParameter a => by
    rw [hO.resolve]
    exact lookup_bind hO tenv a tps args
  | .ADTType _ Ts | .TupleType Ts => by
    rw [hO.resolve]
    simp only [Inox.Simplified.substTy, resolve_insts hO tps args tenv Ts]
  | .SetType T | .BagType T | .RefinementType _ T _ => by
    rw [hO.resolve]
    simp only [Inox.Simplified.substTy, resolve_inst hO tps args tenv T]
  | .MapType K V => by
    rw [hO.resolve]
    simp only [Inox.Simplified.substTy, resolve_inst hO tps args tenv K,
      resolve_inst hO tps args tenv V]
  | .FunctionType Ts U => by
    rw [hO.resolve]
    simp only [Inox.Simplified.substTy, resolve_insts hO tps args tenv Ts,
      resolve_inst hO tps args tenv U]
  | .PiType ps U | .SigmaType ps U => by
    rw [hO.resolve]
    simp only [Inox.Simplified.substTy, resolve_instPs hO tps args tenv ps,
      resolve_inst hO tps args tenv U]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]; rfl
theorem resolve_insts (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ Ts : List Ty, O.resolve_all (bind_types tps args tenv) Ts =
        Inox.Simplified.substTys (tps.zip (O.resolve_all tenv args)) Ts
  | [] => by rw [hO.resolve_all]; rfl
  | T :: Ts => by
    rw [hO.resolve_all]
    simp only [resolve_inst hO tps args tenv T, resolve_insts hO tps args tenv Ts]
    rfl
theorem resolve_instPs (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ ps : List Param, O.resolve_params (bind_types tps args tenv) ps =
        Inox.Simplified.substPs (tps.zip (O.resolve_all tenv args)) ps
  | [] => by rw [hO.resolve_params]; rfl
  | .Param f T :: ps => by
    rw [hO.resolve_params]
    simp only [resolve_inst hO tps args tenv T, resolve_instPs hO tps args tenv ps]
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
def fieldKindIn (O : Oracle) (nm : Id → List Ty → Id) (tenv : List TypeBinding) : Param → LK
  | .Param _ T => fieldKindOfTy nm (O.resolve tenv T)

theorem fieldKindOfTy_erase (nm : Id → List Ty → Id) :
    ∀ U : Ty, fieldKindOfTy nm (erase U) = fieldKindOfTy nm U
  | .RefinementType x u p => by
    simp only [erase_refinement, fieldKindOfTy]
    exact fieldKindOfTy_erase nm u
  | .ADTType s Us => by rw [erase_adt]; simp only [fieldKindOfTy, erase_all_erase_all]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .TypeParameter _ => rfl

mutual
theorem erase_subst (tps : List Id) (Us : List Ty) : ∀ T : Ty,
    erase (Inox.Simplified.substTy (tps.zip Us) T) =
      erase (Inox.Simplified.substTy (tps.zip (erase_all Us)) T)
  | .TypeParameter a => by
    simp only [Inox.Simplified.substTy]
    rw [lookup_zip_erase]
    cases (tps.zip Us).lookup a <;> simp [erase_erase]
  | .ADTType s Ts => by
    simp only [Inox.Simplified.substTy, erase_adt]
    rw [erase_substs tps Us Ts]
  | .TupleType Ts => by
    simp only [Inox.Simplified.substTy, erase, erase_substs tps Us Ts]
  | .SetType T => by simp only [Inox.Simplified.substTy, erase, erase_subst tps Us T]
  | .BagType T => by simp only [Inox.Simplified.substTy, erase, erase_subst tps Us T]
  | .MapType A B => by
    simp only [Inox.Simplified.substTy, erase, erase_subst tps Us A, erase_subst tps Us B]
  | .FunctionType Ts U => by
    simp only [Inox.Simplified.substTy, erase, erase_substs tps Us Ts, erase_subst tps Us U]
  | .RefinementType _ T _ => by
    simp only [Inox.Simplified.substTy, erase, erase_subst tps Us T]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
  | .PiType ps U => by
    simp only [Inox.Simplified.substTy, erase, erase_substPs tps Us ps, erase_subst tps Us U]
  | .SigmaType ps U => by
    simp only [Inox.Simplified.substTy, erase, erase_substPs tps Us ps, erase_subst tps Us U]
theorem erase_substPs (tps : List Id) (Us : List Ty) : ∀ ps : List Param,
    erase_params (Inox.Simplified.substPs (tps.zip Us) ps) =
      erase_params (Inox.Simplified.substPs (tps.zip (erase_all Us)) ps)
  | [] => rfl
  | .Param _ T :: ps => by
    simp only [Inox.Simplified.substPs, erase_params, erase_subst tps Us T, erase_substPs tps Us ps]
theorem erase_substs (tps : List Id) (Us : List Ty) : ∀ Ts : List Ty,
    erase_all (Inox.Simplified.substTys (tps.zip Us) Ts) =
      erase_all (Inox.Simplified.substTys (tps.zip (erase_all Us)) Ts)
  | [] => rfl
  | T :: Ts => by
    simp only [Inox.Simplified.substTys, erase_all_cons, erase_subst tps Us T,
      erase_substs tps Us Ts]
end

theorem fieldKindOfTy_subst_erase (nm : Id → List Ty → Id) (tps : List Id) (Ts : List Ty)
    (T : Ty) :
    fieldKindOfTy nm (Inox.Simplified.substTy (tps.zip (erase_all Ts)) T) =
      fieldKindOfTy nm (Inox.Simplified.substTy (tps.zip Ts) T) := by
  cases T with
  | TypeParameter a =>
    simp only [Inox.Simplified.substTy]
    rw [lookup_zip_erase]
    cases (tps.zip Ts).lookup a <;> simp [fieldKindOfTy_erase]
  | RefinementType _ T _ =>
    simp only [Inox.Simplified.substTy, fieldKindOfTy]
    exact fieldKindOfTy_subst_erase nm tps Ts T
  | ADTType s Us =>
    simp only [Inox.Simplified.substTy, fieldKindOfTy]
    rw [erase_substs tps Ts Us]
  | _ => simp only [Inox.Simplified.substTy, fieldKindOfTy]

/-- The kinds of the fields `fs`, in the environment that binds the type parameters `tps` to
`args`, are those of the fields at the type arguments that `args` resolve to, without their
refinements. -/
theorem fieldKinds_inst (hO : O.Sound) (nm : Id → List Ty → Id) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ fs : List Param,
      fs.map (fieldKindIn O nm (bind_types tps args tenv)) =
        (Inox.Simplified.substParams (tps.zip (erase_all (O.resolve_all tenv args))) fs).map
          (fieldKindOf nm)
  | [] => rfl
  | .Param f T :: fs => by
    simp only [List.map_cons, Inox.Simplified.substParams, fieldKindIn, fieldKindOf,
      resolve_inst hO tps args tenv T, fieldKindOfTy_subst_erase]
    rw [fieldKinds_inst hO nm tps args tenv fs]

/-- The induction hypothesis of `up_field`: values of the query of smaller sizes of a sort that
`M` matches are lowered from their `upV`, of the sort of the input at the type arguments. -/
def UpIH (O : Oracle) (R : InputRead) (L : Link) (M : List (Id × List Ty × Id))
    (C : Codes) (Cd : Vals) (Q : Program) (n : Nat) (CT : DCodes) : Prop :=
  ∀ v, sizeOf v < n → ∀ s Ts s' E E' args, (s, Ts, s') ∈ M →
    O.resolve_all (env_types E) args = Ts → O.has_type Q E' v (.ADTType s' []) = true →
      O.has_type R.program E (upV L L.targs v) (.ADTType s args) = true ∧
      VK (L.sig R).cmap C (.data (L.nm s (erase_all Ts))) (upV L L.targs v) v CT ∧
      Has (L.sig R).kinds Cd (.data (L.nm s (erase_all Ts))) (upV L L.targs v) ∧
      contains_function (upV L L.targs v) = false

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
    rw [hc _ fun z hz => hxs z (mem_without_functions.mp hz).1, distinct_values_prims hO hxs]

theorem setElemPair_spec {U U' : Ty} (h : setElemPair U U' = true) :
    U = U' ∧ setElemTy U' = true := by
  cases U <;> simp only [setElemPair] at h <;> cases U' <;> simp_all [setElemTy]

theorem fieldPair_of_setElemTy {F : List FunDef} {U : Ty} (h : setElemTy U = true) :
    fieldPair F M U U = true := by
  cases U <;> simp_all [setElemTy, fieldPair]

/-- A pair of component types that `scalarTupPairs` accepts: matched by `fieldPair`, and a primitive
type of Logos or a tuple of such. -/
theorem scalarTupPairs_cons {F : List FunDef} {S S' : Ty} {Ss Ss' : List Ty}
    (h : scalarTupPairs (S :: Ss) (S' :: Ss') = true) :
    fieldPair F M S S' = true ∧ scalarTupPairs Ss Ss' = true ∧
      (setElemPair S S' = true ∨ ∃ Bs Bs', S = .TupleType Bs ∧ S' = .TupleType Bs') := by
  by_cases ht : ∃ Bs Bs', S = .TupleType Bs ∧ S' = .TupleType Bs'
  · obtain ⟨Bs, Bs', rfl, rfl⟩ := ht
    simp only [scalarTupPairs, Bool.and_eq_true] at h
    exact ⟨by simpa [fieldPair] using h.1, h.2, .inr ⟨_, _, rfl, rfl⟩⟩
  · have h' : setElemPair S S' = true ∧ scalarTupPairs Ss Ss' = true := by
      cases S <;> cases S' <;> simp_all [scalarTupPairs]
    obtain ⟨hA0, hA⟩ := setElemPair_spec h'.1
    exact ⟨by rw [hA0]; exact fieldPair_of_setElemTy hA, h'.2, .inl h'.1⟩

/-- Primitive types of `setElemTy`, or tuples of such types, at any depth. -/
def scalarTups : List Ty → Bool
  | [] => true
  | .TupleType As :: Ts => scalarTups As && scalarTups Ts
  | T :: Ts => setElemTy T && scalarTups Ts

theorem scalarTups_cons {T : Ty} {Ts : List Ty} (h : scalarTups (T :: Ts) = true) :
    scalarTups Ts = true ∧ (setElemTy T = true ∨ ∃ As, T = .TupleType As ∧ scalarTups As = true) := by
  by_cases ht : ∃ As, T = .TupleType As
  · obtain ⟨As, rfl⟩ := ht
    simp only [scalarTups, Bool.and_eq_true] at h
    exact ⟨h.2, .inr ⟨As, rfl, h.1⟩⟩
  · have h' : setElemTy T = true ∧ scalarTups Ts = true := by
      cases T <;> simp_all [scalarTups]
    exact ⟨h'.2, .inl h'.1⟩

/-- The pairs of types that `scalarTupPairs` accepts are the same types, of `scalarTups`. -/
theorem scalarTupPairs_eq : ∀ (Ts Ts' : List Ty), scalarTupPairs Ts Ts' = true →
    Ts = Ts' ∧ scalarTups Ts = true
  | [], [], _ => ⟨rfl, by simp [scalarTups]⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [scalarTupPairs] at h
  | T :: Ts, T' :: Ts', h => by
    by_cases ht : ∃ As As', T = .TupleType As ∧ T' = .TupleType As'
    · obtain ⟨As, As', rfl, rfl⟩ := ht
      simp only [scalarTupPairs, Bool.and_eq_true] at h
      obtain ⟨rfl, h1⟩ := scalarTupPairs_eq As As' h.1
      obtain ⟨rfl, h2⟩ := scalarTupPairs_eq Ts Ts' h.2
      simp only [scalarTups, h1, h2, Bool.and_self, and_true]
    · have h' : setElemPair T T' = true ∧ scalarTupPairs Ts Ts' = true := by
        cases T <;> cases T' <;> simp_all [scalarTupPairs]
      obtain ⟨rfl, hA⟩ := setElemPair_spec h'.1
      obtain ⟨rfl, h2⟩ := scalarTupPairs_eq Ts Ts' h'.2
      refine ⟨rfl, ?_⟩
      cases T <;> simp_all [scalarTups, setElemTy]

/-- The types of `scalarTups` have no refinements. -/
theorem scalarTups_erase : ∀ (Ts : List Ty), scalarTups Ts = true → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    obtain ⟨h1, h2⟩ := scalarTups_cons h
    simp only [erase_all, scalarTups_erase Ts h1, List.cons.injEq, and_true]
    rcases h2 with h2 | ⟨As, rfl, h3⟩
    · cases T <;> simp_all [setElemTy, erase]
    · simp only [erase, scalarTups_erase As h3]

theorem map_keys_prims : ∀ {xs : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ xs → IsPrim a = true) → ∀ x ∈ map_keys xs, IsPrim x = true
  | [], _, x, hx => by simp [map_keys] at hx
  | .MapEntry a b :: xs, h, x, hx => by
    simp only [map_keys, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h _ b (by simp)
    · exact map_keys_prims (fun a' b' hm => h a' b' (List.mem_cons_of_mem _ hm)) x hx

theorem up_field (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) {n : Nat} (ih : UpIH O R L M C Cd Q n CT) :
    ∀ (m : Nat) (T T' : Ty) (v : Value) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
      sizeOf v < n → fieldPair R.funs M (O.resolve (env_types E) T) T' = true →
      O.has_type Q E' v T' = true →
        O.has_type R.program E (upV L L.targs v) T = true ∧
          VK (L.sig R).cmap C (fieldKindOfTy L.nm (O.resolve (env_types E) T)) (upV L L.targs v) v
            CT ∧
          Has (L.sig R).kinds Cd (fieldKindOfTy L.nm (O.resolve (env_types E) T)) (upV L L.targs v) ∧
          contains_function (upV L L.targs v) = false
  | 0, _, _, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, T', v, E, E', hm, hsz, hp, h => by
    rw [hO.resolve] at hp
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact ⟨by rw [(hTW.so hO).has_type] <;> (first | twf | rfl), (by rw [hO.resolve]; exact ⟨⟨_, rfl⟩, rfl⟩), (by rw [hO.resolve]; exact .int _), by simp [upV, contains_function]⟩
    | BooleanType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact ⟨by rw [(hTW.so hO).has_type] <;> (first | twf | rfl), (by rw [hO.resolve]; exact ⟨⟨_, rfl⟩, rfl⟩), (by rw [hO.resolve]; exact .bool _), by simp [upV, contains_function]⟩
    | RealType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      refine ⟨?_, (by rw [hO.resolve]; exact ⟨⟨_, _, rfl, by simpa [RealOk] using h⟩, rfl⟩), ?_, by simp [upV, contains_function]⟩
      · (rw [(hTW.so hO).has_type] <;> try twf)
        simpa [upV] using h
      · rw [hO.resolve]
        exact .real (by simpa using h)
    | StringType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      refine ⟨?_, (by rw [hO.resolve]; exact vk_any.mpr (.prim rfl)), ?_, by simp [upV, contains_function]⟩
      · (rw [(hTW.so hO).has_type] <;> try twf)
        simpa [upV] using h
      · rw [hO.resolve]
        exact .any _
    | BVType sg w =>
      cases T' <;> simp [fieldPair] at hp
      obtain ⟨rfl, rfl⟩ := hp
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      refine ⟨?_, (by rw [hO.resolve]; exact vk_any.mpr (.prim rfl)), ?_, by simp [upV, contains_function]⟩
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
        have hup : upV L L.targs (.SetV b xs) = .SetV b xs := by simp [upV]
        rw [hup]
        refine ⟨?_, (by rw [hO.resolve]; exact any_set_prims fun x hx' => (hx x hx').1), ?_, by
          simpa only [contains_function, any_no_closure_iff] using fun x hx' => prim_noClo (hx x hx').1⟩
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
        have hup : upV L L.targs (.MapV kt vt xs d) = .MapV kt vt xs d := by simp [upV]
        rw [hup]
        refine ⟨?_, (by
          rw [hO.resolve]
          exact any_map_prims (fun a b hab => ⟨(hx a b hab).1.1, (hx a b hab).2.1⟩) hdd.1), ?_, by
          simp only [contains_function, Bool.or_eq_false_iff, any_no_closure_map_iff]
          exact ⟨fun a b hab => ⟨prim_noClo (hx a b hab).1.1, prim_noClo (hx a b hab).2.1⟩, prim_noClo hdd.1⟩⟩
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
        refine ⟨?_, (by rw [hO.resolve]; simp only [hl]; exact h2),
          (by rw [hO.resolve]; simp only [hl]; exact h3), h4⟩
        exact hTW.detC _ _ ((hTW.det_has_type hO h1).of_rhs fun qa =>
          Oracle.rhsWith_tparam qa (env := E) hl)
      · cases T' <;> simp [fieldPair] at hp
    | ADTType s args =>
      simp only at hp
      obtain ⟨s', rfl, hmem⟩ := fieldPair_adt hp
      obtain ⟨a, c, d, e⟩ := ih v hsz s _ s' E E' args hmem rfl h
      exact ⟨a, (by rw [hO.resolve]; simpa only [fieldKindOfTy] using c),
        (by rw [hO.resolve]; exact d), e⟩
    | RefinementType y U p =>
      simp only at hp
      have hnpT := fieldPair_np hp
      cases T' with
      | RefinementType y' T'' p' =>
        have hnp := np_of_has_type hO hTQ (by simp) hnpT h
        have hal : Alike v (upV L L.targs v) := upV_alike.symm
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        rw [(hTW.so hO).holds _ _ _ (hTQ.wf h2)] at h2
        simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
        obtain ⟨fuel, w, hf, hw⟩ := h2
        cases E' with
        | Env t' vs' =>
        simp only [env_bind] at hf
        -- the value of the input is of the type that is refined, and the predicate, with its calls
        -- inlined, holds in Logos
        have key : O.has_type R.program E (upV L L.targs v) U = true ∧
            VK (L.sig R).cmap C (fieldKindOfTy L.nm (O.resolve (env_types E) U))
              (upV L L.targs v) v CT ∧
            Has (L.sig R).kinds Cd (fieldKindOfTy L.nm (O.resolve (env_types E) U))
              (upV L L.targs v) ∧ contains_function (upV L L.targs v) = false ∧
            ∀ qa : Question → Bool, ∃ fuel', eval_with O qa R.program true fuel'
              (env_bind E y (upV L L.targs v)) p = .Ok (.BoolV true) := by
          simp only [fieldPair, Bool.or_eq_true] at hp
          rcases hp with hp | hp
          · simp only [Bool.and_eq_true, beq_iff_eq] at hp
            obtain ⟨⟨⟨rfl, he⟩, hpure⟩, hp⟩ := hp
            have := Inox.Lowered.exprEq_eq _ _ _ he
            subst this
            have hpure := Inox.Input.pureExprCheck_sound hpure
            have hw' := holds_true (eval_pure_noprop hpure hnp hf) hw
            subst hw'
            obtain ⟨a, c, d, e⟩ := up_field hO hTW hTQ ih m U T'' v E (.Env t' vs')
              (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hp h1
            refine ⟨a, c, d, e, fun qa => ⟨fuel, ?_⟩⟩
            rw [Inox.Typing.eval_with_pure hpure]
            cases E with
            | Env t vs => exact eval_pure_alike_true hO hpure hal hf
          · -- a refinement, maybe of a chain of refinements, of the conjunction of their
            -- predicates in Logos
            simp only [Bool.and_eq_true, beq_iff_eq] at hp
            obtain ⟨⟨⟨⟨rfl, hpure⟩, hpure'⟩, he⟩, hc⟩ := hp
            have := Inox.Lowered.exprEq_eq _ _ _ he
            subst this
            have hw' := holds_true
              (eval_pure_noprop (Inox.Input.pureExprCheck_sound hpure') hnp hf) hw
            subst hw'
            rw [eval_normTop] at hf
            have hfin : ∀ {fuel : Int} {t' : List TypeBinding} {vs' : List Binding},
                eval O Q true fuel (.Env t' (.Binding y v :: vs')) (inlPred R.funs y p) =
                  .Ok (.BoolV true) →
                ∀ qa : Question → Bool, ∃ fuel', eval_with O qa R.program true fuel'
                  (env_bind E y (upV L L.targs v)) p = .Ok (.BoolV true) := by
              intro fuel t' vs' hb qa
              cases E with
              | Env t vs =>
              exact eval_of_inlCall (fns := R.funs) (cs := R.ctors) (ss := R.sorts)
                (is := R.interps) hO (inlPred_some hpure)
                (eval_pure_alike_true hO (Q' := Q) (t' := t') (vs' := vs') (inlPred_pure hpure) hal hb)
                qa t vs
            split at hc
            · next y0 T0 p0 hres =>
              simp only [Bool.and_eq_true] at hc
              obtain ⟨hc0, hp0⟩ := hc
              rw [hres] at hf; simp only [chainPred] at hf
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
              obtain ⟨a, c, d, e⟩ := up_field hO hTW hTQ ih m _ _ v E (.Env t' vs')
                (by simp only [Ty.RefinementType.sizeOf_spec] at hm ⊢; omega) hsz hp0 hQ0
              exact ⟨a, c, d, e, hfin hb⟩
            · next hU =>
              rw [chainPred_other hU] at hf
              obtain ⟨a, c, d, e⟩ := up_field hO hTW hTQ ih m U T'' v E (.Env t' vs')
                (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hc h1
              exact ⟨a, c, d, e, hfin hf⟩
        obtain ⟨a, c, d, e, hf'⟩ := key
        refine ⟨?_, (by rw [hO.resolve, fieldKindOfTy]; exact c),
          (by rw [hO.resolve, fieldKindOfTy]; exact d), e⟩
        have hholds : O.Det (.holds R.program (env_bind E y (upV L L.targs v)) p) true :=
          Oracle.Det.leaf fun qa _ => by
            obtain ⟨fuel', hf'⟩ := hf' qa
            simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨fuel', .BoolV true, by simp [hf'], by simp [value_holds_with]⟩
        exact hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => by
          simp only [Oracle.rhsWith, hqa.2 _ _ (hTW.det_has_type hO a), hqa.2 _ _ (hTW.detC_of_det hholds),
            Bool.and_self])
      | _ => simp [fieldPair] at hp
    | TupleType As =>
      simp only at hp
      cases T' with
      | TupleType As' =>
        simp only [fieldPair] at hp
        obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTQ).1 h
        -- each component: a primitive value or a tuple of such, typed alike in the input and lowered
        -- to itself
        have key : ∀ (Us Us' : List Ty) (ws : List Value),
            (∀ U ∈ Us, sizeOf (env_types E) + sizeOf U < m) → (∀ w ∈ ws, sizeOf w < n) →
            scalarTupPairs (O.resolve_all (env_types E) Us) Us' = true →
            List.Forall₂ (fun v t => O.has_type Q E' v t = true) ws Us' →
            List.Forall₂ (fun v t => O.has_type R.program E v t = true) ws Us ∧
              AnyRs (L.sig R).cmap C (fun k v v' => VK (L.sig R).cmap C k v v' CT) ws ws ∧
              ∀ w ∈ ws, contains_function w = false := by
          intro Us
          induction Us with
          | nil =>
            intro Us' ws _ _ hs hq
            rw [hO.resolve_all] at hs
            cases Us' <;> simp [scalarTupPairs] at hs
            cases hq
            exact ⟨.nil, .nil, by simp⟩
          | cons U Us ihU =>
            intro Us' ws hU hw hs hq
            rw [hO.resolve_all] at hs
            cases Us' with
            | nil => simp [scalarTupPairs] at hs
            | cons U' Us' =>
            cases hq with
            | cons hq1 hqs =>
            rename_i w ws
            obtain ⟨hf, hs', hk⟩ := scalarTupPairs_cons (F := R.funs) hs
            obtain ⟨a, c, -, e⟩ := up_field hO hTW hTQ ih m U U' w E E' (hU U (by simp))
              (hw w (by simp)) hf hq1
            obtain ⟨r1, r2, r3⟩ := ihU Us' ws (fun U hm => hU U (List.mem_cons_of_mem _ hm))
              (fun w hm => hw w (List.mem_cons_of_mem _ hm)) hs' hqs
            have hw' : upV L L.targs w = w ∧
                AnyR (L.sig R).cmap C (fun k v v' => VK (L.sig R).cmap C k v v' CT) w w := by
              rcases hk with hk | ⟨Bs, Bs', hB, rfl⟩
              · obtain ⟨-, hA⟩ := setElemPair_spec hk
                have hpx := isPrim_of_setElemTy hO hTQ hA hq1
                exact ⟨upV_prim hpx, .prim hpx⟩
              · obtain ⟨xs, rfl, -⟩ := (Inox.Lowered.has_type_tuple hO hTQ).1 hq1
                have hup : upV L L.targs (.TupleV xs) = .TupleV xs := by simp [upV]
                rw [hup, hB] at c
                exact ⟨hup, vk_any.mp c⟩
            rw [hw'.1] at a e
            exact ⟨.cons a r1, .cons hw'.2 r2, by
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact e
              · exact r3 x hx⟩
        obtain ⟨k1, k2, k3⟩ := key As As' vs
          (fun U hU => by
            have := List.sizeOf_lt_of_mem hU
            simp only [Ty.TupleType.sizeOf_spec] at hm; omega)
          (fun w hw => by
            have := List.sizeOf_lt_of_mem hw
            simp only [Value.TupleV.sizeOf_spec] at hsz; omega)
          hp hvs
        have hup : upV L L.targs (.TupleV vs) = .TupleV vs := by simp [upV]
        rw [hup]
        refine ⟨(Inox.Lowered.has_type_tuple hO hTW).2 ⟨vs, rfl, k1⟩,
          (by rw [hO.resolve]; exact vk_any.mpr (.tuple k2)), (by rw [hO.resolve]; exact .any _), by
          simpa only [contains_function, any_no_closure_iff] using k3⟩
      | _ => simp [fieldPair] at hp
    | _ => cases T' <;> simp [fieldPair] at hp

theorem up_fields (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) {n : Nat} (ih : UpIH O R L M C Cd Q n CT) :
    ∀ (fs fs' : List Param) (vs : List Value) (E E' : Env), (∀ v ∈ vs, sizeOf v < n) →
      fs.length = fs'.length →
      ((fs.zip fs').all fun
        | (.Param _ T, .Param _ T') => fieldPair R.funs M (O.resolve (env_types E) T) T') = true →
      O.params_have_types Q E' vs fs' = true →
        O.params_have_types R.program E (upVs L L.targs vs) fs = true ∧
        VKs (L.sig R).cmap C (fs.map (fieldKindIn O L.nm (env_types E))) (upVs L L.targs vs) vs CT ∧
        Has (L.sig R).kinds Cd (.tuple (fs.map (fieldKindIn O L.nm (env_types E))))
          (.TupleV (upVs L L.targs vs)) ∧
        any_contains_function (upVs L L.targs vs) = false
  | [], [], [], _, _, _, _, _, _ => by
    refine ⟨?_, trivial, .tupleNil, by simp [upVs, any_contains_function]⟩
    simp only [upVs]
    exact hO.params_of_det Oracle.Det.params_nil
  | [], [], _ :: _, _, _, _, _, _, h => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, .Param f' T' :: fs', v :: vs, E, E', hsz, hl, hp, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hp
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, c, d, e⟩ := up_field hO hTW hTQ ih (sizeOf (env_types E) + sizeOf T + 1) T T' v E E'
      (by omega) (hsz v (by simp)) hp.1 h.1
    obtain ⟨a', c', d', e'⟩ := up_fields hO hTW hTQ ih fs fs' vs (env_bind E f (upV L L.targs v))
      (env_bind E' f' v) (fun w hw => hsz w (by simp [hw])) (by simpa using hl)
      (by simpa only [Inox.Simplified.env_types_bind] using hp.2) h.2
    rw [Inox.Simplified.env_types_bind] at c' d'
    refine ⟨?_, ⟨c, c'⟩, .tupleCons d d', by simp [upVs, any_contains_function, e, e']⟩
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

/-- The invariant of a value holds where the function of the invariant evaluates to `true` at it. -/
theorem invariant_det (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {P : Program} {n : Int} {f : Id}
    {args : List Ty} {tenv : List TypeBinding} {v : Value}
    (h : fcall noGraph O P n f args tenv [v] = .Ok (.BoolV true)) :
    O.DetC QEquiv.SQ (.invariant_holds P f args tenv v) true :=
  hT.step fun qa hqa => by
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨n, .BoolV true,
      Inox.FMono.fcall_sound_with (fun _ => Inox.Truth.guardOk_consistent hO hT hqa) h, rfl⟩

/-- A value of a sort of the program of Logos that its program types is lowered from its `upV`, of the
kind of the sort of the input that `dataEntry` matches with it, at type arguments that resolve to
those of the match where `Cd` has it among its datatypes, and of that sort where its invariant, if it
has one, holds of it. -/
theorem up_entry (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q)
    {n : Nat} (ih : UpIH O R L M C Cd Q n CT) {v : Value} (hsz : sizeOf v < n + 1) {s : Id}
    {Ts : List Ty} {s' : Id} {E E' : Env} {args : List Ty}
    (hc : dataEntry R L Q M (s, Ts, s') = true)
    (hrep : ∀ c fs tps vs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) → C.rep c tps vs = vs)
    (hres : O.resolve_all (env_types E) args = Ts)
    (h : O.has_type Q E' v (.ADTType s' []) = true) :
    ((∀ f, invFnOf R s = some f → ∃ m, fcall noGraph O R.program m f args (env_types E)
        [upV L L.targs v] = .Ok (.BoolV true)) →
      O.has_type R.program E (upV L L.targs v) (.ADTType s args) = true) ∧
    VK (L.sig R).cmap C (.data (L.nm s (erase_all Ts))) (upV L L.targs v) v CT ∧
    (Cd.data (upV L L.targs v) →
      Has (L.sig R).kinds Cd (.data (L.nm s (erase_all Ts))) (upV L L.targs v)) ∧
    contains_function (upV L L.targs v) = false := by
    simp only [dataEntry, Bool.and_eq_true] at hc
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
          · next s4 tps4 inv4 eq4 hls4 =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsI
            obtain ⟨⟨rfl, hlen⟩, hcs⟩ := hsI
            have hcc := hcs _ hmem
            simp only [bne_self_eq_false, Bool.false_or] at hcc
            split at hcc
            · next c i hpre =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcc
              obtain ⟨⟨⟨⟨hκ, hnm⟩, hsrt⟩, hA⟩, hcc⟩ := hcc
              have hA' := Inox.Lowered.tyEq_eq _ _ _ hA
              simp only [Ty.ADTType.injEq, true_and] at hA'
              split at hcc
              · next c0 s0 fs hlc0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                obtain ⟨⟨⟨⟨rfl, rfl⟩, hl⟩, hpk⟩, hfs⟩ := hcc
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
                  show fieldPair R.funs M (O.resolve (bind_types tps4 args (env_types E)) T) T' = true
                  rw [resolve_inst hO tps4 args (env_types E) T, hres]
                  exact this
                obtain ⟨a, c, d, e⟩ := up_fields hO hTW hTQ (Q := .Program fns cs ss is eqs ft)
                  ih fs fields' vs
                  (.Env (bind_types tps4 args (env_types E)) []) (.Env [] [])
                  hvs (by simpa using hl) hfs'
                  (by simpa [bind_types] using hpv)
                simp only [upV, hpre, Option.map_some, Option.getD_some]
                refine ⟨?_, ?_, fun ht => ?_, by simp only [contains_function]; exact e⟩
                · intro hinv
                  simp only [InputRead.program] at a hinv ⊢
                  refine hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => ?_)
                  have ha := hqa.2 _ _ (hTW.det_params hO a)
                  cases inv4 with
                  | none => simp [Oracle.rhsWith, hlc0, hls4, hA', hres, ha]
                  | some f =>
                    obtain ⟨m, hm⟩ := hinv f (by simp [invFnOf, hls4])
                    have hi := hqa.2 _ _ (invariant_det hO hTW hm)
                    simp only [hA'] at hi
                    simp [Oracle.rhsWith, hlc0, hls4, hA', hres, ha, hi]
                all_goals
                  have hT : L.sortTargs i = Ts := by
                    rw [← hA']
                    simp [Link.targs, hpre]
                  have hK : (L.sig R).kinds c0 (erase_all Ts) = some (i,
                      (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs).map
                        (fieldKindOf L.nm)) := by
                    have hn : noFnParams
                        (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs) :=
                      noFnParams_erase (noFnParams_of_zip (by simpa using hl) hfs)
                    have hIT : L.instTargs R i = erase_all Ts := by
                      simp only [Link.instTargs, hsrt, hls4, hT]
                      cases tps4 with
                      | nil =>
                        cases Ts with
                        | nil => rfl
                        | cons => simp at hlen
                      | cons => rfl
                    simp only [Link.sig, Link.ctorKinds, hlc0, hnm, hκ, hsrt, hIT, tysEqB_refl, Option.isSome_some,
                      beq_self_eq_true, Bool.and_self, ite_true, Link.instFields, hls4, hT]
                    rw [← fieldKinds_nfn L R (plainKinds_spec hpk).1 hn (plainKinds_spec hpk).2]
                  rw [show env_types (Env.Env (bind_types tps4 args (env_types E)) []) =
                      bind_types tps4 args (env_types E) from rfl,
                    fieldKinds_inst hO L.nm tps4 args (env_types E) fs,
                    hres] at c d
                  rw [hA']
                  rw [hnm]
                · exact vk_adt_iff.mpr ⟨_, _, _, _, _, rfl, (by
                    show L.ctorAt R c0 (erase_all Ts) = _
                    rw [ctorAt_eq hlc0, hnm]; exact hκ), hK,
                    by rw [hrep _ _ _ _ hlc0]; exact c⟩
                · exact .data hK d (hA' ▸ ht)
              · cases hcc
            · cases hcc
          · cases hsI
        · cases h
      · cases h
    | _ => simp at h

/-- A value of a sort of the program of Logos that its program types is lowered from its `upV`,
which is of the sort of the input that `M` matches with it, at type arguments that resolve to
those that `M` gives. -/
theorem up_typed (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) (hM : dataLinkCheck R L Q M = true)
    (hCd : Cd.Typed O R.program)
    (hrep : ∀ m ∈ M, ∀ c fs tps vs, lookup_ctor R.ctors c = .Ok (.Constructor c m.1 fs) → C.rep c tps vs = vs) :
    ∀ n, UpIH O R L M C Cd Q n CT
  | 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, s, Ts, s', E, E', args, hm, hres, h => by
    have hc := List.all_eq_true.mp hM _ hm
    simp only [dataPairOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    obtain ⟨a, b, c, d⟩ := up_entry hO hTW hTQ (up_typed hO hTW hTQ hM hCd hrep n) hsz hc.1 (hrep _ hm) hres h
    have ht := a (fun f hf => by rw [hc.2] at hf; cases hf)
    refine ⟨ht, b, c ?_, d⟩
    generalize upV L L.targs v = u at b ht
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := vk_data_inv b
    exact hCd _ _ _ _ _ _ ht

/-- A value of the query of the datatype of a sort with an invariant (`invSortOk`) is lowered from its
`upV`, of the kind of the sort, and of the sort where its invariant evaluates to `true` at it. -/
theorem up_inv (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q)
    (hM : dataLinkCheck R L Q M = true) (hCd : ∀ v, Cd.data v)
    (hrep : ∀ c tps vs, C.rep c tps vs = vs) {s : Id} {Ts : List Ty} {f s' : Id}
    (hm : invSortOk R L Q M (.ADTType s Ts, f, s') = true) {v : Value} {E E' : Env}
    (hE : env_types E = []) (h : O.has_type Q E' v (.ADTType s' []) = true) :
    ((∃ m, fcall noGraph O R.program m f Ts [] [upV L L.targs v] = .Ok (.BoolV true)) →
      O.has_type R.program E (upV L L.targs v) (.ADTType s Ts) = true) ∧
    VK (L.sig R).cmap C (.data (L.nm s (erase_all Ts))) (upV L L.targs v) v CT ∧
    Has (L.sig R).kinds Cd (.data (L.nm s (erase_all Ts))) (upV L L.targs v) := by
  simp only [invSortOk, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨hf0, hc⟩ := hm
  have ha : argTys Ts = true := by
    simp only [dataEntry, Bool.and_eq_true] at hc; exact hc.1.1
  obtain ⟨a, b, c, -⟩ := up_entry (C := C) (Cd := Cd) (CT := CT) hO hTW hTQ
    (up_typed hO hTW hTQ hM (fun _ _ _ _ _ _ _ => hCd _) (fun _ _ _ _ _ _ _ => hrep _ _ _) (sizeOf v))
    (Nat.lt_succ_self _) (E := E) (args := Ts) hc (fun _ _ _ _ _ => hrep _ _ _)
    (by rw [hE]; exact resolve_argTys hO ha) h
  refine ⟨fun hi => a fun f hf => ?_, b, c (hCd _)⟩
  rw [hf0] at hf; cases hf
  rw [hE]; exact hi

end Up

/-! ## The refinements of the fields of the query -/

/-- The refinements `Rf` of the fields `fs'` of the constructor `c'` of Logos, position by
position: none, or that of the field of `fs` of the input where its type parameters are the
types of `σ`, a refinement by a predicate on the value alone. -/
def refPos (F : List FunDef) (Rf : List Refinement) (I : Id → Option Id) (c' : Id) (σ : List (Id × Ty)) :
    List Param → List (Id × Ty) → Bool
  | [], [] => true
  | .Param _ T :: fs, (f', _) :: fs' =>
    (match Rf.find? (fun r => r.1 == c' && r.2.1 == f') with
      | none => true
      | some (_, _, y, q) => match Inox.Simplified.substTy σ T with
        | .RefinementType y' U p => y' == y && (Inox.Lowered.exprEq 100 p q &&
            Inox.Input.pureExprCheck y p ||
          -- a refinement, maybe of a chain of refinements, refined in Logos by the conjunction of
          -- their predicates, with their assumptions as conjunctions
          chainPure F y U p && Inox.Lowered.exprEq 100 (normTop (chainPred F y U p)) q)
        | .ADTType s [] => match q with
          | .FunctionInvocation g [] [.Variable y'] => y' == y && I s == some g
          | _ => false
        | _ => false) && refPos F Rf I c' σ fs fs'
  | _, _ => false

/-- The constructors of the sorts of the input of the types of `M`, which `K` lowers, have fields
of `refPos` with those of Logos at the type arguments of the type. -/
def RefCtors (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (K : Id → List Ty → Option Id) (D : List Data)
    (Rf : List Refinement) (I : Id → Option Id) (M : List (Ty × Id)) : Prop :=
  ∀ s Ts s', (Ty.ADTType s Ts, s') ∈ M → ∀ c fs c' d i fs' s0 tparams inv eq,
    lookup_ctor cs c = .Ok (.Constructor c s fs) → lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) →
    K c (erase_all Ts) = some c' → findCtor D c' = some (d, i, fs') → refPos fns Rf I c' (tparams.zip Ts) fs fs' = true

/-- `RefCtors`, as it is checked. -/
def refCtorsCheck (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (K : Id → List Ty → Option Id)
    (D : List Data) (Rf : List Refinement) (I : Id → Option Id) (M : List (Ty × Id)) : Bool :=
  M.all fun
    | (.ADTType s Ts, _) => match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => cs.all fun
        | .Constructor c s1 fs => s1 != s || match K c (erase_all Ts) with
          | some c' => match findCtor D c' with
            | some (_, _, fs') => refPos fns Rf I c' (tparams.zip Ts) fs fs'
            | none => true
          | none => true
      | _ => true
    | _ => true

theorem refCtors_of {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {K : CMap}
    {D : List Data} {Rf : List Refinement} {I : Id → Option Id} {M : List (Ty × Id)}
    (h : refCtorsCheck fns cs ss K D Rf I M = true) : RefCtors fns cs ss K D Rf I M := by
  intro s Ts s' hm c fs c' d i fs' s0 tparams inv eq hc hs hK hf
  have h1 := List.all_eq_true.mp h _ hm
  simp only [hs] at h1
  have h2 := List.all_eq_true.mp h1 _ (lookup_ctor_mem hc).1
  simpa [hK, hf] using h2

end Inox.Joined
