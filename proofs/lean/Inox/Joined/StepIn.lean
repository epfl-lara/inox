/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ArgSteps
public import Inox.Joined.FreeVars
public import Inox.Joined.TypedEval
public import Inox.Lowered.TypingOf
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
# A checker for steps at any position of a term

`stepIn` takes a step at a position of a term that may be inside of the arguments of calls, of
constructors, of any other operation and of the values of lets, in the body of a function value or
out of one. It keeps the types of the variables and the conditions on its way. `SimStep.lean` proves
that the term after the step follows the term before it.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge
open Inox.Simplified (Fact)

/-- The parts of the entries of a bag or a map. -/
def partsOf : List ExprPair → List Expr
  | [] => []
  | .ExprPair a b :: es => a :: b :: partsOf es

theorem pairs_parts : ∀ es : List ExprPair, pairsOf (partsOf es) = es
  | [] => by simp [partsOf, pairsOf]
  | .ExprPair a b :: es => by rw [partsOf, pairsOf, pairs_parts es]

theorem parts_length : ∀ es : List ExprPair, (partsOf es).length = 2 * es.length
  | [] => rfl
  | .ExprPair a b :: es => by simp only [partsOf, List.length_cons, parts_length es]; omega

/-- The operation of a term that evaluates its operands first, and these operands. -/
def view : Expr → Option ((List Expr → Expr) × List Expr)
  | .UMinus a => some (ofOp1 .UMinus, [a])
  | .BVNot a => some (ofOp1 .BVNot, [a])
  | .BVUnsignedToSigned a => some (ofOp1 .BVUnsignedToSigned, [a])
  | .BVSignedToUnsigned a => some (ofOp1 .BVSignedToUnsigned, [a])
  | .BVToInt a => some (ofOp1 .BVToInt, [a])
  | .FPUMinus a => some (ofOp1 .FPUMinus, [a])
  | .FPAbs a => some (ofOp1 .FPAbs, [a])
  | .FPToReal a => some (ofOp1 .FPToReal, [a])
  | .FPIsZero a => some (ofOp1 .FPIsZero, [a])
  | .FPIsInfinite a => some (ofOp1 .FPIsInfinite, [a])
  | .FPIsNaN a => some (ofOp1 .FPIsNaN, [a])
  | .FPIsNegative a => some (ofOp1 .FPIsNegative, [a])
  | .FPIsPositive a => some (ofOp1 .FPIsPositive, [a])
  | .FPIsNormal a => some (ofOp1 .FPIsNormal, [a])
  | .FPIsSubnormal a => some (ofOp1 .FPIsSubnormal, [a])
  | .StringLength a => some (ofOp1 .StringLength, [a])
  | .Not a => some (ofOp1 .Not, [a])
  | .IsConstructor a c => some (ofOp1 (.IsConstructor · c), [a])
  | .ADTSelector a f => some (ofOp1 (.ADTSelector · f), [a])
  | .TupleSelect a i => some (ofOp1 (.TupleSelect · i), [a])
  | .BVNarrowingCast a w => some (ofOp1 (.BVNarrowingCast · w), [a])
  | .BVWideningCast a w => some (ofOp1 (.BVWideningCast · w), [a])
  | .IntToBV w s a => some (ofOp1 (.IntToBV w s), [a])
  | .FPFromBinary e s a => some (ofOp1 (.FPFromBinary e s), [a])
  | .Equals a b => some (ofOp2 .Equals, [a, b])
  | .StringConcat a b => some (ofOp2 .StringConcat, [a, b])
  | .Plus a b => some (ofOp2 .Plus, [a, b])
  | .Minus a b => some (ofOp2 .Minus, [a, b])
  | .Times a b => some (ofOp2 .Times, [a, b])
  | .Division a b => some (ofOp2 .Division, [a, b])
  | .Remainder a b => some (ofOp2 .Remainder, [a, b])
  | .Modulo a b => some (ofOp2 .Modulo, [a, b])
  | .LessThan a b => some (ofOp2 .LessThan, [a, b])
  | .GreaterThan a b => some (ofOp2 .GreaterThan, [a, b])
  | .LessEquals a b => some (ofOp2 .LessEquals, [a, b])
  | .GreaterEquals a b => some (ofOp2 .GreaterEquals, [a, b])
  | .BVAnd a b => some (ofOp2 .BVAnd, [a, b])
  | .BVOr a b => some (ofOp2 .BVOr, [a, b])
  | .BVXor a b => some (ofOp2 .BVXor, [a, b])
  | .BVShiftLeft a b => some (ofOp2 .BVShiftLeft, [a, b])
  | .BVAShiftRight a b => some (ofOp2 .BVAShiftRight, [a, b])
  | .BVLShiftRight a b => some (ofOp2 .BVLShiftRight, [a, b])
  | .FPEquals a b => some (ofOp2 .FPEquals, [a, b])
  | .FPMax a b => some (ofOp2 .FPMax, [a, b])
  | .FPMin a b => some (ofOp2 .FPMin, [a, b])
  | .FPRound a b => some (ofOp2 .FPRound, [a, b])
  | .Sqrt a b => some (ofOp2 .Sqrt, [a, b])
  | .FPLessThan a b => some (ofOp2 .FPLessThan, [a, b])
  | .FPGreaterThan a b => some (ofOp2 .FPGreaterThan, [a, b])
  | .FPLessEquals a b => some (ofOp2 .FPLessEquals, [a, b])
  | .FPGreaterEquals a b => some (ofOp2 .FPGreaterEquals, [a, b])
  | .SetAdd a b => some (ofOp2 .SetAdd, [a, b])
  | .ElementOfSet a b => some (ofOp2 .ElementOfSet, [a, b])
  | .SubsetOf a b => some (ofOp2 .SubsetOf, [a, b])
  | .SetIntersection a b => some (ofOp2 .SetIntersection, [a, b])
  | .SetUnion a b => some (ofOp2 .SetUnion, [a, b])
  | .SetDifference a b => some (ofOp2 .SetDifference, [a, b])
  | .BagAdd a b => some (ofOp2 .BagAdd, [a, b])
  | .MultiplicityInBag a b => some (ofOp2 .MultiplicityInBag, [a, b])
  | .BagIntersection a b => some (ofOp2 .BagIntersection, [a, b])
  | .BagUnion a b => some (ofOp2 .BagUnion, [a, b])
  | .BagDifference a b => some (ofOp2 .BagDifference, [a, b])
  | .MapApply a b => some (ofOp2 .MapApply, [a, b])
  | .FPCast e s a b => some (ofOp2 (.FPCast e s), [a, b])
  | .FPToBV w s a b => some (ofOp2 (.FPToBV w s), [a, b])
  | .SubString a b c => some (ofOp3 .SubString, [a, b, c])
  | .FPAdd a b c => some (ofOp3 .FPAdd, [a, b, c])
  | .FPSub a b c => some (ofOp3 .FPSub, [a, b, c])
  | .FPMul a b c => some (ofOp3 .FPMul, [a, b, c])
  | .FPDiv a b c => some (ofOp3 .FPDiv, [a, b, c])
  | .FPFMA a b c d => some (ofOp4 .FPFMA, [a, b, c, d])
  | .MapUpdated a b c => some (ofOp3 .MapUpdated, [a, b, c])
  | .MapMerge a b c => some (ofOp3 .MapMerge, [a, b, c])
  | .Application f es => some (ofApp, f :: es)
  | .FunctionInvocation f tps es => some (.FunctionInvocation f tps, es)
  | .UninterpretedCall f tps es => some (.UninterpretedCall f tps, es)
  | .ADT c tps es => some (.ADT c tps, es)
  | .Tuple es => some (.Tuple, es)
  | .FiniteSet es T => some ((.FiniteSet · T), es)
  | .FiniteBag es T => some (fun l => .FiniteBag (pairsOf l) T, partsOf es)
  | .FiniteMap es d K V => some (ofMap K V, d :: partsOf es)
  | _ => none

/-- The variables of `Γ` are those that the environment binds. -/
def Bnd (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x, (ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vs x = .Ok a

/-- What the facts of the path to a position say (those of `dropPath`), with some fuel. -/
def PathHolds (O : Oracle) (P : Program) (env : Env) : Fact → Prop
  | .holds e | .outer e => ∃ m, eval O P true m env e = .Ok (.BoolV true)
  | .binds x v => ∃ m w, lookup_var (env_vars env) x = .Ok w ∧ eval O P true m env v = .Ok w
  | _ => True

/-- The facts of the path `Fs` hold. -/
def PathH (O : Oracle) (P : Program) (Fs : List Fact) (env : Env) : Prop :=
  ∀ f ∈ Fs, PathHolds O P env f

/-- The fact where the variables `xs` are bound again, if it doesn't mention them. As `Fact.keep`,
it leaves the conditions to the rules whose cost isn't exponential in them. -/
def dropPath (xs : List Id) : Fact → Option Fact
  | .holds e | .outer e => if (fvE e).all (!xs.contains ·) then some (.outer e) else none
  | .binds y w => if !xs.contains y && (fvE w).all (!xs.contains ·) then some (.binds y w) else none
  | _ => none

/-- The facts of the path in the body of a let of `v` for `x`. -/
def letPath (Fs : List Fact) (x : Id) (v : Expr) : List Fact :=
  (if (fvE v).contains x then [] else [.binds x v]) ++ Fs.filterMap (dropPath [x])

/-- The types of the parameters of a lambda, as `tcE` has them in its body. -/
abbrev lamTys (σ : List (Id × Ty)) (ps : List Param) : List Ty :=
  erase_all ((param_types ps).map (esubst fun x => σ.lookup x))

section
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
  (σ : List (Id × Ty))

/-- `e` after the step `r` at the position `p`, which may use the types of the variables, the
conditions and the lets on the way (`Γ`, `Fs`). -/
def stepIn (r : List (Id × Ty) → List Fact → Expr → Option Expr) :
    List (Id × Ty) → List Fact → List Nat → Expr → Option Expr
  | Γ, Fs, [], e => r Γ Fs e
  | Γ, Fs, i :: p, e => match e with
    | .Let x v b =>
      if i = 2 then (tcE cs ss GT σ Γ v).bind fun T =>
        (stepIn r ((x, T) :: Γ) (letPath Fs x v) p b).map (.Let x v ·)
      else match p with
        | 0 :: 1 :: p => (stepIn r Γ Fs p v).map (.Let x · b)
        | _ => none
    | .Lambda ps b =>
      if i = 2 then (stepIn r ((param_ids ps).zip (lamTys σ ps) ++ Γ)
        (Fs.filterMap (dropPath (param_ids ps))) p b).map (.Lambda ps ·) else none
    | .IfExpr c a b =>
      if i = 1 then (stepIn r Γ Fs p c).map (.IfExpr · a b)
      else if i = 2 then (stepIn r Γ (Fs ++ [.holds c]) p a).map (.IfExpr c · b)
      else if i = 3 then (stepIn r Γ (Fs ++ [.holds (.Not c)]) p b).map (.IfExpr c a ·)
      else none
    | .Assume c a =>
      if i = 1 then (stepIn r Γ Fs p c).map (.Assume · a)
      else if i = 2 then (stepIn r Γ (Fs ++ [.holds c]) p a).map (.Assume c ·)
      else none
    | .Implies c a =>
      if i = 1 then (stepIn r Γ Fs p c).map (.Implies · a)
      else if i = 2 then (stepIn r Γ (Fs ++ [.holds c]) p a).map (.Implies c ·)
      else none
    | .PropAssume c a => if i = 2 then (stepIn r Γ Fs p a).map (.PropAssume c ·) else none
    | .And es => (es[i - 1]?.bind (stepIn r Γ (Fs ++ (es.take (i - 1)).map .holds) p)).map
        fun a => .And (es.set (i - 1) a)
    | .Or es => (es[i - 1]?.bind (stepIn r Γ (Fs ++ (es.take (i - 1)).map fun e => .holds (.Not e)) p)).map
        fun a => .Or (es.set (i - 1) a)
    | e => (view e).bind fun (op, es) =>
        (es[i - 1]?.bind (stepIn r Γ Fs p)).map fun a => op (es.set (i - 1) a)

end

/-! ## The facts of the path -/

section
variable {O : Oracle} {P : Program}

theorem eval_not_false {env : Env} {c : Expr} (h : ∃ m, eval O P true m env c = .Ok (.BoolV false)) :
    ∃ m, eval O P true m env (.Not c) = .Ok (.BoolV true) := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, by rw [eval, eval_bool, h]; rfl⟩

theorem pathH_append {Fs Gs : List Fact} {env : Env} (h : PathH O P Fs env) (h' : PathH O P Gs env) :
    PathH O P (Fs ++ Gs) env := fun f hf => (List.mem_append.1 hf).elim (h f) (h' f)

theorem pathH_snoc {Fs : List Fact} {env : Env} {c : Expr} (h : PathH O P Fs env)
    (hc : ∃ m, eval O P true m env c = .Ok (.BoolV true)) : PathH O P (Fs ++ [.holds c]) env :=
  pathH_append h fun f hf => by obtain rfl := List.mem_singleton.1 hf; exact hc

/-- The facts that don't mention the variables `xs` hold where only these have other values. -/
theorem dropPath_hold {Fs : List Fact} {xs : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : PathH O P Fs (.Env tys vs)) (hv : ∀ y, y ∉ xs → lookup_var vs' y = lookup_var vs y) :
    PathH O P (Fs.filterMap (dropPath xs)) (.Env tys vs') := by
  have ev : ∀ {e : Expr}, (fvE e).all (!xs.contains ·) = true → ∀ m,
      eval O P true m (.Env tys vs') e = eval O P true m (.Env tys vs) e := fun he m =>
    Inox.Local.eval_local (fun z hz => hv z (by
      simpa using List.all_eq_true.1 he z (fvE_sound _ hz))) m
  intro f hf
  obtain ⟨g, hg, hf⟩ := List.mem_filterMap.1 hf
  have h := h g hg
  cases g <;> simp only [dropPath, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, reduceCtorEq] at hf
  case holds e => obtain ⟨he, rfl⟩ := hf; simpa only [PathHolds, ev he] using h
  case outer e => obtain ⟨he, rfl⟩ := hf; simpa only [PathHolds, ev he] using h
  case binds x v =>
    obtain ⟨⟨hx, he⟩, rfl⟩ := hf
    obtain ⟨m, w, h1, h2⟩ := h
    exact ⟨m, w, by simpa only [env_vars, hv x (by simpa using hx)] using h1, by rw [ev he]; exact h2⟩

/-- The facts of the path hold in the body of a let. -/
theorem letPath_hold {Fs : List Fact} {x : Id} {v : Expr} {w : Value} {tys : List TypeBinding}
    {vs : List Binding} {m : Int} (h : PathH O P Fs (.Env tys vs))
    (hw : eval O P true m (.Env tys vs) v = .Ok w) :
    PathH O P (letPath Fs x v) (.Env tys (.Binding x w :: vs)) := by
  refine pathH_append (fun f hf => ?_) (dropPath_hold h fun y hy => ?_)
  · split at hf
    · simp at hf
    · next hx =>
      obtain rfl := List.mem_singleton.1 hf
      refine ⟨m, w, by simp [env_vars, lookup_var], ?_⟩
      rw [Inox.Local.eval_local (v2 := vs) (fun z hz => ?_) m]
      · exact hw
      · have : z ≠ x := fun e => hx (by simpa using e ▸ fvE_sound _ hz)
        simp only [lookup_var, this, dite_false]
  · have : y ≠ x := by simpa using hy
    simp only [lookup_var, this, dite_false]

end

/-! ## Environments -/

theorem bnd_bound {Γ : List (Id × Ty)} {vs : List Binding} (h : Bnd Γ vs) (e : Expr) :
    CtxBound Γ vs e := fun x _ => h x

theorem bnd_cons {Γ : List (Id × Ty)} {vs : List Binding} (h : Bnd Γ vs) (y : Id) (T : Ty)
    (v : Value) : Bnd ((y, T) :: Γ) (.Binding y v :: vs) := fun x =>
  CtxBound.cons (b := .Variable x) (fun z _ _ => h z) T v x (by simp [occurs_free])

theorem bnd_bind {Γ : List (Id × Ty)} {vs : List Binding} (h : Bnd Γ vs) {ids : List Id}
    {Ts : List Ty} {xs : List Value} {bs : List Binding} (hl : ids.length = Ts.length)
    (hb : bind_all ids xs = .Ok bs) : Bnd (ids.zip Ts ++ Γ) (bs ++ vs) := fun x => by
  rw [← append_env_list]
  exact CtxBound.bind (b := .Variable x) hl hb (fun z _ _ => h z) x (by simp [occurs_free])

section
variable {O : Oracle} {P : Program}

theorem param_types_count : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => by simp [param_types]
  | .Param _ _ :: ps => by simp [param_types, param_types_count ps]

theorem parts_pairs : ∀ {k : Nat} {es : List Expr}, es.length = 2 * k → partsOf (pairsOf es) = es
  | 0, es, h => by rw [List.length_eq_zero_iff.1 (by omega : es.length = 0)]; simp [pairsOf, partsOf]
  | k + 1, es, h => by
    obtain ⟨a, b, l, rfl, hl⟩ := length_pairs h
    rw [pairsOf, partsOf, parts_pairs hl]

/-- The types that a closure asks of its arguments are those that `tcE` has for its body. -/
theorem askedTys_eq (hO : EvalOk O P) {σ : List (Id × Ty)} {tys : List TypeBinding} (hσ : TyAgree σ tys)
    (ps : List Param) : askedTys O tys ps = lamTys σ ps := by
  rw [askedTys, lamTys, Intended.soundRest_resolve_all_eq hO.rest, tyAgree_map hσ]

/-- An operation is what `view` says of it, also of other operands. -/
theorem view_op {e : Expr} {op : List Expr → Expr} {es : List Expr} (h : view e = some (op, es)) :
    op es = e ∧ ∀ es', es'.length = es.length → view (op es') = some (op, es') := by
  cases e
  case FiniteBag es T =>
    simp only [view, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp only [pairs_parts], fun es' h => ?_⟩
    rw [parts_length] at h
    simp only [view, parts_pairs h]
  case FiniteMap es d K V =>
    simp only [view, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by rw [ofMap, pairs_parts], fun es' h => ?_⟩
    rcases es' with _ | ⟨d', es'⟩
    · simp at h
    · simp only [List.length_cons, parts_length, Nat.add_right_cancel_iff] at h
      simp only [ofMap, view, parts_pairs h]
  case Application f es =>
    simp only [view, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun es' h => ?_⟩
    rcases es' with _ | ⟨f', es'⟩
    · simp at h
    · rfl
  all_goals simp only [view, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals
    refine ⟨rfl, fun es' h => ?_⟩
    first
    | rfl
    | (rcases es' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
        first | rfl | (simp only [List.length_cons, List.length_nil] at h; omega))

end

end Inox.Joined
