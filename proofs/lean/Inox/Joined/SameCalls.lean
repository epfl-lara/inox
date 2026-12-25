/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.RefCall
public import Inox.Joined.Applications
public import Inox.Rules.Kinds
public import Inox.Bridge.NoStuck
import all Inox.FEval
import all Inox.Semantics
import all Inox.Reached.Total
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Functions that have values at all values of the same SMT values

Two values of Inox can be the same SMT value: sets that list their elements in different orders, maps
that list their entries so, and function values. The calls of a function at such values have the same
SMT value where both have one (`call_congr`). Here are the functions of which one has a value where
the other does (`RespOk`): those that the graph answers at every value, and those whose bodies only
use operations and calls of functions that do so (`respB`, `respFns_ok`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics Inox.FMono
open Inox.Joined (pack_string_inj)

/-- Where a call of `s` with `n` fuel has a value, so has that at any values that are the same SMT
values, with some fuel. -/
def RespAt [FunTyping] (G : Graph) (O : Oracle) (P : Program) (D : List Data) (n : Int) (s : Sig) : Prop :=
  ∀ vs vs' v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) → vs.map (trV D) = vs'.map (trV D) →
    SRes G O P n s vs v → ∃ m v', SRes G O P m s vs' v'

/-- The functions of `S` named in `Rs` have values at all values of the same SMT values, where they have
one at some. -/
def RespOk [FunTyping] (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (Rs : List Id) :
    Prop :=
  ∀ s ∈ S, s.name ∈ Rs → ∀ n, RespAt G O P D n s

theorem respOk_nil [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} :
    RespOk G O P D S [] := fun _ _ h => absurd h List.not_mem_nil

/-- The types of numbers, Booleans, bit vectors and strings. -/
def scalTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | _ => false

/-- Scalars of a type that are the same SMT values are the same. -/
theorem scal_inj [FunTyping] {D : List Data} {T : Ty} (hT : scalTy T = true) {v v' : Value}
    (h1 : HasV D v T) (h2 : HasV D v' T) (h : trV D v = trV D v') : v = v' := by
  cases T <;> simp only [scalTy, Bool.false_eq_true] at hT
  case BVType s w =>
    obtain ⟨x, rfl, -⟩ := hasV_bv h1
    obtain ⟨y, rfl, -⟩ := hasV_bv h2
    simp only [trV] at h
    injection h with _ hx
    rw [hx]
  case IntegerType =>
    obtain ⟨x, rfl⟩ := hasV_int h1
    obtain ⟨y, rfl⟩ := hasV_int h2
    simpa [trV] using h
  case BooleanType =>
    obtain ⟨x, rfl⟩ := hasV_bool h1
    obtain ⟨y, rfl⟩ := hasV_bool h2
    simpa [trV] using h
  case RealType =>
    cases v <;> cases v' <;> simp [HasV] at h1 h2
    obtain ⟨q, rfl, rfl⟩ := h1
    obtain ⟨q', rfl, rfl⟩ := h2
    have hq : q = q' := by simpa [trV, ratOf_num_den, SmtEval.native_rat_to_real] using h
    subst hq; rfl
  case StringType =>
    cases v <;> cases v' <;> simp [HasV] at h1 h2
    simp only [trV, Smtm.SmtValue.Seq.injEq] at h
    rw [pack_string_inj (fun c hc => (h1 c hc).1) (fun c hc => (h2 c hc).1) h]

/-- The type of the elements of the sets of the type `T`. -/
def elemTy : Ty → Ty
  | .SetType A => A
  | T => T

/-- Whether the expression has a value for all values of its variables of the same SMT values, where it
has one for some: it compares values only at types where this always gives a result, and calls only
the functions `Rs`, and those that the applications of function values call. -/
def respB (D : List Data) (S : List Sig) (Rs : List Id) : Expr → List (Id × Ty) → Bool
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .BVLiteral _ _ _ | .StringLiteral _
  | .FractionLiteral _ _ => fun _ => true
  | .Equals a b | .ElementOfSet a b => fun Γ =>
      respB D S Rs a Γ && respB D S Rs b Γ && eqTyCheck D (tyE D S Γ a)
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .BVAnd a b
  | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .StringConcat a b | .Implies a b | .Assume a b | .MapApply a b => fun Γ =>
      respB D S Rs a Γ && respB D S Rs b Γ
  | .SetAdd a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b | .SubsetOf a b =>
      fun Γ => respB D S Rs a Γ && respB D S Rs b Γ && eqTyCheck D (elemTy (tyE D S Γ a))
  | .Not a | .UMinus a | .BVNot a | .IsConstructor a _ | .TupleSelect a _ | .ADTSelector a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVToInt a | .IntToBV _ _ a | .StringLength a => fun Γ => respB D S Rs a Γ
  | .IfExpr a b c | .SubString a b c | .MapUpdated a b c => fun Γ =>
      respB D S Rs a Γ && respB D S Rs b Γ && respB D S Rs c Γ
  | .Let x a b => fun Γ => respB D S Rs a Γ && respB D S Rs b ((x, tyE D S Γ a) :: Γ)
  | .And es | .Or es | .Tuple es | .ADT _ _ es | .FiniteSet es _ => fun Γ =>
      es.all fun e => respB D S Rs e Γ
  | .FunctionInvocation f _ es => fun Γ => (es.all fun e => respB D S Rs e Γ) && Rs.contains f
  | .Application f es => fun Γ => respB D S Rs f Γ && es.all fun e => respB D S Rs e Γ
  | _ => fun _ => false

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The variables of `Γ` have values of their types in `env`, which are those of the model `N`. -/
structure EnvAt (D : List Data) (Γ : List (Id × Ty)) (N : SmtModel) (env : Env) : Prop where
  vars : VarsOk D Γ env N
  ty : EnvTy D Γ env
  bd : EnvBd Γ env
  tys : env_types env = []

omit [FunTyping] in
theorem types_bind (env : Env) (x : Id) (v : Value) :
    env_types (env_bind env x v) = env_types env := by cases env; rfl

/-- The value of an expression is of its type, and is that of its term. -/
theorem EnvAt.val [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {N : SmtModel} {Γ : List (Id × Ty)} {env : Env} (hw : model_wf N)
    (hC : ∀ m, CallsOk G O P D S m N) (hA : EnvAt D Γ N env) {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) {n : Int} {v : Value} (hv : feval G O P n env e = .Ok v) :
    HasV D v T ∧ __smtx_model_eval N (tr D S Γ e) = trV D v := by
  obtain ⟨h1, h2⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) h env v hA.ty hv
  exact ⟨h1, h2 N hw (hC n) hA.vars⟩

/-- Where an expression of a type of numbers, Booleans, bit vectors or strings has a value in both
environments, it is the same one. -/
theorem EnvAt.scal [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {N : SmtModel} {Γ : List (Id × Ty)} {env env' : Env} (hw : model_wf N)
    (hC : ∀ m, CallsOk G O P D S m N) (h1 : EnvAt D Γ N env) (h2 : EnvAt D Γ N env') {e : Expr}
    {T : Ty} (h : HasTy D S Γ e T) (hT : scalTy T = true) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) (hs : ∃ m v', feval G O P m env' e = .Ok v') :
    ∃ m, feval G O P m env' e = .Ok v := by
  obtain ⟨m, v', hv'⟩ := hs
  obtain ⟨a1, a2⟩ := h1.val hO hty hS hP hw hC h hv
  obtain ⟨b1, b2⟩ := h2.val hO hty hS hP hw hC h hv'
  rw [scal_inj hT a1 b1 (a2.symm.trans b2)]
  exact ⟨m, hv'⟩

omit [FunTyping] in
theorem evals_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} : ∀ {es : List Expr}
    {vs : List Value}, feval_list G O P n env es = .Ok vs → feval_list G O P m env es = .Ok vs
  | [], _, h => by rw [feval_listA] at h ⊢; exact h
  | e :: es, vs, h => by
    rw [feval_listA] at h ⊢
    ok_split h
    next v hv =>
    ok_split h
    next ws hws =>
    rw [ev_mono hO hnm hv]
    simp only
    rw [evals_mono hO hnm hws]
    exact h

/-- Expressions that have values in one environment have some in the other. -/
theorem resp_vals [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {N : SmtModel} {Γ : List (Id × Ty)} {env env' : Env} (hw : model_wf N)
    (hC : ∀ m, CallsOk G O P D S m N) (h1 : EnvAt D Γ N env) (h2 : EnvAt D Γ N env') {n : Int} :
    ∀ {es : List Expr} {Ts : List Ty}, es.length = Ts.length →
      (∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2) →
      (∀ p ∈ es.zip Ts, ∀ {v}, feval G O P n env p.1 = .Ok v →
        ∃ m v', feval G O P m env' p.1 = .Ok v') → ∀ {vs},
      feval_list G O P n env es = .Ok vs → ∃ m vs', feval_list G O P m env' es = .Ok vs' ∧
        List.Forall₂ (HasV D) vs Ts ∧ List.Forall₂ (HasV D) vs' Ts ∧
          vs.map (trV D) = vs'.map (trV D)
  | [], [], _, _, _, vs, h => by
    rw [feval_listA] at h
    cases h
    exact ⟨0, [], by rw [feval_listA], .nil, .nil, rfl⟩
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => by simp at h
  | e :: es, T :: Ts, hl, hT, ih, vs, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hT ih
    rw [feval_listA] at h
    ok_split h
    next v hv =>
    ok_split h
    next ws hws =>
    cases h
    obtain ⟨m1, v', hv'⟩ := ih.1 hv
    obtain ⟨m2, ws', hws', a, b, c⟩ := resp_vals hO hty hS hP hw hC h1 h2 (by simpa using hl) hT.2 ih.2 hws
    obtain ⟨a1, a2⟩ := h1.val hO hty hS hP hw hC hT.1 hv
    obtain ⟨b1, b2⟩ := h2.val hO hty hS hP hw hC hT.1 hv'
    refine ⟨max m1 m2, v' :: ws', ?_, .cons a1 a, .cons b1 b, by
      simp only [List.map_cons, c, a2.symm.trans b2]⟩
    rw [feval_listA, ev_mono hO (le_max_left m1 m2) hv']
    simp only
    rw [evals_mono hO (le_max_right m1 m2) hws']

theorem resp_and [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {N : SmtModel} {Γ : List (Id × Ty)} {env env' : Env} (hw : model_wf N)
    (hC : ∀ m, CallsOk G O P D S m N) (h1 : EnvAt D Γ N env) (h2 : EnvAt D Γ N env') {n : Int} :
    ∀ {es : List Expr}, (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, ∀ {v}, feval G O P n env e = .Ok v → ∃ m v', feval G O P m env' e = .Ok v') →
      ∀ {v}, feval_and G O P n env es = .Ok v → ∃ m v', feval_and G O P m env' es = .Ok v'
  | [], _, _, _, _ => ⟨0, _, by rw [feval_andA]⟩
  | e :: es, hT, ih, v, h => by
    rw [feval_andA] at h
    ok_split h
    next b hb =>
    have hb := eval_bool_ok hb
    obtain ⟨m1, hb'⟩ := h1.scal hO hty hS hP hw hC h2 (hT e List.mem_cons_self) rfl hb
      (ih e List.mem_cons_self hb)
    cases b with
    | false => exact ⟨m1, .BoolV false, by rw [feval_andA]; simp [feval_boolA, hb']⟩
    | true =>
      obtain ⟨m2, u, hu⟩ := resp_and hO hty hS hP hw hC h1 h2
        (fun x hx => hT x (List.mem_cons_of_mem _ hx))
        (fun x hx => ih x (List.mem_cons_of_mem _ hx)) (by simpa using h)
      refine ⟨max m1 m2, u, ?_⟩
      rw [feval_andA]
      simp only [feval_boolA, ev_mono hO (le_max_left m1 m2) hb', dite_true]
      exact andA_eval.andA_mono hO (le_max_right m1 m2) hu

theorem resp_or [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {N : SmtModel} {Γ : List (Id × Ty)} {env env' : Env} (hw : model_wf N)
    (hC : ∀ m, CallsOk G O P D S m N) (h1 : EnvAt D Γ N env) (h2 : EnvAt D Γ N env') {n : Int} :
    ∀ {es : List Expr}, (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, ∀ {v}, feval G O P n env e = .Ok v → ∃ m v', feval G O P m env' e = .Ok v') →
      ∀ {v}, feval_or G O P n env es = .Ok v → ∃ m v', feval_or G O P m env' es = .Ok v'
  | [], _, _, _, _ => ⟨0, _, by rw [feval_orA]⟩
  | e :: es, hT, ih, v, h => by
    rw [feval_orA] at h
    ok_split h
    next b hb =>
    have hb := eval_bool_ok hb
    obtain ⟨m1, hb'⟩ := h1.scal hO hty hS hP hw hC h2 (hT e List.mem_cons_self) rfl hb
      (ih e List.mem_cons_self hb)
    cases b with
    | true => exact ⟨m1, .BoolV true, by rw [feval_orA]; simp [feval_boolA, hb']⟩
    | false =>
      obtain ⟨m2, u, hu⟩ := resp_or hO hty hS hP hw hC h1 h2
        (fun x hx => hT x (List.mem_cons_of_mem _ hx))
        (fun x hx => ih x (List.mem_cons_of_mem _ hx)) (by simpa using h)
      refine ⟨max m1 m2, u, ?_⟩
      rw [feval_orA]
      simp only [feval_boolA, ev_mono hO (le_max_left m1 m2) hb', Bool.false_eq_true, dite_false]
      have := ev_mono (G := G) (O := O) (P := P) hO (le_max_right m1 m2) (env := env')
        (e := .Or es) (r := u) (by rw [fevalA]; exact hu)
      rwa [fevalA] at this

/-- The case of a value of the result that `h` reads first. -/
macro "ok_case " h:ident : tactic =>
  `(tactic| (split at $h:ident <;> [skip; (cases $h:ident); (cases $h:ident)]))

/-- The value that a string, an integer or a set is read from. -/
macro "scal_ok " h:ident : tactic => `(tactic| first
  | (replace $h:ident := eval_string_ok $h)
  | (replace $h:ident := eval_int_ok $h)
  | (replace $h:ident := eval_set_ok $h)
  | skip)

/-- An operation of two scalars: it is evaluated from the same values in both environments. -/
macro "resp_two " ha:ident hb:ident iha:ident ihb:ident hO:ident hty:ident hS:ident hP:ident :
    tactic => `(tactic| (
  intro hs N env env' hw hC h1 h2 v hv
  simp only [respB, Bool.and_eq_true] at hs
  rw [fevalA] at hv
  ok_case hv
  next x hx =>
  ok_case hv
  next y hy =>
  scal_ok hx
  scal_ok hy
  obtain ⟨m1, hx'⟩ := h1.scal $hO $hty $hS $hP hw hC h2 $ha rfl hx ($iha hs.1 hw hC h1 h2 hx)
  obtain ⟨m2, hy'⟩ := h1.scal $hO $hty $hS $hP hw hC h2 $hb rfl hy ($ihb hs.2 hw hC h1 h2 hy)
  refine ⟨max m1 m2, v, ?_⟩
  rw [fevalA]
  simp only [feval_stringA, feval_intA, ev_mono $hO (le_max_left m1 m2) hx',
    ev_mono $hO (le_max_right m1 m2) hy']
  exact hv))

/-- An operation of a scalar. -/
macro "resp_one " ha:ident iha:ident hO:ident hty:ident hS:ident hP:ident :
    tactic => `(tactic| (
  intro hs N env env' hw hC h1 h2 v hv
  simp only [respB] at hs
  rw [fevalA] at hv
  ok_case hv
  next x hx =>
  scal_ok hx
  obtain ⟨m1, hx'⟩ := h1.scal $hO $hty $hS $hP hw hC h2 $ha rfl hx ($iha hs hw hC h1 h2 hx)
  refine ⟨m1, v, ?_⟩
  rw [fevalA]
  simp only [feval_stringA, feval_intA, hx']
  exact hv))

/-- An operation of a set and of another, or of an element, has a value where its operands do, as `t`
says of the elements that the operands have. -/
macro "resp_set " ha:ident hb:ident iha:ident ihb:ident hO:ident hty:ident hS:ident
    hP:ident t:term : tactic => `(tactic| (
  intro hs N env env' hw hC h1 h2 v hv
  simp only [respB, Bool.and_eq_true] at hs
  obtain ⟨⟨hsa, hsb⟩, hc⟩ := hs
  rw [tyE_eq $ha] at hc
  have hcmp := cmpOk_of_eqTy ($hS).data $hO ($hP).data (eqTy_of_check ($hS).data hc)
  rw [fevalA] at hv
  ok_case hv
  next x0 hx0 =>
  ok_case hv
  next y0 hy0 =>
  scal_ok hx0
  scal_ok hy0
  obtain ⟨n, x, hx⟩ := $iha hsa hw hC h1 h2 hx0
  obtain ⟨m, y, hy⟩ := $ihb hsb hw hC h1 h2 hy0
  have hx' := (h2.val $hO $hty $hS $hP hw hC $ha hx).1
  have hy' := (h2.val $hO $hty $hS $hP hw hC $hb hy).1
  have hx := ev_mono $hO (le_max_left n m) hx
  have hy := ev_mono $hO (le_max_right n m) hy
  first
    | (obtain ⟨X, xs, ex, -, -, hxs⟩ := hasV_set hx'
       subst ex
       obtain ⟨Y, ys, ey, -, -, hys⟩ := hasV_set hy'
       subst ey
       obtain ⟨z, hz⟩ := $t hcmp (max n m) xs ys hxs hys
       exact ⟨max n m, _, by rw [fevalA]; simp only [feval_setA, hx, hy, set_elems, hz]; rfl⟩)
    | (obtain ⟨X, xs, ex, -, -, hxs⟩ := hasV_set hx'
       subst ex
       obtain ⟨z, hz⟩ := $t hcmp (max n m) xs y hxs hy'
       exact ⟨max n m, _, by rw [fevalA]; simp only [feval_setA, hx, hy, set_elems, hz]; rfl⟩)
    | (obtain ⟨Y, ys, ey, -, -, hys⟩ := hasV_set hy'
       subst ey
       obtain ⟨z, hz⟩ := $t hcmp (max n m) ys x hys hx'
       exact ⟨max n m, _, by rw [fevalA]; simp only [feval_setA, hx, hy, set_elems, hz]; rfl⟩)))

set_option maxHeartbeats 1600000 in
/-- An expression that `respB` accepts has a value in one environment where it has one in another whose
values are the same SMT values. -/
theorem resp_feval [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {n : Int} {Rs : List Id} (hR : ∀ s ∈ S, s.name ∈ Rs → RespAt G O P D n s)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    respB D S Rs e Γ = true → ∀ {N : SmtModel} {env env' : Env}, model_wf N →
      (∀ m, CallsOk G O P D S m N) → EnvAt D Γ N env → EnvAt D Γ N env' →
      ∀ {v}, feval G O P n env e = .Ok v → ∃ m v', feval G O P m env' e = .Ok v' := by
  induction h with
  | var hx _ =>
    intro _ _ _ _ _ _ _ h2 _ _
    obtain ⟨v, hv⟩ := h2.bd _ _ hx
    exact ⟨0, v, by rw [fevalA]; exact hv⟩
  | int _ | bool _ | bvLit _ _ _ | strLit _ => intros; exact ⟨0, _, by rw [fevalA]⟩
  | frac hd => intros; exact ⟨0, _, by rw [fevalA]; simp [real, hd]; rfl⟩
  | plus ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | minus ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | times ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | div ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rem ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | mod ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvPlus ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvMinus ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvTimes ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvDiv ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvRem ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvMod ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | sDiv ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | sRem ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | sMod ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvAnd ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvOr ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvXor ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvShl ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvAShr ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvLShr ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rPlus ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rMinus ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rTimes ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rDiv ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | lt ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | gt ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | le ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | ge ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvLt ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvGt ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvLe ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | bvGe ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | sLt ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | sGt ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | sLe ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | sGe ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rLt ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rGt ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rLe ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | rGe ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | strConcat ha hb iha ihb => resp_two ha hb iha ihb hO hty hS hP
  | uminus ha iha => resp_one ha iha hO hty hS hP
  | bvNeg ha iha => resp_one ha iha hO hty hS hP
  | rNeg ha iha => resp_one ha iha hO hty hS hP
  | bvNot ha iha => resp_one ha iha hO hty hS hP
  | u2s ha iha => resp_one ha iha hO hty hS hP
  | s2u ha iha => resp_one ha iha hO hty hS hP
  | narrow ha _ _ iha => resp_one ha iha hO hty hS hP
  | widen ha _ iha => resp_one ha iha hO hty hS hP
  | bv2int ha iha => resp_one ha iha hO hty hS hP
  | int2bv ha _ iha => resp_one ha iha hO hty hS hP
  | strLen ha iha => resp_one ha iha hO hty hS hP
  | substr ha hb hc iha ihb ihk =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, Bool.and_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next x hx =>
    ok_case hv
    next y hy =>
    ok_case hv
    next z hz =>
    scal_ok hx
    scal_ok hy
    scal_ok hz
    obtain ⟨m1, hx'⟩ := h1.scal hO hty hS hP hw hC h2 ha rfl hx (iha hs.1.1 hw hC h1 h2 hx)
    obtain ⟨m2, hy'⟩ := h1.scal hO hty hS hP hw hC h2 hb rfl hy (ihb hs.1.2 hw hC h1 h2 hy)
    obtain ⟨m3, hz'⟩ := h1.scal hO hty hS hP hw hC h2 hc rfl hz (ihk hs.2 hw hC h1 h2 hz)
    refine ⟨max m1 (max m2 m3), v, ?_⟩
    rw [fevalA]
    simp only [feval_stringA, feval_intA, ev_mono hO (le_max_left _ _) hx',
      ev_mono hO ((le_max_left m2 m3).trans (le_max_right _ _)) hy',
      ev_mono hO ((le_max_right m2 m3).trans (le_max_right _ _)) hz']
    exact hv
  | not ha iha =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB] at hs
    rw [fevalA] at hv
    ok_case hv
    next b hb =>
    have hb := eval_bool_ok hb
    obtain ⟨m1, hb'⟩ := h1.scal hO hty hS hP hw hC h2 ha rfl hb (iha hs hw hC h1 h2 hb)
    exact ⟨m1, _, by rw [fevalA]; simp only [feval_boolA, hb']; rfl⟩
  | implies ha hb iha ihb =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, Bool.and_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next b hx =>
    have hx := eval_bool_ok hx
    obtain ⟨m1, hx'⟩ := h1.scal hO hty hS hP hw hC h2 ha rfl hx (iha hs.1 hw hC h1 h2 hx)
    cases b with
    | false => exact ⟨m1, .BoolV true, by rw [fevalA]; simp [feval_boolA, hx']⟩
    | true =>
      simp only [dite_true] at hv
      ok_case hv
      next c hy =>
      have hy := eval_bool_ok hy
      obtain ⟨m2, hy'⟩ := h1.scal hO hty hS hP hw hC h2 hb rfl hy (ihb hs.2 hw hC h1 h2 hy)
      refine ⟨max m1 m2, .BoolV c, ?_⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left m1 m2) hx', ev_mono hO (le_max_right m1 m2) hy',
        dite_true]
  | ite hc ha hb ihk iha ihb =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, Bool.and_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next b hx =>
    have hx := eval_bool_ok hx
    obtain ⟨m1, hx'⟩ := h1.scal hO hty hS hP hw hC h2 hc rfl hx (ihk hs.1.1 hw hC h1 h2 hx)
    cases b with
    | true =>
      obtain ⟨m2, y, hy'⟩ := iha hs.1.2 hw hC h1 h2 (by simpa using hv)
      refine ⟨max m1 m2, y, ?_⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left m1 m2) hx', dite_true]
      exact ev_mono hO (le_max_right m1 m2) hy'
    | false =>
      obtain ⟨m2, y, hy'⟩ := ihb hs.2 hw hC h1 h2 (by simpa using hv)
      refine ⟨max m1 m2, y, ?_⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left m1 m2) hx', Bool.false_eq_true, dite_false]
      exact ev_mono hO (le_max_right m1 m2) hy'
  | assume hp hb ihp ihb =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, Bool.and_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next b hx =>
    have hx := eval_bool_ok hx
    obtain ⟨m1, hx'⟩ := h1.scal hO hty hS hP hw hC h2 hp rfl hx (ihp hs.1 hw hC h1 h2 hx)
    cases b with
    | false => simp at hv
    | true =>
      obtain ⟨m2, y, hy'⟩ := ihb hs.2 hw hC h1 h2 (by simpa using hv)
      refine ⟨max m1 m2, y, ?_⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left m1 m2) hx', dite_true]
      exact ev_mono hO (le_max_right m1 m2) hy'
  | and hes ih =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, List.all_eq_true] at hs
    rw [fevalA] at hv
    obtain ⟨m, v', h⟩ := resp_and hO hty hS hP hw hC h1 h2 hes
      (fun e he => ih e he (hs e he) hw hC h1 h2) hv
    exact ⟨m, v', by rw [fevalA]; exact h⟩
  | or hes ih =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, List.all_eq_true] at hs
    rw [fevalA] at hv
    obtain ⟨m, v', h⟩ := resp_or hO hty hS hP hw hC h1 h2 hes
      (fun e he => ih e he (hs e he) hw hC h1 h2) hv
    exact ⟨m, v', by rw [fevalA]; exact h⟩
  | equals ha hb _ iha ihb =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, Bool.and_eq_true] at hs
    obtain ⟨⟨hsa, hsb⟩, hc⟩ := hs
    rw [tyE_eq ha] at hc
    rw [fevalA] at hv
    ok_case hv
    next x0 hx0 =>
    ok_case hv
    next y0 hy0 =>
    obtain ⟨n, x, hx⟩ := iha hsa hw hC h1 h2 hx0
    obtain ⟨m, y, hy⟩ := ihb hsb hw hC h1 h2 hy0
    refine ⟨max n m, .BoolV (decide (trV D x = trV D y)), ?_⟩
    rw [fevalA, ev_mono hO (le_max_left n m) hx, ev_mono hO (le_max_right n m) hy]
    simp only [value_eq_hasV hS.data hO P hP.data (eqTy_of_check hS.data hc)
      (h2.val hO hty hS hP hw hC ha hx).1 (h2.val hO hty hS hP hw hC hb hy).1]
  | letIn hx hu ha hb iha ihb =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, Bool.and_eq_true] at hs
    rw [tyE_eq ha] at hs
    rw [fevalA] at hv
    ok_case hv
    next x hx0 =>
    obtain ⟨m1, x', hx'⟩ := iha hs.1 hw hC h1 h2 hx0
    obtain ⟨a1, a2⟩ := h1.val hO hty hS hP hw hC ha hx0
    obtain ⟨b1, b2⟩ := h2.val hO hty hS hP hw hC ha hx'
    have hM1 := fun m => letIn_model (G := G) (O := O) (P := P) (n := m) hS hx a1 hw (hC m) h1.vars a2
    have hM2 := letIn_model (G := G) (O := O) (P := P) (n := 0) hS hx b1 hw (hC 0) h2.vars b2
    obtain ⟨m2, v', hv'⟩ := ihb hs.2 (hM1 0).1 (fun m => (hM1 m).2.1)
      ⟨(hM1 0).2.2, envTy_bind h1.ty a1, envBd_bind h1.bd, (types_bind _ _ _).trans h1.tys⟩
      ⟨hM2.2.2, envTy_bind h2.ty b1, envBd_bind h2.bd, (types_bind _ _ _).trans h2.tys⟩ hv
    refine ⟨max m1 m2, v', ?_⟩
    rw [fevalA, ev_mono hO (le_max_left m1 m2) hx']
    exact ev_mono hO (le_max_right m1 m2) hv'
  | isCons _ ha iha =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB] at hs
    rw [fevalA] at hv
    ok_case hv
    rename_i hx
    obtain ⟨m, x, hx'⟩ := iha hs hw hC h1 h2 hx
    obtain ⟨_, _, _, _, _, rfl, -⟩ := hasV_data (h2.val hO hty hS hP hw hC ha hx').1
    exact ⟨m, _, by rw [fevalA, hx']⟩
  | tupSel ha h1' hT iha =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB] at hs
    obtain ⟨x0, hx0⟩ : ∃ x, feval G O P n env _ = .Ok x := by
      rw [fevalA] at hv
      ok_case hv
      exact ⟨_, ‹_›⟩
    obtain ⟨m, x, hx⟩ := iha hs hw hC h1 h2 hx0
    obtain ⟨vs, rfl, hvs⟩ := hasV_tuple (h2.val hO hty hS hP hw hC ha hx).1
    obtain ⟨v, hv⟩ := nth_ok h1' (by rw [hvs.length_eq]; exact (List.getElem?_eq_some_iff.mp hT).1)
    exact ⟨m, v, by rw [fevalA, hx]; exact hv⟩
  | @invoke Γ s args hf hl hT hpr ih =>
    intro hs N env env' hw hC h1 h2 v hv
    obtain ⟨hsm, -⟩ := findSig_spec hf
    simp only [respB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hs
    rw [fevalA] at hv
    ok_case hv
    next vs hvs =>
    obtain ⟨m1, vs', hvs', a, b, c⟩ := resp_vals hO hty hS hP hw hC h1 h2 (by simpa using hl) hT
      (fun p hp => ih p hp (hs.1 _ (List.of_mem_zip hp).1) hw hC h1 h2) hvs
    rw [h1.tys] at hv
    have hr : SRes G O P n s vs v := .inl ⟨hpr, hv⟩
    obtain ⟨m2, v', hr'⟩ := hR s hsm hs.2 vs vs' v a b c hr
    have hf' : s.app = false := by
      rcases sres_cases hP hsm hr with h | h
      · exact h.1
      · exact absurd hv (h.1.no_call _ _ _ _)
    refine ⟨max m1 m2, v', ?_⟩
    rw [fevalA, evals_mono hO (le_max_left m1 m2) hvs']
    simp only [h2.tys]
    exact (fcall_mono_all hO (le_max_right m1 m2) _ _ _ _).ok (hr'.call_of hf')
  | @app Γ f args As B s hf hfT hl hT ihf ih =>
    intro hs N env env' hw hC h1 h2 v hv
    obtain ⟨hsm, happ, hps, -⟩ := findApp_spec hf
    simp only [respB, Bool.and_eq_true, List.all_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next x hx =>
    ok_case hv
    next vs hvs =>
    obtain ⟨m0, x', hx'⟩ := ihf hs.1 hw hC h1 h2 hx
    obtain ⟨m1, vs', hvs', a, b, c⟩ := resp_vals hO hty hS hP hw hC h1 h2 hl hT
      (fun p hp => ih p hp (hs.2 _ (List.of_mem_zip hp).1) hw hC h1 h2) hvs
    obtain ⟨a1, a2⟩ := h1.val hO hty hS hP hw hC hfT hx
    obtain ⟨b1, b2⟩ := h2.val hO hty hS hP hw hC hfT hx'
    obtain ⟨m2, v', hv', -⟩ := (hP.app hsm happ).2.2.2.2.1 n x vs v x' vs'
      (by rw [hps]; exact .cons a1 a) (by rw [hps]; exact .cons b1 b)
      (by simp only [List.map_cons, c, a2.symm.trans b2]) hv
    refine ⟨max m0 (max m1 m2), v', ?_⟩
    rw [fevalA, ev_mono hO (le_max_left _ _) hx']
    simp only
    rw [evals_mono hO ((le_max_left m1 m2).trans (le_max_right _ _)) hvs']
    exact (fapply_mono_all hO ((le_max_right m1 m2).trans (le_max_right _ _)) _ _).ok hv'
  | @adt _ c d i fs _ hc hl hT ih =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, List.all_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next vs hvs =>
    obtain ⟨m, vs', hvs', -⟩ := resp_vals hO hty hS hP hw hC h1 h2 (by simpa using hl) hT
      (fun p hp => ih p hp (hs _ (List.of_mem_zip hp).1) hw hC h1 h2) hvs
    cases P with
    | Program _ _ _ _ _ _ =>
    obtain ⟨⟨_, hlc, _⟩, hls⟩ := hP.data.1 c d i fs hc
    refine ⟨m, .ADTV c (erase_all (O.resolve_all (env_types env') [])) vs', ?_⟩
    rw [fevalA, hvs']
    simp only [fconstructA, hlc, hls]
  | tuple _ hl hT ih =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, List.all_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next vs hvs =>
    obtain ⟨m, vs', hvs', -⟩ := resp_vals hO hty hS hP hw hC h1 h2 hl hT
      (fun p hp => ih p hp (hs _ (List.of_mem_zip hp).1) hw hC h1 h2) hvs
    exact ⟨m, _, by rw [fevalA, hvs']⟩
  | @sel Γ a s d i j T hsl ha iha =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB] at hs
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hsl
    have hc := findCtor_of hS.data hd hi
    have hPD := hP.data
    obtain ⟨x0, hx⟩ : ∃ x, feval G O P n env a = .Ok x := by
      rw [fevalA] at hv
      ok_split hv
      exact ⟨_, ‹_›⟩
    obtain ⟨c1, vs1, d2, i2, fs2, rfl, hc2, hn2, hvs2⟩ :=
      hasV_data (h1.val hO hty hS hP hw hC ha hx).1
    rw [fevalA, hx] at hv
    simp only at hv
    obtain ⟨m, x', hx'⟩ := iha hs hw hC h1 h2 hx
    have hcons : HasTy D S Γ (.IsConstructor a c) .BooleanType := .isCons hc ha
    obtain ⟨c', vs, d', i', fs', rfl, hc', hn, hvs⟩ := hasV_data (h2.val hO hty hS hP hw hC ha hx').1
    -- both values are of the same constructor, which is that of the field
    have e1 := (h1.val hO hty hS hP hw hC hcons (n := n) (v := .BoolV (decide (c = c1)))
      (by rw [fevalA, hx])).2
    have e2 := (h2.val hO hty hS hP hw hC hcons (n := m) (v := .BoolV (decide (c = c')))
      (by rw [fevalA, hx'])).2
    have hcc : c = c1 := by
      obtain ⟨hd2, hi2⟩ := findCtor_spec hc2
      obtain rfl : d2 = d := data_eq_of_name hS.data.nodup hd2 hd hn2
      have hsel : select_field (fs2.map fun f => Param.Param f.1 f.2) vs1 s = .Ok v := by
        cases P with
        | Program fns cs ss is eq _ =>
        obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c1 d2 i2 fs2 hc2
        simp only [hlc, Graph.Reads.sel (G := G) s] at hv
        rw [← select_field_params hps]
        exact hv
      obtain ⟨j', T', hj', -⟩ := select_field_spec fs2 vs1 hsel
      have hfs := findSel_of hS.data hd2 hi2 hj'
      rw [hsl] at hfs
      cases hfs
      rw [hi] at hi2
      exact congrArg Prod.fst (Option.some.inj hi2)
    have hcc' : c = c' := by
      have := e1.symm.trans e2
      simpa [trV, hcc] using this
    subst hcc'
    rw [hc] at hc'
    cases hc'
    obtain ⟨u, hu⟩ := select_field_ok (by simpa using hvs.length_eq) hj
    refine ⟨m, u, ?_⟩
    rw [fevalA, hx']
    cases P with
    | Program fns cs ss is eq _ =>
    obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c d i fs hc
    simp only [hlc, Graph.Reads.sel (G := G) s]
    rw [select_field_params hps]
    exact hu
  | setUnion ha hb _ iha ihb =>
    resp_set ha hb iha ihb hO hty hS hP
      (fun hC n xs ys hx hy => insert_all_total (n := n) (xs := xs) (vs := ys) hO hC hx hy)
  | setInter ha hb _ iha ihb =>
    resp_set ha hb iha ihb hO hty hS hP
      (fun hC n xs ys hx hy => filter_total (n := n) (keep := true) (xs := xs) (ys := ys) hO hC hy hx)
  | setDiff ha hb _ iha ihb =>
    resp_set ha hb iha ihb hO hty hS hP
      (fun hC n xs ys hx hy => filter_total (n := n) (keep := false) (xs := xs) (ys := ys) hO hC hy hx)
  | subsetOf ha hb _ iha ihb =>
    resp_set ha hb iha ihb hO hty hS hP
      (fun hC n xs ys hx hy => subset_total (n := n) (xs := xs) (ys := ys) hO hC hx hy)
  | setAdd ha hb _ iha ihb =>
    resp_set ha hb iha ihb hO hty hS hP
      (fun hC n xs v hx hv => (insert_total (n := n) (xs := xs) (v := v) hO hC hx hv).imp
        fun _ h => h.1)
  | elementOf ha hb _ iha ihb =>
    resp_set ha hb iha ihb hO hty hS hP
      (fun hC n xs v hx hv => contains_ok (n := n) (xs := xs) (v := v) hO hC hx hv)
  | setEmpty _ =>
    intros
    exact ⟨0, _, by rw [fevalA, feval_listA]; simp only [set_insert_all]; rfl⟩
  | @setOne _ _ A ha _ iha =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, List.all_cons, List.all_nil, Bool.and_true] at hs
    rw [fevalA, feval_listA] at hv
    ok_case hv
    next vs hvs =>
    ok_case hvs
    next x hx =>
    obtain ⟨m, x', hx'⟩ := iha hs hw hC h1 h2 hx
    refine ⟨m, .SetV (O.resolve (env_types env') A) [x'], ?_⟩
    rw [fevalA, feval_listA, hx']
    simp only [feval_listA, set_insert_all_one hO]
  | mapApply hm hk ihm ihk =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, Bool.and_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next mv0 hmv0 =>
    ok_case hv
    next x0 hx0 =>
    obtain ⟨m1, mv, hmv⟩ := ihm hs.1 hw hC h1 h2 hmv0
    obtain ⟨m2, x, hx⟩ := ihk hs.2 hw hC h1 h2 hx0
    have hmT := (h2.val hO hty hS hP hw hC hm hmv).1
    have hEM := (hasV_fragTy hmT).2.2.2
    obtain ⟨_, _, xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map hmT
    have hg := (map_get_hasV hS.data hO P hP.data hEM.1 (fuel := max m1 m2) hxs hd
      (h2.val hO hty hS hP hw hC hk hx).1).1
    exact ⟨max m1 m2, _, by
      rw [fevalA, ev_mono hO (le_max_left m1 m2) hmv, ev_mono hO (le_max_right m1 m2) hx]; exact hg⟩
  | mapUpdated hm hk hu ihm ihk ihu =>
    intro hs N env env' hw hC h1 h2 v hv
    simp only [respB, Bool.and_eq_true] at hs
    rw [fevalA] at hv
    ok_case hv
    next mv0 hmv0 =>
    ok_case hv
    next x0 hx0 =>
    ok_case hv
    next y0 hy0 =>
    obtain ⟨m1, mv, hmv⟩ := ihm hs.1.1 hw hC h1 h2 hmv0
    obtain ⟨m2, x, hx⟩ := ihk hs.1.2 hw hC h1 h2 hx0
    obtain ⟨m3, y, hy⟩ := ihu hs.2 hw hC h1 h2 hy0
    have hmT := (h2.val hO hty hS hP hw hC hm hmv).1
    have hEM := (hasV_fragTy hmT).2.2.2
    obtain ⟨_, _, xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map hmT
    obtain ⟨_, hr⟩ := put_total (cmpOk_of_eqTy hS.data hO hP.data hEM.1)
      (n := max m1 (max m2 m3)) (v := y) (h2.val hO hty hS hP hw hC hk hx).1 hxs
    exact ⟨max m1 (max m2 m3), _, by
      rw [fevalA, ev_mono hO (le_max_left _ _) hmv,
        ev_mono hO ((le_max_left m2 m3).trans (le_max_right _ _)) hx,
        ev_mono hO ((le_max_right m2 m3).trans (le_max_right _ _)) hy]
      simp only [hr]
      rfl⟩
  | assumeAll _ _ _ _ _ _ | assumeAlls _ _ _ _ _ _ _ _ | assumeP _ _ _ =>
    intro hs
    simp [respB] at hs

end Sound

end Inox.Rules
