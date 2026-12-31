/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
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
# The value that a term may have, also through function values

`geval` evaluates ground terms of literals and operations. A term may also call functions of the
program and compute with function values and constructions that hold them, as the union of two
sets of integers given by their characteristic functions, whatever the types and the order of the
functions. `ceval` evaluates such terms, in an environment that gives what is known of the values
of the variables, to a value up to what isn't known of it (`CVal`, `Rep`): a closure has the known
values of the variables that it captures.

Wherever the semantics gives a term a value, with any fuel, `ceval` represents it (`ceval_sound`).
So it takes no notice of what assumptions assume and of the invariants of the constructions, as the
term has no value where these fail. A term that `ceval` evaluates to a Boolean never holds or fails
otherwise (`evalsTo_never`).
-/

namespace Inox.ClosedEval

open Inox.Semantics Inox.Simplified Inox.Closures

/-! ## Values -/

mutual
/-- What is known of a value: nothing, that it is a literal, a closure with the values of the
variables that it captures, or a construction with the values of its fields. -/
inductive CVal where
  | unk
  | lit (v : Value)
  | clo (ps : List Param) (b : Expr) (g : CEnv)
  | adt (c : Id) (g : CEnv)
  | tup (g : CEnv)
/-- Values of variables, or of fields. -/
inductive CEnv where
  | nil
  | cons (x : Id) (c : CVal) (g : CEnv)
end

mutual
/-- The values of the semantics that a value represents. -/
def Rep : CVal → Value → Prop
  | .unk, _ => True
  | .lit w, v => v = w
  | .clo ps b g, v => ∃ tys vars, v = .ClosureV ps b (.Env tys vars) ∧ RepE g vars
  | .adt c g, v => ∃ tps vs, v = .ADTV c tps vs ∧ RepF g vs
  | .tup g, v => ∃ vs, v = .TupleV vs ∧ RepF g vs
/-- The bindings give the variables the values that these represent. -/
def RepE : CEnv → List Binding → Prop
  | .nil, _ => True
  | .cons x c g, vars => (∃ w, lookup_var vars x = .Ok w ∧ Rep c w) ∧ RepE g vars
/-- The values are represented by those of the fields, in their order. -/
def RepF : CEnv → List Value → Prop
  | .nil, [] => True
  | .cons _ c g, v :: vs => Rep c v ∧ RepF g vs
  | _, _ => False
end

/-- The value of a variable. -/
def CEnv.get (x : Id) : CEnv → CVal
  | .nil => .unk
  | .cons y c g => if x = y then c else g.get x

/-- The value at a position, from 1. -/
def CEnv.at (i : Int) : CEnv → CVal
  | .nil => .unk
  | .cons _ c g => if i = 1 then c else g.at (i - 1)

/-- Whether something is known of the value of each variable. -/
def CEnv.known : CEnv → Bool
  | .nil => true
  | .cons _ .unk _ => false
  | .cons _ _ g => g.known

/-- The variables that satisfy `p`. -/
def CEnv.keep (p : Id → Bool) : CEnv → CEnv
  | .nil => .nil
  | .cons y c g => if p y then .cons y c (g.keep p) else g.keep p

/-- The names of the variables. -/
def CEnv.names : CEnv → List Id
  | .nil => []
  | .cons y _ g => y :: g.names

/-- `g` with the variables of `a`, whose first ones shadow the others. -/
def CEnv.over : CEnv → CEnv → CEnv
  | .nil, g => g
  | .cons x c a, g => .cons x c ((a.over g).keep (· != x))

theorem repE_get {vars : List Binding} {x : Id} {v : Value} (hv : lookup_var vars x = .Ok v) :
    ∀ {g : CEnv}, RepE g vars → Rep (g.get x) v
  | .nil, _ => by simp [CEnv.get, Rep]
  | .cons y d g, hg => by
    simp only [RepE] at hg
    simp only [CEnv.get]
    split
    · next hxy =>
      subst hxy
      obtain ⟨w, hw, hr⟩ := hg.1
      rw [hv] at hw; cases hw; exact hr
    · exact repE_get hv hg.2

theorem repE_keep {vars vars' : List Binding} {p : Id → Bool}
    (h : ∀ x, p x = true → lookup_var vars' x = lookup_var vars x) :
    ∀ {g : CEnv}, RepE g vars → RepE (g.keep p) vars'
  | .nil, _ => by simp [CEnv.keep, RepE]
  | .cons y d g, hg => by
    simp only [RepE] at hg
    simp only [CEnv.keep]
    split
    · next hy => simp only [RepE]; exact ⟨by rw [h y hy]; exact hg.1, repE_keep h hg.2⟩
    · exact repE_keep h hg.2

theorem repF_select {x : Id} {v : Value} : ∀ {g : CEnv} {vs : List Value} {fields : List Param},
    RepF g vs → g.names = param_ids fields → select_field fields vs x = .Ok v → Rep (g.get x) v
  | .nil, _, _, _, _, _ => by simp [CEnv.get, Rep]
  | .cons _ _ _, [], _, hg, _, _ => by simp [RepF] at hg
  | .cons _ _ _, _ :: _, [], _, hn, _ => by simp [CEnv.names, param_ids] at hn
  | .cons y d g, w :: vs, .Param f T :: fields, hg, hn, h => by
    simp only [RepF] at hg
    simp only [CEnv.names, param_ids, List.cons.injEq] at hn
    obtain ⟨rfl, hn⟩ := hn
    simp only [select_field] at h
    simp only [CEnv.get]
    by_cases hx : x = y
    · subst hx
      simp only [dite_true, Result.Ok.injEq] at h
      subst h
      simp only [ite_true]
      exact hg.1
    · have hx' : ¬ y = x := fun he => hx he.symm
      simp only [hx', dite_false] at h
      simp only [hx, ite_false]
      exact repF_select hg.2 hn h

theorem repF_at {v : Value} : ∀ {g : CEnv} {vs : List Value} {i : Int},
    RepF g vs → nth vs i = .Ok v → Rep (g.at i) v
  | .nil, _, _, _, _ => by simp [CEnv.at, Rep]
  | .cons _ _ _, [], _, hg, _ => by simp [RepF] at hg
  | .cons y d g, w :: vs, i, hg, h => by
    simp only [RepF] at hg
    rw [nth] at h
    simp only [CEnv.at]
    split at h
    · next hi => cases h; rw [ite_eq_left hi]; exact hg.1
    · next hi => rw [ite_eq_right hi]; exact repF_at hg.2 h

theorem bind_len : ∀ {ps : List Id} {vs : List Value} {bs : List Binding},
    bind_all ps vs = .Ok bs → ps.length = vs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | _ :: ps, _ :: vs, _, h => by
    simp only [bind_all] at h
    split at h
    · next hb => simp [bind_len hb]
    · cases h
    · cases h

theorem append_env_empty : ∀ bs : List Binding, append_env bs [] = bs
  | [] => by simp [append_env]
  | b :: bs => by simp [append_env, append_env_empty bs]

/-- The bindings of the parameters over those of an environment. -/
theorem repE_over {vars : List Binding} : ∀ {a g : CEnv} {vs : List Value}, RepF a vs →
    RepE g vars → ∃ bs, bind_all a.names vs = .Ok bs ∧ RepE (a.over g) (append_env bs vars)
  | .nil, g, [], _, hg => ⟨[], by simp [CEnv.names, bind_all], by simpa [CEnv.over, append_env] using hg⟩
  | .nil, _, _ :: _, h, _ => by simp [RepF] at h
  | .cons _ _ _, _, [], h, _ => by simp [RepF] at h
  | .cons x c a, g, v :: vs, h, hg => by
    simp only [RepF] at h
    obtain ⟨bs, hb, hr⟩ := repE_over h.2 hg
    refine ⟨.Binding x v :: bs, by simp [CEnv.names, bind_all, hb], ?_⟩
    simp only [CEnv.over, RepE, append_env]
    refine ⟨⟨v, by simp [lookup_var], h.1⟩, repE_keep (fun y hy => ?_) hr⟩
    simp only [bne_iff_ne, ne_eq] at hy
    simp [lookup_var, hy]

/-! ## Evaluation -/

/-- The literal of a value. -/
def litE : Value → Option Expr
  | .IntV i => some (.IntegerLiteral i)
  | .BoolV b => some (.BooleanLiteral b)
  | .StringV cs => some (.StringLiteral cs)
  | .BVV s w x => some (.BVLiteral s w x)
  | .RealV n d => if (okOf (real n d)).any (litEq (.RealV n d)) then some (.FractionLiteral n d) else none
  | .FPV e s x => if fp_canonical e s x = x then some (.FPLiteral e s x) else none
  | _ => none

/-- The operations of two operands whose results depend only on the values of these. -/
def binOp : Expr → Option ((Expr → Expr → Expr) × Expr × Expr)
  | .Plus a b => some (.Plus, a, b)
  | .Minus a b => some (.Minus, a, b)
  | .Times a b => some (.Times, a, b)
  | .Division a b => some (.Division, a, b)
  | .Remainder a b => some (.Remainder, a, b)
  | .Modulo a b => some (.Modulo, a, b)
  | .LessThan a b => some (.LessThan, a, b)
  | .GreaterThan a b => some (.GreaterThan, a, b)
  | .LessEquals a b => some (.LessEquals, a, b)
  | .GreaterEquals a b => some (.GreaterEquals, a, b)
  | .Equals a b => some (.Equals, a, b)
  | _ => none

/-- The literals among the values of the variables. -/
def CEnv.lits : CEnv → List (Id × Expr)
  | .nil => []
  | .cons x (.lit v) g => match litE v with
    | some e => (x, e) :: g.lits
    | none => g.lits
  | .cons _ _ g => g.lits

/-- The values that `f` gives to the expressions, under the names `xs`. -/
def argsBy (f : Expr → CVal) : List Id → List Expr → CEnv
  | x :: xs, e :: es => .cons x (f e) (argsBy f xs es)
  | _, _ => .nil

/-- What is known of the value of `e` where `g` gives what is of those of its variables, in a
program of the functions `fns` and the constructors `cs`, `n` deep. What follows an operand of
which nothing is known is evaluated half as deep, as the evaluation of a function that calls itself
twice, and never returns, takes too long otherwise. -/
def ceval (fns : List FunDef) (cs : List Constructor) : Nat → CEnv → Expr → CVal
  | 0, _, _ => .unk
  | n + 1, g, e =>
    match e with
    | .Variable x => g.get x
    | .Lambda ps b => .clo ps b (g.keep fun x => occurs_free x (.Lambda ps b))
    | .Let x v b => ceval fns cs n ((CEnv.cons x (ceval fns cs n g v) .nil).over g) b
    | .Assume _ b | .PropAssume _ b => ceval fns cs n g b
    | .IfExpr p a b => match ceval fns cs n g p with
      | .lit (.BoolV true) => ceval fns cs n g a
      | .lit (.BoolV false) => ceval fns cs n g b
      | _ => .unk
    | .Not a => match ceval fns cs n g a with
      | .lit (.BoolV b) => .lit (.BoolV (!b))
      | _ => .unk
    | .Implies a b => match ceval fns cs n g a with
      | .lit (.BoolV true) => match ceval fns cs n g b with
        | .lit (.BoolV c) => .lit (.BoolV c)
        | _ => .unk
      | .lit (.BoolV false) => .lit (.BoolV true)
      | _ => match ceval fns cs (n / 2) g b with
        | .lit (.BoolV true) => .lit (.BoolV true)
        | _ => .unk
    | .And [] => .lit (.BoolV true)
    | .And (a :: es) => match ceval fns cs n g a with
      | .lit (.BoolV true) => ceval fns cs n g (.And es)
      | .lit (.BoolV false) => .lit (.BoolV false)
      | _ => match ceval fns cs (n / 2) g (.And es) with
        | .lit (.BoolV false) => .lit (.BoolV false)
        | _ => .unk
    | .Or [] => .lit (.BoolV false)
    | .Or (a :: es) => match ceval fns cs n g a with
      | .lit (.BoolV true) => .lit (.BoolV true)
      | .lit (.BoolV false) => ceval fns cs n g (.Or es)
      | _ => match ceval fns cs (n / 2) g (.Or es) with
        | .lit (.BoolV true) => .lit (.BoolV true)
        | _ => .unk
    | .ADT c _ es => match lookup_ctor cs c with
      | .Ok (.Constructor _ _ fields) =>
        if fields.length = es.length then
          .adt c (argsBy (ceval fns cs n g) (param_ids fields) es)
        else .unk
      | _ => .unk
    | .ADTSelector a f => match ceval fns cs n g a with
      | .adt c h => match lookup_ctor cs c with
        | .Ok (.Constructor _ _ fields) => if h.names = param_ids fields then h.get f else .unk
        | _ => .unk
      | _ => .unk
    | .IsConstructor a c => match ceval fns cs n g a with
      | .adt d _ => .lit (.BoolV (decide (c = d)))
      | _ => .unk
    | .Tuple es => .tup (argsBy (ceval fns cs n g) (es.map fun _ => "") es)
    | .TupleSelect a i => match ceval fns cs n g a with
      | .tup h => h.at i
      | _ => .unk
    | .FunctionInvocation f _ es => match lookup_fun fns f with
      | .Ok (.FunDef _ _ params _ _ body) =>
        let a := argsBy (ceval fns cs n g) params es
        ceval fns cs (if a.known then n else n / 2) (a.over .nil) body
      | _ => .unk
    | .Application h es => match ceval fns cs n g h with
      | .clo ps b g' =>
        let a := argsBy (ceval fns cs n g) (param_ids ps) es
        ceval fns cs (if a.known then n else n / 2) (a.over g') b
      | _ => .unk
    | e => match binOp e with
      | some (op, a, b) => match ceval fns cs n g a with
        | .lit v => match ceval fns cs n g b with
          | .lit w => match (litE v).bind fun a' => (litE w).bind fun b' => geval 3 (op a' b') with
            | some u => .lit u
            | none => .unk
          | _ => .unk
        | _ => .unk
      | none => match (msubst g.lits 100 e).bind (geval 100) with
        | some u => .lit u
        | none => .unk
termination_by n => n
decreasing_by all_goals first | omega | (split <;> omega)

section
variable {O : Oracle} {P : Program}

theorem real_lit {n d : Int} (h : (okOf (real n d)).any (litEq (.RealV n d)) = true) :
    real n d = .Ok (.RealV n d) := by
  obtain ⟨w, hw, h⟩ := (Option.any_eq_true _ _).mp h
  rw [okOf_eq hw, ← litEq_eq h]

theorem litE_eval {v : Value} {e : Expr} (h : litE v = some e) (fuel : Int) (env : Env) :
    feval noGraph O P fuel env e = .Ok v := by
  cases v <;> simp only [litE, Option.some.injEq, reduceCtorEq] at h
  case RealV n d => split at h <;> cases h; next h => rw [fevalA]; exact real_lit h
  case FPV n d => split at h <;> cases h; next h => rw [fevalA, h]
  all_goals subst h; simp [fevalA]

theorem lits_lookup {vars : List Binding} {y : Id} {e : Expr} : ∀ {g : CEnv}, RepE g vars →
    g.lits.lookup y = some e →
      ∃ w, lookup_var vars y = .Ok w ∧ litE w = some e
  | .nil, _, h => by simp [CEnv.lits] at h
  | .cons x c g, hg, h => by
    simp only [RepE] at hg
    unfold CEnv.lits at h
    split at h
    · cases ‹_ = CEnv.nil›
    · next x' v g' heq =>
      cases heq
      split at h
      · next e' he =>
        rw [List.lookup_cons] at h
        by_cases hy : y = x
        · subst hy
          simp only [beq_self_eq_true, Option.some.injEq] at h
          subst h
          obtain ⟨w, hw, hr⟩ := hg.1
          simp only [Rep] at hr
          subst hr
          exact ⟨w, hw, he⟩
        · have hne : (y == x) = false := by simp [hy]
          rw [hne] at h
          exact lits_lookup hg.2 h
      · exact lits_lookup hg.2 h
    · next heq =>
      cases heq
      exact lits_lookup hg.2 h

theorem binOp_eval {e a b : Expr} {op : Expr → Expr → Expr} (h : binOp e = some (op, a, b)) :
    e = op a b ∧ ∀ (a' b' : Expr) (fuel : Int) (env env' : Env),
      feval noGraph O P fuel env a = feval noGraph O P fuel env' a' →
      feval noGraph O P fuel env b = feval noGraph O P fuel env' b' →
        feval noGraph O P fuel env (op a b) = feval noGraph O P fuel env' (op a' b') := by
  unfold binOp at h
  split at h
  all_goals first
    | cases h; done
    | (cases h; exact ⟨rfl, fun a' b' fuel env env' h1 h2 => by simp only [fevalA, h1, h2]⟩)

/-- An operation has a value only where its operands have. -/
theorem binOp_strict {e a b : Expr} {op : Expr → Expr → Expr} (h : binOp e = some (op, a, b))
    {fuel : Int} {env : Env} {v : Value} (hv : feval noGraph O P fuel env e = .Ok v) :
    (∃ va, feval noGraph O P fuel env a = .Ok va) ∧
      ∃ vb, feval noGraph O P fuel env b = .Ok vb := by
  unfold binOp at h
  split at h
  all_goals first
    | cases h; done
    | (cases h
       simp only [fevalA] at hv
       cases ha : feval noGraph O P fuel env a with
       | Ok va =>
         rw [ha] at hv
         cases hb : feval noGraph O P fuel env b with
         | Ok vb => exact ⟨⟨va, rfl⟩, vb, rfl⟩
         | _ => rw [hb] at hv; cases hv
       | _ => rw [ha] at hv; cases hv)

/-- The values of the arguments. -/
theorem argsBy_sound {f : Expr → CVal} {fuel : Int} {env : Env}
    (hf : ∀ e v, feval noGraph O P fuel env e = .Ok v → Rep (f e) v) :
    ∀ (xs : List Id) (es : List Expr) {vs : List Value}, xs.length = es.length →
      feval_list noGraph O P fuel env es = .Ok vs →
        (argsBy f xs es).names = xs ∧ RepF (argsBy f xs es) vs
  | [], [], vs, _, h => by
    rw [feval_listA] at h; cases h
    simp [argsBy, CEnv.names, RepF]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | x :: xs, e :: es, vs, hl, h => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        obtain ⟨hn, hr⟩ := argsBy_sound hf xs es (by simpa using hl) hws
        simp only [argsBy, CEnv.names, RepF, hn]
        exact ⟨trivial, hf e v hv, hr⟩
      · cases h
      · cases h
    · cases h
    · cases h

/-- The value of a Boolean operand. -/
theorem bool_rep {c : CVal} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (hv : feval_bool noGraph O P fuel env e = .Ok b)
    (hr : ∀ v, feval noGraph O P fuel env e = .Ok v → Rep c v) : Rep c (.BoolV b) := by
  rw [feval_boolA] at hv
  split at hv
  · next v hv' =>
    split at hv
    · cases hv; exact hr _ hv'
    · cases hv
  · cases hv
  · cases hv

/-- `ceval` represents every value that the semantics gives. -/
theorem ceval_sound (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (n : Nat) (g : CEnv) (e : Expr) :
    ∀ (fuel : Int) (tys : List TypeBinding) (vars : List Binding) (v : Value), RepE g vars →
      feval noGraph O P fuel (.Env tys vars) e = .Ok v → Rep (ceval fns cs n g e) v := by
  induction n using Nat.strongRecOn generalizing g e with
  | _ n ih =>
  intro fuel tys vars v hg hv
  cases n with
  | zero => simp [ceval, Rep]
  | succ n =>
    have ihb : ∀ {k e b c}, k ≤ n → ceval fns cs k g e = .lit (.BoolV c) →
        feval_bool noGraph O P fuel (.Env tys vars) e = .Ok b → b = c := by
      intro k e b c hk hc hb
      have := bool_rep hb fun v hv => ih k (by omega) g e fuel tys vars v hg hv
      rw [hc] at this
      simpa [Rep] using this
    have iha : ∀ e v, feval noGraph O P fuel (.Env tys vars) e = .Ok v →
        Rep (ceval fns cs n g e) v := fun e v => ih n (by omega) g e fuel tys vars v hg
    unfold ceval
    split
    · next x =>
      simp only [fevalA, env_vars] at hv
      exact repE_get hv hg
    · next ps b =>
      rw [fevalA] at hv
      cases hv
      simp only [Rep, capture]
      refine ⟨_, _, rfl, repE_keep (fun x hx => ?_) hg⟩
      have := Inox.Local.agree_capture (.Lambda ps b) tys vars x hx
      simpa only [capture, env_vars] using this
    · next x a b =>
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        obtain ⟨bs, hb, hr⟩ := repE_over (a := .cons x (ceval fns cs n g a) .nil) (vs := [w])
          (by simp only [RepF]; exact ⟨iha _ _ hw, trivial⟩) hg
        simp only [CEnv.names, bind_all, Result.Ok.injEq] at hb
        subst hb
        exact ih n (by omega) _ b fuel tys _ v hr (by simpa only [append_env, env_bind] using hv)
      · cases hv
      · cases hv
    · next p b =>
      rw [fevalA] at hv
      split at hv
      · split at hv
        · exact iha _ _ hv
        · cases hv
      · cases hv
      · cases hv
    · next p b => exact iha _ _ (Inox.FMono.feval_propAssume_body hv)
    · next p a b =>
      rw [fevalA] at hv
      split at hv
      · next c hc =>
        split
        · next h => cases ihb (Nat.le_refl _) h hc; exact iha _ _ (by simpa using hv)
        · next h => cases ihb (Nat.le_refl _) h hc; exact iha _ _ (by simpa using hv)
        · simp [Rep]
      · cases hv
      · cases hv
    · next a =>
      rw [fevalA] at hv
      split at hv
      · next c hc =>
        cases hv
        split
        · next h => cases ihb (Nat.le_refl _) h hc; simp [Rep]
        · simp [Rep]
      · cases hv
      · cases hv
    · next a b =>
      rw [fevalA] at hv
      split at hv
      · next c hc =>
        cases c
        · simp only [Bool.false_eq_true, dite_false] at hv
          cases hv
          split
          · next h => cases ihb (Nat.le_refl _) h hc
          · simp [Rep]
          · split <;> simp [Rep]
        · simp only [dite_true] at hv
          split at hv
          · next d hd =>
            cases hv
            split
            · split
              · next h => cases ihb (Nat.le_refl _) h hd; simp [Rep]
              · simp [Rep]
            · next h => cases ihb (Nat.le_refl _) h hc
            · split
              · next h => cases ihb (Nat.div_le_self _ _) h hd; simp [Rep]
              · simp [Rep]
          · cases hv
          · cases hv
      · cases hv
      · cases hv
    · rw [fevalA, feval_andA] at hv; cases hv; simp [Rep]
    · next a es =>
      rw [fevalA, feval_andA] at hv
      split at hv
      · next c hc =>
        cases c
        · simp only [Bool.false_eq_true, dite_false] at hv
          cases hv
          split
          · next h => cases ihb (Nat.le_refl _) h hc
          · simp [Rep]
          · split <;> simp [Rep]
        · simp only [dite_true] at hv
          have hv : feval noGraph O P fuel (.Env tys vars) (.And es) = .Ok v := by
            rw [fevalA]; exact hv
          split
          · exact iha _ _ hv
          · next h => cases ihb (Nat.le_refl _) h hc
          · split
            · next h =>
              have := ih (n / 2) (by omega) g _ fuel tys vars v hg hv
              rwa [h] at this
            · simp [Rep]
      · cases hv
      · cases hv
    · rw [fevalA, feval_orA] at hv; cases hv; simp [Rep]
    · next a es =>
      rw [fevalA, feval_orA] at hv
      split at hv
      · next c hc =>
        cases c
        · simp only [Bool.false_eq_true, dite_false] at hv
          have hv : feval noGraph O P fuel (.Env tys vars) (.Or es) = .Ok v := by
            rw [fevalA]; exact hv
          split
          · next h => cases ihb (Nat.le_refl _) h hc
          · exact iha _ _ hv
          · split
            · next h =>
              have := ih (n / 2) (by omega) g _ fuel tys vars v hg hv
              rwa [h] at this
            · simp [Rep]
        · simp only [dite_true] at hv
          cases hv
          split
          · simp [Rep]
          · next h => cases ihb (Nat.le_refl _) h hc
          · split <;> simp [Rep]
      · cases hv
      · cases hv
    · next c tps es =>
      split
      · next fields hk =>
        split
        · next hl =>
          rw [fevalA] at hv
          split at hv
          · next vs hvs =>
            simp only [Rep]
            exact ⟨_, vs, Inox.Lowered.fconstruct_ok hv,
              (argsBy_sound iha _ _ (by rw [param_ids_length, hl]) hvs).2⟩
          · cases hv
          · cases hv
        · simp [Rep]
      · simp [Rep]
    · next a f =>
      split
      · next c h ha =>
        split
        · next fields hk =>
          split
          · next hn =>
            rw [fevalA] at hv
            split at hv
            · next w hw =>
              have hr := iha _ _ hw
              rw [ha] at hr
              simp only [Rep] at hr
              obtain ⟨tps, vs, rfl, hr⟩ := hr
              rw [hP] at hv
              simp only [hk] at hv
              exact repF_select hr hn hv
            · cases hv
            · cases hv
          · simp [Rep]
        · simp [Rep]
      · simp [Rep]
    · next a c =>
      split
      · next d h ha =>
        rw [fevalA] at hv
        split at hv
        · next w hw =>
          have hr := iha _ _ hw
          rw [ha] at hr
          simp only [Rep] at hr
          obtain ⟨tps, vs, rfl, hr⟩ := hr
          cases hv
          simp [Rep]
        · cases hv
        · cases hv
      · simp [Rep]
    · next es =>
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        cases hv
        simp only [Rep]
        exact ⟨vs, rfl, (argsBy_sound iha _ _ (by simp) hvs).2⟩
      · cases hv
      · cases hv
    · next a i =>
      split
      · next h ha =>
        rw [fevalA] at hv
        split at hv
        · next w hw =>
          have hr := iha _ _ hw
          rw [ha] at hr
          simp only [Rep] at hr
          obtain ⟨vs, rfl, hr⟩ := hr
          exact repF_at hr hv
        · cases hv
        · cases hv
      · simp [Rep]
    · next f tps es =>
      split
      · next params _ _ body hf =>
        rw [fevalA] at hv
        split at hv
        · next vs hvs =>
          rw [fcallA] at hv
          split at hv
          · cases hv
          · rw [hP] at hv
            simp only [hf] at hv
            rw [← hP] at hv
            split at hv
            · next bs hb =>
              have hl : params.length = es.length :=
                (bind_len hb).trans (Inox.Lowered.list_length hvs)
              obtain ⟨hn, hr⟩ := argsBy_sound iha params es hl hvs
              obtain ⟨bs', hb', hr⟩ := repE_over (g := .nil) (vars := []) hr (by simp [RepE])
              rw [hn, hb] at hb'
              cases hb'
              exact ih _ (by split <;> omega) _ body _ _ bs v
                (by simpa only [append_env_empty] using hr) hv
            · cases hv
            · cases hv
        · cases hv
        · cases hv
      · simp [Rep]
    · next f es =>
      split
      · next ps b g' hf =>
        rw [fevalA] at hv
        split at hv
        · next w hw =>
          have hr0 := iha _ _ hw
          rw [hf] at hr0
          simp only [Rep] at hr0
          obtain ⟨tys', vars', rfl, hr0⟩ := hr0
          split at hv
          · next vs hvs =>
            rw [fapplyA_closure] at hv
            split at hv
            · cases hv
            · split at hv
              · next bs hb =>
                have hl : (param_ids ps).length = es.length :=
                  (bind_len hb).trans (Inox.Lowered.list_length hvs)
                obtain ⟨hn, hr⟩ := argsBy_sound iha _ es hl hvs
                obtain ⟨bs', hb', hr⟩ := repE_over hr hr0
                rw [hn, hb] at hb'
                cases hb'
                exact ih _ (by split <;> omega) _ b _ tys' _ v hr hv
              · cases hv
              · cases hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · simp [Rep]
    · split
      · next op a b hop =>
        obtain ⟨⟨va, ha⟩, vb, hb⟩ := binOp_strict hop hv
        split
        · next x hx =>
          split
          · next y hy =>
            split
            · next u hu =>
              obtain ⟨a', ha', hu⟩ := Option.bind_eq_some_iff.mp hu
              obtain ⟨b', hb', hw⟩ := Option.bind_eq_some_iff.mp hu
              have h1 := iha _ _ ha
              have h2 := iha _ _ hb
              rw [hx] at h1
              rw [hy] at h2
              simp only [Rep] at h1 h2 ⊢
              subst h1 h2
              obtain ⟨he, hop⟩ := binOp_eval (O := O) (P := P) hop
              rw [he, hop a' b' _ _ (.Env [] []) (ha.trans (litE_eval ha' _ _).symm)
                (hb.trans (litE_eval hb' _ _).symm), geval_eval hO _ _ hw] at hv
              cases hv; rfl
            · simp [Rep]
          · simp [Rep]
        · simp [Rep]
      · split
        · next u hu =>
          obtain ⟨e', he', hu⟩ := Option.bind_eq_some_iff.mp hu
          rw [msubst_eval (env := .Env tys vars) (fun y w hy => ?_) 100 _ e' he',
            geval_eval hO _ _ hu] at hv
          · cases hv; simp [Rep]
          · obtain ⟨z, hz, hl⟩ := lits_lookup hg hy
            rw [litE_eval hl]
            simp [fevalA, env_vars, hz]
        · simp [Rep]

end

/-- Whether the term `e` has no value but the Boolean `b`, whatever the values of its variables, in
a program of the functions `fns` and the constructors `cs`. -/
def evalsTo (fns : List FunDef) (cs : List Constructor) (b : Bool) (e : Expr) : Bool :=
  match ceval fns cs 300 .nil e with
  | .lit (.BoolV c) => c == b
  | _ => false

/-- A term that has no value but the other Boolean never evaluates to `b`. -/
theorem evalsTo_never {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {b : Bool} {e : Expr} (h : evalsTo fns cs (!b) e = true) (fuel : Int) (env : Env) :
    ftruth noGraph O (.Program fns cs ss is eqm ft) fuel env e ≠ .Ok b := by
  intro hv
  unfold evalsTo at h
  split at h
  · next c hc =>
    cases beq_iff_eq.mp h
    obtain ⟨tys, vars⟩ := env
    have key : ∀ v, feval noGraph O (.Program fns cs ss is eqm ft) fuel (.Env tys vars) e = .Ok v →
        v = .BoolV (!b) := by
      intro v hv
      have := ceval_sound hO rfl 300 .nil e fuel tys vars v (by simp [RepE]) hv
      rw [hc] at this
      simpa [Rep] using this
    have := key _ (Inox.FMono.ftruth_bool hv fun v hv => ⟨_, key v hv⟩)
    cases b <;> cases this
  · cases h

/-! ## Equality -/

/-- Whether two literals of one kind are the same. -/
def litSame : Value → Value → Option Bool
  | .IntV i, .IntV j => some (decide (i = j))
  | .BoolV a, .BoolV b => some (decide (a = b))
  | .UnitV, .UnitV => some true
  | .CharV a, .CharV b => some (decide (a = b))
  | .StringV a, .StringV b => some (decide (a = b))
  | .RealV a b, .RealV c d => some (decide (a = c ∧ b = d))
  | .BVV s w x, .BVV t v y => some (decide (s = t ∧ w = v ∧ x = y))
  | .FPV a b x, .FPV c d y => some (decide (a = c ∧ b = d ∧ x = y))
  | _, _ => none

/-- Whether the constructor `c` is of a sort without an equality of its own. -/
def plainCtor (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ _ none) => true
    | _ => false
  | _ => false

mutual
/-- What the equality of the semantics says of two values, where these represent enough of them: values of different
constructors differ, whatever their fields. -/
def ceq (cs : List Constructor) (ss : List ADTSort) : CVal → CVal → Option Bool
  | .lit v, .lit w => litSame v w
  | .adt c g, .adt d h => if !plainCtor cs ss c then none else if c = d then ceqs cs ss g h else some false
  | .tup g, .tup h => ceqs cs ss g h
  | _, _ => none
/-- `ceq` of the fields of two values. -/
def ceqs (cs : List Constructor) (ss : List ADTSort) : CEnv → CEnv → Option Bool
  | .nil, .nil => some true
  | .cons _ a g, .cons _ b h => match ceq cs ss a b, ceqs cs ss g h with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | _, _ => none
end

theorem litSame_ok {O : Oracle} {P : Program} (hO : O.Sound) {v w : Value} {r s : Bool} {fuel : Int} (h : litSame v w = some r)
    (he : O.value_eq P fuel v w = .Ok s) : s = r := by
  rw [hO.value_eq] at he
  unfold litSame at h
  split at h <;> try (cases h; done)
  all_goals
    simp only [Option.some.injEq] at h
    simp only [Result.Ok.injEq] at he
    subst h he
    simp

mutual
theorem ceq_ok {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {fuel : Int} :
    ∀ {a b : CVal} {v w : Value} {r s : Bool}, ceq cs ss a b = some r → Rep a v → Rep b w →
      O.value_eq (.Program fns cs ss is eqm ft) fuel v w = .Ok s → s = r
  | .lit _, .lit _, _, _, _, _, h, ha, hb, he => by
    simp only [Rep] at ha hb
    subst ha hb
    exact litSame_ok hO (by simpa only [ceq] using h) he
  | .adt c g, .adt d g', _, _, r, s, h, ha, hb, he => by
    simp only [Rep] at ha hb
    obtain ⟨_, vs, rfl, ha⟩ := ha
    obtain ⟨_, ws, rfl, hb⟩ := hb
    simp only [ceq] at h
    split at h
    · cases h
    · next hc =>
      have hq : sort_equality (.Program fns cs ss is eqm ft) c = none := by
        simp only [Bool.not_eq_true', Bool.not_eq_false, plainCtor] at hc
        split at hc
        · next hl =>
          split at hc
          · next hs => simp only [sort_equality, hl, hs]
          · cases hc
        · cases hc
      rw [hO.value_eq] at he
      simp only [hq] at he
      split at h
      · next hcd =>
        subst hcd
        simp only [↓reduceDIte] at he
        exact ceqs_ok hO h ha hb he
      · next hcd =>
        simp only [hcd, ↓reduceDIte, Result.Ok.injEq] at he
        cases h
        exact he.symm
  | .tup g, .tup g', _, _, r, s, h, ha, hb, he => by
    simp only [Rep] at ha hb
    obtain ⟨vs, rfl, ha⟩ := ha
    obtain ⟨ws, rfl, hb⟩ := hb
    rw [hO.value_eq] at he
    exact ceqs_ok hO (by simpa only [ceq] using h) ha hb he
theorem ceqs_ok {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {fuel : Int} :
    ∀ {a b : CEnv} {vs ws : List Value} {r s : Bool}, ceqs cs ss a b = some r → RepF a vs → RepF b ws →
      O.values_eq (.Program fns cs ss is eqm ft) fuel vs ws = .Ok s → s = r
  | .nil, .nil, [], [], _, _, h, _, _, he => by
    rw [hO.values_eq] at he
    simp only [ceqs, Option.some.injEq] at h
    cases h; cases he; rfl
  | .cons _ a g, .cons _ b g', v :: vs, w :: ws, r, s, h, ha, hb, he => by
    simp only [RepF] at ha hb
    rw [hO.values_eq] at he
    simp only at he
    simp only [ceqs] at h
    split at he
    · next t ht =>
      have h1 := fun {r} (h : ceq cs ss a b = some r) => ceq_ok hO h ha.1 hb.1 ht
      split at he
      · next ht' =>
        have h2 := fun {r} (h : ceqs cs ss g g' = some r) => ceqs_ok hO h ha.2 hb.2 he
        split at h
        · next h' => have := h1 h'; simp_all
        · cases h; exact h2 (by assumption)
        · cases h; exact h2 (by assumption)
        · cases h
      · next ht' =>
        cases he
        split at h
        · cases h; rfl
        · cases h; rfl
        · next h' _ => have := h1 h'; simp_all
        · cases h
    · cases he
    · cases he
end

end Inox.ClosedEval
