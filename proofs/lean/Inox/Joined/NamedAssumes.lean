/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
public import Inox.Simplified
public import Inox.Lowered.Kinds
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-! # Assumptions as applications of lambdas

The encoder names an assumption of an expression with a parameter of a quantifier, where the
condition has none: `assume p a` is `(λx. assume p x)(a)`, so that quantifiers that differ in `a` only
share the lambda. `nameAssumes` does so with an expression, which keeps its value where it has one
(`nameAssumes_eval`). -/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- `e` with `g` applied to its operands, for the operations whose operands are in its scope. -/
def mapOperands (g : Expr → Expr) : Expr → Expr
  | .Not a => .Not (g a)
  | .IsConstructor a c => .IsConstructor (g a) c
  | .ADTSelector a s => .ADTSelector (g a) s
  | .TupleSelect a i => .TupleSelect (g a) i
  | .UMinus a => .UMinus (g a)
  | .Equals a b => .Equals (g a) (g b)
  | .Implies a b => .Implies (g a) (g b)
  | .LessThan a b => .LessThan (g a) (g b)
  | .GreaterThan a b => .GreaterThan (g a) (g b)
  | .LessEquals a b => .LessEquals (g a) (g b)
  | .GreaterEquals a b => .GreaterEquals (g a) (g b)
  | .Plus a b => .Plus (g a) (g b)
  | .Minus a b => .Minus (g a) (g b)
  | .Times a b => .Times (g a) (g b)
  | .Division a b => .Division (g a) (g b)
  | .Remainder a b => .Remainder (g a) (g b)
  | .Modulo a b => .Modulo (g a) (g b)
  | .IfExpr c a b => .IfExpr (g c) (g a) (g b)
  | .Tuple es => .Tuple (es.map g)
  | .And es => .And (es.map g)
  | .Or es => .Or (es.map g)
  | .ADT c tps es => .ADT c tps (es.map g)
  | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map g)
  | .UninterpretedCall f tps es => .UninterpretedCall f tps (es.map g)
  | .Application f es => .Application (g f) (es.map g)
  | e => e

/-- The parameter of a lambda of `Ls` that assumes `p` of its argument, with its type. -/
def namedIn (Ls : List (List Param × Expr)) (p : Expr) : Option (Id × Ty) :=
  Ls.findSome? fun
    | ([.Param x T], .Assume q (.Variable y)) =>
      if y = x && exprEq 1000 p q && !occurs_free x p then some (x, T) else none
    | _ => none

/-- `e` with its assumptions as applications of the lambdas of `Ls`, to the depth `n`, where `sel`
selects the assumed expression, and without the assumption otherwise. -/
def nameAssumes (sel : Expr → Bool) (Ls : List (List Param × Expr)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .Assume p a => match namedIn Ls p with
    | some (x, T) => if sel a then
        .Application (.Lambda [.Param x T] (.Assume p (.Variable x))) [nameAssumes sel Ls n a]
      else nameAssumes sel Ls n a
    | none => nameAssumes sel Ls n a
  | n + 1, e => mapOperands (nameAssumes sel Ls n) e

section

variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {g : Expr → Expr}

theorem list_mapO (hg : ∀ e v, fevalA A G O P fuel env e = .Ok v → fevalA A G O P fuel env (g e) = .Ok v) :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P fuel env es = .Ok vs →
      feval_listA A G O P fuel env (es.map g) = .Ok vs
  | [], _, h => h
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws => rw [List.map_cons, feval_listA, hg _ _ hv, list_mapO hg hws]; exact h
      · cases h
      · cases h
    · cases h
    · cases h

theorem bool_mapO (hg : ∀ e v, fevalA A G O P fuel env e = .Ok v → fevalA A G O P fuel env (g e) = .Ok v)
    {e : Expr} {b : Bool} (h : feval_boolA A G O P fuel env e = .Ok b) :
    feval_boolA A G O P fuel env (g e) = .Ok b := by
  rw [feval_boolA, hg _ _ (eval_bool_ok h)]

theorem and_mapO (hg : ∀ e v, fevalA A G O P fuel env e = .Ok v → fevalA A G O P fuel env (g e) = .Ok v) :
    ∀ {es : List Expr} {v : Value}, feval_andA A G O P fuel env es = .Ok v →
      feval_andA A G O P fuel env (es.map g) = .Ok v
  | [], _, h => h
  | e :: es, v, h => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      rw [List.map_cons, feval_andA, bool_mapO hg hb]
      cases b
      · exact h
      · exact and_mapO hg (by simpa using h)
    · cases h
    · cases h

theorem or_mapO (hg : ∀ e v, fevalA A G O P fuel env e = .Ok v → fevalA A G O P fuel env (g e) = .Ok v) :
    ∀ {es : List Expr} {v : Value}, feval_orA A G O P fuel env es = .Ok v →
      feval_orA A G O P fuel env (es.map g) = .Ok v
  | [], _, h => h
  | e :: es, v, h => by
    rw [feval_orA] at h
    split at h
    · next b hb =>
      rw [List.map_cons, feval_orA, bool_mapO hg hb]
      cases b
      · exact or_mapO hg (by simpa using h)
      · exact h
    · cases h
    · cases h

/-- Operands that keep their values keep that of the operation. -/
theorem mapOperands_eval
    (ih : ∀ e v, fevalA A G O P fuel env e = .Ok v → fevalA A G O P fuel env (g e) = .Ok v)
    {e : Expr} {v : Value} (h : fevalA A G O P fuel env e = .Ok v) :
    fevalA A G O P fuel env (mapOperands g e) = .Ok v := by
  have two : ∀ {a b : Expr} {f : Value → Value → Result Value},
      (match fevalA A G O P fuel env a with
        | .Ok x => match fevalA A G O P fuel env b with
          | .Ok y => f x y | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) = .Ok v →
      (match fevalA A G O P fuel env (g a) with
        | .Ok x => match fevalA A G O P fuel env (g b) with
          | .Ok y => f x y | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) = .Ok v := by
    intro a b f h
    split at h
    · next x hx =>
      split at h
      · next y hy => rw [ih _ _ hx, ih _ _ hy]; exact h
      · cases h
      · cases h
    · cases h
    · cases h
  cases e
  all_goals first
    | exact h
    | (rw [mapOperands, fevalA]
       rw [fevalA] at h
       first
        | exact two h
        | exact and_mapO ih h
        | exact or_mapO ih h
        | (split at h
           · next hx =>
             first
              | (rw [list_mapO ih hx]; exact h)
              | (rw [ih _ _ hx]
                 first
                  | exact h
                  | (split at h
                     · next hy => rw [list_mapO ih hy]; exact h
                     · cases h
                     · cases h))
              | (rw [bool_mapO ih hx]
                 first
                  | exact h
                  | (split at h
                     · next hb =>
                       simp only [hb, dite_true]
                       first
                        | exact ih _ _ h
                        | (split at h
                           · next hy => rw [bool_mapO ih hy]; exact h
                           · cases h
                           · cases h)
                     · next hb =>
                       simp only [hb]
                       first | exact h | exact ih _ _ h))
           · cases h
           · cases h))

/-- A bound of the fuels `N` that each of `es` asks for. -/
theorem bound_list (N : Expr → Int) : ∀ es : List Expr, ∃ B, ∀ e ∈ es, N e ≤ B
  | [] => ⟨0, fun _ h => by cases h⟩
  | e :: es => by
    obtain ⟨B, hB⟩ := bound_list N es
    exact ⟨max (N e) B, fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_max_left _ _
      · exact le_trans (hB a ha) (le_max_right _ _)⟩

/-- `mapOperands` of `g`, and of `g` where the fuel is enough for the operand, are the same with
enough fuel. -/
theorem mapOperands_bound (g : Expr → Expr) (N : Expr → Int) (e : Expr) :
    ∃ B, ∀ m, B ≤ m → mapOperands (fun a => if N a ≤ m then g a else a) e = mapOperands g e := by
  have hl : ∀ {es : List Expr} {m B : Int}, (∀ a ∈ es, N a ≤ B) → B ≤ m →
      es.map (fun a => if N a ≤ m then g a else a) = es.map g := fun h hm =>
    List.map_congr_left fun a ha => ite_eq_left (le_trans (h a ha) hm)
  cases e
  case Not a => exact ⟨N a, fun m hm => by simp [mapOperands, hm]⟩
  case IsConstructor a c => exact ⟨N a, fun m hm => by simp [mapOperands, hm]⟩
  case ADTSelector a s => exact ⟨N a, fun m hm => by simp [mapOperands, hm]⟩
  case TupleSelect a i => exact ⟨N a, fun m hm => by simp [mapOperands, hm]⟩
  case UMinus a => exact ⟨N a, fun m hm => by simp [mapOperands, hm]⟩
  case Equals a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case Implies a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case LessThan a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case GreaterThan a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case LessEquals a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case GreaterEquals a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case Plus a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case Minus a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case Times a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case Division a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case Remainder a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case Modulo a b =>
    exact ⟨max (N a) (N b), fun m hm => by
      simp [mapOperands, le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm]⟩
  case IfExpr c a b =>
    exact ⟨max (N c) (max (N a) (N b)), fun m hm => by
      have h1 : N c ≤ m := by omega
      have h2 : N a ≤ m := by omega
      have h3 : N b ≤ m := by omega
      simp [mapOperands, h1, h2, h3]⟩
  case Application f es =>
    obtain ⟨B, hB⟩ := bound_list N es
    refine ⟨max (N f) B, fun m hm => ?_⟩
    have h1 : N f ≤ m := by omega
    simp only [mapOperands, h1, ite_true, hl hB (le_trans (le_max_right _ _) hm)]
  case Tuple es =>
    obtain ⟨B, hB⟩ := bound_list N es
    exact ⟨B, fun m hm => by simp only [mapOperands, hl hB hm]⟩
  case And es =>
    obtain ⟨B, hB⟩ := bound_list N es
    exact ⟨B, fun m hm => by simp only [mapOperands, hl hB hm]⟩
  case Or es =>
    obtain ⟨B, hB⟩ := bound_list N es
    exact ⟨B, fun m hm => by simp only [mapOperands, hl hB hm]⟩
  case ADT c tps es =>
    obtain ⟨B, hB⟩ := bound_list N es
    exact ⟨B, fun m hm => by simp only [mapOperands, hl hB hm]⟩
  case FunctionInvocation f tps es =>
    obtain ⟨B, hB⟩ := bound_list N es
    exact ⟨B, fun m hm => by simp only [mapOperands, hl hB hm]⟩
  case UninterpretedCall f tps es =>
    obtain ⟨B, hB⟩ := bound_list N es
    exact ⟨B, fun m hm => by simp only [mapOperands, hl hB hm]⟩
  all_goals exact ⟨0, fun _ _ => rfl⟩

theorem namedIn_spec {Ls : List (List Param × Expr)} {p : Expr} {x : Id} {T : Ty}
    (h : namedIn Ls p = some (x, T)) :
    occurs_free x p = false ∧ ([.Param x T], .Assume p (.Variable x)) ∈ Ls := by
  obtain ⟨⟨ps, b⟩, hm, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · next y U q z heq =>
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨rfl, he⟩, hx⟩ := hc
      cases h
      exact ⟨hx, by rw [exprEq_eq _ _ _ he]; exact hm⟩
    · cases h
  · cases h

/-- Naming the assumptions of an expression keeps its value, with enough fuel, where the graph
leaves the closures of the lambdas to their bodies. -/
theorem nameAssumes_eval (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {sel : Expr → Bool}
    {Ls : List (List Param × Expr)}
    (hLs : ∀ l ∈ Ls, ∀ e, G.app (.ClosureV l.1 l.2 e) = none ∧
      G.clo (.ClosureV l.1 l.2 e) = .ClosureV l.1 l.2 e) (env : Env) :
    ∀ (n : Nat) (e : Expr), ∃ N : Int, ∀ m, N ≤ m → ∀ v, fevalA A G O P m env e = .Ok v →
      fevalA A G O P m env (nameAssumes sel Ls n e) = .Ok v
  | 0, e => ⟨0, fun m _ v h => by unfold nameAssumes; cases e <;> exact h⟩
  | n + 1, e => by
    have ih := nameAssumes_eval hO hA (sel := sel) hLs env n
    have hstep : ∃ N : Int, ∀ m, N ≤ m → ∀ v, fevalA A G O P m env e = .Ok v →
        fevalA A G O P m env (mapOperands (nameAssumes sel Ls n) e) = .Ok v := by
      choose N hN using ih
      obtain ⟨B, hB⟩ := mapOperands_bound (nameAssumes sel Ls n) N e
      refine ⟨B, fun m hm v h => ?_⟩
      rw [← hB m hm]
      refine mapOperands_eval (fun a w ha => ?_) h
      split
      · next hNa => exact hN a m hNa w ha
      · exact ha
    cases e
    case Assume p a =>
      clear hstep
      have hinv : ∀ {m v}, fevalA A G O P m env (.Assume p a) = .Ok v →
          fevalA A G O P m env p = .Ok (.BoolV true) ∧ fevalA A G O P m env a = .Ok v := by
        intro m v h
        rw [fevalA] at h
        split at h
        · next b hb =>
          split at h
          · next hbt => subst hbt; exact ⟨eval_bool_ok hb, h⟩
          · cases h
        · cases h
        · cases h
      obtain ⟨N, hN⟩ := ih a
      have hdrop : ∃ N : Int, ∀ m, N ≤ m → ∀ v, fevalA A G O P m env (.Assume p a) = .Ok v →
          fevalA A G O P m env (nameAssumes sel Ls n a) = .Ok v :=
        ⟨N, fun m hm v h => hN m hm v (hinv h).2⟩
      rw [nameAssumes]
      split
      · next x T hx =>
        split
        · obtain ⟨hfr, hmem⟩ := namedIn_spec hx
          by_cases hev : ∃ f v, fevalA A G O P f env (.Assume p a) = .Ok v
          · obtain ⟨f, v0, hv0⟩ := hev
            have hp := (hinv hv0).1
            refine ⟨max (max (f + 1) 1) N, fun m hm v h => ?_⟩
            have ha := hN m (by omega) v (hinv h).2
            obtain ⟨tys, vars⟩ := env
            have hp1 : fevalA A G O P (m - 1) (.Env tys vars) p = .Ok (.BoolV true) :=
              (Inox.FMono.feval_mono_all hO (by omega) p _).ok hp
            have hloc : fevalA A G O P (m - 1) (.Env tys (.Binding x v :: vars)) p =
                fevalA A G O P (m - 1) (.Env tys vars) p :=
              (Inox.FLocal.flocal_all hA _).1 p (Nat.lt_succ_self _) _ tys _ _ fun z hz => by
                have hne : z ≠ x := fun he => by rw [he, hfr] at hz; cases hz
                simp [lookup_var, hne]
            have hbody : fevalA A G O P (m - 1) (.Env tys (.Binding x v :: vars))
                (.Assume p (.Variable x)) = .Ok v := by
              rw [fevalA, feval_boolA, hloc, hp1]
              simp [fevalA, env_vars, lookup_var]
            have hcap : capture (.Env tys vars) (.Lambda [.Param x T] (.Assume p (.Variable x))) =
                .Env tys (env_vars (capture (.Env tys vars)
                  (.Lambda [.Param x T] (.Assume p (.Variable x))))) := by
              simp [capture, env_vars]
            have hbs : bind_all (param_ids [.Param x T]) [v] = .Ok [.Binding x v] := by
              simp [param_ids, bind_all]
            rw [fevalA]
            simp only [fevalA, feval_listA, ha]
            rw [hcap, (hLs _ hmem _).2, fapplyA, (hLs _ hmem _).1]
            have hm0 : ¬ m ≤ 0 := by omega
            simp only [hm0, dite_false, hbs]
            rw [← hbody]
            exact (Inox.FLocal.flocal_all hA _).1 _ (Nat.lt_succ_self _) _ tys _ _
              (Inox.FLocal.agree_binder (fun z hz hm => by
                simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at hz ⊢
                rcases hz with hz | hz <;> simp_all) hbs vars tys)
          · exact ⟨0, fun m _ v h => absurd ⟨m, v, h⟩ hev⟩
        · exact hdrop
      · exact hdrop
    all_goals (simpa only [nameAssumes] using hstep)

end

end Inox.Joined
