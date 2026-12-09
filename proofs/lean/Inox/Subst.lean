/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Scoped

/-!
# Constants of the query read as calls

The query reads the constants that name the closures of lambdas as variables. Where an expression
binds none of these names, makes no closure and quantifies over nothing (`subOk cs`), and the graph
answers the call of each name of `cs` without arguments with the value of the variable
(`ConstsOk`), the expression and the one where these variables are calls (`substC cs`) have the
same values at positive fuel (`feval_substC`).
-/

namespace Inox.Subst

open Inox.Semantics Inox.Merged Inox.Scoped

mutual
/-- The expression binds no name of `cs`, makes no closure and quantifies over nothing. -/
def subOk (cs : List Id) : Expr → Bool
  | .Assume x0 x1 => subOk cs x0 && subOk cs x1
  | .Variable x => true
  | .Let y x1 x2 => !cs.contains y && subOk cs x1 && subOk cs x2
  | .Application x0 x1 => subOk cs x0 && subOkL cs x1
  | .Lambda _ _ => false
  | .Forall _ _ => false
  | .UninterpretedCall _ x1 x2 => subOkL cs x2
  | .Error => true
  | .FunctionInvocation _ x1 x2 => subOkL cs x2
  | .IfExpr x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT _ x1 x2 => subOkL cs x2
  | .IsConstructor x0 _ => subOk cs x0
  | .ADTSelector x0 _ => subOk cs x0
  | .Equals x0 x1 => subOk cs x0 && subOk cs x1
  | .And x0 => subOkL cs x0
  | .Or x0 => subOkL cs x0
  | .Implies x0 x1 => subOk cs x0 && subOk cs x1
  | .Not x0 => subOk cs x0
  | .StringConcat x0 x1 => subOk cs x0 && subOk cs x1
  | .SubString x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .StringLength x0 => subOk cs x0
  | .Plus x0 x1 => subOk cs x0 && subOk cs x1
  | .Minus x0 x1 => subOk cs x0 && subOk cs x1
  | .UMinus x0 => subOk cs x0
  | .Times x0 x1 => subOk cs x0 && subOk cs x1
  | .Division x0 x1 => subOk cs x0 && subOk cs x1
  | .Remainder x0 x1 => subOk cs x0 && subOk cs x1
  | .Modulo x0 x1 => subOk cs x0 && subOk cs x1
  | .LessThan x0 x1 => subOk cs x0 && subOk cs x1
  | .GreaterThan x0 x1 => subOk cs x0 && subOk cs x1
  | .LessEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .GreaterEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .BVNot x0 => subOk cs x0
  | .BVAnd x0 x1 => subOk cs x0 && subOk cs x1
  | .BVOr x0 x1 => subOk cs x0 && subOk cs x1
  | .BVXor x0 x1 => subOk cs x0 && subOk cs x1
  | .BVShiftLeft x0 x1 => subOk cs x0 && subOk cs x1
  | .BVAShiftRight x0 x1 => subOk cs x0 && subOk cs x1
  | .BVLShiftRight x0 x1 => subOk cs x0 && subOk cs x1
  | .BVNarrowingCast x0 _ => subOk cs x0
  | .BVWideningCast x0 _ => subOk cs x0
  | .BVUnsignedToSigned x0 => subOk cs x0
  | .BVSignedToUnsigned x0 => subOk cs x0
  | .BVToInt x0 => subOk cs x0
  | .IntToBV _ _ x2 => subOk cs x2
  | .FPEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .FPAdd x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .FPSub x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .FPUMinus x0 => subOk cs x0
  | .FPFMA x0 x1 x2 x3 => subOk cs x0 && subOk cs x1 && subOk cs x2 && subOk cs x3
  | .FPMul x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .FPDiv x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .FPAbs x0 => subOk cs x0
  | .FPMax x0 x1 => subOk cs x0 && subOk cs x1
  | .FPMin x0 x1 => subOk cs x0 && subOk cs x1
  | .FPRound x0 x1 => subOk cs x0 && subOk cs x1
  | .Sqrt x0 x1 => subOk cs x0 && subOk cs x1
  | .FPCast _ _ x2 x3 => subOk cs x2 && subOk cs x3
  | .FPFromBinary _ _ x2 => subOk cs x2
  | .FPToBV _ _ x2 x3 => subOk cs x2 && subOk cs x3
  | .FPToReal x0 => subOk cs x0
  | .FPLessThan x0 x1 => subOk cs x0 && subOk cs x1
  | .FPGreaterThan x0 x1 => subOk cs x0 && subOk cs x1
  | .FPLessEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .FPGreaterEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .FPIsZero x0 => subOk cs x0
  | .FPIsInfinite x0 => subOk cs x0
  | .FPIsNaN x0 => subOk cs x0
  | .FPIsNegative x0 => subOk cs x0
  | .FPIsPositive x0 => subOk cs x0
  | .FPIsNormal x0 => subOk cs x0
  | .FPIsSubnormal x0 => subOk cs x0
  | .Tuple x0 => subOkL cs x0
  | .TupleSelect x0 _ => subOk cs x0
  | .FiniteSet _ _ => false
  | .SetAdd _ _ => false
  | .ElementOfSet _ _ => false
  | .SubsetOf _ _ => false
  | .SetIntersection _ _ => false
  | .SetUnion _ _ => false
  | .SetDifference _ _ => false
  | .FiniteBag _ _ => false
  | .BagAdd _ _ => false
  | .MultiplicityInBag _ _ => false
  | .BagIntersection _ _ => false
  | .BagUnion _ _ => false
  | .BagDifference _ _ => false
  | .FiniteMap _ _ _ _ => false
  | .MapApply _ _ => false
  | .MapUpdated _ _ _ => false
  | .MapMerge _ _ _ => false
  | _ => false
/-- `subOk` of each expression. -/
def subOkL (cs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => subOk cs e && subOkL cs es
end

mutual
/-- The expression where the variables of `cs` are calls without arguments. -/
def substC (cs : List Id) : Expr → Expr
  | .Assume x0 x1 => .Assume (substC cs x0) (substC cs x1)
  | .Variable x => if cs.contains x then .FunctionInvocation x [] [] else .Variable x
  | .Let y x1 x2 => .Let y (substC cs x1) (substC cs x2)
  | .Application x0 x1 => .Application (substC cs x0) (substCL cs x1)
  | .UninterpretedCall y0 x1 x2 => .UninterpretedCall y0 x1 (substCL cs x2)
  | .FunctionInvocation y0 x1 x2 => .FunctionInvocation y0 x1 (substCL cs x2)
  | .IfExpr x0 x1 x2 => .IfExpr (substC cs x0) (substC cs x1) (substC cs x2)
  | .ADT y0 x1 x2 => .ADT y0 x1 (substCL cs x2)
  | .IsConstructor x0 y0 => .IsConstructor (substC cs x0) y0
  | .ADTSelector x0 y0 => .ADTSelector (substC cs x0) y0
  | .Equals x0 x1 => .Equals (substC cs x0) (substC cs x1)
  | .And x0 => .And (substCL cs x0)
  | .Or x0 => .Or (substCL cs x0)
  | .Implies x0 x1 => .Implies (substC cs x0) (substC cs x1)
  | .Not x0 => .Not (substC cs x0)
  | .StringConcat x0 x1 => .StringConcat (substC cs x0) (substC cs x1)
  | .SubString x0 x1 x2 => .SubString (substC cs x0) (substC cs x1) (substC cs x2)
  | .StringLength x0 => .StringLength (substC cs x0)
  | .Plus x0 x1 => .Plus (substC cs x0) (substC cs x1)
  | .Minus x0 x1 => .Minus (substC cs x0) (substC cs x1)
  | .UMinus x0 => .UMinus (substC cs x0)
  | .Times x0 x1 => .Times (substC cs x0) (substC cs x1)
  | .Division x0 x1 => .Division (substC cs x0) (substC cs x1)
  | .Remainder x0 x1 => .Remainder (substC cs x0) (substC cs x1)
  | .Modulo x0 x1 => .Modulo (substC cs x0) (substC cs x1)
  | .LessThan x0 x1 => .LessThan (substC cs x0) (substC cs x1)
  | .GreaterThan x0 x1 => .GreaterThan (substC cs x0) (substC cs x1)
  | .LessEquals x0 x1 => .LessEquals (substC cs x0) (substC cs x1)
  | .GreaterEquals x0 x1 => .GreaterEquals (substC cs x0) (substC cs x1)
  | .BVNot x0 => .BVNot (substC cs x0)
  | .BVAnd x0 x1 => .BVAnd (substC cs x0) (substC cs x1)
  | .BVOr x0 x1 => .BVOr (substC cs x0) (substC cs x1)
  | .BVXor x0 x1 => .BVXor (substC cs x0) (substC cs x1)
  | .BVShiftLeft x0 x1 => .BVShiftLeft (substC cs x0) (substC cs x1)
  | .BVAShiftRight x0 x1 => .BVAShiftRight (substC cs x0) (substC cs x1)
  | .BVLShiftRight x0 x1 => .BVLShiftRight (substC cs x0) (substC cs x1)
  | .BVNarrowingCast x0 y0 => .BVNarrowingCast (substC cs x0) y0
  | .BVWideningCast x0 y0 => .BVWideningCast (substC cs x0) y0
  | .BVUnsignedToSigned x0 => .BVUnsignedToSigned (substC cs x0)
  | .BVSignedToUnsigned x0 => .BVSignedToUnsigned (substC cs x0)
  | .BVToInt x0 => .BVToInt (substC cs x0)
  | .IntToBV y0 y1 x2 => .IntToBV y0 y1 (substC cs x2)
  | .FPEquals x0 x1 => .FPEquals (substC cs x0) (substC cs x1)
  | .FPAdd x0 x1 x2 => .FPAdd (substC cs x0) (substC cs x1) (substC cs x2)
  | .FPSub x0 x1 x2 => .FPSub (substC cs x0) (substC cs x1) (substC cs x2)
  | .FPUMinus x0 => .FPUMinus (substC cs x0)
  | .FPFMA x0 x1 x2 x3 => .FPFMA (substC cs x0) (substC cs x1) (substC cs x2) (substC cs x3)
  | .FPMul x0 x1 x2 => .FPMul (substC cs x0) (substC cs x1) (substC cs x2)
  | .FPDiv x0 x1 x2 => .FPDiv (substC cs x0) (substC cs x1) (substC cs x2)
  | .FPAbs x0 => .FPAbs (substC cs x0)
  | .FPMax x0 x1 => .FPMax (substC cs x0) (substC cs x1)
  | .FPMin x0 x1 => .FPMin (substC cs x0) (substC cs x1)
  | .FPRound x0 x1 => .FPRound (substC cs x0) (substC cs x1)
  | .Sqrt x0 x1 => .Sqrt (substC cs x0) (substC cs x1)
  | .FPCast y0 y1 x2 x3 => .FPCast y0 y1 (substC cs x2) (substC cs x3)
  | .FPFromBinary y0 y1 x2 => .FPFromBinary y0 y1 (substC cs x2)
  | .FPToBV y0 y1 x2 x3 => .FPToBV y0 y1 (substC cs x2) (substC cs x3)
  | .FPToReal x0 => .FPToReal (substC cs x0)
  | .FPLessThan x0 x1 => .FPLessThan (substC cs x0) (substC cs x1)
  | .FPGreaterThan x0 x1 => .FPGreaterThan (substC cs x0) (substC cs x1)
  | .FPLessEquals x0 x1 => .FPLessEquals (substC cs x0) (substC cs x1)
  | .FPGreaterEquals x0 x1 => .FPGreaterEquals (substC cs x0) (substC cs x1)
  | .FPIsZero x0 => .FPIsZero (substC cs x0)
  | .FPIsInfinite x0 => .FPIsInfinite (substC cs x0)
  | .FPIsNaN x0 => .FPIsNaN (substC cs x0)
  | .FPIsNegative x0 => .FPIsNegative (substC cs x0)
  | .FPIsPositive x0 => .FPIsPositive (substC cs x0)
  | .FPIsNormal x0 => .FPIsNormal (substC cs x0)
  | .FPIsSubnormal x0 => .FPIsSubnormal (substC cs x0)
  | .Tuple x0 => .Tuple (substCL cs x0)
  | .TupleSelect x0 y0 => .TupleSelect (substC cs x0) y0
  | e => e
/-- `substC` of each expression. -/
def substCL (cs : List Id) : List Expr → List Expr
  | [] => []
  | e :: es => substC cs e :: substCL cs es
end

theorem subOkL_mem {cs : List Id} : ∀ {es : List Expr} {a : Expr}, subOkL cs es = true →
    a ∈ es → subOk cs a = true
  | e :: es, a, h, hm => by
    simp only [subOkL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact subOkL_mem h.2 hm

section
variable {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program} {n : Int}

/-- The graph answers the call of each name of `cs` without arguments with the value of the
variable of that name in `vs`. -/
def ConstsOk (G : Id → Option (List Value → Result Value)) (cs : List Id) (vs : List Binding) :
    Prop :=
  ∀ c ∈ cs, ∃ gc w, G c = some gc ∧ gc [] = .Ok w ∧ lookup_var vs c = .Ok w

theorem constsOk_cons {cs : List Id} {vs : List Binding} (h : ConstsOk G cs vs) {y : Id}
    (hy : cs.contains y = false) (v : Value) : ConstsOk G cs (.Binding y v :: vs) := by
  intro c hc
  obtain ⟨gc, w, h1, h2, h3⟩ := h c hc
  refine ⟨gc, w, h1, h2, ?_⟩
  simp only [lookup_var]
  split
  · next he => subst he; simp [hc] at hy
  · exact h3

theorem substCL_map {cs : List Id} : ∀ es : List Expr, substCL cs es = es.map (substC cs)
  | [] => rfl
  | e :: es => by simp only [substCL, List.map_cons, substCL_map es]

theorem fsim_bool2 {env env' : Env} {e e' : Expr}
    (h : Sim (feval G O P n env e) (feval G O P n env' e')) :
    Sim (feval_bool G O P n env e) (feval_bool G O P n env' e') := by
  rw [feval_boolA, feval_boolA]; sim_step h; exact Sim.refl _

theorem fsim_int2 {env env' : Env} {e e' : Expr}
    (h : Sim (feval G O P n env e) (feval G O P n env' e')) :
    Sim (feval_int G O P n env e) (feval_int G O P n env' e') := by
  rw [feval_intA, feval_intA]; sim_step h; exact Sim.refl _

theorem fsim_rm2 {env env' : Env} {e e' : Expr}
    (h : Sim (feval G O P n env e) (feval G O P n env' e')) :
    Sim (feval_rm G O P n env e) (feval_rm G O P n env' e') := by
  rw [feval_rmA, feval_rmA]; sim_step h; exact Sim.refl _

theorem fsim_string2 {env env' : Env} {e e' : Expr}
    (h : Sim (feval G O P n env e) (feval G O P n env' e')) :
    Sim (feval_string G O P n env e) (feval_string G O P n env' e') := by
  rw [feval_stringA, feval_stringA]; sim_step h; exact Sim.refl _

theorem fsim_list_map {env env' : Env} {cs : List Id} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env a) (feval G O P n env' (substC cs a))) →
      Sim (feval_list G O P n env es) (feval_list G O P n env' (substCL cs es))
  | [], _ => by rw [substCL, feval_listA, feval_listA]; exact Sim.refl _
  | e :: rest, h => by
    rw [substCL, feval_listA, feval_listA]
    sim_step (h e List.mem_cons_self)
    sim_step (fsim_list_map fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Sim.refl _

theorem fsim_list_map' {env env' : Env} {cs : List Id} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env (substC cs a)) (feval G O P n env' a)) →
      Sim (feval_list G O P n env (substCL cs es)) (feval_list G O P n env' es)
  | [], _ => by rw [substCL, feval_listA, feval_listA]; exact Sim.refl _
  | e :: rest, h => by
    rw [substCL, feval_listA, feval_listA]
    sim_step (h e List.mem_cons_self)
    sim_step (fsim_list_map' fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Sim.refl _

theorem fsim_and_map {env env' : Env} {cs : List Id} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env a) (feval G O P n env' (substC cs a))) →
      Sim (feval_and G O P n env es) (feval_and G O P n env' (substCL cs es))
  | [], _ => by rw [substCL, feval_andA, feval_andA]; exact Sim.refl _
  | e :: rest, h => by
    rw [substCL, feval_andA, feval_andA]
    sim_step (fsim_bool2 (h e List.mem_cons_self))
    split
    · exact fsim_and_map fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Sim.refl _

theorem fsim_and_map' {env env' : Env} {cs : List Id} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env (substC cs a)) (feval G O P n env' a)) →
      Sim (feval_and G O P n env (substCL cs es)) (feval_and G O P n env' es)
  | [], _ => by rw [substCL, feval_andA, feval_andA]; exact Sim.refl _
  | e :: rest, h => by
    rw [substCL, feval_andA, feval_andA]
    sim_step (fsim_bool2 (h e List.mem_cons_self))
    split
    · exact fsim_and_map' fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Sim.refl _

theorem fsim_or_map {env env' : Env} {cs : List Id} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env a) (feval G O P n env' (substC cs a))) →
      Sim (feval_or G O P n env es) (feval_or G O P n env' (substCL cs es))
  | [], _ => by rw [substCL, feval_orA, feval_orA]; exact Sim.refl _
  | e :: rest, h => by
    rw [substCL, feval_orA, feval_orA]
    sim_step (fsim_bool2 (h e List.mem_cons_self))
    split
    · exact Sim.refl _
    · exact fsim_or_map fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem fsim_or_map' {env env' : Env} {cs : List Id} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env (substC cs a)) (feval G O P n env' a)) →
      Sim (feval_or G O P n env (substCL cs es)) (feval_or G O P n env' es)
  | [], _ => by rw [substCL, feval_orA, feval_orA]; exact Sim.refl _
  | e :: rest, h => by
    rw [substCL, feval_orA, feval_orA]
    sim_step (fsim_bool2 (h e List.mem_cons_self))
    split
    · exact Sim.refl _
    · exact fsim_or_map' fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem fcall_const {cs : List Id} {vs : List Binding} (h : ConstsOk G cs vs) {c : Id}
    (hc : c ∈ cs) (hn : 0 < n) (tys : List TypeBinding) :
    feval G O P n (.Env tys vs) (.FunctionInvocation c [] []) =
      feval G O P n (.Env tys vs) (.Variable c) := by
  obtain ⟨gc, w, h1, h2, h3⟩ := h c hc
  rw [fevalA, fevalA, feval_listA]
  simp only [env_vars, h3]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), h1]
  exact h2

set_option hygiene false in
/-- One step of the proofs of `feval_substC_s`. -/
macro "subst_auto" : tactic => `(tactic| repeat' (first
  | exact Sim.refl _
  | (intro _ hc; cases hc; done)
  | sim_step (ih _ (by omega) (by assumption) _ _ (by first | exact hv | exact constsOk_cons hv (by assumption) _))
  | sim_step (ih' _ (by omega) (by assumption) _ _ (by first | exact hv | exact constsOk_cons hv (by assumption) _))
  | sim_step (fsim_bool2 (ih _ (by omega) (by assumption) _ _ hv))
  | sim_step (fsim_bool2 (ih' _ (by omega) (by assumption) _ _ hv))
  | sim_step (fsim_int2 (ih _ (by omega) (by assumption) _ _ hv))
  | sim_step (fsim_int2 (ih' _ (by omega) (by assumption) _ _ hv))
  | sim_step (fsim_rm2 (ih _ (by omega) (by assumption) _ _ hv))
  | sim_step (fsim_rm2 (ih' _ (by omega) (by assumption) _ _ hv))
  | sim_step (fsim_string2 (ih _ (by omega) (by assumption) _ _ hv))
  | sim_step (fsim_string2 (ih' _ (by omega) (by assumption) _ _ hv))
  | sim_step (fsim_list_map fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv)
  | sim_step (fsim_list_map' fun a ha => ih' a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv)
  | exact ih _ (by omega) (by assumption) _ _ (by first | exact hv | exact constsOk_cons hv (by assumption) _)
  | exact ih' _ (by omega) (by assumption) _ _ (by first | exact hv | exact constsOk_cons hv (by assumption) _)
  | exact fsim_and_map fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv
  | exact fsim_and_map' fun a ha => ih' a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv
  | exact fsim_or_map fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv
  | exact fsim_or_map' fun a ha => ih' a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv
  | split
  | contradiction
  | (exfalso; omega)))

set_option maxHeartbeats 4000000 in
theorem feval_substC_s {cs : List Id} (hn : 0 < n) : ∀ s, ∀ e : Expr, sizeOf e < s →
    subOk cs e = true → ∀ tys vs, ConstsOk G cs vs →
      Sim (feval G O P n (.Env tys vs) e) (feval G O P n (.Env tys vs) (substC cs e)) ∧
      Sim (feval G O P n (.Env tys vs) (substC cs e)) (feval G O P n (.Env tys vs) e) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih0 =>
    intro e hs hsc tys vs hv
    have ih := fun e hs hsc tys vs hv => (ih0 e hs hsc tys vs hv).1
    have ih' := fun e hs hsc tys vs hv => (ih0 e hs hsc tys vs hv).2
    cases e
    case Variable x =>
      simp only [substC]
      split
      · next hx =>
        rw [fcall_const hv (by simpa using hx) hn]
        exact ⟨Sim.refl _, Sim.refl _⟩
      · exact ⟨Sim.refl _, Sim.refl _⟩
    case Assume a b =>
      simp only [subOk, Bool.and_eq_true] at hsc
      simp only [Expr.Assume.sizeOf_spec] at hs
      simp only [substC]
      constructor
      · rw [fevalA, fevalA]
        sim_step (fsim_bool2 (ih a (by omega) hsc.1 _ _ hv))
        split
        · exact ih b (by omega) hsc.2 _ _ hv
        · exact Sim.refl _
      · rw [fevalA, fevalA]
        sim_step (fsim_bool2 (ih' a (by omega) hsc.1 _ _ hv))
        split
        · exact ih' b (by omega) hsc.2 _ _ hv
        · exact Sim.refl _
    case Application f args =>
      simp only [subOk, Bool.and_eq_true] at hsc
      simp only [Expr.Application.sizeOf_spec] at hs
      simp only [substC]
      have hl : ∀ a ∈ args, sizeOf a < s := fun a ha => by
        have := List.sizeOf_lt_of_mem ha; omega
      constructor
      · rw [fevalA, fevalA]
        sim_step (ih f (by omega) hsc.1 _ _ hv)
        sim_step (fsim_list_map fun a ha => ih a (hl a ha) (subOkL_mem hsc.2 ha) _ _ hv)
        exact Sim.refl _
      · rw [fevalA, fevalA]
        sim_step (ih' f (by omega) hsc.1 _ _ hv)
        sim_step (fsim_list_map' fun a ha => ih' a (hl a ha) (subOkL_mem hsc.2 ha) _ _ hv)
        exact Sim.refl _
    all_goals (try simp at hs)
    all_goals (try simp only [subOk, Bool.and_eq_true, Bool.false_eq_true, Bool.not_eq_true',
      ] at hsc)
    all_goals (try (casesm* _ ∧ _))
    all_goals (simp only [substC]; constructor)
    all_goals (first | exact Sim.refl _ | (rw [fevalA, fevalA]; (try simp only [env_types, env_vars, env_bind])))
    all_goals subst_auto

/-- An expression of `subOk cs` has the values of its substitute `substC cs`, at positive fuel,
where the graph answers the calls of the names of `cs` with the values of their variables. -/
theorem feval_substC {cs : List Id} (hn : 0 < n) {e : Expr} (hsc : subOk cs e = true)
    {tys : List TypeBinding} {vs : List Binding} (hv : ConstsOk G cs vs) (v : Value) :
    feval G O P n (.Env tys vs) e = .Ok v ↔ feval G O P n (.Env tys vs) (substC cs e) = .Ok v :=
  let h := feval_substC_s (O := O) (P := P) hn _ e (Nat.lt_succ_self _) hsc tys vs hv
  ⟨h.1 v, h.2 v⟩

end

end Inox.Subst
