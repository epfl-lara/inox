/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEquivalent
public import Inox.ErasedAlike
public import Inox.Canon
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Evaluation at type arguments that differ only in their refinements

An expression that builds no lambda and no quantifier (`erFree`), or whose lambda/forall/proposition/extensional
subexpression mentions no `TypeParameter` (`tpFreeE`), of the evaluator of the proofs (`fevalA`), gives
equivalent results (`equiv_value`) in two environments whose type parameters are the same without their refinements
(`ErasedAlike`) and whose variables have equivalent values (`VarsEV`): `feval_erased`. Its type arguments go to the
calls of functions, whose bodies are such expressions again (`CallsEV`), to the constructors, whose values keep
their erasure, to the uninterpreted functions, whose interpretations are looked up at their erasure, and to the
types of the literal sets, bags and maps that it builds, which the values keep, refinements included, and which the
equivalence of values compares erased. The closures that it applies are equivalent, and so give equivalent results
(`fapply_rl`).

The remaining boundary is: (1) `Lambda`/`Forall`/`Prop*`/`Ext*` that syntactically mention a `TypeParameter`
(since `ErasedAlike` does not preserve refinements when `pair_type` compares bound type parameters, which would
require a refinement-erasing closure/prop relation instead of `equiv_value`), (2) `PropAssume` (which queries
`A.as`, requiring `AsmRespects A A`), and (3) `Application` / non-nullary `UninterpretedCall` under `ap = false`
(handled by `erasedOf_calls_resp` when `ap = true`).

So a function whose body, and those of the functions that it calls, are such expressions gives equivalent results at
type arguments that are the same without their refinements (`calls_ev`), and at their erasure in particular
(`CallsErased`, `CallsErased.eval`), in both directions: without any hypothesis on the truth assignment for
the functions that apply no closure and call uninterpreted functions only without arguments (`erasedOf_calls`), and
where the assignment respects the equivalence of values for the others (`erasedOf_calls_resp`). Equivalent values are compared alike (`value_eq_eq`) and
admitted alike (`Oracle.Respects.admits`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inox.TypeFree

open Inox.Semantics Inox.Equivalent Inox.FEquivalent

/-! ## Variables with equivalent values -/

/-- The variables have equivalent values in both lists, or are unbound in both. -/
def VarsEV (v1 v2 : List Binding) : Prop := ∀ x, equiv_lookup x v1 x v2 = true

theorem VarsEV.refl (v : List Binding) : VarsEV v v := fun x => by
  rw [lookup_eq]
  cases h : lookup_var v x with
  | Ok w => simp [lk, eqv_refl]
  | Stuck => simp [lk]
  | OutOfFuel => exact absurd h (lookup_not_oof v x)

theorem VarsEV.lookup {v1 v2 : List Binding} (h : VarsEV v1 v2) (x : Id) :
    RL EV (lookup_var v1 x) (lookup_var v2 x) := by
  have := h x
  rw [lookup_eq] at this
  have h1 := lookup_not_oof v1 x
  have h2 := lookup_not_oof v2 x
  refine Or.inr ?_
  revert this h1 h2
  cases lookup_var v1 x <;> cases lookup_var v2 x <;> simp [lk, RR, EV]

theorem VarsEV.cons {v1 v2 : List Binding} (h : VarsEV v1 v2) (x : Id) {v w : Value} (hv : EV v w) :
    VarsEV (.Binding x v :: v1) (.Binding x w :: v2) := fun y => by
  rw [lookup_eq]
  simp only [lookup_var]
  split
  · simpa [lk] using hv
  · rw [← lookup_eq]; exact h y

theorem VarsEV.binds {ids : List Id} {vs ws : List Value} {bs bs' : List Binding}
    (h1 : bind_all ids vs = .Ok bs) (h2 : bind_all ids ws = .Ok bs') (hv : EVs vs ws) : VarsEV bs bs' :=
  same_binds ids vs ws bs bs' h1 h2 hv

theorem VarsEV.rel_nil {v1 v2 : List Binding} (h : VarsEV v1 v2) {ps : List IdPair} (hd : Diag ps) :
    Rel [] ps v1 v2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  have hxy : x = y := hd x y (hm _ List.mem_cons_self)
  subst hxy
  exact h x

/-! ## Expressions and types without type parameters -/

mutual
/-- The expression mentions no `TypeParameter` in any of its syntactic types or subexpressions. -/
def tpFreeE : Expr → Bool
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral | .RoundNearestTiesToEven
  | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .TupleSelect a _ | .PropNot a => tpFreeE a
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b | .Minus a b
  | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b | .FPRound a b
  | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b
  | .PropImplies a b | .PropEquals a b | .PropAssume a b | .ExtEquals a b
  | .ExtElementOfSet a b | .ExtSubsetOf a b => tpFreeE a && tpFreeE b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c | .PropIf a b c => tpFreeE a && tpFreeE b && tpFreeE c
  | .FPFMA a b c d => tpFreeE a && tpFreeE b && tpFreeE c && tpFreeE d
  | .And es | .Or es | .Tuple es | .PropAnd es | .PropOr es => tpFreeEs es
  | .Application f es => tpFreeE f && tpFreeEs es
  | .FunctionInvocation _ tps es | .UninterpretedCall _ tps es | .ADT _ tps es =>
    tpFreeTs tps && tpFreeEs es
  | .Lambda ps b | .Forall ps b => tpFreePs ps && tpFreeE b
  | .FiniteSet es t => tpFreeEs es && tpFreeT t
  | .FiniteBag es t => tpFreePairs es && tpFreeT t
  | .FiniteMap es d t u => tpFreePairs es && tpFreeE d && tpFreeT t && tpFreeT u
def tpFreeEs : List Expr → Bool
  | [] => true
  | e :: es => tpFreeE e && tpFreeEs es
def tpFreePairs : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => tpFreeE a && tpFreeE b && tpFreePairs es
def tpFreeT : Ty → Bool
  | .TypeParameter _ => false
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => true
  | .TupleType ts | .ADTType _ ts => tpFreeTs ts
  | .SetType t | .BagType t => tpFreeT t
  | .MapType a b => tpFreeT a && tpFreeT b
  | .FunctionType ts t => tpFreeTs ts && tpFreeT t
  | .RefinementType _ t p => tpFreeT t && tpFreeE p
  | .PiType ps t | .SigmaType ps t => tpFreePs ps && tpFreeT t
def tpFreeTs : List Ty → Bool
  | [] => true
  | t :: ts => tpFreeT t && tpFreeTs ts
def tpFreePs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => tpFreeT t && tpFreePs ps
end

theorem tpFreeEs_mem : ∀ {es : List Expr}, tpFreeEs es = true → ∀ {e}, e ∈ es → tpFreeE e = true
  | [], _, _, he => by cases he
  | _ :: _, h, _, ha => by
    simp only [tpFreeEs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact tpFreeEs_mem h.2 ha

theorem tpFreePairs_mem : ∀ {es : List ExprPair}, tpFreePairs es = true →
    ∀ {a b}, ExprPair.ExprPair a b ∈ es → tpFreeE a = true ∧ tpFreeE b = true
  | [], _, _, _, he => by cases he
  | .ExprPair _ _ :: _, h, _, _, ha => by
    simp only [tpFreePairs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with ha | ha
    · cases ha; exact h.1
    · exact tpFreePairs_mem h.2 ha

theorem tpFreeTs_mem : ∀ {ts : List Ty}, tpFreeTs ts = true → ∀ {t}, t ∈ ts → tpFreeT t = true
  | [], _, _, ht => by cases ht
  | _ :: _, h, _, ha => by
    simp only [tpFreeTs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact tpFreeTs_mem h.2 ha

theorem tpFreePs_mem : ∀ {ps : List Param}, tpFreePs ps = true →
    ∀ {x t}, Param.Param x t ∈ ps → tpFreeT t = true
  | [], _, _, _, hp => by cases hp
  | .Param _ _ :: _, h, _, _, ha => by
    simp only [tpFreePs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with ha | ha
    · cases ha; exact h.1
    · exact tpFreePs_mem h.2 ha

set_option hygiene false in
/-- One step of the expression part of `tpFree_refl_all`. -/
macro "tpf_e_auto" : tactic => `(tactic| repeat' (first
  | exact Refl.nil
  | exact Refl.pairs_if _
  | (simp only [eq_self, decide_true, pairs_if_true]; exact Refl.nil)
  | exact Refl.var hd _
  | (apply ihE <;> first | omega | assumption | exact Diag.cons _ hd | exact Diag.bind hd _)
  | (apply ihT <;> first | omega | assumption)
  | (refine refl_exprs _ _ hd fun a ha rho' hd' => ?_
     apply ihE <;> first
       | (have := List.sizeOf_lt_of_mem ha; omega)
       | exact tpFreeEs_mem (by assumption) ha
       | exact hd')
  | (refine refl_types _ _ hd fun a ha rho' hd' => ?_
     apply ihT <;> first
       | (have := List.sizeOf_lt_of_mem ha; omega)
       | exact tpFreeTs_mem (by assumption) ha
       | exact hd')
  | (refine refl_params _ _ hd fun x t ha rho' hd' => ?_
     apply ihT <;> first
       | (have := param_size ha; omega)
       | exact tpFreePs_mem (by assumption) ha
       | exact hd')
  | (refine refl_entries _ _ hd fun a b ha => ⟨fun rho' hd' => ?_, fun rho' hd' => ?_⟩ <;>
     apply ihE <;> first
       | (have := pair_size_left ha; omega)
       | exact (tpFreePairs_mem (by assumption) ha).1
       | exact (tpFreePairs_mem (by assumption) ha).2
       | exact hd')
  | apply Refl.join))

set_option hygiene false in
/-- One step of the type part of `tpFree_refl_all`. -/
macro "tpf_t_auto" : tactic => `(tactic| repeat' (first
  | exact Refl.nil
  | exact Refl.pairs_if _
  | (simp only [eq_self, decide_true, pairs_if_true]; exact Refl.nil)
  | (apply ihE <;> first | omega | assumption | exact Diag.cons _ hd)
  | (apply ihT <;> first | omega | assumption | exact Diag.bind hd _ | exact Diag.seq _ hd)
  | (refine refl_types _ _ hd fun a ha rho' hd' => ?_
     apply ihT <;> first
       | (have := List.sizeOf_lt_of_mem ha; omega)
       | exact tpFreeTs_mem (by assumption) ha
       | exact hd')
  | (refine refl_params _ _ hd fun x t ha rho' hd' => ?_
     apply ihT <;> first
       | (have := param_size ha; omega)
       | exact tpFreePs_mem (by assumption) ha
       | exact hd')
  | apply Refl.join))

set_option maxHeartbeats 8000000 in
theorem tpFree_refl_all {ta tb : List TypeBinding} : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → tpFreeE e = true → ∀ rho, Diag rho →
      Refl (pair_expr ta tb rho e e)) ∧
    (∀ t : Ty, sizeOf t < s → tpFreeT t = true → ∀ rho, Diag rho →
      Refl (pair_type ta tb rho t t))
  | 0 => ⟨fun _ hs => by omega, fun _ hs => by omega⟩
  | s + 1 => by
    obtain ⟨ihE, ihT⟩ := tpFree_refl_all (ta := ta) (tb := tb) s
    constructor
    · intro e hs hf rho hd
      cases e <;> (simp at hs) <;> simp only [tpFreeE, Bool.and_eq_true] at hf <;>
        try casesm* _ ∧ _
      all_goals
        unfold pair_expr
        dsimp only
        tpf_e_auto
    · intro t hs hf rho hd
      have hnt : ∀ x, t ≠ .TypeParameter x := fun x hx => by subst hx; simp [tpFreeT] at hf
      rw [pair_type_shape hnt (not_bound hnt)]
      cases t <;> (simp at hs) <;> simp only [tpFreeT, Bool.and_eq_true] at hf <;>
        try casesm* _ ∧ _
      all_goals
        unfold pair_shape
        dsimp only
        tpf_t_auto

theorem tpFree_refl_expr {ta tb : List TypeBinding} {e : Expr} (hf : tpFreeE e = true)
    {rho : List IdPair} (hd : Diag rho) : Refl (pair_expr ta tb rho e e) :=
  (tpFree_refl_all (ta := ta) (tb := tb) _).1 e (Nat.lt_succ_self _) hf rho hd

/-! ## Expressions without lambdas and quantifiers -/

mutual
/-- The expression builds no `TypeParameter`-mentioning lambda, quantifier or other proposition,
excludes `PropAssume`, calls functions of `F` and constructs values with constructors of `C`,
as `tyFree` asks, with literal sets, bags and maps of any types. Without `ap`, it applies no
closure and calls uninterpreted functions only without arguments: the closures and the
interpretations that it evaluates are then given the same arguments in both environments. -/
def erFree (ap : Bool) (F C : Id → Bool) : Expr → Bool
  | .PropAssume _ _ => false
  | .Lambda ps b | .Forall ps b => tpFreePs ps && tpFreeE b
  | .PropAnd es | .PropOr es => tpFreeEs es
  | .PropImplies a b | .PropEquals a b | .ExtEquals a b
  | .ExtElementOfSet a b | .ExtSubsetOf a b => tpFreeE a && tpFreeE b
  | .PropNot a => tpFreeE a
  | .PropIf a b c => tpFreeE a && tpFreeE b && tpFreeE c
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral | .RoundNearestTiesToEven
  | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
  | .FunctionInvocation f _ es => F f && erFrees ap F C es
  | .ADT c _ es => C c && erFrees ap F C es
  | .Application f es => ap && erFree ap F C f && erFrees ap F C es
  | .And es | .Or es | .Tuple es => erFrees ap F C es
  | .UninterpretedCall _ _ es => (ap || es.isEmpty) && erFrees ap F C es
  | .FiniteSet es t => erFrees ap F C es
  | .FiniteBag es t => erFreePairs ap F C es
  | .FiniteMap es d t u => erFreePairs ap F C es && erFree ap F C d
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .TupleSelect a _ => erFree ap F C a
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b | .Minus a b
  | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b | .FPRound a b
  | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b =>
    erFree ap F C a && erFree ap F C b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => erFree ap F C a && erFree ap F C b && erFree ap F C c
  | .FPFMA a b c d => erFree ap F C a && erFree ap F C b && erFree ap F C c && erFree ap F C d
/-- `erFree` of each expression. -/
def erFrees (ap : Bool) (F C : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => erFree ap F C e && erFrees ap F C es
/-- `erFree` of both expressions of each pair. -/
def erFreePairs (ap : Bool) (F C : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => erFree ap F C a && erFree ap F C b && erFreePairs ap F C es
end

/-! ## Parts of expressions of `erFree` -/

theorem erFrees_mem {ap : Bool} {F C : Id → Bool} :
    ∀ {es : List Expr}, erFrees ap F C es = true → ∀ {e}, e ∈ es → erFree ap F C e = true
  | [], _, _, he => by cases he
  | e :: es, h, a, ha => by
    simp only [erFrees, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact erFrees_mem h.2 ha

theorem erFreePairs_mem {ap : Bool} {F C : Id → Bool} :
    ∀ {es : List ExprPair}, erFreePairs ap F C es = true → ∀ {a b}, ExprPair.ExprPair a b ∈ es →
      erFree ap F C a = true ∧ erFree ap F C b = true
  | [], _, _, _, he => by cases he
  | .ExprPair c d :: es, h, a, b, ha => by
    simp only [erFreePairs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with ha | ha
    · cases ha; exact h.1
    · exact erFreePairs_mem h.2 ha

/-- The program checks the values of the constructors of `C` with invariants of `F`, if any, as `InvsOf`. -/
def InvsIn (F C : Id → Bool) : Program → Prop
  | .Program _ cs ss _ _ _ => ∀ c, C c = true → ∀ c' s fs s' tps g eq,
    lookup_ctor cs c = .Ok (.Constructor c' s fs) → lookup_sort ss s = .Ok (.Sort s' tps (some g) eq) →
      F g = true

/-- Whether the values of the constructor are checked with an invariant of `F`, or with none. -/
def ctorIn (F : List Id) (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ (some g) _) => F.contains g
    | _ => true
  | _ => true

/-! ## Lists of expressions -/

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int} {E E' : Env}

theorem el_list : ∀ (es : List Expr), (∀ e ∈ es, RL EV (fevalA A Gr O P n E e) (fevalA A Gr O P n E' e)) →
    RL EVs (feval_listA A Gr O P n E es) (feval_listA A Gr O P n E' es)
  | [], _ => by rw [feval_listA, feval_listA]; simp [RL, RR, EVs]
  | e :: es, ih => by
    rw [feval_listA, feval_listA]
    rl_step (ih e List.mem_cons_self) with w hw
    rl_step (el_list es (fun a ha => ih a (List.mem_cons_of_mem _ ha))) with ws hws
    simp [RL, RR, EVs, show equiv_value _ w = true from hw, show equiv_values _ ws = true from hws]

theorem el_and : ∀ (es : List Expr), (∀ e ∈ es, RL EV (fevalA A Gr O P n E e) (fevalA A Gr O P n E' e)) →
    RL EV (feval_andA A Gr O P n E es) (feval_andA A Gr O P n E' es)
  | [], _ => by rw [feval_andA, feval_andA]; exact RL.refl_ev _
  | e :: es, ih => by
    rw [feval_andA, feval_andA]
    rl_step (rl_bool (ih e List.mem_cons_self)) with b' hb
    subst hb
    split
    · exact el_and es (fun a ha => ih a (List.mem_cons_of_mem _ ha))
    · exact RL.refl_ev _

theorem el_or : ∀ (es : List Expr), (∀ e ∈ es, RL EV (fevalA A Gr O P n E e) (fevalA A Gr O P n E' e)) →
    RL EV (feval_orA A Gr O P n E es) (feval_orA A Gr O P n E' es)
  | [], _ => by rw [feval_orA, feval_orA]; exact RL.refl_ev _
  | e :: es, ih => by
    rw [feval_orA, feval_orA]
    rl_step (rl_bool (ih e List.mem_cons_self)) with b' hb
    subst hb
    split
    · exact RL.refl_ev _
    · exact el_or es (fun a ha => ih a (List.mem_cons_of_mem _ ha))

theorem el_bag_entries (hR : O.Respects) : ∀ (es : List ExprPair) (acc acc' : List BagEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      RL EV (fevalA A Gr O P n E a) (fevalA A Gr O P n E' a) ∧
      RL EV (fevalA A Gr O P n E b) (fevalA A Gr O P n E' b)) → EB acc acc' →
    RL EB (feval_bag_entriesA A Gr O P n E acc es) (feval_bag_entriesA A Gr O P n E' acc' es)
  | [], _, _, _, ha => by rw [feval_bag_entriesA, feval_bag_entriesA]; exact Or.inr ha
  | .ExprPair k c :: es, acc, acc', ih, ha => by
    rw [feval_bag_entriesA, feval_bag_entriesA]
    have h1 := ih k c List.mem_cons_self
    rl_step h1.1 with w hw
    rl_step (rl_int h1.2) with m hm
    subst hm
    rl_step (Or.inr (bag_set_rr hR _ ha hw)) with acc2 h2
    exact el_bag_entries hR es _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) h2

theorem el_map_entries (hR : O.Respects) : ∀ (es : List ExprPair) (acc acc' : List MapEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      RL EV (fevalA A Gr O P n E a) (fevalA A Gr O P n E' a) ∧
      RL EV (fevalA A Gr O P n E b) (fevalA A Gr O P n E' b)) → EM acc acc' →
    RL EM (feval_map_entriesA A Gr O P n E acc es) (feval_map_entriesA A Gr O P n E' acc' es)
  | [], _, _, _, ha => by rw [feval_map_entriesA, feval_map_entriesA]; exact Or.inr ha
  | .ExprPair k c :: es, acc, acc', ih, ha => by
    rw [feval_map_entriesA, feval_map_entriesA]
    have h1 := ih k c List.mem_cons_self
    rl_step h1.1 with w hw
    rl_step h1.2 with w' hw'
    rl_step (Or.inr (map_put_rr hR ha hw hw')) with acc2 h2
    exact el_map_entries hR es _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) h2

end

/-! ## Evaluation -/

/-- The functions of `F` give equivalent results to equivalent arguments at type arguments that are the same without
their refinements, at the fuel `n`, or the first is out of fuel. -/
def CallsEV (A : Asm) (Gr : Graph) (O : Oracle) (P : Program) (F : Id → Bool) (n : Int) : Prop :=
  ∀ f, F f = true → ∀ (ts1 ts2 : List Ty) (t1 t2 : List TypeBinding),
    erase_all (O.resolve_all t1 ts1) = erase_all (O.resolve_all t2 ts2) → ∀ vs ws, EVs vs ws →
      RL EV (fcallA A Gr O P n f ts1 t1 vs) (fcallA A Gr O P n f ts2 t2 ws)

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int} (hO : O.Sound) (hR : O.Respects)
  (hG : GraphRespects Gr) {ap : Bool} {F C : Id → Bool} (hC : InvsIn F C P) (hF : CallsEV A Gr O P F n)
  (hpred : ap = true → 0 < n → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A Gr O P (n - 1) (.Env ta v1) e) (fevalA A Gr O P (n - 1) (.Env tb v2) f))
  {ta tb : List TypeBinding} (hT : ErasedAlike O ta tb)

theorem fconstruct_erased (hc : C c = true) (tps : List Ty) (v1 v2 : List Binding) {vs ws : List Value}
    (hv : EVs vs ws) (hC : InvsIn F C P) (hF : CallsEV A Gr O P F n) (hO : O.Sound) (hT : ErasedAlike O ta tb) :
    RL EV (fconstructA A Gr O P n (.Env ta v1) c tps vs) (fconstructA A Gr O P n (.Env tb v2) c tps ws) := by
  have hres := hT.resolve_all hO tps
  unfold fconstructA
  cases P with
  | Program fs cs ss is eq _ =>
    simp only [env_types, hres]
    split
    · rename_i k hk
      cases k with
      | Constructor a s b =>
        dsimp only
        split
        · rename_i srt hs
          split
          · exact Or.inr (ev_adt hv)
          · rename_i inv
            rl_step (hF _ (hC c hc _ _ _ _ _ _ _ hk hs) tps tps ta tb hres _ _ (show EVs [_] [_] by
              simpa [EVs] using ev_adt hv)) with holds hh
            apply eqv_elim _ _ hh
            case scalar =>
              intro v _; split <;> first | exact Or.inr (ev_adt hv) | exact Or.inr trivial
            case prop => intros; exact Or.inr (ev_adt hv)
            all_goals (intros; exact Or.inr trivial)
        · exact Or.inr trivial
        · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inr trivial

set_option hygiene false in
/-- The induction hypothesis of `feval_erased` for a subexpression. -/
macro "eih_sub" : term => `(ih _ (by omega) _ _ (by assumption) (by assumption))

set_option hygiene false in
/-- The induction hypothesis of `feval_erased` for the expressions of a list. -/
macro "eih_list" : term => `(fun a ha =>
  ih a (by have := List.sizeOf_lt_of_mem ha; omega) _ _ hv (erFrees_mem (by assumption) ha))

set_option hygiene false in
/-- The induction hypothesis of `feval_erased` for the expressions of a list of pairs. -/
macro "eih_pairs" : term => `(fun a b hm =>
  And.intro (ih a (by have := pair_size_left hm; omega) _ _ hv (erFreePairs_mem (by assumption) hm).1)
    (ih b (by have := pair_size_left hm; omega) _ _ hv (erFreePairs_mem (by assumption) hm).2))

set_option hygiene false in
/-- The start of a case of `feval_erased`. -/
macro "ee_pre" : tactic => `(tactic| (
  simp only [erFree, Bool.and_eq_true] at hf
  try casesm* _ ∧ _
  rw [fevalA, fevalA]
  try simp only [env_bind, env_vars, env_types]))

set_option hygiene false in
/-- One step of `feval_erased`. -/
macro "ee_auto" : tactic => `(tactic| repeat' (first
  | exact RL.refl_ev _
  | exact Or.inr trivial
  | exact Or.inl rfl
  | exact eih_sub
  | rl_step eih_sub with w hw
  | (rl_step (rl_bool eih_sub) with b' hb; subst hb)
  | (rl_step (rl_int eih_sub) with b' hb; subst hb)
  | (rl_step (rl_rm eih_sub) with b' hb; subst hb)
  | (rl_step (rl_string eih_sub) with b' hb; subst hb)
  | rl_step (rl_set eih_sub) with w hw
  | rl_step (rl_bag eih_sub) with w hw
  | rl_step (el_list _ eih_list) with ws hws
  | exact el_and _ eih_list
  | exact el_or _ eih_list
  | exact Or.inr (plus_rr (by assumption) (by assumption))
  | exact Or.inr (minus_rr (by assumption) (by assumption))
  | exact Or.inr (times_rr (by assumption) (by assumption))
  | exact Or.inr (div_rr (by assumption) (by assumption))
  | exact Or.inr (rem_rr (by assumption) (by assumption))
  | exact Or.inr (mod_rr (by assumption) (by assumption))
  | exact Or.inr (neg_rr (by assumption))
  | (rl_step (Or.inr (lt_rr (by assumption) (by assumption))) with b' hb; subst hb)
  | (rl_step (Or.inr (le_rr (by assumption) (by assumption))) with b' hb; subst hb)
  | exact Or.inr (bv_binary_rr _ (by assumption) (by assumption))
  | exact Or.inr (bv_cast_rr _ (by assumption))
  | exact Or.inr (fp_rel_rr _ (by assumption) (by assumption))
  | exact Or.inr (fp_binary_rr _ _ (by assumption) (by assumption))
  | exact Or.inr (fp_class_rr _ (by assumption))
  | (rl_step (Or.inr (fp_cast_rr _ _ _ (by assumption))) with b' hb; subst hb)
  | (apply eqv_elim _ _ hw <;> clear hw
     case tuple => intros; repeat' (first | exact Or.inr trivial | split)
     case closure => intros; repeat' (first | exact Or.inr trivial | split)
     case set => intros; repeat' (first | exact Or.inr trivial | split)
     case bag => intros; repeat' (first | exact Or.inr trivial | split)
     case map => intros; repeat' (first | exact Or.inr trivial | split)
     case adt => intros; repeat' (first | exact Or.inr trivial | split)
     case prop => intros; repeat' (first | exact Or.inr trivial | split)
     intro _ _)
  | split))

include hO hR hG hC hF hpred hT in
set_option maxHeartbeats 8000000 in
/-- An expression of `erFree` gives equivalent results in environments whose type parameters are the same
without their refinements and whose variables have equivalent values, or the first is out of fuel. -/
theorem feval_erased : ∀ (e : Expr) (v1 v2 : List Binding), VarsEV v1 v2 → erFree ap F C e = true →
    RL EV (fevalA A Gr O P n (.Env ta v1) e) (fevalA A Gr O P n (.Env tb v2) e) := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ (v1 v2 : List Binding), VarsEV v1 v2 →
      erFree ap F C e = true →
      RL EV (fevalA A Gr O P n (.Env ta v1) e) (fevalA A Gr O P n (.Env tb v2) e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs v1 v2 hv hf
    cases e <;> (simp at hs)
    case Variable x =>
      rw [fevalA, fevalA]
      exact hv.lookup x
    case Let x value body =>
      ee_pre
      rl_step eih_sub with w hw
      exact ih _ (by omega) _ _ (hv.cons x hw) (by assumption)
    case Application callee args =>
      ee_pre
      rl_step eih_sub with g hg
      rl_step (el_list _ eih_list) with ws hws
      exact fapply_rl (hpred (by assumption)) hG hg hws
    case Lambda ps b =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .Lambda ps b)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (hG.clo _ _ (closure_ev ⟨xs, by unfold pair_expr at hx; exact hx, hv.rel_nil hd⟩))
    case Forall ps b =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .Forall ps b)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case PropAnd es =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .PropAnd es)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case PropOr es =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .PropOr es)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case PropImplies a b =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .PropImplies a b)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case PropNot a =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .PropNot a)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case PropEquals a b =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .PropEquals a b)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case PropIf a b c =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .PropIf a b c)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case PropAssume a b => simp [erFree] at hf
    case ExtEquals a b =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .ExtEquals a b)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case ExtElementOfSet a b =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .ExtElementOfSet a b)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case ExtSubsetOf a b =>
      simp only [erFree] at hf
      rw [fevalA, fevalA]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_expr (ta := ta) (tb := tb) (e := .ExtSubsetOf a b)
        (by simpa [tpFreeE] using hf) Diag.nil
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil hd⟩)
    case UninterpretedCall g tps args =>
      simp only [erFree, Bool.and_eq_true] at hf
      obtain ⟨hap, hf⟩ := hf
      rw [fevalA, fevalA]
      simp only [env_types]
      by_cases hapt : ap = true
      · rl_step' (el_list _ (fun a ha =>
          ih a (by have := List.sizeOf_lt_of_mem ha; omega) _ _ hv (erFrees_mem hf ha))) with vs ws hws
        simp only [hT.resolve_all hO tps]
        split
        · exact Or.inl rfl
        split
        · rename_i hgu
          exact hG.unint _ _ _ hgu _ _ hws
        · cases P with
          | Program fs cs ss is eq _ =>
            dsimp only
            split
            · rename_i i _
              cases i with
              | Interpretation nm us params _ _ body =>
                dsimp only
                have hvl := values_length hws
                rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
                  rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
                · rw [hb, hb']
                  obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.self []) Diag.nil body
                  exact hpred hapt (by omega) body body [] _ _ _ _
                    ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hws)⟩
                · omega
                · omega
                · rw [hb, hb']; exact Or.inr trivial
            · exact Or.inr trivial
            · exact Or.inr trivial
      · have hnil : args = [] := by simpa [hapt] using hap
        subst hnil
        simp only [feval_listA, hT.resolve_all hO tps]
        exact RL.refl_ev _
    case FunctionInvocation g tps args =>
      ee_pre
      rl_step (el_list _ eih_list) with ws hws
      exact hF g (by assumption) tps tps ta tb (hT.resolve_all hO tps) _ _ hws
    case ADT c tps args =>
      ee_pre
      rl_step (el_list _ eih_list) with ws hws
      exact fconstruct_erased (by assumption) tps v1 v2 hws hC hF hO hT
    case IsConstructor a c =>
      ee_pre
      rl_step eih_sub with w hw
      apply eqv_elim _ _ hw <;> intros <;> exact RL.refl_ev _
    case ADTSelector a sel =>
      ee_pre
      rl_step' eih_sub with v w hw
      split
      · next g hsg =>
        exact hG.sel _ g hsg v w hw
      next hsg =>
      apply eqv_elim _ _ hw
      case adt =>
        intro c tps vs ws hvs
        cases P with
        | Program fs cs ss is eq _ =>
          dsimp only
          split
          · rename_i k _
            cases k
            exact Or.inr (select_field_rr _ _ _ _ hvs)
          · exact Or.inr trivial
          · exact Or.inr trivial
      all_goals (intros; exact RL.refl_ev _)
    case Equals a b =>
      ee_pre
      rl_step eih_sub with a' ha
      rl_step eih_sub with b' hb
      rw [value_eq_eq hR ha hb]
      exact RL.refl_ev _
    case Tuple es =>
      ee_pre
      rl_step (el_list _ eih_list) with ws hws
      exact Or.inr (ev_tuple hws)
    case TupleSelect t i =>
      ee_pre
      rl_step eih_sub with w hw
      apply eqv_elim _ _ hw
      case tuple => intro vs ws hvs; exact Or.inr (nth_rr _ _ _ hvs)
      all_goals (intros; exact RL.refl_ev _)
    case FiniteSet es base =>
      ee_pre
      rl_step (el_list _ eih_list) with ws hws
      rl_step (Or.inr (set_insert_all_rr hR _ _ _ _ (show EVs [] [] from values_nil) hws))
        with zs hz
      exact Or.inr (ev_set' (hT.resolve hO base) hz)
    case SetAdd a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s' hs'
      rl_step eih_sub with w hw
      rl_step (Or.inr (set_insert_rr hR (set_elems_ev hs') hw)) with zs hz
      exact Or.inr (set_with_ev hs' hz)
    case ElementOfSet a b =>
      ee_pre
      rl_step eih_sub with w hw
      rl_step (rl_set eih_sub) with s' hs'
      rw [set_contains_eq hR (set_elems_ev hs') hw]
      exact RL.refl_ev _
    case SubsetOf a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s1 h1
      rl_step (rl_set eih_sub) with s2 h2
      rw [subset_eq hR (set_elems_ev h1) (set_elems_ev h2)]
      exact RL.refl_ev _
    case SetIntersection a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s1 h1
      rl_step (rl_set eih_sub) with s2 h2
      rl_step (Or.inr (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1))) with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case SetDifference a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s1 h1
      rl_step (rl_set eih_sub) with s2 h2
      rl_step (Or.inr (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1))) with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case SetUnion a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s1 h1
      rl_step (rl_set eih_sub) with s2 h2
      rl_step (Or.inr (set_insert_all_rr hR _ _ _ _ (set_elems_ev h1) (set_elems_ev h2)))
        with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case FiniteBag es base =>
      ee_pre
      rl_step (el_bag_entries hR _ _ _ eih_pairs
        (show EB [] [] from bag_nil)) with zs hz
      exact Or.inr (ev_bag' (hT.resolve hO base) hz)
    case BagAdd a b =>
      ee_pre
      rl_step (rl_bag eih_sub) with s' hs'
      rl_step eih_sub with w hw
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      split
      rotate_left
      · exact Or.inr trivial
      · exact Or.inr trivial
      rl_step (Or.inr (bag_set_rr hR _ (bag_entries_eb hs') hw)) with zs hz
      exact Or.inr (bag_with_ev hs' hz)
    case MultiplicityInBag a b =>
      ee_pre
      rl_step eih_sub with w hw
      rl_step (rl_bag eih_sub) with s' hs'
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      exact RL.refl_ev _
    case BagIntersection a b =>
      ee_pre
      rl_step (rl_bag eih_sub) with s1 h1
      rl_step (rl_bag eih_sub) with s2 h2
      rl_step (Or.inr (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _
        (show EB [] [] from bag_nil) (bag_entries_eb h1))) with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case BagDifference a b =>
      ee_pre
      rl_step (rl_bag eih_sub) with s1 h1
      rl_step (rl_bag eih_sub) with s2 h2
      rl_step (Or.inr (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _
        (show EB [] [] from bag_nil) (bag_entries_eb h1))) with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case BagUnion a b =>
      ee_pre
      rl_step (rl_bag eih_sub) with s1 h1
      rl_step (rl_bag eih_sub) with s2 h2
      rl_step (Or.inr (bag_add_all_rr hR _ _ _ _ (bag_entries_eb h1) (bag_entries_eb h2)))
        with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case FiniteMap es d kt vt =>
      ee_pre
      rl_step (el_map_entries hR _ _ _ eih_pairs
        (show EM [] [] from map_nil)) with zs hz
      rl_step eih_sub with d' hd
      exact Or.inr (ev_map' (hT.resolve hO kt) (hT.resolve hO vt) hz hd)
    case MapApply m k =>
      ee_pre
      rl_step eih_sub with m' hm
      rl_step eih_sub with k' hk
      apply eqv_elim _ _ hm
      case scalar => rl_scalar_stuck
      case map => intro kt vt kt2 vt2 xs ys d e _ _ hxs hde; exact Or.inr (map_get_rr hR hxs hk hde)
      all_goals (intros; exact Or.inr trivial)
    case MapUpdated m k v =>
      ee_pre
      rl_step eih_sub with m' hm
      rl_step eih_sub with k' hk
      rl_step eih_sub with v' hv
      apply eqv_elim _ _ hm
      case scalar => rl_scalar_stuck
      case map =>
        intro kt vt kt2 vt2 xs ys d e hkt hvt hxs hde
        dsimp only
        rl_step (Or.inr (map_put_rr hR hxs hk hv)) with zs hz
        exact Or.inr (ev_map' hkt hvt hz hde)
      all_goals (intros; exact Or.inr trivial)
    case MapMerge mask m1 m2 =>
      ee_pre
      rl_step (rl_set eih_sub) with ks' hks
      rl_step eih_sub with m1' hm1
      rl_step eih_sub with m2' hm2
      apply eqv_elim _ _ hm1
      case scalar => rl_scalar_stuck
      case map =>
        intro kt vt kt' vt' xs ys d e _ _ hxs hde
        apply eqv_elim _ _ hm2
        case scalar => rl_scalar_stuck
        case map =>
          intro kt2 vt2 kt2' vt2' xs2 ys2 d2 e2 hkt2 hvt2 hxs2 hde2
          dsimp only
          rl_step (Or.inr (map_without_rr hR (set_elems_ev hks) _ _ hxs2)) with rest hrest
          rl_step (Or.inr (map_take_rr hR hxs hde _ _ _ _ hrest (set_elems_ev hks))) with zs hz
          exact Or.inr (ev_map' hkt2 hvt2 hz hde2)
        all_goals (intros; exact Or.inr trivial)
      all_goals (intros; exact Or.inr trivial)
    case FPFMA rm e1 e2 e3 =>
      ee_pre
      rl_step (rl_rm eih_sub) with m' hm
      subst hm
      rl_step' eih_sub with a a' ha
      rl_step' eih_sub with b b' hb
      rl_step' eih_sub with c c' hc
      rl_scalar ha a a'
      rl_scalar hb b b'
      rl_scalar hc c c'
      exact RL.refl_ev _
    all_goals (ee_pre; ee_auto)

end

/-! ## Calls -/

/-- The bodies of the functions of `F` are of `erFree`. -/
def BodiesErased (ap : Bool) (F C : Id → Bool) : Program → Prop
  | .Program fs _ _ _ _ _ => ∀ f, F f = true → ∀ f' tps ps pts r body,
    lookup_fun fs f = .Ok (.FunDef f' tps ps pts r body) → erFree ap F C body = true

/-- The names among `F` of the functions of the program whose bodies are of `erFree`, removing the others until
none is removed, as `freeFuns`. -/
def erasedFuns (ap : Bool) (Q : Program) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, F =>
    let kept := F.filter (free F)
    if kept.length == F.length then F else erasedFuns ap Q n kept
where
  free (F : List Id) (f : Id) : Bool :=
    match Q with
    | .Program fs cs ss _ _ _ =>
      match lookup_fun fs f with
      | .Ok (.FunDef _ _ _ _ _ body) => erFree ap F.contains (ctorIn F cs ss) body
      | _ => true

/-- The functions of the program that `erasedFuns` keeps from all of them. -/
def erasedOf (ap : Bool) (Q : Program) : List Id :=
  match Q with
  | .Program fs _ _ _ _ _ => erasedFuns ap Q (fs.length + 1) (fs.map fun | .FunDef f _ _ _ _ _ => f)

theorem erasedFuns_ok {ap : Bool} {Q : Program} : ∀ (n : Nat) (F : List Id), erasedFuns ap Q n F = [] ∨
    ∀ f ∈ erasedFuns ap Q n F, erasedFuns.free ap Q (erasedFuns ap Q n F) f = true
  | 0, _ => .inl rfl
  | n + 1, F => by
    rw [erasedFuns]
    split
    · next hl => exact .inr (List.length_filter_eq_length_iff.1 (beq_iff_eq.1 hl))
    · exact erasedFuns_ok n _

theorem erasedFuns_free (ap : Bool) (Q : Program) (n : Nat) (F : List Id) : match Q with
    | .Program _ cs ss _ _ _ => InvsIn (erasedFuns ap Q n F).contains
        (ctorIn (erasedFuns ap Q n F) cs ss) Q ∧
      BodiesErased ap (erasedFuns ap Q n F).contains (ctorIn (erasedFuns ap Q n F) cs ss) Q := by
  have hall : ∀ f ∈ erasedFuns ap Q n F, erasedFuns.free ap Q (erasedFuns ap Q n F) f = true :=
    (erasedFuns_ok n F).elim (fun h => by simp [h]) id
  generalize erasedFuns ap Q n F = F at hall ⊢
  cases Q with
  | Program fs cs ss is eq ft =>
  refine ⟨?_, ?_⟩
  · intro c hc c' s fs' s' tps g' eq' h1 h2
    simpa only [ctorIn, h1, h2] using hc
  · intro f hf f' tps ps pts r body h1
    have := hall f (List.contains_iff_mem.1 hf)
    simpa only [erasedFuns.free, h1] using this

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects)
  (hG : GraphRespects Gr) {ap : Bool} {F C : Id → Bool} (hC : InvsIn F C P) (hB : BodiesErased ap F C P)
  (hresp : ap = true → ∀ (m : Int) (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A Gr O P m (.Env ta v1) e) (fevalA A Gr O P m (.Env tb v2) f))
include hO hR hG hC hB hresp

/-- A step of `calls_ev`: the calls at the fuel `n` give equivalent results where those at `n - 1` do. -/
theorem calls_step {n : Int} (ih : CallsEV A Gr O P F (n - 1)) : CallsEV A Gr O P F n := by
  intro f hf ts1 ts2 t1 t2 ht vs ws hv
  unfold fcallA
  split
  · exact Or.inl rfl
  · rename_i hn
    split
    · rename_i g hg
      exact hG.call f g hg vs ws hv
    · cases P with
      | Program fs cs ss is eq _ =>
        dsimp only
        split
        · rename_i fd hfd
          cases fd with
          | FunDef nm tparams params _ _ body =>
            dsimp only
            have hvl := values_length hv
            rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
              rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
            · rw [hb, hb']
              exact feval_erased hO hR hG hC ih (fun ha _ => hresp ha (n - 1 - 1))
                (erasedAlike_bind hO tparams ts1 ts2 ht) body bs bs' (VarsEV.binds hb hb' hv)
                (hB f hf _ _ _ _ _ _ hfd)
            · omega
            · omega
            · rw [hb, hb']; exact Or.inr trivial
        · exact Or.inr trivial
        · exact Or.inr trivial

/-- The functions of `F`, whose bodies are of `erFree`, give equivalent results to equivalent arguments at type
arguments that are the same without their refinements, or the first is out of fuel. -/
theorem calls_ev : ∀ (k : Nat) (n : Int), n.toNat ≤ k → CallsEV A Gr O P F n
  | 0, n, hk => calls_step hO hR hG hC hB hresp fun f _ _ _ _ _ _ _ _ _ => by
    unfold fcallA; rw [dite_eq_left_of_eq_true (eq_true (by omega))]; exact Or.inl rfl
  | k + 1, n, hk => calls_step hO hR hG hC hB hresp (calls_ev k (n - 1) (by omega))

end

/-- The empty graph respects equivalent values. -/
theorem noGraph_respects : GraphRespects noGraph :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ => .inl ⟨rfl, rfl⟩, fun _ _ h => by simp at h,
    fun _ _ _ h => by simp at h, fun _ _ h => h⟩

/-- The calls of `f` give equivalent results at their type arguments and at their erasure, in both directions, or
the first is out of fuel: what the encoding of a call at the elements of its erased type arguments asks. -/
def CallsErased (A : Asm) (Gr : Graph) (O : Oracle) (P : Program) (f : Id) : Prop :=
  ∀ (n : Int) (ts : List Ty) (t : List TypeBinding) (vs : List Value),
    RL EV (fcallA A Gr O P n f ts t vs) (fcallA A Gr O P n f (erase_all ts) t vs) ∧
      RL EV (fcallA A Gr O P n f (erase_all ts) t vs) (fcallA A Gr O P n f ts t vs)

theorem CallsEV.erased {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {F : Id → Bool}
    (h : ∀ n, CallsEV A Gr O P F n) {f : Id} (hf : F f = true) : CallsErased A Gr O P f := fun n ts t vs =>
  ⟨h n f hf _ _ _ _ (Inox.Encoded.erase_resolve_erase_all hO t ts).symm _ _ (values_refl' vs),
    h n f hf _ _ _ _ (Inox.Encoded.erase_resolve_erase_all hO t ts) _ _ (values_refl' vs)⟩

/-- An invocation of a function of `CallsErased` evaluates to equivalent results at its type arguments and at their
erasure, in both directions, or the first is out of fuel. -/
theorem CallsErased.eval {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} {f : Id} (h : CallsErased A Gr O P f)
    (n : Int) (env : Env) (ts : List Ty) (es : List Expr) :
    RL EV (fevalA A Gr O P n env (.FunctionInvocation f ts es))
        (fevalA A Gr O P n env (.FunctionInvocation f (erase_all ts) es)) ∧
      RL EV (fevalA A Gr O P n env (.FunctionInvocation f (erase_all ts) es))
        (fevalA A Gr O P n env (.FunctionInvocation f ts es)) := by
  simp only [fevalA]
  refine ⟨?_, ?_⟩ <;> split
  · exact (h n ts _ _).1
  · exact Or.inr trivial
  · exact Or.inl rfl
  · exact (h n ts _ _).2
  · exact Or.inr trivial
  · exact Or.inl rfl

/-- **The functions of `erasedOf false`**, which apply no closure and call uninterpreted functions only without
arguments, give equivalent results at their type arguments and at their erasure, whatever the truth assignment, in
the evaluator of the proofs without a graph. -/
theorem erasedOf_calls {A : Asm} {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects) {f : Id}
    (hf : (erasedOf false P).contains f = true) : CallsErased A noGraph O P f := by
  have hF := erasedFuns_free false P
  cases P with
  | Program fs cs ss is eq ft =>
  have h := hF (fs.length + 1) (fs.map fun | .FunDef f _ _ _ _ _ => f)
  exact CallsEV.erased hO (fun n => calls_ev hO hR noGraph_respects h.1 h.2 (fun h => by cases h) _ n
    (Nat.le_refl _)) hf

/-- The functions of `erasedOf true` give equivalent results at their type arguments and at their erasure, where
the graph and the assignment respect the equivalence of values. -/
theorem erasedOf_calls_resp {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects)
    (hG : GraphRespects Gr) (hA : AsmRespects A A) (hX : ExtRespects O P) {f : Id}
    (hf : (erasedOf true P).contains f = true) : CallsErased A Gr O P f := by
  have hresp : ∀ (m : Int) (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
      (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
      RL EV (fevalA A Gr O P m (.Env ta v1) e) (fevalA A Gr O P m (.Env tb v2) f) :=
    fun m e f rho v1 v2 ta tb h => (feval_respects_k hR hG hA hX _ m (Nat.le_refl _) e f rho v1 v2 ta tb h).1
  have hF := erasedFuns_free true P
  cases P with
  | Program fs cs ss is eq ft =>
  have h := hF (fs.length + 1) (fs.map fun | .FunDef f _ _ _ _ _ => f)
  exact CallsEV.erased hO (fun n => calls_ev hO hR hG h.1 h.2 (fun _ => hresp) _ n (Nat.le_refl _)) hf

/-! ## Closures over erased type environments and captured values -/

theorem lookup_filter_not_mem (ids : List Id) : ∀ (cl : List (Id × Nat)) (x : Id),
    x ∉ ids → (cl.filter fun p => !ids.contains p.1).lookup x = cl.lookup x
  | [], _, _ => rfl
  | (a, r) :: cl, x, hx => by
    by_cases ha : a ∈ ids
    · have hxa : (x == a) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; exact hx (h ▸ ha)
      have hca : (!ids.contains a) = false := by simp [ha]
      simp only [List.filter_cons, hca, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, hxa]
      exact lookup_filter_not_mem ids cl x hx
    · have hca : (!ids.contains a) = true := by simp [ha]
      simp only [List.filter_cons, hca, ↓reduceIte, List.lookup_cons]
      by_cases hxa : x = a
      · subst hxa; simp
      · have hxb : (x == a) = false := by simpa using hxa
        simp only [hxb]
        exact lookup_filter_not_mem ids cl x hx

theorem lookup_filter_mem (ids : List Id) : ∀ (cl : List (Id × Nat)) (x : Id),
    x ∈ ids → (cl.filter fun p => !ids.contains p.1).lookup x = none
  | [], _, _ => rfl
  | (a, r) :: cl, x, hx => by
    by_cases ha : a ∈ ids
    · have hca : (!ids.contains a) = false := by simp [ha]
      simp only [List.filter_cons, hca, Bool.false_eq_true, ↓reduceIte]
      exact lookup_filter_mem ids cl x hx
    · have hca : (!ids.contains a) = true := by simp [ha]
      have hxb : (x == a) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; exact ha (h ▸ hx)
      simp only [List.filter_cons, hca, ↓reduceIte, List.lookup_cons, hxb]
      exact lookup_filter_mem ids cl x hx

theorem lookup_var_append_env : ∀ (bs v : List Binding) (x : Id),
    lookup_var (append_env bs v) x =
      match lookup_var bs x with
      | .Ok w => .Ok w
      | .Stuck => lookup_var v x
      | .OutOfFuel => .OutOfFuel
  | [], _, _ => rfl
  | .Binding y w :: bs, v, x => by
    simp only [append_env, lookup_var]
    split
    · rfl
    · exact lookup_var_append_env bs v x

theorem bind_all_lookup_none : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ x, x ∉ ids → lookup_var bs x = .Stuck
  | [], [], bs, h, _, _ => by simp [bind_all] at h; subst h; rfl
  | [], _ :: _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | _ :: ids, _ :: vs, bs, h, x, hx => by
    simp only [bind_all] at h
    split at h
    · rename_i bs' hbs
      simp only [Result.Ok.injEq] at h; subst h
      simp only [List.mem_cons, not_or] at hx
      simp only [lookup_var, hx.1, ↓reduceDIte]
      exact bind_all_lookup_none hbs x hx.2
    · cases h
    · cases h

theorem bind_all_lookup_mem : ∀ {ids : List Id} {vs ws : List Value} {bs bs' : List Binding},
    bind_all ids vs = .Ok bs → bind_all ids ws = .Ok bs' → EVs vs ws →
    ∀ x, x ∈ ids → ∃ v w, lookup_var bs x = .Ok v ∧ lookup_var bs' x = .Ok w ∧ EV v w
  | [], _, _, _, _, _, _, _, _, hx => by cases hx
  | _ :: _, [], _, _, _, h1, _, _, _, _ => by simp [bind_all] at h1
  | _ :: _, _ :: _, [], _, _, _, h2, _, _, _ => by simp [bind_all] at h2
  | y :: ids, v :: vs, w :: ws, bs, bs', h1, h2, hvw, x, hx => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hvw
    simp only [bind_all] at h1 h2
    split at h1
    · rename_i b1 hb1
      simp only [Result.Ok.injEq] at h1; subst h1
      split at h2
      · rename_i b2 hb2
        simp only [Result.Ok.injEq] at h2; subst h2
        simp only [lookup_var]
        by_cases hxy : x = y
        · simp only [hxy, ↓reduceDIte]; exact ⟨v, w, rfl, rfl, hvw.1⟩
        · simp only [hxy, ↓reduceDIte]
          exact bind_all_lookup_mem hb1 hb2 hvw.2 x ((List.mem_cons.1 hx).resolve_left hxy)
      · cases h2
      · cases h2
    · cases h1
    · cases h1

/-- A variable holds an `EV`-equivalent value under `cl` (its rank defaults to `0`). -/
def isZeroCl (cl : List (Id × Nat)) (x : Id) : Bool := ((cl.lookup x).getD 0) == 0

/-- Every pair in `ps` is `(x, x)` with `ok x = true`. -/
def DiagIn (ok : Id → Bool) (ps : List IdPair) : Prop :=
  ∀ x y, IdPair.IdPair x y ∈ ps → x = y ∧ ok x = true

/-- A reflexive match whose free pairs satisfy `ok`. -/
def ReflIn (ok : Id → Bool) (a : Option (List IdPair)) : Prop :=
  ∃ ps, a = some ps ∧ DiagIn ok ps

theorem ReflIn.nil {ok : Id → Bool} : ReflIn ok (some []) :=
  ⟨[], rfl, fun _ _ h => by cases h⟩

theorem ReflIn.pairs_if {ok : Id → Bool} {α : Type} (a : α) [Decidable (a = a)] :
    ReflIn ok (pairs_if (decide (a = a))) := by
  simp only [decide_true, pairs_if_true]; exact ReflIn.nil

theorem ReflIn.join {ok : Id → Bool} {a b : Option (List IdPair)}
    (ha : ReflIn ok a) (hb : ReflIn ok b) : ReflIn ok (join_pairs a b) := by
  obtain ⟨xs, rfl, hx⟩ := ha
  obtain ⟨ys, rfl, hy⟩ := hb
  exact ⟨xs ++ ys, by simp, fun x y hm => (List.mem_append.1 hm).elim (hx x y) (hy x y)⟩

theorem ReflIn.var {ok : Id → Bool} {rho : List IdPair} (hd : Diag rho) (x : Id)
    (hx : (rho.any fun p => p.1 == x) = true ∨ ok x = true) :
    ReflIn ok (pair_var rho x x) := by
  induction rho with
  | nil =>
    have hok : ok x = true := by simpa using hx
    refine ⟨[.IdPair x x], by simp [pair_var], ?_⟩
    intro a b hm; simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, hok⟩
  | cons p rho ih =>
    cases p with
    | IdPair a b =>
      have hab : a = b := hd a b List.mem_cons_self
      subst hab
      simp only [pair_var]
      split
      · rename_i he; subst he; simp only [decide_true, pairs_if_true]; exact ReflIn.nil
      · rename_i hne
        have hx' : (rho.any fun p => p.1 == x) = true ∨ ok x = true := by
          rcases hx with hx | hx
          · simp only [List.any_cons, beq_iff_eq, Bool.or_eq_true] at hx
            exact .inl (hx.resolve_left (fun h => hne h.symm))
          · exact .inr hx
        exact ih (fun a b hm => hd a b (List.mem_cons_of_mem _ hm)) hx'

theorem any_bind_pairs : ∀ (ps : List Param) (rho : List IdPair) (y : Id),
    (y ∈ param_ids ps ∨ (rho.any fun p => p.1 == y) = true) →
    ((bind_pairs ps ps rho).any fun p => p.1 == y) = true
  | [], rho, y, h => by simpa [bind_pairs, param_ids] using h
  | .Param x _ :: ps, rho, y, h => by
    simp only [bind_pairs, param_ids, List.mem_cons, List.any_cons, beq_iff_eq, Bool.or_eq_true] at h ⊢
    rcases h with (rfl | h) | h
    · exact .inl rfl
    · exact .inr (any_bind_pairs ps rho y (.inl h))
    · exact .inr (any_bind_pairs ps rho y (.inr h))

theorem any_bind_pairs_seq : ∀ (ps : List Param) (rho : List IdPair) (y : Id),
    (y ∈ param_ids ps ∨ (rho.any fun p => p.1 == y) = true) →
    ((bind_pairs_seq ps ps rho).any fun p => p.1 == y) = true
  | [], rho, y, h => by simpa [bind_pairs_seq, param_ids] using h
  | .Param x _ :: ps, rho, y, h => by
    simp only [bind_pairs_seq, param_ids, List.mem_cons] at h ⊢
    refine any_bind_pairs_seq ps (.IdPair x x :: rho) y ?_
    rcases h with (rfl | h) | h
    · exact .inr (by simp)
    · exact .inl h
    · exact .inr (by simp [h])

mutual
/-- Every variable occurring free (not in `bvs`) in `e` satisfies `ok`. -/
def clFreeE (bvs : List Id) (ok : Id → Bool) : Expr → Bool
  | .Variable x => bvs.contains x || ok x
  | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral | .RoundNearestTiesToEven
  | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .TupleSelect a _ | .PropNot a => clFreeE bvs ok a
  | .Assume a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b | .Minus a b
  | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b | .FPRound a b
  | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b
  | .PropImplies a b | .PropEquals a b | .PropAssume a b | .ExtEquals a b
  | .ExtElementOfSet a b | .ExtSubsetOf a b => clFreeE bvs ok a && clFreeE bvs ok b
  | .Let x a b => clFreeE bvs ok a && clFreeE (x :: bvs) ok b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c | .PropIf a b c =>
    clFreeE bvs ok a && clFreeE bvs ok b && clFreeE bvs ok c
  | .FPFMA a b c d => clFreeE bvs ok a && clFreeE bvs ok b && clFreeE bvs ok c && clFreeE bvs ok d
  | .And es | .Or es | .Tuple es | .PropAnd es | .PropOr es => clFreeEs bvs ok es
  | .Application f es => clFreeE bvs ok f && clFreeEs bvs ok es
  | .FunctionInvocation _ tps es | .UninterpretedCall _ tps es | .ADT _ tps es =>
    clFreeTs bvs ok tps && clFreeEs bvs ok es
  | .Lambda ps b | .Forall ps b => clFreePs bvs ok ps && clFreeE (param_ids ps ++ bvs) ok b
  | .FiniteSet es t => clFreeEs bvs ok es && clFreeT bvs ok t
  | .FiniteBag es t => clFreePairs bvs ok es && clFreeT bvs ok t
  | .FiniteMap es d t u =>
    clFreePairs bvs ok es && clFreeE bvs ok d && clFreeT bvs ok t && clFreeT bvs ok u
termination_by e => sizeOf e
def clFreeEs (bvs : List Id) (ok : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => clFreeE bvs ok e && clFreeEs bvs ok es
termination_by es => sizeOf es
def clFreePairs (bvs : List Id) (ok : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => clFreeE bvs ok a && clFreeE bvs ok b && clFreePairs bvs ok es
termination_by es => sizeOf es
def clFreeT (bvs : List Id) (ok : Id → Bool) : Ty → Bool
  | .TypeParameter _ | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => true
  | .TupleType ts | .ADTType _ ts => clFreeTs bvs ok ts
  | .SetType t | .BagType t => clFreeT bvs ok t
  | .MapType a b => clFreeT bvs ok a && clFreeT bvs ok b
  | .FunctionType ts t => clFreeTs bvs ok ts && clFreeT bvs ok t
  | .RefinementType x t p => clFreeT bvs ok t && clFreeE (x :: bvs) ok p
  | .PiType ps t | .SigmaType ps t => clFreePs bvs ok ps && clFreeT (param_ids ps ++ bvs) ok t
termination_by t => sizeOf t
def clFreeTs (bvs : List Id) (ok : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => clFreeT bvs ok t && clFreeTs bvs ok ts
termination_by ts => sizeOf ts
def clFreePs (bvs : List Id) (ok : Id → Bool) : List Param → Bool
  | [] => true
  | .Param x t :: ps => clFreeT bvs ok t && clFreePs (x :: bvs) ok ps
termination_by ps => sizeOf ps
end

theorem clFreeEs_mem {bvs : List Id} {ok : Id → Bool} :
    ∀ {es : List Expr}, clFreeEs bvs ok es = true → ∀ {e}, e ∈ es → clFreeE bvs ok e = true
  | [], _, _, he => by cases he
  | _ :: _, h, _, ha => by
    simp only [clFreeEs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact clFreeEs_mem h.2 ha

theorem clFreePairs_mem {bvs : List Id} {ok : Id → Bool} :
    ∀ {es : List ExprPair}, clFreePairs bvs ok es = true →
    ∀ {a b}, ExprPair.ExprPair a b ∈ es → clFreeE bvs ok a = true ∧ clFreeE bvs ok b = true
  | [], _, _, _, he => by cases he
  | .ExprPair _ _ :: _, h, _, _, ha => by
    simp only [clFreePairs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with ha | ha
    · cases ha; exact h.1
    · exact clFreePairs_mem h.2 ha

theorem clFreeTs_mem {bvs : List Id} {ok : Id → Bool} :
    ∀ {ts : List Ty}, clFreeTs bvs ok ts = true → ∀ {t}, t ∈ ts → clFreeT bvs ok t = true
  | [], _, _, ht => by cases ht
  | _ :: _, h, _, ha => by
    simp only [clFreeTs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact clFreeTs_mem h.2 ha

section ReflInHelpers
variable {tys1 tys2 : List TypeBinding} {ok : Id → Bool}

theorem refl_exprs_in : ∀ (es : List Expr) (rho : List IdPair),
    (∀ e ∈ es, ReflIn ok (pair_expr tys1 tys2 rho e e)) →
    ReflIn ok (pair_exprs tys1 tys2 rho es es)
  | [], _, _ => by simp only [pair_exprs]; exact ReflIn.nil
  | e :: es, rho, h => by
    simp only [pair_exprs]
    exact ReflIn.join (h e List.mem_cons_self)
      (refl_exprs_in es rho fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem refl_entries_in : ∀ (es : List ExprPair) (rho : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      ReflIn ok (pair_expr tys1 tys2 rho a a) ∧ ReflIn ok (pair_expr tys1 tys2 rho b b)) →
    ReflIn ok (pair_entries tys1 tys2 rho es es)
  | [], _, _ => by simp only [pair_entries]; exact ReflIn.nil
  | .ExprPair a b :: es, rho, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact ReflIn.join (ReflIn.join h1.1 h1.2)
      (refl_entries_in es rho fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem refl_types_in : ∀ (ts : List Ty) (rho : List IdPair),
    (∀ t ∈ ts, ReflIn ok (pair_type tys1 tys2 rho t t)) →
    ReflIn ok (pair_types tys1 tys2 rho ts ts)
  | [], _, _ => by simp only [pair_types]; exact ReflIn.nil
  | t :: ts, rho, h => by
    simp only [pair_types]
    exact ReflIn.join (h t List.mem_cons_self)
      (refl_types_in ts rho fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem refl_params_in : ∀ (ps : List Param) (bvs : List Id) (rho : List IdPair),
    Diag rho → (∀ y ∈ bvs, (rho.any fun p => p.1 == y) = true) →
    clFreePs bvs ok ps = true →
    (∀ x t, Param.Param x t ∈ ps → ∀ bvs' rho', Diag rho' →
      (∀ y ∈ bvs', (rho'.any fun p => p.1 == y) = true) →
      clFreeT bvs' ok t = true → ReflIn ok (pair_type tys1 tys2 rho' t t)) →
    ReflIn ok (pair_params tys1 tys2 rho ps ps)
  | [], _, _, _, _, _, _ => by simp only [pair_params]; exact ReflIn.nil
  | .Param x t :: ps, bvs, rho, hd, hbvs, hcf, h => by
    simp only [clFreePs, Bool.and_eq_true] at hcf
    simp only [pair_params]
    refine ReflIn.join (h x t List.mem_cons_self bvs rho hd hbvs hcf.1)
      (refl_params_in ps (x :: bvs) (.IdPair x x :: rho) (Diag.cons x hd) ?_ hcf.2
        fun x' t' ha => h x' t' (List.mem_cons_of_mem _ ha))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · simp
    · simp [hbvs y hy]
end ReflInHelpers

set_option hygiene false in
/-- One step of the expression part of `tpFree_refl_in_all`. -/
macro "tpf_in_e_auto" : tactic => `(tactic| repeat' (first
  | exact ReflIn.nil
  | exact ReflIn.pairs_if _
  | (simp only [eq_self, decide_true, pairs_if_true]; exact ReflIn.nil)
  | (refine ReflIn.var hd _ ?_
     exact (Bool.or_eq_true_iff.mp (by assumption)).imp
       (fun hbc => hbvs _ (List.contains_iff_mem.1 hbc)) id)
  | (apply ihE <;> first
       | omega
       | assumption
       | exact Diag.cons _ hd
       | exact Diag.bind hd _
       | (intro y hy; rcases List.mem_cons.1 hy with rfl | hy
          · rw [List.any_cons]; dsimp only; rw [beq_self_eq_true, Bool.true_or]
          · rw [List.any_cons, hbvs y hy, Bool.or_true])
       | (intro y hy; exact any_bind_pairs _ _ y ((List.mem_append.1 hy).imp_right (hbvs y))))
  | (apply ihT <;> first | omega | assumption)
  | (refine refl_exprs_in _ _ fun a ha => ?_
     apply ihE <;> first
       | (have := List.sizeOf_lt_of_mem ha; omega)
       | exact tpFreeEs_mem (by assumption) ha
       | exact clFreeEs_mem (by assumption) ha
       | exact hd
       | exact hbvs)
  | (refine refl_types_in _ _ fun a ha => ?_
     apply ihT <;> first
       | (have := List.sizeOf_lt_of_mem ha; omega)
       | exact tpFreeTs_mem (by assumption) ha
       | exact clFreeTs_mem (by assumption) ha
       | exact hd
       | exact hbvs)
  | (refine refl_params_in _ _ _ hd hbvs (by assumption) fun x t ha bvs' rho' hd' hbvs' hcf' => ?_
     apply ihT <;> first
       | (have := param_size ha; omega)
       | exact tpFreePs_mem (by assumption) ha
       | exact hcf'
       | exact hd'
       | exact hbvs')
  | (refine refl_entries_in _ _ fun a b ha => ⟨?_, ?_⟩ <;>
     apply ihE <;> first
       | (have := pair_size_left ha; omega)
       | exact (tpFreePairs_mem (by assumption) ha).1
       | exact (tpFreePairs_mem (by assumption) ha).2
       | exact (clFreePairs_mem (by assumption) ha).1
       | exact (clFreePairs_mem (by assumption) ha).2
       | exact hd
       | exact hbvs)
  | apply ReflIn.join))

set_option hygiene false in
/-- One step of the type part of `tpFree_refl_in_all`. -/
macro "tpf_in_t_auto" : tactic => `(tactic| repeat' (first
  | exact ReflIn.nil
  | exact ReflIn.pairs_if _
  | (simp only [eq_self, decide_true, pairs_if_true]; exact ReflIn.nil)
  | (apply ihE <;> first
       | omega
       | assumption
       | exact Diag.cons _ hd
       | (intro y hy; rcases List.mem_cons.1 hy with rfl | hy
          · rw [List.any_cons]; dsimp only; rw [beq_self_eq_true, Bool.true_or]
          · rw [List.any_cons, hbvs y hy, Bool.or_true]))
  | (apply ihT <;> first
       | omega
       | assumption
       | exact Diag.bind hd _
       | exact Diag.seq _ hd
       | (intro y hy; exact any_bind_pairs _ _ y ((List.mem_append.1 hy).imp_right (hbvs y)))
       | (intro y hy; exact any_bind_pairs_seq _ _ y ((List.mem_append.1 hy).imp_right (hbvs y))))
  | (refine refl_types_in _ _ fun a ha => ?_
     apply ihT <;> first
       | (have := List.sizeOf_lt_of_mem ha; omega)
       | exact tpFreeTs_mem (by assumption) ha
       | exact clFreeTs_mem (by assumption) ha
       | exact hd
       | exact hbvs)
  | (refine refl_params_in _ _ _ hd hbvs (by assumption) fun x t ha bvs' rho' hd' hbvs' hcf' => ?_
     apply ihT <;> first
       | (have := param_size ha; omega)
       | exact tpFreePs_mem (by assumption) ha
       | exact hcf'
       | exact hd'
       | exact hbvs')
  | apply ReflIn.join))

set_option maxHeartbeats 8000000 in
theorem tpFree_refl_in_all {ta tb : List TypeBinding} {ok : Id → Bool} : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → tpFreeE e = true → ∀ bvs rho, Diag rho →
      (∀ y ∈ bvs, (rho.any fun p => p.1 == y) = true) → clFreeE bvs ok e = true →
      ReflIn ok (pair_expr ta tb rho e e)) ∧
    (∀ t : Ty, sizeOf t < s → tpFreeT t = true → ∀ bvs rho, Diag rho →
      (∀ y ∈ bvs, (rho.any fun p => p.1 == y) = true) → clFreeT bvs ok t = true →
      ReflIn ok (pair_type ta tb rho t t))
  | 0 => ⟨fun _ hs => by omega, fun _ hs => by omega⟩
  | s + 1 => by
    obtain ⟨ihE, ihT⟩ := tpFree_refl_in_all (ta := ta) (tb := tb) (ok := ok) s
    constructor
    · intro e hs hf bvs rho hd hbvs hcf
      cases e <;> (simp at hs) <;>
        simp only [tpFreeE, clFreeE, Bool.and_eq_true] at hf hcf <;>
        try casesm* _ ∧ _
      all_goals
        unfold pair_expr
        dsimp only
        tpf_in_e_auto
    · intro t hs hf bvs rho hd hbvs hcf
      have hnt : ∀ x, t ≠ .TypeParameter x := fun x hx => by subst hx; simp [tpFreeT] at hf
      rw [pair_type_shape hnt (not_bound hnt)]
      cases t <;> (simp at hs) <;>
        simp only [tpFreeT, clFreeT, Bool.and_eq_true] at hf hcf <;>
        try casesm* _ ∧ _
      all_goals
        unfold pair_shape
        dsimp only
        tpf_in_t_auto

theorem tpFree_refl_in_expr {ta tb : List TypeBinding} {ok : Id → Bool} {e : Expr}
    (hf : tpFreeE e = true) (hcf : clFreeE [] ok e = true) :
    ReflIn ok (pair_expr ta tb [] e e) :=
  (tpFree_refl_in_all (ta := ta) (tb := tb) (ok := ok) _).1 e (Nat.lt_succ_self _) hf [] []
    Diag.nil (fun _ h => by cases h) hcf

/-- The currying depth of a locally-built closure expression (`0` if not a tracked closure). -/
def cloRank (cl : List (Id × Nat)) : Expr → Nat
  | .Variable x => (cl.lookup x).getD 0
  | .Lambda ps b => cloRank (cl.filter fun p => !(param_ids ps).contains p.1) b + 1
  | .Let x a b => cloRank ((x, cloRank cl a) :: cl) b
  | .IfExpr _ t e =>
    let rt := cloRank cl t
    let re := cloRank cl e
    if rt == re then rt else 0
  | .Assume _ b => cloRank cl b
  | .Application f _ =>
    match cloRank cl f with
    | k + 1 => k
    | 0 => 0
  | _ => 0

mutual
/-- `erFree` extended with locally-built closures (including closures whose parameter types
or bodies mention `TypeParameter`s, nested closures capturing closures, and curried closures)
tracked at rank `r` in environment `cl`. When `r = 0`, evaluation produces `RL EV` results
across all types (including function types). Under `ap = false`, applying locally-built closures
needs no `AsmRespects` or `ExtRespects`; under `ap = true`, external closures and non-nullary
uninterpreted calls are allowed as well. -/
def erFreeAt (ap : Bool) (F C : Id → Bool) (cl : List (Id × Nat)) (r : Nat) : Expr → Bool
  | .PropAssume _ _ => false
  | .Variable x => ((cl.lookup x).getD 0) == r
  | .Lambda ps b =>
    match r with
    | 0 => tpFreePs ps && tpFreeE b && clFreeE [] (isZeroCl cl) (.Lambda ps b)
    | k + 1 => erFreeAt ap F C (cl.filter fun p => !(param_ids ps).contains p.1) k b
  | .Let x a b =>
    (decide (0 < cloRank cl a) && erFreeAt ap F C cl (cloRank cl a) a &&
        erFreeAt ap F C ((x, cloRank cl a) :: cl) r b) ||
      (erFreeAt ap F C cl 0 a && erFreeAt ap F C ((x, 0) :: cl) r b)
  | .IfExpr c t e => erFreeAt ap F C cl 0 c && erFreeAt ap F C cl r t && erFreeAt ap F C cl r e
  | .Assume c b => erFreeAt ap F C cl 0 c && erFreeAt ap F C cl r b
  | .Application f es =>
    (cloRank cl f == r + 1 && erFreeAt ap F C cl (r + 1) f && erFreesAt ap F C cl es) ||
      (r == 0 && ap && erFreeAt ap F C cl 0 f && erFreesAt ap F C cl es)
  | .Forall ps b => r == 0 && tpFreePs ps && tpFreeE b && clFreeE [] (isZeroCl cl) (.Forall ps b)
  | .PropAnd es | .PropOr es =>
    r == 0 && tpFreeEs es && clFreeEs [] (isZeroCl cl) es
  | .PropImplies a b | .PropEquals a b | .ExtEquals a b
  | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    r == 0 && tpFreeE a && tpFreeE b && clFreeE [] (isZeroCl cl) a && clFreeE [] (isZeroCl cl) b
  | .PropNot a => r == 0 && tpFreeE a && clFreeE [] (isZeroCl cl) a
  | .PropIf a b c =>
    r == 0 && tpFreeE a && tpFreeE b && tpFreeE c &&
      clFreeE [] (isZeroCl cl) a && clFreeE [] (isZeroCl cl) b && clFreeE [] (isZeroCl cl) c
  | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral | .RoundNearestTiesToEven
  | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => r == 0
  | .FunctionInvocation f _ es => r == 0 && F f && erFreesAt ap F C cl es
  | .ADT c _ es => r == 0 && C c && erFreesAt ap F C cl es
  | .And es | .Or es | .Tuple es => r == 0 && erFreesAt ap F C cl es
  | .UninterpretedCall _ _ es => r == 0 && (ap || es.isEmpty) && erFreesAt ap F C cl es
  | .FiniteSet es _ => r == 0 && erFreesAt ap F C cl es
  | .FiniteBag es _ => r == 0 && erFreePairsAt ap F C cl es
  | .FiniteMap es d _ _ => r == 0 && erFreePairsAt ap F C cl es && erFreeAt ap F C cl 0 d
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .TupleSelect a _ => r == 0 && erFreeAt ap F C cl 0 a
  | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b | .Minus a b
  | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b | .FPRound a b
  | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b =>
    r == 0 && erFreeAt ap F C cl 0 a && erFreeAt ap F C cl 0 b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c =>
    r == 0 && erFreeAt ap F C cl 0 a && erFreeAt ap F C cl 0 b && erFreeAt ap F C cl 0 c
  | .FPFMA a b c d =>
    r == 0 && erFreeAt ap F C cl 0 a && erFreeAt ap F C cl 0 b &&
      erFreeAt ap F C cl 0 c && erFreeAt ap F C cl 0 d
termination_by e => sizeOf e
def erFreesAt (ap : Bool) (F C : Id → Bool) (cl : List (Id × Nat)) : List Expr → Bool
  | [] => true
  | e :: es => erFreeAt ap F C cl 0 e && erFreesAt ap F C cl es
termination_by es => sizeOf es
def erFreePairsAt (ap : Bool) (F C : Id → Bool) (cl : List (Id × Nat)) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es =>
    erFreeAt ap F C cl 0 a && erFreeAt ap F C cl 0 b && erFreePairsAt ap F C cl es
termination_by es => sizeOf es
end

theorem erFreesAt_mem {ap : Bool} {F C : Id → Bool} {cl : List (Id × Nat)} :
    ∀ {es : List Expr}, erFreesAt ap F C cl es = true → ∀ {e}, e ∈ es → erFreeAt ap F C cl 0 e = true
  | [], _, _, he => by cases he
  | _ :: _, h, _, ha => by
    simp only [erFreesAt, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact erFreesAt_mem h.2 ha

theorem erFreePairsAt_mem {ap : Bool} {F C : Id → Bool} {cl : List (Id × Nat)} :
    ∀ {es : List ExprPair}, erFreePairsAt ap F C cl es = true →
    ∀ {a b}, ExprPair.ExprPair a b ∈ es →
      erFreeAt ap F C cl 0 a = true ∧ erFreeAt ap F C cl 0 b = true
  | [], _, _, _, he => by cases he
  | .ExprPair _ _ :: _, h, _, _, ha => by
    simp only [erFreePairsAt, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with ha | ha
    · cases ha; exact h.1
    · exact erFreePairsAt_mem h.2 ha

theorem allZero_lookup : ∀ {cl : List (Id × Nat)}, (∀ p ∈ cl, p.2 = 0) →
    ∀ x, (cl.lookup x).getD 0 = 0
  | [], _, _ => rfl
  | (a, r) :: cl, h, x => by
    have hr : r = 0 := h (a, r) List.mem_cons_self
    simp only [List.lookup_cons]
    split
    · exact hr
    · exact allZero_lookup (fun p hp => h p (List.mem_cons_of_mem _ hp)) x

theorem clFree_of_true (ok : Id → Bool) (hok : ∀ x, ok x = true) : ∀ (bvs : List Id),
    (∀ e : Expr, clFreeE bvs ok e = true) ∧
    (∀ es : List Expr, clFreeEs bvs ok es = true) ∧
    (∀ es : List ExprPair, clFreePairs bvs ok es = true) ∧
    (∀ t : Ty, clFreeT bvs ok t = true) ∧
    (∀ ts : List Ty, clFreeTs bvs ok ts = true) ∧
    (∀ ps : List Param, clFreePs bvs ok ps = true) := by
  have hall : ∀ s : Nat,
      (∀ e : Expr, sizeOf e < s → ∀ bvs, clFreeE bvs ok e = true) ∧
      (∀ es : List Expr, sizeOf es < s → ∀ bvs, clFreeEs bvs ok es = true) ∧
      (∀ es : List ExprPair, sizeOf es < s → ∀ bvs, clFreePairs bvs ok es = true) ∧
      (∀ t : Ty, sizeOf t < s → ∀ bvs, clFreeT bvs ok t = true) ∧
      (∀ ts : List Ty, sizeOf ts < s → ∀ bvs, clFreeTs bvs ok ts = true) ∧
      (∀ ps : List Param, sizeOf ps < s → ∀ bvs, clFreePs bvs ok ps = true) := by
    intro s
    induction s with
    | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
        fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ s ih =>
      obtain ⟨ihE, ihEs, ihP, ihT, ihTs, ihPs⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e hs bvs; cases e <;> (simp [clFreeE, hok] at hs ⊢) <;>
          repeat' (first | constructor | exact ihE _ (by omega) _ | exact ihEs _ (by omega) _ |
            exact ihP _ (by omega) _ | exact ihT _ (by omega) _ | exact ihTs _ (by omega) _ |
            exact ihPs _ (by omega) _)
      · intro es hs bvs; cases es <;> (simp [clFreeEs] at hs ⊢);
          exact ⟨ihE _ (by omega) _, ihEs _ (by omega) _⟩
      · intro es hs bvs; cases es with
        | nil => simp [clFreePairs]
        | cons p es => cases p; simp [clFreePairs] at hs ⊢; exact ⟨⟨ihE _ (by omega) _, ihE _ (by omega) _⟩, ihP _ (by omega) _⟩
      · intro t hs bvs; cases t <;> (simp [clFreeT] at hs ⊢) <;>
          repeat' (first | constructor | exact ihE _ (by omega) _ | exact ihT _ (by omega) _ |
            exact ihTs _ (by omega) _ | exact ihPs _ (by omega) _)
      · intro ts hs bvs; cases ts <;> (simp [clFreeTs] at hs ⊢);
          exact ⟨ihT _ (by omega) _, ihTs _ (by omega) _⟩
      · intro ps hs bvs; cases ps with
        | nil => simp [clFreePs]
        | cons p ps => cases p; simp [clFreePs] at hs ⊢; exact ⟨ihT _ (by omega) _, ihPs _ (by omega) _⟩
  intro bvs
  exact ⟨fun e => (hall _).1 e (Nat.lt_succ_self _) bvs,
    fun es => (hall _).2.1 es (Nat.lt_succ_self _) bvs,
    fun es => (hall _).2.2.1 es (Nat.lt_succ_self _) bvs,
    fun t => (hall _).2.2.2.1 t (Nat.lt_succ_self _) bvs,
    fun ts => (hall _).2.2.2.2.1 ts (Nat.lt_succ_self _) bvs,
    fun ps => (hall _).2.2.2.2.2 ps (Nat.lt_succ_self _) bvs⟩

theorem clFree_of_nil : ∀ (bvs : List Id),
    (∀ e : Expr, clFreeE bvs (isZeroCl []) e = true) ∧
    (∀ es : List Expr, clFreeEs bvs (isZeroCl []) es = true) ∧
    (∀ es : List ExprPair, clFreePairs bvs (isZeroCl []) es = true) ∧
    (∀ t : Ty, clFreeT bvs (isZeroCl []) t = true) ∧
    (∀ ts : List Ty, clFreeTs bvs (isZeroCl []) ts = true) ∧
    (∀ ps : List Param, clFreePs bvs (isZeroCl []) ps = true) :=
  clFree_of_true (isZeroCl []) fun _ => rfl

/-- Every expression accepted by `erFree` is accepted by `erFreeAt` at `cl = []` and `r = 0`. -/
theorem erFreeAt_of_erFree {ap : Bool} {F C : Id → Bool} :
    (∀ e : Expr, erFree ap F C e = true → erFreeAt ap F C [] 0 e = true) := by
  have hall : ∀ s : Nat,
      (∀ e : Expr, sizeOf e < s → ∀ cl, (∀ p ∈ cl, p.2 = 0) →
        erFree ap F C e = true → erFreeAt ap F C cl 0 e = true) ∧
      (∀ es : List Expr, sizeOf es < s → ∀ cl, (∀ p ∈ cl, p.2 = 0) →
        erFrees ap F C es = true → erFreesAt ap F C cl es = true) ∧
      (∀ es : List ExprPair, sizeOf es < s → ∀ cl, (∀ p ∈ cl, p.2 = 0) →
        erFreePairs ap F C es = true → erFreePairsAt ap F C cl es = true) := by
    intro s
    induction s with
    | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ s ih =>
      obtain ⟨ihE, ihEs, ihP⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro e hs cl hz hf
        have hok : ∀ x, isZeroCl cl x = true := fun x => by
          simp [isZeroCl, allZero_lookup hz x]
        cases e <;> simp at hs <;>
          simp only [erFree, erFreeAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf ⊢
        case Variable x => exact allZero_lookup hz x
        case Let x a b =>
          refine .inr ⟨ihE _ (by omega) cl hz hf.1, ihE _ (by omega) ((x, 0) :: cl) ?_ hf.2⟩
          intro p hp; rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hz p hp
        case Application f es =>
          exact .inr ⟨⟨⟨trivial, hf.1.1⟩, ihE _ (by omega) cl hz hf.1.2⟩,
            ihEs _ (by omega) cl hz hf.2⟩
        case Lambda ps b =>
          exact ⟨hf, (clFree_of_true (isZeroCl cl) hok []).1 (.Lambda ps b)⟩
        case Forall ps b =>
          exact ⟨⟨⟨trivial, hf.1⟩, hf.2⟩, (clFree_of_true (isZeroCl cl) hok []).1 (.Forall ps b)⟩
        case PropAssume _ _ => cases hf
        all_goals
          try casesm* _ ∧ _
          repeat' (first
            | exact trivial
            | assumption
            | exact (clFree_of_true (isZeroCl cl) hok []).1 _
            | exact (clFree_of_true (isZeroCl cl) hok []).2.1 _
            | constructor
            | exact ihE _ (by omega) cl hz (by assumption)
            | exact ihEs _ (by omega) cl hz (by assumption)
            | exact ihP _ (by omega) cl hz (by assumption))
      · intro es hs cl hz hf
        cases es with
        | nil => simp [erFreesAt]
        | cons e es =>
          simp at hs; simp only [erFrees, erFreesAt, Bool.and_eq_true] at hf ⊢
          exact ⟨ihE _ (by omega) cl hz hf.1, ihEs _ (by omega) cl hz hf.2⟩
      · intro es hs cl hz hf
        cases es with
        | nil => simp [erFreePairsAt]
        | cons p es =>
          cases p; simp at hs; simp only [erFreePairs, erFreePairsAt, Bool.and_eq_true] at hf ⊢
          exact ⟨⟨ihE _ (by omega) cl hz hf.1.1, ihE _ (by omega) cl hz hf.1.2⟩,
            ihP _ (by omega) cl hz hf.2⟩
  exact fun e => (hall _).1 e (Nat.lt_succ_self _) [] (fun _ h => by cases h)

mutual
/-- Values related at currying rank `r`:
- at rank `0`, exact `equiv_value` (`EV`) across all types;
- at rank `r + 1`, two closures built from the same `Lambda ps b` over `ErasedAlike` type
  environments and `CloRes`-related captured variables whose body `b` satisfies `erFreeAt`
  at rank `r`. -/
inductive CloAt (ap : Bool) (F C : Id → Bool) (O : Oracle) : Nat → Value → Value → Prop where
  | ev {v w : Value} (h : EV v w) : CloAt ap F C O 0 v w
  | clo {r : Nat} {ps : List Param} {b : Expr} {cl : List (Id × Nat)}
      {ta tb : List TypeBinding} {v1 v2 : List Binding}
      (hT : ErasedAlike O ta tb)
      (hv : ∀ x, CloRes ap F C O ((cl.lookup x).getD 0) (lookup_var v1 x) (lookup_var v2 x))
      (hf : erFreeAt ap F C (cl.filter fun p => !(param_ids ps).contains p.1) r b = true) :
      CloAt ap F C O (r + 1) (.ClosureV ps b (.Env ta v1)) (.ClosureV ps b (.Env tb v2))

/-- Variable-lookup results related by `CloAt` at rank `r`: either both unbound, or both `Ok`
with `CloAt`-related values. -/
inductive CloRes (ap : Bool) (F C : Id → Bool) (O : Oracle) :
    Nat → Result Value → Result Value → Prop where
  | stuck {r : Nat} : CloRes ap F C O r .Stuck .Stuck
  | ok {r : Nat} {v w : Value} (h : CloAt ap F C O r v w) : CloRes ap F C O r (.Ok v) (.Ok w)
end

/-- Environment relation: each variable `x` is either unbound in both environments, or bound to
values related by `CloAt` at rank `(cl.lookup x).getD 0`. -/
def VarsAt (ap : Bool) (F C : Id → Bool) (O : Oracle) (cl : List (Id × Nat))
    (v1 v2 : List Binding) : Prop :=
  ∀ x, CloRes ap F C O ((cl.lookup x).getD 0) (lookup_var v1 x) (lookup_var v2 x)

theorem cloAt_zero {ap : Bool} {F C : Id → Bool} {O : Oracle} :
    CloAt ap F C O 0 = EV :=
  funext fun _ => funext fun _ => propext ⟨fun h => by cases h with | ev h => exact h, .ev⟩

theorem rl_clo0 {ap : Bool} {F C : Id → Bool} {O : Oracle} {r s : Result Value}
    (h : RL (CloAt ap F C O 0) r s) : RL EV r s := by
  rwa [cloAt_zero] at h

theorem VarsAt.lookup_rl {ap : Bool} {F C : Id → Bool} {O : Oracle}
    {cl : List (Id × Nat)} {v1 v2 : List Binding} (h : VarsAt ap F C O cl v1 v2) (x : Id) :
    RL (CloAt ap F C O ((cl.lookup x).getD 0)) (lookup_var v1 x) (lookup_var v2 x) := by
  have hx := h x
  generalize lookup_var v1 x = r1 at hx ⊢
  generalize lookup_var v2 x = r2 at hx ⊢
  cases hx with
  | stuck => exact .inr trivial
  | ok hc => exact .inr hc

theorem VarsAt.of_ev {ap : Bool} {F C : Id → Bool} {O : Oracle}
    {v1 v2 : List Binding} (h : VarsEV v1 v2) : VarsAt ap F C O [] v1 v2 := fun x => by
  have hl : RL EV (lookup_var v1 x) (lookup_var v2 x) := h.lookup x
  have h1 := lookup_not_oof v1 x
  have h2 := lookup_not_oof v2 x
  rcases hl with he | hr
  · exact absurd he h1
  · cases h1e : lookup_var v1 x with
    | Ok v =>
      rw [h1e] at hr
      cases h2e : lookup_var v2 x with
      | Ok w => rw [h2e] at hr; exact .ok (.ev hr)
      | Stuck => rw [h2e] at hr; exact False.elim hr
      | OutOfFuel => exact absurd h2e h2
    | Stuck =>
      rw [h1e] at hr
      cases h2e : lookup_var v2 x with
      | Ok w => rw [h2e] at hr; exact False.elim hr
      | Stuck => exact .stuck
      | OutOfFuel => exact absurd h2e h2
    | OutOfFuel => exact absurd h1e h1

theorem VarsAt.cons {ap : Bool} {F C : Id → Bool} {O : Oracle}
    {cl : List (Id × Nat)} {v1 v2 : List Binding} (h : VarsAt ap F C O cl v1 v2)
    (x : Id) (r : Nat) {v w : Value} (hv : CloAt ap F C O r v w) :
    VarsAt ap F C O ((x, r) :: cl) (.Binding x v :: v1) (.Binding x w :: v2) := fun y => by
  simp only [List.lookup_cons, lookup_var]
  by_cases hy : y = x
  · subst hy
    simp only [beq_self_eq_true, Option.getD_some, ↓reduceDIte]
    exact .ok hv
  · have hb : (y == x) = false := by simpa using hy
    simp only [hb, hy, ↓reduceDIte]
    exact h y

theorem VarsAt.append_binds {ap : Bool} {F C : Id → Bool} {O : Oracle}
    {cl : List (Id × Nat)} {v1 v2 : List Binding} (h : VarsAt ap F C O cl v1 v2)
    {ids : List Id} {vs ws : List Value} {bs bs' : List Binding}
    (hb1 : bind_all ids vs = .Ok bs) (hb2 : bind_all ids ws = .Ok bs') (hvw : EVs vs ws) :
    VarsAt ap F C O (cl.filter fun p => !ids.contains p.1) (append_env bs v1) (append_env bs' v2) := by
  intro x
  by_cases hx : x ∈ ids
  · rw [lookup_filter_mem ids cl x hx]
    obtain ⟨v, w, l1, l2, hve⟩ := bind_all_lookup_mem hb1 hb2 hvw x hx
    rw [lookup_var_append_env, lookup_var_append_env, l1, l2]
    exact .ok (.ev hve)
  · rw [lookup_filter_not_mem ids cl x hx]
    rw [lookup_var_append_env, lookup_var_append_env,
      bind_all_lookup_none hb1 x hx, bind_all_lookup_none hb2 x hx]
    exact h x

theorem VarsAt.capture {ap : Bool} {F C : Id → Bool} {O : Oracle}
    {cl : List (Id × Nat)} {v1 v2 : List Binding} (e : Expr)
    (h : VarsAt ap F C O cl v1 v2) :
    VarsAt ap F C O cl (sort_bindings (trim_vars e [] v1))
      (sort_bindings (trim_vars e [] v2)) := by
  intro x
  by_cases hx : occurs_free x e = true
  · rw [Inox.Canon.lookup_sort_trim hx v1, Inox.Canon.lookup_sort_trim hx v2]
    exact h x
  · have hnot : ∀ l, lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck := fun l =>
      Inox.Canon.lookup_not_mem fun v hm =>
        hx ((Inox.Canon.mem_trim e [] l x v).1 (Inox.Canon.mem_sort.mp hm)).1
    rw [hnot v1, hnot v2]
    exact .stuck

theorem VarsAt.rel_nil_of {ap : Bool} {F C : Id → Bool} {O : Oracle}
    {cl : List (Id × Nat)} {v1 v2 : List Binding} (h : VarsAt ap F C O cl v1 v2)
    {ps : List IdPair} (hd : DiagIn (isZeroCl cl) ps) : Rel [] ps v1 v2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  obtain ⟨rfl, hz⟩ := hd x y (hm _ List.mem_cons_self)
  have h0 : (cl.lookup x).getD 0 = 0 := by simpa [isZeroCl] using hz
  rw [lookup_eq]
  have hx := h x
  rw [h0] at hx
  generalize lookup_var v1 x = r1 at hx ⊢
  generalize lookup_var v2 x = r2 at hx ⊢
  cases hx with
  | stuck => trivial
  | ok hc => cases hc with | ev he => exact he

theorem cloAt_app_eq {ap : Bool} {F C : Id → Bool} {O : Oracle} {r : Nat} {g1 g2 : Value}
    (h : CloAt ap F C O (r + 1) g1 g2) :
    ∃ ps b cl ta tb v1 v2,
      g1 = .ClosureV ps b (.Env ta v1) ∧ g2 = .ClosureV ps b (.Env tb v2) ∧
      ErasedAlike O ta tb ∧ VarsAt ap F C O cl v1 v2 ∧
      erFreeAt ap F C (cl.filter fun p => !(param_ids ps).contains p.1) r b = true := by
  cases h with
  | clo hT hv hf => exact ⟨_, _, _, _, _, _, _, rfl, rfl, hT, hv, hf⟩

set_option hygiene false in
/-- The induction hypothesis of `feval_erasedAt` for a subexpression at rank `0`. -/
macro "eih_at" : term =>
  `(rl_clo0 (ih _ (by omega) 0 _ _ _ _ _ (by assumption) (by assumption) (by assumption)))

set_option hygiene false in
/-- The induction hypothesis of `feval_erasedAt` for a list of expressions at rank `0`. -/
macro "eih_at_list" : term => `(fun a ha =>
  rl_clo0 (ih a (by have := List.sizeOf_lt_of_mem ha; omega) 0 cl ta tb v1 v2 hT hv
    (erFreesAt_mem (by assumption) ha)))

set_option hygiene false in
/-- The induction hypothesis of `feval_erasedAt` for a list of pairs at rank `0`. -/
macro "eih_at_pairs" : term => `(fun a b hm =>
  And.intro
    (rl_clo0 (ih a (by have := pair_size_left hm; omega) 0 cl ta tb v1 v2 hT hv
      (erFreePairsAt_mem (by assumption) hm).1))
    (rl_clo0 (ih b (by have := pair_size_left hm; omega) 0 cl ta tb v1 v2 hT hv
      (erFreePairsAt_mem (by assumption) hm).2)))

set_option hygiene false in
/-- The start of a rank-`0` case of `feval_erasedAt`. -/
macro "ea_pre" : tactic => `(tactic| (
  simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
  try casesm* _ ∧ _
  try subst r
  rw [fevalA, fevalA]
  try simp only [cloAt_zero, env_bind, env_vars, env_types]))

set_option hygiene false in
/-- One step of a rank-`0` case of `feval_erasedAt`. -/
macro "ea_auto" : tactic => `(tactic| repeat' (first
  | exact RL.refl_ev _
  | exact Or.inr trivial
  | exact Or.inl rfl
  | exact eih_at
  | rl_step eih_at with w hw
  | (rl_step (rl_bool eih_at) with b' hb; subst hb)
  | (rl_step (rl_int eih_at) with b' hb; subst hb)
  | (rl_step (rl_rm eih_at) with b' hb; subst hb)
  | (rl_step (rl_string eih_at) with b' hb; subst hb)
  | rl_step (rl_set eih_at) with w hw
  | rl_step (rl_bag eih_at) with w hw
  | rl_step (el_list _ eih_at_list) with ws hws
  | exact el_and _ eih_at_list
  | exact el_or _ eih_at_list
  | exact Or.inr (plus_rr (by assumption) (by assumption))
  | exact Or.inr (minus_rr (by assumption) (by assumption))
  | exact Or.inr (times_rr (by assumption) (by assumption))
  | exact Or.inr (div_rr (by assumption) (by assumption))
  | exact Or.inr (rem_rr (by assumption) (by assumption))
  | exact Or.inr (mod_rr (by assumption) (by assumption))
  | exact Or.inr (neg_rr (by assumption))
  | (rl_step (Or.inr (lt_rr (by assumption) (by assumption))) with b' hb; subst hb)
  | (rl_step (Or.inr (le_rr (by assumption) (by assumption))) with b' hb; subst hb)
  | exact Or.inr (bv_binary_rr _ (by assumption) (by assumption))
  | exact Or.inr (bv_cast_rr _ (by assumption))
  | exact Or.inr (fp_rel_rr _ (by assumption) (by assumption))
  | exact Or.inr (fp_binary_rr _ _ (by assumption) (by assumption))
  | exact Or.inr (fp_class_rr _ (by assumption))
  | (rl_step (Or.inr (fp_cast_rr _ _ _ (by assumption))) with b' hb; subst hb)
  | (apply eqv_elim _ _ hw <;> clear hw
     case tuple => intros; repeat' (first | exact Or.inr trivial | split)
     case closure => intros; repeat' (first | exact Or.inr trivial | split)
     case set => intros; repeat' (first | exact Or.inr trivial | split)
     case bag => intros; repeat' (first | exact Or.inr trivial | split)
     case map => intros; repeat' (first | exact Or.inr trivial | split)
     case adt => intros; repeat' (first | exact Or.inr trivial | split)
     case prop => intros; repeat' (first | exact Or.inr trivial | split)
     intro _ _)
  | split))

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int}
  (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr) [hU : Graph.Unfolds Gr]
  {ap : Bool} {F C : Id → Bool} (hC : InvsIn F C P) (hF : CallsEV A Gr O P F n)
  (hpred : ap = true → 0 < n → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A Gr O P (n - 1) (.Env ta v1) e) (fevalA A Gr O P (n - 1) (.Env tb v2) f))
  (hprev : ∀ (m : Int), m.toNat < n.toNat → ∀ (e : Expr) (r : Nat) (cl : List (Id × Nat))
    (ta tb : List TypeBinding) (v1 v2 : List Binding),
    ErasedAlike O ta tb → VarsAt ap F C O cl v1 v2 →
    erFreeAt ap F C cl r e = true →
    RL (CloAt ap F C O r)
      (fevalA A Gr O P m (.Env ta v1) e) (fevalA A Gr O P m (.Env tb v2) e))

include hO hR hG hU hC hF hpred hprev in
set_option maxHeartbeats 8000000 in
/-- Evaluation of an `erFreeAt` expression at rank `r` yields `CloAt`-related results
(so `RL EV` when `r = 0`), supporting closures whose parameter types or bodies mention
`TypeParameter`s, nested closures capturing closures, and curried closures across all types. -/
theorem feval_erasedAt : ∀ (e : Expr) (r : Nat) (cl : List (Id × Nat))
    (ta tb : List TypeBinding) (v1 v2 : List Binding),
    ErasedAlike O ta tb → VarsAt ap F C O cl v1 v2 →
    erFreeAt ap F C cl r e = true →
    RL (CloAt ap F C O r)
      (fevalA A Gr O P n (.Env ta v1) e) (fevalA A Gr O P n (.Env tb v2) e) := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ r cl ta tb v1 v2,
      ErasedAlike O ta tb → VarsAt ap F C O cl v1 v2 →
      erFreeAt ap F C cl r e = true →
      RL (CloAt ap F C O r)
        (fevalA A Gr O P n (.Env ta v1) e) (fevalA A Gr O P n (.Env tb v2) e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs r cl ta tb v1 v2 hT hv hf
    cases e <;> (simp at hs)
    case Variable x =>
      simp only [erFreeAt, beq_iff_eq] at hf
      rw [fevalA, fevalA]
      rw [← hf]
      exact hv.lookup_rl x
    case Let x value body =>
      simp only [erFreeAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
      rw [fevalA, fevalA]
      rcases hf with ⟨⟨_, hval⟩, hbody⟩ | ⟨hval, hbody⟩
      · rl_step (ih value (by omega) (cloRank cl value) cl ta tb v1 v2 hT hv hval) with w hw
        exact ih body (by omega) r ((x, cloRank cl value) :: cl) ta tb _ _ hT
          (hv.cons x (cloRank cl value) hw) hbody
      · rl_step (ih value (by omega) 0 cl ta tb v1 v2 hT hv hval) with w hw
        exact ih body (by omega) r ((x, 0) :: cl) ta tb _ _ hT
          (hv.cons x 0 hw) hbody
    case IfExpr cond t e =>
      simp only [erFreeAt, Bool.and_eq_true] at hf
      rw [fevalA, fevalA]
      rl_step (rl_bool (rl_clo0 (ih cond (by omega) 0 cl ta tb v1 v2 hT hv hf.1.1))) with b' hb
      subst hb
      split
      · exact ih t (by omega) r cl ta tb v1 v2 hT hv hf.1.2
      · exact ih e (by omega) r cl ta tb v1 v2 hT hv hf.2
    case Assume pred body =>
      simp only [erFreeAt, Bool.and_eq_true] at hf
      rw [fevalA, fevalA]
      rl_step (rl_bool (rl_clo0 (ih pred (by omega) 0 cl ta tb v1 v2 hT hv hf.1))) with b' hb
      subst hb
      split
      · exact ih body (by omega) r cl ta tb v1 v2 hT hv hf.2
      · exact Or.inr trivial
    case Application callee args =>
      simp only [erFreeAt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
      rw [fevalA, fevalA]
      rcases hf with ⟨⟨_, hcal⟩, hargs⟩ | ⟨⟨⟨hr, hapt⟩, hcal⟩, hargs⟩
      · rl_step' (ih callee (by omega) (r + 1) cl ta tb v1 v2 hT hv hcal) with g1 g2 hfg
        rl_step' (el_list args (fun a ha =>
          rl_clo0 (ih a (by have := List.sizeOf_lt_of_mem ha; omega) 0 cl ta tb v1 v2 hT hv
            (erFreesAt_mem hargs ha)))) with vs ws hws
        obtain ⟨ps', b', cl', ta', tb', v1', v2', rfl, rfl, hT', hv', hf'⟩ := cloAt_app_eq hfg
        unfold fapplyA
        rw [hU.app, hU.app]
        by_cases hmn : n ≤ 0
        · simp only [hmn, dite_true]; exact Or.inl rfl
        · simp only [hmn, dite_false]
          have hvl := values_length hws
          rcases bind_cases (param_ids ps') vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
            rcases bind_cases (param_ids ps') ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
          · rw [hb, hb']
            exact hprev (n - 1) (by omega) b' r _ ta' tb' _ _ hT'
              (hv'.append_binds hb hb' hws) hf'
          · omega
          · omega
          · rw [hb, hb']; exact Or.inr trivial
      · subst hr
        rw [cloAt_zero]
        rl_step' (rl_clo0 (ih callee (by omega) 0 cl ta tb v1 v2 hT hv hcal)) with g1 g2 hfg
        rl_step' (el_list args (fun a ha =>
          rl_clo0 (ih a (by have := List.sizeOf_lt_of_mem ha; omega) 0 cl ta tb v1 v2 hT hv
            (erFreesAt_mem hargs ha)))) with vs ws hws
        exact fapply_rl (hpred hapt) hG hfg hws
    case Lambda ps b =>
      rw [fevalA, fevalA]
      cases r with
      | zero =>
        simp only [erFreeAt, Bool.and_eq_true] at hf
        rw [cloAt_zero]
        obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
          (e := .Lambda ps b) (by simpa [tpFreeE] using hf.1) hf.2
        rw [Gr.clo_unfolds, Gr.clo_unfolds]
        exact Or.inr (closure_ev ⟨xs, by unfold pair_expr at hx; exact hx, hv.rel_nil_of hd⟩)
      | succ k =>
        simp only [erFreeAt] at hf
        simp only [capture]
        rw [Gr.clo_unfolds, Gr.clo_unfolds]
        exact Or.inr (CloAt.clo hT (hv.capture (.Lambda ps b)) hf)
    case Forall ps b =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨hr, htp1⟩, htp2⟩, hcf⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .Forall ps b) (by simpa [tpFreeE] using And.intro htp1 htp2) hcf
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case PropAnd es =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨hr, htp⟩, hcf⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .PropAnd es) (by simpa [tpFreeE] using htp) (by simpa [clFreeE] using hcf)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case PropOr es =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨hr, htp⟩, hcf⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .PropOr es) (by simpa [tpFreeE] using htp) (by simpa [clFreeE] using hcf)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case PropImplies a b =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨⟨hr, hta⟩, htb⟩, hca⟩, hcb⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .PropImplies a b) (by simpa [tpFreeE] using And.intro hta htb)
        (by simpa [clFreeE] using And.intro hca hcb)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case PropNot a =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨hr, hta⟩, hca⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .PropNot a) (by simpa [tpFreeE] using hta) (by simpa [clFreeE] using hca)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case PropEquals a b =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨⟨hr, hta⟩, htb⟩, hca⟩, hcb⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .PropEquals a b) (by simpa [tpFreeE] using And.intro hta htb)
        (by simpa [clFreeE] using And.intro hca hcb)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case PropIf a b c =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨⟨⟨⟨hr, hta⟩, htb⟩, htc⟩, hca⟩, hcb⟩, hcc⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .PropIf a b c) (by simpa [tpFreeE] using And.intro (And.intro hta htb) htc)
        (by simpa [clFreeE] using And.intro (And.intro hca hcb) hcc)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case PropAssume _ _ => simp [erFreeAt] at hf
    case ExtEquals a b =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨⟨hr, hta⟩, htb⟩, hca⟩, hcb⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .ExtEquals a b) (by simpa [tpFreeE] using And.intro hta htb)
        (by simpa [clFreeE] using And.intro hca hcb)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case ExtElementOfSet a b =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨⟨hr, hta⟩, htb⟩, hca⟩, hcb⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .ExtElementOfSet a b) (by simpa [tpFreeE] using And.intro hta htb)
        (by simpa [clFreeE] using And.intro hca hcb)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case ExtSubsetOf a b =>
      simp only [erFreeAt, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨⟨hr, hta⟩, htb⟩, hca⟩, hcb⟩ := hf
      subst hr
      rw [fevalA, fevalA, cloAt_zero]
      obtain ⟨xs, hx, hd⟩ := tpFree_refl_in_expr (ta := ta) (tb := tb) (ok := isZeroCl cl)
        (e := .ExtSubsetOf a b) (by simpa [tpFreeE] using And.intro hta htb)
        (by simpa [clFreeE] using And.intro hca hcb)
      exact Or.inr (prop_ev ⟨xs, hx, hv.rel_nil_of hd⟩)
    case UninterpretedCall g tps args =>
      simp only [erFreeAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨hr, hap⟩, hf⟩ := hf
      subst hr
      rw [fevalA, fevalA]
      simp only [cloAt_zero, env_types]
      by_cases hapt : ap = true
      · rl_step' (el_list _ (fun a ha =>
          rl_clo0 (ih a (by have := List.sizeOf_lt_of_mem ha; omega) 0 cl ta tb v1 v2 hT hv
            (erFreesAt_mem hf ha)))) with vs ws hws
        simp only [hT.resolve_all hO tps]
        split
        · exact Or.inl rfl
        split
        · rename_i hgu
          exact hG.unint _ _ _ hgu _ _ hws
        · cases P with
          | Program fs cs ss is eq _ =>
            dsimp only
            split
            · rename_i i _
              cases i with
              | Interpretation nm us params _ _ body =>
                dsimp only
                have hvl := values_length hws
                rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
                  rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
                · rw [hb, hb']
                  obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.self []) Diag.nil body
                  exact hpred hapt (by omega) body body [] _ _ _ _
                    ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hws)⟩
                · omega
                · omega
                · rw [hb, hb']; exact Or.inr trivial
            · exact Or.inr trivial
            · exact Or.inr trivial
      · have hnil : args = [] := by simpa [hapt] using hap
        subst hnil
        simp only [feval_listA, hT.resolve_all hO tps]
        exact RL.refl_ev _
    case FunctionInvocation g tps args =>
      ea_pre
      rl_step (el_list _ eih_at_list) with ws hws
      exact hF g (by assumption) tps tps ta tb (hT.resolve_all hO tps) _ _ hws
    case ADT c tps args =>
      ea_pre
      rl_step (el_list _ eih_at_list) with ws hws
      exact fconstruct_erased (by assumption) tps v1 v2 hws hC hF hO hT
    case IsConstructor a c =>
      ea_pre
      rl_step eih_at with w hw
      apply eqv_elim _ _ hw <;> intros <;> exact RL.refl_ev _
    case ADTSelector a sel =>
      ea_pre
      rl_step' eih_at with v w hw
      split
      · next g hsg =>
        exact hG.sel _ g hsg v w hw
      next hsg =>
      apply eqv_elim _ _ hw
      case adt =>
        intro c tps vs ws hvs
        cases P with
        | Program fs cs ss is eq _ =>
          dsimp only
          split
          · rename_i k _
            cases k
            exact Or.inr (select_field_rr _ _ _ _ hvs)
          · exact Or.inr trivial
          · exact Or.inr trivial
      all_goals (intros; exact RL.refl_ev _)
    case Equals a b =>
      ea_pre
      rl_step eih_at with a' ha
      rl_step eih_at with b' hb
      rw [value_eq_eq hR ha hb]
      exact RL.refl_ev _
    case Tuple es =>
      ea_pre
      rl_step (el_list _ eih_at_list) with ws hws
      exact Or.inr (ev_tuple hws)
    case TupleSelect t i =>
      ea_pre
      rl_step eih_at with w hw
      apply eqv_elim _ _ hw
      case tuple => intro vs ws hvs; exact Or.inr (nth_rr _ _ _ hvs)
      all_goals (intros; exact RL.refl_ev _)
    case FiniteSet es base =>
      ea_pre
      rl_step (el_list _ eih_at_list) with ws hws
      rl_step (Or.inr (set_insert_all_rr hR _ _ _ _ (show EVs [] [] from values_nil) hws))
        with zs hz
      exact Or.inr (ev_set' (hT.resolve hO base) hz)
    case SetAdd a b =>
      ea_pre
      rl_step (rl_set eih_at) with s' hs'
      rl_step eih_at with w hw
      rl_step (Or.inr (set_insert_rr hR (set_elems_ev hs') hw)) with zs hz
      exact Or.inr (set_with_ev hs' hz)
    case ElementOfSet a b =>
      ea_pre
      rl_step eih_at with w hw
      rl_step (rl_set eih_at) with s' hs'
      rw [set_contains_eq hR (set_elems_ev hs') hw]
      exact RL.refl_ev _
    case SubsetOf a b =>
      ea_pre
      rl_step (rl_set eih_at) with s1 h1
      rl_step (rl_set eih_at) with s2 h2
      rw [subset_eq hR (set_elems_ev h1) (set_elems_ev h2)]
      exact RL.refl_ev _
    case SetIntersection a b =>
      ea_pre
      rl_step (rl_set eih_at) with s1 h1
      rl_step (rl_set eih_at) with s2 h2
      rl_step (Or.inr (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1))) with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case SetDifference a b =>
      ea_pre
      rl_step (rl_set eih_at) with s1 h1
      rl_step (rl_set eih_at) with s2 h2
      rl_step (Or.inr (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1))) with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case SetUnion a b =>
      ea_pre
      rl_step (rl_set eih_at) with s1 h1
      rl_step (rl_set eih_at) with s2 h2
      rl_step (Or.inr (set_insert_all_rr hR _ _ _ _ (set_elems_ev h1) (set_elems_ev h2)))
        with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case FiniteBag es base =>
      ea_pre
      rl_step (el_bag_entries hR _ _ _ eih_at_pairs
        (show EB [] [] from bag_nil)) with zs hz
      exact Or.inr (ev_bag' (hT.resolve hO base) hz)
    case BagAdd a b =>
      ea_pre
      rl_step (rl_bag eih_at) with s' hs'
      rl_step eih_at with w hw
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      split
      rotate_left
      · exact Or.inr trivial
      · exact Or.inr trivial
      rl_step (Or.inr (bag_set_rr hR _ (bag_entries_eb hs') hw)) with zs hz
      exact Or.inr (bag_with_ev hs' hz)
    case MultiplicityInBag a b =>
      ea_pre
      rl_step eih_at with w hw
      rl_step (rl_bag eih_at) with s' hs'
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      exact RL.refl_ev _
    case BagIntersection a b =>
      ea_pre
      rl_step (rl_bag eih_at) with s1 h1
      rl_step (rl_bag eih_at) with s2 h2
      rl_step (Or.inr (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _
        (show EB [] [] from bag_nil) (bag_entries_eb h1))) with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case BagDifference a b =>
      ea_pre
      rl_step (rl_bag eih_at) with s1 h1
      rl_step (rl_bag eih_at) with s2 h2
      rl_step (Or.inr (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _
        (show EB [] [] from bag_nil) (bag_entries_eb h1))) with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case BagUnion a b =>
      ea_pre
      rl_step (rl_bag eih_at) with s1 h1
      rl_step (rl_bag eih_at) with s2 h2
      rl_step (Or.inr (bag_add_all_rr hR _ _ _ _ (bag_entries_eb h1) (bag_entries_eb h2)))
        with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case FiniteMap es d kt vt =>
      ea_pre
      rl_step (el_map_entries hR _ _ _ eih_at_pairs
        (show EM [] [] from map_nil)) with zs hz
      rl_step eih_at with d' hd
      exact Or.inr (ev_map' (hT.resolve hO kt) (hT.resolve hO vt) hz hd)
    case MapApply m k =>
      ea_pre
      rl_step eih_at with m' hm
      rl_step eih_at with k' hk
      apply eqv_elim _ _ hm
      case scalar => rl_scalar_stuck
      case map => intro kt vt kt2 vt2 xs ys d e _ _ hxs hde; exact Or.inr (map_get_rr hR hxs hk hde)
      all_goals (intros; exact Or.inr trivial)
    case MapUpdated m k v =>
      ea_pre
      rl_step eih_at with m' hm
      rl_step eih_at with k' hk
      rl_step eih_at with v' hv'
      apply eqv_elim _ _ hm
      case scalar => rl_scalar_stuck
      case map =>
        intro kt vt kt2 vt2 xs ys d e hkt hvt hxs hde
        dsimp only
        rl_step (Or.inr (map_put_rr hR hxs hk hv')) with zs hz
        exact Or.inr (ev_map' hkt hvt hz hde)
      all_goals (intros; exact Or.inr trivial)
    case MapMerge mask m1 m2 =>
      ea_pre
      rl_step (rl_set eih_at) with ks' hks
      rl_step eih_at with m1' hm1
      rl_step eih_at with m2' hm2
      apply eqv_elim _ _ hm1
      case scalar => rl_scalar_stuck
      case map =>
        intro kt vt kt' vt' xs ys d e _ _ hxs hde
        apply eqv_elim _ _ hm2
        case scalar => rl_scalar_stuck
        case map =>
          intro kt2 vt2 kt2' vt2' xs2 ys2 d2 e2 hkt2 hvt2 hxs2 hde2
          dsimp only
          rl_step (Or.inr (map_without_rr hR (set_elems_ev hks) _ _ hxs2)) with rest hrest
          rl_step (Or.inr (map_take_rr hR hxs hde _ _ _ _ hrest (set_elems_ev hks))) with zs hz
          exact Or.inr (ev_map' hkt2 hvt2 hz hde2)
        all_goals (intros; exact Or.inr trivial)
      all_goals (intros; exact Or.inr trivial)
    case FPFMA rm e1 e2 e3 =>
      ea_pre
      rl_step (rl_rm eih_at) with m' hm
      subst hm
      rl_step' eih_at with a a' ha
      rl_step' eih_at with b b' hb
      rl_step' eih_at with c c' hc
      rl_scalar ha a a'
      rl_scalar hb b b'
      rl_scalar hc c c'
      exact RL.refl_ev _
    all_goals (ea_pre; ea_auto)

end

/-! ## Calls with closures -/

/-- The bodies of the functions of `F` are of `erFreeAt` at `cl = []` and rank `0`. -/
def BodiesErasedAt (ap : Bool) (F C : Id → Bool) : Program → Prop
  | .Program fs _ _ _ _ _ => ∀ f, F f = true → ∀ f' tps ps pts r body,
    lookup_fun fs f = .Ok (.FunDef f' tps ps pts r body) → erFreeAt ap F C [] 0 body = true

/-- The names among `F` of the functions of the program whose bodies are of `erFreeAt`, removing
the others until none is removed, as `erasedFuns`. -/
def erasedFunsAt (ap : Bool) (Q : Program) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, F =>
    let kept := F.filter (free F)
    if kept.length == F.length then F else erasedFunsAt ap Q n kept
where
  free (F : List Id) (f : Id) : Bool :=
    match Q with
    | .Program fs cs ss _ _ _ =>
      match lookup_fun fs f with
      | .Ok (.FunDef _ _ _ _ _ body) => erFreeAt ap F.contains (ctorIn F cs ss) [] 0 body
      | _ => true

/-- The functions of the program that `erasedFunsAt` keeps from all of them. -/
def erasedOfAt (ap : Bool) (Q : Program) : List Id :=
  match Q with
  | .Program fs _ _ _ _ _ => erasedFunsAt ap Q (fs.length + 1) (fs.map fun | .FunDef f _ _ _ _ _ => f)

theorem erasedFunsAt_ok {ap : Bool} {Q : Program} : ∀ (n : Nat) (F : List Id),
    erasedFunsAt ap Q n F = [] ∨
    ∀ f ∈ erasedFunsAt ap Q n F, erasedFunsAt.free ap Q (erasedFunsAt ap Q n F) f = true
  | 0, _ => .inl rfl
  | n + 1, F => by
    rw [erasedFunsAt]
    split
    · next hl => exact .inr (List.length_filter_eq_length_iff.1 (beq_iff_eq.1 hl))
    · exact erasedFunsAt_ok n _

theorem erasedFunsAt_free (ap : Bool) (Q : Program) (n : Nat) (F : List Id) : match Q with
    | .Program _ cs ss _ _ _ => InvsIn (erasedFunsAt ap Q n F).contains
        (ctorIn (erasedFunsAt ap Q n F) cs ss) Q ∧
      BodiesErasedAt ap (erasedFunsAt ap Q n F).contains (ctorIn (erasedFunsAt ap Q n F) cs ss) Q := by
  have hall : ∀ f ∈ erasedFunsAt ap Q n F, erasedFunsAt.free ap Q (erasedFunsAt ap Q n F) f = true :=
    (erasedFunsAt_ok n F).elim (fun h => by simp [h]) id
  generalize erasedFunsAt ap Q n F = F at hall ⊢
  cases Q with
  | Program fs cs ss is eq ft =>
  refine ⟨?_, ?_⟩
  · intro c hc c' s fs' s' tps g' eq' h1 h2
    simpa only [ctorIn, h1, h2] using hc
  · intro f hf f' tps ps pts r body h1
    have := hall f (List.contains_iff_mem.1 hf)
    simpa only [erasedFunsAt.free, h1] using this

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects)
  (hG : GraphRespects Gr) [hU : Graph.Unfolds Gr] {ap : Bool} {F C : Id → Bool}
  (hC : InvsIn F C P) (hB : BodiesErasedAt ap F C P)
  (hresp : ap = true → ∀ (m : Int) (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A Gr O P m (.Env ta v1) e) (fevalA A Gr O P m (.Env tb v2) f))
include hO hR hG hU hC hB hresp

/-- Strong-induction step giving both `CallsEV` and `feval_erasedAt` for all fuels `n` with
`n.toNat ≤ k`. -/
theorem calls_and_erasedAt_ev : ∀ (k : Nat),
    (∀ (n : Int), n.toNat ≤ k → CallsEV A Gr O P F n) ∧
    (∀ (n : Int), n.toNat ≤ k → ∀ (e : Expr) (r : Nat) (cl : List (Id × Nat))
      (ta tb : List TypeBinding) (v1 v2 : List Binding),
      ErasedAlike O ta tb → VarsAt ap F C O cl v1 v2 →
      erFreeAt ap F C cl r e = true →
      RL (CloAt ap F C O r)
        (fevalA A Gr O P n (.Env ta v1) e) (fevalA A Gr O P n (.Env tb v2) e)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    have hprev_all : ∀ (m : Int), m.toNat < k → ∀ (e : Expr) (r : Nat) (cl : List (Id × Nat))
        (ta tb : List TypeBinding) (v1 v2 : List Binding),
        ErasedAlike O ta tb → VarsAt ap F C O cl v1 v2 →
        erFreeAt ap F C cl r e = true →
        RL (CloAt ap F C O r)
          (fevalA A Gr O P m (.Env ta v1) e) (fevalA A Gr O P m (.Env tb v2) e) :=
      fun m hm => (ih m.toNat hm).2 m (Nat.le_refl _)
    have hcalls : ∀ (n : Int), n.toNat ≤ k → CallsEV A Gr O P F n := by
      intro n hn f hf ts1 ts2 t1 t2 ht vs ws hv
      unfold fcallA
      split
      · exact Or.inl rfl
      · rename_i hpos
        split
        · rename_i g hg
          exact hG.call f g hg vs ws hv
        · cases P with
          | Program fs cs ss is eq _ =>
            dsimp only
            split
            · rename_i fd hfd
              cases fd with
              | FunDef nm tparams params _ _ body =>
                dsimp only
                have hvl := values_length hv
                rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
                  rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
                · rw [hb, hb']
                  simpa [cloAt_zero] using hprev_all (n - 1) (by omega) body 0 [] _ _ bs bs'
                    (erasedAlike_bind hO tparams ts1 ts2 ht)
                    (VarsAt.of_ev (VarsEV.binds hb hb' hv))
                    (hB f hf _ _ _ _ _ _ hfd)
                · omega
                · omega
                · rw [hb, hb']; exact Or.inr trivial
            · exact Or.inr trivial
            · exact Or.inr trivial
    refine ⟨hcalls, fun n hn => ?_⟩
    exact feval_erasedAt hO hR hG hC (hcalls n hn) (fun ha _ => hresp ha (n - 1))
      (fun m hm => hprev_all m (Nat.lt_of_lt_of_le hm hn))

/-- The functions of `F`, whose bodies are of `erFreeAt`, give equivalent results to equivalent
arguments at type arguments that are the same without their refinements, or the first is out of
fuel. -/
theorem calls_ev_at (n : Int) : CallsEV A Gr O P F n :=
  (calls_and_erasedAt_ev hO hR hG hC hB hresp n.toNat).1 n (Nat.le_refl _)

end

/-- **The functions of `erasedOfAt false`**, which may build, capture, curry, and apply local
closures (including closures mentioning `TypeParameter`s), give equivalent results at their type
arguments and at their erasure, whatever the truth assignment, in the evaluator of the proofs
without a graph. -/
theorem erasedOfAt_calls {A : Asm} {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects) {f : Id}
    (hf : (erasedOfAt false P).contains f = true) : CallsErased A noGraph O P f := by
  have hF := erasedFunsAt_free false P
  cases P with
  | Program fs cs ss is eq ft =>
  have h := hF (fs.length + 1) (fs.map fun | .FunDef f _ _ _ _ _ => f)
  exact CallsEV.erased hO (fun n => calls_ev_at hO hR noGraph_respects h.1 h.2 (fun h => by cases h) n) hf

/-- The functions of `erasedOfAt true` give equivalent results at their type arguments and at their
erasure, where the graph and the assignment respect the equivalence of values. -/
theorem erasedOfAt_calls_resp {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} (hO : O.Sound)
    (hR : O.Respects) (hG : GraphRespects Gr) [Graph.Unfolds Gr] (hA : AsmRespects A A)
    (hX : ExtRespects O P) {f : Id} (hf : (erasedOfAt true P).contains f = true) :
    CallsErased A Gr O P f := by
  have hresp : ∀ (m : Int) (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
      (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
      RL EV (fevalA A Gr O P m (.Env ta v1) e) (fevalA A Gr O P m (.Env tb v2) f) :=
    fun m e f rho v1 v2 ta tb h => (feval_respects_k hR hG hA hX _ m (Nat.le_refl _) e f rho v1 v2 ta tb h).1
  have hF := erasedFunsAt_free true P
  cases P with
  | Program fs cs ss is eq ft =>
  have h := hF (fs.length + 1) (fs.map fun | .FunDef f _ _ _ _ _ => f)
  exact CallsEV.erased hO (fun n => calls_ev_at hO hR hG h.1 h.2 (fun _ => hresp) n) hf

end Inox.TypeFree
