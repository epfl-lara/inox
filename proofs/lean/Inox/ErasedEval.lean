/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEquivalent
public import Inox.ErasedAlike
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
      exact Or.inr (closure_ev ⟨xs, by unfold pair_expr at hx; exact hx, hv.rel_nil hd⟩)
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
  ⟨fun _ _ h => by simp at h, fun _ _ _ => .inl ⟨rfl, rfl⟩, fun _ _ h => by simp at h⟩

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

end Inox.TypeFree
