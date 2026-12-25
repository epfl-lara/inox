/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The conditions that a term assumes

A term that has a value has gone through the assumptions in the operands that it evaluates: their
conditions are `true`, and the term without them has the same value (`unasm_ok`). So the conditions can
be lifted out of the arguments of a predicate that is assumed to where the predicate is, and left out
of what is said under the assumption.
-/

namespace Inox.Steps

open Inox.Semantics Inox.FMono

mutual
/-- The term `e` without the assumptions that it evaluates wherever it has a value, and their
conditions. -/
def unasm : Expr → Expr × List Expr
  | .Assume c e => ((unasm e).1, c :: (unasm c).1 :: (unasm c).2 ++ (unasm e).2)
  | .Tuple es => (.Tuple (unasmL es).1, (unasmL es).2)
  | .ADT c tps es => (.ADT c tps (unasmL es).1, (unasmL es).2)
  | .FunctionInvocation f tps es => (.FunctionInvocation f tps (unasmL es).1, (unasmL es).2)
  | .UninterpretedCall f tps es => (.UninterpretedCall f tps (unasmL es).1, (unasmL es).2)
  | .Application f es => (.Application (unasm f).1 (unasmL es).1, (unasm f).2 ++ (unasmL es).2)
  | .ADTSelector a s => (.ADTSelector (unasm a).1 s, (unasm a).2)
  | .IsConstructor a c => (.IsConstructor (unasm a).1 c, (unasm a).2)
  | .TupleSelect a i => (.TupleSelect (unasm a).1 i, (unasm a).2)
  | .UMinus a => (.UMinus (unasm a).1, (unasm a).2)
  | .Not a => (.Not (unasm a).1, (unasm a).2)
  | .Plus a b => (.Plus (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .Minus a b => (.Minus (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .Times a b => (.Times (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .Division a b => (.Division (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .Remainder a b => (.Remainder (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .Modulo a b => (.Modulo (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .LessThan a b => (.LessThan (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .GreaterThan a b => (.GreaterThan (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .LessEquals a b => (.LessEquals (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .GreaterEquals a b => (.GreaterEquals (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | .Equals a b => (.Equals (unasm a).1 (unasm b).1, (unasm a).2 ++ (unasm b).2)
  | e => (e, [])

/-- `unasm` of each of the terms. -/
def unasmL : List Expr → List Expr × List Expr
  | [] => ([], [])
  | e :: es => ((unasm e).1 :: (unasmL es).1, (unasm e).2 ++ (unasmL es).2)
end

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

/-- `e'` has the value of `e`, where the conditions `cs` hold, if `e` has one. -/
def AsmOk (A : Asm) (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env) (e : Expr)
    (r : Expr × List Expr) : Prop :=
  ∀ v, fevalA A G O P n env e = .Ok v →
    fevalA A G O P n env r.1 = .Ok v ∧ ∀ c ∈ r.2, feval_boolA A G O P n env c = .Ok true

/-- `AsmOk` for lists of terms. -/
def AsmOkL (A : Asm) (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env) (es : List Expr)
    (r : List Expr × List Expr) : Prop :=
  ∀ vs, feval_listA A G O P n env es = .Ok vs →
    feval_listA A G O P n env r.1 = .Ok vs ∧ ∀ c ∈ r.2, feval_boolA A G O P n env c = .Ok true

theorem all_append {p : Expr → Prop} {xs ys : List Expr} (h1 : ∀ c ∈ xs, p c) (h2 : ∀ c ∈ ys, p c) :
    ∀ c ∈ xs ++ ys, p c := fun c hc => (List.mem_append.mp hc).elim (h1 c) (h2 c)

/-- A construct that evaluates one operand. -/
theorem AsmOk.one {a : Expr} {r : Expr × List Expr} {k : Expr → Expr} (h : AsmOk A G O P n env a r)
    (hv : ∀ x v, fevalA A G O P n env (k x) = .Ok v → ∃ w, fevalA A G O P n env x = .Ok w)
    (hc : ∀ x y, fevalA A G O P n env x = fevalA A G O P n env y →
      fevalA A G O P n env (k x) = fevalA A G O P n env (k y)) : AsmOk A G O P n env (k a) (k r.1, r.2) := by
  intro v hk
  obtain ⟨w, hw⟩ := hv _ _ hk
  obtain ⟨h1, h2⟩ := h w hw
  exact ⟨(hc _ _ (h1.trans hw.symm)).trans hk, h2⟩

/-- A construct that evaluates two operands. -/
theorem AsmOk.two {a b : Expr} {r s : Expr × List Expr} {k : Expr → Expr → Expr}
    (h : AsmOk A G O P n env a r) (h' : AsmOk A G O P n env b s)
    (hv : ∀ x y v, fevalA A G O P n env (k x y) = .Ok v →
      (∃ w, fevalA A G O P n env x = .Ok w) ∧ ∃ w, fevalA A G O P n env y = .Ok w)
    (hc : ∀ x y x' y', fevalA A G O P n env x = fevalA A G O P n env x' →
      fevalA A G O P n env y = fevalA A G O P n env y' →
      fevalA A G O P n env (k x y) = fevalA A G O P n env (k x' y')) :
    AsmOk A G O P n env (k a b) (k r.1 s.1, r.2 ++ s.2) := by
  intro v hk
  obtain ⟨⟨w, hw⟩, w', hw'⟩ := hv _ _ _ hk
  obtain ⟨h1, h2⟩ := h w hw
  obtain ⟨h3, h4⟩ := h' w' hw'
  exact ⟨(hc _ _ _ _ (h1.trans hw.symm) (h3.trans hw'.symm)).trans hk, all_append h2 h4⟩

/-- A construct that evaluates a list of operands. -/
theorem AsmOkL.list {es : List Expr} {r : List Expr × List Expr} {k : List Expr → Expr}
    (h : AsmOkL A G O P n env es r)
    (hv : ∀ x v, fevalA A G O P n env (k x) = .Ok v → ∃ w, feval_listA A G O P n env x = .Ok w)
    (hc : ∀ x y, feval_listA A G O P n env x = feval_listA A G O P n env y →
      fevalA A G O P n env (k x) = fevalA A G O P n env (k y)) : AsmOk A G O P n env (k es) (k r.1, r.2) := by
  intro v hk
  obtain ⟨w, hw⟩ := hv _ _ hk
  obtain ⟨h1, h2⟩ := h w hw
  exact ⟨(hc _ _ (h1.trans hw.symm)).trans hk, h2⟩

/-- The operands of a construct that has a value have values. -/
macro "asm_v" : tactic => `(tactic| (intros; rename_i h; simp only [fevalA, feval_boolA] at h; grind))

/-- A construct evaluates its operands only. -/
macro "asm_c" : tactic => `(tactic| (intros; simp only [fevalA, feval_boolA, *]))

mutual
/-- **The term without its assumptions has the value of the term, and their conditions are `true`.** -/
theorem unasm_ok : ∀ e : Expr, AsmOk A G O P n env e (unasm e)
  | .Assume c e => by
    intro v h
    rw [fevalA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        obtain ⟨h1, h2⟩ := unasm_ok e v h
        have hcv : fevalA A G O P n env c = .Ok (.BoolV true) := by
          unfold feval_boolA at hb
          split at hb
          · next w hw => split at hb <;> cases hb; exact hw
          · cases hb
          · cases hb
        obtain ⟨h3, h4⟩ := unasm_ok c _ hcv
        refine ⟨by simpa only [unasm] using h1, fun d hd => ?_⟩
        simp only [unasm, List.cons_append, List.mem_cons, List.mem_append] at hd
        rcases hd with rfl | rfl | hd | hd
        · exact hb
        · unfold feval_boolA; rw [h3]
        · exact h4 _ hd
        · exact h2 _ hd
      · cases h
    · cases h
    · cases h
  | .Tuple es | .ADT _ _ es | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es => by
    unfold unasm
    first
      | exact (unasmL_ok es).list (k := .Tuple) (by asm_v) (by asm_c)
      | exact (unasmL_ok es).list (k := .ADT _ _) (by asm_v) (by asm_c)
      | exact (unasmL_ok es).list (k := .FunctionInvocation _ _) (by asm_v) (by asm_c)
      | exact (unasmL_ok es).list (k := .UninterpretedCall _ _) (by asm_v) (by asm_c)
  | .Application f es => by
    intro v hk
    have hk' := hk
    rw [fevalA] at hk'
    split at hk'
    · next w hw =>
      split at hk'
      · next ws hws =>
        obtain ⟨h1, h2⟩ := unasm_ok f w hw
        obtain ⟨h3, h4⟩ := unasmL_ok es ws hws
        refine ⟨?_, by simpa only [unasm] using all_append h2 h4⟩
        simp only [unasm]
        rw [fevalA, h1, h3]
        exact hk'
      · cases hk'
      · cases hk'
    · cases hk'
    · cases hk'
  | .ADTSelector a s => by unfold unasm; exact (unasm_ok a).one (k := (.ADTSelector · s)) (by asm_v) (by asm_c)
  | .IsConstructor a s => by unfold unasm; exact (unasm_ok a).one (k := (.IsConstructor · s)) (by asm_v) (by asm_c)
  | .TupleSelect a s => by unfold unasm; exact (unasm_ok a).one (k := (.TupleSelect · s)) (by asm_v) (by asm_c)
  | .UMinus a => by unfold unasm; exact (unasm_ok a).one (k := .UMinus) (by asm_v) (by asm_c)
  | .Not a => by unfold unasm; exact (unasm_ok a).one (k := .Not) (by asm_v) (by asm_c)
  | .Plus a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .Plus) (by asm_v) (by asm_c)
  | .Minus a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .Minus) (by asm_v) (by asm_c)
  | .Times a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .Times) (by asm_v) (by asm_c)
  | .Division a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .Division) (by asm_v) (by asm_c)
  | .Remainder a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .Remainder) (by asm_v) (by asm_c)
  | .Modulo a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .Modulo) (by asm_v) (by asm_c)
  | .LessThan a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .LessThan) (by asm_v) (by asm_c)
  | .GreaterThan a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .GreaterThan) (by asm_v) (by asm_c)
  | .LessEquals a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .LessEquals) (by asm_v) (by asm_c)
  | .GreaterEquals a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .GreaterEquals) (by asm_v) (by asm_c)
  | .Equals a b => by unfold unasm; exact (unasm_ok a).two (unasm_ok b) (k := .Equals) (by asm_v) (by asm_c)
  | .Variable _ | .Let _ _ _ | .Lambda _ _ | .Forall _ _ | .Error | .IfExpr _ _ _
  | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero | .And _ | .Or _ | .Implies _ _ | .StringConcat _ _
  | .SubString _ _ _ | .StringLength _ | .BVNot _ | .BVAnd _ _ | .BVOr _ _ | .BVXor _ _
  | .BVShiftLeft _ _ | .BVAShiftRight _ _ | .BVLShiftRight _ _ | .BVNarrowingCast _ _
  | .BVWideningCast _ _ | .BVUnsignedToSigned _ | .BVSignedToUnsigned _ | .BVToInt _
  | .IntToBV _ _ _ | .FPEquals _ _ | .FPAdd _ _ _ | .FPSub _ _ _ | .FPUMinus _ | .FPFMA _ _ _ _
  | .FPMul _ _ _ | .FPDiv _ _ _ | .FPAbs _ | .FPMax _ _ | .FPMin _ _ | .FPRound _ _ | .Sqrt _ _
  | .FPCast _ _ _ _ | .FPFromBinary _ _ _ | .FPToBV _ _ _ _ | .FPToReal _ | .FPLessThan _ _
  | .FPGreaterThan _ _ | .FPLessEquals _ _ | .FPGreaterEquals _ _ | .FPIsZero _ | .FPIsInfinite _
  | .FPIsNaN _ | .FPIsNegative _ | .FPIsPositive _ | .FPIsNormal _ | .FPIsSubnormal _
  | .FiniteSet _ _ | .SetAdd _ _ | .ElementOfSet _ _ | .SubsetOf _ _ | .SetIntersection _ _
  | .SetUnion _ _ | .SetDifference _ _ | .FiniteBag _ _ | .BagAdd _ _ | .MultiplicityInBag _ _
  | .BagIntersection _ _ | .BagUnion _ _ | .BagDifference _ _ | .FiniteMap _ _ _ _
  | .MapApply _ _ | .MapUpdated _ _ _ | .MapMerge _ _ _ | .PropAnd _ | .PropOr _
  | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _ | .PropAssume _ _
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ =>
    fun v h => ⟨by simpa only [unasm] using h, fun _ h => by simp [unasm] at h⟩

theorem unasmL_ok : ∀ es : List Expr, AsmOkL A G O P n env es (unasmL es)
  | [] => fun _ h => ⟨by simpa only [unasmL] using h, fun _ h => by simp [unasmL] at h⟩
  | e :: es => by
    intro vs h
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        obtain ⟨h1, h2⟩ := unasm_ok e v hv
        obtain ⟨h3, h4⟩ := unasmL_ok es ws hws
        refine ⟨?_, by simpa only [unasmL] using all_append h2 h4⟩
        simp only [unasmL]
        rw [feval_listA, h1, h3]
        exact h
      · cases h
      · cases h
    · cases h
    · cases h
end

end

end Inox.Steps
