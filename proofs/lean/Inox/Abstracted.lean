/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Halts
public import Inox.Lowered.StuckValues
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Operations on named operands

An expression reads its operands only through their values. `absE M n e` is the expression `e` where
each subexpression that the list `M` has is a variable, and `absE_eval` says that it evaluates as
`e` does where those variables have the values of the subexpressions, whatever the environment of
`e`. What remains is a tree of operations on variables and literals (`rebuild`), without calls, so
that it doesn't run out of fuel (`Inox.Halts.haltB`) and gets stuck only where what it is lowered
to does (`Inox.Lowered.lowers_stuckV`).
-/

namespace Inox.Halts
open Inox.Semantics
open Inox.Lowered (LK)

/-- The expressions without operands that capture their environment or read it. -/
def readsEnv : Expr → Bool
  | .Variable _ | .Lambda _ _ | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _
  | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _
  | .ExtSubsetOf _ _ => true
  | _ => false

/-- The pairs of a list of expressions. -/
def mkPairs : List Expr → List ExprPair
  | k :: c :: rest => .ExprPair k c :: mkPairs rest
  | _ => []

/-- The operation of `e` on other operands. -/
def rebuild : Expr → List Expr → Expr
  | .ADT c θ _, es => .ADT c θ es
  | .Tuple _, es => .Tuple es
  | .FiniteSet _ T, es => .FiniteSet es T
  | .FiniteBag _ T, es => .FiniteBag (mkPairs es) T
  | .FiniteMap _ _ K V, d :: es => .FiniteMap (mkPairs es) d K V
  | .IsConstructor _ c, [a] => .IsConstructor a c
  | .ADTSelector _ f, [a] => .ADTSelector a f
  | .Not _, [a] => .Not a
  | .StringLength _, [a] => .StringLength a
  | .UMinus _, [a] => .UMinus a
  | .BVNot _, [a] => .BVNot a
  | .BVNarrowingCast _ w, [a] => .BVNarrowingCast a w
  | .BVWideningCast _ w, [a] => .BVWideningCast a w
  | .BVUnsignedToSigned _, [a] => .BVUnsignedToSigned a
  | .BVSignedToUnsigned _, [a] => .BVSignedToUnsigned a
  | .BVToInt _, [a] => .BVToInt a
  | .IntToBV w s _, [a] => .IntToBV w s a
  | .FPUMinus _, [a] => .FPUMinus a
  | .FPAbs _, [a] => .FPAbs a
  | .FPFromBinary e s _, [a] => .FPFromBinary e s a
  | .FPToReal _, [a] => .FPToReal a
  | .FPIsZero _, [a] => .FPIsZero a
  | .FPIsInfinite _, [a] => .FPIsInfinite a
  | .FPIsNaN _, [a] => .FPIsNaN a
  | .FPIsNegative _, [a] => .FPIsNegative a
  | .FPIsPositive _, [a] => .FPIsPositive a
  | .FPIsNormal _, [a] => .FPIsNormal a
  | .FPIsSubnormal _, [a] => .FPIsSubnormal a
  | .TupleSelect _ i, [a] => .TupleSelect a i
  | .Equals _ _, [a, b] => .Equals a b
  | .StringConcat _ _, [a, b] => .StringConcat a b
  | .Plus _ _, [a, b] => .Plus a b
  | .Minus _ _, [a, b] => .Minus a b
  | .Times _ _, [a, b] => .Times a b
  | .Division _ _, [a, b] => .Division a b
  | .Remainder _ _, [a, b] => .Remainder a b
  | .Modulo _ _, [a, b] => .Modulo a b
  | .LessThan _ _, [a, b] => .LessThan a b
  | .GreaterThan _ _, [a, b] => .GreaterThan a b
  | .LessEquals _ _, [a, b] => .LessEquals a b
  | .GreaterEquals _ _, [a, b] => .GreaterEquals a b
  | .BVAnd _ _, [a, b] => .BVAnd a b
  | .BVOr _ _, [a, b] => .BVOr a b
  | .BVXor _ _, [a, b] => .BVXor a b
  | .BVShiftLeft _ _, [a, b] => .BVShiftLeft a b
  | .BVAShiftRight _ _, [a, b] => .BVAShiftRight a b
  | .BVLShiftRight _ _, [a, b] => .BVLShiftRight a b
  | .FPEquals _ _, [a, b] => .FPEquals a b
  | .FPMax _ _, [a, b] => .FPMax a b
  | .FPMin _ _, [a, b] => .FPMin a b
  | .FPRound _ _, [a, b] => .FPRound a b
  | .Sqrt _ _, [a, b] => .Sqrt a b
  | .FPCast e s _ _, [a, b] => .FPCast e s a b
  | .FPToBV w s _ _, [a, b] => .FPToBV w s a b
  | .FPLessThan _ _, [a, b] => .FPLessThan a b
  | .FPGreaterThan _ _, [a, b] => .FPGreaterThan a b
  | .FPLessEquals _ _, [a, b] => .FPLessEquals a b
  | .FPGreaterEquals _ _, [a, b] => .FPGreaterEquals a b
  | .SetAdd _ _, [a, b] => .SetAdd a b
  | .ElementOfSet _ _, [a, b] => .ElementOfSet a b
  | .SubsetOf _ _, [a, b] => .SubsetOf a b
  | .SetIntersection _ _, [a, b] => .SetIntersection a b
  | .SetUnion _ _, [a, b] => .SetUnion a b
  | .SetDifference _ _, [a, b] => .SetDifference a b
  | .BagAdd _ _, [a, b] => .BagAdd a b
  | .MultiplicityInBag _ _, [a, b] => .MultiplicityInBag a b
  | .BagIntersection _ _, [a, b] => .BagIntersection a b
  | .BagUnion _ _, [a, b] => .BagUnion a b
  | .BagDifference _ _, [a, b] => .BagDifference a b
  | .MapApply _ _, [a, b] => .MapApply a b
  | .SubString _ _ _, [a, b, c] => .SubString a b c
  | .FPAdd _ _ _, [a, b, c] => .FPAdd a b c
  | .FPSub _ _ _, [a, b, c] => .FPSub a b c
  | .FPMul _ _ _, [a, b, c] => .FPMul a b c
  | .FPDiv _ _ _, [a, b, c] => .FPDiv a b c
  | .MapUpdated _ _ _, [a, b, c] => .MapUpdated a b c
  | .MapMerge _ _ _, [a, b, c] => .MapMerge a b c
  | .FPFMA _ _ _ _, [a, b, c, d] => .FPFMA a b c d
  | e, _ => e

section Rebuild
variable {A A' : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env env' : Env}

/-- Two expressions evaluate alike, each in its environment and with its assignment. -/
abbrev Alike (A A' : Asm) (G : Graph) (O : Oracle) (P : Program) (n : Int) (env env' : Env)
    (a b : Expr) : Prop := fevalA A G O P n env a = fevalA A' G O P n env' b

theorem alike1 {R : Expr → Expr → Prop} {a : Expr} {es' : List Expr} (h : List.Forall₂ R [a] es') :
    ∃ b, es' = [b] ∧ R a b := by
  cases h; next h H => cases H; exact ⟨_, rfl, h⟩

theorem alike2 {R : Expr → Expr → Prop} {a1 a2 : Expr} {es' : List Expr}
    (h : List.Forall₂ R [a1, a2] es') : ∃ b1 b2, es' = [b1, b2] ∧ R a1 b1 ∧ R a2 b2 := by
  cases h; next h H => obtain ⟨_, rfl, h2⟩ := alike1 H; exact ⟨_, _, rfl, h, h2⟩

theorem alike3 {R : Expr → Expr → Prop} {a1 a2 a3 : Expr} {es' : List Expr}
    (h : List.Forall₂ R [a1, a2, a3] es') :
    ∃ b1 b2 b3, es' = [b1, b2, b3] ∧ R a1 b1 ∧ R a2 b2 ∧ R a3 b3 := by
  cases h; next h H => obtain ⟨_, _, rfl, h2⟩ := alike2 H; exact ⟨_, _, _, rfl, h, h2⟩

theorem alike4 {R : Expr → Expr → Prop} {a1 a2 a3 a4 : Expr} {es' : List Expr}
    (h : List.Forall₂ R [a1, a2, a3, a4] es') :
    ∃ b1 b2 b3 b4, es' = [b1, b2, b3, b4] ∧ R a1 b1 ∧ R a2 b2 ∧ R a3 b3 ∧ R a4 b4 := by
  cases h; next h H => obtain ⟨_, _, _, rfl, h2⟩ := alike3 H; exact ⟨_, _, _, _, rfl, h, h2⟩

theorem list_alike : ∀ {es es' : List Expr}, List.Forall₂ (Alike A A' G O P n env env') es es' →
    feval_listA A G O P n env es = feval_listA A' G O P n env' es'
  | _, _, .nil => by rw [feval_listA, feval_listA]
  | _, _, .cons h hr => by rw [feval_listA, feval_listA, h, list_alike hr]

theorem bag_entries_alike : ∀ {es : List ExprPair} {es' : List Expr} (acc : List BagEntry),
    List.Forall₂ (Alike A A' G O P n env env') (pairKids es) es' →
    feval_bag_entriesA A G O P n env acc es = feval_bag_entriesA A' G O P n env' acc (mkPairs es')
  | [], _, acc, h => by cases h; rw [show mkPairs [] = [] from by simp [mkPairs], feval_bag_entriesA, feval_bag_entriesA]
  | .ExprPair k c :: rest, _, acc, h => by
    cases h with
    | cons h1 h =>
      cases h with
      | cons h2 h =>
        rw [mkPairs, feval_bag_entriesA, feval_bag_entriesA, h1, feval_intA, h2, feval_intA]
        simp only [bag_entries_alike _ h]

theorem map_entries_alike : ∀ {es : List ExprPair} {es' : List Expr} (acc : List MapEntry),
    List.Forall₂ (Alike A A' G O P n env env') (pairKids es) es' →
    feval_map_entriesA A G O P n env acc es = feval_map_entriesA A' G O P n env' acc (mkPairs es')
  | [], _, acc, h => by cases h; rw [show mkPairs [] = [] from by simp [mkPairs], feval_map_entriesA, feval_map_entriesA]
  | .ExprPair k c :: rest, _, acc, h => by
    cases h with
    | cons h1 h =>
      cases h with
      | cons h2 h =>
        rw [mkPairs, feval_map_entriesA, feval_map_entriesA, h1, h2]
        simp only [map_entries_alike _ h]

/-- The constructor `c` without an invariant builds the same value in environments of the same
types. -/
theorem fconstruct_alike {c : Id} (h : NoInv P c) (ht : env_types env = env_types env')
    (θ : List Ty) (vs : List Value) :
    fconstructA A G O P n env c θ vs = fconstructA A' G O P n env' c θ vs := by
  cases P with
  | Program fns cs ss is eqm ft =>
    rw [fconstructA, fconstructA, ht]
    dsimp only
    cases hc : lookup_ctor cs c with
    | Stuck => rfl
    | OutOfFuel => rfl
    | Ok k =>
      obtain ⟨c0, s, fs⟩ := k
      dsimp only
      cases hs : lookup_sort ss s with
      | Stuck => rfl
      | OutOfFuel => rfl
      | Ok srt =>
        obtain ⟨s0, tps', inv, eq⟩ := srt
        cases h _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hc hs
        rfl

set_option maxHeartbeats 2000000 in
/-- An operation evaluates as it does on operands that evaluate alike. -/
theorem rebuild_alike {e : Expr} {es es' : List Expr} (hs : operands e = some es)
    (hr : readsEnv e = false) (hinv : ∀ c θ args, e = .ADT c θ args → NoInv P c)
    (ht : env_types env = env_types env')
    (H : List.Forall₂ (Alike A A' G O P n env env') es es') :
    Alike A A' G O P n env env' e (rebuild e es') := by
  cases e <;> simp only [operands, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
    simp only [readsEnv, reduceCtorEq] at hr <;> unfold Alike
  case ADT c θ es =>
    rw [rebuild, fevalA, fevalA, list_alike H]
    split <;> first | exact fconstruct_alike (hinv _ _ _ rfl) ht _ _ | rfl
  case Tuple es => rw [rebuild, fevalA, fevalA, list_alike H]
  case FiniteSet es T => rw [rebuild, fevalA, fevalA, list_alike H, ht]
  case FiniteBag es T => rw [rebuild, fevalA, fevalA, bag_entries_alike _ H, ht]
  case FiniteMap es d K V =>
    cases H with
    | cons h H => rw [rebuild, fevalA, fevalA, map_entries_alike _ H, h, ht]
  all_goals first
    | (cases H; rw [rebuild, fevalA, fevalA] <;> simp; done)
    | (obtain ⟨_, rfl, h1⟩ := alike1 H
       rw [rebuild, fevalA, fevalA]
       simp only [feval_boolA, feval_intA, feval_stringA, h1])
    | (obtain ⟨_, _, rfl, h1, h2⟩ := alike2 H
       rw [rebuild, fevalA, fevalA]
       simp only [feval_stringA, feval_rmA, feval_setA, feval_bagA, h1, h2])
    | (obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := alike3 H
       rw [rebuild, fevalA, fevalA]
       simp only [feval_stringA, feval_intA, feval_rmA, feval_setA, h1, h2, h3])
    | (obtain ⟨_, _, _, _, rfl, h1, h2, h3, h4⟩ := alike4 H
       rw [rebuild, fevalA, fevalA]
       simp only [feval_rmA, h1, h2, h3, h4])

end Rebuild

/-! ## The abstraction -/

/-- The variable that stands for the subexpression at the place `i`. -/
def slot (i : Nat) : Id := String.ofList (List.replicate i 'x')

theorem slot_inj {i j : Nat} (h : slot i = slot j) : i = j := by
  have := congrArg String.toList h
  simpa [slot] using congrArg List.length this

/-- The subexpressions that variables stand for, each with what it is lowered to and its kind. -/
abbrev Slots := List (Expr × Expr × LK)

/-- The variable that stands for `e`, for the subexpressions of the list from the place `i` on. -/
def slotOf : Nat → Slots → Expr → Option Id
  | _, [], _ => none
  | i, p :: M, e => if Inox.exprBeq p.1 e then some (slot i) else slotOf (i + 1) M e

/-- The context of the variables of the list, from the place `i` on. -/
def slotCtx : Nat → Slots → Id → Option (Expr × LK)
  | _, [], _ => none
  | i, p :: M, x => if x = slot i then some p.2 else slotCtx (i + 1) M x

/-- The values of the variables of the list, from the place `i` on. -/
def slotVals : Nat → List Value → List Binding
  | _, [] => []
  | i, v :: vs => .Binding (slot i) v :: slotVals (i + 1) vs

theorem slotOf_ge : ∀ {M : Slots} {i : Nat} {e : Expr} {x : Id}, slotOf i M e = some x →
    ∃ j, i ≤ j ∧ x = slot j
  | [], _, _, _, h => by cases h
  | _ :: M, i, e, x, h => by
    rw [slotOf] at h
    split at h
    · cases h; exact ⟨i, Nat.le_refl _, rfl⟩
    · obtain ⟨j, hj, hx⟩ := slotOf_ge h; exact ⟨j, by omega, hx⟩

theorem slotOf_val {Q : Expr → Value → Prop} : ∀ {M : Slots} {vs : List Value} {i : Nat} {e : Expr}
    {x : Id}, List.Forall₂ (fun p v => Q p.1 v) M vs → slotOf i M e = some x →
    ∃ v, lookup_var (slotVals i vs) x = .Ok v ∧ Q e v
  | [], _, _, _, _, _, h => by cases h
  | p :: M, _, i, e, x, .cons (b := v) (l₂ := vs) hv H, h => by
    rw [slotOf] at h
    split at h
    · next he =>
      cases h
      cases Inox.exprBeq_eq _ _ he
      exact ⟨v, by simp [slotVals, lookup_var], hv⟩
    · obtain ⟨j, hj, hx⟩ := slotOf_ge h
      obtain ⟨w, hw, hq⟩ := slotOf_val H h
      refine ⟨w, ?_, hq⟩
      have hne : ¬ x = slot i := fun he => by
        have := slot_inj (hx.symm.trans he); omega
      simpa [slotVals, lookup_var, hne] using hw

theorem slotCtx_val {Q : Expr × LK → Value → Prop} : ∀ {M : Slots} {vs : List Value} {i : Nat}
    {x : Id} {y : Expr × LK}, List.Forall₂ (fun p v => Q p.2 v) M vs → slotCtx i M x = some y →
    ∃ v, lookup_var (slotVals i vs) x = .Ok v ∧ Q y v
  | [], _, _, _, _, _, h => by cases h
  | p :: M, _, i, x, y, .cons (b := v) (l₂ := vs) hv H, h => by
    rw [slotCtx] at h
    split at h
    · next he => cases h; subst he; exact ⟨v, by simp [slotVals, lookup_var], hv⟩
    · next hne =>
      obtain ⟨w, hw, hq⟩ := slotCtx_val H h
      exact ⟨w, by simpa [slotVals, lookup_var, hne] using hw, hq⟩

/-- Where `e` is a constructor, its sort has no invariant. -/
def ctorNoInvB (P : Program) : Expr → Bool
  | .ADT c _ _ => noInvB P c
  | _ => true

/-- The expression `e` where each subexpression of the list is its variable, in at most the depth
`n`: none where something else than operations and literals remains, or a constructor of a sort with
an invariant. -/
def absE (P : Program) (M : Slots) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match slotOf 0 M e with
    | some x => some (.Variable x)
    | none => match operands e with
      | some es =>
        if readsEnv e || !ctorNoInvB P e then none
        else (es.mapM (absE P M n)).map (rebuild e)
      | none => none

theorem mapM_forall₂ {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → List.Forall₂ (fun a b => f a = some b) xs ys
  | [], ys, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    exact .cons hy (mapM_forall₂ hzs)

/-- The abstraction evaluates as the expression does, where the variables have the values of the
subexpressions that they stand for. -/
theorem absE_alike {A A' : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {M : Slots} {vs : List Value}
    (hM : List.Forall₂ (fun p v => fevalA A G O P n env p.1 = .Ok v) M vs) :
    ∀ (m : Nat) {e e1 : Expr}, absE P M m e = some e1 →
      Alike A A' G O P n env (.Env (env_types env) (slotVals 0 vs)) e e1
  | 0, _, _, h => by cases h
  | m + 1, e, e1, h => by
    unfold absE at h
    split at h
    · next x hx =>
      cases h
      obtain ⟨v, hl, hv⟩ := slotOf_val (Q := fun a v => fevalA A G O P n env a = .Ok v) hM hx
      show fevalA A G O P n env e = fevalA A' G O P n _ (.Variable x)
      rw [hv, fevalA]; exact hl.symm
    · split at h
      swap
      · cases h
      next es hs =>
      split at h
      · cases h
      next hc =>
      rw [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hc
      obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      exact rebuild_alike hs hc.1 (fun c θ args he => by subst he; exact noInvB_sound (by simpa [ctorNoInvB] using hc.2)) rfl
        ((mapM_forall₂ hes).imp fun a b hab => absE_alike hM m hab)

end Inox.Halts
