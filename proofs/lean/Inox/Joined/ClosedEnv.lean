/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Founded
import all Inox.Semantics

@[expose] public section

/-!
# Typing at closed types, in environments of variables that they don't mention

A type whose refinements are pure predicates of their own variables and of the parameters of the
dependent types of function values, and of the components of the dependent pairs, that they are in
(`closedIn`) types the same values whatever
the other variables of the environment are. As answers, this is a question of the oracle in an
environment `pre ++ E` that is determined where the same question in `pre` is
(`det_closed_drop`), which `Oracle.Det.map` gives from the definitions of the questions, as the
definition of the one in `pre` is that of the one in `pre ++ E` with the questions it consults
moved to `pre` too.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The predicate mentions no variable other than those of `xs`: it has no lambdas, quantifiers
nor propositions, whose values keep the variables of their environment. -/
def pureIn (xs : List Id) : Expr → Bool
  | .Error | .UnitLiteral | .RoundNearestTiesToEven | .RoundNearestTiesToAway
  | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero | .IntegerLiteral _
  | .BooleanLiteral _ | .CharLiteral _ | .StringLiteral _ | .FractionLiteral _ _
  | .BVLiteral _ _ _ | .FPLiteral _ _ _ => true
  | .Variable z => xs.contains z
  | .Not a | .StringLength a | .UMinus a | .BVNot a | .BVUnsignedToSigned a
  | .BVSignedToUnsigned a | .BVToInt a | .FPUMinus a | .FPAbs a | .FPToReal a | .FPIsZero a
  | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .TupleSelect a _ | .ADTSelector a _ | .IsConstructor a _
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .IntToBV _ _ a | .FPFromBinary _ _ a => pureIn xs a
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .Assume a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b
  | .FPMin a b | .FPRound a b | .Sqrt a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b
  | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .FPCast _ _ a b | .FPToBV _ _ a b =>
    pureIn xs a && pureIn xs b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c =>
    pureIn xs a && pureIn xs b && pureIn xs c
  | .FPFMA a b c d => pureIn xs a && pureIn xs b && pureIn xs c && pureIn xs d
  | .Let y a b => pureIn xs a && pureIn (y :: xs) b
  | .And es | .Or es | .Tuple es | .FiniteSet es _ => pureIns xs es
  -- a call evaluates by its arguments and the types of the environment
  | .FunctionInvocation _ _ args | .UninterpretedCall _ _ args | .ADT _ _ args => pureIns xs args
  | .Application f args => pureIn xs f && pureIns xs args
  | .FiniteBag ps _ => purePs xs ps
  | .FiniteMap ps a _ _ => purePs xs ps && pureIn xs a
  | _ => false
where
  /-- `pureIn` of each expression. -/
  pureIns (xs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => pureIn xs e && pureIns xs es
  /-- `pureIn` of the expressions of each pair. -/
  purePs (xs : List Id) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: ps => pureIn xs a && pureIn xs b && purePs xs ps

theorem pureIns_mem {xs : List Id} : ∀ {es : List Expr} {a : Expr}, pureIn.pureIns xs es = true →
    a ∈ es → pureIn xs a = true
  | e :: es, a, h, ha => by
    simp only [pureIn.pureIns, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact pureIns_mem h.2 ha

theorem purePs_mem {xs : List Id} : ∀ {ps : List ExprPair} {a b : Expr},
    pureIn.purePs xs ps = true → .ExprPair a b ∈ ps → pureIn xs a = true ∧ pureIn xs b = true
  | .ExprPair a' b' :: ps, a, b, h, hm => by
    simp only [pureIn.purePs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact purePs_mem h.2 hm

/-- The expressions of a pair of `ps` are smaller than `ps`. -/
theorem sizeOf_pair {ps : List ExprPair} {a b : Expr} (h : .ExprPair a b ∈ ps) :
    sizeOf a < sizeOf ps ∧ sizeOf b < sizeOf ps := by
  have := List.sizeOf_lt_of_mem h
  simp only [ExprPair.ExprPair.sizeOf_spec] at this
  omega

mutual
/-- The type has no refinements, nor dependent types, so it mentions no variable. -/
def tyNoRef : Ty → Bool
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | .TupleType ts | .ADTType _ ts => tyNoRefs ts
  | .FunctionType ts u => tyNoRefs ts && tyNoRef u
  | .SetType a | .BagType a => tyNoRef a
  | .MapType a b => tyNoRef a && tyNoRef b
  | _ => true

/-- `tyNoRef` of each type. -/
def tyNoRefs : List Ty → Bool
  | [] => true
  | t :: ts => tyNoRef t && tyNoRefs ts
end

/-- The type arguments of the calls of a predicate of `pureIn` mention no variable. -/
def argsNoRef : Expr → Bool
  | .Not a | .StringLength a | .UMinus a | .BVNot a | .BVUnsignedToSigned a
  | .BVSignedToUnsigned a | .BVToInt a | .FPUMinus a | .FPAbs a | .FPToReal a | .FPIsZero a
  | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .TupleSelect a _ | .ADTSelector a _ | .IsConstructor a _
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .IntToBV _ _ a | .FPFromBinary _ _ a => argsNoRef a
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .Assume a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b
  | .FPMin a b | .FPRound a b | .Sqrt a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b
  | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .FPCast _ _ a b | .FPToBV _ _ a b =>
    argsNoRef a && argsNoRef b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c =>
    argsNoRef a && argsNoRef b && argsNoRef c
  | .FPFMA a b c d => argsNoRef a && argsNoRef b && argsNoRef c && argsNoRef d
  | .Let _ a b => argsNoRef a && argsNoRef b
  | .And es | .Or es | .Tuple es => argsNoRefs es
  | .FiniteSet es t => tyNoRef t && argsNoRefs es
  | .FunctionInvocation _ tps args | .UninterpretedCall _ tps args | .ADT _ tps args =>
    tyNoRefs tps && argsNoRefs args
  | .Application f args => argsNoRef f && argsNoRefs args
  | .FiniteBag ps t => tyNoRef t && argsNoRefPs ps
  | .FiniteMap ps a t u => tyNoRef t && tyNoRef u && argsNoRefPs ps && argsNoRef a
  | _ => true
where
  /-- `argsNoRef` of each expression. -/
  argsNoRefs : List Expr → Bool
  | [] => true
  | e :: es => argsNoRef e && argsNoRefs es
  /-- `argsNoRef` of the expressions of each pair. -/
  argsNoRefPs : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: ps => argsNoRef a && argsNoRef b && argsNoRefPs ps

theorem argsNoRefs_mem : ∀ {es : List Expr} {a : Expr}, argsNoRef.argsNoRefs es = true →
    a ∈ es → argsNoRef a = true
  | e :: es, a, h, ha => by
    simp only [argsNoRef.argsNoRefs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact argsNoRefs_mem h.2 ha

theorem argsNoRefPs_mem : ∀ {ps : List ExprPair} {a b : Expr},
    argsNoRef.argsNoRefPs ps = true → .ExprPair a b ∈ ps → argsNoRef a = true ∧ argsNoRef b = true
  | .ExprPair a' b' :: ps, a, b, h, hm => by
    simp only [argsNoRef.argsNoRefPs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact argsNoRefPs_mem h.2 hm

section Congr
variable {O : Oracle} {P : Program} {fuel : Int} {env1 env2 : Env}

theorem eval_list_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval O P true fuel env1 a = eval O P true fuel env2 a) →
    eval_list O P true fuel env1 es = eval_list O P true fuel env2 es
  | [], _ => by simp only [eval_list]
  | e :: es, h => by
    rw [eval_list, eval_list, h e (by simp), eval_list_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_and_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval O P true fuel env1 a = eval O P true fuel env2 a) →
    eval_and O P true fuel env1 es = eval_and O P true fuel env2 es
  | [], _ => by simp only [eval_and]
  | e :: es, h => by
    rw [eval_and, eval_and, eval_bool, eval_bool, h e (by simp),
      eval_and_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_or_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval O P true fuel env1 a = eval O P true fuel env2 a) →
    eval_or O P true fuel env1 es = eval_or O P true fuel env2 es
  | [], _ => by simp only [eval_or]
  | e :: es, h => by
    rw [eval_or, eval_or, eval_bool, eval_bool, h e (by simp),
      eval_or_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_bag_entries_congr : ∀ {ps : List ExprPair} {acc : List BagEntry},
    (∀ a b, .ExprPair a b ∈ ps → eval O P true fuel env1 a = eval O P true fuel env2 a ∧
      eval O P true fuel env1 b = eval O P true fuel env2 b) →
    eval_bag_entries O P true fuel env1 acc ps = eval_bag_entries O P true fuel env2 acc ps
  | [], _, _ => by simp only [eval_bag_entries]
  | .ExprPair a b :: ps, acc, h => by
    have ih := fun acc => eval_bag_entries_congr (acc := acc) fun a b hm =>
      h a b (List.mem_cons_of_mem _ hm)
    simp only [eval_bag_entries, eval_int, h a b (by simp), ih]

theorem eval_map_entries_congr : ∀ {ps : List ExprPair} {acc : List MapEntry},
    (∀ a b, .ExprPair a b ∈ ps → eval O P true fuel env1 a = eval O P true fuel env2 a ∧
      eval O P true fuel env1 b = eval O P true fuel env2 b) →
    eval_map_entries O P true fuel env1 acc ps = eval_map_entries O P true fuel env2 acc ps
  | [], _, _ => by simp only [eval_map_entries]
  | .ExprPair a b :: ps, acc, h => by
    have ih := fun acc => eval_map_entries_congr (acc := acc) fun a b hm =>
      h a b (List.mem_cons_of_mem _ hm)
    simp only [eval_map_entries, h a b (by simp), ih]

variable {qa : Question → Bool}

theorem eval_list_with_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval_with O qa P true fuel env1 a = eval_with O qa P true fuel env2 a) →
    eval_list_with O qa P true fuel env1 es = eval_list_with O qa P true fuel env2 es
  | [], _ => by simp only [eval_list_with]
  | e :: es, h => by
    rw [eval_list_with, eval_list_with, h e (by simp),
      eval_list_with_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_and_with_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval_with O qa P true fuel env1 a = eval_with O qa P true fuel env2 a) →
    eval_and_with O qa P true fuel env1 es = eval_and_with O qa P true fuel env2 es
  | [], _ => by simp only [eval_and_with]
  | e :: es, h => by
    rw [eval_and_with, eval_and_with, eval_bool_with, eval_bool_with, h e (by simp),
      eval_and_with_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_or_with_congr : ∀ {es : List Expr},
    (∀ a ∈ es, eval_with O qa P true fuel env1 a = eval_with O qa P true fuel env2 a) →
    eval_or_with O qa P true fuel env1 es = eval_or_with O qa P true fuel env2 es
  | [], _ => by simp only [eval_or_with]
  | e :: es, h => by
    rw [eval_or_with, eval_or_with, eval_bool_with, eval_bool_with, h e (by simp),
      eval_or_with_congr fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem eval_bag_entries_with_congr : ∀ {ps : List ExprPair} {acc : List BagEntry},
    (∀ a b, .ExprPair a b ∈ ps → eval_with O qa P true fuel env1 a = eval_with O qa P true fuel env2 a ∧
      eval_with O qa P true fuel env1 b = eval_with O qa P true fuel env2 b) →
    eval_bag_entries_with O qa P true fuel env1 acc ps = eval_bag_entries_with O qa P true fuel env2 acc ps
  | [], _, _ => by simp only [eval_bag_entries_with]
  | .ExprPair a b :: ps, acc, h => by
    have ih := fun acc => eval_bag_entries_with_congr (acc := acc) fun a b hm =>
      h a b (List.mem_cons_of_mem _ hm)
    simp only [eval_bag_entries_with, eval_int_with, h a b (by simp), ih]

theorem eval_map_entries_with_congr : ∀ {ps : List ExprPair} {acc : List MapEntry},
    (∀ a b, .ExprPair a b ∈ ps → eval_with O qa P true fuel env1 a = eval_with O qa P true fuel env2 a ∧
      eval_with O qa P true fuel env1 b = eval_with O qa P true fuel env2 b) →
    eval_map_entries_with O qa P true fuel env1 acc ps = eval_map_entries_with O qa P true fuel env2 acc ps
  | [], _, _ => by simp only [eval_map_entries_with]
  | .ExprPair a b :: ps, acc, h => by
    have ih := fun acc => eval_map_entries_with_congr (acc := acc) fun a b hm =>
      h a b (List.mem_cons_of_mem _ hm)
    simp only [eval_map_entries_with, h a b (by simp), ih]

end Congr

/-- The refinements of the type mention their own variables, those of the parameters of the
dependent types of function values and of the components of the dependent pairs they are in, and
`xs` only, also through the type arguments
of their calls. -/
def closedIn : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, xs, T => match T with
    | .RefinementType y B p => pureIn (y :: xs) p && argsNoRef p && closedIn n xs B
    | .FunctionType Ts U => Ts.all (closedIn n xs) && closedIn n xs U
    | .PiType [] U => closedIn n xs U
    | .PiType (.Param x T :: ps) U => closedIn n xs T && closedIn n (x :: xs) (.PiType ps U)
    | .TupleType Ts => Ts.all (closedIn n xs)
    | .SetType A | .BagType A => closedIn n xs A
    | .MapType K V => closedIn n xs K && closedIn n xs V
    | .ADTType _ Ts => Ts.all (closedIn n xs)
    | .SigmaType [] U => closedIn n xs U
    | .SigmaType (.Param x T :: ps) U => closedIn n xs T && closedIn n (x :: xs) (.SigmaType ps U)
    | _ => true

private theorem eval_agree_n {O : Oracle} {P : Program} {fuel : Int} :
    ∀ (n : Nat) (e : Expr) (xs : List Id) (env1 env2 : Env), sizeOf e < n →
      (∀ x ∈ xs, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x) →
      env_types env1 = env_types env2 → pureIn xs e = true →
      eval O P true fuel env1 e = eval O P true fuel env2 e := by
  intro n
  induction n with
  | zero => intro e _ _ _ hn; omega
  | succ n ihn =>
  intro e xs env1 env2 hn h ht hp
  have ih := fun a (ha : sizeOf a < n) => ihn a xs env1 env2 ha h ht
  have hl : ∀ es : List Expr, sizeOf es < n + 1 → pureIn.pureIns xs es = true → ∀ a ∈ es,
      eval O P true fuel env1 a = eval O P true fuel env2 a := fun es hs hp a ha =>
    ih a (by have := List.sizeOf_lt_of_mem ha; omega) (pureIns_mem hp ha)
  have hq : ∀ ps : List ExprPair, sizeOf ps < n + 1 → pureIn.purePs xs ps = true →
      ∀ a b, .ExprPair a b ∈ ps →
        eval O P true fuel env1 a = eval O P true fuel env2 a ∧
        eval O P true fuel env1 b = eval O P true fuel env2 b := fun ps hs hp a b hm =>
    ⟨ih a (by have := sizeOf_pair hm; omega) (purePs_mem hp hm).1,
      ih b (by have := sizeOf_pair hm; omega) (purePs_mem hp hm).2⟩
  cases e with
  | Error | UnitLiteral | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
  | RoundTowardNegative | RoundTowardZero | IntegerLiteral _ | BooleanLiteral _ | CharLiteral _
  | StringLiteral _ | FractionLiteral _ _ | BVLiteral _ _ _ | FPLiteral _ _ _ => simp only [eval]
  | Variable z =>
    simp only [pureIn, List.contains_iff_mem] at hp
    simp only [eval, h z hp]
  | Not a | StringLength a | UMinus a | BVNot a | BVUnsignedToSigned a | BVSignedToUnsigned a
  | BVToInt a | FPUMinus a | FPAbs a | FPToReal a | FPIsZero a | FPIsInfinite a | FPIsNaN a
  | FPIsNegative a | FPIsPositive a | FPIsNormal a | FPIsSubnormal a | TupleSelect a _
  | ADTSelector a _ | IsConstructor a _ | BVNarrowingCast a _ | BVWideningCast a _
  | IntToBV _ _ a | FPFromBinary _ _ a =>
    simp only [pureIn] at hp
    simp only [eval, eval_bool, eval_int, eval_string,
      ih a (by simp at hn; omega) hp]
  | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | LessThan a b
  | GreaterThan a b | LessEquals a b | GreaterEquals a b | Equals a b | Implies a b | Assume a b
  | StringConcat a b | BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b
  | BVLShiftRight a b | FPEquals a b | FPMax a b | FPMin a b | FPRound a b | Sqrt a b
  | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b | FPGreaterEquals a b | SetAdd a b
  | ElementOfSet a b | SubsetOf a b | SetIntersection a b | SetUnion a b | SetDifference a b
  | BagAdd a b | MultiplicityInBag a b | BagIntersection a b | BagUnion a b | BagDifference a b
  | MapApply a b | FPCast _ _ a b | FPToBV _ _ a b =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval, eval_bool, eval_string, eval_rm, eval_set, eval_bag,
      ih a (by simp at hn; omega) hp.1, ih b (by simp at hn; omega) hp.2]
  | IfExpr a b c | SubString a b c | FPAdd a b c | FPSub a b c | FPMul a b c | FPDiv a b c
  | MapUpdated a b c | MapMerge a b c =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval, eval_bool, eval_int, eval_string, eval_rm, eval_set,
      ih a (by simp at hn; omega) hp.1.1, ih b (by simp at hn; omega) hp.1.2,
      ih c (by simp at hn; omega) hp.2]
  | FPFMA a b c d =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval, eval_rm, ih a (by simp at hn; omega) hp.1.1.1,
      ih b (by simp at hn; omega) hp.1.1.2, ih c (by simp at hn; omega) hp.1.2,
      ih d (by simp at hn; omega) hp.2]
  | Let y a b =>
    simp only [pureIn, Bool.and_eq_true] at hp
    have hb := fun v => ihn b (y :: xs) (env_bind env1 y v) (env_bind env2 y v) (by simp at hn; omega)
      (fun x hx => by
        obtain ⟨t1, vs1⟩ := env1
        obtain ⟨t2, vs2⟩ := env2
        simp only [env_bind, env_vars, lookup_var] at h ⊢
        by_cases he : x = y
        · simp [he]
        · have := h x ((List.mem_cons.mp hx).resolve_left he)
          simp [this])
      (by cases env1; cases env2; simpa only [env_bind, env_types] using ht) hp.2
    simp only [eval, ih a (by simp at hn; omega) hp.1, hb]
  | FunctionInvocation f tps args | UninterpretedCall f tps args =>
    simp only [pureIn] at hp
    simp only [eval, eval_list_congr (hl _ (by simp at hn; omega) hp), ht]
  | ADT c tps args =>
    simp only [pureIn] at hp
    have hc : ∀ vs, construct O P true fuel env1 c tps vs =
        construct O P true fuel env2 c tps vs := fun vs => by rw [construct, construct, ht]
    simp only [eval, eval_list_congr (hl _ (by simp at hn; omega) hp), hc]
  | Tuple es | FiniteSet es t =>
    simp only [pureIn] at hp
    simp only [eval, eval_list_congr (hl _ (by simp at hn; omega) hp), ht]
  | Application f args =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval, ih f (by simp at hn; omega) hp.1,
      eval_list_congr (hl _ (by simp at hn; omega) hp.2)]
  | And es =>
    simp only [pureIn] at hp
    simp only [eval, eval_and_congr (hl _ (by simp at hn; omega) hp)]
  | Or es =>
    simp only [pureIn] at hp
    simp only [eval, eval_or_congr (hl _ (by simp at hn; omega) hp)]
  | FiniteBag ps t =>
    simp only [pureIn] at hp
    simp only [eval, eval_bag_entries_congr (hq _ (by simp at hn; omega) hp), ht]
  | FiniteMap ps a t u =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [eval, ih a (by simp at hn; omega) hp.2,
      eval_map_entries_congr (hq _ (by simp at hn; omega) hp.1), ht]
  | _ => simp [pureIn] at hp

/-- A predicate of `pureIn` has the same value in environments that have the same values of its
variables, and the same types. -/
theorem eval_agree {O : Oracle} {P : Program} {fuel : Int} {xs : List Id}
    {env1 env2 : Env}
    (h : ∀ x ∈ xs, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x)
    (ht : env_types env1 = env_types env2) (e : Expr) (hp : pureIn xs e = true) :
    eval O P true fuel env1 e = eval O P true fuel env2 e :=
  eval_agree_n _ e xs env1 env2 (Nat.lt_succ_self _) h ht hp

/-- The types of `closedIn`, without a bound on their depth. -/
inductive Cl : List Id → Ty → Prop where
  | ref {xs : List Id} {y : Id} {B : Ty} {p : Expr} (hp : pureIn (y :: xs) p = true) (hB : Cl xs B) :
      Cl xs (.RefinementType y B p)
  | fn {xs : List Id} {Ts : List Ty} {U : Ty} (hT : ∀ T ∈ Ts, Cl xs T) (hU : Cl xs U) :
      Cl xs (.FunctionType Ts U)
  | piNil {xs : List Id} {U : Ty} (hU : Cl xs U) : Cl xs (.PiType [] U)
  | piCons {xs : List Id} {x : Id} {T : Ty} {ps : List Param} {U : Ty} (hT : Cl xs T)
      (hr : Cl (x :: xs) (.PiType ps U)) : Cl xs (.PiType (.Param x T :: ps) U)
  | sigNil {xs : List Id} {U : Ty} (hU : Cl xs U) : Cl xs (.SigmaType [] U)
  | sigCons {xs : List Id} {x : Id} {T : Ty} {ps : List Param} {U : Ty} (hT : Cl xs T)
      (hr : Cl (x :: xs) (.SigmaType ps U)) : Cl xs (.SigmaType (.Param x T :: ps) U)
  | tup {xs : List Id} {Ts : List Ty} (hT : ∀ T ∈ Ts, Cl xs T) : Cl xs (.TupleType Ts)
  | set {xs : List Id} {A : Ty} (hA : Cl xs A) : Cl xs (.SetType A)
  | bag {xs : List Id} {A : Ty} (hA : Cl xs A) : Cl xs (.BagType A)
  | map {xs : List Id} {K V : Ty} (hK : Cl xs K) (hV : Cl xs V) : Cl xs (.MapType K V)
  | adt {xs : List Id} {s : Id} {Ts : List Ty} (hT : ∀ T ∈ Ts, Cl xs T) : Cl xs (.ADTType s Ts)
  | int {xs : List Id} : Cl xs .IntegerType
  | bool {xs : List Id} : Cl xs .BooleanType
  | unit {xs : List Id} : Cl xs .UnitType
  | char {xs : List Id} : Cl xs .CharType
  | real {xs : List Id} : Cl xs .RealType
  | string {xs : List Id} : Cl xs .StringType
  | bv {xs : List Id} {s : Bool} {w : Int} : Cl xs (.BVType s w)
  | fp {xs : List Id} {e s : Int} : Cl xs (.FPType e s)
  | rm {xs : List Id} : Cl xs .RoundingModeType
  | tparam {xs : List Id} {a : Id} : Cl xs (.TypeParameter a)
  | prop {xs : List Id} : Cl xs .PropType

/-- The identifiers of bindings. -/
def bIds (bs : List Binding) : List Id := bs.map fun | .Binding x _ => x

/-- The bindings without those of `E` at their end. -/
def dropE (E vs : List Binding) : List Binding := vs.take (vs.length - E.length)

@[simp] theorem dropE_self (E : List Binding) : dropE E E = [] := by
  simp [dropE]

/-- The environment is that of the variables `pre ++ E`, without types, where `pre` binds `xs`. -/
def Here (E : List Binding) (env : Env) (xs : List Id) : Prop :=
  ∃ pre, env = .Env [] (pre ++ E) ∧ ∀ x ∈ xs, x ∈ bIds pre

/-- The questions at closed types, or of pure predicates, in environments `pre ++ E`. -/
def CQ (E : List Binding) : Question → Prop
  | .has_type _ env _ T => ∃ xs, Here E env xs ∧ Cl xs T
  | .holds _ env p => ∃ xs, Here E env xs ∧ pureIn xs p = true
  | .have_types _ env _ Ts => ∃ xs, Here E env xs ∧ ∀ T ∈ Ts, Cl xs T
  | .params_have_types _ env _ ps => ∃ xs U, Here E env xs ∧ Cl xs (.PiType ps U)
  | .function_has_type _ env _ Ts U => ∃ xs, Here E env xs ∧ Cl xs (.FunctionType Ts U)
  | .function_terminates _ env _ Ts => ∃ xs, Here E env xs ∧ ∀ T ∈ Ts, Cl xs T
  | .pi_has_type _ env _ ps U => ∃ xs, Here E env xs ∧ Cl xs (.PiType ps U)
  | .sigma_has_type _ env _ ps U => ∃ xs, Here E env xs ∧ Cl xs (.SigmaType ps U)
  | .pi_terminates _ env _ ps => ∃ xs U, Here E env xs ∧ Cl xs (.PiType ps U)
  | .all_have_type _ env _ T => ∃ xs, Here E env xs ∧ Cl xs T
  | .bag_has_type _ env _ T => ∃ xs, Here E env xs ∧ Cl xs T
  | .map_has_type _ env _ T U => ∃ xs, Here E env xs ∧ Cl xs T ∧ Cl xs U
  | _ => False

mutual
theorem cl_erase {xs : List Id} {T : Ty} (h : Cl xs T) (ys : List Id) : Cl ys (erase T) := by
  induction h with
  | ref _ _ ih => rw [erase]; exact ih
  | fn _ _ ihT ihU =>
    rw [erase]; exact .fn (cl_erase_all_of fun T hT => ihT T hT) ihU
  | @piNil xs U _ ih => rw [erase]; exact .fn (by simp [erase_params]) ih
  | @piCons xs x T ps U hT hr ihT ihr =>
    rw [erase]
    rw [erase] at ihr
    cases ihr with
    | fn hT' hU' =>
      refine .fn ?_ hU'
      intro T' h'
      simp only [erase_params, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact ihT
      · exact hT' T' h'
  | sigNil _ ih =>
    rw [erase]
    refine .tup fun T hT => ?_
    simp only [erase_params, append_types, List.mem_singleton] at hT
    exact hT ▸ ih
  | sigCons _ _ ihT ihr =>
    rw [erase]
    rw [erase] at ihr
    cases ihr with
    | tup hT' =>
      refine .tup fun T' h' => ?_
      simp only [erase_params, append_types, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact ihT
      · exact hT' T' h'
  | tup _ ih => rw [erase]; exact .tup (cl_erase_all_of fun T hT => ih T hT)
  | set _ ih => rw [erase]; exact .set ih
  | bag _ ih => rw [erase]; exact .bag ih
  | map _ _ ihK ihV => rw [erase]; exact .map ihK ihV
  | adt _ ih => rw [erase]; exact .adt (cl_erase_all_of fun T hT => ih T hT)
  | int => exact .int
  | bool => exact .bool
  | unit => exact .unit
  | char => exact .char
  | real => exact .real
  | string => exact .string
  | bv => exact .bv
  | fp => exact .fp
  | rm => exact .rm
  | tparam => exact .tparam
  | prop => exact .prop
theorem cl_erase_all_of {ys : List Id} : ∀ {Ts : List Ty}, (∀ T ∈ Ts, Cl ys (erase T)) →
    ∀ T ∈ erase_all Ts, Cl ys T
  | [], _ => by simp [erase_all]
  | T :: Ts, h => by
    intro U hU
    simp only [erase_all, List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact h T List.mem_cons_self
    · exact cl_erase_all_of (fun T hT => h T (List.mem_cons_of_mem _ hT)) U hU
end

theorem append_env_eq : ∀ (bs vs : List Binding), append_env bs vs = bs ++ vs
  | [], _ => rfl
  | _ :: bs, vs => by simp [append_env, append_env_eq bs vs]

/-! ## The questions consulted by the definitions of questions of `CQ` -/

section
variable {E : List Binding} {P : Program} {pre : List Binding} {xs : List Id}
  (hx : ∀ x ∈ xs, x ∈ bIds pre)
include hx

theorem here : Here E (.Env [] (pre ++ E)) xs := ⟨pre, rfl, hx⟩

end

/-! ## Closed types mention no variable -/

theorem occurs_free_types_iff {z : Id} :
    ∀ ts : List Ty, occurs_free_types z ts = true ↔ ∃ t ∈ ts, occurs_free_type z t = true
  | [] => by simp [occurs_free_types]
  | t :: ts => by
    simp only [occurs_free_types, Bool.or_eq_true, occurs_free_types_iff ts, List.mem_cons,
      exists_eq_or_imp]

mutual
theorem fv_tyNoRef (z : Id) : ∀ t : Ty, tyNoRef t = true → occurs_free_type z t = false
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [tyNoRef] at h; simp only [occurs_free_type]; exact fv_tyNoRefs z ts h
  | .FunctionType ts u, h => by
    simp only [tyNoRef, Bool.and_eq_true] at h
    simp only [occurs_free_type, fv_tyNoRefs z ts h.1, fv_tyNoRef z u h.2, Bool.or_self]
  | .SetType a, h | .BagType a, h => by
    simp only [tyNoRef] at h; simp only [occurs_free_type]; exact fv_tyNoRef z a h
  | .MapType a b, h => by
    simp only [tyNoRef, Bool.and_eq_true] at h
    simp only [occurs_free_type, fv_tyNoRef z a h.1, fv_tyNoRef z b h.2, Bool.or_self]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [tyNoRef] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [occurs_free_type]

theorem fv_tyNoRefs (z : Id) : ∀ ts : List Ty, tyNoRefs ts = true → occurs_free_types z ts = false
  | [], _ => by simp [occurs_free_types]
  | t :: ts, h => by
    simp only [tyNoRefs, Bool.and_eq_true] at h
    simp only [occurs_free_types, fv_tyNoRef z t h.1, fv_tyNoRefs z ts h.2, Bool.or_self]
end

theorem occurs_free_exprs_mem {z : Id} : ∀ {es : List Expr}, occurs_free_exprs z es = true →
    ∃ a ∈ es, occurs_free z a = true
  | e :: es, h => by
    simp only [occurs_free_exprs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨e, by simp, h⟩
    · obtain ⟨a, ha, hfa⟩ := occurs_free_exprs_mem h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

theorem occurs_free_entries_mem {z : Id} : ∀ {ps : List ExprPair}, occurs_free_entries z ps = true →
    ∃ a b, .ExprPair a b ∈ ps ∧ (occurs_free z a = true ∨ occurs_free z b = true)
  | [], h => by simp [occurs_free_entries] at h
  | .ExprPair a b :: ps, h => by
    simp only [occurs_free_entries, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact ⟨a, b, by simp, .inl h⟩
    · exact ⟨a, b, by simp, .inr h⟩
    · obtain ⟨a, b, hm, hf⟩ := occurs_free_entries_mem h
      exact ⟨a, b, List.mem_cons_of_mem _ hm, hf⟩

private theorem fv_pureIn_n {z : Id} : ∀ (n : Nat) (e : Expr) (xs : List Id), sizeOf e < n →
    pureIn xs e = true → argsNoRef e = true → occurs_free z e = true → z ∈ xs := by
  intro n
  induction n with
  | zero => intro e _ hn; omega
  | succ n ihn =>
  intro e xs hn hp ha hf
  have ih := fun a (ha : sizeOf a < n) => ihn a xs ha
  have hl : ∀ es : List Expr, sizeOf es < n + 1 → pureIn.pureIns xs es = true →
      argsNoRef.argsNoRefs es = true → occurs_free_exprs z es = true → z ∈ xs := by
    intro es hs hp ha hf
    obtain ⟨a, hm, hfa⟩ := occurs_free_exprs_mem hf
    exact ih a (by have := List.sizeOf_lt_of_mem hm; omega) (pureIns_mem hp hm)
      (argsNoRefs_mem ha hm) hfa
  have hq : ∀ ps : List ExprPair, sizeOf ps < n + 1 → pureIn.purePs xs ps = true →
      argsNoRef.argsNoRefPs ps = true → occurs_free_entries z ps = true → z ∈ xs := by
    intro ps hs hp ha hf
    obtain ⟨a, b, hm, hfa | hfb⟩ := occurs_free_entries_mem hf
    · exact ih a (by have := sizeOf_pair hm; omega) (purePs_mem hp hm).1 (argsNoRefPs_mem ha hm).1 hfa
    · exact ih b (by have := sizeOf_pair hm; omega) (purePs_mem hp hm).2 (argsNoRefPs_mem ha hm).2 hfb
  cases e with
  | Error | UnitLiteral | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
  | RoundTowardNegative | RoundTowardZero | IntegerLiteral _ | BooleanLiteral _ | CharLiteral _
  | StringLiteral _ | FractionLiteral _ _ | BVLiteral _ _ _ | FPLiteral _ _ _ =>
    simp [occurs_free] at hf
  | Variable y =>
    simp only [pureIn, List.contains_iff_mem] at hp
    simp only [occurs_free, decide_eq_true_eq] at hf
    exact hf ▸ hp
  | Not a | StringLength a | UMinus a | BVNot a | BVUnsignedToSigned a | BVSignedToUnsigned a
  | BVToInt a | FPUMinus a | FPAbs a | FPToReal a | FPIsZero a | FPIsInfinite a | FPIsNaN a
  | FPIsNegative a | FPIsPositive a | FPIsNormal a | FPIsSubnormal a | TupleSelect a _
  | ADTSelector a _ | IsConstructor a _ | BVNarrowingCast a _ | BVWideningCast a _
  | IntToBV _ _ a | FPFromBinary _ _ a =>
    simp only [pureIn] at hp; simp only [argsNoRef] at ha; simp only [occurs_free] at hf
    exact ih a (by simp at hn; omega) hp ha hf
  | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | LessThan a b
  | GreaterThan a b | LessEquals a b | GreaterEquals a b | Equals a b | Implies a b | Assume a b
  | StringConcat a b | BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b
  | BVLShiftRight a b | FPEquals a b | FPMax a b | FPMin a b | FPRound a b | Sqrt a b
  | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b | FPGreaterEquals a b | SetAdd a b
  | ElementOfSet a b | SubsetOf a b | SetIntersection a b | SetUnion a b | SetDifference a b
  | BagAdd a b | MultiplicityInBag a b | BagIntersection a b | BagUnion a b | BagDifference a b
  | MapApply a b | FPCast _ _ a b | FPToBV _ _ a b =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true] at hf
    rcases hf with hf | hf
    · exact ih a (by simp at hn; omega) hp.1 ha.1 hf
    · exact ih b (by simp at hn; omega) hp.2 ha.2 hf
  | IfExpr a b c | SubString a b c | FPAdd a b c | FPSub a b c | FPMul a b c | FPDiv a b c
  | MapUpdated a b c | MapMerge a b c =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true] at hf
    rcases hf with hf | hf | hf
    · exact ih a (by simp at hn; omega) hp.1.1 ha.1.1 hf
    · exact ih b (by simp at hn; omega) hp.1.2 ha.1.2 hf
    · exact ih c (by simp at hn; omega) hp.2 ha.2 hf
  | FPFMA a b c d =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true] at hf
    rcases hf with hf | hf | hf | hf
    · exact ih a (by simp at hn; omega) hp.1.1.1 ha.1.1.1 hf
    · exact ih b (by simp at hn; omega) hp.1.1.2 ha.1.1.2 hf
    · exact ih c (by simp at hn; omega) hp.1.2 ha.1.2 hf
    · exact ih d (by simp at hn; omega) hp.2 ha.2 hf
  | Let y a b =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hf
    rcases hf with hf | ⟨hne, hf⟩
    · exact ih a (by simp at hn; omega) hp.1 ha.1 hf
    · exact (List.mem_cons.mp (ihn b (y :: xs) (by simp at hn; omega) hp.2 ha.2 hf)).resolve_left hne
  | FunctionInvocation f tps es | UninterpretedCall f tps es | ADT f tps es =>
    simp only [pureIn] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, fv_tyNoRefs z tps ha.1, Bool.false_or] at hf
    exact hl es (by simp at hn; omega) hp ha.2 hf
  | FiniteSet es t =>
    simp only [pureIn] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, fv_tyNoRef z t ha.1, Bool.or_false] at hf
    exact hl es (by simp at hn; omega) hp ha.2 hf
  | And es | Or es | Tuple es =>
    simp only [pureIn] at hp
    simp only [argsNoRef] at ha
    simp only [occurs_free] at hf
    exact hl es (by simp at hn; omega) hp ha hf
  | Application f es =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true] at hf
    rcases hf with hf | hf
    · exact ih f (by simp at hn; omega) hp.1 ha.1 hf
    · exact hl es (by simp at hn; omega) hp.2 ha.2 hf
  | FiniteBag ps t =>
    simp only [pureIn] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, fv_tyNoRef z t ha.1, Bool.or_false] at hf
    exact hq ps (by simp at hn; omega) hp ha.2 hf
  | FiniteMap ps a t u =>
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, fv_tyNoRef z t ha.1.1.1, fv_tyNoRef z u ha.1.1.2, Bool.or_false,
      Bool.or_eq_true] at hf
    rcases hf with hf | hf
    · exact hq ps (by simp at hn; omega) hp.1 ha.1.2 hf
    · exact ih a (by simp at hn; omega) hp.2 ha.2 hf
  | _ => simp [pureIn] at hp

/-- The variables of a predicate of `pureIn xs` whose calls' type arguments mention none are
of `xs`. -/
theorem fv_pureIn {xs : List Id} {z : Id} (e : Expr) (hp : pureIn xs e = true)
    (ha : argsNoRef e = true) (hf : occurs_free z e = true) : z ∈ xs :=
  fv_pureIn_n _ e xs (Nat.lt_succ_self _) hp ha hf

/-- The variables of a type of `closedIn n xs` are of `xs`. -/
theorem fv_closedIn {z : Id} : ∀ (n : Nat) (xs : List Id) (T : Ty), closedIn n xs T = true →
    occurs_free_type z T = true → z ∈ xs
  | 0, _, _, h, _ => by simp [closedIn] at h
  | n + 1, xs, T, h, hf => by
    have hl : ∀ ts : List Ty, ts.all (closedIn n xs) = true → occurs_free_types z ts = true →
        z ∈ xs := fun ts ha hf => by
      obtain ⟨t, ht, hft⟩ := (occurs_free_types_iff ts).1 hf
      exact fv_closedIn n xs t (List.all_eq_true.1 ha t ht) hft
    cases T with
    | RefinementType y B p =>
      simp only [closedIn, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hf
      rcases hf with hf | ⟨hne, hf⟩
      · exact fv_closedIn n xs B h.2 hf
      · have := fv_pureIn p h.1.1 h.1.2 hf
        simpa [hne] using this
    | FunctionType Ts U =>
      simp only [closedIn, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · exact hl Ts h.1 hf
      · exact fv_closedIn n xs U h.2 hf
    | PiType ps U | SigmaType ps U =>
      cases ps with
      | nil =>
        simp only [closedIn] at h
        simp only [occurs_free_type, occurs_free_params, Bool.false_or, param_ids, mem_id,
          Bool.not_false, Bool.true_and] at hf
        exact fv_closedIn n xs U h hf
      | cons q ps =>
        obtain ⟨x, T⟩ := q
        simp only [closedIn, Bool.and_eq_true] at h
        have hr := fv_closedIn n (x :: xs) _ h.2 (z := z)
        simp only [occurs_free_type, occurs_free_params, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, param_ids, mem_id] at hf hr
        rcases hf with (hf | ⟨hne, hf⟩) | ⟨hm, hf⟩
        · exact fv_closedIn n xs T h.1 hf
        · simpa [hne] using hr (.inl hf)
        · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
          simpa [hm.1] using hr (.inr ⟨hm.2, hf⟩)
    | TupleType Ts =>
      simp only [closedIn] at h; simp only [occurs_free_type] at hf; exact hl Ts h hf
    | ADTType s Ts =>
      simp only [closedIn] at h; simp only [occurs_free_type] at hf; exact hl Ts h hf
    | SetType A | BagType A =>
      simp only [closedIn] at h; simp only [occurs_free_type] at hf
      exact fv_closedIn n xs A h hf
    | MapType K V =>
      simp only [closedIn, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · exact fv_closedIn n xs K h.1 hf
      · exact fv_closedIn n xs V h.2 hf
    | _ => simp [occurs_free_type] at hf

/-- Typings at a type of `closedIn n []` are equivalent questions in all environments of the
same types. -/
theorem sq_has_type_closed {P : Program} {n : Nat} {T : Ty} (hT : closedIn n [] T = true)
    {tys : List TypeBinding} {E E' : List Binding} {v : Value} :
    QEquiv.SQ (.has_type P (.Env tys E) v T) (.has_type P (.Env tys E') v T) := by
  obtain ⟨ps, h, -⟩ := Equivalent.refl_type (Equivalent.TEq.self tys) Equivalent.Diag.nil T
  refine .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, tys, E, E', [], rfl, rfl, ps, h, ?_⟩))
  intro x y qs _ hm
  have hx := ((Equivalent.fr_all _).2 T (Nat.lt_succ_self _) [] T ps h x y
    (hm _ (by simp [pair_var] at *; subst_vars; simp))).2.2.1
  exact absurd (fv_closedIn n [] T hT hx) (by simp)

/-- A value of a type whose refinements mention no variable is of it without the variables,
as an oracle that answers equivalent questions alike types it. -/
theorem has_type_closedC {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program}
    {E : List Binding} {v : Value} {T : Ty} {n : Nat} (hc : closedIn n [] T = true)
    (ht : O.has_type P (.Env [] E) v T = true) : O.has_type P (.Env [] []) v T = true := by
  have := hT.respecting _ _ (sq_has_type_closed (P := P) (v := v) (tys := []) (E := E) (E' := []) hc)
  simp only [Oracle.answer] at this
  rw [← this]; exact ht

end Inox.Joined
