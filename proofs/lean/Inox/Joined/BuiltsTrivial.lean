/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotTypes
public import Inox.Lowered.SubstA
public import Inox.Quotient.SameBody
public import Inox.ExprIds
public import Inox.FLocal
public import Inox.PrimOp
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Functions that the input reaches and that read no representation

`InputRead.QuotientsOk.builts` asks of the functions that the constraints reach, whose bodies the
solver may read with variables for some reads of representations (`InputRead.BuiltForm`), that their
bodies have results that `value_eq` relates, whatever members of the classes the variables of the
reads stand for (`BuiltWith`). Where the bodies of the reached functions read no representation and
call no read function, none of these variables occurs in the body that the solver reads, and its
results don't depend on them. Where these bodies have results of primitive kinds (a check of their
results, `kd`), `value_eq` relates each of these with itself. `builtsTrivB` checks both.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Simplified

/-! ## The variables of an expression -/

mutual
/-- The variable `x` occurs in `e` as an expression, out of the types of `e`. -/
def vin (x : Id) : Expr → Bool
  | .Assume p b => vin x p || vin x b
  | .Variable y => decide (y = x)
  | .Let _ v b => vin x v || vin x b
  | .Application f as => vin x f || vinL x as
  | .Lambda _ b => vin x b
  | .Forall _ b => vin x b
  | .UninterpretedCall _ _ as => vinL x as
  | .FunctionInvocation _ _ as => vinL x as
  | .IfExpr c a b => vin x c || vin x a || vin x b
  | .ADT _ _ as => vinL x as
  | .IsConstructor e _ => vin x e
  | .ADTSelector e _ => vin x e
  | .Equals a b => vin x a || vin x b
  | .And es => vinL x es
  | .Or es => vinL x es
  | .Implies a b => vin x a || vin x b
  | .Not e => vin x e
  | .StringConcat a b => vin x a || vin x b
  | .SubString e a b => vin x e || vin x a || vin x b
  | .StringLength e => vin x e
  | .Plus a b => vin x a || vin x b
  | .Minus a b => vin x a || vin x b
  | .UMinus e => vin x e
  | .Times a b => vin x a || vin x b
  | .Division a b => vin x a || vin x b
  | .Remainder a b => vin x a || vin x b
  | .Modulo a b => vin x a || vin x b
  | .LessThan a b => vin x a || vin x b
  | .GreaterThan a b => vin x a || vin x b
  | .LessEquals a b => vin x a || vin x b
  | .GreaterEquals a b => vin x a || vin x b
  | .BVNot e => vin x e
  | .BVAnd a b => vin x a || vin x b
  | .BVOr a b => vin x a || vin x b
  | .BVXor a b => vin x a || vin x b
  | .BVShiftLeft a b => vin x a || vin x b
  | .BVAShiftRight a b => vin x a || vin x b
  | .BVLShiftRight a b => vin x a || vin x b
  | .BVNarrowingCast e _ => vin x e
  | .BVWideningCast e _ => vin x e
  | .BVUnsignedToSigned e => vin x e
  | .BVSignedToUnsigned e => vin x e
  | .BVToInt e => vin x e
  | .IntToBV _ _ e => vin x e
  | .FPEquals a b => vin x a || vin x b
  | .FPAdd r a b => vin x r || vin x a || vin x b
  | .FPSub r a b => vin x r || vin x a || vin x b
  | .FPUMinus e => vin x e
  | .FPFMA r a b c => vin x r || vin x a || vin x b || vin x c
  | .FPMul r a b => vin x r || vin x a || vin x b
  | .FPDiv r a b => vin x r || vin x a || vin x b
  | .FPAbs e => vin x e
  | .FPMax a b => vin x a || vin x b
  | .FPMin a b => vin x a || vin x b
  | .FPRound r e => vin x r || vin x e
  | .Sqrt r e => vin x r || vin x e
  | .FPCast _ _ r e => vin x r || vin x e
  | .FPFromBinary _ _ e => vin x e
  | .FPToBV _ _ r e => vin x r || vin x e
  | .FPToReal e => vin x e
  | .FPLessThan a b => vin x a || vin x b
  | .FPGreaterThan a b => vin x a || vin x b
  | .FPLessEquals a b => vin x a || vin x b
  | .FPGreaterEquals a b => vin x a || vin x b
  | .FPIsZero e => vin x e
  | .FPIsInfinite e => vin x e
  | .FPIsNaN e => vin x e
  | .FPIsNegative e => vin x e
  | .FPIsPositive e => vin x e
  | .FPIsNormal e => vin x e
  | .FPIsSubnormal e => vin x e
  | .Tuple es => vinL x es
  | .TupleSelect e _ => vin x e
  | .FiniteSet es _ => vinL x es
  | .SetAdd s e => vin x s || vin x e
  | .ElementOfSet e s => vin x e || vin x s
  | .SubsetOf a b => vin x a || vin x b
  | .SetIntersection a b => vin x a || vin x b
  | .SetUnion a b => vin x a || vin x b
  | .SetDifference a b => vin x a || vin x b
  | .FiniteBag es _ => vinP x es
  | .BagAdd b e => vin x b || vin x e
  | .MultiplicityInBag e b => vin x e || vin x b
  | .BagIntersection a b => vin x a || vin x b
  | .BagUnion a b => vin x a || vin x b
  | .BagDifference a b => vin x a || vin x b
  | .FiniteMap es d _ _ => vinP x es || vin x d
  | .MapApply m k => vin x m || vin x k
  | .MapUpdated m k v => vin x m || vin x k || vin x v
  | .MapMerge mask m1 m2 => vin x mask || vin x m1 || vin x m2
  | .PropAnd es => vinL x es
  | .PropOr es => vinL x es
  | .PropImplies a b => vin x a || vin x b
  | .PropNot e => vin x e
  | .PropEquals a b => vin x a || vin x b
  | .PropIf c a b => vin x c || vin x a || vin x b
  | .PropAssume p b => vin x p || vin x b
  | .ExtEquals a b => vin x a || vin x b
  | .ExtElementOfSet e s => vin x e || vin x s
  | .ExtSubsetOf a b => vin x a || vin x b
  | _ => false

/-- `vin x` of each expression. -/
def vinL (x : Id) : List Expr → Bool
  | [] => false
  | e :: es => vin x e || vinL x es

/-- `vin x` of both expressions of each pair. -/
def vinP (x : Id) : List ExprPair → Bool
  | [] => false
  | .ExprPair a b :: es => vin x a || vin x b || vinP x es
end

/-! ## Substitutions of variables that don't occur -/

theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {as : List α} {bs : List β}
    (h : (a :: as).mapM f = some bs) : ∃ b bs', f a = some b ∧ as.mapM f = some bs' ∧ bs = b :: bs' := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨b, hb, bs', hbs, rfl⟩ := h
  exact ⟨b, bs', hb, hbs, rfl⟩

section
variable {x : Id} {w : Expr}

theorem substW_none_list {n : Nat}
    (ih : ∀ e e', substW false x w n e = some e' → vin x e = false → e' = e) :
    ∀ (es es' : List Expr), es.mapM (substW false x w n) = some es' → vinL x es = false → es' = es
  | [], es', h, _ => by simpa using h.symm
  | a :: as, es', h, hv => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some h
    simp only [vinL, Bool.or_eq_false_iff] at hv
    rw [ih _ _ hb hv.1, substW_none_list ih as bs hbs hv.2]

theorem substW_none_pairs {n : Nat}
    (ih : ∀ e e', substW false x w n e = some e' → vin x e = false → e' = e) :
    ∀ (ps ps' : List ExprPair), ps.mapM (substPair (substW false x w n)) = some ps' → vinP x ps = false →
      ps' = ps
  | [], ps', h, _ => by simpa using h.symm
  | p :: ps, ps', h, hv => by
    obtain ⟨q, qs, hq, hqs, rfl⟩ := mapM_cons_some h
    obtain ⟨k, v, k', v', rfl, rfl, hk, hv'⟩ := substPair_spec hq
    simp only [vinP, Bool.or_eq_false_iff] at hv
    rw [ih _ _ hk hv.1.1, ih _ _ hv' hv.1.2, substW_none_pairs ih ps qs hqs hv.2]

/-- A substitution of a variable that doesn't occur keeps the expression. -/
theorem substW_none : ∀ (n : Nat) (e e' : Expr), substW false x w n e = some e' → vin x e = false → e' = e
  | 0, _, _, h, _ => by simp [substW] at h
  | n + 1, e, e', h, hv => by
    have ih := substW_none n
    unfold substW at h
    split at h
    · next y =>
      cases h
      simp only [vin, decide_eq_false_iff_not] at hv
      simp [hv]
    all_goals try (cases h; rfl)
    all_goals first
      | cases h
      | (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
         simp only [vin] at hv
         first
           | rw [ih _ _ ha hv]
           | rw [substW_none_list ih _ _ ha hv]
           | rw [substW_none_pairs ih _ _ ha hv])
      | (split at h
         · next a' b' ha hb =>
           cases h
           simp only [vin, Bool.or_eq_false_iff] at hv
           first
             | rw [ih _ _ ha hv.1, ih _ _ hb hv.2]
             | rw [substW_none_pairs ih _ _ ha hv.1, ih _ _ hb hv.2]
             | rw [ih _ _ ha hv.1, substW_none_list ih _ _ hb hv.2]
         · cases h)
      | (split at h
         · next c' a' b' hc ha hb =>
           cases h
           simp only [vin, Bool.or_eq_false_iff] at hv
           rw [ih _ _ hc hv.1.1, ih _ _ ha hv.1.2, ih _ _ hb hv.2]
         · cases h)

/-! ## The calls and selections of a substitution -/

theorem sub2 {A B A' B' : List Id} (ha : A ⊆ A') (hb : B ⊆ B') : A ++ B ⊆ A' ++ B' :=
  List.append_subset.2 ⟨List.subset_append_of_subset_left _ ha, List.subset_append_of_subset_right _ hb⟩

theorem sub3 {A B C A' B' C' : List Id} (ha : A ⊆ A') (hb : B ⊆ B') (hc : C ⊆ C') :
    A ++ B ++ C ⊆ A' ++ B' ++ C' := sub2 (sub2 ha hb) hc

theorem subc {A A' : List Id} (y : Id) (ha : A ⊆ A') : y :: A ⊆ y :: A' :=
  List.cons_subset_cons y ha

theorem substW_ids_list {n : Nat}
    (ih : ∀ e e', substW false x w n e = some e' → callIds e ⊆ callIds e') :
    ∀ (es es' : List Expr), es.mapM (substW false x w n) = some es' → callsIds es ⊆ callsIds es'
  | [], es', h => by simp at h; subst h; exact List.Subset.refl _
  | a :: as, es', h => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some h
    exact sub2 (ih _ _ hb) (substW_ids_list ih as bs hbs)

theorem substW_ids_pairs {n : Nat}
    (ih : ∀ e e', substW false x w n e = some e' → callIds e ⊆ callIds e') :
    ∀ (ps ps' : List ExprPair), ps.mapM (substPair (substW false x w n)) = some ps' →
      callPairIds ps ⊆ callPairIds ps'
  | [], ps', h => by simp at h; subst h; exact List.Subset.refl _
  | p :: ps, ps', h => by
    obtain ⟨q, qs, hq, hqs, rfl⟩ := mapM_cons_some h
    obtain ⟨k, v, k', v', rfl, rfl, hk, hv'⟩ := substPair_spec hq
    exact sub3 (ih _ _ hk) (ih _ _ hv') (substW_ids_pairs ih ps qs hqs)

/-- A substitution keeps the calls and the selections of the expression. -/
theorem substW_ids : ∀ (n : Nat) (e e' : Expr), substW false x w n e = some e' → callIds e ⊆ callIds e'
  | 0, _, _, h => by simp [substW] at h
  | n + 1, e, e', h => by
    have ih := substW_ids n
    unfold substW at h
    split at h
    · simp [callIds]
    all_goals try (cases h; exact List.Subset.refl _)
    all_goals first
      | cases h
      | (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
         simp only [callIds]
         first
           | exact ih _ _ ha
           | exact subc _ (substW_ids_list ih _ _ ha)
           | exact substW_ids_list ih _ _ ha
           | exact subc _ (ih _ _ ha)
           | exact substW_ids_pairs ih _ _ ha)
      | (split at h
         · next a' b' ha hb =>
           cases h
           simp only [callIds]
           first
             | exact sub2 (ih _ _ ha) (ih _ _ hb)
             | exact sub2 (substW_ids_pairs ih _ _ ha) (ih _ _ hb)
             | exact sub2 (ih _ _ ha) (substW_ids_list ih _ _ hb)
         · cases h)
      | (split at h
         · next c' a' b' hc ha hb =>
           cases h
           simp only [callIds]
           exact sub3 (ih _ _ hc) (ih _ _ ha) (ih _ _ hb)
         · cases h)

theorem sup2 {A B A' B' W : List Id} (ha : A' ⊆ A ++ W) (hb : B' ⊆ B ++ W) : A' ++ B' ⊆ A ++ B ++ W := by
  intro i hi
  simp only [List.mem_append] at hi ⊢
  rcases hi with hi | hi
  · rcases List.mem_append.1 (ha hi) with h | h <;> simp [h]
  · rcases List.mem_append.1 (hb hi) with h | h <;> simp [h]

theorem sup3 {A B C A' B' C' W : List Id} (ha : A' ⊆ A ++ W) (hb : B' ⊆ B ++ W) (hc : C' ⊆ C ++ W) :
    A' ++ B' ++ C' ⊆ A ++ B ++ C ++ W := sup2 (sup2 ha hb) hc

theorem supc {A A' W : List Id} (y : Id) (ha : A' ⊆ A ++ W) : y :: A' ⊆ y :: A ++ W := by
  intro i hi
  rcases List.mem_cons.1 hi with rfl | hi
  · simp
  · rcases List.mem_append.1 (ha hi) with h | h <;> simp [h]

theorem substW_ids'_list {n : Nat}
    (ih : ∀ e e', substW false x w n e = some e' → callIds e' ⊆ callIds e ++ callIds w) :
    ∀ (es es' : List Expr), es.mapM (substW false x w n) = some es' →
      callsIds es' ⊆ callsIds es ++ callIds w
  | [], es', h => by simp at h; subst h; simp [callsIds]
  | a :: as, es', h => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some h
    exact sup2 (ih _ _ hb) (substW_ids'_list ih as bs hbs)

theorem substW_ids'_pairs {n : Nat}
    (ih : ∀ e e', substW false x w n e = some e' → callIds e' ⊆ callIds e ++ callIds w) :
    ∀ (ps ps' : List ExprPair), ps.mapM (substPair (substW false x w n)) = some ps' →
      callPairIds ps' ⊆ callPairIds ps ++ callIds w
  | [], ps', h => by simp at h; subst h; simp [callPairIds]
  | p :: ps, ps', h => by
    obtain ⟨q, qs, hq, hqs, rfl⟩ := mapM_cons_some h
    obtain ⟨k, v, k', v', rfl, rfl, hk, hv'⟩ := substPair_spec hq
    exact sup3 (ih _ _ hk) (ih _ _ hv') (substW_ids'_pairs ih ps qs hqs)

/-- The calls and the selections of a substitution are those of the expression and of what it puts in. -/
theorem substW_ids' : ∀ (n : Nat) (e e' : Expr), substW false x w n e = some e' →
    callIds e' ⊆ callIds e ++ callIds w
  | 0, _, _, h => by simp [substW] at h
  | n + 1, e, e', h => by
    have ih := substW_ids' n
    unfold substW at h
    split at h
    · next y =>
      cases h
      split <;> simp [callIds]
    all_goals try (cases h; simp [callIds])
    all_goals first
      | cases h
      | (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
         simp only [callIds]
         first
           | exact ih _ _ ha
           | exact supc _ (substW_ids'_list ih _ _ ha)
           | exact substW_ids'_list ih _ _ ha
           | exact supc _ (ih _ _ ha)
           | exact substW_ids'_pairs ih _ _ ha)
      | (split at h
         · next a' b' ha hb =>
           cases h
           simp only [callIds]
           first
             | exact sup2 (ih _ _ ha) (ih _ _ hb)
             | exact sup2 (substW_ids'_pairs ih _ _ ha) (ih _ _ hb)
             | exact sup2 (ih _ _ ha) (substW_ids'_list ih _ _ hb)
         · cases h)
      | (split at h
         · next c' a' b' hc ha hb =>
           cases h
           simp only [callIds]
           exact sup3 (ih _ _ hc) (ih _ _ ha) (ih _ _ hb)
         · cases h)

theorem substW_some_list {n : Nat}
    (ih : ∀ e e', substW false x w n e = some e' → vin x e = true → callIds w ⊆ callIds e') :
    ∀ (es es' : List Expr), es.mapM (substW false x w n) = some es' → vinL x es = true →
      callIds w ⊆ callsIds es'
  | [], es', h, hv => by simp [vinL] at hv
  | a :: as, es', h, hv => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some h
    simp only [vinL, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · exact List.subset_append_of_subset_left _ (ih _ _ hb hv)
    · exact List.subset_append_of_subset_right _ (substW_some_list ih as bs hbs hv)

theorem substW_some_pairs {n : Nat}
    (ih : ∀ e e', substW false x w n e = some e' → vin x e = true → callIds w ⊆ callIds e') :
    ∀ (ps ps' : List ExprPair), ps.mapM (substPair (substW false x w n)) = some ps' → vinP x ps = true →
      callIds w ⊆ callPairIds ps'
  | [], ps', h, hv => by simp [vinP] at hv
  | p :: ps, ps', h, hv => by
    obtain ⟨q, qs, hq, hqs, rfl⟩ := mapM_cons_some h
    obtain ⟨k, v, k', v', rfl, rfl, hk, hv'⟩ := substPair_spec hq
    simp only [vinP, Bool.or_eq_true] at hv
    simp only [callPairIds]
    rcases hv with (hv | hv) | hv
    · exact List.subset_append_of_subset_left _ (List.subset_append_of_subset_left _ (ih _ _ hk hv))
    · exact List.subset_append_of_subset_left _ (List.subset_append_of_subset_right _ (ih _ _ hv' hv))
    · exact List.subset_append_of_subset_right _ (substW_some_pairs ih ps qs hqs hv)

/-- A substitution of a variable that occurs has the calls and the selections of what it puts in. -/
theorem substW_some : ∀ (n : Nat) (e e' : Expr), substW false x w n e = some e' → vin x e = true →
    callIds w ⊆ callIds e'
  | 0, _, _, h, _ => by simp [substW] at h
  | n + 1, e, e', h, hv => by
    have ih := substW_some n
    unfold substW at h
    split at h
    · next y =>
      cases h
      simp only [vin, decide_eq_true_eq] at hv
      simp [hv]
    all_goals try (cases h; simp [vin] at hv)
    all_goals first
      | cases h
      | (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
         simp only [vin] at hv
         simp only [callIds]
         first
           | exact ih _ _ ha hv
           | exact List.subset_cons_of_subset _ (substW_some_list ih _ _ ha hv)
           | exact substW_some_list ih _ _ ha hv
           | exact List.subset_cons_of_subset _ (ih _ _ ha hv)
           | exact substW_some_pairs ih _ _ ha hv)
      | (split at h
         · next a' b' ha hb =>
           cases h
           simp only [vin, Bool.or_eq_true] at hv
           simp only [callIds]
           rcases hv with hv | hv
           · first
               | exact List.subset_append_of_subset_left _ (ih _ _ ha hv)
               | exact List.subset_append_of_subset_left _ (substW_some_pairs ih _ _ ha hv)
           · first
               | exact List.subset_append_of_subset_right _ (ih _ _ hb hv)
               | exact List.subset_append_of_subset_right _ (substW_some_list ih _ _ hb hv)
         · cases h)
      | (split at h
         · next c' a' b' hc ha hb =>
           cases h
           simp only [vin, Bool.or_eq_true] at hv
           simp only [callIds]
           rcases hv with (hv | hv) | hv
           · exact List.subset_append_of_subset_left _
               (List.subset_append_of_subset_left _ (ih _ _ hc hv))
           · exact List.subset_append_of_subset_left _
               (List.subset_append_of_subset_right _ (ih _ _ ha hv))
           · exact List.subset_append_of_subset_right _ (ih _ _ hb hv)
         · cases h)

theorem substW_ok_list {n : Nat} {x' : Id} {w' : Expr}
    (ih : ∀ e e', substW false x w n e = some e' → (substW false x' w' n e).isSome = true) :
    ∀ (es es' : List Expr), es.mapM (substW false x w n) = some es' →
      (es.mapM (substW false x' w' n)).isSome = true
  | [], _, _ => rfl
  | a :: as, es', h => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some h
    obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.1 (ih _ _ hb)
    obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.1 (substW_ok_list ih as bs hbs)
    simp [hb2, hbs2]

theorem substW_ok_pairs {n : Nat} {x' : Id} {w' : Expr}
    (ih : ∀ e e', substW false x w n e = some e' → (substW false x' w' n e).isSome = true) :
    ∀ (ps ps' : List ExprPair), ps.mapM (substPair (substW false x w n)) = some ps' →
      (ps.mapM (substPair (substW false x' w' n))).isSome = true
  | [], _, _ => rfl
  | p :: ps, ps', h => by
    obtain ⟨q, qs, hq, hqs, rfl⟩ := mapM_cons_some h
    obtain ⟨k, v, k', v', rfl, rfl, hk, hv'⟩ := substPair_spec hq
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.1 (ih _ _ hk)
    obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.1 (ih _ _ hv')
    obtain ⟨qs2, hqs2⟩ := Option.isSome_iff_exists.1 (substW_ok_pairs ih ps qs hqs)
    simp [substPair, hk2, hv2, hqs2]

/-- Where one substitution has a result, so has any other, of any variable. -/
theorem substW_ok (x' : Id) (w' : Expr) : ∀ (n : Nat) (e e' : Expr), substW false x w n e = some e' →
    (substW false x' w' n e).isSome = true
  | 0, _, _, h => by simp [substW] at h
  | n + 1, e, e', h => by
    have ih := substW_ok x' w' n
    unfold substW at h
    split at h
    all_goals try (cases h; rw [substW]; rfl)
    all_goals try (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
                   rw [substW]; simpa using ih _ _ ha)
    all_goals try (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
                   rw [substW]; simpa using substW_ok_list ih _ _ ha)
    all_goals try (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
                   rw [substW]; simpa using substW_ok_pairs ih _ _ ha)
    all_goals try (split at h
                   · rename_i ha hb
                     obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.1 (ih _ _ ha)
                     obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.1 (substW_ok_list ih _ _ hb)
                     rw [substW]; simp [ha2, hb2]
                   · cases h)
    all_goals try (split at h
                   · rename_i ha hb
                     obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.1 (substW_ok_pairs ih _ _ ha)
                     obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.1 (ih _ _ hb)
                     rw [substW]; simp [ha2, hb2]
                   · cases h)
    all_goals first
      | cases h
      | (split at h
         · rename_i ha hb
           first
             | (obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.1 (ih _ _ ha)
                obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.1 (ih _ _ hb)
                rw [substW]; simp [ha2, hb2])
         · cases h)
      | (split at h
         · rename_i hc ha hb
           obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.1 (ih _ _ hc)
           obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.1 (ih _ _ ha)
           obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.1 (ih _ _ hb)
           rw [substW]; simp [hc2, ha2, hb2]
         · cases h)

end

/-! ## The calls and selections of `SameBody.norm` -/

theorem callsIds_append : ∀ (es fs : List Expr), callsIds (es ++ fs) = callsIds es ++ callsIds fs
  | [], _ => rfl
  | e :: es, fs => by simp [callsIds, callsIds_append es fs]

theorem callsIds_conjs (e : Expr) : callsIds (Inox.SameBody.conjs e) = callIds e := by
  cases e <;> simp [Inox.SameBody.conjs, callsIds, callIds]

theorem callsIds_disjs (e : Expr) : callsIds (Inox.SameBody.disjs e) = callIds e := by
  cases e <;> simp [Inox.SameBody.disjs, callsIds, callIds]

theorem callsIds_flatMap {f : Expr → List Expr} {g : Expr → Expr} (hf : ∀ e, callsIds (f e) = callIds e) :
    ∀ es : List Expr, callsIds (es.flatMap fun a => f (g a)) = callsIds (es.map g)
  | [] => rfl
  | e :: es => by simp [List.flatMap_cons, callsIds_append, hf, callsIds_flatMap hf es, callsIds]

theorem callsIds_map {g : Expr → Expr} {R : List Id → List Id → Prop} (hR : ∀ {A B C D}, R A B → R C D → R (A ++ C) (B ++ D))
    (h0 : R [] []) : ∀ es : List Expr, (∀ e ∈ es, R (callIds e) (callIds (g e))) →
      R (callsIds es) (callsIds (es.map g))
  | [], _ => h0
  | e :: es, h => by
    simp only [callsIds, List.map_cons]
    exact hR (h e List.mem_cons_self) (callsIds_map hR h0 es fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- `norm` keeps the calls and the selections of the expression, and adds none. -/
theorem norm_ids : ∀ (n : Nat) (Γ : List Id) (e : Expr),
    callIds e ⊆ callIds (Inox.SameBody.norm n Γ e) ∧ callIds (Inox.SameBody.norm n Γ e) ⊆ callIds e
  | 0, _, e => by simp [Inox.SameBody.norm]
  | n + 1, Γ, e => by
    have ih := norm_ids n
    have hmap : ∀ (Γ : List Id) (es : List Expr), callsIds es ⊆ callsIds (es.map (Inox.SameBody.norm n Γ)) ∧
        callsIds (es.map (Inox.SameBody.norm n Γ)) ⊆ callsIds es := fun Γ es =>
      callsIds_map (R := fun A B => A ⊆ B ∧ B ⊆ A) (fun h1 h2 => ⟨sub2 h1.1 h2.1, sub2 h1.2 h2.2⟩)
        ⟨List.Subset.refl _, List.Subset.refl _⟩ es fun e _ => ih Γ e
    unfold Inox.SameBody.norm
    split
    · next x v b =>
      have hv := ih Γ v
      split
      · next y hy =>
        rw [hy] at hv
        have hv0 : callIds v = [] := List.subset_nil.1 (by simpa [callIds] using hv.1)
        split
        · rename_i b' _ hb
          have h1 := substW_ids _ _ _ hb
          have h2 := substW_ids' _ _ _ hb
          simp only [callIds, List.append_nil] at h2
          have hb' := ih Γ b'
          simp only [callIds, hv0, List.nil_append]
          exact ⟨List.Subset.trans h1 hb'.1, List.Subset.trans hb'.2 h2⟩
        · simp only [callIds, hv0, List.nil_append]
          exact ih _ b
      · simp only [callIds]
        exact ⟨sub2 hv.1 (ih _ b).1, sub2 hv.2 (ih _ b).2⟩
    · next p b => simp only [callIds]; exact ⟨sub2 (ih Γ p).1 (ih Γ b).1, sub2 (ih Γ p).2 (ih Γ b).2⟩
    · next a => simp only [callIds]; exact ih Γ a
    · next a b => simp only [callIds]; exact ⟨sub2 (ih Γ a).1 (ih Γ b).1, sub2 (ih Γ a).2 (ih Γ b).2⟩
    · next es => simp only [callIds, callsIds_flatMap callsIds_conjs]; exact hmap Γ es
    · next es => simp only [callIds, callsIds_flatMap callsIds_disjs]; exact hmap Γ es
    · next a b =>
      simp only [callIds, callsIds_append, callsIds_disjs]
      exact ⟨sub2 (ih Γ a).1 (ih Γ b).1, sub2 (ih Γ a).2 (ih Γ b).2⟩
    · next c a b =>
      have hc := ih Γ c
      have ha := ih Γ a
      have hb := ih Γ b
      dsimp only
      generalize Inox.SameBody.norm n Γ c = c' at hc ⊢
      generalize Inox.SameBody.norm n Γ a = a' at ha ⊢
      generalize Inox.SameBody.norm n Γ b = b' at hb ⊢
      split <;> (try split) <;>
        simp only [callIds, callsIds, callsIds_append, callsIds_conjs, callsIds_disjs, List.subset_def,
          List.mem_append, List.not_mem_nil] at ha hb hc ⊢ <;> aesop
    · next c tps es => simp only [callIds]; exact hmap Γ es
    · next f tps es => simp only [callIds]; exact ⟨subc _ (hmap Γ es).1, subc _ (hmap Γ es).2⟩
    · exact ⟨List.Subset.refl _, List.Subset.refl _⟩

/-! ## Bindings of variables that don't occur -/

theorem le_sum_mem : ∀ {L : List Nat} {a : Nat}, a ∈ L → a ≤ L.sum
  | b :: L, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum_mem h; simp; omega

theorem exists_fresh (L : List Id) : ∃ q : Id, q ∉ L := by
  refine ⟨String.ofList (List.replicate ((L.map String.length).sum + 1) 'a'), fun h => ?_⟩
  have h1 := le_sum_mem (List.mem_map_of_mem (f := String.length) h)
  simp at h1

/-- The variables of bindings. -/
def bnames : List Binding → List Id
  | [] => []
  | .Binding y _ :: bs => y :: bnames bs

theorem lookup_snoc_ne {q y : Id} {u : Value} (hy : y ≠ q) :
    ∀ bs : List Binding, lookup_var (bs ++ [.Binding q u]) y = lookup_var bs y
  | [] => by simp [lookup_var, hy]
  | .Binding x v :: bs => by
    simp only [List.cons_append, lookup_var]
    split
    · rfl
    · exact lookup_snoc_ne hy bs

theorem lookup_snoc_eq {q : Id} {u : Value} : ∀ bs : List Binding, q ∉ bnames bs →
    lookup_var (bs ++ [.Binding q u]) q = .Ok u
  | [], _ => by simp [lookup_var]
  | .Binding x v :: bs, h => by
    simp only [bnames, List.mem_cons, not_or] at h
    simp only [List.cons_append, lookup_var, h.1, dite_false]
    exact lookup_snoc_eq bs h.2

theorem lookup_not_mem {q : Id} : ∀ bs : List Binding, q ∉ bnames bs → lookup_var bs q = .Stuck
  | [], _ => rfl
  | .Binding x v :: bs, h => by
    simp only [bnames, List.mem_cons, not_or] at h
    simp only [lookup_var, h.1, dite_false]
    exact lookup_not_mem bs h.2

/-- A binding at the end of the environment of a variable that isn't free in `e` doesn't change it. -/
theorem feval_snoc {G : Graph} {O : Oracle} {P : Program} {e : Expr} {q : Id} (hq : q ∉ Inox.Rules.exprIds e)
    (u : Value) (fuel : Int) (tys : List TypeBinding) (bs : List Binding) :
    feval G O P fuel (.Env tys (bs ++ [.Binding q u])) e = feval G O P fuel (.Env tys bs) e :=
  Inox.FLocal.feval_local (fun y hy => lookup_snoc_ne
    (fun h : y = q => hq (by subst h; exact Inox.Rules.occurs_free_mem_exprIds _ e hy)) bs) fuel

/-- **The binding of a variable that doesn't occur doesn't change the value**, of an expression without
binders (one that a substitution takes). -/
theorem feval_drop {G : Graph} {O : Oracle} {P : Program} {z : Id} {e : Expr} (hv : vin z e = false)
    {w e' : Expr} {N : Nat} (hs : substW false z w N e = some e') (fuel : Int) (tys : List TypeBinding)
    (u : Value) (bs : List Binding) :
    feval G O P fuel (.Env tys (.Binding z u :: bs)) e = feval G O P fuel (.Env tys bs) e := by
  obtain ⟨q, hq⟩ := exists_fresh (z :: Inox.Rules.exprIds e ++ bnames bs)
  simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at hq
  obtain ⟨hqz, hqe, hqb⟩ := hq
  obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.1 (substW_ok z (.Variable q) N e e' hs)
  have e2e := substW_none N e e2 he2 hv
  subst e2
  have key := Inox.Simplified.subst_eval_gen (As := asmC G O P) (Gs := G) (O := O) (P := P)
    (x := z) (w := .Variable q) (fuel := fuel)
    (env' := .Env tys (.Binding z u :: bs ++ [.Binding q u])) (env := .Env tys (bs ++ [.Binding q u]))
    rfl (fun y => ?_) N e e he2
  · rw [← feval_snoc hqe u fuel tys bs, ← key]
    exact (feval_snoc (bs := .Binding z u :: bs) hqe u fuel tys).symm
  · by_cases hy : y = z
    · subst hy
      simp [fevalA, env_vars, lookup_var, lookup_snoc_eq bs hqb]
    · simp only [hy, ite_false, fevalA, env_vars, List.cons_append, lookup_var, dite_false]

/-! ## Bodies whose results are of primitive kinds -/

open Inox.Prim (PrimK PrimOp)
open Inox.Quotient (HasE fieldTys)
open Inox.Semantics.Intended (resolveT resolveA)

/-- What a check knows of the values of an expression: they are of a primitive kind, or values of
datatypes of their types (`HasE`). -/
inductive Kd where
  | prim (k : PrimK)
  | adt
deriving DecidableEq

/-- The values of a `Kd`. -/
def KHas (O : Oracle) (P : Program) : Kd → Value → Prop
  | .prim k, v => k.Has v
  | .adt, v => ∃ s tps, HasE O P (.ADTType s tps) v

/-- The `Kd` of the values of a declared type, where the check knows one. -/
def tyKd : Ty → Option Kd
  | .IntegerType => some (.prim .int)
  | .BooleanType => some (.prim .bool)
  | .ADTType _ _ => some .adt
  | _ => none

/-- The types of the fields named `f` of the constructors `cs`. -/
def fieldTysNamed (cs : List Constructor) (f : Id) : List Ty :=
  cs.flatMap fun | .Constructor _ _ fs => fs.filterMap fun | .Param g T => if g = f then some T else none

/-- The `Kd` of the fields named `f`, where all of them have it. -/
def fieldKd (cs : List Constructor) (f : Id) : Option Kd :=
  match fieldTysNamed cs f with
  | [] => none
  | T :: Ts => (tyKd T).bind fun k => if (T :: Ts).all (tyKd · == some k) then some k else none

/-- What the check knows of a variable. -/
def lookK : List (Id × Option Kd) → Id → Option Kd
  | [], _ => none
  | (x, k) :: Γ, y => if x = y then k else lookK Γ y

/-- What the check knows of the parameters of a function. -/
def paramsK (ps : List Id) (pts : List Ty) : List (Id × Option Kd) := ps.zip (pts.map tyKd)

/-- The `Kd` of the results of `e`, where the variables are as `Γ` says and the functions `S` have results
of the `Kd`s of their result types: literals, sums and differences of such, lets, conditionals and
assumptions of such, fields of datatypes that aren't representations, and calls of functions of `S` that
aren't read functions, on arguments of the `Kd`s of the types of their parameters. -/
def kd (P : Program) (S : List Id) : Nat → List (Id × Option Kd) → Expr → Option Kd
  | 0, _, _ => none
  | n + 1, Γ, e =>
    match e with
    | .Variable y => lookK Γ y
    | .IntegerLiteral _ => some (.prim .int)
    | .BooleanLiteral _ => some (.prim .bool)
    | .Plus a b | .Minus a b | .Times a b =>
      match kd P S n Γ a, kd P S n Γ b with
      | some (.prim k), some (.prim k') => if k = k' then some (.prim k) else none
      | _, _ => none
    | .Let x v b => kd P S n ((x, kd P S n Γ v) :: Γ) b
    | .Assume _ b => kd P S n Γ b
    | .IfExpr _ a b =>
      match kd P S n Γ a, kd P S n Γ b with
      | some k, some k' => if k = k' then some k else none
      | _, _ => none
    | .ADTSelector a f =>
      if kd P S n Γ a = some .adt ∧ Inox.Quotient.isRepB P f = false then fieldKd (Inox.Quotient.ctors P) f
      else none
    | .FunctionInvocation f _ args =>
      if S.contains f ∧ (Inox.Quotient.readB P f).isNone then
        match lookup_fun (Inox.Quotient.funs P) f with
        | .Ok (.FunDef _ _ _ pts r _) =>
          if (args.zip pts).all (fun p => match tyKd p.2 with
              | none => true
              | some k => kd P S n Γ p.1 == some k) then tyKd r else none
        | _ => none
      else none
    | _ => none

section Sound
variable {O : Oracle} {P : Program}

theorem select_field_get {f : Id} {x : Value} : ∀ {fields : List Param} {vs : List Value},
    select_field fields vs f = .Ok x → ∃ (i : Nat) (T : Ty), fields[i]? = some (Param.Param f T) ∧ vs[i]? = some x
  | [], _, h => by simp [select_field] at h
  | .Param g T :: fs, [], h => by simp [select_field] at h
  | .Param g T :: fs, v :: vs, h => by
    rw [select_field] at h
    split at h
    · next hg => cases h; subst hg; exact ⟨0, T, rfl, rfl⟩
    · obtain ⟨i, T', h1, h2⟩ := select_field_get h
      exact ⟨i + 1, T', by simpa using h1, by simpa using h2⟩

theorem fieldTys_get {tenv : List TypeBinding} {f : Id} {T : Ty} : ∀ {fields : List Param} {i : Nat},
    fields[i]? = some (.Param f T) →
      (erase_all (resolveA tenv (param_types fields)))[i]? = some (erase (resolveT tenv T))
  | [], _, h => by simp at h
  | .Param g U :: fs, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Param.Param.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [param_types, resolveA]
  | .Param g U :: fs, i + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [param_types, resolveA, fieldTys_get h]

theorem zip_get {H : Ty → Value → Prop} : ∀ {vs : List Value} {ts : List Ty} {i : Nat} {x : Value} {t : Ty},
    (∀ p ∈ vs.zip ts, H p.2 p.1) → vs[i]? = some x → ts[i]? = some t → H t x
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | v :: vs, t :: ts, 0, x, u, hz, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact hz (v, t) List.mem_cons_self
  | v :: vs, t :: ts, i + 1, x, u, hz, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    exact zip_get (fun p hp => hz p (List.mem_cons_of_mem _ hp)) h1 h2

theorem fieldTysNamed_mem {cs : List Constructor} {f c s : Id} {fs : List Param} {T : Ty}
    (hc : Constructor.Constructor c s fs ∈ cs) (hf : Param.Param f T ∈ fs) : T ∈ fieldTysNamed cs f := by
  simp only [fieldTysNamed, List.mem_flatMap]
  refine ⟨_, hc, ?_⟩
  simp only [List.mem_filterMap]
  exact ⟨_, hf, by simp⟩

theorem fieldKd_mem {cs : List Constructor} {f : Id} {k : Kd} (h : fieldKd cs f = some k) :
    ∀ T ∈ fieldTysNamed cs f, tyKd T = some k := by
  unfold fieldKd at h
  split at h
  · cases h
  · next T Ts hT =>
    rw [hT]
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨k', hk', h⟩ := h
    split at h
    · next ha =>
      cases h
      intro U hU
      simpa using List.all_eq_true.1 ha U hU
    · cases h

theorem hasE_int {x : Value} (h : HasE O P .IntegerType x) : ∃ n, x = .IntV n := by
  cases h with
  | prim h => cases x <;> simp at h; exact ⟨_, rfl⟩

theorem hasE_bool {x : Value} (h : HasE O P .BooleanType x) : ∃ b, x = .BoolV b := by
  cases h with
  | prim h => cases x <;> simp at h; exact ⟨_, rfl⟩

theorem kHas_of_hasE {T : Ty} {k : Kd} (hk : tyKd T = some k) {tenv : List TypeBinding} {x : Value}
    (h : HasE O P (erase (resolveT tenv T)) x) : KHas O P k x := by
  cases T <;> simp only [tyKd, Option.some.injEq, reduceCtorEq] at hk <;> subst hk
  · simp only [resolveT, erase] at h
    exact hasE_int h
  · simp only [resolveT, erase] at h
    exact hasE_bool h
  · simp only [resolveT, erase] at h
    exact ⟨_, _, h⟩

/-- A field of a value of a datatype has the `Kd` of the fields of its name. -/
theorem kHas_field {va x : Value} {f : Id} {k : Kd} (ha : KHas O P .adt va)
    (hs : selectField P va f = .Ok x) (hk : fieldKd (Inox.Quotient.ctors P) f = some k) : KHas O P k x := by
  obtain ⟨s, tps, ha⟩ := ha
  cases ha with
  | prim h => simp at h
  | @adt s c tps ts vs hcs hft hl hz _ =>
    cases P with
    | Program fs cs ss is eqm ft =>
    simp only [selectField] at hs
    simp only [fieldTys] at hft
    split at hs
    · next c' s' fields hlk =>
      rw [hlk] at hft
      simp only at hft
      split at hft
      · next tparams _ _ _ =>
        cases hft
        obtain ⟨i, T, h1, h2⟩ := select_field_get hs
        have hT := fieldTys_get (tenv := bind_types tparams tps []) h1
        have hx := zip_get hz h2 hT
        have hmem := (Inox.Simplified.lookup_ctor_mem hlk).1
        exact kHas_of_hasE (fieldKd_mem hk T (fieldTysNamed_mem hmem (List.mem_of_getElem? h1))) hx
      · cases hft
    · cases hs
    · cases hs

/-- The variables have values of the `Kd`s that `Γ` gives them. -/
def EnvOk (O : Oracle) (P : Program) (Γ : List (Id × Option Kd)) (env : Env) : Prop :=
  ∀ y k, lookK Γ y = some k → ∃ v, lookup_var (env_vars env) y = .Ok v ∧ KHas O P k v

theorem envOkK_bind {tys : List TypeBinding} : ∀ {ps : List Id} {ts : List (Option Kd)} {vs : List Value}
    {bs : List Binding}, bind_all ps vs = .Ok bs →
    (∀ (i : Nat) k v, ts[i]? = some (some k) → vs[i]? = some v → KHas O P k v) →
      EnvOk O P (ps.zip ts) (.Env tys bs)
  | [], _, _, _, _, _ => fun y k h => by simp [lookK] at h
  | _ :: _, [], _, _, _, _ => fun y k h => by simp [lookK] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [bind_all] at h
  | x :: ps, t :: ts, v :: vs, bs, h, hk => by
    rw [bind_all] at h
    split at h <;> cases h
    next bs' hb =>
    intro y k hy
    simp only [List.zip_cons_cons, lookK] at hy
    by_cases e : x = y
    · subst e
      simp only [ite_true] at hy
      subst hy
      exact ⟨v, by simp [env_vars, lookup_var], hk 0 k v rfl rfl⟩
    · simp only [e, ite_false] at hy
      obtain ⟨w, h1, h2⟩ := envOkK_bind (tys := tys) hb (fun i k v h1 h2 => hk (i + 1) k v h1 h2) y k hy
      refine ⟨w, ?_, h2⟩
      simp only [env_vars, lookup_var] at h1 ⊢
      rw [dite_eq_right_iff.2 (fun h => absurd h (Ne.symm e))]
      exact h1

theorem listA_get {A : Asm} {G : Graph} {fuel : Int} {env : Env} : ∀ {args : List Expr} {vs : List Value}
    {i : Nat} {v : Value}, feval_listA A G O P fuel env args = .Ok vs → vs[i]? = some v →
      ∃ a, args[i]? = some a ∧ fevalA A G O P fuel env a = .Ok v
  | [], vs, i, v, h, hv => by
    rw [Inox.Prim.listA_nil] at h; subst h; simp at hv
  | a :: as, vs, i, v, h, hv => by
    obtain ⟨w, ws, h1, h2, rfl⟩ := Inox.Prim.listA_cons.1 h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv; exact ⟨a, rfl, h1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hv
      obtain ⟨b, hb, hb'⟩ := listA_get h2 hv
      exact ⟨b, by simpa using hb, hb'⟩

theorem listA_length {A : Asm} {G : Graph} {fuel : Int} {env : Env} : ∀ {args : List Expr} {vs : List Value},
    feval_listA A G O P fuel env args = .Ok vs → vs.length = args.length
  | [], vs, h => by rw [Inox.Prim.listA_nil] at h; subst h; rfl
  | a :: as, vs, h => by
    obtain ⟨w, ws, -, h2, rfl⟩ := Inox.Prim.listA_cons.1 h
    simp [listA_length h2]

theorem zip_all_get {α β : Type} {p : α × β → Bool} : ∀ {as : List α} {bs : List β} {i : Nat} {a : α} {b : β},
    (as.zip bs).all p = true → as[i]? = some a → bs[i]? = some b → p (a, b) = true
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | x :: as, y :: bs, 0, a, b, h, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact h.1
  | x :: as, y :: bs, i + 1, a, b, h, h1, h2 => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact zip_all_get h.2 (by simpa using h1) (by simpa using h2)

/-- What the check asks of the functions `S`: each has a body of the `Kd` of its result type, where its
parameters are of the `Kd`s of their types. -/
def FunsKd (P : Program) (S : List Id) (N : Nat) : Prop :=
  ∀ f ∈ S, ∃ g tps ps pts r body, lookup_fun (Inox.Quotient.funs P) f = .Ok (.FunDef g tps ps pts r body) ∧
    kd P S N (paramsK ps pts) body = tyKd r

/-- **The results of an expression are of the `Kd` that the check gives them**, on any graph that answers
neither the functions `S` nor the selections of the fields that aren't representations. -/
theorem kd_sound {A : Asm} {G : Graph} {S : List Id} {N : Nat} (hG : ∀ f ∈ S, G f = none)
    (hGs : ∀ f, Inox.Quotient.isRepB P f = false → G.sel f = none) (hS : FunsKd P S N) :
    ∀ (m : Nat) (fuel : Int), fuel.toNat ≤ m → ∀ (n : Nat) Γ env e k v, kd P S n Γ e = some k →
      EnvOk O P Γ env → fevalA A G O P fuel env e = .Ok v → KHas O P k v := by
  intro m
  induction m with
  | zero => ?_
  | succ m ihm => ?_
  all_goals
    intro fuel hfuel n
    induction n with
    | zero => intro Γ env e k v hk; simp [kd] at hk
    | succ n ih =>
      intro Γ env e k v hk hΓ hv
      unfold kd at hk
      split at hk
      · next y =>
        simp only [fevalA] at hv
        obtain ⟨w, hw, hk'⟩ := hΓ y k hk
        rw [hw] at hv; cases hv; exact hk'
      · cases hk; simp only [fevalA] at hv; cases hv; exact ⟨_, rfl⟩
      · cases hk; simp only [fevalA] at hv; cases hv; exact ⟨_, rfl⟩
      all_goals try
        (rename_i a b
         split at hk
         · rename_i k1 k2 ha hb
           split at hk
           · next hkk =>
             subst hkk
             cases hk
             have hp := PrimOp.plus (k := k1) a b a b
             obtain ⟨ws, hws⟩ := Inox.Prim.primOp_args hp hv
             obtain ⟨wa, ws', h1, h2, rfl⟩ := Inox.Prim.listA_cons.1 hws
             obtain ⟨wb, ws'', h3, h4, rfl⟩ := Inox.Prim.listA_cons.1 h2
             rw [Inox.Prim.listA_nil] at h4
             subst h4
             exact Inox.Prim.primOp_has hp hws
               ⟨ih _ _ _ _ _ ha hΓ h1, ih _ _ _ _ _ hb hΓ h3, trivial⟩ hv
           · cases hk
         · cases hk)
      all_goals try
        (rename_i a b
         split at hk
         · rename_i k1 k2 ha hb
           split at hk
           · next hkk =>
             subst hkk
             cases hk
             have hp := PrimOp.minus (k := k1) a b a b
             obtain ⟨ws, hws⟩ := Inox.Prim.primOp_args hp hv
             obtain ⟨wa, ws', h1, h2, rfl⟩ := Inox.Prim.listA_cons.1 hws
             obtain ⟨wb, ws'', h3, h4, rfl⟩ := Inox.Prim.listA_cons.1 h2
             rw [Inox.Prim.listA_nil] at h4
             subst h4
             exact Inox.Prim.primOp_has hp hws
               ⟨ih _ _ _ _ _ ha hΓ h1, ih _ _ _ _ _ hb hΓ h3, trivial⟩ hv
           · cases hk
         · cases hk)
      all_goals try
        (rename_i a b
         split at hk
         · rename_i k1 k2 ha hb
           split at hk
           · next hkk =>
             subst hkk
             cases hk
             have hp := PrimOp.times (k := k1) a b a b
             obtain ⟨ws, hws⟩ := Inox.Prim.primOp_args hp hv
             obtain ⟨wa, ws', h1, h2, rfl⟩ := Inox.Prim.listA_cons.1 hws
             obtain ⟨wb, ws'', h3, h4, rfl⟩ := Inox.Prim.listA_cons.1 h2
             rw [Inox.Prim.listA_nil] at h4
             subst h4
             exact Inox.Prim.primOp_has hp hws
               ⟨ih _ _ _ _ _ ha hΓ h1, ih _ _ _ _ _ hb hΓ h3, trivial⟩ hv
           · cases hk
         · cases hk)
      · -- let
        rename_i x e1 b
        rw [fevalA] at hv
        split at hv
        · next vv hvv =>
          refine ih _ _ _ _ _ hk ?_ hv
          intro y k' hy
          cases env with
          | Env tys bs =>
          simp only [lookK] at hy
          by_cases e : x = y
          · subst e
            simp only [ite_true] at hy
            exact ⟨vv, by simp [env_bind, env_vars, lookup_var], ih _ _ _ _ _ hy hΓ hvv⟩
          · simp only [e, ite_false] at hy
            obtain ⟨w, h1, h2⟩ := hΓ y k' hy
            refine ⟨w, ?_, h2⟩
            simp only [env_bind, env_vars, lookup_var] at h1 ⊢
            rw [dite_eq_right_iff.2 (fun h => absurd h (Ne.symm e))]
            exact h1
        · cases hv
        · cases hv
      · -- assume
        rw [fevalA] at hv
        split at hv
        · split at hv
          · exact ih _ _ _ _ _ hk hΓ hv
          · cases hv
        · cases hv
        · cases hv
      · -- conditional
        rename_i c a b
        split at hk
        · rename_i k1 k2 ha hb
          split at hk
          · next hkk =>
            subst hkk
            cases hk
            rw [fevalA] at hv
            split at hv
            · split at hv
              · exact ih _ _ _ _ _ ha hΓ hv
              · exact ih _ _ _ _ _ hb hΓ hv
            · cases hv
            · cases hv
          · cases hk
        · cases hk
      · -- selection
        rename_i a f
        split at hk
        · next hc =>
          rw [fevalA_select] at hv
          split at hv
          · next va hva =>
            simp only [Graph.select, hGs f hc.2] at hv
            exact kHas_field (ih _ _ _ _ _ hc.1 hΓ hva) hv hk
          · cases hv
          · cases hv
        · cases hk
      · -- call
        rename_i f tps args
        split at hk
        · next hc =>
          have hfS : f ∈ S := List.contains_iff_mem.1 hc.1
          split at hk
          · next g0 tps0 ps0 pts r b0 hlk =>
            split at hk
            · next hargs =>
              rw [fevalA] at hv
              split at hv
              · next vs hvs =>
                unfold fcallA at hv
                split at hv
                · cases hv
                · next hpos =>
                  rw [hG f hfS] at hv
                  obtain ⟨g, tps1, ps, pts1, r1, body, hlk1, hbody⟩ := hS f hfS
                  cases P with
                  | Program fs cs ss is eqm ft =>
                  simp only [Inox.Quotient.funs] at hlk hlk1
                  simp only [hlk1] at hv
                  rw [hlk] at hlk1
                  cases hlk1
                  split at hv
                  · next bs hbs =>
                    first
                      | (exact absurd hfuel (by omega))
                      | (refine ihm (fuel - 1) (by omega) N _ _ _ k v (hbody.trans hk) ?_ hv
                         refine envOkK_bind hbs fun i k0 v0 h1 h2 => ?_
                         simp only [List.getElem?_map, Option.map_eq_some_iff] at h1
                         obtain ⟨t, ht, hk0⟩ := h1
                         obtain ⟨a, ha, hav⟩ := listA_get hvs h2
                         have := zip_all_get hargs ha ht
                         simp only [hk0, beq_iff_eq] at this
                         exact ih _ _ _ _ _ this hΓ hav)
                  · cases hv
                  · cases hv
              · cases hv
              · cases hv
            · cases hk
          · cases hk
        · cases hk
      · cases hk
end Sound
/-! ## The reads of the body that the solver reads -/

theorem readNamed_ids {P : Program} : ∀ {rs : NamedReads} {e e' : Expr}, readNamed P rs e = some e' →
    callIds e ⊆ callIds e'
  | [], e, e', h => by cases h; exact List.Subset.refl _
  | ((z, x, g), tps) :: rs, e, e', h => by
    simp only [readNamed, Option.bind_eq_some_iff] at h
    obtain ⟨e1, h1, h2⟩ := h
    exact List.Subset.trans (substW_ids 1000 e e1 h1) (readNamed_ids h2)

/-- The reads change nothing, or the body that the solver reads selects or calls one of their
fields or functions. -/
theorem readNamed_cases {P : Program} : ∀ {rs : NamedReads} {e e' : Expr}, readNamed P rs e = some e' →
    (e' = e ∧ ∀ r ∈ rs, vin r.1.1 e = false ∧ ∃ w N e2, substW false r.1.1 w N e = some e2) ∨
      ∃ r ∈ rs, r.1.2.2 ∈ callIds e'
  | [], e, e', h => by cases h; exact .inl ⟨rfl, by simp⟩
  | ((z, x, g), tps) :: rs, e, e', h => by
    simp only [readNamed, Option.bind_eq_some_iff] at h
    obtain ⟨e1, h1, h2⟩ := h
    cases hv : vin z e
    · have e1e := substW_none 1000 e e1 h1 hv
      subst e1e
      rcases readNamed_cases h2 with ⟨he, hall⟩ | ⟨r, hr, hg⟩
      · refine .inl ⟨he, fun r hr => ?_⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨hv, _, _, _, h1⟩
        · exact hall r hr
      · exact .inr ⟨r, .tail _ hr, hg⟩
    · refine .inr ⟨((z, x, g), tps), .head _, readNamed_ids h2 (substW_some 1000 e e1 h1 hv ?_)⟩
      simp only [readTerm]
      split <;> simp [callIds]

theorem forall₂_mem' {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β},
    List.Forall₂ R as bs → ∀ a ∈ as, ∃ b, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons h1 h2, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, h1⟩
    · exact forall₂_mem' h2 a h

/-- The bindings of variables that don't occur don't change the value. -/
theorem feval_drops {G : Graph} {O : Oracle} {P : Program} {e : Expr} {tys : List TypeBinding} (fuel : Int) :
    ∀ {zs : List Id} {ls : List Value} {ps : List Id} {vs : List Value} {bl bs : List Binding},
    (∀ z ∈ zs, vin z e = false ∧ ∃ w N e2, substW false z w N e = some e2) →
    zs.length = ls.length → bind_all (zs ++ ps) (ls ++ vs) = .Ok bl → bind_all ps vs = .Ok bs →
      feval G O P fuel (.Env tys bl) e = feval G O P fuel (.Env tys bs) e
  | [], [], _, _, bl, bs, _, _, h1, h2 => by
    simp only [List.nil_append] at h1; rw [h1] at h2; cases h2; rfl
  | [], _ :: _, _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _, _ => by simp at h
  | z :: zs, l :: ls, ps, vs, bl, bs, hz, hlen, h1, h2 => by
    simp only [List.cons_append] at h1
    rw [bind_all] at h1
    split at h1 <;> cases h1
    rename_i bl' hb
    obtain ⟨hv, w, N, e2, hs⟩ := hz z (.head _)
    rw [feval_drop hv hs]
    exact feval_drops fuel (fun y hy => hz y (.tail _ hy)) (by simpa using hlen) hb h2

theorem bind_bound' : ∀ {params : List Id} {vs : List Value} {bs : List Binding}
    {tys : List TypeBinding}, bind_all params vs = .Ok bs → SameBody.Bound params (.Env tys bs)
  | [], _, _, _, _ => fun x hx => by cases hx
  | p :: ps, [], _, _, h => by simp [bind_all] at h
  | p :: ps, v :: vs, bs, tys, h => by
    rw [bind_all] at h
    split at h
    · rename_i bs1 h1
      cases h
      exact (bind_bound' (tys := tys) h1).bind p v
    · cases h
    · cases h

/-! ## The check -/

/-- What the check asks of a function `f` of `S`: it isn't a read function, its body reads no representation
and calls no read function, and has results of the `Kd` of its result type, which is `Int` or `Bool`. -/
def funTrivB (P : Program) (S : List Id) (N : Nat) (f : Id) : Bool :=
  (Inox.Quotient.readB P f).isNone &&
    match lookup_fun (Inox.Quotient.funs P) f with
    | .Ok (.FunDef _ _ ps pts r body) =>
      (callIds body).all (fun g => (Inox.Quotient.readB P g).isNone && !Inox.Quotient.isRepB P g) &&
        decide (kd P S N (paramsK ps pts) body = tyKd r) &&
        (decide (tyKd r = some (.prim .int)) || decide (tyKd r = some (.prim .bool)))
    | _ => false

/-- The functions `S` meet `funTrivB`. -/
def builtsOkB (P : Program) (S : List Id) : Bool := S.all (funTrivB P S 1000)

/-- **The check of `QuotientsOk.builts`**: the functions that the constraints of `R` reach meet `funTrivB`. -/
def builtsTrivB (R : InputRead) : Bool := builtsOkB R.program R.reached

theorem funTrivB_spec {P : Program} {S : List Id} {N : Nat} {f : Id} (h : funTrivB P S N f = true) :
    Inox.Quotient.readFn P f = none ∧ ∃ g tps ps pts r body k,
      lookup_fun (Inox.Quotient.funs P) f = .Ok (.FunDef g tps ps pts r body) ∧
      (∀ x ∈ callIds body, Inox.Quotient.readFn P x = none ∧ ¬ Inox.Quotient.IsRep P x) ∧
      kd P S N (paramsK ps pts) body = tyKd r ∧ tyKd r = some (.prim k) ∧ (k = .int ∨ k = .bool) := by
  unfold funTrivB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [← Inox.Quotient.readB_eq]; simpa using h1, ?_⟩
  split at h2
  · rename_i g tps ps pts r body hl
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at h2
    obtain ⟨⟨hc, hk⟩, hr⟩ := h2
    have hc' : ∀ x ∈ callIds body, Inox.Quotient.readFn P x = none ∧ ¬ Inox.Quotient.IsRep P x := by
      intro x hx
      obtain ⟨c1, c2⟩ := hc x hx
      refine ⟨by rw [← Inox.Quotient.readB_eq]; exact c1, fun h => ?_⟩
      rw [← Inox.Quotient.isRepB_iff, c2] at h
      cases h
    rcases hr with hr | hr
    · exact ⟨g, tps, ps, pts, r, body, .int, hl, hc', hk, hr, .inl rfl⟩
    · exact ⟨g, tps, ps, pts, r, body, .bool, hl, hc', hk, hr, .inr rfl⟩
  · cases h2

theorem builtsOkB_funsKd {P : Program} {S : List Id} (h : builtsOkB P S = true) : FunsKd P S 1000 := by
  intro f hf
  obtain ⟨-, g, tps, ps, pts, r, body, -, hl, -, hk, -⟩ := funTrivB_spec (List.all_eq_true.1 h f hf)
  exact ⟨g, tps, ps, pts, r, body, hl, hk⟩

/-! ## The theorem -/

section Builts
variable {O : Oracle} {P : Program}

theorem erase_all_get {tys : List TypeBinding} : ∀ {ts : List Ty} {i : Nat},
    (erase_all (resolveA tys ts))[i]? = (ts[i]?).map fun T => erase (resolveT tys T)
  | [], i => by simp [resolveA]
  | t :: ts, 0 => by simp [resolveA]
  | t :: ts, i + 1 => by
    simp only [resolveA, erase_all, List.getElem?_cons_succ]
    exact erase_all_get

/-- The parameters of a function on typed arguments have the `Kd`s of their types. -/
theorem envOk_typed (hO : O.Sound) (hT : ∀ Q, O.TypingWF Q) {f : Id} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {g : Id} {tparams : List Id} {params : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    {bs : List Binding} (tys : List TypeBinding)
    (hl : lookup_fun (Inox.Quotient.funs P) f = .Ok (.FunDef g tparams params pts r body))
    (hTA : Inox.Quotient.TypedArgs O P f tps tenv vs) (hbs : bind_all params vs = .Ok bs) :
    EnvOk O P (paramsK params pts) (.Env tys bs) := by
  cases P with
  | Program fs cs ss is eqm ft =>
  obtain ⟨g', tp', ps', pts', r', body', bs', e1, -, e3⟩ := hTA
  simp only [Inox.Quotient.funs] at hl
  rw [hl] at e1
  cases e1
  obtain ⟨-, h4⟩ := Inox.Quotient.erased_types (H := HasE O _) (hT (.Program fs cs ss is eqm ft)) hO rfl
    (fun w _ env T he h => he ▸ Inox.Quotient.hasE_of_type (hT (.Program fs cs ss is eqm ft)) hO _ w
      (Nat.lt_succ_self _) _ env T (Nat.lt_succ_self _) h) e3
  refine envOkK_bind hbs fun i k v h1 h2 => ?_
  rw [List.getElem?_map] at h1
  obtain ⟨T, hT1, hT2⟩ := Option.map_eq_some_iff.1 h1
  have hz : (v, erase (resolveT (bind_types tparams tps tenv) T)) ∈
      vs.zip (erase_all (resolveA (bind_types tparams tps tenv) pts)) :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨h2, by rw [erase_all_get, hT1]; rfl⟩)
  exact kHas_of_hasE hT2 (h4 _ hz)

theorem veq_refl_prim (hO : O.Sound) {k : PrimK} (hk : k = .int ∨ k = .bool) {v : Value} (h : k.Has v) :
    Inox.Quotient.Veq O P v v true := by
  have hb : ∃ k', Inox.Quotient.baseKind v = some k' := by
    rcases hk with rfl | rfl <;> obtain ⟨_, rfl⟩ := h <;> exact ⟨_, rfl⟩
  obtain ⟨k', hb⟩ := hb
  exact Inox.Quotient.ev_const fun m => by
    rw [Inox.Quotient.ve_base hO.toSoundRest hb hb m]; simp

/-- **A function whose body reads no representation and has results of `Int` or `Bool` is built**, at
any reads that the solver reads in it: its results don't depend on them. -/
theorem builtWith_of_ok (hO : O.Sound) (hT : ∀ Q, O.TypingWF Q) {S : List Id} (hS : builtsOkB P S = true)
    {Rep : Id → List Ty → Value → Prop} {ch : Value → Value} {Af : Id → Option (List Ty)}
    (hA : ∀ f ∈ S, Af f = none) {F I : Value → Prop} {B : Inox.Quotient.Built} (hB : B.fn ∈ S)
    {tparams params : List Id} {pts : List Ty} {ret : Ty} {body body1 : Expr} {rs : NamedReads}
    (hl : lookup_fun (Inox.Quotient.funs P) B.fn = .Ok (.FunDef B.fn tparams params pts ret body))
    (ht : tparams.length = B.targs.length) (hrs : rs.map (·.1) = B.reads)
    (hr : readNamed P rs B.body = some body1) (hsb : Inox.SameBody.sameBody params body body1 = true) :
    Inox.Quotient.BuiltWith (fun v w => Inox.Quotient.Veq O P v w true) O P Rep ch Af [B] F I := by
  intro B' hB'
  simp only [List.mem_singleton] at hB'
  subst hB'
  obtain ⟨-, g, tps, ps, pts', r, body', k, hl', hcl, hkd, htk, hk⟩ :=
    funTrivB_spec (List.all_eq_true.1 hS B'.fn hB)
  rw [hl] at hl'
  cases hl'
  refine ⟨B'.fn, tparams, params, pts, ret, body, hl, ht, ?_⟩
  intro vs bs hTA _ hbs rv hF bl bm hbl hbm
  have hno : body1 = B'.body ∧ ∀ r ∈ rs, vin r.1.1 B'.body = false ∧
      ∃ w N e2, substW false r.1.1 w N B'.body = some e2 := by
    rcases readNamed_cases hr with h | ⟨r, hrm, hg⟩
    · exact h
    · exfalso
      have hg' : r.1.2.2 ∈ callIds body := by
        have := (norm_ids 1000 params body1).1 hg
        rw [← Inox.Input.exprEq_eq hsb] at this
        exact (norm_ids 1000 params body).2 this
      obtain ⟨c1, c2⟩ := hcl _ hg'
      obtain ⟨p, hp⟩ := forall₂_mem' hF r.1 (hrs ▸ List.mem_map_of_mem hrm)
      obtain ⟨-, -, -, -, -, sel, -, -, hsel, -⟩ := hp
      rcases hsel with h | ⟨-, -, h⟩
      · rw [c1] at h; cases h
      · exact c2 h
  obtain ⟨rfl, hall⟩ := hno
  have hz : ∀ z ∈ B'.reads.map (·.1), vin z B'.body = false ∧ ∃ w N e2, substW false z w N B'.body = some e2 := by
    intro z hz
    rw [← hrs, List.map_map] at hz
    obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 hz
    exact hall r hrm
  have hlen := hF.length_eq
  have key : ∀ (ls : List Value) (b : List Binding), ls.length = rv.length →
      bind_all (B'.reads.map (·.1) ++ params) (ls ++ vs) = .Ok b → ∀ n,
        feval (Inox.Quotient.classGraph O P ch Af F) O P n (.Env (bind_types tparams B'.targs B'.tenv) b) B'.body =
          feval (Inox.Quotient.classGraph O P ch Af F) O P n (.Env (bind_types tparams B'.targs B'.tenv) bs) body :=
    fun ls b hls hb n => by
      rw [feval_drops n hz (by simp [hls, hlen]) hb hbs]
      exact Inox.SameBody.sameBody_eval hsb (bind_bound' hbs)
  have hG : ∀ f ∈ S, (Inox.Quotient.classGraph O P ch Af F) f = none := fun f hf => by
    obtain ⟨hr, -⟩ := funTrivB_spec (List.all_eq_true.1 hS f hf)
    simp [Inox.Quotient.classGraph, Inox.Quotient.readGraph, Inox.Quotient.resultGraph, hr, hA f hf]
  have hGs : ∀ f, Inox.Quotient.isRepB P f = false → (Inox.Quotient.classGraph O P ch Af F).sel f = none :=
    fun f hf => by
      have : ¬ Inox.Quotient.IsRep P f := fun h => by rw [← Inox.Quotient.isRepB_iff, hf] at h; cases h
      simp [Inox.Quotient.classGraph, Inox.Quotient.readGraph, this]
  have hv : ∀ n v, feval (Inox.Quotient.classGraph O P ch Af F) O P n
      (.Env (bind_types tparams B'.targs B'.tenv) bs) body = .Ok v → Inox.Quotient.Veq O P v v true :=
    fun n v h => veq_refl_prim hO hk (kd_sound hG hGs (builtsOkB_funsKd hS) n.toNat n le_rfl 1000 _ _ body
      (.prim k) v (hkd.trans htk) (envOk_typed hO hT _ hl hTA hbs) h)
  refine ⟨fun n v h => ?_, fun n w h => ?_⟩
  · rw [key _ _ (by simp) hbl] at h
    exact ⟨n, v, by rw [key _ _ (by simp) hbm]; exact h, hv n v h⟩
  · rw [key _ _ (by simp) hbm] at h
    exact ⟨n, w, by rw [key _ _ (by simp) hbl]; exact h, hv n w h⟩

end Builts

/-- `kd` only reads the functions, the constructors, the representations and the read functions of the
program. -/
theorem kd_congr {P P' : Program} (h1 : Inox.Quotient.isRepB P = Inox.Quotient.isRepB P')
    (h2 : Inox.Quotient.readB P = Inox.Quotient.readB P') (h3 : Inox.Quotient.ctors P = Inox.Quotient.ctors P')
    (h4 : Inox.Quotient.funs P = Inox.Quotient.funs P') (S : List Id) :
    ∀ n Γ e, kd P S n Γ e = kd P' S n Γ e
  | 0, _, _ => rfl
  | n + 1, Γ, e => by
    have ih := kd_congr h1 h2 h3 h4 S n
    cases e <;> simp only [kd, h1, h2, h3, h4, ih]

theorem builtsOkB_congr {P P' : Program} (h1 : Inox.Quotient.isRepB P = Inox.Quotient.isRepB P')
    (h2 : Inox.Quotient.readB P = Inox.Quotient.readB P') (h3 : Inox.Quotient.ctors P = Inox.Quotient.ctors P')
    (h4 : Inox.Quotient.funs P = Inox.Quotient.funs P') (S : List Id) :
    builtsOkB P S = builtsOkB P' S := by
  have hk : kd P S = kd P' S := funext fun n => funext fun Γ => funext fun e => kd_congr h1 h2 h3 h4 S n Γ e
  have hf : funTrivB P S 1000 = funTrivB P' S 1000 := by
    funext f
    unfold funTrivB
    simp only [h1, h2, h4, hk]
  simp only [builtsOkB, hf]

theorem isRepB_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is is' : List Interpretation}
    {eqm : FunctionEquality} {ft : FunctionTypes} :
    Inox.Quotient.isRepB (.Program fs cs ss is eqm ft) = Inox.Quotient.isRepB (.Program fs cs ss is' eqm ft) := by
  funext sel
  simp only [Inox.Quotient.isRepB, Inox.Quotient.ctors, sort_equality]

theorem readB_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is is' : List Interpretation}
    {eqm : FunctionEquality} {ft : FunctionTypes} :
    Inox.Quotient.readB (.Program fs cs ss is eqm ft) = Inox.Quotient.readB (.Program fs cs ss is' eqm ft) := by
  funext f
  simp only [Inox.Quotient.readB, Inox.Quotient.selForm, Inox.Quotient.funs, isRepB_interps (is := is) (is' := is')]

/-- `builtsTrivB` doesn't read the interpretations of the input. -/
theorem builtsTrivB_interps (R : InputRead) (is : List Interpretation) :
    builtsTrivB { R with interps := is } = builtsTrivB R := by
  unfold builtsTrivB
  have h : ({ R with interps := is } : InputRead).reached = R.reached := rfl
  rw [h]
  simp only [InputRead.program]
  exact builtsOkB_congr (isRepB_interps (is := is) (is' := R.interps))
    (readB_interps (is := is) (is' := R.interps)) rfl rfl _

/-- The functions that meet `funTrivB` have no results of datatypes, so that `PieceOf` holds of their bodies alone. -/
theorem piece_of_ok {P : Program} {S : List Id} (hS : builtsOkB P S = true) {f g : Id} (hf : f ∈ S)
    {tparams params : List Id} {pts : List Ty} {ret : Ty} {body body0 body1 : Expr}
    (hl : lookup_fun (Inox.Quotient.funs P) f = .Ok (.FunDef g tparams params pts ret body))
    {pc : Bool} (h : PieceOf pc ret body0 body1) : body1 = body0 := by
  rcases h with h | ⟨-, -, s, tps, rfl⟩
  · exact h
  · obtain ⟨-, _, _, _, _, _, _, k, hl', -, -, htk, -⟩ := funTrivB_spec (List.all_eq_true.1 hS f hf)
    rw [hl] at hl'
    cases hl'
    simp [tyKd] at htk

/-- **The input meets `QuotientsOk.builts`** where it meets `builtsTrivB`, at any interpretations. -/
theorem builts_of_trivB {O : Oracle} {R : InputRead} (h : builtsTrivB R = true) (is : List Interpretation)
    (hO : O.Sound) (hT : ∀ Q, O.TypingWF Q) {pc : Bool} :
    ∀ B, ({ R with interps := is } : InputRead).BuiltForm O pc B →
      Inox.Quotient.BuiltWith (fun v w => Inox.Quotient.Veq O ({ R with interps := is } : InputRead).program v w true) O
        ({ R with interps := is } : InputRead).program
        (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
        (linkCh (cmpSorts ({ R with interps := is } : InputRead).program) O { R with interps := is }
          (({ R with interps := is } : InputRead).Answers O)) (fun _ => none) [B]
        (({ R with interps := is } : InputRead).Answers O)
        (linkI (cmpSorts ({ R with interps := is } : InputRead).program) O { R with interps := is }) := by
  intro B hB
  obtain ⟨hf, -, tparams, params, pts, ret, body, body0, body1, rs, hl, ht, -, hrs, hr, hsb, -, -, -, -, -, hpc, -⟩ := hB
  rw [← builtsTrivB_interps R is] at h
  obtain rfl := piece_of_ok h hf hl hpc
  exact builtWith_of_ok hO hT h (fun _ _ => rfl) hf hl ht hrs hr hsb

/-- The functions of `S` that stay when those that don't meet `funTrivB` at the remaining ones are dropped, `n`
times. -/
def trivSetN (P : Program) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S => trivSetN P n (S.filter (funTrivB P S 1000))

/-- The functions of `S` whose results `funTrivB` finds of primitive kinds at the functions that remain:
`builtsOkB P (trivSet P S)` is checked where it is used. -/
def trivSet (P : Program) (S : List Id) : List Id := trivSetN P (S.length + 1) S

/-- **The functions `T` of the input meet `QuotientsOk.builts`** where they meet `builtsOkB`, at any
interpretations. -/
theorem builts_of_okB {O : Oracle} {R : InputRead} {T : List Id} (h : builtsOkB R.program T = true)
    (is : List Interpretation) (hO : O.Sound) (hT : ∀ Q, O.TypingWF Q) :
    ∀ B, ({ R with interps := is } : InputRead).BuiltForm O pc B → B.fn ∈ T →
      Inox.Quotient.BuiltWith (fun v w => Inox.Quotient.Veq O ({ R with interps := is } : InputRead).program v w true) O
        ({ R with interps := is } : InputRead).program
        (LinkRep (cmpSorts ({ R with interps := is } : InputRead).program) O ({ R with interps := is } : InputRead).program)
        (linkCh (cmpSorts ({ R with interps := is } : InputRead).program) O { R with interps := is }
          (({ R with interps := is } : InputRead).Answers O)) (fun _ => none) [B]
        (({ R with interps := is } : InputRead).Answers O)
        (linkI (cmpSorts ({ R with interps := is } : InputRead).program) O { R with interps := is }) := by
  intro B hB hm
  obtain ⟨-, -, tparams, params, pts, ret, body, body0, body1, rs, hl, ht, -, hrs, hr, hsb, -, -, -, -, -, hpc, -⟩ := hB
  have h' : builtsOkB ({ R with interps := is } : InputRead).program T = true := by
    simp only [InputRead.program] at h ⊢
    rw [builtsOkB_congr (isRepB_interps (is := is) (is' := R.interps))
      (readB_interps (is := is) (is' := R.interps)) rfl rfl _]
    exact h
  obtain rfl := piece_of_ok h' hm hl hpc
  exact builtWith_of_ok hO hT h' (fun _ _ => rfl) hm hl ht hrs hr hsb


end Inox.Joined
