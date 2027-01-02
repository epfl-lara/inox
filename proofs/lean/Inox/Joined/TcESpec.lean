/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcESubst
public import Inox.DeclaredErase
public import Inox.Joined.TcvEquiv
public import Inox.InstSubst
import all Inox.Semantics
import all Inox.Joined.LamTR
import all Inox.Joined.TcESubst
import all Inox.TypeSubst
import all Inox.InstSubst

@[expose] public section

/-!
# The type check at an instance of the type parameters

An expression that type checks at a substitution `σ0` of its type parameters type checks at a
substitution `σ` that gives each of them the image under `τ` of what `σ0` gives it, with the image of
its type (`tcE_spec`, and `tcL_spec`, `tcP_spec` of lists and pairs). Unlike `tcE_rel`
(TcESubst.lean), which relates two typings that are both given, this gives the second typing.
The same holds of the type check of propositions, their operands and the predicates of types
(`propTc_spec`, `operTc_spec`, `opersTc_spec`, `tyTc_spec`, `tysTc_spec`, `paramsTc_spec`).

It asks:
- `σ` and `σ0` compose through `τ` on the type parameters `X` that the expression mentions
  (`Inox.TypeSubst.esubst (outS X) e = e`, `comp_on`);
- `Γ` gives each variable of `Γ0` the image of its type, and one with an equality where it has one
  (`CtxI`);
- each instance of a function or an uninterpreted function that `GT0` has, `GT` has at the images of
  its type arguments, with the images of its types, and assumptions that `GT0` finds in related
  contexts `GT` finds (`InstR`: the second is a hypothesis, which the table of the instances gives);
- the fields of constructors mention only the type parameters of their sorts, and those that `τ`
  doesn't bind (`FieldsFit`, which `closedTC` gives);
- the types that `τ` gives are types with an equality, so that the comparisons, the elements of bags and
  the variables that assumptions read stay allowed (`TauOk`, which `TauOk.of_eqTy` gives from the
  first alone: the sorts whose related values are the same are sorts of bag elements and comparable,
  `eqSorts_false_sub` and `eqSorts_false_comp`);
- keys of `MapMerge` are first-order, which an image keeps only where `τ` gives first-order types: the
  expression has no `MapMerge`, in the forms that the checks read, propositions and the predicates
  of types included (`mmE false`), or `τ` gives such types (`hfo`).
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## Substitutions that compose on the type parameters that a type mentions -/

theorem mem_erase_all_sp {t : Ty} : ∀ {ts : List Ty}, t ∈ erase_all ts → ∃ u ∈ ts, t = erase u
  | [], h => by simp [erase_all] at h
  | u :: ts, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨u, List.mem_cons_self, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := mem_erase_all_sp h
      exact ⟨v, List.mem_cons_of_mem _ hv, rfl⟩

theorem mem_erase_params {t : Ty} : ∀ {ps : List Param}, t ∈ erase_params ps →
    ∃ x u, Param.Param x u ∈ ps ∧ t = erase u
  | [], h => by simp [erase_params] at h
  | .Param x u :: ps, h => by
    simp only [erase_params, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, u, List.mem_cons_self, rfl⟩
    · obtain ⟨y, v, hv, rfl⟩ := mem_erase_params h
      exact ⟨y, v, List.mem_cons_of_mem _ hv, rfl⟩

theorem mem_append_types {t : Ty} : ∀ {a b : List Ty}, t ∈ append_types a b → t ∈ a ∨ t ∈ b
  | [], _, h => Or.inr (by simpa [append_types] using h)
  | u :: a, b, h => by
    simp only [append_types, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl List.mem_cons_self
    · exact (mem_append_types h).imp (List.mem_cons_of_mem _) id

theorem dsubsts_fixed_mem {σ : Id → Option Ty} : ∀ {ts : List Ty}, Inox.TypeSubst.dsubsts σ ts = ts →
    ∀ u ∈ ts, Inox.TypeSubst.dsubst σ u = u
  | [], _, _, hu => by simp at hu
  | t :: ts, h, u, hu => by
    simp only [Inox.TypeSubst.dsubsts, List.cons.injEq] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact dsubsts_fixed_mem h.2 u hu

theorem psubst_fixed_mem {σ : Id → Option Ty} : ∀ {ps : List Param}, Inox.TypeSubst.psubst σ ps = ps →
    ∀ x u, Param.Param x u ∈ ps → Inox.TypeSubst.dsubst σ u = u
  | [], _, _, _, hu => by simp at hu
  | .Param y t :: ps, h, x, u, hu => by
    simp only [Inox.TypeSubst.psubst, List.cons.injEq, Param.Param.injEq, true_and] at h
    rcases List.mem_cons.1 hu with hu | hu
    · cases hu; exact h.1
    · exact psubst_fixed_mem h.2 x u hu

section Compose
variable {ρ ρ0 : Id → Option Ty} {τ : List (Id × Ty)}

theorem comp_list : ∀ (L : List Ty),
    (∀ t ∈ L, erase (Inox.Local.tsubst ρ t) = img τ (erase (Inox.Local.tsubst ρ0 t))) →
    erase_all (Inox.Local.tsubsts ρ L) = (erase_all (Inox.Local.tsubsts ρ0 L)).map (img τ)
  | [], _ => rfl
  | t :: L, h => by
    simp only [Inox.Local.tsubsts, erase_all, List.map_cons]
    rw [h t List.mem_cons_self, img_erase, comp_list L fun u hu => h u (List.mem_cons_of_mem _ hu)]

variable {X : Id → Bool}
  (hR : ∀ x, X x = true → erase (esubst ρ (.TypeParameter x)) = img τ (erase (esubst ρ0 (.TypeParameter x))))
include hR

/-- **Substitutions that compose on `X`**: where `ρ` gives each type parameter of `X` the image
under `τ` of what `ρ0` gives it, it gives each type that mentions only type parameters of `X` the
image of what `ρ0` gives it, up to erasure. -/
theorem comp_on : ∀ n : Nat, ∀ t : Ty, sizeOf t < n → Inox.TypeSubst.dsubst (Inox.TypeSubst.outS X) t = t →
    erase (esubst ρ t) = img τ (erase (esubst ρ0 t)) := by
  intro n
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    have hL : ∀ ts : List Ty, sizeOf ts < n + 1 →
        (∀ u ∈ ts, Inox.TypeSubst.dsubst (Inox.TypeSubst.outS X) u = u) →
        ∀ t ∈ erase_all ts, erase (Inox.Local.tsubst ρ t) = img τ (erase (Inox.Local.tsubst ρ0 t)) := by
      intro ts hs hf t ht
      obtain ⟨u, hu, rfl⟩ := mem_erase_all_sp ht
      exact ih u (by have := List.sizeOf_lt_of_mem hu; omega) (hf u hu)
    have hP : ∀ ps : List Param, sizeOf ps < n + 1 →
        Inox.TypeSubst.psubst (Inox.TypeSubst.outS X) ps = ps →
        ∀ t ∈ erase_params ps, erase (Inox.Local.tsubst ρ t) = img τ (erase (Inox.Local.tsubst ρ0 t)) := by
      intro ps hs hf t ht
      obtain ⟨x, u, hu, rfl⟩ := mem_erase_params ht
      exact ih u (by have := Inox.Equivalent.param_size hu; omega) (psubst_fixed_mem hf x u hu)
    intro t hs ht
    match t, hs, ht with
    | .TypeParameter x, hs, ht =>
      have hx : X x = true := by
        cases hx : X x with
        | true => rfl
        | false => simp [Inox.TypeSubst.dsubst, Inox.TypeSubst.outS, hx] at ht
      exact hR x hx
    | .TupleType ts, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.TupleType.injEq] at ht
      simp at hs
      show Ty.TupleType (erase_all (Inox.Local.tsubsts ρ (erase_all ts))) =
        img τ (.TupleType (erase_all (Inox.Local.tsubsts ρ0 (erase_all ts))))
      rw [img_tuple, comp_list _ (hL ts (by omega) (dsubsts_fixed_mem ht))]
    | .SetType u, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.SetType.injEq] at ht
      simp at hs
      show Ty.SetType (erase (Inox.Local.tsubst ρ (erase u))) = img τ (.SetType (erase (Inox.Local.tsubst ρ0 (erase u))))
      rw [img_set, ← esubst, ← esubst, ih u (by omega) ht]
    | .BagType u, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.BagType.injEq] at ht
      simp at hs
      show Ty.BagType (erase (Inox.Local.tsubst ρ (erase u))) = img τ (.BagType (erase (Inox.Local.tsubst ρ0 (erase u))))
      rw [img_bag, ← esubst, ← esubst, ih u (by omega) ht]
    | .MapType u w, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.MapType.injEq] at ht
      simp at hs
      show Ty.MapType (erase (Inox.Local.tsubst ρ (erase u))) (erase (Inox.Local.tsubst ρ (erase w))) =
        img τ (.MapType (erase (Inox.Local.tsubst ρ0 (erase u))) (erase (Inox.Local.tsubst ρ0 (erase w))))
      rw [img_map, ← esubst, ← esubst, ← esubst, ← esubst, ih u (by omega) ht.1, ih w (by omega) ht.2]
    | .FunctionType ts u, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.FunctionType.injEq] at ht
      simp at hs
      show Ty.FunctionType (erase_all (Inox.Local.tsubsts ρ (erase_all ts))) (erase (Inox.Local.tsubst ρ (erase u))) =
        img τ (.FunctionType (erase_all (Inox.Local.tsubsts ρ0 (erase_all ts))) (erase (Inox.Local.tsubst ρ0 (erase u))))
      rw [img_fun, comp_list _ (hL ts (by omega) (dsubsts_fixed_mem ht.1)), ← esubst, ← esubst,
        ih u (by omega) ht.2]
    | .ADTType s ts, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.ADTType.injEq, true_and] at ht
      simp at hs
      show Ty.ADTType s (erase_all (Inox.Local.tsubsts ρ (erase_all ts))) =
        img τ (.ADTType s (erase_all (Inox.Local.tsubsts ρ0 (erase_all ts))))
      rw [img_adt, comp_list _ (hL ts (by omega) (dsubsts_fixed_mem ht))]
    | .RefinementType x u p, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.RefinementType.injEq, true_and] at ht
      simp at hs
      exact ih u (by omega) ht.1
    | .PiType ps u, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.PiType.injEq] at ht
      simp at hs
      show Ty.FunctionType (erase_all (Inox.Local.tsubsts ρ (erase_params ps))) (erase (Inox.Local.tsubst ρ (erase u))) =
        img τ (.FunctionType (erase_all (Inox.Local.tsubsts ρ0 (erase_params ps))) (erase (Inox.Local.tsubst ρ0 (erase u))))
      rw [img_fun, comp_list _ (hP ps (by omega) ht.1), ← esubst, ← esubst, ih u (by omega) ht.2]
    | .SigmaType ps u, hs, ht =>
      simp only [Inox.TypeSubst.dsubst, Ty.SigmaType.injEq] at ht
      simp at hs
      show Ty.TupleType (erase_all (Inox.Local.tsubsts ρ (append_types (erase_params ps) [erase u]))) =
        img τ (.TupleType (erase_all (Inox.Local.tsubsts ρ0 (append_types (erase_params ps) [erase u]))))
      have hA : ∀ t ∈ append_types (erase_params ps) [erase u],
          erase (Inox.Local.tsubst ρ t) = img τ (erase (Inox.Local.tsubst ρ0 t)) := by
        intro t htm
        rcases mem_append_types htm with htm | htm
        · exact hP ps (by omega) ht.1 t htm
        · simp only [List.mem_singleton] at htm; subst htm
          exact ih u (by omega) ht.2
      rw [img_tuple, comp_list _ hA]
    | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
    | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ | .PropType, _, _ => rfl

theorem comp_one {t : Ty} (ht : Inox.TypeSubst.dsubst (Inox.TypeSubst.outS X) t = t) :
    erase (esubst ρ t) = img τ (erase (esubst ρ0 t)) := comp_on hR _ t (Nat.lt_succ_self _) ht

theorem comp_map : ∀ {ts : List Ty}, Inox.TypeSubst.dsubsts (Inox.TypeSubst.outS X) ts = ts →
    erase_all (ts.map (esubst ρ)) = (erase_all (ts.map (esubst ρ0))).map (img τ)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Inox.TypeSubst.dsubsts, List.cons.injEq] at h
    simp only [List.map_cons, erase_all, comp_one hR h.1, img_erase, comp_map h.2]

end Compose

/-! ## What the images of types keep -/

section Pres
variable {τ : List (Id × Ty)}

theorem img_tuple_eq (ts : List Ty) : img τ (.TupleType ts) = .TupleType (ts.map (img τ)) := img_tuple τ ts

theorem sortArity_map (ss : List ADTSort) (s : Id) (f : Ty → Ty) (ts : List Ty) :
    sortArity ss s (ts.map f) = sortArity ss s ts := by
  simp only [sortArity, List.length_map]

mutual
/-- `eqTy` holds of the image of a type of which it holds, where it holds of the types that the
image gives the type parameters. -/
theorem eqTy_img {ss : List ADTSort} {E : List Id} {B : Bool}
    (h : ∀ x, eqTy ss E B (img τ (.TypeParameter x)) = true) :
    ∀ T : Ty, eqTy ss E B T = true → eqTy ss E B (img τ T) = true
  | .TypeParameter x, _ => h x
  | .TupleType ts, hT => by
    rw [img_tuple]; simp only [eqTy] at hT ⊢; exact eqTys_img h ts hT
  | .SetType u, hT => by
    rw [img_set]; simp only [eqTy, Bool.and_eq_true] at hT ⊢; exact ⟨hT.1, eqTy_img h u hT.2⟩
  | .BagType u, hT => by
    rw [img_bag]; simp only [eqTy] at hT ⊢; exact eqTy_img h u hT
  | .MapType u w, hT => by
    rw [img_map]; simp only [eqTy, Bool.and_eq_true] at hT ⊢
    exact ⟨hT.1, eqTy_img h u hT.2.1, eqTy_img h w hT.2.2⟩
  | .ADTType s ts, hT => by
    rw [img_adt]; simp only [eqTy, Bool.or_eq_true, Bool.and_eq_true, sortArity_map] at hT ⊢
    exact hT.imp id fun h' => ⟨h'.1, eqTys_img h ts h'.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .PropType, hT | .FunctionType _ _, hT | .RefinementType _ _ _, hT | .PiType _ _, hT
  | .SigmaType _ _, hT => by simp [eqTy] at hT
/-- `eqTy_img` of each type. -/
theorem eqTys_img {ss : List ADTSort} {E : List Id} {B : Bool}
    (h : ∀ x, eqTy ss E B (img τ (.TypeParameter x)) = true) :
    ∀ ts : List Ty, eqTys ss E B ts = true → eqTys ss E B (ts.map (img τ)) = true
  | [], _ => rfl
  | t :: ts, hT => by
    simp only [eqTys, Bool.and_eq_true, List.map_cons] at hT ⊢
    exact ⟨eqTy_img h t hT.1, eqTys_img h ts hT.2⟩
end

mutual
/-- `compTy` holds of the image of a type of which it holds, where it holds of the types that the
image gives the type parameters. -/
theorem compTy_img {E : List Id} (h : ∀ x, compTy E (img τ (.TypeParameter x)) = true) :
    ∀ T : Ty, compTy E T = true → compTy E (img τ T) = true
  | .TypeParameter x, _ => h x
  | .TupleType ts, hT => by
    rw [img_tuple]; simp only [compTy] at hT ⊢; exact compTys_img h ts hT
  | .SetType u, hT => by rw [img_set]; simp only [compTy] at hT ⊢; exact compTy_img h u hT
  | .BagType u, hT => by rw [img_bag]; simp only [compTy] at hT ⊢; exact compTy_img h u hT
  | .MapType u w, hT => by
    rw [img_map]; simp only [compTy, Bool.and_eq_true] at hT ⊢
    exact ⟨compTy_img h u hT.1, compTy_img h w hT.2⟩
  | .ADTType s ts, hT => by
    rw [img_adt]; simp only [compTy, Bool.and_eq_true] at hT ⊢
    exact ⟨hT.1, compTys_img h ts hT.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .FunctionType _ _, hT | .RefinementType _ _ _, hT | .PiType _ _, hT
  | .SigmaType _ _, hT => by simp [compTy] at hT
/-- `compTy_img` of each type. -/
theorem compTys_img {E : List Id} (h : ∀ x, compTy E (img τ (.TypeParameter x)) = true) :
    ∀ ts : List Ty, compTys E ts = true → compTys E (ts.map (img τ)) = true
  | [], _ => rfl
  | t :: ts, hT => by
    simp only [compTys, Bool.and_eq_true, List.map_cons] at hT ⊢
    exact ⟨compTy_img h t hT.1, compTys_img h ts hT.2⟩
end

mutual
/-- `foTy` holds of the image of a type of which it holds, where it holds of the types that the
image gives the type parameters. -/
theorem foTy_img {ss : List ADTSort} {E : List Id} (h : ∀ x, foTy ss E (img τ (.TypeParameter x)) = true) :
    ∀ T : Ty, foTy ss E T = true → foTy ss E (img τ T) = true
  | .TypeParameter x, _ => h x
  | .TupleType ts, hT => by
    rw [img_tuple]; simp only [foTy] at hT ⊢; exact foTys_img h ts hT
  | .SetType u, hT => by rw [img_set]; simp only [foTy] at hT ⊢; exact foTy_img h u hT
  | .MapType u w, hT => by
    rw [img_map]; simp only [foTy, Bool.and_eq_true] at hT ⊢
    exact ⟨foTy_img h u hT.1, foTy_img h w hT.2⟩
  | .ADTType s ts, hT => by
    rw [img_adt]; simp only [foTy, Bool.and_eq_true] at hT ⊢
    exact ⟨hT.1, foTys_img h ts hT.2⟩
  | .RefinementType _ u _, hT => by
    simp only [foTy] at hT
    exact foTy_img h u hT
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .PropType, hT | .BagType _, hT | .FunctionType _ _, hT | .PiType _ _, hT
  | .SigmaType _ _, hT => by simp [foTy] at hT
/-- `foTy_img` of each type. -/
theorem foTys_img {ss : List ADTSort} {E : List Id} (h : ∀ x, foTy ss E (img τ (.TypeParameter x)) = true) :
    ∀ ts : List Ty, foTys ss E ts = true → foTys ss E (ts.map (img τ)) = true
  | [], _ => rfl
  | t :: ts, hT => by
    simp only [foTys, Bool.and_eq_true, List.map_cons] at hT ⊢
    exact ⟨foTy_img h t hT.1, foTys_img h ts hT.2⟩
end

theorem img_scalar : ∀ {T : Ty}, scalarTy T = true → img τ T = T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .TypeParameter _, h | .PropType, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [scalarTy] at h

theorem ebeq_img_self (T : Ty) : ebeq (img τ T) (img τ T) = true := by
  rw [← erase_img τ T]; exact ebeq_erase _

theorem ebeqs_img_self (ts : List Ty) : ebeqs (ts.map (img τ)) (ts.map (img τ)) = true := by
  rw [← erase_all_map_img ts]; exact ebeqs_erase _

end Pres

/-! ## What the statement asks -/

mutual
/-- Each `MapMerge` in the forms of `e` that `tcE` reads is allowed by `m`: the image of a
first-order type of keys is first-order only where the type parameters stand for first-order
types, which the types with an equality need not be (they may be of bags). -/
def mmE (m : Bool) (e : Expr) : Bool :=
  match e with
  | .Let _ v b | .Assume v b => mmE m v && mmE m b
  | .PropAssume _ b => mmE m b
  | .And es | .Or es => mmL m es
  | .IfExpr c t f => mmE m c && mmE m t && mmE m f
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => mmE m a && mmE m b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c => mmE m a && mmE m b && mmE m c
  | .MapMerge a b c => m && mmE m a && mmE m b && mmE m c
  | .FPFMA a b c d => mmE m a && mmE m b && mmE m c && mmE m d
  | .UMinus a | .Not a | .TupleSelect a _ | .IsConstructor a _ | .StringLength a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .ADTSelector a _ => mmE m a
  | .Tuple es | .FiniteSet es _ | .ADT _ _ es => mmL m es
  | .FiniteBag ps _ => mmP m ps
  | .FiniteMap ps d _ _ => mmP m ps && mmE m d
  | .FunctionInvocation _ _ args | .UninterpretedCall _ _ args => mmL m args
  | .Lambda _ b => mmE m b
  | .Application f args => mmE m f && mmL m args
  | .PropAnd es | .PropOr es => mmL m es
  | .PropNot a => mmE m a
  | .PropImplies a b | .PropEquals a b => mmE m a && mmE m b
  | .PropIf c a b => mmE m c && mmE m a && mmE m b
  | .Forall ps b => mmPs m ps && mmE m b
  | _ => true
/-- `mmE` of the predicates of a type, as `tyTc` reads them. -/
def mmT (m : Bool) (T : Ty) : Bool :=
  match T with
  | .RefinementType _ u p => mmT m u && mmE m p
  | .TupleType ts => mmTs m ts
  | .SetType u | .BagType u => mmT m u
  | .MapType u w => mmT m u && mmT m w
  | .FunctionType ts u => mmTs m ts && mmT m u
  | .PiType ps u | .SigmaType ps u => mmPs m ps && mmT m u
  | _ => true
/-- `mmT` of each type. -/
def mmTs (m : Bool) (ts : List Ty) : Bool :=
  match ts with
  | [] => true
  | t :: rest => mmT m t && mmTs m rest
/-- `mmT` of the type of each parameter. -/
def mmPs (m : Bool) (ps : List Param) : Bool :=
  match ps with
  | [] => true
  | .Param _ t :: rest => mmT m t && mmPs m rest
/-- `mmE` of each expression. -/
def mmL (m : Bool) (es : List Expr) : Bool :=
  match es with
  | [] => true
  | e :: rest => mmE m e && mmL m rest
/-- `mmE` of each expression of each pair. -/
def mmP (m : Bool) (es : List ExprPair) : Bool :=
  match es with
  | [] => true
  | .ExprPair a b :: rest => mmE m a && mmE m b && mmP m rest
end

mutual
theorem mmE_true : ∀ e : Expr, mmE true e = true := by
  intro e; cases e <;> simp [mmE, mmE_true, mmL_true, mmP_true, mmPs_true]
theorem mmT_true : ∀ T : Ty, mmT true T = true := by
  intro T; cases T <;> simp [mmT, mmE_true, mmT_true, mmTs_true, mmPs_true]
theorem mmTs_true : ∀ ts : List Ty, mmTs true ts = true
  | [] => rfl
  | t :: ts => by simp [mmTs, mmT_true t, mmTs_true ts]
theorem mmPs_true : ∀ ps : List Param, mmPs true ps = true
  | [] => rfl
  | .Param _ t :: ps => by simp [mmPs, mmT_true t, mmPs_true ps]
theorem mmL_true : ∀ es : List Expr, mmL true es = true
  | [] => rfl
  | e :: es => by simp [mmL, mmE_true e, mmL_true es]
theorem mmP_true : ∀ es : List ExprPair, mmP true es = true
  | [] => rfl
  | .ExprPair a b :: es => by simp [mmP, mmE_true a, mmE_true b, mmP_true es]
end

section Rel
variable {P : Program}

/-- Each variable of `Γ0` has in `Γ` the image under `τ` of its type, up to erasure, and a type
with an equality where it has one in `Γ0` (as the types that the type check binds are, which have
no refinements). -/
def CtxI (P : Program) (τ : List (Id × Ty)) (Γ0 Γ : List (Id × Ty)) : Prop :=
  (∀ x, ibVarTy Γ0 x = none → ibVarTy Γ x = none) ∧ ∀ x U0, ibVarTy Γ0 x = some U0 → ∃ U, ibVarTy Γ x = some U ∧ erase U = img τ U0 ∧
    (eqTy (pSs P) (eqSorts (pCs P) (pSs P) false) false U0 = true →
      eqTy (pSs P) (eqSorts (pCs P) (pSs P) false) false U = true)

/-- The types that `τ` gives its type parameters are types with an equality, as `PropAssume` asks
of the variables of what it assumes. They are then types of the elements of bags (`eqT`) and
comparable (`comp`), which `TauOk.of_eqTy` derives from `eqF`. -/
structure TauOk (P : Program) (τ : List (Id × Ty)) : Prop where
  eqF : ∀ x, eqTy (pSs P) (eqSorts (pCs P) (pSs P) false) false (img τ (.TypeParameter x)) = true
  eqT : ∀ x, eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (img τ (.TypeParameter x)) = true
  comp : ∀ x, compTy (compSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true
  decl : ∀ x U, τ.lookup x = some U → declared_type (pSs P) U = true

theorem ibVarTy_lookup (x : Id) : ∀ Γ : List (Id × Ty), ibVarTy Γ x = Γ.lookup x
  | [] => rfl
  | (y, T) :: Γ => by
    simp only [ibVarTy, List.lookup_cons, ibVarTy_lookup x Γ]
    by_cases h : x = y
    · simp [h]
    · simp [h, beq_eq_false_iff_ne.2 h]

/-- The image of a declared type is declared, where `τ` gives declared types. -/
theorem declared_img {ss : List ADTSort} {τ : List (Id × Ty)} (h : ∀ x U, τ.lookup x = some U → declared_type ss U = true) {T : Ty}
    (hT : declared_type ss T = true) : declared_type ss (img τ T) = true := by
  have := Inox.Semantics.declared_subst (ss := ss) (s := pCtx τ) (fun x u hu => h x u (by
    rw [ctx_type_eq, ctxL_pCtx, ibVarTy_lookup] at hu; exact hu)) (erase T) (declared_erase _ T hT)
  rw [subst_type_eq, ctxL_pCtx] at this
  exact declared_erase _ _ (by simpa only [esubst, erase_erase] using this)

theorem CtxI.cons {τ : List (Id × Ty)} (hT : TauOk P τ) {Γ0 Γ : List (Id × Ty)} (h : CtxI P τ Γ0 Γ)
    (y : Id) (A : Ty) : CtxI P τ ((y, A) :: Γ0) ((y, img τ A) :: Γ) := by
  refine ⟨fun x h0 => ?_, fun x U0 h0 => ?_⟩ <;> simp only [ibVarTy] at h0 ⊢ <;> by_cases hx : x = y
  · simp [hx] at h0
  · simp only [hx, ite_false] at h0 ⊢
    exact h.1 x h0
  · simp only [hx, ite_true, Option.some.injEq] at h0 ⊢
    subst h0
    exact ⟨_, rfl, erase_img τ _, eqTy_img hT.eqF _⟩
  · simp only [hx, ite_false] at h0 ⊢
    exact h.2 x U0 h0

theorem CtxI.zip_append {τ : List (Id × Ty)} (hT : TauOk P τ) {Γ0 Γ : List (Id × Ty)} (h : CtxI P τ Γ0 Γ) :
    ∀ (ids : List Id) (As : List Ty), CtxI P τ (ids.zip As ++ Γ0) (ids.zip (As.map (img τ)) ++ Γ)
  | [], _ => by simpa using h
  | _ :: _, [] => by simpa using h
  | y :: ids, a :: As => by
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append]
    exact (CtxI.zip_append hT h ids As).cons hT y a

theorem CtxI.append_map {τ : List (Id × Ty)} (hT : TauOk P τ) {Γ0 Γ : List (Id × Ty)} (h : CtxI P τ Γ0 Γ) :
    ∀ L : List (Id × Ty), CtxI P τ (L ++ Γ0) (L.map (fun q => (q.1, img τ q.2)) ++ Γ)
  | [] => by simpa using h
  | (y, a) :: L => by
    simp only [List.map_cons, List.cons_append]
    exact (CtxI.append_map hT h L).cons hT y a

/-- The fields of the constructors of `P` mention only the type parameters of their sorts and those
that `τ` doesn't bind: `closedTC` gives it where `τ` binds only type parameters of functions
(`fieldsFit_of_closed`). -/
def FieldsFit (P : Program) (τ : List (Id × Ty)) : Prop :=
  ∀ {c s fs n tparams inv eq}, Constructor.Constructor c s fs ∈ pCs P →
    lookup_sort (pSs P) s = .Ok (.Sort n tparams inv eq) → ∀ T ∈ param_types fs,
      tpFits τ tparams (erase T) = true

theorem fieldsFit_of_closed {τ : List (Id × Ty)}
    (hτ : ∀ x, (τ.lookup x).isSome = true → (boundTps P).contains x = true) (hcl : closedTC P = true) :
    FieldsFit P τ := by
  intro c s fs n tparams inv eq hm hl T hT
  simp only [closedTC, Bool.and_eq_true, List.all_eq_true] at hcl
  have := hcl.2 _ hm
  simp only [ctorClosedTC, hl, List.all_eq_true] at this
  exact tpFits_of_free hτ (this _ hT)

/-- How the instances of the two typings relate: each instance of a function or an uninterpreted
function that the typing at `σ0` finds has one at the images of its type arguments under `τ`, with
the images of its types; and the assumptions that the typing at `σ0` finds in related contexts,
the typing at `σ` finds. -/
structure InstR (P : Program) (τ : List (Id × Ty)) (GT0 GT : List (Callee × List Ty × List Ty × Ty))
    (σ0 σ : List (Id × Ty)) (X : Id → Bool) : Prop where
  fn : ∀ {g K0 Ts0 U0}, findInst GT0 g K0 = some (Ts0, U0) → ∃ Ts U,
    findInst GT g (K0.map (img τ)) = some (Ts, U) ∧ erase_all Ts = Ts0.map (img τ) ∧ erase U = img τ U0
  unint : ∀ {f K0 Ts0 U0}, findInterp GT0 f K0 = some (Ts0, U0) → ∃ Ts U,
    findInterp GT f (K0.map (img τ)) = some (Ts, U) ∧ erase_all Ts = Ts0.map (img τ) ∧ erase U = img τ U0
  asm : ∀ {Γ0 Γ p}, Inox.TypeSubst.esubst (Inox.TypeSubst.outS X) p = p → CtxI P τ Γ0 Γ → assumedAt GT0 σ0 Γ0 p = true → assumedAt GT σ Γ p = true

theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fs :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem h)

variable {τ : List (Id × Ty)}

theorem map_img_erase_all (ts : List Ty) : (erase_all ts).map (img τ) = ts.map (img τ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [erase_all, List.map_cons, img_erase, ih]

theorem fields_img (hF : FieldsFit P τ) {c s fs n tparams inv eq}
    (hm : Constructor.Constructor c s fs ∈ pCs P) (hl : lookup_sort (pSs P) s = .Ok (.Sort n tparams inv eq))
    {tps : List Ty} (hlen : tparams.length = tps.length) : ∀ us : List Ty, (∀ T ∈ us, T ∈ param_types fs) →
    erase_all (us.map (esubst fun x => (tparams.zip (tps.map (img τ))).lookup x)) =
      (erase_all (us.map (esubst fun x => (tparams.zip tps).lookup x))).map (img τ)
  | [], _ => rfl
  | u :: us, hu => by
    simp only [List.map_cons, erase_all]
    rw [field_img hlen (hF hm hl u (hu u List.mem_cons_self)), img_erase,
      fields_img hF hm hl hlen us fun T hT => hu T (List.mem_cons_of_mem _ hT)]

/-- The types of the fields of a constructor at the images of the type arguments. -/
theorem ctorTys_img (hF : FieldsFit P τ) {s c : Id} {tps Fs0 : List Ty}
    (h : ctorTys (pCs P) (pSs P) s tps c = some Fs0) : ∃ Fs,
    ctorTys (pCs P) (pSs P) s (tps.map (img τ)) c = some Fs ∧ erase_all Fs = (erase_all Fs0).map (img τ) := by
  unfold ctorTys at h ⊢
  split at h
  · rename_i c' s' fs n tparams inv eq hc hs
    have hm := lookup_ctor_mem hc
    simp only [List.length_map] at h ⊢
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hlen⟩ := hcond
      simp only [Option.some.injEq] at h; subst h
      simp only [beq_self_eq_true, hlen, Bool.and_self, ite_true, Option.some.injEq, exists_eq_left']
      exact fields_img hF hm hs (by simpa using hlen) _ fun T hT => hT
    · cases h
  · cases h

theorem invOk_img (hI : InstR P τ GT0 GT σ0 σ X) {s : Id} {K0 : List Ty}
    (h : invOk (pSs P) GT0 s K0 = true) : invOk (pSs P) GT s (K0.map (img τ)) = true := by
  unfold invOk at h ⊢
  split at h
  · simp_all
  · split at h
    · rename_i Ts0 B0 hf
      obtain ⟨Ts, B, hf', hTs, hB⟩ := hI.fn hf
      simp only [hf', Bool.and_eq_true] at h ⊢
      obtain ⟨h1, h2⟩ := h
      have e1 := ebeq_sound h1
      have e2 := ebeqs_sound h2
      refine ⟨?_, ?_⟩
      · rw [hB, ← img_erase, e1]; rfl
      · rw [hTs, ← map_img_erase_all, e2]
        simp only [List.map_cons, List.map_nil, img_adt, tysSame]
        simpa only [List.map_cons, List.map_nil, img_adt] using ebeqs_img_self (τ := τ) [.ADTType s K0]
    · cases h
  · cases h

theorem eqOk_img (hI : InstR P τ GT0 GT σ0 σ X) {s : Id} {K0 Fs0 Fs : List Ty}
    (hFs : erase_all Fs = (erase_all Fs0).map (img τ))
    (h : eqOk (pSs P) GT0 s K0 Fs0 = true) : eqOk (pSs P) GT s (K0.map (img τ)) Fs = true := by
  unfold eqOk at h ⊢
  split at h
  · simp_all
  · split at h
    · rename_i Ts0 B0 hf
      obtain ⟨Ts, B, hf', hTs, hB⟩ := hI.fn hf
      simp only [hf', Bool.and_eq_true] at h ⊢
      obtain ⟨h1, h2⟩ := h
      have e1 := ebeq_sound h1
      have e2 := ebeqs_sound h2
      refine ⟨?_, ?_⟩
      · rw [hB, ← img_erase, e1]; rfl
      · rw [hTs, ← map_img_erase_all, e2, hFs, List.map_append, tysSame, ← List.map_append]
        exact ebeqs_img_self _
    · cases h
  · cases h

end Rel

/-! ## The type check at an instance -/

section Spec
variable {P : Program} {τ σ0 σ : List (Id × Ty)} {GT0 GT : List (Callee × List Ty × List Ty × Ty)}

theorem psubst_types {ρ : Id → Option Ty} : ∀ {ps : List Param}, Inox.TypeSubst.psubst ρ ps = ps →
    Inox.TypeSubst.dsubsts ρ (param_types ps) = param_types ps
  | [], _ => rfl
  | .Param x t :: ps, h => by
    simp only [Inox.TypeSubst.psubst, List.cons.injEq, Param.Param.injEq, true_and] at h
    simp only [param_types, Inox.TypeSubst.dsubsts, h.1, psubst_types h.2]

theorem scalarTy_img {T : Ty} (h : scalarTy T = true) : scalarTy (img τ T) = true := by
  rw [img_scalar h]; exact h

theorem ebeq_img {U T : Ty} (h : ebeq U T = true) : ebeq (img τ U) (img τ T) = true := by
  rw [ebeq_sound h]; exact ebeq_img_self T

theorem ebeqs_img {As Bs : List Ty} (h : ebeqs As Bs = true) :
    ebeqs (As.map (img τ)) (Bs.map (img τ)) = true := by
  rw [ebeqs_sound h]; exact ebeqs_img_self Bs

theorem all_ebeq_img {As : List Ty} {T : Ty} (h : As.all (fun A => ebeq A T) = true) :
    (As.map (img τ)).all (fun A => ebeq A (img τ T)) = true := by
  simp only [List.all_eq_true, List.mem_map] at h ⊢
  rintro _ ⟨A, hA, rfl⟩
  exact ebeq_img (h A hA)

theorem ebeq_img_const {U T : Ty} (hT : img τ T = T) (h : ebeq U T = true) :
    ebeq (img τ U) T = true := by
  rw [← hT]; exact ebeq_img h

theorem isTy_img {U X : Ty} (hU : img τ U = U) (h : isTy U (some X) = true) :
    isTy U (some (img τ X)) = true :=
  ebeq_img_const hU h

theorem all_ebeq_bool {As : List Ty} (h : As.all (fun A => ebeq A .BooleanType) = true) :
    (As.map (img τ)).all (fun A => ebeq A .BooleanType) = true :=
  all_ebeq_img (τ := τ) (T := .BooleanType) h

theorem eqVars_img {Γ0 Γ : List (Id × Ty)} (hC : CtxI P τ Γ0 Γ) {p : Expr}
    (h : eqVars (pCs P) (pSs P) Γ0 p = true) : eqVars (pCs P) (pSs P) Γ p = true := by
  unfold eqVars at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro z hz
  have hz0 := h z hz
  split at hz0
  · rename_i U0 hu0
    obtain ⟨U, hu, -, hq⟩ := hC.2 z U0 hu0
    simp only [hu]; exact hq hz0
  · cases hz0

theorem ctxVars_img {Γ0 Γ : List (Id × Ty)} (hC : CtxI P τ Γ0 Γ) {p : Expr}
    (h : ctxVars Γ0 p = true) : ctxVars Γ p = true := by
  unfold ctxVars at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro z hz
  have hz0 := h z hz
  rw [Option.isSome_iff_exists] at hz0
  obtain ⟨U0, hu0⟩ := hz0
  obtain ⟨U, hu, -⟩ := hC.2 z U0 hu0
  rw [hu]; rfl

/-- The type of a field at the images of the type arguments. -/
theorem selTy_img (hF : FieldsFit P τ) {s sel : Id} {tps : List Ty} {T0 : Ty}
    (h0 : selTy (pCs P) (pSs P) s tps sel = some T0) :
    selTy (pCs P) (pSs P) s (tps.map (img τ)) sel = some (img τ T0) := by
  unfold selTy at h0 ⊢
  cases hls : lookup_sort (pSs P) s with
  | Ok srt =>
    obtain ⟨n, tparams, inv, eq⟩ := srt
    simp only [hls] at h0 ⊢
    by_cases ha : same_arity tparams tps = true
    · have ha' : same_arity tparams (tps.map (img τ)) = true := by rw [same_arity_map]; exact ha
      simp only [ha, ha', ite_true] at h0 ⊢
      rw [filterMap_img hls (same_arity_len ha) (pCs P)
        (fun hm hl hp => hF hm hl _ (pTyOf_mem hp))]
      revert h0
      generalize (pCs P).filterMap _ = L
      intro h0
      cases L with
      | nil => simp at h0
      | cons a rest =>
        simp only [List.map_cons] at h0 ⊢
        split at h0
        · rename_i hall
          obtain rfl := Option.some.inj h0
          rw [ite_eq_left]
          simp only [List.all_eq_true, List.mem_map] at hall ⊢
          rintro _ ⟨U, hU, rfl⟩
          exact ebeq_img (hall U hU)
        · cases h0
    · simp [ha] at h0
  | _ => simp only [hls] at h0; cases h0

set_option hygiene false in
/-- The conditions of the subexpressions, from those of the expression. -/
local macro "prep" : tactic => `(tactic| (
  (try simp only [Inox.TypeSubst.esubst, Inox.TypeSubst.esubsts, Inox.TypeSubst.epsubst] at hX)
  (try injections)
  (try simp only [mmE, mmL, mmP, Bool.and_eq_true] at hm)
  (try casesm* _ ∧ _)))

set_option hygiene false in
/-- Splits on the type of the subexpression `x` at `σ0`, and gives its type at `σ`. -/
local macro "rsub " x:term : tactic => `(tactic| (
  rcases hx0 : tcE (pCs P) (pSs P) GT0 σ0 Γ0 $x with _ | X0
  on_goal 1 => first
    | (simp [hx0, sc1, sc2, isTy] at h0; done)
    | (simp only [hx0] at h0; (repeat' split at h0) <;> simp_all [sc1, sc2, isTy])
  rw [hx0] at h0
  rw [tcE_spec hI hF hT hR hfo $x Γ0 Γ X0 (by assumption) (by assumption) hC hx0]))

set_option hygiene false in
/-- Splits on the types of the subexpressions `x` at `σ0`, and gives their types at `σ`. -/
local macro "rlist " x:term : tactic => `(tactic| (
  rcases hx0 : tcL (pCs P) (pSs P) GT0 σ0 Γ0 $x with _ | X0
  on_goal 1 => first
    | (simp [hx0] at h0; done)
    | (simp only [hx0] at h0; (repeat' split at h0) <;> simp_all)
  rw [hx0] at h0
  rw [tcL_spec hI hF hT hR hfo $x Γ0 Γ X0 (by assumption) (by assumption) hC hx0]))

set_option hygiene false in
/-- Closes a goal from the typing at `σ0`, split on its conditions. -/
local macro "rfin" : tactic => `(tactic| (
  (try simp only [sc1, sc2] at h0 ⊢)
  (repeat' split at h0) <;>
    (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none,
      Option.ite_none_right_eq_some, Bool.and_eq_true] at h0) <;>
    (try casesm* _ ∧ _) <;> (try subst T0) <;> (try simp only [Bool.and_eq_true] at *) <;>
    (try casesm* _ ∧ _) <;>
    first
    | (simp only [↓reduceIte, Bool.and_eq_true, and_self, and_true, true_and, Option.some.injEq,
      Option.map_some, img_int, img_bool, img_unit, img_char, img_real, img_string, img_rm, img_prop,
      img_bv, img_fp, img_set, img_bag, img_map, img_tuple, img_fun, img_adt, erase_img, img_erase,
      scalarTy_img, ebeq_img, ebeq_img_const, isTy_img, ebeqs_img, all_ebeq_bool, *]; done)
    | (have hqT := eqTy_img hT.eqT
       have hqF := eqTy_img hT.eqF
       have hqC := compTy_img hT.comp
       (try simp_all [img_int, img_bool, img_unit, img_char, img_real, img_string, img_rm, img_prop,
        img_bv, img_fp, img_set, img_bag, img_map, img_tuple, img_fun, img_adt, erase_img, img_erase,
        scalarTy_img, ebeq_img, ebeq_img_const, isTy_img, ebeqs_img, all_ebeq_bool,
        List.getElem?_map, tysSame]) <;>
       (repeat' (first | apply And.intro | intro _ _)) <;>
       first
       | exact isTy_img rfl (by assumption)
       | exact ebeq_img_const rfl (by assumption)
       | exact ebeq_img_const rfl (by simp_all))))

set_option hygiene false in
/-- Closes the goal of a proposition, which only asks that its variables be in the context. -/
local macro "rprop" : tactic => `(tactic| (
  split at h0
  · obtain rfl := Option.some.inj h0
    rw [ite_eq_left (ctxVars_img hC (by assumption))]; rfl
  · cases h0))

variable {X : Id → Bool} {m : Bool}

set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
mutual
/-- **The type check at an instance.** An expression that type checks at `σ0`, in the context
`Γ0`, with the instances `GT0`, type checks at `σ` with the image under `τ` of its type, where:
- `σ` gives the type parameters that the expression mentions (`X`) the images under `τ` of what
  `σ0` gives them (`hR`);
- `Γ` gives the variables of `Γ0` the images of their types (`CtxI`);
- `GT` has the images of the instances of `GT0` that the typing finds, and finds the assumptions
  that it finds (`InstR`);
- the fields of the constructors mention only the type parameters of their sorts and those that `τ`
  doesn't bind (`FieldsFit`);
- `τ` gives types with an equality (`TauOk`);
- the expression has no `MapMerge`, or `τ` gives first-order types (`mmE`, `hfo`). -/
theorem tcE_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true) :
    ∀ (e : Expr) (Γ0 Γ : List (Id × Ty)) (T0 : Ty),
      Inox.TypeSubst.esubst (Inox.TypeSubst.outS X) e = e → mmE m e = true → CtxI P τ Γ0 Γ →
      tcE (pCs P) (pSs P) GT0 σ0 Γ0 e = some T0 → tcE (pCs P) (pSs P) GT σ Γ e = some (img τ T0)
  | .Variable x, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    obtain ⟨U0, hu0, rfl⟩ := Option.map_eq_some_iff.1 h0
    obtain ⟨U, hu, he, -⟩ := hC.2 x U0 hu0
    rw [hu, Option.map_some, he, img_erase]
  | .Let y v b, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub v
    exact tcE_spec hI hF hT hR hfo b _ _ T0 (by assumption) (by assumption) (hC.cons hT y X0) h0
  | .Lambda ps b, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    split at h0
    swap
    · cases h0
    rename_i hd
    obtain ⟨B0, hb0, rfl⟩ := Option.map_eq_some_iff.1 h0
    rw [ite_eq_left (by
      rw [Bool.and_eq_true] at hd ⊢
      refine ⟨ctxVars_img hC hd.1, declared_freeTc_self.2 fun x T hx hf => ?_⟩
      obtain ⟨T1, h1⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hd.1 x (fvE_sound _ hf))
      obtain ⟨T2, h2, h3, -⟩ := hC.2 x T1 h1
      rw [hx] at h2; cases h2
      rw [h3]
      rw [← img_erase]
      exact declared_img hT.decl (declared_freeTc_self.1 hd.2 x T1 h1 hf)), comp_map hR (psubst_types (by assumption)),
      tcE_spec hI hF hT hR hfo b _ _ B0 (by assumption) (by assumption) (hC.zip_append hT _ _) hb0,
      Option.map_some, img_fun]
  | .UninterpretedCall f tps args, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rw [comp_map hR (by assumption)]
    rcases hf0 : findInterp GT0 f (erase_all (tps.map (esubst fun x => σ0.lookup x))) with _ | ⟨Ts0, U0⟩
    · simp [hf0] at h0
    obtain ⟨Ts, U, hf, hTs, hU⟩ := hI.unint hf0
    rw [hf0] at h0; rw [hf]
    rlist args
    simp only at h0 ⊢
    split at h0
    · rename_i hs
      obtain rfl := Option.some.inj h0
      rw [hTs, ← map_img_erase_all Ts0, ite_eq_left (show tysSame _ _ = true from ebeqs_img hs), hU, img_erase]
    · cases h0
  | .FunctionInvocation g tps args, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rw [comp_map hR (by assumption)]
    rcases hf0 : findInst GT0 g (erase_all (tps.map (esubst fun x => σ0.lookup x))) with _ | ⟨Ts0, U0⟩
    · simp [hf0] at h0
    obtain ⟨Ts, U, hf, hTs, hU⟩ := hI.fn hf0
    rw [hf0] at h0; rw [hf]
    rlist args
    simp only at h0 ⊢
    split at h0
    · rename_i hs
      obtain rfl := Option.some.inj h0
      rw [hTs, ← map_img_erase_all Ts0, ite_eq_left (show tysSame _ _ = true from ebeqs_img hs), hU, img_erase]
    · cases h0
  | .Error, Γ0, Γ, T0, hX, hm, hC, h0 => by simp [tcE] at h0
  | .IfExpr c t f, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub c
    simp only [isTy] at h0 ⊢
    by_cases hb : ebeq X0 .BooleanType = true
    · obtain rfl := ebeq_sound hb
      have hbb : ebeq (img τ .BooleanType) .BooleanType = true := rfl
      simp only [hbb, hb, ite_true] at h0 ⊢
      by_cases het : isError t = true
      · simp only [het, ite_true] at h0 ⊢
        exact tcE_spec hI hF hT hR hfo f _ _ T0 (by assumption) (by assumption) hC h0
      · by_cases hef : isError f = true
        · simp only [het, hef, ite_true, Bool.false_eq_true, ite_false] at h0 ⊢
          exact tcE_spec hI hF hT hR hfo t _ _ T0 (by assumption) (by assumption) hC h0
        · simp only [het, hef, Bool.false_eq_true, ite_false] at h0 ⊢
          rsub t
          rsub f
          rfin
    · simp only [hb, Bool.false_eq_true, ite_false] at h0; cases h0
  | .ADT c tps args, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rw [comp_map hR (by assumption)]
    generalize erase_all (tps.map (esubst fun x => σ0.lookup x)) = K0 at h0 ⊢
    rcases hs : ctorSortP (pCs P) c with _ | s
    · simp [hs] at h0
    simp only [hs] at h0 ⊢
    rcases hc0 : ctorTys (pCs P) (pSs P) s K0 c with _ | Fs0
    · simp [hc0] at h0
    obtain ⟨Fs, hc, hFs⟩ := ctorTys_img hF hc0
    rw [hc0] at h0; rw [hc]
    rlist args
    simp only at h0 ⊢
    split at h0
    · rename_i hcond
      obtain rfl := Option.some.inj h0
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcond
      obtain rfl := ebeqs_sound h3
      rw [ite_eq_left, img_adt]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨invOk_img hI h1, eqOk_img hI hFs h2⟩, ?_⟩, ?_⟩
      · rw [hFs]; exact ebeqs_img_self _
      · rw [hFs]; exact h4.imp id (eqTys_img hT.eqT _)
    · cases h0
  | .ADTSelector a sel, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a
    cases X0
    case ADTType s tps =>
      simp only [img_adt] at h0 ⊢
      exact selTy_img hF h0
    all_goals simp at h0
  | .TupleSelect a i, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a
    cases X0
    case TupleType Ts0 =>
      simp only [img_tuple] at h0 ⊢
      by_cases hi : 1 ≤ i
      · simp only [hi, ite_true, List.getElem?_map] at h0 ⊢
        rw [h0, Option.map_some]
      · simp [hi] at h0
    all_goals simp at h0
  | .FiniteSet es base, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rw [comp_one (t := base) hR (by assumption)]
    rlist es
    simp only at h0 ⊢
    split at h0
    · rename_i hall
      obtain rfl := Option.some.inj h0
      rw [ite_eq_left (all_ebeq_img hall), img_set]
    · cases h0
  | .FiniteBag es base, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rw [comp_one (t := base) hR (by assumption)]
    split at h0
    · rename_i hcond
      obtain rfl := Option.some.inj h0
      simp only [Bool.and_eq_true] at hcond
      have hp := tcP_spec hI hF hT hR hfo es Γ0 Γ _ _ (by assumption) (by assumption) hC hcond.2
      rw [img_int] at hp
      rw [ite_eq_left, img_bag]
      simp only [Bool.and_eq_true]
      exact ⟨eqTy_img hT.eqT _ hcond.1, hp⟩
    · cases h0
  | .FiniteMap es d kt vt, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rw [comp_one (t := kt) hR (by assumption), comp_one (t := vt) hR (by assumption)]
    rsub d
    simp only at h0 ⊢
    split at h0
    · rename_i hcond
      obtain rfl := Option.some.inj h0
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcond
      rw [ite_eq_left, img_map]
      simp only [Bool.and_eq_true]
      exact ⟨⟨tcP_spec hI hF hT hR hfo es Γ0 Γ _ _ (by assumption) (by assumption) hC h1, ebeq_img h2⟩,
        compTy_img hT.comp _ h3⟩
    · cases h0
  | .MapMerge a0 a1 a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    have hfo' := foTy_img (hfo (by assumption))
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .PropAssume p b, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    split at h0
    · rename_i hcond
      rw [ite_eq_left]
      · exact tcE_spec hI hF hT hR hfo b Γ0 Γ T0 (by assumption) (by assumption) hC h0
      · simp only [Bool.or_eq_true] at hcond ⊢
        exact hcond.imp (eqVars_img hC) (hI.asm (by assumption) hC)
    · cases h0
  | .Assume a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .Application a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rlist a1
    rfin
  | .Forall a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .CharLiteral _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .BVLiteral _ _ _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .IntegerLiteral _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .FractionLiteral _ _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .FPLiteral _ _ _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .BooleanLiteral _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .StringLiteral _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .UnitLiteral, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .RoundNearestTiesToEven, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .RoundNearestTiesToAway, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .RoundTowardPositive, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .RoundTowardNegative, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .RoundTowardZero, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rfin
  | .IsConstructor a0 _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .Equals a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .And a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rlist a0
    rfin
  | .Or a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rlist a0
    rfin
  | .Implies a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .Not a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .StringConcat a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .SubString a0 a1 a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .StringLength a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .Plus a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .Minus a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .UMinus a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .Times a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .Division a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .Remainder a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .Modulo a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .LessThan a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .GreaterThan a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .LessEquals a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .GreaterEquals a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BVNot a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .BVAnd a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BVOr a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BVXor a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BVShiftLeft a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BVAShiftRight a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BVLShiftRight a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BVNarrowingCast a0 _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .BVWideningCast a0 _, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .BVUnsignedToSigned a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .BVSignedToUnsigned a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .BVToInt a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .IntToBV _ _ a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a2
    rfin
  | .FPEquals a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .FPAdd a0 a1 a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .FPSub a0 a1 a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .FPUMinus a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPFMA a0 a1 a2 a3, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rsub a2
    rsub a3
    rfin
  | .FPMul a0 a1 a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .FPDiv a0 a1 a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .FPAbs a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPMax a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .FPMin a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .FPRound a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .Sqrt a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .FPCast _ _ a2 a3, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a2
    rsub a3
    rfin
  | .FPFromBinary _ _ a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a2
    rfin
  | .FPToBV _ _ a2 a3, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a2
    rsub a3
    rfin
  | .FPToReal a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPLessThan a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .FPGreaterThan a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .FPLessEquals a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .FPGreaterEquals a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .FPIsZero a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPIsInfinite a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPIsNaN a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPIsNegative a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPIsPositive a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPIsNormal a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .FPIsSubnormal a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rfin
  | .Tuple a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rlist a0
    rfin
  | .SetAdd a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .ElementOfSet a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .SubsetOf a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .SetIntersection a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .SetUnion a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .SetDifference a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BagAdd a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .MultiplicityInBag a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BagIntersection a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BagUnion a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .BagDifference a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .MapApply a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rfin
  | .MapUpdated a0 a1 a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rsub a0
    rsub a1
    rsub a2
    rfin
  | .PropAnd a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .PropOr a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .PropImplies a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .PropNot a0, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .PropEquals a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .PropIf a0 a1 a2, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .ExtEquals a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .ExtElementOfSet a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
  | .ExtSubsetOf a0 a1, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcE] at h0 ⊢
    prep
    rprop
/-- `tcE_spec` of each expression. -/
theorem tcL_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true) :
    ∀ (es : List Expr) (Γ0 Γ : List (Id × Ty)) (Ts0 : List Ty),
      Inox.TypeSubst.esubsts (Inox.TypeSubst.outS X) es = es → mmL m es = true → CtxI P τ Γ0 Γ →
      tcL (pCs P) (pSs P) GT0 σ0 Γ0 es = some Ts0 → tcL (pCs P) (pSs P) GT σ Γ es = some (Ts0.map (img τ))
  | [], Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcL, Option.some.injEq] at h0 ⊢; subst h0; rfl
  | e :: es, Γ0, Γ, T0, hX, hm, hC, h0 => by
    simp only [tcL] at h0 ⊢
    simp only [Inox.TypeSubst.esubsts, List.cons.injEq] at hX
    simp only [mmL, Bool.and_eq_true] at hm
    obtain ⟨hX1, hX2⟩ := hX
    obtain ⟨hm1, hm2⟩ := hm
    rsub e
    rlist es
    simp only [Option.some.injEq] at h0 ⊢; subst h0; rfl
/-- `tcE_spec` of the pairs of a bag or a map. -/
theorem tcP_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true) :
    ∀ (es : List ExprPair) (Γ0 Γ : List (Id × Ty)) (K0 V0 : Ty),
      Inox.TypeSubst.epsubst (Inox.TypeSubst.outS X) es = es → mmP m es = true → CtxI P τ Γ0 Γ →
      tcP (pCs P) (pSs P) GT0 σ0 Γ0 K0 V0 es = true →
      tcP (pCs P) (pSs P) GT σ Γ (img τ K0) (img τ V0) es = true
  | [], Γ0, Γ, K0, V0, hX, hm, hC, h0 => by simp [tcP]
  | .ExprPair a b :: es, Γ0, Γ, K0, V0, hX, hm, hC, h0 => by
    simp only [tcP, Bool.and_eq_true] at h0 ⊢
    simp only [Inox.TypeSubst.epsubst, List.cons.injEq, ExprPair.ExprPair.injEq] at hX
    simp only [mmP, Bool.and_eq_true] at hm
    obtain ⟨⟨hX1, hX2⟩, hX3⟩ := hX
    obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hm
    obtain ⟨⟨ha, hb⟩, hr⟩ := h0
    refine ⟨⟨?_, ?_⟩, tcP_spec hI hF hT hR hfo es Γ0 Γ K0 V0 hX3 hm3 hC hr⟩
    · split at ha
      · rename_i A0 hA0
        rw [tcE_spec hI hF hT hR hfo a Γ0 Γ A0 hX1 hm1 hC hA0]
        exact ebeq_img ha
      · cases ha
    · split at hb
      · rename_i B0 hB0
        rw [tcE_spec hI hF hT hR hfo b Γ0 Γ B0 hX2 hm2 hC hB0]
        exact ebeq_img hb
      · cases hb
end

end Spec

/-! ## The type check of propositions at an instance -/

section PropSpec
variable {P : Program} {τ σ0 σ : List (Id × Ty)} {GT0 GT : List (Callee × List Ty × List Ty × Ty)}
  {X : Id → Bool} {m : Bool}

theorem zip_map_snd (f : Ty → Ty) : ∀ (ids : List Id) (L : List Ty),
    ids.zip (L.map f) = (ids.zip L).map (fun q => (q.1, f q.2))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: ids, a :: L => by simp only [List.map_cons, List.zip_cons_cons, zip_map_snd f ids L]

theorem paramCtx_img
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    {ps : List Param} (h : Inox.TypeSubst.psubst (Inox.TypeSubst.outS X) ps = ps) :
    paramCtx σ ps = (paramCtx σ0 ps).map (fun q => (q.1, img τ q.2)) := by
  rw [paramCtx, paramCtx, comp_map hR (psubst_types h), zip_map_snd]

mutual
/-- **`tcE_spec` of propositions**: a proposition that type checks at `σ0` does at `σ`. -/
theorem propTc_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true)
    (p : Expr) {Γ0 Γ : List (Id × Ty)} (hX : Inox.TypeSubst.esubst (Inox.TypeSubst.outS X) p = p)
    (hm : mmE m p = true) (hC : CtxI P τ Γ0 Γ)
    (h : propTc (pCs P) (pSs P) GT0 σ0 Γ0 p = true) : propTc (pCs P) (pSs P) GT σ Γ p = true := by
  match p with
  | .Forall ps b =>
    simp only [Inox.TypeSubst.esubst, Expr.Forall.injEq] at hX
    simp only [mmE, Bool.and_eq_true] at hm
    rw [propTc, Bool.and_eq_true] at h ⊢
    rw [paramCtx_img hR hX.1]
    exact ⟨paramsTc_spec hI hF hT hR hfo ps hX.1 hm.1 hC h.1,
      operTc_spec hI hF hT hR hfo b hX.2 hm.2 (hC.append_map hT _) h.2⟩
  | .PropAnd es =>
    simp only [Inox.TypeSubst.esubst, Expr.PropAnd.injEq] at hX
    simp only [mmE] at hm
    rw [propTc] at h ⊢; exact opersTc_spec hI hF hT hR hfo es hX hm hC h
  | .PropOr es =>
    simp only [Inox.TypeSubst.esubst, Expr.PropOr.injEq] at hX
    simp only [mmE] at hm
    rw [propTc] at h ⊢; exact opersTc_spec hI hF hT hR hfo es hX hm hC h
  | .PropNot a =>
    simp only [Inox.TypeSubst.esubst, Expr.PropNot.injEq] at hX
    simp only [mmE] at hm
    rw [propTc] at h ⊢; exact operTc_spec hI hF hT hR hfo a hX hm hC h
  | .PropImplies a b =>
    simp only [Inox.TypeSubst.esubst, Expr.PropImplies.injEq] at hX
    simp only [mmE, Bool.and_eq_true] at hm
    rw [propTc, Bool.and_eq_true] at h ⊢
    exact ⟨operTc_spec hI hF hT hR hfo a hX.1 hm.1 hC h.1, operTc_spec hI hF hT hR hfo b hX.2 hm.2 hC h.2⟩
  | .PropEquals a b =>
    simp only [Inox.TypeSubst.esubst, Expr.PropEquals.injEq] at hX
    simp only [mmE, Bool.and_eq_true] at hm
    rw [propTc, Bool.and_eq_true] at h ⊢
    exact ⟨operTc_spec hI hF hT hR hfo a hX.1 hm.1 hC h.1, operTc_spec hI hF hT hR hfo b hX.2 hm.2 hC h.2⟩
  | .PropIf c a b =>
    simp only [Inox.TypeSubst.esubst, Expr.PropIf.injEq] at hX
    simp only [mmE, Bool.and_eq_true] at hm
    rw [propTc, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨operTc_spec hI hF hT hR hfo c hX.1 hm.1.1 hC h.1.1,
      operTc_spec hI hF hT hR hfo a hX.2.1 hm.1.2 hC h.1.2⟩, operTc_spec hI hF hT hR hfo b hX.2.2 hm.2 hC h.2⟩
  | .Assume .. | .Variable .. | .Let .. | .Application .. | .Lambda .. | .UninterpretedCall .. | .Error
  | .FunctionInvocation .. | .IfExpr .. | .CharLiteral .. | .BVLiteral .. | .IntegerLiteral ..
  | .FractionLiteral .. | .FPLiteral .. | .BooleanLiteral .. | .StringLiteral .. | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative
  | .RoundTowardZero | .ADT .. | .IsConstructor .. | .ADTSelector .. | .Equals .. | .And .. | .Or ..
  | .Implies .. | .Not .. | .StringConcat .. | .SubString .. | .StringLength .. | .Plus .. | .Minus ..
  | .UMinus .. | .Times .. | .Division .. | .Remainder .. | .Modulo .. | .LessThan .. | .GreaterThan ..
  | .LessEquals .. | .GreaterEquals .. | .BVNot .. | .BVAnd .. | .BVOr .. | .BVXor .. | .BVShiftLeft ..
  | .BVAShiftRight .. | .BVLShiftRight .. | .BVNarrowingCast .. | .BVWideningCast ..
  | .BVUnsignedToSigned .. | .BVSignedToUnsigned .. | .BVToInt .. | .IntToBV .. | .FPEquals ..
  | .FPAdd .. | .FPSub .. | .FPUMinus .. | .FPFMA .. | .FPMul .. | .FPDiv .. | .FPAbs .. | .FPMax ..
  | .FPMin .. | .FPRound .. | .Sqrt .. | .FPCast .. | .FPFromBinary .. | .FPToBV .. | .FPToReal ..
  | .FPLessThan .. | .FPGreaterThan .. | .FPLessEquals .. | .FPGreaterEquals .. | .FPIsZero ..
  | .FPIsInfinite .. | .FPIsNaN .. | .FPIsNegative .. | .FPIsPositive .. | .FPIsNormal ..
  | .FPIsSubnormal .. | .Tuple .. | .TupleSelect .. | .FiniteSet .. | .SetAdd .. | .ElementOfSet ..
  | .SubsetOf .. | .SetIntersection .. | .SetUnion .. | .SetDifference .. | .FiniteBag .. | .BagAdd ..
  | .MultiplicityInBag .. | .BagIntersection .. | .BagUnion .. | .BagDifference .. | .FiniteMap ..
  | .MapApply .. | .MapUpdated .. | .MapMerge .. | .PropAssume .. | .ExtEquals .. | .ExtElementOfSet ..
  | .ExtSubsetOf .. => simp only [propTc, Bool.false_eq_true] at h
termination_by (sizeOf p, 0)

/-- `propTc_spec` of operands of propositions. -/
theorem operTc_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true)
    (e : Expr) {Γ0 Γ : List (Id × Ty)} (hX : Inox.TypeSubst.esubst (Inox.TypeSubst.outS X) e = e)
    (hm : mmE m e = true) (hC : CtxI P τ Γ0 Γ)
    (h : operTc (pCs P) (pSs P) GT0 σ0 Γ0 e = true) : operTc (pCs P) (pSs P) GT σ Γ e = true := by
  rw [operTc, Bool.or_eq_true] at h ⊢
  refine h.imp (fun h => ?_) (propTc_spec hI hF hT hR hfo e hX hm hC)
  cases hx : tcE (pCs P) (pSs P) GT0 σ0 Γ0 e with
  | none => rw [hx] at h; simp [isTy] at h
  | some T =>
    rw [hx] at h
    rw [tcE_spec hI hF hT hR hfo e Γ0 Γ T hX hm hC hx]
    exact isTy_img rfl h
termination_by (sizeOf e, 1)

/-- `operTc_spec` of each expression. -/
theorem opersTc_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true)
    (es : List Expr) {Γ0 Γ : List (Id × Ty)} (hX : Inox.TypeSubst.esubsts (Inox.TypeSubst.outS X) es = es)
    (hm : mmL m es = true) (hC : CtxI P τ Γ0 Γ)
    (h : opersTc (pCs P) (pSs P) GT0 σ0 Γ0 es = true) : opersTc (pCs P) (pSs P) GT σ Γ es = true := by
  match es with
  | [] => rw [opersTc]
  | e :: es =>
    simp only [Inox.TypeSubst.esubsts, List.cons.injEq] at hX
    simp only [mmL, Bool.and_eq_true] at hm
    rw [opersTc, Bool.and_eq_true] at h ⊢
    exact ⟨operTc_spec hI hF hT hR hfo e hX.1 hm.1 hC h.1, opersTc_spec hI hF hT hR hfo es hX.2 hm.2 hC h.2⟩
termination_by (sizeOf es, 2)

/-- `propTc_spec` of the predicates of a type. -/
theorem tyTc_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true)
    (T : Ty) {Γ0 Γ : List (Id × Ty)} (hX : Inox.TypeSubst.dsubst (Inox.TypeSubst.outS X) T = T)
    (hm : mmT m T = true) (hC : CtxI P τ Γ0 Γ)
    (h : tyTc (pCs P) (pSs P) GT0 σ0 Γ0 T = true) : tyTc (pCs P) (pSs P) GT σ Γ T = true := by
  match T with
  | .RefinementType x u p =>
    simp only [Inox.TypeSubst.dsubst, Ty.RefinementType.injEq, true_and] at hX
    simp only [mmT, Bool.and_eq_true] at hm
    rw [tyTc, Bool.and_eq_true] at h ⊢
    rw [comp_one hR hX.1]
    exact ⟨tyTc_spec hI hF hT hR hfo u hX.1 hm.1 hC h.1,
      operTc_spec hI hF hT hR hfo p hX.2 hm.2 (hC.cons hT _ _) h.2⟩
  | .TupleType ts =>
    simp only [Inox.TypeSubst.dsubst, Ty.TupleType.injEq] at hX
    simp only [mmT] at hm
    rw [tyTc] at h ⊢; exact tysTc_spec hI hF hT hR hfo ts hX hm hC h
  | .SetType u =>
    simp only [Inox.TypeSubst.dsubst, Ty.SetType.injEq] at hX
    simp only [mmT] at hm
    rw [tyTc] at h ⊢; exact tyTc_spec hI hF hT hR hfo u hX hm hC h
  | .BagType u =>
    simp only [Inox.TypeSubst.dsubst, Ty.BagType.injEq] at hX
    simp only [mmT] at hm
    rw [tyTc] at h ⊢; exact tyTc_spec hI hF hT hR hfo u hX hm hC h
  | .MapType u w =>
    simp only [Inox.TypeSubst.dsubst, Ty.MapType.injEq] at hX
    simp only [mmT, Bool.and_eq_true] at hm
    rw [tyTc, Bool.and_eq_true] at h ⊢
    exact ⟨tyTc_spec hI hF hT hR hfo u hX.1 hm.1 hC h.1, tyTc_spec hI hF hT hR hfo w hX.2 hm.2 hC h.2⟩
  | .FunctionType ts u =>
    simp only [Inox.TypeSubst.dsubst, Ty.FunctionType.injEq] at hX
    simp only [mmT, Bool.and_eq_true] at hm
    rw [tyTc, Bool.and_eq_true] at h ⊢
    exact ⟨tysTc_spec hI hF hT hR hfo ts hX.1 hm.1 hC h.1, tyTc_spec hI hF hT hR hfo u hX.2 hm.2 hC h.2⟩
  | .PiType ps u =>
    simp only [Inox.TypeSubst.dsubst, Ty.PiType.injEq] at hX
    simp only [mmT, Bool.and_eq_true] at hm
    rw [tyTc, Bool.and_eq_true] at h ⊢
    rw [paramCtx_img hR hX.1]
    exact ⟨paramsTc_spec hI hF hT hR hfo ps hX.1 hm.1 hC h.1,
      tyTc_spec hI hF hT hR hfo u hX.2 hm.2 (hC.append_map hT _) h.2⟩
  | .SigmaType ps u =>
    simp only [Inox.TypeSubst.dsubst, Ty.SigmaType.injEq] at hX
    simp only [mmT, Bool.and_eq_true] at hm
    rw [tyTc, Bool.and_eq_true] at h ⊢
    rw [paramCtx_img hR hX.1, ← List.map_reverse]
    exact ⟨paramsTc_spec hI hF hT hR hfo ps hX.1 hm.1 hC h.1,
      tyTc_spec hI hF hT hR hfo u hX.2 hm.2 (hC.append_map hT _) h.2⟩
  | .ADTType .. | .TypeParameter _ | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType .. | .FPType .. | .RoundingModeType | .PropType => simp [tyTc]
termination_by (sizeOf T, 0)

/-- `tyTc_spec` of each type. -/
theorem tysTc_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true)
    (Ts : List Ty) {Γ0 Γ : List (Id × Ty)} (hX : Inox.TypeSubst.dsubsts (Inox.TypeSubst.outS X) Ts = Ts)
    (hm : mmTs m Ts = true) (hC : CtxI P τ Γ0 Γ)
    (h : tysTc (pCs P) (pSs P) GT0 σ0 Γ0 Ts = true) : tysTc (pCs P) (pSs P) GT σ Γ Ts = true := by
  match Ts with
  | [] => rw [tysTc]
  | T :: Ts =>
    simp only [Inox.TypeSubst.dsubsts, List.cons.injEq] at hX
    simp only [mmTs, Bool.and_eq_true] at hm
    rw [tysTc, Bool.and_eq_true] at h ⊢
    exact ⟨tyTc_spec hI hF hT hR hfo T hX.1 hm.1 hC h.1, tysTc_spec hI hF hT hR hfo Ts hX.2 hm.2 hC h.2⟩
termination_by (sizeOf Ts, 0)

/-- `tyTc_spec` of the types of parameters, each in the context of those before it. -/
theorem paramsTc_spec (hI : InstR P τ GT0 GT σ0 σ X) (hF : FieldsFit P τ) (hT : TauOk P τ)
    (hR : ∀ x, X x = true → erase (esubst (fun y => σ.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => σ0.lookup y) (.TypeParameter x))))
    (hfo : m = true → ∀ x, foTy (pSs P) (foSorts (pCs P) (pSs P)) (img τ (.TypeParameter x)) = true)
    (ps : List Param) {Γ0 Γ : List (Id × Ty)} (hX : Inox.TypeSubst.psubst (Inox.TypeSubst.outS X) ps = ps)
    (hm : mmPs m ps = true) (hC : CtxI P τ Γ0 Γ)
    (h : paramsTc (pCs P) (pSs P) GT0 σ0 Γ0 ps = true) : paramsTc (pCs P) (pSs P) GT σ Γ ps = true := by
  match ps with
  | [] => rw [paramsTc]
  | .Param x T :: ps =>
    simp only [Inox.TypeSubst.psubst, List.cons.injEq, Param.Param.injEq, true_and] at hX
    simp only [mmPs, Bool.and_eq_true] at hm
    rw [paramsTc, Bool.and_eq_true] at h ⊢
    rw [comp_one hR hX.1]
    exact ⟨tyTc_spec hI hF hT hR hfo T hX.1 hm.1 hC h.1,
      paramsTc_spec hI hF hT hR hfo ps hX.2 hm.2 (hC.cons hT _ _) h.2⟩
termination_by (sizeOf ps, 0)
end

end PropSpec


/-! ## Types with an equality are types of bag elements and comparable -/

section Fix
variable {α : Type} (ok : List α → α → Bool) (g : Nat → List α → List α)
  (h0 : ∀ E, g 0 E = E) (hs : ∀ k E, g (k + 1) E = g k (E.filter (ok E)))
include h0 hs

theorem iter_fixed : ∀ k E, E.all (ok E) = true → g k E = E
  | 0, E, _ => h0 E
  | k + 1, E, h => by rw [hs, List.filter_eq_self.2 (fun a ha => List.all_eq_true.1 h a ha)]; exact iter_fixed k E h

/-- Rounds from a list shorter than their number end at a list that `ok` holds of throughout. -/
theorem iter_checked : ∀ k E, E.length < k → (g k E).all (ok (g k E)) = true
  | 0, _, h => by omega
  | k + 1, E, h => by
    by_cases ha : E.all (ok E) = true
    · rw [iter_fixed ok g h0 hs _ E ha]; exact ha
    · rw [hs]
      apply iter_checked k
      have hlt : (E.filter (ok E)).length < E.length := by
        apply List.length_filter_lt_length_iff_exists.2
        simp only [List.all_eq_true, not_forall] at ha
        obtain ⟨x, hx, hn⟩ := ha
        exact ⟨x, hx, by simpa using hn⟩
      omega

/-- A list that `ok` holds of throughout, given the list itself, stays in the rounds from any list that
holds it, where `ok` holds of more given more. -/
theorem iter_sub (hmono : ∀ E E' s, (∀ x ∈ E, x ∈ E') → ok E s = true → ok E' s = true)
    (Y : List α) (hY : ∀ s ∈ Y, ok Y s = true) : ∀ k E, (∀ x ∈ Y, x ∈ E) → ∀ x ∈ Y, x ∈ g k E
  | 0, E, h => by rw [h0]; exact h
  | k + 1, E, h => by
    rw [hs]
    apply iter_sub hmono Y hY k
    intro x hx
    exact List.mem_filter.2 ⟨h x hx, hmono Y E x h (hY x hx)⟩
end Fix

mutual
theorem eqTy_mono {ss : List ADTSort} {E E' : List Id} {B B' : Bool} (hE : ∀ x ∈ E, x ∈ E')
    (hB : B = true → B' = true) : ∀ T : Ty, eqTy ss E B T = true → eqTy ss E' B' T = true
  | .TupleType ts, h => by simp only [eqTy] at h ⊢; exact eqTys_mono hE hB ts h
  | .SetType u, h => by
    simp only [eqTy, Bool.and_eq_true] at h ⊢; exact ⟨hB h.1, eqTy_mono hE hB u h.2⟩
  | .BagType u, h => by simp only [eqTy] at h ⊢; exact eqTy_mono hE hB u h
  | .MapType u w, h => by
    simp only [eqTy, Bool.and_eq_true] at h ⊢
    exact ⟨hB h.1, eqTy_mono hE hB u h.2.1, eqTy_mono hE hB w h.2.2⟩
  | .ADTType s ts, h => by
    simp only [eqTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact h.imp (fun h => ⟨hB h.1, h.2⟩) (fun h => ⟨⟨hE s h.1.1, h.1.2⟩, eqTys_mono hE hB ts h.2⟩)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ => rfl
  | .PropType, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [eqTy] at h
theorem eqTys_mono {ss : List ADTSort} {E E' : List Id} {B B' : Bool} (hE : ∀ x ∈ E, x ∈ E')
    (hB : B = true → B' = true) : ∀ ts : List Ty, eqTys ss E B ts = true → eqTys ss E' B' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [eqTys, Bool.and_eq_true] at h ⊢; exact ⟨eqTy_mono hE hB t h.1, eqTys_mono hE hB ts h.2⟩
end

mutual
theorem compTy_mono {E E' : List Id} (hE : ∀ x ∈ E, x ∈ E') :
    ∀ T : Ty, compTy E T = true → compTy E' T = true
  | .TupleType ts, h => by simp only [compTy] at h ⊢; exact compTys_mono hE ts h
  | .SetType u, h | .BagType u, h => by simp only [compTy] at h ⊢; exact compTy_mono hE u h
  | .MapType u w, h => by
    simp only [compTy, Bool.and_eq_true] at h ⊢; exact ⟨compTy_mono hE u h.1, compTy_mono hE w h.2⟩
  | .ADTType s ts, h => by
    simp only [compTy, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨hE s h.1, compTys_mono hE ts h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => rfl
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [compTy] at h
theorem compTys_mono {E E' : List Id} (hE : ∀ x ∈ E, x ∈ E') :
    ∀ ts : List Ty, compTys E ts = true → compTys E' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [compTys, Bool.and_eq_true] at h ⊢; exact ⟨compTy_mono hE t h.1, compTys_mono hE ts h.2⟩
end

mutual
/-- Types whose related values are the same are comparable. -/
theorem compTy_of_eqTy {ss : List ADTSort} {E E' : List Id} (hE : ∀ x ∈ E, x ∈ E') :
    ∀ T : Ty, eqTy ss E false T = true → compTy E' T = true
  | .TupleType ts, h => by simp only [eqTy] at h; simp only [compTy]; exact compTys_of_eqTys hE ts h
  | .SetType u, h | .MapType u _, h => by simp [eqTy] at h
  | .BagType u, h => by simp only [eqTy] at h; simp only [compTy]; exact compTy_of_eqTy hE u h
  | .ADTType s ts, h => by
    simp only [eqTy, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [compTy, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hE s h.1.1, compTys_of_eqTys hE ts h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ => rfl
  | .PropType, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [eqTy] at h
theorem compTys_of_eqTys {ss : List ADTSort} {E E' : List Id} (hE : ∀ x ∈ E, x ∈ E') :
    ∀ ts : List Ty, eqTys ss E false ts = true → compTys E' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [eqTys, Bool.and_eq_true] at h; simp only [compTys, Bool.and_eq_true]
    exact ⟨compTy_of_eqTy hE t h.1, compTys_of_eqTys hE ts h.2⟩
end

theorem lookup_sort_mem : ∀ {ss : List ADTSort} {s : Id} {srt : ADTSort}, lookup_sort ss s = .Ok srt →
    s ∈ ss.map fun | .Sort s _ _ _ => s
  | [], _, _, h => by simp [lookup_sort] at h
  | .Sort t tp inv eq :: ss, s, srt, h => by
    simp only [lookup_sort] at h
    split at h
    · rename_i hst; subst hst; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_sort_mem h)

theorem sortFieldsEq_mono {cs : List Constructor} {ss : List ADTSort} {E E' : List Id} {B B' : Bool}
    (hE : ∀ x ∈ E, x ∈ E') (hB : B = true → B' = true) {s : Id}
    (h : sortFieldsEq cs ss E B s = true) : sortFieldsEq cs ss E' B' s = true := by
  unfold sortFieldsEq at h ⊢
  split at h
  · simp only [List.all_eq_true] at h ⊢
    intro k hk
    obtain ⟨c', s', fs⟩ := k
    have := h _ hk
    simp only [Bool.or_eq_true, List.all_eq_true] at this ⊢
    exact this.imp id fun h t ht => eqTy_mono hE hB t (h t ht)
  · cases h

theorem sortFieldsEq_names {cs : List Constructor} {ss : List ADTSort} {E : List Id} {B : Bool} {s : Id}
    (h : sortFieldsEq cs ss E B s = true) : s ∈ ss.map fun | .Sort s _ _ _ => s := by
  unfold sortFieldsEq at h
  split at h
  · rename_i srt hl; exact lookup_sort_mem hl
  · cases h

/-- The sorts whose related values are the same have an equality for bags. -/
theorem eqSorts_false_sub (cs : List Constructor) (ss : List ADTSort) :
    ∀ x ∈ eqSorts cs ss false, x ∈ eqSorts cs ss true := by
  have hY : ∀ s ∈ eqSorts cs ss false, sortFieldsEq cs ss (eqSorts cs ss false) true s = true :=
    fun s hs => sortFieldsEq_mono (fun _ h => h) (fun h => by cases h) (eqSorts_ok hs)
  have hsub := iter_sub (fun E s => sortFieldsEq cs ss E true s) (eqSortsIter cs ss true)
    (fun _ => rfl) (fun _ _ => rfl) (fun E E' s hE h => sortFieldsEq_mono hE id h) _ hY
    (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s) (fun x hx => sortFieldsEq_names (eqSorts_ok hx))
  have hc := iter_checked (fun E s => sortFieldsEq cs ss E true s) (eqSortsIter cs ss true)
    (fun _ => rfl) (fun _ _ => rfl) (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
    (by simp)
  intro x hx
  unfold eqSorts
  dsimp only
  rw [ite_eq_left hc]
  exact hsub x hx

theorem sortFieldsComp_of_eq {cs : List Constructor} {ss : List ADTSort} {E E' : List Id}
    (hE : ∀ x ∈ E, x ∈ E') {s : Id} (h : sortFieldsEq cs ss E false s = true) :
    sortFieldsComp cs E' s = true := by
  unfold sortFieldsEq at h
  unfold sortFieldsComp
  split at h
  · simp only [List.all_eq_true] at h ⊢
    intro k hk
    obtain ⟨c', s', fs⟩ := k
    have := h _ hk
    simp only [Bool.or_eq_true] at this ⊢
    refine this.imp id fun h => ?_
    revert h
    generalize erase_all (param_types fs) = L
    intro h
    induction L with
    | nil => rfl
    | cons t L ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [compTys, Bool.and_eq_true]
      exact ⟨compTy_of_eqTy hE t h.1, ih h.2⟩
  · cases h

/-- The sorts whose related values are the same are comparable. -/
theorem eqSorts_false_comp (cs : List Constructor) (ss : List ADTSort) :
    ∀ x ∈ eqSorts cs ss false, x ∈ compSorts cs ss := by
  have hY : ∀ s ∈ eqSorts cs ss false, sortFieldsComp cs (eqSorts cs ss false) s = true :=
    fun s hs => sortFieldsComp_of_eq (fun _ h => h) (eqSorts_ok hs)
  have hmono : ∀ E E' s, (∀ x ∈ E, x ∈ E') → sortFieldsComp cs E s = true → sortFieldsComp cs E' s = true := by
    intro E E' s hE h
    unfold sortFieldsComp at h ⊢
    simp only [List.all_eq_true] at h ⊢
    intro k hk
    obtain ⟨c', s', fs⟩ := k
    have := h _ hk
    simp only [Bool.or_eq_true] at this ⊢
    refine this.imp id fun h => ?_
    revert h
    generalize erase_all (param_types fs) = L
    intro h
    exact compTys_mono hE L h
  have hsub := iter_sub (fun E s => sortFieldsComp cs E s) (compSortsIter cs)
    (fun _ => rfl) (fun _ _ => rfl) hmono _ hY
    (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s) (fun x hx => sortFieldsEq_names (eqSorts_ok hx))
  have hc := iter_checked (fun E s => sortFieldsComp cs E s) (compSortsIter cs)
    (fun _ => rfl) (fun _ _ => rfl) (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
    (by simp)
  intro x hx
  unfold compSorts
  dsimp only
  rw [ite_eq_left hc]
  exact hsub x hx

/-- **`TauOk` from types with an equality alone.** -/
theorem TauOk.of_eqTy {P : Program} {τ : List (Id × Ty)}
    (h : ∀ x, eqTy (pSs P) (eqSorts (pCs P) (pSs P) false) false (img τ (.TypeParameter x)) = true)
    (hd : ∀ x U, τ.lookup x = some U → declared_type (pSs P) U = true) : TauOk P τ where
  decl := hd
  eqF := h
  eqT x := eqTy_mono (eqSorts_false_sub _ _) (fun h => by cases h) _ (h x)
  comp x := compTy_of_eqTy (eqSorts_false_comp _ _) _ (h x)

end Inox.Joined
