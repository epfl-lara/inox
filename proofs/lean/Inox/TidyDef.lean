/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
public import Inox.SumTree
public import Inox.ExprEq
import all Inox.Semantics

@[expose] public section

/-!
# Tidy encodings

The encoder's trees keep the keys of their operands: the intersection of `{1 ↦ 1}` and `{2 ↦ 1}` is
`Node(2, Elem(1, 1), Elem(2, 1))`, whose keys `1` and `2` have the multiplicity 0. Such a tree encodes the empty
bag, and it is of the encoded type of a bag of refined elements only where its keys of the multiplicity 0 satisfy
the refinement too. A typed value of the input relates to encodings that aren't of the encoded type, then, where its
type has bags of refined elements: a function `Int → Bag[{y : Int | 0 < y}]` may encode to a function whose
results keep keys `y ≤ 0`.

What the encoded type then asks of the encoding, besides relating, is that it is tidy (`Tidy`): its trees give each
of their keys a positive multiplicity (`SumTree`), and so do those that its functions give as results, at the
positions of the type that have bags of refined elements, or of elements that `ow` doesn't take, such as those of
sorts with invariants, whose encodings are typed only where they relate to typed values. Elsewhere (`tidyFree`), every
value is tidy.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

mutual
/-- Whether the type has no bags of refined elements, nor of elements that `ow` doesn't take, but in the
parameters of functions, so that every value of it is tidy. -/
def tidyFree (ow : Ty → Bool) : Ty → Bool
  | .RefinementType _ t _ => tidyFree ow t
  | .FunctionType _ u => tidyFree ow u
  | .PiType _ u => tidyFree ow u
  | .TupleType ts => tidyFrees ow ts
  | .SigmaType ps u => tidyFreePs ow ps && tidyFree ow u
  | .BagType A => Inox.Input.tyEq (erase A) A && ow A
  | .SetType A => tidyFree ow A
  | .MapType A B => tidyFree ow A && tidyFree ow B
  | .ADTType _ ts => tidyFrees ow ts
  | _ => true
def tidyFrees (ow : Ty → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => tidyFree ow t && tidyFrees ow ts
def tidyFreePs (ow : Ty → Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => tidyFree ow t && tidyFreePs ow ps
end

/-- The types of elements whose bags need not be tidy for the signature `S`: those at whose encoded types the
encoder doesn't drop the keys of multiplicity 0 from the bags that functions give. The bags of other elements are
tidy where they are the results of functions that drop these keys (`Inox.Bags.dropsAt`). -/
def keptAt (N : Names) (S : Sig) (A : Ty) : Bool := !S.dropTys (encTy N A)

/-- The values of the encoded program at the encoded type `X` whose trees, along the encoder's bags whose elements are
the encoder's bags, give each of their keys a positive multiplicity: the keys of the trees of `walk` at the types whose
inner keys it drops too. -/
def WSum (N : Names) : Ty → Value → Prop
  | .ADTType s [Y], v => s = N.wbag → ∃ tps t, v = .ADTV N.wrap tps [t] ∧ SumTree N t ∧
      ∀ k ∈ Inox.Bags.tkeys N t, WSum N Y k
  | .RefinementType _ X _, v => WSum N X v
  | _, _ => True

theorem wsum_erase (N : Names) : ∀ (X : Ty) (v : Value), WSum N (erase X) v ↔ WSum N X v
  | .ADTType s [Y], v => by
    simp only [erase, erase_all, WSum]
    refine imp_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ => wsum_erase N Y k
  | .ADTType s [], v | .ADTType s (_ :: _ :: _), v => by simp [erase, erase_all, WSum]
  | .RefinementType x X p, v => by simp only [erase, WSum]; exact wsum_erase N X v
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _
  | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _ | .FunctionType _ _, _
  | .PiType _ _, _ | .SigmaType _ _, _ => by simp [erase, WSum]

/-- The arguments `vs` of the encoded program `P` at the types `ts` of the input: they have types, or are arguments of
parameters, whose erasures are the encodings of the erasures of `ts`, in some variables. The results of functions are
tidy at such arguments. -/
def TArgs (O : Oracle) (P : Program) (N : Names) (ts : List Ty) (vs : List Value) : Prop :=
  ∃ vars, (∃ ts', erase_all ts' = encTys N (erase_all ts) ∧ O.have_types P (.Env [] vars) vs ts' = true) ∨
    (∃ ps', erase_params ps' = encTys N (erase_all ts) ∧ O.params_have_types P (.Env [] vars) vs ps' = true)

/-- The tidy values of the encoded program `P` at the type `T` of the input: at the positions of `T` that have
bags of refined elements, or of elements that `ow` doesn't take, the trees give each of their keys a positive
multiplicity, also in the results of functions at arguments of the encodings of their types (`TArgs`). -/
inductive Tidy (O : Oracle) (P : Program) (N : Names) (ow : Ty → Bool) : Ty → Value → Prop
  | free {T : Ty} {v : Value} (h : tidyFree ow T = true) : Tidy O P N ow T v
  | bag {A : Ty} {tps : List Ty} {t : Value} (h : SumTree N t) (hk : ∀ k ∈ Inox.Bags.tkeys N t, WSum N (encTy N A) k) :
      Tidy O P N ow (.BagType A) (.ADTV N.wrap tps [t])
  | refine {x : Id} {t : Ty} {p : Expr} {v : Value} (h : Tidy O P N ow t v) :
      Tidy O P N ow (.RefinementType x t p) v
  | fn {ts : List Ty} {u : Ty} {f : Value}
      (h : ∀ qa, O.ConsistentC qa → ∀ vs n r, TArgs O P N ts vs → apply_with O qa P true n f vs = .Ok r →
        Tidy O P N ow u r) :
      Tidy O P N ow (.FunctionType ts u) f
  | pi {ps : List Param} {u : Ty} {f : Value}
      (h : ∀ qa, O.ConsistentC qa → ∀ vs n r, TArgs O P N (erase_params ps) vs → apply_with O qa P true n f vs = .Ok r →
        Tidy O P N ow u r) :
      Tidy O P N ow (.PiType ps u) f
  | tupleCons {t : Ty} {ts : List Ty} {v : Value} {vs : List Value} (h : Tidy O P N ow t v)
      (hr : Tidy O P N ow (.TupleType ts) (.TupleV vs)) : Tidy O P N ow (.TupleType (t :: ts)) (.TupleV (v :: vs))
  | sigmaLast {U : Ty} {v : Value} (h : Tidy O P N ow U v) : Tidy O P N ow (.SigmaType [] U) (.TupleV [v])
  | sigmaCons {x : Id} {A U : Ty} {ps : List Param} {v : Value} {vs : List Value} (h : Tidy O P N ow A v)
      (hr : Tidy O P N ow (.SigmaType ps U) (.TupleV vs)) :
      Tidy O P N ow (.SigmaType (.Param x A :: ps) U) (.TupleV (v :: vs))

section
variable {O : Oracle} {P : Program} {N : Names} {ow : Ty → Bool}

theorem Tidy.refine_inv {x : Id} {t : Ty} {p : Expr} {v : Value} (h : Tidy O P N ow (.RefinementType x t p) v) :
    Tidy O P N ow t v := by
  cases h with
  | free h => exact .free (by simpa only [tidyFree] using h)
  | refine h => exact h

/-- The results of a tidy function at arguments of the encodings of its types are tidy. -/
theorem Tidy.results {ts : List Ty} {u : Ty} {f : Value} (h : Tidy O P N ow (.FunctionType ts u) f) :
    ∀ qa, O.ConsistentC qa → ∀ vs n r, TArgs O P N ts vs → apply_with O qa P true n f vs = .Ok r →
      Tidy O P N ow u r := by
  cases h with
  | free h => exact fun _ _ _ _ _ _ _ => .free (by simpa only [tidyFree] using h)
  | fn h => exact h

theorem Tidy.pi_results {ps : List Param} {u : Ty} {f : Value} (h : Tidy O P N ow (.PiType ps u) f) :
    ∀ qa, O.ConsistentC qa → ∀ vs n r, TArgs O P N (erase_params ps) vs → apply_with O qa P true n f vs = .Ok r →
      Tidy O P N ow u r := by
  cases h with
  | free h => exact fun _ _ _ _ _ _ _ => .free (by simpa only [tidyFree] using h)
  | pi h => exact h

theorem Tidy.tuple_inv {t : Ty} {ts : List Ty} {v : Value} {vs : List Value}
    (h : Tidy O P N ow (.TupleType (t :: ts)) (.TupleV (v :: vs))) :
    Tidy O P N ow t v ∧ Tidy O P N ow (.TupleType ts) (.TupleV vs) := by
  cases h with
  | free h =>
    simp only [tidyFree, tidyFrees, Bool.and_eq_true] at h
    exact ⟨.free h.1, .free (by simpa only [tidyFree] using h.2)⟩
  | tupleCons h hr => exact ⟨h, hr⟩

theorem Tidy.sigmaLast_inv {U : Ty} {v : Value} (h : Tidy O P N ow (.SigmaType [] U) (.TupleV [v])) :
    Tidy O P N ow U v := by
  cases h with
  | free h =>
    simp only [tidyFree, tidyFreePs, Bool.true_and] at h
    exact .free h
  | sigmaLast h => exact h

theorem Tidy.sigmaCons_inv {x : Id} {A U : Ty} {ps : List Param} {v : Value} {vs : List Value}
    (h : Tidy O P N ow (.SigmaType (.Param x A :: ps) U) (.TupleV (v :: vs))) :
    Tidy O P N ow A v ∧ Tidy O P N ow (.SigmaType ps U) (.TupleV vs) := by
  cases h with
  | free h =>
    simp only [tidyFree, tidyFreePs, Bool.and_eq_true] at h
    exact ⟨.free h.1.1, .free (by simp only [tidyFree, h.1.2, h.2, Bool.and_self])⟩
  | sigmaCons h hr => exact ⟨h, hr⟩

/-- The elements of a tidy set are tidy. -/
theorem Tidy.set_inv {A : Ty} {v : Value} (h : Tidy O P N ow (.SetType A) v) (x : Value) : Tidy O P N ow A x := by
  cases h with
  | free h => exact .free (by simpa only [tidyFree] using h)

/-- The keys and values of a tidy map are tidy. -/
theorem Tidy.map_inv {A B : Ty} {v : Value} (h : Tidy O P N ow (.MapType A B) v) (x y : Value) :
    Tidy O P N ow A x ∧ Tidy O P N ow B y := by
  cases h with
  | free h =>
    simp only [tidyFree, Bool.and_eq_true] at h
    exact ⟨.free h.1, .free h.2⟩

end

mutual
/-- `tidyFree` where `ow` takes more types. -/
theorem tidyFree_mono {ow ow' : Ty → Bool} (hw : ∀ A, ow A = true → ow' A = true) :
    ∀ {t : Ty}, tidyFree ow t = true → tidyFree ow' t = true
  | .RefinementType _ t _, h | .FunctionType _ t, h | .PiType _ t, h | .SetType t, h => by
    simp only [tidyFree] at h ⊢; exact tidyFree_mono hw h
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [tidyFree] at h ⊢; exact tidyFrees_mono hw h
  | .SigmaType ps u, h => by
    simp only [tidyFree, Bool.and_eq_true] at h ⊢; exact ⟨tidyFreePs_mono hw h.1, tidyFree_mono hw h.2⟩
  | .BagType A, h => by
    simp only [tidyFree, Bool.and_eq_true] at h ⊢; exact ⟨h.1, hw A h.2⟩
  | .MapType A B, h => by
    simp only [tidyFree, Bool.and_eq_true] at h ⊢; exact ⟨tidyFree_mono hw h.1, tidyFree_mono hw h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [tidyFree]
theorem tidyFrees_mono {ow ow' : Ty → Bool} (hw : ∀ A, ow A = true → ow' A = true) :
    ∀ {ts : List Ty}, tidyFrees ow ts = true → tidyFrees ow' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tidyFrees, Bool.and_eq_true] at h ⊢; exact ⟨tidyFree_mono hw h.1, tidyFrees_mono hw h.2⟩
theorem tidyFreePs_mono {ow ow' : Ty → Bool} (hw : ∀ A, ow A = true → ow' A = true) :
    ∀ {ps : List Param}, tidyFreePs ow ps = true → tidyFreePs ow' ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [tidyFreePs, Bool.and_eq_true] at h ⊢; exact ⟨tidyFree_mono hw h.1, tidyFreePs_mono hw h.2⟩
end

end Inox.Encoded

namespace Inox.Bags
open Inox.Semantics Inox.Encoded

/-- The type of the elements at which the encoder drops the keys of multiplicity 0 from the bags of a component of
the type `t` of a tuple that it rebuilds (`rebuildTuple`): the encoding of that of the elements of a bag, where `D`
takes it and the type of the elements doesn't mention the datatype of the encoder. -/
def rebuildT (N : Names) (D : Ty → Bool) : Ty → Option Ty
  | .BagType A => if D (encTy N A) && noBag N A then some (encTy N A) else none
  | _ => none

theorem rebuildT_some {N : Names} {D : Ty → Bool} {t B : Ty} (h : rebuildT N D t = some B) :
    ∃ A, t = .BagType A ∧ B = encTy N A ∧ D (encTy N A) = true ∧ noBag N A = true := by
  cases t <;> simp only [rebuildT, reduceCtorEq] at h
  rename_i A
  split at h
  · next hc => cases h; exact ⟨A, rfl, rfl, by simp only [Bool.and_eq_true] at hc; exact hc⟩
  · cases h

/-- The tuples of the types `ts` whose encodings the encoder rebuilds: some components are bags at whose types of
elements it drops keys (`rebuildT`), and the others are types that the encoder leaves as they are. -/
def dropTuple (N : Names) (D : Ty → Bool) (ts : List Ty) : Bool :=
  ts.any (fun t => (rebuildT N D t).isSome) &&
    ts.all (fun t => (rebuildT N D t).isSome || Inox.Input.tyEq (encTy N t) t)

/-- The types of functions without refinements whose encodings drop the keys of multiplicity 0 from the bags they
give: those whose results are bags of elements at whose encoded type the signature has a function that does, where
the type of the elements doesn't mention the datatype of the encoder, or tuples that the encoder rebuilds with the keys
dropped from such bags (`dropTuple`). -/
def dropsAt (N : Names) (S : Sig) : Ty → Bool
  | .FunctionType _ (.BagType A) => S.drop.isSome && S.dropTys (encTy N A) && noBag N A
  | .FunctionType _ (.TupleType ts) => S.drop.isSome && dropTuple N S.dropTys ts
  | _ => false

end Inox.Bags
