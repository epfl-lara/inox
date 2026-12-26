/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeOfSubst
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The checks of types under substitutions and encodings

The checks that `type_of` makes of the types that it computes (`comparable_type`, `eq_type`, which is
`bag_elem_type` and the equalities of fields, and `fo_type`) look at the structure of a type and accept
type parameters. So:

- **up** (`cmp_sty`, `eq_sty`, `fo_sty`): a type that passes, whose type parameters satisfy `p`
  (`tpsP`), passes at its image under `σ` where the images of those that satisfy `p` pass;
- **down** (`sty_cmp`, `sty_eq`, `sty_fo`): where the image of a type passes, the image of each type
  parameter that the check reads (`relC`, `relE`, `relF`) passes;
- **encoding** (`cmp_enc`, `eq_enc`, `fo_enc`): the encoding of a type that passes in the input passes in
  the encoded program, where its sorts are those of the input;
- in the input, a declared type with an equality compares (`eq_cmp`).
-/

namespace Inox.TypeOfSubst

open Inox.Semantics Inox.Encoded Inox.BagInput

@[simp] theorem sty_ref (σ : List Param) (y : Id) (u : Ty) (p : Expr) :
    sty σ (.RefinementType y u p) = sty σ u := rfl

mutual
/-- Whether the type parameters of a type, outside of the predicates of refinements, satisfy `p`. -/
def tpsP (p : Id → Bool) : Ty → Bool
  | .TypeParameter a => p a
  | .TupleType ts | .ADTType _ ts => tpsPL p ts
  | .SetType t | .BagType t | .RefinementType _ t _ => tpsP p t
  | .MapType k v => tpsP p k && tpsP p v
  | .FunctionType ts t => tpsPL p ts && tpsP p t
  | .PiType ps t | .SigmaType ps t => tpsPP p ps && tpsP p t
  | _ => true
def tpsPL (p : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => tpsP p t && tpsPL p ts
def tpsPP (p : Id → Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => tpsP p t && tpsPP p ps
end

/-! ## The type parameters that a check reads -/

mutual
/-- `x` occurs in the type, where `comparable_type` reads it. -/
def relC (x : Id) : Ty → Bool
  | .TypeParameter y => y == x
  | .TupleType ts | .ADTType _ ts => relCL x ts
  | .SetType u | .BagType u | .RefinementType _ u _ => relC x u
  | .MapType k v => relC x k || relC x v
  | _ => false
def relCL (x : Id) : List Ty → Bool
  | [] => false
  | t :: ts => relC x t || relCL x ts
end

mutual
/-- `x` occurs in the type, where `eq_type` reads it: not below a sort with an equality. -/
def relE (ss : List ADTSort) (x : Id) : Ty → Bool
  | .TypeParameter y => y == x
  | .TupleType ts => relEL ss x ts
  | .ADTType s ts => !sort_has_equality ss s && relEL ss x ts
  | .SetType u | .BagType u | .RefinementType _ u _ => relE ss x u
  | .MapType k v => relE ss x k || relE ss x v
  | _ => false
def relEL (ss : List ADTSort) (x : Id) : List Ty → Bool
  | [] => false
  | t :: ts => relE ss x t || relEL ss x ts
end

mutual
/-- `x` occurs in the type, where `fo_type` reads it. -/
def relF (x : Id) : Ty → Bool
  | .TypeParameter y => y == x
  | .TupleType ts | .ADTType _ ts => relFL x ts
  | .SetType u | .RefinementType _ u _ => relF x u
  | .MapType k v => relF x k || relF x v
  | _ => false
def relFL (x : Id) : List Ty → Bool
  | [] => false
  | t :: ts => relF x t || relFL x ts
end

section
variable {σ : List Param} {p : Id → Bool} {x : Id}

/-! ## Comparisons -/

section
variable {es : List Id}

mutual
theorem cmp_sty (hS : ∀ y, p y = true → comparable_type es (sty σ (.TypeParameter y)) = true) :
    ∀ t : Ty, comparable_type es t = true → tpsP p t = true → comparable_type es (sty σ t) = true
  | .TypeParameter y, _, h => hS y (by simpa [tpsP] using h)
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .PropType, _, _ => by simp [comparable_type]
  | .TupleType ts, hc, h => by
    simp only [comparable_type, tpsP, sty_tuple] at hc h ⊢; exact cmp_styL hS ts hc h
  | .ADTType s ts, hc, h => by
    simp only [comparable_type, tpsP, sty_adt, Bool.and_eq_true] at hc h ⊢
    exact ⟨hc.1, cmp_styL hS ts hc.2 h⟩
  | .SetType u, hc, h => by
    simp only [comparable_type, tpsP, sty_set] at hc h ⊢; exact cmp_sty hS u hc h
  | .BagType u, hc, h => by
    simp only [comparable_type, tpsP, sty_bag] at hc h ⊢; exact cmp_sty hS u hc h
  | .MapType k v, hc, h => by
    simp only [comparable_type, tpsP, sty_map, Bool.and_eq_true] at hc h ⊢
    exact ⟨cmp_sty hS k hc.1 h.1, cmp_sty hS v hc.2 h.2⟩
  | .FunctionType _ _, hc, _ | .RefinementType _ _ _, hc, _ | .PiType _ _, hc, _
  | .SigmaType _ _, hc, _ => by simp [comparable_type] at hc
theorem cmp_styL (hS : ∀ y, p y = true → comparable_type es (sty σ (.TypeParameter y)) = true) :
    ∀ ts : List Ty, comparable_types es ts = true → tpsPL p ts = true →
      comparable_types es (ts.map (sty σ)) = true
  | [], _, _ => rfl
  | t :: ts, hc, h => by
    simp only [comparable_types, tpsPL, List.map_cons, Bool.and_eq_true] at hc h ⊢
    exact ⟨cmp_sty hS t hc.1 h.1, cmp_styL hS ts hc.2 h.2⟩
end

mutual
theorem sty_cmp : ∀ t : Ty, comparable_type es (sty σ t) = true → relC x t = true →
    comparable_type es (sty σ (.TypeParameter x)) = true
  | .TypeParameter y, hc, h => by
    simp only [relC, beq_iff_eq] at h; subst h; exact hc
  | .TupleType ts, hc, h => by
    simp only [comparable_type, relC, sty_tuple] at hc h; exact sty_cmpL ts hc h
  | .ADTType s ts, hc, h => by
    simp only [comparable_type, relC, sty_adt, Bool.and_eq_true] at hc h; exact sty_cmpL ts hc.2 h
  | .SetType u, hc, h => by
    simp only [comparable_type, relC, sty_set] at hc h; exact sty_cmp u hc h
  | .BagType u, hc, h => by
    simp only [comparable_type, relC, sty_bag] at hc h; exact sty_cmp u hc h
  | .RefinementType _ u _, hc, h => by
    simp only [relC, sty_ref] at hc h; exact sty_cmp u hc h
  | .MapType k v, hc, h => by
    simp only [comparable_type, relC, sty_map, Bool.and_eq_true, Bool.or_eq_true] at hc h
    exact h.elim (sty_cmp k hc.1) (sty_cmp v hc.2)
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .PropType, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [relC] at h
theorem sty_cmpL : ∀ ts : List Ty, comparable_types es (ts.map (sty σ)) = true → relCL x ts = true →
    comparable_type es (sty σ (.TypeParameter x)) = true
  | [], _, h => by simp [relCL] at h
  | t :: ts, hc, h => by
    simp only [comparable_types, relCL, List.map_cons, Bool.and_eq_true, Bool.or_eq_true] at hc h
    exact h.elim (sty_cmp t hc.1) (sty_cmpL ts hc.2)
end

end

/-! ## Equalities -/

section
variable {ss : List ADTSort} {es : List Id}

theorem arity_map (f : Ty → Ty) (s : Id) (ts : List Ty) :
    sort_arity_fits ss s (ts.map f) = sort_arity_fits ss s ts :=
  arity_congr ss s (List.length_map _)

mutual
theorem eq_sty (hS : ∀ y, p y = true → eq_type ss es true (sty σ (.TypeParameter y)) = true) :
    ∀ t : Ty, eq_type ss es true t = true → tpsP p t = true → eq_type ss es true (sty σ t) = true
  | .TypeParameter y, _, h => hS y (by simpa [tpsP] using h)
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ => by
    simp [eq_type]
  | .TupleType ts, hc, h => by
    simp only [eq_type, tpsP, sty_tuple] at hc h ⊢; exact eq_styL hS ts hc h
  | .ADTType s ts, hc, h => by
    simp only [eq_type, tpsP, sty_adt, Bool.and_eq_true, Bool.or_eq_true, Bool.true_and,
      arity_map] at hc h ⊢
    exact hc.imp id fun h' => ⟨h'.1, eq_styL hS ts h'.2 h⟩
  | .SetType u, hc, h => by
    simp only [eq_type, tpsP, sty_set, Bool.true_and] at hc h ⊢; exact eq_sty hS u hc h
  | .BagType u, hc, h => by
    simp only [eq_type, tpsP, sty_bag] at hc h ⊢; exact eq_sty hS u hc h
  | .MapType k v, hc, h => by
    simp only [eq_type, tpsP, sty_map, Bool.and_eq_true, Bool.true_and] at hc h ⊢
    exact ⟨eq_sty hS k hc.1 h.1, eq_sty hS v hc.2 h.2⟩
  | .FunctionType _ _, hc, _ | .RefinementType _ _ _, hc, _ | .PiType _ _, hc, _
  | .SigmaType _ _, hc, _ | .PropType, hc, _ => by simp [eq_type] at hc
theorem eq_styL (hS : ∀ y, p y = true → eq_type ss es true (sty σ (.TypeParameter y)) = true) :
    ∀ ts : List Ty, eq_types ss es true ts = true → tpsPL p ts = true →
      eq_types ss es true (ts.map (sty σ)) = true
  | [], _, _ => rfl
  | t :: ts, hc, h => by
    simp only [eq_types, tpsPL, List.map_cons, Bool.and_eq_true] at hc h ⊢
    exact ⟨eq_sty hS t hc.1 h.1, eq_styL hS ts hc.2 h.2⟩
end

mutual
theorem sty_eq : ∀ t : Ty, eq_type ss es true (sty σ t) = true → relE ss x t = true →
    eq_type ss es true (sty σ (.TypeParameter x)) = true
  | .TypeParameter y, hc, h => by
    simp only [relE, beq_iff_eq] at h; subst h; exact hc
  | .TupleType ts, hc, h => by
    simp only [eq_type, relE, sty_tuple] at hc h; exact sty_eqL ts hc h
  | .ADTType s ts, hc, h => by
    simp only [eq_type, relE, sty_adt, Bool.and_eq_true, Bool.or_eq_true, Bool.true_and,
      Bool.not_eq_true'] at hc h
    rw [h.1] at hc
    simp only [Bool.false_eq_true, false_or] at hc
    exact sty_eqL ts hc.2 h.2
  | .SetType u, hc, h => by
    simp only [eq_type, relE, sty_set, Bool.true_and] at hc h; exact sty_eq u hc h
  | .BagType u, hc, h => by
    simp only [eq_type, relE, sty_bag] at hc h; exact sty_eq u hc h
  | .RefinementType _ u _, hc, h => by
    simp only [relE, sty_ref] at hc h; exact sty_eq u hc h
  | .MapType k v, hc, h => by
    simp only [eq_type, relE, sty_map, Bool.and_eq_true, Bool.or_eq_true, Bool.true_and] at hc h
    exact h.elim (sty_eq k hc.1) (sty_eq v hc.2)
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .PropType, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [relE] at h
theorem sty_eqL : ∀ ts : List Ty, eq_types ss es true (ts.map (sty σ)) = true → relEL ss x ts = true →
    eq_type ss es true (sty σ (.TypeParameter x)) = true
  | [], _, h => by simp [relEL] at h
  | t :: ts, hc, h => by
    simp only [eq_types, relEL, List.map_cons, Bool.and_eq_true, Bool.or_eq_true] at hc h
    exact h.elim (sty_eq t hc.1) (sty_eqL ts hc.2)
end

end

/-! ## First-order types -/

section
variable {ss : List ADTSort} {es : List Id}

mutual
theorem fo_sty (hS : ∀ y, p y = true → fo_type ss es (sty σ (.TypeParameter y)) = true) :
    ∀ t : Ty, fo_type ss es t = true → tpsP p t = true → fo_type ss es (sty σ t) = true
  | .TypeParameter y, _, h => hS y (by simpa [tpsP] using h)
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ => by
    simp [fo_type]
  | .TupleType ts, hc, h => by
    simp only [fo_type, tpsP, sty_tuple] at hc h ⊢; exact fo_styL hS ts hc h
  | .ADTType s ts, hc, h => by
    simp only [fo_type, tpsP, sty_adt, Bool.and_eq_true] at hc h ⊢
    exact ⟨hc.1, fo_styL hS ts hc.2 h⟩
  | .SetType u, hc, h => by
    simp only [fo_type, tpsP, sty_set] at hc h ⊢; exact fo_sty hS u hc h
  | .RefinementType _ u _, hc, h => by
    simp only [fo_type, tpsP, sty_ref] at hc h ⊢; exact fo_sty hS u hc h
  | .MapType k v, hc, h => by
    simp only [fo_type, tpsP, sty_map, Bool.and_eq_true] at hc h ⊢
    exact ⟨fo_sty hS k hc.1 h.1, fo_sty hS v hc.2 h.2⟩
  | .FunctionType _ _, hc, _ | .BagType _, hc, _ | .PiType _ _, hc, _
  | .SigmaType _ _, hc, _ | .PropType, hc, _ => by simp [fo_type] at hc
theorem fo_styL (hS : ∀ y, p y = true → fo_type ss es (sty σ (.TypeParameter y)) = true) :
    ∀ ts : List Ty, fo_types ss es ts = true → tpsPL p ts = true →
      fo_types ss es (ts.map (sty σ)) = true
  | [], _, _ => rfl
  | t :: ts, hc, h => by
    simp only [fo_types, tpsPL, List.map_cons, Bool.and_eq_true] at hc h ⊢
    exact ⟨fo_sty hS t hc.1 h.1, fo_styL hS ts hc.2 h.2⟩
end

mutual
theorem sty_fo : ∀ t : Ty, fo_type ss es (sty σ t) = true → relF x t = true →
    fo_type ss es (sty σ (.TypeParameter x)) = true
  | .TypeParameter y, hc, h => by
    simp only [relF, beq_iff_eq] at h; subst h; exact hc
  | .TupleType ts, hc, h => by
    simp only [fo_type, relF, sty_tuple] at hc h; exact sty_foL ts hc h
  | .ADTType s ts, hc, h => by
    simp only [fo_type, relF, sty_adt, Bool.and_eq_true] at hc h; exact sty_foL ts hc.2 h
  | .SetType u, hc, h => by
    simp only [fo_type, relF, sty_set] at hc h; exact sty_fo u hc h
  | .RefinementType _ u _, hc, h => by
    simp only [relF, sty_ref] at hc h; exact sty_fo u hc h
  | .MapType k v, hc, h => by
    simp only [fo_type, relF, sty_map, Bool.and_eq_true, Bool.or_eq_true] at hc h
    exact h.elim (sty_fo k hc.1) (sty_fo v hc.2)
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h | .BagType _, _, h
  | .PropType, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [relF] at h
theorem sty_foL : ∀ ts : List Ty, fo_types ss es (ts.map (sty σ)) = true → relFL x ts = true →
    fo_type ss es (sty σ (.TypeParameter x)) = true
  | [], _, h => by simp [relFL] at h
  | t :: ts, hc, h => by
    simp only [fo_types, relFL, List.map_cons, Bool.and_eq_true, Bool.or_eq_true] at hc h
    exact h.elim (sty_fo t hc.1) (sty_foL ts hc.2)
end

end

end

/-! ## Encodings -/

section
variable {N : Bags.Names}

mutual
theorem cmp_enc {es es' : List Id} (hs : ∀ s, mem_id s es = true → mem_id s es' = true)
    (hw : mem_id N.wbag es' = true) :
    ∀ t : Ty, comparable_type es t = true → comparable_type es' (encTy N t) = true
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [comparable_type, encTy]
  | .TupleType ts, h => by
    simp only [comparable_type, encTy] at h ⊢; exact cmp_encL hs hw ts h
  | .ADTType s ts, h => by
    simp only [comparable_type, encTy, Bool.and_eq_true] at h ⊢; exact ⟨hs s h.1, cmp_encL hs hw ts h.2⟩
  | .SetType u, h => by simp only [comparable_type, encTy] at h ⊢; exact cmp_enc hs hw u h
  | .BagType u, h => by
    simp only [comparable_type, encTy, comparable_types, hw, Bool.true_and, Bool.and_true] at h ⊢
    exact cmp_enc hs hw u h
  | .MapType k v, h => by
    simp only [comparable_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨cmp_enc hs hw k h.1, cmp_enc hs hw v h.2⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [comparable_type] at h
theorem cmp_encL {es es' : List Id} (hs : ∀ s, mem_id s es = true → mem_id s es' = true)
    (hw : mem_id N.wbag es' = true) :
    ∀ ts : List Ty, comparable_types es ts = true → comparable_types es' (encTys N ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [comparable_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨cmp_enc hs hw t h.1, cmp_encL hs hw ts h.2⟩
end

theorem ids_fit_encTys : ∀ (xs : List Id) (ts : List Ty), ids_fit xs (encTys N ts) = ids_fit xs ts
  | [], _ => by simp [ids_fit]
  | _ :: _, [] => by simp [ids_fit, encTys]
  | _ :: xs, _ :: ts => by simp only [ids_fit, encTys]; exact ids_fit_encTys xs ts

section
variable {ss ss' : List ADTSort} (hS : ∀ s d, lookup_sort ss s = .Ok d → lookup_sort ss' s = .Ok d)
include hS

theorem has_eq_of {s : Id} (h : sort_has_equality ss s = true) : sort_has_equality ss' s = true := by
  unfold sort_has_equality at h ⊢
  split at h
  · rename_i d _ _ e hd; rw [hS s _ hd]; exact h
  · cases h

theorem arity_of {s : Id} {ts : List Ty} (h : sort_arity_fits ss s ts = true) :
    sort_arity_fits ss' s (encTys N ts) = true := by
  unfold sort_arity_fits at h ⊢
  split at h
  · rename_i d _ _ _ hd; rw [hS s _ hd]; simp only [ids_fit_encTys]; exact h
  · cases h

set_option linter.unusedSectionVars false in
mutual
theorem eq_enc {es es' : List Id} (he : ∀ s, mem_id s es = true → mem_id s es' = true)
    (hw : sort_has_equality ss' N.wbag = true) :
    ∀ t : Ty, eq_type ss es true t = true → eq_type ss' es' true (encTy N t) = true
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [eq_type, encTy]
  | .TupleType ts, h => by
    simp only [eq_type, encTy] at h ⊢; exact eq_encL he hw ts h
  | .ADTType s ts, h => by
    simp only [eq_type, encTy, Bool.and_eq_true, Bool.or_eq_true, Bool.true_and] at h ⊢
    exact h.imp (has_eq_of hS) fun h' => ⟨⟨he s h'.1.1, arity_of hS h'.1.2⟩, eq_encL he hw ts h'.2⟩
  | .SetType u, h => by
    simp only [eq_type, encTy, Bool.true_and] at h ⊢; exact eq_enc he hw u h
  | .BagType u, _ => by
    simp only [eq_type, encTy, hw, Bool.true_and, Bool.true_or]
  | .MapType k v, h => by
    simp only [eq_type, encTy, Bool.and_eq_true, Bool.true_and] at h ⊢
    exact ⟨eq_enc he hw k h.1, eq_enc he hw v h.2⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [eq_type] at h
theorem eq_encL {es es' : List Id} (he : ∀ s, mem_id s es = true → mem_id s es' = true)
    (hw : sort_has_equality ss' N.wbag = true) :
    ∀ ts : List Ty, eq_types ss es true ts = true → eq_types ss' es' true (encTys N ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [eq_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨eq_enc he hw t h.1, eq_encL he hw ts h.2⟩
end

end

mutual
theorem fo_enc {ss ss' : List ADTSort} {es es' : List Id}
    (hf : ∀ s, sort_has_equality ss s = false → mem_id s es = true →
      sort_has_equality ss' s = false ∧ mem_id s es' = true) :
    ∀ t : Ty, fo_type ss es t = true → fo_type ss' es' (encTy N t) = true
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [fo_type, encTy]
  | .TupleType ts, h => by
    simp only [fo_type, encTy] at h ⊢; exact fo_encL hf ts h
  | .ADTType s ts, h => by
    simp only [fo_type, encTy, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    obtain ⟨h1, h2⟩ := hf s h.1.1 h.1.2
    exact ⟨⟨h1, h2⟩, fo_encL hf ts h.2⟩
  | .SetType u, h => by simp only [fo_type, encTy] at h ⊢; exact fo_enc hf u h
  | .RefinementType _ u _, h => by simp only [fo_type, encTy] at h ⊢; exact fo_enc hf u h
  | .MapType k v, h => by
    simp only [fo_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨fo_enc hf k h.1, fo_enc hf v h.2⟩
  | .FunctionType _ _, h | .BagType _, h | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [fo_type] at h
theorem fo_encL {ss ss' : List ADTSort} {es es' : List Id}
    (hf : ∀ s, sort_has_equality ss s = false → mem_id s es = true →
      sort_has_equality ss' s = false ∧ mem_id s es' = true) :
    ∀ ts : List Ty, fo_types ss es ts = true → fo_types ss' es' (encTys N ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [fo_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨fo_enc hf t h.1, fo_encL hf ts h.2⟩
end

end

/-! ## Equalities and comparisons in the input -/

theorem same_arity_nil : ∀ {ts : List Ty}, same_arity [] ts = true → ts = []
  | [], _ => rfl
  | _ :: _, h => by simp [same_arity] at h


section
variable {ss : List ADTSort} {ees ces : List Id}
  (hown : ∀ s n ps i e, lookup_sort ss s = .Ok (.Sort n ps i (some e)) → ps = [] ∧ mem_id s ces = true)
  (hec : ∀ s, mem_id s ees = true → mem_id s ces = true)
include hown hec

set_option linter.unusedSectionVars false in
mutual
/-- **A declared type with an equality compares**, where the sorts with an equality have no type
parameters and compare. -/
theorem eq_cmp : ∀ t : Ty, declared_type ss t = true → eq_type ss ees true t = true →
    comparable_type ces t = true
  | .TypeParameter _, _, _ | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ => by simp [comparable_type]
  | .TupleType ts, hd, h => by
    simp only [eq_type, declared_type, comparable_type] at hd h ⊢; exact eq_cmpL ts hd h
  | .ADTType s ts, hd, h => by
    simp only [eq_type, declared_type, comparable_type, Bool.and_eq_true, Bool.or_eq_true,
      Bool.true_and] at hd h ⊢
    rcases h with h | h
    · unfold sort_has_equality at h
      split at h
      · rename_i n ps i e hl
        cases e with
        | none => cases h
        | some e =>
          obtain ⟨rfl, hm⟩ := hown s n ps i e hl
          have hd1 := hd.1
          rw [hl] at hd1
          simp only at hd1
          cases same_arity_nil hd1
          exact ⟨hm, rfl⟩
      · cases h
    · exact ⟨hec s h.1.1, eq_cmpL ts hd.2 h.2⟩
  | .SetType u, hd, h => by
    simp only [eq_type, declared_type, comparable_type, Bool.true_and] at hd h ⊢; exact eq_cmp u hd h
  | .BagType u, hd, h => by
    simp only [eq_type, declared_type, comparable_type] at hd h ⊢; exact eq_cmp u hd h
  | .MapType k v, hd, h => by
    simp only [eq_type, declared_type, comparable_type, Bool.and_eq_true, Bool.true_and] at hd h ⊢
    exact ⟨eq_cmp k hd.1 h.1, eq_cmp v hd.2 h.2⟩
  | .FunctionType _ _, _, h | .RefinementType _ _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h
  | .PropType, _, h => by simp [eq_type] at h
theorem eq_cmpL : ∀ ts : List Ty, declared_types ss ts = true → eq_types ss ees true ts = true →
    comparable_types ces ts = true
  | [], _, _ => rfl
  | t :: ts, hd, h => by
    simp only [eq_types, declared_types, comparable_types, Bool.and_eq_true] at hd h ⊢
    exact ⟨eq_cmp t hd.1 h.1, eq_cmpL ts hd.2 h.2⟩
end

end

end Inox.TypeOfSubst
