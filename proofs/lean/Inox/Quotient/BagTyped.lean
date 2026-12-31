/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.BagQuotient
public import Inox.Quotient.ConstructedTypes
import all Inox.Semantics

@[expose] public section

/-!
# The encoder's bags at the typed representations

The laws of the functions and of the constructors of the encoder's bags (`Bag.sigs_law_of`, `Bag.node_claw`,
`Bag.leaf_claw`) hold at the representations of the values of the types of bags (`TypedRep`), in a program that the
checks of the types of constructed values accept (`typed_checked`): the trees of typed representations have the type
of trees (`tree_typed`), and the nodes and the empty trees of such trees, whose invariant holds, are typed
representations (`node_typed`, `leaf_typed`). The trees of one element are typed where the element is (`elem_typed`),
which its shape tells where the type of the elements is flat (`Inox.BagInput.flat_typed`).
-/

namespace Inox.Quotient.Bag
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA)
open Inox.Bags (Names)

section
variable {O : Oracle} {P P0 : Program} {N : Names} {eq b1 b2 inv bi : Id}
  (T : Theory N eq b1 b2 inv bi P) (hT : O.TypingWF P0) (hO : O.Sound)
include T hT hO

/-- The tree of a typed representation of a bag has a type whose erasure is that of the trees of the elements
of the bag. -/
theorem tree_typed {E : Bool → Id → Bool} {θ : List Ty} {x : Value} (h : TypedRep (CmpArgs E) O P eq θ x) :
    ∃ env' U, O.has_type P env' x U = true ∧
      erase (resolveT (env_types env') U) = .ADTType N.bag [argTy N.T θ] := by
  obtain ⟨-, c, env, s, args, h1, h2⟩ := h
  obtain rfl := T.unique h1
  have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
  rw [resolveT, erase] at h3
  generalize erase_all (resolveA (env_types env) args) = θ' at h3
  cases h3 with
  | prim h => simp [prim_has_type] at h
  | adt _ hf _ he _ =>
    rw [T.fields_wrap] at hf; cases hf
    have h4 := he (x, .ADTType N.bag [argTy N.T θ]) (by simp)
    cases h4 with
    | prim h => simp [prim_has_type] at h
    | adt _ _ _ _ ht =>
      obtain ⟨env', U, hU⟩ := ht
      exact ⟨env', _, hU, erase_of_type hT hO hU⟩

variable {dc : Decls} {I : InvDecls} {vars : List (Id × Ty)} {qs : List Expr}
  (hC : dc.check P vars qs = true) (hI : checkInvs P dc I = true) (hP : checkData dc.E P I = true)
  {t : Ty} (ht : erase t = t) (hθ : simpleA [t] = true) (hc : CmpArgs dc.E [t])
  (hd' : dataSort dc.E N.wbag [t] = true)
include hC hI hP ht hθ hc hd'

/-- A tree of the type of trees, in the empty environment, makes a typed representation of a bag. -/
theorem wrap_typed {x : Value} (hx : O.has_type P (.Env [] []) x (.ADTType N.bag [t]) = true) :
    TypedRep (CmpArgs dc.E) O P eq [t] x := by
  have hw := T.wrap
  have hc' : lookup_ctor (ctors P) N.wrap =
      .Ok (.Constructor N.wrap N.wbag [.Param N.tree (.ADTType N.bag [.TypeParameter N.T])]) := by
    cases P; exact hw.1
  have hs : lookup_sort (sorts P) N.wbag = .Ok (.Sort N.wbag [N.T] none (some eq)) := by
    cases P; exact hw.2
  have := typed_checked hT hO hC hI hP (c := N.wrap) (θ := [t]) (xs := [x])
    (fun k s fs n tparams inv' eq' h1 h2 => by
      rw [hc'] at h1; cases h1
      rw [hs] at h2; cases h2)
    hθ hc' hd' (by simp [simpleA, simpleT, param_types]) (T.fields_wrap _) rfl
    (fun p hp => by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp
      refine .inr ⟨.Env [] [], _, hx, ?_⟩
      rw [argTy_one, ht]
      rw [show env_types (Env.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil]
      simp only [erase, erase_all, ht])
    (fun h => by rw [hs] at h; cases h)
  exact ⟨hc, N.wrap, .Env [] [], N.wbag, [t], Inox.Bags.sort_equality_bag hw, this⟩

variable (hb : I.bools.contains inv = true) (hd : dataSort dc.E N.bag [t] = true)
include hb hd

/-- The node of an operation on the trees of two typed representations of bags, whose invariant holds, is the
tree of a typed representation. -/
theorem node_typed {op : Int} {l r : Value} (hl : TypedRep (CmpArgs dc.E) O P eq [t] l)
    (hr : TypedRep (CmpArgs dc.E) O P eq [t] r) (hi : InvHolds O P N.node [t] [.IntV op, l, r]) :
    TypedRep (CmpArgs dc.E) O P eq [t] (.ADTV N.node [t] [.IntV op, l, r]) := by
  have hc' : lookup_ctor (ctors P) N.node = .Ok (.Constructor N.node N.bag
      [.Param N.op .IntegerType, .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
       .Param N.right (.ADTType N.bag [.TypeParameter N.T])]) := by
    have := T.bags; cases P; exact this.2.1
  have hs : lookup_sort (sorts P) N.bag = .Ok (.Sort N.bag [N.T] (some inv) none) := by
    have := T.sort; cases P; exact this.2.1
  refine wrap_typed T hT hO hC hI hP ht hθ hc hd' (typed_checked hT hO hC hI hP hi hθ hc' hd
    (by simp [simpleA, simpleT, param_types]) (T.fields_node _) rfl (fun p hp => ?_)
    (fun h => by rw [hs] at h; cases h; exact .inl hb))
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact .inl ⟨.prim (by simp [prim_has_type]), .flat rfl⟩
  · exact .inr (tree_typed T hT hO hl)
  · exact .inr (tree_typed T hT hO hr)

/-- The tree of one element, of a value of the type of the elements and of a count, whose invariant holds, is
the tree of a typed representation. -/
theorem elem_typed {k : Value} {n : Int} (hk : O.has_type P (.Env [] []) k t = true)
    (hi : InvHolds O P N.elem [t] [k, .IntV n]) :
    TypedRep (CmpArgs dc.E) O P eq [t] (.ADTV N.elem [t] [k, .IntV n]) := by
  have hc' : lookup_ctor (ctors P) N.elem = .Ok (.Constructor N.elem N.bag
      [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType]) := by
    have := T.bags; cases P; exact this.2.2
  have hs : lookup_sort (sorts P) N.bag = .Ok (.Sort N.bag [N.T] (some inv) none) := by
    have := T.sort; cases P; exact this.2.1
  refine wrap_typed T hT hO hC hI hP ht hθ hc hd' (typed_checked hT hO hC hI hP hi hθ hc' hd
    (by simp [simpleA, simpleT, param_types]) (T.fields_elem _) rfl (fun p hp => ?_)
    (fun h => by rw [hs] at h; cases h; exact .inl hb))
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine .inr ⟨.Env [] [], t, hk, ?_⟩
    rw [argTy_one, ht, show env_types (Env.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil, ht]
  · exact .inl ⟨.prim (by simp [prim_has_type]), .flat rfl⟩

/-- The empty tree, whose invariant holds, is the tree of a typed representation. -/
theorem leaf_typed (hi : InvHolds O P N.leaf [t] []) :
    TypedRep (CmpArgs dc.E) O P eq [t] (.ADTV N.leaf [t] []) := by
  have hc' : lookup_ctor (ctors P) N.leaf = .Ok (.Constructor N.leaf N.bag []) := by
    have := T.sort; cases P; exact this.2.2
  have hs : lookup_sort (sorts P) N.bag = .Ok (.Sort N.bag [N.T] (some inv) none) := by
    have := T.sort; cases P; exact this.2.1
  exact wrap_typed T hT hO hC hI hP ht hθ hc hd' (typed_checked hT hO hC hI hP hi hθ hc' hd
    (by simp [simpleA, param_types]) (T.fields_leaf _) rfl (fun p hp => by simp at hp)
    (fun h => by rw [hs] at h; cases h; exact .inl hb))

end

end Inox.Quotient.Bag
