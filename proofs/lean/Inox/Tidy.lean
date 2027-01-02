/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnEncDet
public import Inox.TidyDef
public import Inox.SumTree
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
# Tidy encodings: their trees and keys

The lemmas about the tidy values of `Inox.TidyDef` that need the encoder and the functions of the semantics.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

section
variable {O : Oracle} {P : Program} {N : Names} {ow : Ty → Bool}

/-- The tidy results of functions: results that relate by `RR` and are tidy at the type `u`, at arguments of `Ar`. -/
theorem _root_.Inox.FnTyping.ApplyAlike.tidy {Ps : Program} {RA : List Value → List Value → Prop}
    {RR : Value → Value → Prop} {f f' : Value} {u : Ty} (h : Inox.FnTyping.ApplyAlike O Ps P RA RR f f')
    {Ar : List Value → Prop}
    (ht : ∀ qa, O.ConsistentC qa → ∀ vs n r, Ar vs → apply_with O qa P true n f' vs = .Ok r → Tidy O P N ow u r) :
    Inox.FnTyping.ApplyAlike O Ps P (fun vs vs' => RA vs vs' ∧ Ar vs') (fun r r' => RR r r' ∧ Tidy O P N ow u r')
      f f' := by
  refine ⟨fun vs vs' hr n r e qa hqa => ?_, fun vs vs' hr qa hqa n r' e => ?_⟩
  · obtain ⟨m, r', e', h'⟩ := h.fwd vs vs' hr.1 n r e qa hqa
    exact ⟨m, r', e', h', ht qa hqa vs' m r' hr.2 e'⟩
  · obtain ⟨m, r, e', h'⟩ := h.back vs vs' hr.1 qa hqa n r' e
    exact ⟨m, r, e', h', ht qa hqa vs' n r' hr.2 e⟩

end

end Inox.Encoded

/-! ## The multiplicities of the keys of trees -/

namespace Inox.Bags
open Inox.Semantics

section
variable {O : Oracle} {P : Program} {N : Names}

theorem Shape.leaf_inv {K : Value → Prop} {tps : List Ty} {d : Nat} {ks : List Value}
    (h : Shape N K (.ADTV N.leaf tps []) d ks) : ks = [] := by
  generalize e : Value.ADTV N.leaf tps [] = t at h
  cases h with
  | leaf => rfl
  | elem => simp at e
  | node => simp at e

theorem Shape.elem_inv {K : Value → Prop} {tps : List Ty} {k : Value} {n : Int} {d : Nat} {ks : List Value}
    (h : Shape N K (.ADTV N.elem tps [k, .IntV n]) d ks) : ks = [k] := by
  generalize e : Value.ADTV N.elem tps [k, .IntV n] = t at h
  cases h with
  | leaf => simp at e
  | elem _ k' _ _ =>
    simp only [Value.ADTV.injEq, List.cons.injEq] at e
    rw [e.2.2.1]
  | node => simp at e

theorem Shape.node_inv {K : Value → Prop} {tps : List Ty} {op : Int} {a b : Value} {d : Nat} {ks : List Value}
    (h : Shape N K (.ADTV N.node tps [.IntV op, a, b]) d ks) :
    ∃ d1 d2 ks1 ks2, ks = ks1 ++ ks2 ∧ Shape N K a d1 ks1 ∧ Shape N K b d2 ks2 := by
  generalize e : Value.ADTV N.node tps [.IntV op, a, b] = t at h
  cases h with
  | leaf => simp at e
  | elem => simp at e
  | node _ _ _ _ d1 d2 ks1 ks2 h1 h2 =>
    simp only [Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq] at e
    obtain ⟨-, -, -, rfl, rfl, -⟩ := e
    exact ⟨d1, d2, ks1, ks2, rfl, h1, h2⟩

theorem _root_.Inox.Encoded.SumTree.elem_inv {tps : List Ty} {k : Value} {n : Int}
    (h : Inox.Encoded.SumTree N (.ADTV N.elem tps [k, .IntV n])) : 0 < n := by
  generalize e : Value.ADTV N.elem tps [k, .IntV n] = t at h
  cases h with
  | leaf => simp at e
  | elem _ _ m hm => simp only [Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq] at e; omega
  | node => simp at e

theorem _root_.Inox.Encoded.SumTree.node_inv {tps : List Ty} {op : Int} {a b : Value}
    (h : Inox.Encoded.SumTree N (.ADTV N.node tps [.IntV op, a, b])) :
    op = 0 ∧ Inox.Encoded.SumTree N a ∧ Inox.Encoded.SumTree N b := by
  generalize e : Value.ADTV N.node tps [.IntV op, a, b] = t at h
  cases h with
  | leaf => simp at e
  | elem => simp at e
  | node _ ha hb =>
    simp only [Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq] at e
    obtain ⟨-, -, rfl, rfl, rfl, -⟩ := e
    exact ⟨rfl, ha, hb⟩

/-- The trees of the encoder give their elements multiplicities of zero or more. -/
theorem mult_tree_nonneg {T0 : Ty} {t x : Value} {d : Nat} {m : Int} (h : Mult O P N t x d m)
    (ht : TreeOf N T0 t) : 0 ≤ m := by
  induction h with
  | leaf => exact Int.le_refl 0
  | elem tps k x n same d _ =>
    have := ht.elem_inv
    cases same <;> simp [this]
  | node tps op l r x d1 d2 m1 m2 _ _ ih1 ih2 =>
    obtain ⟨ha, hb⟩ := ht.node_inv
    have := ih1 ha
    have := ih2 hb
    simp only [combine]
    split
    · omega
    · split <;> split <;> omega

/-- An element of a positive multiplicity in a tree of the encoder is equal to one of its keys. -/
theorem mult_pos_key {T0 : Ty} {K : Value → Prop} {t x : Value} {d : Nat} {m : Int} (h : Mult O P N t x d m)
    (ht : TreeOf N T0 t) (hm : 0 < m) {d0 : Nat} {ks : List Value} (hs : Shape N K t d0 ks) :
    ∃ k ∈ ks, ∀ fuel : Int, d ≤ fuel → O.value_eq P fuel k x = .Ok true := by
  induction h generalizing d0 ks with
  | leaf => exact absurd hm (by omega)
  | elem tps k x n same d hsame =>
    rw [hs.elem_inv]
    cases same with
    | false => exact absurd hm (by simp)
    | true => exact ⟨k, by simp, hsame⟩
  | node tps op l r x d1 d2 m1 m2 h1 h2 ih1 ih2 =>
    obtain ⟨ha, hb⟩ := ht.node_inv
    obtain ⟨e1, e2, ks1, ks2, rfl, s1, s2⟩ := hs.node_inv
    have n1 := mult_tree_nonneg h1 ha
    have n2 := mult_tree_nonneg h2 hb
    have pos : 0 < m1 ∨ 0 < m2 := by
      simp only [combine] at hm
      split at hm
      · omega
      · split at hm <;> split at hm <;> omega
    rcases pos with p | p
    · obtain ⟨k, hk, hv⟩ := ih1 ha p s1
      exact ⟨k, List.mem_append_left _ hk, fun fuel hf => hv fuel (by omega)⟩
    · obtain ⟨k, hk, hv⟩ := ih2 hb p s2
      exact ⟨k, List.mem_append_right _ hk, fun fuel hf => hv fuel (by omega)⟩

/-- A sum of elements of positive multiplicities gives each element equal to one of its keys a positive
multiplicity. -/
theorem sumTree_mult_pos {t x : Value} {d : Nat} {m : Int} (h : Mult O P N t x d m)
    (ht : Inox.Encoded.SumTree N t) {K : Value → Prop} {d0 : Nat} {ks : List Value} (hs : Shape N K t d0 ks) :
    0 ≤ m ∧ ∀ k ∈ ks, ∀ D : Nat, (∀ fuel : Int, D ≤ fuel → O.value_eq P fuel k x = .Ok true) → 0 < m := by
  induction h generalizing d0 ks with
  | leaf => exact ⟨Int.le_refl 0, fun k hk => by rw [hs.leaf_inv] at hk; cases hk⟩
  | elem tps k x n same d hsame =>
    have hn := ht.elem_inv
    rw [hs.elem_inv]
    refine ⟨by cases same <;> simp; omega, fun k' hk D hD => ?_⟩
    rw [List.mem_singleton.1 hk] at hD
    have e1 := hsame (max d D) (by omega)
    have e2 := hD (max d D) (by omega)
    rw [e1] at e2
    cases e2
    simpa using hn
  | node tps op l r x d1 d2 m1 m2 h1 h2 ih1 ih2 =>
    obtain ⟨rfl, ha, hb⟩ := ht.node_inv
    obtain ⟨e1, e2, ks1, ks2, rfl, s1, s2⟩ := hs.node_inv
    obtain ⟨n1, p1⟩ := ih1 ha s1
    obtain ⟨n2, p2⟩ := ih2 hb s2
    simp only [combine, ite_true]
    refine ⟨by omega, fun k hk D hD => ?_⟩
    rcases List.mem_append.1 hk with hk | hk
    · have := p1 k hk D hD; omega
    · have := p2 k hk D hD; omega

end
end Inox.Bags

/-! ## Tidy trees along equivalences, and keys compared as they are -/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags
open Inox.Equivalent in
/-- The values equivalent to tidy trees are tidy trees. -/
theorem SumTree.ev {N : Names} {t t' : Value} (h : SumTree N t) (e : equiv_value t t' = true) : SumTree N t' := by
  induction h generalizing t' with
  | leaf tps =>
    obtain ⟨ws, rfl, q⟩ := (eqv_iff _ _).1 e
    cases ws with
    | nil => exact .leaf tps
    | cons => simp at q
  | elem tps k n hn =>
    obtain ⟨ws, rfl, q⟩ := (eqv_iff _ _).1 e
    match ws, q with
    | [k', m], q =>
      simp only [equiv_values, Bool.and_eq_true] at q
      have := (eqv_iff _ _).1 q.2.1
      simp only [Inox.Equivalent.Inv] at this
      subst this; exact .elem tps k' n hn
    | [], q | [_], q | _ :: _ :: _ :: _, q => simp at q
  | node tps _ _ iha ihb =>
    obtain ⟨ws, rfl, q⟩ := (eqv_iff _ _).1 e
    match ws, q with
    | [z, a', b'], q =>
      simp only [equiv_values, Bool.and_eq_true] at q
      have := (eqv_iff _ _).1 q.1
      simp only [Inox.Equivalent.Inv] at this
      subst this; exact .node tps (iha q.2.1) (ihb q.2.2.1)
    | [], q | [_], q | [_, _], q | _ :: _ :: _ :: _ :: _, q => simp at q

/-- Types of integers, Booleans or bit-vectors, under refinements: the equality of the semantics at their values is
that of the values. -/
def baseRef : Ty → Bool
  | .RefinementType _ t _ => baseRef t
  | .IntegerType | .BooleanType | .BVType _ _ => true
  | _ => false

/-- The values of the types of `baseRef` are integers, Booleans or bit-vectors. -/
theorem baseRef_typed {O : Oracle} (hO : O.Sound) (hT : O.Answered) {Q : Program} {tys : List TypeBinding}
    {vars : List Binding} {v : Value} : ∀ {t : Ty}, baseRef t = true →
    O.has_type Q (.Env tys vars) v t = true → Inox.Bridge.BaseV v
  | .RefinementType _ t _, h, hv => baseRef_typed (t := t) hO hT h ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1
  | .IntegerType, _, hv => (Inox.Bridge.has_type_base (T := .IntegerType) hO trivial _ (.Env [] []) v).2 hv
  | .BooleanType, _, hv => (Inox.Bridge.has_type_base (T := .BooleanType) hO trivial _ (.Env [] []) v).2 hv
  | .BVType s n, _, hv => (Inox.Bridge.has_type_base (T := .BVType s n) hO trivial _ (.Env [] []) v).2 hv

/-- The keys that the equality of the semantics compares equal to a value of a type of `baseRef` are of the
type. -/
theorem baseRef_eq {O : Oracle} (hO : O.Sound) (hT : O.Answered) {Q P : Program} {tys : List TypeBinding}
    {vars : List Binding} {t : Ty} (ht : baseRef t = true) (fuel : Int) (x y : Value)
    (hx : O.has_type Q (.Env tys vars) x t = true) (he : O.value_eq P fuel x y = .Ok true) :
    O.has_type Q (.Env tys vars) y t = true := by
  rw [← (Inox.Bridge.value_eq_base hO (baseRef_typed hO hT ht hx) y).1 he]; exact hx


/-- No type without its refinements is a refinement. -/
theorem erase_ne_ref : ∀ (t : Ty) (x : Id) (u : Ty) (p : Expr), erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, x, u, p => by simp only [erase]; exact erase_ne_ref t x u p
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _ | .RealType, _, _, _
  | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .TypeParameter _, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _ | .BagType _, _, _, _
  | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _ | .PropType, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp [erase]

mutual
/-- The types without refinements have no bags of refined elements, nor of elements that `ow` doesn't take where it
takes every type without refinements. -/
theorem tidyFree_of_erase {ow : Ty → Bool} (hw : ∀ A, erase A = A → ow A = true) :
    ∀ (t : Ty), erase t = t → tidyFree ow t = true
  | .RefinementType x u p, h => absurd h (by simp only [erase]; exact erase_ne_ref u x u p)
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq] at h
    simp only [tidyFree]; exact tidyFree_of_erase hw u h.2
  | .PiType _ _, h => by simp [erase] at h
  | .SigmaType _ _, h => by simp [erase] at h
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq] at h
    simp only [tidyFree]; exact tidyFrees_of_erase hw ts h
  | .ADTType _ ts, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at h
    simp only [tidyFree]; exact tidyFrees_of_erase hw ts h
  | .BagType A, h => by
    simp only [erase, Ty.BagType.injEq] at h
    simp only [tidyFree, h, Inox.Input.tyEq, hw A h, Bool.and_true]; exact tyBeq_refl A
  | .SetType A, h => by
    simp only [erase, Ty.SetType.injEq] at h
    simp only [tidyFree]; exact tidyFree_of_erase hw A h
  | .MapType A B, h => by
    simp only [erase, Ty.MapType.injEq] at h
    simp only [tidyFree, Bool.and_eq_true]; exact ⟨tidyFree_of_erase hw A h.1, tidyFree_of_erase hw B h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [tidyFree]
theorem tidyFrees_of_erase {ow : Ty → Bool} (hw : ∀ A, erase A = A → ow A = true) :
    ∀ (ts : List Ty), erase_all ts = ts → tidyFrees ow ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, List.cons.injEq] at h
    simp only [tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_of_erase hw t h.1, tidyFrees_of_erase hw ts h.2⟩
end

theorem tidyFrees_at {ow : Ty → Bool} : ∀ {ts : List Ty} {j : Nat} {A : Ty}, tidyFrees ow ts = true →
    ts[j]? = some A → tidyFree ow A = true
  | [], _, _, _, h => by simp at h
  | t :: ts, 0, A, h, h' => by
    simp only [tidyFrees, Bool.and_eq_true] at h
    cases h'
    exact h.1
  | t :: ts, j + 1, A, h, h' => by
    simp only [tidyFrees, Bool.and_eq_true] at h
    exact tidyFrees_at h.2 (by simpa using h')

/-- The tidy values of a datatype are those of one whose type arguments have no bags of refined elements. -/
theorem Tidy.adt_inv {O : Oracle} {P : Program} {N : Names} {ow : Ty → Bool} {s : Id} {ts : List Ty} {v : Value}
    (h : Tidy O P N ow (.ADTType s ts) v) : tidyFrees ow ts = true := by
  cases h with
  | free h => simpa only [tidyFree] using h


end Inox.Encoded
