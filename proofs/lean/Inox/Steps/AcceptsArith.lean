/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Accepts
public import Inox.Steps.AcceptsIte
public import Inox.Steps.AcceptsLets
public import Inox.Steps.Eta
public import Inox.Steps.ArithValues
import all Inox.Semantics

@[expose] public section

/-!
# Converse acceptance theorems for arithmetic, folding, beta, eta, ite, `NotLet`, and `Assoc`

Complements `Accepts.lean`, `AcceptsIte.lean`, `AcceptsLets.lean`, `AcceptsLogic.lean`,
`AcceptsQuant.lean`, and `AcceptsDropMerge.lean` with converse acceptance theorems for:

- `arith`: `Arith.primRefl`, `Arith.intFold`, `Arith.intArith`, `Poly.polyCheck`, and `Fold.foldEq`
- `fold`: `Fold.foldEq` (including FP/NaN/zero/Unit/RoundingMode and fraction congruence),
  `Fold.foldConst`, and `FoldId.foldId` (including unreduced `0/d` and `d/d` fraction literals)
- `beta`: `Beta.betaLet`
- `eta`: `Eta.etaE`
- `ite`: `IteTree.iteTree` / `IteTree.iteCheckAll` and `LetIte.letIte`
- `NotLet`: `NotLet.notLet` / `NotLet.notLetCheck`
- `Assoc`: `Assoc.addR`, `Assoc.mulR`, `Assoc.sumNorm`, `Assoc.inlineLets`, and `Assoc.sameSums`
-/

namespace Inox.Steps.AcceptsArith

open Inox.Semantics Inox.Simplified Inox.Lowered
open Inox.Steps.Accepts Inox.Steps.AcceptsLogic Inox.Steps.AcceptsIte

/-! ## `arith`: `Arith.primRefl` -/

theorem arith_of_primRefl {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Arith.primRefl Fs t t' = true) : rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Arith.primRefl, fun hO _ h => Arith.primRefl_refines hO h⟩)
    (by simp [table, List.lookup]) h)

theorem primRefl_accepts (Fs : List Fact) (x : Id) (hp : Arith.primVar Fs x = true) :
    Arith.primRefl Fs (.Equals (.Variable x) (.Variable x)) (.BooleanLiteral true) = true := by
  simp [Arith.primRefl, hp, Simplified.isTrue]

theorem primRefl_of_mem (Fs : List Fact) (x : Id) (hmem : .prim x ∈ Fs) :
    Arith.primRefl Fs (.Equals (.Variable x) (.Variable x)) (.BooleanLiteral true) = true :=
  primRefl_accepts Fs x (List.any_eq_true.mpr ⟨.prim x, hmem, by simp⟩)

theorem primRefl_rootCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Id)
    (hp : Arith.primVar Fs x = true) :
    rootCheck cs ss "arith" Fs (.Equals (.Variable x) (.Variable x)) (.BooleanLiteral true) =
      true :=
  arith_of_primRefl (primRefl_accepts Fs x hp)

/-! ## `arith`: `Arith.intFold` -/

theorem arith_of_intFold {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Arith.intFold Fs t t' = true) : rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Arith.intFold, fun hO _ h => Arith.intFold_refines hO h⟩)
    (by simp [table, List.lookup]) h)

theorem intFold_eq_val (Fs : List Fact) {t t' : Expr} {i : Int}
    (ht : Arith.intConstEval t = some i) (ht' : Arith.intConstEval t' = some i) :
    Arith.intFold Fs t t' = true := by
  simp [Arith.intFold, ht, ht']

theorem intFold_to_lit (Fs : List Fact) {t : Expr} {i : Int}
    (ht : Arith.intConstEval t = some i) :
    Arith.intFold Fs t (.IntegerLiteral i) = true :=
  intFold_eq_val Fs ht rfl

theorem intFold_lt (Fs : List Fact) {a b : Expr} {ia ib : Int}
    (ha : Arith.intConstEval a = some ia) (hb : Arith.intConstEval b = some ib) :
    Arith.intFold Fs (.LessThan a b) (.BooleanLiteral (decide (ia < ib))) = true := by
  simp [Arith.intFold, ha, hb]

theorem intFold_gt (Fs : List Fact) {a b : Expr} {ia ib : Int}
    (ha : Arith.intConstEval a = some ia) (hb : Arith.intConstEval b = some ib) :
    Arith.intFold Fs (.GreaterThan a b) (.BooleanLiteral (decide (ib < ia))) = true := by
  simp [Arith.intFold, ha, hb]

theorem intFold_le (Fs : List Fact) {a b : Expr} {ia ib : Int}
    (ha : Arith.intConstEval a = some ia) (hb : Arith.intConstEval b = some ib) :
    Arith.intFold Fs (.LessEquals a b) (.BooleanLiteral (decide (ia ≤ ib))) = true := by
  simp [Arith.intFold, ha, hb]

theorem intFold_ge (Fs : List Fact) {a b : Expr} {ia ib : Int}
    (ha : Arith.intConstEval a = some ia) (hb : Arith.intConstEval b = some ib) :
    Arith.intFold Fs (.GreaterEquals a b) (.BooleanLiteral (decide (ib ≤ ia))) = true := by
  simp [Arith.intFold, ha, hb]

theorem intFold_eq (Fs : List Fact) {a b : Expr} {ia ib : Int}
    (ha : Arith.intConstEval a = some ia) (hb : Arith.intConstEval b = some ib) :
    Arith.intFold Fs (.Equals a b) (.BooleanLiteral (decide (ia = ib))) = true := by
  simp [Arith.intFold, ha, hb]

theorem arith_intFold_lit (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {t : Expr}
    {i : Int} (ht : Arith.intConstEval t = some i) :
    rootCheck cs ss "arith" Fs t (.IntegerLiteral i) = true :=
  arith_of_intFold (intFold_to_lit Fs ht)

theorem arith_intFold_cmps (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b : Expr} {ia ib : Int} (ha : Arith.intConstEval a = some ia)
    (hb : Arith.intConstEval b = some ib) :
    rootCheck cs ss "arith" Fs (.LessThan a b) (.BooleanLiteral (decide (ia < ib))) = true ∧
    rootCheck cs ss "arith" Fs (.GreaterThan a b) (.BooleanLiteral (decide (ib < ia))) = true ∧
    rootCheck cs ss "arith" Fs (.LessEquals a b) (.BooleanLiteral (decide (ia ≤ ib))) = true ∧
    rootCheck cs ss "arith" Fs (.GreaterEquals a b) (.BooleanLiteral (decide (ib ≤ ia))) = true ∧
    rootCheck cs ss "arith" Fs (.Equals a b) (.BooleanLiteral (decide (ia = ib))) = true :=
  ⟨arith_of_intFold (intFold_lt Fs ha hb),
   arith_of_intFold (intFold_gt Fs ha hb),
   arith_of_intFold (intFold_le Fs ha hb),
   arith_of_intFold (intFold_ge Fs ha hb),
   arith_of_intFold (intFold_eq Fs ha hb)⟩

/-! ## `arith`: `Arith.intArith` -/

theorem intArith_plus_zero (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Expr) :
    rootCheck cs ss "arith" Fs (.Plus (.IntegerLiteral 0) x) x = true ∧
    rootCheck cs ss "arith" Fs (.Plus x (.IntegerLiteral 0)) x = true :=
  ⟨arith_of_intArith (by simp [Arith.intArith, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, exprEq_self])⟩

theorem intArith_plus_uminus (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a y : Expr} (h : (Arith.intShaped Fs a || Arith.intShaped Fs y) = true) :
    rootCheck cs ss "arith" Fs (.Plus a (.UMinus y)) (.Minus a y) = true ∧
    rootCheck cs ss "arith" Fs (.Plus (.UMinus y) a) (.Minus a y) = true :=
  ⟨arith_of_intArith (by simp [Arith.intArith, h, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, Bool.or_comm, h, exprEq_self])⟩

theorem intArith_plus_cancel (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {x : Expr} (hx : Arith.intShaped Fs x = true) :
    rootCheck cs ss "arith" Fs (.Plus (.UMinus x) x) (.IntegerLiteral 0) = true ∧
    rootCheck cs ss "arith" Fs (.Plus x (.UMinus x)) (.IntegerLiteral 0) = true :=
  ⟨arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self])⟩

theorem intArith_minus_plus_cancel (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {x y : Expr} (hx : Arith.intShaped Fs x = true) (hy : Arith.intShaped Fs y = true) :
    rootCheck cs ss "arith" Fs (.Plus (.Minus x y) y) x = true :=
  arith_of_intArith (by simp [Arith.intArith, hx, hy, exprEq_self])

theorem intArith_minus_zero (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Expr) :
    rootCheck cs ss "arith" Fs (.Minus x (.IntegerLiteral 0)) x = true ∧
    rootCheck cs ss "arith" Fs (.Minus (.IntegerLiteral 0) x) (.UMinus x) = true :=
  ⟨arith_of_intArith (by simp [Arith.intArith, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, exprEq_self])⟩

theorem intArith_minus_uminus (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a y : Expr} (h : (Arith.intShaped Fs a || Arith.intShaped Fs y) = true) :
    rootCheck cs ss "arith" Fs (.Minus a (.UMinus y)) (.Plus a y) = true :=
  arith_of_intArith (by simp [Arith.intArith, h, exprEq_self])

theorem intArith_plus_minus_cancel (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {x y : Expr} (hx : Arith.intShaped Fs x = true) (hy : Arith.intShaped Fs y = true) :
    rootCheck cs ss "arith" Fs (.Minus (.Plus x y) y) x = true ∧
    rootCheck cs ss "arith" Fs (.Minus (.Plus x y) x) y = true :=
  ⟨arith_of_intArith (by simp [Arith.intArith, hx, hy, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, hx, hy, exprEq_self])⟩

theorem intArith_times_ids (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Expr) :
    rootCheck cs ss "arith" Fs (.Times (.IntegerLiteral 0) x) (.IntegerLiteral 0) = true ∧
    rootCheck cs ss "arith" Fs (.Times x (.IntegerLiteral 0)) (.IntegerLiteral 0) = true ∧
    rootCheck cs ss "arith" Fs (.Times (.IntegerLiteral 1) x) x = true ∧
    rootCheck cs ss "arith" Fs (.Times x (.IntegerLiteral 1)) x = true ∧
    rootCheck cs ss "arith" Fs (.Times (.IntegerLiteral (-1)) x) (.UMinus x) = true ∧
    rootCheck cs ss "arith" Fs (.Times x (.IntegerLiteral (-1))) (.UMinus x) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply arith_of_intArith <;>
    simp [Arith.intArith, exprEq_self]

theorem intArith_div_rem_mod_ids (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {x : Expr} (hx : Arith.intShaped Fs x = true) :
    rootCheck cs ss "arith" Fs (.Division x (.IntegerLiteral 1)) x = true ∧
    rootCheck cs ss "arith" Fs (.Division (.IntegerLiteral 0) x) (.IntegerLiteral 0) = true ∧
    rootCheck cs ss "arith" Fs (.Division x x) (.IntegerLiteral 1) = true ∧
    rootCheck cs ss "arith" Fs (.Remainder x (.IntegerLiteral 1)) (.IntegerLiteral 0) = true ∧
    rootCheck cs ss "arith" Fs (.Remainder (.IntegerLiteral 0) x) (.IntegerLiteral 0) = true ∧
    rootCheck cs ss "arith" Fs (.Modulo x (.IntegerLiteral 1)) (.IntegerLiteral 0) = true ∧
    rootCheck cs ss "arith" Fs (.Modulo (.IntegerLiteral 0) x) (.IntegerLiteral 0) = true :=
  ⟨arith_of_intArith (by simp [Arith.intArith, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, exprEq_self])⟩

theorem intArith_self_cmps (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {x : Expr} (hx : Arith.intShaped Fs x = true) :
    rootCheck cs ss "arith" Fs (.LessThan x x) (.BooleanLiteral false) = true ∧
    rootCheck cs ss "arith" Fs (.GreaterThan x x) (.BooleanLiteral false) = true ∧
    rootCheck cs ss "arith" Fs (.LessEquals x x) (.BooleanLiteral true) = true ∧
    rootCheck cs ss "arith" Fs (.GreaterEquals x x) (.BooleanLiteral true) = true ∧
    rootCheck cs ss "arith" Fs (.Equals x x) (.BooleanLiteral true) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply arith_of_intArith <;>
    simp [Arith.intArith, hx, exprEq_self]

theorem intArith_fold_consts (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {x : Expr} (i j : Int) (hx : Arith.intShaped Fs x = true) (hnl : ∀ k, x ≠ .IntegerLiteral k) :
    rootCheck cs ss "arith" Fs (.Plus (.Plus x (.IntegerLiteral i)) (.IntegerLiteral j))
      (.Plus x (.IntegerLiteral (i + j))) = true ∧
    rootCheck cs ss "arith" Fs (.Plus (.Plus (.IntegerLiteral i) x) (.IntegerLiteral j))
      (.Plus x (.IntegerLiteral (i + j))) = true ∧
    rootCheck cs ss "arith" Fs (.Plus (.Minus x (.IntegerLiteral i)) (.IntegerLiteral j))
      (.Plus x (.IntegerLiteral (j - i))) = true ∧
    rootCheck cs ss "arith" Fs (.Minus (.Plus x (.IntegerLiteral i)) (.IntegerLiteral j))
      (.Plus x (.IntegerLiteral (i - j))) = true ∧
    rootCheck cs ss "arith" Fs (.Minus (.Plus (.IntegerLiteral i) x) (.IntegerLiteral j))
      (.Plus x (.IntegerLiteral (i - j))) = true ∧
    rootCheck cs ss "arith" Fs (.Minus (.Minus x (.IntegerLiteral i)) (.IntegerLiteral j))
      (.Minus x (.IntegerLiteral (i + j))) = true :=
  ⟨arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self]),
   arith_of_intArith (by
     cases x with
     | IntegerLiteral k => exact absurd rfl (hnl k)
     | _ => simp [Arith.intArith, hx, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self]),
   arith_of_intArith (by
     cases x with
     | IntegerLiteral k => exact absurd rfl (hnl k)
     | _ => simp [Arith.intArith, hx, exprEq_self]),
   arith_of_intArith (by simp [Arith.intArith, hx, exprEq_self])⟩

/-! ## `arith`: `Poly.polyCheck` -/

theorem arith_of_polyCheck {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Poly.polyCheck Fs t t' = true) : rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Poly.polyCheck, fun _ _ h => Poly.polyCheck_refines h⟩)
    (by simp [table, List.lookup]) h)

/-- Sum of coefficients of monomials with atom-list `k` in a `Poly.Sum`. -/
def coeff (k : List Nat) (p : Poly.Sum) : Int :=
  ((p.filter (·.1 == k)).map Prod.snd).sum

theorem coeff_nil (k : List Nat) : coeff k [] = 0 := rfl

theorem coeff_cons (k : List Nat) (m : List Nat × Int) (p : Poly.Sum) :
    coeff k (m :: p) = (if m.1 == k then m.2 else 0) + coeff k p := by
  simp only [coeff, List.filter_cons]
  split <;> simp

theorem coeff_append (k : List Nat) (p q : Poly.Sum) :
    coeff k (p ++ q) = coeff k p + coeff k q := by
  simp [coeff]

theorem coeff_scale (k : List Nat) (c : Int) : ∀ p : Poly.Sum,
    coeff k (Poly.scale c p) = c * coeff k p
  | [] => by simp [Poly.scale, coeff]
  | m :: p => by
    have ih := coeff_scale k c p
    simp only [Poly.scale, List.map_cons, coeff_cons] at ih ⊢
    rw [ih]
    split <;> simp [Int.mul_add]

theorem addMono_coeff (k : List Nat) (m : List Nat × Int) : ∀ p : Poly.Sum,
    coeff k (Poly.addMono m p) = (if m.1 == k then m.2 else 0) + coeff k p
  | [] => by simp [Poly.addMono, coeff_cons, coeff_nil]
  | n :: p => by
    simp only [Poly.addMono]
    split
    · next h =>
      have heq : m.1 = n.1 := beq_iff_eq.mp h
      simp only [coeff_cons, heq]
      split <;> omega
    · simp only [coeff_cons, addMono_coeff k m p]
      omega

theorem foldr_addMono_coeff (k : List Nat) : ∀ p : Poly.Sum,
    coeff k (p.foldr Poly.addMono []) = coeff k p
  | [] => rfl
  | m :: p => by
    rw [List.foldr_cons, addMono_coeff, foldr_addMono_coeff k p, coeff_cons]

theorem addMono_mem_fst (m : List Nat × Int) : ∀ (p : Poly.Sum) (k : List Nat),
    k ∈ (Poly.addMono m p).map Prod.fst ↔ k = m.1 ∨ k ∈ p.map Prod.fst
  | [], k => by simp [Poly.addMono]
  | n :: p, k => by
    simp only [Poly.addMono]
    split
    · next h =>
      have heq : m.1 = n.1 := beq_iff_eq.mp h
      simp [heq]
    · simp only [List.map_cons, List.mem_cons, addMono_mem_fst m p k]
      constructor
      · rintro (rfl | rfl | hk)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr hk)
      · rintro (rfl | rfl | hk)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr hk)

theorem addMono_fst_nodup (m : List Nat × Int) : ∀ (p : Poly.Sum),
    (p.map Prod.fst).Nodup → ((Poly.addMono m p).map Prod.fst).Nodup
  | [], _ => by simp [Poly.addMono]
  | n :: p, hp => by
    simp only [Poly.addMono]
    split
    · simpa using hp
    · next h =>
      simp only [List.map_cons, List.nodup_cons] at hp ⊢
      refine ⟨fun hm => ?_, addMono_fst_nodup m p hp.2⟩
      rw [addMono_mem_fst] at hm
      rcases hm with heq | hm
      · exact h (beq_iff_eq.mpr heq.symm)
      · exact hp.1 hm

theorem foldr_addMono_nodup : ∀ (p : Poly.Sum), ((p.foldr Poly.addMono []).map Prod.fst).Nodup
  | [] => by simp
  | m :: p => addMono_fst_nodup m _ (foldr_addMono_nodup p)

theorem coeff_eq_zero_of_not_mem (k : List Nat) : ∀ (q : Poly.Sum),
    k ∉ q.map Prod.fst → coeff k q = 0
  | [], _ => rfl
  | n :: q, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (n.1 == k) = false := by
      cases hb : n.1 == k
      · rfl
      · exact absurd (beq_iff_eq.mp hb).symm h.1
    simp [coeff_cons, hne, coeff_eq_zero_of_not_mem k q h.2]

theorem coeff_of_nodup_mem : ∀ (q : Poly.Sum) (m : List Nat × Int),
    (q.map Prod.fst).Nodup → m ∈ q → coeff m.1 q = m.2
  | [], _, _, hm => nomatch hm
  | n :: q, m, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [coeff_cons, coeff_eq_zero_of_not_mem m.1 q hnd.1]
    · have hne : (n.1 == m.1) = false := by
        cases hb : n.1 == m.1
        · rfl
        · exact absurd (beq_iff_eq.mp hb ▸ List.mem_map_of_mem (f := Prod.fst) hm) hnd.1
      simp [coeff_cons, hne, coeff_of_nodup_mem q m hnd.2 hm]

theorem isZero_of_coeff {p : Poly.Sum} (h : ∀ k, coeff k p = 0) : Poly.isZero p = true := by
  unfold Poly.isZero
  rw [List.all_eq_true]
  intro m hm
  simp only [beq_iff_eq]
  rw [← coeff_of_nodup_mem _ m (foldr_addMono_nodup p) hm, foldr_addMono_coeff, h m.1]

theorem coeff_mul_append_right (k : List Nat) (q r : Poly.Sum) : ∀ p : Poly.Sum,
    coeff k (Poly.mul p (q ++ r)) = coeff k (Poly.mul p q) + coeff k (Poly.mul p r)
  | [] => by simp [Poly.mul, coeff_nil]
  | m :: p => by
    have ih := coeff_mul_append_right k q r p
    simp only [Poly.mul, List.flatMap_cons, List.map_append, coeff_append] at ih ⊢
    omega

theorem coeff_mul_append_left (k : List Nat) (p q r : Poly.Sum) :
    coeff k (Poly.mul (p ++ q) r) = coeff k (Poly.mul p r) + coeff k (Poly.mul q r) := by
  simp only [Poly.mul, List.flatMap_append, coeff_append]

private theorem atoms_subset_refl (e : Expr) :
    (Poly.atoms e).all (fun a => (Poly.atoms e).any (exprEq 1000 · a)) = true :=
  List.all_eq_true.mpr fun a ha => List.any_eq_true.mpr ⟨a, ha, exprEq_self a⟩

private theorem atoms_all_perm {l1 l2 : List Expr} (h : ∀ x ∈ l2, x ∈ l1) :
    l2.all (fun a => l1.any (exprEq 1000 · a)) = true :=
  List.all_eq_true.mpr fun a ha => List.any_eq_true.mpr ⟨a, h a ha, exprEq_self a⟩

private theorem polyCheck_intro (Fs : List Fact) {t t' : Expr}
    (ht : (match t with | .Plus _ _ | .Minus _ _ | .Times _ _ | .UMinus _ => true | _ => false) = true)
    (hm1 : Poly.monos t ≤ 200) (hm2 : Poly.monos t' ≤ 200)
    (hi : Poly.intPart Fs t = true)
    (hat : (Poly.atoms t').all (fun a => (Poly.atoms t).any (exprEq 1000 · a)) = true)
    (hz : ∀ k, coeff k (Poly.polyOf (Poly.atoms t) t ++
      Poly.scale (-1) (Poly.polyOf (Poly.atoms t) t')) = 0) :
    Poly.polyCheck Fs t t' = true := by
  simp only [Poly.polyCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨ht, hm1, hm2⟩, hi⟩, hat⟩, isZero_of_coeff hz⟩

theorem poly_sub_self (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a : Expr} (ha : Poly.intPart Fs a = true) (hm : Poly.monos a ≤ 100) :
    rootCheck cs ss "arith" Fs (.Minus a a) (.IntegerLiteral 0) = true :=
  arith_of_polyCheck (polyCheck_intro Fs rfl (by simp only [Poly.monos]; omega)
    (by simp [Poly.monos]) (by simp [Poly.intPart, ha]) (by simp [Poly.atoms]) fun k => by
      simp only [Poly.polyOf, coeff_append, coeff_scale, coeff_cons, coeff_nil,
        ite_self, Int.add_zero, Int.mul_zero]
      omega)

theorem poly_add_comm (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b : Expr} (hi : (Poly.intPart Fs a || Poly.intPart Fs b) = true)
    (hm : Poly.monos a + Poly.monos b ≤ 200) :
    rootCheck cs ss "arith" Fs (.Plus a b) (.Plus b a) = true :=
  arith_of_polyCheck (polyCheck_intro Fs rfl (by simp only [Poly.monos]; omega)
    (by simp only [Poly.monos]; omega) hi
    (atoms_all_perm fun x hx => by
      simp only [Poly.atoms, List.mem_append] at hx ⊢; exact hx.symm)
    fun k => by
      simp only [Poly.polyOf, coeff_append, coeff_scale]
      omega)

theorem poly_add_assoc (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b c : Expr} (hi : (Poly.intPart Fs a || Poly.intPart Fs b || Poly.intPart Fs c) = true)
    (hm : Poly.monos a + Poly.monos b + Poly.monos c ≤ 200) :
    rootCheck cs ss "arith" Fs (.Plus (.Plus a b) c) (.Plus a (.Plus b c)) = true :=
  arith_of_polyCheck (polyCheck_intro Fs rfl (by simp only [Poly.monos]; omega)
    (by simp only [Poly.monos]; omega) hi
    (atoms_all_perm fun x hx => by
      simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    fun k => by
      simp only [Poly.polyOf, coeff_append, coeff_scale]
      omega)

theorem poly_add_sub_cancel (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b : Expr} (hi : (Poly.intPart Fs a || Poly.intPart Fs b) = true)
    (hm : Poly.monos a + Poly.monos b + Poly.monos b ≤ 200) :
    rootCheck cs ss "arith" Fs (.Minus (.Plus a b) b) a = true :=
  arith_of_polyCheck (polyCheck_intro Fs rfl (by simp only [Poly.monos]; omega)
    (by omega) (by simp [Poly.intPart, hi])
    (atoms_all_perm fun x hx => by
      simp only [Poly.atoms, List.mem_append]; exact .inl (.inl hx))
    fun k => by
      simp only [Poly.polyOf, coeff_append, coeff_scale]
      omega)

theorem poly_sub_add_cancel (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b : Expr} (hi : (Poly.intPart Fs a || Poly.intPart Fs b) = true)
    (hm : Poly.monos a + Poly.monos b + Poly.monos b ≤ 200) :
    rootCheck cs ss "arith" Fs (.Plus (.Minus a b) b) a = true :=
  arith_of_polyCheck (polyCheck_intro Fs rfl (by simp only [Poly.monos]; omega)
    (by omega) (by simp [Poly.intPart, hi])
    (atoms_all_perm fun x hx => by
      simp only [Poly.atoms, List.mem_append]; exact .inl (.inl hx))
    fun k => by
      simp only [Poly.polyOf, coeff_append, coeff_scale]
      omega)

theorem poly_mul_add_distrib (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b c : Expr} (hi : (Poly.intPart Fs a || (Poly.intPart Fs b || Poly.intPart Fs c)) = true)
    (hm : Poly.monos a * (Poly.monos b + Poly.monos c) ≤ 200) :
    rootCheck cs ss "arith" Fs (.Times a (.Plus b c)) (.Plus (.Times a b) (.Times a c)) = true :=
  arith_of_polyCheck (polyCheck_intro Fs rfl (by simpa [Poly.monos] using hm)
    (by simp only [Poly.monos]; rwa [← Nat.mul_add])
    hi
    (atoms_all_perm fun x hx => by
      simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    fun k => by
      simp only [Poly.polyOf, coeff_append, coeff_scale, coeff_mul_append_right]
      omega)

theorem poly_add_mul_distrib (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b c : Expr} (hi : ((Poly.intPart Fs a || Poly.intPart Fs b) || Poly.intPart Fs c) = true)
    (hm : (Poly.monos a + Poly.monos b) * Poly.monos c ≤ 200) :
    rootCheck cs ss "arith" Fs (.Times (.Plus a b) c) (.Plus (.Times a c) (.Times b c)) = true :=
  arith_of_polyCheck (polyCheck_intro Fs rfl (by simpa [Poly.monos] using hm)
    (by simp only [Poly.monos]; rwa [← Nat.add_mul])
    hi
    (atoms_all_perm fun x hx => by
      simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    fun k => by
      simp only [Poly.polyOf, coeff_append, coeff_scale, coeff_mul_append_left]
      omega)

theorem poly_neg_neg (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a : Expr} (ha : Poly.intPart Fs a = true) (hm : Poly.monos a ≤ 200) :
    rootCheck cs ss "arith" Fs (.UMinus (.UMinus a)) a = true :=
  arith_of_polyCheck (polyCheck_intro Fs rfl hm hm ha (atoms_subset_refl a) fun k => by
    simp only [Poly.polyOf, coeff_append, coeff_scale]
    omega)

/-! ## `fold` / `arith`: `Fold.foldEq` (FP, NaN, zero, Unit, RoundingMode, fractions) -/

theorem arith_of_foldEq {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Fold.foldEq Fs t t' = true) : rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Fold.foldEq, fun hO _ h => Fold.foldEq_refines hO h⟩)
    (by simp [table, List.lookup]) h)

theorem fold_eq_fp (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (e s x e' s' y : Int) :
    rootCheck cs ss "fold" Fs (.Equals (.FPLiteral e s x) (.FPLiteral e' s' y))
      (.BooleanLiteral (e == e' && s == s' && fp_canonical e s x == fp_canonical e' s' y)) =
        true :=
  fold_of_foldEq (foldEq_lits (Fold.litVal_fp e s x) (Fold.litVal_fp e' s' y)
    (by simp [Fold.primEq]))

theorem arith_eq_fp (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (e s x e' s' y : Int) :
    rootCheck cs ss "arith" Fs (.Equals (.FPLiteral e s x) (.FPLiteral e' s' y))
      (.BooleanLiteral (e == e' && s == s' && fp_canonical e s x == fp_canonical e' s' y)) =
        true :=
  arith_of_foldEq (foldEq_lits (Fold.litVal_fp e s x) (Fold.litVal_fp e' s' y)
    (by simp [Fold.primEq]))

/-- Any two NaN literals of the same floating-point format are equal under `fold` and `arith`. -/
theorem fold_eq_fp_nan (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {e s x y : Int} (hx : fp_nan e s x = true) (hy : fp_nan e s y = true) :
    rootCheck cs ss "fold" Fs (.Equals (.FPLiteral e s x) (.FPLiteral e s y))
      (.BooleanLiteral true) = true := by
  have h := fold_eq_fp cs ss Fs e s x e s y
  rwa [Fold.fp_nan_eq hx hy, beq_self_eq_true, beq_self_eq_true, beq_self_eq_true,
    Bool.and_self, Bool.and_self] at h

/-- Distinct non-NaN bit patterns (such as `+zero` and `-zero`) of the same format are unequal. -/
theorem fold_eq_fp_distinct (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {e s x y : Int} (hx : fp_nan e s x = false) (hy : fp_nan e s y = false) (hne : x ≠ y) :
    rootCheck cs ss "fold" Fs (.Equals (.FPLiteral e s x) (.FPLiteral e s y))
      (.BooleanLiteral false) = true := by
  have h := fold_eq_fp cs ss Fs e s x e s y
  have hb : (x == y) = false := beq_eq_false_iff_ne.mpr hne
  rwa [Fold.fp_canonical_not_nan hx, Fold.fp_canonical_not_nan hy, hb, Bool.and_false] at h

theorem fold_eq_unit (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) :
    rootCheck cs ss "fold" Fs (.Equals .UnitLiteral .UnitLiteral) (.BooleanLiteral true) = true :=
  fold_of_foldEq (foldEq_lits Fold.litVal_unit Fold.litVal_unit (by simp [Fold.primEq]))

theorem fold_eq_rm (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b : Expr} {ma mb : RoundingMode} (ha : Fold.litVal a = some (.RoundingModeV ma))
    (hb : Fold.litVal b = some (.RoundingModeV mb)) :
    rootCheck cs ss "fold" Fs (.Equals a b) (.BooleanLiteral (Fold.rmEq ma mb)) = true :=
  fold_of_foldEq (foldEq_lits ha hb (by simp [Fold.primEq]))

/-- Equivalent fraction literals (`n * d' = n' * d`, `d ≠ 0`, `d' ≠ 0`, e.g. `2/4 = 1/2` and
`2/4 = 50/100`) compare equal under `fold`. -/
theorem fold_eq_fraction_congr (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {n d n' d' : Int} (hd : d ≠ 0) (hd' : d' ≠ 0) (h : n * d' = n' * d) :
    rootCheck cs ss "fold" Fs (.Equals (.FractionLiteral n d) (.FractionLiteral n' d'))
      (.BooleanLiteral true) = true := by
  obtain ⟨m, e, hr, -, -⟩ := Assoc.real_red (n := n) hd
  have hr' : real n' d' = .Ok (.RealV m e) := (Assoc.real_congr hd hd' h).symm.trans hr
  have h1 := fold_eq_real cs ss Fs hr hr'
  simpa using h1

/-! ## `fold`: `Fold.foldConst` -/

theorem fold_of_foldConst {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Fold.foldConst Fs t t' = true) : rootCheck cs ss "fold" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Fold.foldConst, fun hO _ h => Fold.foldConst_refines hO h⟩)
    (by simp [table, List.lookup]) h)

theorem foldConst_of_eval (Fs : List Fact) {t t' : Expr} {v w : Value}
    (ht : Fold.foldEval 100 t = some v) (ht' : Fold.foldEval 100 t' = some w)
    (heq : Fold.foldLitEq v w = true) : Fold.foldConst Fs t t' = true := by
  simp [Fold.foldConst, ht, ht', heq]

theorem foldConst_fraction_congr (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {n d n' d' : Int} (hd : d ≠ 0) (hd' : d' ≠ 0) (h : n * d' = n' * d) :
    rootCheck cs ss "fold" Fs (.FractionLiteral n d) (.FractionLiteral n' d') = true := by
  obtain ⟨m, e, hr, -, -⟩ := Assoc.real_red (n := n) hd
  have hr' : real n' d' = .Ok (.RealV m e) := (Assoc.real_congr hd hd' h).symm.trans hr
  exact fold_of_foldConst (foldConst_of_eval Fs
    (show Fold.foldEval 100 (.FractionLiteral n d) = some (.RealV m e) by
      simp [Fold.foldEval, geval, hr, okOf])
    (show Fold.foldEval 100 (.FractionLiteral n' d') = some (.RealV m e) by
      simp [Fold.foldEval, geval, hr', okOf])
    (by simp [Fold.foldLitEq]))

theorem foldConst_fp_canon (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {e s x y : Int} (h : fp_canonical e s x = fp_canonical e s y) :
    rootCheck cs ss "fold" Fs (.FPLiteral e s x) (.FPLiteral e s y) = true :=
  fold_of_foldConst (foldConst_of_eval Fs
    (show Fold.foldEval 100 (.FPLiteral e s x) = some (.FPV e s (fp_canonical e s x)) from rfl)
    (show Fold.foldEval 100 (.FPLiteral e s y) = some (.FPV e s (fp_canonical e s y)) from rfl)
    (by simp [Fold.foldLitEq, h]))

theorem foldConst_fp_nan (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {e s x y : Int} (hx : fp_nan e s x = true) (hy : fp_nan e s y = true) :
    rootCheck cs ss "fold" Fs (.FPLiteral e s x) (.FPLiteral e s y) = true :=
  foldConst_fp_canon cs ss Fs (Fold.fp_nan_eq hx hy)

theorem foldConst_unit (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) :
    rootCheck cs ss "fold" Fs .UnitLiteral .UnitLiteral = true :=
  fold_of_foldConst (foldConst_of_eval Fs (v := .UnitV) (w := .UnitV) rfl rfl rfl)

theorem foldConst_rm (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b : Expr} {ma : RoundingMode} (ha : Fold.foldEval 100 a = some (.RoundingModeV ma))
    (hb : Fold.foldEval 100 b = some (.RoundingModeV ma)) :
    rootCheck cs ss "fold" Fs a b = true :=
  fold_of_foldConst (foldConst_of_eval Fs ha hb (by simp [Fold.foldLitEq, Fold.rmEq_iff]))

/-! ## `fold`: `FoldId.foldIdFrac` (unreduced `0/d` and `d/d` fraction literals) -/

theorem fold_real_zero_lit_ids (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {d : Int} (hd : d ≠ 0) {x : Expr} (hx : FoldId.cr Fs x = true) :
    rootCheck cs ss "fold" Fs (.Plus x (.FractionLiteral 0 d)) x = true ∧
    rootCheck cs ss "fold" Fs (.Plus (.FractionLiteral 0 d) x) x = true ∧
    rootCheck cs ss "fold" Fs (.Minus x (.FractionLiteral 0 d)) x = true ∧
    rootCheck cs ss "fold" Fs (.Minus (.FractionLiteral 0 d) x) (.UMinus x) = true ∧
    rootCheck cs ss "fold" Fs (.Times x (.FractionLiteral 0 d)) (.FractionLiteral 0 1) = true ∧
    rootCheck cs ss "fold" Fs (.Times (.FractionLiteral 0 d) x) (.FractionLiteral 0 1) = true ∧
    rootCheck cs ss "fold" Fs (.UMinus (.FractionLiteral 0 d)) (.FractionLiteral 0 1) = true :=
  ⟨fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdFrac, FoldId.isRealZeroLit, hd, hx, exprEq_self]),
   fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdFrac, FoldId.isRealZeroLit, hd, hx, exprEq_self]),
   fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdFrac, FoldId.isRealZeroLit, hd, hx, exprEq_self]),
   fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdFrac, FoldId.isRealZeroLit, hd, hx, exprEq_self]),
   fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdFrac, FoldId.isRealZeroLit, hd, exprEq_self]),
   fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdFrac, FoldId.isRealZeroLit, hd, exprEq_self]),
   fold_of_foldId (by simp [FoldId.foldId, FoldId.foldIdFrac, FoldId.isRealZeroLit, hd, exprEq_self])⟩

theorem fold_real_one_lit_ids (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {d : Int} (hd : d ≠ 0) {x : Expr} (hx : FoldId.cr Fs x = true) :
    rootCheck cs ss "fold" Fs (.Times x (.FractionLiteral d d)) x = true ∧
    rootCheck cs ss "fold" Fs (.Times (.FractionLiteral d d) x) x = true ∧
    rootCheck cs ss "fold" Fs (.Division x (.FractionLiteral d d)) x = true := by
  refine ⟨?_, ?_, ?_⟩ <;> apply fold_of_foldId <;>
    simp [FoldId.foldId, FoldId.foldIdFrac, FoldId.isRealOneLit, hd, hx, exprEq_self]

/-! ## `beta`: `Beta.betaLet` -/

theorem beta_of_betaLet {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Beta.betaLet Fs t t' = true) : rootCheck cs ss "beta" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Beta.betaLet, fun hO hA h => Beta.betaLet_refines hO hA h⟩)
    (by simp [table, List.lookup]) h)

theorem betaLet_accepts (Fs : List Fact) (x : Id) (T : Ty) (b a : Expr) :
    Beta.betaLet Fs (.Application (.Lambda [.Param x T] b) [a]) (.Let x a b) = true := by
  simp [Beta.betaLet, exprEq_self]

theorem betaLet_iff (Fs : List Fact) (x : Id) (T : Ty) (b a t' : Expr) :
    Beta.betaLet Fs (.Application (.Lambda [.Param x T] b) [a]) t' = true ↔
      exprEq 1000 (.Let x a b) t' = true := Iff.rfl

theorem beta_let_rootCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (x : Id) (T : Ty) (b a : Expr) :
    rootCheck cs ss "beta" Fs (.Application (.Lambda [.Param x T] b) [a]) (.Let x a b) = true :=
  beta_of_betaLet (betaLet_accepts Fs x T b a)

/-! ## `eta`: `Eta.etaE` -/

theorem eta_isSelOf_self (t' : Expr) (p : Param) :
    Eta.isSelOf t' p (.ADTSelector t' (fieldName p)) = true := by
  simp [Eta.isSelOf, exprEq_self]

theorem eta_sels_all (t' : Expr) : ∀ (fs : List Param),
    (((fs.map fun p => .ADTSelector t' (fieldName p)).zip fs).all
      fun (e, p) => Eta.isSelOf t' p e) = true
  | [] => rfl
  | p :: fs => by
    simp [List.zip_cons_cons, eta_isSelOf_self, eta_sels_all t' fs]

theorem eta_noInvAt_none {ss : List ADTSort} {s s' : Id} {tparams : List Id} {inv : Option Id}
    (h : lookup_sort ss s = .Ok (.Sort s' tparams none inv)) : Eta.noInvAt ss s = true := by
  simp [Eta.noInvAt, h]

theorem eta_etaE_accepts (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (part : Bool) (Fs : List Fact) {c s : Id} {tps θ : List Ty} {fs : List Param} {t' : Expr}
    (hl : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (hinv : (!part || Eta.noInvAt ss s) = true)
    (hne : fs ≠ []) (hnd : (fs.map fieldName).Nodup)
    (hargs : Eta.argsAt Fs tps = some θ)
    (hbuilt : Eta.builtE fns cs c (erase_all θ) fs.length 100 [] [] Fs t' = true) :
    Eta.etaE fns cs ss part Fs (.ADT c tps (fs.map fun p => .ADTSelector t' (fieldName p))) t' =
      true := by
  unfold Eta.etaE
  simp only [hl, hinv, hnd, decide_true, List.length_map, beq_self_eq_true, eta_sels_all,
    hargs, Option.any_some, hbuilt, Bool.true_and, Bool.and_true]
  cases fs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-- Eta acceptance when `t'` is a variable whose type fact guarantees a single-constructor ADT. -/
theorem eta_etaE_var (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (part : Bool) (Fs : List Fact) {c s x : Id} {tps θ : List Ty} {fs : List Param} {T : Ty}
    (hl : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (hinv : (!part || Eta.noInvAt ss s) = true)
    (hne : fs ≠ []) (hnd : (fs.map fieldName).Nodup)
    (hargs : Eta.argsAt Fs tps = some θ)
    (htyped : Fact.typed x T ∈ Fs)
    (hbt : Eta.builtTy cs c (erase_all θ) fs.length T = true) :
    Eta.etaE fns cs ss part Fs
      (.ADT c tps (fs.map fun p => .ADTSelector (.Variable x) (fieldName p))) (.Variable x) =
      true :=
  eta_etaE_accepts fns cs ss part Fs hl hinv hne hnd hargs (by
    change (([] : List (Id × Bool)).lookup x == some true || Fs.any fun
      | .binds y v => y == x && Eta.builtE fns cs c (erase_all θ) fs.length 99 [] [] Fs v
      | .typed y T => y == x && Eta.builtTy cs c (erase_all θ) fs.length T
      | .kinded K xs => (xs.lookup x).any (Eta.builtK cs K c (erase_all θ) fs.length)
      | _ => false) = true
    rw [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨.typed x T, htyped, by simp [hbt]⟩))

/-- Eta acceptance when `t'` is a direct constructor application of the same constructor. -/
theorem eta_etaE_adt (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (part : Bool) (Fs : List Fact) {c s : Id} {tps θ : List Ty} {fs : List Param} {es : List Expr}
    (hl : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (hinv : (!part || Eta.noInvAt ss s) = true)
    (hne : fs ≠ []) (hnd : (fs.map fieldName).Nodup)
    (hargs : Eta.argsAt Fs tps = some θ)
    (hlen : es.length = fs.length) :
    Eta.etaE fns cs ss part Fs
      (.ADT c tps (fs.map fun p => .ADTSelector (.ADT c tps es) (fieldName p))) (.ADT c tps es) =
      true :=
  eta_etaE_accepts fns cs ss part Fs hl hinv hne hnd hargs (by
    change (c == c && es.length == fs.length &&
      (Eta.argsAt Fs tps).any fun θ' => tysBeq (erase_all θ') (erase_all θ)) = true
    simp only [beq_self_eq_true, hlen, Bool.and_self, Bool.true_and, hargs, Option.any_some]
    exact tysBeq_refl (erase_all θ))

/-! ## `ite`: `IteTree` and `LetIte` -/

theorem logic_of_iteCheckAll {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : IteTree.iteCheckAll Fs t t' = true) :
    rootCheck cs ss "logic" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨IteTree.iteCheckAll, fun _ _ h => IteTree.iteCheckAll_refines h⟩)
    (by simp [table]) h)

theorem iteTree_refl (Fs : List Expr) (c a b : Expr)
    (hd : tdepth (.IfExpr c a b) < 100) (hdF : ∀ f ∈ Fs, depth f < 1000) :
    IteTree.iteTree Fs (.IfExpr c a b) (.IfExpr c a b) = true :=
  iteTree_complete hd hd hdF fun _ _ h _ => h

theorem iteTree_true_cond (Fs : List Expr) (a b : Expr)
    (hd : tdepth (.IfExpr (.BooleanLiteral true) a b) < 100)
    (hdF : ∀ f ∈ Fs, depth f < 1000) :
    IteTree.iteTree Fs (.IfExpr (.BooleanLiteral true) a b) a = true :=
  iteTree_complete hd (by simp only [tdepth] at hd; omega) hdF fun _ _ h _ => by
    simpa [pickV, av] using h

theorem iteTree_false_cond (Fs : List Expr) (a b : Expr)
    (hd : tdepth (.IfExpr (.BooleanLiteral false) a b) < 100)
    (hdF : ∀ f ∈ Fs, depth f < 1000) :
    IteTree.iteTree Fs (.IfExpr (.BooleanLiteral false) a b) b = true :=
  iteTree_complete hd (by simp only [tdepth] at hd; omega) hdF fun _ _ h _ => by
    simpa [pickV, av] using h

theorem iteTree_fact_cond {Fs : List Expr} {c a b : Expr} (hc : c ∈ Fs)
    (hd : tdepth (.IfExpr c a b) < 100) (hdF : ∀ f ∈ Fs, depth f < 1000) :
    IteTree.iteTree Fs (.IfExpr c a b) a = true :=
  iteTree_complete hd (by simp only [tdepth] at hd; omega) hdF fun ρ _ h hF => by
    have hct := hF c hc
    simpa [pickV, hct] using h

theorem iteTree_same_branches (Fs : List Expr) (c a : Expr)
    (hd : tdepth (.IfExpr c a a) < 100) (hdF : ∀ f ∈ Fs, depth f < 1000) :
    IteTree.iteTree Fs (.IfExpr c a a) a = true :=
  iteTree_complete hd (by simp only [tdepth] at hd; omega) hdF fun ρ _ h _ => by
    simp only [pickV] at h
    cases hc : av ρ c with
    | none => simp [hc] at h
    | some bc => cases bc <;> simpa [hc] using h

theorem iteTree_neg_cond (Fs : List Expr) (c a b : Expr)
    (hd : tdepth (.IfExpr (.Not c) a b) < 100) (hdF : ∀ f ∈ Fs, depth f < 1000) :
    IteTree.iteTree Fs (.IfExpr (.Not c) a b) (.IfExpr c b a) = true :=
  iteTree_complete hd (by simp only [tdepth, depth] at hd ⊢; omega) hdF fun ρ _ h _ => by
    simp only [pickV, av] at h ⊢
    cases hc : av ρ c with
    | none => simp [hc] at h
    | some bc => cases bc <;> simpa [hc] using h

theorem iteTree_merge_right (Fs : List Expr) (c c2 t e2 : Expr)
    (hd : tdepth (.IfExpr c t (.IfExpr c2 t e2)) < 100)
    (hd' : tdepth (.IfExpr (.Or [c, c2]) t e2) < 100)
    (hdF : ∀ f ∈ Fs, depth f < 1000) :
    IteTree.iteTree Fs (.IfExpr c t (.IfExpr c2 t e2)) (.IfExpr (.Or [c, c2]) t e2) = true :=
  iteTree_complete hd hd' hdF fun ρ _ h _ => by
    simp only [pickV, av, avOr] at h ⊢
    cases hc : av ρ c with
    | none => simp [hc] at h
    | some bc =>
      cases bc
      · cases hc2 : av ρ c2 with
        | none => simp [hc, hc2] at h
        | some bc2 => cases bc2 <;> simpa [hc, hc2] using h
      · simpa [hc] using h

theorem iteTree_merge_left (Fs : List Expr) (c c2 t e : Expr)
    (hd : tdepth (.IfExpr c (.IfExpr c2 t e) e) < 100)
    (hd' : tdepth (.IfExpr (.And [c, c2]) t e) < 100)
    (hdF : ∀ f ∈ Fs, depth f < 1000) :
    IteTree.iteTree Fs (.IfExpr c (.IfExpr c2 t e) e) (.IfExpr (.And [c, c2]) t e) = true :=
  iteTree_complete hd hd' hdF fun ρ _ h _ => by
    simp only [pickV, av, avAnd] at h ⊢
    cases hc : av ρ c with
    | none => simp [hc] at h
    | some bc =>
      cases bc
      · simpa [hc] using h
      · cases hc2 : av ρ c2 with
        | none => simp [hc, hc2] at h
        | some bc2 => cases bc2 <;> simpa [hc, hc2] using h

theorem logic_of_letIte {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : LetIte.letIte Fs t t' = true) : rootCheck cs ss "logic" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨LetIte.letIte, fun _ hA h => LetIte.letIte_refines hA h⟩)
    (by simp [table]) h)

theorem letIte_accepts (Fs : List Fact) (x : Id) (c a b a2 b2 : Expr)
    (hx : occurs_free x c = false) :
    LetIte.letIte Fs (.Let x (.IfExpr c a b) (.IfExpr c a2 b2))
      (.IfExpr c (.Let x a a2) (.Let x b b2)) = true := by
  simp [LetIte.letIte, hx, exprEq_self]

theorem letIte_rootCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (x : Id) (c a b a2 b2 : Expr) (hx : occurs_free x c = false) :
    rootCheck cs ss "logic" Fs (.Let x (.IfExpr c a b) (.IfExpr c a2 b2))
      (.IfExpr c (.Let x a a2) (.Let x b b2)) = true :=
  AcceptsLets.logic_let_ite cs ss Fs hx

/-! ## `NotLet`: `NotLet.notLet` and `NotLet.notLetCheck` -/

theorem logic_of_notLetCheck {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : NotLet.notLetCheck Fs t t' = true) :
    rootCheck cs ss "logic" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨NotLet.notLetCheck, fun _ _ h => NotLet.notLetCheck_refines h⟩)
    (by simp [table]) h)

theorem notLet_base (n : Nat) (x : Id) (v b b' : Expr)
    (h : logicCheck [] (.Not b) b' = true) :
    NotLet.notLet (n + 1) (.Not (.Let x v b)) (.Let x v b') = true := by
  simp [NotLet.notLet, exprEq_self, h]

theorem notLet_step (n : Nat) (x : Id) (v b b' : Expr)
    (h : NotLet.notLet n (.Not b) b' = true) :
    NotLet.notLet (n + 1) (.Not (.Let x v b)) (.Let x v b') = true := by
  simp [NotLet.notLet, exprEq_self, h]

theorem notLet_not_let (Fs : List Fact) (x : Id) (v b : Expr) (hd : depth b < 999) :
    NotLet.notLetCheck Fs (.Not (.Let x v b)) (.Let x v (.Not b)) = true := by
  apply notLet_base
  exact logicCheck_complete rfl (by simp only [depth]; omega) (by simp only [depth]; omega)
    (by simp) (fun _ _ h _ => h)

theorem notLet_nested_two (Fs : List Fact) (x y : Id) (v1 v2 b : Expr) (hd : depth b < 999) :
    NotLet.notLetCheck Fs (.Not (.Let x v1 (.Let y v2 b))) (.Let x v1 (.Let y v2 (.Not b))) =
      true :=
  notLet_step 99 x v1 _ _ (notLet_base 98 y v2 b (.Not b)
    (logicCheck_complete rfl (by simp only [depth]; omega) (by simp only [depth]; omega)
      (by simp) (fun _ _ h _ => h)))

theorem notLet_double_neg_let (Fs : List Fact) (x : Id) (v b : Expr) (hd : depth b < 998) :
    NotLet.notLetCheck Fs (.Not (.Let x v (.Not b))) (.Let x v b) = true := by
  apply notLet_base
  exact logicCheck_complete rfl (by simp only [depth]; omega) (by omega)
    (by simp) (fun ρ r hr _ => by simpa [av, not_not_opt] using hr)

/-- Wraps a body `b` in a list of let bindings `[(x₁, v₁), ..., (xₙ, vₙ)]`. -/
def wrapLets : List (Id × Expr) → Expr → Expr
  | [], b => b
  | (x, v) :: bs, b => .Let x v (wrapLets bs b)

theorem notLet_chain : ∀ (bs : List (Id × Expr)) (n : Nat) (b b' : Expr),
    bs ≠ [] → bs.length ≤ n → logicCheck [] (.Not b) b' = true →
    NotLet.notLet n (.Not (wrapLets bs b)) (wrapLets bs b') = true
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [(x, v)], n + 1, b, b', _, _, hl => notLet_base n x v b b' hl
  | (x, v) :: (y, w) :: bs, n + 1, b, b', _, hlen, hl =>
    notLet_step n x v _ _ (notLet_chain ((y, w) :: bs) n b b' (List.cons_ne_nil _ _)
      (by simp at hlen ⊢; omega) hl)
  | _ :: _, 0, _, _, _, hlen, _ => by simp at hlen

theorem notLet_chain_rootCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (bs : List (Id × Expr)) (b b' : Expr) (hne : bs ≠ []) (hlen : bs.length ≤ 100)
    (hl : logicCheck [] (.Not b) b' = true) :
    rootCheck cs ss "logic" Fs (.Not (wrapLets bs b)) (wrapLets bs b') = true :=
  logic_of_notLetCheck (notLet_chain bs 100 b b' hne hlen hl)

/-! ## `Assoc`: `addR`, `mulR`, `sumNorm`, `inlineLets`, and `sameSums` -/

theorem logic_of_sameSums {cs : List Constructor} {ss : List ADTSort} {Fs : List Fact}
    {t t' : Expr} (h : Assoc.sameSums Fs t t' = true) : rootCheck cs ss "logic" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Assoc.sameSums, fun _ _ h => Assoc.sameSums_refines h⟩)
    (by simp [table]) h)

theorem addR_append (a b c : Expr) :
    Assoc.addR (Assoc.addR a b) c = Assoc.addR a (Assoc.addR b c) := by
  cases a with
  | Plus a1 a2 =>
    rw [show Assoc.addR (.Plus a1 a2) b = Assoc.addR a1 (Assoc.addR a2 b) from rfl,
      addR_append a1 (Assoc.addR a2 b) c, addR_append a2 b c]
    rfl
  | _ => rfl
termination_by sizeOf a

theorem mulR_append (a b c : Expr) :
    Assoc.mulR (Assoc.mulR a b) c = Assoc.mulR a (Assoc.mulR b c) := by
  cases a with
  | Times a1 a2 =>
    rw [show Assoc.mulR (.Times a1 a2) b = Assoc.mulR a1 (Assoc.mulR a2 b) from rfl,
      mulR_append a1 (Assoc.mulR a2 b) c, mulR_append a2 b c]
    rfl
  | _ => rfl
termination_by sizeOf a

theorem sameSums_of_sumNorm (Fs : List Fact) {t t' : Expr}
    (h : Assoc.sumNorm 1000 (unlet 100 t) = Assoc.sumNorm 1000 t' ∨
      Assoc.sumNorm 1000 (Assoc.inlineLets 1000 t) = Assoc.sumNorm 1000 t') :
    Assoc.sameSums Fs t t' = true := by
  rcases h with h | h <;> simp [Assoc.sameSums, h, exprEq_self]

theorem sameSums_refl (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t : Expr)
    (hu : unlet 100 t = t) : rootCheck cs ss "logic" Fs t t = true :=
  logic_of_sameSums (sameSums_of_sumNorm Fs (.inl (by rw [hu])))

theorem sameSums_unlet (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t : Expr) :
    rootCheck cs ss "logic" Fs t (unlet 100 t) = true :=
  logic_of_sameSums (by simp [Assoc.sameSums, exprEq_self])

theorem sameSums_inlineLets (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t : Expr) :
    rootCheck cs ss "logic" Fs t (Assoc.inlineLets 1000 t) = true :=
  logic_of_sameSums (by simp [Assoc.sameSums, exprEq_self])

theorem sameSums_add_assoc_norm (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b c : Expr} (ha : Assoc.sumNorm 998 a = Assoc.sumNorm 999 a)
    (hb : Assoc.sumNorm 998 b = Assoc.sumNorm 999 b)
    (hc : Assoc.sumNorm 998 c = Assoc.sumNorm 999 c)
    (hu : unlet 100 (.Plus (.Plus a b) c) = .Plus (.Plus a b) c) :
    rootCheck cs ss "logic" Fs (.Plus (.Plus a b) c) (.Plus a (.Plus b c)) = true := by
  apply logic_of_sameSums
  apply sameSums_of_sumNorm Fs
  left
  rw [hu]
  change Assoc.addR (Assoc.addR (Assoc.sumNorm 998 a) (Assoc.sumNorm 998 b)) (Assoc.sumNorm 999 c) =
    Assoc.addR (Assoc.sumNorm 999 a) (Assoc.addR (Assoc.sumNorm 998 b) (Assoc.sumNorm 998 c))
  rw [ha, hb, ← hc, addR_append]

theorem sameSums_mul_assoc_norm (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {a b c : Expr} (ha : Assoc.sumNorm 998 a = Assoc.sumNorm 999 a)
    (hb : Assoc.sumNorm 998 b = Assoc.sumNorm 999 b)
    (hc : Assoc.sumNorm 998 c = Assoc.sumNorm 999 c)
    (hu : unlet 100 (.Times (.Times a b) c) = .Times (.Times a b) c) :
    rootCheck cs ss "logic" Fs (.Times (.Times a b) c) (.Times a (.Times b c)) = true := by
  apply logic_of_sameSums
  apply sameSums_of_sumNorm Fs
  left
  rw [hu]
  change Assoc.mulR (Assoc.mulR (Assoc.sumNorm 998 a) (Assoc.sumNorm 998 b)) (Assoc.sumNorm 999 c) =
    Assoc.mulR (Assoc.sumNorm 999 a) (Assoc.mulR (Assoc.sumNorm 998 b) (Assoc.sumNorm 998 c))
  rw [ha, hb, ← hc, mulR_append]

end Inox.Steps.AcceptsArith
