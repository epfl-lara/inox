/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Accepts
import all Inox.Semantics

@[expose] public section

/-!
# Converse acceptance for `bind`, `expand`, and `Poly.polyCheck`

Complements `Steps/Accepts.lean` (`bind_accepts`, `expand_accepts` via `rootCheck`) with:

- Direct `stepCheck "bind"` characterization (`stepCheck_bind`, `stepCheck_bind_accepts`,
  `stepCheck_bind_iff`), transitivity and operand helpers for `Data.evaluatedS` (applications,
  tuples, ADTs, selections, constructor tests), and direct `stepCheck "bind"` theorems for each.
- Direct `stepCheck "expand"` characterization (`stepCheck_expand`, `stepCheck_expand_accepts`,
  `chainTo_iff`, `stepCheck_expand_iff`), `Chain.trans`, and 1-step / 2-step / 3-step helpers.
- `Poly.polyCheck` converse acceptance through `stepCheck "arith"` and `rootCheck "arith"`,
  including commutativity, associativity, distributivity, negation, subtraction, doubling, and
  additive/multiplicative identity laws for integer-shaped polynomial atoms.
-/

namespace Inox.Steps.AcceptsData

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Accepts

/-! ## `bind` (`Data.bindFree`) via `stepCheck` -/

theorem stepCheck_bind (Fs : List Fact) (t t' : Expr) :
    stepCheck "bind" Fs t t' = Data.bindFree Fs t t' := by
  simp [stepCheck, table, List.lookup]

theorem stepCheck_bind_accepts (Fs : List Fact) {t a : Expr} {x : Id}
    (hev : Data.evaluatedS a 1000 t = true) (hx : occurs_free x t = false) :
    stepCheck "bind" Fs t (.Let x a t) = true := by
  rw [stepCheck_bind]
  exact bindFree_accepts hev hx

theorem stepCheck_bind_iff (Fs : List Fact) (t t' : Expr) :
    stepCheck "bind" Fs t t' = true ↔
      ∃ x a, t' = .Let x a t ∧ Data.evaluatedS a 1000 t = true ∧ occurs_free x t = false := by
  rw [stepCheck_bind]
  constructor
  · intro h
    unfold Data.bindFree at h
    split at h
    · next x a b =>
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨⟨hb, hev⟩, hx⟩ := h
      exact ⟨x, a, by rw [exprEq_eq _ _ _ hb], hev, hx⟩
    · cases h
  · rintro ⟨x, a, rfl, hev, hx⟩
    exact bindFree_accepts hev hx

theorem evaluatedS_mono {a : Expr} : ∀ {n m : Nat} {e : Expr}, n ≤ m →
    Data.evaluatedS a n e = true → Data.evaluatedS a m e = true
  | 0, _, _, _, h => by simp [Data.evaluatedS] at h
  | n + 1, m + 1, e, hnm, h => by
    simp only [Data.evaluatedS, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨k, hk, hka⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, evaluatedS_mono (by omega) hka⟩

theorem evaluatedS_trans {a b : Expr} : ∀ {n m : Nat} {e : Expr},
    Data.evaluatedS b n e = true → Data.evaluatedS a m b = true →
    Data.evaluatedS a (n + m) e = true
  | 0, _, _, hb, _ => by simp [Data.evaluatedS] at hb
  | n + 1, m, e, hb, ha => by
    simp only [Data.evaluatedS, Bool.or_eq_true, List.any_eq_true] at hb
    rcases hb with hbe | ⟨k, hk, hkb⟩
    · rw [← exprEq_eq _ _ _ hbe]
      exact evaluatedS_mono (by omega) ha
    · have ih := evaluatedS_trans hkb ha
      rw [show n + 1 + m = (n + m) + 1 by omega]
      exact evaluatedS_kid hk ih

theorem evaluatedS_app_fn (f : Expr) (es : List Expr) :
    Data.evaluatedS f 1000 (.Application f es) = true :=
  evaluatedS_kid (n := 999) (k := f) (by simp [Data.strictArgs]) (evaluatedS_self f 998)

theorem evaluatedS_app_arg {a : Expr} (f : Expr) {es : List Expr} (ha : a ∈ es) :
    Data.evaluatedS a 1000 (.Application f es) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, ha]) (evaluatedS_self a 998)

theorem evaluatedS_tuple_elem {a : Expr} {es : List Expr} (ha : a ∈ es) :
    Data.evaluatedS a 1000 (.Tuple es) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, ha]) (evaluatedS_self a 998)

theorem evaluatedS_adt_elem {a : Expr} (c : Id) (tps : List Ty) {es : List Expr} (ha : a ∈ es) :
    Data.evaluatedS a 1000 (.ADT c tps es) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, strictKids, ha])
    (evaluatedS_self a 998)

theorem evaluatedS_tuple_select (a : Expr) (i : Int) :
    Data.evaluatedS a 1000 (.TupleSelect a i) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs]) (evaluatedS_self a 998)

theorem evaluatedS_adt_select (a : Expr) (f : Id) :
    Data.evaluatedS a 1000 (.ADTSelector a f) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, strictKids])
    (evaluatedS_self a 998)

theorem bind_select_adt (Fs : List Fact) {a : Expr} {c sel x : Id} {tps : List Ty}
    {es : List Expr} (ha : a ∈ es)
    (hx : occurs_free x (.ADTSelector (.ADT c tps es) sel) = false) :
    stepCheck "bind" Fs (.ADTSelector (.ADT c tps es) sel)
      (.Let x a (.ADTSelector (.ADT c tps es) sel)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_select_adt ha) hx

theorem bind_select_tuple (Fs : List Fact) {a : Expr} {i : Int} {x : Id} {es : List Expr}
    (ha : a ∈ es) (hx : occurs_free x (.TupleSelect (.Tuple es) i) = false) :
    stepCheck "bind" Fs (.TupleSelect (.Tuple es) i)
      (.Let x a (.TupleSelect (.Tuple es) i)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_select_tuple ha) hx

theorem bind_tester (Fs : List Fact) (a : Expr) (c x : Id)
    (hx : occurs_free x (.IsConstructor a c) = false) :
    stepCheck "bind" Fs (.IsConstructor a c) (.Let x a (.IsConstructor a c)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_tester a c) hx

theorem bind_app_fn (Fs : List Fact) (f : Expr) (es : List Expr) (x : Id)
    (hx : occurs_free x (.Application f es) = false) :
    stepCheck "bind" Fs (.Application f es) (.Let x f (.Application f es)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_app_fn f es) hx

theorem bind_app_arg (Fs : List Fact) (f : Expr) {a : Expr} {es : List Expr} (x : Id)
    (ha : a ∈ es) (hx : occurs_free x (.Application f es) = false) :
    stepCheck "bind" Fs (.Application f es) (.Let x a (.Application f es)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_app_arg f ha) hx

theorem bind_tuple_elem (Fs : List Fact) {a : Expr} {es : List Expr} (x : Id)
    (ha : a ∈ es) (hx : occurs_free x (.Tuple es) = false) :
    stepCheck "bind" Fs (.Tuple es) (.Let x a (.Tuple es)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_tuple_elem ha) hx

theorem bind_adt_elem (Fs : List Fact) (c : Id) (tps : List Ty) {a : Expr} {es : List Expr}
    (x : Id) (ha : a ∈ es) (hx : occurs_free x (.ADT c tps es) = false) :
    stepCheck "bind" Fs (.ADT c tps es) (.Let x a (.ADT c tps es)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_adt_elem c tps ha) hx

/-! ## `expand` (`Data.expandChain`) via `stepCheck` -/

theorem stepCheck_expand (Fs : List Fact) (t t' : Expr) :
    stepCheck "expand" Fs t t' = Data.expandChain Fs t t' := by
  simp [stepCheck, table, List.lookup]

theorem chain_trans {Fs : List Fact} : ∀ {n m : Nat} {x y : Id} {v : Expr},
    Chain Fs n x (.Variable y) → Chain Fs m y v → Chain Fs (n + m) x v
  | _, m, _, _, _, .last hb, h2 => by
    rw [show 1 + m = m + 1 by omega]
    exact .var hb h2
  | n + 1, m, _, _, _, .var hb h1, h2 => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    exact .var hb (chain_trans h1 h2)

theorem chainTo_iff {Fs : List Fact} : ∀ {n : Nat} {x : Id} {v : Expr},
    Data.chainTo Fs n x v = true ↔ ∃ m, m ≤ n ∧ Chain Fs m x v
  | 0, x, v => by
    constructor
    · intro h; simp [Data.chainTo] at h
    · rintro ⟨m, hm, hc⟩
      have : m = 0 := Nat.le_zero.mp hm
      subst this; cases hc
  | n + 1, x, v => by
    constructor
    · intro h
      simp only [Data.chainTo, List.any_eq_true] at h
      obtain ⟨f, hf, hm⟩ := h
      cases f with
      | binds y w =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hm
        obtain ⟨rfl, hm⟩ := hm
        rcases hm with he | hm
        · rw [← exprEq_eq _ _ _ he]
          exact ⟨1, by omega, .last hf⟩
        · split at hm
          · next z =>
            obtain ⟨m, hmn, hc⟩ := chainTo_iff.mp hm
            exact ⟨m + 1, by omega, .var hf hc⟩
          · cases hm
      | _ => simp at hm
    · rintro ⟨m, hm, hc⟩
      exact chainTo_mono hm hc.chainTo

theorem stepCheck_expand_accepts (Fs : List Fact) {n : Nat} {x : Id} {v : Expr}
    (hc : Chain Fs n x v) (hn : n ≤ 100) :
    stepCheck "expand" Fs (.Variable x) v = true := by
  rw [stepCheck_expand]
  exact chainTo_mono hn hc.chainTo

theorem stepCheck_expand_one (Fs : List Fact) {x : Id} {v : Expr} (hb : .binds x v ∈ Fs) :
    stepCheck "expand" Fs (.Variable x) v = true :=
  stepCheck_expand_accepts Fs (.last hb) (by omega)

theorem stepCheck_expand_two (Fs : List Fact) {x y : Id} {v : Expr}
    (h1 : .binds x (.Variable y) ∈ Fs) (h2 : .binds y v ∈ Fs) :
    stepCheck "expand" Fs (.Variable x) v = true :=
  stepCheck_expand_accepts Fs (.var h1 (.last h2)) (by omega)

theorem stepCheck_expand_three (Fs : List Fact) {x y z : Id} {v : Expr}
    (h1 : .binds x (.Variable y) ∈ Fs) (h2 : .binds y (.Variable z) ∈ Fs)
    (h3 : .binds z v ∈ Fs) :
    stepCheck "expand" Fs (.Variable x) v = true :=
  stepCheck_expand_accepts Fs (.var h1 (.var h2 (.last h3))) (by omega)

theorem stepCheck_expand_iff (Fs : List Fact) (t t' : Expr) :
    stepCheck "expand" Fs t t' = true ↔
      ∃ x m, t = .Variable x ∧ m ≤ 100 ∧ Chain Fs m x t' := by
  rw [stepCheck_expand]
  constructor
  · intro h
    unfold Data.expandChain at h
    split at h
    · next x =>
      obtain ⟨m, hm, hc⟩ := chainTo_iff.mp h
      exact ⟨x, m, rfl, hm, hc⟩
    · cases h
  · rintro ⟨x, m, rfl, hm, hc⟩
    exact chainTo_mono hm hc.chainTo

/-! ## `Poly.polyCheck` (`arith` table entry) via `stepCheck` and `rootCheck` -/

theorem stepCheck_arith_of_polyCheck {Fs : List Fact} {t t' : Expr}
    (h : Poly.polyCheck Fs t t' = true) : stepCheck "arith" Fs t t' = true :=
  stepCheck_of (c := ⟨Poly.polyCheck, fun _ _ h => Poly.polyCheck_refines h⟩)
    (by simp [table, List.lookup]) h

theorem rootCheck_arith_of_polyCheck {cs : List Constructor} {ss : List ADTSort}
    {Fs : List Fact} {t t' : Expr} (h : Poly.polyCheck Fs t t' = true) :
    rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_arith_of_polyCheck h)

/-- An expression treated as an atomic variable by `Poly.atoms` and `Poly.polyOf`. -/
def IsPolyAtom : Expr → Prop
  | .IntegerLiteral _ | .Plus _ _ | .Minus _ _ | .Times _ _ | .UMinus _ => False
  | _ => True

private theorem atoms_of_atom {a : Expr} (ha : IsPolyAtom a) : Poly.atoms a = [a] := by
  unfold Poly.atoms
  split <;> first | rfl | simp [IsPolyAtom] at ha

private theorem polyOf_of_atom (as : List Expr) {a : Expr} (ha : IsPolyAtom a) :
    Poly.polyOf as a = [([as.findIdx fun x => exprEq 1000 x a], 1)] := by
  unfold Poly.polyOf
  split <;> first | rfl | simp [IsPolyAtom] at ha

private theorem monos_of_atom {a : Expr} (ha : IsPolyAtom a) : Poly.monos a = 1 := by
  unfold Poly.monos
  split <;> first | rfl | simp [IsPolyAtom] at ha

private theorem intPart_of_atom {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    Poly.intPart Fs a = Arith.intShaped Fs a := by
  unfold Poly.intPart
  split <;> first | rfl | simp [IsPolyAtom] at ha

private theorem mergeSort_nat_pairwise (xs : List Nat) :
    (xs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs
  simpa using this

private theorem mergeSort_nat_eq_of_perm {xs ys : List Nat} (h : xs.Perm ys) :
    xs.mergeSort (· ≤ ·) = ys.mergeSort (· ≤ ·) :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (mergeSort_nat_pairwise xs) (mergeSort_nat_pairwise ys)
    (((List.mergeSort_perm xs _).trans h).trans (List.mergeSort_perm ys _).symm)

private theorem isZero_pair (m : List Nat) (c : Int) :
    Poly.isZero [(m, c), (m, -c)] = true := by
  simp [Poly.isZero, Poly.addMono]

private theorem isZero_two (m n : List Nat) (c d : Int) :
    Poly.isZero [(m, c), (n, d), (m, -c), (n, -d)] = true := by
  by_cases h : m = n
  · subst h
    simp only [Poly.isZero, Poly.addMono, List.foldr_cons, List.foldr_nil, beq_self_eq_true,
      ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
    omega
  · simp [Poly.isZero, Poly.addMono, h]

private theorem isZero_two_swap (m n : List Nat) (c d : Int) :
    Poly.isZero [(m, c), (n, d), (n, -d), (m, -c)] = true := by
  by_cases h : m = n
  · subst h
    simp only [Poly.isZero, Poly.addMono, List.foldr_cons, List.foldr_nil, beq_self_eq_true,
      ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
    omega
  · simp [Poly.isZero, Poly.addMono, Ne.symm h]

private theorem isZero_three (m n p : List Nat) :
    Poly.isZero [(m, 1), (n, 1), (p, 1), (m, -1), (n, -1), (p, -1)] = true := by
  by_cases h1 : m = n
  · subst h1
    by_cases h2 : m = p
    · subst h2; simp [Poly.isZero, Poly.addMono]
    · simp [Poly.isZero, Poly.addMono, h2]
  · by_cases h2 : m = p
    · subst h2; simp [Poly.isZero, Poly.addMono, Ne.symm h1]
    · by_cases h3 : n = p
      · subst h3; simp [Poly.isZero, Poly.addMono, h1]
      · simp [Poly.isZero, Poly.addMono, h1, h2, h3]

/-- Helper for `Poly.polyCheck` on concrete 1-, 2-, and 3-atom identities. -/
private theorem poly_step {Fs : List Fact} {t t' : Expr} (h : Poly.polyCheck Fs t t' = true) :
    stepCheck "arith" Fs t t' = true :=
  stepCheck_arith_of_polyCheck h

theorem poly_plus_comm {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Plus a b) (.Plus b a) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.scale, List.map_cons, List.map_nil, mul_one]
  exact isZero_two_swap _ _ 1 1

theorem poly_times_comm {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times a b) (.Times b a) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.append_nil, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.mul, Poly.scale, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    mul_one]
  rw [mergeSort_nat_eq_of_perm (List.Perm.swap _ _ [])]
  exact isZero_pair _ 1

theorem poly_plus_assoc_l {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Plus (.Plus a b) c) (.Plus a (.Plus b c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.scale, List.map_cons, List.map_nil, mul_one]
  exact isZero_three _ _ _

theorem poly_plus_assoc_r {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Plus a (.Plus b c)) (.Plus (.Plus a b) c) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.scale, List.map_cons, List.map_nil, mul_one]
  exact isZero_three _ _ _

theorem poly_times_assoc_l {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times (.Times a b) c) (.Times a (.Times b c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.append_nil, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.mul, Poly.scale, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    mul_one]
  have hp : ∀ i j k : Nat,
      (([i, j].mergeSort (· ≤ ·) ++ [k]).mergeSort (· ≤ ·)) =
        ((i :: [j, k].mergeSort (· ≤ ·)).mergeSort (· ≤ ·)) := fun i j k =>
    mergeSort_nat_eq_of_perm
      (((List.mergeSort_perm [i, j] _).append_right [k]).trans
        (List.Perm.cons i (List.mergeSort_perm [j, k] _)).symm)
  rw [hp]
  exact isZero_pair _ 1

theorem poly_times_assoc_r {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times a (.Times b c)) (.Times (.Times a b) c) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.append_nil, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.mul, Poly.scale, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    mul_one]
  have hp : ∀ i j k : Nat,
      ((i :: [j, k].mergeSort (· ≤ ·)).mergeSort (· ≤ ·)) =
        (([i, j].mergeSort (· ≤ ·) ++ [k]).mergeSort (· ≤ ·)) := fun i j k =>
    mergeSort_nat_eq_of_perm
      ((List.Perm.cons i (List.mergeSort_perm [j, k] _)).trans
        ((List.mergeSort_perm [i, j] _).append_right [k]).symm)
  rw [hp]
  exact isZero_pair _ 1

theorem poly_distrib_left {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times a (.Plus b c)) (.Plus (.Times a b) (.Times a c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.append_nil, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.mul, Poly.scale, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    mul_one]
  exact isZero_two _ _ 1 1

theorem poly_distrib_right {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times (.Plus a b) c) (.Plus (.Times a c) (.Times b c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.append_nil, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.mul, Poly.scale, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    mul_one]
  exact isZero_two _ _ 1 1

theorem poly_distrib_sub_left {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times a (.Minus b c)) (.Minus (.Times a b) (.Times a c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.append_nil, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.mul, Poly.scale, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    mul_one, Int.mul_neg, neg_neg]
  exact isZero_two _ _ 1 (-1)

theorem poly_distrib_sub_right {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times (.Minus a b) c) (.Minus (.Times a c) (.Times b c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.append_nil, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.mul, Poly.scale, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    mul_one, Int.mul_neg, neg_neg]
  exact isZero_two _ _ 1 (-1)

theorem poly_neg_plus {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.UMinus (.Plus a b)) (.Plus (.UMinus a) (.UMinus b)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.scale, List.map_cons, List.map_nil, mul_one, Int.mul_neg, neg_neg]
  exact isZero_two _ _ (-1) (-1)

theorem poly_neg_minus {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.UMinus (.Minus a b)) (.Minus b a) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.scale, List.map_cons, List.map_nil, mul_one, Int.mul_neg, neg_neg]
  exact isZero_two_swap _ _ (-1) 1

theorem poly_sub_eq_plus_neg {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Minus a b) (.Plus a (.UMinus b)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and,
    Poly.scale, List.map_cons, List.map_nil, mul_one, Int.mul_neg, neg_neg]
  exact isZero_two _ _ 1 (-1)

theorem poly_double_add {Fs : List Fact} {a : Expr}
    (ha : IsPolyAtom a) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Plus a a) (.Times (.IntegerLiteral 2) a) = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, intPart_of_atom ha, polyOf_of_atom _ ha,
    hi, exprEq_self, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_plus_zero_r {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Plus a (.IntegerLiteral 0)) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, exprEq_self, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_plus_zero_l {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Plus (.IntegerLiteral 0) a) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, exprEq_self, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_times_one_r {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Times a (.IntegerLiteral 1)) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, exprEq_self, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_times_one_l {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Times (.IntegerLiteral 1) a) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, exprEq_self, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_times_zero_r {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Times a (.IntegerLiteral 0)) (.IntegerLiteral 0) = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_times_zero_l {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Times (.IntegerLiteral 0) a) (.IntegerLiteral 0) = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_minus_self {Fs : List Fact} {a : Expr}
    (ha : IsPolyAtom a) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Minus a a) (.IntegerLiteral 0) = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, intPart_of_atom ha, polyOf_of_atom _ ha,
    hi, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_uminus_uminus {Fs : List Fact} {a : Expr}
    (ha : IsPolyAtom a) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.UMinus (.UMinus a)) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, intPart_of_atom ha, polyOf_of_atom _ ha,
    hi, exprEq_self, Poly.scale, Poly.isZero, Poly.addMono]

/-! ## General `Poly.polyCheck` converse for arbitrary compound expressions -/

/-- Sum of coefficients of monomial `m` in polynomial `p`. -/
def coeffOf (m : List Nat) : Poly.Sum → Int
  | [] => 0
  | n :: p => (if n.1 == m then n.2 else 0) + coeffOf m p

private theorem coeffOf_addMono (m : List Nat) (n : List Nat × Int) : ∀ p : Poly.Sum,
    coeffOf m (Poly.addMono n p) = (if n.1 == m then n.2 else 0) + coeffOf m p
  | [] => by simp [Poly.addMono, coeffOf]
  | k :: p => by
    simp only [Poly.addMono]
    split
    · next h =>
      have hk : k.1 = n.1 := (beq_iff_eq.mp h).symm
      simp only [coeffOf, hk]
      by_cases hm : n.1 = m
      · subst hm; simp [Int.add_assoc]
      · simp [hm]
    · simp only [coeffOf, coeffOf_addMono m n p]
      exact Int.add_left_comm _ _ _

private theorem coeffOf_foldr_addMono (m : List Nat) : ∀ p : Poly.Sum,
    coeffOf m (p.foldr Poly.addMono []) = coeffOf m p
  | [] => rfl
  | n :: p => by
    rw [List.foldr_cons, coeffOf_addMono, coeffOf_foldr_addMono m p, coeffOf]

private theorem mem_addMono_fst {n : List Nat × Int} {m : List Nat} : ∀ {p : Poly.Sum},
    m ∈ (Poly.addMono n p).map Prod.fst → m = n.1 ∨ m ∈ p.map Prod.fst
  | [], h => by simp [Poly.addMono] at h; exact Or.inl h
  | k :: p, h => by
    simp only [Poly.addMono] at h
    split at h
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      exact Or.inr h
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inr (Or.inl rfl)
      · rcases mem_addMono_fst h with rfl | hp
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hp)

private theorem addMono_keys_nodup (n : List Nat × Int) : ∀ {p : Poly.Sum},
    (p.map Prod.fst).Nodup → ((Poly.addMono n p).map Prod.fst).Nodup
  | [], _ => by simp [Poly.addMono]
  | k :: p, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [Poly.addMono]
    split
    · simp only [List.map_cons, List.nodup_cons]; exact h
    · next hne =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hk => ?_, addMono_keys_nodup n h.2⟩
      rcases mem_addMono_fst hk with heq | hp
      · exact hne (beq_iff_eq.mpr heq.symm)
      · exact h.1 hp

private theorem foldr_addMono_keys_nodup : ∀ p : Poly.Sum,
    ((p.foldr Poly.addMono []).map Prod.fst).Nodup
  | [] => by simp
  | n :: p => by
    rw [List.foldr_cons]
    exact addMono_keys_nodup n (foldr_addMono_keys_nodup p)

private theorem coeffOf_eq_zero_of_not_mem {m : List Nat} : ∀ {q : Poly.Sum},
    m ∉ q.map Prod.fst → coeffOf m q = 0
  | [], _ => rfl
  | n :: q, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : n.1 ≠ m := Ne.symm h.1
    simp only [coeffOf, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact coeffOf_eq_zero_of_not_mem h.2

private theorem all_zero_of_nodup_coeffOf : ∀ {q : Poly.Sum},
    (q.map Prod.fst).Nodup → (∀ m, coeffOf m q = 0) → q.all (·.2 == 0) = true
  | [], _, _ => rfl
  | n :: q, hnd, hz => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnotmem : coeffOf n.1 q = 0 := coeffOf_eq_zero_of_not_mem hnd.1
    have hn0 : n.2 = 0 := by
      have := hz n.1
      simp only [coeffOf, beq_self_eq_true, ↓reduceIte, hnotmem, Int.add_zero] at this
      exact this
    have hq0 : ∀ m, coeffOf m q = 0 := fun m => by
      by_cases hm : m = n.1
      · rw [hm]; exact hnotmem
      · have := hz m
        simp only [coeffOf, beq_eq_false_iff_ne.mpr (Ne.symm hm), Bool.false_eq_true, ↓reduceIte,
          Int.zero_add] at this
        exact this
    simp only [List.all_cons, hn0, beq_self_eq_true, Bool.true_and]
    exact all_zero_of_nodup_coeffOf hnd.2 hq0

theorem isZero_iff_coeffOf (p : Poly.Sum) :
    Poly.isZero p = true ↔ ∀ m, coeffOf m p = 0 := by
  constructor
  · intro h m
    rw [← coeffOf_foldr_addMono m p]
    unfold Poly.isZero at h
    generalize p.foldr Poly.addMono [] = q at h
    induction q with
    | nil => rfl
    | cons n q ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp only [coeffOf, h.1, ite_self, Int.zero_add]
      exact ih h.2
  · intro hz
    unfold Poly.isZero
    exact all_zero_of_nodup_coeffOf (foldr_addMono_keys_nodup p) fun m => by
      rw [coeffOf_foldr_addMono]; exact hz m

theorem coeffOf_append (m : List Nat) (p q : Poly.Sum) :
    coeffOf m (p ++ q) = coeffOf m p + coeffOf m q := by
  induction p with
  | nil => simp [coeffOf]
  | cons n p ih => simp only [List.cons_append, coeffOf, ih, Int.add_assoc]

theorem coeffOf_scale (m : List Nat) (c : Int) : ∀ p : Poly.Sum,
    coeffOf m (Poly.scale c p) = c * coeffOf m p
  | [] => by simp [Poly.scale, coeffOf]
  | n :: p => by
    have ih := coeffOf_scale m c p
    simp only [Poly.scale, List.map_cons, coeffOf, Int.mul_add] at ih ⊢
    rw [ih]; split <;> simp

/-- Equality of formal polynomials modulo collecting like monomials. -/
def PolyEq (p q : Poly.Sum) : Prop := ∀ m, coeffOf m p = coeffOf m q

theorem isZero_sub_iff (p q : Poly.Sum) :
    Poly.isZero (p ++ Poly.scale (-1) q) = true ↔ PolyEq p q := by
  rw [isZero_iff_coeffOf]
  constructor <;> intro h m
  · have hm := h m
    rw [coeffOf_append, coeffOf_scale] at hm
    omega
  · rw [coeffOf_append, coeffOf_scale, h m]
    omega

theorem polyEq_refl (p : Poly.Sum) : PolyEq p p := fun _ => rfl
theorem polyEq_symm {p q : Poly.Sum} (h : PolyEq p q) : PolyEq q p := fun m => (h m).symm
theorem polyEq_trans {p q r : Poly.Sum} (h1 : PolyEq p q) (h2 : PolyEq q r) : PolyEq p r :=
  fun m => (h1 m).trans (h2 m)

theorem polyEq_append_comm (p q : Poly.Sum) : PolyEq (p ++ q) (q ++ p) := fun m => by
  rw [coeffOf_append, coeffOf_append]; exact Int.add_comm _ _

theorem polyEq_append_assoc (p q r : Poly.Sum) : PolyEq ((p ++ q) ++ r) (p ++ (q ++ r)) :=
  fun m => by simp only [coeffOf_append, Int.add_assoc]

theorem polyEq_append_congr {p1 p2 q1 q2 : Poly.Sum}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) : PolyEq (p1 ++ q1) (p2 ++ q2) := fun m => by
  rw [coeffOf_append, coeffOf_append, hp m, hq m]

theorem polyEq_scale_congr (c : Int) {p q : Poly.Sum} (h : PolyEq p q) :
    PolyEq (Poly.scale c p) (Poly.scale c q) := fun m => by
  rw [coeffOf_scale, coeffOf_scale, h m]

theorem polyEq_scale_append (c : Int) (p q : Poly.Sum) :
    PolyEq (Poly.scale c (p ++ q)) (Poly.scale c p ++ Poly.scale c q) := by
  simp only [Poly.scale, List.map_append]
  exact polyEq_refl _

theorem polyEq_scale_neg_neg (p : Poly.Sum) :
    PolyEq (Poly.scale (-1) (Poly.scale (-1) p)) p := fun m => by
  rw [coeffOf_scale, coeffOf_scale]; omega

theorem polyEq_sub_self (p : Poly.Sum) :
    PolyEq (p ++ Poly.scale (-1) p) [([], 0)] := fun m => by
  rw [coeffOf_append, coeffOf_scale]; simp [coeffOf]

theorem polyEq_append_zero_r (p : Poly.Sum) : PolyEq (p ++ [([], 0)]) p := fun m => by
  rw [coeffOf_append]; simp [coeffOf]

theorem polyEq_append_zero_l (p : Poly.Sum) : PolyEq ([([], 0)] ++ p) p := fun m => by
  rw [coeffOf_append]; simp [coeffOf]

theorem polyEq_mul_append_l (p q r : Poly.Sum) :
    PolyEq (Poly.mul (p ++ q) r) (Poly.mul p r ++ Poly.mul q r) := by
  simp only [Poly.mul, List.flatMap_append]
  exact polyEq_refl _

theorem polyEq_mul_append_r (p q r : Poly.Sum) :
    PolyEq (Poly.mul p (q ++ r)) (Poly.mul p q ++ Poly.mul p r) := by
  induction p with
  | nil => exact polyEq_refl _
  | cons m p ih =>
    intro k
    have hk := ih k
    simp only [Poly.mul, List.flatMap_cons, List.map_append, coeffOf_append] at hk ⊢
    omega

private theorem polyEq_mul_comm_singleton (m : List Nat × Int) : ∀ q : Poly.Sum,
    PolyEq (Poly.mul [m] q) (Poly.mul q [m])
  | [] => by simp [Poly.mul, polyEq_refl]
  | n :: q => by
    intro k
    have hk := polyEq_mul_comm_singleton m q k
    have hkey : (m.1 ++ n.1).mergeSort (· ≤ ·) = (n.1 ++ m.1).mergeSort (· ≤ ·) :=
      mergeSort_nat_eq_of_perm List.perm_append_comm
    have hcoef : m.2 * n.2 = n.2 * m.2 := Int.mul_comm _ _
    simp only [Poly.mul, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append] at hk ⊢
    simp only [coeffOf, hkey, hcoef] at hk ⊢
    omega

theorem polyEq_mul_comm : ∀ p q : Poly.Sum, PolyEq (Poly.mul p q) (Poly.mul q p)
  | [], q => by
    induction q with
    | nil => exact polyEq_refl _
    | cons n q ih =>
      intro k
      have hk := ih k
      simp only [Poly.mul, List.flatMap_nil, List.flatMap_cons, List.map_nil, List.nil_append] at hk ⊢
      exact hk
  | m :: p, q =>
    polyEq_trans
      (by simp only [Poly.mul, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact polyEq_refl _)
      (polyEq_trans
        (polyEq_append_congr (polyEq_mul_comm_singleton m q) (polyEq_mul_comm p q))
        (polyEq_symm (polyEq_mul_append_r q [m] p)))

private theorem polyEq_mul_assoc_singletons (m n k : List Nat × Int) :
    PolyEq (Poly.mul (Poly.mul [m] [n]) [k]) (Poly.mul [m] (Poly.mul [n] [k])) := by
  have hkey : ((m.1 ++ n.1).mergeSort (· ≤ ·) ++ k.1).mergeSort (· ≤ ·) =
      (m.1 ++ (n.1 ++ k.1).mergeSort (· ≤ ·)).mergeSort (· ≤ ·) :=
    mergeSort_nat_eq_of_perm
      (((List.mergeSort_perm (m.1 ++ n.1) _).append_right k.1).trans
        (by
          rw [List.append_assoc]
          exact List.Perm.append_left m.1 (List.mergeSort_perm (n.1 ++ k.1) _).symm))
  have hcoef : (m.2 * n.2) * k.2 = m.2 * (n.2 * k.2) := Int.mul_assoc _ _ _
  simp only [Poly.mul, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, hkey, hcoef]
  exact polyEq_refl _

private theorem polyEq_mul_assoc_12 (m n : List Nat × Int) : ∀ r : Poly.Sum,
    PolyEq (Poly.mul (Poly.mul [m] [n]) r) (Poly.mul [m] (Poly.mul [n] r))
  | [] => by simp [Poly.mul, polyEq_refl]
  | k :: r => by
    have h1 : PolyEq (Poly.mul (Poly.mul [m] [n]) (k :: r))
        (Poly.mul (Poly.mul [m] [n]) [k] ++ Poly.mul (Poly.mul [m] [n]) r) :=
      polyEq_mul_append_r (Poly.mul [m] [n]) [k] r
    have h3 : PolyEq (Poly.mul [m] (Poly.mul [n] (k :: r)))
        (Poly.mul [m] (Poly.mul [n] [k]) ++ Poly.mul [m] (Poly.mul [n] r)) := by
      have heq : Poly.mul [n] (k :: r) = Poly.mul [n] [k] ++ Poly.mul [n] r := by
        simp [Poly.mul]
      rw [heq]; exact polyEq_mul_append_r [m] _ _
    exact polyEq_trans h1 (polyEq_trans
      (polyEq_append_congr (polyEq_mul_assoc_singletons m n k) (polyEq_mul_assoc_12 m n r))
      (polyEq_symm h3))

private theorem polyEq_mul_assoc_1 (m : List Nat × Int) : ∀ q r : Poly.Sum,
    PolyEq (Poly.mul (Poly.mul [m] q) r) (Poly.mul [m] (Poly.mul q r))
  | [], r => by simp [Poly.mul, polyEq_refl]
  | n :: q, r => by
    have h1 : PolyEq (Poly.mul (Poly.mul [m] (n :: q)) r)
        (Poly.mul (Poly.mul [m] [n]) r ++ Poly.mul (Poly.mul [m] q) r) := by
      have heq : Poly.mul [m] (n :: q) = Poly.mul [m] [n] ++ Poly.mul [m] q := by
        simp [Poly.mul]
      rw [heq]; exact polyEq_mul_append_l _ _ _
    have h2 : PolyEq (Poly.mul [m] (Poly.mul (n :: q) r))
        (Poly.mul [m] (Poly.mul [n] r) ++ Poly.mul [m] (Poly.mul q r)) := by
      have heq : Poly.mul (n :: q) r = Poly.mul [n] r ++ Poly.mul q r := by
        simp [Poly.mul]
      rw [heq]; exact polyEq_mul_append_r _ _ _
    exact polyEq_trans h1 (polyEq_trans
      (polyEq_append_congr (polyEq_mul_assoc_12 m n r) (polyEq_mul_assoc_1 m q r))
      (polyEq_symm h2))

theorem polyEq_mul_assoc : ∀ p q r : Poly.Sum,
    PolyEq (Poly.mul (Poly.mul p q) r) (Poly.mul p (Poly.mul q r))
  | [], _, _ => by simp [Poly.mul, polyEq_refl]
  | m :: p, q, r => by
    have h1 : Poly.mul (m :: p) q = Poly.mul [m] q ++ Poly.mul p q := by simp [Poly.mul]
    have h2 : Poly.mul (m :: p) (Poly.mul q r) =
        Poly.mul [m] (Poly.mul q r) ++ Poly.mul p (Poly.mul q r) := by simp [Poly.mul]
    rw [h1, h2]
    exact polyEq_trans (polyEq_mul_append_l _ _ _)
      (polyEq_append_congr (polyEq_mul_assoc_1 m q r) (polyEq_mul_assoc p q r))

private theorem coeffOf_map_mul_scale (c : Int) (m : List Nat × Int) (t : List Nat) :
    ∀ q : Poly.Sum,
      coeffOf t (q.map fun n => ((m.1 ++ n.1).mergeSort (· ≤ ·), c * m.2 * n.2)) =
        c * coeffOf t (q.map fun n => ((m.1 ++ n.1).mergeSort (· ≤ ·), m.2 * n.2))
  | [] => by simp [coeffOf]
  | n :: q => by
    have ih := coeffOf_map_mul_scale c m t q
    simp only [Int.mul_assoc] at ih
    simp only [List.map_cons, coeffOf, Int.mul_add, Int.mul_assoc]
    rw [ih]; split <;> simp

theorem polyEq_mul_scale_l (c : Int) : ∀ p q : Poly.Sum,
    PolyEq (Poly.mul (Poly.scale c p) q) (Poly.scale c (Poly.mul p q))
  | [], _ => by simp [Poly.scale, Poly.mul, polyEq_refl]
  | m :: p, q => fun t => by
    have hp := polyEq_mul_scale_l c p q t
    have hl : Poly.mul (Poly.scale c (m :: p)) q =
        (q.map fun n => ((m.1 ++ n.1).mergeSort (· ≤ ·), c * m.2 * n.2)) ++
          Poly.mul (Poly.scale c p) q := rfl
    have hr : Poly.mul (m :: p) q =
        (q.map fun n => ((m.1 ++ n.1).mergeSort (· ≤ ·), m.2 * n.2)) ++
          Poly.mul p q := rfl
    rw [hl, hr, coeffOf_append, coeffOf_scale, coeffOf_append, Int.mul_add,
      coeffOf_map_mul_scale c m t q, hp, coeffOf_scale]

theorem polyEq_mul_scale_r (c : Int) (p q : Poly.Sum) :
    PolyEq (Poly.mul p (Poly.scale c q)) (Poly.scale c (Poly.mul p q)) :=
  polyEq_trans (polyEq_mul_comm p (Poly.scale c q))
    (polyEq_trans (polyEq_mul_scale_l c q p)
      (polyEq_scale_congr c (polyEq_mul_comm q p)))

theorem polyEq_mul_zero_r : ∀ p : Poly.Sum, PolyEq (Poly.mul p [([], 0)]) [([], 0)]
  | [] => fun m => by simp [Poly.mul, coeffOf]
  | n :: p => fun m => by
    have hp := polyEq_mul_zero_r p m
    simp only [Poly.mul, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, coeffOf, Int.mul_zero, ite_self, Int.zero_add] at hp ⊢
    exact hp

theorem polyEq_mul_zero_l (p : Poly.Sum) : PolyEq (Poly.mul [([], 0)] p) [([], 0)] :=
  polyEq_trans (polyEq_mul_comm _ _) (polyEq_mul_zero_r p)

private theorem mergeSort_nat_eq_self {xs : List Nat} (h : xs.Pairwise (· ≤ ·)) :
    xs.mergeSort (· ≤ ·) = xs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (mergeSort_nat_pairwise xs) h (List.mergeSort_perm xs _)

private theorem polyOf_keys_sorted (as : List Expr) (e : Expr) :
    ∀ m ∈ Poly.polyOf as e, m.1.Pairwise (· ≤ ·) := by
  cases e with
  | IntegerLiteral _ =>
    intro m hm; simp only [Poly.polyOf, List.mem_singleton] at hm; subst hm; simp
  | Plus a b =>
    intro m hm; simp only [Poly.polyOf, List.mem_append] at hm
    exact hm.elim (polyOf_keys_sorted as a m) (polyOf_keys_sorted as b m)
  | Minus a b =>
    intro m hm; simp only [Poly.polyOf, List.mem_append, Poly.scale, List.mem_map] at hm
    rcases hm with ha | ⟨n, hn, rfl⟩
    · exact polyOf_keys_sorted as a m ha
    · exact polyOf_keys_sorted as b n hn
  | Times a b =>
    intro m hm; simp only [Poly.polyOf, Poly.mul, List.mem_flatMap, List.mem_map] at hm
    rcases hm with ⟨_, _, _, _, rfl⟩
    exact mergeSort_nat_pairwise _
  | UMinus a =>
    intro m hm; simp only [Poly.polyOf, Poly.scale, List.mem_map] at hm
    rcases hm with ⟨n, hn, rfl⟩
    exact polyOf_keys_sorted as a n hn
  | _ =>
    intro m hm; simp only [Poly.polyOf, List.mem_singleton] at hm; subst hm; simp
termination_by sizeOf e

theorem polyEq_mul_one_r_of_sorted : ∀ {p : Poly.Sum},
    (∀ m ∈ p, m.1.Pairwise (· ≤ ·)) → PolyEq (Poly.mul p [([], 1)]) p
  | [], _ => polyEq_refl _
  | n :: p, hs => fun m => by
    have hn : n.1.Pairwise (· ≤ ·) := hs n List.mem_cons_self
    have hp := polyEq_mul_one_r_of_sorted (fun x hx => hs x (List.mem_cons_of_mem n hx)) m
    simp only [Poly.mul, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, mergeSort_nat_eq_self hn, Int.mul_one, coeffOf] at hp ⊢
    exact congrArg _ hp

theorem polyEq_mul_one_l_of_sorted {p : Poly.Sum} (hs : ∀ m ∈ p, m.1.Pairwise (· ≤ ·)) :
    PolyEq (Poly.mul [([], 1)] p) p :=
  polyEq_trans (polyEq_mul_comm _ _) (polyEq_mul_one_r_of_sorted hs)

/-! ## Atom inclusion and general `polyCheck` converse -/

/-- Whether `e` is a top-level polynomial operator accepted by `Poly.polyCheck`. -/
def IsPolyOp : Expr → Prop
  | .Plus _ _ | .Minus _ _ | .Times _ _ | .UMinus _ => True
  | _ => False

theorem atoms_subset_all_any {t t' : Expr}
    (hsub : ∀ x ∈ Poly.atoms t', x ∈ Poly.atoms t) :
    (Poly.atoms t').all (fun a => (Poly.atoms t).any (exprEq 1000 · a)) = true :=
  List.all_eq_true.mpr fun x hx =>
    List.any_eq_true.mpr ⟨x, hsub x hx, exprEq_self x⟩

/-- General converse for `Poly.polyCheck`: any polynomial-operator expression `t` and target `t'`
with `monos ≤ 200`, `intPart Fs t = true`, atoms of `t'` contained in atoms of `t`, and formally
equal `polyOf` representations are accepted by `Poly.polyCheck`. -/
theorem polyCheck_of_polyEq {Fs : List Fact} {t t' : Expr}
    (hop : IsPolyOp t)
    (hm : Poly.monos t ≤ 200) (hm' : Poly.monos t' ≤ 200)
    (hi : Poly.intPart Fs t = true)
    (hsub : ∀ x ∈ Poly.atoms t', x ∈ Poly.atoms t)
    (heq : PolyEq (Poly.polyOf (Poly.atoms t) t) (Poly.polyOf (Poly.atoms t) t')) :
    Poly.polyCheck Fs t t' = true := by
  have hs := atoms_subset_all_any hsub
  have hz := (isZero_sub_iff _ _).mpr heq
  cases t with
  | Plus _ _ | Minus _ _ | Times _ _ | UMinus _ =>
    simp only [Poly.polyCheck, decide_eq_true hm, decide_eq_true hm', hi, hs, hz, Bool.and_self]
  | _ => exact False.elim hop

theorem stepCheck_arith_of_polyEq {Fs : List Fact} {t t' : Expr}
    (hop : IsPolyOp t)
    (hm : Poly.monos t ≤ 200) (hm' : Poly.monos t' ≤ 200)
    (hi : Poly.intPart Fs t = true)
    (hsub : ∀ x ∈ Poly.atoms t', x ∈ Poly.atoms t)
    (heq : PolyEq (Poly.polyOf (Poly.atoms t) t) (Poly.polyOf (Poly.atoms t) t')) :
    stepCheck "arith" Fs t t' = true :=
  stepCheck_arith_of_polyCheck (polyCheck_of_polyEq hop hm hm' hi hsub heq)

/-! ## Arbitrary compound polynomial identities (no `IsPolyAtom` restriction) -/

theorem poly_plus_comm_gen {Fs : List Fact} {a b : Expr}
    (hm : Poly.monos a + Poly.monos b ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true) :
    stepCheck "arith" Fs (.Plus a b) (.Plus b a) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos]; omega)
    (by simp [Poly.intPart, hi])
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; exact hx.symm)
    (polyEq_append_comm _ _)

theorem poly_times_comm_gen {Fs : List Fact} {a b : Expr}
    (hm : Poly.monos a * Poly.monos b ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true) :
    stepCheck "arith" Fs (.Times a b) (.Times b a) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos]; rw [Nat.mul_comm]; exact hm)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; exact hx.symm)
    (polyEq_mul_comm _ _)

theorem poly_plus_assoc_l_gen {Fs : List Fact} {a b c : Expr}
    (hm : Poly.monos a + Poly.monos b + Poly.monos c ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true ∨ Poly.intPart Fs c = true) :
    stepCheck "arith" Fs (.Plus (.Plus a b) c) (.Plus a (.Plus b c)) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos]; omega)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    (polyEq_append_assoc _ _ _)

theorem poly_plus_assoc_r_gen {Fs : List Fact} {a b c : Expr}
    (hm : Poly.monos a + (Poly.monos b + Poly.monos c) ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true ∨ Poly.intPart Fs c = true) :
    stepCheck "arith" Fs (.Plus a (.Plus b c)) (.Plus (.Plus a b) c) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos]; omega)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    (polyEq_symm (polyEq_append_assoc _ _ _))

theorem poly_times_assoc_l_gen {Fs : List Fact} {a b c : Expr}
    (hm : Poly.monos a * Poly.monos b * Poly.monos c ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true ∨ Poly.intPart Fs c = true) :
    stepCheck "arith" Fs (.Times (.Times a b) c) (.Times a (.Times b c)) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm
    (by simp [Poly.monos]; rw [← Nat.mul_assoc]; exact hm)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    (polyEq_mul_assoc _ _ _)

theorem poly_times_assoc_r_gen {Fs : List Fact} {a b c : Expr}
    (hm : Poly.monos a * (Poly.monos b * Poly.monos c) ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true ∨ Poly.intPart Fs c = true) :
    stepCheck "arith" Fs (.Times a (.Times b c)) (.Times (.Times a b) c) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm
    (by simp [Poly.monos]; rw [Nat.mul_assoc]; exact hm)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    (polyEq_symm (polyEq_mul_assoc _ _ _))

theorem poly_distrib_left_gen {Fs : List Fact} {a b c : Expr}
    (hm : Poly.monos a * (Poly.monos b + Poly.monos c) ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true ∨ Poly.intPart Fs c = true) :
    stepCheck "arith" Fs (.Times a (.Plus b c)) (.Plus (.Times a b) (.Times a c)) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm
    (by simp [Poly.monos]; rw [← Nat.mul_add]; exact hm)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    (polyEq_mul_append_r _ _ _)

theorem poly_distrib_right_gen {Fs : List Fact} {a b c : Expr}
    (hm : (Poly.monos a + Poly.monos b) * Poly.monos c ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true ∨ Poly.intPart Fs c = true) :
    stepCheck "arith" Fs (.Times (.Plus a b) c) (.Plus (.Times a c) (.Times b c)) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm
    (by simp [Poly.monos]; rw [← Nat.add_mul]; exact hm)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    (polyEq_mul_append_l _ _ _)

theorem poly_distrib_sub_left_gen {Fs : List Fact} {a b c : Expr}
    (hm : Poly.monos a * (Poly.monos b + Poly.monos c) ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true ∨ Poly.intPart Fs c = true) :
    stepCheck "arith" Fs (.Times a (.Minus b c)) (.Minus (.Times a b) (.Times a c)) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm
    (by simp [Poly.monos]; rw [← Nat.mul_add]; exact hm)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    (polyEq_trans (polyEq_mul_append_r _ _ _)
      (polyEq_append_congr (polyEq_refl _) (polyEq_mul_scale_r (-1) _ _)))

theorem poly_distrib_sub_right_gen {Fs : List Fact} {a b c : Expr}
    (hm : (Poly.monos a + Poly.monos b) * Poly.monos c ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true ∨ Poly.intPart Fs c = true) :
    stepCheck "arith" Fs (.Times (.Minus a b) c) (.Minus (.Times a c) (.Times b c)) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm
    (by simp [Poly.monos]; rw [← Nat.add_mul]; exact hm)
    (by simp [Poly.intPart]; tauto)
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; tauto)
    (polyEq_trans (polyEq_mul_append_l _ _ _)
      (polyEq_append_congr (polyEq_refl _) (polyEq_mul_scale_l (-1) _ _)))

theorem poly_neg_plus_gen {Fs : List Fact} {a b : Expr}
    (hm : Poly.monos a + Poly.monos b ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true) :
    stepCheck "arith" Fs (.UMinus (.Plus a b)) (.Plus (.UMinus a) (.UMinus b)) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm hm
    (by simp [Poly.intPart, hi])
    (fun _ hx => hx)
    (polyEq_scale_append (-1) _ _)

theorem poly_neg_minus_gen {Fs : List Fact} {a b : Expr}
    (hm : Poly.monos a + Poly.monos b ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true) :
    stepCheck "arith" Fs (.UMinus (.Minus a b)) (.Minus b a) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos]; omega)
    (by simp [Poly.intPart, hi])
    (fun x hx => by simp only [Poly.atoms, List.mem_append] at hx ⊢; exact hx.symm)
    (polyEq_trans (polyEq_scale_append (-1) _ _)
      (polyEq_trans (polyEq_append_congr (polyEq_refl _) (polyEq_scale_neg_neg _))
        (polyEq_append_comm _ _)))

theorem poly_sub_eq_plus_neg_gen {Fs : List Fact} {a b : Expr}
    (hm : Poly.monos a + Poly.monos b ≤ 200)
    (hi : Poly.intPart Fs a = true ∨ Poly.intPart Fs b = true) :
    stepCheck "arith" Fs (.Minus a b) (.Plus a (.UMinus b)) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm hm
    (by simp [Poly.intPart, hi])
    (fun _ hx => hx)
    (polyEq_refl _)

theorem poly_double_add_gen {Fs : List Fact} {a : Expr}
    (hm : Poly.monos a + Poly.monos a ≤ 200) (hi : Poly.intPart Fs a = true) :
    stepCheck "arith" Fs (.Plus a a) (.Times (.IntegerLiteral 2) a) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos]; omega)
    (by simp [Poly.intPart, hi])
    (fun x hx => by simp only [Poly.atoms, List.nil_append] at hx ⊢; exact List.mem_append_left _ hx)
    (fun m => by
      simp only [Poly.polyOf, Poly.mul, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        coeffOf_append]
      have hs : ∀ xs : Poly.Sum, (∀ n ∈ xs, n.1.Pairwise (· ≤ ·)) →
          coeffOf m (xs.map fun n => (n.1.mergeSort (· ≤ ·), 2 * n.2)) = 2 * coeffOf m xs := by
        intro xs hxs
        induction xs with
        | nil => simp [coeffOf]
        | cons n xs ih =>
          have hn := mergeSort_nat_eq_self (hxs n List.mem_cons_self)
          have hih := ih (fun x hx => hxs x (List.mem_cons_of_mem n hx))
          simp only [List.map_cons, coeffOf, hn, hih, Int.mul_add]
          split <;> simp
      have h2 := hs (Poly.polyOf (Poly.atoms (.Plus a a)) a) (polyOf_keys_sorted _ a)
      simp only [List.nil_append]
      omega)

theorem poly_plus_zero_r_gen {Fs : List Fact} {a : Expr} (hm : Poly.monos a + 1 ≤ 200) :
    stepCheck "arith" Fs (.Plus a (.IntegerLiteral 0)) a = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by omega)
    (by simp [Poly.intPart, Arith.intShaped])
    (fun _ hx => by simp only [Poly.atoms, List.append_nil]; exact hx)
    (polyEq_append_zero_r _)

theorem poly_plus_zero_l_gen {Fs : List Fact} {a : Expr} (hm : 1 + Poly.monos a ≤ 200) :
    stepCheck "arith" Fs (.Plus (.IntegerLiteral 0) a) a = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by omega)
    (by simp [Poly.intPart, Arith.intShaped])
    (fun _ hx => by simp only [Poly.atoms, List.nil_append]; exact hx)
    (polyEq_append_zero_l _)

theorem poly_times_one_r_gen {Fs : List Fact} {a : Expr} (hm : Poly.monos a * 1 ≤ 200) :
    stepCheck "arith" Fs (.Times a (.IntegerLiteral 1)) a = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by omega)
    (by simp [Poly.intPart, Arith.intShaped])
    (fun _ hx => by simp only [Poly.atoms, List.append_nil]; exact hx)
    (polyEq_mul_one_r_of_sorted (polyOf_keys_sorted _ a))

theorem poly_times_one_l_gen {Fs : List Fact} {a : Expr} (hm : 1 * Poly.monos a ≤ 200) :
    stepCheck "arith" Fs (.Times (.IntegerLiteral 1) a) a = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by omega)
    (by simp [Poly.intPart, Arith.intShaped])
    (fun _ hx => by simp only [Poly.atoms, List.nil_append]; exact hx)
    (polyEq_mul_one_l_of_sorted (polyOf_keys_sorted _ a))

theorem poly_times_zero_r_gen {Fs : List Fact} {a : Expr} (hm : Poly.monos a * 1 ≤ 200) :
    stepCheck "arith" Fs (.Times a (.IntegerLiteral 0)) (.IntegerLiteral 0) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos])
    (by simp [Poly.intPart, Arith.intShaped])
    (fun _ hx => by simp [Poly.atoms] at hx)
    (polyEq_mul_zero_r _)

theorem poly_times_zero_l_gen {Fs : List Fact} {a : Expr} (hm : 1 * Poly.monos a ≤ 200) :
    stepCheck "arith" Fs (.Times (.IntegerLiteral 0) a) (.IntegerLiteral 0) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos])
    (by simp [Poly.intPart, Arith.intShaped])
    (fun _ hx => by simp [Poly.atoms] at hx)
    (polyEq_mul_zero_l _)

theorem poly_minus_self_gen {Fs : List Fact} {a : Expr}
    (hm : Poly.monos a + Poly.monos a ≤ 200) (hi : Poly.intPart Fs a = true) :
    stepCheck "arith" Fs (.Minus a a) (.IntegerLiteral 0) = true :=
  stepCheck_arith_of_polyEq (by trivial) hm (by simp [Poly.monos])
    (by simp [Poly.intPart, hi])
    (fun _ hx => by simp [Poly.atoms] at hx)
    (polyEq_sub_self _)

theorem poly_uminus_uminus_gen {Fs : List Fact} {a : Expr}
    (hm : Poly.monos a ≤ 200) (hi : Poly.intPart Fs a = true) :
    stepCheck "arith" Fs (.UMinus (.UMinus a)) a = true :=
  stepCheck_arith_of_polyEq (by trivial) hm hm
    (by simp [Poly.intPart, hi])
    (fun _ hx => hx)
    (polyEq_scale_neg_neg _)

end Inox.Steps.AcceptsData
