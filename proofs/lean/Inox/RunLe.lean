/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Run
import all Inox.Run
import all Inox.RunEq
import all Inox.Semantics

@[expose] public section

/-!
# Running whatever the interpretations

`run` without the calls of uninterpreted functions gives a result that the evaluation has with every
interpretation of these functions (`truns_le`, `trunsApply_le`), whether the calls are in the expression, in a
function that it calls or in the custom equality of a sort.
-/

namespace Inox.Run

open Inox.Semantics Inox.Semantics.Intended Inox.FMono
open Inox.Bridge (Le Le.refl)

theorem bnd_le {α β : Type} {x y : Result α} {f g : α → Result β} (h : Le x y)
    (hf : ∀ v, Le (f v) (g v)) : Le (bnd x f) (bnd y g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases y
    · exact hf _
    all_goals exact .refl _

/-! ### The equality of values -/

section
variable {eq eq' : Value → Value → Result Bool} (h : ∀ x y, Le (eq x y) (eq' x y))
include h

theorem valuesEq_le : ∀ (xs ys : List Value), Le (valuesEq eq xs ys) (valuesEq eq' xs ys)
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [valuesEq]; exact .refl _
  | x :: xs, y :: ys => by
    simp only [valuesEq]
    rcases h x y with e | e <;> rw [e]
    · exact .inl rfl
    · cases eq x y
      · simp only []
        split
        · exact valuesEq_le xs ys
        · exact .refl _
      all_goals exact .refl _

theorem contains_le (v : Value) : ∀ (xs : List Value), Le (contains eq xs v) (contains eq' xs v)
  | [] => by simp only [contains]; exact .refl _
  | x :: xs => by
    simp only [contains]
    rcases h x v with e | e <;> rw [e]
    · exact .inl rfl
    · cases eq x v
      · simp only []
        split
        · exact .refl _
        · exact contains_le v xs
      all_goals exact .refl _

theorem subsetOf_le (ys : List Value) : ∀ (xs : List Value), Le (subsetOf eq xs ys) (subsetOf eq' xs ys)
  | [] => by simp only [subsetOf]; exact .refl _
  | x :: xs => by
    simp only [subsetOf]
    rcases contains_le h x ys with e | e <;> rw [e]
    · exact .inl rfl
    · cases contains eq ys x
      · simp only []
        split
        · exact subsetOf_le ys xs
        · exact .refl _
      all_goals exact .refl _

theorem bagGet_le (v : Value) : ∀ (xs : List BagEntry), Le (bagGet eq xs v) (bagGet eq' xs v)
  | [] => by simp only [bagGet]; exact .refl _
  | .BagEntry x n :: xs => by
    simp only [bagGet]
    rcases h x v with e | e <;> rw [e]
    · exact .inl rfl
    · cases eq x v
      · simp only []
        split
        · exact .refl _
        · exact bagGet_le v xs
      all_goals exact .refl _

theorem subBag_le (ys : List BagEntry) : ∀ (xs : List BagEntry), Le (subBag eq xs ys) (subBag eq' xs ys)
  | [] => by simp only [subBag]; exact .refl _
  | .BagEntry x n :: xs => by
    simp only [subBag]
    rcases bagGet_le h x ys with e | e <;> rw [e]
    · exact .inl rfl
    · cases bagGet eq ys x
      · simp only []
        split
        · exact subBag_le ys xs
        · exact .refl _
      all_goals exact .refl _

theorem mapGet_le (k d : Value) : ∀ (xs : List MapEntry), Le (mapGet eq xs k d) (mapGet eq' xs k d)
  | [] => by simp only [mapGet]; exact .refl _
  | .MapEntry x v :: xs => by
    simp only [mapGet]
    rcases h x k with e | e <;> rw [e]
    · exact .inl rfl
    · cases eq x k
      · simp only []
        split
        · exact .refl _
        · exact mapGet_le k d xs
      all_goals exact .refl _

theorem sameEntries_le (xs ys : List MapEntry) (d e : Value) : ∀ (ks : List MapEntry),
    Le (sameEntries eq ks xs d ys e) (sameEntries eq' ks xs d ys e)
  | [] => by simp only [sameEntries]; exact .refl _
  | .MapEntry k w :: ks => by
    simp only [sameEntries]
    rcases mapGet_le h k d xs with e1 | e1 <;> rw [e1]
    · exact .inl rfl
    cases mapGet eq xs k d
    · next a =>
      rcases mapGet_le h k e ys with e2 | e2 <;> rw [e2]
      · exact .inl rfl
      cases mapGet eq ys k e
      · next b =>
        simp only []
        rcases h a b with e3 | e3 <;> rw [e3]
        · exact .inl rfl
        cases eq a b
        · simp only []
          rcases sameEntries_le xs ys d e ks with e4 | e4 <;> rw [e4]
          · exact .inl rfl
          · exact .refl _
        all_goals exact .refl _
      all_goals exact .refl _
    all_goals exact .refl _

theorem distinctKeys_le : ∀ (es : List MapEntry) (acc : List Value),
    Le (distinctKeys eq acc es) (distinctKeys eq' acc es)
  | [], _ => by simp only [distinctKeys]; exact .refl _
  | .MapEntry k _ :: es, acc => by
    simp only [distinctKeys]
    rcases contains_le h k acc with e | e <;> rw [e]
    · exact .inl rfl
    · cases contains eq acc k
      · simp only []
        split
        · exact distinctKeys_le es acc
        · rcases distinctKeys_le es (k :: acc) with e | e <;> rw [e]
          · exact .inl rfl
          · exact .refl _
      all_goals exact .refl _

theorem keysCover_le {P P' : Program} (hP : ∀ eq t xs ys, keysCover eq P t xs ys = keysCover eq P' t xs ys) (t : Ty)
    (xs ys : List MapEntry) : Le (keysCover eq P t xs ys) (keysCover eq' P' t xs ys) := by
  rw [← hP]
  simp only [keysCover]
  split
  · exact .refl _
  · rcases distinctKeys_le h (append_entries xs ys) [] with e | e <;> rw [e]
    · exact .inl rfl
    · exact .refl _

theorem rstep_le {P P' : Program} (hP : ∀ c, sort_equality P c = sort_equality P' c)
    (hK : ∀ eq t xs ys, keysCover eq P t xs ys = keysCover eq P' t xs ys)
    {ce ce' : Id → List Ty → List Value → Result Value} (hc : ∀ f tps vs, Le (ce f tps vs) (ce' f tps vs))
    (a b : Value) : Le (rstep eq P ce a b) (rstep eq' P' ce' a b) := by
  cases a <;> cases b <;> simp only [rstep]
  all_goals try exact .refl _
  · exact valuesEq_le h _ _
  · next xs _ ys =>
    rcases subsetOf_le h ys xs with e | e <;> rw [e]
    · exact .inl rfl
    · rcases subsetOf eq xs ys with (_ | _) | _ | _
      · exact .refl _
      · exact subsetOf_le h xs ys
      all_goals exact .refl _
  · next xs _ ys =>
    rcases subBag_le h ys xs with e | e <;> rw [e]
    · exact .inl rfl
    · rcases subBag eq xs ys with (_ | _) | _ | _
      · exact .refl _
      · exact subBag_le h xs ys
      all_goals exact .refl _
  · next t _ xs d _ _ ys e =>
    have hs : Le (match sameEntries eq xs xs d ys e with
        | .Ok true => sameEntries eq ys xs d ys e
        | r => r) (match sameEntries eq' xs xs d ys e with
        | .Ok true => sameEntries eq' ys xs d ys e
        | r => r) := by
      rcases sameEntries_le h xs ys d e xs with e2 | e2 <;> rw [e2]
      · exact .inl rfl
      · rcases sameEntries eq xs xs d ys e with (_ | _) | _ | _
        · exact .refl _
        · exact sameEntries_le h xs ys d e ys
        all_goals exact .refl _
    rcases h d e with e1 | e1 <;> rw [e1]
    · exact .inl rfl
    · rcases eq d e with (_ | _) | _ | _
      · simp only []
        rcases keysCover_le h hK t xs ys with e2 | e2 <;> rw [e2]
        · exact .inl rfl
        · rcases keysCover eq P t xs ys with (_ | _) | _ | _
          · exact .refl _
          · exact hs
          all_goals exact .refl _
      · exact hs
      all_goals exact .refl _
  · next c tps xs d _ ys =>
    rw [hP c]
    cases sort_equality P' c with
    | none =>
      simp only []
      split
      · exact valuesEq_le h _ _
      · exact .refl _
    | some f =>
      rcases xs with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> rcases ys with _ | ⟨y, _ | ⟨_, _⟩⟩ <;> simp only [] <;>
        try exact .refl _
      rcases hc f tps [x, y] with e | e <;> rw [e]
      · exact .inl rfl
      · exact .refl _

end

theorem rveq_le {P P' : Program} (hP : ∀ c, sort_equality P c = sort_equality P' c)
    (hK : ∀ eq t xs ys, keysCover eq P t xs ys = keysCover eq P' t xs ys)
    {ce ce' : Id → List Ty → List Value → Result Value} (hc : ∀ f tps vs, Le (ce f tps vs) (ce' f tps vs))
    (a b : Value) : Le (rveq P ce a b) (rveq P' ce' a b) := by
  have H : ∀ k a b, Le (rveqN P ce k a b) (rveqN P' ce' k a b) := fun k => by
    induction k with
    | zero => exact fun _ _ => .refl _
    | succ k ih => exact fun a b => rstep_le ih hP hK hc a b
  exact H _ a b

/-! ### The oracles -/

/-- The programs are the same but for the interpretations of their uninterpreted functions. -/
def SameDefs : Program → Program → Prop
  | .Program fs us cs _ ss ls, .Program fs' us' cs' _ ss' ls' =>
    fs = fs' ∧ us = us' ∧ cs = cs' ∧ ss = ss' ∧ ls = ls'

/-- The oracle `O` answers of `P` as `O'` does of `P'` with the fuel `n`, or it has not enough fuel. -/
structure OrLe (O O' : Oracle) (P P' : Program) (n : Int) : Prop where
  resolve : ∀ tenv t, O.resolve tenv t = O'.resolve tenv t
  resolve_all : ∀ tenv ts, O.resolve_all tenv ts = O'.resolve_all tenv ts
  ve : ∀ a b, Le (O.value_eq P n a b) (O'.value_eq P' n a b)
  sc : ∀ xs v, Le (O.set_contains P n xs v) (O'.set_contains P' n xs v)
  sb : ∀ xs ys, Le (O.subset P n xs ys) (O'.subset P' n xs ys)
  bg : ∀ xs v, Le (O.bag_get P n xs v) (O'.bag_get P' n xs v)
  mg : ∀ xs k d, Le (O.map_get P n xs k d) (O'.map_get P' n xs k d)

section
variable {O O' : Oracle} {P P' : Program} {n : Int} (h : OrLe O O' P P' n)
include h

theorem set_insert_le (xs : List Value) (v : Value) : Le (set_insert O P n xs v) (set_insert O' P' n xs v) := by
  simp only [set_insert]
  split
  · exact .refl _
  · rcases h.sc (without_functions xs) v with e | e <;> rw [e]
    · exact .inl rfl
    · exact .refl _

theorem set_insert_all_le : ∀ (vs xs : List Value),
    Le (set_insert_all O P n xs vs) (set_insert_all O' P' n xs vs)
  | [], _ => by simp only [set_insert_all]; exact .refl _
  | v :: vs, xs => by
    simp only [set_insert_all]
    rcases set_insert_le h xs v with e | e <;> rw [e]
    · exact .inl rfl
    · cases set_insert O P n xs v
      · exact set_insert_all_le vs _
      all_goals exact .refl _

theorem set_filter_le (ys : List Value) (keep : Bool) : ∀ (xs : List Value),
    Le (set_filter O P n xs ys keep) (set_filter O' P' n xs ys keep)
  | [] => by simp only [set_filter]; exact .refl _
  | x :: xs => by
    simp only [set_filter]
    rcases h.sc ys x with e | e <;> rw [e]
    · exact .inl rfl
    · cases O.set_contains P n ys x
      · simp only []
        rcases set_filter_le ys keep xs with e | e <;> rw [e]
        · exact .inl rfl
        · exact .refl _
      all_goals exact .refl _

theorem bag_remove_le (v : Value) : ∀ (xs : List BagEntry),
    Le (bag_remove O P n xs v) (bag_remove O' P' n xs v)
  | [] => by simp only [bag_remove]; exact .refl _
  | .BagEntry x k :: xs => by
    simp only [bag_remove]
    rcases h.ve x v with e | e <;> rw [e]
    · exact .inl rfl
    · cases O.value_eq P n x v
      · simp only []
        split
        · exact bag_remove_le v xs
        · rcases bag_remove_le v xs with e | e <;> rw [e]
          · exact .inl rfl
          · exact .refl _
      all_goals exact .refl _

theorem bag_set_le (xs : List BagEntry) (v : Value) (k : Int) :
    Le (bag_set O P n xs v k) (bag_set O' P' n xs v k) := by
  simp only [bag_set]
  rcases bag_remove_le h v xs with e | e <;> rw [e]
  · exact .inl rfl
  · exact .refl _

theorem bag_merge_le (op : BagOp) (ys : List BagEntry) : ∀ (xs acc : List BagEntry),
    Le (bag_merge O P n op acc xs ys) (bag_merge O' P' n op acc xs ys)
  | [], _ => by simp only [bag_merge]; exact .refl _
  | .BagEntry x k :: xs, acc => by
    simp only [bag_merge]
    rcases h.bg ys x with e | e <;> rw [e]
    · exact .inl rfl
    · cases O.bag_get P n ys x
      · next m =>
        simp only []
        rcases bag_set_le h acc x (bag_combine op k m) with e | e <;> rw [e]
        · exact .inl rfl
        · cases bag_set O P n acc x (bag_combine op k m)
          · exact bag_merge_le op ys xs _
          all_goals exact .refl _
      all_goals exact .refl _

theorem bag_add_all_le : ∀ (xs acc : List BagEntry),
    Le (bag_add_all O P n acc xs) (bag_add_all O' P' n acc xs)
  | [], _ => by simp only [bag_add_all]; exact .refl _
  | .BagEntry x k :: xs, acc => by
    simp only [bag_add_all]
    rcases h.bg acc x with e | e <;> rw [e]
    · exact .inl rfl
    · cases O.bag_get P n acc x
      · next m =>
        simp only []
        rcases bag_set_le h acc x (m + k) with e | e <;> rw [e]
        · exact .inl rfl
        · cases bag_set O P n acc x (m + k)
          · exact bag_add_all_le xs _
          all_goals exact .refl _
      all_goals exact .refl _

theorem map_remove_le (k : Value) : ∀ (xs : List MapEntry),
    Le (map_remove O P n xs k) (map_remove O' P' n xs k)
  | [] => by simp only [map_remove]; exact .refl _
  | .MapEntry x v :: xs => by
    simp only [map_remove]
    rcases h.ve x k with e | e <;> rw [e]
    · exact .inl rfl
    · cases O.value_eq P n x k
      · simp only []
        split
        · exact map_remove_le k xs
        · rcases map_remove_le k xs with e | e <;> rw [e]
          · exact .inl rfl
          · exact .refl _
      all_goals exact .refl _

theorem map_put_le (xs : List MapEntry) (k v : Value) : Le (map_put O P n xs k v) (map_put O' P' n xs k v) := by
  simp only [map_put]
  rcases map_remove_le h k xs with e | e <;> rw [e]
  · exact .inl rfl
  · exact .refl _

theorem map_without_le (ks : List Value) : ∀ (xs : List MapEntry),
    Le (map_without O P n xs ks) (map_without O' P' n xs ks)
  | [] => by simp only [map_without]; exact .refl _
  | .MapEntry x v :: xs => by
    simp only [map_without]
    rcases h.sc ks x with e | e <;> rw [e]
    · exact .inl rfl
    · cases O.set_contains P n ks x
      · simp only []
        rcases map_without_le ks xs with e | e <;> rw [e]
        · exact .inl rfl
        · exact .refl _
      all_goals exact .refl _

theorem map_take_le (xs : List MapEntry) (d : Value) : ∀ (ks : List Value) (acc : List MapEntry),
    Le (map_take O P n acc ks xs d) (map_take O' P' n acc ks xs d)
  | [], _ => by simp only [map_take]; exact .refl _
  | k :: ks, acc => by
    simp only [map_take]
    rcases h.mg xs k d with e | e <;> rw [e]
    · exact .inl rfl
    · cases O.map_get P n xs k d
      · next v =>
        simp only []
        rcases map_put_le h acc k v with e | e <;> rw [e]
        · exact .inl rfl
        · cases map_put O P n acc k v
          · exact map_take_le xs d ks _
          all_goals exact .refl _
      all_goals exact .refl _

end

/-! ### The evaluation -/

section
variable {A : Asm} {O O' : Oracle} {P P' : Program} {n : Int} (hP : SameDefs P P')
  (hpred : 0 < n → ∀ env e, Le (run false A O P (n - 1) env e) (run true A O' P' (n - 1) env e))
include hpred

theorem runApply_step (f : Value) (vs : List Value) :
    Le (runApply false A O P n f vs) (runApply true A O' P' n f vs) := by
  rw [runApply.eq_def, runApply.eq_def]
  split
  · split
    · exact .refl _
    · exact bnd_le (.refl _) fun bs => hpred (by omega) _ _
  · exact .refl _

include hP

theorem runCall_step (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    Le (runCall false A O P n f tps tenv vs) (runCall true A O' P' n f tps tenv vs) := by
  cases P; cases P'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hP
  rw [runCall, runCall]
  split
  · exact .refl _
  · next hn =>
    refine bnd_le (.refl _) fun d => ?_
    cases d
    exact bnd_le (.refl _) fun bs => hpred (by omega) _ _

set_option maxHeartbeats 1000000 in
/-- One step of the induction on the fuel. -/
theorem run_le_step (h : OrLe O O' P P' n) :
    ∀ e env, Le (run false A O P n env e) (run true A O' P' n env e) := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env,
      Le (run false A O P n env e) (run true A O' P' n env e) from fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, Le (runBool false A O P n env e) (runBool true A O' P' n env e) :=
      fun e he env => by rw [runBool, runBool]; exact bnd_le (ih e he env) fun _ => .refl _
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, Le (runInt false A O P n env e) (runInt true A O' P' n env e) :=
      fun e he env => by rw [runInt, runInt]; exact bnd_le (ih e he env) fun _ => .refl _
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, Le (runRm false A O P n env e) (runRm true A O' P' n env e) :=
      fun e he env => by rw [runRm, runRm]; exact bnd_le (ih e he env) fun _ => .refl _
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        Le (runString false A O P n env e) (runString true A O' P' n env e) :=
      fun e he env => by rw [runString, runString]; exact bnd_le (ih e he env) fun _ => .refl _
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, Le (runSet false A O P n env e) (runSet true A O' P' n env e) :=
      fun e he env => by rw [runSet, runSet]; exact bnd_le (ih e he env) fun _ => .refl _
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, Le (runBag false A O P n env e) (runBag true A O' P' n env e) :=
      fun e he env => by rw [runBag, runBag]; exact bnd_le (ih e he env) fun _ => .refl _
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        Le (runList false A O P n env es) (runList true A O' P' n env es) := fun es => by
      induction es with
      | nil => intro _ env; rw [runList, runList]; exact .refl _
      | cons e es IH =>
        intro hs env
        simp only [List.cons.sizeOf_spec] at hs
        rw [runList, runList]
        exact bnd_le (ih e (by omega) env) fun _ => bnd_le (IH (by omega) env) fun _ => .refl _
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        Le (runAnd false A O P n env es) (runAnd true A O' P' n env es) := fun es => by
      induction es with
      | nil => intro _ env; rw [runAnd, runAnd]; exact .refl _
      | cons e es IH =>
        intro hs env
        simp only [List.cons.sizeOf_spec] at hs
        rw [runAnd, runAnd]
        refine bnd_le (hb e (by omega) env) fun _ => ?_
        split
        · exact IH (by omega) env
        · exact .refl _
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        Le (runOr false A O P n env es) (runOr true A O' P' n env es) := fun es => by
      induction es with
      | nil => intro _ env; rw [runOr, runOr]; exact .refl _
      | cons e es IH =>
        intro hs env
        simp only [List.cons.sizeOf_spec] at hs
        rw [runOr, runOr]
        refine bnd_le (hb e (by omega) env) fun _ => ?_
        split
        · exact .refl _
        · exact IH (by omega) env
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        Le (runBagEntries false A O P n env acc es) (runBagEntries true A O' P' n env acc es) := fun es => by
      induction es with
      | nil => intro _ env acc; rw [runBagEntries, runBagEntries]; exact .refl _
      | cons e es IH =>
        intro hs env acc
        obtain ⟨k, c⟩ := e
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        rw [runBagEntries, runBagEntries]
        exact bnd_le (ih k (by omega) env) fun _ => bnd_le (hi c (by omega) env) fun _ =>
          bnd_le (bag_set_le h _ _ _) fun _ => IH (by omega) env _
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        Le (runMapEntries false A O P n env acc es) (runMapEntries true A O' P' n env acc es) := fun es => by
      induction es with
      | nil => intro _ env acc; rw [runMapEntries, runMapEntries]; exact .refl _
      | cons e es IH =>
        intro hs env acc
        obtain ⟨k, c⟩ := e
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        rw [runMapEntries, runMapEntries]
        exact bnd_le (ih k (by omega) env) fun _ => bnd_le (ih c (by omega) env) fun _ =>
          bnd_le (map_put_le h _ _ _) fun _ => IH (by omega) env _
    have hC : ∀ env c tps vs,
        Le (runConstruct false A O P n env c tps vs) (runConstruct true A O' P' n env c tps vs) := by
      intro env c tps vs
      have hcall := runCall_step hP hpred
      rw [runConstruct, runConstruct, h.resolve_all]
      cases P; cases P'
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hP
      refine bnd_le (.refl _) fun k => ?_
      cases k
      refine bnd_le (.refl _) fun k => ?_
      rcases k with ⟨_, _, _ | inv, _⟩
      · exact .refl _
      · exact bnd_le (hcall _ _ _ _) fun _ => .refl _
    have hcall := runCall_step hP hpred
    have happ := runApply_step hpred
    cases e <;> simp at hs <;> rw [run, run] <;> try simp only [h.resolve]
    case UninterpretedCall =>
      refine bnd_le (hL _ (by omega) env) fun _ => ?_
      exact .inl rfl
    case ADTSelector =>
      refine bnd_le (ih _ (by omega) env) fun v => ?_
      cases v <;> try exact .refl _
      cases P; cases P'
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hP
      exact .refl _
    all_goals repeat' first
      | with_reducible exact .refl _
      | with_reducible exact ih _ (by omega) _
      | with_reducible exact hb _ (by omega) _
      | with_reducible exact hi _ (by omega) _
      | with_reducible exact hr _ (by omega) _
      | with_reducible exact hst _ (by omega) _
      | with_reducible exact hse _ (by omega) _
      | with_reducible exact hbg _ (by omega) _
      | with_reducible exact hL _ (by omega) _
      | with_reducible exact hA _ (by omega) _
      | with_reducible exact hO _ (by omega) _
      | with_reducible exact hBE _ (by omega) _ _
      | with_reducible exact hME _ (by omega) _ _
      | with_reducible exact hC _ _ _ _
      | with_reducible exact hcall _ _ _ _
      | with_reducible exact happ _ _
      | with_reducible exact h.ve _ _
      | with_reducible exact h.sc _ _
      | with_reducible exact h.sb _ _
      | with_reducible exact h.bg _ _
      | with_reducible exact h.mg _ _ _
      | with_reducible exact set_insert_le h _ _
      | with_reducible exact set_insert_all_le h _ _
      | with_reducible exact set_filter_le h _ _ _
      | with_reducible exact bag_set_le h _ _ _
      | with_reducible exact bag_merge_le h _ _ _ _
      | with_reducible exact bag_add_all_le h _ _
      | with_reducible exact map_put_le h _ _ _
      | with_reducible exact map_without_le h _ _
      | with_reducible exact map_take_le h _ _ _ _
      | with_reducible refine bnd_le ?_ fun v => ?_
      | split

end

theorem run_le_k {A : Asm} {O O' : Oracle} {P P' : Program} (hP : SameDefs P P') : ∀ (k : Nat) (n : Int),
    n.toNat ≤ k → (∀ m ≤ n, OrLe O O' P P' m) →
    ∀ env e, Le (run false A O P n env e) (run true A O' P' n env e)
  | 0, n, hk, h => fun env e => run_le_step hP (fun hn => absurd hk (by omega)) (h n (Int.le_refl _)) e env
  | k + 1, n, hk, h => fun env e =>
    run_le_step hP (fun _ => run_le_k hP k (n - 1) (by omega) fun m hm => h m (by omega))
      (h n (Int.le_refl _)) e env

/-- `runStage` with calls of uninterpreted functions that run out of fuel. -/
def trunStage : Nat → Oracle
  | 0 => runOracle fun _ _ _ _ _ => .OutOfFuel
  | k + 1 => runOracle fun P fuel f tps vs => runCall false yesAsm (trunStage k) P fuel f tps [] vs

theorem runOracle_le {C C' : Program → Int → Id → List Ty → List Value → Result Value} {P P' : Program} {n : Int}
    (hP : SameDefs P P') (hc : ∀ f tps vs, Le (C P n f tps vs) (C' P' n f tps vs)) :
    OrLe (runOracle C) (runOracle C') P P' n := by
  have hs : ∀ c, sort_equality P c = sort_equality P' c := by
    cases P; cases P'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hP
    exact fun _ => rfl
  have hk : ∀ eq t xs ys, keysCover eq P t xs ys = keysCover eq P' t xs ys := by
    cases P; cases P'
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hP
    exact fun _ _ _ _ => rfl
  have hv := rveq_le hs hk hc
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, hv, fun xs v => contains_le hv v xs, fun xs ys => subsetOf_le hv ys xs,
    fun xs v => bagGet_le hv v xs, fun xs k d => mapGet_le hv k d xs⟩

theorem trunStage_le {P P' : Program} (hP : SameDefs P P') : ∀ (k : Nat) (n : Int),
    OrLe (trunStage k) (runStage k) P P' n
  | 0, _ => runOracle_le hP fun _ _ _ => .refl _
  | k + 1, n => runOracle_le hP fun f tps vs =>
    runCall_step hP (fun _ => run_le_k hP _ (n - 1) (Nat.le_refl _) fun m _ => trunStage_le hP k m) f tps [] vs

/-- As `runs`, where a call of an uninterpreted function runs out of fuel. -/
def truns (P : Program) (k : Nat) (vs : List Binding) (e : Expr) : Result Value :=
  run false noAsm (trunStage (k + 1)) P k (.Env [] vs) e

/-- As `runsApply`, where a call of an uninterpreted function runs out of fuel. -/
def trunsApply (P : Program) (k : Nat) (f : Value) (vs : List Value) : Result Value :=
  runApply false noAsm (trunStage (k + 1)) P k f vs

theorem le_trans {α : Type} {x y z : Result α} (h : Le x y) (h' : Le y z) : Le x z := by
  rcases h with h | rfl
  · exact .inl h
  · exact h'

/-- What `truns` finds is what the semantics gives with at least as much fuel, whatever the interpretations of
the uninterpreted functions, its oracle and the truth of its quantifiers. -/
theorem truns_le {O : Oracle} (hO : O.Sound) (A : Asm) {P P' : Program} (hP : SameDefs P P') {k : Nat} {n : Int}
    (hn : k ≤ n) (vs : List Binding) (e : Expr) : Le (truns P k vs e) (fevalA A noGraph O P' n (.Env [] vs) e) :=
  le_trans (run_le_k hP _ _ (Nat.le_refl _) (fun m _ => trunStage_le hP _ m) _ _) (runs_le hO A hn vs e)

/-- As `truns_le`, of applications. -/
theorem trunsApply_le {O : Oracle} (hO : O.Sound) (A : Asm) {P P' : Program} (hP : SameDefs P P') {k : Nat}
    {n : Int} (hn : k ≤ n) (f : Value) (vs : List Value) :
    Le (trunsApply P k f vs) (fapplyA A noGraph O P' n f vs) :=
  le_trans (runApply_step (fun _ => run_le_k hP _ _ (Nat.le_refl _) fun m _ => trunStage_le hP _ m) f vs)
    (runsApply_le hO A hn f vs)

/-- The equality of values that `trunStage` finds is that of the semantics. -/
theorem truns_value_eq {O : Oracle} (hO : O.Sound) {P P' : Program} (hP : SameDefs P P') {k : Nat}
    (a b : Value) : Le ((trunStage (k + 1)).value_eq P k a b) (O.value_eq P' k a b) :=
  runs_value_eq hO (P := P') a b ▸ (trunStage_le hP (k + 1) k).ve a b

end Inox.Run
