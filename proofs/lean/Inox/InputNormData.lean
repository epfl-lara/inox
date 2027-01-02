/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormCtrl
public import Inox.Joined.BoolInv
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormCtrl

@[expose] public section

/-!
# The simulation of the data and of equality

The operations on tuples, datatypes, sets, bags and maps build their results of the parts of
their operands, and compare values with the oracle: where the oracle answers about rewritten
values as about the values (`NormResp`), they give on the rewritten operands the rewriting of
their results, and their results are good where their operands are. Each construct of the
language that builds or inspects such data, and equality, is then simulated (`SimAt`) when its
operands are. The construction of a value of a datatype with an invariant calls the invariant,
which is simulated where calls are (`CallAt`), and the application of a map gives a value of the
map, where the oracle's `map_get` gives one (`MapGetIn`, which a sound oracle meets).
-/

namespace Inox.InputNorm
open Inox.Semantics

section Values
variable {f : Expr → Expr} {Good : Expr → Prop}

/-- The rewriting of an entry of a bag. -/
def normE (f : Expr → Expr) : BagEntry → BagEntry
  | .BagEntry v n => .BagEntry (normV f v) n

/-- The rewriting of an entry of a map. -/
def normME (f : Expr → Expr) : MapEntry → MapEntry
  | .MapEntry k v => .MapEntry (normV f k) (normV f v)

theorem normBag_eq : ∀ (es : List BagEntry), normBag f es = es.map (normE f)
  | [] => rfl
  | .BagEntry _ _ :: es => by simp only [normBag, List.map_cons, normE, normBag_eq es]

theorem normMap_eq : ∀ (es : List MapEntry), normMap f es = es.map (normME f)
  | [] => rfl
  | .MapEntry _ _ :: es => by simp only [normMap, List.map_cons, normME, normMap_eq es]

theorem wfvs_iff : ∀ {xs : List Value}, WFVs Good xs ↔ ∀ x ∈ xs, WFV Good x
  | [] => by simp [WFVs]
  | x :: xs => by simp [WFVs, wfvs_iff (xs := xs)]

/-- The element of an entry of a bag. -/
def bkey : BagEntry → Value
  | .BagEntry v _ => v

theorem wfbag_iff : ∀ {es : List BagEntry}, WFBag Good es ↔ ∀ e ∈ es, WFV Good (bkey e)
  | [] => by simp [WFBag]
  | .BagEntry _ _ :: es => by simp [WFBag, bkey, wfbag_iff (es := es)]

/-- That the key and the value of an entry of a map are good. -/
def WFME (Good : Expr → Prop) : MapEntry → Prop
  | .MapEntry k v => WFV Good k ∧ WFV Good v

theorem wfmap_iff : ∀ {es : List MapEntry}, WFMap Good es ↔ ∀ e ∈ es, WFME Good e
  | [] => by simp [WFMap]
  | .MapEntry _ _ :: es => by simp [WFMap, WFME, wfmap_iff (es := es), and_assoc]

mutual
theorem cf_norm : ∀ (v : Value), contains_function (normV f v) = contains_function v
  | .TupleV xs => by simp only [normV, contains_function, acf_norm xs]
  | .ClosureV _ _ _ => by simp only [normV, contains_function]
  | .SetV _ xs => by simp only [normV, contains_function, acf_norm xs]
  | .BagV _ es => by simp only [normV, contains_function, acfb_norm es]
  | .MapV _ _ es d => by simp only [normV, contains_function, acfm_norm es, cf_norm d]
  | .ADTV _ _ xs => by simp only [normV, contains_function, acf_norm xs]
  | .PropV _ _ => by simp only [normV, contains_function]
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ => rfl

theorem acf_norm : ∀ (xs : List Value), any_contains_function (normVs f xs) = any_contains_function xs
  | [] => rfl
  | x :: xs => by simp only [normVs, any_contains_function, cf_norm x, acf_norm xs]

theorem acfb_norm : ∀ (es : List BagEntry),
    any_contains_function_bag (normBag f es) = any_contains_function_bag es
  | [] => rfl
  | .BagEntry x _ :: es => by
    simp only [normBag, any_contains_function_bag, cf_norm x, acfb_norm es]

theorem acfm_norm : ∀ (es : List MapEntry),
    any_contains_function_map (normMap f es) = any_contains_function_map es
  | [] => rfl
  | .MapEntry k v :: es => by
    simp only [normMap, any_contains_function_map, cf_norm k, cf_norm v, acfm_norm es]
end

theorem without_functions_norm : ∀ (xs : List Value),
    without_functions (normVs f xs) = normVs f (without_functions xs)
  | [] => rfl
  | x :: xs => by
    simp only [normVs, without_functions, cf_norm]
    split <;> simp only [normVs, without_functions_norm xs]

end Values

/-! ## The operations on rewritten values -/

section Ops
variable {f : Expr → Expr} {Good : Expr → Prop} {O : Oracle} {P : Program} {fuel : Int}

theorem set_insert_norm (hN : NormResp f O P) {xs ys : List Value} {v : Value}
    (h : set_insert O P fuel xs v = .Ok ys) :
    set_insert O (normP f P) fuel (normVs f xs) (normV f v) = .Ok (normVs f ys) := by
  unfold set_insert at h ⊢
  rw [cf_norm]
  by_cases hc : contains_function v = true
  · simp only [hc, ↓reduceDIte, Result.Ok.injEq] at h ⊢
    subst h; rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte] at h ⊢
    rcases hs : O.set_contains P fuel (without_functions xs) v with b | _ | _ <;>
      simp only [hs, reduceCtorEq] at h
    rw [without_functions_norm, hN.set_contains _ _ _ _ hs]
    simp only
    by_cases hb : b = true
    · simp only [hb, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; rfl

theorem set_insert_mem {xs ys : List Value} {v : Value} (h : set_insert O P fuel xs v = .Ok ys) :
    ∀ y ∈ ys, y = v ∨ y ∈ xs := by
  unfold set_insert at h
  split at h
  · cases h; intro y hy; simpa using hy
  · split at h
    · split at h
      · cases h; exact fun y hy => .inr hy
      · cases h; intro y hy; simpa using hy
    · cases h
    · cases h

theorem set_insert_all_norm (hN : NormResp f O P) : ∀ {vs xs ys : List Value},
    set_insert_all O P fuel xs vs = .Ok ys →
    set_insert_all O (normP f P) fuel (normVs f xs) (normVs f vs) = .Ok (normVs f ys)
  | [], xs, ys, h => by simp only [set_insert_all, Result.Ok.injEq] at h ⊢; subst h; rfl
  | v :: vs, xs, ys, h => by
    simp only [set_insert_all] at h
    simp only [normVs, set_insert_all]
    rcases hs : set_insert O P fuel xs v with zs | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rw [set_insert_norm hN hs]
    exact set_insert_all_norm hN h

theorem set_insert_all_mem : ∀ {vs xs ys : List Value}, set_insert_all O P fuel xs vs = .Ok ys →
    ∀ y ∈ ys, y ∈ vs ∨ y ∈ xs
  | [], xs, ys, h => by
    simp only [set_insert_all, Result.Ok.injEq] at h; subst h; exact fun y hy => .inr hy
  | v :: vs, xs, ys, h => by
    simp only [set_insert_all] at h
    rcases hs : set_insert O P fuel xs v with zs | _ | _ <;> simp only [hs, reduceCtorEq] at h
    intro y hy
    rcases set_insert_all_mem h y hy with h1 | h1
    · exact .inl (List.mem_cons_of_mem _ h1)
    · rcases set_insert_mem hs y h1 with rfl | h2
      · exact .inl List.mem_cons_self
      · exact .inr h2

theorem set_filter_norm (hN : NormResp f O P) (keep : Bool) {ys : List Value} :
    ∀ {xs zs : List Value}, set_filter O P fuel xs ys keep = .Ok zs →
    set_filter O (normP f P) fuel (normVs f xs) (normVs f ys) keep = .Ok (normVs f zs)
  | [], zs, h => by simp only [set_filter, Result.Ok.injEq] at h ⊢; subst h; rfl
  | x :: xs, zs, h => by
    simp only [set_filter] at h
    simp only [normVs, set_filter]
    rcases hs : O.set_contains P fuel ys x with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rcases hr : set_filter O P fuel xs ys keep with ws | _ | _ <;>
      simp only [hr, reduceCtorEq] at h
    rw [hN.set_contains _ _ _ _ hs, set_filter_norm hN keep hr]
    simp only
    by_cases hb : b = keep
    · simp only [hb, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; rfl
    · simp only [hb, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; rfl

theorem set_filter_mem (keep : Bool) {ys : List Value} : ∀ {xs zs : List Value},
    set_filter O P fuel xs ys keep = .Ok zs → ∀ z ∈ zs, z ∈ xs
  | [], zs, h => by
    simp only [set_filter, Result.Ok.injEq] at h; subst h; intro z hz; cases hz
  | x :: xs, zs, h => by
    simp only [set_filter] at h
    rcases hs : O.set_contains P fuel ys x with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rcases hr : set_filter O P fuel xs ys keep with ws | _ | _ <;>
      simp only [hr, reduceCtorEq] at h
    intro z hz
    split at h
    · cases h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (set_filter_mem keep hr z hz)
    · cases h
      exact List.mem_cons_of_mem _ (set_filter_mem keep hr z hz)

theorem bag_remove_norm (hN : NormResp f O P) {v : Value} : ∀ {xs ys : List BagEntry},
    bag_remove O P fuel xs v = .Ok ys →
    bag_remove O (normP f P) fuel (normBag f xs) (normV f v) = .Ok (normBag f ys)
  | [], ys, h => by simp only [bag_remove, Result.Ok.injEq] at h ⊢; subst h; rfl
  | .BagEntry x n :: xs, ys, h => by
    simp only [bag_remove] at h
    simp only [normBag, bag_remove]
    rcases hs : O.value_eq P fuel x v with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rw [hN.value_eq _ _ _ _ hs]
    simp only
    by_cases hb : b = true
    · simp only [hb, ↓reduceDIte] at h ⊢
      exact bag_remove_norm hN h
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte] at h ⊢
      rcases hr : bag_remove O P fuel xs v with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
      simp only [Result.Ok.injEq] at h
      subst h
      rw [bag_remove_norm hN hr]
      rfl

theorem bag_remove_mem {v : Value} : ∀ {xs ys : List BagEntry},
    bag_remove O P fuel xs v = .Ok ys → ∀ e ∈ ys, e ∈ xs
  | [], ys, h => by simp only [bag_remove, Result.Ok.injEq] at h; subst h; intro e he; cases he
  | .BagEntry x n :: xs, ys, h => by
    simp only [bag_remove] at h
    rcases hs : O.value_eq P fuel x v with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    intro e he
    split at h
    · exact List.mem_cons_of_mem _ (bag_remove_mem h e he)
    · rcases hr : bag_remove O P fuel xs v with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
      simp only [Result.Ok.injEq] at h
      subst h
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (bag_remove_mem hr e he)

theorem bag_set_norm (hN : NormResp f O P) {xs ys : List BagEntry} {v : Value} {n : Int}
    (h : bag_set O P fuel xs v n = .Ok ys) :
    bag_set O (normP f P) fuel (normBag f xs) (normV f v) n = .Ok (normBag f ys) := by
  unfold bag_set at h ⊢
  rcases hr : bag_remove O P fuel xs v with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
  rw [bag_remove_norm hN hr]
  simp only
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte, Result.Ok.injEq] at h ⊢
    subst h; rfl
  · simp only [hn, ↓reduceDIte, Result.Ok.injEq] at h ⊢
    subst h; rfl

theorem bag_set_mem {xs ys : List BagEntry} {v : Value} {n : Int}
    (h : bag_set O P fuel xs v n = .Ok ys) : ∀ e ∈ ys, bkey e = v ∨ e ∈ xs := by
  unfold bag_set at h
  rcases hr : bag_remove O P fuel xs v with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
  intro e he
  split at h
  · simp only [Result.Ok.injEq] at h
    subst h
    rcases List.mem_cons.mp he with rfl | he
    · exact .inl rfl
    · exact .inr (bag_remove_mem hr e he)
  · simp only [Result.Ok.injEq] at h
    subst h
    exact .inr (bag_remove_mem hr e he)

theorem bag_add_all_norm (hN : NormResp f O P) : ∀ {xs acc ys : List BagEntry},
    bag_add_all O P fuel acc xs = .Ok ys →
    bag_add_all O (normP f P) fuel (normBag f acc) (normBag f xs) = .Ok (normBag f ys)
  | [], acc, ys, h => by simp only [bag_add_all, Result.Ok.injEq] at h ⊢; subst h; rfl
  | .BagEntry x n :: xs, acc, ys, h => by
    simp only [bag_add_all] at h
    simp only [normBag, bag_add_all]
    rcases hg : O.bag_get P fuel acc x with m | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hs : bag_set O P fuel acc x (m + n) with ws | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rw [hN.bag_get _ _ _ _ hg]
    simp only
    rw [bag_set_norm hN hs]
    exact bag_add_all_norm hN h

theorem bag_add_all_mem : ∀ {xs acc ys : List BagEntry}, bag_add_all O P fuel acc xs = .Ok ys →
    ∀ e ∈ ys, (∃ e' ∈ xs, bkey e = bkey e') ∨ e ∈ acc
  | [], acc, ys, h => by
    simp only [bag_add_all, Result.Ok.injEq] at h; subst h; exact fun e he => .inr he
  | .BagEntry x n :: xs, acc, ys, h => by
    simp only [bag_add_all] at h
    rcases hg : O.bag_get P fuel acc x with m | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hs : bag_set O P fuel acc x (m + n) with ws | _ | _ <;> simp only [hs, reduceCtorEq] at h
    intro e he
    rcases bag_add_all_mem h e he with ⟨e', h1, h2⟩ | h1
    · exact .inl ⟨e', List.mem_cons_of_mem _ h1, h2⟩
    · rcases bag_set_mem hs e h1 with h2 | h2
      · exact .inl ⟨_, List.mem_cons_self, h2⟩
      · exact .inr h2

theorem bag_merge_norm (hN : NormResp f O P) (op : BagOp) {ys : List BagEntry} :
    ∀ {xs acc zs : List BagEntry}, bag_merge O P fuel op acc xs ys = .Ok zs →
    bag_merge O (normP f P) fuel op (normBag f acc) (normBag f xs) (normBag f ys) =
      .Ok (normBag f zs)
  | [], acc, zs, h => by simp only [bag_merge, Result.Ok.injEq] at h ⊢; subst h; rfl
  | .BagEntry x n :: xs, acc, zs, h => by
    simp only [bag_merge] at h
    simp only [normBag, bag_merge]
    rcases hg : O.bag_get P fuel ys x with m | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hs : bag_set O P fuel acc x (bag_combine op n m) with ws | _ | _ <;>
      simp only [hs, reduceCtorEq] at h
    rw [hN.bag_get _ _ _ _ hg]
    simp only
    rw [bag_set_norm hN hs]
    exact bag_merge_norm hN op h

theorem bag_merge_mem (op : BagOp) {ys : List BagEntry} : ∀ {xs acc zs : List BagEntry},
    bag_merge O P fuel op acc xs ys = .Ok zs →
    ∀ e ∈ zs, (∃ e' ∈ xs, bkey e = bkey e') ∨ e ∈ acc
  | [], acc, zs, h => by
    simp only [bag_merge, Result.Ok.injEq] at h; subst h; exact fun e he => .inr he
  | .BagEntry x n :: xs, acc, zs, h => by
    simp only [bag_merge] at h
    rcases hg : O.bag_get P fuel ys x with m | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hs : bag_set O P fuel acc x (bag_combine op n m) with ws | _ | _ <;>
      simp only [hs, reduceCtorEq] at h
    intro e he
    rcases bag_merge_mem op h e he with ⟨e', h1, h2⟩ | h1
    · exact .inl ⟨e', List.mem_cons_of_mem _ h1, h2⟩
    · rcases bag_set_mem hs e h1 with h2 | h2
      · exact .inl ⟨_, List.mem_cons_self, h2⟩
      · exact .inr h2

theorem map_remove_norm (hN : NormResp f O P) {k : Value} : ∀ {xs ys : List MapEntry},
    map_remove O P fuel xs k = .Ok ys →
    map_remove O (normP f P) fuel (normMap f xs) (normV f k) = .Ok (normMap f ys)
  | [], ys, h => by simp only [map_remove, Result.Ok.injEq] at h ⊢; subst h; rfl
  | .MapEntry x v :: xs, ys, h => by
    simp only [map_remove] at h
    simp only [normMap, map_remove]
    rcases hs : O.value_eq P fuel x k with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rw [hN.value_eq _ _ _ _ hs]
    simp only
    by_cases hb : b = true
    · simp only [hb, ↓reduceDIte] at h ⊢
      exact map_remove_norm hN h
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte] at h ⊢
      rcases hr : map_remove O P fuel xs k with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
      simp only [Result.Ok.injEq] at h
      subst h
      rw [map_remove_norm hN hr]
      rfl

theorem map_remove_mem {k : Value} : ∀ {xs ys : List MapEntry},
    map_remove O P fuel xs k = .Ok ys → ∀ e ∈ ys, e ∈ xs
  | [], ys, h => by simp only [map_remove, Result.Ok.injEq] at h; subst h; intro e he; cases he
  | .MapEntry x v :: xs, ys, h => by
    simp only [map_remove] at h
    rcases hs : O.value_eq P fuel x k with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    intro e he
    split at h
    · exact List.mem_cons_of_mem _ (map_remove_mem h e he)
    · rcases hr : map_remove O P fuel xs k with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
      simp only [Result.Ok.injEq] at h
      subst h
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (map_remove_mem hr e he)

theorem map_put_norm (hN : NormResp f O P) {xs ys : List MapEntry} {k v : Value}
    (h : map_put O P fuel xs k v = .Ok ys) :
    map_put O (normP f P) fuel (normMap f xs) (normV f k) (normV f v) = .Ok (normMap f ys) := by
  unfold map_put at h ⊢
  rcases hr : map_remove O P fuel xs k with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
  rw [map_remove_norm hN hr]
  simp only [Result.Ok.injEq] at h ⊢
  subst h; rfl

theorem map_put_mem {xs ys : List MapEntry} {k v : Value} (h : map_put O P fuel xs k v = .Ok ys) :
    ∀ e ∈ ys, e = .MapEntry k v ∨ e ∈ xs := by
  unfold map_put at h
  rcases hr : map_remove O P fuel xs k with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
  simp only [Result.Ok.injEq] at h
  subst h
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact .inl rfl
  · exact .inr (map_remove_mem hr e he)

theorem map_without_norm (hN : NormResp f O P) {ks : List Value} : ∀ {xs ys : List MapEntry},
    map_without O P fuel xs ks = .Ok ys →
    map_without O (normP f P) fuel (normMap f xs) (normVs f ks) = .Ok (normMap f ys)
  | [], ys, h => by simp only [map_without, Result.Ok.injEq] at h ⊢; subst h; rfl
  | .MapEntry k v :: xs, ys, h => by
    simp only [map_without] at h
    simp only [normMap, map_without]
    rcases hs : O.set_contains P fuel ks k with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rcases hr : map_without O P fuel xs ks with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
    rw [hN.set_contains _ _ _ _ hs, map_without_norm hN hr]
    simp only
    by_cases hb : b = true
    · simp only [hb, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; rfl

theorem map_without_mem {ks : List Value} : ∀ {xs ys : List MapEntry},
    map_without O P fuel xs ks = .Ok ys → ∀ e ∈ ys, e ∈ xs
  | [], ys, h => by simp only [map_without, Result.Ok.injEq] at h; subst h; intro e he; cases he
  | .MapEntry k v :: xs, ys, h => by
    simp only [map_without] at h
    rcases hs : O.set_contains P fuel ks k with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rcases hr : map_without O P fuel xs ks with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
    intro e he
    split at h
    · cases h; exact List.mem_cons_of_mem _ (map_without_mem hr e he)
    · cases h
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (map_without_mem hr e he)

/-- The oracle's `map_get` gives the default or the value of an entry. -/
def MapGetIn (O : Oracle) : Prop :=
  ∀ P fuel es k d r, O.map_get P fuel es k d = .Ok r → r = d ∨ ∃ k', MapEntry.MapEntry k' r ∈ es

theorem mapGetIn_of_sound (hO : O.SoundRest) : MapGetIn O := by
  intro P fuel es k d
  induction es with
  | nil => intro r h; rw [hO.map_get] at h; cases h; exact .inl rfl
  | cons e es ih =>
    intro r h
    cases e with
    | MapEntry x v =>
      rw [hO.map_get] at h
      simp only at h
      rcases hs : O.value_eq P fuel x k with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
      split at h
      · cases h; exact .inr ⟨x, List.mem_cons_self⟩
      · rcases ih r h with h1 | ⟨k', h1⟩
        · exact .inl h1
        · exact .inr ⟨k', List.mem_cons_of_mem _ h1⟩

theorem map_get_wf (hM : MapGetIn O) {es : List MapEntry} {k d r : Value}
    (h : O.map_get P fuel es k d = .Ok r) (hes : WFMap Good es) (hd : WFV Good d) :
    WFV Good r := by
  rcases hM _ _ _ _ _ _ h with rfl | ⟨k', hk⟩
  · exact hd
  · exact ((wfmap_iff.mp hes) _ hk).2

theorem map_take_norm (hN : NormResp f O P) {xs : List MapEntry} {d : Value} :
    ∀ {ks : List Value} {acc ys : List MapEntry}, map_take O P fuel acc ks xs d = .Ok ys →
    map_take O (normP f P) fuel (normMap f acc) (normVs f ks) (normMap f xs) (normV f d) =
      .Ok (normMap f ys)
  | [], acc, ys, h => by simp only [map_take, Result.Ok.injEq] at h ⊢; subst h; rfl
  | k :: ks, acc, ys, h => by
    simp only [map_take] at h
    simp only [normVs, map_take]
    rcases hg : O.map_get P fuel xs k d with v | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hp : map_put O P fuel acc k v with ws | _ | _ <;> simp only [hp, reduceCtorEq] at h
    rw [hN.map_get _ _ _ _ _ hg]
    simp only
    rw [map_put_norm hN hp]
    exact map_take_norm hN h

theorem map_take_wf (hM : MapGetIn O) {xs : List MapEntry} {d : Value} (hxs : WFMap Good xs)
    (hd : WFV Good d) : ∀ {ks : List Value} {acc ys : List MapEntry}, WFVs Good ks →
    WFMap Good acc → map_take O P fuel acc ks xs d = .Ok ys → WFMap Good ys
  | [], acc, ys, _, hacc, h => by
    simp only [map_take, Result.Ok.injEq] at h; subst h; exact hacc
  | k :: ks, acc, ys, hks, hacc, h => by
    simp only [map_take] at h
    simp only [WFVs] at hks
    rcases hg : O.map_get P fuel xs k d with v | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hp : map_put O P fuel acc k v with ws | _ | _ <;> simp only [hp, reduceCtorEq] at h
    refine map_take_wf hM hxs hd hks.2 ?_ h
    refine wfmap_iff.mpr fun e he => ?_
    rcases map_put_mem hp e he with rfl | he
    · exact ⟨hks.1, map_get_wf hM hg hxs hd⟩
    · exact (wfmap_iff.mp hacc) e he

theorem nth_norm : ∀ {vs : List Value} {i : Int} {v : Value}, nth vs i = .Ok v →
    nth (normVs f vs) i = .Ok (normV f v) ∧ v ∈ vs
  | [], _, _, h => by simp [nth] at h
  | x :: xs, i, v, h => by
    simp only [nth] at h
    simp only [normVs, nth]
    by_cases hi : i = 1
    · simp only [hi, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨rfl, List.mem_cons_self⟩
    · simp only [hi, ↓reduceDIte] at h ⊢
      obtain ⟨h1, h2⟩ := nth_norm h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem select_field_norm {sel : Id} : ∀ {fields : List Param} {vs : List Value} {v : Value},
    select_field fields vs sel = .Ok v → select_field fields (normVs f vs) sel = .Ok (normV f v) ∧ v ∈ vs
  | [], _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, h => by simp [select_field] at h
  | .Param g _ :: fs, x :: xs, v, h => by
    simp only [select_field] at h
    simp only [normVs, select_field]
    by_cases hg : g = sel
    · simp only [hg, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨rfl, List.mem_cons_self⟩
    · simp only [hg, ↓reduceDIte] at h ⊢
      obtain ⟨h1, h2⟩ := select_field_norm h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

end Ops

/-! ## The congruences -/

section Cong
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}
  {fuel : Int}

variable (f Good As As' O P) in
/-- The pairs of a bag or a map, their keys and their values simulated one by one. -/
def SimPairs (fuel : Int) : List ExprPair → List ExprPair → Prop
  | [], [] => True
  | .ExprPair a b :: ps, .ExprPair a' b' :: ps' =>
    SimAt f Good As As' O P fuel a a' ∧ SimAt f Good As As' O P fuel b b' ∧
      SimPairs fuel ps ps'
  | _, _ => False

theorem env_types_norm (env : Env) : env_types (normEnv f env) = env_types env := by
  cases env; rfl

theorem sim_set {a a' : Expr} (ha : SimAt f Good As As' O P fuel a a') {env : Env} {s : Value}
    (he : WFEnv Good env) (h : feval_setA As noGraph O P fuel env a = .Ok s) :
    ∃ t xs, s = .SetV t xs ∧ WFVs Good xs ∧
      feval_setA As' noGraph O (normP f P) fuel (normEnv f env) a' = .Ok (.SetV t (normVs f xs)) := by
  rw [feval_setA] at h
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv, reduceCtorEq] at h
  obtain ⟨w1, e1⟩ := ha env w he hv
  cases w <;> simp only [reduceCtorEq, Result.Ok.injEq] at h
  subst h
  exact ⟨_, _, rfl, w1, by rw [feval_setA, e1]; rfl⟩

theorem sim_bag {a a' : Expr} (ha : SimAt f Good As As' O P fuel a a') {env : Env} {s : Value}
    (he : WFEnv Good env) (h : feval_bagA As noGraph O P fuel env a = .Ok s) :
    ∃ t xs, s = .BagV t xs ∧ WFBag Good xs ∧
      feval_bagA As' noGraph O (normP f P) fuel (normEnv f env) a' = .Ok (.BagV t (normBag f xs)) := by
  rw [feval_bagA] at h
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv, reduceCtorEq] at h
  obtain ⟨w1, e1⟩ := ha env w he hv
  cases w <;> simp only [reduceCtorEq, Result.Ok.injEq] at h
  subst h
  exact ⟨_, _, rfl, w1, by rw [feval_bagA, e1]; rfl⟩

theorem sim_int {a a' : Expr} (ha : SimAt f Good As As' O P fuel a a') {env : Env} {n : Int}
    (he : WFEnv Good env) (h : feval_intA As noGraph O P fuel env a = .Ok n) :
    feval_intA As' noGraph O (normP f P) fuel (normEnv f env) a' = .Ok n := by
  rw [feval_intA] at h
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv, reduceCtorEq] at h
  obtain ⟨_, e1⟩ := ha env w he hv
  cases w <;> simp only [reduceCtorEq, Result.Ok.injEq] at h
  subst h
  rw [feval_intA, e1]; rfl

theorem scong_Equals (hN : NormResp f O P) {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.Equals a b) (.Equals a' b') := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hq : O.value_eq P fuel x y with r | _ | _ <;>
    simp only [hq, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨-, e1⟩ := ha env x he hx
  obtain ⟨-, e2⟩ := hb env y he hy
  refine ⟨trivial, ?_⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only
  rw [hN.value_eq _ _ _ _ hq]
  rfl

theorem scong_Tuple {es es' : List Expr} (hs : SimsAt f Good As As' O P fuel es es') :
    SimAt f Good As As' O P fuel (.Tuple es) (.Tuple es') := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : feval_listA As noGraph O P fuel env es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨w, e⟩ := hs env xs he hx
  exact ⟨w, by rw [fevalA, e]; rfl⟩

theorem scong_TupleSelect (i : Int) {a a' : Expr} (ha : SimAt f Good As As' O P fuel a a') :
    SimAt f Good As As' O P fuel (.TupleSelect a i) (.TupleSelect a' i) := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  obtain ⟨w, e⟩ := ha env x he hx
  cases x <;> simp only [reduceCtorEq] at h
  rename_i vs
  obtain ⟨e2, hm⟩ := nth_norm (f := f) h
  refine ⟨(wfvs_iff.mp w) _ hm, ?_⟩
  rw [fevalA, e]
  exact e2

theorem scong_FiniteSet (hN : NormResp f O P) (t : Ty) {es es' : List Expr}
    (hs : SimsAt f Good As As' O P fuel es es') :
    SimAt f Good As As' O P fuel (.FiniteSet es t) (.FiniteSet es' t) := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : feval_listA As noGraph O P fuel env es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq] at h
  rcases hz : set_insert_all O P fuel [] xs with zs | _ | _ <;>
    simp only [hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨w, e⟩ := hs env xs he hx
  refine ⟨wfvs_iff.mpr fun z hz' => ?_, ?_⟩
  · rcases set_insert_all_mem hz z hz' with h1 | h1
    · exact (wfvs_iff.mp w) z h1
    · cases h1
  · rw [fevalA, e]
    simp only
    rw [show ([] : List Value) = normVs f [] from rfl, set_insert_all_norm hN hz, env_types_norm]
    rfl

theorem scong_SetAdd (hN : NormResp f O P) {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.SetAdd a b) (.SetAdd a' b') := by
  intro env v he h
  rw [fevalA] at h
  rcases hs : feval_setA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  obtain ⟨t, xs, rfl, w1, e1⟩ := sim_set ha he hs
  rcases hz : set_insert O P fuel xs y with zs | _ | _ <;>
    simp only [set_elems, hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨w2, e2⟩ := hb env y he hy
  refine ⟨wfvs_iff.mpr fun z hz' => ?_, ?_⟩
  · rcases set_insert_mem hz z hz' with rfl | h1
    · exact w2
    · exact (wfvs_iff.mp w1) z h1
  · rw [fevalA, e1]
    simp only
    rw [e2]
    simp only [set_elems]
    rw [set_insert_norm hN hz]
    rfl

theorem scong_ElementOfSet (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.ElementOfSet a b) (.ElementOfSet a' b') := by
  intro env v he h
  rw [fevalA] at h
  rcases hy : fevalA As noGraph O P fuel env a with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hs : feval_setA As noGraph O P fuel env b with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  obtain ⟨t, xs, rfl, -, e2⟩ := sim_set hb he hs
  rcases hq : O.set_contains P fuel xs y with r | _ | _ <;>
    simp only [set_elems, hq, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨-, e1⟩ := ha env y he hy
  refine ⟨trivial, ?_⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [set_elems]
  rw [hN.set_contains _ _ _ _ hq]
  rfl

theorem scong_SubsetOf (hN : NormResp f O P) {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.SubsetOf a b) (.SubsetOf a' b') := by
  intro env v he h
  rw [fevalA] at h
  rcases hs : feval_setA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hu : feval_setA As noGraph O P fuel env b with u | _ | _ <;> simp only [hu, reduceCtorEq] at h
  obtain ⟨t, xs, rfl, -, e1⟩ := sim_set ha he hs
  obtain ⟨t', ys, rfl, -, e2⟩ := sim_set hb he hu
  rcases hq : O.subset P fuel xs ys with r | _ | _ <;>
    simp only [set_elems, hq, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  refine ⟨trivial, ?_⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [set_elems]
  rw [hN.subset _ _ _ _ hq]
  rfl

/-- The operations that combine two sets into one of the elements that a list operation gives. -/
theorem scong_setop {C : Expr → Expr → Expr}
    {op : Oracle → Program → List Value → List Value → Result (List Value)}
    (hC : ∀ B Q env a b, fevalA B noGraph O Q fuel env (C a b) =
      (match feval_setA B noGraph O Q fuel env a with
      | .Ok s => (match feval_setA B noGraph O Q fuel env b with
        | .Ok u => (match op O Q (set_elems s) (set_elems u) with
          | .Ok zs => .Ok (set_with s zs)
          | .Stuck => .Stuck
          | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel))
    (hop : ∀ xs ys zs, op O P xs ys = .Ok zs →
      op O (normP f P) (normVs f xs) (normVs f ys) = .Ok (normVs f zs))
    (hmem : ∀ xs ys zs, op O P xs ys = .Ok zs → ∀ z ∈ zs, z ∈ xs ∨ z ∈ ys)
    {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (C a b) (C a' b') := by
  intro env v he h
  rw [hC] at h
  rcases hs : feval_setA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hu : feval_setA As noGraph O P fuel env b with u | _ | _ <;> simp only [hu, reduceCtorEq] at h
  obtain ⟨t, xs, rfl, w1, e1⟩ := sim_set ha he hs
  obtain ⟨t', ys, rfl, w2, e2⟩ := sim_set hb he hu
  rcases hz : op O P xs ys with zs | _ | _ <;>
    simp only [set_elems, hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  refine ⟨wfvs_iff.mpr fun z hz' => ?_, ?_⟩
  · rcases hmem _ _ _ hz z hz' with h1 | h1
    · exact (wfvs_iff.mp w1) z h1
    · exact (wfvs_iff.mp w2) z h1
  · rw [hC, e1, e2]
    simp only [set_elems]
    rw [hop _ _ _ hz]
    rfl

theorem scong_SetIntersection (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.SetIntersection a b) (.SetIntersection a' b') :=
  scong_setop (op := fun O Q xs ys => set_filter O Q fuel xs ys true) (fun _ _ _ _ _ => by rw [fevalA]; rfl)
    (fun _ _ _ h => set_filter_norm hN true h) (fun _ _ _ h z hz => .inl (set_filter_mem true h z hz))
    ha hb

theorem scong_SetDifference (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.SetDifference a b) (.SetDifference a' b') :=
  scong_setop (op := fun O Q xs ys => set_filter O Q fuel xs ys false) (fun _ _ _ _ _ => by rw [fevalA]; rfl)
    (fun _ _ _ h => set_filter_norm hN false h)
    (fun _ _ _ h z hz => .inl (set_filter_mem false h z hz)) ha hb

theorem scong_SetUnion (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.SetUnion a b) (.SetUnion a' b') :=
  scong_setop (op := fun O Q xs ys => set_insert_all O Q fuel xs ys)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl) (fun _ _ _ h => set_insert_all_norm hN h)
    (fun _ _ _ h z hz => (set_insert_all_mem h z hz).symm) ha hb

theorem scong_ADT (hI : InvsBoolP P) (hc : CallAt f Good As As' O P fuel) (k : Id) (tps : List Ty)
    {es es' : List Expr} (hs : SimsAt f Good As As' O P fuel es es') :
    SimAt f Good As As' O P fuel (.ADT k tps es) (.ADT k tps es') := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : feval_listA As noGraph O P fuel env es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq] at h
  obtain ⟨w, e⟩ := hs env xs he hx
  rw [fevalA, e]
  simp only
  cases P with
  | Program fs cs ss is eq ft =>
    simp only [fconstructA] at h
    simp only [normP, fconstructA, env_types_norm]
    rcases hk : lookup_ctor cs k with kc | _ | _ <;> simp only [hk, reduceCtorEq] at h
    cases kc with
    | Constructor _ srt _ =>
      simp only at h ⊢
      rcases hl : lookup_sort ss srt with so | _ | _ <;> simp only [hl, reduceCtorEq] at h
      rcases so with ⟨_, _, _ | g, _⟩
      · simp only [Result.Ok.injEq] at h ⊢
        subst h
        exact ⟨w, rfl⟩
      · simp only at h ⊢
        rcases hi : fcallA As noGraph O (.Program fs cs ss is eq ft) fuel g tps (env_types env)
            [.ADTV k (erase_all (O.resolve_all (env_types env) tps)) xs] with r | _ | _ <;>
          simp only [hi, reduceCtorEq] at h
        obtain ⟨-, e2⟩ := hc _ _ _ _ _ (show WFVs Good
          [Value.ADTV k (erase_all (O.resolve_all (env_types env) tps)) xs] from ⟨w, trivial⟩) hi
        simp only [normP] at e2
        have e3 : normVs f [Value.ADTV k (erase_all (O.resolve_all (env_types env) tps)) xs] =
            [.ADTV k (erase_all (O.resolve_all (env_types env) tps)) (normVs f xs)] := rfl
        rw [e3] at e2
        obtain ⟨b, rfl⟩ := Inox.Joined.boolInv_fcall (fun _ _ => rfl)
          (Inox.Joined.invsBool_lookup hI hl) hi
        rw [e2]
        cases b <;> simp only [reduceCtorEq, Result.Ok.injEq, normV] at h ⊢
        subst h
        exact ⟨w, rfl⟩

theorem scong_ADTSelector (sel : Id) {a a' : Expr} (ha : SimAt f Good As As' O P fuel a a') :
    SimAt f Good As As' O P fuel (.ADTSelector a sel) (.ADTSelector a' sel) := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  obtain ⟨w, e⟩ := ha env x he hx
  rw [fevalA, e]
  cases x <;> simp only [reduceCtorEq] at h
  rename_i k _ vs
  cases P with
  | Program fs cs ss is eq ft =>
    simp only at h
    simp only [normP, normV]
    rcases hk : lookup_ctor cs k with kc | _ | _ <;> simp only [hk, reduceCtorEq] at h
    cases kc with
    | Constructor _ _ fields =>
      simp only at h ⊢
      obtain ⟨e2, hm⟩ := select_field_norm (f := f) h
      exact ⟨(wfvs_iff.mp w) _ hm, e2⟩

theorem bag_entries_sim (hN : NormResp f O P) {env : Env} (he : WFEnv Good env) :
    ∀ {es es' : List ExprPair}, SimPairs f Good As As' O P fuel es es' →
    ∀ {acc ys : List BagEntry}, WFBag Good acc →
      feval_bag_entriesA As noGraph O P fuel env acc es = .Ok ys →
      WFBag Good ys ∧ feval_bag_entriesA As' noGraph O (normP f P) fuel (normEnv f env)
        (normBag f acc) es' = .Ok (normBag f ys)
  | [], [], _, acc, ys, hacc, h => by
    rw [feval_bag_entriesA.eq_def] at h
    simp only [Result.Ok.injEq] at h
    subst h
    exact ⟨hacc, by rw [feval_bag_entriesA.eq_def]⟩
  | .ExprPair a b :: es, .ExprPair a' b' :: es', ⟨ha, hb, hs⟩, acc, ys, hacc, h => by
    rw [feval_bag_entriesA.eq_def] at h
    simp only at h
    rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
    rcases hn : feval_intA As noGraph O P fuel env b with n | _ | _ <;>
      simp only [hn, reduceCtorEq] at h
    rcases hz : bag_set O P fuel acc x n with zs | _ | _ <;> simp only [hz, reduceCtorEq] at h
    obtain ⟨w1, e1⟩ := ha env x he hx
    have hzs : WFBag Good zs := wfbag_iff.mpr fun z hz' => by
      rcases bag_set_mem hz z hz' with h1 | h1
      · rw [h1]; exact w1
      · exact (wfbag_iff.mp hacc) z h1
    obtain ⟨w2, e2⟩ := bag_entries_sim hN he hs hzs h
    refine ⟨w2, ?_⟩
    rw [feval_bag_entriesA.eq_def]
    simp only
    rw [e1]
    simp only
    rw [sim_int hb he hn]
    simp only
    rw [bag_set_norm hN hz]
    exact e2
  | [], p :: _, hs, _, _, _, _ => by cases p; simp only [SimPairs] at hs
  | p :: _, [], hs, _, _, _, _ => by cases p; simp only [SimPairs] at hs

theorem scong_FiniteBag (hN : NormResp f O P) (t : Ty) {es es' : List ExprPair}
    (hs : SimPairs f Good As As' O P fuel es es') :
    SimAt f Good As As' O P fuel (.FiniteBag es t) (.FiniteBag es' t) := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : feval_bag_entriesA As noGraph O P fuel env [] es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨w, e⟩ := bag_entries_sim hN he hs (acc := []) trivial hx
  refine ⟨w, ?_⟩
  rw [fevalA, show ([] : List BagEntry) = normBag f [] from rfl, e, env_types_norm]
  rfl

theorem scong_BagAdd (hN : NormResp f O P) {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.BagAdd a b) (.BagAdd a' b') := by
  intro env v he h
  rw [fevalA] at h
  rcases hs : feval_bagA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  obtain ⟨t, xs, rfl, w1, e1⟩ := sim_bag ha he hs
  rcases hg : O.bag_get P fuel xs y with n | _ | _ <;>
    simp only [bag_entries, hg, reduceCtorEq] at h
  rcases hz : bag_set O P fuel xs y (n + 1) with zs | _ | _ <;>
    simp only [hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨w2, e2⟩ := hb env y he hy
  refine ⟨wfbag_iff.mpr fun z hz' => ?_, ?_⟩
  · rcases bag_set_mem hz z hz' with h1 | h1
    · rw [h1]; exact w2
    · exact (wfbag_iff.mp w1) z h1
  · rw [fevalA, e1]
    simp only
    rw [e2]
    simp only [bag_entries]
    rw [hN.bag_get _ _ _ _ hg]
    simp only
    rw [bag_set_norm hN hz]
    rfl

theorem scong_MultiplicityInBag (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.MultiplicityInBag a b) (.MultiplicityInBag a' b') := by
  intro env v he h
  rw [fevalA] at h
  rcases hy : fevalA As noGraph O P fuel env a with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hs : feval_bagA As noGraph O P fuel env b with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  obtain ⟨t, xs, rfl, -, e2⟩ := sim_bag hb he hs
  rcases hg : O.bag_get P fuel xs y with n | _ | _ <;>
    simp only [bag_entries, hg, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨-, e1⟩ := ha env y he hy
  refine ⟨trivial, ?_⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [bag_entries]
  rw [hN.bag_get _ _ _ _ hg]
  rfl

/-- The operations that combine two bags into one of the entries that a list operation gives. -/
theorem scong_bagop {C : Expr → Expr → Expr}
    {op : Oracle → Program → List BagEntry → List BagEntry → Result (List BagEntry)}
    (hC : ∀ B Q env a b, fevalA B noGraph O Q fuel env (C a b) =
      (match feval_bagA B noGraph O Q fuel env a with
      | .Ok s => (match feval_bagA B noGraph O Q fuel env b with
        | .Ok u => (match op O Q (bag_entries s) (bag_entries u) with
          | .Ok zs => .Ok (bag_with s zs)
          | .Stuck => .Stuck
          | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel))
    (hop : ∀ xs ys zs, op O P xs ys = .Ok zs →
      op O (normP f P) (normBag f xs) (normBag f ys) = .Ok (normBag f zs))
    (hmem : ∀ xs ys zs, op O P xs ys = .Ok zs → ∀ z ∈ zs,
      (∃ z' ∈ xs, bkey z = bkey z') ∨ (∃ z' ∈ ys, bkey z = bkey z'))
    {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (C a b) (C a' b') := by
  intro env v he h
  rw [hC] at h
  rcases hs : feval_bagA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hu : feval_bagA As noGraph O P fuel env b with u | _ | _ <;> simp only [hu, reduceCtorEq] at h
  obtain ⟨t, xs, rfl, w1, e1⟩ := sim_bag ha he hs
  obtain ⟨t', ys, rfl, w2, e2⟩ := sim_bag hb he hu
  rcases hz : op O P xs ys with zs | _ | _ <;>
    simp only [bag_entries, hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  refine ⟨wfbag_iff.mpr fun z hz' => ?_, ?_⟩
  · rcases hmem _ _ _ hz z hz' with ⟨z', h1, h2⟩ | ⟨z', h1, h2⟩
    · rw [h2]; exact (wfbag_iff.mp w1) z' h1
    · rw [h2]; exact (wfbag_iff.mp w2) z' h1
  · rw [hC, e1, e2]
    simp only [bag_entries]
    rw [hop _ _ _ hz]
    rfl

theorem scong_BagUnion (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.BagUnion a b) (.BagUnion a' b') :=
  scong_bagop (op := fun O Q xs ys => bag_add_all O Q fuel xs ys)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl) (fun _ _ _ h => bag_add_all_norm hN h)
    (fun _ _ _ h z hz => by
      rcases bag_add_all_mem h z hz with h1 | h1
      · exact .inr h1
      · exact .inl ⟨z, h1, rfl⟩) ha hb

theorem bag_merge_op_mem (op : BagOp) {xs ys zs : List BagEntry}
    (h : bag_merge O P fuel op [] xs ys = .Ok zs) : ∀ z ∈ zs,
      (∃ z' ∈ xs, bkey z = bkey z') ∨ (∃ z' ∈ ys, bkey z = bkey z') := by
  intro z hz
  rcases bag_merge_mem op h z hz with h1 | h1
  · exact .inl h1
  · cases h1

theorem scong_BagIntersection (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.BagIntersection a b) (.BagIntersection a' b') :=
  scong_bagop (op := fun O Q xs ys => bag_merge O Q fuel .IntersectionOp [] xs ys)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl) (fun _ _ _ h => bag_merge_norm hN _ (acc := []) h)
    (fun _ _ _ h => bag_merge_op_mem _ h) ha hb

theorem scong_BagDifference (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.BagDifference a b) (.BagDifference a' b') :=
  scong_bagop (op := fun O Q xs ys => bag_merge O Q fuel .DifferenceOp [] xs ys)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl) (fun _ _ _ h => bag_merge_norm hN _ (acc := []) h)
    (fun _ _ _ h => bag_merge_op_mem _ h) ha hb

theorem map_entries_sim (hN : NormResp f O P) {env : Env} (he : WFEnv Good env) :
    ∀ {es es' : List ExprPair}, SimPairs f Good As As' O P fuel es es' →
    ∀ {acc ys : List MapEntry}, WFMap Good acc →
      feval_map_entriesA As noGraph O P fuel env acc es = .Ok ys →
      WFMap Good ys ∧ feval_map_entriesA As' noGraph O (normP f P) fuel (normEnv f env)
        (normMap f acc) es' = .Ok (normMap f ys)
  | [], [], _, acc, ys, hacc, h => by
    rw [feval_map_entriesA.eq_def] at h
    simp only [Result.Ok.injEq] at h
    subst h
    exact ⟨hacc, by rw [feval_map_entriesA.eq_def]⟩
  | .ExprPair a b :: es, .ExprPair a' b' :: es', ⟨ha, hb, hs⟩, acc, ys, hacc, h => by
    rw [feval_map_entriesA.eq_def] at h
    simp only at h
    rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
    rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
    rcases hz : map_put O P fuel acc x y with zs | _ | _ <;> simp only [hz, reduceCtorEq] at h
    obtain ⟨w1, e1⟩ := ha env x he hx
    obtain ⟨w2, e2⟩ := hb env y he hy
    have hzs : WFMap Good zs := wfmap_iff.mpr fun z hz' => by
      rcases map_put_mem hz z hz' with rfl | h1
      · exact ⟨w1, w2⟩
      · exact (wfmap_iff.mp hacc) z h1
    obtain ⟨w3, e3⟩ := map_entries_sim hN he hs hzs h
    refine ⟨w3, ?_⟩
    rw [feval_map_entriesA.eq_def]
    simp only
    rw [e1]
    simp only
    rw [e2]
    simp only
    rw [map_put_norm hN hz]
    exact e3
  | [], p :: _, hs, _, _, _, _ => by cases p; simp only [SimPairs] at hs
  | p :: _, [], hs, _, _, _, _ => by cases p; simp only [SimPairs] at hs

theorem scong_FiniteMap (hN : NormResp f O P) (kt vt : Ty) {es es' : List ExprPair} {d d' : Expr}
    (hs : SimPairs f Good As As' O P fuel es es') (hd : SimAt f Good As As' O P fuel d d') :
    SimAt f Good As As' O P fuel (.FiniteMap es d kt vt) (.FiniteMap es' d' kt vt) := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : feval_map_entriesA As noGraph O P fuel env [] es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env d with y | _ | _ <;>
    simp only [hy, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨w1, e1⟩ := map_entries_sim hN he hs (acc := []) trivial hx
  obtain ⟨w2, e2⟩ := hd env y he hy
  refine ⟨⟨w1, w2⟩, ?_⟩
  rw [fevalA, show ([] : List MapEntry) = normMap f [] from rfl, e1]
  simp only
  rw [e2, env_types_norm]
  rfl

theorem scong_MapApply (hN : NormResp f O P) (hM : MapGetIn O) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.MapApply a b) (.MapApply a' b') := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  obtain ⟨w1, e1⟩ := ha env x he hx
  obtain ⟨-, e2⟩ := hb env y he hy
  cases x <;> simp only [reduceCtorEq] at h
  rename_i xs d
  obtain ⟨w1, w1'⟩ := w1
  refine ⟨map_get_wf hM h w1 w1', ?_⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [normV]
  exact hN.map_get _ _ _ _ _ h

theorem scong_MapUpdated (hN : NormResp f O P) {a a' b b' c c' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b')
    (hc : SimAt f Good As As' O P fuel c c') :
    SimAt f Good As As' O P fuel (.MapUpdated a b c) (.MapUpdated a' b' c') := by
  intro env v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hz : fevalA As noGraph O P fuel env c with z | _ | _ <;> simp only [hz, reduceCtorEq] at h
  obtain ⟨w1, e1⟩ := ha env x he hx
  obtain ⟨w2, e2⟩ := hb env y he hy
  obtain ⟨w3, e3⟩ := hc env z he hz
  cases x <;> simp only [reduceCtorEq] at h
  rename_i kt vt xs d
  rcases hp : map_put O P fuel xs y z with ys | _ | _ <;>
    simp only [hp, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨w1, w1'⟩ := w1
  refine ⟨⟨wfmap_iff.mpr fun e he' => ?_, w1'⟩, ?_⟩
  · rcases map_put_mem hp e he' with rfl | h1
    · exact ⟨w2, w3⟩
    · exact (wfmap_iff.mp w1) e h1
  · rw [fevalA, e1]
    simp only
    rw [e2]
    simp only
    rw [e3]
    simp only [normV]
    rw [map_put_norm hN hp]

theorem scong_MapMerge (hN : NormResp f O P) (hM : MapGetIn O) {a a' b b' c c' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b')
    (hc : SimAt f Good As As' O P fuel c c') :
    SimAt f Good As As' O P fuel (.MapMerge a b c) (.MapMerge a' b' c') := by
  intro env v he h
  rw [fevalA] at h
  rcases hs : feval_setA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hz : fevalA As noGraph O P fuel env c with z | _ | _ <;> simp only [hz, reduceCtorEq] at h
  obtain ⟨t, ks, rfl, w1, e1⟩ := sim_set ha he hs
  obtain ⟨w2, e2⟩ := hb env y he hy
  obtain ⟨w3, e3⟩ := hc env z he hz
  cases y <;> simp only [reduceCtorEq] at h
  rename_i xs d1
  cases z <;> simp only [reduceCtorEq] at h
  rename_i kt vt ys d2
  rcases hw : map_without O P fuel ys ks with rest | _ | _ <;>
    simp only [set_elems, hw, reduceCtorEq] at h
  rcases ht : map_take O P fuel rest ks xs d1 with zs | _ | _ <;>
    simp only [ht, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨w2, w2'⟩ := w2
  obtain ⟨w3, w3'⟩ := w3
  have hrest : WFMap Good rest :=
    wfmap_iff.mpr fun e he' => (wfmap_iff.mp w3) e (map_without_mem hw e he')
  refine ⟨⟨map_take_wf hM w2 w2' w1 hrest ht, w3'⟩, ?_⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only
  rw [e3]
  simp only [normV, set_elems]
  rw [map_without_norm hN hw]
  simp only
  rw [map_take_norm hN ht]

end Cong

end Inox.InputNorm
