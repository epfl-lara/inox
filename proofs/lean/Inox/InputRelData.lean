/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelSim
public import Inox.Joined.BoolInv
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormOps
import all Inox.InputRel
import all Inox.InputRelSim

@[expose] public section

/-!
# The simulation of the data and of equality up to a relation

The operations on tuples, datatypes, sets, bags and maps build their results of the parts of
their operands, and compare values with the oracle: where the oracle answers about related values
as about the values (`RespR`), they give on related operands related results. Each construct of
the language that builds or inspects such data, and equality, is then simulated up to the relation
(`SimR`) when its operands are: the port of `Inox/InputNormData.lean`. The construction of a value
of a datatype with an invariant calls the invariant, which is simulated where calls are (`CallR`),
in programs of the same constructors and sorts (`ProgR`). The application of a map needs nothing
more: `RespR` gives a related value of the map, where `NormResp` gave the rewriting of the value
and asked apart that it be good (`MapGetIn`).
-/

namespace Inox.InputNorm
open Inox.Semantics

section Values
variable {R : Expr → Expr → Prop}

mutual
theorem cf_r : ∀ {v v' : Value}, RV R v v' → contains_function v' = contains_function v
  | _, _, .scalar _ => rfl
  | _, _, .tuple h => by simp only [contains_function, acf_r h]
  | _, _, .closure _ _ => rfl
  | _, _, .set h => by simp only [contains_function, acf_r h]
  | _, _, .bag h => by simp only [contains_function, acfb_r h]
  | _, _, .map h1 h2 => by simp only [contains_function, acfm_r h1, cf_r h2]
  | _, _, .adt h => by simp only [contains_function, acf_r h]
  | _, _, .prop _ _ => rfl

theorem acf_r : ∀ {xs xs' : List Value}, RVs R xs xs' →
    any_contains_function xs' = any_contains_function xs
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [any_contains_function, cf_r h, acf_r hs]

theorem acfb_r : ∀ {es es' : List BagEntry}, RBag R es es' →
    any_contains_function_bag es' = any_contains_function_bag es
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [any_contains_function_bag, cf_r h, acfb_r hs]

theorem acfm_r : ∀ {es es' : List MapEntry}, RMap R es es' →
    any_contains_function_map es' = any_contains_function_map es
  | _, _, .nil => rfl
  | _, _, .cons h1 h2 hs => by
    simp only [any_contains_function_map, cf_r h1, cf_r h2, acfm_r hs]
end

theorem without_functions_r : ∀ {xs xs' : List Value}, RVs R xs xs' →
    RVs R (without_functions xs) (without_functions xs')
  | _, _, .nil => .nil
  | _, _, .cons h hs => by
    simp only [without_functions, cf_r h]
    split
    · exact without_functions_r hs
    · exact .cons h (without_functions_r hs)

theorem RV.set_inv {t : Ty} {xs : List Value} {w : Value} (h : RV R (.SetV t xs) w) :
    ∃ ys, w = .SetV t ys ∧ RVs R xs ys := by
  cases h with
  | scalar hs => simp only [Scalar, Bool.false_eq_true] at hs
  | set h => exact ⟨_, rfl, h⟩

theorem RV.bag_inv {t : Ty} {xs : List BagEntry} {w : Value} (h : RV R (.BagV t xs) w) :
    ∃ ys, w = .BagV t ys ∧ RBag R xs ys := by
  cases h with
  | scalar hs => simp only [Scalar, Bool.false_eq_true] at hs
  | bag h => exact ⟨_, rfl, h⟩

theorem RV.map_inv {k u : Ty} {xs : List MapEntry} {d w : Value} (h : RV R (.MapV k u xs d) w) :
    ∃ ys e, w = .MapV k u ys e ∧ RMap R xs ys ∧ RV R d e := by
  cases h with
  | scalar hs => simp only [Scalar, Bool.false_eq_true] at hs
  | map h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

theorem RV.tuple_inv {xs : List Value} {w : Value} (h : RV R (.TupleV xs) w) :
    ∃ ys, w = .TupleV ys ∧ RVs R xs ys := by
  cases h with
  | scalar hs => simp only [Scalar, Bool.false_eq_true] at hs
  | tuple h => exact ⟨_, rfl, h⟩

theorem RV.adt_inv {c : Id} {tps : List Ty} {xs : List Value} {w : Value}
    (h : RV R (.ADTV c tps xs) w) : ∃ ys, w = .ADTV c tps ys ∧ RVs R xs ys := by
  cases h with
  | scalar hs => simp only [Scalar, Bool.false_eq_true] at hs
  | adt h => exact ⟨_, rfl, h⟩

end Values

/-! ## The operations on related values -/

section Ops
variable {R : Expr → Expr → Prop} {O : Oracle} {P P' : Program} {fuel : Int}

theorem set_insert_r (hN : RespR R O P P') {xs xs' ys : List Value} {v v' : Value}
    (hxs : RVs R xs xs') (hv : RV R v v') (h : set_insert O P fuel xs v = .Ok ys) :
    ∃ ys', set_insert O P' fuel xs' v' = .Ok ys' ∧ RVs R ys ys' := by
  unfold set_insert at h ⊢
  rw [cf_r hv]
  by_cases hc : contains_function v = true
  · simp only [hc, ↓reduceDIte, Result.Ok.injEq] at h ⊢
    subst h; exact ⟨_, rfl, .cons hv hxs⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte] at h ⊢
    rcases hs : O.set_contains P fuel (without_functions xs) v with b | _ | _ <;>
      simp only [hs, reduceCtorEq] at h
    rw [hN.set_contains _ _ _ _ _ _ (without_functions_r hxs) hv hs]
    simp only
    by_cases hb : b = true
    · simp only [hb, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨_, rfl, hxs⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨_, rfl, .cons hv hxs⟩

theorem set_insert_all_r (hN : RespR R O P P') : ∀ {vs vs' xs xs' ys : List Value},
    RVs R vs vs' → RVs R xs xs' → set_insert_all O P fuel xs vs = .Ok ys →
    ∃ ys', set_insert_all O P' fuel xs' vs' = .Ok ys' ∧ RVs R ys ys'
  | [], _, xs, xs', ys, .nil, hxs, h => by
    simp only [set_insert_all, Result.Ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, hxs⟩
  | v :: vs, _, xs, xs', ys, .cons hv hvs, hxs, h => by
    simp only [set_insert_all] at h ⊢
    rcases hs : set_insert O P fuel xs v with zs | _ | _ <;> simp only [hs, reduceCtorEq] at h
    obtain ⟨zs', e, hz⟩ := set_insert_r hN hxs hv hs
    rw [e]
    exact set_insert_all_r hN hvs hz h

theorem set_filter_r (hN : RespR R O P P') (keep : Bool) {ys ys' : List Value}
    (hys : RVs R ys ys') : ∀ {xs xs' zs : List Value}, RVs R xs xs' →
    set_filter O P fuel xs ys keep = .Ok zs →
    ∃ zs', set_filter O P' fuel xs' ys' keep = .Ok zs' ∧ RVs R zs zs'
  | [], _, zs, .nil, h => by
    simp only [set_filter, Result.Ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, .nil⟩
  | x :: xs, _, zs, .cons hx hxs, h => by
    simp only [set_filter] at h ⊢
    rcases hs : O.set_contains P fuel ys x with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rcases hr : set_filter O P fuel xs ys keep with ws | _ | _ <;>
      simp only [hr, reduceCtorEq] at h
    obtain ⟨ws', e, hw⟩ := set_filter_r hN keep hys hxs hr
    rw [hN.set_contains _ _ _ _ _ _ hys hx hs, e]
    simp only
    by_cases hb : b = keep
    · simp only [hb, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨_, rfl, .cons hx hw⟩
    · simp only [hb, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨_, rfl, hw⟩

theorem bag_remove_r (hN : RespR R O P P') {v v' : Value} (hv : RV R v v') :
    ∀ {xs xs' ys : List BagEntry}, RBag R xs xs' → bag_remove O P fuel xs v = .Ok ys →
    ∃ ys', bag_remove O P' fuel xs' v' = .Ok ys' ∧ RBag R ys ys'
  | [], _, ys, .nil, h => by
    simp only [bag_remove, Result.Ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, .nil⟩
  | .BagEntry x n :: xs, _, ys, .cons hx hxs, h => by
    simp only [bag_remove] at h ⊢
    rcases hs : O.value_eq P fuel x v with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rw [hN.value_eq _ _ _ _ _ _ hx hv hs]
    simp only
    by_cases hb : b = true
    · simp only [hb, ↓reduceDIte] at h ⊢
      exact bag_remove_r hN hv hxs h
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte] at h ⊢
      rcases hr : bag_remove O P fuel xs v with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
      simp only [Result.Ok.injEq] at h
      subst h
      obtain ⟨ws', e, hw⟩ := bag_remove_r hN hv hxs hr
      rw [e]
      exact ⟨_, rfl, .cons hx hw⟩

theorem bag_set_r (hN : RespR R O P P') {xs xs' ys : List BagEntry} {v v' : Value} {n : Int}
    (hxs : RBag R xs xs') (hv : RV R v v') (h : bag_set O P fuel xs v n = .Ok ys) :
    ∃ ys', bag_set O P' fuel xs' v' n = .Ok ys' ∧ RBag R ys ys' := by
  unfold bag_set at h ⊢
  rcases hr : bag_remove O P fuel xs v with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
  obtain ⟨ws', e, hw⟩ := bag_remove_r hN hv hxs hr
  rw [e]
  simp only
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte, Result.Ok.injEq] at h ⊢
    subst h; exact ⟨_, rfl, .cons hv hw⟩
  · simp only [hn, ↓reduceDIte, Result.Ok.injEq] at h ⊢
    subst h; exact ⟨_, rfl, hw⟩

theorem bag_add_all_r (hN : RespR R O P P') : ∀ {xs xs' acc acc' ys : List BagEntry},
    RBag R xs xs' → RBag R acc acc' → bag_add_all O P fuel acc xs = .Ok ys →
    ∃ ys', bag_add_all O P' fuel acc' xs' = .Ok ys' ∧ RBag R ys ys'
  | [], _, acc, _, ys, .nil, hacc, h => by
    simp only [bag_add_all, Result.Ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, hacc⟩
  | .BagEntry x n :: xs, _, acc, _, ys, .cons hx hxs, hacc, h => by
    simp only [bag_add_all] at h ⊢
    rcases hg : O.bag_get P fuel acc x with m | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hs : bag_set O P fuel acc x (m + n) with ws | _ | _ <;>
      simp only [hs, reduceCtorEq] at h
    rw [hN.bag_get _ _ _ _ _ _ hacc hx hg]
    simp only
    obtain ⟨ws', e, hw⟩ := bag_set_r hN hacc hx hs
    rw [e]
    exact bag_add_all_r hN hxs hw h

theorem bag_merge_r (hN : RespR R O P P') (op : BagOp) {ys ys' : List BagEntry}
    (hys : RBag R ys ys') : ∀ {xs xs' acc acc' zs : List BagEntry},
    RBag R xs xs' → RBag R acc acc' → bag_merge O P fuel op acc xs ys = .Ok zs →
    ∃ zs', bag_merge O P' fuel op acc' xs' ys' = .Ok zs' ∧ RBag R zs zs'
  | [], _, acc, _, zs, .nil, hacc, h => by
    simp only [bag_merge, Result.Ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, hacc⟩
  | .BagEntry x n :: xs, _, acc, _, zs, .cons hx hxs, hacc, h => by
    simp only [bag_merge] at h ⊢
    rcases hg : O.bag_get P fuel ys x with m | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hs : bag_set O P fuel acc x (bag_combine op n m) with ws | _ | _ <;>
      simp only [hs, reduceCtorEq] at h
    rw [hN.bag_get _ _ _ _ _ _ hys hx hg]
    simp only
    obtain ⟨ws', e, hw⟩ := bag_set_r hN hacc hx hs
    rw [e]
    exact bag_merge_r hN op hys hxs hw h

theorem map_remove_r (hN : RespR R O P P') {k k' : Value} (hk : RV R k k') :
    ∀ {xs xs' ys : List MapEntry}, RMap R xs xs' → map_remove O P fuel xs k = .Ok ys →
    ∃ ys', map_remove O P' fuel xs' k' = .Ok ys' ∧ RMap R ys ys'
  | [], _, ys, .nil, h => by
    simp only [map_remove, Result.Ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, .nil⟩
  | .MapEntry x v :: xs, _, ys, .cons hx hv hxs, h => by
    simp only [map_remove] at h ⊢
    rcases hs : O.value_eq P fuel x k with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rw [hN.value_eq _ _ _ _ _ _ hx hk hs]
    simp only
    by_cases hb : b = true
    · simp only [hb, ↓reduceDIte] at h ⊢
      exact map_remove_r hN hk hxs h
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte] at h ⊢
      rcases hr : map_remove O P fuel xs k with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
      simp only [Result.Ok.injEq] at h
      subst h
      obtain ⟨ws', e, hw⟩ := map_remove_r hN hk hxs hr
      rw [e]
      exact ⟨_, rfl, .cons hx hv hw⟩

theorem map_put_r (hN : RespR R O P P') {xs xs' ys : List MapEntry} {k k' v v' : Value}
    (hxs : RMap R xs xs') (hk : RV R k k') (hv : RV R v v') (h : map_put O P fuel xs k v = .Ok ys) :
    ∃ ys', map_put O P' fuel xs' k' v' = .Ok ys' ∧ RMap R ys ys' := by
  unfold map_put at h ⊢
  rcases hr : map_remove O P fuel xs k with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
  obtain ⟨ws', e, hw⟩ := map_remove_r hN hk hxs hr
  rw [e]
  simp only [Result.Ok.injEq] at h ⊢
  subst h; exact ⟨_, rfl, .cons hk hv hw⟩

theorem map_without_r (hN : RespR R O P P') {ks ks' : List Value} (hks : RVs R ks ks') :
    ∀ {xs xs' ys : List MapEntry}, RMap R xs xs' → map_without O P fuel xs ks = .Ok ys →
    ∃ ys', map_without O P' fuel xs' ks' = .Ok ys' ∧ RMap R ys ys'
  | [], _, ys, .nil, h => by
    simp only [map_without, Result.Ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, .nil⟩
  | .MapEntry k v :: xs, _, ys, .cons hk hv hxs, h => by
    simp only [map_without] at h ⊢
    rcases hs : O.set_contains P fuel ks k with b | _ | _ <;> simp only [hs, reduceCtorEq] at h
    rcases hr : map_without O P fuel xs ks with ws | _ | _ <;> simp only [hr, reduceCtorEq] at h
    obtain ⟨ws', e, hw⟩ := map_without_r hN hks hxs hr
    rw [hN.set_contains _ _ _ _ _ _ hks hk hs, e]
    simp only
    by_cases hb : b = true
    · simp only [hb, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨_, rfl, hw⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨_, rfl, .cons hk hv hw⟩

theorem map_take_r (hN : RespR R O P P') {xs xs' : List MapEntry} {d d' : Value}
    (hxs : RMap R xs xs') (hd : RV R d d') : ∀ {ks ks' : List Value} {acc acc' ys : List MapEntry},
    RVs R ks ks' → RMap R acc acc' → map_take O P fuel acc ks xs d = .Ok ys →
    ∃ ys', map_take O P' fuel acc' ks' xs' d' = .Ok ys' ∧ RMap R ys ys'
  | [], _, acc, _, ys, .nil, hacc, h => by
    simp only [map_take, Result.Ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, hacc⟩
  | k :: ks, _, acc, _, ys, .cons hk hks, hacc, h => by
    simp only [map_take] at h ⊢
    rcases hg : O.map_get P fuel xs k d with v | _ | _ <;> simp only [hg, reduceCtorEq] at h
    rcases hp : map_put O P fuel acc k v with ws | _ | _ <;> simp only [hp, reduceCtorEq] at h
    obtain ⟨v', e1, hv⟩ := hN.map_get _ _ _ _ _ _ _ _ hxs hk hd hg
    rw [e1]
    simp only
    obtain ⟨ws', e2, hw⟩ := map_put_r hN hacc hk hv hp
    rw [e2]
    exact map_take_r hN hxs hd hks hw h

theorem nth_r : ∀ {vs vs' : List Value} {i : Int} {v : Value}, RVs R vs vs' → nth vs i = .Ok v →
    ∃ v', nth vs' i = .Ok v' ∧ RV R v v'
  | [], _, _, _, .nil, h => by simp [nth] at h
  | x :: xs, _, i, v, .cons hx hxs, h => by
    simp only [nth] at h ⊢
    by_cases hi : i = 1
    · simp only [hi, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨_, rfl, hx⟩
    · simp only [hi, ↓reduceDIte] at h ⊢
      exact nth_r hxs h

theorem select_field_r {sel : Id} : ∀ {fields : List Param} {vs vs' : List Value} {v : Value},
    RVs R vs vs' → select_field fields vs sel = .Ok v →
    ∃ v', select_field fields vs' sel = .Ok v' ∧ RV R v v'
  | [], _, _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, .nil, h => by simp [select_field] at h
  | .Param g _ :: fs, x :: xs, _, v, .cons hx hxs, h => by
    simp only [select_field] at h ⊢
    by_cases hg : g = sel
    · simp only [hg, ↓reduceDIte, Result.Ok.injEq] at h ⊢
      subst h; exact ⟨_, rfl, hx⟩
    · simp only [hg, ↓reduceDIte] at h ⊢
      exact select_field_r hxs h

end Ops

/-! ## The congruences -/

section Cong
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program} {fuel : Int}

variable (R As As' O P P') in
/-- The pairs of a bag or a map, their keys and their values simulated one by one. -/
def SimPairsR (fuel : Int) : List ExprPair → List ExprPair → Prop
  | [], [] => True
  | .ExprPair a b :: ps, .ExprPair a' b' :: ps' =>
    SimR R As As' O P P' fuel a a' ∧ SimR R As As' O P P' fuel b b' ∧ SimPairsR fuel ps ps'
  | _, _ => False

theorem simR_set {a a' : Expr} (ha : SimR R As As' O P P' fuel a a') {env env' : Env} {s : Value}
    (he : REnv R env env') (h : feval_setA As noGraph O P fuel env a = .Ok s) :
    ∃ t xs ys, s = .SetV t xs ∧ RVs R xs ys ∧
      feval_setA As' noGraph O P' fuel env' a' = .Ok (.SetV t ys) := by
  rw [feval_setA] at h
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv, reduceCtorEq] at h
  obtain ⟨w', e1, hw⟩ := ha env env' w he hv
  cases w <;> simp only [reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨ys, rfl, hys⟩ := hw.set_inv
  exact ⟨_, _, _, rfl, hys, by rw [feval_setA, e1]⟩

theorem simR_bag {a a' : Expr} (ha : SimR R As As' O P P' fuel a a') {env env' : Env} {s : Value}
    (he : REnv R env env') (h : feval_bagA As noGraph O P fuel env a = .Ok s) :
    ∃ t xs ys, s = .BagV t xs ∧ RBag R xs ys ∧
      feval_bagA As' noGraph O P' fuel env' a' = .Ok (.BagV t ys) := by
  rw [feval_bagA] at h
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv, reduceCtorEq] at h
  obtain ⟨w', e1, hw⟩ := ha env env' w he hv
  cases w <;> simp only [reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨ys, rfl, hys⟩ := hw.bag_inv
  exact ⟨_, _, _, rfl, hys, by rw [feval_bagA, e1]⟩

theorem simR_int {a a' : Expr} (ha : SimR R As As' O P P' fuel a a') {env env' : Env} {n : Int}
    (he : REnv R env env') (h : feval_intA As noGraph O P fuel env a = .Ok n) :
    feval_intA As' noGraph O P' fuel env' a' = .Ok n := by
  rw [feval_intA] at h
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv, reduceCtorEq] at h
  obtain ⟨w', e1, hw⟩ := ha env env' w he hv
  cases w <;> simp only [reduceCtorEq, Result.Ok.injEq] at h
  subst h
  rw [feval_intA, e1, hw.of_scalar rfl]

theorem rcong_Equals (hN : RespR R O P P') {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.Equals a b) (.Equals a' b') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hq : O.value_eq P fuel x y with r | _ | _ <;>
    simp only [hq, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨x', e1, r1⟩ := ha env env' x he hx
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  refine ⟨_, ?_, .scalar rfl⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only
  rw [hN.value_eq _ _ _ _ _ _ r1 r2 hq]

theorem rcong_Tuple {es es' : List Expr} (hs : SimsR R As As' O P P' fuel es es') :
    SimR R As As' O P P' fuel (.Tuple es) (.Tuple es') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : feval_listA As noGraph O P fuel env es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨xs', e, r⟩ := hs env env' xs he hx
  exact ⟨_, by rw [fevalA, e], .tuple r⟩

theorem rcong_TupleSelect (i : Int) {a a' : Expr} (ha : SimR R As As' O P P' fuel a a') :
    SimR R As As' O P P' fuel (.TupleSelect a i) (.TupleSelect a' i) := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  obtain ⟨x', e, r⟩ := ha env env' x he hx
  cases x <;> simp only [reduceCtorEq] at h
  obtain ⟨ys, rfl, hys⟩ := r.tuple_inv
  obtain ⟨v', e2, hv⟩ := nth_r hys h
  exact ⟨v', by rw [fevalA, e]; exact e2, hv⟩

theorem rcong_FiniteSet (hN : RespR R O P P') (t : Ty) {es es' : List Expr}
    (hs : SimsR R As As' O P P' fuel es es') :
    SimR R As As' O P P' fuel (.FiniteSet es t) (.FiniteSet es' t) := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : feval_listA As noGraph O P fuel env es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq] at h
  rcases hz : set_insert_all O P fuel [] xs with zs | _ | _ <;>
    simp only [hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨xs', e, r⟩ := hs env env' xs he hx
  obtain ⟨zs', e2, rz⟩ := set_insert_all_r hN r .nil hz
  refine ⟨_, ?_, .set rz⟩
  rw [fevalA, e]
  simp only
  rw [e2, he.types]

theorem rcong_SetAdd (hN : RespR R O P P') {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.SetAdd a b) (.SetAdd a' b') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hs : feval_setA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  obtain ⟨t, xs, xs', rfl, r1, e1⟩ := simR_set ha he hs
  rcases hz : set_insert O P fuel xs y with zs | _ | _ <;>
    simp only [set_elems, hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  obtain ⟨zs', e3, rz⟩ := set_insert_r hN r1 r2 hz
  refine ⟨_, ?_, .set rz⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [set_elems]
  rw [e3]
  rfl

theorem rcong_ElementOfSet (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.ElementOfSet a b) (.ElementOfSet a' b') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hy : fevalA As noGraph O P fuel env a with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hs : feval_setA As noGraph O P fuel env b with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  obtain ⟨t, xs, xs', rfl, r2, e2⟩ := simR_set hb he hs
  rcases hq : O.set_contains P fuel xs y with r | _ | _ <;>
    simp only [set_elems, hq, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨y', e1, r1⟩ := ha env env' y he hy
  refine ⟨_, ?_, .scalar rfl⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [set_elems]
  rw [hN.set_contains _ _ _ _ _ _ r2 r1 hq]

theorem rcong_SubsetOf (hN : RespR R O P P') {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.SubsetOf a b) (.SubsetOf a' b') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hs : feval_setA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hu : feval_setA As noGraph O P fuel env b with u | _ | _ <;> simp only [hu, reduceCtorEq] at h
  obtain ⟨t, xs, xs', rfl, r1, e1⟩ := simR_set ha he hs
  obtain ⟨t', ys, ys', rfl, r2, e2⟩ := simR_set hb he hu
  rcases hq : O.subset P fuel xs ys with r | _ | _ <;>
    simp only [set_elems, hq, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  refine ⟨_, ?_, .scalar rfl⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [set_elems]
  rw [hN.subset _ _ _ _ _ _ r1 r2 hq]

/-- The operations that combine two sets into one of the elements that a list operation gives. -/
theorem rcong_setop {C : Expr → Expr → Expr}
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
    (hop : ∀ xs xs' ys ys' zs, RVs R xs xs' → RVs R ys ys' → op O P xs ys = .Ok zs →
      ∃ zs', op O P' xs' ys' = .Ok zs' ∧ RVs R zs zs')
    {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (C a b) (C a' b') := by
  intro env env' v he h
  rw [hC] at h
  rcases hs : feval_setA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hu : feval_setA As noGraph O P fuel env b with u | _ | _ <;> simp only [hu, reduceCtorEq] at h
  obtain ⟨t, xs, xs', rfl, r1, e1⟩ := simR_set ha he hs
  obtain ⟨t', ys, ys', rfl, r2, e2⟩ := simR_set hb he hu
  rcases hz : op O P xs ys with zs | _ | _ <;>
    simp only [set_elems, hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨zs', e3, rz⟩ := hop _ _ _ _ _ r1 r2 hz
  refine ⟨_, ?_, .set rz⟩
  rw [hC, e1, e2]
  simp only [set_elems]
  rw [e3]
  rfl

theorem rcong_SetIntersection (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.SetIntersection a b) (.SetIntersection a' b') :=
  rcong_setop (op := fun O Q xs ys => set_filter O Q fuel xs ys true)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl)
    (fun _ _ _ _ _ r1 r2 h => set_filter_r hN true r2 r1 h) ha hb

theorem rcong_SetDifference (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.SetDifference a b) (.SetDifference a' b') :=
  rcong_setop (op := fun O Q xs ys => set_filter O Q fuel xs ys false)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl)
    (fun _ _ _ _ _ r1 r2 h => set_filter_r hN false r2 r1 h) ha hb

theorem rcong_SetUnion (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.SetUnion a b) (.SetUnion a' b') :=
  rcong_setop (op := fun O Q xs ys => set_insert_all O Q fuel xs ys)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl)
    (fun _ _ _ _ _ r1 r2 h => set_insert_all_r hN r2 r1 h) ha hb

theorem rcong_ADT (hP : ProgR R P P') (hI : InvsBoolP P) (hc : CallR R As As' O P P' fuel) (k : Id) (tps : List Ty)
    {es es' : List Expr} (hs : SimsR R As As' O P P' fuel es es') :
    SimR R As As' O P P' fuel (.ADT k tps es) (.ADT k tps es') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : feval_listA As noGraph O P fuel env es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq] at h
  obtain ⟨xs', e, r⟩ := hs env env' xs he hx
  rw [fevalA, e]
  simp only
  have hr : RVs R [Value.ADTV k (erase_all (O.resolve_all (env_types env) tps)) xs]
      [Value.ADTV k (erase_all (O.resolve_all (env_types env) tps)) xs'] := .cons (.adt r) .nil
  have hc' := hc
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
    obtain ⟨-, hcs, hss, -⟩ := hP
    subst hcs hss
    simp only [fconstructA] at h
    simp only [fconstructA, he.types]
    rcases hk : lookup_ctor cs' k with kc | _ | _ <;> simp only [hk, reduceCtorEq] at h
    cases kc with
    | Constructor _ srt _ =>
      simp only at h ⊢
      rcases hl : lookup_sort ss' srt with so | _ | _ <;> simp only [hl, reduceCtorEq] at h
      rcases so with ⟨_, _, _ | g, _⟩
      · simp only [Result.Ok.injEq] at h ⊢
        subst h
        exact ⟨_, rfl, .adt r⟩
      · simp only at h ⊢
        rcases hi : fcallA As noGraph O (.Program fs cs' ss' is eq ft) fuel g tps (env_types env)
            [.ADTV k (erase_all (O.resolve_all (env_types env) tps)) xs] with w | _ | _ <;>
          simp only [hi, reduceCtorEq] at h
        obtain ⟨w', e2, rw'⟩ := hc' _ _ _ _ _ _ hr hi
        rw [e2]
        obtain ⟨b, rfl⟩ := Inox.Joined.boolInv_fcall (fun _ _ => rfl)
          (Inox.Joined.invsBool_lookup hI hl) hi
        rw [rw'.bool]
        cases b <;> simp only [reduceCtorEq, Result.Ok.injEq] at h ⊢
        subst h
        exact ⟨_, rfl, .adt r⟩

theorem rcong_ADTSelector (hP : ProgR R P P') (sel : Id) {a a' : Expr}
    (ha : SimR R As As' O P P' fuel a a') :
    SimR R As As' O P P' fuel (.ADTSelector a sel) (.ADTSelector a' sel) := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  obtain ⟨x', e, r⟩ := ha env env' x he hx
  rw [fevalA, e]
  cases x <;> simp only [reduceCtorEq] at h
  obtain ⟨ys, rfl, hys⟩ := r.adt_inv
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
    obtain ⟨-, hcs, -⟩ := hP
    subst hcs
    simp only at h ⊢
    rename_i k _ _
    rcases hk : lookup_ctor cs' k with kc | _ | _ <;> simp only [hk, reduceCtorEq] at h
    cases kc with
    | Constructor _ _ fields =>
      simp only at h ⊢
      exact select_field_r hys h

theorem bag_entries_r (hN : RespR R O P P') {env env' : Env} (he : REnv R env env') :
    ∀ {es es' : List ExprPair}, SimPairsR R As As' O P P' fuel es es' →
    ∀ {acc acc' ys : List BagEntry}, RBag R acc acc' →
      feval_bag_entriesA As noGraph O P fuel env acc es = .Ok ys →
      ∃ ys', feval_bag_entriesA As' noGraph O P' fuel env' acc' es' = .Ok ys' ∧ RBag R ys ys'
  | [], [], _, acc, acc', ys, hacc, h => by
    rw [feval_bag_entriesA.eq_def] at h
    simp only [Result.Ok.injEq] at h
    subst h
    exact ⟨_, by rw [feval_bag_entriesA.eq_def], hacc⟩
  | .ExprPair a b :: es, .ExprPair a' b' :: es', ⟨ha, hb, hs⟩, acc, acc', ys, hacc, h => by
    rw [feval_bag_entriesA.eq_def] at h
    simp only at h
    rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
    rcases hn : feval_intA As noGraph O P fuel env b with n | _ | _ <;>
      simp only [hn, reduceCtorEq] at h
    rcases hz : bag_set O P fuel acc x n with zs | _ | _ <;> simp only [hz, reduceCtorEq] at h
    obtain ⟨x', e1, r1⟩ := ha env env' x he hx
    obtain ⟨zs', e2, rz⟩ := bag_set_r hN hacc r1 hz
    obtain ⟨ys', e3, ry⟩ := bag_entries_r hN he hs rz h
    refine ⟨ys', ?_, ry⟩
    rw [feval_bag_entriesA.eq_def]
    simp only
    rw [e1]
    simp only
    rw [simR_int hb he hn]
    simp only
    rw [e2]
    exact e3
  | [], p :: _, hs, _, _, _, _, _ => by cases p; simp only [SimPairsR] at hs
  | p :: _, [], hs, _, _, _, _, _ => by cases p; simp only [SimPairsR] at hs

theorem rcong_FiniteBag (hN : RespR R O P P') (t : Ty) {es es' : List ExprPair}
    (hs : SimPairsR R As As' O P P' fuel es es') :
    SimR R As As' O P P' fuel (.FiniteBag es t) (.FiniteBag es' t) := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : feval_bag_entriesA As noGraph O P fuel env [] es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨xs', e, r⟩ := bag_entries_r hN he hs (acc' := []) .nil hx
  refine ⟨_, ?_, .bag r⟩
  rw [fevalA, e, he.types]

theorem rcong_BagAdd (hN : RespR R O P P') {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.BagAdd a b) (.BagAdd a' b') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hs : feval_bagA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  obtain ⟨t, xs, xs', rfl, r1, e1⟩ := simR_bag ha he hs
  rcases hg : O.bag_get P fuel xs y with n | _ | _ <;>
    simp only [bag_entries, hg, reduceCtorEq] at h
  rcases hz : bag_set O P fuel xs y (n + 1) with zs | _ | _ <;>
    simp only [hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  obtain ⟨zs', e3, rz⟩ := bag_set_r hN r1 r2 hz
  refine ⟨_, ?_, .bag rz⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [bag_entries]
  rw [hN.bag_get _ _ _ _ _ _ r1 r2 hg]
  simp only
  rw [e3]
  rfl

theorem rcong_MultiplicityInBag (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.MultiplicityInBag a b) (.MultiplicityInBag a' b') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hy : fevalA As noGraph O P fuel env a with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hs : feval_bagA As noGraph O P fuel env b with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  obtain ⟨t, xs, xs', rfl, r2, e2⟩ := simR_bag hb he hs
  rcases hg : O.bag_get P fuel xs y with n | _ | _ <;>
    simp only [bag_entries, hg, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨y', e1, r1⟩ := ha env env' y he hy
  refine ⟨_, ?_, .scalar rfl⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only [bag_entries]
  rw [hN.bag_get _ _ _ _ _ _ r2 r1 hg]

/-- The operations that combine two bags into one of the entries that a list operation gives. -/
theorem rcong_bagop {C : Expr → Expr → Expr}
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
    (hop : ∀ xs xs' ys ys' zs, RBag R xs xs' → RBag R ys ys' → op O P xs ys = .Ok zs →
      ∃ zs', op O P' xs' ys' = .Ok zs' ∧ RBag R zs zs')
    {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (C a b) (C a' b') := by
  intro env env' v he h
  rw [hC] at h
  rcases hs : feval_bagA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hu : feval_bagA As noGraph O P fuel env b with u | _ | _ <;> simp only [hu, reduceCtorEq] at h
  obtain ⟨t, xs, xs', rfl, r1, e1⟩ := simR_bag ha he hs
  obtain ⟨t', ys, ys', rfl, r2, e2⟩ := simR_bag hb he hu
  rcases hz : op O P xs ys with zs | _ | _ <;>
    simp only [bag_entries, hz, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨zs', e3, rz⟩ := hop _ _ _ _ _ r1 r2 hz
  refine ⟨_, ?_, .bag rz⟩
  rw [hC, e1, e2]
  simp only [bag_entries]
  rw [e3]
  rfl

theorem rcong_BagUnion (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.BagUnion a b) (.BagUnion a' b') :=
  rcong_bagop (op := fun O Q xs ys => bag_add_all O Q fuel xs ys)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl)
    (fun _ _ _ _ _ r1 r2 h => bag_add_all_r hN r2 r1 h) ha hb

theorem rcong_BagIntersection (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.BagIntersection a b) (.BagIntersection a' b') :=
  rcong_bagop (op := fun O Q xs ys => bag_merge O Q fuel .IntersectionOp [] xs ys)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl)
    (fun _ _ _ _ _ r1 r2 h => bag_merge_r hN _ r2 r1 .nil h) ha hb

theorem rcong_BagDifference (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.BagDifference a b) (.BagDifference a' b') :=
  rcong_bagop (op := fun O Q xs ys => bag_merge O Q fuel .DifferenceOp [] xs ys)
    (fun _ _ _ _ _ => by rw [fevalA]; rfl)
    (fun _ _ _ _ _ r1 r2 h => bag_merge_r hN _ r2 r1 .nil h) ha hb

theorem map_entries_r (hN : RespR R O P P') {env env' : Env} (he : REnv R env env') :
    ∀ {es es' : List ExprPair}, SimPairsR R As As' O P P' fuel es es' →
    ∀ {acc acc' ys : List MapEntry}, RMap R acc acc' →
      feval_map_entriesA As noGraph O P fuel env acc es = .Ok ys →
      ∃ ys', feval_map_entriesA As' noGraph O P' fuel env' acc' es' = .Ok ys' ∧ RMap R ys ys'
  | [], [], _, acc, acc', ys, hacc, h => by
    rw [feval_map_entriesA.eq_def] at h
    simp only [Result.Ok.injEq] at h
    subst h
    exact ⟨_, by rw [feval_map_entriesA.eq_def], hacc⟩
  | .ExprPair a b :: es, .ExprPair a' b' :: es', ⟨ha, hb, hs⟩, acc, acc', ys, hacc, h => by
    rw [feval_map_entriesA.eq_def] at h
    simp only at h
    rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
    rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
    rcases hz : map_put O P fuel acc x y with zs | _ | _ <;> simp only [hz, reduceCtorEq] at h
    obtain ⟨x', e1, r1⟩ := ha env env' x he hx
    obtain ⟨y', e2, r2⟩ := hb env env' y he hy
    obtain ⟨zs', e3, rz⟩ := map_put_r hN hacc r1 r2 hz
    obtain ⟨ys', e4, ry⟩ := map_entries_r hN he hs rz h
    refine ⟨ys', ?_, ry⟩
    rw [feval_map_entriesA.eq_def]
    simp only
    rw [e1]
    simp only
    rw [e2]
    simp only
    rw [e3]
    exact e4
  | [], p :: _, hs, _, _, _, _, _ => by cases p; simp only [SimPairsR] at hs
  | p :: _, [], hs, _, _, _, _, _ => by cases p; simp only [SimPairsR] at hs

theorem rcong_FiniteMap (hN : RespR R O P P') (kt vt : Ty) {es es' : List ExprPair} {d d' : Expr}
    (hs : SimPairsR R As As' O P P' fuel es es') (hd : SimR R As As' O P P' fuel d d') :
    SimR R As As' O P P' fuel (.FiniteMap es d kt vt) (.FiniteMap es' d' kt vt) := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : feval_map_entriesA As noGraph O P fuel env [] es with xs | _ | _ <;>
    simp only [hx, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env d with y | _ | _ <;>
    simp only [hy, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨xs', e1, r1⟩ := map_entries_r hN he hs (acc' := []) .nil hx
  obtain ⟨y', e2, r2⟩ := hd env env' y he hy
  refine ⟨_, ?_, .map r1 r2⟩
  rw [fevalA, e1]
  simp only
  rw [e2, he.types]

theorem rcong_MapApply (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (.MapApply a b) (.MapApply a' b') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  obtain ⟨x', e1, r1⟩ := ha env env' x he hx
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  cases x <;> simp only [reduceCtorEq] at h
  obtain ⟨ys, d', rfl, hys, hd⟩ := r1.map_inv
  obtain ⟨v', e3, hv⟩ := hN.map_get _ _ _ _ _ _ _ _ hys r2 hd h
  refine ⟨v', ?_, hv⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  exact e3

theorem rcong_MapUpdated (hN : RespR R O P P') {a a' b b' c c' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b')
    (hc : SimR R As As' O P P' fuel c c') :
    SimR R As As' O P P' fuel (.MapUpdated a b c) (.MapUpdated a' b' c') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hx : fevalA As noGraph O P fuel env a with x | _ | _ <;> simp only [hx, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hz : fevalA As noGraph O P fuel env c with z | _ | _ <;> simp only [hz, reduceCtorEq] at h
  obtain ⟨x', e1, r1⟩ := ha env env' x he hx
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  obtain ⟨z', e3, r3⟩ := hc env env' z he hz
  cases x <;> simp only [reduceCtorEq] at h
  obtain ⟨xs', d', rfl, hxs, hd⟩ := r1.map_inv
  rename_i xs _
  rcases hp : map_put O P fuel xs y z with ys | _ | _ <;>
    simp only [hp, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨ys', e4, ry⟩ := map_put_r hN hxs r2 r3 hp
  refine ⟨_, ?_, .map ry hd⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only
  rw [e3]
  simp only
  rw [e4]

theorem rcong_MapMerge (hN : RespR R O P P') {a a' b b' c c' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b')
    (hc : SimR R As As' O P P' fuel c c') :
    SimR R As As' O P P' fuel (.MapMerge a b c) (.MapMerge a' b' c') := by
  intro env env' v he h
  rw [fevalA] at h
  rcases hs : feval_setA As noGraph O P fuel env a with s | _ | _ <;> simp only [hs, reduceCtorEq] at h
  rcases hy : fevalA As noGraph O P fuel env b with y | _ | _ <;> simp only [hy, reduceCtorEq] at h
  rcases hz : fevalA As noGraph O P fuel env c with z | _ | _ <;> simp only [hz, reduceCtorEq] at h
  obtain ⟨t, ks, ks', rfl, rk, e1⟩ := simR_set ha he hs
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  obtain ⟨z', e3, r3⟩ := hc env env' z he hz
  cases y <;> simp only [reduceCtorEq] at h
  obtain ⟨xs', d1', rfl, hxs, hd1⟩ := r2.map_inv
  cases z <;> simp only [reduceCtorEq] at h
  obtain ⟨ys', d2', rfl, hys, hd2⟩ := r3.map_inv
  rename_i xs d1 _ _ ys d2
  rcases hw : map_without O P fuel ys ks with rest | _ | _ <;>
    simp only [set_elems, hw, reduceCtorEq] at h
  rcases ht : map_take O P fuel rest ks xs d1 with zs | _ | _ <;>
    simp only [ht, reduceCtorEq, Result.Ok.injEq] at h
  subst h
  obtain ⟨rest', e4, rr⟩ := map_without_r hN rk hys hw
  obtain ⟨zs', e5, rz⟩ := map_take_r hN hxs hd1 rk rr ht
  refine ⟨_, ?_, .map rz hd2⟩
  rw [fevalA, e1]
  simp only
  rw [e2]
  simp only
  rw [e3]
  simp only [set_elems]
  rw [e4]
  simp only
  rw [e5]

end Cong

end Inox.InputNorm
