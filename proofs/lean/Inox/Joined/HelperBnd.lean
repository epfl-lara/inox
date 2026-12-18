/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehEval

/-! # Helpers of the evaluator as chains of `bnd` (generated from `Semantics.lean`) -/

namespace Inox.Joined
open Inox.Semantics

theorem eval_list_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) :
    eval_list O P guarded fuel env es =
  (match es with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons e rest) =>
    (bnd (eval O P guarded fuel env e) (fun v =>
      (bnd (eval_list O P guarded fuel env rest) (fun vs =>
        (Result.Ok (List.cons v vs))))))) := by
  rw [eval_list.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_int_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) :
    eval_int O P guarded fuel env e =
  (bnd (eval O P guarded fuel env e) (fun v =>
    (match v with
    | (Value.IntV i) =>
      (Result.Ok i)
    | _ =>
      Result.Stuck))) := by
  rw [eval_int.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_bool_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) :
    eval_bool O P guarded fuel env e =
  (bnd (eval O P guarded fuel env e) (fun v =>
    (match v with
    | (Value.BoolV b) =>
      (Result.Ok b)
    | _ =>
      Result.Stuck))) := by
  rw [eval_bool.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_rm_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) :
    eval_rm O P guarded fuel env e =
  (bnd (eval O P guarded fuel env e) (fun v =>
    (match v with
    | (Value.RoundingModeV rm) =>
      (Result.Ok rm)
    | _ =>
      Result.Stuck))) := by
  rw [eval_rm.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_string_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) :
    eval_string O P guarded fuel env e =
  (bnd (eval O P guarded fuel env e) (fun v =>
    (match v with
    | (Value.StringV cs) =>
      (Result.Ok cs)
    | _ =>
      Result.Stuck))) := by
  rw [eval_string.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_set_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) :
    eval_set O P guarded fuel env e =
  (bnd (eval O P guarded fuel env e) (fun v =>
    (match v with
    | (Value.SetV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck))) := by
  rw [eval_set.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_bag_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) :
    eval_bag O P guarded fuel env e =
  (bnd (eval O P guarded fuel env e) (fun v =>
    (match v with
    | (Value.BagV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck))) := by
  rw [eval_bag.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_bag_entries_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (acc : List BagEntry) (es : List ExprPair) :
    eval_bag_entries O P guarded fuel env acc es =
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k c) rest) =>
    (bnd (eval O P guarded fuel env k) (fun v =>
      (bnd (eval_int O P guarded fuel env c) (fun n =>
        (bnd (bag_set O P fuel acc v n) (fun acc2 =>
          (eval_bag_entries O P guarded fuel env acc2 rest)))))))) := by
  rw [eval_bag_entries.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_map_entries_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (acc : List MapEntry) (es : List ExprPair) :
    eval_map_entries O P guarded fuel env acc es =
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k v) rest) =>
    (bnd (eval O P guarded fuel env k) (fun kv =>
      (bnd (eval O P guarded fuel env v) (fun vv =>
        (bnd (map_put O P fuel acc kv vv) (fun acc2 =>
          (eval_map_entries O P guarded fuel env acc2 rest)))))))) := by
  rw [eval_map_entries.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_and_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) :
    eval_and O P guarded fuel env es =
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV true))
  | (List.cons e rest) =>
    (bnd (eval_bool O P guarded fuel env e) (fun b =>
      (if _h : b = true then
        (eval_and O P guarded fuel env rest)
      else
        (Result.Ok (Value.BoolV false)))))) := by
  rw [eval_and.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem eval_or_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) :
    eval_or O P guarded fuel env es =
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV false))
  | (List.cons e rest) =>
    (bnd (eval_bool O P guarded fuel env e) (fun b =>
      (if _h : b = true then
        (Result.Ok (Value.BoolV true))
      else
        (eval_or O P guarded fuel env rest))))) := by
  rw [eval_or.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem construct_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct O P guarded fuel env c tps vs =
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (bnd (lookup_ctor cs c) (fun k =>
      (match k with
      | (Constructor.Constructor _ s _) =>
        (bnd (lookup_sort ss s) (fun srt =>
          (match srt with
          | (ADTSort.Sort _ _ Option.none _) =>
            (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
          | (ADTSort.Sort _ _ (Option.some inv) _) =>
            (bnd (call O P guarded fuel inv tps (env_types env) (List.cons (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) List.nil)) (fun holds =>
              (match holds with
              | (Value.BoolV true) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | (Value.PropV _ _) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | _ =>
                Result.Stuck)))))))))) := by
  rw [construct.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem call_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call O P guarded fuel f tps tenv vs =
  (if _h : fuel ≤ (0 : Int) then
    Result.OutOfFuel
  else
    (match P with
    | (Program.Program fs _ _ _ _ _) =>
      (bnd (lookup_fun fs f) (fun fd =>
        (match fd with
        | (FunDef.FunDef _ tparams params _ _ body) =>
          (bnd (bind_all params vs) (fun bs =>
            (eval O P guarded (fuel - (1 : Int)) (Env.Env (bind_types tparams tps tenv) bs) body)))))))) := by
  rw [call.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem apply_bnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (f : Value) (vs : List Value) :
    apply O P guarded fuel f vs =
  (match f with
  | (Value.ClosureV params body (Env.Env tys vars)) =>
    (if _h : fuel ≤ (0 : Int) then
      Result.OutOfFuel
    else
      (bnd (bind_all (param_ids params) vs) (fun bs =>
        (eval O P guarded (fuel - (1 : Int)) (Env.Env tys (append_env bs vars)) body))))
  | _ =>
    Result.Stuck) := by
  rw [apply.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem set_insert_bnd (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) (v : Value) :
    set_insert O P fuel xs v =
  (if _h : (has_closure v) = true then
    (Result.Ok (List.cons v xs))
  else
    (bnd (O.set_contains P fuel xs v) (fun in_ =>
      (if _h : in_ = true then
        (Result.Ok xs)
      else
        (Result.Ok (List.cons v xs)))))) := by
  rw [set_insert.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem set_insert_all_bnd (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) (vs : List Value) :
    set_insert_all O P fuel xs vs =
  (match vs with
  | List.nil =>
    (Result.Ok xs)
  | (List.cons v rest) =>
    (bnd (set_insert O P fuel xs v) (fun ys =>
      (set_insert_all O P fuel ys rest)))) := by
  rw [set_insert_all.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem set_filter_bnd (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) (ys : List Value) (keep : Bool) :
    set_filter O P fuel xs ys keep =
  (match xs with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons x rest) =>
    (bnd (O.set_contains P fuel ys x) (fun in_ =>
      (bnd (set_filter O P fuel rest ys keep) (fun zs =>
        (if _h : in_ = keep then
          (Result.Ok (List.cons x zs))
        else
          (Result.Ok zs))))))) := by
  rw [set_filter.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem bag_merge_bnd (O : Oracle) (P : Program) (fuel : Int) (op : BagOp) (acc : List BagEntry) (xs : List BagEntry) (ys : List BagEntry) :
    bag_merge O P fuel op acc xs ys =
  (match xs with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (BagEntry.BagEntry x n) rest) =>
    (bnd (O.bag_get P fuel ys x) (fun m =>
      (bnd (bag_set O P fuel acc x (bag_combine op n m)) (fun acc2 =>
        (bag_merge O P fuel op acc2 rest ys)))))) := by
  rw [bag_merge.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem bag_add_all_bnd (O : Oracle) (P : Program) (fuel : Int) (acc : List BagEntry) (xs : List BagEntry) :
    bag_add_all O P fuel acc xs =
  (match xs with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (BagEntry.BagEntry x n) rest) =>
    (bnd (O.bag_get P fuel acc x) (fun m =>
      (bnd (bag_set O P fuel acc x (m + n)) (fun acc2 =>
        (bag_add_all O P fuel acc2 rest)))))) := by
  rw [bag_add_all.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem bag_set_bnd (O : Oracle) (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) (n : Int) :
    bag_set O P fuel xs v n =
  (bnd (bag_remove O P fuel xs v) (fun ys =>
    (if _h : (0 : Int) < n then
      (Result.Ok (List.cons (BagEntry.BagEntry v n) ys))
    else
      (Result.Ok ys)))) := by
  rw [bag_set.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem bag_remove_bnd (O : Oracle) (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) :
    bag_remove O P fuel xs v =
  (match xs with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons (BagEntry.BagEntry x n) rest) =>
    (bnd (O.value_eq P fuel x v) (fun same =>
      (if _h : same = true then
        (Result.Ok rest)
      else
        (bnd (bag_remove O P fuel rest v) (fun ys =>
          (Result.Ok (List.cons (BagEntry.BagEntry x n) ys)))))))) := by
  rw [bag_remove.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem map_put_bnd (O : Oracle) (P : Program) (fuel : Int) (xs : List MapEntry) (k : Value) (v : Value) :
    map_put O P fuel xs k v =
  (bnd (map_remove O P fuel xs k) (fun ys =>
    (Result.Ok (List.cons (MapEntry.MapEntry k v) ys)))) := by
  rw [map_put.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem map_without_bnd (O : Oracle) (P : Program) (fuel : Int) (xs : List MapEntry) (ks : List Value) :
    map_without O P fuel xs ks =
  (match xs with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons (MapEntry.MapEntry k v) rest) =>
    (bnd (O.set_contains P fuel ks k) (fun in_ =>
      (bnd (map_without O P fuel rest ks) (fun ys =>
        (if _h : in_ = true then
          (Result.Ok ys)
        else
          (Result.Ok (List.cons (MapEntry.MapEntry k v) ys)))))))) := by
  rw [map_without.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem map_take_bnd (O : Oracle) (P : Program) (fuel : Int) (acc : List MapEntry) (ks : List Value) (xs : List MapEntry) (d : Value) :
    map_take O P fuel acc ks xs d =
  (match ks with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons k rest) =>
    (bnd (O.map_get P fuel xs k d) (fun v =>
      (bnd (map_put O P fuel acc k v) (fun acc2 =>
        (map_take O P fuel acc2 rest xs d)))))) := by
  rw [map_take.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

theorem map_remove_bnd (O : Oracle) (P : Program) (fuel : Int) (xs : List MapEntry) (k : Value) :
    map_remove O P fuel xs k =
  (match xs with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons (MapEntry.MapEntry x v) rest) =>
    (bnd (O.value_eq P fuel x k) (fun same =>
      (if _h : same = true then
        (Result.Ok rest)
      else
        (bnd (map_remove O P fuel rest k) (fun ys =>
          (Result.Ok (List.cons (MapEntry.MapEntry x v) ys)))))))) := by
  rw [map_remove.eq_def]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, dif_pos, dif_neg, *]) <;> (try rfl))

end Inox.Joined
