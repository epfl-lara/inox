/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BehEval
import all Inox.Semantics

@[expose] public section


/-! # The oracle's functions on values, as chains of `bnd` (generated from `Semantics.lean`) -/

namespace Inox.Joined
open Inox.Semantics
open Classical

variable {O : Oracle}

theorem value_eq_sbnd (hS : O.SoundRest) (P : Program) (fuel : Int) (a : Value) (b : Value) :
    O.value_eq P fuel a b =
    match a with
    | (Value.IntV _) =>
      (match b with
      | (Value.IntV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.BoolV _) =>
      (match b with
      | (Value.BoolV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | Value.UnitV =>
      (match b with
      | Value.UnitV =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.CharV _) =>
      (match b with
      | (Value.CharV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.RealV _ _) =>
      (match b with
      | (Value.RealV _ _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.StringV _) =>
      (match b with
      | (Value.StringV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.BVV _ _ _) =>
      (match b with
      | (Value.BVV _ _ _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.FPV _ _ _) =>
      (match b with
      | (Value.FPV _ _ _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.RoundingModeV _) =>
      (match b with
      | (Value.RoundingModeV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.GenericV _ _) =>
      (match b with
      | (Value.GenericV _ _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.TupleV xs) =>
      (match b with
      | (Value.TupleV ys) =>
        (O.values_eq P fuel xs ys)
      | _ =>
        Result.Stuck)
    | (Value.ClosureV _ _ _) =>
      Result.Stuck
    | (Value.SetV _ xs) =>
      (match b with
      | (Value.SetV _ ys) =>
        (bnd (O.subset P fuel xs ys) (fun sub =>
          (if _h : sub = true then
            (O.subset P fuel ys xs)
          else
            (Result.Ok false))))
      | _ =>
        Result.Stuck)
    | (Value.BagV _ xs) =>
      (match b with
      | (Value.BagV _ ys) =>
        (bnd (O.sub_bag P fuel xs ys) (fun sub =>
          (if _h : sub = true then
            (O.sub_bag P fuel ys xs)
          else
            (Result.Ok false))))
      | _ =>
        Result.Stuck)
    | (Value.MapV kt _ xs d) =>
      (match b with
      | (Value.MapV _ _ ys e) =>
        (bnd (O.value_eq P fuel d e) (fun same =>
          (if _h : same = true then
            (bnd (O.same_entries P fuel xs xs d ys e) (fun l =>
              (if _h : l = true then
                (O.same_entries P fuel ys xs d ys e)
              else
                (Result.Ok false))))
          else
            (bnd (keys_cover O P fuel kt xs ys) (fun all =>
              (if _h : all = true then
                (bnd (O.same_entries P fuel xs xs d ys e) (fun l =>
                  (if _h : l = true then
                    (O.same_entries P fuel ys xs d ys e)
                  else
                    (Result.Ok false))))
              else
                (Result.Ok false)))))))
      | _ =>
        Result.Stuck)
    | (Value.ADTV c tps xs) =>
      (match b with
      | (Value.ADTV d _ ys) =>
        (match (sort_equality P c) with
        | (Option.some f) =>
          (match xs with
          | (List.cons x List.nil) =>
            (match ys with
            | (List.cons y List.nil) =>
              (bnd (call O P false fuel f tps List.nil (List.cons x (List.cons y List.nil))) (fun r =>
                (match r with
                | (Value.BoolV same) =>
                  (Result.Ok same)
                | _ =>
                  Result.Stuck)))
            | _ =>
              Result.Stuck)
          | _ =>
            Result.Stuck)
        | Option.none =>
          (if _h : c = d then
            (O.values_eq P fuel xs ys)
          else
            (Result.Ok false)))
      | _ =>
        Result.Stuck)
    | (Value.PropV _ _) =>
      Result.Stuck := by
  rw [hS.value_eq]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]) <;> (try rfl))

theorem values_eq_sbnd (hS : O.SoundRest) (P : Program) (fuel : Int) (xs : List Value) (ys : List Value) :
    O.values_eq P fuel xs ys =
    (match xs with
    | List.nil =>
      (match ys with
      | List.nil =>
        (Result.Ok true)
      | _ =>
        (Result.Ok false))
    | (List.cons x xr) =>
      (match ys with
      | List.nil =>
        (Result.Ok false)
      | (List.cons y yr) =>
        (bnd (O.value_eq P fuel x y) (fun same =>
          (if _h : same = true then
            (O.values_eq P fuel xr yr)
          else
            (Result.Ok false)))))) := by
  rw [hS.values_eq]; repeat' (split <;> (simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem set_contains_sbnd (hS : O.SoundRest) (P : Program) (fuel : Int) (xs : List Value) (v : Value) :
    O.set_contains P fuel xs v =
    (match xs with
    | List.nil =>
      (Result.Ok false)
    | (List.cons x rest) =>
      (bnd (O.value_eq P fuel x v) (fun same =>
        (if _h : same = true then
          (Result.Ok true)
        else
          (O.set_contains P fuel rest v))))) := by
  rw [hS.set_contains]; repeat' (split <;> (simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem subset_sbnd (hS : O.SoundRest) (P : Program) (fuel : Int) (xs : List Value) (ys : List Value) :
    O.subset P fuel xs ys =
    (match xs with
    | List.nil =>
      (Result.Ok true)
    | (List.cons x rest) =>
      (bnd (O.set_contains P fuel ys x) (fun in_ =>
        (if _h : in_ = true then
          (O.subset P fuel rest ys)
        else
          (Result.Ok false))))) := by
  rw [hS.subset]; repeat' (split <;> (simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem bag_get_sbnd (hS : O.SoundRest) (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) :
    O.bag_get P fuel xs v =
    (match xs with
    | List.nil =>
      (Result.Ok (0 : Int))
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (bnd (O.value_eq P fuel x v) (fun same =>
        (if _h : same = true then
          (Result.Ok n)
        else
          (O.bag_get P fuel rest v))))) := by
  rw [hS.bag_get]; repeat' (split <;> (simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem sub_bag_sbnd (hS : O.SoundRest) (P : Program) (fuel : Int) (xs : List BagEntry) (ys : List BagEntry) :
    O.sub_bag P fuel xs ys =
    (match xs with
    | List.nil =>
      (Result.Ok true)
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (bnd (O.bag_get P fuel ys x) (fun m =>
        (if _h : n = m then
          (O.sub_bag P fuel rest ys)
        else
          (Result.Ok false))))) := by
  rw [hS.sub_bag]; repeat' (split <;> (simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem map_get_sbnd (hS : O.SoundRest) (P : Program) (fuel : Int) (xs : List MapEntry) (k : Value) (d : Value) :
    O.map_get P fuel xs k d =
    (match xs with
    | List.nil =>
      (Result.Ok d)
    | (List.cons (MapEntry.MapEntry x v) rest) =>
      (bnd (O.value_eq P fuel x k) (fun same =>
        (if _h : same = true then
          (Result.Ok v)
        else
          (O.map_get P fuel rest k d))))) := by
  rw [hS.map_get]; repeat' (split <;> (simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem same_entries_sbnd (hS : O.SoundRest) (P : Program) (fuel : Int) (ks : List MapEntry) (xs : List MapEntry) (d : Value) (ys : List MapEntry) (e : Value) :
    O.same_entries P fuel ks xs d ys e =
    (match ks with
    | List.nil =>
      (Result.Ok true)
    | (List.cons (MapEntry.MapEntry k _) rest) =>
      (bnd (O.map_get P fuel xs k d) (fun a =>
        (bnd (O.map_get P fuel ys k e) (fun b =>
          (bnd (O.value_eq P fuel a b) (fun same =>
            (bnd (O.same_entries P fuel rest xs d ys e) (fun others =>
              (Result.Ok (same && others))))))))))) := by
  rw [hS.same_entries]; repeat' (split <;> (simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

end Inox.Joined
