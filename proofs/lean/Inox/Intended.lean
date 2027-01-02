/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Equivalent
public import Inox.Founded
public import Inox.KeysInf
import all Inox.Semantics

@[expose] public section


/-!
# The oracle of the semantics

The theorems about certificates hold of any oracle that answers as the semantics defines
(`Oracle.Sound`), alike on equivalent values (`Oracle.Respects`), and `true` only to determined
questions (`Oracle.TypingWF`). This module builds the oracle that the semantics means,
`Oracle.intended`, and `IntendedClass.lean` proves that it has the three
(`Oracle.intended_sound`, `Oracle.intended_respects`, `Oracle.intended_typingWF`), so that they
are not hypotheses.

The functions of the oracle that aren't questions are the equality of values, the lookups in
sets, bags and maps that it makes, and the resolution of type parameters. The semantics doesn't
define them because Lean doesn't see that their recursion ends: the equality of values of a sort
with a custom equality calls a function, at the same fuel. They are defined here
(`Oracle.base`), by recursion on the values (`Intended.veq`, as many steps as the values are
large), with the custom equalities called through oracles of smaller fuels (`Intended.stage`).
What makes this the oracle that the semantics defines (`Oracle.base_soundRest`) is that
evaluation at a fuel reads the oracle only at the fuels up to it (`eval_agree`), and a call
evaluates below its fuel. Its answers to the questions are those that their definitions determine
with answers that answer equivalent questions alike (`Oracle.detCAnswer`).

It answers alike on equivalent values by induction on the fuel (`Oracle.base_respects`): a
custom equality at a fuel evaluates below it, where an oracle that agrees with it answers alike,
so `call_respects` applies.

It is the only such oracle: an oracle that gives the functions that aren't questions as the
semantics defines them is `Oracle.base` with answers to the questions
(`Oracle.SoundRest.eq_base`), and a sound oracle gives each well-founded question the answer of
`Oracle.intended` (`Oracle.Sound.answer_intended`).
-/

namespace Inox.Semantics

/-! ## Evaluation reads the oracle only up to its fuel -/

/-- `O` and `O'` agree on what evaluation reads of them at the fuels up to `n`. -/
structure Oracle.AgreeTo (O O' : Oracle) (n : Int) : Prop where
  resolve : ∀ tenv t, O.resolve tenv t = O'.resolve tenv t
  resolve_all : ∀ tenv ts, O.resolve_all tenv ts = O'.resolve_all tenv ts
  value_eq : ∀ P m, m ≤ n → ∀ a b, O.value_eq P m a b = O'.value_eq P m a b
  set_contains : ∀ P m, m ≤ n → ∀ xs v, O.set_contains P m xs v = O'.set_contains P m xs v
  subset : ∀ P m, m ≤ n → ∀ xs ys, O.subset P m xs ys = O'.subset P m xs ys
  bag_get : ∀ P m, m ≤ n → ∀ xs v, O.bag_get P m xs v = O'.bag_get P m xs v
  map_get : ∀ P m, m ≤ n → ∀ xs k d, O.map_get P m xs k d = O'.map_get P m xs k d

namespace Oracle.AgreeTo

variable {O O' : Oracle} {n : Int}

theorem mono (h : O.AgreeTo O' n) {m : Int} (hm : m ≤ n) : O.AgreeTo O' m :=
  ⟨h.resolve, h.resolve_all, fun P k hk => h.value_eq P k (by omega),
    fun P k hk => h.set_contains P k (by omega), fun P k hk => h.subset P k (by omega),
    fun P k hk => h.bag_get P k (by omega), fun P k hk => h.map_get P k (by omega)⟩

variable (h : O.AgreeTo O' n) (P : Program)
include h

theorem ve : ∀ a b, O.value_eq P n a b = O'.value_eq P n a b := h.value_eq P n (Int.le_refl _)
theorem sc : ∀ xs v, O.set_contains P n xs v = O'.set_contains P n xs v :=
  h.set_contains P n (Int.le_refl _)
theorem sb : ∀ xs ys, O.subset P n xs ys = O'.subset P n xs ys := h.subset P n (Int.le_refl _)
theorem bg : ∀ xs v, O.bag_get P n xs v = O'.bag_get P n xs v := h.bag_get P n (Int.le_refl _)
theorem mg : ∀ xs k d, O.map_get P n xs k d = O'.map_get P n xs k d := h.map_get P n (Int.le_refl _)

theorem set_insert_eq (xs : List Value) (v : Value) :
    set_insert O P n xs v = set_insert O' P n xs v := by
  simp only [set_insert, h.sc]

theorem set_insert_all_eq : ∀ (xs vs : List Value),
    set_insert_all O P n xs vs = set_insert_all O' P n xs vs
  | _, [] => by simp only [set_insert_all]
  | xs, v :: vs => by
    simp only [set_insert_all, h.set_insert_eq P]
    split <;> simp only [set_insert_all_eq]

theorem set_filter_eq (ys : List Value) (keep : Bool) : ∀ (xs : List Value),
    set_filter O P n xs ys keep = set_filter O' P n xs ys keep
  | [] => by simp only [set_filter]
  | x :: xs => by simp only [set_filter, h.sc, set_filter_eq ys keep xs]

theorem bag_remove_eq (v : Value) : ∀ (xs : List BagEntry),
    bag_remove O P n xs v = bag_remove O' P n xs v
  | [] => by simp only [bag_remove]
  | .BagEntry x m :: xs => by simp only [bag_remove, h.ve, bag_remove_eq v xs]

theorem bag_set_eq (xs : List BagEntry) (v : Value) (m : Int) :
    bag_set O P n xs v m = bag_set O' P n xs v m := by
  simp only [bag_set, h.bag_remove_eq P]

theorem bag_merge_eq (op : BagOp) (ys : List BagEntry) : ∀ (acc xs : List BagEntry),
    bag_merge O P n op acc xs ys = bag_merge O' P n op acc xs ys
  | _, [] => by simp only [bag_merge]
  | acc, .BagEntry x m :: xs => by
    simp only [bag_merge, h.bg, h.bag_set_eq P]
    split <;> try rfl
    split <;> simp only [bag_merge_eq op ys _ xs]

theorem bag_add_all_eq : ∀ (acc xs : List BagEntry),
    bag_add_all O P n acc xs = bag_add_all O' P n acc xs
  | _, [] => by simp only [bag_add_all]
  | acc, .BagEntry x m :: xs => by
    simp only [bag_add_all, h.bg, h.bag_set_eq P]
    split <;> try rfl
    split <;> simp only [bag_add_all_eq _ xs]

theorem map_remove_eq (k : Value) : ∀ (xs : List MapEntry),
    map_remove O P n xs k = map_remove O' P n xs k
  | [] => by simp only [map_remove]
  | .MapEntry x v :: xs => by simp only [map_remove, h.ve, map_remove_eq k xs]

theorem map_put_eq (xs : List MapEntry) (k v : Value) :
    map_put O P n xs k v = map_put O' P n xs k v := by
  simp only [map_put, h.map_remove_eq P]

theorem map_without_eq (ks : List Value) : ∀ (xs : List MapEntry),
    map_without O P n xs ks = map_without O' P n xs ks
  | [] => by simp only [map_without]
  | .MapEntry k v :: xs => by simp only [map_without, h.sc, map_without_eq ks xs]

theorem map_take_eq (xs : List MapEntry) (d : Value) : ∀ (acc : List MapEntry) (ks : List Value),
    map_take O P n acc ks xs d = map_take O' P n acc ks xs d
  | _, [] => by simp only [map_take]
  | acc, k :: ks => by
    simp only [map_take, h.mg, h.map_put_eq]
    split <;> try rfl
    split <;> simp only [map_take_eq xs d _ ks]

end Oracle.AgreeTo

section
variable {O O' : Oracle} {P : Program} {n : Int}

/-- Calling a function reads the oracle at the fuels below that of the call. -/
theorem call_agree (hpred : 0 < n → ∀ env e, eval O P false (n - 1) env e = eval O' P false (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call O P false n f tps tenv vs = call O' P false n f tps tenv vs := by
  rw [call, call]
  split
  · rfl
  · next hn => simp only [hpred (by omega)]

theorem apply_agree (hpred : 0 < n → ∀ env e, eval O P false (n - 1) env e = eval O' P false (n - 1) env e)
    (f : Value) (vs : List Value) : apply O P false n f vs = apply O' P false n f vs := by
  rw [apply.eq_def, apply.eq_def]
  split
  · split
    · rfl
    · next hn => simp only [hpred (by omega)]
  · rfl

theorem construct_agree (h : O.AgreeTo O' n)
    (hpred : 0 < n → ∀ env e, eval O P false (n - 1) env e = eval O' P false (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct O P false n env c tps vs = construct O' P false n env c tps vs := by
  rw [construct, construct]
  simp only [h.resolve_all, call_agree hpred, Bool.false_eq_true, dite_false]

theorem eval_list_agree : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval O P false n env e = eval O' P false n env e) →
    ∀ env, eval_list O P false n env es = eval_list O' P false n env es
  | [], _, env => by rw [eval_list, eval_list]
  | e :: es, H, env => by
    rw [eval_list, eval_list, H e (by simp) env,
      eval_list_agree es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bool_agree {e : Expr} (H : ∀ env, eval O P false n env e = eval O' P false n env e) (env : Env) :
    eval_bool O P false n env e = eval_bool O' P false n env e := by rw [eval_bool, eval_bool, H]

theorem eval_int_agree {e : Expr} (H : ∀ env, eval O P false n env e = eval O' P false n env e) (env : Env) :
    eval_int O P false n env e = eval_int O' P false n env e := by rw [eval_int, eval_int, H]

theorem eval_rm_agree {e : Expr} (H : ∀ env, eval O P false n env e = eval O' P false n env e) (env : Env) :
    eval_rm O P false n env e = eval_rm O' P false n env e := by rw [eval_rm, eval_rm, H]

theorem eval_string_agree {e : Expr} (H : ∀ env, eval O P false n env e = eval O' P false n env e) (env : Env) :
    eval_string O P false n env e = eval_string O' P false n env e := by rw [eval_string, eval_string, H]

theorem eval_set_agree {e : Expr} (H : ∀ env, eval O P false n env e = eval O' P false n env e) (env : Env) :
    eval_set O P false n env e = eval_set O' P false n env e := by rw [eval_set, eval_set, H]

theorem eval_bag_agree {e : Expr} (H : ∀ env, eval O P false n env e = eval O' P false n env e) (env : Env) :
    eval_bag O P false n env e = eval_bag O' P false n env e := by rw [eval_bag, eval_bag, H]

theorem eval_and_agree : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval O P false n env e = eval O' P false n env e) →
    ∀ env, eval_and O P false n env es = eval_and O' P false n env es
  | [], _, env => by rw [eval_and, eval_and]
  | e :: es, H, env => by
    rw [eval_and, eval_and, eval_bool_agree (H e (by simp)) env,
      eval_and_agree es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_or_agree : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval O P false n env e = eval O' P false n env e) →
    ∀ env, eval_or O P false n env es = eval_or O' P false n env es
  | [], _, env => by rw [eval_or, eval_or]
  | e :: es, H, env => by
    rw [eval_or, eval_or, eval_bool_agree (H e (by simp)) env,
      eval_or_agree es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bag_entries_agree (h : O.AgreeTo O' n) : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval O P false n env k = eval O' P false n env k) ∧
      (∀ env, eval O P false n env c = eval O' P false n env c)) →
    ∀ env acc, eval_bag_entries O P false n env acc es = eval_bag_entries O' P false n env acc es
  | [], _, env, acc => by rw [eval_bag_entries, eval_bag_entries]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries, eval_bag_entries, hk.1, eval_int_agree hk.2]
    simp only [h.bag_set_eq P,
      eval_bag_entries_agree h es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_map_entries_agree (h : O.AgreeTo O' n) : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval O P false n env k = eval O' P false n env k) ∧
      (∀ env, eval O P false n env c = eval O' P false n env c)) →
    ∀ env acc, eval_map_entries O P false n env acc es = eval_map_entries O' P false n env acc es
  | [], _, env, acc => by rw [eval_map_entries, eval_map_entries]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries, eval_map_entries, hk.1, hk.2]
    simp only [h.map_put_eq P,
      eval_map_entries_agree h es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

/-- One step of the induction on the fuel: evaluation at fuel `n` agrees where the oracles agree
up to `n` and evaluation agrees below `n`. -/
theorem eval_agree_step (h : O.AgreeTo O' n)
    (hpred : 0 < n → ∀ env e, eval O P false (n - 1) env e = eval O' P false (n - 1) env e) :
    ∀ e env, eval O P false n env e = eval O' P false n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval O P false n env e = eval O' P false n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list O P false n env es = eval_list O' P false n env es := fun es hes =>
      eval_list_agree es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and O P false n env es = eval_and O' P false n env es := fun es hes =>
      eval_and_agree es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or O P false n env es = eval_or O' P false n env es := fun es hes =>
      eval_or_agree es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval O P false n env k = eval O' P false n env k) ∧
          (∀ env, eval O P false n env c = eval O' P false n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries O P false n env acc es = eval_bag_entries O' P false n env acc es := fun es hes =>
      eval_bag_entries_agree h es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries O P false n env acc es = eval_map_entries O' P false n env acc es := fun es hes =>
      eval_map_entries_agree h es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool O P false n env e = eval_bool O' P false n env e :=
      fun e he => eval_bool_agree (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int O P false n env e = eval_int O' P false n env e :=
      fun e he => eval_int_agree (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm O P false n env e = eval_rm O' P false n env e :=
      fun e he => eval_rm_agree (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string O P false n env e = eval_string O' P false n env e :=
      fun e he => eval_string_agree (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set O P false n env e = eval_set O' P false n env e :=
      fun e he => eval_set_agree (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag O P false n env e = eval_bag O' P false n env e :=
      fun e he => eval_bag_agree (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval O P false n env e = eval O' P false n env e := ih
    cases e <;> simp at hs <;> rw [eval, eval] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg,
        h.resolve, h.resolve_all, h.ve, h.sc, h.sb, h.bg, h.mg, h.set_insert_eq,
        h.set_insert_all_eq, h.set_filter_eq, h.bag_set_eq, h.bag_merge_eq,
        h.bag_add_all_eq, h.map_put_eq, h.map_without_eq, h.map_take_eq,
        call_agree hpred, apply_agree hpred, construct_agree h hpred, Bool.false_eq_true, dite_false]
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    split <;> first | rfl | (split; rfl; simp only [hpred (by omega)])

end

theorem eval_agree_k {O O' : Oracle} {P : Program} : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    O.AgreeTo O' n → ∀ env e, eval O P false n env e = eval O' P false n env e
  | 0, _, hk, h => fun env e => eval_agree_step h (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk, h => fun env e => eval_agree_step h (fun _ =>
    eval_agree_k k (n - 1) (by omega) (h.mono (by omega))) e env

/-- Evaluation at fuel `n` reads the oracle only at the fuels up to `n`. -/
theorem eval_agree {O O' : Oracle} {P : Program} {n : Int} (h : O.AgreeTo O' n) (env : Env)
    (e : Expr) : eval O P false n env e = eval O' P false n env e :=
  eval_agree_k _ n (Nat.le_refl _) h env e

/-- A call at fuel `n` reads the oracle only at the fuels below `n`. -/
theorem call_agree_of {O O' : Oracle} {P : Program} {n : Int} (h : O.AgreeTo O' (n - 1))
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call O P false n f tps tenv vs = call O' P false n f tps tenv vs :=
  call_agree (fun _ => eval_agree h) f tps tenv vs

theorem call_nonpos (O : Oracle) (P : Program) {n : Int} (hn : n ≤ 0) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) : call O P false n f tps tenv vs = .OutOfFuel := by
  rw [call]; simp [hn]

/-! ## The functions of the oracle that aren't questions

The equality of values, and the lookups in sets, bags and maps that it makes, are defined by
recursion on the values: each compares values that the compared values hold, and the entries
that `mapGet` finds are entries of the maps. They take the equality of the values held as a
parameter `eq`, and `veqN` iterates them, which `veq` does as many times as the values are
large. -/

namespace Intended

noncomputable section
open Classical

section
variable (eq : Value → Value → Result Bool)

def valuesEq (xs : List Value) (ys : List Value) : Result Bool :=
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
        (match (eq x y) with
        | Result.Ok same =>
          (if _h : same = true then
            (valuesEq xr yr)
          else
            (Result.Ok false))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)))

def contains (xs : List Value) (v : Value) : Result Bool :=
    (match xs with
    | List.nil =>
      (Result.Ok false)
    | (List.cons x rest) =>
      (match (eq x v) with
      | Result.Ok same =>
        (if _h : same = true then
          (Result.Ok true)
        else
          (contains rest v))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))

def subsetOf (xs : List Value) (ys : List Value) : Result Bool :=
    (match xs with
    | List.nil =>
      (Result.Ok true)
    | (List.cons x rest) =>
      (match (contains eq ys x) with
      | Result.Ok in_ =>
        (if _h : in_ = true then
          (subsetOf rest ys)
        else
          (Result.Ok false))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))

def bagGet (xs : List BagEntry) (v : Value) : Result Int :=
    (match xs with
    | List.nil =>
      (Result.Ok (0 : Int))
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (match (eq x v) with
      | Result.Ok same =>
        (if _h : same = true then
          (Result.Ok n)
        else
          (bagGet rest v))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))

def mapGet (xs : List MapEntry) (k : Value) (d : Value) : Result Value :=
    (match xs with
    | List.nil =>
      (Result.Ok d)
    | (List.cons (MapEntry.MapEntry x v) rest) =>
      (match (eq x k) with
      | Result.Ok same =>
        (if _h : same = true then
          (Result.Ok v)
        else
          (mapGet rest k d))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))

def subBag (xs : List BagEntry) (ys : List BagEntry) : Result Bool :=
    (match xs with
    | List.nil =>
      (Result.Ok true)
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (match (bagGet eq ys x) with
      | Result.Ok m =>
        (if _h : n = m then
          (subBag rest ys)
        else
          (Result.Ok false))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))

def sameEntries (ks : List MapEntry) (xs : List MapEntry) (d : Value) (ys : List MapEntry) (e : Value) : Result Bool :=
    (match ks with
    | List.nil =>
      (Result.Ok true)
    | (List.cons (MapEntry.MapEntry k _) rest) =>
      (match (mapGet eq xs k d) with
      | Result.Ok a =>
        (match (mapGet eq ys k e) with
        | Result.Ok b =>
          (match (eq a b) with
          | Result.Ok same =>
            (match (sameEntries rest xs d ys e) with
            | Result.Ok others =>
              (Result.Ok (same && others))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))

def distinctKeys (acc : List Value) : List MapEntry → Result Int
  | List.nil => (Result.Ok (0 : Int))
  | (List.cons (MapEntry.MapEntry k _) rest) =>
    (match (contains eq acc k) with
    | Result.Ok in_ =>
      (if _h : in_ = true then
        (distinctKeys acc rest)
      else
        (match (distinctKeys (List.cons k acc) rest) with
        | Result.Ok m =>
          (Result.Ok (m + (1 : Int)))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)

/-- Whether the keys of two maps are all the values of a finite type, as the semantics's
`keys-cover` says, where `eq` compares the keys. -/
def keysCover (P : Program) (t : Ty) (xs ys : List MapEntry) : Result Bool :=
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (match (bounded_count ss cs (1 : Int) (erase t)) with
    | Option.none =>
      (Result.Ok false)
    | (Option.some _) =>
      (match (distinctKeys eq List.nil (append_entries xs ys)) with
      | Result.Ok n =>
        (match (bounded_count ss cs (n + (1 : Int)) (erase t)) with
        | (Option.some c) =>
          (Result.Ok (decide (c ≤ n)))
        | Option.none =>
          (Result.Ok false))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)))

/-- The equality of values, as the semantics defines it, where `eq` gives the equality of the
values that these hold and `ce` calls the custom equality of a sort. -/
def step (P : Program) (ce : Id → List Ty → List Value → Result Value) (a b : Value) : Result Bool :=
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
        (valuesEq eq xs ys)
      | _ =>
        Result.Stuck)
    | (Value.ClosureV _ _ _) =>
      Result.Stuck
    | (Value.SetV _ xs) =>
      (match b with
      | (Value.SetV _ ys) =>
        (match (subsetOf eq xs ys) with
        | Result.Ok sub =>
          (if _h : sub = true then
            (subsetOf eq ys xs)
          else
            (Result.Ok false))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | _ =>
        Result.Stuck)
    | (Value.BagV _ xs) =>
      (match b with
      | (Value.BagV _ ys) =>
        (match (subBag eq xs ys) with
        | Result.Ok sub =>
          (if _h : sub = true then
            (subBag eq ys xs)
          else
            (Result.Ok false))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | _ =>
        Result.Stuck)
    | (Value.MapV kt _ xs d) =>
      (match b with
      | (Value.MapV _ _ ys e) =>
        (match (eq d e) with
        | Result.Ok same =>
          (if _h : same = true then
            (match (sameEntries eq xs xs d ys e) with
            | Result.Ok l =>
              (if _h : l = true then
                (sameEntries eq ys xs d ys e)
              else
                (Result.Ok false))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          else
            (match (keysCover eq P kt xs ys) with
            | Result.Ok all =>
              (if _h : all = true then
                (match (sameEntries eq xs xs d ys e) with
                | Result.Ok l =>
                  (if _h : l = true then
                    (sameEntries eq ys xs d ys e)
                  else
                    (Result.Ok false))
                | Result.Stuck => Result.Stuck
                | Result.OutOfFuel => Result.OutOfFuel)
              else
                (Result.Ok false))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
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
              (match (ce f tps (List.cons x (List.cons y List.nil))) with
              | Result.Ok r =>
                (match r with
                | (Value.BoolV same) =>
                  (Result.Ok same)
                | _ =>
                  Result.Stuck)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | _ =>
              Result.Stuck)
          | _ =>
            Result.Stuck)
        | Option.none =>
          (if _h : c = d then
            (valuesEq eq xs ys)
          else
            (Result.Ok false)))
      | _ =>
        Result.Stuck)
    | (Value.PropV _ _) =>
      Result.Stuck

end

/-- The equality of values in `k` steps. -/
def veqN (P : Program) (ce : Id → List Ty → List Value → Result Value) :
    Nat → Value → Value → Result Bool
  | 0 => fun _ _ => .Stuck
  | k + 1 => step (veqN P ce k) P ce

/-- The larger of the sizes of two values. -/
def μ (a b : Value) : Nat := max (sizeOf a) (sizeOf b)

/-- The equality of values: as many steps as the values are large. -/
def veq (P : Program) (ce : Id → List Ty → List Value → Result Value) (a b : Value) :
    Result Bool :=
  veqN P ce (μ a b + 1) a b

/-! ### The equality compares the values that the compared values hold -/

theorem mapGet_size (eq : Value → Value → Result Bool) {k d r : Value} :
    ∀ {xs : List MapEntry}, mapGet eq xs k d = .Ok r → sizeOf r < sizeOf xs ∨ r = d
  | [], hr => by simp only [mapGet, Result.Ok.injEq] at hr; exact .inr hr.symm
  | .MapEntry x v :: xs, hr => by
    simp only [mapGet] at hr
    simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec]
    split at hr
    · split at hr
      · simp only [Result.Ok.injEq] at hr; subst hr; omega
      · rcases mapGet_size eq hr with h | h
        · omega
        · exact .inr h
    · cases hr
    · cases hr

section
variable {eq eq' : Value → Value → Result Bool} {M : Nat}
  (h : ∀ x y, sizeOf x < M → sizeOf y < M → eq x y = eq' x y)
include h

theorem valuesEq_congr : ∀ (xs ys : List Value), sizeOf xs < M → sizeOf ys < M →
    valuesEq eq xs ys = valuesEq eq' xs ys
  | [], _, _, _ => by simp only [valuesEq]
  | _ :: _, [], _, _ => by simp only [valuesEq]
  | x :: xr, y :: yr, hx, hy => by
    simp only [List.cons.sizeOf_spec] at hx hy
    simp only [valuesEq, h x y (by omega) (by omega), valuesEq_congr xr yr (by omega) (by omega)]

theorem contains_congr (v : Value) (hv : sizeOf v < M) : ∀ (xs : List Value), sizeOf xs < M →
    contains eq xs v = contains eq' xs v
  | [], _ => by simp only [contains]
  | x :: xs, hx => by
    simp only [List.cons.sizeOf_spec] at hx
    simp only [contains, h x v (by omega) hv, contains_congr v hv xs (by omega)]

theorem subsetOf_congr (ys : List Value) (hy : sizeOf ys < M) : ∀ (xs : List Value),
    sizeOf xs < M → subsetOf eq xs ys = subsetOf eq' xs ys
  | [], _ => by simp only [subsetOf]
  | x :: xs, hx => by
    simp only [List.cons.sizeOf_spec] at hx
    simp only [subsetOf, contains_congr h x (by omega) ys hy, subsetOf_congr ys hy xs (by omega)]

theorem bagGet_congr (v : Value) (hv : sizeOf v < M) : ∀ (xs : List BagEntry), sizeOf xs < M →
    bagGet eq xs v = bagGet eq' xs v
  | [], _ => by simp only [bagGet]
  | .BagEntry x n :: xs, hx => by
    simp only [List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at hx
    simp only [bagGet, h x v (by omega) hv, bagGet_congr v hv xs (by omega)]

theorem subBag_congr (ys : List BagEntry) (hy : sizeOf ys < M) : ∀ (xs : List BagEntry),
    sizeOf xs < M → subBag eq xs ys = subBag eq' xs ys
  | [], _ => by simp only [subBag]
  | .BagEntry x n :: xs, hx => by
    simp only [List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at hx
    simp only [subBag, bagGet_congr h x (by omega) ys hy, subBag_congr ys hy xs (by omega)]

theorem mapGet_congr (k d : Value) (hk : sizeOf k < M) : ∀ (xs : List MapEntry), sizeOf xs < M →
    mapGet eq xs k d = mapGet eq' xs k d
  | [], _ => by simp only [mapGet]
  | .MapEntry x v :: xs, hx => by
    simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hx
    simp only [mapGet, h x k (by omega) hk, mapGet_congr k d hk xs (by omega)]

theorem sameEntries_congr (xs ys : List MapEntry) (d e : Value) (hx : sizeOf xs < M)
    (hy : sizeOf ys < M) (hd : sizeOf d < M) (he : sizeOf e < M) : ∀ (ks : List MapEntry),
    sizeOf ks < M → sameEntries eq ks xs d ys e = sameEntries eq' ks xs d ys e
  | [], _ => by simp only [sameEntries]
  | .MapEntry k w :: ks, hks => by
    simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hks
    simp only [sameEntries, mapGet_congr h k d (by omega) xs hx, mapGet_congr h k e (by omega) ys hy,
      sameEntries_congr xs ys d e hx hy hd he ks (by omega)]
    split
    · next r1 h1 =>
      split
      · next r2 h2 =>
        have s1 : sizeOf r1 < M := by
          rcases mapGet_size eq' h1 with h' | h'
          · omega
          · subst h'; omega
        have s2 : sizeOf r2 < M := by
          rcases mapGet_size eq' h2 with h' | h'
          · omega
          · subst h'; omega
        rw [h r1 r2 s1 s2]
      · rfl
      · rfl
    · rfl
    · rfl

theorem contains_congr' (v : Value) (hv : sizeOf v < M) : ∀ (xs : List Value),
    (∀ x ∈ xs, sizeOf x < M) → contains eq xs v = contains eq' xs v
  | [], _ => by simp only [contains]
  | x :: xs, hx => by
    simp only [contains, h x v (hx x List.mem_cons_self) hv,
      contains_congr' v hv xs fun y hy => hx y (List.mem_cons_of_mem _ hy)]

theorem distinctKeys_congr : ∀ (es : List MapEntry) (acc : List Value),
    (∀ x ∈ acc, sizeOf x < M) → (∀ k w, MapEntry.MapEntry k w ∈ es → sizeOf k < M) →
      distinctKeys eq acc es = distinctKeys eq' acc es
  | [], _, _, _ => by simp only [distinctKeys]
  | .MapEntry k w :: es, acc, ha, he => by
    have hk : sizeOf k < M := he k w List.mem_cons_self
    have he' : ∀ k w, MapEntry.MapEntry k w ∈ es → sizeOf k < M :=
      fun k w hm => he k w (List.mem_cons_of_mem _ hm)
    simp only [distinctKeys, contains_congr' h k hk acc ha, distinctKeys_congr es acc ha he',
      distinctKeys_congr es (k :: acc) (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hk) (ha x)) he']

omit h in
theorem append_keys_lt {xs ys : List MapEntry} (hx : sizeOf xs < M) (hy : sizeOf ys < M) :
    ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → sizeOf k < M := fun _ _ hm =>
  append_key_lt hx hy hm

theorem keysCover_congr (P : Program) (t : Ty) (xs ys : List MapEntry) (hx : sizeOf xs < M)
    (hy : sizeOf ys < M) : keysCover eq P t xs ys = keysCover eq' P t xs ys := by
  simp only [keysCover, distinctKeys_congr h (append_entries xs ys) [] (by simp)
    (append_keys_lt hx hy)]

/-- A step of the equality compares only values smaller than the compared values. -/
theorem step_congr (P : Program) (ce : Id → List Ty → List Value → Result Value) (a b : Value)
    (ha : sizeOf a ≤ M) (hb : sizeOf b ≤ M) : step eq P ce a b = step eq' P ce a b := by
  cases a <;> cases b <;> (try simp only [Value.TupleV.sizeOf_spec, Value.SetV.sizeOf_spec,
    Value.BagV.sizeOf_spec, Value.MapV.sizeOf_spec, Value.ADTV.sizeOf_spec] at ha hb) <;>
    simp (disch := omega) only [step, valuesEq_congr h, subsetOf_congr h, subBag_congr h,
      sameEntries_congr h, keysCover_congr h, h]

end

/-- Enough steps of the equality give it. -/
theorem veqN_stable (P : Program) (ce : Id → List Ty → List Value → Result Value) :
    ∀ B, ∀ a b, μ a b < B → ∀ k, μ a b < k → veqN P ce k a b = veq P ce a b := by
  intro B
  induction B with
  | zero => intro a b hB; omega
  | succ B ih =>
    intro a b hB k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold veq
    simp only [veqN]
    have hm : sizeOf a ≤ μ a b ∧ sizeOf b ≤ μ a b := by unfold μ; omega
    apply step_congr (M := μ a b) _ _ _ _ _ hm.1 hm.2
    intro x y hx hy
    have hxy : μ x y < μ a b := by unfold μ at *; omega
    rw [ih x y (by omega) k (by omega), ih x y (by omega) (μ a b) hxy]

/-- The equality of values is a step of itself. -/
theorem veq_eq (P : Program) (ce : Id → List Ty → List Value → Result Value) (a b : Value) :
    veq P ce a b = step (veq P ce) P ce a b := by
  conv => lhs; unfold veq; simp only [veqN]
  have hm : sizeOf a ≤ μ a b ∧ sizeOf b ≤ μ a b := by unfold μ; omega
  apply step_congr (M := μ a b) _ _ _ _ _ hm.1 hm.2
  intro x y hx hy
  exact veqN_stable P ce _ x y (Nat.lt_succ_self _) _ (by unfold μ at *; omega)

/-! ### The resolution of type parameters

A type parameter is resolved in the environment of its binding, which is part of the
environment that binds it. -/

theorem lookup_type_size : ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y u uenv) →
    sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      omega
    · have := lookup_type_size h
      omega

mutual
/-- The resolution of the type parameters of a type. -/
def resolveT (tenv : List TypeBinding) (t : Ty) : Ty :=
  match t with
  | .TypeParameter x =>
    match h : lookup_type tenv x with
    | some (.TypeBinding _ u uenv) =>
      have := lookup_type_size h
      resolveT uenv u
    | none => t
  | .TupleType ts => .TupleType (resolveA tenv ts)
  | .SetType u => .SetType (resolveT tenv u)
  | .BagType u => .BagType (resolveT tenv u)
  | .MapType u w => .MapType (resolveT tenv u) (resolveT tenv w)
  | .FunctionType ts u => .FunctionType (resolveA tenv ts) (resolveT tenv u)
  | .ADTType s ts => .ADTType s (resolveA tenv ts)
  | .RefinementType x u prop => .RefinementType x (resolveT tenv u) prop
  | .PiType ps u => .PiType (resolveP tenv ps) (resolveT tenv u)
  | .SigmaType ps u => .SigmaType (resolveP tenv ps) (resolveT tenv u)
  | _ => t
termination_by (sizeOf tenv, sizeOf t)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ this
    | apply Prod.Lex.right
  all_goals simp
  all_goals omega

def resolveA (tenv : List TypeBinding) (ts : List Ty) : List Ty :=
  match ts with
  | [] => []
  | t :: rest => resolveT tenv t :: resolveA tenv rest
termination_by (sizeOf tenv, sizeOf ts)
decreasing_by all_goals (apply Prod.Lex.right; simp; omega)

def resolveP (tenv : List TypeBinding) (ps : List Param) : List Param :=
  match ps with
  | [] => []
  | .Param x t :: rest => .Param x (resolveT tenv t) :: resolveP tenv rest
termination_by (sizeOf tenv, sizeOf ps)
decreasing_by all_goals (apply Prod.Lex.right; simp; omega)
end

/-! ### The oracles of the custom equalities -/

/-- The oracle whose functions that aren't questions are those of the semantics, where `C P fuel`
calls the custom equalities of the sorts of `P` at `fuel`. It answers `false` to every question. -/
def mkOracle (C : Program → Int → Id → List Ty → List Value → Result Value) : Oracle where
  value_eq P fuel := veq P (C P fuel)
  values_eq P fuel := valuesEq (veq P (C P fuel))
  set_contains P fuel := contains (veq P (C P fuel))
  subset P fuel := subsetOf (veq P (C P fuel))
  bag_get P fuel := bagGet (veq P (C P fuel))
  sub_bag P fuel := subBag (veq P (C P fuel))
  map_get P fuel := mapGet (veq P (C P fuel))
  same_entries P fuel := sameEntries (veq P (C P fuel))
  resolve := resolveT
  resolve_params := resolveP
  resolve_all := resolveA
  admits := fun _ _ _ => true
  lambdas := fun _ => []
  has_type := fun _ _ _ _ => false
  holds := fun _ _ _ => false
  assumption_holds := fun _ _ _ => false
  assumption_fails := fun _ _ _ => false
  invariant_holds := fun _ _ _ _ _ => false
  function_has_type := fun _ _ _ _ _ => false
  pi_has_type := fun _ _ _ _ _ => false
  function_terminates := fun _ _ _ _ => false
  pi_terminates := fun _ _ _ _ => false
  congruent := fun _ _ => false
  sigma_has_type := fun _ _ _ _ _ => false
  have_types := fun _ _ _ _ => false
  params_have_types := fun _ _ _ _ => false
  all_have_type := fun _ _ _ _ => false
  bag_has_type := fun _ _ _ _ => false
  map_has_type := fun _ _ _ _ _ => false
  prop_holds := fun _ _ _ => false
  prop_fails := fun _ _ _ => false
  fails := fun _ _ _ => false
  ext_equal := fun _ _ _ => false

/-- The oracle of the custom equalities called with less than `k` of fuel: its equality calls them
with the oracle of `k - 1`. -/
def stage : Nat → Oracle
  | 0 => mkOracle fun _ _ _ _ _ => .OutOfFuel
  | k + 1 => mkOracle fun P fuel f tps vs => call (stage k) P false fuel f tps [] vs

/-- The calls of the custom equalities of the oracle of the semantics: at each fuel, those of the
oracle of that fuel. -/
def baseCall (P : Program) (fuel : Int) (f : Id) (tps : List Ty) (vs : List Value) : Result Value :=
  call (stage fuel.toNat) P false fuel f tps [] vs

end

end Intended

open Intended in
/-- The functions of the oracle of the semantics that aren't questions: those that the semantics
defines. It answers `false` to every question. -/
noncomputable def Oracle.base : Oracle := mkOracle baseCall

namespace Intended

/-- Oracles of the semantics whose custom equalities agree up to `n` agree up to `n`. -/
theorem mk_agree {C C' : Program → Int → Id → List Ty → List Value → Result Value} {n : Int}
    (h : ∀ P m, m ≤ n → C P m = C' P m) : (mkOracle C).AgreeTo (mkOracle C') n :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun P m hm a b => by simp only [mkOracle, h P m hm],
    fun P m hm xs v => by simp only [mkOracle, h P m hm],
    fun P m hm xs ys => by simp only [mkOracle, h P m hm],
    fun P m hm xs v => by simp only [mkOracle, h P m hm],
    fun P m hm xs k d => by simp only [mkOracle, h P m hm]⟩

/-- The oracles of larger fuels call the custom equalities at a fuel as that of the fuel does. -/
theorem stage_call : ∀ (N : Nat) (j : Int), j.toNat = N → ∀ k, N ≤ k → ∀ P f tps tenv vs,
    call (stage k) P false j f tps tenv vs = call (stage N) P false j f tps tenv vs := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro j hj k hk P f tps tenv vs
    by_cases hj0 : j ≤ 0
    · rw [call_nonpos _ _ hj0, call_nonpos _ _ hj0]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    apply call_agree_of
    apply mk_agree
    intro P m hm
    funext f tps vs
    rw [ih m.toNat (by omega) m rfl k (by omega), ih m.toNat (by omega) m rfl N (by omega)]

/-- The oracle of the semantics calls the custom equalities as the oracle of the fuel does. -/
theorem base_call (P : Program) (j : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding)
    (vs : List Value) : call Oracle.base P false j f tps tenv vs = call (stage j.toNat) P false j f tps tenv vs := by
  by_cases hj0 : j ≤ 0
  · rw [call_nonpos _ _ hj0, call_nonpos _ _ hj0]
  obtain ⟨N, hN⟩ : ∃ N', j.toNat = N' + 1 := ⟨j.toNat - 1, by omega⟩
  rw [hN]
  apply call_agree_of
  apply mk_agree
  intro P m hm
  funext f tps vs
  simp only [baseCall]
  rw [stage_call m.toNat m rfl N (by omega)]

end Intended

namespace Intended

/-- The keys of the semantics are counted as an oracle's membership says. -/
theorem distinct_keys_eq {O : Oracle} {P : Program} {fuel : Int} {eq : Value → Value → Result Bool}
    (h : ∀ xs v, O.set_contains P fuel xs v = contains eq xs v) :
    ∀ es acc, distinct_keys O P fuel acc es = distinctKeys eq acc es
  | [], _ => by simp only [distinct_keys, distinctKeys]
  | .MapEntry k v :: es, acc => by
    simp only [distinct_keys, distinctKeys, h, distinct_keys_eq h es]; rfl

/-- Whether the keys cover their type, as the semantics says, is as an oracle's membership says. -/
theorem keys_cover_eq {O : Oracle} {P : Program} {fuel : Int} {eq : Value → Value → Result Bool}
    (h : ∀ xs v, O.set_contains P fuel xs v = contains eq xs v) (t : Ty) (xs ys : List MapEntry) :
    keys_cover O P fuel t xs ys = keysCover eq P t xs ys := by
  simp only [keys_cover, keysCover, distinct_keys_eq h]; rfl

end Intended

open Intended

set_option maxHeartbeats 1000000 in
/-- The oracle of the semantics gives each of its functions that isn't a question as the
semantics defines it. -/
theorem Oracle.base_soundRest : Oracle.base.SoundRest where
  value_eq P fuel a b := by
    show veq P (baseCall P fuel) a b = _
    rw [veq_eq]
    unfold Intended.step
    simp only [base_call, keys_cover_eq (O := Oracle.base) (P := P) (fuel := fuel)
      (eq := veq P (baseCall P fuel)) (fun _ _ => rfl)]
    rfl
  values_eq P fuel xs ys := valuesEq.eq_def _ _ _
  set_contains P fuel xs v := contains.eq_def _ _ _
  subset P fuel xs ys := subsetOf.eq_def _ _ _
  bag_get P fuel xs v := bagGet.eq_def _ _ _
  sub_bag P fuel xs ys := subBag.eq_def _ _ _
  map_get P fuel xs k d := mapGet.eq_def _ _ _ _
  same_entries P fuel ks xs d ys e := sameEntries.eq_def _ _ _ _ _ _
  resolve tenv t := by
    show resolveT tenv t = _
    rw [resolveT.eq_def]
    cases t <;> try rfl
    next x =>
      simp only
      split <;> rename_i h <;> simp only [h]; rfl
  resolve_params tenv ps := by
    show resolveP tenv ps = _
    rw [resolveP.eq_def]
    rcases ps with _ | ⟨⟨x, t⟩, rest⟩ <;> rfl
  resolve_all tenv ts := by
    show resolveA tenv ts = _
    rw [resolveA.eq_def]
    rcases ts with _ | ⟨t, rest⟩ <;> rfl

namespace Intended

/-! ## The oracle of the semantics answers alike on equivalent values -/

open Inox.Equivalent

section
variable {eq : Value → Value → Result Bool} {M : Nat}
  (H : ∀ x y x2 y2, sizeOf x < M → sizeOf y < M → EV x x2 → EV y y2 → eq x y = eq x2 y2)
include H

theorem valuesEq_resp : ∀ (xs xs2 ys ys2 : List Value), EVs xs xs2 → EVs ys ys2 →
    sizeOf xs < M → sizeOf ys < M → valuesEq eq xs ys = valuesEq eq xs2 ys2
  | [], [], [], [], _, _, _, _ => rfl
  | [], [], _ :: _, _ :: _, _, _, _, _ => rfl
  | _ :: _, _ :: _, [], [], _, _, _, _ => rfl
  | x :: xr, x2 :: xr2, y :: yr, y2 :: yr2, hx, hy, sx, sy => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hx hy
    simp only [List.cons.sizeOf_spec] at sx sy
    simp only [valuesEq, H x y x2 y2 (by omega) (by omega) hx.1 hy.1,
      valuesEq_resp xr xr2 yr yr2 hx.2 hy.2 (by omega) (by omega)]
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => by simp [EVs] at h
  | _, _, [], _ :: _, _, h, _, _ | _, _, _ :: _, [], _, h, _, _ => by simp [EVs] at h

theorem contains_resp {v v2 : Value} (hv : EV v v2) (sv : sizeOf v < M) :
    ∀ (xs xs2 : List Value), EVs xs xs2 → sizeOf xs < M → contains eq xs v = contains eq xs2 v2
  | [], [], _, _ => rfl
  | x :: xr, x2 :: xr2, hx, sx => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hx
    simp only [List.cons.sizeOf_spec] at sx
    simp only [contains, H x v x2 v2 (by omega) sv hx.1 hv,
      contains_resp hv sv xr xr2 hx.2 (by omega)]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [EVs] at h

theorem subsetOf_resp {ys ys2 : List Value} (hy : EVs ys ys2) (sy : sizeOf ys < M) :
    ∀ (xs xs2 : List Value), EVs xs xs2 → sizeOf xs < M → subsetOf eq xs ys = subsetOf eq xs2 ys2
  | [], [], _, _ => rfl
  | x :: xr, x2 :: xr2, hx, sx => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hx
    simp only [List.cons.sizeOf_spec] at sx
    simp only [subsetOf, contains_resp H hx.1 (by omega) ys ys2 hy sy,
      subsetOf_resp hy sy xr xr2 hx.2 (by omega)]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [EVs] at h

theorem bagGet_resp {v v2 : Value} (hv : EV v v2) (sv : sizeOf v < M) :
    ∀ (xs xs2 : List BagEntry), EB xs xs2 → sizeOf xs < M → bagGet eq xs v = bagGet eq xs2 v2
  | [], [], _, _ => rfl
  | .BagEntry x n :: xr, .BagEntry x2 n2 :: xr2, hx, sx => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at hx
    simp only [List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at sx
    obtain ⟨⟨rfl, hx1⟩, hx2⟩ := hx
    simp only [bagGet, H x v x2 v2 (by omega) sv hx1 hv, bagGet_resp hv sv xr xr2 hx2 (by omega)]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [EB] at h

theorem subBag_resp {ys ys2 : List BagEntry} (hy : EB ys ys2) (sy : sizeOf ys < M) :
    ∀ (xs xs2 : List BagEntry), EB xs xs2 → sizeOf xs < M → subBag eq xs ys = subBag eq xs2 ys2
  | [], [], _, _ => rfl
  | .BagEntry x n :: xr, .BagEntry x2 n2 :: xr2, hx, sx => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at hx
    simp only [List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at sx
    obtain ⟨⟨rfl, hx1⟩, hx2⟩ := hx
    simp only [subBag, bagGet_resp H hx1 (by omega) ys ys2 hy sy,
      subBag_resp hy sy xr xr2 hx2 (by omega)]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [EB] at h

theorem mapGet_resp {k k2 d d2 : Value} (hk : EV k k2) (sk : sizeOf k < M) (hd : EV d d2) :
    ∀ (xs xs2 : List MapEntry), EM xs xs2 → sizeOf xs < M →
      RR EV (mapGet eq xs k d) (mapGet eq xs2 k2 d2)
  | [], [], _, _ => by simpa [mapGet, RR] using hd
  | .MapEntry x v :: xr, .MapEntry x2 v2 :: xr2, hx, sx => by
    simp only [EM, map_cons, Bool.and_eq_true] at hx
    simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at sx
    simp only [mapGet, H x k x2 k2 (by omega) sk hx.1.1 hk]
    split
    · split
      · exact hx.1.2
      · exact mapGet_resp hk sk hd xr xr2 hx.2 (by omega)
    · exact trivial
    · exact trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [EM] at h

theorem sameEntries_resp {xs xs2 ys ys2 : List MapEntry} {d d2 e e2 : Value} (hx : EM xs xs2)
    (hy : EM ys ys2) (hd : EV d d2) (he : EV e e2) (sx : sizeOf xs < M) (sy : sizeOf ys < M)
    (sd : sizeOf d < M) (se : sizeOf e < M) :
    ∀ (ks ks2 : List MapEntry), EM ks ks2 → sizeOf ks < M →
      sameEntries eq ks xs d ys e = sameEntries eq ks2 xs2 d2 ys2 e2
  | [], [], _, _ => rfl
  | .MapEntry k w :: kr, .MapEntry k2 w2 :: kr2, hk, sk => by
    simp only [EM, map_cons, Bool.and_eq_true] at hk
    simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at sk
    have h1 := mapGet_resp H hk.1.1 (by omega) hd xs xs2 hx sx
    have h2 := mapGet_resp H hk.1.1 (by omega) he ys ys2 hy sy
    simp only [sameEntries]
    rcases hr1 : mapGet eq xs k d with r1 | _ | _
    · obtain ⟨r1', e1, hr1'⟩ := h1.ok hr1
      rw [e1]
      rcases hr2 : mapGet eq ys k e with r2 | _ | _
      · obtain ⟨r2', e2', hr2'⟩ := h2.ok hr2
        rw [e2']
        have s1 : sizeOf r1 < M := by
          rcases mapGet_size eq hr1 with h' | h'
          · omega
          · subst h'; omega
        have s2 : sizeOf r2 < M := by
          rcases mapGet_size eq hr2 with h' | h'
          · omega
          · subst h'; omega
        simp only [H r1 r2 r1' r2' s1 s2 hr1' hr2',
          sameEntries_resp hx hy hd he sx sy sd se kr kr2 hk.2 (by omega)]
      · rw [h2.stuck hr2]
      · rw [h2.oof hr2]
    · rw [h1.stuck hr1]
    · rw [h1.oof hr1]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [EM] at h

omit H in
theorem append_entries_resp : ∀ {xs xs2 ys ys2 : List MapEntry}, EM xs xs2 → EM ys ys2 →
    EM (append_entries xs ys) (append_entries xs2 ys2)
  | [], [], _, _, _, hy => by simpa [append_entries] using hy
  | .MapEntry x v :: xr, .MapEntry x2 v2 :: xr2, _, _, hx, hy => by
    simp only [EM, map_cons, Bool.and_eq_true] at hx
    simp only [append_entries, EM, map_cons, Bool.and_eq_true]
    exact ⟨hx.1, append_entries_resp hx.2 hy⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [EM] at h

theorem contains_resp' {v v2 : Value} (hv : EV v v2) (sv : sizeOf v < M) :
    ∀ (xs xs2 : List Value), EVs xs xs2 → (∀ x ∈ xs, sizeOf x < M) →
      contains eq xs v = contains eq xs2 v2
  | [], [], _, _ => rfl
  | x :: xr, x2 :: xr2, hx, sx => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hx
    simp only [contains, H x v x2 v2 (sx x List.mem_cons_self) sv hx.1 hv,
      contains_resp' hv sv xr xr2 hx.2 fun y hy => sx y (List.mem_cons_of_mem _ hy)]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [EVs] at h

theorem distinctKeys_resp : ∀ (es es2 : List MapEntry) (acc acc2 : List Value), EM es es2 →
    EVs acc acc2 → (∀ x ∈ acc, sizeOf x < M) → (∀ k w, MapEntry.MapEntry k w ∈ es → sizeOf k < M) →
      distinctKeys eq acc es = distinctKeys eq acc2 es2
  | [], [], _, _, _, _, _, _ => rfl
  | .MapEntry y v :: yr, .MapEntry y2 v2 :: yr2, acc, acc2, hy, ha, sa, sy => by
    simp only [EM, map_cons, Bool.and_eq_true] at hy
    have hk : sizeOf y < M := sy y v List.mem_cons_self
    have sy' : ∀ k w, MapEntry.MapEntry k w ∈ yr → sizeOf k < M :=
      fun k w hm => sy k w (List.mem_cons_of_mem _ hm)
    have ha' : EVs (y :: acc) (y2 :: acc2) := by
      simp only [EVs, values_cons, Bool.and_eq_true]; exact ⟨hy.1.1, ha⟩
    simp only [distinctKeys, contains_resp' H hy.1.1 hk acc acc2 ha sa,
      distinctKeys_resp yr yr2 acc acc2 hy.2 ha sa sy',
      distinctKeys_resp yr yr2 (y :: acc) (y2 :: acc2) hy.2 ha'
        (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hk) (sa x)) sy']
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => by simp [EM] at h

theorem keysCover_resp (P : Program) {t t2 : Ty} (ht : erase t = erase t2)
    {xs xs2 ys ys2 : List MapEntry} (hx : EM xs xs2) (hy : EM ys ys2) (sx : sizeOf xs < M)
    (sy : sizeOf ys < M) : keysCover eq P t xs ys = keysCover eq P t2 xs2 ys2 := by
  simp only [keysCover, ht, distinctKeys_resp H _ _ [] [] (append_entries_resp hx hy)
    (by simp [EVs]) (by simp) (append_keys_lt sx sy)]

/-- A step of the equality answers alike on equivalent values, where the equality of the values
they hold does, and so do the custom equalities. -/
theorem step_resp (P : Program) (ce : Id → List Ty → List Value → Result Value)
    (hce : ∀ f tps vs ws, EVs vs ws → RR EV (ce f tps vs) (ce f tps ws)) {a a2 b b2 : Value}
    (ea : EV a a2) (eb : EV b b2) (ha : sizeOf a ≤ M) (hb : sizeOf b ≤ M) :
    step eq P ce a b = step eq P ce a2 b2 := by
  revert ha hb
  apply eqv_elim _ _ ea
  case scalar =>
    intro v hv
    apply eqv_elim _ _ eb
    case scalar => intros; rfl
    all_goals (intros; cases v <;> simp [scalar] at hv <;> simp only [step])
  case tuple =>
    intro vs ws hvs
    apply eqv_elim _ _ eb
    case tuple =>
      intro ys ys2 hys ha hb
      simp only [Value.TupleV.sizeOf_spec] at ha hb
      simp only [step]
      exact valuesEq_resp H _ _ _ _ hvs hys (by omega) (by omega)
    case scalar => intro w hw _ _; cases w <;> simp [scalar] at hw <;> simp only [step]
    all_goals (intros; simp only [step])
  case closure => intros; simp only [step]
  case prop => intros; simp only [step]
  case set =>
    intro t t' xs xs2 _ hxs
    apply eqv_elim _ _ eb
    case set =>
      intro u u' ys ys2 _ hys ha hb
      simp only [Value.SetV.sizeOf_spec] at ha hb
      simp only [step]
      rw [subsetOf_resp H hys (by omega) _ _ hxs (by omega),
        subsetOf_resp H hxs (by omega) _ _ hys (by omega)]
    case scalar => intro w hw _ _; cases w <;> simp [scalar] at hw <;> simp only [step]
    all_goals (intros; simp only [step])
  case bag =>
    intro t t' xs xs2 _ hxs
    apply eqv_elim _ _ eb
    case bag =>
      intro u u' ys ys2 _ hys ha hb
      simp only [Value.BagV.sizeOf_spec] at ha hb
      simp only [step]
      rw [subBag_resp H hys (by omega) _ _ hxs (by omega),
        subBag_resp H hxs (by omega) _ _ hys (by omega)]
    case scalar => intro w hw _ _; cases w <;> simp [scalar] at hw <;> simp only [step]
    all_goals (intros; simp only [step])
  case map =>
    intro k t k2 t2 xs xs2 d d2 _ _ hxs hd
    apply eqv_elim _ _ eb
    case map =>
      intro k' t' k2' t2' ys ys2 e e2 _ _ hys he ha hb
      simp only [Value.MapV.sizeOf_spec] at ha hb
      simp only [step]
      rw [H d e d2 e2 (by omega) (by omega) hd he,
        sameEntries_resp H hxs hys hd he (by omega) (by omega) (by omega) (by omega) _ _ hxs
          (by omega),
        sameEntries_resp H hxs hys hd he (by omega) (by omega) (by omega) (by omega) _ _ hys
          (by omega),
        keysCover_resp H P (by assumption) hxs hys (by omega) (by omega)]
    case scalar => intro w hw _ _; cases w <;> simp [scalar] at hw <;> simp only [step]
    all_goals (intros; simp only [step])
  case adt =>
    intro c tps vs ws hvs
    apply eqv_elim _ _ eb
    case adt =>
      intro d tps' ys ys2 hys ha hb
      simp only [Value.ADTV.sizeOf_spec] at ha hb
      simp only [step]
      split
      · next f _ =>
        -- The equivalence compares the representations: the one field of each value.
        rcases vs with _ | ⟨x, _ | ⟨x₂, vs⟩⟩ <;> rcases ws with _ | ⟨x', _ | ⟨x₂', ws⟩⟩ <;>
          (simp only [EVs, values_cons, values_nil, values_nil_cons, values_cons_nil,
            Bool.and_true, Bool.false_eq_true, Bool.and_false] at hvs) <;>
          rcases ys with _ | ⟨y, _ | ⟨y₂, ys⟩⟩ <;> rcases ys2 with _ | ⟨y', _ | ⟨y₂', ys2⟩⟩ <;>
          (simp only [EVs, values_cons, values_nil, values_nil_cons, values_cons_nil,
            Bool.and_true, Bool.false_eq_true, Bool.and_false] at hys) <;>
          (try rfl)
        dsimp only
        have hrr := hce f tps [x, y] [x', y']
          (by simp only [EVs, values_cons, values_nil, Bool.and_true, Bool.and_eq_true];
              exact ⟨hvs, hys⟩)
        revert hrr
        generalize ce f tps [x, y] = r1
        generalize ce f tps [x', y'] = r2
        intro hrr
        cases r1 <;> cases r2 <;> simp only [RR] at hrr
        · next v w =>
          rcases eqv_scalar_or hrr with rfl | ⟨h1, h2⟩
          · rfl
          · cases v <;> simp [scalar] at h1 <;> cases w <;> simp [scalar] at h2 <;> rfl
        · rfl
        · rfl
      · split
        · exact valuesEq_resp H _ _ _ _ hvs hys (by omega) (by omega)
        · rfl
    case scalar => intro w hw _ _; cases w <;> simp [scalar] at hw <;> simp only [step]
    all_goals (intros; simp only [step])

end

/-- The equality of values answers alike on equivalent values, where the custom equalities do. -/
theorem veq_resp (P : Program) (ce : Id → List Ty → List Value → Result Value)
    (hce : ∀ f tps vs ws, EVs vs ws → RR EV (ce f tps vs) (ce f tps ws)) :
    ∀ B, ∀ a b a2 b2, μ a b < B → EV a a2 → EV b b2 → veq P ce a b = veq P ce a2 b2 := by
  intro B
  induction B with
  | zero => intros; omega
  | succ B ih =>
    intro a b a2 b2 hB ea eb
    rw [veq_eq, veq_eq P ce a2 b2]
    have hm : sizeOf a ≤ μ a b ∧ sizeOf b ≤ μ a b := by unfold μ; omega
    refine step_resp (M := μ a b) ?_ P ce hce ea eb hm.1 hm.2
    intro x y x2 y2 hx hy ex ey
    exact ih x y x2 y2 (by unfold μ at *; omega) ex ey

/-- An oracle of custom equalities answers `false` to the assumptions of all propositions alike. -/
theorem mk_respects_assumption (C : Program → Int → Id → List Ty → List Value → Result Value)
    (P : Program) (env : Env) (p : Expr) (env2 : Env) (q : Expr) :
    respects_assumption (mkOracle C) P env p env2 q = true := by
  simp [respects_assumption, mkOracle]

/-! ### Matching types resolve to the same erased types -/

theorem resolveT_tp_some {tys : List TypeBinding} {x a : Id} {u : Ty} {uenv : List TypeBinding}
    (h : lookup_type tys x = some (.TypeBinding a u uenv)) :
    resolveT tys (.TypeParameter x) = resolveT uenv u := by
  rw [resolveT]
  split
  next _ _ _ h' => rw [h] at h'; cases h'; rfl
  next h' => rw [h] at h'; cases h'

theorem resolveT_tp_none {tys : List TypeBinding} {x : Id} (h : lookup_type tys x = none) :
    resolveT tys (.TypeParameter x) = .TypeParameter x := by
  rw [resolveT]
  split
  next _ _ _ h' => rw [h] at h'; cases h'
  next => rfl

theorem pairs_if_some {c : Bool} {ps : List IdPair} (h : pairs_if c = some ps) : c = true := by
  unfold pairs_if at h; split at h
  · assumption
  · cases h

theorem lookup_none_of_not_bound {tys : List TypeBinding} {x : Id}
    (h : ¬bound tys (.TypeParameter x) = true) : lookup_type tys x = none := by
  cases hl : lookup_type tys x with
  | none => rfl
  | some b => exact absurd (by simp [bound, hl]) h

/-- Matching types, lists of types and parameters resolve to the same erased types. -/
theorem pair_resolve_k : ∀ (n : Nat) (tys1 tys2 : List TypeBinding),
    sizeOf tys1 + sizeOf tys2 < n → ∀ m : Nat,
    (∀ (t u : Ty) rho ps, sizeOf t < m → pair_type tys1 tys2 rho t u = some ps →
      erase (resolveT tys1 t) = erase (resolveT tys2 u)) ∧
    (∀ (ts us : List Ty) rho ps, sizeOf ts < m → pair_types tys1 tys2 rho ts us = some ps →
      erase_all (resolveA tys1 ts) = erase_all (resolveA tys2 us)) ∧
    (∀ (ps qs : List Param) rho xs, sizeOf ps < m → pair_params tys1 tys2 rho ps qs = some xs →
      erase_params (resolveP tys1 ps) = erase_params (resolveP tys2 qs))
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, 0 =>
    ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, tys1, tys2, hn, m + 1 => by
    have ihO : ∀ a b, sizeOf a + sizeOf b < n → ∀ t u ps, pair_type a b [] t u = some ps →
        erase (resolveT a t) = erase (resolveT b u) := fun a b h t u ps hp =>
      (pair_resolve_k n a b h (sizeOf t + 1)).1 t u [] ps (Nat.lt_succ_self _) hp
    have ihI := pair_resolve_k (n + 1) tys1 tys2 hn m
    refine ⟨?_, ?_, ?_⟩
    · intro t u rho ps ht hp
      rw [pair_type_unfold] at hp
      by_cases h1 : bound tys1 t = true
      · obtain ⟨x, rfl⟩ := bound_tp h1
        obtain ⟨a, t1, tenv, hl1⟩ := bound_iff.1 h1
        rw [ite_eq_left h1] at hp
        rw [resolveT_tp_some hl1]
        have s1 := Inox.Equivalent.lookup_type_size hl1
        by_cases h2 : bound tys2 u = true
        · obtain ⟨y, rfl⟩ := bound_tp h2
          obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
          have s2 := Inox.Equivalent.lookup_type_size hl2
          rw [ite_eq_left h2, bound_left_eq, hl1] at hp
          dsimp only at hp
          rw [bound_right_eq, hl2] at hp
          dsimp only at hp
          rw [resolveT_tp_some hl2]
          cases hq : pair_type tenv uenv [] t1 u1 with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
        · rw [ite_eq_right h2, unfold_left_eq, hl1] at hp
          dsimp only at hp
          cases hq : pair_type tenv tys2 [] t1 u with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
      · rw [ite_eq_right h1] at hp
        by_cases h2 : bound tys2 u = true
        · obtain ⟨y, rfl⟩ := bound_tp h2
          obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
          have s2 := Inox.Equivalent.lookup_type_size hl2
          rw [ite_eq_left h2, unfold_right_eq, hl2] at hp
          dsimp only at hp
          rw [resolveT_tp_some hl2]
          cases hq : pair_type tys1 uenv [] t u1 with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
        · rw [ite_eq_right h2] at hp
          cases t <;> cases u <;> simp only [pair_shape, reduceCtorEq] at hp
          case TypeParameter.TypeParameter x y =>
            have e := pairs_if_some hp
            simp only [decide_eq_true_eq] at e
            subst e
            rw [resolveT_tp_none (lookup_none_of_not_bound h1),
              resolveT_tp_none (lookup_none_of_not_bound h2)]
          all_goals simp only [resolveT, erase]
          all_goals (try simp only [Ty.TupleType.sizeOf_spec, Ty.SetType.sizeOf_spec,
            Ty.BagType.sizeOf_spec, Ty.MapType.sizeOf_spec, Ty.FunctionType.sizeOf_spec,
            Ty.ADTType.sizeOf_spec, Ty.RefinementType.sizeOf_spec, Ty.PiType.sizeOf_spec,
            Ty.SigmaType.sizeOf_spec] at ht)
          all_goals first
            | rw [ihI.1 _ _ _ _ (by omega) hp]
            | rw [ihI.2.1 _ _ _ _ (by omega) hp]
            | (obtain ⟨xs, ys, h1', h2', -⟩ := join_some hp
               first
               | (have e1 := pairs_if_some h1'; have e2 := pairs_if_some h2'
                  simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2; rfl)
               | (have e1 := pairs_if_some h1'; simp only [decide_eq_true_eq] at e1; subst e1
                  rw [ihI.2.1 _ _ _ _ (by omega) h2'])
               | rw [ihI.1 _ _ _ _ (by omega) h1', ihI.1 _ _ _ _ (by omega) h2']
               | rw [ihI.2.1 _ _ _ _ (by omega) h1', ihI.1 _ _ _ _ (by omega) h2']
               | rw [ihI.2.2 _ _ _ _ (by omega) h1', ihI.1 _ _ _ _ (by omega) h2']
               | rw [ihI.1 _ _ _ _ (by omega) h1'])
    · intro ts us rho ps ht hp
      cases ts with
      | nil => cases us with
        | nil => simp only [resolveA, erase_all]
        | cons _ _ => simp [pair_types] at hp
      | cons t ts => cases us with
        | nil => simp [pair_types] at hp
        | cons u us =>
          simp only [pair_types] at hp
          obtain ⟨xs, ys, h1, h2, -⟩ := join_some hp
          simp only [List.cons.sizeOf_spec] at ht
          simp only [resolveA, erase_all]
          rw [ihI.1 t u rho xs (by omega) h1, ihI.2.1 ts us rho ys (by omega) h2]
    · intro ps qs rho xs ht hp
      cases ps with
      | nil => cases qs with
        | nil => simp only [resolveP, erase_params]
        | cons _ _ => simp [pair_params] at hp
      | cons p ps => cases qs with
        | nil => obtain ⟨_, _⟩ := p; simp [pair_params] at hp
        | cons q qs =>
          obtain ⟨x, t⟩ := p
          obtain ⟨y, u⟩ := q
          simp only [pair_params] at hp
          obtain ⟨as, bs, h1, h2, -⟩ := join_some hp
          simp only [List.cons.sizeOf_spec, Param.Param.sizeOf_spec] at ht
          simp only [resolveP, erase_params]
          rw [ihI.1 t u rho as (by omega) h1, ihI.2.2 ps qs _ bs (by omega) h2]

theorem mk_respects_resolve (C : Program → Int → Id → List Ty → List Value → Result Value)
    (tys1 : List TypeBinding) (t : Ty) (tys2 : List TypeBinding) (u : Ty) :
    respects_resolve (mkOracle C) tys1 t tys2 u = true := by
  simp only [respects_resolve]
  split
  · rfl
  · next ps hp =>
    simp only [decide_eq_true_eq]
    exact (pair_resolve_k _ tys1 tys2 (Nat.lt_succ_self _) _).1 t u [] ps (Nat.lt_succ_self _) hp

theorem mk_respects_resolve_all (C : Program → Int → Id → List Ty → List Value → Result Value)
    (tys1 : List TypeBinding) (ts : List Ty) (tys2 : List TypeBinding) (us : List Ty) :
    respects_resolve_all (mkOracle C) tys1 ts tys2 us = true := by
  simp only [respects_resolve_all]
  split
  · rfl
  · next ps hp =>
    simp only [decide_eq_true_eq]
    exact (pair_resolve_k _ tys1 tys2 (Nat.lt_succ_self _) _).2.1 ts us [] ps (Nat.lt_succ_self _) hp

/-- The oracle of the semantics with custom equalities `C` answers alike on equivalent values at
a fuel where its custom equalities do. -/
theorem mk_respects_at (C : Program → Int → Id → List Ty → List Value → Result Value) (P : Program)
    (j : Int) (hce : ∀ f tps vs ws, EVs vs ws → RR EV (C P j f tps vs) (C P j f tps ws)) :
    (∀ a b a2 b2, respects_value_eq (mkOracle C) P j a b a2 b2 = true) ∧
    (∀ xs v ys w, respects_set_contains (mkOracle C) P j xs v ys w = true) ∧
    (∀ xs ys xs2 ys2, respects_subset (mkOracle C) P j xs ys xs2 ys2 = true) ∧
    (∀ xs v ys w, respects_bag_get (mkOracle C) P j xs v ys w = true) ∧
    (∀ xs k d ys l e, respects_map_get (mkOracle C) P j xs k d ys l e = true) := by
  have hv : ∀ a b a2 b2, EV a a2 → EV b b2 → veq P (C P j) a b = veq P (C P j) a2 b2 :=
    fun a b a2 b2 ea eb => veq_resp P _ hce _ a b a2 b2 (Nat.lt_succ_self _) ea eb
  have H : ∀ {M : Nat}, ∀ x y x2 y2, sizeOf x < M → sizeOf y < M → EV x x2 → EV y y2 →
      veq P (C P j) x y = veq P (C P j) x2 y2 := fun x y x2 y2 _ _ => hv x y x2 y2
  refine ⟨fun a b a2 b2 => ?_, fun xs v ys w => ?_, fun xs ys xs2 ys2 => ?_,
    fun xs v ys w => ?_, fun xs k d ys l e => ?_⟩
  · unfold respects_value_eq
    cases h1 : equiv_value a a2 <;> cases h2 : equiv_value b b2 <;> simp only [Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq]
    exact hv a b a2 b2 h1 h2
  · unfold respects_set_contains
    cases h1 : equiv_values xs ys <;> cases h2 : equiv_value v w <;> simp only [Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq]
    exact contains_resp (M := sizeOf xs + sizeOf v + 1) H h2 (by omega) xs ys h1 (by omega)
  · unfold respects_subset
    cases h1 : equiv_values xs xs2 <;> cases h2 : equiv_values ys ys2 <;> simp only [Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq]
    exact subsetOf_resp (M := sizeOf xs + sizeOf ys + 1) H h2 (by omega) xs xs2 h1 (by omega)
  · unfold respects_bag_get
    cases h1 : equiv_bag xs ys <;> cases h2 : equiv_value v w <;> simp only [Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq]
    exact bagGet_resp (M := sizeOf xs + sizeOf v + 1) H h2 (by omega) xs ys h1 (by omega)
  · unfold respects_map_get
    cases h1 : equiv_map xs ys <;> cases h2 : equiv_value k l <;> cases h3 : equiv_value d e <;>
      simp only [Bool.and_false, Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self,
        Bool.not_true, Bool.false_or]
    exact (eqr_iff _ _).2
      (mapGet_resp (M := sizeOf xs + sizeOf k + 1) H h2 (by omega) h3 xs ys h1 (by omega))

/-- The oracle of the semantics with its custom equalities called with the fuel at most `n`. -/
noncomputable def clamped (n : Int) : Oracle := mkOracle fun P m => baseCall P (Min.min m n)

/-- The custom equalities of the oracle of the semantics answer alike on equivalent values: by
induction on the fuel, as a call at a fuel evaluates below it, where the oracle answers alike on
equivalent values (`call_respects`). -/
theorem baseCall_resp : ∀ (N : Nat) (j : Int), j.toNat = N → ∀ P f tps vs ws, EVs vs ws →
    RR EV (baseCall P j f tps vs) (baseCall P j f tps ws) := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro j hj P f tps vs ws hvs
    by_cases hj0 : j ≤ 0
    · simp only [baseCall, call_nonpos _ _ hj0, RR]
    have hlt : ∀ m, (Min.min m (j - 1)).toNat < N := fun m => by
      have := Int.min_le_right m (j - 1); omega
    have hR : (clamped (j - 1)).Respects := by
      exact ⟨fun P m => (mk_respects_at _ P m fun f tps vs ws h =>
          ih (Min.min m (j - 1)).toNat (hlt m) _ rfl P f tps vs ws h).1,
        fun P m => (mk_respects_at _ P m fun f tps vs ws h =>
          ih (Min.min m (j - 1)).toNat (hlt m) _ rfl P f tps vs ws h).2.1,
        fun P m => (mk_respects_at _ P m fun f tps vs ws h =>
          ih (Min.min m (j - 1)).toNat (hlt m) _ rfl P f tps vs ws h).2.2.1,
        fun P m => (mk_respects_at _ P m fun f tps vs ws h =>
          ih (Min.min m (j - 1)).toNat (hlt m) _ rfl P f tps vs ws h).2.2.2.1,
        fun P m => (mk_respects_at _ P m fun f tps vs ws h =>
          ih (Min.min m (j - 1)).toNat (hlt m) _ rfl P f tps vs ws h).2.2.2.2,
        fun _ _ _ _ => mk_respects_resolve _ _ _ _ _,
        fun _ _ _ _ => mk_respects_resolve_all _ _ _ _ _,
        fun _ _ _ _ _ => mk_respects_assumption _ _ _ _ _ _,
        fun _ _ _ _ => by simp [respects_admits, clamped, mkOracle]⟩
    have hA : (clamped (j - 1)).AgreeTo Oracle.base (j - 1) :=
      mk_agree fun P m hm => by funext f tps vs; simp only [Int.min_eq_left hm]
    have e : ∀ vs, baseCall P j f tps vs = call (clamped (j - 1)) P false j f tps [] vs := fun vs => by
      rw [call_agree_of hA, base_call]; rfl
    rw [e, e]
    exact (eqr_iff _ _).1 (call_respects hR j f tps [] hvs)

end Intended

open Intended

/-- The oracle of the semantics answers alike on equivalent values. -/
theorem Oracle.base_respects : Oracle.base.Respects :=
  have h := fun P j => mk_respects_at baseCall P j (baseCall_resp _ j rfl P)
  ⟨fun P j => (h P j).1, fun P j => (h P j).2.1, fun P j => (h P j).2.2.1,
    fun P j => (h P j).2.2.2.1, fun P j => (h P j).2.2.2.2,
    fun _ _ _ _ => mk_respects_resolve _ _ _ _ _,
    fun _ _ _ _ => mk_respects_resolve_all _ _ _ _ _,
    fun _ _ _ _ _ => mk_respects_assumption _ _ _ _ _ _,
    fun _ _ _ _ => by simp [respects_admits, Oracle.base, mkOracle]⟩

/-! ## The oracle of the semantics -/

/-- The oracle of the semantics: its functions that aren't questions are those that the semantics
defines (`Oracle.base`), and it answers each question as its definition determines with answers
that answer equivalent questions alike, `false` where that determines no answer
(`Oracle.detCAnswer`). `IntendedClass.lean` proves that it answers as the semantics defines. -/
noncomputable def Oracle.intended : Oracle :=
  Oracle.base.withAnswers (Oracle.base.detCAnswer QEquiv.SQ)

/-- A chain of equivalences joins with a chain from its end. -/
theorem equiv_chain_trans {a b c : Value} {vs ws : List Value} (h1 : equiv_chain a vs b = true)
    (h2 : equiv_chain b ws c = true) : equiv_chain a (vs ++ b :: ws) c = true := by
  induction vs generalizing a with
  | nil => simp only [equiv_chain, List.nil_append, Bool.and_eq_true] at h1 ⊢; exact ⟨h1, h2⟩
  | cons u rest ih =>
    simp only [equiv_chain, List.cons_append, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

/-- The propositions of a class: those that a chain joins to it. -/
theorem equiv_chain_class {a b : Value} (hab : equiv_value a b = true) (c : Value) :
    (∃ vs, equiv_chain a vs c = true) ↔ (∃ vs, equiv_chain b vs c = true) := by
  have hba : equiv_chain b [] a = true := by simp [equiv_chain, hab]
  have hab' : equiv_chain a [] b = true := by simp [equiv_chain, hab]
  exact ⟨fun ⟨_, h⟩ => ⟨_, equiv_chain_trans hba h⟩, fun ⟨_, h⟩ => ⟨_, equiv_chain_trans hab' h⟩⟩

namespace Intended

/-! ## The oracle of the semantics is the only one

The functions that aren't questions have one solution of their equations (`Oracle.SoundRest`):
those of `Oracle.base`. A sound oracle is then `Oracle.base` with answers to the questions, and
gives each well-founded question the answer of `Oracle.intended`. -/

/-- The equality of values is the only solution of its equation. -/
theorem veq_unique (P : Program) (ce : Id → List Ty → List Value → Result Value)
    {eq : Value → Value → Result Bool} (h : ∀ a b, eq a b = step eq P ce a b) :
    ∀ B, ∀ a b, μ a b < B → eq a b = veq P ce a b := by
  intro B
  induction B with
  | zero => intros; omega
  | succ B ih =>
    intro a b hB
    rw [h, veq_eq]
    have hm : sizeOf a ≤ μ a b ∧ sizeOf b ≤ μ a b := by unfold μ; omega
    apply step_congr (M := μ a b) _ _ _ _ _ hm.1 hm.2
    intro x y hx hy
    exact ih x y (by unfold μ at *; omega)

section
variable {O : Oracle} (hO : O.SoundRest)
include hO

theorem soundRest_resolve : ∀ (n : Nat) (tenv : List TypeBinding), sizeOf tenv < n →
    ∀ (s : Nat) (t : Ty), sizeOf t < s → O.resolve tenv t = resolveT tenv t := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ihn =>
    intro tenv htenv s
    induction s with
    | zero => intros; omega
    | succ s ih =>
      intro t ht
      have hA : ∀ ts : List Ty, sizeOf ts < s → O.resolve_all tenv ts = resolveA tenv ts := by
        intro ts
        induction ts with
        | nil => intro; rw [hO.resolve_all, resolveA]
        | cons t ts iht =>
          intro hts
          simp only [List.cons.sizeOf_spec] at hts
          rw [hO.resolve_all, resolveA]; simp only [ih t (by omega), iht (by omega)]
      have hP : ∀ ps : List Param, sizeOf ps < s → O.resolve_params tenv ps = resolveP tenv ps := by
        intro ps
        induction ps with
        | nil => intro; rw [hO.resolve_params, resolveP]
        | cons p ps ihp =>
          intro hps
          obtain ⟨x, t⟩ := p
          simp only [List.cons.sizeOf_spec, Param.Param.sizeOf_spec] at hps
          rw [hO.resolve_params, resolveP]; simp only [ih t (by omega), ihp (by omega)]
      rw [hO.resolve, resolveT.eq_def]
      cases t
      case TypeParameter x =>
        dsimp only
        split
        · next y u uenv h1 =>
          split
          · next y' u' uenv' h2 =>
            rw [h1] at h2
            simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h2
            obtain ⟨rfl, rfl, rfl⟩ := h2
            exact ihn uenv (by have := lookup_type_size h1; omega) _ u (Nat.lt_succ_self _)
          · next h2 => rw [h1] at h2; cases h2
        · next h1 =>
          split
          · next h2 => rw [h1] at h2; cases h2
          · rfl
      all_goals (simp at ht; dsimp only)
      all_goals simp (disch := omega) only [ih, hA, hP]

theorem soundRest_resolve_eq : O.resolve = resolveT := by
  funext tenv t
  exact soundRest_resolve hO _ tenv (Nat.lt_succ_self _) _ t (Nat.lt_succ_self _)

theorem soundRest_resolve_all_eq : O.resolve_all = resolveA := by
  funext tenv ts
  induction ts with
  | nil => rw [hO.resolve_all, resolveA]
  | cons t ts ih => rw [hO.resolve_all, resolveA]; simp only [ih, soundRest_resolve_eq hO]

omit hO in
theorem erase_resolveA_param_types (tys : List TypeBinding) : ∀ ps : List Param,
    erase_all (resolveA tys (param_types ps)) = erase_params (resolveP tys ps)
  | [] => by simp [param_types, resolveA, resolveP, erase_all, erase_params]
  | .Param _ t :: ps => by
    simp only [param_types, resolveA, resolveP, erase_all, erase_params,
      erase_resolveA_param_types tys ps]

/-- Matching parameters resolve to the same erased types. -/
theorem resolve_params_pair {tys1 tys2 : List TypeBinding} {rho l : List IdPair}
    {ps qs : List Param} (h : pair_params tys1 tys2 rho ps qs = some l) :
    erase_all (O.resolve_all tys1 (param_types ps)) =
      erase_all (O.resolve_all tys2 (param_types qs)) := by
  rw [soundRest_resolve_all_eq hO, erase_resolveA_param_types, erase_resolveA_param_types]
  exact (pair_resolve_k _ tys1 tys2 (Nat.lt_succ_self _) _).2.2 ps qs rho l (Nat.lt_succ_self _) h

theorem soundRest_resolve_params_eq : O.resolve_params = resolveP := by
  funext tenv ps
  induction ps with
  | nil => rw [hO.resolve_params, resolveP]
  | cons p ps ih => obtain ⟨x, t⟩ := p; rw [hO.resolve_params, resolveP]; simp only [ih, soundRest_resolve_eq hO]

theorem soundRest_lists (P : Program) (j : Int) :
    O.values_eq P j = valuesEq (O.value_eq P j) ∧ O.set_contains P j = contains (O.value_eq P j) ∧
    O.subset P j = subsetOf (O.value_eq P j) ∧ O.bag_get P j = bagGet (O.value_eq P j) ∧
    O.sub_bag P j = subBag (O.value_eq P j) ∧ O.map_get P j = mapGet (O.value_eq P j) ∧
    O.same_entries P j = sameEntries (O.value_eq P j) := by
  have hve : O.values_eq P j = valuesEq (O.value_eq P j) := by
    funext xs ys
    induction xs generalizing ys with
    | nil => rw [hO.values_eq]; rfl
    | cons x xs ih => rw [hO.values_eq]; simp only [ih]; rfl
  have hsc : O.set_contains P j = contains (O.value_eq P j) := by
    funext xs v
    induction xs with
    | nil => rw [hO.set_contains]; rfl
    | cons x xs ih => rw [hO.set_contains]; simp only [ih]; rfl
  have hsb : O.subset P j = subsetOf (O.value_eq P j) := by
    funext xs ys
    induction xs with
    | nil => rw [hO.subset]; rfl
    | cons x xs ih => rw [hO.subset]; simp only [ih, hsc]; rfl
  have hbg : O.bag_get P j = bagGet (O.value_eq P j) := by
    funext xs v
    induction xs with
    | nil => rw [hO.bag_get]; rfl
    | cons x xs ih => obtain ⟨x, n⟩ := x; rw [hO.bag_get]; simp only [ih]; rfl
  have hsbg : O.sub_bag P j = subBag (O.value_eq P j) := by
    funext xs ys
    induction xs with
    | nil => rw [hO.sub_bag]; rfl
    | cons x xs ih => obtain ⟨x, n⟩ := x; rw [hO.sub_bag]; simp only [ih, hbg]; rfl
  have hmg : O.map_get P j = mapGet (O.value_eq P j) := by
    funext xs k d
    induction xs with
    | nil => rw [hO.map_get]; rfl
    | cons x xs ih => obtain ⟨x, v⟩ := x; rw [hO.map_get]; simp only [ih]; rfl
  have hse : O.same_entries P j = sameEntries (O.value_eq P j) := by
    funext ks xs d ys e
    induction ks with
    | nil => rw [hO.same_entries]; rfl
    | cons x ks ih => obtain ⟨k, v⟩ := x; rw [hO.same_entries]; simp only [ih, hmg]; rfl
  exact ⟨hve, hsc, hsb, hbg, hsbg, hmg, hse⟩

/-- An oracle that gives the functions that aren't questions as the semantics defines them gives
the equality of values of `Oracle.base`: by induction on the fuel, as the custom equalities
evaluate below it. -/
theorem soundRest_value_eq : ∀ (N : Nat) (j : Int), j.toNat = N → ∀ P,
    O.value_eq P j = Oracle.base.value_eq P j := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro j hj P
    have hc : ∀ f tps vs, call O P false j f tps [] vs = baseCall P j f tps vs := fun f tps vs => by
      by_cases hj0 : j ≤ 0
      · simp only [baseCall, call_nonpos _ _ hj0]
      have e : ∀ P m, m ≤ j - 1 → O.value_eq P m = Oracle.base.value_eq P m := fun P m hm =>
        ih m.toNat (by omega) m rfl P
      have hA : O.AgreeTo Oracle.base (j - 1) := by
        refine ⟨fun tenv t => by rw [soundRest_resolve_eq hO]; rfl,
        fun tenv ts => by rw [soundRest_resolve_all_eq hO]; rfl,
        fun P m hm a b => by rw [e P m hm], fun P m hm xs v => ?_, fun P m hm xs ys => ?_,
        fun P m hm xs v => ?_, fun P m hm xs k d => ?_⟩
        · rw [(soundRest_lists hO P m).2.1, e P m hm]; rfl
        · rw [(soundRest_lists hO P m).2.2.1, e P m hm]; rfl
        · rw [(soundRest_lists hO P m).2.2.2.1, e P m hm]; rfl
        · rw [(soundRest_lists hO P m).2.2.2.2.2.1, e P m hm]; rfl
      rw [call_agree_of hA, base_call]; rfl
    funext a b
    show O.value_eq P j a b = veq P (baseCall P j) a b
    refine veq_unique P _ (fun a b => ?_) _ a b (Nat.lt_succ_self _)
    obtain ⟨hve, hsc, hsb, -, hsbg, -, hse⟩ := soundRest_lists hO P j
    rw [hO.value_eq]
    unfold Intended.step
    simp only [hve, hsb, hsbg, hse, hc,
      keys_cover_eq (O := O) (P := P) (fuel := j) (eq := O.value_eq P j) (fun xs v => by rw [hsc])]
    rfl

end

end Intended

open Intended

/-- An oracle that gives the functions that aren't questions as the semantics defines them, and
admits the closures that the oracle of the semantics admits, is the oracle of the semantics with
answers to the questions. -/
theorem Oracle.SoundRest.eq_base {O : Oracle} (hO : O.SoundRest) (ha : O.admits = Oracle.base.admits)
    (hlam : O.lambdas = Oracle.base.lambdas) :
    O = Oracle.base.withAnswers O.answer := by
  have hv := fun P j => soundRest_value_eq hO _ j rfl P
  have hl := soundRest_lists hO
  have hr := soundRest_resolve_eq hO
  have hra := soundRest_resolve_all_eq hO
  have hrp := soundRest_resolve_params_eq hO
  cases O
  simp only [Oracle.withAnswers, Oracle.mk.injEq]
  simp only at ha
  refine ⟨funext fun P => funext fun j => hv P j,
    funext fun P => funext fun j => (hl P j).1.trans (congrArg valuesEq (hv P j)),
    funext fun P => funext fun j => (hl P j).2.1.trans (congrArg contains (hv P j)),
    funext fun P => funext fun j => (hl P j).2.2.1.trans (congrArg subsetOf (hv P j)),
    funext fun P => funext fun j => (hl P j).2.2.2.1.trans (congrArg bagGet (hv P j)),
    funext fun P => funext fun j => (hl P j).2.2.2.2.1.trans (congrArg subBag (hv P j)),
    funext fun P => funext fun j => (hl P j).2.2.2.2.2.1.trans (congrArg mapGet (hv P j)),
    funext fun P => funext fun j => (hl P j).2.2.2.2.2.2.trans (congrArg sameEntries (hv P j)),
    hr, hrp, hra, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha, hlam⟩

end Inox.Semantics
