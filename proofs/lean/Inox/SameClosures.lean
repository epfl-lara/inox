/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Classes
import Mathlib.Data.List.Forall2

/-!
# Closures that capture values of the same class

A closure of a lambda, in the environment of its free variables (`capture`), is of the class of
the closure of the same lambda where these variables have values of the same classes
(`same_closure_zip`). The lowering decodes the codes of function values that a lambda captures
to a value of their class, and this is what gives the closure the class, and so the code, of the
closure of the input.
-/

namespace Inox.Classes

open Inox.Semantics
open Inox.Equivalent

/-- The bindings of the variables `xs` to the values `ws`, in order. -/
def zipBind (xs : List Id) (ws : List Value) : List Binding :=
  (xs.zip ws).map fun (x, w) => .Binding x w

/-- Variables bound to equivalent values are looked up alike. -/
theorem lk_zipBind : ∀ (xs : List Id) {ws ws' : List Value}, List.Forall₂ EV ws ws' →
    ∀ x, lk x x (lookup_var (zipBind xs ws) x) (lookup_var (zipBind xs ws') x) = true
  | [], _, _, _, x => by simp [zipBind, lookup_var, lk]
  | _ :: _, [], [], .nil, x => by simp [zipBind, lookup_var, lk]
  | y :: xs, w :: ws, w' :: ws', .cons h hs, x => by
    simp only [zipBind, List.zip_cons_cons, List.map_cons, lookup_var]
    split
    · simpa [lk] using h
    · exact lk_zipBind xs hs x

/-- The closures of a lambda where its variables have equivalent values are equivalent. -/
theorem ev_closure_zip (ps : List Param) (b : Expr) (tys : List TypeBinding) (xs : List Id)
    {ws ws' : List Value} (h : List.Forall₂ EV ws ws') :
    EV (.ClosureV ps b (.Env tys (sort_bindings (trim_vars (.Lambda ps b) [] (zipBind xs ws)))))
      (.ClosureV ps b (.Env tys (sort_bindings (trim_vars (.Lambda ps b) [] (zipBind xs ws'))))) := by
  obtain ⟨pairs, hp, hd⟩ : Refl (join_pairs (pair_params tys tys [] ps ps)
      (pair_expr tys tys (bind_pairs ps ps []) b b)) :=
    Refl.join (refl_params ps [] Diag.nil fun _ t _ rho hr => refl_type (TEq.self tys) hr t)
      (refl_expr (TEq.self tys) (Diag.bind Diag.nil ps) b)
  have hm : pair_expr tys tys [] (.Lambda ps b) (.Lambda ps b) = some pairs := by
    unfold pair_expr; exact hp
  refine ev_closure hp (captures_trim hm ?_)
  rw [captures_iff]
  intro x y hxy
  obtain rfl := hd x y hxy
  rw [lookup_eq]
  exact lk_zipBind xs h x

/-- Lists of values of the same classes, member by member. -/
theorem forall₂_ev_refl : ∀ (ws : List Value), List.Forall₂ EV ws ws
  | [] => .nil
  | w :: ws => .cons (eqv_refl w) (forall₂_ev_refl ws)

theorem forall₂_ev_append : ∀ (pre : List Value) {ws ws' : List Value}, List.Forall₂ EV ws ws' →
    List.Forall₂ EV (pre ++ ws) (pre ++ ws')
  | [], _, _, h => h
  | p :: pre, _, _, h => .cons (eqv_refl p) (forall₂_ev_append pre h)

/-- The closures of a lambda where its variables have values of the same classes are of the same
class. -/
theorem same_closure_zip (ps : List Param) (b : Expr) (tys : List TypeBinding) (xs : List Id) :
    ∀ (pre : List Value) {ws ws' : List Value}, List.Forall₂ Same ws ws' →
    Same (.ClosureV ps b (.Env tys (sort_bindings (trim_vars (.Lambda ps b) [] (zipBind xs (pre ++ ws))))))
      (.ClosureV ps b (.Env tys (sort_bindings (trim_vars (.Lambda ps b) [] (zipBind xs (pre ++ ws'))))))
  | pre, [], [], .nil => Same.refl _
  | pre, w :: ws, w' :: ws', .cons h hs => by
    let F : List Value → Value := fun l =>
      .ClosureV ps b (.Env tys (sort_bindings (trim_vars (.Lambda ps b) [] (zipBind xs l))))
    have h1 : Same (F (pre ++ w :: ws)) (F (pre ++ w' :: ws)) :=
      Gen.map (fun a => F (pre ++ a :: ws)) (fun a a' ha =>
        ev_closure_zip ps b tys xs (forall₂_ev_append pre (.cons ha (forall₂_ev_refl ws)))) h
    have h2 := same_closure_zip ps b tys xs (pre ++ [w']) hs
    simp only [List.append_assoc, List.singleton_append] at h2
    exact .trans h1 h2

end Inox.Classes
