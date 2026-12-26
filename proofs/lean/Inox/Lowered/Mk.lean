/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Batteries.Data.List.Basic
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


namespace Inox.Lowered

open Inox.Semantics

/-!
# The closures that apply a function value through a function of a graph

A function value of the input may be lowered to a closure of the query (`mkClo`): with the
parameters `ps`, it calls a function `h` on the code `j` of the value, a literal of its body, and
its own arguments, and the graph answers `h` by applying the value of that code. Applied to
arguments, the closure has the value that the graph gives `h` at the code and the arguments
(`fapply_mkClo`).
-/

/-- The closure of the parameters `ps` that calls `h` on the code `j` and its arguments. -/
def mkClo (h : Id) (ps : List Param) (j : Int) : Value :=
  .ClosureV ps (.FunctionInvocation h [] (.IntegerLiteral j :: (param_ids ps).map .Variable))
    (.Env [] [])

section Eval
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem bind_all_ok' : ∀ {ids : List Id} {vs : List Value}, ids.length = vs.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: ids, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ids) (vs := vs) (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hbs]⟩

/-- Variables evaluate to their values. -/
theorem feval_list_vars {env : Env} : ∀ {xs : List Id} {vs : List Value},
    List.Forall₂ (fun x v => lookup_var (env_vars env) x = .Ok v) xs vs →
      feval_list G O P n env (xs.map .Variable) = .Ok vs
  | [], [], .nil => by rw [List.map_nil, feval_listA]
  | _ :: _, _ :: _, .cons h hs => by
    rw [List.map_cons, feval_listA, fevalA, h]
    simp only
    rw [feval_list_vars hs]

theorem forall2_imp_mem {α β : Type} {R S : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → (∀ x y, x ∈ xs → R x y → S x y) → List.Forall₂ S xs ys
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hs, H =>
    .cons (H _ _ (.head _) h) (forall2_imp_mem hs fun x y hx => H x y (.tail _ hx))

/-- Bindings of distinct names give each name its value. -/
theorem bind_lookups : ∀ {xs : List Id} {vs : List Value} {bs : List Binding},
    xs.Nodup → bind_all xs vs = .Ok bs →
      List.Forall₂ (fun x v => lookup_var bs x = .Ok v) xs vs
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, [], _, _, hb => by simp [bind_all] at hb
  | x :: xs, v :: vs, bs, hnd, hb => by
    have hb0 := hb
    rw [bind_all] at hb
    cases hb' : bind_all xs vs with
    | Stuck => simp [hb'] at hb
    | OutOfFuel => simp [hb'] at hb
    | Ok bs' =>
      have hb1 := hb
      simp only [hb', Result.Ok.injEq] at hb1
      refine .cons (by rw [← hb1, lookup_var]; simp) ?_
      have hrest := bind_lookups (List.nodup_cons.mp hnd).2 hb'
      refine forall2_imp_mem hrest fun y w hy hyw => ?_
      have hne : y ≠ x := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hy)
      simp only [hb', Result.Ok.injEq] at hb
      subst hb
      rw [lookup_var]
      simp [hne, hyw]

/-- The bindings before others give their variables their values. -/
theorem lookup_append_left {bs E : List Binding} {x : Id} {w : Value}
    (h : lookup_var bs x = .Ok w) : lookup_var (append_env bs E) x = .Ok w := by
  induction bs with
  | nil => simp [lookup_var] at h
  | cons b bs ih =>
    obtain ⟨y, u⟩ := b
    rw [lookup_var] at h
    simp only [append_env]
    rw [lookup_var]
    split
    · next hx => simpa [hx] using h
    · next hx => simp only [hx, ↓reduceDIte] at h; exact ih h

/-- Applied to arguments as many as its parameters, of distinct names, the closure
`mkClo h ps j` has the value of the graph at `h` of the code and the arguments. -/
theorem fapply_mkClo [G.Unfolds] {h : Id} {gh : List Value → Result Value} (hg : G h = some gh)
    {ps : List Param} (hnd : (param_ids ps).Nodup) (j : Int)
    {vs : List Value} (hlen : (param_ids ps).length = vs.length) (hn : 1 < n) :
    fapply G O P n (mkClo h ps j) vs = gh (.IntV j :: vs) := by
  obtain ⟨bs, hbs⟩ := bind_all_ok' hlen
  rw [mkClo, fapplyA_closure, dite_eq_right_of_eq_false (eq_false (by omega)), hbs]
  simp only
  rw [fevalA, feval_listA, fevalA]
  simp only
  rw [feval_list_vars (env := .Env [] (append_env bs []))
    (forall2_imp_mem (bind_lookups hnd hbs) fun _ _ _ h => by
      rw [env_vars]; exact lookup_append_left h)]
  simp only
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hg]

/-- With too little fuel to call `h`, the closure `mkClo h ps j` has no value. -/
theorem fapply_mkClo_fuel [G.Unfolds] {h : Id} {ps : List Param} {j : Int} {vs : List Value} {v : Value}
    (hv : fapply G O P n (mkClo h ps j) vs = .Ok v) : 1 < n := by
  refine Classical.byContradiction fun hn => ?_
  rw [mkClo, fapplyA_closure] at hv
  split at hv
  · cases hv
  · split at hv
    · rw [fevalA] at hv
      split at hv
      · rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))] at hv; cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

end Eval

/-- The parameters `$a`, `$aa`, ... of the closures `mkClo` of `n` parameters, of distinct names. -/
def fnParams (n : Nat) : List Param :=
  (List.range n).map fun i => .Param ("$" ++ String.ofList (List.replicate (i + 1) 'a')) .IntegerType

theorem fnParams_length (n : Nat) : (param_ids (fnParams n)).length = n := by
  have : ∀ ps : List Param, (param_ids ps).length = ps.length := by
    intro ps; induction ps with
    | nil => simp [param_ids]
    | cons p ps ih => cases p; simp [param_ids, ih]
  rw [this]; simp [fnParams]

theorem fnParams_nodup (n : Nat) : (param_ids (fnParams n)).Nodup := by
  have hids : ∀ l : List Nat, param_ids (l.map fun i =>
      Param.Param ("$" ++ String.ofList (List.replicate (i + 1) 'a')) .IntegerType) =
      l.map fun i => "$" ++ String.ofList (List.replicate (i + 1) 'a') := by
    intro l; induction l with
    | nil => simp [param_ids]
    | cons a l ih => simp [param_ids, ih]
  rw [fnParams, hids]
  refine List.Pairwise.map _ (fun i j hij h => hij ?_) List.nodup_range
  have := congrArg String.length h
  simp at this
  omega

end Inox.Lowered
