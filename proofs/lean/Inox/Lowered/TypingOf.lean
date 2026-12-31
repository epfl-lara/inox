/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Founded
public import Inox.Lowered.Kinds
import all Inox.Semantics

@[expose] public section


/-!
# The typing of lowered values, for every type

Inox types the variables of its queries with the types of the input, and the checker reads the
typing clauses that it emits for them (`((as typing!k T) mode x)`, whose meaning is the one-step
unfolding of `T`, `Inox.TypingMeaning`). This module states what such a clause means of a value
of the lowered program, for every type, and unfolds it one step as the semantics unfolds typing.

`LTyped env k T v v'` says that the value `v` of the input has the type `T` in `env`, as the
semantics types it, and is lowered to `v'` as a value of the kind `k`; `TypingOf env k T v'` says
it of some `v`. `typed_unfold` unfolds `LTyped` one step, by cases on `T`: a refinement is its base
type and its predicate, which holds of `v`; a tuple or a dependent tuple is its components, each of
its type and kind; a set, a map or a bag is its elements, keys and values; a value of a datatype is
its fields, of the types of its constructor at the type arguments, and its invariant; a type
parameter is the type that it stands for; a function or a dependent function is the typing of its
applications. Its premises are those of `Oracle.Answered`, as the checkers that read the input
take them.

The unfolding of the semantics (`has_type_ref`, `has_type_tuple`, ...) holds both ways, the
definitions of typing consulting the oracle's answers only positively (`up_typing`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)

/-- An oracle that admits every closure in a program is one of `Answered`. -/
instance {O : Oracle} {P : Program} : CoeOut (O.TypingWF P) O.Answered := ⟨(·.toAnswered)⟩

variable {O : Oracle} (hO : O.Sound) (hTW : O.Answered)

/-! ## The unfolding of typing in the semantics -/

/-- The values `vs` are of the types of the parameters `ps`, each in `env` with the values before it
bound to the names of their parameters: the fields of a constructor, the parameters of a
dependent function. -/
def ParamsTyped (O : Oracle) (P : Program) : Env → List Value → List Param → Prop
  | _, [], [] => True
  | env, v :: vs, .Param x t :: ps =>
    O.has_type P env v t = true ∧ ParamsTyped O P (env_bind env x v) vs ps
  | _, _, _ => False

/-- The components `vs` of a dependent tuple of the parameters `ps` and of the last type `to`. -/
def SigmaTyped (O : Oracle) (P : Program) : Env → List Value → List Param → Ty → Prop
  | env, [v], [], tb => O.has_type P env v tb = true
  | env, v :: vs, .Param x t :: ps, tb =>
    O.has_type P env v t = true ∧ SigmaTyped O P (env_bind env x v) vs ps tb
  | _, _, _, _ => False

/-- `twf` with the determined answers of an oracle that answers as determined. -/
macro_rules | `(tactic| twf) => `(tactic| (apply Oracle.Answered.wf (by assumption); assumption))

section Semantic
include hO hTW

theorem has_type_ref {P : Program} {env : Env} {v : Value} {x : Id} {U : Ty} {p : Expr} :
    O.has_type P env v (.RefinementType x U p) = true ↔
      O.has_type P env v U = true ∧ O.holds P (env_bind env x v) p = true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simpa only [Bool.and_eq_true] using h
  · rintro ⟨h1, h2⟩
    up_typing
    simp only [Bool.and_eq_true]
    exact ⟨h1, h2⟩

theorem have_types_iff {P : Program} {env : Env} :
    ∀ {vs : List Value} {ts : List Ty},
      O.have_types P env vs ts = true ↔ List.Forall₂ (fun v t => O.has_type P env v t = true) vs ts
  | [], [] => by
    simp only [List.Forall₂.nil, iff_true]
    up_typing
  | [], _ :: _ => by
    refine ⟨fun h => ?_, fun h => by cases h⟩
    (rw [(hTW.so hO).have_types] at h <;> try twf); simp at h
  | _ :: _, [] => by
    refine ⟨fun h => ?_, fun h => by cases h⟩
    (rw [(hTW.so hO).have_types] at h <;> try twf); simp at h
  | v :: vs, t :: ts => by
    rw [List.forall₂_cons, ← have_types_iff]
    constructor
    · intro h; (rw [(hTW.so hO).have_types] at h <;> try twf)
      simpa only [Bool.and_eq_true] using h
    · rintro ⟨h1, h2⟩; up_typing; simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩

theorem params_have_types_iff {P : Program} :
    ∀ {env : Env} {vs : List Value} {ps : List Param},
      O.params_have_types P env vs ps = true ↔ ParamsTyped O P env vs ps
  | _, [], [] => by
    simp only [ParamsTyped, iff_true]
    up_typing
  | _, [], _ :: _ => by
    simp only [ParamsTyped, iff_false]
    intro h; (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | _, _ :: _, [] => by
    simp only [ParamsTyped, iff_false]
    intro h; (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | env, v :: vs, .Param x t :: ps => by
    simp only [ParamsTyped]
    rw [← params_have_types_iff]
    constructor
    · intro h; (rw [(hTW.so hO).params_have_types] at h <;> try twf)
      simpa only [Bool.and_eq_true] using h
    · rintro ⟨h1, h2⟩; up_typing; simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩

/-- Upward, for dependent tuples, as `up_typing` for the other typing questions. -/
theorem sigma_has_type_up {P : Program} {env : Env} {vs : List Value} {ps : List Param} {tb : Ty}
    (h : O.rhsWith O.answer (.sigma_has_type P env vs ps tb) = true) :
    O.sigma_has_type P env vs ps tb = true :=
  hTW.up_pos hO (fun _ _ hm h => by
    simp only [Oracle.rhsWith] at h ⊢
    (repeat' split) <;> simp_all [Bool.and_eq_true, Question.IsExt]) h

theorem sigma_has_type_iff {P : Program} :
    ∀ {env : Env} {vs : List Value} {ps : List Param} {tb : Ty},
      O.sigma_has_type P env vs ps tb = true ↔ SigmaTyped O P env vs ps tb
  | env, [], [], tb => by
    simp only [SigmaTyped, iff_false]
    intro h; (rw [(hTW.so hO).sigma_has_type] at h <;> try twf); simp at h
  | env, [v], [], tb => by
    simp only [SigmaTyped]
    constructor
    · intro h; (rw [(hTW.so hO).sigma_has_type] at h <;> try twf); simpa using h
    · intro h; refine sigma_has_type_up hO hTW ?_
      simpa only [Oracle.rhsWith, Oracle.answer] using h
  | env, _ :: _ :: _, [], tb => by
    simp only [SigmaTyped, iff_false]
    intro h; (rw [(hTW.so hO).sigma_has_type] at h <;> try twf); simp at h
  | env, [], .Param _ _ :: _, tb => by
    simp only [SigmaTyped, iff_false]
    intro h; (rw [(hTW.so hO).sigma_has_type] at h <;> try twf); simp at h
  | env, v :: vs, .Param x t :: ps, tb => by
    simp only [SigmaTyped]
    rw [← sigma_has_type_iff]
    constructor
    · intro h; (rw [(hTW.so hO).sigma_has_type] at h <;> try twf)
      simpa only [Bool.and_eq_true] using h
    · rintro ⟨h1, h2⟩; refine sigma_has_type_up hO hTW ?_
      simp only [Oracle.rhsWith, Oracle.answer, Bool.and_eq_true]; exact ⟨h1, h2⟩

theorem all_have_type_iff {P : Program} {env : Env} {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P env xs t = true ↔ ∀ x ∈ xs, O.has_type P env x t = true
  | [] => by
    simp only [List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    up_typing
  | y :: ys => by
    rw [List.forall_mem_cons, ← all_have_type_iff]
    constructor
    · intro h; (rw [(hTW.so hO).all_have_type] at h <;> try twf)
      simpa only [Bool.and_eq_true] using h
    · rintro ⟨h1, h2⟩; up_typing; simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩

theorem map_has_type_iff {P : Program} {env : Env} {t u : Ty} :
    ∀ {xs : List MapEntry}, O.map_has_type P env xs t u = true ↔
      ∀ a b, MapEntry.MapEntry a b ∈ xs → O.has_type P env a t = true ∧ O.has_type P env b u = true
  | [] => by
    simp only [List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    up_typing
  | .MapEntry a b :: ys => by
    simp only [List.mem_cons, MapEntry.MapEntry.injEq]
    rw [show (∀ a' b', (a' = a ∧ b' = b) ∨ MapEntry.MapEntry a' b' ∈ ys →
        O.has_type P env a' t = true ∧ O.has_type P env b' u = true) ↔
        ((O.has_type P env a t = true ∧ O.has_type P env b u = true) ∧
          O.map_has_type P env ys t u = true) by
      rw [map_has_type_iff]
      constructor
      · intro h; exact ⟨h a b (.inl ⟨rfl, rfl⟩), fun a' b' hm => h a' b' (.inr hm)⟩
      · rintro ⟨h1, h2⟩ a' b' (⟨rfl, rfl⟩ | hm)
        · exact h1
        · exact h2 a' b' hm]
    constructor
    · intro h; (rw [(hTW.so hO).map_has_type] at h <;> try twf)
      simpa only [Bool.and_eq_true] using h
    · rintro ⟨⟨h1, h2⟩, h3⟩; up_typing; simp only [Bool.and_eq_true]; exact ⟨⟨h1, h2⟩, h3⟩

theorem bag_has_type_iff {P : Program} {env : Env} {t : Ty} :
    ∀ {xs : List BagEntry}, O.bag_has_type P env xs t = true ↔
      ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type P env x t = true
  | [] => by
    simp only [List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    up_typing
  | .BagEntry y m :: ys => by
    simp only [List.mem_cons, BagEntry.BagEntry.injEq]
    rw [show (∀ x n, (x = y ∧ n = m) ∨ BagEntry.BagEntry x n ∈ ys →
        0 < n ∧ O.has_type P env x t = true) ↔
        ((0 < m ∧ O.has_type P env y t = true) ∧ O.bag_has_type P env ys t = true) by
      rw [bag_has_type_iff]
      constructor
      · intro h; exact ⟨h y m (.inl ⟨rfl, rfl⟩), fun x n hm => h x n (.inr hm)⟩
      · rintro ⟨h1, h2⟩ x n (⟨rfl, rfl⟩ | hm)
        · exact h1
        · exact h2 x n hm]
    constructor
    · intro h; (rw [(hTW.so hO).bag_has_type] at h <;> try twf)
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
    · rintro ⟨⟨h1, h2⟩, h3⟩; up_typing; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h1, h2⟩, h3⟩

theorem has_type_tuple {P : Program} {env : Env} {v : Value} {ts : List Ty} :
    O.has_type P env v (.TupleType ts) = true ↔
      ∃ vs, v = .TupleV vs ∧ List.Forall₂ (fun v t => O.has_type P env v t = true) vs ts := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp only [Bool.false_eq_true] at h
    exact ⟨_, rfl, (have_types_iff hO hTW).mp h⟩
  · rintro ⟨vs, rfl, h⟩
    up_typing
    exact (have_types_iff hO hTW).mpr h

theorem has_type_sigma {P : Program} {env : Env} {v : Value} {ps : List Param} {tb : Ty} :
    O.has_type P env v (.SigmaType ps tb) = true ↔
      ∃ vs, v = .TupleV vs ∧ SigmaTyped O P env vs ps tb := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp only [Bool.false_eq_true] at h
    exact ⟨_, rfl, (sigma_has_type_iff hO hTW).mp h⟩
  · rintro ⟨vs, rfl, h⟩
    up_typing
    exact (sigma_has_type_iff hO hTW).mpr h

theorem has_type_set {P : Program} {env : Env} {v : Value} {u : Ty} :
    O.has_type P env v (.SetType u) = true ↔
      ∃ b xs, v = .SetV b xs ∧ erase b = erase (O.resolve (env_types env) u) ∧
        (∀ x ∈ xs, O.has_type P env x u = true) ∧
        ∃ fuel, distinct_values O P fuel xs = .Ok true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, rfl, h.1, (all_have_type_iff hO hTW).mp h.2.1, h.2.2⟩
  · rintro ⟨b, xs, rfl, h1, h2, h3⟩
    up_typing
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, (all_have_type_iff hO hTW).mpr h2, h3⟩

theorem has_type_bag {P : Program} {env : Env} {v : Value} {u : Ty} :
    O.has_type P env v (.BagType u) = true ↔
      ∃ b xs, v = .BagV b xs ∧ erase b = erase (O.resolve (env_types env) u) ∧
        (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type P env x u = true) ∧
        ∃ fuel, distinct_values O P fuel (bag_elems xs) = .Ok true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, rfl, h.1, (bag_has_type_iff hO hTW).mp h.2.1, h.2.2⟩
  · rintro ⟨b, xs, rfl, h1, h2, h3⟩
    up_typing
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, (bag_has_type_iff hO hTW).mpr h2, h3⟩

theorem has_type_map {P : Program} {env : Env} {v : Value} {u w : Ty} :
    O.has_type P env v (.MapType u w) = true ↔
      ∃ kt vt xs d, v = .MapV kt vt xs d ∧ erase kt = erase (O.resolve (env_types env) u) ∧
        erase vt = erase (O.resolve (env_types env) w) ∧ O.has_type P env d w = true ∧
        (∀ a b, MapEntry.MapEntry a b ∈ xs →
          O.has_type P env a u = true ∧ O.has_type P env b w = true) ∧
        ∃ fuel, distinct_values O P fuel (map_keys xs) = .Ok true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, _, _, rfl, h.1.1, h.1.2, h.2.1, (map_has_type_iff hO hTW).mp h.2.2.1, h.2.2.2⟩
  · rintro ⟨kt, vt, xs, d, rfl, h1, h2, h3, h4, h5⟩
    up_typing
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, h2⟩, h3, (map_has_type_iff hO hTW).mpr h4, h5⟩

theorem has_type_tparam_bound {P : Program} {env : Env} {v : Value} {x y : Id} {u : Ty}
    {uenv : List TypeBinding} (hl : lookup_type (env_types env) x = some (.TypeBinding y u uenv)) :
    O.has_type P env v (.TypeParameter x) = true ↔ O.has_type P (Env.Env uenv []) v u = true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    dsimp only at h
    split at h
    · rename_i hm
      rw [hl] at hm; cases hm
      exact h
    · rename_i hm
      rw [hl] at hm; cases hm
  · intro h
    up_typing
    split
    · rename_i hm
      rw [hl] at hm; cases hm
      obtain ⟨β, d⟩ := hTW.has_type h
      rw [Oracle.rhs_has_type_eq, d.rhs hTW.consistentC, ← d.agree hTW.consistentC]
      exact h
    · rename_i hm
      rw [hl] at hm; cases hm

theorem has_type_tparam_free {P : Program} {env : Env} {v : Value} {x : Id}
    (hl : lookup_type (env_types env) x = none) :
    O.has_type P env v (.TypeParameter x) = true ↔ ∃ i, v = .GenericV x i := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    dsimp only at h
    split at h
    · rename_i hm
      rw [hl] at hm; cases hm
    · cases v <;> simp_all
  · rintro ⟨i, rfl⟩
    up_typing
    split
    · rename_i hm
      rw [hl] at hm; cases hm
    · rfl

theorem has_type_adt {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {env : Env}
    {v : Value} {s : Id} {args : List Ty} :
    O.has_type (.Program fs cs ss is fe ft) env v (.ADTType s args) = true ↔
      ∃ c tps vs c0 fields s0 tparams inv eq, v = .ADTV c tps vs ∧
        lookup_ctor cs c = .Ok (.Constructor c0 s fields) ∧
        lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) ∧
        tps = erase_all (O.resolve_all (env_types env) args) ∧
        ParamsTyped O (.Program fs cs ss is fe ft)
          (Env.Env (bind_types tparams args (env_types env)) []) vs fields ∧
        ∀ f, inv = some f →
          O.invariant_holds (.Program fs cs ss is fe ft) f args (env_types env) v = true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp only [Bool.false_eq_true] at h
    rename_i c tps vs
    split at h <;> try (simp at h)
    rename_i c0 s2 fields hc
    split at h <;> simp at h
    rename_i s0 tparams inv eq hs
    obtain ⟨⟨rfl, htps⟩, hp, hinv⟩ := h
    refine ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, htps,
      (params_have_types_iff hO hTW).mp hp, fun f hf => ?_⟩
    subst hf; exact hinv
  · rintro ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, htps, hp, hinv⟩
    up_typing
    simp only [hc, hs, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨trivial, htps⟩, (params_have_types_iff hO hTW).mpr hp, ?_⟩
    cases inv with
    | none => rfl
    | some f => exact hinv f rfl

theorem has_type_fn {P : Program} {env : Env} {v : Value} {As : List Ty} {B : Ty} :
    O.has_type P env v (.FunctionType As B) = true ↔
      ∃ ps body cenv, v = .ClosureV ps body cenv ∧
        erase_all (O.resolve_all (env_types cenv) (param_types ps)) =
          erase_all (O.resolve_all (env_types env) As) ∧
        O.function_has_type P env v As B = true ∧ O.function_terminates P env v As = true ∧
        O.congruent P v = true ∧ admitted O P (O.resolve (env_types env) (.FunctionType As B)) v = true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, _, rfl, h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩
  · rintro ⟨ps, body, cenv, rfl, h1, h2, h3, h5, h4⟩
    up_typing
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, h2⟩, ⟨h3, h5⟩, h4⟩

/-- The results of the applications of a function value of the type `As → B` to arguments of
the types `As` are of the type `B`. -/
theorem function_has_type_apply {P : Program} {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (h : O.function_has_type P env f As B = true) {vs : List Value} {fuel : Int} {r : Value}
    (ha : apply O P true fuel f vs = .Ok r) (hvs : O.have_types P env vs As = true) :
    O.has_type P env r B = true := by
  (rw [(hTW.so hO).function_has_type] at h <;> try twf)
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r
  simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', hvs, Bool.false_or] at this
  exact this.2

theorem has_type_pi {P : Program} {env : Env} {v : Value} {ps' : List Param} {B : Ty} :
    O.has_type P env v (.PiType ps' B) = true ↔
      ∃ ps body cenv, v = .ClosureV ps body cenv ∧
        erase_all (O.resolve_all (env_types cenv) (param_types ps)) =
          erase_params (O.resolve_params (env_types env) ps') ∧
        O.pi_has_type P env v ps' B = true ∧ O.pi_terminates P env v ps' = true ∧
        O.congruent P v = true ∧ admitted O P (O.resolve (env_types env) (.PiType ps' B)) v = true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, _, rfl, h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩
  · rintro ⟨ps, body, cenv, rfl, h1, h2, h3, h5, h4⟩
    up_typing
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, h2⟩, ⟨h3, h5⟩, h4⟩

/-- The results of the applications of a function value of the dependent type `ps → B` to
arguments of the types of `ps` are of the type `B`, where the names of `ps` are bound to them. -/
theorem pi_has_type_apply {P : Program} {env : Env} {f : Value} {ps : List Param} {B : Ty}
    (h : O.pi_has_type P env f ps B = true) {vs : List Value} {fuel : Int} {r : Value}
    {bs : List Binding} (hb : bind_all (param_ids ps) vs = .Ok bs)
    (ha : apply O P true fuel f vs = .Ok r) (hvs : ParamsTyped O P env vs ps) :
    O.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r B = true := by
  (rw [(hTW.so hO).pi_has_type] at h <;> try twf)
  simp only [decide_eq_true_eq] at h
  have := h vs fuel r bs
  simp only [hb, ha, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', (params_have_types_iff hO hTW).mpr hvs] at this
  exact this.2

theorem has_type_prim {P : Program} {env : Env} {v : Value} {T : Ty}
    (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType ∨ T = .CharType ∨ T = .RealType ∨
      T = .StringType ∨ (∃ s w, T = .BVType s w) ∨ (∃ e s, T = .FPType e s) ∨
      T = .RoundingModeType) :
    O.has_type P env v T = true ↔ prim_has_type v T = true := by
  constructor
  · intro h
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;> exact h
  · intro h
    up_typing
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;> exact h

end Semantic

/-! ## Lowered values of a type -/

/-- The value `v` of the input has the type `T` in `env`, and is lowered to `v'` as a value of the
kind `k`. -/
def LTyped (O : Oracle) (P : Program) (K : CMap) (C : Codes) (env : Env) (k : LK)
    (T : Ty) (v v' : Value) : Prop :=
  O.has_type P env v T = true ∧ VK K C k v v'

/-- The value `v'` of the lowered program is the lowering, as a value of the kind `k`, of a value
of the type `T` in `env`: what the typing clause of `T` at the kind `k` says of `v'`. -/
def TypingOf (O : Oracle) (P : Program) (K : CMap) (C : Codes) (env : Env) (k : LK)
    (T : Ty) (v' : Value) : Prop :=
  ∃ v, LTyped O P K C env k T v v'

/-- `LTyped` of each component of a tuple, at its kind and its type. -/
def LTypedL (O : Oracle) (P : Program) (K : CMap) (C : Codes) (env : Env) :
    List LK → List Ty → List Value → List Value → Prop
  | [], [], [], [] => True
  | k :: ks, T :: Ts, v :: vs, v' :: vs' =>
    LTyped O P K C env k T v v' ∧ LTypedL O P K C env ks Ts vs vs'
  | _, _, _, _ => False

/-- `LTyped` of each field of a constructor, or component of a dependent tuple but the last, at the
type of its parameter in `env` with the values before it bound to the names of their
parameters. -/
def LTypedPs (O : Oracle) (P : Program) (K : CMap) (C : Codes) :
    Env → List LK → List Param → List Value → List Value → Prop
  | _, [], [], [], [] => True
  | env, k :: ks, .Param x t :: ps, v :: vs, v' :: vs' =>
    LTyped O P K C env k t v v' ∧ LTypedPs O P K C (env_bind env x v) ks ps vs vs'
  | _, _, _, _, _ => False

/-- `LTyped` of each component of a dependent tuple of the parameters `ps` and of the last type
`to`. -/
def LTypedSigma (O : Oracle) (P : Program) (K : CMap) (C : Codes) :
    Env → List LK → List Param → Ty → List Value → List Value → Prop
  | env, [k], [], tb, [v], [v'] => LTyped O P K C env k tb v v'
  | env, k :: ks, .Param x t :: ps, tb, v :: vs, v' :: vs' =>
    LTyped O P K C env k t v v' ∧ LTypedSigma O P K C (env_bind env x v) ks ps tb vs vs'
  | _, _, _, _, _, _ => False

/-- The kinds of the `n` components of a tuple, or of the fields of a value of a datatype, of the
kind `k`: those of a kind of tuples, and any value for the others, which `VK` takes as `VR`. -/
def LK.comps : LK → Nat → List LK
  | .tuple ks, _ => ks
  | .tupd _ ks, _ => ks
  | _, n => List.replicate n .any

/-- The lowering `v'`, at the kind `k`, of a tuple is made of the components `vs'`: a
construction of the constructor of `k` for a tuple lowered to a datatype (`tupd`), and a tuple
otherwise. -/
def LK.TupOf : LK → Value → List Value → Prop
  | .tupd c _, v', vs' => ∃ tps, v' = .ADTV c tps vs'
  | .tuple _, v', vs' | .int, v', vs' | .prim, v', vs' | .any, v', vs' | .data _, v', vs'
  | .code _, v', vs' | .wrap _, v', vs' | .bool, v', vs' | .mset _ _, v', vs'
  | .bv _ _, v', vs' | .char, v', vs' | .real, v', vs' | .unit, v', vs'
  | .sbv _, v', vs' | .fn _ _, v', vs' | .fp _ _, v', vs' | .rm, v', vs' | .str, v', vs'
  | .mmap _ _ _ _, v', vs' | .truth, v', vs' => v' = .TupleV vs'

theorem anyRs_vks {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ {vs vs' : List Value}, AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs' →
      VKs K C (List.replicate vs.length .any) vs vs' CT
  | [], [], _ => trivial
  | _ :: _, _ :: _, .cons h hs => ⟨vk_any.mpr h, anyRs_vks hs⟩

/-- The lowering of a tuple is a tuple of the lowerings of its components, at their kinds. -/
theorem vk_tuple {K : CMap} {C : Codes} {k : LK} {vs : List Value} {v' : Value}
    (h : VK K C k (.TupleV vs) v') :
    ∃ vs', k.TupOf v' vs' ∧ VKs K C (k.comps vs.length) vs vs' := by
  cases k with
  | tuple ks => exact vk_tuple_inv h
  | tupd c ks =>
    cases v' <;> simp only [VK] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨_, ⟨_, rfl⟩, h⟩
  | wrap _ => obtain ⟨_, _, h, -⟩ := h; cases h
  | char => obtain ⟨_, h, -⟩ := h; cases h
  | unit => obtain ⟨h, -⟩ := h; cases h
  | sbv _ => obtain ⟨_, h, -⟩ := h; cases h
  | fp _ _ => obtain ⟨_, h, -⟩ := h; cases h
  | rm => obtain ⟨_, h, -⟩ := h; cases h
  | fn _ _ => obtain ⟨_, _, h, -⟩ := h; cases h
  | truth => obtain ⟨⟨_, _, h⟩, -⟩ := h; cases h
  | mset _ _ | mmap _ _ _ _ => cases v' <;> simp [VK] at h
  | data _ => cases vk_data.mp h
  | code _ => cases (h : Own.CodeR _ _ _)
  | int | prim | bool | bv _ _ | real | str => simp [VK, IsPrim] at h
  | any =>
    cases vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | tuple hs => exact ⟨_, rfl, anyRs_vks hs⟩
    | @kind k _ _ hk _ h =>
      
      cases k with
      | data _ => cases vk_data.mp h
      | mset _ _ | mmap _ _ _ _ => cases v' <;> simp [VK] at h
      | _ => cases hk

/-- The kinds `ks` of the `n` fields of a construction of `c`, of the kind `k`, that is lowered as
at the type arguments `θ`: those of the constructor there, at the kind of its datatype and at
`.any`, or `.any` for each at `.any`. -/
def FieldKs (K : CMap) (k : LK) (c : Id) (θ : List Ty) (n : Nat) (ks : List LK) : Prop :=
  (k = .any ∧ ks = List.replicate n .any) ∨
    ∃ s, (k = .any ∨ k = .data s) ∧ K.kinds c θ = some (s, ks)

/-- The lowering of a value of a datatype is a value of a datatype, whose fields are the
lowerings of its fields. -/
theorem vk_adt {K : CMap} {C : Codes} {k : LK} {c : Id} {tps : List Ty}
    {vs : List Value} {v' : Value} (h : VK K C k (.ADTV c tps vs) v') :
    ∃ c' tps' vs' ks, v' = .ADTV c' tps' vs' ∧
      (∃ θ, K c θ = some c' ∧ FieldKs K k c θ (C.rep c tps vs).length ks) ∧
      VKs K C ks (C.rep c tps vs) vs' := by
  cases k with
  | tuple _ | tupd _ _ => cases v' <;> simp [VK] at h
  | wrap _ => obtain ⟨_, _, h, -⟩ := h; cases h
  | char => obtain ⟨_, h, -⟩ := h; cases h
  | unit => obtain ⟨h, -⟩ := h; cases h
  | sbv _ => obtain ⟨_, h, -⟩ := h; cases h
  | fp _ _ => obtain ⟨_, h, -⟩ := h; cases h
  | rm => obtain ⟨_, h, -⟩ := h; cases h
  | fn _ _ => obtain ⟨_, _, h, -⟩ := h; cases h
  | truth => obtain ⟨⟨_, _, h⟩, -⟩ := h; cases h
  | mset _ _ | mmap _ _ _ _ => cases v' <;> simp [VK] at h
  | code _ => cases (h : Own.CodeR _ _ _)
  | int | prim | bool | bv _ _ | real | str => simp [VK, IsPrim] at h
  | data s =>
    obtain ⟨c', tps', tps0, ks, vs', rfl, hc, hk, hs⟩ := vk_adt_iff.mp h
    exact ⟨_, _, _, _, rfl, ⟨_, hc, .inr ⟨s, .inr rfl, hk⟩⟩, hs⟩
  | any =>
    cases vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | adt hc hs => exact ⟨_, _, _, _, rfl, ⟨_, hc, .inl ⟨rfl, rfl⟩⟩, anyRs_vks hs⟩
    | @kind k _ _ hk _ h =>
      
      cases k with
      | data s =>
        obtain ⟨c', tps', tps0, ks, vs', rfl, hc, hk, hs⟩ := vk_adt_iff.mp h
        exact ⟨_, _, _, _, rfl, ⟨_, hc, .inr ⟨s, .inl rfl, hk⟩⟩, hs⟩
      | mset _ _ | mmap _ _ _ _ => cases v' <;> simp [VK] at h
      | _ => cases hk

/-- The lowering of a set is a set, whose elements are the lowerings of its elements, member by
member. -/
theorem vk_set {K : CMap} {C : Codes} {A : Option Ty} {e : LK} {b : Ty} {xs : List Value}
    {v' : Value} (h : VK K C (.mset A e) (.SetV b xs) v') :
    ∃ b' xs', v' = .SetV b' xs' ∧ Pm (VK K C e) xs xs' := by
  cases v' <;> simp only [VK] at h
  exact ⟨_, _, rfl, h⟩

/-- The lookups of the map of the entries `xs` and the default `d`, with the representatives of the
values of quotients in it, are lowered to those of the entries `xs'` and the default `d'`. -/
def MapRel (K : CMap) (C : Codes) (A : Option Ty) (a b : LK) (kt vt : Ty) (xs : List MapEntry)
    (d : Value) (xs' : List MapEntry) (d' : Value) : Prop :=
  ∃ ys e, RepV C.rep (.MapV kt vt xs d) (.MapV kt vt ys e) ∧
    MapLooks (Own.VK K C a) (Own.VK K C b) A a ys e xs' d'

/-- The lowering of a map is a map, whose lookups and default are the lowerings of those of the map
with the representatives of its keys and values. -/
theorem vk_map {K : CMap} {C : Codes} {A B : Option Ty} {a b : LK} {kt vt : Ty}
    {xs : List MapEntry} {d v' : Value} (h : VK K C (.mmap A B a b) (.MapV kt vt xs d) v') :
    ∃ kt' vt' xs' d', v' = .MapV kt' vt' xs' d' ∧ K.KeyTag A kt' ∧
      MapRel K C A a b kt vt xs d xs' d' := by
  cases v' <;> simp only [VK] at h
  obtain ⟨u, r, h⟩ := h
  cases r with
  | leaf hl => simp [isLeaf] at hl
  | map r rd =>
    simp only [Own.VK] at h
    exact ⟨_, _, _, _, rfl, h.1, _, _, .map r rd, h.2⟩

/-- Where no representatives are chosen, these are the lookups of the map itself. -/
theorem MapRel.look {K : CMap} {C : Codes} (hr : C.Plain) {A : Option Ty} {a b : LK} {kt vt : Ty}
    {xs xs' : List MapEntry} {d d' : Value} (h : MapRel K C A a b kt vt xs d xs' d') :
    MapLooks (fun x y => VK K C a x y) (fun x y => VK K C b x y) A a xs d xs' d' := by
  obtain ⟨ys, e, r, h⟩ := h
  rw [hr] at r
  cases repV_own_eq r
  simpa only [vk_own hr] using h

theorem MapRel.default {K : CMap} {C : Codes} {A : Option Ty} {a b : LK} {kt vt : Ty}
    {xs xs' : List MapEntry} {d d' : Value} (ht : tabAt A a = none) (h : MapRel K C A a b kt vt xs d xs' d') :
    VK K C b d d' := by
  obtain ⟨ys, e, r, h⟩ := h
  cases r with
  | leaf hl => simp [isLeaf] at hl
  | map _ rd => exact vk_rep.mpr ⟨_, rd, mapLooks_default ht h⟩

/-! ## One step of the typing of a lowered value -/

theorem lTypedL_of {P : Program} {K : CMap} {C : Codes} {env : Env} {ks : List LK}
    {ts : List Ty} {vs vs' : List Value}
    (h : List.Forall₂ (fun v t => O.has_type P env v t = true) vs ts) (hk : VKs K C ks vs vs') :
    LTypedL O P K C env ks ts vs vs' := by
  induction h generalizing ks vs' with
  | nil => cases ks <;> cases vs' <;> simp_all [VKs, LTypedL]
  | cons h1 _ ih =>
    cases ks <;> cases vs' <;> simp only [VKs, LTypedL] at hk ⊢
    exact ⟨⟨h1, hk.1⟩, ih hk.2⟩

theorem lTypedPs_of {P : Program} {K : CMap} {C : Codes} {vs : List Value} :
    ∀ {env : Env} {ks : List LK} {ps : List Param} {vs' : List Value},
      ParamsTyped O P env vs ps → VKs K C ks vs vs' → LTypedPs O P K C env ks ps vs vs' := by
  induction vs with
  | nil =>
    intro env ks ps vs' h hk
    cases ps <;> cases ks <;> cases vs' <;> simp_all [ParamsTyped, VKs, LTypedPs]
  | cons v vs ih =>
    intro env ks ps vs' h hk
    rcases ps with _ | ⟨⟨x, t⟩, ps⟩ <;> cases ks <;> cases vs' <;>
      simp only [ParamsTyped, VKs, LTypedPs] at h hk ⊢
    exact ⟨⟨h.1, hk.1⟩, ih h.2 hk.2⟩

theorem lTypedSigma_of {P : Program} {K : CMap} {C : Codes} {tb : Ty}
    {vs : List Value} :
    ∀ {env : Env} {ks : List LK} {ps : List Param} {vs' : List Value},
      SigmaTyped O P env vs ps tb → VKs K C ks vs vs' → LTypedSigma O P K C env ks ps tb vs vs' := by
  induction vs with
  | nil =>
    intro env ks ps vs' h hk
    rcases ps with _ | ⟨⟨x, t⟩, ps⟩ <;> simp [SigmaTyped] at h
  | cons v vs ih =>
    intro env ks ps vs' h hk
    rcases ps with _ | ⟨⟨x, t⟩, ps⟩
    · cases vs with
      | cons _ _ => simp [SigmaTyped] at h
      | nil =>
        rcases ks with _ | ⟨k, _ | _⟩ <;> rcases vs' with _ | ⟨v', _ | _⟩ <;>
          simp_all [SigmaTyped, VKs, LTypedSigma]
        exact ⟨h, hk⟩
    · rcases ks with _ | ⟨k, ks⟩ <;> rcases vs' with _ | ⟨v', vs'⟩ <;>
        simp only [SigmaTyped, VKs, LTypedSigma] at h hk ⊢
      exact ⟨⟨h.1, hk.1⟩, ih h.2 hk.2⟩

theorem pm_typed {P : Program} {K : CMap} {C : Codes} {env : Env} {e : LK} {u : Ty}
    {xs xs' : List Value} (ht : ∀ x ∈ xs, O.has_type P env x u = true)
    (h : Pm (VK K C e) xs xs') : Pm (LTyped O P K C env e u) xs xs' :=
  ⟨fun x hx => let ⟨x', hx', r⟩ := h.1 x hx; ⟨x', hx', ht x hx, r⟩,
    fun x' hx' => let ⟨x, hx, r⟩ := h.2 x' hx'; ⟨x, hx, ht x hx, r⟩⟩

/-- One step of the typing of the lowering `v'` of the value `v` of the type `T`, by cases on `T`:
what the meaning of the typing clause of `T` (its one-step unfolding, `Inox.TypingMeaning`) says
of `v'`, with the values of the input that its parts are the lowerings of. -/
def Unfold (O : Oracle) (P : Program) (K : CMap) (C : Codes) (env : Env) (k : LK) :
    Ty → Value → Value → Prop
  | .RefinementType x U p, v, v' =>
    LTyped O P K C env k U v v' ∧ O.holds P (env_bind env x v) p = true
  | .TupleType ts, v, v' => ∃ vs vs', v = .TupleV vs ∧ k.TupOf v' vs' ∧
    LTypedL O P K C env (k.comps vs.length) ts vs vs'
  | .SigmaType ps tb, v, v' => ∃ vs vs', v = .TupleV vs ∧ k.TupOf v' vs' ∧
    LTypedSigma O P K C env (k.comps vs.length) ps tb vs vs'
  | .SetType u, v, v' => (∃ A e b xs b' xs', k = .mset A e ∧ v = .SetV b xs ∧
    v' = .SetV b' xs' ∧ erase b = erase (O.resolve (env_types env) u) ∧
    (∃ fuel, distinct_values O P fuel xs = .Ok true) ∧ Pm (LTyped O P K C env e u) xs xs') ∨
    -- a set at a kind of no sets: its typing as it is
    ((¬ ∃ A e, k = .mset A e) ∧ LTyped O P K C env k (.SetType u) v v')
  | .MapType u w, v, v' => (∃ A B a b kt vt xs d kt' vt' xs' d', k = .mmap A B a b ∧
    v = .MapV kt vt xs d ∧ v' = .MapV kt' vt' xs' d' ∧
    erase kt = erase (O.resolve (env_types env) u) ∧
    erase vt = erase (O.resolve (env_types env) w) ∧
    (∃ fuel, distinct_values O P fuel (map_keys xs) = .Ok true) ∧
    (∀ x y, MapEntry.MapEntry x y ∈ xs →
      O.has_type P env x u = true ∧ O.has_type P env y w = true) ∧
    K.KeyTag A kt' ∧ MapRel K C A a b kt vt xs d xs' d' ∧
    (tabAt A a = none → LTyped O P K C env b w d d')) ∨
    -- a map at a kind of no maps: its typing as it is
    ((¬ ∃ A B a b, k = .mmap A B a b) ∧ LTyped O P K C env k (.MapType u w) v v')
  | .BagType u, v, v' => VK K C k v v' ∧ ∃ b xs, v = .BagV b xs ∧
    erase b = erase (O.resolve (env_types env) u) ∧
    (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type P env x u = true) ∧
    ∃ fuel, distinct_values O P fuel (bag_elems xs) = .Ok true
  | .ADTType s args, v, v' =>
    match P with
    | .Program _ cs ss _ _ _ =>
      ∃ c tps vs c' tps' vs' ks c0 fields s0 tparams inv eq, v = .ADTV c tps vs ∧
        v' = .ADTV c' tps' vs' ∧ (∃ θ, K c θ = some c' ∧ FieldKs K k c θ (C.rep c tps vs).length ks) ∧
        lookup_ctor cs c = .Ok (.Constructor c0 s fields) ∧
        lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) ∧
        tps = erase_all (O.resolve_all (env_types env) args) ∧
        LTypedPs O P K C (Env.Env (bind_types tparams args (env_types env)) []) ks
          fields (C.rep c tps vs) vs' ∧
        (∀ f, inv = some f → O.invariant_holds P f args (env_types env) v = true) ∧
        ParamsTyped O P (Env.Env (bind_types tparams args (env_types env)) []) vs fields
  | .TypeParameter x, v, v' =>
    match lookup_type (env_types env) x with
    | some (.TypeBinding _ u uenv) => LTyped O P K C (Env.Env uenv []) k u v v'
    | none => (∃ i, v = .GenericV x i) ∧ VK K C k v v'
  | .FunctionType As B, v, v' => VK K C k v v' ∧ ∃ ps body cenv, v = .ClosureV ps body cenv ∧
    erase_all (O.resolve_all (env_types cenv) (param_types ps)) =
      erase_all (O.resolve_all (env_types env) As) ∧
    O.function_has_type P env v As B = true ∧
    (∀ vs fuel r, apply O P true fuel v vs = .Ok r → O.have_types P env vs As = true →
      O.has_type P env r B = true) ∧
    O.function_terminates P env v As = true ∧ O.congruent P v = true ∧
    admitted O P (O.resolve (env_types env) (.FunctionType As B)) v = true
  | .PiType ps' B, v, v' => VK K C k v v' ∧ ∃ ps body cenv, v = .ClosureV ps body cenv ∧
    erase_all (O.resolve_all (env_types cenv) (param_types ps)) =
      erase_params (O.resolve_params (env_types env) ps') ∧
    O.pi_has_type P env v ps' B = true ∧
    (∀ vs fuel r bs, bind_all (param_ids ps') vs = .Ok bs → apply O P true fuel v vs = .Ok r →
      ParamsTyped O P env vs ps' →
      O.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r B = true) ∧
    O.pi_terminates P env v ps' = true ∧ O.congruent P v = true ∧
    admitted O P (O.resolve (env_types env) (.PiType ps' B)) v = true
  | T, v, v' => O.has_type P env v T = true ∧ VK K C k v v'

/-- The representatives that the lowering chooses have the types of the values of quotients that they
represent. -/
def Codes.RepTyped (O : Oracle) (P : Program) (C : Codes) : Prop :=
  ∀ env T c tps vs, O.has_type P env (.ADTV c tps vs) T = true →
    O.has_type P env (.ADTV c tps (C.rep c tps vs)) T = true

theorem Codes.Plain.repTyped {O : Oracle} {P : Program} {C : Codes} (h : C.Plain) :
    C.RepTyped O P := fun _ _ _ _ _ ht => by rw [h]; exact ht

section Unfold
include hO hTW

/-- The typing of a lowered value unfolds one step, for every type, where the representative that
the lowering chooses of a class has the types of the class. -/
theorem typed_unfold {P : Program} {K : CMap} {C : Codes} (hR : C.RepTyped O P)
    {env : Env} {k : LK} :
    ∀ {T : Ty} {v v' : Value}, LTyped O P K C env k T v v' → Unfold O P K C env k T v v'
  | .RefinementType x U p, v, v', ⟨h, hk⟩ => by
    obtain ⟨h1, h2⟩ := (has_type_ref hO hTW).mp h
    exact ⟨⟨h1, hk⟩, h2⟩
  | .TupleType ts, v, v', ⟨h, hk⟩ => by
    obtain ⟨vs, rfl, hs⟩ := (has_type_tuple hO hTW).mp h
    obtain ⟨vs', hv', hks⟩ := vk_tuple hk
    exact ⟨vs, vs', rfl, hv', lTypedL_of hs hks⟩
  | .SigmaType ps tb, v, v', ⟨h, hk⟩ => by
    obtain ⟨vs, rfl, hs⟩ := (has_type_sigma hO hTW).mp h
    obtain ⟨vs', hv', hks⟩ := vk_tuple hk
    exact ⟨vs, vs', rfl, hv', lTypedSigma_of hs hks⟩
  | .SetType u, v, v', ⟨h, hk⟩ => by
    by_cases hks : ∃ A e, k = .mset A e
    · obtain ⟨b, xs, rfl, he, hxs, hd⟩ := (has_type_set hO hTW).mp h
      obtain ⟨A, e, rfl⟩ := hks
      obtain ⟨b', xs', rfl, hm⟩ := vk_set hk
      exact .inl ⟨A, e, b, xs, b', xs', rfl, rfl, rfl, he, hd, pm_typed hxs hm⟩
    · exact .inr ⟨hks, h, hk⟩
  | .MapType u w, v, v', ⟨h, hk⟩ => by
    by_cases hkm : ∃ A B a b, k = .mmap A B a b
    · obtain ⟨kt, vt, xs, d, rfl, hu, hw, hd, hxs, hdist⟩ := (has_type_map hO hTW).mp h
      obtain ⟨A, B, a, b, rfl⟩ := hkm
      obtain ⟨kt', vt', xs', d', rfl, hA, hl⟩ := vk_map hk
      exact .inl ⟨A, B, a, b, kt, vt, xs, d, kt', vt', xs', d', rfl, rfl, rfl, hu, hw, hdist, hxs,
        hA, hl, fun ht => ⟨hd, hl.default ht⟩⟩
    · exact .inr ⟨hkm, h, hk⟩
  | .BagType u, v, v', ⟨h, hk⟩ => ⟨hk, (has_type_bag hO hTW).mp h⟩
  | .ADTType s args, v, v', ⟨h, hk⟩ => by
    obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, htps, hp, hinv⟩ :=
      (has_type_adt hO hTW).mp h
    obtain ⟨c', tps', vs', ks, rfl, hK, hks⟩ := vk_adt hk
    obtain ⟨_, _, _, _, _, _, _, _, _, e, hc2, hs2, -, hp2, -⟩ :=
      (has_type_adt hO hTW).mp (hR _ _ _ _ _ h)
    cases e
    cases hc.symm.trans hc2
    cases hs.symm.trans hs2
    exact ⟨c, tps, vs, c', tps', vs', ks, c0, fields, s0, tparams, inv, eq, rfl, rfl, hK, hc, hs,
      htps, lTypedPs_of hp2 hks, hinv, hp⟩
  | .TypeParameter x, v, v', ⟨h, hk⟩ => by
    simp only [Unfold]
    split
    · rename_i hl; exact ⟨(has_type_tparam_bound hO hTW hl).mp h, hk⟩
    · rename_i hl; exact ⟨(has_type_tparam_free hO hTW hl).mp h, hk⟩
  | .FunctionType As B, v, v', ⟨h, hk⟩ => by
    obtain ⟨ps, body, cenv, rfl, he, hf, ht, hcg, hadm⟩ := (has_type_fn hO hTW).mp h
    exact ⟨hk, ps, body, cenv, rfl, he, hf,
      fun _ _ _ ha hvs => function_has_type_apply hO hTW hf ha hvs, ht, hcg, hadm⟩
  | .PiType ps' B, v, v', ⟨h, hk⟩ => by
    obtain ⟨ps, body, cenv, rfl, he, hf, ht, hcg, hadm⟩ := (has_type_pi hO hTW).mp h
    exact ⟨hk, ps, body, cenv, rfl, he, hf,
      fun _ _ _ _ hb ha hvs => pi_has_type_apply hO hTW hf hb ha hvs, ht, hcg, hadm⟩
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .PropType, _, _, h => h

end Unfold

/-! ## Folding the typing back -/

theorem paramsTyped_of_lTypedPs {P : Program} {K : CMap} {C : Codes} :
    ∀ {env : Env} {ks : List LK} {ps : List Param} {vs vs' : List Value},
      LTypedPs O P K C env ks ps vs vs' → ParamsTyped O P env vs ps
  | _, [], [], [], [], _ => trivial
  | _, _ :: _, .Param _ _ :: _, _ :: _, _ :: _, ⟨⟨h, _⟩, hs⟩ => ⟨h, paramsTyped_of_lTypedPs hs⟩
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h | _, _, _, [], _ :: _, h
  | _, _, _, _ :: _, [], h | _, [], [], _ :: _, _, h | _, _ :: _, .Param _ _ :: _, [], _, h => by
    simp [LTypedPs] at h

section Fold
include hO hTW

end Fold

/-! ## Folding the typing of lowered values from the typings of their parts

The typing clause of a type holds of a lowered value where the typing clauses of its parts hold of
its parts: their values of the input, which `TypingOf` gives, make one of the whole. This is how the
meaning of a typing clause gives the clause back in the intended model (`typingG`), without a
value of the input given beforehand. -/

section LFold
include hO hTW

end LFold

end Inox.Lowered
