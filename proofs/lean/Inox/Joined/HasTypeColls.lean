/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingOf
public import Inox.Joined.HasColls
public import Inox.Joined.Up
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The values that the semantics types have distinct sets and maps
`has_type` asks of a set that the semantics finds its elements distinct, and of a map its keys
(`has_type_set`, `has_type_map`), so the sets and maps that a value of a type consists of, outside
of function values, are of `Dist` (`hasColls_of_has_type`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lowered

section
variable {O : Oracle} {P : Program}

theorem paramsTyped_mem : ∀ {env : Env} {vs : List Value} {ps : List Param},
    ParamsTyped O P env vs ps → ∀ a ∈ vs, ∃ env' t, O.has_type P env' a t = true
  | _, [], [], _ => fun _ h => by cases h
  | env, v :: vs, .Param x t :: ps, h => by
    simp only [ParamsTyped] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨env, t, h.1⟩
    · exact paramsTyped_mem h.2 a ha
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [ParamsTyped] at h

theorem sigmaTyped_mem {B0 : Ty} : ∀ {env : Env} {vs : List Value} {ps : List Param},
    SigmaTyped O P env vs ps B0 → ∀ a ∈ vs, ∃ env' t, O.has_type P env' a t = true
  | env, [v], [], h => fun a ha => by
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨env, B0, h⟩
  | env, v :: vs, .Param x t :: ps, h => by
    simp only [SigmaTyped] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨env, t, h.1⟩
    · exact sigmaTyped_mem h.2 a ha
  | _, [], [], h | _, _ :: _ :: _, [], h | _, [], .Param _ _ :: _, h => by simp [SigmaTyped] at h

theorem forall₂_exists_of_mem {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ a ∈ xs, ∃ b, R a b
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons h hs => fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, h⟩
    · exact forall₂_exists_of_mem hs a ha

variable (hO : O.Sound) (hTW : O.Answered)
include hO hTW

/-- The sets and maps that a value the semantics types consists of are distinct for the
semantics, by sizes. -/
theorem hasColls_of_has_type_sz :
    ∀ n (v : Value), sizeOf v < n → ∀ m (env : Env) (T : Ty),
      sizeOf (env_types env) + sizeOf T < m → O.has_type P env v T = true →
      HasColls (Dist O P) v := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  have IH : ∀ a, sizeOf a < sizeOf v → ∀ env T, O.has_type P env a T = true →
      HasColls (Dist O P) a :=
    fun a ha env T h => ihn a (by omega) _ env T (Nat.lt_succ_self _) h
  induction m with
  | zero => intro env T h; omega
  | succ m ihm =>
  intro env T hm h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType
  | BVType _ _ | FPType _ _ =>
    rw [has_type_prim hO hTW (by simp)] at h
    exact .other (by rintro _ rfl; simp [prim_has_type] at h) (by rintro _ _ _ rfl; simp [prim_has_type] at h)
      (by rintro _ _ rfl; simp [prim_has_type] at h) (by rintro _ _ _ _ rfl; simp [prim_has_type] at h)
  | PropType =>
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    exact .other (by rintro _ rfl; simp at h) (by rintro _ _ _ rfl; simp at h)
      (by rintro _ _ rfl; simp at h) (by rintro _ _ _ _ rfl; simp at h)
  | TypeParameter x =>
    cases hl : lookup_type (env_types env) x with
    | none =>
      obtain ⟨i, rfl⟩ := (has_type_tparam_free hO hTW hl).mp h
      exact .other (by simp) (by simp) (by simp) (by simp)
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [has_type_tparam_bound hO hTW hl] at h
      have hs := lookup_type_size2 hl
      exact ihm (.Env uenv []) u (by show sizeOf uenv + sizeOf u < m; simp at hm; omega) h
  | TupleType ts =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp h
    refine .tuple fun a ha => ?_
    obtain ⟨t, hat⟩ := forall₂_exists_of_mem hvs a ha
    exact IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env t hat
  | SetType u =>
    obtain ⟨b, xs, rfl, -, hxs, hd⟩ := (has_type_set hO hTW).mp h
    exact .set hd fun x hx => IH x (by have := List.sizeOf_lt_of_mem hx; simp; omega) env u (hxs x hx)
  | BagType u =>
    obtain ⟨b, xs, rfl, -⟩ := (has_type_bag hO hTW).mp h
    exact .other (by simp) (by simp) (by simp) (by simp)
  | MapType u w =>
    obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hxs, hdv⟩ := (has_type_map hO hTW).mp h
    exact .map hdv
      (fun a c hx => IH a (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u (hxs a c hx).1)
      (fun a c hx => IH c (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env w (hxs a c hx).2)
      (IH d (by simp) env w hd)
  | RefinementType y u p =>
    exact ihm env u (by simp at hm; omega) ((has_type_ref hO hTW).mp h).1
  | FunctionType As B =>
    obtain ⟨ps, body, cenv, rfl, -⟩ := (has_type_fn hO hTW).mp h
    exact .other (by simp) (by simp) (by simp) (by simp)
  | «PiType» ps B =>
    obtain ⟨ps', body, cenv, rfl, -⟩ := (has_type_pi hO hTW).mp h
    exact .other (by simp) (by simp) (by simp) (by simp)
  | «SigmaType» ps B0 =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp h
    exact .tuple fun a ha => by
      obtain ⟨env', t, h⟩ := sigmaTyped_mem hvs a ha
      exact IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t h
  | «ADTType» s args =>
    cases P with
    | Program fs cs ss is fe ft =>
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, htps, hp, hinv⟩ :=
      (has_type_adt hO hTW).mp h
    exact .adt fun a ha => by
      obtain ⟨env', t, h⟩ := paramsTyped_mem hp a ha
      exact IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t h

/-- The sets and maps that a value the semantics types consists of are distinct for the
semantics, outside of what its function values capture. -/
theorem hasColls_of_has_type {env : Env} {v : Value} {T : Ty} (h : O.has_type P env v T = true) :
    HasColls (Dist O P) v :=
  hasColls_of_has_type_sz hO hTW _ v (Nat.lt_succ_self _) _ env T (Nat.lt_succ_self _) h

end

end Inox.Joined
