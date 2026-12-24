/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Founded
public import Inox.Local
import all Inox.Semantics

@[expose] public section

/-!
# Typing reads only the free variables of a type

A question of the oracle reads its environment only through the free variables of its type, or
of its predicate: the questions it consults are in the same environment, or in that environment
with more bindings in front, at the parts of the type, or in environments that it doesn't take
from its own. So two environments that keep the same bindings for these variables determine the
same answers (`det_swap`): the answer of the question in one environment is determined from the
answers of the questions it consults moved to the other (`det_rel`), as far as the environments
end in the variables `v1` and `v2` that differ.
-/

namespace Inox.Local
open Inox.Semantics

/-! ## Erased types read no variable -/

theorem fv_append_types (z : Id) : ∀ (a b : List Ty),
    occurs_free_types z (append_types a b) = (occurs_free_types z a || occurs_free_types z b)
  | [], _ => by simp [append_types, occurs_free_types]
  | t :: a, b => by
    simp only [append_types, occurs_free_types, fv_append_types z a b, Bool.or_assoc]

mutual
theorem fv_erase (z : Id) : ∀ (t : Ty), occurs_free_type z (erase t) = false
  | .TupleType ts => by simp only [erase, occurs_free_type]; exact fv_erase_all z ts
  | .SetType u => by simp only [erase, occurs_free_type]; exact fv_erase z u
  | .BagType u => by simp only [erase, occurs_free_type]; exact fv_erase z u
  | .MapType u w => by simp only [erase, occurs_free_type, fv_erase z u, fv_erase z w, Bool.or_self]
  | .FunctionType ts u => by
    simp only [erase, occurs_free_type, fv_erase_all z ts, fv_erase z u, Bool.or_self]
  | .ADTType s ts => by simp only [erase, occurs_free_type]; exact fv_erase_all z ts
  | .RefinementType _ u _ => by simp only [erase]; exact fv_erase z u
  | .PiType ps u => by
    simp only [erase, occurs_free_type, fv_erase_params z ps, fv_erase z u, Bool.or_self]
  | .SigmaType ps u => by
    simp only [erase, occurs_free_type, fv_append_types, fv_erase_params z ps, occurs_free_types,
      fv_erase z u, Bool.or_self]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [erase, occurs_free_type]

theorem fv_erase_all (z : Id) : ∀ (ts : List Ty), occurs_free_types z (erase_all ts) = false
  | [] => by simp [erase_all, occurs_free_types]
  | t :: ts => by
    simp only [erase_all, occurs_free_types, fv_erase z t, fv_erase_all z ts, Bool.or_self]

theorem fv_erase_params (z : Id) : ∀ (ps : List Param), occurs_free_types z (erase_params ps) = false
  | [] => by simp [erase_params, occurs_free_types]
  | .Param _ t :: ps => by
    simp only [erase_params, occurs_free_types, fv_erase z t, fv_erase_params z ps, Bool.or_self]
end

/-! ## The environments of questions -/

/-- The variables that the question reads in its environment. -/
def fvQ : Question → Id → Bool
  | .has_type _ _ _ T => fun z => occurs_free_type z T
  | .holds _ _ p => fun z => occurs_free z p
  | .fails _ _ p => fun z => occurs_free z p
  | .prop_holds _ _ p => fun z => occurs_free z p
  | .prop_fails _ _ p => fun z => occurs_free z p
  | .function_has_type _ _ _ Ts U => fun z => occurs_free_type z (.FunctionType Ts U)
  | .pi_has_type _ _ _ ps U => fun z => occurs_free_type z (.PiType ps U)
  | .function_terminates _ _ _ Ts => fun z => occurs_free_types z Ts
  | .pi_terminates _ _ _ ps => fun z => occurs_free_params z ps
  | .sigma_has_type _ _ _ ps U => fun z => occurs_free_type z (.SigmaType ps U)
  | .have_types _ _ _ Ts => fun z => occurs_free_types z Ts
  | .params_have_types _ _ _ ps => fun z => occurs_free_params z ps
  | .all_have_type _ _ _ T => fun z => occurs_free_type z T
  | .bag_has_type _ _ _ T => fun z => occurs_free_type z T
  | .map_has_type _ _ _ T U => fun z => occurs_free_type z T || occurs_free_type z U
  | _ => fun _ => false

/-- The environment of the question. -/
def envQ : Question → Option Env
  | .has_type _ e _ _ | .holds _ e _ | .fails _ e _ | .prop_holds _ e _ | .prop_fails _ e _
  | .function_has_type _ e _ _ _ | .pi_has_type _ e _ _ _ | .function_terminates _ e _ _
  | .pi_terminates _ e _ _ | .sigma_has_type _ e _ _ _ | .have_types _ e _ _
  | .params_have_types _ e _ _ | .all_have_type _ e _ _ | .bag_has_type _ e _ _
  | .map_has_type _ e _ _ _ => some e
  | _ => none

/-- The question in another environment. -/
def setEnv (q : Question) (e : Env) : Question :=
  match q with
  | .has_type P _ v T => .has_type P e v T
  | .holds P _ p => .holds P e p
  | .fails P _ p => .fails P e p
  | .prop_holds P _ p => .prop_holds P e p
  | .prop_fails P _ p => .prop_fails P e p
  | .function_has_type P _ f Ts U => .function_has_type P e f Ts U
  | .pi_has_type P _ f ps U => .pi_has_type P e f ps U
  | .function_terminates P _ f Ts => .function_terminates P e f Ts
  | .pi_terminates P _ f ps => .pi_terminates P e f ps
  | .sigma_has_type P _ vs ps U => .sigma_has_type P e vs ps U
  | .have_types P _ vs Ts => .have_types P e vs Ts
  | .params_have_types P _ vs ps => .params_have_types P e vs ps
  | .all_have_type P _ vs T => .all_have_type P e vs T
  | .bag_has_type P _ xs T => .bag_has_type P e xs T
  | .map_has_type P _ xs T U => .map_has_type P e xs T U
  | q => q

/-- The environment with the variables `v2` in place of the variables `v1` that end it. -/
noncomputable def sw (v1 v2 : List Binding) : Env → Env
  | .Env t w => open Classical in
    if w.drop (w.length - v1.length) = v1 then .Env t (w.take (w.length - v1.length) ++ v2)
    else .Env t w

theorem sw_app (v1 v2 : List Binding) (t : List TypeBinding) (l : List Binding) :
    sw v1 v2 (.Env t (l ++ v1)) = .Env t (l ++ v2) := by
  simp [sw]

section
variable (v1 v2 : List Binding)

/-- The question is in an environment that ends in `v1`, which keeps the bindings of the
variables it reads that it would keep with `v2` in place of `v1`. -/
def Good (q : Question) : Prop :=
  ∃ t l, envQ q = some (.Env t (l ++ v1)) ∧
    ∀ z, fvQ q z = true → lookup_var (l ++ v1) z = lookup_var (l ++ v2) z

/-- The question with `v2` in place of `v1`. -/
noncomputable def swQ (q : Question) : Question :=
  match envQ q with
  | some e => setEnv q (sw v1 v2 e)
  | none => q

/-- The question with `v2` in place of `v1`, where that keeps the bindings it reads. -/
noncomputable def gsw (r : Question) : Question :=
  open Classical in if Good v1 v2 r then swQ v1 v2 r else r

end

/-- Questions in environments that keep the same bindings of the variables they read. -/
def Rel (q q' : Question) : Prop := q' = q ∨ ∃ v1 v2, Good v1 v2 q ∧ q' = swQ v1 v2 q

/-- A question that the definition of a question of `Good` consults, in its environment with
bindings `bs` in front, that reads the variables it reads out of `bs`, is of `Good` too. -/
theorem gsw_sub {v1 v2 : List Binding} {p : Id → Bool} {t : List TypeBinding} {l : List Binding}
    (hq : ∀ z, p z = true → lookup_var (l ++ v1) z = lookup_var (l ++ v2) z) (bs : List Binding)
    {r : Question}
    (he : envQ r = some (.Env t (bs ++ (l ++ v1))))
    (hs : ∀ z, fvQ r z = true → (∀ b ∈ bs, match b with | .Binding x _ => z ≠ x) → p z = true) :
    gsw v1 v2 r = setEnv r (.Env t (bs ++ (l ++ v2))) := by
  have hg : Good v1 v2 r := ⟨t, bs ++ l, by simpa using he, fun z hz => by
    simp only [List.append_assoc]
    refine lookup_append_of bs fun hb => hq z (hs z hz fun b hb' => ?_)
    cases b with
    | Binding x _ => exact fun e => hb _ hb' e.symm⟩
  simp only [gsw, ite_eq_left hg, swQ, he]
  rw [← List.append_assoc, sw_app, List.append_assoc]

/-- The identifiers of bindings. -/
def bIds (bs : List Binding) : List Id := bs.map fun | .Binding x _ => x

macro "gsub" bs:term : tactic => `(tactic|
  (intros; first
    | (rw [gsw_sub h $bs rfl (by intro z hz _; simp_all [fvQ, occurs_free_type, fv_erase,
        fv_erase_all, fv_erase_params, occurs_free_params, occurs_free_types, param_ids, mem_id])]; rfl)
    | (rw [gsw_sub h $bs rfl (by
        intro z hz hb; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hb
        simp_all [fvQ, occurs_free_type, occurs_free_params, param_ids, mem_id])]; rfl)))

/-- Environments that keep the same bindings of the variables of a match that pairs variables
with themselves give them equivalent values. -/
theorem rel_agree {ps : List IdPair} (hd : Equivalent.Diag ps) {pe : Id → Prop}
    (hf : ∀ x y, IdPair.IdPair x y ∈ ps → pe x) {v1 v2 : List Binding}
    (ha : ∀ z, pe z → lookup_var v1 z = lookup_var v2 z) : Equivalent.Rel [] ps v1 v2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  have hxy := hd x y (hm _ List.mem_cons_self)
  subst hxy
  rw [Equivalent.lookup_eq, ha x (hf x x (hm _ List.mem_cons_self)), ← Equivalent.lookup_eq]
  exact Equivalent.lookup_refl v2 x fun v _ => Equivalent.eqv_refl v

/-- Typings in environments that keep the same bindings of the free variables of the type are
equivalent questions. -/
theorem sq_has_type_agree {P : Program} {tys : List TypeBinding} {v1 v2 : List Binding}
    {v : Value} {T : Ty}
    (ha : ∀ z, occurs_free_type z T = true → lookup_var v1 z = lookup_var v2 z) :
    QEquiv.SQ (.has_type P (.Env tys v1) v T) (.has_type P (.Env tys v2) v T) := by
  obtain ⟨ps, h, hd⟩ := Equivalent.refl_type (Equivalent.TEq.self tys) Equivalent.Diag.nil T
  refine .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, tys, v1, v2, [], rfl, rfl, ps, h, ?_⟩))
  refine rel_agree hd (pe := fun z => occurs_free_type z T = true) (fun x y hm => ?_) ha
  exact ((Equivalent.fr_all _).2 T (Nat.lt_succ_self _) [] T ps h x y hm).2.2.1

/-- Typings of parameters in environments that keep the same bindings of the free variables of
the parameters are equivalent questions. -/
theorem sq_pht_agree {P : Program} {tys : List TypeBinding} {v1 v2 : List Binding}
    {vs : List Value} {ps : List Param}
    (ha : ∀ z, occurs_free_params z ps = true → lookup_var v1 z = lookup_var v2 z) :
    QEquiv.SQ (.params_have_types P (.Env tys v1) vs ps)
      (.params_have_types P (.Env tys v2) vs ps) := by
  obtain ⟨xs, h, hd⟩ := Equivalent.refl_params (tys1 := tys) (tys2 := tys) ps [] Equivalent.Diag.nil
    fun _ t _ rho hd => Equivalent.refl_type (Equivalent.TEq.self tys) hd t
  refine .inr (.step (.params_have_types (Equivalent.values_refl' vs)
    ⟨tys, tys, v1, v2, [], rfl, rfl, xs, h, ?_⟩))
  refine rel_agree hd (pe := fun z => occurs_free_params z ps = true) (fun x y hm => ?_) ha
  exact (Equivalent.fr_params ps ps [] (fun _ t _ pre u =>
    (Equivalent.fr_all _).2 t (Nat.lt_succ_self _) pre u) xs h x y hm).2.2.1

/-- A value of the type of a parameter in what a quantifier over it captures of an environment
is of it in the environment, as the oracle answers equivalent questions alike. -/
theorem has_type_uncapture {O : Oracle} {P' : Program} (_hO : O.Sound) (hT : O.TypingWF P')
    {Q : Program} {tys : List TypeBinding} {vars : List Binding} {x : Id} {v : Value} {T : Ty}
    (h : O.has_type Q (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))) v T = true) :
    O.has_type Q (.Env tys vars) v T = true := by
  have hc : capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true)) =
      .Env tys (env_vars (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  rw [hc] at h
  have := hT.respecting _ _ (sq_has_type_agree (P := Q) (v := v) (T := T) (tys := tys)
    (v1 := env_vars (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))))
    (v2 := vars) (fun z hz => agree_capture _ tys vars z
      (by simp [occurs_free, occurs_free_params, hz])))
  simp only [Oracle.answer] at this
  rw [← this]; exact h

/-- Values are of parameters in what a quantifier over them captures of an environment where
they are of them in the environment, as the oracle determines its true answers. -/
theorem pht_capture_iff {O : Oracle} {P' : Program} (_hO : O.Sound) (hT : O.TypingWF P')
    {Q : Program} {env : Env} {vs : List Value} {ps : List Param} :
    O.params_have_types Q (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ↔
      O.params_have_types Q env vs ps = true := by
  obtain ⟨tys, vars⟩ := env
  have heq : ∀ z, occurs_free_params z ps = true →
      lookup_var (env_vars (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))) z =
        lookup_var vars z := fun z hz =>
    agree_capture _ tys vars z (by simp [occurs_free, hz])
  have hc : capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)) =
      .Env tys (env_vars (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  rw [hc]
  have := hT.respecting _ _ (sq_pht_agree (P := Q) (vs := vs) (tys := tys) heq)
  simp only [Oracle.answer] at this
  rw [this]

end Inox.Local
