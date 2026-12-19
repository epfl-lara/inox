/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.LocalTyping

/-!
# Typing at closed types reads no environment

A type is closed (`tyClosed`) when it has no type parameters, no refinements and no dependent
types, and its datatypes have no type arguments. Typing at such a type reads neither the values
nor the types that its environment binds: the questions it consults are at closed types too, in
the same environment, and those that read the types of the environment only resolve closed types
or call invariants without type arguments. So a typing at a closed type is determined alike in
any two environments, from one with type bindings (`det_has_type_closed`), which `det_rel` gives from the agreement of the
definitions of the questions with their types moved to other bindings (`rel_comm_tys`).
-/

namespace Inox.Local
open Inox.Semantics Classical

mutual
/-- The type has no type parameters, refinements or dependent types, and its datatypes have no
type arguments. -/
def tyClosed : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts => tysClosed ts
  | .SetType u | .BagType u => tyClosed u
  | .MapType u w => tyClosed u && tyClosed w
  | .FunctionType ts u => tysClosed ts && tyClosed u
  | .ADTType _ args => args.isEmpty
  | _ => false
/-- `tyClosed` of each type. -/
def tysClosed : List Ty → Bool
  | [] => true
  | t :: ts => tyClosed t && tysClosed ts
end

mutual
theorem erase_closed : ∀ {t : Ty}, tyClosed t = true → erase t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [erase]
  | .TupleType ts, h => by simp only [tyClosed] at h; simp [erase, erase_all_closed h]
  | .SetType u, h => by simp only [tyClosed] at h; simp [erase, erase_closed h]
  | .BagType u, h => by simp only [tyClosed] at h; simp [erase, erase_closed h]
  | .MapType u w, h => by
    simp only [tyClosed, Bool.and_eq_true] at h; simp [erase, erase_closed h.1, erase_closed h.2]
  | .FunctionType ts u, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [erase, erase_all_closed h.1, erase_closed h.2]
  | .ADTType s args, h => by
    simp only [tyClosed, List.isEmpty_iff] at h; subst h; simp [erase, erase_all]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyClosed] at h
theorem erase_all_closed : ∀ {ts : List Ty}, tysClosed ts = true → erase_all ts = ts
  | [], _ => by simp [erase_all]
  | t :: ts, h => by
    simp only [tysClosed, Bool.and_eq_true] at h
    simp [erase_all, erase_closed h.1, erase_all_closed h.2]
end

mutual
theorem fv_closed (z : Id) : ∀ {t : Ty}, tyClosed t = true → occurs_free_type z t = false
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [occurs_free_type]
  | .TupleType ts, h => by simp only [tyClosed] at h; simp [occurs_free_type, fvs_closed z h]
  | .SetType u, h => by simp only [tyClosed] at h; simp [occurs_free_type, fv_closed z h]
  | .BagType u, h => by simp only [tyClosed] at h; simp [occurs_free_type, fv_closed z h]
  | .MapType u w, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [occurs_free_type, fv_closed z h.1, fv_closed z h.2]
  | .FunctionType ts u, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [occurs_free_type, fvs_closed z h.1, fv_closed z h.2]
  | .ADTType s args, h => by
    simp only [tyClosed, List.isEmpty_iff] at h; subst h; simp [occurs_free_type, occurs_free_types]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyClosed] at h
theorem fvs_closed (z : Id) : ∀ {ts : List Ty}, tysClosed ts = true →
    occurs_free_types z ts = false
  | [], _ => by simp [occurs_free_types]
  | t :: ts, h => by
    simp only [tysClosed, Bool.and_eq_true] at h
    simp [occurs_free_types, fv_closed z h.1, fvs_closed z h.2]
end

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
theorem resolve_closed (tys : List TypeBinding) : ∀ {t : Ty}, tyClosed t = true →
    O.resolve tys t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    rw [hO.resolve]
  | .TupleType ts, h => by
    simp only [tyClosed] at h; rw [hO.resolve]; simp [resolve_all_closed tys h]
  | .SetType u, h => by
    simp only [tyClosed] at h; rw [hO.resolve]; simp [resolve_closed tys h]
  | .BagType u, h => by
    simp only [tyClosed] at h; rw [hO.resolve]; simp [resolve_closed tys h]
  | .MapType u w, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [resolve_closed tys h.1, resolve_closed tys h.2]
  | .FunctionType ts u, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [resolve_all_closed tys h.1, resolve_closed tys h.2]
  | .ADTType s args, h => by
    simp only [tyClosed, List.isEmpty_iff] at h; subst h
    rw [hO.resolve]; simp [hO.resolve_all]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyClosed] at h
theorem resolve_all_closed (tys : List TypeBinding) : ∀ {ts : List Ty}, tysClosed ts = true →
    O.resolve_all tys ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [tysClosed, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp [resolve_closed tys h.1, resolve_all_closed tys h.2]
end

end

mutual
/-- The type has no type parameters, refinements or dependent types: `tyClosed` but with
datatypes of type arguments of their own. -/
def tyGround : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts => tysGround ts
  | .SetType u | .BagType u => tyGround u
  | .MapType u w => tyGround u && tyGround w
  | .FunctionType ts u => tysGround ts && tyGround u
  | .ADTType _ args => tysGround args
  | _ => false
/-- `tyGround` of each type. -/
def tysGround : List Ty → Bool
  | [] => true
  | t :: ts => tyGround t && tysGround ts
end

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
theorem resolve_ground (tys : List TypeBinding) : ∀ {t : Ty}, tyGround t = true →
    O.resolve tys t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    rw [hO.resolve]
  | .TupleType ts, h => by
    simp only [tyGround] at h; rw [hO.resolve]; simp [resolve_all_ground tys h]
  | .SetType u, h => by
    simp only [tyGround] at h; rw [hO.resolve]; simp [resolve_ground tys h]
  | .BagType u, h => by
    simp only [tyGround] at h; rw [hO.resolve]; simp [resolve_ground tys h]
  | .MapType u w, h => by
    simp only [tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [resolve_ground tys h.1, resolve_ground tys h.2]
  | .FunctionType ts u, h => by
    simp only [tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [resolve_all_ground tys h.1, resolve_ground tys h.2]
  | .ADTType s args, h => by
    simp only [tyGround] at h; rw [hO.resolve]; simp [resolve_all_ground tys h]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyGround] at h
theorem resolve_all_ground (tys : List TypeBinding) : ∀ {ts : List Ty}, tysGround ts = true →
    O.resolve_all tys ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [tysGround, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp [resolve_ground tys h.1, resolve_all_ground tys h.2]
end

end

theorem bind_types_nil (ids : List Id) (tys : List TypeBinding) : bind_types ids [] tys = [] := by
  cases ids <;> rfl

/-! ## Questions at closed types -/

/-- The question is at closed types, or calls an invariant without type arguments. -/
def CQ : Question → Bool
  | .has_type _ _ _ t | .has_shape _ _ _ t | .all_have_type _ _ _ t | .all_have_shape _ _ _ t
  | .bag_has_type _ _ _ t | .bag_has_shape _ _ _ t => tyClosed t
  | .have_types _ _ _ ts | .have_shapes _ _ _ ts | .function_terminates _ _ _ ts => tysClosed ts
  | .map_has_type _ _ _ t u | .map_has_shape _ _ _ t u => tyClosed t && tyClosed u
  | .function_has_type _ _ _ ts u | .function_has_shape _ _ _ ts u => tysClosed ts && tyClosed u
  | .invariant_holds _ _ args _ _ => args.isEmpty
  | _ => false

/-- The types that the question reads. -/
def tysOf : Question → Option (List TypeBinding)
  | .has_type _ e _ _ | .has_shape _ e _ _ | .all_have_type _ e _ _ | .all_have_shape _ e _ _
  | .bag_has_type _ e _ _ | .bag_has_shape _ e _ _ | .have_types _ e _ _ | .have_shapes _ e _ _
  | .function_terminates _ e _ _ | .map_has_type _ e _ _ _ | .map_has_shape _ e _ _ _
  | .function_has_type _ e _ _ _ | .function_has_shape _ e _ _ _ => some (env_types e)
  | .invariant_holds _ _ _ t _ => some t
  | _ => none

/-- The environment with the types `t2`. -/
def reT (t2 : List TypeBinding) : Env → Env
  | .Env _ w => .Env t2 w

/-- The question with the types `t2`. -/
def retys (t2 : List TypeBinding) : Question → Question
  | .has_type P e v t => .has_type P (reT t2 e) v t
  | .has_shape P e v t => .has_shape P (reT t2 e) v t
  | .all_have_type P e vs t => .all_have_type P (reT t2 e) vs t
  | .all_have_shape P e vs t => .all_have_shape P (reT t2 e) vs t
  | .bag_has_type P e xs t => .bag_has_type P (reT t2 e) xs t
  | .bag_has_shape P e xs t => .bag_has_shape P (reT t2 e) xs t
  | .have_types P e vs ts => .have_types P (reT t2 e) vs ts
  | .have_shapes P e vs ts => .have_shapes P (reT t2 e) vs ts
  | .function_terminates P e f ts => .function_terminates P (reT t2 e) f ts
  | .map_has_type P e xs t u => .map_has_type P (reT t2 e) xs t u
  | .map_has_shape P e xs t u => .map_has_shape P (reT t2 e) xs t u
  | .function_has_type P e f ts u => .function_has_type P (reT t2 e) f ts u
  | .function_has_shape P e f ts u => .function_has_shape P (reT t2 e) f ts u
  | .invariant_holds P f args _ v => .invariant_holds P f args t2 v
  | q => q

/-- Questions at closed types, with type bindings, with their types moved to other bindings.
Without type bindings, the erased typing of the results of functions and their typing are the
same question, which they are not elsewhere. -/
def TRel (q q' : Question) : Prop :=
  q' = q ∨ ∃ t2, CQ q = true ∧ tysOf q ≠ some [] ∧ q' = retys t2 q

/-- The questions at closed types that read the types `t`, moved to `t2`. -/
noncomputable def gt (t t2 : List TypeBinding) (r : Question) : Question :=
  open Classical in if CQ r = true ∧ tysOf r = some t then retys t2 r else r

theorem gt_rel (t t2 : List TypeBinding) (ht : t ≠ []) (r : Question) : TRel r (gt t t2 r) := by
  unfold gt
  split
  · next h => exact .inr ⟨t2, h.1, by rw [h.2]; simpa using ht, rfl⟩
  · exact .inl rfl

theorem gt_off {t t2 : List TypeBinding} {r : Question} (ht : tysOf r ≠ some t) :
    gt t t2 r = r := by
  simp [gt, ht]

theorem gt_of {t t2 : List TypeBinding} {r : Question} (hc : CQ r = true)
    (ht : tysOf r = some t) : gt t t2 r = retys t2 r := by
  simp [gt, hc, ht]

set_option hygiene false in
/-- Moves a consulted question at closed types to the other bindings. -/
macro "gmove" : tactic => `(tactic|
  (intros; apply gt_of <;> simp_all [CQ, tysOf, env_types, tyClosed, tysClosed]))

theorem call_tys {O : Oracle} {P : Program} {g : Bool} {n : Int} (f : Id) (t t2 : List TypeBinding)
    (vs : List Value) : call O P g n f [] t vs = call O P g n f [] t2 vs := by
  rw [call, call]
  simp only [bind_types_nil]

theorem call_with_tys {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int}
    (f : Id) (t t2 : List TypeBinding) (vs : List Value) :
    call_with O qa P g n f [] t vs = call_with O qa P g n f [] t2 vs := by
  rw [call_with, call_with]
  simp only [bind_types_nil]

/-- Guarded application reads the answers through a map of questions as it reads them directly,
where the map leaves the questions of guarded evaluation alone. -/
theorem apply_with_comp {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool}
    {H : Question → Question}
    (h1 : ∀ P env p, H (.assumption_holds P env p) = .assumption_holds P env p)
    (h2 : ∀ P env p, H (.assumption_fails P env p) = .assumption_fails P env p)
    (n : Int) (f : Value) (vs : List Value) :
    apply_with O (qa ∘ H) P g n f vs = apply_with O qa P g n f vs :=
  apply_with_congr' (fun _ => ⟨fun P env p => by simp [Function.comp, h1],
    fun P env p => by simp [Function.comp, h2]⟩) n f vs

/-- Moving the types of questions at closed types leaves the questions of guarded evaluation
alone. -/
theorem agree_gt (t t2 : List TypeBinding) (qa : Question → Bool) :
    AgreeGuard (qa ∘ gt t t2) qa :=
  ⟨fun _ _ _ => by simp [Function.comp, gt, CQ], fun _ _ _ => by simp [Function.comp, gt, CQ]⟩

set_option maxHeartbeats 4000000 in
/-- The definitions of questions of `TRel` agree, with the questions they consult in `TRel`. -/
theorem rel_comm_tys {O : Oracle} (hO : O.Sound) : ∀ q q', TRel q q' →
    ∃ g : Question → Question, (∀ r, TRel r (g r)) ∧
      ∀ qa, O.rhsWith qa q' = O.rhsWith (qa ∘ g) q := by
  rintro q q' (rfl | ⟨t2, hc, hne, rfl⟩)
  · exact ⟨id, fun r => .inl rfl, fun qa => rfl⟩
  have hid : ∀ r, TRel r (id r) := fun r => .inl rfl
  cases q with
  | has_type P env v T =>
    obtain ⟨t, w⟩ := env
    have hg := gt_rel t t2 (by simpa [tysOf, env_types] using hne)
    simp only [CQ] at hc
    simp only [retys, reT]
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _
    | FPType _ _ | RoundingModeType => exact ⟨id, hid, fun qa => rfl⟩
    | TupleType ts =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ vs, gt t t2 (.have_types P (.Env t w) vs ts) =
          .have_types P (.Env t2 w) vs ts := by gmove
      simp only [Oracle.rhsWith, Function.comp, e1]
    | SetType u =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ vs, gt t t2 (.all_have_type P (.Env t w) vs u) =
          .all_have_type P (.Env t2 w) vs u := by gmove
      simp only [tyClosed] at hc
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith, Function.comp,
        e1, env_types]
      all_goals (try simp only [resolve_closed hO t hc, resolve_closed hO t2 hc])
    | BagType u =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ xs, gt t t2 (.bag_has_type P (.Env t w) xs u) =
          .bag_has_type P (.Env t2 w) xs u := by gmove
      simp only [tyClosed] at hc
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith, Function.comp,
        e1, env_types]
      all_goals (try simp only [resolve_closed hO t hc, resolve_closed hO t2 hc])
    | MapType u u' =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ d, gt t t2 (.has_type P (.Env t w) d u') = .has_type P (.Env t2 w) d u' := by
        gmove
      have e2 : ∀ xs, gt t t2 (.map_has_type P (.Env t w) xs u u') =
          .map_has_type P (.Env t2 w) xs u u' := by gmove
      simp only [tyClosed, Bool.and_eq_true] at hc
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith, Function.comp,
        e1, e2, env_types]
      all_goals (try simp only [resolve_closed hO t hc.1, resolve_closed hO t2 hc.1,
        resolve_closed hO t hc.2, resolve_closed hO t2 hc.2])
    | FunctionType ts u =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ f, gt t t2 (.function_has_type P (.Env t w) f ts u) =
          .function_has_type P (.Env t2 w) f ts u := by gmove
      have e2 : ∀ f, gt t t2 (.function_terminates P (.Env t w) f ts) =
          .function_terminates P (.Env t2 w) f ts := by gmove
      simp only [tyClosed, Bool.and_eq_true] at hc
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith, Function.comp,
        e1, e2, env_types]
      all_goals (try simp only [resolve_all_closed hO t hc.1, resolve_all_closed hO t2 hc.1,
        resolve_closed hO t (t := .FunctionType ts u) (by simp [tyClosed, hc.1, hc.2]),
        resolve_closed hO t2 (t := .FunctionType ts u) (by simp [tyClosed, hc.1, hc.2])])
    | ADTType s args =>
      simp only [tyClosed, List.isEmpty_iff] at hc
      subst hc
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ f, gt t t2 (.invariant_holds P f [] t v) = .invariant_holds P f [] t2 v := by
        intro f; apply gt_of <;> simp [CQ, tysOf]
      have e2 : ∀ vs fields, gt t t2 (.params_have_types P (.Env [] []) vs fields) =
          .params_have_types P (.Env [] []) vs fields := by
        intros; simp [gt, CQ]
      simp only [Oracle.rhsWith, Function.comp, env_types, bind_types_nil,
        resolve_all_closed hO t (rfl : tysClosed [] = true),
        resolve_all_closed hO t2 (rfl : tysClosed [] = true), e1, e2]
    | TypeParameter _ | RefinementType _ _ _ | PropType | PiType _ _ | SigmaType _ _ =>
      simp [tyClosed] at hc
  | has_shape P env v T =>
    obtain ⟨t, w⟩ := env
    have hg := gt_rel t t2 (by simpa [tysOf, env_types] using hne)
    simp only [CQ] at hc
    simp only [retys, reT]
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _
    | FPType _ _ | RoundingModeType => exact ⟨id, hid, fun qa => rfl⟩
    | TupleType ts =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ vs, gt t t2 (.have_shapes P (.Env t w) vs ts) =
          .have_shapes P (.Env t2 w) vs ts := by gmove
      simp only [Oracle.rhsWith, Function.comp, e1]
    | SetType u =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ vs, gt t t2 (.all_have_shape P (.Env t w) vs u) =
          .all_have_shape P (.Env t2 w) vs u := by gmove
      simp only [Oracle.rhsWith, Function.comp, e1]
    | BagType u =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ xs, gt t t2 (.bag_has_shape P (.Env t w) xs u) =
          .bag_has_shape P (.Env t2 w) xs u := by gmove
      simp only [Oracle.rhsWith, Function.comp, e1]
    | MapType u u' =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ d, gt t t2 (.has_shape P (.Env t w) d u') = .has_shape P (.Env t2 w) d u' := by
        gmove
      have e2 : ∀ xs, gt t t2 (.map_has_shape P (.Env t w) xs u u') =
          .map_has_shape P (.Env t2 w) xs u u' := by gmove
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
    | FunctionType ts u =>
      refine ⟨gt t t2, hg, fun qa => ?_⟩
      have e1 : ∀ f, gt t t2 (.function_has_shape P (.Env t w) f ts u) =
          .function_has_shape P (.Env t2 w) f ts u := by gmove
      simp only [tyClosed, Bool.and_eq_true] at hc
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith, Function.comp,
        e1, env_types]
      all_goals (try simp only [resolve_all_closed hO t hc.1, resolve_all_closed hO t2 hc.1,
        resolve_closed hO t (t := .FunctionType ts u) (by simp [tyClosed, hc.1, hc.2]),
        resolve_closed hO t2 (t := .FunctionType ts u) (by simp [tyClosed, hc.1, hc.2])])
    | ADTType s args =>
      simp only [tyClosed, List.isEmpty_iff] at hc
      subst hc
      refine ⟨id, hid, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp_id, env_types, bind_types_nil,
        resolve_all_closed hO t (rfl : tysClosed [] = true),
        resolve_all_closed hO t2 (rfl : tysClosed [] = true)]
    | TypeParameter _ | RefinementType _ _ _ | PropType | PiType _ _ | SigmaType _ _ =>
      simp [tyClosed] at hc
  | have_types P env vs ts =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    cases vs with
    | nil => rfl
    | cons v vs =>
      cases ts with
      | nil => rfl
      | cons T ts =>
        simp only [CQ, tysClosed, Bool.and_eq_true] at hc
        have e1 : gt t t2 (.has_type P (.Env t w) v T) = .has_type P (.Env t2 w) v T :=
          gt_of (by simp [CQ, hc.1]) rfl
        have e2 : gt t t2 (.have_types P (.Env t w) vs ts) = .have_types P (.Env t2 w) vs ts :=
          gt_of (by simp [CQ, hc.2]) rfl
        simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | have_shapes P env vs ts =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    cases vs with
    | nil => rfl
    | cons v vs =>
      cases ts with
      | nil => rfl
      | cons T ts =>
        simp only [CQ, tysClosed, Bool.and_eq_true] at hc
        have e1 : gt t t2 (.has_shape P (.Env t w) v T) = .has_shape P (.Env t2 w) v T :=
          gt_of (by simp [CQ, hc.1]) rfl
        have e2 : gt t t2 (.have_shapes P (.Env t w) vs ts) = .have_shapes P (.Env t2 w) vs ts :=
          gt_of (by simp [CQ, hc.2]) rfl
        simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | all_have_type P env vs T =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [CQ] at hc
      have e1 : gt t t2 (.has_type P (.Env t w) v T) = .has_type P (.Env t2 w) v T :=
        gt_of (by simp [CQ, hc]) rfl
      have e2 : gt t t2 (.all_have_type P (.Env t w) vs T) = .all_have_type P (.Env t2 w) vs T :=
        gt_of (by simp [CQ, hc]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | all_have_shape P env vs T =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [CQ] at hc
      have e1 : gt t t2 (.has_shape P (.Env t w) v T) = .has_shape P (.Env t2 w) v T :=
        gt_of (by simp [CQ, hc]) rfl
      have e2 : gt t t2 (.all_have_shape P (.Env t w) vs T) =
          .all_have_shape P (.Env t2 w) vs T := gt_of (by simp [CQ, hc]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | bag_has_type P env xs T =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      simp only [CQ] at hc
      have e1 : gt t t2 (.has_type P (.Env t w) x T) = .has_type P (.Env t2 w) x T :=
        gt_of (by simp [CQ, hc]) rfl
      have e2 : gt t t2 (.bag_has_type P (.Env t w) xs T) = .bag_has_type P (.Env t2 w) xs T :=
        gt_of (by simp [CQ, hc]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | bag_has_shape P env xs T =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      simp only [CQ] at hc
      have e1 : gt t t2 (.has_shape P (.Env t w) x T) = .has_shape P (.Env t2 w) x T :=
        gt_of (by simp [CQ, hc]) rfl
      have e2 : gt t t2 (.bag_has_shape P (.Env t w) xs T) =
          .bag_has_shape P (.Env t2 w) xs T := gt_of (by simp [CQ, hc]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | map_has_type P env xs T U =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨k, v⟩ := b
      simp only [CQ, Bool.and_eq_true] at hc
      have e1 : gt t t2 (.has_type P (.Env t w) k T) = .has_type P (.Env t2 w) k T :=
        gt_of (by simp [CQ, hc.1]) rfl
      have e2 : gt t t2 (.has_type P (.Env t w) v U) = .has_type P (.Env t2 w) v U :=
        gt_of (by simp [CQ, hc.2]) rfl
      have e3 : gt t t2 (.map_has_type P (.Env t w) xs T U) =
          .map_has_type P (.Env t2 w) xs T U := gt_of (by simp [CQ, hc.1, hc.2]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2, e3]
  | map_has_shape P env xs T U =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨k, v⟩ := b
      simp only [CQ, Bool.and_eq_true] at hc
      have e1 : gt t t2 (.has_shape P (.Env t w) k T) = .has_shape P (.Env t2 w) k T :=
        gt_of (by simp [CQ, hc.1]) rfl
      have e2 : gt t t2 (.has_shape P (.Env t w) v U) = .has_shape P (.Env t2 w) v U :=
        gt_of (by simp [CQ, hc.2]) rfl
      have e3 : gt t t2 (.map_has_shape P (.Env t w) xs T U) =
          .map_has_shape P (.Env t2 w) xs T U := gt_of (by simp [CQ, hc.1, hc.2]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2, e3]
  | function_has_type P env f ts u =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    simp only [CQ, Bool.and_eq_true] at hc
    have es : ∀ vs, gt t t2 (.have_shapes P (.Env t w) vs ts) =
        .have_shapes P (.Env t2 w) vs ts :=
      fun vs => gt_of (by simp [CQ, hc.1]) rfl
    have eh : ∀ r, gt t t2 (.has_shape P (.Env t w) r u) = .has_shape P (.Env t2 w) r u :=
      fun r => gt_of (by simp [CQ, hc.2]) rfl
    have et : ∀ vs, gt t t2 (.have_types P (.Env t w) vs ts) =
        .have_types P (.Env t2 w) vs ts :=
      fun vs => gt_of (by simp [CQ, hc.1]) rfl
    have eu : ∀ r, gt t t2 (.has_type P (.Env t w) r u) = .has_type P (.Env t2 w) r u :=
      fun r => gt_of (by simp [CQ, hc.2]) rfl
    have htn : t ≠ [] := by simpa [tysOf, env_types] using hne
    have off : ∀ r, tysOf r = some [] → gt t t2 r = r := fun r hr =>
      gt_off (by rw [hr]; simpa using fun h => htn h)
    have z1 : ∀ vs Us, gt t t2 (.have_shapes P (.Env [] w) vs Us) = .have_shapes P (.Env [] w) vs Us :=
      fun _ _ => off _ rfl
    have z2 : ∀ r U, gt t t2 (.has_shape P (.Env [] w) r U) = .has_shape P (.Env [] w) r U :=
      fun _ _ => off _ rfl
    have z3 : ∀ vs Us, gt t t2 (.have_types P (.Env [] w) vs Us) = .have_types P (.Env [] w) vs Us :=
      fun _ _ => off _ rfl
    have z4 : ∀ r U, gt t t2 (.has_type P (.Env [] w) r U) = .has_type P (.Env [] w) r U :=
      fun _ _ => off _ rfl
    have ea := apply_with_congr' (O := O) (P := P) (g := true) (fun _ => agree_gt t t2 qa)
    simp only [Oracle.rhsWith, Function.comp, env_types, env_vars, resolve_all_closed hO _ hc.1,
      resolve_closed hO _ hc.2, erase_all_closed hc.1, erase_closed hc.2, es, eh, et, eu, z1, z2, z3, z4]
    simp only [ea]
  | function_has_shape P env f ts u =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    simp only [CQ, Bool.and_eq_true] at hc
    have es : ∀ vs, gt t t2 (.have_shapes P (.Env t w) vs ts) =
        .have_shapes P (.Env t2 w) vs ts :=
      fun vs => gt_of (by simp [CQ, hc.1]) rfl
    have eh : ∀ r, gt t t2 (.has_shape P (.Env t w) r u) = .has_shape P (.Env t2 w) r u :=
      fun r => gt_of (by simp [CQ, hc.2]) rfl
    have ea := apply_with_congr' (O := O) (P := P) (g := true) (fun _ => agree_gt t t2 qa)
    simp only [Oracle.rhsWith, Function.comp, es, eh]
    simp only [ea]
  | function_terminates P env f ts =>
    obtain ⟨t, w⟩ := env
    refine ⟨gt t t2, gt_rel t t2 (by simpa [tysOf, env_types] using hne), fun qa => ?_⟩
    simp only [retys, reT]
    simp only [CQ] at hc
    have et : ∀ vs, gt t t2 (.have_types P (.Env t w) vs ts) =
        .have_types P (.Env t2 w) vs ts :=
      fun vs => gt_of (by simp [CQ, hc]) rfl
    obtain ⟨a1, a2, a3, a4, a5, ft⟩ := P
    cases ft
    · rfl
    · have ea := apply_with_congr' (O := O)
        (P := .Program a1 a2 a3 a4 a5 .TotalFunctions) (g := true) (fun _ => agree_gt t t2 qa)
      simp only [Oracle.rhsWith, Function.comp, et]
      simp only [ea]
  | invariant_holds P f args t v =>
    simp only [CQ, List.isEmpty_iff] at hc
    subst hc
    refine ⟨id, hid, fun qa => ?_⟩
    simp only [retys, Oracle.rhsWith, Function.comp_id, call_with_tys f t2 t]
  | holds | pi_has_type | pi_terminates | sigma_has_type | params_have_types | prop_holds
  | prop_fails | fails | ext_equal | assumption_holds | assumption_fails => simp [CQ] at hc

/-- A question at closed types is determined alike with its types moved to other bindings. -/
theorem det_retys {O : Oracle} (hO : O.Sound) {q : Question} {β : Bool} (hc : CQ q = true)
    (hn : tysOf q ≠ some []) (h : O.Det q β) (t2 : List TypeBinding) : O.Det (retys t2 q) β :=
  det_rel TRel (rel_comm_tys hO) h _ (.inr ⟨t2, hc, hn, rfl⟩)

/-- Typing at a closed type is determined alike in any two environments. -/
theorem det_has_type_closed {O : Oracle} (hO : O.Sound) {P : Program} {env env' : Env}
    {v : Value} {T : Ty} {β : Bool} (hT : tyClosed T = true) (he : env_types env ≠ [])
    (h : O.Det (.has_type P env v T) β) : O.Det (.has_type P env' v T) β := by
  obtain ⟨t, w⟩ := env
  obtain ⟨t2, w2⟩ := env'
  have h1 := det_retys hO (q := .has_type P (.Env t w) v T) (by simp [CQ, hT])
    (by simpa [tysOf] using he) h t2
  simp only [retys, reT] at h1
  exact det_has_type_agree (fun z hz => by simp [fv_closed z hT] at hz) h1

end Inox.Local
