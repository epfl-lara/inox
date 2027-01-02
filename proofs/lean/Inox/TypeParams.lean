/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncoder
import all Inox.Semantics

@[expose] public section


/-!
# Expressions without type parameters

`type_of` reads the substitution of the type parameters only at the types that annotate an
expression, so an expression whose annotations have no type parameters (`noTPE`) has the same type
under every substitution (`type_of_noTP`).
-/

namespace Inox.Encoded

open Inox.Semantics

mutual
/-- Whether a type has no type parameters, outside of the predicates of its refinements. -/
def noTP : Ty → Bool
  | .TypeParameter _ => false
  | .TupleType ts | .ADTType _ ts => noTPs ts
  | .SetType t | .BagType t | .RefinementType _ t _ => noTP t
  | .MapType k v => noTP k && noTP v
  | .FunctionType ts t => noTPs ts && noTP t
  | .PiType ps t | .SigmaType ps t => noTPPs ps && noTP t
  | _ => true
/-- `noTP` of each type. -/
def noTPs : List Ty → Bool
  | [] => true
  | t :: ts => noTP t && noTPs ts
/-- `noTP` of the types of parameters. -/
def noTPPs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noTP t && noTPPs ps
end

/-- An assumption of a proposition. -/
def isAsmE : Expr → Bool
  | .PropAssume _ _ => true
  | _ => false

/-- Whether no type that annotates an expression has type parameters, and the expression assumes no
proposition, which type checks at instances of the substitution. -/
def noTPE (e : Expr) : Bool := !anyE isAsmE (fun t => !noTP t) e

section
variable (s1 s2 : List Param)

mutual
theorem subst_type_noTP : ∀ t : Ty, noTP t = true → subst_type s1 t = subst_type s2 t
  | .TypeParameter _, h => by simp [noTP] at h
  | .TupleType ts, h => by simp only [noTP] at h; simp only [subst_type, subst_types_noTP ts h]
  | .ADTType _ ts, h => by simp only [noTP] at h; simp only [subst_type, subst_types_noTP ts h]
  | .SetType t, h => by simp only [noTP] at h; simp only [subst_type, subst_type_noTP t h]
  | .BagType t, h => by simp only [noTP] at h; simp only [subst_type, subst_type_noTP t h]
  | .RefinementType _ t _, h => by simp only [noTP] at h; simp only [subst_type, subst_type_noTP t h]
  | .MapType k v, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [subst_type, subst_type_noTP k h.1, subst_type_noTP v h.2]
  | .FunctionType ts t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [subst_type, subst_types_noTP ts h.1, subst_type_noTP t h.2]
  | .PiType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [subst_type, subst_params_noTP ps h.1, subst_type_noTP t h.2]
  | .SigmaType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [subst_type, subst_params_noTP ps h.1, subst_type_noTP t h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp only [subst_type]
theorem subst_types_noTP : ∀ ts : List Ty, noTPs ts = true → subst_types s1 ts = subst_types s2 ts
  | [], _ => by simp only [subst_types]
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [subst_types, subst_type_noTP t h.1, subst_types_noTP ts h.2]
theorem subst_params_noTP : ∀ ps : List Param, noTPPs ps = true → subst_params s1 ps = subst_params s2 ps
  | [], _ => by simp only [subst_params]
  | .Param _ t :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true] at h
    simp only [subst_params, subst_type_noTP t h.1, subst_params_noTP ps h.2]
end
end

theorem noTP_bagElemOf {u t : Ty} (h : noTP u = true) (ht : bagElemOf u = some t) : noTP t = true := by
  cases u <;> simp only [bagElemOf, reduceCtorEq] at ht
  · cases ht; simpa [noTP] using h
  · exact noTP_bagElemOf (by simpa [noTP] using h) ht

theorem noTPs_of_mem : ∀ {ts : List Ty} {u : Ty}, noTPs ts = true → u ∈ ts → noTP u = true
  | t :: ts, u, h, hu => by
    simp only [noTPs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact noTPs_of_mem h.2 hu

theorem noTPs_all : ∀ {ts : List Ty}, (∀ t ∈ ts, noTP t = true) → noTPs ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true]
    exact ⟨h t List.mem_cons_self, noTPs_all fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-- The types under two substitutions, at expressions below a size. -/
theorem type_of_noTP_lt (P : Program) (gt : List Inst) (s1 s2 : List Param) : ∀ n : Nat,
    (∀ e ctx, sizeOf e < n → anyE isAsmE (fun t => !noTP t) e = false →
        type_of P gt s1 ctx e = type_of P gt s2 ctx e) ∧
      (∀ es ctx, sizeOf es < n → anyL isAsmE (fun t => !noTP t) es = false →
        type_of_list P gt s1 ctx es = type_of_list P gt s2 ctx es) ∧
      ∀ es ctx k v, sizeOf es < n → anyPairs isAsmE (fun t => !noTP t) es = false →
        type_of_pairs P gt s1 ctx k v es = type_of_pairs P gt s2 ctx k v es
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := type_of_noTP_lt P gt s1 s2 n
    have hts : ∀ ts : List Ty, (∀ t ∈ ts, noTP t = true) → subst_types s1 ts = subst_types s2 ts :=
      fun ts h => subst_types_noTP s1 s2 ts (noTPs_all h)
    refine ⟨fun e ctx h ha => ?_, fun es ctx h ha => ?_, fun es ctx k v h ha => ?_⟩
    · obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
      cases e
      case ADT c tps args =>
        simp at h
        simp only [anyE, isAsmE, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true',
          Bool.not_eq_false, Bool.false_or] at ha
        simp only [type_of]
        rw [hts tps ha.1, hl args ctx (by omega) ha.2]
      case FiniteMap es d kt vt =>
        simp at h
        simp only [anyE, isAsmE, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.false_or] at ha
        simp only [type_of]
        rw [subst_type_noTP s1 s2 kt ha.1.2, subst_type_noTP s1 s2 vt ha.2,
          he d ctx (by omega) ha.1.1.2, hp es ctx _ _ (by omega) ha.1.1.1]
      case PropAssume => simp [anyE, isAsmE] at ha
      all_goals
        simp at h
        simp only [anyE, isAsmE, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true',
          Bool.not_eq_false, Bool.false_or, Bool.not_eq_false'] at ha
        try casesm* _ ∧ _
        first
          | (simp (disch := first | omega | assumption) only [type_of, he, hl, hp, hts,
              subst_type_noTP s1 s2])
          | (unfold type_of; rfl)
    · cases es <;> simp at h <;>
        simp only [anyL, Bool.or_eq_false_iff] at ha <;>
        simp (disch := first | omega | simp [ha]) only [type_of_list, he, hl]
    · cases es with
      | nil => simp only [type_of_pairs]
      | cons p es =>
        obtain ⟨a, b⟩ := p
        simp at h
        simp only [anyPairs, Bool.or_eq_false_iff] at ha
        simp (disch := first | omega | simp [ha]) only [type_of_pairs, he, hp]

/-- **An expression without type parameters has the same type under every substitution.** -/
theorem type_of_noTP {P : Program} {gt : List Inst} (s1 s2 : List Param) {ctx : List Param} {e : Expr}
    (h : noTPE e = true) : type_of P gt s1 ctx e = type_of P gt s2 ctx e :=
  (type_of_noTP_lt P gt s1 s2 (sizeOf e + 1)).1 e ctx (Nat.lt_succ_self _)
    (by simpa only [noTPE, Bool.not_eq_true'] using h)

end Inox.Encoded
