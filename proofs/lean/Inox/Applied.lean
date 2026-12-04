/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bits

/-!
# Applications of function values, for the bridge

What the bridge needs of an application of a function value, from the semantics alone: its
result has the type that the oracle's typing of the function value gives it (`apply_has_type`),
and function values of one class applied to arguments that are the same values of Logos have
results that are the same value of Logos (`apply_trV`), where the oracle answers alike on
equivalent values (`Oracle.Respects`). The arguments are integers, Booleans, bit-vectors or
function values (`ArgTy`): values of these types that are the same value of Logos are of one
class (`same_of_trV`), and the oracle types them as the bridge does.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Semantics
open Inox.Equivalent
open Inox.Classes

/-- The environment without variables. -/
abbrev noEnv : Env := .Env [] []

/-- The types of the arguments and of the results of the applications of the bridge. -/
def ArgTy : Ty → Prop
  | .IntegerType | .BooleanType => True
  | .BVType _ w => 0 < w
  | .FunctionType _ _ => True
  | _ => False

/-- The types of `Ts` are of `ArgTy`. -/
def ArgTys (Ts : List Ty) : Prop := ∀ T ∈ Ts, ArgTy T

/-- The typing of function values by the oracle `O` in the program `P`. -/
def oracleTyping (O : Oracle) (P : Program) : FunTyping :=
  ⟨fun v As B => O.has_type P noEnv v (.FunctionType As B) = true⟩

variable {O : Oracle} {P : Program} {D : List Data}

/-- The oracle types the values of the types of `ArgTy` that are not function values as the
bridge does. -/
theorem has_type_of_hasV [FunTyping] (hO : O.Sound) (env : Env) {v : Value} {T : Ty}
    (hT : ArgTy T) (hf : ∀ As B, T ≠ .FunctionType As B) (h : HasV D v T) :
    O.has_type P env v T = true := by
  cases T <;> simp only [ArgTy] at hT
  case IntegerType => obtain ⟨i, rfl⟩ := hasV_int h; rw [hO.has_type]
  case BooleanType => obtain ⟨b, rfl⟩ := hasV_bool h; rw [hO.has_type]
  case BVType s w =>
    obtain ⟨x, rfl, hw, h0, hx⟩ := hasV_bv h
    rw [hO.has_type]
    simp only [decide_true, Bool.and_self, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, by rw [pow2_eq (Int.le_of_lt hw)]; exact hx⟩
  case FunctionType As B => exact absurd rfl (hf As B)

/-- A value that the oracle types at a type of `ArgTy` is a value of the bridge of that type,
where the function values are typed by the oracle. -/
theorem hasV_of_has_type (hO : O.Sound) {v : Value} {T : Ty} (hT : ArgTy T)
    (hF : FragTy D T) (h : O.has_type P noEnv v T = true) :
    letI := oracleTyping O P; HasV D v T := by
  letI := oracleTyping O P
  have h0 := h
  rw [hO.has_type] at h
  cases T <;> simp only [ArgTy] at hT
  case IntegerType => cases v <;> simp at h; trivial
  case BooleanType => cases v <;> simp at h; trivial
  case BVType s w =>
    cases v <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, h0, hx⟩ := h
    exact hasV_bv_of hT h0 (by rw [pow2_eq (Int.le_of_lt hT)] at hx; exact hx)
  case FunctionType As B =>
    cases v <;> simp at h
    simp only [HasV]
    exact ⟨hF, h0⟩

/-- The lists of values that the oracle types at types of `ArgTy` and of the bridge. -/
theorem have_types_iff (hO : O.Sound) (env : Env) : ∀ {vs : List Value} {Ts : List Ty},
    O.have_types P env vs Ts = true ↔ List.Forall₂ (fun v T => O.has_type P env v T = true) vs Ts
  | [], [] => by rw [hO.have_types]; simp
  | [], _ :: _ => by rw [hO.have_types]; simp
  | _ :: _, [] => by rw [hO.have_types]; simp
  | v :: vs, T :: Ts => by
    rw [hO.have_types]
    simp only [Bool.and_eq_true, List.forall₂_cons, have_types_iff hO env (vs := vs) (Ts := Ts)]

/-- The result of applying a function value that the oracle types to arguments of the types of
its parameters is of the type of its results. -/
theorem apply_has_type (hO : O.Sound) {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (hf : O.has_type P env f (.FunctionType As B) = true) {vs : List Value}
    (hvs : O.have_types P env vs As = true) {n : Int} {r : Value}
    (ha : apply O P n f vs = .Ok r) : O.has_type P env r B = true := by
  rw [hO.has_type] at hf
  cases f <;> simp only [Bool.and_eq_true, reduceCtorEq] at hf
  have h := hf.2
  rw [hO.function_has_type] at h
  simp only [decide_eq_true_eq] at h
  have h := h vs n r
  simp only [ha, decide_true, Bool.not_true, Bool.false_or, hvs, Bool.and_eq_true] at h
  exact h.2

/-- Values of a type of `ArgTy` that are the same value of Logos are of one class. -/
theorem same_of_trV [FunTyping] {v w : Value} {T : Ty} (hT : ArgTy T) (hv : HasV D v T) (hw : HasV D w T)
    (h : trV D v = trV D w) : Same v w := by
  cases T <;> simp only [ArgTy] at hT
  case IntegerType =>
    obtain ⟨i, rfl⟩ := hasV_int hv; obtain ⟨j, rfl⟩ := hasV_int hw
    simp only [trV, SmtValue.Numeral.injEq] at h; subst h; exact Same.refl _
  case BooleanType =>
    obtain ⟨i, rfl⟩ := hasV_bool hv; obtain ⟨j, rfl⟩ := hasV_bool hw
    simp only [trV, SmtValue.Boolean.injEq] at h; subst h; exact Same.refl _
  case BVType s w =>
    obtain ⟨x, rfl, -⟩ := hasV_bv hv; obtain ⟨y, rfl, -⟩ := hasV_bv hw
    simp only [trV, SmtValue.Binary.injEq] at h; obtain ⟨-, rfl⟩ := h; exact Same.refl _
  case FunctionType As B =>
    cases v <;> try (simp [HasV] at hv; done)
    cases w <;> try (simp [HasV] at hw; done)
    simp only [trV, SmtValue.Numeral.injEq] at h
    exact funCode_eq_iff.1 h

/-- Lists of values of types of `ArgTy` that are the same values of Logos are of one class. -/
theorem sames_of_trV [FunTyping] : ∀ {vs ws : List Value} {Ts : List Ty}, ArgTys Ts →
    List.Forall₂ (HasV D) vs Ts → List.Forall₂ (HasV D) ws Ts →
    vs.map (trV D) = ws.map (trV D) → Sames vs ws
  | [], [], _, _, _, _, _ => Sames.nil
  | _ :: _, _ :: _, _ :: _, hT, .cons hv hvs, .cons hw hws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact Sames.cons (same_of_trV (hT _ List.mem_cons_self) hv hw h.1)
      (sames_of_trV (fun T hm => hT T (List.mem_cons_of_mem _ hm)) hvs hws h.2)

/-- Function values of one class applied to arguments of one class have results that are the
same value of Logos. -/
theorem apply_trV (hR : O.Respects) (D : List Data) {n : Int} {f g : Value} {vs ws : List Value}
    (hf : Same f g) (hv : Sames vs ws) {r s : Value} (hr : apply O P n f vs = .Ok r)
    (hs : apply O P n g ws = .Ok s) : trV D r = trV D s := by
  obtain ⟨s', hs', hsame⟩ := (apply_same hR n hf hv).rr.ok hr
  rw [hs] at hs'
  cases hs'
  exact trV_same D hsame

end Inox.Bridge
