/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Typed
import all Inox.Semantics

@[expose] public section


/-!
# The collections of typed values are stored

A value of a type has collections that carry the types of their elements, and that hold these once
(`stored_of_type`), as the typing of a set asks that the program finds its elements different. So the
fields of a value of a sort have such collections too (`stored_fields_of_type`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv
open Inox.Semantics.Intended (resolveT resolveA)

/-- The type is not one of tuples nor of collections. -/
def flatB : Ty → Bool
  | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _ => false
  | _ => true

/-- The collections in the value of the erased type, but for those in the values of sorts, carry the
types of their elements, and sets and maps have each element and key once. -/
inductive Stored (O : Oracle) (P : Program) : Ty → Value → Prop where
  | flat {T : Ty} {v : Value} : flatB T = true → Stored O P T v
  | tuple {ts : List Ty} {vs : List Value} : (∀ p ∈ vs.zip ts, Stored O P p.2 p.1) →
      Stored O P (.TupleType ts) (.TupleV vs)
  | set {u b : Ty} {xs : List Value} : erase b = u → (∃ n, distinct_values O P n xs = .Ok true) →
      (∀ x ∈ xs, Stored O P u x) → Stored O P (.SetType u) (.SetV b xs)
  | bag {u b : Ty} {xs : List BagEntry} : erase b = u →
      (∀ x n, BagEntry.BagEntry x n ∈ xs → Stored O P u x) → Stored O P (.BagType u) (.BagV b xs)
  | map {u w kt vt : Ty} {xs : List MapEntry} {d : Value} : erase kt = u → erase vt = w →
      (∃ n, distinct_values O P n (map_keys xs) = .Ok true) →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → Stored O P u x) →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → Stored O P w v) → Stored O P w d →
      Stored O P (.MapType u w) (.MapV kt vt xs d)

/-- A stored set has each element once, and these are stored. -/
theorem stored_set {O : Oracle} {P : Program} {u b : Ty} {xs : List Value} (h : Stored O P (.SetType u) (.SetV b xs)) :
    (∃ n, distinct_values O P n xs = .Ok true) ∧ ∀ x ∈ xs, Stored O P u x := by
  cases h with
  | flat h => cases h
  | set _ h1 h2 => exact ⟨h1, h2⟩

/-- A stored map has each key once, and its keys and values are stored. -/
theorem stored_map {O : Oracle} {P : Program} {u w kt vt : Ty} {xs : List MapEntry} {d : Value}
    (h : Stored O P (.MapType u w) (.MapV kt vt xs d)) :
    (∃ n, distinct_values O P n (map_keys xs) = .Ok true) ∧
      (∀ x v, MapEntry.MapEntry x v ∈ xs → Stored O P u x) ∧
      (∀ x v, MapEntry.MapEntry x v ∈ xs → Stored O P w v) ∧ Stored O P w d := by
  cases h with
  | flat h => cases h
  | map _ _ h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩

section
variable {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound)
include hT hO

/-- The collections in a typed value, but for those in the values of sorts, carry the erasures of the types
of their elements, and sets and maps have each element and key once. -/
theorem stored_of_type : ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (m : Nat) (env : Env) (T : Ty),
    sizeOf (env_types env) + sizeOf T < m → O.has_type P env v T = true →
      Stored O P (erase (resolveT (env_types env) T)) v := by
  intro n
  induction n with
  | zero => intro v h; exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
  intro v hv m
  induction m with
  | zero => intro env T h; exact absurd h (Nat.not_lt_zero _)
  | succ m ihm =>
  intro env T hm h
  have sub : ∀ w : Value, sizeOf w < sizeOf v → ∀ (env : Env) (T : Ty),
      O.has_type P env w T = true → Stored O P (erase (resolveT (env_types env) T)) w :=
    fun w hw env T h => ihn w (by omega) _ env T (Nat.lt_succ_self _) h
  have all : ∀ {vs : List Value} (tys : List TypeBinding), (∀ w ∈ vs, sizeOf w < sizeOf v) →
      ErasesAll (Stored O P) O P tys vs := fun tys hs w hw env T he h => he ▸ sub w (hs w hw) env T h
  rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType | FPType
  | RoundingModeType | PropType => unfold resolveT; exact .flat rfl
  | FunctionType | «PiType» | ADTType => rw [resolveT]; exact .flat rfl
  | TypeParameter x =>
    dsimp only at h
    split at h
    · next y u uenv hl =>
      rw [Intended.resolveT_tp_some hl]
      have := lookup_type_sizeOf hl
      exact ihm (.Env uenv []) u (by simp only [env_types]; omega) h
    · next hl => rw [Intended.resolveT_tp_none hl]; exact .flat rfl
  | RefinementType x u p =>
    simp only [Bool.and_eq_true] at h
    rw [resolveT]
    exact ihm env u (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1
  | TupleType ts =>
    dsimp only at h
    split at h
    · rw [resolveT]; exact .tuple (erased_types hT hO rfl (all _ fun w hw => size_tuple hw) h).2
    · cases h
  | SigmaType ps u =>
    dsimp only at h
    split at h
    · rw [resolveT]; exact .tuple (erased_sigma hT hO rfl (all _ fun w hw => size_tuple hw) h).2
    · cases h
  | SetType u =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [resolveT]
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at h
      exact .set h.1 h.2.2 fun x hx => sub x (size_set hx) env u (all_typed hT hO h.2.1 x hx)
    · cases h
  | BagType u =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [resolveT]
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at h
      exact .bag h.1 fun x n hx => sub x (size_bag hx) env u (bag_typed hT hO h.2.1 x n hx).2
    · cases h
  | MapType u w =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [resolveT]
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at h
      have t := map_typed hT hO h.2.2.1
      exact .map h.1.1 h.1.2 h.2.2.2 (fun x v hx => sub x (size_map_key hx) env u (t x v hx).1)
        (fun x v hx => sub v (size_map_val hx) env w (t x v hx).2) (sub _ size_map_default env w h.2.1)
    · cases h

/-- The collections in the fields of a value of a sort, whose types the value carries, are stored. -/
theorem stored_fields_of_type {env : Env} {c s : Id} {θ args ts : List Ty} {vs : List Value}
    (h : O.has_type P env (.ADTV c θ vs) (.ADTType s args) = true) (hf : fieldTys P c θ = some ts) :
    ∀ p ∈ vs.zip ts, Stored O P p.2 p.1 := by
  rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h
  cases P with
  | Program fns cs ss is eqm ft =>
  dsimp only at h
  split at h
  · next c1 s2 fields hc =>
    split at h
    · next s3 tparams inv eqv hs =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, htps⟩, h1, -⟩ := h
      rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at htps
      have e2 := (erased_params hT hO rfl (H := Stored O (.Program fns cs ss is eqm ft)) (fun w _ E T he h =>
        he ▸ stored_of_type hT hO _ w (Nat.lt_succ_self _) _ E T (Nat.lt_succ_self _) h) h1).2
      simp only [env_types] at e2
      rw [← Intended.erase_resolveA_param_types, erase_bindA, ← env_types.eq_def, ← htps] at e2
      simp only [fieldTys, hc, hs, Option.some.injEq] at hf
      exact hf ▸ e2
    · cases h
  · cases h

end

end Inox.Quotient
