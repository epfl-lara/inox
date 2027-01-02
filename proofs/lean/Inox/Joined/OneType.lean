/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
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
# A value of type-checked closures has one type

The values of `semantics.md` keep the types of their elements, and closures the types of their
parameters and of the type parameters around them. So a value of type-checked closures is one at one
erased type only (`tcv_uniq`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {A A' : Ask} {O : Oracle} {P : Program}

theorem tcvl_uniq : ∀ {Ts Ts' : List Ty} {xs : List Value}, TCVLA A P Ts xs → TCVLA A' P Ts' xs →
    erase_all Ts = Ts → erase_all Ts' = Ts' →
    (∀ x ∈ xs, ∀ T T', TCVA A P T x → TCVA A' P T' x → erase T = T → erase T' = T' → T = T') → Ts = Ts'
  | _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, .cons h t, .cons h' t', e, e', ih => by
    simp only [erase_all, List.cons.injEq] at e e'
    rw [ih _ (.head _) _ _ h h' e.1 e'.1, tcvl_uniq t t' e.2 e'.2 fun x hx => ih x (.tail _ hx)]

/-- A value of type-checked closures is one at one erased type only, whatever is asked of its parts. -/
theorem tcva_uniq (hO : O.SoundRest) : ∀ n (v : Value), sizeOf v < n → ∀ T T', TCVA A P T v → TCVA A' P T' v →
    erase T = T → erase T' = T' → T = T' := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
  intro v hv T T' h h' hT hT'
  cases h with
  | base hb =>
    cases h' with
    | base hb' => cases T <;> cases v <;> simp only [baseV, Bool.false_eq_true] at hb <;>
        cases T' <;> simp_all [baseV]
    | refine _ => exact absurd hT' (by simp only [erase]; exact erase_ne_refinement _)
    | _ => cases T <;> simp [baseV] at hb
  | refine _ => exact absurd hT (by simp only [erase]; exact erase_ne_refinement _)
  | tuple h =>
    cases h' with
    | base hb => cases T' <;> simp [baseV] at hb
    | refine _ => exact absurd hT' (by simp only [erase]; exact erase_ne_refinement _)
    | tuple h' =>
      simp only [erase, Ty.TupleType.injEq] at hT hT'
      rw [tcvl_uniq h h' hT hT' fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hv; omega)]
  | adt hF h heq hta =>
    cases h' with
    | base hb => cases T' <;> simp [baseV] at hb
    | refine _ => exact absurd hT' (by simp only [erase]; exact erase_ne_refinement _)
    | adt hF' h' heq' hta' => rw [ctorTys_sort hF hF', ← hta, ← hta']
  | prop =>
    cases h' with
    | base hb => cases T' <;> simp [baseV] at hb
    | refine _ => exact absurd hT' (by simp only [erase]; exact erase_ne_refinement _)
    | prop => rfl
  | set h hok =>
    cases h' with
    | base hb => cases T' <;> simp [baseV] at hb
    | refine _ => exact absurd hT' (by simp only [erase]; exact erase_ne_refinement _)
    | set h' hok' =>
      rw [← hT, ← hT']
      simp only [erase, ← (storedOk_iff.mp hok).1, ← (storedOk_iff.mp hok').1]
  | bag h ht =>
    cases h' with
    | base hb => cases T' <;> simp [baseV] at hb
    | refine _ => exact absurd hT' (by simp only [erase]; exact erase_ne_refinement _)
    | bag h' ht' =>
      rw [← hT, ← hT']
      simp only [erase, ← ht, ← ht']
  | map h hd hok =>
    cases h' with
    | base hb => cases T' <;> simp [baseV] at hb
    | refine _ => exact absurd hT' (by simp only [erase]; exact erase_ne_refinement _)
    | map h' hd' hok' =>
      rw [← hT, ← hT']
      simp only [erase, ← (storedOk_iff.mp hok.1).1, ← (storedOk_iff.mp hok'.1).1, ← hok.2, ← hok'.2]
  | @clo ps b tys vs GT hGT σ Γ U hb hbd hval hag =>
    cases h' with
    | base hb => cases T' <;> simp [baseV] at hb
    | refine _ => exact absurd hT' (by simp only [erase]; exact erase_ne_refinement _)
    | @clo _ _ _ _ GT' hGT' σ' Γ' U' hb' hbd' hval' hag' =>
    obtain ⟨gt1, rfl⟩ : ∃ gt, instL gt = GT := ⟨_, instL_surj hGT.shape⟩
    obtain ⟨gt2, rfl⟩ : ∃ gt, instL gt = GT' := ⟨_, instL_surj hGT'.shape⟩
    obtain ⟨gt, -, hA1, hA2⟩ := GoodInsts.merge (instances_ok_of_gtOk hGT) (instances_ok_of_gtOk hGT')
    obtain ⟨e1, ht1⟩ := clo_type_of hO hA1 hb hag
    obtain ⟨e2, ht2⟩ := clo_type_of hO hA2 hb' hag'
    have hl : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length := fun ps => by
      induction ps with
      | nil => rfl
      | cons p ps ih => obtain ⟨x, t⟩ := p; simpa [param_ids, param_types] using ih
    rw [Inox.QEquiv.type_of_ctx_congr P gt hO _ b _ _ fun x hx => ctx_type_append_congr
      (by rw [e1, erase_all_len, List.length_map, hl]) fun hm => ?_, ht2] at ht1
    · rw [← e1, ← e2, Option.some.inj ht1]
    · have hx' : occurs_free x (.Lambda ps b) = true := by simp [occurs_free, hm, hx]
      rw [ctx_type_eCtx, ctx_type_eCtx]
      cases hs : ibVarTy Γ x with
      | none =>
        cases hs' : ibVarTy Γ' x with
        | none => rfl
        | some T' =>
          have := (hbd x hx').mpr ((hbd' x hx').mp (by simp [hs']))
          simp [hs] at this
      | some T =>
        obtain ⟨a, ha⟩ := (hbd x hx').mp (by simp [hs])
        obtain ⟨T', hs'⟩ := Option.isSome_iff_exists.mp ((hbd' x hx').mpr ⟨a, ha⟩)
        rw [hs', Option.map_some, Option.map_some,
          ih a (by have := lookup_var_size ha; simp at hv; omega) _ _ (hval x T a hs ha) (hval' x T' a hs' ha)
            (erase_erase _) (erase_erase _)]

/-- A value of type-checked closures is one at one erased type only. -/
theorem tcv_uniq (hO : O.SoundRest) {T T' : Ty} {v : Value}
    (h : TCV O P T v) (h' : TCV O P T' v) (hT : erase T = T) (hT' : erase T' = T') : T = T' :=
  tcva_uniq hO _ v (Nat.lt_succ_self _) T T' h h' hT hT'

end Inox.Joined
