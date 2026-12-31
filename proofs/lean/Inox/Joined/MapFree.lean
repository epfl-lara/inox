/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ElemGuard
public import Inox.Joined.SameTrV
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The values of the query that values without maps are lowered to

A value of the query is one of a type of Logos when a value of this type has its SMT value and its
normal form, where the values of the type have no maps (`mapFreeIn`): then the SMT value of any value of
the type that has the SMT value of the one also has its normal form (`canonD_of_trV`). So a value that a
value of the input is related to by its kind has the SMT value of the value that it is lowered to.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-- A construction that has the SMT value of one of a constructor of `D` is of that constructor, and
their fields have the same SMT values. -/
theorem trV_adt_ctor {D : List Data} (hD : DataOk D) {c c' : Id} {tps tps' : List Ty}
    {xs ys : List Value} {r : Data × Nat × List (Id × Ty)} (hc' : findCtor D c' = some r)
    (h : trV D (.ADTV c tps xs) = trV D (.ADTV c' tps' ys)) :
    c = c' ∧ (xs.length = ys.length → xs.map (trV D) = ys.map (trV D)) := by
  obtain ⟨d', i', fs'⟩ := r
  cases hc : findCtor D c with
  | none =>
    simp only [trV, hc, hc', trVs_eq] at h
    have hh := congrArg Smtm.__smtx_apply_head_value h
    rw [head_applyVs] at hh
    simp [Smtm.__smtx_apply_head_value] at hh
  | some r =>
    obtain ⟨d, i, fs⟩ := r
    simp only [trV, hc, hc', trVs_eq] at h
    have hh := congrArg Smtm.__smtx_apply_head_value h
    rw [head_applyVs, head_applyVs] at hh
    simp only [Smtm.__smtx_apply_head_value, Smtm.SmtValue.DtCons.injEq] at hh
    obtain ⟨hn, _, rfl⟩ := hh
    have hdd := data_eq_of_name hD.nodup (findCtor_spec hc).1 (findCtor_spec hc').1 (nm_inj hn)
    subst hdd
    have h1 := (findCtor_spec hc).2
    rw [(findCtor_spec hc').2] at h1
    cases h1
    exact ⟨rfl, fun hl => (applyVs_inj _ _ _ _ (by simpa using hl) h).2⟩

/-- A tuple that has the SMT value of one of a type of tuples has components of the same SMT
values. -/
theorem trV_tuple_eq {D : List Data} (hD : DataOk D) {xs ys : List Value} {Ts : List Ty}
    (hy : HasV D (.TupleV ys) (.TupleType Ts)) (h : trV D (.TupleV xs) = trV D (.TupleV ys))
    (hl : xs.length = ys.length) : xs.map (trV D) = ys.map (trV D) := by
  simp only [HasV] at hy
  obtain ⟨⟨-, hd⟩, hvs⟩ := hy
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
  rw [trV_tuple hD hd (hasVs_iff.mp hvs)] at h
  simp only [trV] at h
  split at h
  · rw [trVs_eq] at h
    exact (applyVs_inj _ _ _ _ (by simpa using hl) h).2
  · have hh := congrArg Smtm.__smtx_apply_head_value h
    rw [head_applyVs] at hh
    simp [Smtm.__smtx_apply_head_value] at hh

/-- The fields of the constructors of the datatypes of `ns` are of types of `ns` without maps. -/
def MapFreeD (D : List Data) (ns : List Id) : Prop :=
  ∀ d ∈ D, d.name ∈ ns → ∀ c ∈ d.ctors, ∀ f ∈ c.2, mapFreeIn ns f.2 = true

theorem mapFreeD_spec {D : List Data} {ns : List Id} (h : mapFreeD D ns = true) : MapFreeD D ns := by
  intro d hd hn c hc f hf
  have h1 := List.all_eq_true.mp h d hd
  simp only [List.contains_iff_mem.mpr hn, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  exact h1 c hc f hf

theorem mapFreesIn_iff {ns : List Id} : ∀ {Ts : List Ty}, mapFreesIn ns Ts = true ↔
    ∀ T ∈ Ts, mapFreeIn ns T = true
  | [] => by simp [mapFreesIn]
  | T :: Ts => by simp [mapFreesIn, mapFreesIn_iff (Ts := Ts)]

private theorem forall₂_mem_left' {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, .head _, h⟩
    · obtain ⟨y, hy, r⟩ := ih hx; exact ⟨y, .tail _ hy, r⟩

theorem noFin_prim {v : Value} (h : IsPrim v = true) : noFin v = true := by
  cases v <;> simp_all [IsPrim, noFin]

/-- A value of a type without maps has no map over Booleans or bit-vectors. -/
theorem noFin_mapFree {D : List Data} {ns : List Id} (hM : MapFreeD D ns) :
    ∀ (n : Nat) (u : Value) (T : Ty), sizeOf u < n → mapFreeIn ns T = true → HasV D u T →
      noFin u = true
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, u, T, hs, hT, hu => by
    rcases fragTy_cases (hasV_fragTy hu) with
      rfl | rfl | rfl | ⟨sg, bw, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · obtain ⟨i, rfl⟩ := hasV_int hu; rfl
    · obtain ⟨i, rfl⟩ := hasV_bool hu; rfl
    · obtain ⟨i, rfl⟩ := hasV_real hu; rfl
    · obtain ⟨x, rfl, _⟩ := hasV_bv hu; rfl
    · cases u <;> try no_hasV hu
      rfl
    · obtain ⟨c, us, d1, i, fs, rfl, hc1, hs1, hus⟩ := hasV_data hu
      simp only [noFin, noFins_iff]
      intro x hx
      obtain ⟨U, hU, hxU⟩ := forall₂_mem_left' hus hx
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
      refine noFin_mapFree hM n x _ (by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega) ?_ hxU
      exact hM d1 (findCtor_spec hc1).1 (hs1 ▸ List.contains_iff_mem.mp hT) (_, fs)
        (List.mem_of_getElem? (findCtor_spec hc1).2) f hf
    · obtain ⟨B1, us, rfl, -, -, hus⟩ := hasV_set hu
      simp only [noFin, noFins_iff]
      intro x hx
      exact noFin_mapFree hM n x A (by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hs
        omega) hT (hus x hx)
    · simp [mapFreeIn] at hT
    · simp [mapFreeIn] at hT
    · obtain ⟨us, rfl, hus⟩ := hasV_tuple hu
      simp only [noFin, noFins_iff]
      intro x hx
      obtain ⟨U, hU, hxU⟩ := forall₂_mem_left' hus hx
      exact noFin_mapFree hM n x U (by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hs
        omega) (mapFreesIn_iff.mp hT U hU) hxU

/-- `canonD_of_trV` position by position. -/
private theorem canonDs_of_trVs {D : List Data} {ns : List Id} {n : Nat}
    (ih : ∀ v u w T, sizeOf v < n → mapFreeIn ns T = true → HasV D u T → HasV D w T →
      canonD v = canonD u → trV D v = trV D w → canonD u = canonD w) :
    ∀ {vs us ws : List Value} {Ts : List Ty}, (∀ v ∈ vs, sizeOf v < n) →
      (∀ T ∈ Ts, mapFreeIn ns T = true) → List.Forall₂ (HasV D) us Ts → List.Forall₂ (HasV D) ws Ts →
      canonDs vs = canonDs us → vs.map (trV D) = ws.map (trV D) → canonDs us = canonDs ws
  | [], [], ws, _, _, _, _, _, _, he => by
    cases ws with
    | nil => rfl
    | cons => simp at he
  | [], _ :: _, _, _, _, _, _, _, h, _ => by simp [canonDs] at h
  | _ :: _, [], _, _, _, _, _, _, h, _ => by simp [canonDs] at h
  | v :: vs, u :: us, ws, _, hs, hT, .cons hu hus, hw, h, he => by
    cases hw with
    | cons hw hws =>
    simp only [canonDs, List.cons.injEq, List.map_cons] at h he ⊢
    exact ⟨ih _ _ _ _ (hs v (.head _)) (hT _ (.head _)) hu hw h.1 he.1,
      canonDs_of_trVs ih (fun x hx => hs x (.tail _ hx)) (fun T hT' => hT T (.tail _ hT')) hus hws
        h.2 he.2⟩

/-- A value of a type without maps that has the normal form of a value, and one that has its SMT
value, have the same normal form. -/
theorem canonD_of_trV {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns) :
    ∀ (n : Nat) (v u w : Value) (T : Ty), sizeOf v < n → mapFreeIn ns T = true → HasV D u T →
      HasV D w T → canonD v = canonD u → trV D v = trV D w → canonD u = canonD w
  | 0, _, _, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, u, w, T, hs, hT, hu, hw, hc, ht => by
    have ih := canonD_of_trV hD hM n
    have hp : IsPrim u = true → IsPrim w = true → canonD u = canonD w := fun h1 h2 => by
      obtain rfl := canonD_prim_eq h1 hc.symm
      exact (trV_canonD hD hu hw (.prim h1) (.prim h2) (noFin_prim h1) (noFin_prim h2)).mp ht
    rcases fragTy_cases (hasV_fragTy hu) with
      rfl | rfl | rfl | ⟨sg, bw, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · obtain ⟨i, rfl⟩ := hasV_int hu; obtain ⟨j, rfl⟩ := hasV_int hw; exact hp rfl rfl
    · obtain ⟨i, rfl⟩ := hasV_bool hu; obtain ⟨j, rfl⟩ := hasV_bool hw; exact hp rfl rfl
    · obtain ⟨i, rfl⟩ := hasV_real hu; obtain ⟨j, rfl⟩ := hasV_real hw; exact hp rfl rfl
    · obtain ⟨x, rfl, _⟩ := hasV_bv hu; obtain ⟨y, rfl, _⟩ := hasV_bv hw; exact hp rfl rfl
    · cases u <;> try no_hasV hu
      cases w <;> try no_hasV hw
      exact hp rfl rfl
    · obtain ⟨c, us, d1, i, fs, rfl, hc1, hs1, hus⟩ := hasV_data hu
      obtain ⟨c2, ws, d2, i2, fs2, rfl, hc2, hs2, hws⟩ := hasV_data hw
      cases v <;> simp only [canonD, reduceCtorEq, Value.ADTV.injEq, true_and] at hc
      rename_i c3 tps vs
      obtain ⟨rfl, hcs⟩ := hc
      obtain ⟨rfl, hl⟩ := trV_adt_ctor hD hc2 ht
      rw [hc1] at hc2; cases hc2
      have hlen : vs.length = ws.length := by
        have := congrArg List.length hcs
        simp only [canonDs_eq_map, List.length_map] at this
        rw [this, hus.length_eq, hws.length_eq]
      simp only [canonD, Value.ADTV.injEq, true_and]
      refine canonDs_of_trVs ih (fun x hx => ?_) (fun U hU => ?_) hus hws hcs (hl hlen)
      · have := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
        exact hM d1 (findCtor_spec hc1).1 (hs1 ▸ List.contains_iff_mem.mp hT) (_, fs)
          (List.mem_of_getElem? (findCtor_spec hc1).2) f hf
    · obtain ⟨B1, us, rfl, hB1, -, hus⟩ := hasV_set hu
      obtain ⟨B2, ws, rfl, hB2, -, hws⟩ := hasV_set hw
      cases v <;> simp only [canonD, reduceCtorEq] at hc
      rename_i B3 vs
      obtain ⟨h1, h2⟩ := canonD_set_eq.mp (show canonD (.SetV B3 vs) = canonD (.SetV B1 us) by
        simpa only [canonD] using hc)
      have hsz : ∀ x ∈ vs, sizeOf x < n := fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hs
        omega
      have hm : ∀ x, x ∈ vs.map (trV D) ↔ x ∈ ws.map (trV D) := fun x => by
        simp only [trV, Smtm.SmtValue.Set.injEq] at ht
        have h1 := mem_setOf_any (trT D (erase B2)) x (trVl D ws)
        rw [← ht, mem_setOf_any, trVl_eq, trVl_eq] at h1
        exact Smtm.SmtValue.Boolean.inj h1 |> decide_eq_decide.mp
      refine canonD_set_eq.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨z, hz, e⟩ := h2 x hx
        obtain ⟨y, hy, e'⟩ := List.mem_map.mp ((hm _).mp (List.mem_map_of_mem hz))
        exact ⟨y, hy, (ih z x y A (hsz z hz) hT (hus x hx) (hws y hy) e e'.symm).symm⟩
      · obtain ⟨z, hz, e⟩ := List.mem_map.mp ((hm _).mpr (List.mem_map_of_mem hy))
        obtain ⟨x, hx, e'⟩ := h1 z hz
        exact ⟨x, hx, ih z x y A (hsz z hz) hT (hus x hx) (hws y hy) e'.symm e⟩
    · simp [mapFreeIn] at hT
    · simp [mapFreeIn] at hT
    · obtain ⟨us, rfl, hus⟩ := hasV_tuple hu
      obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
      cases v <;> simp only [canonD, reduceCtorEq, Value.TupleV.injEq] at hc
      rename_i vs
      have hlen : vs.length = ws.length := by
        have := congrArg List.length hc
        simp only [canonDs_eq_map, List.length_map] at this
        rw [this, hus.length_eq, hws.length_eq]
      simp only [canonD, Value.TupleV.injEq]
      refine canonDs_of_trVs ih (fun x hx => ?_) (mapFreesIn_iff.mp hT) hus hws hc
        (trV_tuple_eq hD hw ht hlen)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega

/-- `canonD_of_trV`, for the SMT values. -/
theorem trV_of_canonD {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns)
    {v u w : Value} {T : Ty} (hT : mapFreeIn ns T = true) (hE : EqTy D T) (hu : HasV D u T)
    (hw : HasV D w T) (hc : canonD v = canonD u) (ht : trV D v = trV D w) : trV D u = trV D w :=
  (trV_canonD_eq hD hE hu hw (noFin_mapFree hM _ u T (Nat.lt_succ_self _) hT hu)
    (noFin_mapFree hM _ w T (Nat.lt_succ_self _) hT hw)).mpr
    (canonD_of_trV hD hM _ v u w T (Nat.lt_succ_self _) hT hu hw hc ht)

end Inox.Joined
