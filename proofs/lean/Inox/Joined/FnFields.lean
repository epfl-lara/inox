/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LowTyped
public import Inox.Joined.InvLow
public import Inox.Joined.HasTypeTcv
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Function values in the fields of datatypes

The closures in a value of a type that has a kind (`kA`), at any depth, in tuples, sets, maps and the
fields of datatypes, are of the types of the parts of the type where the value is (`partsH_tcv`), so
the value is of the kind where the code kinds hold of closures of their types only (`kA_hasH`).
Conversely the closures of a value of the kind are those of the code kinds, which gives the value
its type with them (`kA_tcv`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)

section
variable {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {cs : List Constructor} {ss : List ADTSort} {τ : List (Id × Id)} {dom : Id → List Ty → Bool}
  {nm : Id → List Ty → Id} {cg : Ty → Option Id}

/-- `TCVL` at the types without their refinements, position by position. -/
theorem tcvl_erase {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {vs : List Value},
    TCVL O P (erase_all Ts) vs → List.Forall₂ (fun A v => TCV O P (erase A) v) Ts vs
  | [], _, h => by simp only [erase_all] at h; cases h; exact .nil
  | T :: Ts, _, h => by
    simp only [erase_all] at h
    cases h with | cons h hr => exact .cons h (tcvl_erase hr)

/-- The types of the fields of a constructor of a datatype of `dom`, without their refinements. -/
theorem erase_fieldsAt (hT : KindsA cs ss T τ dom nm cg) {s c : Id} {tps : List Ty}
    (hd : dom s tps = true) {fs : List Param} {tparams : List Id} {inv eq : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
    (hs : lookup_sort ss s = .Ok (.Sort s tparams inv eq)) :
    erase_all (fieldsAt cs ss s tps c) = erase_all ((param_types fs).map
      (esubst fun x => (tparams.zip (erase_all tps)).lookup x)) := by
  have h := hT.era s tps hd c fs tparams inv eq hc hs
  simp only [fieldsAt, hc, hs]
  clear hc
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨f, U⟩ := p
    simp only [substParams, List.map_cons, paramTy, param_types, erase_all]
    rw [h f U (.head _), erase_esubst_zip, ih fun f T hm => h f T (.tail _ hm)]

/-- The parts of the values of `TCV` are of `TCV`. -/
theorem partsH_tcv {O : Oracle} {P : Program} (hT : KindsA (pCs P) (pSs P) T τ dom nm cg) :
    PartsH (pCs P) (pSs P) dom fun A v => TCV O P (erase A) v where
  refine h := by rwa [erase_refinement] at h
  sigma h := by rwa [← erase_bareTy, bareTy] at h
  tuple {Ts vs} h := by
    simp only [erase] at h
    cases h with
    | base h => simp [baseV] at h
    | tuple h => exact tcvl_erase h
  set h := by
    simp only [erase] at h
    cases h with
    | base h => simp [baseV] at h
    | set h _ => exact tcve_iff.mp h
  map h := by
    simp only [erase] at h
    cases h with
    | base h => simp [baseV] at h
    | map h hd _ => exact ⟨fun a b => tcvm_iff.mp h a b, hd⟩
  adt {s tps c t vs} hd h := by
    simp only [erase] at h
    cases h with
    | base h => simp [baseV] at h
    | @adt _ _ _ _ _ Fs hF h heq _ =>
      clear heq
      unfold ctorTys at hF
      split at hF
      · next c' s' fs s2 tparams inv eq hc hs =>
        split at hF <;> cases hF
        next hq =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hq
        obtain ⟨rfl, -⟩ := hq
        obtain ⟨_, _, he⟩ := (Inox.Simplified.lookup_ctor_mem hc).2
        cases he
        obtain rfl := lookup_sort_name hs
        exact tcvl_erase (by rw [erase_fieldsAt hT hd hc hs]; exact h)
      · cases hF

/-- The values of the kind of a type are of the type and their closures are type-checked, where the
function values of the code kinds are. -/
theorem kA_tcv {O : Oracle} {P : Program} (hT : KindsA (pCs P) (pSs P) T τ dom nm cg)
    (hq : ∀ s tps, dom s tps = true → sortEq (pSs P) s = true → ∀ c Fs,
      ctorTys (pCs P) (pSs P) s (erase_all tps) c = some Fs → EqEv P s (erase_all tps) Fs)
    (hC : ∀ F g v, cg (erase F) = some g → Cd g v → TCV O P (erase F) v)
    (hcl : ∀ xs, Cd.coll xs → Dist O P xs) :
    ∀ (n : Nat) (x : Value) (A : Ty), sizeOf x < n → ∀ {k : LK}, kA τ dom nm cg A = some k →
      Lowered.Has T Cd k x → OfTy (pCs P) (pSs P) A x → TCV O P (erase A) x
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, A, hsz, k, hk, hx, ho => by
    have hl : ∀ (ks : List LK) (ys : List Value) (Ts : List Ty), (∀ y ∈ ys, sizeOf y < n) →
        List.Forall₂ (Lowered.Has T Cd) ks ys → List.Forall₂ (OfTy (pCs P) (pSs P)) Ts ys →
        kAs τ dom nm cg Ts = some ks → TCVL O P (erase_all Ts) ys := by
      intro ks ys Ts hs h ho
      induction ho generalizing ks with
      | nil => intro _; simp only [erase_all]; exact .nil
      | @cons A y Ts ys ho _ ih =>
        intro h1
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        cases h with
        | cons h hr =>
        simp only [erase_all]
        exact .cons (kA_tcv hT hq hC hcl n y A (hs _ (.head _)) hk1 h ho)
          (ih _ (fun z hz => hs z (.tail _ hz)) hr hks)
    rw [← erase_bareTy]
    replace ho := ofTy_bareTy.mpr ho
    rw [← kA_bareTy] at hk
    have hne := fun x U p => bareTy_ne x U p A
    have hns := fun ps U => bareTy_ne_sigma ps U A
    generalize bareTy A = A at ho hk hne hns ⊢
    have hvr := vr_of_ofTy ho
    cases ho with
    | refine => exact absurd rfl (hne _ _ _)
    | sigma => exact absurd rfl (hns _ _)
    | fn | pi =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases hx with | code h => exact hC _ _ _ hg h
    | tuple h =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨vs, he, hvs⟩ := has_tuple_all hx
      cases he
      have h := forall_ofTys h
      rw [map_paramTy] at h
      simp only [erase]
      refine .tuple (hl ks _ _ (fun y hy => ?_) hvs h hks)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | @set E E' xs h he hn =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases hx with
      | mset hy hA hd hc =>
      simp only [erase]
      have hcoll : Asked (Ask.admitted O P (.SetType (erase E)) (.SetV E' xs)) := ⟨hcl _ hc⟩
      refine .set (tcve_iff.mpr fun y hm => kA_tcv hT hq hC hcl n y _ ?_ hkk (hy y hm) (h y hm))
        (storedOk_iff.mpr ⟨he.trans (erase_erase _).symm, hd⟩)
      have := List.sizeOf_lt_of_mem hm
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    | @map A B A' B' es d h1 h2 hd hA hB hn =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hk1 hk2 =>
      cases hx with
      | mmap hx1 hx2 hxd _ _ hdk hc =>
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
        have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      rw [show entryKeys _ = map_keys _ from
        (entryKeys_eq_map _).trans (map_keys_eq _).symm] at hdk hc
      simp only [erase]
      have hcoll : Asked (Ask.admitted O P (.MapType (erase A) (erase B)) (.MapV A' B' es d)) :=
        ⟨hcl _ hc⟩
      exact .map (tcvm_iff.mpr fun a b hm =>
          ⟨kA_tcv hT hq hC hcl n a A (hs a b hm).1 hk1 (hx1 a b hm) (h1 a b hm),
            kA_tcv hT hq hC hcl n b B (hs a b hm).2 hk2 (hx2 a b hm) (h2 a b hm)⟩)
        (kA_tcv hT hq hC hcl n d B (by omega) hk2 hxd hd)
        ⟨storedOk_iff.mpr ⟨hA.trans (erase_erase _).symm, hdk⟩, hB.trans (erase_erase _).symm⟩
    | @adt c s tps fs vs tparams inv eq hc hs hlen hvs vtps he =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      obtain ⟨ks, hks, hK⟩ := hT.fwd s tps hd c fs hc
      cases hx with
      | @data _ _ _ ks' _ hc' h =>
      rw [← he, hK] at hc'
      cases hc'
      obtain ⟨_, he', hvs'⟩ := has_tuple_all h
      cases he'
      have hF := erase_fieldsAt hT hd hc hs
      simp only [erase]
      have hFs : ctorTys (pCs P) (pSs P) s (erase_all tps) c = some ((param_types fs).map
          (esubst fun x => (tparams.zip (erase_all tps)).lookup x)) := by
        simp [ctorTys, hc, hs, hlen, erase_all_len]
      refine .adt hFs ?_ (fun h => hq s tps hd h _ _ hFs) he.symm
      · rw [← hF]
        refine hl _ _ _ (fun y hy => ?_) hvs' (by simpa only [fieldsAt, hc, hs] using forall_ofTys hvs) hks
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.ADTV.sizeOf_spec] at hsz
        omega
    | _ => first | (simp [kA] at hk; done) | exact .base (by simp_all [erase, baseV])

end

end Inox.Joined
