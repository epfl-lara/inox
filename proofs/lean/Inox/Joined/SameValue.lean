/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CompTy
public import Inox.Joined.SimVal
public import Inox.Joined.TcvOfTyped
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
# Values that a step keeps

A step inside of a term keeps its value up to the bodies of the function values in it (`VR`). At a
type whose values hold no functions (`compTy`) and no propositions, the value is the same
(`vr_same`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Joined.Follow

/-- The types of `ok` whose values hold no functions, also in their parts. -/
theorem PartTypes.comp {P : Program} {ok : Ty → Prop} (h : PartTypes P ok) :
    PartTypes P fun T => ok T ∧ compTy (compSorts (pCs P) (pSs P)) T = true where
  bv hT := h.bv hT.1
  fp hT := h.fp hT.1
  prop hT := h.prop hT.1
  tuple hT T hm := ⟨h.tuple hT.1 T hm, compTys_all.mp (by simpa only [compTy] using hT.2) T hm⟩
  set hT := ⟨h.set hT.1, by simpa only [compTy] using hT.2⟩
  bag hT := ⟨h.bag hT.1, by simpa only [compTy] using hT.2⟩
  bagEq hT := h.bagEq hT.1
  adtEq hT := h.adtEq hT.1
  map hT := by
    have h2 := hT.2
    simp only [compTy, Bool.and_eq_true] at h2
    exact ⟨⟨(h.map hT.1).1, h2.1⟩, (h.map hT.1).2, h2.2⟩
  adt {s tps c c' fs s3 tparams inv eqf} hT hc hs := by
    obtain ⟨hl, hp⟩ := h.adt hT.1 hc hs
    refine ⟨hl, fun T hm => ⟨hp T hm, ?_⟩⟩
    have hF : ctorTys (pCs P) (pSs P) s tps c = some ((param_types fs).map fun T =>
        esubst (fun x => (tparams.zip tps).lookup x) T) := by
      simp [ctorTys, hc, hs, hl]
    exact compTys_of_mem (ctorTys_compTys hF hT.2) (List.mem_map_of_mem hm)

/-- The fields of a constructor of a type of `ok` are of such types. -/
theorem PartTypes.ctor {P : Program} {ok : Ty → Prop} (h : PartTypes P ok) {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hT : ok (.ADTType s tps)) : ∀ T ∈ erase_all Fs, ok T := by
  match hk : lookup_ctor (pCs P) c, hsr : lookup_sort (pSs P) s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hk, hsr, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq] at hF
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hF
    intro T hm
    rw [erase_all_map] at hm
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hm
    exact (h.adt hT hk hsr).2 U hU
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

section
variable {A : Ask} {O : Oracle} {P : Program} {S : Prop} {ok : Ty → Prop}

mutual
/-- Values of a type of `ok` that are the same up to the bodies of function values are the same. -/
theorem vr_same (hp : PartTypes P ok) (hf : ∀ As U, ¬ok (.FunctionType As U))
    (hr : ∀ x T p, ¬ok (.RefinementType x T p)) : ∀ {T : Ty} {v w : Value},
    TCVA A P T w → ok T → VR O P S v w → v = w
  | T, v, w, .base hb, _, h => by
    have hw : flat w = true := by cases T <;> cases w <;> simp_all [baseV, flat]
    refine (h.of_flat.1 ?_).symm
    cases hv : flat v with
    | true => rfl
    | false => rw [h.of_flat.2 hv] at hw; cases hw
  | _, _, _, .tuple hs, hT, h => by
    cases h with
    | refl => rfl
    | tuple h => rw [vrl_same hp hf hr hs (hp.tuple hT) h]
  | _, _, _, .adt (hA := _) hF hs _ _, hT, h => by
    cases h with
    | refl => rfl
    | adt h _ => rw [vrl_same hp hf hr hs (hp.ctor hF hT) h]
  | _, _, _, .prop _ _ _ _, hT, _ => absurd hT hp.prop
  | _, _, _, .set (hA := _) hs _, hT, h => by
    cases h with
    | refl => rfl
    | set h => rw [vre_same hp hf hr hs (hp.set hT) h]
  | _, _, _, .bag (hA := _) hs _, hT, h => by
    cases h with
    | refl => rfl
    | bag h => rw [vrb_same hp hf hr hs (hp.bag hT) h]
  | _, _, _, .map (hA := _) hs hd _, hT, h => by
    cases h with
    | refl => rfl
    | map h h' => rw [vrm_same hp hf hr hs (hp.map hT).1 (hp.map hT).2 h, vr_same hp hf hr hd (hp.map hT).2 h']
  | _, _, _, .refine _, hT, _ => absurd hT (hr _ _ _)
  | _, _, _, .clo (hA := _) .., hT, _ => absurd hT (hf _ _)
theorem vrl_same (hp : PartTypes P ok) (hf : ∀ As U, ¬ok (.FunctionType As U))
    (hr : ∀ x T p, ¬ok (.RefinementType x T p)) : ∀ {Ts : List Ty} {vs ws : List Value},
    TCVLA A P Ts ws → (∀ T ∈ Ts, ok T) → RL (VR O P S) vs ws → vs = ws
  | _, _, _, .nil, _, .nil => rfl
  | _, _, _, .cons h t, hT, .cons h' t' => by
    rw [vr_same hp hf hr h (hT _ (.head _)) h', vrl_same hp hf hr t (fun T hm => hT T (.tail _ hm)) t']
theorem vre_same (hp : PartTypes P ok) (hf : ∀ As U, ¬ok (.FunctionType As U))
    (hr : ∀ x T p, ¬ok (.RefinementType x T p)) : ∀ {T : Ty} {vs ws : List Value},
    TCVEA A P T ws → ok T → RL (VR O P S) vs ws → vs = ws
  | _, _, _, .nil, _, .nil => rfl
  | _, _, _, .cons h t, hT, .cons h' t' => by
    rw [vr_same hp hf hr h hT h', vre_same hp hf hr t hT t']
theorem vrb_same (hp : PartTypes P ok) (hf : ∀ As U, ¬ok (.FunctionType As U))
    (hr : ∀ x T p, ¬ok (.RefinementType x T p)) : ∀ {T : Ty} {vs ws : List BagEntry},
    TCVBA A P T ws → ok T → RB (VR O P S) vs ws → vs = ws
  | _, _, _, .nil, _, .nil => rfl
  | _, _, _, .cons h t, hT, .cons h' t' => by
    rw [vr_same hp hf hr h hT h', vrb_same hp hf hr t hT t']
theorem vrm_same (hp : PartTypes P ok) (hf : ∀ As U, ¬ok (.FunctionType As U))
    (hr : ∀ x T p, ¬ok (.RefinementType x T p)) : ∀ {K V : Ty} {vs ws : List MapEntry},
    TCVMA A P K V ws → ok K → ok V → RM (VR O P S) (VR O P S) vs ws → vs = ws
  | _, _, _, _, .nil, _, _, .nil => rfl
  | _, _, _, _, .cons h hv t, hK, hV, .cons h' hv' t' => by
    rw [vr_same hp hf hr h hK h', vr_same hp hf hr hv hV hv', vrm_same hp hf hr t hK hV t']
end

end

end Inox.Joined
