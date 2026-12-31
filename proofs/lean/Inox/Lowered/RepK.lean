/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CanonK
public import Inox.Lowered.RightNorm
public import Inox.Lowered.Functional
import all Inox.Semantics

@[expose] public section


/-!
# Normal forms and the representatives of values

A value is lowered to each value of the normal form of one that it is lowered to (`vk_nrm`), and all
that it is lowered to at a first-order kind have one normal form (`vk_fnD`), whatever representatives
the lowering chooses for the values of quotients. The normal forms of the values themselves are those
of what they are lowered to where the lowering reads values as they are (`vk_leftD`, `vk_canonD`).
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The codes `C`, where values are read as they are. -/
def Codes.flat (C : Codes) : Codes := { C with rep := fun _ _ vs => vs }

theorem Codes.flat_plain {C : Codes} : C.flat.Plain := rfl

variable {rep : Id → List Ty → List Value → List Value}

theorem repVE_mem : ∀ {xs ys : List MapEntry}, RepVE rep xs ys → ∀ {a' b' : Value},
    MapEntry.MapEntry a' b' ∈ ys → ∃ a b, MapEntry.MapEntry a b ∈ xs ∧ RepV rep a a' ∧ RepV rep b b'
  | _, _, .nil, _, _, h => by cases h
  | _, _, .cons ha hb _, _, _, .head _ => ⟨_, _, .head _, ha, hb⟩
  | _, _, .cons _ _ hs, _, _, .tail _ h =>
    let ⟨a, b, hm, h1, h2⟩ := repVE_mem hs h
    ⟨a, b, .tail _ hm, h1, h2⟩

variable {K : CMap} {C : Codes} {CT CT' : DCodes} {E : Id → Bool}

/-- A value is lowered to each value of the normal form of one that it is lowered to, but for the
entries of maps that no lookup needs. -/
theorem vk_nrm {k : LK} {x a b : Value} (h : VK K C k x a CT) (he : canonD a = canonD b)
    (q : KeysK K k b) : VK K C k x (nrm b) CT :=
  let ⟨w, h1, h2⟩ := vk_rep.mp h
  vk_rep.mpr ⟨w, h1, Own.vk_nrm h2 he q⟩

/-- `vk_nrm` of each value. -/
theorem vks_nrms {ks : List LK} {xs as bs : List Value} (h : VKs K C ks xs as CT)
    (he : canonDs as = canonDs bs) (q : KeysKs K ks bs) : VKs K C ks xs (nrms bs) CT :=
  let ⟨w, h1, h2⟩ := vks_rep.mp h
  vks_rep.mpr ⟨w, h1, Own.vks_nrms h2 he q⟩

/-- The values that a value is lowered to at a first-order kind have one normal form. -/
theorem vk_fnD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds) {k : LK} (hk : foK E k = true) : FnD fun x x' => VK K C k x x' CT := by
  intro x a b h1 h2
  obtain ⟨u, r1, h1⟩ := vk_rep.mp h1
  obtain ⟨v, r2, h2⟩ := vk_rep.mp h2
  cases repV_det r1 r2
  exact Own.vk_fnD hK hE hk _ _ _ h1 h2

/-- The first-order values that are lowered to values of one normal form are of one normal form. -/
theorem vk_canonD (hr : C.Plain)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds) {k : LK} (hk : foK E k = true) {x a y b : Value} (h1 : VK K C k x a CT)
    (h2 : VK K C k y b CT') (fx : FoV x) (fy : FoV y) : canonD x = canonD y ↔ canonD a = canonD b :=
  Own.vk_canonD hK hE hk ((vk_own hr).mp h1) ((vk_own hr).mp h2) fx fy

/-- First-order values without maps over Booleans or bit-vectors (`noFin`) that are lowered to
values of one normal form for the equality of maps over finite keys (`canonK`) are of one such
normal form. -/
theorem vk_canonK_det (hr : C.Plain)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds) {k : LK} (hk : foK E k = true) {x a y b : Value} (h1 : VK K C k x a CT)
    (h2 : VK K C k y b CT') (fx : FoV x) (fy : FoV y) (nx : noFin x = true) (ny : noFin y = true)
    (na : noFin a = true) (nb : noFin b = true) (h : canonK a = canonK b) : canonK x = canonK y := by
  rw [canonK_eq_canonD nx, canonK_eq_canonD ny]
  rw [canonK_eq_canonD na, canonK_eq_canonD nb] at h
  exact (vk_canonD hr hK hE hk h1 h2 fx fy).mpr h

/-- A value is lowered to what the values of its normal form are. -/
theorem vk_leftD (hr : C.Plain) (k : LK) : LeftD fun x x' => VK K C k x x' CT := fun x y x' h he =>
  (vk_own hr).mpr (Own.vk_leftD k x y x' ((vk_own hr).mp h) he)

/-- Where no representatives are chosen, maps are lowered as their lookups are, to maps of a key type
that the stored key type is lowered to. -/
theorem vk_mmap_plain (hr : C.Plain) {A0 B0 : Option Ty} {k w : LK} {A B A' B' : Ty}
    {xs ys : List MapEntry} {d e : Value} :
    VK K C (.mmap A0 B0 k w) (.MapV A B xs d) (.MapV A' B' ys e) CT ↔
      K.KeyTag A0 A' ∧
        MapLooks (fun x y => VK K C k x y CT) (fun x y => VK K C w x y CT) A0 k xs d ys e := by
  simp only [vk_own hr, Own.VK]

mutual
/-- What a value is lowered to with its representatives is one of its lowerings. -/
theorem vr_unfactor : ∀ {v w v' : Value}, RepV C.rep v w → VR K C.flat w v' → VR K C v v'
  | _, _, _, .leaf hl, h2 => by
    cases h2 with
    | prim h => exact .prim h
    | adt _ _ => simp [isLeaf] at hl
    | tuple _ => simp [isLeaf] at hl
    | code h hb => exact .code h hb
    | prop p p' env env' => exact .prop p p' env env'
  | _, _, _, .adt h, h2 => by
    cases h2 with
    | prim h => simp [Inox.Encoded.IsPrim] at h
    | adt hc hs => exact .adt hc (vrs_unfactor h hs)
  | _, _, _, .tuple h, h2 => by
    cases h2 with
    | prim h => simp [Inox.Encoded.IsPrim] at h
    | tuple hs => exact .tuple (vrs_unfactor h hs)
  | _, _, _, .set _, h2 | _, _, _, .map _ _, h2 => by
    cases h2 with
    | prim h => simp [Inox.Encoded.IsPrim] at h
theorem vrs_unfactor : ∀ {vs ws vs' : List Value}, RepVs C.rep vs ws → VRs K C.flat ws vs' →
    VRs K C vs vs'
  | _, _, _, .nil, h2 => by cases h2; exact .nil
  | _, _, _, .cons h hs, h2 => by
    cases h2 with
    | cons h1 h2 => exact .cons (vr_unfactor h h1) (vrs_unfactor hs h2)
end

end Inox.Lowered
