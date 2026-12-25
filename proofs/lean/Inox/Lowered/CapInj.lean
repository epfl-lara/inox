/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Relation
import all Inox.Semantics

@[expose] public section


/-!
# Values lowered to the same value

Values of the kinds whose equality the lowering keeps (`eqKind`, `eqKindT`) are equal if they are
lowered to the same value, if the lowering of constructors is injective (`CapInj`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)

variable {K : CMap} {Cd Cd' : Vals} {C : Codes} {CT CT' : DCodes}

/-- Values of a kind of `eqKindT` (whose datatypes are of `E`, with fields of `eqKind`) that are
lowered to the same value are equal, where the lowering of constructors is injective. -/
theorem vk_inj_eq {E : Id → Bool} {D : Id → List Ty}
    (hK : ∀ c1 tps1 c2 tps2 c', K c1 tps1 = some c' → K c2 tps2 = some c' → c1 = c2)
    (hE : ∀ c s tps ks, K.kinds c tps = some (s, ks) → E s = true → ks.all (eqKind E) = true)
    (hD : ∀ c s tps ks, K.kinds c tps = some (s, ks) → D s = tps)
    (hr : C.Plain) {k : LK} {v1 : Value} (h1 : Has K.kinds Cd k v1) :
    eqKindT E k = true → ∀ {v2 v' : Value}, Has K.kinds Cd' k v2 → VK K C k v1 v' CT →
      VK K C k v2 v' CT' → v1 = v2 := by
  induction h1 with
  | tupleNil =>
    intro _ v2 v' h2 _ _
    cases h2; rfl
  | @tupleCons k ks v vs h hr ih ihr =>
    intro hk v2 v' h2 r1 r2
    simp only [eqKindT, List.all_cons, Bool.and_eq_true] at hk
    cases h2 with
    | tupleCons h2a h2r =>
    cases v' <;> simp only [VK] at r1 r2
    rename_i ws
    cases ws <;> simp only [VKs] at r1 r2
    have e1 := ih (eqKindT_of hk.1) h2a r1.1 r2.1
    have e2 := ihr (by simpa [eqKindT] using hk.2) h2r (v' := .TupleV _) (by simpa only [VK] using r1.2)
      (by simpa only [VK] using r2.2)
    cases e1; cases e2; rfl
  | @data s c tps ks vs hc h _ ih =>
    intro hk v2 v' h2 r1 r2
    cases h2 with
    | data hc2 h2 _ =>
    obtain ⟨c1, t1, tp1, ks1, ws1, rfl, hK1, hc1, hs1⟩ := vk_adt_iff.mp r1
    obtain ⟨c2, t2, tp2, ks2, ws2, he, hK2, hc3, hs2⟩ := vk_adt_iff.mp r2
    cases he
    rw [hr] at hs1 hs2
    obtain rfl := hK _ _ _ _ _ hK1 hK2
    obtain rfl := (hD _ _ _ _ hc).symm.trans (hD _ _ _ _ hc2)
    obtain rfl := (hD _ _ _ _ hc).symm.trans (hD _ _ _ _ hc1)
    obtain rfl := (hD _ _ _ _ hc).symm.trans (hD _ _ _ _ hc3)
    rw [hc] at hc2 hc1 hc3
    cases hc2; cases hc1; cases hc3
    have e := ih (by simpa [eqKindT] using hE _ _ _ _ hc (by simpa [eqKindT, eqKind] using hk))
      h2 (v' := .TupleV _) (by simpa only [VK] using hs1) (by simpa only [VK] using hs2)
    cases e; rfl
  | int _ | bool _ | bv _ | real _ | str _ =>
    intro _ v2 v' h2 r1 r2
    exact (vk_primLike_eq rfl r1).symm.trans (vk_primLike_eq rfl r2)
  | _ => intro hk; simp [eqKindT, eqKind] at hk

/-- The lowering of the constructors of `S` is injective, and the fields of the datatypes of
`injSorts` are of kinds whose equality it keeps: captured values of datatypes lowered to the
same value are equal. -/
def CapInj (S : LSig) : Prop :=
  (∀ c tps d tps' c', S.ctors c tps = some c' → S.ctors d tps' = some c' → c = d) ∧
    (∀ c s tps ks, S.kinds c tps = some (s, ks) → S.injSorts s = true →
      ks.all (eqKind S.injSorts) = true) ∧
    ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.dtargs s = tps

end Inox.Lowered
