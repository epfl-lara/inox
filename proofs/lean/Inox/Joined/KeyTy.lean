/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypeBase
public import Inox.Joined.KeyCheck
import all Inox.Semantics

@[expose] public section

/-!
# The types whose maps have keys that the program counts as infinite

`KeyTy` holds of the types whose maps, in tuples, sets, maps and the fields of datatypes at their
type arguments too, have keys of types that the program counts as infinite (`countless`), so that
the semantics compares the maps by their normal forms (`keys_cover`). It is the greatest such set
of types, so it looks at the fields of a datatype at each instance, as the comparison of the
semantics does (`CmpTy`), where the check `foKeys` (`Inox/Joined/KeyCheck.lean`) checks the sorts
once for all type arguments, and checks the type arguments themselves. The checkers compute
`foKeys`, which implies `KeyTy` (`keyTy_of_foKeys`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem lookup_ctor_mem' : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fs :: rest, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_ctor_mem' h)

/-- The type arguments that a zip of type parameters gives are among `tps`. -/
theorem lookup_zip_ty_mem : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    (tparams.zip tps).lookup x = some u → u ∈ tps
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, h => by
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_zip_ty_mem h)

/-- The fields of a constructor of a data type of a `keyCTy` type are of `keyCTy`
types. -/
theorem ctorTys_keyC {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {c : Id}
    {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hK : keyCTy (keySorts cs ss) true (.ADTType s tps) = true) :
    keyCTys (keySorts cs ss) true (erase_all Fs) = true := by
  simp only [keyCTy, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.all_eq_true] at hK
  obtain ⟨hKt, hKs⟩ := hK
  -- the sort is one of `keySorts` at all type arguments, or where they are `countless`
  obtain ⟨b, hb, hbc⟩ : ∃ b, (s, b) ∈ keySorts cs ss ∧ (b = true → ∀ T ∈ tps, countless T = true) := by
    rcases hKs with h | h
    · exact ⟨false, h, fun h => by cases h⟩
    · exact ⟨true, h.1, fun _ T hT => by rw [← keyCnt_true]; exact h.2 T hT⟩
  have hk := keySorts_fields cs ss _ hb
  match hc : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hc, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      replace hss := hss.1
      have hm := lookup_ctor_mem' hc
      have h2 := List.all_eq_true.mp hk _ hm
      simp only [hss, bne_self_eq_false, Bool.false_or] at h2
      refine keyCTys_erase (keyCTys_all.mpr fun T hT' => ?_)
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
      refine keyCTy_tsubst (tp := b) (fun x u hx => ⟨keyCTys_all.mp hKt u (lookup_zip_ty_mem hx),
        fun hb' => hbc hb' u (lookup_zip_ty_mem hx)⟩) _ ?_
      exact keyCTy_erase (List.all_eq_true.mp h2 U hU)
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hc, hsr] at hF

/-- One step of `KeyTy`: the parts of the type are of `S`, and the keys of a map are `countless`.
The fields of a datatype are those at its type arguments (`ctorTys`). -/
def KeyStep (cs : List Constructor) (ss : List ADTSort) (S : Ty → Prop) : Ty → Prop
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .SetType T => S T
  | .MapType K W => countless K = true ∧ S K ∧ S W
  | .ADTType s tps => ∀ c Fs, ctorTys cs ss s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | .RefinementType _ T _ => S T
  | .SigmaType ps T => (∀ x U, Param.Param x U ∈ ps → S U) ∧ S T
  | _ => True

/-- The types whose maps, in all their parts and in the fields of their datatypes at their type
arguments, have keys of types that the program counts as infinite (`countless`). The greatest
such set of types. -/
def KeyTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Prop :=
  ∃ S : Ty → Prop, S T ∧ ∀ U, S U → KeyStep cs ss S U

theorem keyStep_mono {cs : List Constructor} {ss : List ADTSort} {S S' : Ty → Prop}
    (h : ∀ T, S T → S' T) : ∀ {T : Ty}, KeyStep cs ss S T → KeyStep cs ss S' T
  | .TupleType _, hT => fun T hm => h _ (hT T hm)
  | .SetType _, hT => h _ hT
  | .MapType _ _, hT => ⟨hT.1, h _ hT.2.1, h _ hT.2.2⟩
  | .ADTType _ _, hT => fun c Fs hF F hm => h _ (hT c Fs hF F hm)
  | .RefinementType _ _ _, hT => h _ hT
  | .SigmaType _ _, hT => ⟨fun x U hm => h _ (hT.1 x U hm), h _ hT.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .FunctionType _ _, _ | .BagType _, _ | .PropType, _ | .PiType _ _, _ => trivial

/-- `KeyTy` is a fixpoint: its types are those whose parts are `KeyTy`. -/
theorem KeyTy.step {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : KeyTy cs ss T) :
    KeyStep cs ss (KeyTy cs ss) T := by
  obtain ⟨S, hS, hc⟩ := h
  exact keyStep_mono (fun U hU => ⟨S, hU, hc⟩) (hc T hS)

/-- A type whose parts are `KeyTy` is `KeyTy`. -/
theorem KeyTy.of_step {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : KeyStep cs ss (KeyTy cs ss) T) : KeyTy cs ss T := by
  refine ⟨fun U => U = T ∨ KeyTy cs ss U, .inl rfl, fun U hU => ?_⟩
  rcases hU with rfl | hU
  · exact keyStep_mono (fun _ h => .inr h) h
  · exact keyStep_mono (fun _ h => .inr h) hU.step

/-- A set of types closed under `KeyStep` is in `KeyTy`. -/
theorem KeyTy.coind {cs : List Constructor} {ss : List ADTSort} (S : Ty → Prop)
    (hc : ∀ U, S U → KeyStep cs ss S U) {T : Ty} (h : S T) : KeyTy cs ss T :=
  ⟨S, h, hc⟩

/-- The types of `foKeys` are `KeyTy`. -/
theorem keyTy_of_foKeys {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : foKeys cs ss T = true) : KeyTy cs ss T := by
  refine KeyTy.coind (fun U => foKeys cs ss U = true) (fun U hU => ?_) h
  cases U with
  | TupleType Ts => exact fun T hm => keyCTys_all.mp (by simpa only [foKeys, keyCTy] using hU) T hm
  | SetType T => exact (by simpa only [foKeys, keyCTy] using hU : foKeys cs ss T = true)
  | MapType K W =>
    simp only [foKeys, keyCTy, Bool.and_eq_true] at hU
    exact ⟨by rw [← keyCnt_true]; exact hU.1.1, hU.1.2, hU.2⟩
  | ADTType s tps => exact fun c Fs hF F hm => keyCTys_all.mp (ctorTys_keyC hF hU) F hm
  | RefinementType x T p => exact (by simpa only [foKeys, keyCTy] using hU : foKeys cs ss T = true)
  | SigmaType ps T =>
    simp only [foKeys, keyCTy, Bool.and_eq_true] at hU
    refine ⟨fun x U hm => ?_, hU.2⟩
    have key : ∀ {ps : List Param}, keyCTyPs (keySorts cs ss) true ps = true →
        Param.Param x U ∈ ps → keyCTy (keySorts cs ss) true U = true := by
      intro ps hps hm
      induction ps with
      | nil => cases hm
      | cons p ps ih =>
        obtain ⟨y, V⟩ := p
        simp only [keyCTyPs, Bool.and_eq_true] at hps
        rcases List.mem_cons.mp hm with h | h
        · cases h; exact hps.1
        · exact ih hps.2 h
    exact key hU.1 hm
  | _ => trivial

/-- `keyTy_of_foKeys`, by the name of the bridge from the check. -/
theorem foKeys_keyTy {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : foKeys cs ss T = true) : KeyTy cs ss T := keyTy_of_foKeys h

/-! The parts of `KeyTy` types. -/
section Parts
variable {cs : List Constructor} {ss : List ADTSort}

theorem KeyTy.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : Joined.ctorTys cs ss s tps c = some Fs) (h : KeyTy cs ss (.ADTType s tps)) :
    ∀ F ∈ erase_all Fs, KeyTy cs ss F :=
  h.step c Fs hF

theorem KeyTy.tuple {Ts : List Ty} (h : KeyTy cs ss (.TupleType Ts)) : ∀ T ∈ Ts, KeyTy cs ss T :=
  h.step

theorem KeyTy.tuple_cons {T : Ty} {Ts : List Ty} (h : KeyTy cs ss (.TupleType (T :: Ts))) :
    KeyTy cs ss T ∧ KeyTy cs ss (.TupleType Ts) :=
  ⟨h.step T (.head _), .of_step fun U hU => h.step U (.tail _ hU)⟩

theorem KeyTy.set {T : Ty} (h : KeyTy cs ss (.SetType T)) : KeyTy cs ss T := h.step

theorem KeyTy.refine {x : Id} {T : Ty} {p : Expr} (h : KeyTy cs ss (.RefinementType x T p)) :
    KeyTy cs ss T := h.step

theorem KeyTy.countless {K V : Ty} (h : KeyTy cs ss (.MapType K V)) : countless K = true :=
  h.step.1

theorem KeyTy.mapK {K V : Ty} (h : KeyTy cs ss (.MapType K V)) : KeyTy cs ss K := h.step.2.1

theorem KeyTy.mapV {K V : Ty} (h : KeyTy cs ss (.MapType K V)) : KeyTy cs ss V := h.step.2.2

/-- A map type is `KeyTy` where its keys are `countless` and its parts `KeyTy`. -/
theorem KeyTy.map {K V : Ty} (hc : Semantics.countless K = true) (hK : KeyTy cs ss K) (hV : KeyTy cs ss V) :
    KeyTy cs ss (.MapType K V) := .of_step ⟨hc, hK, hV⟩

theorem KeyTy.refine_iff {x : Id} {T : Ty} {p : Expr} :
    KeyTy cs ss (.RefinementType x T p) ↔ KeyTy cs ss T := ⟨KeyTy.refine, fun h => .of_step h⟩

theorem KeyTy.set_iff {T : Ty} : KeyTy cs ss (.SetType T) ↔ KeyTy cs ss T :=
  ⟨KeyTy.set, fun h => .of_step h⟩

theorem KeyTy.tuple_iff {Ts : List Ty} : KeyTy cs ss (.TupleType Ts) ↔ ∀ T ∈ Ts, KeyTy cs ss T :=
  ⟨KeyTy.tuple, fun h => .of_step h⟩

theorem KeyTy.unit : KeyTy cs ss .UnitType := .of_step trivial

end Parts

end Inox.Joined
