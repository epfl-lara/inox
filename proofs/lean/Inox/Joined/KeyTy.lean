/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypeBase
public import Inox.Joined.KeyCheck
public import Inox.NormalFormK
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

/-! ## `KeyTyInf`: types whose maps have `keysInf` keys (including infinite ADTs) -/

/-- One step of `KeyTyInf`: the parts of the type are of `S`, and the keys of a map satisfy
`keyInfB cs ss` (`bounded_count ss cs 1 (erase K) = none`). -/
def KeyStepInf (cs : List Constructor) (ss : List ADTSort) (S : Ty → Prop) : Ty → Prop
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .SetType T => S T
  | .MapType K W => keyInfB cs ss K = true ∧ S K ∧ S W
  | .ADTType s tps => ∀ c Fs, ctorTys cs ss s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | .RefinementType _ T _ => S T
  | .SigmaType ps T => (∀ x U, Param.Param x U ∈ ps → S U) ∧ S T
  | _ => True

/-- The greatest set of types whose maps, in all their parts and in the fields of their datatypes
at their type arguments, have keys that the program counts as infinite (`keyInfB`). -/
def KeyTyInf (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Prop :=
  ∃ S : Ty → Prop, S T ∧ ∀ U, S U → KeyStepInf cs ss S U

theorem keyStepInf_mono {cs : List Constructor} {ss : List ADTSort} {S S' : Ty → Prop}
    (h : ∀ T, S T → S' T) : ∀ {T : Ty}, KeyStepInf cs ss S T → KeyStepInf cs ss S' T
  | .TupleType _, hT => fun T hm => h _ (hT T hm)
  | .SetType _, hT => h _ hT
  | .MapType _ _, hT => ⟨hT.1, h _ hT.2.1, h _ hT.2.2⟩
  | .ADTType _ _, hT => fun c Fs hF F hm => h _ (hT c Fs hF F hm)
  | .RefinementType _ _ _, hT => h _ hT
  | .SigmaType _ _, hT => ⟨fun x U hm => h _ (hT.1 x U hm), h _ hT.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .FunctionType _ _, _ | .BagType _, _ | .PropType, _ | .PiType _ _, _ =>
    trivial

theorem KeyTyInf.step {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : KeyTyInf cs ss T) :
    KeyStepInf cs ss (KeyTyInf cs ss) T := by
  obtain ⟨S, hS, hc⟩ := h
  exact keyStepInf_mono (fun U hU => ⟨S, hU, hc⟩) (hc T hS)

theorem KeyTyInf.of_step {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : KeyStepInf cs ss (KeyTyInf cs ss) T) : KeyTyInf cs ss T := by
  refine ⟨fun U => U = T ∨ KeyTyInf cs ss U, .inl rfl, fun U hU => ?_⟩
  rcases hU with rfl | hU
  · exact keyStepInf_mono (fun _ h => .inr h) h
  · exact keyStepInf_mono (fun _ h => .inr h) hU.step

theorem KeyTyInf.coind {cs : List Constructor} {ss : List ADTSort} (S : Ty → Prop)
    (hc : ∀ U, S U → KeyStepInf cs ss S U) {T : Ty} (h : S T) : KeyTyInf cs ss T :=
  ⟨S, h, hc⟩

theorem KeyTyInf.of_keyTy {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : KeyTy cs ss T) : KeyTyInf cs ss T := by
  refine KeyTyInf.coind (KeyTy cs ss) (fun U hU => ?_) h
  have hs := hU.step
  cases U <;> simp only [KeyStep] at hs <;> simp only [KeyStepInf]
  case MapType K W => exact ⟨keyInfB_of_countless cs ss hs.1, hs.2.1, hs.2.2⟩
  all_goals exact hs

mutual
private theorem keyInfCTyTop_erase {cs : List Constructor} {ss : List ADTSort}
    {L : List (Id × Bool)} : ∀ {T : Ty},
    keyInfCTyTop cs ss L T = true → keyInfCTyTop cs ss L (erase T) = true
  | .TupleType Ts, h => by
    simp only [keyInfCTyTop, erase] at h ⊢; exact keyInfCTysTop_erase h
  | .SetType T, h => by
    simp only [keyInfCTyTop, erase] at h ⊢; exact keyInfCTyTop_erase h
  | .MapType K W, h => by
    simp only [keyInfCTyTop, erase, Bool.and_eq_true] at h ⊢
    exact ⟨⟨by rw [keyInfB_erase cs ss (erase_erase K)]; exact h.1.1,
      keyInfCTyTop_erase h.1.2⟩, keyInfCTyTop_erase h.2⟩
  | .ADTType s tps, h => by
    simp only [keyInfCTyTop, erase, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
    refine ⟨keyInfCTysTop_erase h.1, h.2.imp id fun h' => ⟨h'.1, fun T hT => ?_⟩⟩
    obtain ⟨U, hU, rfl⟩ := Inox.QEquiv.mem_erase_all hT
    exact keyCntInf_erase (h'.2 U hU)
  | .RefinementType _ T _, h => by
    simp only [keyInfCTyTop] at h; simp only [erase]; exact keyInfCTyTop_erase h
  | .SigmaType ps T, h => by
    simp only [keyInfCTyTop, Bool.and_eq_true] at h
    have app_all : ∀ Ts Us : List Ty,
        keyInfCTysTop cs ss L (append_types Ts Us) =
          (keyInfCTysTop cs ss L Ts && keyInfCTysTop cs ss L Us) := by
      intro Ts Us
      induction Ts with
      | nil => simp [append_types, keyInfCTysTop]
      | cons U Ts ih => simp [append_types, keyInfCTysTop, ih, Bool.and_assoc]
    simp only [erase, keyInfCTyTop, app_all, keyInfCTysTop, keyInfCTyPsTop_erase h.1,
      keyInfCTyTop_erase h.2, Bool.and_self]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp only [erase]; rfl
  | .BagType _, _ | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [erase, keyInfCTyTop]

private theorem keyInfCTysTop_erase {cs : List Constructor} {ss : List ADTSort}
    {L : List (Id × Bool)} : ∀ {Ts : List Ty},
    keyInfCTysTop cs ss L Ts = true → keyInfCTysTop cs ss L (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keyInfCTysTop, Bool.and_eq_true] at h
    simp only [erase_all, keyInfCTysTop, Bool.and_eq_true]
    exact ⟨keyInfCTyTop_erase h.1, keyInfCTysTop_erase h.2⟩

private theorem keyInfCTyPsTop_erase {cs : List Constructor} {ss : List ADTSort}
    {L : List (Id × Bool)} : ∀ {ps : List Param},
    keyInfCTyPsTop cs ss L ps = true → keyInfCTysTop cs ss L (erase_params ps) = true
  | [], _ => rfl
  | .Param _ T :: ps, h => by
    simp only [keyInfCTyPsTop, Bool.and_eq_true] at h
    simp only [erase_params, keyInfCTysTop, Bool.and_eq_true]
    exact ⟨keyInfCTyTop_erase h.1, keyInfCTyPsTop_erase h.2⟩
end

mutual
private theorem keyInfCTyTop_tsubst {cs : List Constructor} {ss : List ADTSort}
    {L : List (Id × Bool)} {tp : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u →
      keyInfCTyTop cs ss L u = true ∧ (tp = true → keyCntInf cs ss true u = true)) :
    ∀ T, keyInfCTy cs ss L tp T = true → keyInfCTyTop cs ss L (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases hx : σ x with
    | none => rfl
    | some u => exact (hσ x u hx).1
  | .TupleType Ts, h => by
    simp only [keyInfCTy] at h; simp only [Inox.Local.tsubst, keyInfCTyTop]
    exact keyInfCTysTop_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [keyInfCTy] at h; simp only [Inox.Local.tsubst, keyInfCTyTop]
    exact keyInfCTyTop_tsubst hσ T h
  | .MapType K W, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, keyInfCTyTop, Bool.and_eq_true]
    exact ⟨⟨keyInfB_of_keyCntInf (keyCntInf_tsubst (fun x u hx ht => (hσ x u hx).2 ht) K h.1.1),
      keyInfCTyTop_tsubst hσ K h.1.2⟩, keyInfCTyTop_tsubst hσ W h.2⟩
  | .ADTType s tps, h => by
    simp only [keyInfCTy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
    simp only [Inox.Local.tsubst, keyInfCTyTop, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true]
    refine ⟨keyInfCTysTop_tsubsts hσ tps h.1, h.2.imp id fun h' => ⟨h'.1, fun T hT => ?_⟩⟩
    obtain ⟨U, hU, rfl⟩ := mem_tsubsts hT
    exact keyCntInf_tsubst (fun x u hx ht => (hσ x u hx).2 ht) U (h'.2 U hU)
  | .RefinementType _ _ _, h => by
    simp only [Inox.Local.tsubst]
    exact keyInfCTyTop_of_keyInfCTy (keyInfCTy_mono h)
  | .SigmaType _ _, h => by
    simp only [Inox.Local.tsubst]
    exact keyInfCTyTop_of_keyInfCTy (keyInfCTy_mono h)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _
  | .PiType _ _, _ => by simp only [Inox.Local.tsubst]; rfl

private theorem keyInfCTysTop_tsubsts {cs : List Constructor} {ss : List ADTSort}
    {L : List (Id × Bool)} {tp : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u →
      keyInfCTyTop cs ss L u = true ∧ (tp = true → keyCntInf cs ss true u = true)) :
    ∀ Ts, keyInfCTys cs ss L tp Ts = true →
      keyInfCTysTop cs ss L (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keyInfCTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, keyInfCTysTop, Bool.and_eq_true]
    exact ⟨keyInfCTyTop_tsubst hσ T h.1, keyInfCTysTop_tsubsts hσ Ts h.2⟩
end

/-- The fields of a constructor of a datatype satisfying `keyInfCTyTop` satisfy `keyInfCTyTop`. -/
theorem ctorTys_keyInfC {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    {c : Id} {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hK : keyInfCTyTop cs ss (keyInfSorts cs ss) (.ADTType s tps) = true) :
    keyInfCTysTop cs ss (keyInfSorts cs ss) (erase_all Fs) = true := by
  simp only [keyInfCTyTop, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.all_eq_true] at hK
  obtain ⟨hKt, hKs⟩ := hK
  obtain ⟨b, hb, hbc⟩ : ∃ b, (s, b) ∈ keyInfSorts cs ss ∧
      (b = true → ∀ T ∈ tps, keyCntInf cs ss true T = true) := by
    rcases hKs with h | h
    · exact ⟨false, h, fun h => by cases h⟩
    · exact ⟨true, h.1, fun _ T hT => h.2 T hT⟩
  have hk := keyInfSorts_fields cs ss _ hb
  match hc : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor _ s' fl), .Ok (.Sort _ tparams _ _) =>
    simp only [ctorTys, hc, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      replace hss := hss.1
      have hm := lookup_ctor_mem' hc
      have h2 := List.all_eq_true.mp hk _ hm
      simp only [hss, bne_self_eq_false, Bool.false_or] at h2
      refine keyInfCTysTop_erase (keyInfCTysTop_all.mpr fun T hT' => ?_)
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
      refine keyInfCTyTop_tsubst (tp := b) (fun x u hx =>
        ⟨keyInfCTysTop_all.mp hKt u (lookup_zip_ty_mem hx),
         fun hb' => hbc hb' u (lookup_zip_ty_mem hx)⟩) _ ?_
      exact keyInfCTy_erase (List.all_eq_true.mp h2 U hU)
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hc, hsr] at hF

/-- The types passing `foKeysInf` satisfy `KeyTyInf`. -/
theorem keyTyInf_of_foKeysInf {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : foKeysInf cs ss T = true) : KeyTyInf cs ss T := by
  refine KeyTyInf.coind (fun U => foKeysInf cs ss U = true) (fun U hU => ?_) h
  cases U with
  | TupleType Ts =>
    exact fun T hm => keyInfCTysTop_all.mp (by simpa only [foKeysInf, keyInfCTyTop] using hU) T hm
  | SetType T =>
    exact (by simpa only [foKeysInf, keyInfCTyTop] using hU : foKeysInf cs ss T = true)
  | MapType K W =>
    simp only [foKeysInf, keyInfCTyTop, Bool.and_eq_true] at hU
    exact ⟨hU.1.1, hU.1.2, hU.2⟩
  | ADTType s tps => exact fun c Fs hF F hm => keyInfCTysTop_all.mp (ctorTys_keyInfC hF hU) F hm
  | RefinementType x T p =>
    exact (by simpa only [foKeysInf, keyInfCTyTop] using hU : foKeysInf cs ss T = true)
  | SigmaType ps T =>
    simp only [foKeysInf, keyInfCTyTop, Bool.and_eq_true] at hU
    refine ⟨fun x U hm => ?_, hU.2⟩
    have key : ∀ {ps : List Param}, keyInfCTyPsTop cs ss (keyInfSorts cs ss) ps = true →
        Param.Param x U ∈ ps → keyInfCTyTop cs ss (keyInfSorts cs ss) U = true := by
      intro ps hps hm
      induction ps with
      | nil => cases hm
      | cons p ps ih =>
        obtain ⟨y, V⟩ := p
        simp only [keyInfCTyPsTop, Bool.and_eq_true] at hps
        rcases List.mem_cons.mp hm with h | h
        · cases h; exact hps.1
        · exact ih hps.2 h
    exact key hU.1 hm
  | _ => trivial

theorem foKeysInf_keyTyInf {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : foKeysInf cs ss T = true) : KeyTyInf cs ss T := keyTyInf_of_foKeysInf h

section PartsInf
variable {cs : List Constructor} {ss : List ADTSort}

theorem KeyTyInf.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : Joined.ctorTys cs ss s tps c = some Fs) (h : KeyTyInf cs ss (.ADTType s tps)) :
    ∀ F ∈ erase_all Fs, KeyTyInf cs ss F :=
  h.step c Fs hF

theorem KeyTyInf.tuple {Ts : List Ty} (h : KeyTyInf cs ss (.TupleType Ts)) :
    ∀ T ∈ Ts, KeyTyInf cs ss T :=
  h.step

theorem KeyTyInf.tuple_cons {T : Ty} {Ts : List Ty} (h : KeyTyInf cs ss (.TupleType (T :: Ts))) :
    KeyTyInf cs ss T ∧ KeyTyInf cs ss (.TupleType Ts) :=
  ⟨h.step T (.head _), .of_step fun U hU => h.step U (.tail _ hU)⟩

theorem KeyTyInf.set {T : Ty} (h : KeyTyInf cs ss (.SetType T)) : KeyTyInf cs ss T := h.step

theorem KeyTyInf.refine {x : Id} {T : Ty} {p : Expr} (h : KeyTyInf cs ss (.RefinementType x T p)) :
    KeyTyInf cs ss T := h.step

theorem KeyTyInf.keysInf {K V : Ty} (h : KeyTyInf cs ss (.MapType K V)) : keyInfB cs ss K = true :=
  h.step.1

theorem KeyTyInf.mapK {K V : Ty} (h : KeyTyInf cs ss (.MapType K V)) : KeyTyInf cs ss K :=
  h.step.2.1

theorem KeyTyInf.mapV {K V : Ty} (h : KeyTyInf cs ss (.MapType K V)) : KeyTyInf cs ss V :=
  h.step.2.2

theorem KeyTyInf.map {K V : Ty} (hc : keyInfB cs ss K = true) (hK : KeyTyInf cs ss K)
    (hV : KeyTyInf cs ss V) : KeyTyInf cs ss (.MapType K V) :=
  .of_step ⟨hc, hK, hV⟩

theorem KeyTyInf.refine_iff {x : Id} {T : Ty} {p : Expr} :
    KeyTyInf cs ss (.RefinementType x T p) ↔ KeyTyInf cs ss T :=
  ⟨KeyTyInf.refine, fun h => .of_step h⟩

theorem KeyTyInf.set_iff {T : Ty} : KeyTyInf cs ss (.SetType T) ↔ KeyTyInf cs ss T :=
  ⟨KeyTyInf.set, fun h => .of_step h⟩

theorem KeyTyInf.tuple_iff {Ts : List Ty} :
    KeyTyInf cs ss (.TupleType Ts) ↔ ∀ T ∈ Ts, KeyTyInf cs ss T :=
  ⟨KeyTyInf.tuple, fun h => .of_step h⟩

theorem KeyTyInf.unit : KeyTyInf cs ss .UnitType := .of_step trivial

end PartsInf


/-! ## Maps that may also have keys of Booleans or bit-vectors -/

/-- `KeyStep`, where the keys of maps may also be Booleans or bit-vectors (`finTag`), which the
semantics compares key by key. The keys themselves, and the elements of sets, are of `KeyTy`. -/
def KeyStepK (cs : List Constructor) (ss : List ADTSort) (S : Ty → Prop) : Ty → Prop
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .SetType T => KeyTy cs ss T
  | .MapType K W => (countless K = true ∨ finTag (erase K) = true) ∧ KeyTy cs ss K ∧ S W
  | .ADTType s tps => ∀ c Fs, ctorTys cs ss s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | .RefinementType _ T _ => S T
  | .SigmaType ps T => (∀ x U, Param.Param x U ∈ ps → S U) ∧ S T
  | _ => True

/-- The types whose maps, in all their parts and in the fields of their datatypes, have keys of
types that the program counts as infinite or of Booleans or bit-vectors, themselves of `KeyTy`, and
whose sets have elements of `KeyTy`. The greatest such set of types. -/
def KeyTyK (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Prop :=
  ∃ S : Ty → Prop, S T ∧ ∀ U, S U → KeyStepK cs ss S U

section PartsK
variable {cs : List Constructor} {ss : List ADTSort}

theorem keyStepK_mono {S S' : Ty → Prop} (h : ∀ T, S T → S' T) : ∀ {T : Ty},
    KeyStepK cs ss S T → KeyStepK cs ss S' T
  | .TupleType _, hT => fun T hm => h _ (hT T hm)
  | .SetType _, hT => hT
  | .MapType _ _, hT => ⟨hT.1, hT.2.1, h _ hT.2.2⟩
  | .ADTType _ _, hT => fun c Fs hF F hm => h _ (hT c Fs hF F hm)
  | .RefinementType _ _ _, hT => h _ hT
  | .SigmaType _ _, hT => ⟨fun x U hm => h _ (hT.1 x U hm), h _ hT.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .FunctionType _ _, _ | .BagType _, _ | .PropType, _ | .PiType _ _, _ => trivial

theorem KeyTyK.step {T : Ty} (h : KeyTyK cs ss T) : KeyStepK cs ss (KeyTyK cs ss) T := by
  obtain ⟨S, hS, hc⟩ := h
  exact keyStepK_mono (fun U hU => ⟨S, hU, hc⟩) (hc T hS)

theorem KeyTyK.of_step {T : Ty} (h : KeyStepK cs ss (KeyTyK cs ss) T) : KeyTyK cs ss T := by
  refine ⟨fun U => U = T ∨ KeyTyK cs ss U, .inl rfl, fun U hU => ?_⟩
  rcases hU with rfl | hU
  · exact keyStepK_mono (fun _ h => .inr h) h
  · exact keyStepK_mono (fun _ h => .inr h) hU.step

/-- The types of `KeyTy` are of `KeyTyK`. -/
theorem keyTyK_of_keyTy {T : Ty} (h : KeyTy cs ss T) : KeyTyK cs ss T := by
  refine ⟨KeyTy cs ss, h, fun U hU => ?_⟩
  have hs := hU.step
  cases U <;> simp only [KeyStep] at hs <;> simp only [KeyStepK]
  case MapType K W => exact ⟨.inl hs.1, hs.2.1, hs.2.2⟩
  case SetType T => exact hs
  all_goals exact hs

theorem KeyTyK.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys cs ss s tps c = some Fs) (h : KeyTyK cs ss (.ADTType s tps)) :
    ∀ F ∈ erase_all Fs, KeyTyK cs ss F := h.step c Fs hF

theorem KeyTyK.tuple {Ts : List Ty} (h : KeyTyK cs ss (.TupleType Ts)) : ∀ T ∈ Ts, KeyTyK cs ss T :=
  h.step

theorem KeyTyK.set {T : Ty} (h : KeyTyK cs ss (.SetType T)) : KeyTy cs ss T := h.step

theorem KeyTyK.refine {x : Id} {T : Ty} {p : Expr} (h : KeyTyK cs ss (.RefinementType x T p)) :
    KeyTyK cs ss T := h.step

theorem KeyTyK.keys {K V : Ty} (h : KeyTyK cs ss (.MapType K V)) :
    countless K = true ∨ finTag (erase K) = true := h.step.1

theorem KeyTyK.mapK {K V : Ty} (h : KeyTyK cs ss (.MapType K V)) : KeyTy cs ss K := h.step.2.1

theorem KeyTyK.mapV {K V : Ty} (h : KeyTyK cs ss (.MapType K V)) : KeyTyK cs ss V := h.step.2.2

end PartsK

end Inox.Joined
