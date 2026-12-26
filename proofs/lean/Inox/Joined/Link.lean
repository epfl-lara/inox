/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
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


namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## The theorem -/

/-- The value of a variable of the query is of its type. -/
theorem hasV_query {cs : List Constructor} {ss : List ADTSort} {D : List Data} {T' T : Ty}
    {v : Value}
    (h : primEq T' T = true) (hv : OfTy cs ss T' v) : HasV D (unsignedOf v) T := by
  cases T' <;> cases T <;> simp [primEq] at h
  all_goals cases hv
  all_goals simp_all [unsignedOf, HasV]

theorem primValue_of_typed {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : isPrimTy T = true)
    {v : Value} (h : OfTy cs ss T v) : primValue v = true := by
  cases h <;> simp [isPrimTy] at hT <;> rfl

/-- A key of a list of pairs has a value in it, the first of the key. -/
theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {p : α × β}, p ∈ l → ∃ b, l.lookup p.1 = some b ∧ (p.1, b) ∈ l
  | (a, b) :: l, p, h => by
    by_cases hp : p.1 = a
    · refine ⟨b, ?_, ?_⟩
      · simp [List.lookup, hp]
      · rw [hp]; exact List.mem_cons_self
    · have h' : p ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [h]) hp
        · exact h
      obtain ⟨b', hb, hm⟩ := lookup_of_mem h'
      refine ⟨b', ?_, List.mem_cons_of_mem _ hm⟩
      simp only [List.lookup]
      split
      · next he => exact absurd (beq_iff_eq.mp he) hp
      · exact hb

theorem prim_of_kind {K : Id → List Ty → Option (Id × List LK)} {T : Ty} (hT : isPrimTy T = true)
    {v : Value} (h : Has K Cd (kindOfTy T) v) : IsPrim v = true := by
  cases T <;> simp [isPrimTy] at hT <;> simp only [kindOfTy] at h <;>
    first | (cases h; first | rfl | assumption) | (split at h <;> cases h <;> first | rfl | assumption)

/-- A type, possibly refined, of values other than bags and propositions, which have no kind. -/
def bagPropFree : Ty → Bool
  | .BagType _ | .PropType => false
  | .RefinementType _ T _ => bagPropFree T
  | _ => true

/-- A value of a type has the kind of the type. -/
theorem has_of_typed {K : Id → List Ty → Option (Id × List LK)} {cs : List Constructor}
    {ss : List ADTSort} : ∀ {T : Ty} {v : Value}, OfTy cs ss T v → isFnTy T = false →
      bagPropFree T = true → Has K Cd (kindOfTy T) v
  | _, _, .bag _, _, hb | _, _, .prop, _, hb => by simp [bagPropFree] at hb
  | _, _, .int _, _, _ => .int _
  | _, _, .bool _, _, _ => .prim rfl
  | _, _, .real h, _, _ => by obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | _, _, .adt _ _ _ _, _, _ => .any _
  | _, _, .bv h, _, _ => by
    rw [kindOfTy]
    split
    · next hs => subst hs; exact .sbv h
    · exact .prim rfl
  | _, _, .char h, _, _ => .char h
  | _, _, .unit, _, _ => .unit
  | _, _, .fp h hc _, _, _ => .fp h hc
  | _, _, .rm m, _, _ => .rm m
  | _, _, .str _, _, _ => .prim rfl
  | _, _, .tparam _ _, _, _ => .any _
  | _, _, .fn, hf, _ | _, _, .pi, hf, _ => by simp [isFnTy] at hf
  | _, _, .set _ _ _, _, _ => .any _
  | _, _, .map _ _ _ _ _ _, _, _ => .any _
  | _, _, .tuple _, _, _ => .any _
  | _, _, .sigma _, _, _ => .any _
  | _, _, .refine h, hf, hb => by
    rw [kindOfTy]
    exact has_of_typed h (by simpa [isFnTy] using hf) (by simpa [bagPropFree] using hb)

/-- A value of a type has the kind of the variables of the type. -/
theorem has_var_of_typed {K : Id → List Ty → Option (Id × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {T : Ty} {v : Value} (hv : OfTy cs ss T v) (hf : isFnTy T = false)
    (hb : bagPropFree T = true) : Has K Cd (varKindOfTy T) v := by
  cases T with
  | BooleanType => cases hv; exact .bool _
  | StringType => cases hv with | str h => exact .str h
  | BVType s w => cases hv with | bv h => exact .bv h
  | CharType => cases hv with | char h => exact .char h
  | UnitType => cases hv; exact .unit
  | FPType e s => cases hv with | fp h hc => exact .fp h hc
  | RoundingModeType => cases hv with | rm m => exact .rm m
  | RealType => cases hv with | real h => obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | _ => exact has_of_typed hv hf hb

theorem instFields_eq (L : Link) (R : InputRead) (i : Id) (fs : List Param) :
    L.instFields R i fs = instFieldsA R.sorts (L.ins R) i fs := by
  unfold Link.instFields instFieldsA
  simp only [Link.ins, Link.instTargs]
  split
  · next tps _ _ h =>
    simp only [h]
    cases tps <;> simp
  · next hne =>
    split
    · next heq => exact (hne _ _ _ _ heq).elim
    · rfl

/-- The kinds of a constructor that `κ` matches at the instance `i` are those of its fields at the
type arguments of the instance. -/
theorem sig_kinds {L : Link} {R : InputRead} {c i : Id} {fs : List Param}
    (hc : lookup_ctor R.ctors c = .Ok (.Constructor c (L.srt i) fs))
    (hκ : (L.κ.lookup (c, i)).isSome = true) (hi : L.nm (L.srt i) (L.instTargs R i) = i)
    (hr : L.rich i = false) (hn : noFnParams (instFieldsA R.sorts (L.ins R) i fs))
    (hnr : ∀ p ∈ instFieldsA R.sorts (L.ins R) i fs, L.notRich (paramTy p)) :
    (L.sig R).kinds c (L.instTargs R i) =
      some (i, (instFieldsA R.sorts (L.ins R) i fs).map (fieldKindOf L.nm)) := by
  rw [← fieldKinds_nfn L R hr hn hnr]
  simp [Link.sig, Link.ctorKinds, hc, hi, hκ, instFields_eq, tysEqB_refl]

/-- What the kinds of the link say of a constructor: it is one of the sort of the instance, at its
type arguments, with fields of the kinds of those of the instance. -/
theorem link_kinds_inv {L : Link} {R : InputRead} {c i : Id} {tps : List Ty} {ks : List LK}
    (h : (L.sig R).kinds c tps = some (i, ks)) :
    ∃ fs, lookup_ctor R.ctors c = .Ok (.Constructor c (L.srt i) fs) ∧ L.nm (L.srt i) tps = i ∧
      tps = L.instTargs R i ∧ ks = (L.instFields R i fs).map (L.fieldKind R i) := by
  simp only [Link.sig, Link.ctorKinds] at h
  split at h
  · next c0 s fs hl =>
    split at h
    · next hi =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      obtain ⟨_, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
      cases hk
      refine ⟨fs, ?_, ?_, (tysEqB_eq hi.2).symm, rfl⟩
      · rw [hi.1.2]; exact hl
      · rw [hi.1.2]
    · cases h
  · cases h

/-- A constructor that has kinds in the link is matched at the instance. -/
theorem link_kinds_κ {L : Link} {R : InputRead} {c i : Id} {tps : List Ty} {ks : List LK}
    (h : (L.sig R).kinds c tps = some (i, ks)) : ∃ c', L.κ.lookup (c, i) = some c' := by
  simp only [Link.sig, Link.ctorKinds] at h
  split at h
  · split at h
    · next hi =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [Bool.and_eq_true] at hi
      exact Option.isSome_iff_exists.mp hi.1.1
    · cases h
  · cases h

/-- The type arguments of an instance are those that the kinds of the link give it at. -/
theorem link_kindsFn (L : Link) (R : InputRead) : KindsFn (L.sig R).kinds :=
  fun {_ _ _ _ _ _} h1 h2 => by
    obtain ⟨_, -, -, h, -⟩ := link_kinds_inv h1
    obtain ⟨_, -, -, h', -⟩ := link_kinds_inv h2
    exact h.trans h'.symm

theorem nfn_of_plainField {S : List Id} {A : Insts} {T : Ty}
    (h : plainField S A T = true) : isFnTy T = false := plainField_isFnTy T h

theorem plain_noFn {cs : List Constructor} {ss : List ADTSort} {S : List Id} {A : Insts}
    {s c : Id} {fs : List Param} (hS : plainSort cs ss S A s = true)
    (hc : lookup_ctor cs c = .Ok (.Constructor c (A.sort s) fs)) : noFnParams (instFieldsA ss A s fs) := by
  obtain ⟨tparams, inv, eq, hls, -, -, hcs, -⟩ := plainSort_spec hS
  obtain ⟨hmem, _⟩ := Inox.Simplified.lookup_ctor_mem hc
  rw [instFieldsA_of hls]
  intro f T hm
  exact nfn_of_plainField (List.all_eq_true.mp (hcs _ _ _ hmem rfl) _ hm)

/-- A type of a field of a sort whose type arguments, without their refinements, are those of an
instance of `S`: the integers, such a sort, or a refinement of one of those. -/
def PlainFieldE (S : List Id) (A : Insts) : Ty → Prop
  | .IntegerType | .BooleanType => True
  | .ADTType s Us => A.name s (erase_all Us) ∈ S ∧ A.sort (A.name s (erase_all Us)) = s ∧
      erase_all Us = A.targs (A.name s (erase_all Us))
  | .RefinementType _ T _ => PlainFieldE S A T
  | _ => False

theorem plainFieldE_of {S : List Id} {A : Insts} (hA : ∀ s ∈ S, erase_all (A.targs s) = A.targs s) :
    ∀ {T : Ty}, plainField S A T = true → PlainFieldE S A T
  | .IntegerType, _ | .BooleanType, _ => trivial
  | .ADTType s Us, h => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hm, hs⟩, he⟩ := h
    have he := tysEqB_eq he
    have hU : erase_all Us = Us := by rw [he]; exact hA _ hm
    simp only [PlainFieldE, hU]
    exact ⟨hm, hs, he⟩
  | .RefinementType _ T _, h => plainFieldE_of hA (T := T) (by simpa [plainField] using h)
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .TypeParameter _, h => by simp [plainField] at h

theorem notRich_plainE {L : Link} {R : InputRead} {cs : List Constructor} {ss : List ADTSort}
    {S : List Id} (hS : S.all (plainSort cs ss S (L.ins R)) = true) :
    ∀ {T : Ty}, PlainFieldE S (L.ins R) T → L.notRich T
  | .ADTType s Us, h, j, hj => by
    simp only [fieldKindOfTy, LK.data.injEq] at hj
    subst hj
    exact plainSort_rich (List.all_eq_true.mp hS _ h.1)
  | .RefinementType _ T _, h, j, hj =>
    notRich_plainE hS (T := T) h j (by simpa only [fieldKindOfTy] using hj)
  | .IntegerType, _, _, hj | .BooleanType, _, _, hj => by cases hj
  | .UnitType, h, _, _ | .CharType, h, _, _ | .RealType, h, _, _ | .StringType, h, _, _
  | .BVType _ _, h, _, _ | .FPType _ _, h, _, _ | .RoundingModeType, h, _, _
  | .TypeParameter _, h, _, _ | .TupleType _, h, _, _ | .SetType _, h, _, _ | .BagType _, h, _, _
  | .MapType _ _, h, _, _ | .FunctionType _ _, h, _, _ | .PropType, h, _, _ | .PiType _ _, h, _, _
  | .SigmaType _ _, h, _, _ => h.elim

/-- A type of a field of a plain sort is none of a datatype whose values are lowered along the types
of their fields. -/
theorem notRich_plain {L : Link} {R : InputRead} {cs : List Constructor} {ss : List ADTSort}
    {S : List Id} (hS : S.all (plainSort cs ss S (L.ins R)) = true) {T : Ty}
    (h : plainField S (L.ins R) T = true) : L.notRich T :=
  notRich_plainE hS (plainFieldE_of (fun s hs => by
    obtain ⟨_, _, _, _, _, he, -⟩ := plainSort_spec (List.all_eq_true.mp hS s hs)
    exact he) h)

/-- The types of the fields of a plain sort are none of datatypes of `Link.rich`. -/
theorem plain_notRich {L : Link} {R : InputRead} {cs : List Constructor} {ss : List ADTSort}
    {S : List Id} (hS : S.all (plainSort cs ss S (L.ins R)) = true) {s c : Id} {fs : List Param}
    (hs : plainSort cs ss S (L.ins R) s = true)
    (hc : lookup_ctor cs c = .Ok (.Constructor c ((L.ins R).sort s) fs)) :
    ∀ p ∈ instFieldsA ss (L.ins R) s fs, L.notRich (paramTy p) := by
  obtain ⟨tparams, inv, eq, hls, -, -, hcs, -⟩ := plainSort_spec hs
  obtain ⟨hmem, _⟩ := Inox.Simplified.lookup_ctor_mem hc
  rw [instFieldsA_of hls]
  intro p hm
  cases p
  exact notRich_plain hS (List.all_eq_true.mp (hcs _ _ _ hmem rfl) _ hm)

theorem plainFieldE_erase {S : List Id} {A : Insts} :
    ∀ U : Ty, PlainFieldE S A (erase U) ↔ PlainFieldE S A U
  | .RefinementType x u p => by
    rw [erase_refinement]; exact plainFieldE_erase u
  | .ADTType s Us => by
    rw [erase_adt]; simp only [PlainFieldE, erase_all_erase_all]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .TypeParameter _ => Iff.rfl

theorem plainFieldE_subst {S : List Id} {A : Insts} (tps : List Id) (Us : List Ty) :
    ∀ T : Ty, PlainFieldE S A (Inox.Simplified.substTy (tps.zip Us) T) ↔
      PlainFieldE S A (Inox.Simplified.substTy (tps.zip (erase_all Us)) T)
  | .TypeParameter a => by
    simp only [Inox.Simplified.substTy]
    rw [lookup_zip_erase]
    cases (tps.zip Us).lookup a with
    | none => exact Iff.rfl
    | some U => exact (plainFieldE_erase U).symm
  | .ADTType s Ts => by
    simp only [Inox.Simplified.substTy, PlainFieldE]
    rw [erase_substs tps Us Ts]
  | .RefinementType _ T _ => plainFieldE_subst tps Us T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => Iff.rfl

theorem mem_substParams {σ : List (Id × Ty)} : ∀ {fs : List Param} {f : Id} {T : Ty},
    Param.Param f T ∈ Inox.Simplified.substParams σ fs →
      ∃ T0, Param.Param f T0 ∈ fs ∧ T = Inox.Simplified.substTy σ T0
  | [], _, _, h => by simp [Inox.Simplified.substParams] at h
  | .Param g U :: fs, f, T, h => by
    simp only [Inox.Simplified.substParams, List.mem_cons, Param.Param.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨U, by simp, rfl⟩
    · obtain ⟨T0, hm, rfl⟩ := mem_substParams h
      exact ⟨T0, by simp [hm], rfl⟩

theorem substParams_mem {σ : List (Id × Ty)} : ∀ {fs : List Param} {f : Id} {T : Ty},
    Param.Param f T ∈ fs →
      Param.Param f (Inox.Simplified.substTy σ T) ∈ Inox.Simplified.substParams σ fs
  | [], _, _, h => by simp at h
  | .Param g U :: fs, f, T, h => by
    simp only [Inox.Simplified.substParams, List.mem_cons, Param.Param.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (substParams_mem h)

theorem fieldKinds_subst_erase (nm : Id → List Ty → Id) (tps : List Id) (Ts : List Ty) :
    ∀ fs : List Param, (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (fieldKindOf nm) =
      (Inox.Simplified.substParams (tps.zip Ts) fs).map (fieldKindOf nm)
  | [] => rfl
  | .Param f T :: fs => by
    simp only [Inox.Simplified.substParams, List.map_cons, fieldKindOf,
      fieldKindOfTy_subst_erase, fieldKinds_subst_erase nm tps Ts fs]

/-- The values of the types of datatypes are of the values that kinds don't tell apart. -/
def HasData (cs : List Constructor) (ss : List ADTSort) (Cd : Vals) : Prop :=
  ∀ s tps c vtps vs, OfTy cs ss (.ADTType s tps) (.ADTV c vtps vs) → Cd.data (.ADTV c vtps vs)

mutual
/-- A value of a field type of the sorts `S`, which `plainSort` holds of at the type arguments
`A`, is of the kind of the field, where the constructors of those sorts are of their fields'
kinds in `K`, whatever the refinements of the type arguments of the type. -/
theorem has_data_of_ofTy {K : Id → List Ty → Option (Id × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {S : List Id} {A : Insts} (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c (A.sort s) fs) → s ∈ S →
      K c (A.targs s) = some (s, (instFieldsA ss A s fs).map (fieldKindOf A.name)))
    (hCd : HasData cs ss Cd) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → PlainFieldE S A T →
      Has K Cd (fieldKindOfTy A.name T) v
  | _, _, .int _, _ => .int _
  | _, _, .bool _, _ => .bool _
  | _, _, .real _, h => h.elim
  | _, _, .bv _, h => h.elim
  | _, _, .char _, h => h.elim
  | _, _, .unit, h => h.elim
  | _, _, .tparam _ _, h => h.elim
  | _, _, .refine hv, h => by
    rw [fieldKindOfTy]; exact has_data_of_ofTy hS hK hCd hv h
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, h => by
    have hd := hCd _ _ _ _ _ (.adt hc hs hl hvs he)
    obtain ⟨h, hso, htp⟩ := h
    have hA : ∀ s ∈ S, erase_all (A.targs s) = A.targs s := fun s hs =>
      (plainSort_spec (List.all_eq_true.mp hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
    obtain ⟨tparams', inv', eq', hls, -, -, hcs, -⟩ := plainSort_spec (List.all_eq_true.mp hS _ h)
    rw [fieldKindOfTy]
    generalize A.name s (erase_all tps) = i at h hso htp hls hcs ⊢
    subst hso
    rw [hs] at hls
    cases hls
    rw [htp] at he
    subst he
    have hf := hcs _ _ _ (lookup_ctor_mem hc).1 rfl
    have hk := hK c i fs hc h
    rw [instFieldsA_of hs, show (Inox.Simplified.substParams (tparams.zip (A.targs i)) fs).map
      (fieldKindOf A.name) = (Inox.Simplified.substParams (tparams.zip tps) fs).map
        (fieldKindOf A.name) by rw [← htp, fieldKinds_subst_erase]] at hk
    refine .data hk (has_data_of_ofTys hS hK hCd hvs fun f T hm => ?_) hd
    obtain ⟨T0, hm0, rfl⟩ := mem_substParams hm
    have := List.all_eq_true.mp hf _ (substParams_mem (σ := tparams.zip (A.targs i)) hm0)
    rw [plainFieldE_subst, htp]
    exact plainFieldE_of hA this
/-- `has_data_of_ofTy` of each field. -/
theorem has_data_of_ofTys {K : Id → List Ty → Option (Id × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {S : List Id} {A : Insts} (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c (A.sort s) fs) → s ∈ S →
      K c (A.targs s) = some (s, (instFieldsA ss A s fs).map (fieldKindOf A.name)))
    (hCd : HasData cs ss Cd) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (∀ f T, Param.Param f T ∈ fs → PlainFieldE S A T) →
      Has K Cd (.tuple (fs.map (fieldKindOf A.name))) (.TupleV vs)
  | _, _, .nil, _ => .tupleNil
  | _, _, @OfTys.cons _ _ f T _ _ _ hv hr, h =>
    .tupleCons (has_data_of_ofTy hS hK hCd hv (h f T (by simp)))
      (has_data_of_ofTys hS hK hCd hr fun g U hm => h g U (by simp [hm]))
end

/-- A value of a primitive type is lowered to its unsigned view. -/
theorem lowerV_prim {K : CMap} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : isPrimTy T = true) {v : Value} (h : OfTy cs ss T v) : lowerV cd K v = unsignedOf v := by
  cases h <;> simp [isPrimTy] at hT <;> rfl

theorem fieldTyOk_bv {M : List (Ty × Id)} {s : Bool} {w : Int} {T' : Ty}
    (h : fieldTyOk M (.BVType s w) T' = true) : s = false ∧ T' = .BVType false w ∧ 0 < w := by
  cases s with
  | true => cases T' <;> cases h
  | false =>
    cases T' with
    | BVType s' w' =>
      cases s' with
      | true => cases h
      | false =>
        simp only [fieldTyOk, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨rfl, by rw [h.1], h.2⟩
    | _ => cases h

theorem fieldTyOk_adt {M : List (Ty × Id)} {s : Id} {tps : List Ty} {T' : Ty}
    (h : fieldTyOk M (.ADTType s tps) T' = true) :
    ∃ s', T' = .ADTType s' [] ∧ (Ty.ADTType s tps, s') ∈ M := by
  cases T' with
  | ADTType s' args =>
    cases args with
    | nil =>
      simp only [fieldTyOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨U, t⟩, hm, he, rfl⟩ := h
      have hU := Inox.Lowered.tyEq_eq _ _ _ he
      simp only at hU
      subst hU
      exact ⟨t, rfl, hm⟩
    | cons _ _ => simp [fieldTyOk] at h
  | _ => simp [fieldTyOk] at h

section
variable {cs : List Constructor} {ss : List ADTSort} {K : CMap} {D : List Data}
  {M : List (Ty × Id)}

/-- A value of a type of function values is a closure. -/
theorem ofTy_arrow_clo {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : OfTy cs ss T v) (hT : isArrow T = true) : ∃ ps b e, v = .ClosureV ps b e := by
  cases h <;> simp [isArrow] at hT <;> exact ⟨_, _, _, rfl⟩

theorem intTy_of {T : Ty} (h : (T matches .IntegerType) = true) : T = .IntegerType := by
  cases T <;> simp at h; rfl

/-- The lowering reads the values of the datatypes of `M` as they are: they aren't quotients. -/
def OwnReps (cs : List Constructor) (M : List (Ty × Id)) (C : Codes) : Prop :=
  ∀ p ∈ M, ∀ c s args fs tps vs, p.1 = .ADTType s args →
    lookup_ctor cs c = .Ok (.Constructor c s fs) → C.rep c tps vs = vs

theorem ownReps_plain {C : Codes} (h : C.Plain) : OwnReps cs M C :=
  fun _ _ _ _ _ _ _ _ _ _ => by rw [h]

mutual
/-- A value of a type of the input that is lowered to a type of Logos is related to each of its
lowerings (`LowOf`), which are of that type. -/
theorem lower_tyL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps cs M C) :
    ∀ {T : Ty} {v : Value} {T' : Ty} {w : Value},
    OfTy cs ss T v → fieldTyOk M T T' = true → LowOf cd K v w → VR K C v w ∧ HasV D w T'
  | _, _, T', _, .int _, h, hw => by
    cases T' <;> simp [fieldTyOk] at h
    cases hw with
    | other => exact ⟨.prim rfl, trivial⟩
  | _, _, T', _, .bool _, h, hw => by
    cases T' <;> simp [fieldTyOk] at h
    cases hw with
    | other => exact ⟨.prim rfl, trivial⟩
  | _, _, T', _, .real hr, h, hw => by
    cases T' <;> simp [fieldTyOk] at h
    cases hw with
    | other => exact ⟨.prim rfl, hr⟩
  | .BVType s w0, _, T', _, .bv hb, h, hw => by
    obtain ⟨rfl, rfl, h0⟩ := fieldTyOk_bv h
    cases hw with
    | other => exact ⟨.prim rfl, rfl, rfl, h0, hb.2⟩
  | _, _, T', _, .str hs, h, hw => by
    cases T' <;> simp [fieldTyOk] at h
    cases hw with
    | other => exact ⟨.prim rfl, hs⟩
  | _, _, T', _, .char _, h, _ => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', _, .unit, h, _ => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', _, .refine hv, h, hw => lower_tyL hM hC hrep hv (by rw [fieldTyOk] at h; exact h) hw
  | _, _, T', _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs vtps he, h, hw => by
    subst he
    obtain ⟨s', rfl, hm⟩ := fieldTyOk_adt h
    have hd := List.all_eq_true.mp hM _ hm
    simp only [hs] at hd
    have hk := List.all_eq_true.mp hd _ (lookup_ctor_mem hc).1
    simp only [bne_self_eq_false, Bool.false_or] at hk
    split at hk
    · next c' hK =>
      split at hk
      · next d i fs' hf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨hn, hfs, -⟩ := hk
        cases hw with
        | adt hws =>
          obtain ⟨hr, hv⟩ := lower_tysL hM hC hrep hvs hfs hws
          simp only [hK, Option.getD_some]
          exact ⟨.adt hK (by rw [hrep _ hm _ _ _ _ _ _ rfl hc]; exact hr), by simp only [HasV, true_and]; exact ⟨d, i, fs', hf, hn, hv⟩⟩
        | other _ _ ha => exact absurd rfl (ha _ _ _)
      · cases hk
    · cases hk
/-- `lower_tyL` of each field. -/
theorem lower_tysL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps cs M C) :
    ∀ {fs : List Param} {vs : List Value}
    {fs' : List (Id × Ty)} {ws : List Value}, OfTys cs ss fs vs → fieldsMatch M fs fs' = true →
    LowOfs cd K vs ws → VRs K C vs ws ∧ HasVs D ws (fs'.map Prod.snd)
  | _, _, [], _, .nil, _, .nil => ⟨.nil, by simp [HasVs]⟩
  | _, _, _ :: _, _, .nil, h, _ => by simp [fieldsMatch] at h
  | _, _, [], _, .cons _ _, h, _ => by simp [fieldsMatch] at h
  | _, _, (_, T') :: _, _, @OfTys.cons _ _ _ T _ _ _ hv hr, h, .cons hw hws => by
    simp only [fieldsMatch, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h3, h4⟩ := lower_tysL hM hC hrep hr h.2 hws
    rcases h.1 with h1 | h1
    · obtain ⟨h1, h2⟩ := lower_tyL hM hC hrep hv h1 hw
      exact ⟨.cons h1 h3, by simp only [List.map_cons, HasVs]; exact ⟨h2, h4⟩⟩
    · obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hv h1.1
      obtain rfl := intTy_of h1.2
      cases hw with
      | clo U =>
        obtain ⟨B, hB, hb⟩ := hC U (.ClosureV ps b e)
        exact ⟨.cons (.code hB hb) h3, by
          simp only [List.map_cons, HasVs, HasV]; exact ⟨trivial, h4⟩⟩
      | other h => exact absurd rfl (h ps b e)
end

theorem lower_ty (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) (hrep : OwnReps cs M C) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : fieldTyOk M T T' = true) :
    VR K C v (lowerV cd K v) ∧ HasV D (lowerV cd K v) T' :=
  lower_tyL (cd := fun _ => cd) hM (fun _ v => hC v) hrep hv h (lowerV_low _ K .UnitType v)

theorem hasVs_fragTys : ∀ {vs : List Value} {Ts : List Ty}, HasVs D vs Ts → FragTys D Ts
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hasV_fragTy h.1, hasVs_fragTys h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

mutual
/-- A value of a type of tuples of the input that is lowered to a type of tuples of Logos is
related to each of its lowerings, which are of that type. -/
theorem lower_tupL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps cs M C) :
    ∀ {T : Ty} {v : Value} {T' : Ty} {w : Value},
    OfTy cs ss T v → tupTyOk D M T T' = true → LowOf cd K v w → VR K C v w ∧ HasV D w T'
  | _, _, _, _, @OfTy.tuple _ _ Ts vs h, hT, hw => by
    obtain ⟨Ts0, Ts', he, rfl, hts, hf⟩ := tupTyOk_tup hT
    cases he
    rw [← map_paramTy Ts] at hts
    cases hw with
    | tuple hws =>
      obtain ⟨hr, hv⟩ := lower_tupsL hM hC hrep h hts hws
      refine ⟨.tuple hr, ?_⟩
      simp only [HasV, FragTy]
      exact ⟨⟨hasVs_fragTys hv, hf⟩, hv⟩
    | other _ ht => exact absurd rfl (ht _)
  | _, _, _, _, .int .., hT, _ | _, _, _, _, .bool .., hT, _ | _, _, _, _, .real .., hT, _
  | _, _, _, _, .bv .., hT, _ | _, _, _, _, .tparam .., hT, _ | _, _, _, _, .refine .., hT, _
  | _, _, _, _, .fn .., hT, _ | _, _, _, _, .pi .., hT, _ | _, _, _, _, .sigma .., hT, _ | _, _, _, _, .set .., hT, _ | _, _, _, _, .map .., hT, _
  | _, _, _, _, .adt .., hT, _ | _, _, _, _, .char .., hT, _ | _, _, _, _, .unit, hT, _ => by
    simp [tupTyOk] at hT
/-- `lower_tupL` of each component. -/
theorem lower_tupsL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps cs M C) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty} {ws : List Value}, OfTys cs ss fs vs →
      tupTysOk D M (fs.map paramTy) Ts' = true → LowOfs cd K vs ws →
      VRs K C vs ws ∧ HasVs D ws Ts'
  | _, _, [], _, .nil, _, .nil => ⟨.nil, by simp [HasVs]⟩
  | _, _, _ :: _, _, .nil, h, _ => by simp [tupTysOk] at h
  | _, _, [], _, .cons _ _, h, _ => by simp [tupTysOk] at h
  | _, _, _ :: _, _, .cons hv hr, h, .cons hw hws => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h3, h4⟩ := lower_tupsL hM hC hrep hr h.2 hws
    rcases h.1 with (h1 | h1) | ⟨h1a, h1b⟩
    · obtain ⟨h1, h2⟩ := lower_tyL hM hC hrep hv h1 hw
      exact ⟨.cons h1 h3, by simp only [HasVs]; exact ⟨h2, h4⟩⟩
    · obtain ⟨h1, h2⟩ := lower_tupL hM hC hrep hv h1 hw
      exact ⟨.cons h1 h3, by simp only [HasVs]; exact ⟨h2, h4⟩⟩
    · obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hv h1a
      obtain rfl := intTy_of h1b
      cases hw with
      | clo U =>
        obtain ⟨B, hB, hb⟩ := hC U (.ClosureV ps b e)
        exact ⟨.cons (.code hB hb) h3, by simp only [HasVs, HasV]; exact ⟨trivial, h4⟩⟩
      | other h => exact absurd rfl (h ps b e)
end

theorem lower_tup (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) (hrep : OwnReps cs M C) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : tupTyOk D M T T' = true) :
    VR K C v (lowerV cd K v) ∧ HasV D (lowerV cd K v) T' :=
  lower_tupL (cd := fun _ => cd) hM (fun _ v => hC v) hrep hv h (lowerV_low _ K .UnitType v)

/-- An input tuple lowered to the construction `c` of a datatype (`tdTyOk`): its components are
lowered as those of a tuple, and the construction of them is of the type of the datatype. -/
theorem lower_tdL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps cs M C) {c : Id} {fs : List Id} {T : Ty} {v : Value}
    {T' : Ty} {w : Value} (hv : OfTy cs ss T v) (hT : tdTyOk D M c T T' = true)
    (hw : LowOf cd K v w) :
    ∃ Ts vs ws, T = .TupleType Ts ∧ v = .TupleV vs ∧ w = .TupleV ws ∧ VR K C v w ∧
      HasV D (tdWrap (some (c, fs)) T w) T' := by
  obtain ⟨Ts, s, d, i, fs', rfl, rfl, hfc, hdn, hts⟩ := tdTyOk_spec hT
  cases hv with
  | tuple h =>
    rw [← map_paramTy Ts] at hts
    cases hw with
    | tuple hws =>
      obtain ⟨hr, hv⟩ := lower_tupsL hM hC hrep h hts hws
      refine ⟨_, _, _, rfl, rfl, rfl, .tuple hr, ?_⟩
      simp only [tdWrap, HasV]
      exact ⟨by trivial, d, i, fs', hfc, hdn, hv⟩
    | other _ ht => exact absurd rfl (ht _)

/-- A character, the value of the unit type, a floating-point number or a rounding mode of the
input, of a type that `convEq` lowers, is lowered to a value of that type. -/
theorem conv_hasV {C : Codes} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) (hrep : OwnReps cs M C) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : convEq D M T T' = true) : HasV D (lowerV cd K v) T' := by
  cases hv <;> simp only [convEq, Bool.false_eq_true] at h
  · next c hc =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [lowerV, HasV]
    exact ⟨trivial, trivial, by decide, hc.1, by simpa using hc.2⟩
  · have := (lower_tup (K := K) hM hC hrep (.tuple (Ts := []) .nil) h).2
    simpa [lowerV, lowerVs] using this
  · next e s x hx _ _ =>
    cases T' <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, hw⟩ := h
    simp only [lowerV, HasV]
    exact ⟨trivial, trivial, hw, hx.1, by simpa using hx.2⟩
  · next m =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [lowerV, HasV]
    exact ⟨trivial, trivial, by decide, by cases m <;> decide, by cases m <;> decide⟩
end

end Inox.Joined
