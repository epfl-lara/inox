/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls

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

theorem hasV_prim {D : List Data} {T : Ty} (hT : isPrimTy T = true) {v : Value}
    (h : HasV [] v T) : HasV D v T := by
  cases T <;> simp [isPrimTy] at hT <;> cases v <;> exact h

theorem hasV_of_typed {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : isPrimTy T = true) {v : Value}
    (h : OfTy cs ss T v) : HasV [] v T := by
  cases h <;> simp [isPrimTy] at hT <;> simp only [HasV]
  next h => exact h
  next h => exact ⟨trivial, trivial, h⟩
  next h => exact h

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

/-- The values of the variables, of their types, by their names. -/
theorem bind_lookup_typed {Q : Value → Ty → Prop} :
    ∀ (ps : List (Id × Ty)) (vs : List Value)
    (bs : List Binding), bind_all (ps.map Prod.fst) vs = .Ok bs →
    List.Forall₂ Q vs (ps.map Prod.snd) →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ Q v T
  | [], _, _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, v :: vs, bs, h, .cons hv hvs, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    split at h
    · next bs' hbs' =>
      cases h
      by_cases hxy : x = y
      · subst hxy
        simp only [List.lookup_cons_self, Option.some.injEq] at hx
        subst hx
        exact ⟨v, by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], hv⟩
      · have hx' : ps.lookup x = some T := by
          have hb : (x == y) = false := beq_false_of_ne hxy
          simp only [List.lookup, hb] at hx
          exact hx
        obtain ⟨w, hw, hwT⟩ := bind_lookup_typed ps vs bs' hbs' hvs x T hx'
        exact ⟨w, by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw, hwT⟩
    · cases h
    · cases h

theorem primValue_of_hasV {T : Ty} (hT : isPrimTy T = true) {v : Value} (h : HasV [] v T) :
    primValue v = true := by
  cases T <;> simp [isPrimTy] at hT <;> cases v <;> simp [HasV] at h <;> rfl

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

/-- A rational number is a reduced fraction of a positive denominator, as the semantics types
the real numbers. -/
theorem rat_canon (q : ℚ) :
    0 < (q.den : Int) ∧ Inox.Semantics.gcd (Inox.Semantics.abs q.num) (q.den : Int) = 1 := by
  have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  refine ⟨by exact_mod_cast q.den_pos, ?_⟩
  rw [ha, Inox.Bridge.gcd_nat]
  exact_mod_cast q.reduced

theorem has_of_hasV {D : List Data} {K : Id → Option (Id × List Ty × List LK)} {T : Ty}
    (hT : isPrimTy T = true) {v : Value} (h : HasV D v T) : Has K Cd (kindOfTy T) v := by
  cases T <;> simp [isPrimTy] at hT <;> cases v <;> simp only [HasV] at h <;>
    first
    | exact .int _
    | (obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q))
    | exact .prim rfl

theorem prim_of_kind {K : Id → Option (Id × List Ty × List LK)} {T : Ty} (hT : isPrimTy T = true)
    {v : Value} (h : Has K Cd (kindOfTy T) v) : IsPrim v = true := by
  cases T <;> simp [isPrimTy] at hT <;> simp only [kindOfTy] at h <;> cases h <;>
    first | rfl | assumption

/-- A value of a type has the kind of the type. -/
theorem has_of_typed {K : Id → Option (Id × List Ty × List LK)} {cs : List Constructor}
    {ss : List ADTSort} : ∀ {T : Ty} {v : Value}, OfTy cs ss T v → isFnTy T = false →
      Has K Cd (kindOfTy T) v
  | _, _, .int _, _ => .int _
  | _, _, .bool _, _ => .prim rfl
  | _, _, .real h, _ => by obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | _, _, .adt _ _ _ _, _ => .any _
  | _, _, .bv _, _ => .prim rfl
  | _, _, .char _, _ => .prim rfl
  | _, _, .unit, _ => .prim rfl
  | _, _, .fp _, _ => .prim rfl
  | _, _, .rm _, _ => .prim rfl
  | _, _, .str _, _ => .prim rfl
  | _, _, .tparam _ _, _ => .prim rfl
  | _, _, .fn, hf => by simp [isFnTy] at hf
  | _, _, .set _, _ => .any _
  | _, _, .map _ _ _, _ => .any _
  | _, _, .tuple _, _ => .any _
  | _, _, .refine h, hf => by rw [kindOfTy]; exact has_of_typed h (by simpa [isFnTy] using hf)

/-- A value of a type has the kind of the variables of the type. -/
theorem has_var_of_typed {K : Id → Option (Id × List Ty × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {T : Ty} {v : Value} (hv : OfTy cs ss T v) (hf : isFnTy T = false) :
    Has K Cd (varKindOfTy T) v := by
  cases T with
  | BVType s w => cases hv with | bv h => exact .bv h
  | CharType => cases hv with | char h => exact .char h
  | UnitType => cases hv; exact .unit
  | FPType e s => cases hv with | fp h => exact .fp h
  | RoundingModeType => cases hv with | rm m => exact .rm m
  | RealType => cases hv with | real h => obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | _ => exact has_of_typed hv hf

theorem instFields_eq (L : Link) (R : InputRead) (s : Id) (fs : List Param) :
    L.instFields R s fs = instFieldsA R.sorts (L.instTargs R) s fs := by
  unfold Link.instFields instFieldsA Link.instTargs
  split
  · next tps _ _ h =>
    simp only [h]
    cases tps <;> simp
  · next hne =>
    split
    · next heq => exact (hne _ _ _ _ heq).elim
    · rfl

/-- The kinds of a constructor that `κ` matches are those of its fields at the type arguments
of the instance of its sort that is matched. -/
theorem sig_kinds {L : Link} {R : InputRead} {c s : Id} {fs : List Param}
    (hc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs)) (hκ : (L.κ.lookup c).isSome = true)
    (hn : noFnParams (instFieldsA R.sorts (L.instTargs R) s fs)) :
    (L.sig R).kinds c =
      some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map fieldKindOf) := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  rw [← fieldKinds_nfn L R hn]
  simp [Link.sig, hc', hc, instFields_eq]

theorem nfn_of_plainField {S : List Id} {A : Id → List Ty} {T : Ty}
    (h : plainField S A T = true) : isArrow T = false := by
  cases T <;> simp [isArrow] <;> simp [plainField] at h

theorem plain_noFn {cs : List Constructor} {ss : List ADTSort} {S : List Id} {A : Id → List Ty}
    {s c : Id} {fs : List Param} (hS : plainSort cs ss S A s = true)
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs)) : noFnParams (instFieldsA ss A s fs) := by
  obtain ⟨tparams, inv, eq, hls, -, -, hcs⟩ := plainSort_spec hS
  obtain ⟨hmem, _⟩ := Inox.Simplified.lookup_ctor_mem hc
  rw [instFieldsA_of hls]
  intro f T hm
  exact nfn_of_plainField (List.all_eq_true.mp (hcs _ _ _ hmem rfl) _ hm)

/-- A type of a field of a sort of `S` whose type arguments, without their refinements, are
`A s`: the integers, such a sort, or a refinement of one of those. -/
def PlainFieldE (S : List Id) (A : Id → List Ty) : Ty → Prop
  | .IntegerType | .BooleanType => True
  | .ADTType s Us => s ∈ S ∧ erase_all Us = A s
  | .RefinementType _ T _ => PlainFieldE S A T
  | _ => False

theorem plainFieldE_of {S : List Id} {A : Id → List Ty} (hA : ∀ s ∈ S, erase_all (A s) = A s) :
    ∀ {T : Ty}, plainField S A T = true → PlainFieldE S A T
  | .IntegerType, _ | .BooleanType, _ => trivial
  | .ADTType s Us, h => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true] at h
    cases tysEqB_eq h.2
    exact ⟨h.1, hA s h.1⟩
  | .RefinementType _ T _, h => plainFieldE_of hA (T := T) (by simpa [plainField] using h)
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .TypeParameter _, h => by simp [plainField] at h

theorem plainFieldE_erase {S : List Id} {A : Id → List Ty} :
    ∀ U : Ty, PlainFieldE S A (erase U) ↔ PlainFieldE S A U
  | .RefinementType x u p => by
    rw [erase_refinement]; exact plainFieldE_erase u
  | .ADTType s Us => by
    rw [erase_adt]; simp only [PlainFieldE, erase_all_erase_all]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .TypeParameter _ => Iff.rfl

mutual
theorem erase_subst (tps : List Id) (Us : List Ty) : ∀ T : Ty,
    erase (Inox.Simplified.substTy (tps.zip Us) T) =
      erase (Inox.Simplified.substTy (tps.zip (erase_all Us)) T)
  | .TypeParameter a => by
    simp only [Inox.Simplified.substTy]
    rw [lookup_zip_erase]
    cases (tps.zip Us).lookup a <;> simp [erase_erase]
  | .ADTType s Ts => by
    simp only [Inox.Simplified.substTy, erase_adt]
    rw [erase_substs tps Us Ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .RefinementType _ _ _ => rfl
theorem erase_substs (tps : List Id) (Us : List Ty) : ∀ Ts : List Ty,
    erase_all (Inox.Simplified.substTys (tps.zip Us) Ts) =
      erase_all (Inox.Simplified.substTys (tps.zip (erase_all Us)) Ts)
  | [] => rfl
  | T :: Ts => by
    simp only [Inox.Simplified.substTys, erase_all_cons, erase_subst tps Us T,
      erase_substs tps Us Ts]
end

mutual
/-- `erase_subst` for the instantiation of `ctorTys` and `arrowAt`, inside every component. -/
theorem erase_tsubst_zip (tps : List Id) (Us : List Ty) : ∀ T : Ty,
    erase (Inox.Local.tsubst (fun x => (tps.zip Us).lookup x) T) =
      erase (Inox.Local.tsubst (fun x => (tps.zip (erase_all Us)).lookup x) T)
  | .TypeParameter a => by
    simp only [Inox.Local.tsubst]
    rw [lookup_zip_erase]
    cases (tps.zip Us).lookup a <;> simp [erase_erase]
  | .TupleType ts => by
    simp only [Inox.Local.tsubst]
    simp only [erase, erase_tsubsts_zip tps Us ts]
  | .SetType u => by
    simp only [Inox.Local.tsubst]; simp only [erase, erase_tsubst_zip tps Us u]
  | .BagType u => by
    simp only [Inox.Local.tsubst]; simp only [erase, erase_tsubst_zip tps Us u]
  | .MapType u w => by
    simp only [Inox.Local.tsubst]
    simp only [erase, erase_tsubst_zip tps Us u, erase_tsubst_zip tps Us w]
  | .FunctionType ts u => by
    simp only [Inox.Local.tsubst]
    simp only [erase, erase_tsubsts_zip tps Us ts, erase_tsubst_zip tps Us u]
  | .ADTType s ts => by
    simp only [Inox.Local.tsubst]
    simp only [erase, erase_tsubsts_zip tps Us ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .PiType _ _ | .SigmaType _ _
  | .RefinementType _ _ _ => rfl
theorem erase_tsubsts_zip (tps : List Id) (Us : List Ty) : ∀ Ts : List Ty,
    erase_all (Inox.Local.tsubsts (fun x => (tps.zip Us).lookup x) Ts) =
      erase_all (Inox.Local.tsubsts (fun x => (tps.zip (erase_all Us)).lookup x) Ts)
  | [] => rfl
  | T :: Ts => by
    simp only [Inox.Local.tsubsts, erase_all_cons, erase_tsubst_zip tps Us T,
      erase_tsubsts_zip tps Us Ts]
end

theorem plainFieldE_subst {S : List Id} {A : Id → List Ty} (tps : List Id) (Us : List Ty) :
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
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .RefinementType _ _ _ => Iff.rfl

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

theorem fieldKinds_subst_erase (tps : List Id) (Ts : List Ty) : ∀ fs : List Param,
    (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map fieldKindOf =
      (Inox.Simplified.substParams (tps.zip Ts) fs).map fieldKindOf
  | [] => rfl
  | .Param f T :: fs => by
    simp only [Inox.Simplified.substParams, List.map_cons, fieldKindOf,
      fieldKindOfTy_subst_erase, fieldKinds_subst_erase tps Ts fs]

mutual
/-- A value of a field type of the sorts `S`, which `plainSort` holds of at the type arguments
`A`, is of the kind of the field, where the constructors of those sorts are of their fields'
kinds in `K`, whatever the refinements of the type arguments of the type. -/
theorem has_data_of_ofTy {K : Id → Option (Id × List Ty × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {S : List Id} {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA ss A s fs).map fieldKindOf)) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → PlainFieldE S A T →
      Has K Cd (fieldKindOfTy T) v
  | _, _, .int _, _ => .int _
  | _, _, .bool _, _ => .bool _
  | _, _, .real _, h => h.elim
  | _, _, .bv _, h => h.elim
  | _, _, .char _, h => h.elim
  | _, _, .unit, h => h.elim
  | _, _, .tparam _ _, h => h.elim
  | _, _, .refine hv, h => by
    rw [fieldKindOfTy]; exact has_data_of_ofTy hS hK hv h
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, h => by
    obtain ⟨h, htp⟩ := h
    have hA : ∀ s ∈ S, erase_all (A s) = A s := fun s hs =>
      (plainSort_spec (List.all_eq_true.mp hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
    obtain ⟨tparams', inv', eq', hls, -, -, hcs⟩ := plainSort_spec (List.all_eq_true.mp hS s h)
    rw [hs] at hls
    cases hls
    rw [htp] at he
    subst he
    have hf := hcs _ _ _ (lookup_ctor_mem hc).1 rfl
    rw [fieldKindOfTy]
    have hk := hK c s fs hc h
    rw [instFieldsA_of hs, show (Inox.Simplified.substParams (tparams.zip (A s)) fs).map
      fieldKindOf = (Inox.Simplified.substParams (tparams.zip tps) fs).map fieldKindOf by
        rw [← htp, fieldKinds_subst_erase]] at hk
    refine .data hk (has_data_of_ofTys hS hK hvs fun f T hm => ?_)
    obtain ⟨T0, hm0, rfl⟩ := mem_substParams hm
    have := List.all_eq_true.mp hf _ (substParams_mem (σ := tparams.zip (A s)) hm0)
    rw [plainFieldE_subst, htp]
    exact plainFieldE_of hA this
/-- `has_data_of_ofTy` of each field. -/
theorem has_data_of_ofTys {K : Id → Option (Id × List Ty × List LK)} {cs : List Constructor}
    {ss : List ADTSort} {S : List Id} {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA ss A s fs).map fieldKindOf)) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (∀ f T, Param.Param f T ∈ fs → PlainFieldE S A T) →
      Has K Cd (.tuple (fs.map fieldKindOf)) (.TupleV vs)
  | _, _, .nil, _ => .tupleNil
  | _, _, @OfTys.cons _ _ f T _ _ _ hv hr, h =>
    .tupleCons (has_data_of_ofTy hS hK hv (h f T (by simp)))
      (has_data_of_ofTys hS hK hr fun g U hm => h g U (by simp [hm]))
end

/-- A value of a primitive type is lowered to its unsigned view. -/
theorem lowerV_prim {K : Id → Option Id} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : isPrimTy T = true) {v : Value} (h : OfTy cs ss T v) : lowerV cd K v = unsignedOf v := by
  cases h <;> simp [isPrimTy] at hT <;> rfl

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
variable {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id} {D : List Data}
  {M : List (Ty × Id)}

mutual
/-- A value of a type of the input that is lowered to a type of Logos is related to each of its
lowerings (`LowOf`), which are of that type. -/
theorem lower_tyL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) :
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
  | _, _, T', _, .bv _, h, _ => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', _, .char _, h, _ => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', _, .unit, h, _ => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', _, .refine hv, h, hw => lower_tyL hM hC hv (by rw [fieldTyOk] at h; exact h) hw
  | _, _, T', _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs vtps he, h, hw => by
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
        obtain ⟨hn, hfs⟩ := hk
        cases hw with
        | adt hws =>
          obtain ⟨hr, hv⟩ := lower_tysL hM hC hvs hfs hws
          simp only [hK, Option.getD_some]
          exact ⟨.adt hK hr, by simp only [HasV, true_and]; exact ⟨d, i, fs', hf, hn, hv⟩⟩
        | other _ _ ha => exact absurd rfl (ha _ _ _)
      · cases hk
    · cases hk
/-- `lower_tyL` of each field. -/
theorem lower_tysL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) :
    ∀ {fs : List Param} {vs : List Value}
    {fs' : List (Id × Ty)} {ws : List Value}, OfTys cs ss fs vs → fieldsMatch M fs fs' = true →
    LowOfs cd K vs ws → VRs K C vs ws ∧ HasVs D ws (fs'.map Prod.snd)
  | _, _, [], _, .nil, _, .nil => ⟨.nil, by simp [HasVs]⟩
  | _, _, _ :: _, _, .nil, h, _ => by simp [fieldsMatch] at h
  | _, _, [], _, .cons _ _, h, _ => by simp [fieldsMatch] at h
  | _, _, (_, T') :: _, _, @OfTys.cons _ _ _ T _ _ _ hv hr, h, .cons hw hws => by
    simp only [fieldsMatch, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h3, h4⟩ := lower_tysL hM hC hr h.2 hws
    rcases h.1 with h1 | h1
    · obtain ⟨h1, h2⟩ := lower_tyL hM hC hv h1 hw
      exact ⟨.cons h1 h3, by simp only [List.map_cons, HasVs]; exact ⟨h2, h4⟩⟩
    · obtain ⟨h1a, h1b⟩ := h1
      cases T <;> simp [isArrow] at h1a
      all_goals
        cases T' <;> simp at h1b
        cases hv
        all_goals
          cases hw with
          | clo U =>
            refine ⟨.cons (.code (hC U _).choose_spec.1 (hC U _).choose_spec.2) h3, ?_⟩
            simp only [List.map_cons, HasVs]
            exact ⟨trivial, h4⟩
          | other hc => exact absurd rfl (hc _ _ _)
end

theorem lower_ty (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : fieldTyOk M T T' = true) :
    VR K C v (lowerV cd K v) ∧ HasV D (lowerV cd K v) T' :=
  lower_tyL (cd := fun _ => cd) hM (fun _ v => hC v) hv h (lowerV_low _ K .UnitType v)

theorem lower_tys (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) {fs : List Param} {vs : List Value}
    {fs' : List (Id × Ty)} (hv : OfTys cs ss fs vs) (h : fieldsMatch M fs fs' = true) :
    VRs K C vs (lowerVs cd K vs) ∧ HasVs D (lowerVs cd K vs) (fs'.map Prod.snd) :=
  lower_tysL (cd := fun _ => cd) hM (fun _ v => hC v) hv h (lowerVs_low _ K .UnitType vs)

theorem hasVs_fragTys : ∀ {vs : List Value} {Ts : List Ty}, HasVs D vs Ts → FragTys D Ts
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hasV_fragTy h.1, hasVs_fragTys h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

mutual
/-- A value of a type of tuples of the input that is lowered to a type of tuples of Logos is
related to each of its lowerings, which are of that type. -/
theorem lower_tupL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) :
    ∀ {T : Ty} {v : Value} {T' : Ty} {w : Value},
    OfTy cs ss T v → tupTyOk D M T T' = true → LowOf cd K v w → VR K C v w ∧ HasV D w T'
  | _, _, _, _, @OfTy.tuple _ _ Ts vs h, hT, hw => by
    obtain ⟨Ts0, Ts', he, rfl, hts, hf⟩ := tupTyOk_tup hT
    cases he
    rw [← map_paramTy Ts] at hts
    cases hw with
    | tuple hws =>
      obtain ⟨hr, hv⟩ := lower_tupsL hM hC h hts hws
      refine ⟨.tuple hr, ?_⟩
      simp only [HasV, FragTy]
      exact ⟨⟨hasVs_fragTys hv, hf⟩, hv⟩
    | other _ ht => exact absurd rfl (ht _)
  | _, _, _, _, .int .., hT, _ | _, _, _, _, .bool .., hT, _ | _, _, _, _, .real .., hT, _
  | _, _, _, _, .bv .., hT, _ | _, _, _, _, .tparam .., hT, _ | _, _, _, _, .refine .., hT, _
  | _, _, _, _, .fn .., hT, _ | _, _, _, _, .set .., hT, _ | _, _, _, _, .map .., hT, _
  | _, _, _, _, .adt .., hT, _ | _, _, _, _, .char .., hT, _ | _, _, _, _, .unit, hT, _ => by
    simp [tupTyOk] at hT
/-- `lower_tupL` of each component. -/
theorem lower_tupsL {cd : Ty → Value → Int} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty} {ws : List Value}, OfTys cs ss fs vs →
      tupTysOk D M (fs.map paramTy) Ts' = true → LowOfs cd K vs ws →
      VRs K C vs ws ∧ HasVs D ws Ts'
  | _, _, [], _, .nil, _, .nil => ⟨.nil, by simp [HasVs]⟩
  | _, _, _ :: _, _, .nil, h, _ => by simp [tupTysOk] at h
  | _, _, [], _, .cons _ _, h, _ => by simp [tupTysOk] at h
  | _, _, _ :: _, _, .cons hv hr, h, .cons hw hws => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h3, h4⟩ := lower_tupsL hM hC hr h.2 hws
    rcases h.1 with h1 | h1
    · obtain ⟨h1, h2⟩ := lower_tyL hM hC hv h1 hw
      exact ⟨.cons h1 h3, by simp only [HasVs]; exact ⟨h2, h4⟩⟩
    · obtain ⟨h1, h2⟩ := lower_tupL hM hC hv h1 hw
      exact ⟨.cons h1 h3, by simp only [HasVs]; exact ⟨h2, h4⟩⟩
end

theorem lower_tup (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : tupTyOk D M T T' = true) :
    VR K C v (lowerV cd K v) ∧ HasV D (lowerV cd K v) T' :=
  lower_tupL (cd := fun _ => cd) hM (fun _ v => hC v) hv h (lowerV_low _ K .UnitType v)

theorem lower_tups (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) {fs : List Param} {vs : List Value} {Ts' : List Ty}
    (hv : OfTys cs ss fs vs) (h : tupTysOk D M (fs.map paramTy) Ts' = true) :
    VRs K C vs (lowerVs cd K vs) ∧ HasVs D (lowerVs cd K vs) Ts' :=
  lower_tupsL (cd := fun _ => cd) hM (fun _ v => hC v) hv h (lowerVs_low _ K .UnitType vs)

/-- A character, the value of the unit type, a floating-point number or a rounding mode of the
input, of a type that `convEq` lowers, is lowered to a value of that type. -/
theorem conv_hasV {C : Codes} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : convEq D M T T' = true) : HasV D (lowerV cd K v) T' := by
  cases hv <;> simp only [convEq, Bool.false_eq_true] at h
  · next c hc =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [lowerV, HasV]
    exact ⟨trivial, trivial, by decide, hc.1, by simpa using hc.2⟩
  · have := (lower_tup (K := K) hM hC (.tuple (Ts := []) .nil) h).2
    simpa [lowerV, lowerVs] using this
  · next e s x hx =>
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
