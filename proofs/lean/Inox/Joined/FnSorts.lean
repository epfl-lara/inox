/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Codes
public import Inox.Joined.LinkCodes
public import Inox.Joined.OfTyAll
public import Inox.Joined.ChainLower
public import Inox.Joined.TypedEval
public import Inox.Joined.Up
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
# Values of datatypes that hold function values

The values of the instances of `Link.fnSorts` are of the kinds of their sorts, and lowered to values
that respect the codes of the link: their fields are of the sorts of `Link.dataSorts`, function
values, or values of instances of `Link.fnSorts` in turn, as those of a list of function values.

`has_fnSorts` shows this of any predicate of the types and the values that gives each value the shape
of its type, the function values of its fields as the link asks them, and itself of the fields that are
of such instances (`FnStep`). Inox's typing is one (`fnStep_typed`), at types that mention no variable
(`ClosedAt`), and so is what holds of the results of function values (`fnStep_val`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Logos
open Inox.Bridge (resolve_empty resolve_all_empty)
open Inox.Simplified (OfTy OfTys substParams lookup_ctor_mem)
open Inox.TypeSubst (dsubst dsubsts noS bindS ERc erc_nil erc_bind_types lookup_bind_types
  bindS_bind_types_lookup dsubst_noS has_type_dsubst params_dsubst adt_fields)

/-- The constructors of the instances of `dataSorts` that `κ` all matches are of the kinds of their
fields at the type arguments of the instance. -/
theorem dataSorts_hK {R : InputRead} {L : Link}
    (hS : ∀ i ∈ L.dataSorts R, plainSort R.ctors R.sorts (L.dataSorts R) (L.ins R) i = true)
    (hκ : ∀ i ∈ L.dataSorts R, ∀ x ∈ R.ctors, (match x with
      | .Constructor c s0 _ => s0 != L.srt i || (L.κ.lookup (c, i)).isSome) = true) :
    ∀ c i fs, lookup_ctor R.ctors c = .Ok (.Constructor c ((L.ins R).sort i) fs) →
      i ∈ L.dataSorts R → (L.sig R).kinds c ((L.ins R).targs i) =
        some (i, (instFieldsA R.sorts (L.ins R) i fs).map (fieldKindOf (L.ins R).name)) := by
  intro c i fs hc hi
  have h := hκ i hi _ (lookup_ctor_mem hc).1
  have hnm : L.nm (L.srt i) (L.instTargs R i) = i :=
    (plainSort_spec (hS i hi)).choose_spec.choose_spec.choose_spec.2.2.2.2
  obtain ⟨_, _, _, hls, _, _, hcs, -⟩ := plainSort_spec (hS i hi)
  refine sig_kinds hc (by simpa [Link.ins] using h) hnm (plainSort_rich (hS i hi))
    (plain_noFn (hS i hi) hc) fun p hp => ?_
  rw [instFieldsA_of hls] at hp
  have := List.all_eq_true.mp (hcs _ _ _ (lookup_ctor_mem hc).1 rfl) p hp
  exact notRich_plain (List.all_eq_true.mpr hS) (by cases p; exact this)

/-- A function value is lowered to its code at a type of its type's erasure. -/
theorem lowerT_fn {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} (ps : List Param) (b : Expr) (e : Env) : ∀ {T : Ty},
    isFnTy T = true → ∃ T', erase T' = erase T ∧
      lowerT cs ss cd K T (.ClosureV ps b e) = .IntV (cd T' (.ClosureV ps b e))
  | .RefinementType _ B _, h => by
    rw [erase_refinement]
    simp only [lowerT]
    exact lowerT_fn ps b e (T := B) h
  | .FunctionType Ts U, _ => ⟨.FunctionType Ts U, rfl, by simp only [lowerT]⟩
  | .PiType qs U, _ => ⟨.PiType qs U, rfl, by simp only [lowerT, lowerV]⟩

/-- The type at which a field of function values is lowered, and the type of the function values
of the field at the instance, have one erasure. -/
theorem erase_fnField {tparams : List Id} {Us : List Ty} {T0 : Ty} :
    erase (esubst (fun x => (tparams.zip Us).lookup x) T0) =
      erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) := by
  rw [erase_fnFieldTy, arrowAt]
  exact erase_esubst_zip tparams Us T0

/-- The kind of a field of a type of `plainField S A` is of a value without function values. -/
theorem noCloK_plainField {S : List Id} {A : Insts}
    (hA : ∀ s ∈ S, erase_all (A.targs s) = A.targs s) :
    ∀ {T : Ty}, plainField S A T = true → NoCloK (· ∈ S) (fieldKindOfTy A.name T)
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .ADTType s _, h => .data (plainFieldE_of hA h).1
  | .RefinementType _ T _, h => by
    simp only [plainField] at h; simpa only [fieldKindOfTy] using noCloK_plainField hA h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [plainField] at h

/-- The fields of the constructors of the sorts of `dataSorts` are of kinds without function
values. -/
theorem dataSorts_kinds_noClo {L : Link} {R : InputRead}
    (hS : ∀ x ∈ L.dataSorts R, plainSort R.ctors R.sorts (L.dataSorts R) (L.ins R) x = true) :
    ∀ c s0 tps ks, (L.sig R).kinds c tps = some (s0, ks) → s0 ∈ L.dataSorts R →
      ∀ k ∈ ks, NoCloK (· ∈ L.dataSorts R) k := by
  intro c s0 tps ks hk hs0 k hk'
  obtain ⟨fs, hc, hnm, rfl, rfl⟩ := link_kinds_inv hk
  obtain ⟨hmem, _⟩ := lookup_ctor_mem hc
  obtain ⟨tparams, inv, eq, hls, -, -, hcs, -⟩ := plainSort_spec (hS _ hs0)
  rw [instFields_eq, instFieldsA_of hls] at hk'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk'
  obtain ⟨f, T⟩ := p
  have hpf := List.all_eq_true.mp (hcs _ _ _ hmem rfl) _ hp
  rw [fieldKind_nfn L R (plainSort_rich (hS _ hs0)) (notRich_plain (List.all_eq_true.mpr hS) hpf)
    (nfn_of_plainField hpf)]
  exact noCloK_plainField (A := L.ins R) (fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1) hpf

/-- A value of the datatype `s` is a value of a constructor of `s`, of fields of the types of its
parameters, where the type parameters of the sort are bound to the type arguments. -/
theorem has_type_adt_lk {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {E : Env} {v : Value} {s : Id}
    {tps : List Ty} (h : O.has_type (.Program fns cs ss is eqs ft) E v (.ADTType s tps) = true) :
    ∃ c vtps vs fs s3 tparams inv eq, v = .ADTV c vtps vs ∧
      vtps = erase_all (O.resolve_all (env_types E) tps) ∧
      lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eq) ∧
      O.params_have_types (.Program fns cs ss is eqs ft)
        (.Env (bind_types tparams tps (env_types E)) []) vs fs = true := by
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ADTV c vtps vs =>
    simp only at h
    split at h
    · next c' s2 fs hc =>
      split at h
      · next s' tparams inv eq hs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hs2, hvt⟩, hp, -⟩ := h
        subst hs2
        obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hc
        cases hk
        exact ⟨c, vtps, vs, fs, s', tparams, inv, eq, rfl, hvt, hc, hs, hp⟩
      · simp at h
    · simp at h
  | _ => simp at h

section HasData
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
  {S : List Id} {A : Insts} {K : Id → List Ty → Option (Id × List LK)}
  {Cd : Vals}

/-- The induction hypothesis of `has_data_of_has_type`. -/
def HdIH (O : Oracle) (Pin : Program) (S : List Id) (A : Insts)
    (K : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → PlainFieldE S A (O.resolve (env_types E) T) →
    Has K Cd (fieldKindOfTy A.name (O.resolve (env_types E) T)) v

theorem hd_fields (hO : O.Sound) {Pin : Program} (hTW : O.TypingWF Pin) {n : Nat} (ih : HdIH O Pin S A K Cd n)
    {tps : List Id} {args : List Ty} {tenv : List TypeBinding} :
    ∀ (fs : List Param) (vs : List Value) (E : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      (∀ f T, Param.Param f T ∈ fs →
        PlainFieldE S A (Inox.Simplified.substTy (tps.zip (erase_all (O.resolve_all tenv args))) T)) →
      O.params_have_types Pin E vs fs = true →
      Has K Cd (.tuple ((substParams (tps.zip (erase_all (O.resolve_all tenv args))) fs).map
        (fieldKindOf A.name))) (.TupleV vs)
  | [], [], _, _, _, _, _ => by simpa [substParams] using Has.tupleNil
  | [], _ :: _, _, _, _, _, h => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, [], _, _, _, _, h => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, v :: vs, E, henv, hsz, hfs, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    have hrest := hd_fields hO hTW ih fs vs (env_bind E f v)
      (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun w hw => hsz w (by simp [hw])) (fun g U hm => hfs g U (by simp [hm])) hvs
    have hp := hfs f T (by simp)
    have hres : O.resolve (env_types E) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T := by
      rw [henv]; exact resolve_inst hO tps args tenv T
    have hP : PlainFieldE S A (O.resolve (env_types E) T) := by
      rw [hres, plainFieldE_subst]; exact hp
    have h1 := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T E (by omega) hv hP
    rw [hres, ← fieldKindOfTy_subst_erase] at h1
    simp only [substParams, List.map_cons, fieldKindOf]
    exact .tupleCons h1 hrest

/-- A value of a field type of the sorts `S`, at their type arguments `A`, is of the kind of the
field, from its typing, where the constructors of those sorts are of their fields' kinds in
`K`. -/
theorem has_data_of_has_type (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c (A.sort s) fs) → s ∈ S →
      K c (A.targs s) = some (s, (instFieldsA ss A s fs).map (fieldKindOf A.name)))
    (hCd : Cd.Typed O (.Program fns cs ss is eqm ft)) :
    ∀ n, HdIH O (.Program fns cs ss is eqm ft) S A K Cd n
  | 0, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, E, hm, h, hP => by
    rw [hO.resolve] at hP ⊢
    cases T with
    | IntegerType =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact .int _
    | BooleanType =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact .bool _
    | TypeParameter a =>
      simp only at hP ⊢
      split at hP
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_data_of_has_type hO hTW hS hK hCd (n + 1) v hsz m u (.Env uenv [])
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hP
      · exact hP.elim
    | RefinementType y U p =>
      simp only [PlainFieldE, fieldKindOfTy] at hP ⊢
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact has_data_of_has_type hO hTW hS hK hCd (n + 1) v hsz m U E
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hP
    | ADTType s args =>
      simp only [PlainFieldE, fieldKindOfTy] at hP ⊢
      obtain ⟨hsS, hso, hA⟩ := hP
      have h0 := h
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      generalize A.name s (erase_all (O.resolve_all (env_types E) args)) = i at hsS hso hA ⊢
      subst hso
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hlc
            cases hk
            have hc := hK c i fields hlc hsS
            obtain ⟨tparams', inv', eq', hls', -, -, hcs, -⟩ :=
              plainSort_spec (List.all_eq_true.mp hS i hsS)
            rw [hls] at hls'
            cases hls'
            rw [instFieldsA_of hls, ← hA] at hc
            have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
              have := List.sizeOf_lt_of_mem hw
              simp only [Value.ADTV.sizeOf_spec] at hsz
              omega
            refine .data hc (hd_fields hO hTW (has_data_of_has_type hO hTW hS hK hCd n)
              fields vs (.Env (bind_types tparams args (env_types E)) []) rfl hvs ?_ hpv)
              (hCd _ _ _ _ _ _ h0)
            intro f T hm
            have hf := hcs _ _ _ (lookup_ctor_mem hlc).1 rfl
            have := List.all_eq_true.mp hf _ (substParams_mem (σ := tparams.zip (A.targs i)) hm)
            rw [hA]
            exact plainFieldE_of (fun s hs =>
              (plainSort_spec (List.all_eq_true.mp hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1)
              this
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp [PlainFieldE] at hP
end HasData

/-! ## Erasures of the types of fields -/

/-- The type of a field at the erased type arguments and the type at the type arguments have one
erasure. -/
theorem erase_arrowAt_dsubst (tparams : List Id) (Us : List Ty) (T0 : Ty) :
    erase (arrowAt (tparams.zip (erase_all Us)) T0) =
      erase (dsubst (fun x => (tparams.zip Us).lookup x) T0) := by
  have h := erase_tsubst_dsubst (zip_erase_lookup tparams Us) T0
  rw [show (bindS noS (bind_types tparams Us [])) = fun x => (tparams.zip Us).lookup x from
    funext (bindS_bind_types_lookup tparams Us)] at h
  exact h

theorem lookup_zip_map_erase (tparams : List Id) (Us : List Ty) (x : Id) :
    ((tparams.zip (erase_all Us)).lookup x).map erase =
      ((tparams.zip Us).lookup x).map erase := by
  rw [zip_erase_lookup, bindS_bind_types_lookup]

/-- `erase_arrowAt_dsubst` for `substTy`. -/
theorem erase_substTy_dsubst (tparams : List Id) (Us : List Ty) (T0 : Ty) :
    erase (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) =
      erase (dsubst (fun x => (tparams.zip Us).lookup x) T0) := by
  rw [← erase_tsubst_substTy]
  refine erase_tsubst_dsubst (fun x => ?_) T0
  rw [lookup_eraseSub]
  have h := lookup_zip_map_erase tparams Us x
  rw [← h]
  generalize (tparams.zip (erase_all Us)).lookup x = o
  cases o <;> simp [erase_erase]

/-- A type whose erasure is a datatype is a datatype but for its refinements. -/
theorem baseTy_of_erase_adt {s : Id} {Us : List Ty} : ∀ {T : Ty}, erase T = .ADTType s Us →
    ∃ Us', baseTy T = .ADTType s Us' ∧ erase_all Us' = Us
  | .RefinementType _ B _, h => by
    rw [erase_refinement] at h
    exact baseTy_of_erase_adt (T := B) h
  | .ADTType _ Us', h => by
    simp only [erase, Ty.ADTType.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Us', rfl, rfl⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [erase] at h

theorem lowerT_baseTy {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} (v : Value) : ∀ T : Ty,
    lowerT cs ss cd K T v = lowerT cs ss cd K (baseTy T) v
  | .RefinementType _ B _ => by simp only [lowerT, baseTy]; exact lowerT_baseTy v B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType
  | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => rfl

/-! ## The values of the instances of `fnSorts` -/

/-- What `has_fnSorts` asks of the value `w` of a field of the type `T0` of the instance `i`, at the
type arguments `Us`: a value without function values is of the kind of the type of the field, for
`Cd` and whatever its function values are, a function value is one of the function of Logos that applies it, and a value of an instance is as `Q`
asks. -/
structure FnField (R : InputRead) (L : Link) (Cd : Vals) (Q : Ty → Value → Prop) (i : Id)
    (tparams : List Id) (Us : List Ty) (T0 : Ty) (w : Value) : Prop where
  plain : plainField (L.dataSorts R) (L.ins R)
      (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) = true →
    Has (L.sig R).kinds Cd (fieldKindOfTy (L.ins R).name
      (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0)) w ∧
    Has (L.sig R).kinds { code := fun _ _ => True } (fieldKindOfTy (L.ins R).name
      (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0)) w
  leaf : isFnTy (arrowAt (tparams.zip (erase_all Us)) T0) = true →
    fnFieldOk R (tparams.zip (erase_all Us)) T0 = true → ∀ g ∈ L.instGs R i,
    L.appTy R g = some (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) → Cd g w
  sub : closedIn 100 [] T0 = true →
    (R.total = true → R.looseArgs = false → erase (dsubst (fun x => (tparams.zip (erase_all Us)).lookup x) T0) =
      dsubst (fun x => (tparams.zip (erase_all Us)).lookup x) T0) →
    Q (dsubst (fun x => (tparams.zip Us).lookup x) T0) w

/-- The values of the types of instances of `F` that `Q` holds of are those of a constructor that `Cd`
has, whose fields are as `FnField` asks. -/
def FnStep (R : InputRead) (L : Link) (Cd : Vals) (F : List Id)
    (Q : Ty → Value → Prop) : Prop :=
  ∀ {i s : Id} {T : Ty} {Us : List Ty} {v : Value} {tparams : List Id} {inv eq : Option Id},
    i ∈ F → L.srt i = s → baseTy T = .ADTType s Us → Q T v →
    lookup_sort R.sorts s = .Ok (.Sort s tparams inv eq) → tparams.length = Us.length →
    ∃ c fs vs, v = .ADTV c (erase_all Us) vs ∧ Cd.data v ∧
      lookup_ctor R.ctors c = .Ok (.Constructor c s fs) ∧
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => FnField R L Cd Q i tparams Us T0 w) fs vs

/-- The fields of a value are of their kinds, and respect the codes of the link at every types of their
erasures. -/
theorem fnSorts_fields [ByResults] {cd : Ty → Value → Int} {R : InputRead} {L : Link} {Cd : Vals}
    {i : Id} {tparams : List Id} {Us Us' : List Ty} (hU : erase_all Us' = erase_all Us) :
    ∀ {fs : List Param} {vs : List Value},
      List.Forall₂ (fun p w => match p with
        | .Param f T0 => Has (L.sig R).kinds Cd (L.fieldKind R i
            (.Param f (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0))) w ∧
          ∀ (cd : Ty → Value → Int) (CT : DCodes), L.Takes R cd CT → ∀ T' : Ty,
            erase T' = erase (dsubst (fun x => (tparams.zip Us).lookup x) T0) →
            DF (L.sig R).cmap CT (L.fieldKind R i
              (.Param f (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0))) w
              (lowerT R.ctors R.sorts cd (L.sig R).ctors T' w)) fs vs →
      Has (L.sig R).kinds Cd (.tuple ((Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
        (L.fieldKind R i))) (.TupleV vs) ∧
      ∀ CT : DCodes, L.Takes R cd CT → DFs (L.sig R).cmap CT
        ((Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R i)) vs
        (lowerTs R.ctors R.sorts cd (L.sig R).ctors
          ((param_types fs).map (esubst fun x => (tparams.zip Us').lookup x)) vs)
  | [], [], _ => ⟨by simpa [Inox.Simplified.substParams] using Has.tupleNil, fun _ _ => by
      simp only [Inox.Simplified.substParams, param_types, List.map_nil, lowerTs]; exact .nil⟩
  | .Param f T0 :: fs, w :: vs, .cons h hs => by
    obtain ⟨h1, h2⟩ := fnSorts_fields hU hs
    simp only [Inox.Simplified.substParams, List.map_cons, param_types, lowerTs]
    refine ⟨.tupleCons h.1 h1, fun CT hCT => .cons (h.2 _ CT hCT _ ?_) (h2 CT hCT)⟩
    rw [erase_fnField, hU, erase_fnFieldTy, erase_arrowAt_dsubst]

theorem forall₂_both_mem {α β : Type _} {P : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ P xs ys → List.Forall₂ (fun x y => P x y ∧ x ∈ xs ∧ y ∈ ys) xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons ⟨h, by simp, by simp⟩
    ((forall₂_both_mem hs).imp fun _ _ h => ⟨h.1, by simp [h.2.1], by simp [h.2.2]⟩)

/-- The values of the instances `F`, whose sorts are of `fnSortOk`, that a predicate of `FnStep` holds
of are of the kinds of their sorts, and respect the codes of the link where they are lowered at types
of the erasure of theirs. The function `hdisp` of Logos that a field of function values is matched with
applies those of its type. -/
theorem has_fnSorts [ByResults] {R : InputRead} {L : Link} {Cd : Vals} {F : List Id}
    {Q : Ty → Value → Prop} (hD : L.dataSortsOk R (L.dataSorts R) = true)
    (hF : F.all (L.fnSortOk R (L.dataSorts R) F) = true)
    (hdisp : ∀ {i s f g : Id} {T0 T1 : Ty} {tparams : List Id} {inv eq : Option Id},
      lookup_sort R.sorts (L.srt i) = .Ok (.Sort s tparams inv eq) → isFnTy T1 = true →
      L.fieldKind R i (.Param f T1) = .code g →
      (match L.fieldFnTy R (L.fieldKey i f) with
        | some U => tyEq 100 U (fnFieldTy (L.instArrow R i T0))
        | none => false) = true →
      L.appTy R g = some (fnFieldTy (arrowAt (tparams.zip (L.instTargs R i)) T0)))
    (hQ : FnStep R L Cd F Q) :
    ∀ (n : Nat) {v : Value}, sizeOf v < n → ∀ {i s : Id} {T : Ty} {Us : List Ty}, i ∈ F →
      baseTy T = .ADTType s Us → L.instIs R i s Us = true → Q T v →
      Has (L.sig R).kinds Cd (.data i) v ∧
        ∀ (cd : Ty → Value → Int) (CT : DCodes), L.Takes R cd CT → ∀ T' : Ty, erase T' = erase T →
          DF (L.sig R).cmap CT (.data i) v
            (lowerT R.ctors R.sorts cd (L.sig R).ctors T' v)
  | 0, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, v, hn, i, s, T, Us, hi, hT, hin, hv => by
    have hD' := hD
    obtain ⟨hnm, rfl, htp⟩ := instIs_spec hin
    simp only [Link.dataSortsOk, Bool.and_eq_true, List.all_eq_true] at hD
    obtain ⟨hS, hκS⟩ := hD
    have hfn := List.all_eq_true.mp hF i hi
    simp only [Link.fnSortOk, Bool.and_eq_true, List.all_eq_true] at hfn
    obtain ⟨hsrt, hcs⟩ := hfn
    split at hsrt
    swap
    · cases hsrt
    rename_i s3 tparams inv eq hs
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsrt
    obtain ⟨⟨⟨⟨hri, rfl⟩, -⟩, hl⟩, -⟩ := hsrt
    rw [← htp, erase_all_length] at hl
    obtain ⟨c, fs, vs, rfl, hcd, hc, hfs⟩ := hQ hi rfl hT hv hs hl
    have hc' := hcs _ (lookup_ctor_mem hc).1
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc'
    obtain ⟨hκ, hfs'⟩ := hc'
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
    have hif : L.instFields R i fs =
        Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs := by
      rw [instFields_eq, instFieldsA_of (A := L.ins R) hs, htp]; rfl
    have hkc : (L.sig R).kinds c (erase_all Us) = some (i,
        (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R i)) := by
      rw [← hif]
      simp [Link.sig, Link.ctorKinds, hc', hc, hnm, ← htp, Inox.Lowered.tysEqB_refl]
    -- each field is of its kind, and respects the codes
    have key := (forall₂_both_mem hfs).imp (S := fun p w => match p with
        | .Param f T0 => Has (L.sig R).kinds Cd (L.fieldKind R i
            (.Param f (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0))) w ∧
          ∀ (cd : Ty → Value → Int) (CT : DCodes), L.Takes R cd CT → ∀ T' : Ty,
            erase T' = erase (dsubst (fun x => (tparams.zip Us).lookup x) T0) →
            DF (L.sig R).cmap CT (L.fieldKind R i
              (.Param f (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0))) w
              (lowerT R.ctors R.sorts cd (L.sig R).ctors T' w)) fun p w hw => by
      obtain ⟨f, T0⟩ := p
      obtain ⟨hw, hm, hmw⟩ := hw
      have hsz : sizeOf w < n := by
        have := List.sizeOf_lt_of_mem hmw
        simp only [Value.ADTV.sizeOf_spec] at hn
        omega
      dsimp only at hw ⊢
      have := hfs' _ hm
      simp only [Bool.or_eq_true, Bool.and_eq_true, Link.instSub, hs] at this
      rw [← htp] at this
      rcases this with ((hp | ⟨⟨⟨harr, hok⟩, hk⟩, hty⟩) | hsub) | hany
      rotate_right
      · -- a field of no kind of its own
        generalize L.fieldKind R i
          (.Param f (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0)) = k at hany ⊢
        cases k with
        | any => exact ⟨.any _, fun _ _ _ _ _ => .other (by simp) (by simp)⟩
        | _ => simp at hany
      · -- a field without function values
        have hS' := List.all_eq_true.mpr hS
        rw [fieldKind_nfn L R hri (notRich_plain hS' hp) (nfn_of_plainField hp), fieldKindOf]
        have hh := hw.plain hp
        exact ⟨hh.1, fun _ _ _ _ _ => .noClo (has_noClo (dataSorts_kinds_noClo hS) hh.2
          (noCloK_plainField (A := L.ins R) (fun s hs =>
            (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1) hp))⟩
      · -- a field of function values
        generalize hfk : L.fieldKind R i
          (.Param f (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0)) = k at hk ⊢
        cases k with
        | code g =>
          have hgT := hdisp hs (isFnTy_arrowAt _ T0 ▸ harr) hfk hty
          rw [← htp] at hgT
          have hg : g ∈ L.instGs R i := by
            simp only [Link.instGs, List.mem_flatMap]
            refine ⟨_, (lookup_ctor_mem hc).1, ?_⟩
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, hif]
            exact ⟨_, substParams_mem hm, by simp [hfk]⟩
          refine ⟨.code (hw.leaf harr hok g hg hgT), fun cd CT hCT T' hT' => .code fun ps b env j hv' hj => ?_⟩
          subst hv'
          have harr' : isFnTy T' = true := by
            rw [← isFnTy_erase_eq, hT', ← erase_arrowAt_dsubst, isFnTy_erase_eq]; exact harr
          obtain ⟨T2, he, hl⟩ := lowerT_fn (cs := R.ctors) (ss := R.sorts) (cd := cd)
            (K := (L.sig R).ctors) ps b env harr'
          rw [hl] at hj
          cases hj
          refine hCT _ _ _ ?_
          rw [he, hT', ← erase_arrowAt_dsubst]
          simp [Link.dTy, hgT, erase_fnFieldTy]
        | _ => simp at hk
      · -- a field of an instance
        cases hj : L.fnSub R i f T0 with
        | none => simp [hj] at hsub
        | some j =>
        simp only [hj, Option.any_some, List.contains_iff_mem] at hsub
        unfold Link.fnSub at hj
        simp only [Link.instSub, hs, ← htp] at hj
        split at hj
        swap
        · cases hj
        next j' s' Us' hk he =>
        split at hj <;> cases hj
        next hcond =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
        obtain ⟨⟨hin', hcl⟩, htot⟩ := hcond
        rw [hk]
        rw [erase_arrowAt_dsubst] at he
        obtain ⟨Us2, hb, hU2⟩ := baseTy_of_erase_adt he
        obtain ⟨h1, h2, h3⟩ := instIs_spec hin'
        have hUe : erase_all Us' = Us' := by rw [← hU2, erase_all_erase_all]
        rw [hUe, ← hU2] at h1 h3
        refine has_fnSorts hD' hF hdisp hQ n hsz hsub
          hb (by unfold Link.instIs; rw [h1, h2, ← h3]; simp [Inox.Lowered.tysEqB_refl]) (hw.sub hcl fun ht ha => ?_)
        rcases htot with (h | h) | h
        · rw [ht] at h; cases h
        · rw [ha] at h; cases h
        · exact Inox.Lowered.tyEq_eq _ _ _ h
    refine ⟨.data hkc (fnSorts_fields (cd := fun _ _ => 0) (Us' := Us) rfl key).1 hcd, fun cd CT hCT T' hT' => ?_⟩
    rw [erase_baseTy T, hT, erase_adt] at hT'
    obtain ⟨Us2, hb, hU2⟩ := baseTy_of_erase_adt hT'
    have hct : ctorTys R.ctors R.sorts (L.srt i) Us2 c =
        some ((param_types fs).map (esubst fun x => (tparams.zip Us2).lookup x)) := by
      have hl2 : tparams.length = Us2.length := by
        rw [hl, ← erase_all_length Us, ← hU2, erase_all_length]
      simp [ctorTys, hc, hs, hl2]
    rw [lowerT_baseTy, hb]
    simp only [lowerT, hct]
    exact .data (ks := (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
      (L.fieldKind R i)) hkc ((fnSorts_fields hU2 key).2 CT hCT)

/-! ## Types that mention no variable -/

/-- The environments of type parameters that Inox types the fields of the values of datatypes in, with
their substitutions: each binds the type parameters of a sort to types that mention no variable. -/
inductive ClosedTys : (Id → Option Ty) → List TypeBinding → Prop
  | nil : ClosedTys noS []
  | bind {σ : Id → Option Ty} {tenv : List TypeBinding} (h : ClosedTys σ tenv) (ids : List Id)
      (Us : List Ty) (hU : ∀ U ∈ Us, ∃ n, closedIn n [] U = true) :
      ClosedTys (bindS σ (bind_types ids Us tenv)) (bind_types ids Us tenv)

/-- The type `T` is one that mentions no variable, at the types of an environment of such types. -/
def ClosedAt (T : Ty) : Prop :=
  ∃ σ tenv U n, ClosedTys σ tenv ∧ closedIn n [] U = true ∧ dsubst σ U = T

theorem closedAt_of {n : Nat} {T : Ty} (h : closedIn n [] T = true) : ClosedAt T :=
  ⟨_, _, T, n, .nil, h, dsubst_noS T⟩

/-- `pair_closed` in any environment of type parameters. -/
theorem pair_closed_tys {n : Nat} {T : Ty} (h : closedIn n [] T = true) (tenv : List TypeBinding) :
    pair_type tenv tenv [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ :=
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tenv) Inox.Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Inox.Equivalent.fr_all (tys1 := tenv) (tys2 := tenv) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd (fv_closedIn n [] T h hf.2.2.1) (by simp)

theorem ClosedTys.erc {σ : Id → Option Ty} {tenv : List TypeBinding} (h : ClosedTys σ tenv) :
    ERc σ tenv := by
  induction h with
  | nil => exact erc_nil
  | bind _ ids Us hU ih =>
    exact erc_bind_types ih ids Us fun U hm => pair_closed_tys (hU U hm).choose_spec _

theorem bindS_zip (σ : Id → Option Ty) (tenv : List TypeBinding) : ∀ (ids : List Id) (Us : List Ty) (x : Id),
    bindS σ (bind_types ids Us tenv) x = (ids.zip (dsubsts σ Us)).lookup x
  | [], _, x => by simp [bindS, bind_types, lookup_type]
  | _ :: _, [], x => by simp [bindS, bind_types, lookup_type, dsubsts]
  | y :: ids, U :: Us, x => by
    have ih := bindS_zip σ tenv ids Us x
    simp only [bindS] at ih ⊢
    simp only [bind_types, lookup_type, dsubsts, List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [dite_eq_right hxy, ← ih]
      have : (x == y) = false := by simpa using hxy
      rw [this]

/-- The type arguments of a datatype of `ClosedAt` are those of types that mention no variable. -/
theorem closedTys_args {σ : Id → Option Ty} {tenv : List TypeBinding} (h : ClosedTys σ tenv) {s : Id}
    {Us : List Ty} : ∀ (U : Ty) (n : Nat), closedIn n [] U = true →
      baseTy (dsubst σ U) = .ADTType s Us → ∃ σ' tenv' Us', ClosedTys σ' tenv' ∧
        (∀ U ∈ Us', ∃ n, closedIn n [] U = true) ∧ dsubsts σ' Us' = Us := by
  induction h with
  | nil =>
    intro U
    induction U using baseTy.induct with
    | case1 y B p ih =>
      intro n hc hb
      cases n with
      | zero => simp [closedIn] at hc
      | succ n =>
      simp only [closedIn, Bool.and_eq_true] at hc
      exact ih n hc.2 (by simpa only [dsubst, baseTy] using hb)
    | case2 U hU =>
      intro n hc hb
      cases U <;> simp only [dsubst, baseTy, noS, reduceCtorEq, Ty.ADTType.injEq] at hb
      · obtain ⟨rfl, rfl⟩ := hb
        cases n with
        | zero => simp [closedIn] at hc
        | succ n =>
        simp only [closedIn, List.all_eq_true] at hc
        exact ⟨_, _, _, .nil, fun U hm => ⟨n, hc U hm⟩, rfl⟩
      · exact absurd rfl (hU _ _ _)
  | @bind σ0 tenv0 h0 ids Vs hV ihE =>
    intro U
    induction U using baseTy.induct with
    | case1 y B p ih =>
      intro n hc hb
      cases n with
      | zero => simp [closedIn] at hc
      | succ n =>
      simp only [closedIn, Bool.and_eq_true] at hc
      exact ih n hc.2 (by simpa only [dsubst, baseTy] using hb)
    | case2 U hU =>
      intro n hc hb
      by_cases hx : ∃ x, U = .TypeParameter x
      · obtain ⟨x, rfl⟩ := hx
        simp only [dsubst, bindS] at hb
        cases hl : lookup_type (bind_types ids Vs tenv0) x with
        | none => simp [hl, baseTy] at hb
        | some b =>
          obtain ⟨a, t, uenv⟩ := b
          obtain ⟨-, ht⟩ := lookup_bind_types ids Vs hl
          simp only [hl] at hb
          obtain ⟨m, hm⟩ := hV t ht
          exact ihE t m hm hb
      cases U <;> simp only [dsubst, baseTy, reduceCtorEq, Ty.ADTType.injEq] at hb
      · exact absurd ⟨_, rfl⟩ hx
      · obtain ⟨rfl, rfl⟩ := hb
        cases n with
        | zero => simp [closedIn] at hc
        | succ n =>
        simp only [closedIn, List.all_eq_true] at hc
        exact ⟨_, _, _, h0.bind ids Vs hV, fun U hm => ⟨n, hc U hm⟩, rfl⟩
      · exact absurd rfl (hU _ _ _)

/-- What `FieldFns` says of a value of a datatype. -/
theorem fieldFns_adt {O : Oracle} {R : InputRead} {s : Id} {Us : List Ty} {v : Value}
    (h : FieldFns O R (.ADTType s Us) v) : (∀ U ∈ Us, closedIn 99 [] U = true) ∧
      ∃ E, O.has_type R.program (.Env [] E) v (.ADTType s Us) = true := by
  cases v <;> exact h

/-! ## The two predicates -/

/-- Inox types the value `v` at the type `T`, which mentions no variable, and has no refinements under
total functions, unless the function values of the fields of datatypes needn't terminate
(`InputRead.looseArgs`). -/
def TypedAt (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  ClosedAt T ∧ (R.total = true → R.looseArgs = false → erase T = T) ∧
    ∃ w, O.has_type R.program (.Env [] w) v T = true

/-- The values that Inox types, at types that mention no variable, are such as `FnStep` asks. -/
theorem fnStep_typed {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} {Cd : Vals} {F : List Id} (hD : L.dataSortsOk R (L.dataSorts R) = true)
    (hdat : Cd.Typed O R.program)
    (hCd : ∀ g T w, L.appTy R g = some T → FunPlain O R T w →
      (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true) → Cd g w) :
    FnStep R L Cd F (TypedAt O R) := by
  intro i s T Us v tparams inv eq hi hsi hT ⟨⟨σ, tenv, U, n, hσ, hU, hUT⟩, htot, w, hw⟩ hs hl
  subst hUT
  simp only [Link.dataSortsOk, Bool.and_eq_true, List.all_eq_true] at hD
  obtain ⟨hS, hκS⟩ := hD
  obtain ⟨σ', tenv', Us', hσ', hU', rfl⟩ := closedTys_args hσ U n hU hT
  have hw := has_type_base hO hTW _ hw
  rw [hT] at hw
  have hUs : R.total = true → R.looseArgs = false →
      erase_all (dsubsts σ' Us') = dsubsts σ' Us' := fun h ha => by
    have h1 := htot h ha
    have h3 := erase_baseTy (dsubst σ U)
    rw [h1, hT, erase_adt] at h3
    rw [h3] at hT
    simpa [baseTy] using hT
  have hTW' : O.TypingWF (.Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := hTW
  obtain ⟨c, vtps, vs, fs, s3, tparams', inv', eq', rfl, hvt, hc, hs', -⟩ := has_type_adt_lk hO hTW' hw
  rw [hs] at hs'
  cases hs'
  simp only [env_types, resolve_all_empty hO] at hvt
  subst hvt
  refine ⟨c, fs, vs, rfl, hdat _ _ _ _ _ _ hw, hc, ?_⟩
  have hw' : O.answer (.has_type R.program (.Env tenv' w) (.ADTV c (erase_all (dsubsts σ' Us')) vs)
      (.ADTType s Us')) = true := by
    rw [has_type_dsubst hTW hσ'.erc]; exact hw
  have hE := hσ'.bind tparams Us' hU'
  have hf := params_dsubst hTW hE.erc fs vs [] (adt_fields hTW rfl hc hs hw')
  refine hf.imp fun p w hp => ?_
  obtain ⟨f, T0⟩ := p
  obtain ⟨w', hp⟩ := hp
  rw [show (bindS σ' (bind_types tparams Us' tenv')) =
    fun x => (tparams.zip (dsubsts σ' Us')).lookup x from funext (bindS_zip σ' tenv' tparams Us')] at hp hE
  generalize dsubsts σ' Us' = Us at hp hUs hE
  refine ⟨fun hpl => ?_, fun harr hok g hg hgT => ?_, fun hcl htt => ?_⟩
  · have hA : ∀ s ∈ L.dataSorts R, erase_all ((L.ins R).targs s) = (L.ins R).targs s := fun s hs =>
      (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
    have hP : PlainFieldE (L.dataSorts R) (L.ins R) (O.resolve (env_types (.Env [] w'))
        (dsubst (fun x => (tparams.zip Us).lookup x) T0)) := by
      simp only [env_types, resolve_empty hO]
      rw [← plainFieldE_erase, ← erase_substTy_dsubst, plainFieldE_erase]
      exact plainFieldE_of (A := L.ins R) hA hpl
    have key : ∀ Cd : Vals, Cd.Typed O R.program → Has (L.sig R).kinds Cd (fieldKindOfTy
        (L.ins R).name (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0)) w := fun Cd hCd => by
      have h1 := has_data_of_has_type (Cd := Cd) hO hTW' (List.all_eq_true.mpr hS)
        (dataSorts_hK hS hκS) hCd (sizeOf w + 1) w (by omega) _ _ _ (Nat.lt_succ_self _) hp hP
      simp only [env_types, resolve_empty hO] at h1
      rwa [← fieldKindOfTy_erase, ← erase_substTy_dsubst, fieldKindOfTy_erase] at h1
    exact ⟨key Cd hdat, key _ fun _ _ _ _ _ _ _ => trivial⟩
  · have h := fieldFn_of_has_type hO hTW harr hok hUs (by
      rw [show (bindS noS (bind_types tparams Us [])) = fun x => (tparams.zip Us).lookup x from
        funext (bindS_bind_types_lookup tparams Us)]
      exact hp)
    exact hCd g _ w hgT h.1 h.2
  · exact ⟨⟨_, _, T0, 100, hE, hcl, rfl⟩, fun ht ha => by have := htt ht ha; rwa [hUs ht ha] at this, w', hp⟩

/-- `v` is a value of the type `T`, up to its refinements, that the classes speak of. -/
def ValAt [ByResults] (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  CVal O R.program (erase T) v ∧ ∃ T', erase T' = erase T ∧ OfTy R.ctors R.sorts T' v

/-- The values of `ValAt` are such as `FnStep` asks. -/
theorem fnStep_val [ByResults] {O : Oracle} {R : InputRead} {L : Link} {Cd : Vals} {F : List Id}
    (hD : L.dataSortsOk R (L.dataSorts R) = true)
    (hCd : ∀ i ∈ F, ∀ g ∈ L.instGs R i, ∀ σ T0 w, fnFieldOk R σ T0 = true →
      L.appTy R g = some (fnFieldTy (arrowAt σ T0)) →
      CVal O R.program (erase (fnFieldTy (arrowAt σ T0))) w → Cd g w)
    (hdat : HasData R.ctors R.sorts Cd) :
    FnStep R L Cd F (ValAt O R) := by
  intro i s T Us v tparams inv eq hi hsi hT ⟨hv, T', hT', ho⟩ hs hl
  simp only [Link.dataSortsOk, Bool.and_eq_true, List.all_eq_true] at hD
  obtain ⟨hS, hκS⟩ := hD
  rw [erase_baseTy T, hT, erase_adt] at hv hT'
  obtain ⟨Us', hb, hU'⟩ := baseTy_of_erase_adt hT'
  have ho := ofTy_baseTy ho
  rw [hb] at ho
  obtain ⟨c, xs, Fs, rfl, hF, hxs, -⟩ := val_adt hv
  have hcd := hdat _ _ _ _ _ ho
  cases ho with
  | @adt _ _ _ fs _ tparams' inv' eq' hc hs' _ hvs _ _ =>
  rw [hs] at hs'
  cases hs'
  refine ⟨c, fs, xs, rfl, hcd, hc, ?_⟩
  have hct : ctorTys R.ctors R.sorts s (erase_all Us) c = some Fs := hF
  simp only [ctorTys, hc, hs, erase_all_length, hl, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Option.some.injEq] at hct
  subst hct
  clear hF hc hv ho hcd
  have hA : ∀ s ∈ L.dataSorts R, erase_all ((L.ins R).targs s) = (L.ins R).targs s := fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
  induction fs generalizing xs with
  | nil => simp only [Inox.Simplified.substParams] at hvs; cases hvs; exact .nil
  | cons p fs ih =>
    obtain ⟨f, T0⟩ := p
    simp only [Inox.Simplified.substParams] at hvs
    cases hvs with
    | cons ho hos =>
    simp only [param_types, List.map_cons, erase_all] at hxs
    obtain ⟨h, hs'⟩ := vals_cons hxs
    refine .cons ?_ (ih _ hos hs')
    rw [erase_fnField, erase_all_erase_all] at h
    have he : erase (Inox.Simplified.substTy (tparams.zip Us') T0) =
        erase (dsubst (fun x => (tparams.zip Us).lookup x) T0) := by
      rw [← erase_substTy_dsubst, ← hU', erase_substTy_dsubst, ← erase_tsubst_substTy]
      refine erase_tsubst_dsubst (fun x => ?_) T0
      rw [lookup_eraseSub]
      cases (tparams.zip Us').lookup x <;> simp [erase_erase]
    refine ⟨fun hpl => ?_, fun harr hok g hg hgT => hCd i hi g hg _ T0 _ hok hgT h,
      fun _ _ => ⟨?_, _, he, ho⟩⟩
    · have key : ∀ Cd : Vals, HasData R.ctors R.sorts Cd → Has (L.sig R).kinds Cd (fieldKindOfTy
          (L.ins R).name (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0)) _ :=
          fun Cd hCd => by
        have h1 := has_data_of_ofTy (Cd := Cd) (List.all_eq_true.mpr hS) (dataSorts_hK hS hκS) hCd ho
          (by rw [plainFieldE_subst, hU']; exact plainFieldE_of (A := L.ins R) hA hpl)
        rwa [← fieldKindOfTy_erase, he, ← erase_substTy_dsubst, fieldKindOfTy_erase] at h1
      exact ⟨key Cd hdat, key _ fun _ _ _ _ _ _ => trivial⟩
    · rwa [erase_fnFieldTy, erase_arrowAt_dsubst] at h

end Inox.Joined
