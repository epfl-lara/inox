/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Names

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## Values of datatypes of the query, and the values of the input they lower -/

/-- The constructor of the input that `κ` matches with the constructor `c'` of Logos. -/
def Link.ctorPre (L : Link) (c' : Id) : Option Id := (L.κ.find? (·.2 == c')).map (·.1)

mutual
/-- The value of the input that is lowered to the value `v` of the query: its constructors are
those that `κ` matches with those of `v`, of the type arguments that `A` gives of them. -/
def upV (L : Link) (A : Id → List Ty) : Value → Value
  | .ADTV c' _ vs => .ADTV ((L.ctorPre c').getD c') (erase_all (A c')) (upVs L A vs)
  | v => v
/-- `upV` of each value. -/
def upVs (L : Link) (A : Id → List Ty) : List Value → List Value
  | [] => []
  | v :: vs => upV L A v :: upVs L A vs
end


/-- The type `T` of a field of the input, of which the type parameters are the type arguments, and
the type `T'` of the field of Logos it is matched with: both the integers or the Booleans, a sort
of type arguments and a sort that `M` matches, or refinements of the integers or the Booleans by
the same predicate on the value alone. -/
def fieldPair (M : List (Id × List Ty × Id)) : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | .ADTType s Ts, .ADTType s' [] =>
    M.any fun (a, Us, b) => a == s && tyEq 100 (.ADTType s Ts) (.ADTType a Us) && b == s'
  | .RefinementType y T p, .RefinementType y' T' p' =>
    y == y' && Inox.Lowered.exprEq 100 p p' && Inox.Input.pureExprCheck y p &&
      (T matches .IntegerType || T matches .BooleanType) && fieldPair M T T'
  | _, _ => false

/-- The type arguments of the value of the input that is lowered to a value of the constructor
`c'` of Logos: those of the first sort of the input that `μ` matches with a datatype of Logos, of
the constructor that `κ` matches with `c'`. -/
def Link.targs (L : Link) (R : InputRead) (c' : Id) : List Ty :=
  match L.ctorPre c' with
  | some c => match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s _) => match L.sortPairs.find? (·.1 == s) with
      | some (_, Ts, _) => Ts
      | none => []
    | _ => []
  | none => []

/-- The constructors of the datatype `s'` of the program `P` of Logos are the constructor `c`, of a
single integer field. -/
def wrapCtorsOk (P : Program) (c s' : Id) : Bool :=
  (Inox.Simplified.ctorsOf P).all fun
    | .Constructor c1 s1 fs => s1 != s' || (c1 == c && fs matches [.Param _ .IntegerType])

/-- The datatypes of the wrappers of the type parameters of the input have only these wrappers
as constructors. -/
def wrapLinkCheck (L : Link) (P : Program) : Bool :=
  L.τ.all fun (a, c) => match L.τs.lookup a with
    | some s' => wrapCtorsOk P c s'
    | none => true

/-- The sorts of the input that `M` matches with sorts of the program `P` of Logos, at type
arguments of `argTys`, have as many type parameters and no invariants, those of `P` have no type
parameters, and each constructor of a sort of `P` is matched by `κ` with a constructor of the
sort of the input, of these type arguments (`targs`), with fields of the types that `fieldPair`
matches with theirs once the type parameters are the type arguments. -/
def dataLinkCheck (R : InputRead) (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    Bool :=
  M.all fun (s, Ts, s') =>
    argTys Ts &&
    (match lookup_sort (Inox.Simplified.sortsOf P) s' with
      | .Ok (.Sort s0 tps _ _) => s0 == s' && tps.isEmpty
      | _ => false) &&
    match lookup_sort R.sorts s with
    | .Ok (.Sort s0 tps none _) => s0 == s && tps.length == Ts.length &&
      (Inox.Simplified.ctorsOf P).all fun
        | .Constructor c'' s2 fs' => s2 != s' || match L.ctorPre c'' with
          | some c => L.κ.lookup c == some c'' &&
            tyEq 100 (.ADTType s (L.targs R c'')) (.ADTType s Ts) &&
            match lookup_ctor R.ctors c with
            | .Ok (.Constructor c0 s0 fs) => c0 == c && s0 == s && fs.length == fs'.length &&
              (fs.zip fs').all fun
                | (.Param _ T, .Param _ T') =>
                  instTy T && fieldPair M (Inox.Simplified.substTy (tps.zip Ts) T) T'
            | _ => false
          | none => false
    | _ => false

theorem argTy_erase_nfn : ∀ {V : Ty}, argTy V = true → isArrow (erase V) = false
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType _ _, _ => by simp [erase_adt, isArrow]
  | .RefinementType _ T _, h => by
    rw [erase_refinement]
    cases T <;> simp_all [argTy, intOrBool, erase, isArrow]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .TypeParameter _, h => by simp [argTy] at h

theorem erase_all_mem : ∀ {Vs : List Ty} {U : Ty}, U ∈ erase_all Vs → ∃ V ∈ Vs, U = erase V
  | [], _, h => by simp [erase_all] at h
  | V :: Vs, U, h => by
    rw [erase_all] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨V, by simp, rfl⟩
    · obtain ⟨W, hW, rfl⟩ := erase_all_mem h
      exact ⟨W, by simp [hW], rfl⟩

theorem argTys_mem : ∀ {Vs : List Ty} {V : Ty}, argTys Vs = true → V ∈ Vs → argTy V = true
  | [], _, _, h => by simp at h
  | W :: Vs, V, h, hm => by
    simp only [argTys, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact argTys_mem h.2 hm

theorem sortTargs_argTys (L : Link) (s : Id) : argTys (L.sortTargs s) = true := by
  unfold Link.sortTargs
  split
  · next a Ts b hf =>
    have hm := List.mem_of_find?_eq_some hf
    unfold Link.sortPairs at hm
    obtain ⟨⟨T, s'⟩, _, he⟩ := List.mem_filterMap.mp hm
    split at he
    · split at he
      · next h => cases he; exact h
      · cases he
    · cases he
  · rfl

theorem lookup_zip_mem' : ∀ {tps : List Id} {Us : List Ty} {a : Id} {U : Ty},
    (tps.zip Us).lookup a = some U → U ∈ Us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | b :: tps, V :: Us, a, U, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (lookup_zip_mem' h)

theorem instTy_of_zip {X : Ty → Ty → Bool} : ∀ {fs fs' : List Param}, fs.length = fs'.length →
    ((fs.zip fs').all fun
      | (.Param _ T, .Param _ T') => instTy T && X T T') = true →
    ∀ f T, Param.Param f T ∈ fs → instTy T = true
  | [], _, _, _, f, T, hm => by simp at hm
  | .Param g U :: fs, .Param _ _ :: fs', hl, h, f, T, hm => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1.1
    · exact instTy_of_zip (by simpa using hl) h.2 f T hm
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- The fields of types of `instTy`, where the type parameters are types other than of function
values, have no function types. -/
theorem subst_nfn {tps : List Id} {Us : List Ty} (hU : ∀ U ∈ Us, isArrow U = false) :
    ∀ {fs : List Param}, (∀ f T, Param.Param f T ∈ fs → instTy T = true) →
      noFnParams (Inox.Simplified.substParams (tps.zip Us) fs)
  | [], _ => by intro f T hm; simp [Inox.Simplified.substParams] at hm
  | .Param g T0 :: fs, hfs => by
    intro f T hm
    simp only [Inox.Simplified.substParams, List.mem_cons, Param.Param.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · have hi := hfs f T0 (by simp)
      cases T0 with
      | TypeParameter a =>
        simp only [Inox.Simplified.substTy]
        cases hl : (tps.zip Us).lookup a with
        | none => rfl
        | some U => exact hU U (lookup_zip_mem' hl)
      | _ => first | rfl | simp [instTy] at hi
    · exact subst_nfn hU (fun f T h => hfs f T (by simp [h])) f T hm

theorem instTargs_nfn (L : Link) (s : Id) :
    ∀ U ∈ erase_all (L.sortTargs s), isArrow U = false := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := erase_all_mem hU
  exact argTy_erase_nfn (argTys_mem (sortTargs_argTys L s) hV)

section Up
variable {O : Oracle} {R : InputRead} {L : Link} {M : List (Id × List Ty × Id)}
  {C : Codes} {Cd : Id → Value → Prop}

theorem upV_prim {A : Id → List Ty} {v : Value} (h : IsPrim v = true) : upV L A v = v := by
  cases v <;> simp_all [IsPrim, upV]

theorem fieldPair_adt {s : Id} {Ts : List Ty} {T' : Ty}
    (h : fieldPair M (.ADTType s Ts) T' = true) : ∃ s', T' = .ADTType s' [] ∧ (s, Ts, s') ∈ M := by
  cases T' with
  | ADTType s' args =>
    cases args with
    | nil =>
      simp only [fieldPair, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨a, Us, b⟩, hm, ⟨rfl, he⟩, rfl⟩ := h
      have := Inox.Lowered.tyEq_eq _ _ _ he
      simp only [Ty.ADTType.injEq] at this
      obtain ⟨-, rfl⟩ := this
      exact ⟨_, rfl, hm⟩
    | cons _ _ => simp [fieldPair] at h
  | _ => simp [fieldPair] at h

mutual
theorem resolve_argTy (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {T : Ty}, argTy T = true → O.resolve tenv T = T
  | .IntegerType, _ | .BooleanType, _ => by rw [hO.resolve]
  | .ADTType s Ts, h => by
    rw [hO.resolve]
    simp only [argTy] at h
    simp only [resolve_argTys hO tenv h]
  | .RefinementType x T p, h => by
    rw [hO.resolve]
    simp only [argTy] at h
    cases T <;> simp [intOrBool] at h <;> simp [hO.resolve]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [argTy] at h
theorem resolve_argTys (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, argTys Ts = true → O.resolve_all tenv Ts = Ts
  | [], _ => by rw [hO.resolve_all]
  | T :: Ts, h => by
    simp only [argTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    simp only [resolve_argTy hO tenv h.1, resolve_argTys hO tenv h.2]
end

theorem lookup_bind (hO : O.Sound) (tenv : List TypeBinding) (a : Id) :
    ∀ (tps : List Id) (args : List Ty),
      (match lookup_type (bind_types tps args tenv) a with
        | some (.TypeBinding _ u uenv) => O.resolve uenv u
        | none => .TypeParameter a) =
      ((tps.zip (O.resolve_all tenv args)).lookup a).getD (.TypeParameter a)
  | [], _ => by simp [bind_types, lookup_type]
  | _ :: _, [] => by simp [bind_types, lookup_type, hO.resolve_all]
  | x :: xs, t :: ts => by
    rw [hO.resolve_all]
    simp only [bind_types, lookup_type, List.zip_cons_cons, List.lookup]
    by_cases hx : a = x
    · subst hx
      simp
    · have : (a == x) = false := by simpa using hx
      simp only [hx, ↓reduceDIte, this]
      exact lookup_bind hO tenv a xs ts

mutual
/-- A type of a field, in the environment that binds the type parameters `tps` to `args`, resolves
to the type where they are the types that `args` resolve to. -/
theorem resolve_inst (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ {T : Ty}, instTy T = true →
      O.resolve (bind_types tps args tenv) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T
  | .IntegerType, _ | .BooleanType, _ => by rw [hO.resolve]; rfl
  | .TypeParameter a, _ => by
    rw [hO.resolve]
    exact lookup_bind hO tenv a tps args
  | .ADTType s Ts, h => by
    rw [hO.resolve]
    simp only [instTy] at h
    simp only [Inox.Simplified.substTy, resolve_insts hO tps args tenv h]
  | .RefinementType x T p, h => by
    rw [hO.resolve]
    simp only [instTy] at h
    cases T <;> simp [intOrBool] at h <;> simp [hO.resolve, Inox.Simplified.substTy]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [instTy] at h
theorem resolve_insts (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, instTys Ts = true →
      O.resolve_all (bind_types tps args tenv) Ts =
        Inox.Simplified.substTys (tps.zip (O.resolve_all tenv args)) Ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | T :: Ts, h => by
    simp only [instTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    simp only [resolve_inst hO tps args tenv h.1, resolve_insts hO tps args tenv h.2]
    rfl
end

theorem lookup_type_size2 : ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y u uenv) →
      sizeOf u + sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
      omega
    · have := lookup_type_size2 h
      simp only [List.cons.sizeOf_spec] at *
      omega

/-- The kind of a field, of its type resolved in `tenv`. -/
def fieldKindIn (O : Oracle) (tenv : List TypeBinding) : Param → LK
  | .Param _ T => fieldKindOfTy (O.resolve tenv T)

theorem fieldKindOfTy_erase : ∀ U : Ty, fieldKindOfTy (erase U) = fieldKindOfTy U
  | .RefinementType x u p => by
    simp only [erase_refinement, fieldKindOfTy]
    exact fieldKindOfTy_erase u
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .TypeParameter _ | .ADTType _ _ => rfl

theorem lookup_zip_erase : ∀ (tps : List Id) (Ts : List Ty) (a : Id),
    (tps.zip (erase_all Ts)).lookup a = ((tps.zip Ts).lookup a).map erase
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: tps, T :: Ts, a => by
    simp only [erase_all_cons, List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_zip_erase tps Ts a

theorem fieldKindOfTy_subst_erase (tps : List Id) (Ts : List Ty) (T : Ty) :
    fieldKindOfTy (Inox.Simplified.substTy (tps.zip (erase_all Ts)) T) =
      fieldKindOfTy (Inox.Simplified.substTy (tps.zip Ts) T) := by
  cases T <;> simp only [Inox.Simplified.substTy, fieldKindOfTy]
  next a =>
    rw [lookup_zip_erase]
    cases (tps.zip Ts).lookup a <;> simp [fieldKindOfTy_erase]

/-- The kinds of the fields `fs`, of types of `instTy`, in the environment that binds the type
parameters `tps` to `args`, are those of the fields at the type arguments that `args` resolve to,
without their refinements. -/
theorem fieldKinds_inst (hO : O.Sound) (tps : List Id) (args : List Ty) (tenv : List TypeBinding)
    {X : Ty → Ty → Bool} :
    ∀ (fs fs' : List Param), fs.length = fs'.length →
      ((fs.zip fs').all fun
        | (.Param _ T, .Param _ T') => instTy T && X T T') = true →
      fs.map (fieldKindIn O (bind_types tps args tenv)) =
        (Inox.Simplified.substParams (tps.zip (erase_all (O.resolve_all tenv args))) fs).map
          fieldKindOf
  | [], _, _, _ => rfl
  | .Param f T :: fs, .Param _ _ :: fs', hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, Inox.Simplified.substParams, fieldKindIn, fieldKindOf,
      resolve_inst hO tps args tenv h.1.1, fieldKindOfTy_subst_erase]
    rw [fieldKinds_inst hO tps args tenv fs fs' (by simpa using hl) h.2]
  | _ :: _, [], hl, _ => by simp at hl

/-- The induction hypothesis of `up_field`: values of the query of smaller sizes of a sort that
`M` matches are lowered from their `upV`, of the sort of the input at the type arguments. -/
def UpIH (O : Oracle) (R : InputRead) (L : Link) (M : List (Id × List Ty × Id))
    (C : Codes) (Cd : Id → Value → Prop) (Q : Program) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ s Ts s' E E' args, (s, Ts, s') ∈ M →
    O.resolve_all (env_types E) args = Ts → O.has_type Q E' v (.ADTType s' []) = true →
      O.has_type R.program E (upV L (L.targs R) v) (.ADTType s args) = true ∧
      VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
      Has (L.sig R).kinds Cd (fieldKindOfTy (.ADTType s args)) (upV L (L.targs R) v)

theorem up_field (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) {n : Nat} (ih : UpIH O R L M C Cd Q n) :
    ∀ (m : Nat) (T T' : Ty) (v : Value) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
      sizeOf v < n → fieldPair M (O.resolve (env_types E) T) T' = true →
      O.has_type Q E' v T' = true →
        O.has_type R.program E (upV L (L.targs R) v) T = true ∧
          VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
          Has (L.sig R).kinds Cd (fieldKindOfTy (O.resolve (env_types E) T)) (upV L (L.targs R) v)
  | 0, _, _, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, T', v, E, E', hm, hsz, hp, h => by
    rw [hO.resolve] at hp
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [hO.has_type] at h <;> try twf)
      cases v <;> simp at h
      exact ⟨by (rw [hO.has_type] <;> try (first | twf | rfl)) <;> rfl, .prim rfl, by rw [hO.resolve]; exact .int _⟩
    | BooleanType =>
      cases T' <;> simp [fieldPair] at hp
      (rw [hO.has_type] at h <;> try twf)
      cases v <;> simp at h
      exact ⟨by (rw [hO.has_type] <;> try (first | twf | rfl)) <;> rfl, .prim rfl, by rw [hO.resolve]; exact .bool _⟩
    | TypeParameter a =>
      simp only at hp
      split at hp
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        obtain ⟨h1, h2, h3⟩ := up_field hO hTW hTQ ih m u T' v (.Env uenv []) E'
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) hsz hp h
        refine ⟨?_, h2, by rw [hO.resolve]; simp only [hl]; exact h3⟩
        exact hO.has_type_of_det (Oracle.Det.tparam hl (hTW.det_has_type hO h1))
      · cases T' <;> simp [fieldPair] at hp
    | ADTType s args =>
      simp only at hp
      obtain ⟨s', rfl, hmem⟩ := fieldPair_adt hp
      obtain ⟨a, c, d⟩ := ih v hsz s _ s' E E' args hmem rfl h
      exact ⟨a, c, by rw [hO.resolve]; simpa only [fieldKindOfTy] using d⟩
    | RefinementType y U p =>
      simp only at hp
      cases T' with
      | RefinementType y' T'' p' =>
        simp only [fieldPair, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hp
        obtain ⟨⟨⟨⟨rfl, he⟩, hpure⟩, hU⟩, hp⟩ := hp
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        (rw [hO.has_type] at h <;> try twf)
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨a, c, d⟩ := up_field hO hTW hTQ ih m U T'' v E E'
          (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hp h1
        have hprim : IsPrim v = true := by
          have key : ∀ U0 T0,
              ((U0 matches .IntegerType) = true ∨ (U0 matches .BooleanType) = true) →
              fieldPair M U0 T0 = true → T0 = .IntegerType ∨ T0 = .BooleanType := by
            intro U0 T0 hU hp
            cases U0 <;> cases T0 <;> simp_all [fieldPair]
          (rw [hO.has_type] at h1 <;> try twf)
          rcases key _ _ hU hp with rfl | rfl <;> cases v <;> simp_all [IsPrim]
        rw [upV_prim hprim] at a c d ⊢
        refine ⟨?_, c, by rw [hO.resolve, fieldKindOfTy]; exact d⟩
        rw [hO.holds _ _ _ (hTQ _ h2)] at h2
        simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
        obtain ⟨fuel, w, hf, hw⟩ := h2
        have hnp : ∀ t e, w ≠ .PropV t e := by
          intro t0 e0 hw0
          subst hw0
          cases E' with
          | Env t' vs' =>
          exact eval_pure_noprop (Inox.Input.pureExprCheck_sound hpure)
            (by intro t e h; subst h; simp [IsPrim] at hprim) hf t0 e0 rfl
        have hf' : eval O R.program fuel (env_bind E y v) p = .Ok w := by
          cases E with
          | Env t vs =>
          cases E' with
          | Env t' vs' =>
          simp only [env_bind] at hf ⊢
          rw [Inox.Typing.eval_pure hO (Q' := Q) (Inox.Input.pureExprCheck_sound hpure) fuel t t' vs vs']
          simpa using hf
        have hholds : O.Det (.holds R.program (env_bind E y v) p) true :=
          Oracle.Det.leaf fun qa _ => by
            simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
            refine ⟨fuel, w, by simp [hf'], ?_⟩
            cases w with
            | BoolV b => simpa [value_holds_with, value_holds] using hw
            | PropV t e => exact absurd rfl (hnp t e)
            | _ => simp [value_holds] at hw
        exact hO.has_type_of_det (Oracle.Det.step fun qa hqa => by
          simp only [Oracle.rhsWith, hqa _ _ (hTW.det_has_type hO a), hqa _ _ hholds, Bool.and_self])
      | _ => simp [fieldPair] at hp
    | _ => cases T' <;> simp [fieldPair] at hp

theorem up_fields (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) {n : Nat} (ih : UpIH O R L M C Cd Q n) :
    ∀ (fs fs' : List Param) (vs : List Value) (E E' : Env), (∀ v ∈ vs, sizeOf v < n) →
      fs.length = fs'.length →
      ((fs.zip fs').all fun
        | (.Param _ T, .Param _ T') => fieldPair M (O.resolve (env_types E) T) T') = true →
      O.params_have_types Q E' vs fs' = true →
        O.params_have_types R.program E (upVs L (L.targs R) vs) fs = true ∧
        VRs (fun c => L.κ.lookup c) C (upVs L (L.targs R) vs) vs ∧
        Has (L.sig R).kinds Cd (.tuple (fs.map (fieldKindIn O (env_types E))))
          (.TupleV (upVs L (L.targs R) vs))
  | [], [], [], _, _, _, _, _, _ => by
    refine ⟨?_, .nil, .tupleNil⟩
    simp only [upVs]
    exact hO.params_of_det Oracle.Det.params_nil
  | [], [], _ :: _, _, _, _, _, _, h => by (rw [hO.params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, .Param f' T' :: fs', v :: vs, E, E', hsz, hl, hp, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hp
    (rw [hO.params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, c, d⟩ := up_field hO hTW hTQ ih (sizeOf (env_types E) + sizeOf T + 1) T T' v E E'
      (by omega) (hsz v (by simp)) hp.1 h.1
    obtain ⟨a', c', d'⟩ := up_fields hO hTW hTQ ih fs fs' vs (env_bind E f (upV L (L.targs R) v))
      (env_bind E' f' v) (fun w hw => hsz w (by simp [hw])) (by simpa using hl)
      (by simpa only [Inox.Simplified.env_types_bind] using hp.2) h.2
    rw [Inox.Simplified.env_types_bind] at d'
    refine ⟨?_, .cons c c', .tupleCons d d'⟩
    simp only [upVs]
    exact hO.params_of_det (Oracle.Det.params_cons (hTW.det_has_type hO a) (hTW.det_params hO a'))
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, _, _, h => by
    (rw [hO.params_have_types] at h <;> try twf); simp at h
  | [], _ :: _, _, _, _, _, hl, _, _ | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl

/-- A value of the datatype `s'` whose only constructor is `c`, of an integer field, wraps an
integer. -/
theorem wrap_typed {O : Oracle} (hO : O.Sound) {Q : Program} (hTQ : O.TypingWF Q) {c s' : Id}
    (hc : wrapCtorsOk Q c s' = true) {E : Env} {v : Value}
    (h : O.has_type Q E v (.ADTType s' []) = true) : ∃ i, v = .ADTV c [] [.IntV i] := by
  cases Q with
  | Program fns cs ss is eqs ft =>
  (rw [hO.has_type] at h <;> try twf)
  cases v with
  | ADTV c'' tps vs =>
    simp only at h
    split at h
    · next c1 s2 fields' hlc =>
      split at h
      · next s3 tparams inv eq hls =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
        obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
        cases hk
        have hcc := List.all_eq_true.mp hc _ hmem
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hcc
        obtain ⟨rfl, hfs⟩ := hcc
        split at hfs
        · (rw [hO.params_have_types] at hpv <;> try twf)
          cases vs with
          | nil => simp at hpv
          | cons w ws =>
            cases ws with
            | cons _ _ =>
              simp only [Bool.and_eq_true] at hpv
              have h2 := hpv.2
              (rw [hO.params_have_types] at h2 <;> try twf)
              simp at h2
            | nil =>
              simp only [Bool.and_eq_true] at hpv
              have hw := hpv.1
              (rw [hO.has_type] at hw <;> try twf)
              cases w <;> simp at hw
              next i => exact ⟨i, by simp [hO.resolve_all]⟩
        · cases hfs
      · cases h
    · cases h
  | _ => simp at h

/-- A value of a sort of the program of Logos that its program types is lowered from its `upV`,
which is of the sort of the input that `M` matches with it, at type arguments that resolve to
those that `M` gives. -/
theorem up_typed (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program) (hTQ : O.TypingWF Q) (hM : dataLinkCheck R L Q M = true) :
    ∀ n, UpIH O R L M C Cd Q n
  | 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, s, Ts, s', E, E', args, hm, hres, h => by
    have hc := List.all_eq_true.mp hM _ hm
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨-, hsQ⟩, hsI⟩ := hc
    cases Q with
    | Program fns cs ss is eqs ft =>
    (rw [hO.has_type] at h <;> try twf)
    cases v with
    | ADTV c'' tps' vs =>
      simp only at h
      split at h
      · next c1 s2 fields' hlc =>
        split at h
        · next s3 tparams inv eq hls =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
          simp only [Inox.Simplified.sortsOf, hls, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at hsQ
          obtain ⟨-, rfl⟩ := hsQ
          obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
          cases hk
          split at hsI
          · next s4 tps4 eq4 hls4 =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsI
            obtain ⟨⟨rfl, hlen⟩, hcs⟩ := hsI
            have hcc := hcs _ hmem
            simp only [bne_self_eq_false, Bool.false_or] at hcc
            split at hcc
            · next c hpre =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcc
              obtain ⟨⟨hκ, hA⟩, hcc⟩ := hcc
              have hA' := Inox.Lowered.tyEq_eq _ _ _ hA
              simp only [Ty.ADTType.injEq, true_and] at hA'
              split at hcc
              · next c0 s0 fs hlc0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                obtain ⟨⟨⟨rfl, rfl⟩, hl⟩, hfs⟩ := hcc
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                have hfs' : ((fs.zip fields').all fun
                    | (.Param _ T, .Param _ T') =>
                      fieldPair M (O.resolve (env_types
                        (.Env (bind_types tps4 args (env_types E)) [])) T) T') = true := by
                  rw [List.all_eq_true]
                  intro p hp
                  have := List.all_eq_true.mp hfs p hp
                  obtain ⟨⟨_, T⟩, ⟨_, T'⟩⟩ := p
                  simp only [Bool.and_eq_true] at this ⊢
                  show fieldPair M (O.resolve (bind_types tps4 args (env_types E)) T) T' = true
                  rw [resolve_inst hO tps4 args (env_types E) this.1, hres]
                  exact this.2
                obtain ⟨a, c, d⟩ := up_fields hO hTW hTQ (Q := .Program fns cs ss is eqs ft)
                  (up_typed hO hTW hTQ hM n) fs fields' vs
                  (.Env (bind_types tps4 args (env_types E)) []) (.Env [] [])
                  hvs (by simpa using hl) hfs'
                  (by simpa [bind_types] using hpv)
                simp only [upV, hpre, Option.getD_some]
                refine ⟨?_, .adt hκ c, ?_⟩
                · simp only [InputRead.program] at a ⊢
                  refine hO.has_type_of_det (Oracle.Det.step fun qa hqa => ?_)
                  have ha := hqa _ _ (hTW.det_params hO a)
                  simp [Oracle.rhsWith, hlc0, hls4, hA', hres, ha]
                · have hT : L.sortTargs s0 = Ts := by
                    rw [← hA']
                    simp [Link.targs, Link.sortTargs, hpre, hlc0]
                    rfl
                  have hK : (L.sig R).kinds c0 = some (s0, erase_all Ts,
                      (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs).map
                        fieldKindOf) := by
                    have hn : noFnParams
                        (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs) :=
                      subst_nfn (by rw [← hT]; exact instTargs_nfn L s0)
                        (instTy_of_zip (by simpa using hl) hfs)
                    simp only [Link.sig, hκ, hlc0, Link.instTargs, Link.instFields, hls4, hT]
                    rw [← fieldKinds_nfn L R hn]
                    cases tps4 with
                    | nil =>
                      cases Ts with
                      | nil => rfl
                      | cons => simp at hlen
                    | cons => rfl
                  rw [show env_types (Env.Env (bind_types tps4 args (env_types E)) []) =
                      bind_types tps4 args (env_types E) from rfl,
                    fieldKinds_inst hO tps4 args (env_types E) fs fields' (by simpa using hl) hfs,
                    hres] at d
                  rw [hA']
                  exact .data hK d
              · cases hcc
            · cases hcc
          · cases hsI
        · cases h
      · cases h
    | _ => simp at h
end Up

end Inox.Joined
