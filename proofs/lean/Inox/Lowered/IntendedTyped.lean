/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Intended
import Inox.Lowered.TypedApply
import Inox.LocalTyping

namespace Inox.Lowered

open Inox.Semantics

/-!
# The applications through the dispatchers are typed

The function values of the code kind of a dispatcher `g` are the closures of the function type
`Tg g` of the input that `g` applies (`TypedCd`). Applied to arguments of the types of the
parameters of `Tg g`, they give results of its result type (`typed_apply`), which are of the
kind of the dispatcher's result where that kind is the one of the type (`KT`), and have lowerings
where every closure has a code (`appTyped_dom`). A value of an application of the evaluator of the
proofs is one of the semantics (`Inox.FMono.fapply_sound`), so no purity of the closures is
needed. The domain typing comes from the guards of the
query, so the theorem is about the arguments of the domain `typedDom`. Where the parameters are
of types without refinements whose values are those of their kinds (`KTA`), the kinds give the
domain typing, and the applications are typed on all arguments of their kinds
(`appTyped_plain`). Values of datatypes are of the kinds of their constructors where these hold no
function values other than those of code kinds of types without free variables (`KP`, `KPA`):
the lowered constructors of the datatypes `D` are those of the input, with fields of these kinds
(`DataKinds`, `DataArgs`). Fields are typed in environments of no types, whatever their values
of variables, so where `Cf` allows function-valued fields, these theorems are about environments
of no types.
-/

variable {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}

/-- The function values of the code kind of `g`: the values of the type `Tg g`. -/
def TypedCd (O : Oracle) (Ps : Program) (env : Env) (Tg : Id → Option Ty) : Id → Value → Prop :=
  fun g w => ∃ T, Tg g = some T ∧ Typed O Ps env w T

mutual
/-- The kind `k` of results is the kind of the values of the type `T`. -/
inductive KT (Tg : Id → Option Ty) (D : Id → Prop) : LK → Ty → Prop where
  | int : KT Tg D .int .IntegerType
  | bool : KT Tg D .bool .BooleanType
  | unit : KT Tg D .unit .UnitType
  | char : KT Tg D .char .CharType
  | real : KT Tg D .real .RealType
  | bv {s : Bool} {w : Int} (hw : 0 < w) : KT Tg D (.bv s w) (.BVType s w)
  | rm : KT Tg D .rm .RoundingModeType
  | code {g : Id} {T : Ty} (h : Tg g = some T) : KT Tg D (.code g) T
  | data {s : Id} (h : D s) : KT Tg D (.data s) (.ADTType s [])
  | tuple {ks : List LK} {Ts : List Ty} (h : KTs Tg D ks Ts) : KT Tg D (.tuple ks) (.TupleType Ts)
  | ref {k : LK} {U : Ty} {x : Id} {p : Expr} (h : KT Tg D k U) :
      KT Tg D k (.RefinementType x U p)
/-- `KT` of each kind. -/
inductive KTs (Tg : Id → Option Ty) (D : Id → Prop) : List LK → List Ty → Prop where
  | nil : KTs Tg D [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KT Tg D k T) (hs : KTs Tg D ks Ts) :
      KTs Tg D (k :: ks) (T :: Ts)
end

mutual
/-- The kind `k` of arguments is that of the values of the type `T`, without refinements. -/
inductive KTA (Tg : Id → Option Ty) (D : Id → Prop) : LK → Ty → Prop where
  | int : KTA Tg D .int .IntegerType
  | bool : KTA Tg D .bool .BooleanType
  | unit : KTA Tg D .unit .UnitType
  | char : KTA Tg D .char .CharType
  | real : KTA Tg D .real .RealType
  | bv {s : Bool} {w : Int} : KTA Tg D (.bv s w) (.BVType s w)
  | rm : KTA Tg D .rm .RoundingModeType
  | code {g : Id} {T : Ty} (h : Tg g = some T) : KTA Tg D (.code g) T
  | data {s : Id} (h : D s) : KTA Tg D (.data s) (.ADTType s [])
  | tuple {ks : List LK} {Ts : List Ty} (h : KTAs Tg D ks Ts) : KTA Tg D (.tuple ks) (.TupleType Ts)
/-- `KTA` of each kind. -/
inductive KTAs (Tg : Id → Option Ty) (D : Id → Prop) : List LK → List Ty → Prop where
  | nil : KTAs Tg D [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KTA Tg D k T) (hs : KTAs Tg D ks Ts) :
      KTAs Tg D (k :: ks) (T :: Ts)
end

mutual
/-- The kind `k` is that of the values of the type `T`, which hold function values only of code
kinds of types without free variables, whose typing reads no variable: values of the datatypes
`D`, which are of the kinds of their constructors (`DataKinds`). -/
inductive KP (Tg : Id → Option Ty) (D : Id → Prop) (Cf : Prop) : LK → Ty → Prop where
  | int : KP Tg D Cf .int .IntegerType
  | bool : KP Tg D Cf .bool .BooleanType
  | unit : KP Tg D Cf .unit .UnitType
  | char : KP Tg D Cf .char .CharType
  | real : KP Tg D Cf .real .RealType
  | bv {s : Bool} {w : Int} (hw : 0 < w) : KP Tg D Cf (.bv s w) (.BVType s w)
  | rm : KP Tg D Cf .rm .RoundingModeType
  | data {s : Id} (h : D s) : KP Tg D Cf (.data s) (.ADTType s [])
  /-- function values of the code kind of `g`, of a type without free variables, where `Cf`
  allows them -/
  | code {g : Id} {T : Ty} (hcf : Cf) (h : Tg g = some T) (hc : ∀ z, occurs_free_type z T = false) :
      KP Tg D Cf (.code g) T
  | tuple {ks : List LK} {Ts : List Ty} (h : KPs Tg D Cf ks Ts) : KP Tg D Cf (.tuple ks) (.TupleType Ts)
  | ref {k : LK} {U : Ty} {x : Id} {p : Expr} (h : KP Tg D Cf k U) : KP Tg D Cf k (.RefinementType x U p)
/-- `KP` of each kind. -/
inductive KPs (Tg : Id → Option Ty) (D : Id → Prop) (Cf : Prop) : List LK → List Ty → Prop where
  | nil : KPs Tg D Cf [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KP Tg D Cf k T) (hs : KPs Tg D Cf ks Ts) :
      KPs Tg D Cf (k :: ks) (T :: Ts)
end

/-- `KP` of the kind of each field, at the type of its parameter. -/
def KPf (Tg : Id → Option Ty) (D : Id → Prop) (Cf : Prop) : List LK → List Param → Prop
  | [], [] => True
  | k :: ks, .Param _ t :: ps => KP Tg D Cf k t ∧ KPf Tg D Cf ks ps
  | _, _ => False

/-- The constructors of the datatypes `D` are lowered, with no type arguments, and with fields of
kinds of `KP` at their types. -/
def DataKinds (Ps : Program) (S : LSig) (Tg : Id → Option Ty) (D : Id → Prop) (Cf : Prop) :
    Prop :=
  match Ps with
  | .Program _ cs _ _ _ _ => ∀ s, D s → ∀ c c1 fields,
      lookup_ctor cs c = .Ok (.Constructor c1 s fields) →
      ∃ ks c', S.kinds c = some (s, [], ks) ∧ S.ctors c = some c' ∧ KPf Tg D Cf ks fields

mutual
/-- The kind `k` of arguments is that of the values of the type `T`, without refinements, which
hold function values only of code kinds of types without free variables: values of the datatypes
`D` (`DataArgs`). -/
inductive KPA (Tg : Id → Option Ty) (D : Id → Prop) (Cf : Prop) : LK → Ty → Prop where
  | int : KPA Tg D Cf .int .IntegerType
  | bool : KPA Tg D Cf .bool .BooleanType
  | unit : KPA Tg D Cf .unit .UnitType
  | char : KPA Tg D Cf .char .CharType
  | real : KPA Tg D Cf .real .RealType
  | bv {s : Bool} {w : Int} : KPA Tg D Cf (.bv s w) (.BVType s w)
  | rm : KPA Tg D Cf .rm .RoundingModeType
  | data {s : Id} (h : D s) : KPA Tg D Cf (.data s) (.ADTType s [])
  /-- function values of the code kind of `g`, of a type without free variables, where `Cf`
  allows them -/
  | code {g : Id} {T : Ty} (hcf : Cf) (h : Tg g = some T) (hc : ∀ z, occurs_free_type z T = false) :
      KPA Tg D Cf (.code g) T
  | tuple {ks : List LK} {Ts : List Ty} (h : KPAs Tg D Cf ks Ts) : KPA Tg D Cf (.tuple ks) (.TupleType Ts)
/-- `KPA` of each kind. -/
inductive KPAs (Tg : Id → Option Ty) (D : Id → Prop) (Cf : Prop) : List LK → List Ty → Prop where
  | nil : KPAs Tg D Cf [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KPA Tg D Cf k T) (hs : KPAs Tg D Cf ks Ts) :
      KPAs Tg D Cf (k :: ks) (T :: Ts)
end

/-- `KPA` of the kind of each field, at the type of its parameter. -/
def KPAf (Tg : Id → Option Ty) (D : Id → Prop) (Cf : Prop) : List LK → List Param → Prop
  | [], [] => True
  | k :: ks, .Param _ t :: ps => KPA Tg D Cf k t ∧ KPAf Tg D Cf ks ps
  | _, _ => False

/-- The lowered constructors of the datatypes `D` are of no type arguments, constructors of their
datatypes in the input, which have no invariants, with fields of kinds of `KPA` at their types. -/
def DataArgs (Ps : Program) (S : LSig) (Tg : Id → Option Ty) (D : Id → Prop) (Cf : Prop) :
    Prop :=
  match Ps with
  | .Program _ cs ss _ _ _ => ∀ s, D s → ∀ c tps ks, S.kinds c = some (s, tps, ks) →
      tps = [] ∧ ∃ c1 fields s3 tparams eqf, lookup_ctor cs c = .Ok (.Constructor c1 s fields) ∧
        lookup_sort ss s = .Ok (.Sort s3 tparams none eqf) ∧ KPAf Tg D Cf ks fields

/-- Every closure has a code. -/
def CodesAll (C : Codes) : Prop :=
  ∀ ps b e, ∃ j B, C j = some B ∧ B (.ClosureV ps b e)

/-- The types of the dispatchers are function types. -/
def FunTys (Tg : Id → Option Ty) : Prop :=
  ∀ g T, Tg g = some T → ∃ As B, T = .FunctionType As B

section
variable (hO : O.Sound)
include hO

/-- A typed tuple is a tuple of typed components. -/
theorem typed_tuple {env : Env} {r : Value} {Ts : List Ty}
    (h : Typed O Ps env r (.TupleType Ts)) :
    ∃ vs, r = .TupleV vs ∧ O.WF (.have_types Ps env vs Ts) ∧
      O.have_types Ps env vs Ts = true := by
  obtain ⟨hw, ht⟩ := h
  have ht' := ht
  rw [hO.has_type _ _ _ _ hw] at ht'
  cases r <;> simp at ht'
  rename_i vs
  exact ⟨vs, rfl, hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, ht', ht]), ht'⟩

/-- A typed value of a datatype `s` of `D`, without type arguments, is a construction of a
lowered constructor of `s`, with no type arguments, of fields typed at the parameters of the
constructor. -/
theorem typed_adt {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hD : DataKinds Ps S Tg D Cf) {env : Env} {r : Value} {s : Id}
    (hs : D s) (h : Typed O Ps env r (.ADTType s [])) :
    ∃ c vs ks c' fields env', r = .ADTV c [] vs ∧ S.kinds c = some (s, [], ks) ∧
      S.ctors c = some c' ∧ KPf Tg D Cf ks fields ∧ env_types env' = [] ∧
      O.WF (.params_have_types Ps env' vs fields) ∧
      O.params_have_types Ps env' vs fields = true := by
  obtain ⟨hw, ht⟩ := h
  cases Ps with
  | Program fs cs ss is eq ft =>
  have ht' := ht
  rw [hO.has_type _ _ _ _ hw] at ht'
  cases r with
  | ADTV c tps vs =>
    simp only at ht'
    split at ht'
    · next c1 s2 fields hc =>
      split at ht'
      · next s3 tparams inv eqf hss =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
        obtain ⟨⟨rfl, htps⟩, -, -⟩ := ht'
        obtain ⟨ks, c', hk, hc', hf⟩ := hD s hs c c1 fields hc
        have hpw := hO.wf_adt_params hw ht hc hss
        have hp := ht
        rw [hO.has_type _ _ _ _ hw] at hp
        simp only [hc, hss, Bool.and_eq_true, decide_eq_true_eq] at hp
        rw [hO.resolve_all] at htps
        simp at htps
        subst htps
        refine ⟨c, vs, ks, c', fields, _, rfl, hk, hc', hf, ?_, hpw, hp.2.1⟩
        cases tparams <;> simp [env_types, bind_types]
      · simp at ht'
    · simp at ht'
  | _ => simp at ht'

mutual
/-- A typed value of a type of the kind `k` of `KP` is of that kind and has a lowering, whatever
the function values of the codes are. -/
theorem typed_plain {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hF : FunTys Tg) (hA : CodesAll C)
    (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Cf) {env0 : Env} (h0 : Cf → env_types env0 = [])
    {k : LK} {T : Ty} {env : Env} {r : Value} (he : Cf → env_types env = []) (hk : KP Tg D Cf k T)
    (h : Typed O Ps env r T) : Has S.kinds (TypedCd O Ps env0 Tg) k r ∧ ∃ r', VR S.ctors C r r' := by
  obtain ⟨hw, ht⟩ := h
  cases hk with
  | int =>
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.int _, _, .prim rfl⟩
  | bool =>
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.bool _, _, .prim rfl⟩
  | unit =>
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.unit, _, .prim rfl⟩
  | char =>
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.char ht, _, .prim rfl⟩
  | real =>
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.real ht, _, .prim rfl⟩
  | bv hw0 =>
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    obtain ⟨⟨rfl, rfl⟩, h0, h1⟩ := ht
    rw [FpRange.pow2_eq_pow _ _ rfl (Int.le_of_lt hw0)] at h1
    exact ⟨.bv ⟨hw0, h0, h1⟩, _, .prim rfl⟩
  | rm =>
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.rm _, _, .prim rfl⟩
  | data hs =>
    obtain ⟨c, vs, ks, c', fields, env', hr, hk, hc', hf, he', hpw, hp⟩ :=
      typed_adt hO hD hs ⟨hw, ht⟩
    obtain ⟨hh, vs', hv⟩ := typed_fields hF hA hTW hD h0 (fun _ => he') hf hpw hp
    rw [hr]
    exact ⟨.data hk hh, .ADTV c' [] vs', .adt hc' hv⟩
  | tuple hs =>
    obtain ⟨vs, hr, hw', ht'⟩ := typed_tuple hO ⟨hw, ht⟩
    obtain ⟨hh, vs', hv⟩ := typed_plains hF hA hTW hD h0 he hs hw' ht'
    rw [hr]
    exact ⟨hh, _, .tuple hv⟩
  | ref hk => exact typed_plain hF hA hTW hD h0 he hk (typed_refinement hO ⟨hw, ht⟩).1
  | code hcf hg hc =>
    have he := he hcf
    have h0 := h0 hcf
    obtain ⟨As, B, rfl⟩ := hF _ _ hg
    obtain ⟨ps, b, e, hr⟩ := typed_fn_closure hO ⟨hw, ht⟩
    have hd := hTW.det_has_type hO ht
    obtain ⟨tys, v1⟩ := env
    obtain ⟨tys0, v0⟩ := env0
    simp only [env_types] at he h0
    subst he h0
    have hd' := Inox.Local.det_has_type_agree (v2 := v0) (fun z hz => by simp [hc z] at hz) hd
    obtain ⟨j, B', hj, hB⟩ := hA ps b e
    rw [hr] at hd' ⊢
    exact ⟨.code ⟨_, hg, hd'.wf, hO.det hd'⟩, _, .code hj hB⟩
termination_by (sizeOf r, sizeOf T)
decreasing_by
  all_goals (try subst_vars); all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; simp <;> omega)

/-- Typed values of types of the kinds `ks` of `KP` are of these kinds and have lowerings. -/
theorem typed_plains {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hF : FunTys Tg) (hA : CodesAll C)
    (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Cf) {env0 : Env} (h0 : Cf → env_types env0 = [])
    {ks : List LK} {Ts : List Ty} {env : Env} {vs : List Value} (he : Cf → env_types env = [])
    (hk : KPs Tg D Cf ks Ts) (hw : O.WF (.have_types Ps env vs Ts))
    (ht : O.have_types Ps env vs Ts = true) :
    Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs) ∧ ∃ vs', VRs S.ctors C vs vs' := by
  cases hk with
  | nil =>
    cases vs with
    | nil => exact ⟨.tupleNil, [], .nil⟩
    | cons => rw [hO.have_types _ _ _ _ hw] at ht; simp at ht
  | cons hk hs =>
    match hvs : vs with
    | [] => rw [hO.have_types _ _ _ _ hw] at ht; simp at ht
    | v :: vs =>
      have hh := hO.wf_have_types_head hw ht
      have htl := hO.wf_have_types_tail hw ht
      have ht' := ht
      rw [hO.have_types _ _ _ _ hw, Bool.and_eq_true] at ht'
      obtain ⟨h1, v', r1⟩ := typed_plain hF hA hTW hD h0 he hk ⟨hh, ht'.1⟩
      obtain ⟨h2, vs', r2⟩ := typed_plains hF hA hTW hD h0 he hs htl ht'.2
      exact ⟨.tupleCons h1 h2, v' :: vs', .cons r1 r2⟩
termination_by (sizeOf vs, sizeOf Ts)
decreasing_by
  all_goals (try subst_vars); all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; simp <;> omega)

/-- Typed fields of parameters of types of the kinds `ks` of `KP` are of these kinds and have
lowerings. -/
theorem typed_fields {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hF : FunTys Tg) (hA : CodesAll C)
    (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Cf) {env0 : Env} (h0 : Cf → env_types env0 = [])
    {ks : List LK} {fields : List Param} {env : Env} {vs : List Value} (he : Cf → env_types env = [])
    (hk : KPf Tg D Cf ks fields) (hw : O.WF (.params_have_types Ps env vs fields))
    (ht : O.params_have_types Ps env vs fields = true) :
    Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs) ∧ ∃ vs', VRs S.ctors C vs vs' := by
  match ks, fields, hk with
  | [], [], _ =>
    cases vs with
    | nil => exact ⟨.tupleNil, [], .nil⟩
    | cons => rw [hO.params_have_types _ _ _ _ hw] at ht; simp at ht
  | k :: ks, .Param x t :: ps, ⟨hk, hs⟩ =>
    match hvs : vs with
    | [] => rw [hO.params_have_types _ _ _ _ hw] at ht; simp at ht
    | v :: vs =>
      have hh := hO.wf_params_head hw ht
      have htl := hO.wf_params_tail hw ht
      have ht' := ht
      rw [hO.params_have_types _ _ _ _ hw, Bool.and_eq_true] at ht'
      have he' : Cf → env_types (env_bind env x v) = [] := fun hcf => by
        cases env; simpa [env_bind, env_types] using he hcf
      obtain ⟨h1, v', r1⟩ := typed_plain hF hA hTW hD h0 he hk ⟨hh, ht'.1⟩
      obtain ⟨h2, vs', r2⟩ := typed_fields hF hA hTW hD h0 he' hs htl ht'.2
      exact ⟨.tupleCons h1 h2, v' :: vs', .cons r1 r2⟩
termination_by (sizeOf vs, sizeOf fields)
decreasing_by
  all_goals (try subst_vars); all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; simp <;> omega)
end

mutual
/-- A typed value of a type of the kind `k` is of that kind and has a lowering. -/
theorem typed_kind {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Cf)
    (he : Cf → env_types env = []) :
    ∀ {k : LK} {T : Ty}, KT Tg D k T → ∀ {r : Value}, Typed O Ps env r T →
      Has S.kinds (TypedCd O Ps env Tg) k r ∧ ∃ r', VK S.ctors C k r r'
  | _, _, .int, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.int _, _, .prim rfl⟩
  | _, _, .bool, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.bool _, _, .prim rfl⟩
  | _, _, .unit, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.unit, _, rfl, rfl⟩
  | _, _, .char, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.char ht, _, _, rfl, rfl⟩
  | _, _, .real, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.real ht, _, .prim rfl⟩
  | _, _, .bv hw0, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    obtain ⟨⟨rfl, rfl⟩, h0, h1⟩ := ht
    rw [FpRange.pow2_eq_pow _ _ rfl (Int.le_of_lt hw0)] at h1
    exact ⟨.bv ⟨hw0, h0, h1⟩, _, .prim rfl⟩
  | _, _, .rm, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.rm _, _, _, rfl, rfl⟩
  | _, _, .code hg, r, h => by
    obtain ⟨As, B, rfl⟩ := hF _ _ hg
    obtain ⟨ps, b, e, rfl⟩ := typed_fn_closure hO h
    obtain ⟨j, B', hj, hB⟩ := hA ps b e
    exact ⟨.code ⟨_, hg, h⟩, _, .code hj hB⟩
  | _, _, .data hs, r, h => by
    obtain ⟨hh, r', hr⟩ := typed_plain hO hF hA hTW hD he he (.data hs) h
    exact ⟨hh, r', hr⟩
  | _, _, .tuple hs, r, h => by
    obtain ⟨vs, rfl, hw, ht⟩ := typed_tuple hO h
    obtain ⟨hh, vs', hvk⟩ := typed_kinds hF hA hTW hD he hs hw ht
    exact ⟨hh, .TupleV vs', by simpa [VK] using hvk⟩
  | _, _, .ref hk, r, h => typed_kind hF hA hTW hD he hk (typed_refinement hO h).1

/-- Typed values of types of the kinds `ks` are of these kinds and have lowerings. -/
theorem typed_kinds {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Cf)
    (he : Cf → env_types env = []) :
    ∀ {ks : List LK} {Ts : List Ty}, KTs Tg D ks Ts → ∀ {vs : List Value},
      O.WF (.have_types Ps env vs Ts) → O.have_types Ps env vs Ts = true →
      Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) ∧
        ∃ vs', VKs S.ctors C ks vs vs'
  | _, _, .nil, [], _, _ => ⟨.tupleNil, [], by simp [VKs]⟩
  | _, _, .nil, _ :: _, hw, ht => by rw [hO.have_types _ _ _ _ hw] at ht; simp at ht
  | _, _, .cons _ _, [], hw, ht => by rw [hO.have_types _ _ _ _ hw] at ht; simp at ht
  | _, _, .cons hk hs, v :: vs, hw, ht => by
    have hh := hO.wf_have_types_head hw ht
    have htl := hO.wf_have_types_tail hw ht
    have ht' := ht
    rw [hO.have_types _ _ _ _ hw, Bool.and_eq_true] at ht'
    obtain ⟨h1, v', r1⟩ := typed_kind hF hA hTW hD he hk ⟨hh, ht'.1⟩
    obtain ⟨h2, vs', r2⟩ := typed_kinds hF hA hTW hD he hs htl ht'.2
    exact ⟨.tupleCons h1 h2, v' :: vs', by simpa [VKs] using ⟨r1, r2⟩⟩
end

/-- The applications through the dispatchers of the closures of their types, to arguments of the
types of the parameters, give results of the kinds of the dispatchers' results, which have
lowerings. -/
theorem appTyped_dom {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Cf)
    (he : Cf → env_types env = [])
    (hK : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KT Tg D k B) :
    AppTyped O Ps S C (TypedCd O Ps env Tg) (typedDom O Ps env Tg) := by
  intro g ks k hg w hw vs _ hd fuel r hr
  obtain ⟨As, B, hT, hvs⟩ := hd
  obtain ⟨T, hT', hwT⟩ := hw
  rw [hT] at hT'
  cases hT'
  exact typed_kind hO hF hA hTW hD he (hK g ks k hg As B hT)
    (typed_apply hO hwT hvs (Inox.FMono.fapply_sound hr))

/-- A construction of a lowered constructor of a datatype of `D`, of fields of the types of the
parameters of its constructor, is of the datatype. -/
theorem det_adt {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hD : DataArgs Ps S Tg D Cf) {env : Env} {s c : Id} {tps : List Ty}
    {ks : List LK} {vs : List Value} (hs : D s) (hc : S.kinds c = some (s, tps, ks))
    (hf : ∀ fields env', env_types env' = [] → KPAf Tg D Cf ks fields →
      O.Det (.params_have_types Ps env' vs fields) true) :
    O.Det (.has_type Ps env (.ADTV c tps vs) (.ADTType s [])) true := by
  cases Ps with
  | Program fs cs ss is eq ft =>
  obtain ⟨rfl, c1, fields, s3, tparams, eqf, hl, hss, hk⟩ := hD s hs c tps ks hc
  exact Oracle.Det.adt hl hss (by rw [hO.resolve_all]; rfl)
    (hf _ _ (by cases tparams <;> simp [env_types, bind_types]) hk) (by simp)

mutual
/-- Values of kinds of `KPA` are of the types of the kinds, in any environment. -/
theorem has_plain {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hD : DataArgs Ps S Tg D Cf) {env0 : Env}
    (h0 : Cf → env_types env0 = [])
    {k : LK} {T : Ty} {env : Env} {v : Value} (he : Cf → env_types env = []) (hk : KPA Tg D Cf k T)
    (h : Has S.kinds (TypedCd O Ps env0 Tg) k v) : O.Det (.has_type Ps env v T) true := by
  cases hk with
  | int => cases h; exact Oracle.Det.int
  | bool => cases h; exact Oracle.Det.bool
  | unit => cases h; exact Oracle.Det.leaf fun _ _ => rfl
  | char =>
    cases h with
    | char h => exact Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type, h.1, h.2]
  | real =>
    cases h with
    | real h => exact Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type, h.1, h.2]
  | bv =>
    cases h with
    | bv h =>
      have e := FpRange.pow2_eq_pow _ _ rfl (Int.le_of_lt h.1)
      exact Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type, h.2.1, e, h.2.2]
  | rm => cases h; exact Oracle.Det.leaf fun _ _ => rfl
  | data hs =>
    match hv : v, h with
    | .ADTV c tps vs, .data hc hh =>
      exact det_adt hO hD hs hc fun fields env' he' hf => has_fields hD h0 (fun _ => he') hf hh
  | tuple hs =>
    match hv : v, h with
    | .TupleV vs, h =>
      have hd := has_plains hD h0 he hs h
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]
  | code hcf hg hc =>
    have he := he hcf
    have h0 := h0 hcf
    cases h with
    | code hw =>
      obtain ⟨T', hT', hwT, htT⟩ := hw
      rw [hg] at hT'
      cases hT'
      have hd := hO.det_true hwT htT
      obtain ⟨tys, v1⟩ := env
      obtain ⟨tys0, v0⟩ := env0
      simp only [env_types] at he h0
      subst he h0
      exact Inox.Local.det_has_type_agree (v2 := v1) (fun z hz => by simp [hc z] at hz) hd
termination_by (sizeOf v, sizeOf T)
decreasing_by
  all_goals (try subst_vars); all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; simp <;> omega)

/-- Values of kinds of `KPAs` are of the types of the kinds. -/
theorem has_plains {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hD : DataArgs Ps S Tg D Cf) {env0 : Env}
    (h0 : Cf → env_types env0 = [])
    {ks : List LK} {Ts : List Ty} {env : Env} {vs : List Value} (he : Cf → env_types env = [])
    (hk : KPAs Tg D Cf ks Ts) (h : Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs)) :
    O.Det (.have_types Ps env vs Ts) true := by
  match ks, Ts, hk, vs, h with
  | [], [], .nil, [], .tupleNil => exact Oracle.Det.have_types_nil
  | _ :: _, _ :: _, .cons hk hks, v :: vs, .tupleCons h hr =>
    exact Oracle.Det.have_types_cons (has_plain hD h0 he hk h) (has_plains hD h0 he hks hr)
termination_by (sizeOf vs, sizeOf Ts)
decreasing_by
  all_goals (try subst_vars); all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; simp <;> omega)

/-- Fields of kinds of `KPAf` are of the types of the parameters. -/
theorem has_fields {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hD : DataArgs Ps S Tg D Cf) {env0 : Env}
    (h0 : Cf → env_types env0 = [])
    {ks : List LK} {fields : List Param} {env : Env} {vs : List Value} (he : Cf → env_types env = [])
    (hk : KPAf Tg D Cf ks fields) (h : Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs)) :
    O.Det (.params_have_types Ps env vs fields) true := by
  match ks, fields, hk, vs, h with
  | [], [], _, [], .tupleNil => exact Oracle.Det.params_nil
  | _ :: _, .Param x t :: _, ⟨hk, hks⟩, v :: vs, .tupleCons h hr =>
    have he' : Cf → env_types (env_bind env x v) = [] := fun hcf => by
      cases env; simpa [env_bind, env_types] using he hcf
    exact Oracle.Det.params_cons (has_plain hD h0 he hk h) (has_fields hD h0 he' hks hr)
termination_by (sizeOf vs, sizeOf fields)
decreasing_by
  all_goals (try subst_vars); all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; simp <;> omega)
end

mutual
/-- Values of kinds of `KTA` are of the types of the kinds. -/
theorem has_typed {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hD : DataArgs Ps S Tg D Cf)
    (he : Cf → env_types env = []) :
    ∀ {k : LK} {T : Ty}, KTA Tg D k T → ∀ {v : Value}, Has S.kinds (TypedCd O Ps env Tg) k v →
      O.Det (.has_type Ps env v T) true
  | _, _, .int, _, .int _ => Oracle.Det.int
  | _, _, .bool, _, .bool _ => Oracle.Det.bool
  | _, _, .unit, _, .unit => Oracle.Det.leaf fun _ _ => rfl
  | _, _, .char, _, .char h => Oracle.Det.leaf fun _ _ => by
    simp [Oracle.rhsWith, prim_has_type, h.1, h.2]
  | _, _, .real, _, .real h => Oracle.Det.leaf fun _ _ => by
    simp [Oracle.rhsWith, prim_has_type, h.1, h.2]
  | _, _, .bv, _, .bv h => Oracle.Det.leaf fun _ _ => by
    simp [Oracle.rhsWith, prim_has_type, h.2.1, FpRange.pow2_eq_pow _ _ rfl (Int.le_of_lt h.1), h.2.2]
  | _, _, .rm, _, .rm _ => Oracle.Det.leaf fun _ _ => rfl
  | _, _, .code hg, _, .code ⟨T, hT, hw, ht⟩ => by
    rw [hg] at hT
    cases hT
    exact hO.det_true hw ht
  | _, _, .data hs, _, h => has_plain hO hD he he (.data hs) h
  | _, _, .tuple hs, _, h => by
    cases h with
    | tupleNil =>
      have hd := have_typed hD he (env := env) hs (.tupleNil (T := S.kinds) (Cd := TypedCd O Ps env Tg))
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]
    | tupleCons h1 h2 =>
      have hd := have_typed hD he (env := env) hs (.tupleCons h1 h2)
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]

/-- Arguments of kinds of `KTA` are of the types of the kinds. -/
theorem have_typed {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hD : DataArgs Ps S Tg D Cf)
    (he : Cf → env_types env = []) :
    ∀ {ks : List LK} {As : List Ty}, KTAs Tg D ks As → ∀ {vs : List Value},
      Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) →
      O.Det (.have_types Ps env vs As) true
  | _, _, .nil, _, .tupleNil => Oracle.Det.have_types_nil
  | _, _, .cons hk hks, _, .tupleCons h hr =>
    Oracle.Det.have_types_cons (has_typed hD he hk h) (have_typed hD he hks hr)
end

/-- Where the parameters of the types of the dispatchers are of types of their kinds without
refinements, the applications through the dispatchers of the closures of their types are typed
on all arguments of their kinds. -/
theorem appTyped_plain {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Cf : Prop} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Cf) (hDA : DataArgs Ps S Tg D Cf)
    (he : Cf → env_types env = [])
    (hK : ∀ g ks k, S.apps g = some (ks, k) → ∃ As B, Tg g = some (.FunctionType As B) ∧
      KTAs Tg D ks As ∧ KT Tg D k B) :
    AppTyped O Ps S C (TypedCd O Ps env Tg) anyDom := by
  intro g ks k hg w hw vs hvs _ fuel r hr
  obtain ⟨As, B, hT, hks, hk⟩ := hK g ks k hg
  refine appTyped_dom hO hF hA hTW hD he (fun g' ks' k' hg' As' B' hT' => ?_) g ks k hg w hw vs hvs
    ⟨As, B, hT, hO.det (have_typed hO hDA he hks hvs)⟩ fuel r hr
  obtain ⟨As2, B2, hT2, -, hk2⟩ := hK g' ks' k' hg'
  rw [hT'] at hT2
  cases hT2
  exact hk2

end

end Inox.Lowered
