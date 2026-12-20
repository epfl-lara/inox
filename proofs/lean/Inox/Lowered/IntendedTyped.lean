/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Intended
import Inox.Lowered.TypedApply
import Inox.BoundTyping
import Inox.Truth

namespace Inox.Lowered

open Inox.Semantics
open Inox.Local (noS tsubst tsubsts tpFree tpFrees tsubst_noS tsubsts_noS tsubst_free
  tsubsts_free tpFree_ground tpFrees_ground lookup_type_size ERs ERsb ground_closed)

/-!
# The applications through the dispatchers are typed

The function values of the code kind of a dispatcher `g` are the closures of the function type
`Tg g` of the input that `g` applies (`TypedCd`). Applied to arguments of the types of the
parameters of `Tg g`, they give results of its result type (`typed_apply`), which are of the
kind of the dispatcher's result where that kind is the one of the type (`KT`), and have lowerings
where every closure has a code (`appTyped_dom`). A value of an application of the evaluator of the
proofs is one of the semantics (`Inox.Truth.fapply_sound_guarded`), so no purity of the closures is
needed. The domain typing comes from the guards of the
query, so the theorem is about the arguments of the domain `typedDom`. Where the parameters are
of types without refinements whose values are those of their kinds (`KTA`), the kinds give the
domain typing, and the applications are typed on all arguments of their kinds
(`appTyped_plain`). Values of datatypes are of the kinds of their constructors where these hold no
function values other than those of code kinds of closed types (`KP`, `KPA`): the lowered
constructors of the datatypes `D` are those of the input at the ground type arguments `Ta`, with
fields of these kinds (`DataKinds`, `DataArgs`). Typings at closed types read neither the values
nor the types that environments bind (`Inox.Local.det_has_type_closed`), so these theorems hold
in any environment, type bindings included.

The datatypes may be generic: the fields of `s` are typed where its type parameters are bound to
the type arguments of the type, and their kinds are those where the type parameters stand for the
types `Ta s` (`KP` at `bindS tparams (Ta s)`). A type parameter is typed at the type that it is
bound to, under the bindings of that type, so the kinds follow the chains of bindings (`ER`): the
type arguments of a field of a datatype, such as `List[A]` in a field of `List[A]`, stand for
ground types under the bindings of the field (`er_bind`, `resolve_er`), and their kinds are those
of these types (`kp_transfer`). Function values of fields typed at function types that mention
type parameters, such as `A => Int` in a field of `Box[A]`, are typed at the closed types that
these stand for (`Inox.Local.det_has_type_bound`), so `KP` gives them the code kinds of those
types; back the other way, values of these closed types are of the function types of the fields
(`Inox.Local.det_has_type_unbound`), so the argument kinds `KPA` give them the same code kinds.
-/

variable {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}

/-- The function values of the code kind of `g`: the values of the type `Tg g`. -/
def TypedCd (O : Oracle) (Ps : Program) (env : Env) (Tg : Id → Option Ty) : Id → Value → Prop :=
  fun g w => ∃ T, Tg g = some T ∧ Typed O Ps env w T

/-- The kind `e` of elements, keys or values is the kind of the values of the type `U`. -/
inductive KE (D : Id → Prop) (Ta : Id → List Ty) : EK → Ty → Prop where
  | int : KE D Ta (.prim .int) .IntegerType
  | bool : KE D Ta (.prim .bool) .BooleanType
  | real : KE D Ta (.prim .real) .RealType
  | bv {s : Bool} {w : Int} (hw : 0 < w) : KE D Ta (.prim (.bv s w)) (.BVType s w)
  | data {s : Id} (h : D s) (hg : Inox.Local.tysGround (Ta s) = true) :
      KE D Ta (.data s) (.ADTType s (Ta s))
  | set {e : EK} {U : Ty} (h : KE D Ta e U) : KE D Ta (.set e) (.SetType U)
  | ref {e : EK} {U : Ty} {x : Id} {p : Expr} (h : KE D Ta e U) :
      KE D Ta e (.RefinementType x U p)

mutual
/-- The kind `k` of results is the kind of the values of the type `T`. -/
inductive KT (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) : LK → Ty → Prop where
  | int : KT Tg D Ta .int .IntegerType
  | bool : KT Tg D Ta .bool .BooleanType
  | unit : KT Tg D Ta .unit .UnitType
  | char : KT Tg D Ta .char .CharType
  | real : KT Tg D Ta .real .RealType
  | bv {s : Bool} {w : Int} (hw : 0 < w) : KT Tg D Ta (.bv s w) (.BVType s w)
  | rm : KT Tg D Ta .rm .RoundingModeType
  | code {g : Id} {T : Ty} (h : Tg g = some T) : KT Tg D Ta (.code g) T
  | data {s : Id} (h : D s) (hg : Inox.Local.tysGround (Ta s) = true) :
      KT Tg D Ta (.data s) (.ADTType s (Ta s))
  | tuple {ks : List LK} {Ts : List Ty} (h : KTs Tg D Ta ks Ts) : KT Tg D Ta (.tuple ks) (.TupleType Ts)
  | ref {k : LK} {U : Ty} {x : Id} {p : Expr} (h : KT Tg D Ta k U) :
      KT Tg D Ta k (.RefinementType x U p)
  | set {e : EK} {U : Ty} (h : KE D Ta e U) : KT Tg D Ta (.set e) (.SetType U)
  | map {a b : EK} {U W : Ty} (ha : KE D Ta a U) (hb : KE D Ta b W) :
      KT Tg D Ta (.map a b) (.MapType U W)
/-- `KT` of each kind. -/
inductive KTs (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) : List LK → List Ty → Prop where
  | nil : KTs Tg D Ta [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KT Tg D Ta k T) (hs : KTs Tg D Ta ks Ts) :
      KTs Tg D Ta (k :: ks) (T :: Ts)
end

mutual
/-- The kind `k` of arguments is that of the values of the type `T`, without refinements. -/
inductive KTA (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) : LK → Ty → Prop where
  | int : KTA Tg D Ta .int .IntegerType
  | bool : KTA Tg D Ta .bool .BooleanType
  | unit : KTA Tg D Ta .unit .UnitType
  | char : KTA Tg D Ta .char .CharType
  | real : KTA Tg D Ta .real .RealType
  | bv {s : Bool} {w : Int} : KTA Tg D Ta (.bv s w) (.BVType s w)
  | rm : KTA Tg D Ta .rm .RoundingModeType
  | code {g : Id} {T : Ty} (h : Tg g = some T) : KTA Tg D Ta (.code g) T
  | data {s : Id} (h : D s) (hg : Inox.Local.tysGround (Ta s) = true) :
      KTA Tg D Ta (.data s) (.ADTType s (Ta s))
  | tuple {ks : List LK} {Ts : List Ty} (h : KTAs Tg D Ta ks Ts) : KTA Tg D Ta (.tuple ks) (.TupleType Ts)
/-- `KTA` of each kind. -/
inductive KTAs (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) : List LK → List Ty → Prop where
  | nil : KTAs Tg D Ta [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KTA Tg D Ta k T) (hs : KTAs Tg D Ta ks Ts) :
      KTAs Tg D Ta (k :: ks) (T :: Ts)
end

/-- The types `us` bound to the type parameters `ids`, as `bind_types` binds them. -/
def bindS : List Id → List Ty → Id → Option Ty
  | x :: xs, u :: us, y => if y = x then some u else bindS xs us y
  | _, _, _ => none

mutual
/-- The kind `k` is that of the values of the type `T`, where the type parameters that `σ` binds
stand for its types, which hold function values only of code kinds of types that stand for
types without free variables: values of the datatypes `D` at their type arguments `Ta`, which are
of the kinds of their constructors (`DataKinds`). -/
inductive KP (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) :
    (Id → Option Ty) → LK → Ty → Prop where
  | int {σ} : KP Tg D Ta σ .int .IntegerType
  | bool {σ} : KP Tg D Ta σ .bool .BooleanType
  | unit {σ} : KP Tg D Ta σ .unit .UnitType
  | char {σ} : KP Tg D Ta σ .char .CharType
  | real {σ} : KP Tg D Ta σ .real .RealType
  | bv {σ} {s : Bool} {w : Int} (hw : 0 < w) : KP Tg D Ta σ (.bv s w) (.BVType s w)
  | rm {σ} : KP Tg D Ta σ .rm .RoundingModeType
  /-- values of the datatype `s`, at type arguments that stand for its own -/
  | data {σ} {s : Id} {args : List Ty} (h : D s) (ha : tsubsts σ args = Ta s)
      (hg : Inox.Local.tysGround (Ta s) = true) : KP Tg D Ta σ (.data s) (.ADTType s args)
  /-- function values of the code kind of `g`, of a type that stands for a closed type -/
  | code {σ} {g : Id} {As : List Ty} {B : Ty} {T : Ty} (h : Tg g = some (.FunctionType As B))
      (hs : tsubst σ T = .FunctionType As B)
      (hc : Inox.Local.tyClosed (.FunctionType As B) = true) : KP Tg D Ta σ (.code g) T
  /-- values of the type that a type parameter stands for -/
  | tparam {σ} {x : Id} {u : Ty} {k : LK} (h : σ x = some u) (hk : KP Tg D Ta noS k u) :
      KP Tg D Ta σ k (.TypeParameter x)
  | tuple {σ} {ks : List LK} {Ts : List Ty} (h : KPs Tg D Ta σ ks Ts) :
      KP Tg D Ta σ (.tuple ks) (.TupleType Ts)
  | ref {σ} {k : LK} {U : Ty} {x : Id} {p : Expr} (h : KP Tg D Ta σ k U) :
      KP Tg D Ta σ k (.RefinementType x U p)
/-- `KP` of each kind. -/
inductive KPs (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) :
    (Id → Option Ty) → List LK → List Ty → Prop where
  | nil {σ} : KPs Tg D Ta σ [] []
  | cons {σ} {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KP Tg D Ta σ k T)
      (hs : KPs Tg D Ta σ ks Ts) : KPs Tg D Ta σ (k :: ks) (T :: Ts)
end

/-- `KP` of the kind of each field, at the type of its parameter. -/
def KPf (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) (σ : Id → Option Ty) :
    List LK → List Param → Prop
  | [], [] => True
  | k :: ks, .Param _ t :: ps => KP Tg D Ta σ k t ∧ KPf Tg D Ta σ ks ps
  | _, _ => False

/-- The datatypes `D` are datatypes of the input, at ground type arguments `Ta`, whose
constructors are lowered with these type arguments, without refinements, and with fields of
kinds of `KP` at their types, where the type parameters of the datatype stand for its type
arguments. -/
def DataKinds (Ps : Program) (S : LSig) (Tg : Id → Option Ty) (D : Id → Prop)
    (Ta : Id → List Ty) : Prop :=
  match Ps with
  | .Program _ cs ss _ _ _ => ∀ s, D s → ∃ s3 tparams inv eqf,
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) ∧ ∀ c c1 fields,
      lookup_ctor cs c = .Ok (.Constructor c1 s fields) →
      ∃ ks c', S.kinds c = some (s, erase_all (Ta s), ks) ∧ S.ctors c = some c' ∧
        KPf Tg D Ta (bindS tparams (Ta s)) ks fields

mutual
/-- The kind `k` of arguments is that of the values of the type `T`, without refinements, where
the type parameters that `σ` binds stand for its types, which hold function values only of code
kinds of types that stand for types without free variables: values of the datatypes `D` at their
type arguments `Ta` (`DataArgs`). -/
inductive KPA (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) :
    (Id → Option Ty) → LK → Ty → Prop where
  | int {σ} : KPA Tg D Ta σ .int .IntegerType
  | bool {σ} : KPA Tg D Ta σ .bool .BooleanType
  | unit {σ} : KPA Tg D Ta σ .unit .UnitType
  | char {σ} : KPA Tg D Ta σ .char .CharType
  | real {σ} : KPA Tg D Ta σ .real .RealType
  | bv {σ} {s : Bool} {w : Int} : KPA Tg D Ta σ (.bv s w) (.BVType s w)
  | rm {σ} : KPA Tg D Ta σ .rm .RoundingModeType
  /-- values of the datatype `s`, at type arguments that stand for its own -/
  | data {σ} {s : Id} {args : List Ty} (h : D s) (ha : tsubsts σ args = Ta s)
      (hg : Inox.Local.tysGround (Ta s) = true) : KPA Tg D Ta σ (.data s) (.ADTType s args)
  /-- function values of the code kind of `g`, of a type that stands for a closed type -/
  | code {σ} {g : Id} {As : List Ty} {B : Ty} {T : Ty} (h : Tg g = some (.FunctionType As B))
      (hs : tsubst σ T = .FunctionType As B)
      (hc : Inox.Local.tyClosed (.FunctionType As B) = true) : KPA Tg D Ta σ (.code g) T
  /-- values of the type that a type parameter stands for -/
  | tparam {σ} {x : Id} {u : Ty} {k : LK} (h : σ x = some u) (hk : KPA Tg D Ta noS k u) :
      KPA Tg D Ta σ k (.TypeParameter x)
  | tuple {σ} {ks : List LK} {Ts : List Ty} (h : KPAs Tg D Ta σ ks Ts) :
      KPA Tg D Ta σ (.tuple ks) (.TupleType Ts)
/-- `KPA` of each kind. -/
inductive KPAs (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) :
    (Id → Option Ty) → List LK → List Ty → Prop where
  | nil {σ} : KPAs Tg D Ta σ [] []
  | cons {σ} {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KPA Tg D Ta σ k T)
      (hs : KPAs Tg D Ta σ ks Ts) : KPAs Tg D Ta σ (k :: ks) (T :: Ts)
end

/-- `KPA` of the kind of each field, at the type of its parameter. -/
def KPAf (Tg : Id → Option Ty) (D : Id → Prop) (Ta : Id → List Ty) (σ : Id → Option Ty) :
    List LK → List Param → Prop
  | [], [] => True
  | k :: ks, .Param _ t :: ps => KPA Tg D Ta σ k t ∧ KPAf Tg D Ta σ ks ps
  | _, _ => False

/-- The lowered constructors of the datatypes `D` are of the type arguments `Ta`, without
refinements, constructors of their datatypes in the input, which have no invariants, with fields
of kinds of `KPA` at their types, where the type parameters of the datatype stand for its type
arguments. -/
def DataArgs (Ps : Program) (S : LSig) (Tg : Id → Option Ty) (D : Id → Prop)
    (Ta : Id → List Ty) : Prop :=
  match Ps with
  | .Program _ cs ss _ _ _ => ∀ s, D s → ∀ c tps ks, S.kinds c = some (s, tps, ks) →
      tps = erase_all (Ta s) ∧ ∃ c1 fields s3 tparams eqf,
        lookup_ctor cs c = .Ok (.Constructor c1 s fields) ∧
        lookup_sort ss s = .Ok (.Sort s3 tparams none eqf) ∧
        KPAf Tg D Ta (bindS tparams (Ta s)) ks fields

mutual
/-- The type parameters that `σ` binds are bound in the types `tenv` to types that resolve to
their types, under types of their own where the type parameters that some `σ'` binds stand for
their types, and whose kinds of `R` are those of their types. -/
inductive ER (O : Oracle) (R : (Id → Option Ty) → LK → Ty → Prop) :
    (Id → Option Ty) → List TypeBinding → Prop where
  | mk {σ : Id → Option Ty} {tenv : List TypeBinding}
      (h : ∀ x u, σ x = some u → ERb O R tenv x u) : ER O R σ tenv
/-- The type parameter `x` is bound in the types `tenv` to a type that resolves to `u`, under
types of its own where the type parameters that some `σ'` binds stand for their types, and whose
kinds of `R` are those of `u`. -/
inductive ERb (O : Oracle) (R : (Id → Option Ty) → LK → Ty → Prop) :
    List TypeBinding → Id → Ty → Prop where
  | mk {tenv : List TypeBinding} {x : Id} {u : Ty} {y : Id} {t : Ty} {uenv : List TypeBinding}
      {σ' : Id → Option Ty} (hl : lookup_type tenv x = some (.TypeBinding y t uenv))
      (hE : ER O R σ' uenv) (hr : O.resolve uenv t = u) (hs : tsubst σ' t = u)
      (ht : ∀ k, R noS k u → R σ' k t) : ERb O R tenv x u
end

/-! ## Substitutions -/

section ER
variable {O : Oracle} {R : (Id → Option Ty) → LK → Ty → Prop}

theorem tysGround_cons {t : Ty} {ts : List Ty} (h : Inox.Local.tysGround (t :: ts) = true) :
    Inox.Local.tyGround t = true ∧ Inox.Local.tysGround ts = true := by
  simpa [Inox.Local.tysGround] using h

theorem er_noS (tenv : List TypeBinding) : ER O R noS tenv :=
  .mk fun x u h => by simp [noS] at h

/-- The chains of bindings of `ER` are those of `Inox.Local.ERs`. -/
theorem er_ers : ∀ {tenv : List TypeBinding} {σ : Id → Option Ty}, ER O R σ tenv → ERs σ tenv
  | tenv, σ, .mk h => .mk fun x u hx =>
    match h x u hx with
    | @ERb.mk _ _ _ _ _ y t uenv σ' hl hE _ hs _ =>
      have := lookup_type_size hl
      .mk hl (er_ers hE) hs
termination_by tenv => sizeOf tenv

variable (hO : O.Sound)
include hO

mutual
/-- Types whose type parameters stand for ground types resolve to these types. -/
theorem resolve_er {σ : Id → Option Ty} {tenv : List TypeBinding} (hE : ER O R σ tenv) :
    ∀ {t : Ty}, Inox.Local.tyGround (tsubst σ t) = true → O.resolve tenv t = tsubst σ t
  | .TypeParameter x, h => by
    simp only [tsubst] at h ⊢
    split at h
    · next u hx =>
      obtain ⟨hE⟩ := hE
      obtain ⟨hl, -, hr, -, -⟩ := hE x u hx
      rw [hO.resolve]; simp only [hl]; exact hr
    · simp [Inox.Local.tyGround] at h
  | .TupleType ts, h => by
    simp only [tsubst, Inox.Local.tyGround] at h
    rw [hO.resolve]; simp [tsubst, resolve_all_er hE h]
  | .SetType u, h => by
    simp only [tsubst, Inox.Local.tyGround] at h
    rw [hO.resolve]; simp [tsubst, resolve_er hE h]
  | .BagType u, h => by
    simp only [tsubst, Inox.Local.tyGround] at h
    rw [hO.resolve]; simp [tsubst, resolve_er hE h]
  | .MapType u w, h => by
    simp only [tsubst, Inox.Local.tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [tsubst, resolve_er hE h.1, resolve_er hE h.2]
  | .FunctionType ts u, h => by
    simp only [tsubst, Inox.Local.tyGround, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [tsubst, resolve_all_er hE h.1, resolve_er hE h.2]
  | .ADTType s ts, h => by
    simp only [tsubst, Inox.Local.tyGround] at h
    rw [hO.resolve]; simp [tsubst, resolve_all_er hE h]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    rw [hO.resolve]; simp [tsubst]
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [tsubst, Inox.Local.tyGround] at h
/-- `resolve_er` of each type. -/
theorem resolve_all_er {σ : Id → Option Ty} {tenv : List TypeBinding} (hE : ER O R σ tenv) :
    ∀ {ts : List Ty}, Inox.Local.tysGround (tsubsts σ ts) = true →
      O.resolve_all tenv ts = tsubsts σ ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    simp only [tsubsts, Inox.Local.tysGround, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp [tsubsts, resolve_er hE h.1, resolve_all_er hE h.2]
end

/-- The types of the fields of a datatype at type arguments that stand for ground types `us`:
its type parameters stand for `us`. -/
theorem er_bind {σ : Id → Option Ty} {tenv : List TypeBinding} (hE : ER O R σ tenv) :
    ∀ {ids : List Id} {args us : List Ty}, tsubsts σ args = us →
      Inox.Local.tysGround us = true → (∀ a ∈ args, ∀ k, R noS k (tsubst σ a) → R σ k a) →
      ER O R (bindS ids us) (bind_types ids args tenv)
  | [], _, _, _, _, _ => .mk fun x u h => by simp [bindS] at h
  | _ :: _, [], us, hs, _, _ => .mk fun x u h => by
    simp only [tsubsts] at hs; subst hs; simp [bindS] at h
  | z :: ids, a :: args, us, hs, hg, ht => by
    simp only [tsubsts] at hs
    subst hs
    obtain ⟨hg1, hg2⟩ := tysGround_cons hg
    obtain ⟨hrest⟩ := er_bind hE (ids := ids) (args := args) rfl hg2
      (fun a' ha' => ht a' (List.mem_cons_of_mem _ ha'))
    refine .mk fun x u hx => ?_
    simp only [bindS] at hx
    split at hx
    · next hxz =>
      cases hx
      subst hxz
      exact .mk (y := x) (t := a) (uenv := tenv) (σ' := σ) (by simp [bind_types, lookup_type]) hE
        (resolve_er hO hE hg1) rfl (ht a (List.mem_cons_self ..))
    · next hxz =>
      have hl' : lookup_type (bind_types (z :: ids) (a :: args) tenv) x =
          lookup_type (bind_types ids args tenv) x := by simp [bind_types, lookup_type, hxz]
      obtain ⟨hl, h1, h2, h3, h4⟩ := hrest x u hx
      exact .mk (hl' ▸ hl) h1 h2 h3 h4

end ER


/-! ## The kinds where type parameters stand for types -/

section Transfer
variable {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty}

theorem tsubst_closed (σ : Id → Option Ty) {T : Ty} (h : Inox.Local.tyClosed T = true) :
    tsubst σ T = T :=
  tsubst_free σ (tpFree_ground (ground_closed h))

mutual
/-- The kinds of ground types are theirs whatever the type parameters stand for. -/
theorem kp_weaken {σ : Id → Option Ty} : ∀ {k : LK} {T : Ty}, KP Tg D Ta noS k T →
    KP Tg D Ta σ k T
  | _, _, .int => .int
  | _, _, .bool => .bool
  | _, _, .unit => .unit
  | _, _, .char => .char
  | _, _, .real => .real
  | _, _, .bv hw => .bv hw
  | _, _, .rm => .rm
  | _, _, .data h ha hg => by
    rw [tsubsts_noS] at ha
    subst ha
    exact .data h (tsubsts_free σ (tpFrees_ground hg)) hg
  | _, _, .code h hs hc => by
    rw [tsubst_noS] at hs
    subst hs
    exact .code h (tsubst_closed σ hc) hc
  | _, _, .tparam h _ => by simp [noS] at h
  | _, _, .tuple hs => .tuple (kps_weaken hs)
  | _, _, .ref h => .ref (kp_weaken h)
/-- `kp_weaken` of each kind. -/
theorem kps_weaken {σ : Id → Option Ty} : ∀ {ks : List LK} {Ts : List Ty},
    KPs Tg D Ta noS ks Ts → KPs Tg D Ta σ ks Ts
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (kp_weaken h) (kps_weaken hs)
end

mutual
/-- The kinds of a type where its type parameters stand for the types that `σ` binds are those of
the type with these types in their place. -/
theorem kp_transfer {σ : Id → Option Ty} : ∀ {a : Ty} {k : LK},
    KP Tg D Ta noS k (tsubst σ a) → KP Tg D Ta σ k a
  | .TypeParameter x, k, hk => by
    cases hx : σ x with
    | some u => simp only [tsubst, hx] at hk; exact .tparam hx hk
    | none =>
      simp only [tsubst, hx] at hk
      cases hk with
      | tparam h _ => simp [noS] at h
      | code _ hs _ => simp [tsubst_noS] at hs
  | .TupleType ts, _, hk => by
    have hk' := hk
    simp only [tsubst] at hk'
    cases hk' with
    | tuple hs => exact .tuple (kps_transfer hs)
    | code h hs hc => exact .code h (by rw [tsubst_noS] at hs; simpa [tsubst] using hs) hc
  | .ADTType s ts, _, hk => by
    have hk' := hk
    simp only [tsubst] at hk'
    cases hk' with
    | data h ha hg => rw [tsubsts_noS] at ha; exact .data h ha hg
    | code h hs hc => exact .code h (by rw [tsubst_noS] at hs; simpa [tsubst] using hs) hc
  | .FunctionType ts u, _, hk => by
    have hk' := hk
    simp only [tsubst] at hk'
    cases hk' with
    | code h hs hc => exact .code h (by rw [tsubst_noS] at hs; simpa [tsubst] using hs) hc
  | .SetType _, _, hk | .BagType _, _, hk | .MapType _ _, _, hk => by
    have hk' := hk
    simp only [tsubst] at hk'
    cases hk' with
    | code h hs hc => exact .code h (by rw [tsubst_noS] at hs; simpa [tsubst] using hs) hc
  | .IntegerType, _, hk | .BooleanType, _, hk | .UnitType, _, hk
  | .CharType, _, hk | .RealType, _, hk | .StringType, _, hk
  | .BVType _ _, _, hk | .FPType _ _, _, hk | .RoundingModeType, _, hk
  | .RefinementType _ _ _, _, hk | .PropType, _, hk | .PiType _ _, _, hk
  | .SigmaType _ _, _, hk => by
    simp only [tsubst] at hk; exact kp_weaken hk
/-- `kp_transfer` of each kind. -/
theorem kps_transfer {σ : Id → Option Ty} : ∀ {ts : List Ty} {ks : List LK},
    KPs Tg D Ta noS ks (tsubsts σ ts) → KPs Tg D Ta σ ks ts
  | [], _, hk => by simp only [tsubsts] at hk; cases hk; exact .nil
  | t :: ts, _, hk => by
    simp only [tsubsts] at hk
    cases hk with
    | cons h hs => exact .cons (kp_transfer h) (kps_transfer hs)
end

mutual
/-- The kinds of ground types are theirs whatever the type parameters stand for. -/
theorem kpa_weaken {σ : Id → Option Ty} : ∀ {k : LK} {T : Ty}, KPA Tg D Ta noS k T →
    KPA Tg D Ta σ k T
  | _, _, .int => .int
  | _, _, .bool => .bool
  | _, _, .unit => .unit
  | _, _, .char => .char
  | _, _, .real => .real
  | _, _, .bv => .bv
  | _, _, .rm => .rm
  | _, _, .data h ha hg => by
    rw [tsubsts_noS] at ha
    subst ha
    exact .data h (tsubsts_free σ (tpFrees_ground hg)) hg
  | _, _, .code h hs hc => by
    rw [tsubst_noS] at hs
    subst hs
    exact .code h (tsubst_closed σ hc) hc
  | _, _, .tparam h _ => by simp [noS] at h
  | _, _, .tuple hs => .tuple (kpas_weaken hs)
/-- `kpa_weaken` of each kind. -/
theorem kpas_weaken {σ : Id → Option Ty} : ∀ {ks : List LK} {Ts : List Ty},
    KPAs Tg D Ta noS ks Ts → KPAs Tg D Ta σ ks Ts
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (kpa_weaken h) (kpas_weaken hs)
end

mutual
/-- `kp_transfer` for the kinds of arguments. -/
theorem kpa_transfer {σ : Id → Option Ty} : ∀ {a : Ty} {k : LK},
    KPA Tg D Ta noS k (tsubst σ a) → KPA Tg D Ta σ k a
  | .TypeParameter x, k, hk => by
    cases hx : σ x with
    | some u => simp only [tsubst, hx] at hk; exact .tparam hx hk
    | none =>
      simp only [tsubst, hx] at hk
      cases hk with
      | tparam h _ => simp [noS] at h
      | code _ hs _ => simp [tsubst_noS] at hs
  | .TupleType ts, _, hk => by
    have hk' := hk
    simp only [tsubst] at hk'
    cases hk' with
    | tuple hs => exact .tuple (kpas_transfer hs)
    | code h hs hc => exact .code h (by rw [tsubst_noS] at hs; simpa [tsubst] using hs) hc
  | .ADTType s ts, _, hk => by
    have hk' := hk
    simp only [tsubst] at hk'
    cases hk' with
    | data h ha hg => rw [tsubsts_noS] at ha; exact .data h ha hg
    | code h hs hc => exact .code h (by rw [tsubst_noS] at hs; simpa [tsubst] using hs) hc
  | .FunctionType ts u, _, hk => by
    have hk' := hk
    simp only [tsubst] at hk'
    cases hk' with
    | code h hs hc => exact .code h (by rw [tsubst_noS] at hs; simpa [tsubst] using hs) hc
  | .SetType _, _, hk | .BagType _, _, hk | .MapType _ _, _, hk => by
    have hk' := hk
    simp only [tsubst] at hk'
    cases hk' with
    | code h hs hc => exact .code h (by rw [tsubst_noS] at hs; simpa [tsubst] using hs) hc
  | .IntegerType, _, hk | .BooleanType, _, hk | .UnitType, _, hk
  | .CharType, _, hk | .RealType, _, hk | .StringType, _, hk
  | .BVType _ _, _, hk | .FPType _ _, _, hk | .RoundingModeType, _, hk
  | .RefinementType _ _ _, _, hk | .PropType, _, hk | .PiType _ _, _, hk
  | .SigmaType _ _, _, hk => by
    simp only [tsubst] at hk; exact kpa_weaken hk
/-- `kpa_transfer` of each kind. -/
theorem kpas_transfer {σ : Id → Option Ty} : ∀ {ts : List Ty} {ks : List LK},
    KPAs Tg D Ta noS ks (tsubsts σ ts) → KPAs Tg D Ta σ ks ts
  | [], _, hk => by simp only [tsubsts] at hk; cases hk; exact .nil
  | t :: ts, _, hk => by
    simp only [tsubsts] at hk
    cases hk with
    | cons h hs => exact .cons (kpa_transfer h) (kpas_transfer hs)
end

/-- `kp_transfer` of the type arguments of a datatype. -/
theorem kp_transfers {σ : Id → Option Ty} (args : List Ty) :
    ∀ a ∈ args, ∀ k, KP Tg D Ta noS k (tsubst σ a) → KP Tg D Ta σ k a :=
  fun _ _ _ hk => kp_transfer hk

/-- `kpa_transfer` of the type arguments of a datatype. -/
theorem kpa_transfers {σ : Id → Option Ty} (args : List Ty) :
    ∀ a ∈ args, ∀ k, KPA Tg D Ta noS k (tsubst σ a) → KPA Tg D Ta σ k a :=
  fun _ _ _ hk => kpa_transfer hk

end Transfer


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

omit hO in
theorem env_types_bind (env : Env) (x : Id) (v : Value) :
    env_types (env_bind env x v) = env_types env := by
  cases env; rfl

/-- A typed value of a datatype `s` of `D` is a construction of a lowered constructor of `s`, of
the resolved type arguments, of fields typed at the parameters of the constructor, in the types
where the type parameters of `s` are bound to the type arguments. -/
theorem typed_adt {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty}
    (hD : DataKinds Ps S Tg D Ta) {env : Env} {r : Value} {s : Id} {args : List Ty} (hs : D s)
    (h : Typed O Ps env r (.ADTType s args)) :
    ∃ c vs ks c' fields tparams, r = .ADTV c (erase_all (O.resolve_all (env_types env) args)) vs ∧
      S.kinds c = some (s, erase_all (Ta s), ks) ∧ S.ctors c = some c' ∧
      KPf Tg D Ta (bindS tparams (Ta s)) ks fields ∧
      O.WF (.params_have_types Ps (.Env (bind_types tparams args (env_types env)) []) vs fields) ∧
      O.params_have_types Ps (.Env (bind_types tparams args (env_types env)) []) vs fields =
        true := by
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
        obtain ⟨s4, tparams', inv', eqf', hss', hD'⟩ := hD s hs
        rw [hss] at hss'
        cases hss'
        obtain ⟨ks, c', hk, hc', hf⟩ := hD' c c1 fields hc
        have hpw := hO.wf_adt_params hw ht hc hss
        have hp := ht
        rw [hO.has_type _ _ _ _ hw] at hp
        simp only [hc, hss, Bool.and_eq_true, decide_eq_true_eq] at hp
        subst htps
        exact ⟨c, vs, ks, c', fields, tparams, rfl, hk, hc', hf, hpw, hp.2.1⟩
      · simp at ht'
    · simp at ht'
  | _ => simp at ht'

/-- A typed value at a type parameter is typed at the type it is bound to. -/
theorem typed_tparam {env : Env} {r : Value} {x y : Id} {t : Ty} {uenv : List TypeBinding}
    (hl : lookup_type (env_types env) x = some (.TypeBinding y t uenv))
    (h : Typed O Ps env r (.TypeParameter x)) : Typed O Ps (.Env uenv []) r t := by
  obtain ⟨hw, ht⟩ := h
  have ht' := ht
  rw [hO.has_type _ _ _ _ hw] at ht'
  simp only [hl] at ht'
  exact ⟨let ⟨β, d⟩ := hw; ⟨β, d.of_rhs fun qa => (Oracle.rhsWith_tparam qa hl).symm⟩, ht'⟩

mutual
/-- A typed value of a type of the kind `k` of `KP` is of that kind and has a lowering, whatever
the function values of the codes are. -/
theorem typed_plain {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Ta) {env0 : Env}
    {σ : Id → Option Ty} {k : LK} {T : Ty} {env : Env} {r : Value}
    (hE : ER O (KP Tg D Ta) σ (env_types env)) (hk : KP Tg D Ta σ k T)
    (h : Typed O Ps env r T) : Has S.kinds (TypedCd O Ps env0 Tg) k r ∧ ∃ r', VR S.ctors C r r' := by
  cases hk with
  | int =>
    obtain ⟨hw, ht⟩ := h
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.int _, _, .prim rfl⟩
  | bool =>
    obtain ⟨hw, ht⟩ := h
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.bool _, _, .prim rfl⟩
  | unit =>
    obtain ⟨hw, ht⟩ := h
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.unit, _, .prim rfl⟩
  | char =>
    obtain ⟨hw, ht⟩ := h
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.char ht, _, .prim rfl⟩
  | real =>
    obtain ⟨hw, ht⟩ := h
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.real ht, _, .prim rfl⟩
  | bv hw0 =>
    obtain ⟨hw, ht⟩ := h
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    obtain ⟨⟨rfl, rfl⟩, h0, h1⟩ := ht
    rw [FpRange.pow2_eq_pow _ _ rfl (Int.le_of_lt hw0)] at h1
    exact ⟨.bv ⟨hw0, h0, h1⟩, _, .prim rfl⟩
  | rm =>
    obtain ⟨hw, ht⟩ := h
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.rm _, _, .prim rfl⟩
  | @data _ s args hs ha hg =>
    obtain ⟨c, vs, ks, c', fields, tparams, hr, hk, hc', hkf, hpw, hp⟩ := typed_adt hO hD hs h
    have hE' := er_bind hO hE (ids := tparams) ha hg (kp_transfers args)
    obtain ⟨hh, vs', hv⟩ := typed_fields hF hA hTW hD (env0 := env0) hE' hkf hpw hp
    rw [resolve_all_er hO hE (by rw [ha]; exact hg), ha] at hr
    rw [hr]
    exact ⟨.data hk hh, .ADTV c' [] vs', .adt hc' hv⟩
  | tuple hs =>
    obtain ⟨vs, hr, hw', ht'⟩ := typed_tuple hO h
    obtain ⟨hh, vs', hv⟩ := typed_plains hF hA hTW hD hE hs hw' ht'
    rw [hr]
    exact ⟨hh, _, .tuple hv⟩
  | ref hk => exact typed_plain hF hA hTW hD hE hk (typed_refinement hO h).1
  | @tparam _ x u k hx hk0 =>
    obtain ⟨hE0⟩ := hE
    match hE0 x u hx with
    | @ERb.mk _ _ _ _ _ y t uenv σ' hl hE' _ _ htr =>
    have := lookup_type_size hl
    exact typed_plain hF hA hTW hD (env := .Env uenv []) hE' (htr k hk0) (typed_tparam hO hl h)
  | code hg hs hc =>
    obtain ⟨hw, ht⟩ := h
    obtain ⟨tenv, w⟩ := env
    obtain ⟨t0, w0⟩ := env0
    have hd := Inox.Local.det_has_type_bound hO (er_ers hE) (by rw [hs]; exact hc)
      (hO.det_true hw ht) t0 w0
    rw [hs] at hd
    obtain ⟨ps, b, e, hr⟩ := typed_fn_closure hO ⟨hd.wf, hO.det hd⟩
    obtain ⟨j, B', hj, hB⟩ := hA ps b e
    rw [hr] at hd ⊢
    exact ⟨.code ⟨_, hg, hd.wf, hO.det hd⟩, _, .code hj hB⟩
termination_by (sizeOf r, sizeOf (env_types env), sizeOf T)
decreasing_by
  all_goals (try subst_vars)
  all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [env_types]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp <;> omega)

/-- Typed values of types of the kinds `ks` of `KP` are of these kinds and have lowerings. -/
theorem typed_plains {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Ta) {env0 : Env}
    {σ : Id → Option Ty} {ks : List LK} {Ts : List Ty} {env : Env} {vs : List Value}
    (hE : ER O (KP Tg D Ta) σ (env_types env))
    (hk : KPs Tg D Ta σ ks Ts) (hw : O.WF (.have_types Ps env vs Ts))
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
      obtain ⟨h1, v', r1⟩ := typed_plain hF hA hTW hD hE hk ⟨hh, ht'.1⟩
      obtain ⟨h2, vs', r2⟩ := typed_plains hF hA hTW hD hE hs htl ht'.2
      exact ⟨.tupleCons h1 h2, v' :: vs', .cons r1 r2⟩
termination_by (sizeOf vs, sizeOf (env_types env), sizeOf Ts)
decreasing_by
  all_goals (try subst_vars)
  all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [env_types]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp <;> omega)

/-- Typed fields of parameters of types of the kinds `ks` of `KP` are of these kinds and have
lowerings. -/
theorem typed_fields {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Ta) {env0 : Env}
    {σ : Id → Option Ty} {ks : List LK} {fields : List Param} {env : Env} {vs : List Value}
    (hE : ER O (KP Tg D Ta) σ (env_types env))
    (hk : KPf Tg D Ta σ ks fields) (hw : O.WF (.params_have_types Ps env vs fields))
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
      have hE' : ER O (KP Tg D Ta) σ (env_types (env_bind env x v)) := by
        cases env; exact hE
      obtain ⟨h1, v', r1⟩ := typed_plain hF hA hTW hD hE hk ⟨hh, ht'.1⟩
      obtain ⟨h2, vs', r2⟩ := typed_fields hF hA hTW hD hE' hs htl ht'.2
      exact ⟨.tupleCons h1 h2, v' :: vs', .cons r1 r2⟩
termination_by (sizeOf vs, sizeOf (env_types env), sizeOf fields)
decreasing_by
  all_goals (try subst_vars)
  all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [env_types]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp <;> omega)
end



/-- The elements of a typed set are typed. -/
theorem typed_all {env : Env} {U : Ty} : ∀ {xs : List Value},
    O.WF (.all_have_type Ps env xs U) → O.all_have_type Ps env xs U = true →
    ∀ x ∈ xs, Typed O Ps env x U
  | [], _, _, _, hx => nomatch hx
  | v :: xs, hw, h, x, hx => by
    have h' := h
    rw [hO.all_have_type _ _ _ _ hw, Bool.and_eq_true] at h'
    have hw1 : O.WF (.has_type Ps env v U) :=
      hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])
    have hw2 : O.WF (.all_have_type Ps env xs U) :=
      hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hw1, h'.1⟩
    · exact typed_all hw2 h'.2 x hx

/-- The keys and the values of a typed map are typed. -/
theorem typed_entries {env : Env} {U W : Ty} : ∀ {xs : List MapEntry},
    O.WF (.map_has_type Ps env xs U W) → O.map_has_type Ps env xs U W = true →
    ∀ a b, MapEntry.MapEntry a b ∈ xs → Typed O Ps env a U ∧ Typed O Ps env b W
  | [], _, _, _, _, hx => nomatch hx
  | .MapEntry k w :: xs, hw, h, a, b, hx => by
    obtain ⟨hw1, hw2⟩ := hO.wf_map_head hw h
    have hw3 := hO.wf_map_tail hw h
    have h' := h
    rw [hO.map_has_type _ _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with e | hx
    · cases e; exact ⟨⟨hw1, h'.1.1⟩, ⟨hw2, h'.1.2⟩⟩
    · exact typed_entries hw3 h'.2 a b hx

omit hO in
/-- The kind of elements of a type is of the stored types of that type. -/
theorem ke_storedOk {D : Id → Prop} {Ta : Id → List Ty} :
    ∀ {e : EK} {U : Ty}, KE D Ta e U → e.StoredOk U
  | _, _, .int | _, _, .bool | _, _, .real | _, _, .bv _ => rfl
  | _, _, .data _ _ | _, _, .set _ => trivial
  | _, _, .ref h => by
    have := ke_storedOk h
    revert this; cases ‹EK› <;> simp [EK.StoredOk, erase]

theorem ke_storedOk_resolve {D : Id → Prop} {Ta : Id → List Ty} {e : EK} {U A : Ty}
    {tenv : List TypeBinding} (he : KE D Ta e U) (hA : erase A = erase (O.resolve tenv U)) :
    e.StoredOk A := by
  have := ke_storedOk he
  cases e with
  | prim p => exact hA.trans (erase_resolve_pk hO this)
  | _ => trivial

theorem ke_distinct {D : Id → Prop} {Ta : Id → List Ty} {e : EK} {U : Ty}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {xs : List Value}
    {fuel : Int} (_he : KE D Ta e U) (hx : ∀ x ∈ xs, Has T Cd e.lk x)
    (hd : distinct_values O Ps fuel xs = .Ok true) : e.Distinct xs := by
  cases e with
  | prim p => exact nodup_of_distinct_pk hO (fun x hx' => has_ek_pk (hx x hx')) hd
  | _ => trivial

/-- A typed set is a set of typed elements. -/
theorem typed_set {env : Env} {r : Value} {U : Ty} (h : Typed O Ps env r (.SetType U)) :
    ∃ A xs, r = .SetV A xs ∧ (∀ x ∈ xs, Typed O Ps env x U) ∧
      erase A = erase (O.resolve (env_types env) U) ∧
      ∃ fuel, distinct_values O Ps fuel xs = .Ok true := by
  obtain ⟨hw, ht⟩ := h
  have ht' := ht
  rw [hO.has_type _ _ _ _ hw] at ht'
  cases r <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true]
    at ht'
  rename_i A xs
  have hwa : O.WF (.all_have_type Ps env xs U) :=
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, ht'.1, ht'.2.1, ht'.2.2, ht])
  exact ⟨A, xs, rfl, typed_all hO hwa ht'.2.1, ht'.1, ht'.2.2⟩

/-- A typed map is a map of typed keys, values and default. -/
theorem typed_map {env : Env} {r : Value} {U W : Ty} (h : Typed O Ps env r (.MapType U W)) :
    ∃ A B xs d, r = .MapV A B xs d ∧ Typed O Ps env d W ∧
      (∀ a b, MapEntry.MapEntry a b ∈ xs → Typed O Ps env a U ∧ Typed O Ps env b W) ∧
      erase A = erase (O.resolve (env_types env) U) ∧
      erase B = erase (O.resolve (env_types env) W) ∧
      ∃ fuel, distinct_values O Ps fuel (map_keys xs) = .Ok true := by
  obtain ⟨hw, ht⟩ := h
  have ht' := ht
  rw [hO.has_type _ _ _ _ hw] at ht'
  cases r <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true]
    at ht'
  rename_i A B xs d
  have hwd : O.WF (.has_type Ps env d W) :=
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, ht'.1.1, ht'.1.2, ht'.2.1,
      ht'.2.2.1, ht'.2.2.2, ht])
  have hwm : O.WF (.map_has_type Ps env xs U W) :=
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, ht'.1.1, ht'.1.2, ht'.2.1,
      ht'.2.2.1, ht'.2.2.2, ht])
  exact ⟨A, B, xs, d, rfl, ⟨hwd, ht'.2.1⟩, typed_entries hO hwm ht'.2.2.1, ht'.1.1, ht'.1.2,
    ht'.2.2.2⟩

omit hO in
theorem pw_exists {R : Value → Value → Prop} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ x', R x x') → ∃ zs, Pw R xs zs
  | [], _ => ⟨[], trivial⟩
  | x :: xs, h => by
    obtain ⟨x', hx⟩ := h x (.head _)
    obtain ⟨zs, hz⟩ := pw_exists (fun y hy => h y (.tail _ hy))
    exact ⟨x' :: zs, hx, hz⟩

/-- A typed element of a type of the kind `e` is of that kind and has a lowering. -/
theorem typed_elem {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty}
    (hF : FunTys Tg) (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Ta) :
    ∀ {e : EK} {U : Ty}, KE D Ta e U → ∀ {r : Value}, Typed O Ps env r U →
      Has S.kinds (TypedCd O Ps env Tg) e.lk r ∧ ∃ r', VE S.ctors C e r r'
  | _, _, .int, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.int _, _, ⟨_, rfl⟩, rfl⟩
  | _, _, .bool, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.bool _, _, ⟨_, rfl⟩, rfl⟩
  | _, _, .real, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.real ht, _, ⟨_, _, rfl⟩, rfl⟩
  | _, _, .bv hw0, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    obtain ⟨⟨rfl, rfl⟩, h0, h1⟩ := ht
    rw [FpRange.pow2_eq_pow _ _ rfl (Int.le_of_lt hw0)] at h1
    exact ⟨.bv ⟨hw0, h0, h1⟩, _, ⟨_, rfl⟩, rfl⟩
  | _, _, .data hs hg, r, h => by
    obtain ⟨hh, r', hr⟩ := typed_plain hO hF hA hTW hD (er_noS _)
      (.data hs (tsubsts_noS _) hg) h
    exact ⟨hh, r', hr⟩
  | _, _, .set he, r, h => by
    obtain ⟨A, xs, rfl, hxs, hAe, fuel, hd⟩ := typed_set hO h
    have hx := fun x hx => typed_elem hF hA hTW hD he (hxs x hx)
    obtain ⟨zs, hz⟩ := pw_exists (fun x hx' => (hx x hx').2)
    exact ⟨.mset (fun x hx' => (hx x hx').1) (ke_storedOk_resolve hO he hAe)
      (ke_distinct hO he (fun x hx' => (hx x hx').1) hd), .SetV A zs, pw_pm hz⟩
  | _, _, .ref he, r, h => typed_elem hF hA hTW hD he (typed_refinement hO h).1

omit hO in
theorem pwE_exists {Rk Rw : Value → Value → Prop} : ∀ {xs : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ xs → (∃ a', Rk a a') ∧ ∃ b', Rw b b') →
      ∃ zs, PwE Rk Rw xs zs
  | [], _ => ⟨[], trivial⟩
  | .MapEntry a b :: xs, h => by
    obtain ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ := h a b (.head _)
    obtain ⟨zs, hz⟩ := pwE_exists (fun c d hc => h c d (.tail _ hc))
    exact ⟨.MapEntry a' b' :: zs, ha, hb, hz⟩

mutual
/-- A typed value of a type of the kind `k` is of that kind and has a lowering. -/
theorem typed_kind {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Ta) :
    ∀ {k : LK} {T : Ty}, KT Tg D Ta k T → ∀ {r : Value}, Typed O Ps env r T →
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
  | _, _, .data hs hg, r, h => by
    obtain ⟨hh, r', hr⟩ := typed_plain hO hF hA hTW hD (er_noS _)
      (.data hs (tsubsts_noS _) hg) h
    exact ⟨hh, r', hr⟩
  | _, _, .tuple hs, r, h => by
    obtain ⟨vs, rfl, hw, ht⟩ := typed_tuple hO h
    obtain ⟨hh, vs', hvk⟩ := typed_kinds hF hA hTW hD hs hw ht
    exact ⟨hh, .TupleV vs', by simpa [VK] using hvk⟩
  | _, _, .ref hk, r, h => typed_kind hF hA hTW hD hk (typed_refinement hO h).1
  | _, _, .set he, r, h => by
    obtain ⟨A, xs, rfl, hxs, hAe, fuel, hd⟩ := typed_set hO h
    have hx := fun x hx => typed_elem hO hF hA hTW hD he (hxs x hx)
    obtain ⟨zs, hz⟩ := pw_exists (fun x hx' => (hx x hx').2)
    exact ⟨.set (fun x hx' => (hx x hx').1) (ke_storedOk_resolve hO he hAe)
      (ke_distinct hO he (fun x hx' => (hx x hx').1) hd), .SetV A zs, hz⟩
  | _, _, .map ha hb, r, h => by
    obtain ⟨A, B, xs, d, rfl, hd, hxs, hA', hB', fuel, hn⟩ := typed_map hO h
    have hk := fun a b hm => typed_elem hO hF hA hTW hD ha (hxs a b hm).1
    have hw := fun a b hm => typed_elem hO hF hA hTW hD hb (hxs a b hm).2
    obtain ⟨hhd, d', hd'⟩ := typed_elem hO hF hA hTW hD hb hd
    obtain ⟨zs, hz⟩ := pwE_exists (fun a b hm => ⟨(hk a b hm).2, (hw a b hm).2⟩)
    exact ⟨.map (fun a b hm => (hk a b hm).1) (fun a b hm => (hw a b hm).1) hhd
        (ke_storedOk_resolve hO ha hA') (ke_storedOk_resolve hO hb hB')
        (ke_distinct hO ha (keys_has fun a b hm => (hk a b hm).1) hn),
      .MapV A B zs d', hz, hd'⟩

/-- Typed values of types of the kinds `ks` are of these kinds and have lowerings. -/
theorem typed_kinds {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Ta) :
    ∀ {ks : List LK} {Ts : List Ty}, KTs Tg D Ta ks Ts → ∀ {vs : List Value},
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
    obtain ⟨h1, v', r1⟩ := typed_kind hF hA hTW hD hk ⟨hh, ht'.1⟩
    obtain ⟨h2, vs', r2⟩ := typed_kinds hF hA hTW hD hs htl ht'.2
    exact ⟨.tupleCons h1 h2, v' :: vs', by simpa [VKs] using ⟨r1, r2⟩⟩
end

/-- The applications through the dispatchers of the closures of their types, to arguments of the
types of the parameters, give results of the kinds of the dispatchers' results, which have
lowerings. -/
theorem appTyped_dom {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Ta)
    (hK : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KT Tg D Ta k B) :
    AppTyped O Ps S C (TypedCd O Ps env Tg) (typedDom O Ps env Tg) := by
  intro g ks k hg w hw vs _ hd fuel r hr
  obtain ⟨As, B, hT, hvs⟩ := hd
  obtain ⟨T, hT', hwT⟩ := hw
  rw [hT] at hT'
  cases hT'
  exact typed_kind hO hF hA hTW hD (hK g ks k hg As B hT)
    (typed_apply hO hwT hvs (Inox.Truth.fapply_sound_guarded hO hTW hr))

/-- A construction of a lowered constructor of a datatype of `D`, of fields of the types of the
parameters of its constructor, is of the datatype at type arguments that resolve to its own. -/
omit hO in
theorem det_adt {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty}
    (hD : DataArgs Ps S Tg D Ta) {env : Env} {s c : Id} {tps : List Ty} {ks : List LK}
    {vs : List Value} {args : List Ty} (hs : D s) (hc : S.kinds c = some (s, tps, ks))
    (ha : erase_all (O.resolve_all (env_types env) args) = erase_all (Ta s))
    (hf : ∀ fields tparams, KPAf Tg D Ta (bindS tparams (Ta s)) ks fields →
      O.Det (.params_have_types Ps (.Env (bind_types tparams args (env_types env)) []) vs fields)
        true) :
    O.Det (.has_type Ps env (.ADTV c tps vs) (.ADTType s args)) true := by
  cases Ps with
  | Program fs cs ss is eq ft =>
  obtain ⟨rfl, c1, fields, s3, tparams, eqf, hl, hss, hk⟩ := hD s hs c tps ks hc
  exact Oracle.Det.adt hl hss ha (hf _ _ hk) (by simp)

mutual
/-- Values of kinds of `KPA` are of the types of the kinds, in any environment. -/
theorem has_plain {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty}
    (hD : DataArgs Ps S Tg D Ta) {env0 : Env} {σ : Id → Option Ty} {k : LK} {T : Ty} {env : Env}
    {v : Value} (hE : ER O (KPA Tg D Ta) σ (env_types env)) (hk : KPA Tg D Ta σ k T)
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
  | @data _ s args hs ha hg =>
    match hv : v, h with
    | .ADTV c tps vs, .data hc hh =>
      exact det_adt hD hs hc (by rw [resolve_all_er hO hE (by rw [ha]; exact hg), ha])
        fun fields tparams hk => has_fields hD (env := .Env (bind_types tparams args (env_types env)) [])
          (er_bind hO hE (ids := tparams) ha hg (kpa_transfers args)) hk hh
  | tuple hs =>
    match hv : v, h with
    | .TupleV vs, h =>
      have hd := has_plains hD (env := env) hE hs h
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]
  | code hg hs hc =>
    cases h with
    | code hw =>
      obtain ⟨T', hT', hwT, htT⟩ := hw
      rw [hg] at hT'
      cases hT'
      obtain ⟨tenv, w⟩ := env
      obtain ⟨t0, w0⟩ := env0
      exact Inox.Local.det_has_type_unbound hO (er_ers hE) (by rw [hs]; exact hc)
        (by rw [hs]; exact hO.det_true hwT htT)
  | @tparam _ x u k hx hk0 =>
    obtain ⟨hE0⟩ := hE
    match hE0 x u hx with
    | @ERb.mk _ _ _ _ _ y t uenv σ' hl hE' _ _ htr =>
    have := lookup_type_size hl
    exact Oracle.Det.tparam hl (has_plain hD (env := .Env uenv []) hE' (htr k hk0) h)
termination_by (sizeOf v, sizeOf (env_types env), sizeOf T)
decreasing_by
  all_goals (try subst_vars)
  all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [env_types]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp <;> omega)

/-- Values of kinds of `KPAs` are of the types of the kinds. -/
omit hO in
theorem has_plains {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty}
    (hD : DataArgs Ps S Tg D Ta) {env0 : Env} {σ : Id → Option Ty} {ks : List LK} {Ts : List Ty}
    {env : Env} {vs : List Value} (hE : ER O (KPA Tg D Ta) σ (env_types env))
    (hk : KPAs Tg D Ta σ ks Ts) (h : Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs)) :
    O.Det (.have_types Ps env vs Ts) true := by
  match ks, Ts, hk, vs, h with
  | [], [], .nil, [], .tupleNil => exact Oracle.Det.have_types_nil
  | _ :: _, _ :: _, .cons hk hks, v :: vs, .tupleCons h hr =>
    exact Oracle.Det.have_types_cons (has_plain hD hE hk h) (has_plains hD hE hks hr)
termination_by (sizeOf vs, sizeOf (env_types env), sizeOf Ts)
decreasing_by
  all_goals (try subst_vars)
  all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [env_types]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp <;> omega)

/-- Fields of kinds of `KPAf` are of the types of the parameters. -/
omit hO in
theorem has_fields {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty}
    (hD : DataArgs Ps S Tg D Ta) {env0 : Env} {σ : Id → Option Ty} {ks : List LK}
    {fields : List Param} {env : Env} {vs : List Value}
    (hE : ER O (KPA Tg D Ta) σ (env_types env))
    (hk : KPAf Tg D Ta σ ks fields) (h : Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs)) :
    O.Det (.params_have_types Ps env vs fields) true := by
  match ks, fields, hk, vs, h with
  | [], [], _, [], .tupleNil => exact Oracle.Det.params_nil
  | _ :: _, .Param x t :: _, ⟨hk, hks⟩, v :: vs, .tupleCons h hr =>
    have hE' : ER O (KPA Tg D Ta) σ (env_types (env_bind env x v)) := by
      cases env; exact hE
    exact Oracle.Det.params_cons (has_plain hD hE hk h) (has_fields hD hE' hks hr)
termination_by (sizeOf vs, sizeOf (env_types env), sizeOf fields)
decreasing_by
  all_goals (try subst_vars)
  all_goals first
    | (apply Prod.Lex.left; simp <;> omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [env_types]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp <;> omega)
end


mutual
/-- Values of kinds of `KTA` are of the types of the kinds. -/
theorem has_typed {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hD : DataArgs Ps S Tg D Ta) :
    ∀ {k : LK} {T : Ty}, KTA Tg D Ta k T → ∀ {v : Value}, Has S.kinds (TypedCd O Ps env Tg) k v →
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
  | _, _, .data hs hg, _, h =>
    has_plain hO hD (er_noS _) (.data hs (tsubsts_noS _) hg) h
  | _, _, .tuple hs, _, h => by
    cases h with
    | tupleNil =>
      have hd := have_typed hD (env := env) hs (.tupleNil (T := S.kinds) (Cd := TypedCd O Ps env Tg))
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]
    | tupleCons h1 h2 =>
      have hd := have_typed hD (env := env) hs (.tupleCons h1 h2)
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]

/-- Arguments of kinds of `KTA` are of the types of the kinds. -/
omit hO in
theorem have_typed {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hD : DataArgs Ps S Tg D Ta) :
    ∀ {ks : List LK} {As : List Ty}, KTAs Tg D Ta ks As → ∀ {vs : List Value},
      Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) →
      O.Det (.have_types Ps env vs As) true
  | _, _, .nil, _, .tupleNil => Oracle.Det.have_types_nil
  | _, _, .cons hk hks, _, .tupleCons h hr =>
    Oracle.Det.have_types_cons (has_typed hD hk h) (have_typed hD hks hr)
end

/-- Where the parameters of the types of the dispatchers are of types of their kinds without
refinements, the applications through the dispatchers of the closures of their types are typed
on all arguments of their kinds. -/
theorem appTyped_plain {env : Env} {Tg : Id → Option Ty} {D : Id → Prop} {Ta : Id → List Ty} (hF : FunTys Tg)
    (hA : CodesAll C) (hTW : O.TypingWF Ps) (hD : DataKinds Ps S Tg D Ta) (hDA : DataArgs Ps S Tg D Ta)
    (hK : ∀ g ks k, S.apps g = some (ks, k) → ∃ As B, Tg g = some (.FunctionType As B) ∧
      KTAs Tg D Ta ks As ∧ KT Tg D Ta k B) :
    AppTyped O Ps S C (TypedCd O Ps env Tg) anyDom := by
  intro g ks k hg w hw vs hvs _ fuel r hr
  obtain ⟨As, B, hT, hks, hk⟩ := hK g ks k hg
  refine appTyped_dom hO hF hA hTW hD (fun g' ks' k' hg' As' B' hT' => ?_) g ks k hg w hw vs hvs
    ⟨As, B, hT, hO.det (have_typed hDA hks hvs)⟩ fuel r hr
  obtain ⟨As2, B2, hT2, -, hk2⟩ := hK g' ks' k' hg'
  rw [hT'] at hT2
  cases hT2
  exact hk2

end

end Inox.Lowered
