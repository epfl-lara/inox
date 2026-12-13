/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Intended
import Inox.Lowered.TypedApply

namespace Inox.Lowered

open Inox.Semantics

/-!
# The applications through the dispatchers are typed

The function values of the code kind of a dispatcher `g` are the closures of the function type
`Tg g` of the input that `g` applies (`TypedCd`). Applied to arguments of the types of the
parameters of `Tg g`, they give results of its result type (`typed_apply`), which are of the
kind of the dispatcher's result where that kind is the one of the type (`KT`), and have lowerings
where every closure has a code (`appTyped_dom`). The domain typing comes from the guards of the
query, so the theorem is about the arguments of the domain `typedDom`. Where the parameters are
of types without refinements whose values are those of their kinds (`KTA`), the kinds give the
domain typing, and the applications are typed on all arguments of their kinds
(`appTyped_plain`).
-/

variable {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}

/-- The function values of the code kind of `g`: the values of the type `Tg g`. -/
def TypedCd (O : Oracle) (Ps : Program) (env : Env) (Tg : Id → Option Ty) : Id → Value → Prop :=
  fun g w => ∃ T, Tg g = some T ∧ Typed O Ps env w T

/-- The kind `k` of results is the kind of the values of the type `T`. -/
inductive KT (Tg : Id → Option Ty) : LK → Ty → Prop where
  | int : KT Tg .int .IntegerType
  | bool : KT Tg .bool .BooleanType
  | code {g : Id} {T : Ty} (h : Tg g = some T) : KT Tg (.code g) T
  | ref {k : LK} {U : Ty} {x : Id} {p : Expr} (h : KT Tg k U) :
      KT Tg k (.RefinementType x U p)

/-- The kind `k` of arguments is that of the values of the type `T`, without refinements. -/
inductive KTA (Tg : Id → Option Ty) : LK → Ty → Prop where
  | int : KTA Tg .int .IntegerType
  | bool : KTA Tg .bool .BooleanType
  | code {g : Id} {T : Ty} (h : Tg g = some T) : KTA Tg (.code g) T

/-- Every closure has a code. -/
def CodesAll (C : Codes) : Prop :=
  ∀ ps b e, ∃ j B, C j = some B ∧ B (.ClosureV ps b e)

/-- The types of the dispatchers are function types. -/
def FunTys (Tg : Id → Option Ty) : Prop :=
  ∀ g T, Tg g = some T → ∃ As B, T = .FunctionType As B

section
variable (hO : O.Sound)
include hO

/-- A typed value of a type of the kind `k` is of that kind and has a lowering. -/
theorem typed_kind {env : Env} {Tg : Id → Option Ty} (hF : FunTys Tg) (hA : CodesAll C) :
    ∀ {k : LK} {T : Ty}, KT Tg k T → ∀ {r : Value}, Typed O Ps env r T →
      Has S.kinds (TypedCd O Ps env Tg) k r ∧ ∃ r', VK S.ctors C k r r'
  | _, _, .int, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.int _, _, .prim rfl⟩
  | _, _, .bool, r, ⟨hw, ht⟩ => by
    rw [hO.has_type _ _ _ _ hw] at ht
    cases r <;> simp [prim_has_type] at ht
    exact ⟨.bool _, _, .prim rfl⟩
  | _, _, .code hg, r, h => by
    obtain ⟨As, B, rfl⟩ := hF _ _ hg
    obtain ⟨ps, b, e, rfl⟩ := typed_fn_closure hO h
    obtain ⟨j, B', hj, hB⟩ := hA ps b e
    exact ⟨.code ⟨_, hg, h⟩, _, .code hj hB⟩
  | _, _, .ref hk, r, h => typed_kind hF hA hk (typed_refinement hO h).1

/-- The applications through the dispatchers of the closures of their types, to arguments of the
types of the parameters, give results of the kinds of the dispatchers' results, which have
lowerings. -/
theorem appTyped_dom {env : Env} {Tg : Id → Option Ty} (hF : FunTys Tg) (hA : CodesAll C)
    (hPure : ∀ g w, TypedCd O Ps env Tg g w → ∀ n vs,
      fapply noGraph O Ps n w vs = apply O Ps n w vs)
    (hK : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KT Tg k B) :
    AppTyped O Ps S C (TypedCd O Ps env Tg) (typedDom O Ps env Tg) := by
  intro g ks k hg w hw vs _ hd fuel r hr
  obtain ⟨As, B, hT, hvs⟩ := hd
  obtain ⟨T, hT', hwT⟩ := hw
  rw [hT] at hT'
  cases hT'
  rw [hPure g w ⟨_, hT, hwT⟩] at hr
  exact typed_kind hO hF hA (hK g ks k hg As B hT) (typed_apply hO hwT hvs hr)

/-- Values of kinds of `KTA` are of the types of the kinds. -/
theorem has_typed {env : Env} {Tg : Id → Option Ty} :
    ∀ {k : LK} {T : Ty}, KTA Tg k T → ∀ {v : Value}, Has S.kinds (TypedCd O Ps env Tg) k v →
      O.Det (.has_type Ps env v T) true
  | _, _, .int, _, .int _ => Oracle.Det.int
  | _, _, .bool, _, .bool _ => Oracle.Det.bool
  | _, _, .code hg, _, .code ⟨T, hT, hw, ht⟩ => by
    rw [hg] at hT
    cases hT
    exact hO.det_true hw ht

/-- Arguments of kinds of `KTA` are of the types of the kinds. -/
theorem have_typed {env : Env} {Tg : Id → Option Ty} :
    ∀ {ks : List LK} {As : List Ty}, List.Forall₂ (KTA Tg) ks As → ∀ {vs : List Value},
      Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) →
      O.Det (.have_types Ps env vs As) true
  | [], [], .nil, _, .tupleNil => Oracle.Det.have_types_nil
  | _ :: _, _ :: _, .cons hk hks, _, .tupleCons h hr =>
    Oracle.Det.have_types_cons (has_typed hO hk h) (have_typed hks hr)

/-- Where the parameters of the types of the dispatchers are of types of their kinds without
refinements, the applications through the dispatchers of the closures of their types are typed
on all arguments of their kinds. -/
theorem appTyped_plain {env : Env} {Tg : Id → Option Ty} (hF : FunTys Tg) (hA : CodesAll C)
    (hPure : ∀ g w, TypedCd O Ps env Tg g w → ∀ n vs,
      fapply noGraph O Ps n w vs = apply O Ps n w vs)
    (hK : ∀ g ks k, S.apps g = some (ks, k) → ∃ As B, Tg g = some (.FunctionType As B) ∧
      List.Forall₂ (KTA Tg) ks As ∧ KT Tg k B) :
    AppTyped O Ps S C (TypedCd O Ps env Tg) anyDom := by
  intro g ks k hg w hw vs hvs _ fuel r hr
  obtain ⟨As, B, hT, hks, hk⟩ := hK g ks k hg
  refine appTyped_dom hO hF hA hPure (fun g' ks' k' hg' As' B' hT' => ?_) g ks k hg w hw vs hvs
    ⟨As, B, hT, hO.det (have_typed hO hks hvs)⟩ fuel r hr
  obtain ⟨As2, B2, hT2, -, hk2⟩ := hK g' ks' k' hg'
  rw [hT'] at hT2
  cases hT2
  exact hk2

end

end Inox.Lowered
