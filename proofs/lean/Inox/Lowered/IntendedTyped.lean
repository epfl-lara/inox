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
where every closure has a code (`appTyped_dom`). A value of an application of the evaluator of the
proofs is one of the semantics (`Inox.FMono.fapply_sound`), so no purity of the closures is
needed. The domain typing comes from the guards of the
query, so the theorem is about the arguments of the domain `typedDom`. Where the parameters are
of types without refinements whose values are those of their kinds (`KTA`), the kinds give the
domain typing, and the applications are typed on all arguments of their kinds
(`appTyped_plain`).
-/

variable {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}

/-- The function values of the code kind of `g`: the values of the type `Tg g`. -/
def TypedCd (O : Oracle) (Ps : Program) (env : Env) (Tg : Id → Option Ty) : Id → Value → Prop :=
  fun g w => ∃ T, Tg g = some T ∧ Typed O Ps env w T

mutual
/-- The kind `k` of results is the kind of the values of the type `T`. -/
inductive KT (Tg : Id → Option Ty) : LK → Ty → Prop where
  | int : KT Tg .int .IntegerType
  | bool : KT Tg .bool .BooleanType
  | unit : KT Tg .unit .UnitType
  | char : KT Tg .char .CharType
  | real : KT Tg .real .RealType
  | bv {s : Bool} {w : Int} (hw : 0 < w) : KT Tg (.bv s w) (.BVType s w)
  | rm : KT Tg .rm .RoundingModeType
  | code {g : Id} {T : Ty} (h : Tg g = some T) : KT Tg (.code g) T
  | tuple {ks : List LK} {Ts : List Ty} (h : KTs Tg ks Ts) : KT Tg (.tuple ks) (.TupleType Ts)
  | ref {k : LK} {U : Ty} {x : Id} {p : Expr} (h : KT Tg k U) :
      KT Tg k (.RefinementType x U p)
/-- `KT` of each kind. -/
inductive KTs (Tg : Id → Option Ty) : List LK → List Ty → Prop where
  | nil : KTs Tg [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KT Tg k T) (hs : KTs Tg ks Ts) :
      KTs Tg (k :: ks) (T :: Ts)
end

mutual
/-- The kind `k` of arguments is that of the values of the type `T`, without refinements. -/
inductive KTA (Tg : Id → Option Ty) : LK → Ty → Prop where
  | int : KTA Tg .int .IntegerType
  | bool : KTA Tg .bool .BooleanType
  | unit : KTA Tg .unit .UnitType
  | char : KTA Tg .char .CharType
  | real : KTA Tg .real .RealType
  | bv {s : Bool} {w : Int} : KTA Tg (.bv s w) (.BVType s w)
  | rm : KTA Tg .rm .RoundingModeType
  | code {g : Id} {T : Ty} (h : Tg g = some T) : KTA Tg (.code g) T
  | tuple {ks : List LK} {Ts : List Ty} (h : KTAs Tg ks Ts) : KTA Tg (.tuple ks) (.TupleType Ts)
/-- `KTA` of each kind. -/
inductive KTAs (Tg : Id → Option Ty) : List LK → List Ty → Prop where
  | nil : KTAs Tg [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KTA Tg k T) (hs : KTAs Tg ks Ts) :
      KTAs Tg (k :: ks) (T :: Ts)
end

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

mutual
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
  | _, _, .tuple hs, r, h => by
    obtain ⟨vs, rfl, hw, ht⟩ := typed_tuple hO h
    obtain ⟨hh, vs', hvk⟩ := typed_kinds hF hA hs hw ht
    exact ⟨hh, .TupleV vs', by simpa [VK] using hvk⟩
  | _, _, .ref hk, r, h => typed_kind hF hA hk (typed_refinement hO h).1

/-- Typed values of types of the kinds `ks` are of these kinds and have lowerings. -/
theorem typed_kinds {env : Env} {Tg : Id → Option Ty} (hF : FunTys Tg) (hA : CodesAll C) :
    ∀ {ks : List LK} {Ts : List Ty}, KTs Tg ks Ts → ∀ {vs : List Value},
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
    obtain ⟨h1, v', r1⟩ := typed_kind hF hA hk ⟨hh, ht'.1⟩
    obtain ⟨h2, vs', r2⟩ := typed_kinds hF hA hs htl ht'.2
    exact ⟨.tupleCons h1 h2, v' :: vs', by simpa [VKs] using ⟨r1, r2⟩⟩
end

/-- The applications through the dispatchers of the closures of their types, to arguments of the
types of the parameters, give results of the kinds of the dispatchers' results, which have
lowerings. -/
theorem appTyped_dom {env : Env} {Tg : Id → Option Ty} (hF : FunTys Tg) (hA : CodesAll C)
    (hK : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KT Tg k B) :
    AppTyped O Ps S C (TypedCd O Ps env Tg) (typedDom O Ps env Tg) := by
  intro g ks k hg w hw vs _ hd fuel r hr
  obtain ⟨As, B, hT, hvs⟩ := hd
  obtain ⟨T, hT', hwT⟩ := hw
  rw [hT] at hT'
  cases hT'
  exact typed_kind hO hF hA (hK g ks k hg As B hT)
    (typed_apply hO hwT hvs (Inox.FMono.fapply_sound hr))

mutual
/-- Values of kinds of `KTA` are of the types of the kinds. -/
theorem has_typed {env : Env} {Tg : Id → Option Ty} :
    ∀ {k : LK} {T : Ty}, KTA Tg k T → ∀ {v : Value}, Has S.kinds (TypedCd O Ps env Tg) k v →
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
  | _, _, .tuple hs, _, h => by
    cases h with
    | tupleNil =>
      have hd := have_typed (env := env) hs (.tupleNil (T := S.kinds) (Cd := TypedCd O Ps env Tg))
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]
    | tupleCons h1 h2 =>
      have hd := have_typed (env := env) hs (.tupleCons h1 h2)
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]

/-- Arguments of kinds of `KTA` are of the types of the kinds. -/
theorem have_typed {env : Env} {Tg : Id → Option Ty} :
    ∀ {ks : List LK} {As : List Ty}, KTAs Tg ks As → ∀ {vs : List Value},
      Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) →
      O.Det (.have_types Ps env vs As) true
  | _, _, .nil, _, .tupleNil => Oracle.Det.have_types_nil
  | _, _, .cons hk hks, _, .tupleCons h hr =>
    Oracle.Det.have_types_cons (has_typed hk h) (have_typed hks hr)
end

/-- Where the parameters of the types of the dispatchers are of types of their kinds without
refinements, the applications through the dispatchers of the closures of their types are typed
on all arguments of their kinds. -/
theorem appTyped_plain {env : Env} {Tg : Id → Option Ty} (hF : FunTys Tg) (hA : CodesAll C)
    (hK : ∀ g ks k, S.apps g = some (ks, k) → ∃ As B, Tg g = some (.FunctionType As B) ∧
      KTAs Tg ks As ∧ KT Tg k B) :
    AppTyped O Ps S C (TypedCd O Ps env Tg) anyDom := by
  intro g ks k hg w hw vs hvs _ fuel r hr
  obtain ⟨As, B, hT, hks, hk⟩ := hK g ks k hg
  refine appTyped_dom hO hF hA (fun g' ks' k' hg' As' B' hT' => ?_) g ks k hg w hw vs hvs
    ⟨As, B, hT, hO.det (have_typed hO hks hvs)⟩ fuel r hr
  obtain ⟨As2, B2, hT2, -, hk2⟩ := hK g' ks' k' hg'
  rw [hT'] at hT2
  cases hT2
  exact hk2

end

end Inox.Lowered
