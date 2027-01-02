/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Typings
public import Inox.Joined.Down
import all Inox.FEval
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
# The typing functions hold of what values of their types are lowered to

`up_guarded` says that a value of Logos that a typing function holds of is lowered from a value of the
type of the function. This is the converse (`typing_true`): the function holds of every value that a value
of its type is lowered to. The fields of refined types have values that their predicates hold of, those of
the types of typing functions are lowered to values that these hold of, and the invariant of the datatype
holds of the value (`Joined/Typings.lean` has the body of a typing function). A quantifier over the type is
then one over the values of the datatype of Logos under the function, both where it holds and where it
fails.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Encoded (IsPrim)

/-- The form of the values of a type of Logos. -/
def shapeOf : Ty → Value → Prop
  | .IntegerType, v => ∃ i, v = .IntV i
  | .BooleanType, v => ∃ b, v = .BoolV b
  | .RealType, v => ∃ n d, v = .RealV n d
  | .StringType, v => ∃ s, v = .StringV s
  | .BVType s w, v => ∃ x, v = .BVV s w x
  | .SetType _, v => ∃ t xs, v = .SetV t xs
  | .MapType _ _, v => ∃ k t xs d, v = .MapV k t xs d
  | .ADTType _ _, v => ∃ c t xs, v = .ADTV c t xs
  | .TupleType _, v => ∃ vs, v = .TupleV vs
  | .RefinementType _ T _, v => shapeOf T v
  | _, _ => True

theorem shapeOf_typed {O : Oracle} (hO : O.Sound) {Q : Program} (hTQ : O.TypingWF Q) {E : Env}
    {v : Value} : ∀ {T : Ty}, O.has_type Q E v T = true → shapeOf T v
  | .RefinementType _ T _, h => by
    (rw [(hTQ.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact shapeOf_typed hO hTQ (T := T) h.1
  | .IntegerType, h | .BooleanType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .SetType _, h | .MapType _ _, h | .ADTType _ _, h => by
    (rw [(hTQ.so hO).has_type] at h <;> try twf)
    cases v <;> simp at h
    simp_all [shapeOf]
  | .TupleType _, h => by
    obtain ⟨vs, rfl, -⟩ := (Inox.Lowered.has_type_tuple hO hTQ).1 h
    exact ⟨vs, rfl⟩
  | .UnitType, _ | .CharType, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _
  | .TypeParameter _, _ | .BagType _, _
  | .FunctionType _ _, _ | .PiType _ _, _ | .SigmaType _ _, _ => trivial

/-- A value of no known kind is the same to a predicate as the one it is lowered to, unless this is an
integer, which may be the code of a function value. -/
theorem any_alike {K : CMap} {C : Codes} {CT : DCodes} {u v : Value} (h : VK K C .any u v CT)
    (hi : ∀ i, v ≠ .IntV i) (hp : ∀ a b, v ≠ .PropV a b) : Alike u v := by
  cases vk_any.mp h with
  | prim _ => exact .inl rfl
  | adt _ _ | tuple _ => exact .inr ⟨trivial, trivial⟩
  | code _ _ => exact absurd rfl (hi _)
  | prop _ _ _ _ => exact absurd rfl (hp _ _)
  | @kind k _ _ hc _ r =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
    case data s => cases vk_data.mp r; exact .inr ⟨trivial, trivial⟩
    all_goals
      cases u <;> cases v <;> first
        | exact .inr ⟨trivial, trivial⟩
        | exact r.elim

/-- A value of the input is the same to a predicate as the one it is lowered to, for the types of fields
that Logos has (`fieldPair`). -/
theorem vk_alike {F : List FunDef} {M : List (Id × List Ty × Id)} {nm : Id → List Ty → Id} {K : CMap}
    {C : Codes} {CT : DCodes} {u v : Value} : ∀ {B T' : Ty}, fieldPair F M B T' = true → shapeOf T' v →
      VK K C (fieldKindOfTy nm B) u v CT → Alike u v
  | .RefinementType y T p, T', hp, hs, h => by
    cases T' with
    | RefinementType y' T' p' =>
      simp only [fieldPair, Bool.or_eq_true, Bool.and_eq_true] at hp
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact vk_alike hp hs h
      · split at hp
        · simp only [Bool.and_eq_true] at hp
          exact vk_alike hp.2 (T' := .RefinementType _ T' _) hs h
        · exact vk_alike hp hs h
    | _ => simp [fieldPair] at hp
  | .IntegerType, T', _, _, h | .BooleanType, T', _, _, h | .RealType, T', _, _, h =>
    .inl (vk_primLike_eq (k := fieldKindOfTy nm _) rfl h).symm
  | .StringType, T', hp, hs, h | .BVType _ _, T', hp, hs, h => by
    cases T' <;> simp [fieldPair] at hp
    obtain ⟨s, rfl⟩ := hs
    exact any_alike h (fun _ h => by cases h) (fun _ _ h => by cases h)
  | .SetType _, T', hp, hs, h => by
    cases T' <;> simp [fieldPair] at hp
    obtain ⟨_, _, rfl⟩ := hs
    exact any_alike h (fun _ h => by cases h) (fun _ _ h => by cases h)
  | .MapType _ _, T', hp, hs, h => by
    cases T' <;> simp [fieldPair] at hp
    obtain ⟨_, _, _, _, rfl⟩ := hs
    exact any_alike h (fun _ h => by cases h) (fun _ _ h => by cases h)
  | .ADTType _ _, _, _, _, h => by cases vk_data.mp h; exact .inr ⟨trivial, trivial⟩
  | .TupleType _, T', hp, hs, h => by
    cases T' <;> simp [fieldPair] at hp
    obtain ⟨_, rfl⟩ := hs
    exact any_alike h (fun _ h => by cases h) (fun _ _ h => by cases h)
  | .UnitType, T', hp, _, _ | .CharType, T', hp, _, _ | .FPType _ _, T', hp, _, _
  | .RoundingModeType, T', hp, _, _ | .PropType, T', hp, _, _ | .TypeParameter _, T', hp, _, _
  | .BagType _, T', hp, _, _ | .FunctionType _ _, T', hp, _, _
  | .PiType _ _, T', hp, _, _ | .SigmaType _ _, T', hp, _, _ => by
    cases T' <;> simp [fieldPair] at hp

/-- The values of the types of fields that Logos has are no propositions. -/
theorem shape_np {F : List FunDef} {M : List (Id × List Ty × Id)} {v : Value} : ∀ {B T' : Ty},
    fieldPair F M B T' = true → shapeOf T' v → ∀ a b, v ≠ .PropV a b
  | .RefinementType y T p, T', hp, hs => by
    cases T' with
    | RefinementType y' T' p' =>
      simp only [fieldPair, Bool.or_eq_true, Bool.and_eq_true] at hp
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact shape_np hp hs
      · split at hp
        · simp only [Bool.and_eq_true] at hp
          exact shape_np hp.2 (T' := .RefinementType _ T' _) hs
        · exact shape_np hp hs
    | _ => simp [fieldPair] at hp
  | .IntegerType, T', hp, hs | .BooleanType, T', hp, hs | .RealType, T', hp, hs
  | .StringType, T', hp, hs | .BVType _ _, T', hp, hs | .SetType _, T', hp, hs
  | .MapType _ _, T', hp, hs | .TupleType _, T', hp, hs => by
    cases T' <;> simp [fieldPair] at hp
    rintro a b rfl
    simp [shapeOf] at hs
  | .ADTType _ _, T', hp, hs => by
    obtain ⟨_, rfl, -⟩ := fieldPair_adt hp
    rintro a b rfl; simp [shapeOf] at hs
  | .UnitType, T', hp, _ | .CharType, T', hp, _ | .FPType _ _, T', hp, _
  | .RoundingModeType, T', hp, _ | .PropType, T', hp, _ | .TypeParameter _, T', hp, _
  | .BagType _, T', hp, _ | .FunctionType _ _, T', hp, _
  | .PiType _ _, T', hp, _ | .SigmaType _ _, T', hp, _ => by
    cases T' <;> simp [fieldPair] at hp

/-- A value that is the same to a predicate as one of a kind that predicates compute with is that one. -/
theorem alike_has {k : ValK} (hk : k ≠ .other) {u v : Value} (h : Alike u v) (hv : k.has v) : u = v := by
  rcases h with h | ⟨-, h⟩
  · exact h
  · have := isPrim_of_has hk hv
    cases v <;> first | exact h.elim | simp [IsPrim] at this

/-- The value of a type that resolves to a datatype is of the datatype, at type arguments that resolve to
those of it. -/
theorem has_type_args {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {s : Id} {Ts : List Ty} : ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → O.resolve (env_types E) T = .ADTType s Ts →
        ∃ E2 args, O.has_type P E2 v (.ADTType s args) = true ∧ O.resolve_all (env_types E2) args = Ts
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hr => by
    rw [hO.resolve] at hr
    cases T with
    | TypeParameter a =>
      simp only at hr
      split at hr
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_type_args hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hr
      · cases hr
    | ADTType s0 args =>
      simp only [Ty.ADTType.injEq] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨E, args, h, hr⟩
    | _ => simp at hr

/-- A value of a type has the form of the type that it resolves to. -/
theorem has_type_shape {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → shapeOf (O.resolve (env_types E) T) v
  | 0, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h => by
    rw [hO.resolve]
    cases T with
    | TypeParameter a =>
      simp only
      split
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_type_shape hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h
      · trivial
    | RefinementType y U p =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact has_type_shape hO hTW m U E v (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1
    | IntegerType | BooleanType | RealType | StringType | BVType _ _ | SetType _ | MapType _ _
    | ADTType _ _ =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      simp_all [shapeOf]
    | TupleType _ =>
      obtain ⟨vs, rfl, -⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 h
      exact ⟨vs, rfl⟩
    | _ => simp [shapeOf]

/-- A value of a string, bit vector, set or map type that is lowered at no kind of its own is lowered
to one of the same form. -/
theorem vk_any_shape {K : CMap} {C : Codes} {CT : DCodes} {u w : Value} {B : Ty}
    (hB : B matches .StringType | .BVType _ _ | .SetType _ | .MapType _ _) (hs : shapeOf B u)
    (h : VK K C .any u w CT) : shapeOf B w := by
  have key : ∀ k, k.coll = true → VK K C k u w CT → shapeOf B w := by
    intro k hk r
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    case data s =>
      obtain ⟨c, tps, vs, rfl⟩ : ∃ c tps vs, u = .ADTV c tps vs := by
        cases vk_data.mp r; exact ⟨_, _, _, rfl⟩
      cases B <;> simp_all [shapeOf]
    all_goals
      cases B <;> simp at hB <;> simp only [shapeOf] at hs ⊢
    all_goals
      first
        | (obtain ⟨_, rfl⟩ := hs; cases w <;> simp_all [VK])
        | (obtain ⟨_, _, rfl⟩ := hs; cases w <;> simp_all [VK])
        | (obtain ⟨_, _, _, _, rfl⟩ := hs; cases w <;> simp_all [VK])
  cases vk_any.mp h with
  | prim _ => exact hs
  | adt _ _ => cases B <;> simp_all [shapeOf]
  | tuple _ => cases B <;> simp_all [shapeOf]
  | code _ _ => cases B <;> simp_all [shapeOf]
  | prop _ _ _ _ => cases B <;> simp_all [shapeOf]
  | kind hk _ r => exact key _ hk r

/-! ## Values of tuples of scalars -/

mutual
/-- Primitive values, or tuples of such values, at any depth. -/
def scalarTupV : Value → Bool
  | .TupleV vs => scalarTupVs vs
  | v => IsPrim v
/-- `scalarTupV` of each value. -/
def scalarTupVs : List Value → Bool
  | [] => true
  | v :: vs => scalarTupV v && scalarTupVs vs
end

mutual
/-- A value of `scalarTupV` is lowered to itself where it is lowered at no kind of its own. -/
theorem anyR_scalar {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ {u w : Value}, scalarTupV u = true → AnyR K C (fun k v v' => VK K C k v v' CT) u w → u = w
  | _, _, _, .prim _ => rfl
  | .ADTV _ _ _, _, hs, .adt _ _ => by simp [scalarTupV, IsPrim] at hs
  | .TupleV us, .TupleV ws, hs, .tuple hr => by
    simp only [scalarTupV] at hs
    rw [anyRs_scalar hs hr]
  | .ClosureV _ _ _, _, hs, .code _ _ => by simp [scalarTupV, IsPrim] at hs
  | .PropV _ _, _, hs, .prop _ _ _ _ => by simp [scalarTupV, IsPrim] at hs
  | u, w, hs, .kind (k := k) hk _ r => by
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    case data s => cases vk_data.mp r; simp [scalarTupV, IsPrim] at hs
    all_goals cases u <;> cases w <;> first | exact r.elim | simp [scalarTupV, IsPrim] at hs
/-- `anyR_scalar` of each value. -/
theorem anyRs_scalar {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ {us ws : List Value}, scalarTupVs us = true → AnyRs K C (fun k v v' => VK K C k v v' CT) us ws →
      us = ws
  | [], [], _, .nil => rfl
  | _ :: _, _ :: _, hs, .cons h hr => by
    simp only [scalarTupVs, Bool.and_eq_true] at hs
    rw [anyR_scalar hs.1 h, anyRs_scalar hs.2 hr]
end

/-- A value of a type that resolves to a type of primitive values, or of tuples of such values
(`scalarTups`), up to refinements, is of `scalarTupV`. -/
theorem scalarTupV_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → scalarTups [baseTy (O.resolve (env_types E) T)] = true →
        scalarTupV v = true
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hs => by
    rw [hO.resolve] at hs
    cases T with
    | TypeParameter a =>
      simp only at hs
      split at hs
      · next b u uenv hl =>
        have := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact scalarTupV_typed hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hs
      · simp [baseTy, scalarTups, setElemTy] at hs
    | RefinementType x u q =>
      simp only [baseTy] at hs
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact scalarTupV_typed hO hTW m u E v (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega)
        h.1 hs
    | TupleType Ts =>
      simp only [baseTy, scalarTups, Bool.and_true] at hs
      obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 h
      have key : ∀ (Us : List Ty) (ws : List Value), (∀ U ∈ Us, sizeOf (env_types E) + sizeOf U < m) →
          scalarTups (O.resolve_all (env_types E) Us) = true →
          List.Forall₂ (fun v t => O.has_type P E v t = true) ws Us → scalarTupVs ws = true := by
        intro Us
        induction Us with
        | nil => intro ws _ _ hf; cases hf; rfl
        | cons U Us ih =>
          intro ws hU hsU hf
          cases hf with
          | cons h1 h2 =>
          rw [hO.resolve_all] at hsU
          obtain ⟨hs1, hs2⟩ := scalarTups_cons hsU
          have hb : scalarTups [baseTy (O.resolve (env_types E) U)] = true := by
            rcases hs2 with hs2 | ⟨As, h3, h4⟩
            · generalize O.resolve (env_types E) U = X at hs2
              cases X <;> simp_all [setElemTy, baseTy, scalarTups]
            · rw [h3]; simp [baseTy, scalarTups, h4]
          simp only [scalarTupVs, scalarTupV_typed hO hTW m U E _ (hU U (by simp)) h1 hb, Bool.true_and]
          exact ih _ (fun U' hm' => hU U' (List.mem_cons_of_mem _ hm')) hs1 h2
      simpa only [scalarTupV] using key Ts vs (fun U hU => by
        have := List.sizeOf_lt_of_mem hU
        simp only [Ty.TupleType.sizeOf_spec] at hm; omega) hs hvs
    | IntegerType | BooleanType | RealType | StringType | BVType _ _ =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      simp [scalarTupV, IsPrim]
    | _ => simp [baseTy, scalarTups, setElemTy] at hs

/-- The value `u` of a field of the input, of a type whose base resolves to that of `D`, is the value
`w` of Logos it is lowered to wherever the checker selects a component of `w` of a kind that predicates
compute with (`fieldSel`). -/
theorem field_eq_of_sel {O : Oracle} (hO : O.Sound) {Ps Q : Program} (hTW : O.TypingWF Ps)
    (hTQ : O.TypingWF Q) {F : List FunDef} {M : List (Id × List Ty × Id)} {nm : Id → List Ty → Id}
    {K : CMap} {C : Codes} {CT : DCodes} {D T' T'' U0 : Ty} {ix : List Int} {u w : Value} {E E1 : Env}
    (hp : fieldPair F M D T' = true) (hal : Alike u w) (hw : O.has_type Q E w T' = true)
    (hT : tupComp T' ix = some T'') (hk : valKOf T'' ≠ .other) (hu : O.has_type Ps E1 u U0 = true)
    (hb : baseTy (O.resolve (env_types E1) U0) = baseTy D)
    (hv : VK K C (fieldKindOfTy nm D) u w CT) : u = w := by
  cases ix with
  | nil =>
    simp only [tupComp, Option.some.injEq] at hT
    subst hT
    exact alike_has hk hal (valKOf_has hO hTQ hw)
  | cons i ix =>
    cases T' <;> simp only [tupComp, reduceCtorEq] at hT
    case TupleType As' =>
    cases D <;> simp [fieldPair] at hp
    case TupleType As =>
    obtain ⟨rfl, hs⟩ := scalarTupPairs_eq _ _ hp
    have hsv := scalarTupV_typed hO hTW _ U0 E1 u (Nat.lt_succ_self _) hu (by
      rw [hb]; simp [baseTy, scalarTups, hs])
    exact anyR_scalar hsv (vk_any.mp hv)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A value of a kind that the lowering keeps is lowered to itself. -/
theorem vk_eq_kind {K : CMap} {C : Codes} {CT : DCodes} {e : ValK} (hs : keptK e = true) :
    ∀ {k : LK} {a b : Value}, VK K C k a b CT → e.has a → b = a := by
  have he := keptK_ne hs
  intro k a b h ha
  cases k
  case any =>
    cases vk_any.mp h with
    | prim _ => rfl
    | @kind k' _ _ hk _ r =>
      cases k' <;> simp only [LK.coll, Bool.false_eq_true] at hk
      case data s => cases vk_data.mp r; cases e <;> first | exact absurd rfl he | simp [ValK.has] at ha
      all_goals cases e <;> first | exact absurd rfl he | skip
      all_goals first
        | (obtain ⟨_, rfl⟩ := ha; simp [VK] at r)
        | (obtain ⟨_, _, rfl, _⟩ := ha; simp [VK] at r)
    | _ => cases e <;> first | exact absurd rfl he | simp [ValK.has] at ha
  case data s => cases vk_data.mp h; cases e <;> first | exact absurd rfl he | simp [ValK.has] at ha
  all_goals cases e <;> first | exact absurd rfl he | skip
  all_goals first
    | (obtain ⟨_, rfl⟩ := ha)
    | (obtain ⟨_, _, rfl, _⟩ := ha)
  all_goals simp [VK] at h
  all_goals first
    | exact h.2
    | (obtain ⟨_, h⟩ := h; exact h)
    | (subst h; rfl)
    | (cases h; done)
    | (obtain ⟨_, _, h, _⟩ := h; cases h; done)
    | (obtain ⟨_, h, _⟩ := h; cases h; done)
    | simp_all [keptK]

/-- A set of values of a kind that the lowering keeps reads as the value it is lowered to at no kind of
its own. -/
theorem collSame_of_vk {O : Oracle} (hO : O.Sound) {K : CMap} {C : Codes} {CT : DCodes} {e : ValK}
    (hs : keptK e = true) {u w : Value} (hu : (CollK.set e).has u)
    (hv : VK K C .any u w CT) : (CollK.set e).shape w ∧ CollSame O (.set e) u w := by
  have he := keptK_ne hs
  have hpm : ∃ e' B ys, w = .SetV B ys ∧ Pm (fun x x' => VK K C e' x x' CT) (set_elems u) ys := by
    cases vk_any.mp hv with
    | prim h => obtain ⟨_, _, rfl, _⟩ := hu; simp [IsPrim] at h
    | @kind k' _ _ hk _ r =>
      cases k' <;> simp only [LK.coll, Bool.false_eq_true] at hk
      case data s => cases vk_data.mp r; obtain ⟨_, _, h, _⟩ := hu; cases h
      case mset =>
        obtain ⟨_, _, rfl, _⟩ := hu
        cases w <;> simp only [VK] at r
        exact ⟨_, _, _, rfl, r⟩
      obtain ⟨_, _, rfl, _⟩ := hu; simp [VK] at r
    | _ => obtain ⟨_, _, h, _⟩ := hu; cases h
  obtain ⟨_, xs, rfl, hxs⟩ := hu
  obtain ⟨e', B, ys, rfl, hpm⟩ := hpm
  simp only [set_elems] at hpm
  have hys : ∀ y ∈ ys, y ∈ xs := fun y hy => by
    obtain ⟨x, hx, r⟩ := hpm.2 y hy
    rw [vk_eq_kind hs r (hxs x hx)]; exact hx
  refine ⟨⟨B, ys, rfl⟩, collSame_set hO he ⟨_, xs, rfl, hxs⟩ ⟨B, ys, rfl, fun y hy => hxs y (hys y hy)⟩
    fun x _ => ?_⟩
  simp only [set_elems]
  refine ⟨fun hm => ?_, hys x⟩
  obtain ⟨y, hy, r⟩ := hpm.1 x hm
  rwa [vk_eq_kind hs r (hxs x hm)] at hy

/-- A value of a type that resolves, up to refinements, to a type of a kind is of that kind. -/
theorem kind_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → valKOf (O.resolve (env_types E) T) ≠ .other →
        (valKOf (O.resolve (env_types E) T)).has v
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hk => by
    rw [hO.resolve] at hk ⊢
    cases T with
    | TypeParameter a =>
      simp only at hk ⊢
      cases hl : lookup_type (env_types E) a with
      | none => simp [hl, valKOf] at hk
      | some tb =>
        obtain ⟨b, u, uenv⟩ := tb
        simp only [hl] at hk ⊢
        have := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact kind_typed hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hk
    | RefinementType x u q =>
      simp only [valKOf] at hk ⊢
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact kind_typed hO hTW m u E v (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega)
        h.1 hk
    | IntegerType | BooleanType | RealType | CharType | StringType | BVType _ _ =>
      exact valKOf_has hO hTW h
    | _ => simp [valKOf] at hk

/-- A value of a type that resolves, up to refinements, to a type of sets of values of a kind is a set
of values of that kind. -/
theorem set_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → ∀ A, baseTy (O.resolve (env_types E) T) = .SetType A →
        valKOf A ≠ .other → (CollK.set (valKOf A)).has v
  | 0, _, _, _, hm, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, A, hA, hk => by
    rw [hO.resolve] at hA
    cases T with
    | TypeParameter a =>
      simp only at hA
      cases hl : lookup_type (env_types E) a with
      | none => simp [hl, baseTy] at hA
      | some tb =>
        obtain ⟨b, u, uenv⟩ := tb
        simp only [hl] at hA
        have := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact set_typed hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h A hA hk
    | RefinementType x u q =>
      simp only [baseTy] at hA
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact set_typed hO hTW m u E v (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega)
        h.1 A hA hk
    | SetType u =>
      simp only [baseTy, Ty.SetType.injEq] at hA
      subst hA
      obtain ⟨b, xs, rfl, -, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTW).1 h
      refine ⟨b, xs, rfl, fun x hx => ?_⟩
      exact kind_typed hO hTW m u E x (by simp only [Ty.SetType.sizeOf_spec] at hm; omega) (hxs x hx) hk
    | _ => simp [baseTy] at hA

/-- The types of the components of tuples of primitive values, at any depth, are of no sets. -/
theorem collKOf_scalar : ∀ (ix : List Int) (T T'' : Ty),
    (setElemTy T = true ∨ ∃ As, T = .TupleType As ∧ scalarTups As = true) → tupComp T ix = some T'' →
      collKOf T'' = none
  | [], T, T'', hT, h => by
    simp only [tupComp, Option.some.injEq] at h
    subst h
    rcases hT with hT | ⟨As, rfl, -⟩
    · cases T <;> simp_all [setElemTy, collKOf]
    · rfl
  | i :: ix, T, T'', hT, h => by
    rcases hT with hT | ⟨As, rfl, hs⟩
    · cases T <;> simp_all [setElemTy, tupComp]
    · simp only [tupComp] at h
      cases hn : nthTy As i with
      | none => simp [hn] at h
      | some T0 =>
        simp only [hn, Option.bind_some] at h
        refine collKOf_scalar ix T0 T'' ?_ h
        clear h
        induction As generalizing i with
        | nil => simp [nthTy] at hn
        | cons B Bs ih =>
          obtain ⟨hs1, hs2⟩ := scalarTups_cons hs
          simp only [nthTy] at hn
          split at hn
          · cases hn; exact hs2
          · exact ih _ hs1 hn

/-- The set `u` of a field of the input, of a type whose base resolves to that of `D`, reads as the
value `w` of Logos it is lowered to wherever the checker reads a set of values of a kind from `w`
(`fieldColl`), as that is its field itself. -/
theorem field_coll_of_pair {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {F : List FunDef} {M : List (Id × List Ty × Id)} {nm : Id → List Ty → Id}
    {K : CMap} {C : Codes} {CT : DCodes} {D T' T'' U0 : Ty} {ix : List Int} {k : CollK} {u w : Value}
    {E1 : Env} (hp : fieldPair F M D T' = true)
    (hT : tupComp T' ix = some T'') (hk : collKOf T'' = some k) (hu : O.has_type Ps E1 u U0 = true)
    (hb : baseTy (O.resolve (env_types E1) U0) = baseTy D)
    (hv : VK K C (fieldKindOfTy nm D) u w CT) : ix = [] ∧ k.shape w ∧ CollSame O k u w := by
  cases ix with
  | cons i ix =>
    cases T' <;> simp only [tupComp, reduceCtorEq] at hT
    case TupleType As' =>
    cases D <;> simp [fieldPair] at hp
    case TupleType As =>
    obtain ⟨rfl, hs⟩ := scalarTupPairs_eq _ _ hp
    have := collKOf_scalar (i :: ix) (.TupleType As) T'' (.inr ⟨As, rfl, hs⟩) hT
    simp [this] at hk
  | nil =>
  refine ⟨rfl, ?_⟩
  simp only [tupComp, Option.some.injEq] at hT
  subst hT
  cases T' <;> simp only [collKOf, reduceCtorEq] at hk
  case SetType A' =>
  split at hk
  · next hne =>
    cases hk
    cases D <;> simp only [fieldPair, Bool.false_eq_true] at hp
    case SetType A =>
    obtain ⟨rfl, -⟩ := setElemPair_spec hp
    exact collSame_of_vk hO hne
      (set_typed hO hTW _ U0 E1 u (Nat.lt_succ_self _) hu A (by rw [hb]; rfl) (keptK_ne hne)) hv
  · cases hk

section True
variable {As : Asm} {G : Graph} [G.Reads] {O : Oracle} {Ps Q : Program} {M : List (Id × List Ty × Id)}
  {A : List (Ty × Id × Id)} {p : Id} {env : Env} {nm : Id → List Ty → Id} {K : CMap} {C : Codes}
  {CT : DCodes} {σ : List (Id × Ty)}

/-- The conjunction of the expressions `es` is true, with all fuel from some on. -/
def TrueL (As : Asm) (G : Graph) (O : Oracle) (Q : Program) (env : Env) (es : List Expr) : Prop :=
  ∃ f0, ∀ f, f0 ≤ f → feval_andA As G O Q f env es = .Ok (.BoolV true)

theorem trueL_cons {e : Expr} {es : List Expr}
    (h : ∃ f0, ∀ f, f0 ≤ f → fevalA As G O Q f env e = .Ok (.BoolV true)) (hs : TrueL As G O Q env es) :
    TrueL As G O Q env (e :: es) := by
  obtain ⟨f0, he⟩ := h
  obtain ⟨f1, hr⟩ := hs
  refine ⟨max f0 f1, fun f hf => ?_⟩
  rw [feval_andA]
  simp [feval_boolA, he f (by omega), hr f (by omega)]

/-- The call of a typing function of `A` is true at each value `w` that a value of its type is lowered to. -/
def TrueAt (As : Asm) (G : Graph) (O : Oracle) (Ps Q : Program) (A : List (Ty × Id × Id))
    (nm : Id → List Ty → Id) (K : CMap) (C : Codes) (CT : DCodes) (tenv : List TypeBinding) (w : Value) :
    Prop :=
  ∀ u U g s'' E1 T E', (U, g, s'') ∈ A → O.resolve (env_types E1) T = U → O.has_type Ps E1 u T = true →
    VK K C (fieldKindOfTy nm U) u w CT → O.has_type Q E' w (.ADTType s'' []) = true →
    ∃ f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] tenv [w] = .Ok (.BoolV true)

/-- The guards of the fields are true at the values that values `us` of the types of the fields are lowered
to, and those of the fields of kinds that predicates compute with are themselves. -/
theorem guards_true (hO : O.Sound) (hTW : O.TypingWF Ps) (hTQ : O.TypingWF Q) {c' : Id} {tps : List Ty}
    {s2 : Id} {iv : List Expr → Bool} :
    ∀ (fs fs' pre : List Param) (vpre us vs : List Value) (cs : List Expr) (E E1 : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      guardsOk (progFuns Ps) A M p iv (Inox.Simplified.substParams σ fs) fs' cs = true →
      O.params_have_types Q E vs fs' = true → O.params_have_types Ps E1 us fs = true →
      (∀ f T, Param.Param f T ∈ fs → O.resolve (env_types E1) T = Inox.Simplified.substTy σ T) →
      VKs K C ((Inox.Simplified.substParams σ fs).map (fieldKindOf nm)) us vs CT →
      (∀ w ∈ vs, TrueAt As G O Ps Q A nm K C CT (env_types env) w) →
      ((∀ g ix e k, fieldSel p (Inox.Simplified.substParams σ fs) fs' g ix = some (e, k) →
          ∃ w, LowV As G O Q env e k w ∧
            ∃ u, select_field fs us g = .Ok u ∧ tupSelV u ix = .Ok w) →
        (∀ g ix e k, fieldColl p (Inox.Simplified.substParams σ fs) fs' g ix = some (e, k) →
          ∃ w, CollLowV As G O Q env e k w ∧ ∃ u u', select_field fs us g = .Ok u ∧
            tupSelV u ix = .Ok u' ∧ CollSame O k u' w) →
        ∀ cs, iv cs = true → TrueL As G O Q env cs) →
      TrueL As G O Q env cs
  | [], [], _, _, us, vs, cs, _, _, _, _, _, _, h, _, _, _, _, _, hiv =>
    hiv (fun g ix e k h => by simp [fieldSel, Inox.Simplified.substParams] at h)
      (fun g ix e k h => by simp [fieldColl, Inox.Simplified.substParams] at h) cs h
  | .Param x U0 :: fs, .Param f' T' :: fs', pre, vpre, u :: us, w :: ws, cs, E, E1, hp, hc, hpre, hn, h, ht,
      hu, hr, hv, hih, hiv => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    have hsel : ∀ fuel, fevalA As G O Q fuel env (.ADTSelector (.Variable p) f') = .Ok w :=
      fun fuel => feval_sel hp hc hpre hnf
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    (rw [(hTW.so hO).params_have_types] at hu <;> try twf)
    simp only [Bool.and_eq_true] at ht hu
    obtain ⟨hw, ht⟩ := ht
    obtain ⟨hu1, hu⟩ := hu
    have hrU := hr x U0 (by simp)
    simp only [Inox.Simplified.substParams] at h hv hiv
    obtain ⟨hvu, hvs⟩ := hv
    simp only [fieldKindOf] at hvu
    have hrec := fun (hal : ∀ ix T'', tupComp T' ix = some T'' → valKOf T'' ≠ .other → u = w)
        (halc : ∀ ix T'' k, tupComp T' ix = some T'' → collKOf T'' = some k →
          ix = [] ∧ k.shape w ∧ CollSame O k u w) cs'
        (h' : guardsOk (progFuns Ps) A M p iv (Inox.Simplified.substParams σ fs) fs' cs' = true) =>
      guards_true hO hTW hTQ fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) us ws cs' _ _
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' h' ht hu
        (fun g U hm => by rw [Inox.Simplified.env_types_bind]; exact hr g U (by simp [hm])) hvs
        (fun w' hw' => hih w' (List.mem_cons_of_mem _ hw'))
        (fun hs hcs => hiv (fun g ix e k he => by
          simp only [fieldSel] at he
          split at he
          · next hfg =>
            subst hfg
            split at he
            · next T'' hT =>
              split at he
              · cases he
              · next hk =>
                cases he
                obtain ⟨w'', hsv, hty⟩ := tupComp_val hO hTQ ix hT hw
                exact ⟨w'', ⟨valKOf_has hO hTQ hty, fun fuel => feval_tupPath ix (hsel fuel) hsv⟩,
                  u, by simp only [select_field, dite_true], by rw [hal ix T'' hT hk]; exact hsv⟩
            · cases he
          · next hfg =>
            obtain ⟨w', h1, h2⟩ := hs g ix e k he
            exact ⟨w', h1, by simpa only [select_field, hfg, dite_false] using h2⟩)
        (fun g ix e k he => by
          simp only [fieldColl] at he
          split at he
          · next hfg =>
            subst hfg
            split at he
            · next T'' hT =>
              obtain ⟨k', hk, he⟩ := Option.map_eq_some_iff.mp he
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              obtain ⟨rfl, hsh, hsame⟩ := halc ix T'' k' hT hk
              exact ⟨w, ⟨hsh, hsel⟩, u, u, by simp only [select_field, dite_true], rfl, hsame⟩
            · cases he
          · next hfg =>
            obtain ⟨w', h1, u1, u2, h2, h3, h4⟩ := hcs g ix e k he
            exact ⟨w', h1, u1, u2, by simpa only [select_field, hfg, dite_false] using h2, h3, h4⟩))
    generalize hUe : Inox.Simplified.substTy σ U0 = U at h hvu hrU
    simp only [guardsOk] at h
    split at h
    · next y B q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hq, hfp⟩, hk⟩, h⟩ := h
      have hal : Alike u w := vk_alike (B := B) hfp (shapeOf_typed hO hTQ hw) hvu
      split at h
      · next c cs' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨he, h⟩ := h
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        refine trueL_cons ?_ (hrec (fun ix T'' hT hk => field_eq_of_sel hO hTW hTQ hfp hal hw hT hk hu1
          (by rw [hrU]; rfl) hvu)
          (fun ix T'' k hT hk => field_coll_of_pair hO hTW hfp hT hk hu1 (by rw [hrU]; rfl) hvu) cs' h)
        have hpe := Inox.Input.pureExprCheck_sound hq
        obtain ⟨E2, hwf, hh⟩ := has_type_refined hO hTW.toAnswered _ U0 E1 u (Nat.lt_succ_self _) hu1 hrU
        rw [(hTW.so hO).holds _ _ _ hwf] at hh
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
        obtain ⟨f2, r, hf, hr2⟩ := hh
        cases E2 with
        | Env t0 vs0 =>
        simp only [env_bind] at hf
        have hnp : ∀ a b, u ≠ .PropV a b := np_of_alike hal (shape_np hfp (shapeOf_typed hO hTQ hw))
        have := holds_true (eval_pure_noprop hpe hnp hf) hr2
        subst this
        have h3 := eval_pure_alike_true hO (Q' := Q) (t' := []) (vs' := []) hpe hal hf
        rw [← feval_substVar (A := As) (G := G) hO (hsel f2) hpe] at h3
        exact ⟨f2, fun f hf => (Inox.FMono.feval_mono_all hO hf _ env).ok h3⟩
      · cases h
    · next U1 hU =>
      split at h
      · split at h
        · next g s' g' a cs' hg =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨hgg, ha⟩, hT⟩, h⟩ := h
          subst g'
          have := Inox.Lowered.exprEq_eq _ _ _ ha
          subst this
          have hT := Inox.Lowered.tyEq_eq _ _ _ hT
          subst hT
          refine trueL_cons ?_ (hrec (fun ix T'' hT hk => by
            cases ix <;> simp only [tupComp, Option.some.injEq, reduceCtorEq] at hT
            subst hT; exact absurd rfl hk)
            (fun ix T'' k hT hk => by
            cases ix <;> simp only [tupComp, Option.some.injEq, reduceCtorEq] at hT
            subst hT; simp [collKOf] at hk) cs' h)
          obtain ⟨f0, hb⟩ := hih w (List.Mem.head _) u _ g s' E1 U0 E (typFnOf_mem hg) hrU hu1 hvu hw
          exact ⟨f0, fun f hf => by simp only [fevalA, feval_listA, hsel]; exact hb f hf⟩
        · cases h
      · simp only [Bool.and_eq_true] at h
        exact hrec (fun ix T'' hT hk => field_eq_of_sel hO hTW hTQ h.1
          (vk_alike h.1 (shapeOf_typed hO hTQ hw) hvu) hw hT hk hu1 (by rw [hrU]) hvu)
          (fun ix T'' k hT hk => field_coll_of_pair hO hTW h.1 hT hk hu1 (by rw [hrU]) hvu) cs h.2
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    simp [guardsOk, Inox.Simplified.substParams] at h
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    simp [guardsOk, Inox.Simplified.substParams] at h
  | .Param _ _ :: _, .Param _ _ :: _, _, _, [], _, _, _, _, _, _, _, _, _, _, hu, _, _, _, _ => by
    (rw [(hTW.so hO).params_have_types] at hu <;> try twf); simp at hu
  | .Param _ _ :: _, .Param _ _ :: _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, ht, _, _, _, _, _ => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht

/-- The body of a typing function is true at a value of a constructor of Logos where the guards of the
constructor of the input that it is matched with are. -/
theorem branches_true (hO : O.Sound) {F : List FunDef} {L : Link} {i cv sv : Id} {tps : List Ty}
    {vs : List Value} {fsv : List Param} {iv : Id → List Param → List Param → List Expr → Bool}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV cv tps vs))
    (hl : lookup_ctor (Inox.Simplified.ctorsOf Q) cv = .Ok (.Constructor cv sv fsv)) :
    ∀ (cs : List Constructor) (e : Expr), branchesOk F A M L Q p i σ iv cs e = true →
      (∀ c s fs, Constructor.Constructor c s fs ∈ cs → L.κ.lookup (c, i) = some cv →
        ∀ gs, guardsOk F A M p (iv c (Inox.Simplified.substParams σ fs) fsv)
          (Inox.Simplified.substParams σ fs) fsv gs = true → TrueL As G O Q env gs) →
      ∃ f0, ∀ f, f0 ≤ f → fevalA As G O Q f env e = .Ok (.BoolV true)
  | [], e, h, _ => by
    cases e with
    | BooleanLiteral b =>
      cases b
      · simp [branchesOk, isTrueE] at h
      · exact ⟨0, fun f _ => by simp [fevalA]⟩
    | _ => simp [branchesOk, isTrueE] at h
  | .Constructor c1 s1 fs1 :: cs, e, h, hiv => by
    have hiv' := fun c s fs hm => hiv c s fs (List.mem_cons_of_mem _ hm)
    simp only [branchesOk] at h
    split at h
    · next c' hk1 =>
      split at h
      · next k1 s1' fs1' hl1 =>
        obtain ⟨_, _, _, hn1⟩ := Inox.Simplified.lookup_ctor_mem hl1
        cases hn1
        split at h
        · exact branches_true hO hp hl cs e h hiv'
        · split at h
          · next p' c'' g rest =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨hpp, hcc⟩, hg⟩, hr⟩ := h
            subst p' c''
            by_cases hc : c' = cv
            · subst hc
              rw [hl] at hl1
              simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hl1
              obtain ⟨-, -, rfl⟩ := hl1
              obtain ⟨f0, hb⟩ := hiv c1 s1 fs1 (List.Mem.head _) hk1 _ hg
              have hb' : ∃ f0, ∀ f, f0 ≤ f → fevalA As G O Q f env g = .Ok (.BoolV true) := by
                cases g with
                | And es => exact ⟨f0, fun f hf => by simp only [fevalA]; exact hb f hf⟩
                | _ => exact ⟨f0, fun f hf => feval_and_one (hb f hf)⟩
              obtain ⟨f0, hb⟩ := hb'
              exact ⟨f0, fun f hf => by
                simp only [fevalA, feval_boolA, hp]
                rw [dite_eq_left (by simp)]
                exact hb f hf⟩
            · obtain ⟨f0, hb⟩ := branches_true hO hp hl cs rest hr hiv'
              exact ⟨f0, fun f hf => by
                simp only [fevalA, feval_boolA, hp]
                rw [dite_eq_right (by simpa using hc)]
                exact hb f hf⟩
          · cases h
      · cases h
    · cases h

/-- The kinds of fields don't depend on the refinements of the type arguments. -/
theorem fieldKinds_erase (nm : Id → List Ty → Id) (tps : List Id) (Ts : List Ty) : ∀ fs : List Param,
    (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (fieldKindOf nm) =
      (Inox.Simplified.substParams (tps.zip Ts) fs).map (fieldKindOf nm)
  | [] => rfl
  | .Param f T :: fs => by
    simp only [Inox.Simplified.substParams, List.map_cons, fieldKindOf, fieldKindOfTy_subst_erase,
      fieldKinds_erase nm tps Ts fs]

set_option maxRecDepth 2000 in
/-- The calls of the typing functions of `A` hold of the values that values of their types are lowered
to. -/
theorem typing_true {R : InputRead} {L : Link} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF Q) (hA : typFnOk R L Q M A = true) (hG : ∀ T g s', (T, g, s') ∈ A → G g = none)
    (hrepG : ∀ m ∈ A, ∀ s Ts, m.1 = .ADTType s Ts → ∀ c fs tps vs,
      lookup_ctor R.ctors c = .Ok (.Constructor c s fs) → C.rep c tps vs = vs) :
    ∀ n v, sizeOf v < n → ∀ tenv, TrueAt As G O R.program Q A L.nm (L.sig R).cmap C CT tenv v
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, tenv => by
    intro u U g s' E1 T E' hm hres hu hvu h
    have hc := List.all_eq_true.mp hA _ hm
    have ih := fun w (hw : sizeOf w < n) => typing_true hO hTW hTQ hA hG hrepG n w hw []
    simp only [typFnEntryOk] at hc
    cases U with
    | ADTType s Ts =>
      obtain ⟨E2, args, hu, hargs⟩ := has_type_args hO hTW _ T E1 u (Nat.lt_succ_self _) hu hres
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨-, hsrt⟩, hsQ⟩, hnd⟩, hfn⟩, hcs⟩, -⟩ := hc
      rw [beq_iff_eq] at hsrt
      have hnd := of_decide_eq_true hnd
      have hG' := hG _ _ _ hm
      simp only [fieldKindOfTy] at hvu
      generalize hnm : L.nm s (erase_all Ts) = i at hsrt hnd hfn hcs hvu
      cases Q with
      | Program fns cs ss is eqs ft =>
      (rw [(hTQ.so hO).has_type] at h <;> try twf)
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
            have hpv' : O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] []) vs fields'
                = true := by simpa [bind_types] using hpv
            obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
            cases hk
            have hcc := List.all_eq_true.mp hcs _ hmem
            simp only [bne_self_eq_false, Bool.false_or] at hcc
            split at hcc
            · next c0 j hpre =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcc
              obtain ⟨⟨⟨⟨hji, hκ⟩, hE⟩, hnodup⟩, hcc⟩ := hcc
              subst hji
              have herase := Inox.Lowered.tyEq_eq _ _ _ hE
              simp only [Ty.ADTType.injEq, true_and] at herase
              split at hcc
              · next c2 s0 fs hlc0 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                obtain ⟨⟨⟨⟨hc0, hs0⟩, hl⟩, hpk⟩, hfs⟩ := hcc
                subst c2 s0
                split at hfn
                · rename_i g0 p0 _ _ body s4 tps4 inv4 eq4 hlf hls4
                  simp only [Bool.and_eq_true, beq_iff_eq] at hfn
                  obtain ⟨⟨⟨hg0, hs4⟩, hlen⟩, hbr⟩ := hfn
                  subst g0 s4
                  simp only [progFuns] at hlf
                  have hcm : Constructor.Constructor c0 s fs ∈ instCtors R s := by
                    simp only [instCtors, List.mem_filter, beq_self_eq_true, and_true]
                    exact (Inox.Simplified.lookup_ctor_mem hlc0).1
                  -- the value of the input
                  (rw [(hTW.so hO).has_type] at hu <;> try twf)
                  cases u with
                  | ADTV c tpsu us =>
                    simp only [InputRead.program] at hu
                    split at hu
                    · next c3 s5 fsu hlcu =>
                      split at hu
                      · next s6 tps6 inv6 eq6 hls6 =>
                        rw [hls4] at hls6
                        cases hls6
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
                        obtain ⟨⟨rfl, -⟩, hpu, hinv⟩ := hu
                        obtain ⟨hmu, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlcu
                        cases hk
                        obtain ⟨c4, _, tps0, ks, vs4, he, hK1, hK2, hvs⟩ := vk_adt_iff.mp hvu
                        cases he
                        -- the constructor of the value is the one that `κ` matches with that of Logos
                        have hK1 : L.ctorAt R c tps0 = some c'' := hK1
                        have hK2 : L.ctorKinds R c tps0 = some (j, ks) := hK2
                        rw [ctorAt_eq hlcu] at hK1
                        simp only [Link.ctorKinds, hlcu] at hK2
                        obtain ⟨-, hK2⟩ := Option.ite_none_right_eq_some.mp hK2
                        simp only [Option.some.injEq, Prod.mk.injEq] at hK2
                        obtain ⟨hj, hks⟩ := hK2
                        rw [hj] at hK1 hks
                        have hcu : Constructor.Constructor c s fsu ∈ instCtors R s := by
                          simp only [instCtors, List.mem_filter, beq_self_eq_true, and_true]
                          exact hmu
                        have hsame := filterMap_nodup_inj hnd hcu hcm hK1 hκ
                        simp only [Constructor.Constructor.injEq, true_and] at hsame
                        obtain ⟨rfl, rfl⟩ := hsame
                        rw [hrepG _ hm _ _ rfl _ _ _ _ hlcu] at hvs
                        -- the kinds of the fields are those of their types
                        have hT : erase_all (L.sortTargs j) = erase_all Ts := by
                          rw [← herase]
                          simp [Link.targs, hpre]
                        have hIT : L.instTargs R j = erase_all Ts := by
                          simp only [Link.instTargs, hsrt, hls4, hT]
                          cases tps4 with
                          | nil =>
                            cases Ts with
                            | nil => rfl
                            | cons => simp at hlen
                          | cons => rfl
                        have hl1 : fsu.length = fields'.length := by simpa using hl
                        have hn : noFnParams
                            (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fsu) := by
                          simpa only [Link.instSub, hsrt, hls4, hIT] using nfn_of_zip hl1 hfs
                        simp only [hls4] at hpk
                        simp only [Link.instFields, hsrt, hls4, hT] at hks
                        rw [← hks] at hvs
                        replace hvs := typKinds_vks hpk hn hvs
                        rw [fieldKinds_erase] at hvs
                        have hp : lookup_var (env_vars (.Env [] [.Binding p0
                            (.ADTV c'' (erase_all (O.resolve_all (env_types E') [])) vs)])) p0 =
                            .Ok (.ADTV c'' (erase_all (O.resolve_all (env_types E') [])) vs) := by
                          simp [env_vars, lookup_var]
                        have hvsz : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                          have := List.sizeOf_lt_of_mem hw
                          simp only [Value.ADTV.sizeOf_spec] at hsz
                          omega
                        have hl' : lookup_ctor (Inox.Simplified.ctorsOf (.Program fns cs ss is eqs ft)) c'' =
                            .Ok (.Constructor c'' s' fields') := by
                          simpa [Inox.Simplified.ctorsOf] using hlc
                        obtain ⟨f0, hb⟩ := branches_true (As := As) (G := G) hO hp hl' (instCtors R s) body hbr
                          fun c5 s5 fs5 hm5 hk5 gs hgs => by
                            have hsame := filterMap_nodup_inj hnd hm5 hcu hk5 hK1
                            simp only [Constructor.Constructor.injEq] at hsame
                            obtain ⟨rfl, rfl, rfl⟩ := hsame
                            refine guards_true (nm := L.nm) (Ps := R.program) (fs := fs5) hO hTW hTQ fields'
                              [] [] us vs gs (.Env [] []) (.Env (bind_types tps4 args (env_types E2)) [])
                              (by simpa using hp) (by simpa using hl') rfl (by simpa using hnodup) hgs hpv' hpu
                              (fun f T hm => ?_) hvs
                              (fun w hw => ih w (hvsz w hw))
                              fun hs hcs es hes => ?_
                            · show O.resolve (bind_types tps4 args (env_types E2)) T = _
                              rw [resolve_inst hO tps4 args (env_types E2) T, hargs]
                            · cases inv4 with
                              | none =>
                                simp only [invTail, List.isEmpty_iff] at hes
                                subst hes
                                exact ⟨0, fun f _ => by simp only [feval_andA]⟩
                              | some f =>
                                obtain ⟨b, h1, h2⟩ := invTail_valOf hO hs hcs hlcu hes
                                obtain ⟨N, h2⟩ := h2 f rfl tpsu args (env_types E2)
                                have hb : b = true := by
                                  simp only [] at hinv
                                  rw [(hTW.so hO).invariant_holds _ _ _ _ _ (hTW.wf (q := .invariant_holds _ _ _ _ _) hinv)] at hinv
                                  simp only [decide_eq_true_eq, Bool.and_eq_true] at hinv
                                  obtain ⟨fl, r, hr, hv⟩ := hinv
                                  have h3 := (Inox.Bridge.call_mono_all hO (le_max_left fl N) _ _ _ _).ok hr
                                  have h4 := h2 O.answer (max fl N) (le_max_right fl N)
                                  rw [call_with_answer'] at h4
                                  have := h3.symm.trans h4
                                  simp only [Result.Ok.injEq] at this
                                  subst this
                                  simpa only [value_holds] using hv
                                subst hb
                                exact ⟨0, fun f _ => h1 f⟩
                        refine ⟨max f0 0 + 1, fun f hf => ?_⟩
                        unfold fcallA
                        rw [dite_eq_right (by omega), hG']
                        simp only [hlf, bind_all, bind_types]
                        exact hb (f - 1) (by omega)
                      · cases hu
                    · cases hu
                  | _ => simp at hu
                · cases hfn
              · cases hcc
            · cases hcc
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp at hc


/-- The value `w` of Logos that a value of `simpleTy` is lowered to has the form of the type `T'` of Logos
that `fieldPair` matches with it, and the kind of values of `T'`. -/
theorem vk_shape_simple {F : List FunDef} {M : List (Id × List Ty × Id)} {nm : Id → List Ty → Id}
    {K : CMap} {C : Codes} {CT : DCodes} {u w : Value} : ∀ {B T' : Ty}, simpleTy B = true →
      shapeOf B u → fieldPair F M B T' = true → VK K C (fieldKindOfTy nm B) u w CT →
        shapeOf T' w ∧ (valKOf T').has w
  | .RefinementType y T p, T', hs, hsu, hp, h => by
    cases T' with
    | RefinementType y' T' p' =>
      simp only [fieldPair, Bool.or_eq_true, Bool.and_eq_true] at hp
      simp only [simpleTy] at hs
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · obtain ⟨h1, h2⟩ := vk_shape_simple (T' := T') hs hsu hp h
        exact ⟨h1, h2⟩
      · split at hp
        · simp only [Bool.and_eq_true] at hp
          obtain ⟨h1, h2⟩ := vk_shape_simple (T' := .RefinementType _ T' _) hs hsu hp.2 h
          exact ⟨h1, h2⟩
        · obtain ⟨h1, h2⟩ := vk_shape_simple (T' := T') hs hsu hp h
          exact ⟨h1, h2⟩
    | _ => simp [fieldPair] at hp
  | .IntegerType, T', _, _, hp, h => by
    cases T' <;> simp [fieldPair] at hp
    simp only [fieldKindOfTy, VK] at h
    obtain ⟨⟨i, rfl⟩, rfl⟩ := h
    exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  | .BooleanType, T', _, _, hp, h => by
    cases T' <;> simp [fieldPair] at hp
    simp only [fieldKindOfTy, VK] at h
    obtain ⟨⟨b, rfl⟩, rfl⟩ := h
    exact ⟨⟨b, rfl⟩, ⟨b, rfl⟩⟩
  | .RealType, T', _, _, hp, h => by
    cases T' <;> simp [fieldPair] at hp
    simp only [fieldKindOfTy, VK] at h
    obtain ⟨⟨n, d, rfl, hd⟩, rfl⟩ := h
    exact ⟨⟨n, d, rfl⟩, ⟨n, d, rfl, by have := hd.1; omega⟩⟩
  | .ADTType s Ts, T', _, _, hp, h => by
    obtain ⟨s', rfl, -⟩ := fieldPair_adt hp
    simp only [fieldKindOfTy] at h
    cases vk_data.mp h
    exact ⟨⟨_, _, _, rfl⟩, trivial⟩
  | .StringType, T', _, hsu, hp, h | .BVType _ _, T', _, hsu, hp, h | .SetType _, T', _, hsu, hp, h
  | .MapType _ _, T', _, hsu, hp, h => by
    simp only [fieldKindOfTy] at h
    have hw := vk_any_shape (by simp) hsu h
    cases T' <;> simp [fieldPair] at hp
    simp_all [shapeOf, valKOf, ValK.has]
  | .UnitType, _, hs, _, _, _ | .CharType, _, hs, _, _, _
  | .FPType _ _, _, hs, _, _, _ | .RoundingModeType, _, hs, _, _, _ | .PropType, _, hs, _, _, _
  | .TypeParameter _, _, hs, _, _, _ | .TupleType _, _, hs, _, _, _ | .BagType _, _, hs, _, _, _
  | .FunctionType _ _, _, hs, _, _, _ | .PiType _ _, _, hs, _, _, _ | .SigmaType _ _, _, hs, _, _, _ => by
    simp [simpleTy] at hs

/-- The checker selects no component of a value of Logos of a type that `fieldPair` matches with a
type of `simpleTy`. -/
theorem simple_noTup {F : List FunDef} {M : List (Id × List Ty × Id)} {D T' : Ty}
    (hs : simpleTy D = true) (hp : fieldPair F M D T' = true) :
    ∀ i ix T'', tupComp T' (i :: ix) ≠ some T'' := by
  intro i ix T'' hT
  cases T' <;> simp only [tupComp, reduceCtorEq] at hT
  cases D <;> simp_all [fieldPair, simpleTy]

/-- The call of a typing function of `A` is true at each value `w` that a value of its type is lowered to,
whatever its type in `Q` (`TrueAt`). -/
def TrueAtV (As : Asm) (G : Graph) (O : Oracle) (Ps Q : Program) (A : List (Ty × Id × Id))
    (nm : Id → List Ty → Id) (K : CMap) (C : Codes) (CT : DCodes) (tenv : List TypeBinding) (w : Value) :
    Prop :=
  ∀ u U g s'' E1 T, (U, g, s'') ∈ A → O.resolve (env_types E1) T = U → O.has_type Ps E1 u T = true →
    VK K C (fieldKindOfTy nm U) u w CT →
    ∃ f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] tenv [w] = .Ok (.BoolV true)


/-- `guards_true` where the fields are of `simpleTy`, whatever the types of the values of Logos in `Q`. -/
theorem guards_trueV (hO : O.Sound) (hTW : O.TypingWF Ps) {c' : Id} {tps : List Ty}
    {s2 : Id} {iv : List Expr → Bool} :
    ∀ (fs fs' pre : List Param) (vpre us vs : List Value) (cs : List Expr) (E1 : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      guardsOk (progFuns Ps) A M p iv (Inox.Simplified.substParams σ fs) fs' cs = true →
      (∀ f U, Param.Param f U ∈ Inox.Simplified.substParams σ fs → simpleTy U = true) →
      O.params_have_types Ps E1 us fs = true →
      (∀ f T, Param.Param f T ∈ fs → O.resolve (env_types E1) T = Inox.Simplified.substTy σ T) →
      VKs K C ((Inox.Simplified.substParams σ fs).map (fieldKindOf nm)) us vs CT →
      (∀ w ∈ vs, TrueAtV As G O Ps Q A nm K C CT (env_types env) w) →
      ((∀ g ix e k, fieldSel p (Inox.Simplified.substParams σ fs) fs' g ix = some (e, k) →
          ∃ w, LowV As G O Q env e k w ∧
            ∃ u, select_field fs us g = .Ok u ∧ tupSelV u ix = .Ok w) →
        (∀ g ix e k, fieldColl p (Inox.Simplified.substParams σ fs) fs' g ix = some (e, k) →
          ∃ w, CollLowV As G O Q env e k w ∧ ∃ u u', select_field fs us g = .Ok u ∧
            tupSelV u ix = .Ok u' ∧ CollSame O k u' w) →
        ∀ cs, iv cs = true → TrueL As G O Q env cs) →
      TrueL As G O Q env cs
  | [], [], _, _, us, vs, cs, _, _, _, _, _, h, _, _, _, _, _, hiv =>
    hiv (fun g ix e k h => by simp [fieldSel, Inox.Simplified.substParams] at h)
      (fun g ix e k h => by simp [fieldColl, Inox.Simplified.substParams] at h) cs h
  | .Param x U0 :: fs, .Param f' T' :: fs', pre, vpre, u :: us, w :: ws, cs, E1, hp, hc, hpre, hn, h, hsf,
      hu, hr, hv, hih, hiv => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    have hsel : ∀ fuel, fevalA As G O Q fuel env (.ADTSelector (.Variable p) f') = .Ok w :=
      fun fuel => feval_sel hp hc hpre hnf
    (rw [(hTW.so hO).params_have_types] at hu <;> try twf)
    simp only [Bool.and_eq_true] at hu
    have hs0 := hsf x (Inox.Simplified.substTy σ U0) (by simp [Inox.Simplified.substParams])
    have hsf' : ∀ f U, Param.Param f U ∈ Inox.Simplified.substParams σ fs → simpleTy U = true :=
      fun f U hm => hsf f U (by simp [Inox.Simplified.substParams, hm])
    obtain ⟨hu1, hu⟩ := hu
    have hrU := hr x U0 (by simp)
    have hsu := has_type_shape hO hTW _ U0 E1 u (Nat.lt_succ_self _) hu1
    rw [hrU] at hsu
    simp only [Inox.Simplified.substParams] at h hv hiv
    obtain ⟨hvu, hvs⟩ := hv
    simp only [fieldKindOf] at hvu
    have hrec := fun (hnt : ∀ i ix T'', tupComp T' (i :: ix) ≠ some T'')
        (hal : valKOf T' ≠ .other → u = w ∧ (valKOf T').has w)
        (halc : ∀ ix T'' k, tupComp T' ix = some T'' → collKOf T'' = some k →
          ix = [] ∧ k.shape w ∧ CollSame O k u w) cs'
        (h' : guardsOk (progFuns Ps) A M p iv (Inox.Simplified.substParams σ fs) fs' cs' = true) =>
      guards_trueV hO hTW fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) us ws cs' _
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' h' hsf' hu
        (fun g U hm => by rw [Inox.Simplified.env_types_bind]; exact hr g U (by simp [hm])) hvs
        (fun w' hw' => hih w' (List.mem_cons_of_mem _ hw'))
        (fun hs hcs => hiv (fun g ix e k he => by
          simp only [fieldSel] at he
          split at he
          · next hfg =>
            subst hfg
            split at he
            · next T'' hT =>
              cases ix with
              | cons i ix => exact absurd hT (hnt i ix T'')
              | nil =>
              simp only [tupComp, Option.some.injEq] at hT
              subst hT
              split at he
              · cases he
              · next hk =>
                cases he
                exact ⟨w, ⟨(hal hk).2, hsel⟩, w, by simp only [select_field, (hal hk).1, dite_true],
                  rfl⟩
            · cases he
          · next hfg =>
            obtain ⟨w', h1, h2⟩ := hs g ix e k he
            exact ⟨w', h1, by simpa only [select_field, hfg, dite_false] using h2⟩)
        (fun g ix e k he => by
          simp only [fieldColl] at he
          split at he
          · next hfg =>
            subst hfg
            split at he
            · next T'' hT =>
              obtain ⟨k', hk, he⟩ := Option.map_eq_some_iff.mp he
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              obtain ⟨rfl, hsh, hsame⟩ := halc ix T'' k' hT hk
              exact ⟨w, ⟨hsh, hsel⟩, u, u, by simp only [select_field, dite_true], rfl, hsame⟩
            · cases he
          · next hfg =>
            obtain ⟨w', h1, u1, u2, h2, h3, h4⟩ := hcs g ix e k he
            exact ⟨w', h1, u1, u2, by simpa only [select_field, hfg, dite_false] using h2, h3, h4⟩))
    generalize hUe : Inox.Simplified.substTy σ U0 = U at h hvu hrU hs0 hsu
    simp only [guardsOk] at h
    split at h
    · next y B q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hq, hfp⟩, hk⟩, h⟩ := h
      have hsh := vk_shape_simple (F := progFuns Ps) (M := M) (B := B) (by simpa [simpleTy] using hs0) hsu hfp hvu
      have hal : Alike u w := vk_alike (B := B) hfp hsh.1 hvu
      split at h
      · next c cs' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨he, h⟩ := h
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        refine trueL_cons ?_ (hrec (simple_noTup (by simpa [simpleTy] using hs0) hfp)
          (fun hk => ⟨alike_has hk hal hsh.2, hsh.2⟩)
          (fun ix T'' k hT hk => field_coll_of_pair hO hTW hfp hT hk hu1 (by rw [hrU]; rfl) hvu) cs' h)
        have hpe := Inox.Input.pureExprCheck_sound hq
        obtain ⟨E2, hwf, hh⟩ := has_type_refined hO hTW.toAnswered _ U0 E1 u (Nat.lt_succ_self _) hu1 hrU
        rw [(hTW.so hO).holds _ _ _ hwf] at hh
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
        obtain ⟨f2, r, hf, hr2⟩ := hh
        cases E2 with
        | Env t0 vs0 =>
        simp only [env_bind] at hf
        have hnp : ∀ a b, u ≠ .PropV a b := np_of_alike hal (shape_np hfp hsh.1)
        have := holds_true (eval_pure_noprop hpe hnp hf) hr2
        subst this
        have h3 := eval_pure_alike_true hO (Q' := Q) (t' := []) (vs' := []) hpe hal hf
        rw [← feval_substVar (A := As) (G := G) hO (hsel f2) hpe] at h3
        exact ⟨f2, fun f hf => (Inox.FMono.feval_mono_all hO hf _ env).ok h3⟩
      · cases h
    · next U1 hU =>
      split at h
      · split at h
        · next g s' g' a cs' hg =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨hgg, ha⟩, hT⟩, h⟩ := h
          subst g'
          have := Inox.Lowered.exprEq_eq _ _ _ ha
          subst this
          have hT := Inox.Lowered.tyEq_eq _ _ _ hT
          subst hT
          refine trueL_cons ?_ (hrec (fun i ix T'' hT => by simp [tupComp] at hT)
            (fun hk => absurd rfl hk)
            (fun ix T'' k hT hk => by
            cases ix <;> simp only [tupComp, Option.some.injEq, reduceCtorEq] at hT
            subst hT; simp [collKOf] at hk) cs' h)
          obtain ⟨f0, hb⟩ := hih w (List.Mem.head _) u _ g s' E1 U0 (typFnOf_mem hg) hrU hu1 hvu
          exact ⟨f0, fun f hf => by simp only [fevalA, feval_listA, hsel]; exact hb f hf⟩
        · cases h
      · simp only [Bool.and_eq_true] at h
        have hsh := vk_shape_simple hs0 hsu h.1 hvu
        exact hrec (simple_noTup hs0 h.1) (fun hk => ⟨alike_has hk (vk_alike h.1 hsh.1 hvu) hsh.2, hsh.2⟩)
          (fun ix T'' k hT hk => field_coll_of_pair hO hTW h.1 hT hk hu1 (by rw [hrU]) hvu) cs h.2
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    simp [guardsOk, Inox.Simplified.substParams] at h
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    simp [guardsOk, Inox.Simplified.substParams] at h
  | .Param _ _ :: _, .Param _ _ :: _, _, _, [], _, _, _, _, _, _, _, _, _, hu, _, _, _, _ => by
    (rw [(hTW.so hO).params_have_types] at hu <;> try twf); simp at hu
  | .Param _ _ :: _, .Param _ _ :: _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, hv, _, _ => by
    simp [Inox.Simplified.substParams, VKs] at hv


set_option maxRecDepth 2000 in
/-- The calls of the typing functions of `A` hold of the values that values of their types are lowered
to, whatever the types of these in `Q`, where the fields of the types of the functions are of
`simpleTy` (`typFnsSimple`): `typing_true` without the typing in `Q`. -/
theorem typing_trueV {R : InputRead} {L : Link} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hA : typFnOk R L Q M A = true) (hS : typFnsSimple R A = true)
    (hG : ∀ T g s', (T, g, s') ∈ A → G g = none)
    (hrepG : ∀ m ∈ A, ∀ s Ts, m.1 = .ADTType s Ts → ∀ c fs tps vs,
      lookup_ctor R.ctors c = .Ok (.Constructor c s fs) → C.rep c tps vs = vs) :
    ∀ n v, sizeOf v < n → ∀ tenv, TrueAtV As G O R.program Q A L.nm (L.sig R).cmap C CT tenv v
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, tenv => by
    intro u U g s' E1 T hm hres hu hvu
    have hc := List.all_eq_true.mp hA _ hm
    have hsm := List.all_eq_true.mp hS _ hm
    have ih := fun w (hw : sizeOf w < n) => typing_trueV hO hTW hA hS hG hrepG n w hw []
    simp only [typFnEntryOk] at hc
    cases U with
    | ADTType s Ts =>
      obtain ⟨E2, args, hu, hargs⟩ := has_type_args hO hTW _ T E1 u (Nat.lt_succ_self _) hu hres
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨-, hsrt⟩, -⟩, hnd⟩, hfn⟩, hcs⟩, hsr⟩ := hc
      rw [beq_iff_eq] at hsrt
      have hnd := of_decide_eq_true hnd
      have hG' := hG _ _ _ hm
      simp only [fieldKindOfTy] at hvu
      generalize hnm : L.nm s (erase_all Ts) = i at hsrt hnd hfn hcs hvu hsr
      cases Q with
      | Program fns cs ss is eqs ft =>
      split at hfn
      · rename_i g0 p0 _ _ body s4 tps4 inv4 eq4 hlf hls4
        simp only [Bool.and_eq_true, beq_iff_eq] at hfn
        obtain ⟨⟨⟨hg0, hs4⟩, hlen⟩, hbr⟩ := hfn
        subst g0 s4
        simp only [progFuns] at hlf
        -- the value of the input
        (rw [(hTW.so hO).has_type] at hu <;> try twf)
        cases u with
        | ADTV c tpsu us =>
          simp only [InputRead.program] at hu
          split at hu
          · next c3 s5 fsu hlcu =>
            split at hu
            · next s6 tps6 inv6 eq6 hls6 =>
              rw [hls4] at hls6
              cases hls6
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
              obtain ⟨⟨rfl, -⟩, hpu, hinv⟩ := hu
              obtain ⟨hmu, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlcu
              cases hk
              -- the value of Logos, of the constructor that `κ` matches with that of the value
              obtain ⟨c'', tps', tps0, ks, vs, rfl, hK1, hK2, hvs⟩ := vk_adt_iff.mp hvu
              have hK1 : L.ctorAt R c tps0 = some c'' := hK1
              have hK2 : L.ctorKinds R c tps0 = some (i, ks) := hK2
              rw [ctorAt_eq hlcu] at hK1
              simp only [Link.ctorKinds, hlcu] at hK2
              obtain ⟨-, hK2⟩ := Option.ite_none_right_eq_some.mp hK2
              simp only [Option.some.injEq, Prod.mk.injEq] at hK2
              obtain ⟨hj, hks⟩ := hK2
              rw [hj] at hK1 hks
              have hcu : Constructor.Constructor c s fsu ∈ instCtors R s := by
                simp only [instCtors, List.mem_filter, beq_self_eq_true, and_true]
                exact hmu
              -- the constructor of Logos is one of `s'`
              have hsr1 := List.all_eq_true.mp hsr _ hcu
              simp only [hK1] at hsr1
              split at hsr1
              · next c5 s7 fields' hlc =>
                rw [beq_iff_eq] at hsr1
                subst s7
                obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
                cases hk
                have hcc := List.all_eq_true.mp hcs _ hmem
                simp only [bne_self_eq_false, Bool.false_or] at hcc
                split at hcc
                · next c0 j hpre =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcc
                  obtain ⟨⟨⟨⟨hji, hκ⟩, hE⟩, hnodup⟩, hcc⟩ := hcc
                  subst hji
                  have herase := Inox.Lowered.tyEq_eq _ _ _ hE
                  simp only [Ty.ADTType.injEq, true_and] at herase
                  split at hcc
                  · next c2 s0 fs hlc0 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                    obtain ⟨⟨⟨⟨hc0, hs0⟩, hl⟩, hpk⟩, hfs⟩ := hcc
                    subst c2 s0
                    have hcm : Constructor.Constructor c0 s fs ∈ instCtors R s := by
                      simp only [instCtors, List.mem_filter, beq_self_eq_true, and_true]
                      exact (Inox.Simplified.lookup_ctor_mem hlc0).1
                    have hsame := filterMap_nodup_inj hnd hcu hcm hK1 hκ
                    simp only [Constructor.Constructor.injEq, true_and] at hsame
                    obtain ⟨rfl, rfl⟩ := hsame
                    rw [hrepG _ hm _ _ rfl _ _ _ _ hlcu] at hvs
                    -- the kinds of the fields are those of their types
                    have hT : erase_all (L.sortTargs j) = erase_all Ts := by
                      rw [← herase]
                      simp [Link.targs, hpre]
                    have hIT : L.instTargs R j = erase_all Ts := by
                      simp only [Link.instTargs, hsrt, hls4, hT]
                      cases tps4 with
                      | nil =>
                        cases Ts with
                        | nil => rfl
                        | cons => simp at hlen
                      | cons => rfl
                    have hl1 : fsu.length = fields'.length := by simpa using hl
                    have hn : noFnParams
                        (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fsu) := by
                      simpa only [Link.instSub, hsrt, hls4, hIT] using nfn_of_zip hl1 hfs
                    simp only [hls4] at hpk
                    simp only [Link.instFields, hsrt, hls4, hT] at hks
                    rw [← hks] at hvs
                    replace hvs := typKinds_vks hpk hn hvs
                    rw [fieldKinds_erase] at hvs
                    have hp : lookup_var (env_vars (.Env [] [.Binding p0 (.ADTV c'' tps' vs)])) p0 =
                        .Ok (.ADTV c'' tps' vs) := by
                      simp [env_vars, lookup_var]
                    -- the fields are of `simpleTy`
                    have hsf : ∀ f U, Param.Param f U ∈ Inox.Simplified.substParams (tps4.zip Ts) fsu →
                        simpleTy U = true := by
                      simp only [hls4, List.all_eq_true] at hsm
                      intro f U hmf
                      exact hsm _ hcu _ hmf
                    have hvsz : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                      have := List.sizeOf_lt_of_mem hw
                      simp only [Value.ADTV.sizeOf_spec] at hsz
                      omega
                    have hl' : lookup_ctor (Inox.Simplified.ctorsOf (.Program fns cs ss is eqs ft)) c'' =
                        .Ok (.Constructor c'' s' fields') := by
                      simpa [Inox.Simplified.ctorsOf] using hlc
                    obtain ⟨f0, hb⟩ := branches_true (As := As) (G := G) hO hp hl' (instCtors R s) body hbr
                      fun c5 s5 fs5 hm5 hk5 gs hgs => by
                        have hsame := filterMap_nodup_inj hnd hm5 hcu hk5 hK1
                        simp only [Constructor.Constructor.injEq] at hsame
                        obtain ⟨rfl, rfl, rfl⟩ := hsame
                        refine guards_trueV (nm := L.nm) (Ps := R.program) (fs := fs5) hO hTW fields'
                          [] [] us vs gs (.Env (bind_types tps4 args (env_types E2)) [])
                          (by simpa using hp) (by simpa using hl') rfl (by simpa using hnodup) hgs hsf hpu
                          (fun f T hm => ?_) hvs
                          (fun w hw => ih w (hvsz w hw))
                          fun hs hcs es hes => ?_
                        · show O.resolve (bind_types tps4 args (env_types E2)) T = _
                          rw [resolve_inst hO tps4 args (env_types E2) T, hargs]
                        · cases inv4 with
                          | none =>
                            simp only [invTail, List.isEmpty_iff] at hes
                            subst hes
                            exact ⟨0, fun f _ => by simp only [feval_andA]⟩
                          | some f =>
                            obtain ⟨b, h1, h2⟩ := invTail_valOf hO hs hcs hlcu hes
                            obtain ⟨N, h2⟩ := h2 f rfl tpsu args (env_types E2)
                            have hb : b = true := by
                              simp only [] at hinv
                              rw [(hTW.so hO).invariant_holds _ _ _ _ _ (hTW.wf (q := .invariant_holds _ _ _ _ _) hinv)] at hinv
                              simp only [decide_eq_true_eq, Bool.and_eq_true] at hinv
                              obtain ⟨fl, r, hr, hv⟩ := hinv
                              have h3 := (Inox.Bridge.call_mono_all hO (le_max_left fl N) _ _ _ _).ok hr
                              have h4 := h2 O.answer (max fl N) (le_max_right fl N)
                              rw [call_with_answer'] at h4
                              have := h3.symm.trans h4
                              simp only [Result.Ok.injEq] at this
                              subst this
                              simpa only [value_holds] using hv
                            subst hb
                            exact ⟨0, fun f _ => h1 f⟩
                    refine ⟨max f0 0 + 1, fun f hf => ?_⟩
                    unfold fcallA
                    rw [dite_eq_right (by omega), hG']
                    simp only [hlf, bind_all, bind_types]
                    exact hb (f - 1) (by omega)
                  · cases hcc
                · cases hcc
              · cases hsr1
            · cases hu
          · cases hu
        | _ => simp at hu
      · cases hfn
    | _ => simp at hc

end True

end Inox.Joined
