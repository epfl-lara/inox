/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAnswers
public import Inox.Joined.TcvOfTyped
import all Inox.Semantics

@[expose] public section

/-!
# A check that the fields of the constructors are at types of the class

`InterpsHyps.fields` asks that the fields of a constructor, at the type arguments of a data type of
`tcvTy` whose type arguments are of `TyC`, have types of `ParamsC`. `fieldsClassCheck` checks it
from the types of the fields alone (`fields_of_check`): they are built from the types whose typings
don't read the program (`primTyC`), type parameters, the type of propositions, tuples, and data types
of sorts without an invariant (`fieldTyC`).

A type parameter is bound, by `bind_types`, to one of the type arguments, in the environment of the
data type, or to nothing: it is of `TyC` either way. A data type of a field is of `tcvTy` where it is
resolved, as are the type arguments of such a data type, by `tcvTy_parts`.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The sort `s` exists and has no invariant. -/
def sortNoInv (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ none _) => true
  | _ => false

mutual
/-- The types of fields that `fieldsClassCheck` takes: those of `primTyC`, type parameters, the
type of propositions, tuples of such types, and data types of sorts without an invariant at type
arguments of such types. -/
def fieldTyC (ss : List ADTSort) : Ty → Bool
  | .TypeParameter _ | .PropType => true
  | .TupleType ts => fieldTysC ss ts
  | .ADTType s args => sortNoInv ss s && fieldTysC ss args
  | t => primTyC t
/-- `fieldTyC` of each type. -/
def fieldTysC (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | t :: ts => fieldTyC ss t && fieldTysC ss ts
end

/-- The fields of the constructors of the sorts of `tcvSorts` are of `fieldTyC` types. -/
def fieldsClassCheck (cs : List Constructor) (ss : List ADTSort) : Bool :=
  cs.all fun
    | .Constructor _ s fps => !decide (s ∈ tcvSorts cs ss) || (param_types fps).all (fieldTyC ss)

/-- A type parameter bound by `bind_types` is bound to one of the type arguments, in the
environment given. -/
theorem lookup_bind_types {tenv uenv : List TypeBinding} {x y : Id} {u : Ty} :
    ∀ {ids : List Id} {tps : List Ty}, lookup_type (bind_types ids tps tenv) x = some (.TypeBinding y u uenv) →
      u ∈ tps ∧ uenv = tenv
  | [], _, h => by simp [bind_types, lookup_type] at h
  | _ :: _, [], h => by simp [bind_types, lookup_type] at h
  | z :: zs, t :: ts, h => by
    simp only [bind_types, lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨.head _, rfl⟩
    · obtain ⟨hm, he⟩ := lookup_bind_types h
      exact ⟨.tail _ hm, he⟩

theorem fieldTysC_all {ss : List ADTSort} : ∀ {ts : List Ty},
    fieldTysC ss ts = true ↔ ∀ t ∈ ts, fieldTyC ss t = true
  | [] => by simp [fieldTysC]
  | t :: ts => by simp [fieldTysC, fieldTysC_all (ts := ts)]

theorem tyCs_of_mem {O : Oracle} {P P' : Program} {A : Ask} {env : Env} :
    ∀ {ts : List Ty}, (∀ t ∈ ts, TyC O P P' A env t) → TyCs O P P' A env ts
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (tyCs_of_mem fun t ht => h t (.tail _ ht))

theorem tyC_of_tyCs {O : Oracle} {P P' : Program} {A : Ask} {env : Env} :
    ∀ {ts : List Ty}, TyCs O P P' A env ts → ∀ t ∈ ts, TyC O P P' A env t
  | _, .cons h _, _, .head _ => h
  | _, .cons _ hs, _, .tail _ hm => tyC_of_tyCs hs _ hm

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {P' : Program} {A : Ask}

/-- A type of `fieldTyC`, in an environment of types that binds type parameters only to types of
`TyC` in the environment `.Env tenv []`, is of `TyC` where its resolution is of `tcvTy`. -/
theorem tyC_of_fieldTyC {tenv : List TypeBinding}
    {env : Env} (htp : ∀ x y u uenv, lookup_type (env_types env) x = some (.TypeBinding y u uenv) →
      uenv = tenv ∧ TyC O (.Program fs cs ss is eq ft) P' A (.Env tenv []) u) :
    ∀ (T : Ty), fieldTyC ss T = true →
      tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT (env_types env) T)) = true →
      TyC O (.Program fs cs ss is eq ft) P' A env T
  | .TypeParameter x, _, _ => by
    cases hl : lookup_type (env_types env) x with
    | none => exact .tp_none hl
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      obtain ⟨rfl, hu⟩ := htp x y u uenv hl
      exact .tp_some hl hu
  | .PropType, _, _ => .prop
  | .TupleType ts, h, hT => by
    simp only [fieldTyC, fieldTysC_all] at h
    simp only [Intended.resolveT, erase, tcvTy, tcvTyC] at hT
    refine .tuple (tyCs_of_mem fun t ht => tyC_of_fieldTyC htp t (h t ht) ?_)
    exact tcvTys_all.mp hT _ (mem_resolve ht)
  | .ADTType s args, h, hT => by
    simp only [fieldTyC, Bool.and_eq_true, fieldTysC_all] at h
    obtain ⟨hinv, h⟩ := h
    refine .adt hT ?_ ?_
    · have hT' := hT
      simp only [Intended.resolveT, erase, tcvTy, tcvTyC, Bool.and_eq_true] at hT'
      refine tyCs_of_mem fun t ht => tyC_of_fieldTyC (env := .Env (env_types env) []) htp t (h t ht) ?_
      exact tcvTys_all.mp hT'.2 _ (mem_resolve ht)
    · intro s3 tparams f eqf hs
      change lookup_sort ss s = _ at hs
      simp [sortNoInv, hs] at hinv
  | .IntegerType, _, _ => .prim rfl
  | .BooleanType, _, _ => .prim rfl
  | .UnitType, _, _ => .prim rfl
  | .CharType, _, _ => .prim rfl
  | .RealType, _, _ => .prim rfl
  | .StringType, _, _ => .prim rfl
  | .RoundingModeType, _, _ => .prim rfl
  | .BVType _ _, _, _ => .prim rfl
  | .FPType _ _, _, _ => .prim rfl
  | .SetType _, h, _ | .BagType _, h, _ | .MapType _ _, h, _ | .FunctionType _ _, h, _
  | .RefinementType _ _ _, h, _ | .PiType _ _, h, _ | .SigmaType _ _, h, _ => by
    simp [fieldTyC, primTyC] at h

/-- Parameters of `fieldTyC` types whose resolutions are of `tcvTy` are of `ParamsC`. -/
theorem paramsC_of_fieldTyC {B tenv : List TypeBinding}
    (htp : ∀ x y u uenv, lookup_type B x = some (.TypeBinding y u uenv) →
      uenv = tenv ∧ TyC O (.Program fs cs ss is eq ft) P' A (.Env tenv []) u) :
    ∀ {ps : List Param} {env : Env}, env_types env = B →
      (∀ T ∈ param_types ps, fieldTyC ss T = true ∧
        tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT B T)) = true) →
      ParamsC O (.Program fs cs ss is eq ft) P' A env ps
  | [], _, _, _ => .nil
  | .Param x t :: ps, env, he, h => by
    have h0 := h t (by simp [param_types])
    refine .cons (tyC_of_fieldTyC (by rw [he]; exact htp) t h0.1 (he ▸ h0.2)) fun v _ => ?_
    refine paramsC_of_fieldTyC htp (by cases env; simpa [env_bind, env_types] using he) ?_
    intro T hT
    exact h T (by simp only [param_types]; exact .tail _ hT)

/-- The check gives the `fields` hypothesis of `InterpsHyps`. -/
theorem fields_of_check (hchk : fieldsClassCheck cs ss = true) :
    ∀ c c' s fps s3 tparams inv eqf args tenv, lookup_ctor cs c = .Ok (.Constructor c' s fps) →
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) →
      tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv (.ADTType s args))) = true →
      TyCs O (.Program fs cs ss is eq ft) P' A (.Env tenv []) args →
      ParamsC O (.Program fs cs ss is eq ft) P' A (.Env (bind_types tparams args tenv) []) fps := by
  intro c c' s fps s3 tparams inv eqf args tenv hc hs hT hargs
  have hE : s ∈ tcvSorts cs ss := by
    simp only [Intended.resolveT, erase, tcvTy, tcvTyC, Bool.and_eq_true, decide_eq_true_eq] at hT
    exact hT.1.1
  have hf : ∀ T ∈ param_types fps, fieldTyC ss T = true := by
    have := List.all_eq_true.mp hchk _ (lookup_ctor_mem' hc)
    simpa [hE] using this
  obtain ⟨-, -, -, hpt⟩ := (tcvTy_parts (b := true) (.Program fs cs ss is eq ft)).fields hc hs hT
  refine paramsC_of_fieldTyC (B := bind_types tparams args tenv) (tenv := tenv) ?_ rfl
    fun T hm => ⟨hf T hm, hpt T hm⟩
  intro x y u uenv hl
  obtain ⟨hm, rfl⟩ := lookup_bind_types hl
  exact ⟨rfl, tyC_of_tyCs hargs u hm⟩

end

end Inox.Joined
