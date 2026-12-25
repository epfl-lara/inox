/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SortTyping
public import Inox.Joined.FoEq
public import Inox.Joined.ValueRange
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Types whose typing is structural

The types of `plainTy`: primitive types, type parameters, tuples, sets, bags and maps of such types,
and datatypes of sorts without invariants whose fields are of such types, given the type parameters
of the sort. Inox types their values by their shapes alone, without evaluating anything: the
typing at such a type is determined, and doesn't depend on the variables or on the environment that
gives the type (`fixed_plain`), and the values of the type are those of `valTy`
(`valTy_of_plain`).
-/

namespace Inox.BagInput.PlainTy

open Inox.Semantics Inox.Encoded Inox.Joined Inox.Bags Inox.Typing Inox.SetOps
  Inox.Local Inox.Simplified

/-- The primitive types, whose formats exist. -/
def primTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => fp_format e s
  | _ => false

/-- The sort `s` takes `n` type parameters. -/
def sortArity (ss : List ADTSort) (s : Id) (n : Nat) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == n
  | _ => false

mutual
/-- Types whose typing is structural, given the sorts `S` whose fields are of such types and the
type parameters `bd`. -/
def plainTy (ss : List ADTSort) (S : List Id) (bd : Id → Bool) : Ty → Bool
  | .TypeParameter x => bd x
  | .TupleType Ts => plainTys ss S bd Ts
  | .SetType T => plainTy ss S bd T
  | .BagType T => plainTy ss S bd T
  | .MapType K V => plainTy ss S bd K && plainTy ss S bd V
  | .ADTType s Ts => S.contains s && sortArity ss s Ts.length && plainTys ss S bd Ts
  | T => primTy T

/-- `plainTy` of each type. -/
def plainTys (ss : List ADTSort) (S : List Id) (bd : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => plainTy ss S bd T && plainTys ss S bd Ts
end

/-- The sort `s` has no invariant, and the fields of its constructors are of `plainTy` given `S`
and its type parameters. -/
def sortFieldsPlain (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none _) => cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (plainTy ss S (tparams.contains ·))
  | _ => false

/-- Removes, `k` times, the sorts of `S` whose fields are not of `plainTy` given `S`. -/
def plainSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, S => S
  | k + 1, S => plainSortsIter cs ss k (S.filter (sortFieldsPlain cs ss S))

/-- The sorts whose fields are of `plainTy` given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def plainSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let S := plainSortsIter cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
  if S.all (sortFieldsPlain cs ss S) then S else []

/-- The closed types of `plainTy` of the program. -/
abbrev Plain (P : Program) (T : Ty) : Prop :=
  plainTy (pSs P) (plainSorts (pCs P) (pSs P)) (fun _ => true) T = true

theorem plainSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id}
    (h : s ∈ plainSorts cs ss) : sortFieldsPlain cs ss (plainSorts cs ss) s = true := by
  unfold plainSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

mutual
theorem erase_plain {ss : List ADTSort} {S : List Id} {bd : Id → Bool} :
    ∀ {T : Ty}, plainTy ss S bd T = true → erase T = T
  | .TypeParameter _, _ => rfl
  | .TupleType _, h => by
    simp only [plainTy] at h
    simp only [erase, erase_plains h]
  | .SetType _, h => by
    simp only [plainTy] at h
    simp only [erase, erase_plain h]
  | .BagType _, h => by
    simp only [plainTy] at h
    simp only [erase, erase_plain h]
  | .MapType _ _, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp only [erase, erase_plain h.1, erase_plain h.2]
  | .ADTType _ _, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp only [erase, erase_plains h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _ => rfl
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [plainTy, primTy] at h

theorem erase_plains {ss : List ADTSort} {S : List Id} {bd : Id → Bool} :
    ∀ {Ts : List Ty}, plainTys ss S bd Ts = true → erase_all Ts = Ts
  | [], _ => rfl
  | _ :: _, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    simp only [erase_all, erase_plain h.1, erase_plains h.2]
end

theorem plainTys_iff {ss : List ADTSort} {S : List Id} {bd : Id → Bool} : ∀ {Ts : List Ty},
    plainTys ss S bd Ts = true ↔ ∀ T ∈ Ts, plainTy ss S bd T = true
  | [] => by simp [plainTys]
  | T :: Ts => by simp [plainTys, plainTys_iff (Ts := Ts)]

theorem tsubsts_len (σ : Id → Option Ty) : ∀ Ts : List Ty, (tsubsts σ Ts).length = Ts.length
  | [] => by simp [tsubsts]
  | _ :: Ts => by simp [tsubsts, tsubsts_len σ Ts]

theorem lookup_zip_mem (a : Id) : ∀ (tps : List Id) (args : List Ty), args.length = tps.length →
    a ∈ tps → ∃ U ∈ args, (tps.zip args).lookup a = some U
  | [], _, _, h => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: tps, t :: args, h, hm => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hx : a = x
    · subst hx
      exact ⟨t, .head _, by simp⟩
    · have hb : (a == x) = false := by simp [hx]
      obtain ⟨U, hU, he⟩ := lookup_zip_mem a tps args (by simpa using h)
        ((List.mem_cons.mp hm).resolve_left hx)
      exact ⟨U, .tail _ hU, by rw [hb]; exact he⟩

mutual
/-- Types of `plainTy` keep to it where their type parameters are replaced by such types. -/
theorem plain_subst {ss : List ADTSort} {S : List Id} {bd : Id → Bool} {tps : List Id}
    {args : List Ty} (hl : args.length = tps.length)
    (ha : ∀ U ∈ args, plainTy ss S bd U = true) : ∀ {F : Ty},
    plainTy ss S (tps.contains ·) F = true → plainTy ss S bd (fieldAt tps args F) = true
  | .TypeParameter a, h => by
    simp only [plainTy, List.contains_iff_mem] at h
    obtain ⟨U, hU, he⟩ := lookup_zip_mem a tps args hl h
    simp only [fieldAt, tsubst, argS, he]
    exact ha U hU
  | .TupleType _, h => by
    simp only [plainTy] at h
    have := plain_substs hl ha h
    simpa only [fieldAt, tsubst, plainTy] using this
  | .SetType _, h => by
    simp only [plainTy] at h
    have := plain_subst hl ha h
    simpa only [fieldAt, tsubst, plainTy] using this
  | .BagType _, h => by
    simp only [plainTy] at h
    have := plain_subst hl ha h
    simpa only [fieldAt, tsubst, plainTy] using this
  | .MapType _ _, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    have h1 := plain_subst hl ha h.1
    have h2 := plain_subst hl ha h.2
    simp only [fieldAt] at h1 h2
    simp only [fieldAt, tsubst, plainTy, h1, h2, Bool.and_self]
  | .ADTType _ _, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    have h2 := plain_substs hl ha h.2
    simp only [fieldAt, tsubst, plainTy, tsubsts_len, h.1.1, h.1.2, h2, Bool.and_self]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .RoundingModeType, h | .BVType _ _, h | .FPType _ _, h => by
    simpa only [fieldAt, tsubst, plainTy] using h
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [plainTy, primTy] at h

theorem plain_substs {ss : List ADTSort} {S : List Id} {bd : Id → Bool} {tps : List Id}
    {args : List Ty} (hl : args.length = tps.length)
    (ha : ∀ U ∈ args, plainTy ss S bd U = true) : ∀ {Fs : List Ty},
    plainTys ss S (tps.contains ·) Fs = true → plainTys ss S bd (tsubsts (argS tps args) Fs) = true
  | [], _ => by simp [tsubsts, plainTys]
  | _ :: _, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    have h1 := plain_subst hl ha h.1
    have h2 := plain_substs hl ha h.2
    simp only [fieldAt] at h1
    simp only [tsubsts, plainTys, h1, h2, Bool.and_self]
end

theorem paramTy_mem : ∀ {fs : List Param} {p : Param}, p ∈ fs → paramTy p ∈ param_types fs
  | .Param _ _ :: _, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [param_types, paramTy]
    · simp only [param_types, List.mem_cons]
      exact .inr (paramTy_mem h)

/-- The fields of a constructor of a sort of `plainTy`. -/
theorem plain_fields {cs : List Constructor} {ss : List ADTSort} {s : Id} {Ts : List Ty}
    {bd : Id → Bool} (hT : plainTy ss (plainSorts cs ss) bd (.ADTType s Ts) = true)
    {c c0 : Id} {fs : List Param} (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    {s0 : Id} {tparams : List Id} {inv eq : Option Id}
    (hs : lookup_sort ss s = .Ok (.Sort s0 tparams inv eq)) :
    inv = none ∧ Ts.length = tparams.length ∧ ∀ p ∈ fs,
      erase (paramTy p) = paramTy p ∧
        plainTy ss (plainSorts cs ss) bd (fieldAt tparams Ts (paramTy p)) = true := by
  simp only [plainTy, Bool.and_eq_true, List.contains_iff_mem, plainTys_iff] at hT
  obtain ⟨⟨hS, har⟩, hts⟩ := hT
  have h1 := plainSorts_ok hS
  unfold sortFieldsPlain at h1
  unfold sortArity at har
  rw [hs] at h1 har
  simp only [beq_iff_eq] at har
  cases inv with
  | some g => simp at h1
  | none =>
    simp only at h1
    have hF := List.all_eq_true.mp h1 _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hF
    refine ⟨rfl, har.symm, fun p hp => ?_⟩
    have := hF _ (paramTy_mem hp)
    exact ⟨erase_plain this, plain_subst har.symm hts this⟩

mutual
/-- The types of first-order shapes: without functions, refinements, and dependent types. -/
def substFree : Ty → Bool
  | .TupleType Ts => substFrees Ts
  | .SetType T => substFree T
  | .BagType T => substFree T
  | .MapType K V => substFree K && substFree V
  | .ADTType _ Ts => substFrees Ts
  | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => false
  | _ => true

/-- `substFree` of each type. -/
def substFrees : List Ty → Bool
  | [] => true
  | T :: Ts => substFree T && substFrees Ts
end

theorem ofTys_forall {cs : List Constructor} {ss : List ADTSort} :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      List.Forall₂ (OfTy cs ss) (fs.map paramTy) vs
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons h (ofTys_forall hr)

theorem map_paramTy_unnamed : ∀ Ts : List Ty, (Ts.map (Param.Param "")).map paramTy = Ts
  | [] => rfl
  | _ :: Ts => by simp only [List.map_cons, paramTy, map_paramTy_unnamed Ts]

/-- Of a type of `plainTy`, the values are all compared as values, or none of them. -/
theorem ofTy_eqPrim {cs : List Constructor} {ss : List ADTSort} {S : List Id} {bd : Id → Bool}
    {T : Ty} (hT : plainTy ss S bd T = true) {x y : Value} (hx : OfTy cs ss T x)
    (hy : OfTy cs ss T y) (h : eqPrim x = true) : eqPrim y = true := by
  cases hx <;> simp only [eqPrim, Bool.false_eq_true] at h
  all_goals cases hy
  all_goals first | rfl | simp [plainTy, primTy] at hT

/-- The elements of a set of values of a type of `plainTy` are distinct as `OfTy` has them, where
the semantics compares them as values. -/
theorem prims_of_ofTy {cs : List Constructor} {ss : List ADTSort} {S : List Id} {bd : Id → Bool}
    {T : Ty} (hT : plainTy ss S bd T = true) {xs : List Value} (h : ∀ x ∈ xs, OfTy cs ss T x)
    (hn : (∀ x ∈ xs, eqPrim x = true) → xs.Nodup) : prims_distinct xs = true := by
  have e : ∀ x : Value, eq_prim x = eqPrim x := fun x => by cases x <;> rfl
  by_cases hx : ∃ x ∈ xs, eqPrim x = true
  · obtain ⟨x, hm, hx⟩ := hx
    exact prims_distinct_of_nodup (hn fun y hy => ofTy_eqPrim hT (h x hm) (h y hy) hx)
  · rw [prims_distinct_iff]
    exact List.Pairwise.imp_of_mem (R := fun _ _ => True)
      (fun ha _ _ hp => absurd ⟨_, ha, (e _).symm.trans hp⟩ hx)
      (List.pairwise_of_forall fun _ _ => trivial)

mutual
/-- A type whose instance is of `plainTy` has no refinements or dependent types. -/
theorem plain_of_field {ss : List ADTSort} {S : List Id} {bd : Id → Bool} {tps : List Id}
    {args : List Ty} : ∀ {F : Ty}, erase F = F →
    plainTy ss S bd (fieldAt tps args F) = true → substFree F = true
  | .TypeParameter _, _, _ => rfl
  | .TupleType _, he, h => by
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [fieldAt, tsubst, plainTy] at h
    simpa only [substFree] using plains_of_field he h
  | .SetType _, he, h => by
    simp only [erase, Ty.SetType.injEq] at he
    simp only [fieldAt, tsubst, plainTy] at h
    simpa only [substFree] using plain_of_field (tps := tps) (args := args) he h
  | .BagType _, he, h => by
    simp only [erase, Ty.BagType.injEq] at he
    simp only [fieldAt, tsubst, plainTy] at h
    simpa only [substFree] using plain_of_field (tps := tps) (args := args) he h
  | .MapType _ _, he, h => by
    simp only [erase, Ty.MapType.injEq] at he
    simp only [fieldAt, tsubst, plainTy, Bool.and_eq_true] at h
    have h1 := plain_of_field (tps := tps) (args := args) he.1 h.1
    have h2 := plain_of_field (tps := tps) (args := args) he.2 h.2
    simp only [substFree, h1, h2, Bool.and_self]
  | .ADTType _ _, he, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at he
    simp only [fieldAt, tsubst, plainTy, Bool.and_eq_true] at h
    simpa only [substFree] using plains_of_field he h.2
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .RoundingModeType, _, _ | .BVType _ _, _, _
  | .FPType _ _, _, _ => rfl
  | .FunctionType _ _, _, h | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h
  | .RefinementType _ _ _, _, h => by simp [fieldAt, tsubst, plainTy, primTy] at h

theorem plains_of_field {ss : List ADTSort} {S : List Id} {bd : Id → Bool} {tps : List Id}
    {args : List Ty} : ∀ {Fs : List Ty}, erase_all Fs = Fs →
    plainTys ss S bd (tsubsts (argS tps args) Fs) = true → substFrees Fs = true
  | [], _, _ => rfl
  | _ :: _, he, h => by
    simp only [erase_all, List.cons.injEq] at he
    simp only [tsubsts, plainTys, Bool.and_eq_true] at h
    have h1 := plain_of_field (tps := tps) (args := args) he.1 h.1
    have h2 := plains_of_field he.2 h.2
    simp only [substFrees, h1, h2, Bool.and_self]
end

mutual
/-- The two substitutions agree on the types of `substFree`. -/
theorem substTy_plain {tps : List Id} {args : List Ty} : ∀ {F : Ty}, substFree F = true →
    substTy (tps.zip args) F = fieldAt tps args F
  | .TypeParameter a, _ => by
    simp only [substTy, fieldAt, tsubst, argS]
    cases (tps.zip args).lookup a <;> rfl
  | .TupleType _, h => by
    simp only [substFree] at h
    simp only [substTy, fieldAt, tsubst, substTys_plain h]
  | .SetType _, h => by
    simp only [substFree] at h
    have := substTy_plain (tps := tps) (args := args) h
    simp only [fieldAt] at this
    simp only [substTy, fieldAt, tsubst, this]
  | .BagType _, h => by
    simp only [substFree] at h
    have := substTy_plain (tps := tps) (args := args) h
    simp only [fieldAt] at this
    simp only [substTy, fieldAt, tsubst, this]
  | .MapType _ _, h => by
    simp only [substFree, Bool.and_eq_true] at h
    have h1 := substTy_plain (tps := tps) (args := args) h.1
    have h2 := substTy_plain (tps := tps) (args := args) h.2
    simp only [fieldAt] at h1 h2
    simp only [substTy, fieldAt, tsubst, h1, h2]
  | .ADTType _ _, h => by
    simp only [substFree] at h
    simp only [substTy, fieldAt, tsubst, substTys_plain h]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _ => by
    simp only [substTy, fieldAt, tsubst]
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [substFree] at h

theorem substTys_plain {tps : List Id} {args : List Ty} : ∀ {Fs : List Ty}, substFrees Fs = true →
    substTys (tps.zip args) Fs = tsubsts (argS tps args) Fs
  | [], _ => by simp only [substTys, tsubsts]
  | _ :: _, h => by
    simp only [substFrees, Bool.and_eq_true] at h
    have h1 := substTy_plain (tps := tps) (args := args) h.1
    simp only [fieldAt] at h1
    simp only [substTys, tsubsts, h1, substTys_plain h.2]
end

section
variable {O : Oracle}

theorem prim_has_type_base {T : Ty} (hT : primTy T = true) (v : Value) :
    prim_has_type v T = baseV T v := by
  cases T <;> simp only [primTy, Bool.false_eq_true, decide_eq_true_eq] at hT <;> cases v <;>
    simp only [prim_has_type, baseV, value_in_range]
  · rename_i s w s' w' x
    by_cases h1 : s = s' <;> by_cases h2 : w = w' <;> simp_all
  · rename_i e m e' m' x
    by_cases h1 : e = e' <;> by_cases h2 : m = m' <;> simp only [h1, h2, decide_true, decide_false,
      beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.and_false, beq_eq_false_iff_ne.mpr,
      ne_eq, not_false_eq_true]
    subst h1 h2
    simp only [fp_bits_ok, hT, Bool.true_and, eq_comm (a := x)]

theorem resolve_all_len (hO : O.Sound) (tenv : List TypeBinding) : ∀ Ts : List Ty,
    (O.resolve_all tenv Ts).length = Ts.length
  | [] => by rw [hO.resolve_all]
  | _ :: Ts => by rw [hO.resolve_all]; simp [resolve_all_len hO tenv Ts]

/-- The typing of the values of the fields of a constructor of a sort of `plainTy`, in any
environment that gives the type arguments `Ts`. -/
theorem plain_params (hO : O.Sound) {P : Program} {n : Nat} {tparams : List Id} {Ts : List Ty}
    {fs : List Param} (hl : Ts.length = tparams.length)
    (he : ∀ p ∈ fs, erase (paramTy p) = paramTy p)
    (hF : ∀ p ∈ fs, Fixed O P (fieldAt tparams Ts (paramTy p)) n)
    {vs : List Value} (hv : ∀ v ∈ vs, sizeOf v < n) {tenv : List TypeBinding} {args : List Ty}
    (hr : O.resolve_all tenv args = Ts) :
    ∃ β, O.Det (.params_have_types P (.Env (bind_types tparams args tenv) []) vs fs) β ∧
      (β = true ↔ List.Forall₂ (fun v p =>
        O.has_type P (.Env [] []) v (fieldAt tparams Ts (paramTy p)) = true) vs fs) := by
  have hla : args.length = tparams.length := by
    rw [← hl, ← hr, resolve_all_len hO]
  refine params_det (q := fun v F => O.has_type P (.Env [] []) v (fieldAt tparams Ts F)) []
    fun p hp v hv' vars => ?_
  refine hF p hp _ vars _ v (hv v hv') ?_
  rw [resolve_bind hO hla (he p hp), hr]

/-- The typing of values at a type parameter that no type binds. -/
theorem fixed_tparam (hO : O.Sound) {P : Program} (a : Id) (n : Nat) :
    Fixed O P (.TypeParameter a) n := by
  have leaf : ∀ (tenv : List TypeBinding) (vars : List Binding) (v : Value),
      lookup_type tenv a = none →
      O.Det (.has_type P (.Env tenv vars) v (.TypeParameter a))
        (match v with | .GenericV y _ => decide (a = y) | _ => false) := fun tenv vars v hl => by
    refine Oracle.Det.step fun qa _ => ?_
    simp only [Oracle.rhsWith, env_types]
    split
    · next hm => rw [hl] at hm; cases hm
    · rfl
  have free : ∀ (v : Value),
      O.has_type P (.Env [] []) v (.TypeParameter a) =
        (match v with | .GenericV y _ => decide (a = y) | _ => false) := fun v =>
    hO.det (leaf [] [] v (by simp [lookup_type]))
  have go : ∀ m tenv vars T v, sizeOf tenv < m → O.resolve tenv T = .TypeParameter a →
      O.Det (.has_type P (.Env tenv vars) v T)
          (O.has_type P (.Env [] []) v (.TypeParameter a)) := by
    intro m
    induction m with
    | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro tenv vars T v hn hr
      cases T
      case TypeParameter b =>
        rw [hO.resolve] at hr
        simp only at hr
        split at hr
        · next y u uenv hl =>
          exact .tparam hl (ih uenv [] u v (by have := lookup_size hl; omega) hr)
        · next hl =>
          cases hr
          rw [free]
          exact leaf tenv vars v hl
      all_goals (rw [hO.resolve] at hr; simp at hr)
  exact fun tenv vars T v _ hr => go (sizeOf tenv + 1) tenv vars T v (Nat.lt_succ_self _) hr

/-- The typing at a primitive type. -/
theorem fixed_prim (hO : O.Sound) {P : Program} {T0 : Ty} (h : primTy T0 = true) (n : Nat) :
    Fixed O P T0 n := by
  refine fixed_of hO (fun a ha => by subst ha; simp [primTy] at h)
    fun tenv vars T v _ hT hr => ?_
  have e : T = T0 := by
    cases T
    case TypeParameter b => exact absurd rfl (hT b)
    all_goals (rw [hO.resolve] at hr; subst hr; first | rfl | simp [primTy] at h)
  subst e
  cases T <;> simp only [primTy, Bool.false_eq_true] at h
  all_goals
    refine ⟨by wf_leaf, ?_⟩
    rw [hO.has_type _ _ _ _ (by wf_leaf), hO.has_type _ _ _ _ (by wf_leaf)]

/-- The typing at a datatype of a sort of `plainTy`, given that at the types of its fields. -/
theorem fixed_adt (hO : O.Sound) {P : Program} {s : Id} {Ts : List Ty}
    (hT : Plain P (.ADTType s Ts))
    {n : Nat} (ih : ∀ T, Plain P T → Fixed O P T n) : Fixed O P (.ADTType s Ts) (n + 1) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hv hT' hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT' _)
  · next s' args =>
    rw [hO.resolve] at hr
    simp only [Ty.ADTType.injEq] at hr
    obtain ⟨rfl, hr⟩ := hr
    have r0 := Inox.Bridge.resolve_all_empty hO Ts
    cases v with
    | ADTV c tps vs =>
      have size : ∀ v ∈ vs, sizeOf v < n := fun v hv' => by
        have := List.sizeOf_lt_of_mem hv'
        simp at hv
        omega
      cases P with
      | Program fs cs ss is eq ft =>
      -- the fields are typed alike in the two environments
      have det : ∀ c0 fields s0 tparams inv eqf,
          lookup_ctor cs c = .Ok (.Constructor c0 s' fields) →
          lookup_sort ss s' = .Ok (.Sort s0 tparams inv eqf) →
          inv = none ∧ ∃ β,
            O.Det (.params_have_types (.Program fs cs ss is eq ft)
              (.Env (bind_types tparams args tenv) []) vs fields) β ∧
            O.Det (.params_have_types (.Program fs cs ss is eq ft)
              (.Env (bind_types tparams Ts []) []) vs fields) β := by
        intro c0 fields s0 tparams inv eqf hc hs
        obtain ⟨hi, hl, hF⟩ := plain_fields (cs := cs) (ss := ss) hT hc hs
        have he := fun p hp => (hF p hp).1
        have hf := fun p hp => ih _ (hF p hp).2
        obtain ⟨β, d, hb⟩ := plain_params hO hl he hf size hr
        obtain ⟨β', d', hb'⟩ := plain_params hO hl he hf size r0
        have : β = β' := Bool.eq_iff_iff.2 (hb.trans hb'.symm)
        exact ⟨hi, β, d, this ▸ d'⟩
      have wf : ∀ (tenv' : List TypeBinding) (vars' : List Binding) (args' : List Ty),
          O.resolve_all tenv' args' = Ts →
          (∀ c0 fields s0 tparams inv eqf, lookup_ctor cs c = .Ok (.Constructor c0 s' fields) →
            lookup_sort ss s' = .Ok (.Sort s0 tparams inv eqf) → inv = none ∧ ∃ β,
              O.Det (.params_have_types (.Program fs cs ss is eq ft)
                (.Env (bind_types tparams args' tenv') []) vs fields) β) →
          O.WF (.has_type (.Program fs cs ss is eq ft) (.Env tenv' vars') (.ADTV c tps vs)
            (.ADTType s' args')) := by
        intro tenv' vars' args' _ h
        refine wf_adt fun c1 s2 fields s3 tparams inv eqf hc hs hss _ => ?_
        subst hss
        obtain ⟨hi, β, d⟩ := h _ _ _ _ _ _ hc hs
        exact ⟨β, d, fun _ f hf => by rw [hi] at hf; cases hf⟩
      have w1 := wf tenv vars args hr fun c0 fields s0 tparams inv eqf hc hs =>
        let ⟨hi, β, d, _⟩ := det c0 fields s0 tparams inv eqf hc hs
        ⟨hi, β, d⟩
      have w2 := wf [] [] Ts r0 fun c0 fields s0 tparams inv eqf hc hs =>
        let ⟨hi, β, _, d⟩ := det c0 fields s0 tparams inv eqf hc hs
        ⟨hi, β, d⟩
      refine ⟨w1, ?_⟩
      rw [hO.has_type _ _ _ _ w1, hO.has_type _ _ _ _ w2]
      simp only [env_types, hr, r0]
      split
      · next c0 s2 fields hc =>
        split
        · next s0 tparams inv eqf hs =>
          by_cases hss : s' = s2
          · subst hss
            obtain ⟨hi, β, d1, d2⟩ := det _ _ _ _ _ _ hc hs
            subst hi
            have e1 : O.params_have_types (.Program fs cs ss is eq ft)
              (.Env (bind_types tparams args tenv) []) vs fields = β := hO.det d1
            have e2 : O.params_have_types (.Program fs cs ss is eq ft)
              (.Env (bind_types tparams Ts []) []) vs fields = β := hO.det d2
            simp only [e1, e2, decide_true, Bool.true_and]
            congr 3
            rw [hr, r0]
          · simp [hss]
        · rfl
      · rfl
    | _ =>
      refine ⟨by wf_leaf, ?_⟩
      rw [hO.has_type _ _ _ _ (by wf_leaf), hO.has_type _ _ _ _ (by wf_leaf)]

/-- **The typing at a type of `plainTy` is determined**, at any size, in any environment that gives
the type, whatever the variables. -/
theorem fixed_plain (hO : O.Sound) {P : Program} {T : Ty} (hT : Plain P T) (n : Nat) :
    Fixed O P T n := by
  induction n generalizing T with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    cases T
    case TypeParameter a => exact fixed_tparam hO a _
    case TupleType Ts =>
      cases Ts with
      | nil => exact fixed_tuple_nil hO _
      | cons A As =>
        simp only [Plain, plainTy, plainTys, Bool.and_eq_true] at hT
        exact fixed_tuple_cons hO (ih hT.1) (ih (by simpa only [Plain, plainTy] using hT.2))
    case SetType A => exact fixed_set hO (ih (by simpa only [Plain, plainTy] using hT))
    case BagType A => exact fixed_bag hO (ih (by simpa only [Plain, plainTy] using hT))
    case MapType K V =>
      simp only [Plain, plainTy, Bool.and_eq_true] at hT
      exact fixed_map hO (ih hT.1) (ih hT.2)
    case ADTType s Ts => exact fixed_adt hO hT fun T h => ih h
    all_goals first
      | exact fixed_prim hO (by simpa only [Plain, plainTy] using hT) _

/-- A value of `eq_prim` contains no function. -/
theorem eq_prim_no_fn {x : Value} (h : eq_prim x = true) : contains_function x = false := by
  cases x <;> simp_all [eq_prim, contains_function]

/-- Values that the semantics finds distinct are distinct where it compares them as values. -/
theorem prims_of_distinct (hO : O.Sound) {P : Program} {fuel : Int} : ∀ {xs : List Value},
    distinct_values O P fuel xs = .Ok true → prims_distinct xs = true
  | [], _ => by simp [prims_distinct]
  | x :: xs, h => by
    rw [distinct_values] at h
    split at h
    · next hc =>
      refine prims_distinct_cons (fun hp => ?_) (prims_of_distinct hO h)
      rw [eq_prim_no_fn hp] at hc
      cases hc
    · split at h
      · next b hb =>
        split at h
        · cases h
        · next hb' =>
          refine prims_distinct_cons (fun hp hm => ?_) (prims_of_distinct hO h)
          simp only [Bool.not_eq_true] at hb'
          subst hb'
          exact set_contains_false hO.toSoundRest hp hb
            (mem_without_functions.mpr ⟨hm, eq_prim_no_fn hp⟩)
      · cases h
      · cases h

/-- **The values of a type of `plainTy` are of `valTy`.** -/
theorem valTy_of_plain (hO : O.Sound) {P : Program} {T : Ty} (hT : Plain P T) {v : Value}
    (h : O.has_type P (.Env [] []) v T = true) : valTy (pCs P) (pSs P) T v = true := by
  have go : ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n → Plain P T →
      O.has_type P (.Env [] []) v T = true → valTy (pCs P) (pSs P) T v = true := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro v T hv hT h
      have wf : ∀ {A : Ty}, Plain P A → ∀ {m : Nat} (x : Value), sizeOf x < m →
          O.WF (.has_type P (.Env [] []) x A) := fun hA m x hx =>
        (fixed_plain hO hA m).nil_wf hO [] hx
      have r0 := Inox.Bridge.resolve_empty hO
      have prim : primTy T = true → valTy (pCs P) (pSs P) T v = true := by
        intro hp
        have w : O.WF (.has_type P (.Env [] []) v T) := wf hT v (Nat.lt_succ_self _)
        rw [hO.has_type _ _ _ _ w] at h
        have e : valTy (pCs P) (pSs P) T v = baseV T v := by
          cases T <;> simp only [primTy, Bool.false_eq_true] at hp <;> cases v <;>
            simp only [valTy]
        have h' : prim_has_type v T = true := by
          cases T <;> simp only [primTy, Bool.false_eq_true] at hp <;> exact h
        rw [e, ← prim_has_type_base hp]
        exact h'
      cases T
      case TypeParameter a =>
        rw [hO.has_type _ _ _ _ (wf hT v (Nat.lt_succ_self _))] at h
        simp only [env_types, lookup_type] at h
        cases v <;> simp_all [valTy, baseV]
      case TupleType Ts =>
        have tup : ∀ (Ts : List Ty) (v : Value), sizeOf v < n + 1 → Plain P (.TupleType Ts) →
            O.has_type P (.Env [] []) v (.TupleType Ts) = true →
            valTy (pCs P) (pSs P) (.TupleType Ts) v = true := by
          intro Ts
          induction Ts with
          | nil =>
            intro v _ _ h
            rw [(nil_typed hO _ _ _).2] at h
            subst h
            simp [valTy, valTys]
          | cons A As ihs =>
            intro v hv hT h
            simp only [Plain, plainTy, plainTys, Bool.and_eq_true] at hT
            have hA : Plain P A := hT.1
            have hAs : Plain P (.TupleType As) := by simpa only [Plain, plainTy] using hT.2
            rw [tuple_iff hO (wf hA) (wf hAs)] at h
            obtain ⟨u, us, rfl, h1, h2⟩ := h
            have hs := tuple_size (v := u) (vs := us)
            have h1' := ih u A (by omega) hA h1
            have h2' := ihs (.TupleV us) (by omega) hAs h2
            simp only [valTy] at h2'
            simp only [valTy, valTys, h1', h2', Bool.and_self]
        exact tup Ts v hv hT h
      case SetType A =>
        have hA : Plain P A := by simpa only [Plain, plainTy] using hT
        rw [set_iff hO (wf hA)] at h
        obtain ⟨b, xs, rfl, hb, hx, fuel, hd⟩ := h
        simp only [env_types, r0] at hb
        simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨valAll_iff.mpr fun x hm => ih x A ?_ hA (hx x hm), hb, prims_of_distinct hO hd⟩
        have := set_size b hm
        omega
      case BagType A =>
        have hA : Plain P A := by simpa only [Plain, plainTy] using hT
        rw [bag_iff hO (wf hA)] at h
        obtain ⟨b, xs, rfl, -, hx, -⟩ := h
        simp only [valTy]
        have hel : ∀ x k, BagEntry.BagEntry x k ∈ xs → valTy (pCs P) (pSs P) A x = true := by
          intro x k hm
          have := bag_size b hm
          exact ih x A (by omega) hA (hx x k hm).2
        have key : ∀ l : List BagEntry,
            (∀ x k, BagEntry.BagEntry x k ∈ l → valTy (pCs P) (pSs P) A x = true) →
              valBag (pCs P) (pSs P) A l = true := by
          intro l
          induction l with
          | nil => intro _; simp [valBag]
          | cons e l ihl =>
            intro hl
            obtain ⟨x, k⟩ := e
            simp only [valBag, Bool.and_eq_true]
            exact ⟨hl x k (.head _), ihl fun y m hm => hl y m (.tail _ hm)⟩
        exact key xs hel
      case MapType K V =>
        simp only [Plain, plainTy, Bool.and_eq_true] at hT
        have hK : Plain P K := hT.1
        have hV : Plain P V := hT.2
        rw [map_iff hO (wf hK) (wf hV)] at h
        obtain ⟨kt, vt, xs, d, rfl, hk, ht, hd, hx, fuel, hdi⟩ := h
        simp only [env_types, r0] at hk ht
        simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq]
        have hds : sizeOf d < n := by
          have := default_size d xs kt vt
          omega
        refine ⟨⟨⟨valMap_iff.mpr fun e hm => ?_,
            ih d V hds hV hd⟩, hk, prims_of_distinct hO hdi⟩, ht⟩
        obtain ⟨a, b⟩ := e
        have := map_size (d := d) kt vt hm
        exact ⟨ih a K (by omega) hK (hx a b hm).1, ih b V (by omega) hV (hx a b hm).2⟩
      case ADTType s Ts =>
        have hTs : erase_all Ts = Ts := by
          simp only [Plain, plainTy, Bool.and_eq_true] at hT
          exact erase_plains hT.2
        have w : O.WF (.has_type P (.Env [] []) v (.ADTType s Ts)) := wf hT v (Nat.lt_succ_self _)
        rw [hO.has_type _ _ _ _ w] at h
        cases P with
        | Program fs cs ss is eq ft =>
        have r0s := Inox.Bridge.resolve_all_empty hO Ts
        cases v <;> simp only [Bool.false_eq_true] at h
        rename_i c tps vs
        simp only [env_types, r0s] at h
        split at h
        · next c0 s2 fields hc =>
          split at h
          · next s0 tparams inv eqf hs =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, htps⟩, hp, -⟩ := h
            obtain ⟨-, hl, hF⟩ := plain_fields (cs := cs) (ss := ss) hT hc hs
            have size : ∀ v ∈ vs, sizeOf v < n := fun v hv' => by
              have := List.sizeOf_lt_of_mem hv'
              simp at hv
              omega
            obtain ⟨β, dβ, hb⟩ := plain_params hO hl (fun p hp => (hF p hp).1)
              (fun p hp => fixed_plain hO (P := .Program fs cs ss is eq ft)
                (T := fieldAt tparams Ts (paramTy p)) (hF p hp).2 n) size r0s
            have eβ : O.params_have_types (.Program fs cs ss is eq ft)
              (.Env (bind_types tparams Ts []) []) vs fields = β := hO.det dβ
            have hfs := hb.1 (eβ.symm.trans hp)
            have htys : ctorTys cs ss s Ts c = some
                ((param_types fields).map (esubst fun x => (tparams.zip Ts).lookup x)) := by
              simp [ctorTys, hc, hs, hl]
            obtain rfl : tps = Ts := by
              classical
              have := of_decide_eq_true htps
              rwa [r0s, hTs] at this
            simp only [pCs, pSs, valTy, htys, decide_true, Bool.true_and]
            have key : ∀ (ps : List Param) (ys : List Value), (∀ p ∈ ps, p ∈ fields) →
                (∀ y ∈ ys, sizeOf y < n) → List.Forall₂ (fun v p => O.has_type
                  (.Program fs cs ss is eq ft) (.Env [] []) v (fieldAt tparams tps
                      (paramTy p)) = true)
                    ys ps →
                valTys cs ss (erase_all
                  ((param_types ps).map (esubst fun x => (tparams.zip tps).lookup x)))
                      ys = true := by
              intro ps ys hps hys hf
              induction hf with
              | nil => simp [param_types, valTys]
              | @cons y p ys ps h _ ihf =>
                obtain ⟨x, F⟩ := p
                have hp := hF _ (hps _ (.head _))
                simp only [paramTy] at hp h
                have e : erase (esubst (fun x => (tparams.zip tps).lookup x) F) =
                    fieldAt tparams tps F := by
                  unfold esubst
                  rw [hp.1]
                  exact erase_plain hp.2
                simp only [param_types, List.map_cons, erase_all_cons, valTys, Bool.and_eq_true, e]
                exact ⟨ih y _ (hys _ (.head _)) hp.2 h,
                  ihf (fun q hq => hps q (.tail _ hq)) (fun z hz => hys z (.tail _ hz))⟩
            exact key fields vs (fun _ h => h) size hfs
          · cases h
        · cases h
      all_goals first
        | exact prim (by simpa only [Plain, plainTy] using hT)
  exact go (sizeOf v + 1) v T (Nat.lt_succ_self _) hT h

/-- **The values that `OfTy` gives a first-order type of `plainTy` are of `valTy`.** -/
theorem valTy_of_ofTy_plain {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : plainTy ss (plainSorts cs ss) (fun _ => true) T = true)
    (hfo : foTy ss (foSorts cs ss) T = true) {v : Value} (h : OfTy cs ss T v) :
    valTy cs ss T v = true := by
  -- the types of `plainTy` are first-order: the proof needs only `hT`
  have _used := hfo
  have go : ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n →
      plainTy ss (plainSorts cs ss) (fun _ => true) T = true → OfTy cs ss T v →
      valTy cs ss T v = true := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro v T hv hT h
      have hvr := vr_of_ofTy h
      cases h with
      | int | bool | real | char | unit | rm | bv | fp | str | tparam => simp_all [valTy, baseV]
      | refine => simp [plainTy, primTy] at hT
      | fn => simp [plainTy, primTy] at hT
      | pi => simp [plainTy, primTy] at hT
      | sigma => simp [plainTy, primTy] at hT
      | prop => simp [plainTy, primTy] at hT
      | @tuple Ts vs h =>
        simp only [plainTy, plainTys_iff] at hT
        have hf := ofTys_forall h
        rw [map_paramTy_unnamed] at hf
        clear h
        simp only [valTy]
        have size : ∀ y ∈ vs, sizeOf y < n := fun y hy => by
          have := List.sizeOf_lt_of_mem hy
          simp only [Value.TupleV.sizeOf_spec] at hv
          omega
        clear hv hvr
        induction hf with
        | nil => simp [valTys]
        | @cons A y Ts ys h _ ihs =>
          simp only [valTys, Bool.and_eq_true]
          exact ⟨ih y A (size _ (.head _)) (hT _ (.head _)) h,
            ihs (fun U hU => hT U (.tail _ hU)) (fun z hz => size z (.tail _ hz))⟩
      | @set A A' xs h he hn =>
        simp only [plainTy] at hT
        simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨valAll_iff.mpr fun y hy => ih y A ?_ hT (h y hy), he, prims_of_ofTy hT h hn⟩
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.SetV.sizeOf_spec] at hv
        omega
      | @bag A A' xs h =>
        simp only [plainTy] at hT
        simp only [valTy]
        have hel : ∀ x k, BagEntry.BagEntry x k ∈ xs → valTy cs ss A x = true := by
          intro x k hm
          have := List.sizeOf_lt_of_mem hm
          simp only [Value.BagV.sizeOf_spec] at hv
          simp only [BagEntry.BagEntry.sizeOf_spec] at this
          exact ih x A (by omega) hT (h x k hm)
        have key : ∀ l : List BagEntry,
            (∀ x k, BagEntry.BagEntry x k ∈ l → valTy cs ss A x = true) →
                valBag cs ss A l = true := by
          intro l
          induction l with
          | nil => intro _; simp [valBag]
          | cons e l ihl =>
            intro hl
            obtain ⟨x, k⟩ := e
            simp only [valBag, Bool.and_eq_true]
            exact ⟨hl x k (.head _), ihl fun y m hm => hl y m (.tail _ hm)⟩
        exact key xs hel
      | @map A B A' B' es d hk hw hd hek hew hn =>
        simp only [plainTy, Bool.and_eq_true] at hT
        simp only [Value.MapV.sizeOf_spec] at hv
        have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
          have := List.sizeOf_lt_of_mem h
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          omega
        simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨valMap_iff.mpr fun e he => ?_, ih d B (by omega) hT.2 hd⟩, hek,
          prims_of_ofTy (cs := cs) (ss := ss) hT.1 (fun k hm => ?_) hn⟩, hew⟩
        · obtain ⟨a, b⟩ := e
          exact ⟨ih a A (hs a b he).1 hT.1 (hk a b he), ih b B (hs a b he).2 hT.2 (hw a b he)⟩
        · obtain ⟨w, hm⟩ := mem_keys.mp hm
          exact hk k w hm
      | @adt c s tps fs vs tparams inv eq hc hs hlen hvs vtps he =>
        subst he
        obtain ⟨-, hl, hF⟩ := plain_fields hT hc hs
        have hTs : erase_all tps = tps := by
          simp only [plainTy, Bool.and_eq_true] at hT
          exact erase_plains hT.2
        have htys : ctorTys cs ss s tps c = some
            ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x)) := by
          simp [ctorTys, hc, hs, hl]
        simp only [valTy, hTs, htys, decide_true, Bool.true_and]
        have size : ∀ y ∈ vs, sizeOf y < n := fun y hy => by
          have := List.sizeOf_lt_of_mem hy
          simp only [Value.ADTV.sizeOf_spec] at hv
          omega
        have key : ∀ (ps : List Param) (ys : List Value), (∀ p ∈ ps, p ∈ fs) →
            (∀ y ∈ ys, sizeOf y < n) →
            List.Forall₂ (OfTy cs ss) ((substParams (tparams.zip tps) ps).map paramTy) ys →
            valTys cs ss (erase_all
              ((param_types ps).map (esubst fun x => (tparams.zip tps).lookup x))) ys = true := by
          intro ps
          induction ps with
          | nil =>
            intro ys _ _ hf
            simp only [substParams, List.map_nil, List.forall₂_nil_left_iff] at hf
            subst hf
            simp [param_types, valTys]
          | cons p ps ihp =>
            intro ys hps hys hf
            obtain ⟨x, F⟩ := p
            simp only [substParams, List.map_cons, paramTy] at hf
            cases hf with
            | @cons _ y _ ys h hf =>
              have hp := hF _ (hps _ (.head _))
              simp only [paramTy] at hp
              have hF0 := plain_of_field hp.1 hp.2
              have e : erase (esubst (fun x => (tparams.zip tps).lookup x) F) =
                  fieldAt tparams tps F := by
                unfold esubst
                rw [hp.1]
                exact erase_plain hp.2
              rw [substTy_plain hF0] at h
              simp only [param_types, List.map_cons, erase_all_cons, valTys, Bool.and_eq_true, e]
              exact ⟨ih y _ (hys _ (.head _)) hp.2 h,
                ihp ys (fun q hq => hps q (.tail _ hq)) (fun z hz => hys z (.tail _ hz)) hf⟩
        exact key fs vs (fun _ h => h) size (ofTys_forall hvs)
  exact go (sizeOf v + 1) v T (Nat.lt_succ_self _) hT h

end

end Inox.BagInput.PlainTy
