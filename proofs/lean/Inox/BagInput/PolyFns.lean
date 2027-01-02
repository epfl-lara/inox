/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.FitBase
public import Inox.AnnChecks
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
# Functions with type parameters next to bags

The entry of a function with type parameters `xs` at the types `us` is what `instSub C xs us` makes of
its entry at the elements of `xs` (`polyEntry`). `kindOf_subst`: the kind of a type where `us` stand
for `xs` is what `instSub C xs us` makes of its kind, where the bags of the type whose elements
mention `xs` are of elements of their own type (`BagsAt`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input

variable {C : Coverage}

theorem mentionsInL_append (xs : List Id) : ∀ ts us : List Ty,
    mentionsInL xs (append_types ts us) = (mentionsInL xs ts || mentionsInL xs us)
  | [], _ => by simp [append_types, mentionsInL]
  | t :: ts, us => by
    simp only [append_types, mentionsInL, mentionsInL_append xs ts us, Bool.or_assoc]

mutual
theorem mentionsIn_erase (xs : List Id) : ∀ t : Ty, mentionsIn xs (erase t) = mentionsIn xs t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType | .TypeParameter _ => rfl
  | .TupleType ts => by simp only [erase, mentionsIn, mentionsInL_erase xs ts]
  | .SetType t => by simp only [erase, mentionsIn, mentionsIn_erase xs t]
  | .BagType t => by simp only [erase, mentionsIn, mentionsIn_erase xs t]
  | .MapType k v => by simp only [erase, mentionsIn, mentionsIn_erase xs k, mentionsIn_erase xs v]
  | .FunctionType ts t => by simp only [erase, mentionsIn, mentionsInL_erase xs ts, mentionsIn_erase xs t]
  | .ADTType _ ts => by simp only [erase, mentionsIn, mentionsInL_erase xs ts]
  | .RefinementType _ t _ => by simp only [erase, mentionsIn, mentionsIn_erase xs t]
  | .PiType ps t => by simp only [erase, mentionsIn, mentionsInP_erase xs ps, mentionsIn_erase xs t]
  | .SigmaType ps t => by
    simp only [erase, mentionsIn, mentionsInL_append, mentionsInP_erase xs ps, mentionsInL,
      mentionsIn_erase xs t, Bool.or_false]
theorem mentionsInL_erase (xs : List Id) : ∀ ts : List Ty, mentionsInL xs (erase_all ts) = mentionsInL xs ts
  | [] => rfl
  | t :: ts => by simp only [erase_all, mentionsInL, mentionsIn_erase xs t, mentionsInL_erase xs ts]
theorem mentionsInP_erase (xs : List Id) : ∀ ps : List Param,
    mentionsInL xs (erase_params ps) = mentionsInP xs ps
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [erase_params, mentionsInL, mentionsInP, mentionsIn_erase xs t, mentionsInP_erase xs ps]
end

/-- The elements of the bags of an erased type are of that type, or integers in place of types that
the encoder doesn't take. -/
theorem elemsAt_bagOf_or (hel : elemsOk C.plain = true) (u : Ty) (hu : erase u = u) :
    elemsAt C (bagOf C u) = u ∨ elemsAt C (bagOf C u) = .IntegerType := by
  cases hok : noBag C.names u
  · cases hi : indexOf C u with
    | some i =>
      have hel' : ∀ p ∈ C.elems, p.1 < top C ∧ elemTy C.elems p.1 = p.2 := by
        simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
        intro p hp
        have := hel.1.1 p hp
        exact ⟨this.1, tyEq_eq this.2⟩
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
      have hm := List.mem_of_find?_eq_some hp
      have hpu := List.find?_some hp
      cases tyEq_eq (Bool.and_eq_true _ _ ▸ hpu).1
      obtain ⟨hlt, he⟩ := hel' p hm
      left
      simp only [bagOf, hi, Option.getD_some, elemsAt, hlt, ↓reduceIte, he]
    | none =>
      right
      simp only [bagOf, hi, Option.getD_none, elemsAt, show ¬ top C + 2 * tyCode u < top C by omega,
        elemCode_bag, hu, hok, ↓reduceIte, Bool.false_eq_true]
  · exact .inl (elemsAt_bagOf_nb hel u hu hok).1

/-- The elements of bags of types that don't mention `xs` don't mention them. -/
theorem elemsAt_bagOf_unmentioned (hel : elemsOk C.plain = true) {xs : List Id} {u : Ty}
    (h : mentionsIn xs u = false) : mentionsIn xs (elemsAt C (bagOf C (erase u))) = false := by
  rcases elemsAt_bagOf_or hel (erase u) (erase_erase u) with e | e <;> rw [e]
  · rw [mentionsIn_erase]; exact h
  · rfl

mutual
/-- The bags of a type whose elements mention `xs` are of elements of the erasure of their type. -/
def BagsAt (C : Coverage) (xs : List Id) : Ty → Prop
  | .BagType t => mentionsIn xs t = true → elemsAt C (bagOf C (erase t)) = erase t
  | .TupleType ts => BagsAtL C xs ts
  | .ADTType s ts => BagsAtL C xs ts ∧ ∀ u ∈ innerElems C s ts, mentionsIn xs u = true → elemsAt C (bagOf C u) = u
  | .SetType t | .RefinementType _ t _ => BagsAt C xs t
  | .MapType k v => BagsAt C xs k ∧ BagsAt C xs v
  | .FunctionType ts t => BagsAtL C xs ts ∧ BagsAt C xs t
  | .PiType ps t | .SigmaType ps t => BagsAtP C xs ps ∧ BagsAt C xs t
  | _ => True
def BagsAtL (C : Coverage) (xs : List Id) : List Ty → Prop
  | [] => True
  | t :: ts => BagsAt C xs t ∧ BagsAtL C xs ts
def BagsAtP (C : Coverage) (xs : List Id) : List Param → Prop
  | [] => True
  | .Param _ t :: ps => BagsAt C xs t ∧ BagsAtP C xs ps
end

theorem kindsOf_append_types (K : EncCfg) : ∀ ts us : List Ty,
    kindsOf K (append_types ts us) = kindsOf K ts ++ kindsOf K us
  | [], _ => by simp [append_types, kindsOf]
  | t :: ts, us => by simp only [append_types, kindsOf, kindsOf_append_types K ts us, List.cons_append]

/-- The bags of the elements `u`, which are of these where they mention `xs`, are those of the elements where
`us` stand for `xs`. -/
theorem instBag_bagOf (hel : elemsOk C.plain = true) (xs : List Id) (us : List Ty) {u : Ty} (he : erase u = u)
    (h : mentionsIn xs u = true → elemsAt C (bagOf C u) = u) :
    bagOf C (erase (subst_type (zip_params xs us) u)) = instBag C xs us (bagOf C u) := by
  unfold instBag
  cases hm : mentionsIn xs u
  · have h1 := elemsAt_bagOf_unmentioned hel hm
    rw [he] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte, subst_unmentioned xs us u hm, he]
  · simp only [h hm, hm, ↓reduceIte, passedEl_bagOf, Bool.false_eq_true]

mutual
/-- **The kinds of instances**: the kind of a type where `us` stand for `xs` is what `instSub C xs us`
makes of the kind of the type. -/
theorem kindOf_subst (hel : elemsOk C.plain = true) (xs : List Id) (us : List Ty) : ∀ t : Ty, BagsAt C xs t →
    kindOf (K_of C) (subst_type (zip_params xs us) t) = (instSub C xs us).kind (kindOf (K_of C) t)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [subst_type, Encoded.kindOf]
  | .TypeParameter a, _ => by
    simp only [subst_type, Encoded.kindOf, K_of, K0, KSub.kind_other, instSub]
    cases ctx_type (zip_params xs us) a <;> rfl
  | .TupleType ts, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_tuple, kindsOf_subst hel xs us ts h]
  | .SetType t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_set, kindOf_subst hel xs us t h]
  | .MapType k v, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_map, kindOf_subst hel xs us k h.1, kindOf_subst hel xs us v h.2]
  | .FunctionType ts t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_fn, kindsOf_subst hel xs us ts h.1, kindOf_subst hel xs us t h.2]
  | .ADTType s ts, h => by
    simp only [subst_type, kindOf_adt, innerElems_subst]
    split
    · simp only [KSub.kind_app, kindsOf_subst hel xs us ts h.1, List.map_append, bagKinds, List.map_map,
        Kind.app.injEq, true_and]
      congr 1
      refine List.map_congr_left fun u hu => ?_
      simp only [Function.comp, KSub.kind_bag]
      rw [instBag_bagOf hel xs us (innerElems_erased C s ts u hu) (h.2 u hu)]
      rfl
    · rfl
  | .RefinementType _ t _, h => by
    simp only [subst_type, Encoded.kindOf, kindOf_subst hel xs us t h]
  | .PiType ps t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_fn, kindsOfP_subst hel xs us ps h.1, kindOf_subst hel xs us t h.2]
  | .SigmaType ps t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_tuple, kindsOf_append_types, kindsOfP_subst hel xs us ps h.1,
      kindsOf, kindOf_subst hel xs us t h.2, List.map_append, List.map_cons, List.map_nil]
  | .BagType t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_bag]
    show Kind.bag (bagOf C (erase (subst_type (zip_params xs us) t))) =
      Kind.bag (instBag C xs us (bagOf C (erase t)))
    unfold instBag
    cases hm : mentionsIn xs t
    · simp only [elemsAt_bagOf_unmentioned hel hm, Bool.false_eq_true, ↓reduceIte,
        subst_unmentioned xs us t hm, erase_erase]
    · simp only [h hm, mentionsIn_erase, hm, ↓reduceIte, Inox.QEquiv.subst_erase, passedEl_bagOf,
        Bool.false_eq_true]
theorem kindsOf_subst (hel : elemsOk C.plain = true) (xs : List Id) (us : List Ty) :
    ∀ ts : List Ty, BagsAtL C xs ts →
    kindsOf (K_of C) (subst_types (zip_params xs us) ts) = (kindsOf (K_of C) ts).map (instSub C xs us).kind
  | [], _ => rfl
  | t :: ts, h => by
    simp only [subst_types, kindsOf, List.map_cons, kindOf_subst hel xs us t h.1, kindsOf_subst hel xs us ts h.2]
theorem kindsOfP_subst (hel : elemsOk C.plain = true) (xs : List Id) (us : List Ty) :
    ∀ ps : List Param, BagsAtP C xs ps →
    kindsOf (K_of C) (subst_params (zip_params xs us) ps) = (kindsOfP (K_of C) ps).map (instSub C xs us).kind
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [subst_params, kindsOf, kindsOfP, List.map_cons, kindOf_subst hel xs us t h.1, kindsOfP_subst hel xs us ps h.2]
end

/-! ## The types that the instances of a function resolve to -/

theorem erase_ne_refinementType : ∀ (t : Ty) (x : Id) (u : Ty) (p : Expr), erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, x, u, p => by rw [erase_refinement]; exact erase_ne_refinementType t x u p
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ | .PropType, _, _, _ | .TypeParameter _, _, _, _ | .TupleType _, _, _, _
  | .SetType _, _, _, _ | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _
  | .ADTType _ _, _, _, _ | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp [erase]

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

/-- The binding of a type parameter in `bind_types xs tps tys` is the type of `zip_params` of what
`tps` resolve to. -/
theorem lookup_bind_types_zip (a : Id) : ∀ (xs : List Id) (tps : List Ty),
    match lookup_type (bind_types xs tps tys) a with
    | some (.TypeBinding _ t env) => env = tys ∧ t ∈ tps ∧
        ctx_type (zip_params xs (O.resolve_all tys tps)) a = some (O.resolve tys t)
    | none => ctx_type (zip_params xs (O.resolve_all tys tps)) a = none
  | [], _ => by simp [bind_types, lookup_type, zip_params, ctx_type]
  | _ :: _, [] => by simp [bind_types, lookup_type, hO.resolve_all, zip_params, ctx_type]
  | x :: xs, t :: tps => by
    have ih := lookup_bind_types_zip a xs tps
    rw [hO.resolve_all]
    simp only [bind_types, lookup_type, zip_params, ctx_type]
    by_cases hax : a = x
    · simp [hax]
    · simp only [hax, ↓reduceDIte]
      revert ih
      split
      · next t' env _ =>
        intro ih
        exact ⟨ih.1, List.mem_cons_of_mem _ ih.2.1, ih.2.2⟩
      · exact id

mutual
/-- **Instances resolve to substitutions**: an erased type resolves, where `tps` stand for `xs`, to
the erasure of the type where what `tps` resolve to stand for `xs`, if these are erased. -/
theorem resolve_bind_subst (xs : List Id) (tps : List Ty)
    (hE : ∀ t ∈ tps, erase (O.resolve tys t) = O.resolve tys t) :
    ∀ T : Ty, erase T = T →
      O.resolve (bind_types xs tps tys) T = erase (subst_type (zip_params xs (O.resolve_all tys tps)) T)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; rfl
  | .TypeParameter a, _ => by
    rw [hO.resolve]
    have h := lookup_bind_types_zip hO tys a xs tps
    simp only [subst_type]
    cases hl : lookup_type (bind_types xs tps tys) a with
    | none => rw [hl] at h; simp only [h]; rfl
    | some b =>
      obtain ⟨y, t, env⟩ := b
      rw [hl] at h
      obtain ⟨rfl, ht, hc⟩ := h
      simp only [hc]; exact (hE t ht).symm
  | .TupleType ts, hT => by
    simp only [erase, Ty.TupleType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_all_bind_subst xs tps hE ts hT]
  | .SetType u, hT => by
    simp only [erase, Ty.SetType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_bind_subst xs tps hE u hT]
  | .BagType u, hT => by
    simp only [erase, Ty.BagType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_bind_subst xs tps hE u hT]
  | .MapType u w, hT => by
    simp only [erase, Ty.MapType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_bind_subst xs tps hE u hT.1, resolve_bind_subst xs tps hE w hT.2]
  | .FunctionType ts u, hT => by
    simp only [erase, Ty.FunctionType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_all_bind_subst xs tps hE ts hT.1,
      resolve_bind_subst xs tps hE u hT.2]
  | .ADTType s ts, hT => by
    simp only [erase, Ty.ADTType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_all_bind_subst xs tps hE ts hT.2]
  | .RefinementType x u p, hT => absurd hT (erase_ne_refinementType _ x u p)
  | .PiType _ _, hT => by simp [erase] at hT
  | .SigmaType _ _, hT => by simp [erase] at hT
theorem resolve_all_bind_subst (xs : List Id) (tps : List Ty)
    (hE : ∀ t ∈ tps, erase (O.resolve tys t) = O.resolve tys t) :
    ∀ ts : List Ty, erase_all ts = ts →
      O.resolve_all (bind_types xs tps tys) ts =
        erase_all (subst_types (zip_params xs (O.resolve_all tys tps)) ts)
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, hT => by
    simp only [erase_all, List.cons.injEq] at hT
    rw [hO.resolve_all]
    simp only [subst_types, erase_all, resolve_bind_subst xs tps hE t hT.1,
      resolve_all_bind_subst xs tps hE ts hT.2]
end

mutual
/-- `resolve_bind_subst` up to refinements, at any type arguments. -/
theorem resolve_bind_erase (xs : List Id) (tps : List Ty) :
    ∀ T : Ty, erase T = T →
      erase (O.resolve (bind_types xs tps tys) T) =
        erase (subst_type (zip_params xs (erase_all (O.resolve_all tys tps))) T)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; rfl
  | .TypeParameter a, _ => by
    rw [hO.resolve]
    have h := lookup_bind_types_zip hO tys a xs tps
    simp only [subst_type, erase_all_eq_map_erase, ctx_type_zip_map]
    cases hl : lookup_type (bind_types xs tps tys) a with
    | none => rw [hl] at h; simp only [h]; rfl
    | some b =>
      obtain ⟨y, t, env⟩ := b
      rw [hl] at h
      obtain ⟨rfl, ht, hc⟩ := h
      simp only [hc, Option.map_some, erase_erase]
  | .TupleType ts, hT => by
    simp only [erase, Ty.TupleType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_all_bind_erase xs tps ts hT]
  | .SetType u, hT => by
    simp only [erase, Ty.SetType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_bind_erase xs tps u hT]
  | .BagType u, hT => by
    simp only [erase, Ty.BagType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_bind_erase xs tps u hT]
  | .MapType u w, hT => by
    simp only [erase, Ty.MapType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_bind_erase xs tps u hT.1, resolve_bind_erase xs tps w hT.2]
  | .FunctionType ts u, hT => by
    simp only [erase, Ty.FunctionType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_all_bind_erase xs tps ts hT.1, resolve_bind_erase xs tps u hT.2]
  | .ADTType s ts, hT => by
    simp only [erase, Ty.ADTType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_all_bind_erase xs tps ts hT.2]
  | .RefinementType x u p, hT => absurd hT (erase_ne_refinementType _ x u p)
  | .PiType _ _, hT => by simp [erase] at hT
  | .SigmaType _ _, hT => by simp [erase] at hT
theorem resolve_all_bind_erase (xs : List Id) (tps : List Ty) :
    ∀ ts : List Ty, erase_all ts = ts →
      erase_all (O.resolve_all (bind_types xs tps tys) ts) =
        erase_all (subst_types (zip_params xs (erase_all (O.resolve_all tys tps))) ts)
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, hT => by
    simp only [erase_all, List.cons.injEq] at hT
    rw [hO.resolve_all]
    simp only [subst_types, erase_all, resolve_bind_erase xs tps t hT.1, resolve_all_bind_erase xs tps ts hT.2]
end

mutual
/-- `resolve_bind_subst`, where only the type arguments that `T` mentions resolve to erased types. -/
theorem resolve_bind_subst_of (xs : List Id) (tps : List Ty) :
    ∀ T : Ty, erase T = T →
      (∀ a y t env, mentionsIn [a] T = true → lookup_type (bind_types xs tps tys) a = some (.TypeBinding y t env) →
        erase (O.resolve tys t) = O.resolve tys t) →
      O.resolve (bind_types xs tps tys) T = erase (subst_type (zip_params xs (O.resolve_all tys tps)) T)
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ | .PropType, _, _ => by
    rw [hO.resolve]; rfl
  | .TypeParameter a, _, hE => by
    rw [hO.resolve]
    have h := lookup_bind_types_zip hO tys a xs tps
    simp only [subst_type]
    cases hl : lookup_type (bind_types xs tps tys) a with
    | none => rw [hl] at h; simp only [h]; rfl
    | some b =>
      obtain ⟨y, t, env⟩ := b
      rw [hl] at h
      obtain ⟨rfl, ht, hc⟩ := h
      simp only [hc]; exact (hE a y t _ (by simp [mentionsIn]) hl).symm
  | .TupleType ts, hT, hE => by
    simp only [erase, Ty.TupleType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_all_bind_subst_of xs tps ts hT
      fun a y t env hm hl => hE a y t env (by simp [mentionsIn, hm]) hl]
  | .SetType u, hT, hE => by
    simp only [erase, Ty.SetType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_bind_subst_of xs tps u hT
      fun a y t env hm hl => hE a y t env (by simp [mentionsIn, hm]) hl]
  | .BagType u, hT, hE => by
    simp only [erase, Ty.BagType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_bind_subst_of xs tps u hT
      fun a y t env hm hl => hE a y t env (by simp [mentionsIn, hm]) hl]
  | .MapType u w, hT, hE => by
    simp only [erase, Ty.MapType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase,
      resolve_bind_subst_of xs tps u hT.1 fun a y t env hm hl => hE a y t env (by simp [mentionsIn, hm]) hl,
      resolve_bind_subst_of xs tps w hT.2 fun a y t env hm hl => hE a y t env (by simp [mentionsIn, hm]) hl]
  | .FunctionType ts u, hT, hE => by
    simp only [erase, Ty.FunctionType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase,
      resolve_all_bind_subst_of xs tps ts hT.1 fun a y t env hm hl => hE a y t env (by simp [mentionsIn, hm]) hl,
      resolve_bind_subst_of xs tps u hT.2 fun a y t env hm hl => hE a y t env (by simp [mentionsIn, hm]) hl]
  | .ADTType s ts, hT, hE => by
    simp only [erase, Ty.ADTType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_all_bind_subst_of xs tps ts hT.2
      fun a y t env hm hl => hE a y t env (by simp [mentionsIn, hm]) hl]
  | .RefinementType x u p, hT, _ => absurd hT (erase_ne_refinementType _ x u p)
  | .PiType _ _, hT, _ => by simp [erase] at hT
  | .SigmaType _ _, hT, _ => by simp [erase] at hT
theorem resolve_all_bind_subst_of (xs : List Id) (tps : List Ty) :
    ∀ ts : List Ty, erase_all ts = ts →
      (∀ a y t env, mentionsInL [a] ts = true → lookup_type (bind_types xs tps tys) a = some (.TypeBinding y t env) →
        erase (O.resolve tys t) = O.resolve tys t) →
      O.resolve_all (bind_types xs tps tys) ts =
        erase_all (subst_types (zip_params xs (O.resolve_all tys tps)) ts)
  | [], _, _ => by rw [hO.resolve_all]; rfl
  | t :: ts, hT, hE => by
    simp only [erase_all, List.cons.injEq] at hT
    rw [hO.resolve_all]
    simp only [subst_types, erase_all,
      resolve_bind_subst_of xs tps t hT.1 fun a y t' env hm hl => hE a y t' env (by simp [mentionsInL, hm]) hl,
      resolve_all_bind_subst_of xs tps ts hT.2 fun a y t' env hm hl => hE a y t' env (by simp [mentionsInL, hm]) hl]
end

mutual
/-- Type parameters bound to themselves resolve to themselves. -/
theorem resolve_bind_self (xs : List Id) : ∀ T : Ty,
    O.resolve (bind_types xs (xs.map .TypeParameter) []) T = T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
  | .TypeParameter a => by
    rw [hO.resolve]
    have h := lookup_bind_types_zip hO [] a xs (xs.map .TypeParameter)
    cases hl : lookup_type (bind_types xs (xs.map .TypeParameter) []) a with
    | none => simp only [hl]
    | some b =>
      obtain ⟨y, t, env⟩ := b
      rw [hl] at h
      obtain ⟨rfl, ht, -⟩ := h
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
      have hb : b = a := by
        clear ht
        induction xs with
        | nil => simp [bind_types, lookup_type] at hl
        | cons x xs ih =>
          simp only [List.map_cons, bind_types, lookup_type] at hl
          split at hl
          · next hax =>
            simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq, Ty.TypeParameter.injEq] at hl
            rw [hax]; exact hl.2.1.symm
          · exact ih hl
      subst hb
      simp only [hl]
      rw [hO.resolve]; rfl
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_bind_self xs ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_bind_self xs u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_bind_self xs u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_bind_self xs u, resolve_bind_self xs w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_bind_self xs ts, resolve_bind_self xs u]
  | .ADTType s ts => by rw [hO.resolve]; simp only [resolve_all_bind_self xs ts]
  | .RefinementType x u p => by rw [hO.resolve]; simp only [resolve_bind_self xs u]
  | .PiType ps u => by rw [hO.resolve]; simp only [resolve_params_bind_self xs ps, resolve_bind_self xs u]
  | .SigmaType ps u => by rw [hO.resolve]; simp only [resolve_params_bind_self xs ps, resolve_bind_self xs u]
theorem resolve_all_bind_self (xs : List Id) : ∀ ts : List Ty,
    O.resolve_all (bind_types xs (xs.map .TypeParameter) []) ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_bind_self xs t, resolve_all_bind_self xs ts]
theorem resolve_params_bind_self (xs : List Id) : ∀ ps : List Param,
    O.resolve_params (bind_types xs (xs.map .TypeParameter) []) ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by
    rw [hO.resolve_params]; simp only [resolve_bind_self xs t, resolve_params_bind_self xs ps]
end

end

/-! ## Types of `okTy` at instances -/


mutual
/-- A substitution of kinds keeps first-order kinds if it gives first-order kinds to type parameters. -/
theorem foKind_ksub {A : Id → Bool} {σ : KSub} (he : ∀ i, foKind A (σ.elem i) = true)
    (hσ : ∀ a, foKind A (σ.other a) = true) :
    ∀ k : Kind, foKind A k = true → foKind A (σ.kind k) = true
  | .elem i, _ => he i
  | .bag _, _ | .int, _ | .bool, _ | .prim _, _ | .param _, _ => by simp [KSub.kind, foKind]
  | .adt _, h => by simpa [KSub.kind, foKind] using h
  | .other a, _ => by simp only [KSub.kind]; exact hσ a
  | .fn _ _, h | .prop, h => by simp [foKind] at h
  | .tuple ks, h => by
    simp only [KSub.kind, foKind] at h ⊢; exact foKinds_ksub he hσ ks h
  | .set k, h => by simp only [KSub.kind, foKind] at h ⊢; exact foKind_ksub he hσ k h
  | .map k v, h => by
    simp only [KSub.kind, foKind, Bool.and_eq_true] at h ⊢
    exact ⟨foKind_ksub he hσ k h.1, foKind_ksub he hσ v h.2⟩
  | .app s ks, h => by
    simp only [KSub.kind, foKind, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, foKinds_ksub he hσ ks h.2⟩
theorem foKinds_ksub {A : Id → Bool} {σ : KSub} (he : ∀ i, foKind A (σ.elem i) = true) (hσ : ∀ a, foKind A (σ.other a) = true) :
    ∀ ks : List Kind, foKinds A ks = true → foKinds A (σ.kinds ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [KSub.kinds, foKinds, Bool.and_eq_true] at h ⊢
    exact ⟨foKind_ksub he hσ k h.1, foKinds_ksub he hσ ks h.2⟩
end

/-- **Instances of `okTy`**: a type of `okTy` where types of `okTy` stand for type parameters is of
`okTy`, where its bags whose elements mention them are of their own elements. -/
theorem okTy_subst (hel : elemsOk C.plain = true) {xs : List Id} {us : List Ty} {T : Ty}
    (hB : BagsAt C xs T) (hT : okTy C T = true) (hu : ∀ u ∈ us, okTy C u = true) :
    okTy C (erase (subst_type (zip_params xs us) T)) = true := by
  have hu' : ∀ u ∈ us, ((noBag C.names u = true ∧ foKind (foOf C.sig) (Encoded.kindOf (K0 C) u) = true) ∧
      bagsFo C u = true) ∧ (innerFo C = true ∨ noGen C u = true) := fun u h => by
    have := hu u h
    simp only [okTy, Bool.and_eq_true, Bool.or_eq_true] at this
    exact this
  have hbf := bagsFo_erase _ (bagsFo_subst (C := C) (σ := zip_params xs us) (fun x u h => by
    have := hu' u (ctx_type_zip_mem_of h)
    exact ⟨by rw [fkTy_eq]; exact this.1.1.2, this.1.2⟩) T
    (by simp only [okTy, Bool.and_eq_true] at hT; exact hT.1.2))
  simp only [okTy, Bool.and_eq_true, Bool.or_eq_true] at hT ⊢
  refine ⟨⟨⟨noBag_erase _ _ (noBag_subst (fun x u h => (hu' u (ctx_type_zip_mem_of h)).1.1.1) T hT.1.1.1), ?_⟩, hbf⟩, ?_⟩
  · rw [kindOf_erase, ← kindOf_K, kindOf_subst hel xs us T hB]
    refine foKind_ksub (fun _ => rfl) (fun a => ?_) _ (by rw [kindOf_K]; exact hT.1.1.2)
    simp only [instSub]
    cases h : ctx_type (zip_params xs us) a with
    | none => rfl
    | some u =>
      have := hu' u (ctx_type_zip_mem_of h)
      simp only [kindOf_K]; exact this.1.1.2
  · by_cases hin : innerFo C = true
    · exact .inl hin
    · refine .inr ?_
      rw [noGen_erase]
      exact noGen_subst (fun x u h => (hu' u (ctx_type_zip_mem_of h)).2.resolve_left hin) T (hT.2.resolve_left hin)

/-! ## What the check of functions with type parameters gives -/

theorem foKinds_append_kinds (A : Id → Bool) : ∀ a b : List Kind, foKinds A (a ++ b) = (foKinds A a && foKinds A b)
  | [], _ => by simp [foKinds]
  | k :: a, b => by simp only [List.cons_append, foKinds, foKinds_append_kinds A a b, Bool.and_assoc]

theorem foKinds_bags (A : Id → Bool) {β : Type} (f : β → Nat) : ∀ l : List β, foKinds A (l.map fun u => .bag (f u)) = true
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, foKinds, foKind, foKinds_bags A f l, Bool.and_self]

mutual
/-- First-order kinds of types don't depend on the elements of bags. -/
theorem foKind_kindOf_congr {K K' : EncCfg} (ht : K.tparam = K'.tparam) (hg : K.gen = K'.gen)
    {A : Id → Bool} (hn : ∀ s ts, foKinds A (K.inner s ts) = foKinds A (K'.inner s ts)) : ∀ t : Ty, foKind A (Encoded.kindOf K t) = foKind A (Encoded.kindOf K' t)
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType | .BagType _ => rfl
  | .TypeParameter _ => by simp only [Encoded.kindOf, ht]
  | .TupleType ts => by simp only [Encoded.kindOf, foKind, foKinds_kindOf_congr ht hg hn ts]
  | .SetType t => by simp only [Encoded.kindOf, foKind, foKind_kindOf_congr ht hg hn t]
  | .MapType k v => by simp only [Encoded.kindOf, foKind, foKind_kindOf_congr ht hg hn k, foKind_kindOf_congr ht hg hn v]
  | .FunctionType _ _ | .PiType _ _ => by simp only [Encoded.kindOf, foKind]
  | .ADTType s ts => by
    simp only [Encoded.kindOf, hg]
    split <;> simp only [foKind, foKinds_append_kinds, foKinds_kindOf_congr ht hg hn ts, hn]
  | .RefinementType _ t _ => by simp only [Encoded.kindOf, foKind_kindOf_congr ht hg hn t]
  | .SigmaType ps t => by
    simp only [Encoded.kindOf, foKind, foKinds_append_kinds, foKindsP_kindOf_congr ht hg hn ps, foKinds,
      foKind_kindOf_congr ht hg hn t]
theorem foKinds_kindOf_congr {K K' : EncCfg} (ht : K.tparam = K'.tparam) (hg : K.gen = K'.gen)
    {A : Id → Bool} (hn : ∀ s ts, foKinds A (K.inner s ts) = foKinds A (K'.inner s ts)) : ∀ ts : List Ty, foKinds A (kindsOf K ts) = foKinds A (kindsOf K' ts)
  | [] => rfl
  | t :: ts => by simp only [kindsOf, foKinds, foKind_kindOf_congr ht hg hn t, foKinds_kindOf_congr ht hg hn ts]
theorem foKindsP_kindOf_congr {K K' : EncCfg} (ht : K.tparam = K'.tparam) (hg : K.gen = K'.gen)
    {A : Id → Bool} (hn : ∀ s ts, foKinds A (K.inner s ts) = foKinds A (K'.inner s ts)) : ∀ ps : List Param, foKinds A (kindsOfP K ps) = foKinds A (kindsOfP K' ps)
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [kindsOfP, foKinds, foKind_kindOf_congr ht hg hn t, foKindsP_kindOf_congr ht hg hn ps]
end

theorem okTyC_eq (u : Ty) : okTyC C u = okTy C u := by
  simp only [okTyC, okTy, foKind_kindOf_congr (K := KC C) (K' := K0 C) rfl rfl
    fun s ts => (foKinds_bags _ _ _).trans (foKinds_bags _ _ _).symm]

/-- The elements of the coverage of a type are of that type. -/
theorem elemsAt_bagOf_index (hel : elemsOk C.plain = true) {u : Ty} {l : Nat} (h : indexOf C u = some l) :
    bagOf C u = l ∧ l < top C ∧ elemsAt C l = u := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hp
  have hpu := List.find?_some hp
  cases tyEq_eq (Bool.and_eq_true _ _ ▸ hpu).1
  obtain ⟨hlt, he⟩ := elems_plain hel p hm
  exact ⟨bagOf_index h, hlt, by rw [elemsAt_lt hlt, he]⟩

theorem elemsAt_passOf_index (hel : elemsOk C.plain = true) {u : Ty} {l : Nat} (h : indexNF C u = some l) :
    passOf C u = l ∧ l < top C ∧ elemsAt C l = u ∧ passedEl C l = true := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some hp
  have hpu := List.find?_some hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpu
  cases tyEq_eq hpu.1
  obtain ⟨hlt, he⟩ := elems_plain hel p hm
  refine ⟨by simp [passOf, h], hlt, by rw [elemsAt_lt hlt, he], ?_⟩
  simp only [passedEl, hlt, ↓reduceIte, hpu.2, Bool.not_false]

theorem elemsAt_indexTP (hel : elemsOk C.plain = true) {u : Ty} {l : Nat} (h : indexTP C u = some l) :
    l < top C ∧ elemsAt C l = u := by
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · exact (elemsAt_bagOf_index hel h).2
  · exact ⟨(elemsAt_passOf_index hel h).2.1, (elemsAt_passOf_index hel h).2.2.1⟩

/-- The elements of `elemsFit` are of erased types. -/
theorem elemsAt_erase_fit (hf : elemsFit C = true) (i : Nat) : erase (elemsAt C i) = elemsAt C i := by
  by_cases hi : i < top C
  · simp only [elemsFit, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hf
    rw [elemsAt_lt hi]; exact tyEq_eq (hf i hi).1.1
  · exact (elemsAt_ge hi).1

/-- The kinds of the elements of `elemsFit` are those of their types. -/
theorem elemKind_fit (hf : elemsFit C = true) {i : Nat} (hi : i < top C) :
    C.sig.sig.elemKind i = Encoded.kindOf (K_of C) (elemsAt C i) := by
  simp only [elemsFit, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hf
  have h := (hf i hi).1.2
  rw [elemsAt_lt hi]
  split at h
  · next k hk => rw [pkind_kind C _ k hk, kindEq_eq h]
  · cases h

mutual
theorem bagsIn_sound (hel : elemsOk C.plain = true) (xs : List Id) : ∀ t : Ty, bagsIn C xs t = true → BagsAt C xs t
  | .BagType t, h => fun hm => by
    simp only [bagsIn, hm, Bool.not_true, Bool.false_or, Option.isSome_iff_exists] at h
    obtain ⟨l, hl⟩ := h
    obtain ⟨e1, -, e2⟩ := elemsAt_bagOf_index hel hl
    rw [e1, e2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ | .TypeParameter _, _ => trivial
  | .TupleType ts, h => bagsInL_sound hel xs ts h
  | .ADTType s ts, h => by
    simp only [bagsIn, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨bagsInL_sound hel xs ts h.1, fun u hu hm => ?_⟩
    have h := h.2 u hu
    simp only [hm, Bool.not_true, Bool.false_or, Option.isSome_iff_exists] at h
    obtain ⟨l, hl⟩ := h
    obtain ⟨e1, -, e2⟩ := elemsAt_bagOf_index hel hl
    rw [e1, e2]
  | .SetType t, h | .RefinementType _ t _, h => bagsIn_sound hel xs t h
  | .MapType k v, h => by
    simp only [bagsIn, Bool.and_eq_true] at h; exact ⟨bagsIn_sound hel xs k h.1, bagsIn_sound hel xs v h.2⟩
  | .FunctionType ts t, h => by
    simp only [bagsIn, Bool.and_eq_true] at h; exact ⟨bagsInL_sound hel xs ts h.1, bagsIn_sound hel xs t h.2⟩
  | .PiType ps t, h | .SigmaType ps t, h => by
    simp only [bagsIn, Bool.and_eq_true] at h; exact ⟨bagsInP_sound hel xs ps h.1, bagsIn_sound hel xs t h.2⟩
theorem bagsInL_sound (hel : elemsOk C.plain = true) (xs : List Id) :
    ∀ ts : List Ty, bagsInL C xs ts = true → BagsAtL C xs ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [bagsInL, Bool.and_eq_true] at h; exact ⟨bagsIn_sound hel xs t h.1, bagsInL_sound hel xs ts h.2⟩
theorem bagsInP_sound (hel : elemsOk C.plain = true) (xs : List Id) :
    ∀ ps : List Param, bagsInP C xs ps = true → BagsAtP C xs ps
  | [], _ => trivial
  | .Param _ t :: ps, h => by
    simp only [bagsInP, Bool.and_eq_true] at h; exact ⟨bagsIn_sound hel xs t h.1, bagsInP_sound hel xs ps h.2⟩
end

/-- The elements of the type parameters are of these. -/
theorem indexTPs_elemsAt (hel : elemsOk C.plain = true) : ∀ {xs : List Id} {js : List Nat},
    (xs.mapM fun a => indexTP C (.TypeParameter a)) = some js →
      js.map (elemsAt C) = xs.map .TypeParameter ∧ ∀ j ∈ js, j < top C
  | [], js, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | x :: xs, js, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨j, hj, js', hjs, rfl⟩ := h
    obtain ⟨hlt, he⟩ := elemsAt_indexTP hel hj
    obtain ⟨ih1, ih2⟩ := indexTPs_elemsAt hel (xs := xs) hjs
    refine ⟨by simp only [List.map_cons, he, ih1], fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hlt
    · exact ih2 i hi

theorem tparamElems_elemsAt (hel : elemsOk C.plain = true) {f : Id} {xs : List Id} {js : List Nat}
    (h : tparamElems C f xs = some js) : js.map (elemsAt C) = xs.map .TypeParameter ∧ ∀ j ∈ js, j < top C := by
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some h
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      exact ⟨by rw [← tysEq_eq hc.2]; exact List.map_congr_left fun j hj => elemsAt_lt (hc.1.2 j hj), hc.1.2⟩
    · cases he
  · exact indexTPs_elemsAt hel h

theorem ctx_type_zip_none {xs : List Id} {a : Id} (h : xs.contains a = false) (us : List Ty) :
    ctx_type (zip_params xs us) a = none := by
  rw [ctx_type_zip, idx_none h]; rfl

mutual
/-- **Fixed kinds**: `instSub C xs us` keeps the kinds of `fixedK`. -/
theorem fixedK_kind (xs : List Id) (us : List Ty) : ∀ k : Kind, fixedK C xs k = true →
    (instSub C xs us).kind k = k
  | .elem i, h | .bag i, h => by
    simp only [fixedK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    simp only [KSub.kind_elem, KSub.kind_bag, instSub, instBag, elemsAt_lt h.1, h.2, Bool.false_eq_true,
      ↓reduceIte]
  | .other a, h => by
    simp only [fixedK, Bool.not_eq_true'] at h
    simp only [KSub.kind_other, instSub, ctx_type_zip_none h]
  | .tuple ks, h => by simp only [fixedK] at h; simp only [KSub.kind, fixedKs_kind xs us ks h]
  | .app s ks, h => by simp only [fixedK] at h; simp only [KSub.kind, fixedKs_kind xs us ks h]
  | .fn ks k, h => by
    simp only [fixedK, Bool.and_eq_true] at h
    simp only [KSub.kind, fixedKs_kind xs us ks h.1, fixedK_kind xs us k h.2]
  | .set k, h => by simp only [fixedK] at h; simp only [KSub.kind, fixedK_kind xs us k h]
  | .map k v, h => by
    simp only [fixedK, Bool.and_eq_true] at h
    simp only [KSub.kind, fixedK_kind xs us k h.1, fixedK_kind xs us v h.2]
  | .int, _ | .bool, _ | .prim _, _ | .adt _, _ | .param _, _ | .prop, _ => by simp only [KSub.kind]
theorem fixedKs_kind (xs : List Id) (us : List Ty) : ∀ ks : List Kind, fixedKs C xs ks = true →
    (instSub C xs us).kinds ks = ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [fixedKs, Bool.and_eq_true] at h
    simp only [KSub.kinds, fixedK_kind xs us k h.1, fixedKs_kind xs us ks h.2]
end

theorem instBagC_sound (hel : elemsOk C.plain = true) {xs : List Id} {vs : List Ty} {i l : Nat}
    (h : instBagC C xs vs i = some l) : instBag C xs vs i = l := by
  unfold instBagC at h
  split at h
  · next hi =>
    simp only [instBag, elemsAt_lt hi]
    split at h
    · next hm =>
      simp only [hm, ↓reduceIte]
      split at h
      · next hp => simp only [hp, ↓reduceIte]; exact (elemsAt_passOf_index hel h).1
      · next hp => simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact (elemsAt_bagOf_index hel h).1
    · next hm => simp only [hm, Bool.false_eq_true, ↓reduceIte]; cases h; rfl
  · cases h

mutual
/-- `instKindC` computes `instSub`. -/
theorem instKindC_sound (hel : elemsOk C.plain = true) (xs : List Id) (vs : List Ty) :
    ∀ k k' : Kind, instKindC C xs vs k = some k' → (instSub C xs vs).kind k = k'
  | .elem i, k', h => by
    simp only [instKindC, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only [KSub.kind_elem, instSub, instBagC_sound hel hl]
  | .bag i, k', h => by
    simp only [instKindC, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only [KSub.kind_bag, instSub, instBagC_sound hel hl]
  | .other a, k', h => by
    simp only [instKindC] at h
    simp only [KSub.kind_other, instSub]
    split at h
    · next u hu => exact pkind_kind C u k' h
    · next hu => cases h; rfl
  | .tuple ks, k', h => by
    simp only [instKindC, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only [KSub.kind, instKindsC_sound hel xs vs ks l hl]
  | .app s ks, k', h => by
    simp only [instKindC, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only [KSub.kind, instKindsC_sound hel xs vs ks l hl]
  | .fn ks k, k', h => by
    simp only [instKindC] at h
    split at h
    · next a b ha hb => cases h; simp only [KSub.kind, instKindsC_sound hel xs vs ks a ha, instKindC_sound hel xs vs k b hb]
    · cases h
  | .set k, k', h => by
    simp only [instKindC, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only [KSub.kind, instKindC_sound hel xs vs k l hl]
  | .map k v, k', h => by
    simp only [instKindC] at h
    split at h
    · next a b ha hb => cases h; simp only [KSub.kind, instKindC_sound hel xs vs k a ha, instKindC_sound hel xs vs v b hb]
    · cases h
  | .int, k', h | .bool, k', h | .prim _, k', h | .adt _, k', h | .param _, k', h | .prop, k', h => by
    simp only [instKindC, Option.some.injEq] at h; subst h; simp only [KSub.kind]
theorem instKindsC_sound (hel : elemsOk C.plain = true) (xs : List Id) (vs : List Ty) :
    ∀ ks ks' : List Kind, instKindsC C xs vs ks = some ks' → (instSub C xs vs).kinds ks = ks'
  | [], ks', h => by simp only [instKindsC, Option.some.injEq] at h; subst h; rfl
  | k :: ks, ks', h => by
    simp only [instKindsC] at h
    split at h
    · next a b ha hb => cases h; simp only [KSub.kinds, instKindC_sound hel xs vs k a ha, instKindsC_sound hel xs vs ks b hb]
    · cases h
end

theorem substKinds_bagKinds (C : Coverage) (ks : List Kind) : ∀ us : List Ty,
    substKinds ks (bagKinds C us) = bagKinds C us
  | [] => rfl
  | u :: us => by
    simp only [bagKinds, List.map_cons, substKinds, substKind] at *
    rw [← bagKinds, substKinds_bagKinds C ks us]

mutual
/-- Kinds of types have no type parameters of sorts. -/
theorem substKind_kindOf (C : Coverage) (ks : List Kind) : ∀ t : Ty, substKind ks (Encoded.kindOf (K_of C) t) = Encoded.kindOf (K_of C) t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType | .BagType _ | .TypeParameter _ => rfl
  | .TupleType ts => by simp only [Encoded.kindOf, substKind, substKinds_kindsOf C ks ts]
  | .SetType t => by simp only [Encoded.kindOf, substKind, substKind_kindOf C ks t]
  | .MapType k v => by simp only [Encoded.kindOf, substKind, substKind_kindOf C ks k, substKind_kindOf C ks v]
  | .FunctionType ts t => by simp only [Encoded.kindOf, substKind, substKinds_kindsOf C ks ts, substKind_kindOf C ks t]
  | .ADTType s ts => by
    rw [kindOf_adt]
    split
    · simp only [substKind, substKinds_append, substKinds_kindsOf C ks ts, substKinds_bagKinds]
    · rfl
  | .RefinementType _ t _ => by simp only [Encoded.kindOf, substKind_kindOf C ks t]
  | .PiType ps t => by simp only [Encoded.kindOf, substKind, substKinds_kindsOfP C ks ps, substKind_kindOf C ks t]
  | .SigmaType ps t => by
    simp only [Encoded.kindOf, substKind, substKinds_append, substKinds_kindsOfP C ks ps, substKinds,
      substKind_kindOf C ks t]
theorem substKinds_kindsOf (C : Coverage) (ks : List Kind) :
    ∀ ts : List Ty, substKinds ks (kindsOf (K_of C) ts) = kindsOf (K_of C) ts
  | [] => rfl
  | t :: ts => by simp only [kindsOf, substKinds, substKind_kindOf C ks t, substKinds_kindsOf C ks ts]
theorem substKinds_kindsOfP (C : Coverage) (ks : List Kind) :
    ∀ ps : List Param, substKinds ks (kindsOfP (K_of C) ps) = kindsOfP (K_of C) ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [kindsOfP, substKinds, substKind_kindOf C ks t, substKinds_kindsOfP C ks ps]
end

/-- `instSub` has no type parameters of sorts in its kinds. -/
theorem instSub_closed (xs : List Id) (us : List Ty) : (instSub C xs us).Closed := by
  refine ⟨fun ks i => rfl, fun ks a => ?_⟩
  simp only [instSub]
  split
  · exact substKind_kindOf C ks _
  · rfl

/-! ## Instances of instances -/

section Comp
variable (xs : List Id) (us : List Ty) {ys : List Id} {vs : List Ty}

/-- The substitution of kinds of types and that of their erasures are the same. -/
theorem instSub_erase (C : Coverage) (xs : List Id) (us : List Ty) :
    instSub C xs (erase_all us) = instSub C xs us := by
  have hb : instBag C xs (erase_all us) = instBag C xs us := by
    funext i; simp only [instBag, erase_subst_erase]
  simp only [instSub, hb]
  congr 1
  funext a
  rw [erase_all_eq_map_erase, ctx_type_zip_map]
  cases ctx_type (zip_params xs us) a <;> simp [kindOf_erase]

end Comp

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

mutual
/-- Types without type parameters resolve to themselves. -/
theorem resolve_noTP : ∀ t : Ty, freeTP t = false → O.resolve tys t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by rw [hO.resolve]
  | .TypeParameter _, h => by simp [freeTP] at h
  | .TupleType ts, h => by simp only [freeTP] at h; rw [hO.resolve]; simp only [resolve_all_noTP ts h]
  | .ADTType _ ts, h => by simp only [freeTP] at h; rw [hO.resolve]; simp only [resolve_all_noTP ts h]
  | .SetType t, h => by simp only [freeTP] at h; rw [hO.resolve]; simp only [resolve_noTP t h]
  | .BagType t, h => by simp only [freeTP] at h; rw [hO.resolve]; simp only [resolve_noTP t h]
  | .RefinementType _ t _, h => by simp only [freeTP] at h; rw [hO.resolve]; simp only [resolve_noTP t h]
  | .MapType k v, h => by
    simp only [freeTP, Bool.or_eq_false_iff] at h; rw [hO.resolve]
    simp only [resolve_noTP k h.1, resolve_noTP v h.2]
  | .FunctionType ts t, h => by
    simp only [freeTP, Bool.or_eq_false_iff] at h; rw [hO.resolve]
    simp only [resolve_all_noTP ts h.1, resolve_noTP t h.2]
  | .PiType ps t, h => by
    simp only [freeTP, Bool.or_eq_false_iff] at h; rw [hO.resolve]
    simp only [resolve_params_noTP ps h.1, resolve_noTP t h.2]
  | .SigmaType ps t, h => by
    simp only [freeTP, Bool.or_eq_false_iff] at h; rw [hO.resolve]
    simp only [resolve_params_noTP ps h.1, resolve_noTP t h.2]
theorem resolve_all_noTP : ∀ ts : List Ty, freeTPs ts = false → O.resolve_all tys ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [freeTPs, Bool.or_eq_false_iff] at h; rw [hO.resolve_all]
    simp only [resolve_noTP t h.1, resolve_all_noTP ts h.2]
theorem resolve_params_noTP : ∀ ps : List Param, freeTPP ps = false → O.resolve_params tys ps = ps
  | [], _ => by rw [hO.resolve_params]
  | .Param _ t :: ps, h => by
    simp only [freeTPP, Bool.or_eq_false_iff] at h; rw [hO.resolve_params]
    simp only [resolve_noTP t h.1, resolve_params_noTP ps h.2]
end

end


/-- A type parameter that the bindings of `bind_types xs` bind is one of `xs`. -/
theorem mem_of_lookup_bind {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) {a : Id} :
    ∀ (xs : List Id) (tps : List Ty) {b : TypeBinding}, lookup_type (bind_types xs tps tys) a = some b → a ∈ xs
  | [], _, _, h => by simp [bind_types, lookup_type] at h
  | _ :: _, [], _, h => by simp [bind_types, lookup_type] at h
  | x :: xs, _ :: ts, _, h => by
    by_cases hax : a = x
    · exact hax ▸ List.mem_cons_self
    · simp only [bind_types, lookup_type, hax, dite_false] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_bind hO tys xs ts h)

/-- A type parameter outside of `xs` resolves to itself in the bindings of `bind_types xs`. -/
theorem resolve_bind_notin {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) {a : Id} :
    ∀ (xs : List Id) (tps : List Ty), a ∉ xs → O.resolve (bind_types xs tps tys) (.TypeParameter a) = .TypeParameter a
  | [], _, _ => by rw [hO.resolve]; simp [bind_types, lookup_type]
  | _ :: _, [], _ => by rw [hO.resolve]; simp [bind_types, lookup_type]
  | x :: xs, _ :: ts, h => by
    have hax : a ≠ x := fun e => h (e ▸ List.mem_cons_self)
    have := resolve_bind_notin hO tys xs ts fun hm => h (List.mem_cons_of_mem _ hm)
    rw [hO.resolve] at this ⊢
    simp only [bind_types, lookup_type, hax, dite_false]
    exact this

mutual
/-- **Types that don't mention the type parameters `xs` resolve to themselves in the bindings of
`bind_types xs`**, whatever their other type parameters. -/
theorem resolve_bind_unmentioned {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) (xs : List Id)
    (tps : List Ty) : ∀ t : Ty, mentionsIn xs t = false → O.resolve (bind_types xs tps tys) t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by rw [hO.resolve]
  | .TypeParameter _, h => resolve_bind_notin hO tys xs tps (by simpa [mentionsIn] using h)
  | .TupleType ts, h => by
    simp only [mentionsIn] at h; rw [hO.resolve]; simp only [resolve_all_bind_unmentioned hO tys xs tps ts h]
  | .ADTType _ ts, h => by
    simp only [mentionsIn] at h; rw [hO.resolve]; simp only [resolve_all_bind_unmentioned hO tys xs tps ts h]
  | .SetType t, h => by
    simp only [mentionsIn] at h; rw [hO.resolve]; simp only [resolve_bind_unmentioned hO tys xs tps t h]
  | .BagType t, h => by
    simp only [mentionsIn] at h; rw [hO.resolve]; simp only [resolve_bind_unmentioned hO tys xs tps t h]
  | .RefinementType _ t _, h => by
    simp only [mentionsIn] at h; rw [hO.resolve]; simp only [resolve_bind_unmentioned hO tys xs tps t h]
  | .MapType k v, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h; rw [hO.resolve]
    simp only [resolve_bind_unmentioned hO tys xs tps k h.1, resolve_bind_unmentioned hO tys xs tps v h.2]
  | .FunctionType ts t, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h; rw [hO.resolve]
    simp only [resolve_all_bind_unmentioned hO tys xs tps ts h.1, resolve_bind_unmentioned hO tys xs tps t h.2]
  | .PiType ps t, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h; rw [hO.resolve]
    simp only [resolve_params_bind_unmentioned hO tys xs tps ps h.1, resolve_bind_unmentioned hO tys xs tps t h.2]
  | .SigmaType ps t, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h; rw [hO.resolve]
    simp only [resolve_params_bind_unmentioned hO tys xs tps ps h.1, resolve_bind_unmentioned hO tys xs tps t h.2]
theorem resolve_all_bind_unmentioned {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) (xs : List Id)
    (tps : List Ty) : ∀ ts : List Ty, mentionsInL xs ts = false → O.resolve_all (bind_types xs tps tys) ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [mentionsInL, Bool.or_eq_false_iff] at h; rw [hO.resolve_all]
    simp only [resolve_bind_unmentioned hO tys xs tps t h.1, resolve_all_bind_unmentioned hO tys xs tps ts h.2]
theorem resolve_params_bind_unmentioned {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) (xs : List Id)
    (tps : List Ty) : ∀ ps : List Param, mentionsInP xs ps = false → O.resolve_params (bind_types xs tps tys) ps = ps
  | [], _ => by rw [hO.resolve_params]
  | .Param _ t :: ps, h => by
    simp only [mentionsInP, Bool.or_eq_false_iff] at h; rw [hO.resolve_params]
    simp only [resolve_bind_unmentioned hO tys xs tps t h.1, resolve_params_bind_unmentioned hO tys xs tps ps h.2]
end

mutual
theorem mentionsIn_of_freeTP (xs : List Id) : ∀ t : Ty, freeTP t = false → mentionsIn xs t = false
  | .TypeParameter _, h => by simp [freeTP] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [freeTP] at h; simp only [mentionsIn, mentionsInL_of_freeTPs xs ts h]
  | .SetType t, h | .BagType t, h | .RefinementType _ t _, h => by
    simp only [freeTP] at h; simp only [mentionsIn, mentionsIn_of_freeTP xs t h]
  | .MapType k v, h => by
    simp only [freeTP, Bool.or_eq_false_iff] at h
    simp only [mentionsIn, mentionsIn_of_freeTP xs k h.1, mentionsIn_of_freeTP xs v h.2, Bool.or_self]
  | .FunctionType ts t, h => by
    simp only [freeTP, Bool.or_eq_false_iff] at h
    simp only [mentionsIn, mentionsInL_of_freeTPs xs ts h.1, mentionsIn_of_freeTP xs t h.2, Bool.or_self]
  | .PiType ps t, h | .SigmaType ps t, h => by
    simp only [freeTP, Bool.or_eq_false_iff] at h
    simp only [mentionsIn, mentionsInP_of_freeTPP xs ps h.1, mentionsIn_of_freeTP xs t h.2, Bool.or_self]
theorem mentionsInL_of_freeTPs (xs : List Id) : ∀ ts : List Ty, freeTPs ts = false → mentionsInL xs ts = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [freeTPs, Bool.or_eq_false_iff] at h
    simp only [mentionsInL, mentionsIn_of_freeTP xs t h.1, mentionsInL_of_freeTPs xs ts h.2, Bool.or_self]
theorem mentionsInP_of_freeTPP (xs : List Id) : ∀ ps : List Param, freeTPP ps = false → mentionsInP xs ps = false
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [freeTPP, Bool.or_eq_false_iff] at h
    simp only [mentionsInP, mentionsIn_of_freeTP xs t h.1, mentionsInP_of_freeTPP xs ps h.2, Bool.or_self]
end

theorem mem_erase_all_erase : ∀ (ts : List Ty), ∀ u ∈ erase_all ts, erase u = u
  | [], _, h => by cases h
  | t :: ts, u, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact erase_erase t
    · exact mem_erase_all_erase ts u h

theorem mem_erase_all_ex {u : Ty} : ∀ {ts : List Ty}, u ∈ erase_all ts → ∃ t ∈ ts, erase t = u
  | [], h => by cases h
  | t :: ts, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨t, List.mem_cons_self .., rfl⟩
    · obtain ⟨t', ht, e⟩ := mem_erase_all_ex h
      exact ⟨t', List.mem_cons_of_mem _ ht, e⟩

section Inst
variable (hel : elemsOk C.plain = true) (hf : elemsFit C = true) {xs : List Id} {us : List Ty}
  (hu : ∀ u ∈ us, okTy C u = true)
include hel hf hu

/-- The elements that an instance makes of elements of types of `okTy`, whose bags that mention the type
parameters are of the elements of their types, are of the types of the instance. -/
theorem elemsAt_instBag {i : Nat} (hB : BagsAt C xs (elemsAt C i)) (hok : okTy C (elemsAt C i) = true) :
    elemsAt C (instBag C xs us i) = erase (subst_type (zip_params xs us) (elemsAt C i)) := by
  unfold instBag
  split
  · have h := okTy_subst hel hB hok hu
    split
    · exact elemsAt_passOf hel _ (erase_erase _) (by simp only [okTy, Bool.and_eq_true] at h; exact h.1.1.1)
    · exact (elemsAt_bagOf hel _ (erase_erase _) h).1
  · next hm =>
    rw [Bool.not_eq_true] at hm
    rw [subst_unmentioned xs us _ hm, erase_erase, elemsAt_erase_fit hf]

omit hu in
/-- `elemsAt_instBag` where the types of the instance of the element are without the datatype of the
encoder. -/
theorem elemsAt_instBag_nb {i : Nat} (hW : noBag C.names (erase (subst_type (zip_params xs us) (elemsAt C i))) = true) :
    elemsAt C (instBag C xs us i) = erase (subst_type (zip_params xs us) (elemsAt C i)) := by
  unfold instBag
  split
  · split
    · exact elemsAt_passOf hel _ (erase_erase _) hW
    · exact (elemsAt_bagOf_nb hel _ (erase_erase _) hW).1
  · next hm =>
    rw [Bool.not_eq_true] at hm
    rw [subst_unmentioned xs us _ hm, erase_erase, elemsAt_erase_fit hf]

omit hu in
/-- `elemsAt_instBag` where the types of the instance of the element are of `okTy`. -/
theorem elemsAt_instBag' {i : Nat} (hW : okTy C (erase (subst_type (zip_params xs us) (elemsAt C i))) = true) :
    elemsAt C (instBag C xs us i) = erase (subst_type (zip_params xs us) (elemsAt C i)) :=
  elemsAt_instBag_nb hel hf (by simp only [okTy, Bool.and_eq_true] at hW; exact hW.1.1.1)

omit hf hu in
/-- The elements of an instance at the types of another instance. -/
theorem instBag_comp {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length)
    (hv : ∀ v ∈ vs, okTy C v = true) {i : Nat} (hg : genElem C ys i = true) :
    instBag C xs us (instBag C ys vs i) =
      instBag C ys (vs.map fun v => erase (subst_type (zip_params xs us) v)) i := by
  simp only [genElem, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨hi, hg⟩ := hg
  rw [← elemsAt_lt hi] at hg
  rcases hg with hg | ⟨⟨⟨hm, hok⟩, hb⟩, htp⟩
  · have hy := mentionsIn_of_freeTP ys _ hg
    have hx := mentionsIn_of_freeTP xs _ hg
    simp only [instBag, hy, hx, Bool.false_eq_true, ↓reduceIte]
  · rw [okTyC_eq] at hok
    have hB := bagsIn_sound hel ys _ hb
    have hW := okTy_subst (us := vs) hel hB hok hv
    have hWn : noBag C.names (erase (subst_type (zip_params ys vs) (elemsAt C i))) = true := by
      simp only [okTy, Bool.and_eq_true] at hW; exact hW.1.1.1
    have hc := subst_comp xs us hl _ htp
    -- the elements of the instances are those of bags, or those that are only passed around, as `i`
    have hG : ∀ G : Ty → Nat, G = (if passedEl C i then passOf C else bagOf C) →
        elemsAt C (G (erase (subst_type (zip_params ys vs) (elemsAt C i)))) =
          erase (subst_type (zip_params ys vs) (elemsAt C i)) ∧
        passedEl C (G (erase (subst_type (zip_params ys vs) (elemsAt C i)))) = passedEl C i := by
      intro G hG
      subst hG
      cases hp : passedEl C i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨(elemsAt_bagOf hel _ (erase_erase _) hW).1, passedEl_bagOf C _⟩
      · simp only [↓reduceIte]
        exact ⟨elemsAt_passOf hel _ (erase_erase _) hWn,
          passedEl_passOf C (fun p hp => (elems_plain hel p hp).1) _⟩
    obtain ⟨hW1, hp1⟩ := hG _ rfl
    have e1 : instBag C ys vs i =
        (if passedEl C i then passOf C else bagOf C) (erase (subst_type (zip_params ys vs) (elemsAt C i))) := by
      simp only [instBag, hm, ↓reduceIte]
    have e2 : instBag C ys (vs.map fun v => erase (subst_type (zip_params xs us) v)) i =
        (if passedEl C i then passOf C else bagOf C)
          (erase (subst_type (zip_params xs us) (subst_type (zip_params ys vs) (elemsAt C i)))) := by
      simp only [instBag, hm, ↓reduceIte, hc]
    rw [e1, e2]
    conv => lhs; unfold instBag
    rw [hW1, hp1]
    split
    · rw [Inox.QEquiv.subst_erase]
    · next hx =>
      rw [Bool.not_eq_true] at hx
      rw [← Inox.QEquiv.subst_erase (zip_params xs us) (subst_type (zip_params ys vs) (elemsAt C i)),
        subst_unmentioned xs us _ hx, erase_erase, erase_erase]

omit hf hu in
set_option linter.unusedSectionVars false in
mutual
/-- **Instances of instances**: the kinds of an instance at the types of another instance are what the
second makes of the kinds of the first, for the kinds of `genK`. -/
theorem instSub_comp {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length)
    (hv : ∀ v ∈ vs, BagsAt C xs v ∧ okTy C v = true) : ∀ k : Kind, genK C ys k = true →
    (instSub C xs us).kind ((instSub C ys vs).kind k) =
      (instSub C ys (vs.map fun v => erase (subst_type (zip_params xs us) v))).kind k
  | .elem i, h => by
    simp only [genK] at h
    simp only [KSub.kind_elem, instSub, instBag_comp hel hl (fun v hv' => (hv v hv').2) h]
  | .bag i, h => by
    simp only [genK] at h
    simp only [KSub.kind_bag, instSub, instBag_comp hel hl (fun v hv' => (hv v hv').2) h]
  | .other a, h => by
    simp only [genK] at h
    obtain ⟨v, hv'⟩ := ctx_type_zip_some_of hl h
    have hm : v ∈ vs := ctx_type_zip_mem_of hv'
    have e : (instSub C ys vs).other a = Encoded.kindOf (K_of C) v := by simp only [instSub, hv']
    have e' : (instSub C ys (vs.map fun v => erase (subst_type (zip_params xs us) v))).other a =
        Encoded.kindOf (K_of C) (erase (subst_type (zip_params xs us) v)) := by
      simp only [instSub, ctx_type_zip_map, hv', Option.map_some]
    rw [KSub.kind_other, KSub.kind_other, e, e', ← kindOf_subst hel xs us v (hv v hm).1, Encoded.kindOf_erase]
  | .tuple ks, h => by
    simp only [genK] at h
    simp only [KSub.kind, instSubs_comp hl hv ks h]
  | .app s ks, h => by
    simp only [genK] at h
    simp only [KSub.kind, instSubs_comp hl hv ks h]
  | .fn ks k, h => by
    simp only [genK, Bool.and_eq_true] at h
    simp only [KSub.kind, instSubs_comp hl hv ks h.1, instSub_comp hl hv k h.2]
  | .set k, h => by simp only [genK] at h; simp only [KSub.kind, instSub_comp hl hv k h]
  | .map k v, h => by
    simp only [genK, Bool.and_eq_true] at h
    simp only [KSub.kind, instSub_comp hl hv k h.1, instSub_comp hl hv v h.2]
  | .int, _ | .bool, _ | .prim _, _ | .adt _, _ | .param _, _ | .prop, _ => by simp only [KSub.kind]
theorem instSubs_comp {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length)
    (hv : ∀ v ∈ vs, BagsAt C xs v ∧ okTy C v = true) : ∀ ks : List Kind, genKs C ys ks = true →
    (instSub C xs us).kinds ((instSub C ys vs).kinds ks) =
      (instSub C ys (vs.map fun v => erase (subst_type (zip_params xs us) v))).kinds ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [genKs, Bool.and_eq_true] at h
    simp only [KSub.kinds, instSub_comp hl hv k h.1, instSubs_comp hl hv ks h.2]
end

end Inst

/-! ## What `polyOk` gives -/

section PolyOk
variable (h : polyOk C = true)
include h

theorem polyOk_fit : elemsFit C = true := by
  simp only [polyOk, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1

theorem polyOk_totalAt : ∀ e ∈ C.sig.totalAt, polyOf C e.1 = none ∨ polyTotal C e.1 = true := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.1.1.1.1.1.1.1.1.2

theorem polyOk_flat {f : Id} {is : List Nat} (hf : C.sig.sig.flat f is = true) :
    (C.sig.sig.funs f is).isSome ∨ (C.sig.sig.unint f is).isSome := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.2 (f, is) (by simpa [CSig.sig] using hf)

theorem polyOk_total {f : Id} {is : List Nat} (hf : C.sig.sig.total f is = true) :
    (C.sig.sig.funs f is).isSome ∨ (C.sig.sig.unint f is).isSome := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  exact h.1.1.1.1.1.1.1.2 (f, is) (by simpa [CSig.sig] using hf)

omit h in
theorem fixedAll_sound {k : Kind} (hk : fixedAll C k = true) {xs : List Id} (hx : xs ∈ gens C) :
    fixedK C xs k = true := List.all_eq_true.1 hk xs hx

theorem polyOk_plain {f : Id} {is : List Nat} {ks : List Kind} {k : Kind}
    (hf : C.sig.sig.funs f is = some (ks, k)) (hp : polyOf C f = none) :
    is = [] ∧ fixedAll C k = true ∧ ∀ k' ∈ ks, fixedAll C k' = true := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.1.1.1.1.2 _ (entryAt_mem hf)
  simp only [hp, Option.isSome_none, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff,
    List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem polyOk_unint {f : Id} {is : List Nat} {ks : List Kind} {k : Kind}
    (hf : C.sig.sig.unint f is = some (ks, k)) : polyOf C f = none := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.1.1.1.2 _ (entryAt_mem hf)
  simp only [Option.isNone_iff_eq_none] at this
  exact this.1

/-- The entries of uninterpreted functions without type parameters are at elements of the coverage
of types that don't mention the type parameters of functions, with fixed kinds. -/
theorem polyOk_unint_plain {f : Id} {is : List Nat} {ks : List Kind} {k : Kind}
    (hf : C.sig.sig.unint f is = some (ks, k)) (hu : unintTParams C f = none) :
    (∀ i ∈ is, i < top C ∧ ∀ xs ∈ gens C, mentionsIn xs (elemsAt C i) = false) ∧
      fixedAll C k = true ∧ ∀ k' ∈ ks, fixedAll C k' = true := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.1.1.1.2 _ (entryAt_mem hf)
  simp only [hu, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  refine ⟨fun i hi => ⟨(this.2.1.1 i hi).1, fun xs hx => ?_⟩, this.2.1.2, this.2.2⟩
  rw [elemsAt_lt (this.2.1.1 i hi).1]; exact (this.2.1.1 i hi).2 xs hx

theorem polyOk_unint_gen {f : Id} {is : List Nat} {ks : List Kind} {k : Kind}
    (hf : C.sig.sig.unint f is = some (ks, k)) {xs : List Id} (hu : unintTParams C f = some xs) :
    unintGenOk C f xs (f, is, ks, k) = true := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.1.1.1.2 _ (entryAt_mem hf)
  simp only [hu] at this
  exact this.2

theorem polyOk_ctors {c s : Id} {fs : List (Id × Kind)} (hc : C.sig.sig.ctors c = some (s, fs)) :
    ∀ p ∈ fs, fixedAll C p.2 = true := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.1.2 _ (lookup_mem hc)

theorem polyOk_pctors {c s : Id} {fs : List (Id × Kind)} (hc : C.sig.sig.pctors c = some (s, fs)) :
    ∀ p ∈ fs, fixedAll C p.2 = true := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.2 _ (lookup_mem hc)

theorem polyOk_paramKind : fixedAll C C.sig.paramKind = true := by
  simp only [polyOk, Bool.and_eq_true] at h; exact h.1.1.2

theorem polyOk_elems : elemsOk C.plain = true := by
  simp only [polyOk, Bool.and_eq_true] at h; exact h.2

theorem polyOk_defs : ∀ d ∈ C.defs, polyFnOk C d = true := by
  simp only [polyOk, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2


/-- The facts of an uninterpreted function with type parameters that `polyOk` gives: its entry at the
elements of its type parameters, and its other entries. -/
structure UnintGen (C : Coverage) (f : Id) (xs : List Id) (js : List Nat) (ks : List Kind) (k : Kind) : Prop where
  elems : tparamElems C f xs = some js
  unint : C.sig.sig.unint f js = some (ks, k)
  gk : genK C xs k = true
  gks : genKs C xs ks = true
  flat : C.sig.sig.flat f js = false
  noFun : ∀ is, C.sig.sig.funs f is = none
  others : ∀ is ks' k', C.sig.sig.unint f is = some (ks', k') → is.length = xs.length ∧ (∀ i ∈ is, i < top C) ∧
    (instSub C xs (is.map (elemsAt C))).kind k = k' ∧ (instSub C xs (is.map (elemsAt C))).kinds ks = ks' ∧
    C.sig.sig.total f is = C.sig.sig.total f js

omit h in
theorem unintTParams_mem {f : Id} {xs : List Id} (hu : unintTParams C f = some xs) :
    ∃ e ∈ C.sig.unint, e.1 = f := by
  obtain ⟨e, he, hs⟩ := List.exists_of_findSome?_eq_some hu
  refine ⟨e, he, ?_⟩
  split at hs
  · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
  · cases hs

theorem unintTParams_poly {f : Id} {xs : List Id} (hp : polyOf C f = some xs) : unintTParams C f = none := by
  cases hu : unintTParams C f with
  | none => rfl
  | some ys =>
    obtain ⟨e, hm, rfl⟩ := unintTParams_mem hu
    simp only [polyOk, Bool.and_eq_true, List.all_eq_true] at h
    have h1 := (h.1.1.1.1.1.2 _ hm).1
    rw [hp] at h1; cases h1

theorem polyOk_unintGen (hel : elemsOk C.plain = true) {f : Id} {xs : List Id}
    (hu : unintTParams C f = some xs) : ∃ js ks k, UnintGen C f xs js ks k := by
  obtain ⟨⟨f0, is0, ks0, k0⟩, hm, rfl⟩ := unintTParams_mem hu
  have hgo : ∀ {is ks' k'}, C.sig.sig.unint f0 is = some (ks', k') → unintGenOk C f0 xs (f0, is, ks', k') = true :=
    fun he => polyOk_unint_gen h he hu
  have h0 : C.sig.sig.unint f0 is0 = some (ks0, k0) ∨ ∃ x, C.sig.sig.unint f0 is0 = some x := by
    cases he : C.sig.sig.unint f0 is0 with
    | some x => exact .inr ⟨x, rfl⟩
    | none =>
      exfalso
      have : (entryAt C.sig.unint f0 is0).isSome = true := by
        unfold entryAt
        rw [Option.isSome_map]
        exact List.find?_isSome.2 ⟨_, hm, by simp⟩
      simp [CSig.sig] at he
      rw [he] at this; cases this
  obtain ⟨⟨ks1, k1⟩, he0⟩ : ∃ x, C.sig.sig.unint f0 is0 = some x := h0.elim (fun h => ⟨_, h⟩) id
  have hg := hgo he0
  unfold unintGenOk at hg
  split at hg
  · next js hjs =>
    split at hg
    · next ks k hjk =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne, ne_eq] at hg
      obtain ⟨⟨⟨⟨⟨⟨⟨hk, hks⟩, hfl⟩, hnf⟩, -⟩, -⟩, -⟩, -⟩ := hg
      refine ⟨js, ks, k, ⟨hjs, hjk, hk, hks, by simpa [CSig.sig] using hfl, fun is => ?_, ?_⟩⟩
      · cases he : C.sig.sig.funs f0 is with
        | none => rfl
        | some x => exact absurd rfl (hnf _ (entryAt_mem he))
      · intro is ks' k' he
        have hg' := hgo he
        simp only [unintGenOk, hjs, show entryAt C.sig.unint f0 js = some (ks, k) from hjk, Bool.and_eq_true,
          beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hg'
        obtain ⟨⟨⟨⟨-, hlen⟩, hlt⟩, hkk⟩, htot⟩ := hg'
        have hmap : is.map (elemsAt C) = is.map (elemTy C.elems) :=
          List.map_congr_left fun i hi => elemsAt_lt (hlt i hi)
        refine ⟨hlen, hlt, ?_⟩
        split at hkk
        · next l hl' =>
          have e := instKindsC_sound hel xs _ _ _ hl'
          rw [kindsEq_eq hkk] at e
          simp only [KSub.kinds, List.cons.injEq] at e
          rw [hmap]
          exact ⟨e.1, e.2, by simpa [CSig.sig] using htot⟩
        · cases hkk
    · cases hg
  · cases hg

end PolyOk

theorem polyOf_some {f : Id} {xs : List Id} (h : polyOf C f = some xs) :
    xs ≠ [] ∧ xs ∈ gens C ∧ ∃ ps body body', C.defs.lookup f = some (xs, ps, body, body') := by
  unfold polyOf at h
  split at h
  · next xs' r hl =>
    split at h
    · cases h
    · next hne =>
      cases h
      obtain ⟨ps, body, body'⟩ := r
      refine ⟨fun e => hne (by simp [e]), ?_, ps, body, body', hl⟩
      simp only [gens, List.mem_filterMap]
      exact ⟨_, lookup_mem hl, by simp [hne]⟩
  · cases h

/-- The facts of a function with type parameters that `polyOk` gives: its entry at the elements of its
type parameters, and its other entries. -/
structure PolyEntry (C : Coverage) (f : Id) (xs : List Id) (js : List Nat) (ks : List Kind) (k : Kind)
    (c : Scope) (ps : List Id) (body body' : Expr) : Prop where
  elems : tparamElems C f xs = some js
  defs : C.defs.lookup f = some (xs, ps, body, body')
  funs : C.sig.sig.funs f js = some (ks, k)
  scope : entryAt C.scopes f js = some c
  noQ : anyE isQ (fun _ => false) body = false
  noL : (C.sig.cmpArgs = [] ∨ anyE isLam (fun _ => false) body = false) ∨
    Encodes C.names (lamSig C xs (!polyPlain C f) c.types).sig (TeOf c.types) (C.sig.sig.total f js)
      (fun x => (ps.zip ks).lookup x) body body' k (C.sig.sig.flat f js) ∧
      ∀ ks ∈ C.sig.cmpArgs, argKindsOk C ks = true
  types : ∀ p ∈ c.types, p.1 < top C ∧ p.2 = elemsAt C p.1 ∧ erase p.2 = p.2 ∧ okTy C p.2 = true ∧
    BagsAt C xs p.2
  qe : ∀ p ∈ c.types, polyQElem C xs p = true
  gk : genK C xs k = true
  gks : genKs C xs ks = true
  others : ∀ is ks' k', C.sig.sig.funs f is = some (ks', k') → is.length = xs.length ∧ (∀ i ∈ is, i < top C) ∧
    C.sig.sig.total f is = C.sig.sig.total f js ∧
    (((instSub C xs (is.map (elemsAt C))).kind k = k' ∧ (instSub C xs (is.map (elemsAt C))).kinds ks = ks') ∨
      (polyPassed C f = true ∧ allLocal C = true ∧ (∀ i ∈ is, C.sig.sig.foElem i = true) ∧ fixedAll C k' = true ∧
        ∀ k'' ∈ ks', fixedAll C k'' = true))
  /-- Where the input compares functions, the types of the elements have the type arguments of their sorts. -/
  ptys : C.sig.cmpArgs = [] ∨ ∀ p ∈ c.types, paramTyOk C.sig p.2 = true
  /-- The types of the elements have the sorts of the type arguments of the signature (`keyOkC`). -/
  keys : ∀ p ∈ c.types, keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) p.2 = true

theorem polyOk_gen (hel : elemsOk C.plain = true) (h : polyOk C = true) {f : Id} {xs : List Id}
    (hf : polyOf C f = some xs) :
    (∀ is, C.sig.sig.funs f is = none) ∨
      ∃ js ks k c ps body body', PolyEntry C f xs js ks k c ps body body' := by
  obtain ⟨hne, -, ps, body, body', hl⟩ := polyOf_some hf
  have hd := polyOk_defs h _ (lookup_mem hl)
  simp only [polyFnOk, Bool.or_eq_true, List.isEmpty_iff, hne, false_or, List.all_eq_true, bne_iff_ne,
    ne_eq] at hd
  rcases hd with hd | hd
  · refine .inl fun is => ?_
    cases he : C.sig.sig.funs f is with
    | none => rfl
    | some x => exact absurd rfl (hd _ (entryAt_mem he))
  · refine .inr ?_
    cases hjs : tparamElems C f xs with
    | none => simp [hjs, hl] at hd
    | some js =>
      cases hfs : C.sig.sig.funs f js with
      | none => simp [hjs, hl, hfs] at hd
      | some e =>
        obtain ⟨ks, k⟩ := e
        cases hc : entryAt C.scopes f js with
        | none => simp [hjs, hl, hfs, hc] at hd
        | some c =>
          simp only [hjs, hl, hfs, hc, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
            List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hd
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq, hL⟩, ht⟩, hpl⟩, hk⟩, hks⟩, hpt⟩, hky⟩, ho⟩ := hd
          refine ⟨js, ks, k, c, ps, body, body', ⟨hjs, hl, hfs, hc, hq,
            hL.imp (by simpa using ·) fun h => ⟨encodesCheck_sound h.1, h.2⟩, fun p hp => ?_,
            hpl, hk, hks, ?_, hpt.imp (by simpa using ·) id,
            fun p hp => keyOkC_sound (hky p hp)⟩⟩
          · obtain ⟨⟨⟨⟨hlt, he1⟩, he2⟩, hok⟩, hb⟩ := ht p hp
            rw [okTyC_eq] at hok
            rw [← elemsAt_lt hlt] at he1
            exact ⟨hlt, tyEq_eq he1, tyEq_eq he2, hok, bagsIn_sound hel xs _ hb⟩
          · intro is ks' k' he
            have := ho _ (entryAt_mem he)
            simp only [not_true_eq_false, false_or] at this
            obtain ⟨⟨⟨hlen, hlt⟩, hkk⟩, htot⟩ := this
            have hmap : is.map (elemsAt C) = is.map (elemTy C.elems) :=
              List.map_congr_left fun i hi => elemsAt_lt (hlt i hi)
            refine ⟨by simpa using hlen, hlt, by simpa [CSig.sig] using htot, ?_⟩
            rcases hkk with hkk | ⟨⟨⟨⟨hpp, hal⟩, hfo⟩, hfk⟩, hfks⟩
            · split at hkk
              · next l hl' =>
                have e := instKindsC_sound hel xs _ _ _ hl'
                rw [kindsEq_eq hkk] at e
                simp only [KSub.kinds, List.cons.injEq] at e
                rw [hmap]
                exact .inl ⟨e.1, e.2⟩
              · cases hkk
            · exact .inr ⟨hpp, hal, hfo, hfk, hfks⟩

/-! ## The substitution of an instance fits `sigOf C` -/

mutual
/-- Where a type has no types of dependent functions, its type parameters are of `P` if those
whose types `argsAt` finds in its instances under `σ` are. -/
theorem paramsAll_args (σ : List Param) (P : Id → Bool) : ∀ T : Ty, paramsAll (fun _ => true) T = true →
    (∀ a, (a, erase (subst_type σ (.TypeParameter a))) ∈ argsAt T (erase (subst_type σ T)) → P a = true) →
    paramsAll P T = true
  | .TypeParameter a, _, h => by simp only [paramsAll]; exact h a (by simp [argsAt])
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .PropType, _, _ => rfl
  | .PiType _ _, h0, _ | .SigmaType _ _, h0, _ => by simp [paramsAll] at h0
  | .TupleType ts, h0, h => by
    simp only [paramsAll] at h0 ⊢
    exact paramsAllL_args σ P ts h0 fun a ha => h a (by simpa only [subst_type, erase, argsAt] using ha)
  | .ADTType s ts, h0, h => by
    simp only [paramsAll] at h0 ⊢
    exact paramsAllL_args σ P ts h0 fun a ha => h a (by simpa only [subst_type, erase, argsAt] using ha)
  | .SetType t, h0, h => by
    simp only [paramsAll] at h0 ⊢
    exact paramsAll_args σ P t h0 fun a ha => h a (by simpa only [subst_type, erase, argsAt] using ha)
  | .BagType t, h0, h => by
    simp only [paramsAll] at h0 ⊢
    exact paramsAll_args σ P t h0 fun a ha => h a (by simpa only [subst_type, erase, argsAt] using ha)
  | .RefinementType x t q, h0, h => by
    simp only [paramsAll] at h0 ⊢
    exact paramsAll_args σ P t h0 fun a ha => h a (by simpa only [subst_type, argsAt] using ha)
  | .MapType t t', h0, h => by
    simp only [paramsAll, Bool.and_eq_true] at h0 ⊢
    exact ⟨paramsAll_args σ P t h0.1 fun a ha => h a (by simp only [subst_type, erase, argsAt]; exact List.mem_append.2 (.inl ha)),
      paramsAll_args σ P t' h0.2 fun a ha => h a (by simp only [subst_type, erase, argsAt]; exact List.mem_append.2 (.inr ha))⟩
  | .FunctionType ts t, h0, h => by
    simp only [paramsAll, Bool.and_eq_true] at h0 ⊢
    exact ⟨paramsAllL_args σ P ts h0.1 fun a ha => h a (by simp only [subst_type, erase, argsAt]; exact List.mem_append.2 (.inl ha)),
      paramsAll_args σ P t h0.2 fun a ha => h a (by simp only [subst_type, erase, argsAt]; exact List.mem_append.2 (.inr ha))⟩
/-- `paramsAll_args` of each type. -/
theorem paramsAllL_args (σ : List Param) (P : Id → Bool) : ∀ ts : List Ty, paramsAllL (fun _ => true) ts = true →
    (∀ a, (a, erase (subst_type σ (.TypeParameter a))) ∈ argsAtL ts (erase_all (subst_types σ ts)) →
      P a = true) →
    paramsAllL P ts = true
  | [], _, _ => rfl
  | t :: ts, h0, h => by
    simp only [paramsAllL, Bool.and_eq_true] at h0 ⊢
    exact ⟨paramsAll_args σ P t h0.1 fun a ha => h a (by simp only [subst_types, erase_all, argsAtL]; exact List.mem_append.2 (.inl ha)),
      paramsAllL_args σ P ts h0.2 fun a ha => h a (by simp only [subst_types, erase_all, argsAtL]; exact List.mem_append.2 (.inr ha))⟩
end

/-- An erased type without types of dependent functions whose instance is a type parameter is one. -/
theorem tp_of_erase_subst (σ : List Param) {b : Id} : ∀ T : Ty, erase T = T → paramsAll (fun _ => true) T = true →
    erase (subst_type σ T) = .TypeParameter b → ∃ x, T = .TypeParameter x
  | .TypeParameter x, _, _, _ => ⟨x, rfl⟩
  | .RefinementType x t q, hE, _, _ => absurd hE (erase_ne_refinementType _ x t q)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .PropType, _, _, h | .TupleType _, _, _, h | .ADTType _ _, _, _, h
  | .SetType _, _, _, h | .BagType _, _, _, h | .MapType _ _, _, _, h | .FunctionType _ _, _, _, h => by
    simp [subst_type, erase] at h
  | .PiType _ _, _, h0, _ | .SigmaType _ _, _, h0, _ => by simp [paramsAll] at h0

/-- The first argument that `xs` zips with `a`. -/
theorem zip_lookup_ctx {g : Nat → Bool} {h : Nat → Ty} {a : Id} {b : Bool} :
    ∀ (xs : List Id) (is : List Nat), (xs.zip (is.map g)).lookup a = some b →
      a ∈ xs ∧ ∃ i ∈ is, b = g i ∧ ctx_type (zip_params xs (is.map h)) a = some (h i)
  | [], _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl
  | x :: xs, i :: is, hl => by
    by_cases hax : a = x
    · subst hax
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at hl
      exact ⟨.head _, i, .head _, hl.symm, by simp [zip_params, ctx_type]⟩
    · have hb : (a == x) = false := by simp [hax]
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, hb] at hl
      obtain ⟨hm, i', hi', e, hc⟩ := zip_lookup_ctx (h := h) xs is hl
      exact ⟨.tail _ hm, i', .tail _ hi', e, by simp [zip_params, ctx_type, hax, hc]⟩

/-- Quantifiers range over the elements of the bags of an erased type of `okTy` as `qArg` says. -/
theorem quantOf_bagOf_nb (hel : elemsOk C.plain = true) {v : Ty} (he : erase v = v) (hok : noBag C.names v = true) :
    quantOf C (bagOf C v) = qArg C v := by
  cases hi : indexOf C v with
  | some l =>
    obtain ⟨hb, hlt, -⟩ := elemsAt_bagOf_index hel hi
    simp only [qArg, hi, hb, quantOf, hlt, ↓reduceIte]
  | none =>
    have hge : ¬ bagOf C v < top C := by simp [bagOf, hi]
    simp only [quantOf, hge, ↓reduceIte, qArg, hi, (elemsAt_bagOf_nb hel v he hok).1, bagOf_code hi, he, tyEq,
      tyBeq_refl, Bool.and_true, isPass_bagOf hi, Bool.not_false, Bool.true_and]

theorem quantOf_bagOf (hel : elemsOk C.plain = true) {v : Ty} (he : erase v = v) (hok : okTy C v = true) :
    quantOf C (bagOf C v) = qArg C v :=
  quantOf_bagOf_nb hel he (by simp only [okTy, Bool.and_eq_true] at hok; exact hok.1.1.1)

/-- Where quantifiers range over the elements of the bags of an erased type, `qArg` holds of it. -/
theorem qArg_of_quantOf (hel : elemsOk C.plain = true) {v : Ty} (he : erase v = v)
    (h : quantOf C (bagOf C v) = true) : qArg C v = true := by
  cases hi : indexOf C v with
  | some l =>
    obtain ⟨hb, hlt, -⟩ := elemsAt_bagOf_index hel hi
    simpa only [qArg, hi, quantOf, hb, hlt, ↓reduceIte] using h
  | none =>
    have hge : ¬ bagOf C v < top C := by simp [bagOf, hi]
    simp only [quantOf, hge, ↓reduceIte, bagOf_code hi, he, tyEq, tyBeq_refl, Bool.and_true, isPass_bagOf hi,
      Bool.not_false, Bool.true_and] at h
    rcases elemsAt_bagOf_or hel v he with e | e <;> rw [e] at h
    · simp only [qArg, hi]; exact h
    · simp [isTParam] at h

/-- **Quantifiers at instances**: a function with type parameters of `polyOk` has `polyQOk` at elements
over which quantifiers range as over the elements of their types (`qArg`). -/
theorem polyQOk_canon (hel : elemsOk C.plain = true) (hfit : elemsFit C = true) {f : Id} {xs : List Id}
    {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope} {ps : List Id} {body body' : Expr}
    (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs) {is : List Nat}
    (hcan : ∀ i ∈ is, quantOf C i = qArg C (elemsAt C i)) : polyQOk C f is = true := by
  simp only [polyQOk, hf, hP.elems, hP.scope]
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨-, hT, hE, -, -⟩ := hP.types p hp
  have hq := hP.qe p hp
  cases hm : mentionsIn xs p.2
  · simp
  simp only [polyQElem, hm, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hq
  obtain ⟨hpa, hqj⟩ := hq
  cases hqi : quantOf C (instBag C xs (is.map (elemsAt C)) p.1)
  · simp
  cases hpe : passedEl C p.1
  swap
  · have hib : instBag C xs (is.map (elemsAt C)) p.1 =
        passOf C (erase (subst_type (zip_params xs (is.map (elemsAt C))) p.2)) := by
      simp only [instBag, ← hT, hm, ↓reduceIte, hpe]
    rw [hib, quantOf_passOf hel hfit] at hqi; cases hqi
  have hib : instBag C xs (is.map (elemsAt C)) p.1 =
      bagOf C (erase (subst_type (zip_params xs (is.map (elemsAt C))) p.2)) := by
    simp only [instBag, ← hT, hm, ↓reduceIte, hpe, Bool.false_eq_true]
  rw [hib] at hqi
  have hqa := qArg_of_quantOf hel (erase_erase _) hqi
  simp only [Bool.not_true, Bool.false_or]
  refine paramsAll_args (zip_params xs (is.map (elemsAt C))) _ p.2 hpa fun a ha => ?_
  cases hl : (xs.zip (is.map (quantOf C))).lookup a with
  | none => rfl
  | some b =>
    obtain ⟨hax, i, hi, rfl, hc⟩ := zip_lookup_ctx (h := elemsAt C) xs is hl
    have hsa : erase (subst_type (zip_params xs (is.map (elemsAt C))) (.TypeParameter a)) = elemsAt C i := by
      simp only [subst_type, hc, elemsAt_erase_fit hfit]
    rw [hsa] at ha
    have hqt : quantOf C i = true := by
      rw [hcan i hi]
      cases hix : indexOf C (erase (subst_type (zip_params xs (is.map (elemsAt C))) p.2)) with
      | some l =>
        obtain ⟨-, hlt, hel'⟩ := elemsAt_bagOf_index hel hix
        rw [elemsAt_lt hlt] at hel'
        have hql : C.sig.sig.quant l = true := by simpa only [qArg, hix] using hqa
        have h1 := hqj l hlt
        simp only [hql, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
        have h2 := h1 (a, elemsAt C i) (by rw [hel']; exact ha)
        simpa [hax] using h2
      | none =>
        have htp : isTParam C (erase (subst_type (zip_params xs (is.map (elemsAt C))) p.2)) = true := by
          simpa only [qArg, hix] using hqa
        obtain ⟨b', hb'⟩ : ∃ b', erase (subst_type (zip_params xs (is.map (elemsAt C))) p.2) = .TypeParameter b' := by
          revert htp
          cases erase (subst_type (zip_params xs (is.map (elemsAt C))) p.2) <;> simp [isTParam]
        obtain ⟨x, hx⟩ := tp_of_erase_subst _ p.2 hE hpa hb'
        have hT2 : elemsAt C i = erase (subst_type (zip_params xs (is.map (elemsAt C))) p.2) := by
          rw [hx] at ha ⊢
          simp only [argsAt, List.mem_singleton, Prod.mk.injEq] at ha
          exact ha.2
        rw [hT2]; exact hqa
    simp [hqt]

/-- A function whose body only passes around the values of the types that mention its type parameters has
`polyQOk` at any elements: no quantifier ranges over the elements that its instances make of those. -/
theorem polyQOk_local (hel : elemsOk C.plain = true) (hfit : elemsFit C = true) {f : Id} {xs : List Id}
    {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope} {ps : List Id} {body body' : Expr}
    (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs) (hl : localPassed C f = true)
    (is : List Nat) : polyQOk C f is = true := by
  simp only [localPassed, hf, hP.elems, hP.scope, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hl
  simp only [polyQOk, hf, hP.elems, hP.scope]
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨hlt, hT, -, -, -⟩ := hP.types p hp
  rcases hl p hp with hm | hn
  · simp [hm]
  · have hpe : passedEl C p.1 = true := by simp only [passedEl, hlt, ↓reduceIte, hn, Bool.not_false]
    cases hm : mentionsIn xs p.2
    · simp
    · have hib : instBag C xs (is.map (elemsAt C)) p.1 =
          passOf C (erase (subst_type (zip_params xs (is.map (elemsAt C))) p.2)) := by
        simp only [instBag, ← hT, hm, ↓reduceIte, hpe]
      simp [hib, quantOf_passOf hel hfit]

/-- The entries of `polyFuns` are where `polyQOk` holds. -/
theorem polyQOk_of_polyFuns {f : Id} {is : List Nat} {x : List Kind × Kind} (h : polyFuns C f is = some x) :
    polyQOk C f is = true := by
  unfold polyFuns at h
  split at h
  · next hc => simp only [Bool.and_eq_true] at hc; exact hc.1.2
  · cases h

/-- The entries of `sigOf` are of the coverage, or where `polyQOk` holds. -/
theorem polyQOk_of_sigOf_funs {f : Id} {is : List Nat} {x : List Kind × Kind} (h : (sigOf C).funs f is = some x) :
    (C.sig.sig.funs f is).isSome ∨ polyQOk C f is = true := by
  change (C.sig.sig.funs f is).or (polyFuns C f is) = some x at h
  cases hc : C.sig.sig.funs f is with
  | some _ => exact .inl rfl
  | none => rw [hc, Option.none_or] at h; exact .inr (polyQOk_of_polyFuns h)

/-- A type parameter of a list without repeated ones has, among those of `l`, the value at its position. -/
theorem exists_lookup_zip_of_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {ys : List Id} {l : List α}, ys.Nodup → l.length = ys.length → x ∈ l → ∃ a ∈ ys, (ys.zip l).lookup a = some x
  | [], [], _, _, h => by cases h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | y :: ys, b :: l, hnd, hl, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨y, List.mem_cons_self .., by simp⟩
    · obtain ⟨a, ha, he⟩ := exists_lookup_zip_of_mem (List.nodup_cons.1 hnd).2 (by simpa using hl) hm
      have hay : a ≠ y := fun h => (List.nodup_cons.1 hnd).1 (h ▸ ha)
      have hb : (a == y) = false := by simpa using hay
      refine ⟨a, List.mem_cons_of_mem _ ha, ?_⟩
      simp only [List.zip_cons_cons, List.lookup, hb, he]

theorem ctx_type_zip_lookup' : ∀ (xs : List Id) (us : List Ty) (a : Id),
    ctx_type (zip_params xs us) a = (xs.zip us).lookup a
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, u :: us, a => by
    simp only [zip_params, ctx_type, List.zip_cons_cons, List.lookup]
    by_cases h : a = x
    · subst h; simp
    · have : (a == x) = false := by simpa using h
      simp only [h, ↓reduceDIte, this, ctx_type_zip_lookup' xs us a]

theorem lookup_zip_map_eq {α β : Type} (f : α → β) {a : Id} :
    ∀ (ys : List Id) (l : List α), (ys.zip (l.map f)).lookup a = ((ys.zip l).lookup a).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: ys, b :: l => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup]
    cases a == y
    · exact lookup_zip_map_eq f ys l
    · rfl

/-- **A function that compares the values of each of its type parameters (`comparesTPs`) has no entry of `polyFuns` at
elements of which one is only passed around**, of a type parameter of its own (`tparamElem`): the body has a
first-order element of the type parameter, which quantifiers range over at the instance, while they don't range over
the argument. -/
theorem polyQOk_false_of_compared (hel : elemsOk C.plain = true) (hfit : elemsFit C = true) {f : Id} {xs : List Id}
    {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope} {ps : List Id} {body body' : Expr}
    (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs) (hc : comparesTPs C f = true)
    {is : List Nat} (hlen : is.length = xs.length) {l : Nat} (hl : l ∈ is) (hlt : l < top C)
    (hn : C.sig.sig.foElem l = false) (ht : tparamElem C l = true) : polyQOk C f is = false := by
  have hq : C.sig.sig.quant l = false := (localPassed_of_nonFo hfit hlt hn).1
  simp only [comparesTPs, hf, hP.elems, hP.scope, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at hc
  obtain ⟨hnd, hc⟩ := hc
  obtain ⟨a, ha, hla⟩ := exists_lookup_zip_of_mem hnd hlen hl
  obtain ⟨p, hp, hpt, hpf⟩ := hc a ha
  have hpT : p.2 = .TypeParameter a := tyEq_eq hpt
  obtain ⟨hplt, hpe, -, -, -⟩ := hP.types p hp
  unfold tparamElem at ht
  split at ht
  · next b hb =>
    have hlb : elemsAt C l = .TypeParameter b := by rw [elemsAt_lt hlt, hb]
    have hm : mentionsIn xs p.2 = true := by rw [hpT]; simp [mentionsIn, ha]
    have hpp : passedEl C p.1 = false := by simp [passedEl, hplt, hpf]
    have hsub : subst_type (zip_params xs (is.map (elemsAt C))) p.2 = .TypeParameter b := by
      rw [hpT]
      simp only [subst_type, ctx_type_zip_lookup', lookup_zip_map_eq, hla, Option.map_some, hlb]
    have hib : instBag C xs (is.map (elemsAt C)) p.1 = bagOf C (.TypeParameter b) := by
      simp only [instBag, ← hpe, hm, ↓reduceIte, hpp, Bool.false_eq_true, hsub]
      rfl
    have hqb : quantOf C (bagOf C (.TypeParameter b)) = true := by
      rw [quantOf_bagOf_nb hel rfl (by simp [noBag])]
      exact ht
    have hpa : paramsAll (fun a => (xs.zip (is.map (quantOf C))).lookup a != some false) p.2 = false := by
      rw [hpT]
      simp [paramsAll, lookup_zip_map_eq, hla, quantOf, hlt, hq]
    simp only [polyQOk, hf, hP.elems, hP.scope, List.all_eq_false]
    exact ⟨p, hp, by simp [hib, hqb, hm, hpa]⟩
  · cases ht

theorem polyEntry_eq {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope}
    {ps : List Id} {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs)
    (us : List Ty) : polyEntry C f us = if us.length = xs.length then
      some (ks.map (instSub C xs us).kind, (instSub C xs us).kind k) else none := by
  simp only [polyEntry, hf, hP.elems, hP.funs, Option.map_some]

/-- An entry at type arguments of `atOk` is that of `polyAt`. -/
theorem atOk_sound (hpo : polyOk C = true) {f : Id} {tps : List Ty} {ks : List Kind} {k : Kind}
    (h : atOk C (f, tps, ks, k) = true) : C.sig.sig.funs f [] = none ∧ polyAt C f tps = some (ks, k) ∧
      fixedAll C k = true ∧ ∀ k' ∈ ks, fixedAll C k' = true := by
  have hel := polyOk_elems hpo
  unfold atOk at h
  dsimp only at h
  split at h <;> [skip; cases h]
  rename_i xs hf
  split at h <;> [skip; cases h]
  rename_i js hjs
  split at h <;> [skip; cases h]
  rename_i ks0 k0 hfs
  rcases polyOk_gen hel hpo hf with hn | ⟨js', ks1, k1, c, ps, body, body', hP⟩
  · rw [hn] at hfs; cases hfs
  · cases hjs.symm.trans hP.elems
    cases hfs.symm.trans hP.funs
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hlen, hpl, hat⟩, hi⟩, hk⟩, hks⟩ := h
    split at hi <;> [skip; cases hi]
    rename_i l hl
    have e := instKindsC_sound hel xs _ _ _ hl
    rw [kindsEq_eq hi] at e
    simp only [KSub.kinds, List.cons.injEq] at e
    rw [KSub.kinds_eq] at e
    refine ⟨?_, ?_, hk, hks⟩
    · cases h0 : C.sig.sig.funs f [] with
      | none => rfl
      | some x =>
        obtain ⟨hl0, -⟩ := hP.others [] x.1 x.2 h0
        exact absurd (List.length_eq_zero_iff.1 hl0.symm) (polyOf_some hf).1
    · have hc : (polyPlain C f || (!freeTPs tps && okArgs C (erase_all tps) && tysEq (erase_all tps) tps) ||
          polyPassed C f && !freeTPs tps && tysEq (erase_all tps) tps && tps.all (noBag C.names)) = true := by
        have ho : (erase_all tps).all (okTyC C) = okArgs C (erase_all tps) := by
          simp only [okArgs, funext (okTyC_eq (C := C))]
        rw [ho] at hpl
        revert hpl
        cases polyPlain C f <;> cases freeTPs tps <;> cases tysEq (erase_all tps) tps <;>
          cases okArgs C (erase_all tps) <;> cases polyPassed C f <;> cases tps.all (noBag C.names) <;> decide
      rw [polyAt, hpo, Bool.true_and, ite_eq_left (Bool.and_eq_true_iff.2 ⟨hc, hat⟩), polyEntry_eq hP hf,
        ite_eq_left (by rw [length_erase_all]; exact hlen),
        e.1, e.2]

theorem atsOk_sound (h : atsOk C = true) : AtsOk C := fun f tps ks k hm => by
  simp only [atsOk, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨hpo, h⟩
  · rw [h] at hm; cases hm
  · exact atOk_sound hpo (h _ hm)

theorem polyEntry_none {f : Id} (hf : polyOf C f = none) (us : List Ty) : polyEntry C f us = none := by
  simp only [polyEntry, hf]

theorem polyEntry_none' {f : Id} {xs : List Id} (hf : polyOf C f = some xs)
    (hn : ∀ is, C.sig.sig.funs f is = none) (us : List Ty) : polyEntry C f us = none := by
  simp only [polyEntry, hf]
  split
  · split
    · next js _ _ => rw [hn js]; rfl
    · rfl
  · rfl

theorem polyEntry_length {f : Id} {us : List Ty} {x : List Kind × Kind} (h : polyEntry C f us = some x) :
    ∃ xs, polyOf C f = some xs ∧ us.length = xs.length := by
  unfold polyEntry at h
  split at h
  · next xs hf =>
    split at h
    · split at h
      · next hl => exact ⟨xs, hf, hl⟩
      · cases h
    · cases h
  · cases h

theorem sigOf_funs (f : Id) (is : List Nat) : (sigOf C).funs f is = (C.sig.sig.funs f is).or (polyFuns C f is) := rfl

theorem sigOf_total (f : Id) (is : List Nat) :
    (sigOf C).total f is = (C.sig.sig.total f is || ((polyFuns C f is).isSome && polyTotal C f) ||
      ((polyUnint C f is).isSome && unintTotal C f)) := rfl

theorem sigOf_unint (f : Id) (is : List Nat) :
    (sigOf C).unint f is = (C.sig.sig.unint f is).or (polyUnint C f is) := rfl

/-- An uninterpreted function has no entry of `polyUnint` where the coverage has a function. -/
theorem polyUnint_of_funs {f : Id} {is : List Nat} {x : List Kind × Kind} (h : C.sig.sig.funs f is = some x) :
    polyUnint C f is = none := by
  simp [polyUnint, h]

theorem polyTotal_eq {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope}
    {ps : List Id} {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs) :
    polyTotal C f = C.sig.sig.total f js := by
  simp only [polyTotal, hf, hP.elems]

section
variable {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope}
  {ps : List Id} {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs)
include hP hf

/-- The entries of `sigOf C` of a function with type parameters are what `instSub` makes of its entry
at the elements of its type parameters. -/
theorem sigOf_funs_gen {is : List Nat} {ks' : List Kind} {k' : Kind} (h : (sigOf C).funs f is = some (ks', k')) :
    is.length = xs.length ∧ ((k' = (instSub C xs (is.map (elemsAt C))).kind k ∧
      ks' = ks.map (instSub C xs (is.map (elemsAt C))).kind) ∨
      (C.sig.sig.funs f is = some (ks', k') ∧ polyPassed C f = true ∧ allLocal C = true ∧
        (∀ i ∈ is, C.sig.sig.foElem i = true) ∧ fixedAll C k' = true ∧ ∀ k'' ∈ ks', fixedAll C k'' = true)) := by
  rw [sigOf_funs] at h
  cases hc : C.sig.sig.funs f is with
  | some x =>
    rw [hc] at h
    cases h
    obtain ⟨hl, -, -, he⟩ := hP.others is ks' k' hc
    refine ⟨hl, he.imp (fun ⟨e1, e2⟩ => ⟨e1.symm, by rw [← e2, KSub.kinds_eq]⟩) fun h => ⟨rfl, h⟩⟩
  | none =>
    rw [hc, Option.none_or] at h
    unfold polyFuns at h
    split at h
    · rw [polyEntry_eq hP hf] at h
      split at h
      · next hl =>
        cases h
        exact ⟨by simpa using hl, .inl ⟨rfl, rfl⟩⟩
      · cases h
    · cases h

theorem sigOf_funs_gen_of (hpo : polyOk C = true) {is : List Nat} (hl : is.length = xs.length)
    (hok : (okArgs C (is.map (elemsAt C)) || polyPassed C f && (is.map (elemsAt C)).all (noBag C.names)) = true)
    (hu : C.sig.sig.unint f is = none) (hq : polyQOk C f is = true) (hat : argTysAt C f (is.map (elemsAt C)) = true)
    (hnb : ¬ (polyPassed C f = true ∧ allLocal C = true ∧ ∀ i ∈ is, C.sig.sig.foElem i = true)) :
    (sigOf C).funs f is = some (ks.map (instSub C xs (is.map (elemsAt C))).kind,
      (instSub C xs (is.map (elemsAt C))).kind k) := by
  rw [sigOf_funs]
  cases hc : C.sig.sig.funs f is with
  | some x =>
    obtain ⟨ks', k'⟩ := x
    obtain ⟨-, -, -, he⟩ := hP.others is ks' k' hc
    rcases he with ⟨e1, e2⟩ | ⟨hpp, hal, hfo, -⟩
    · rw [← e1, ← e2, KSub.kinds_eq]; rfl
    · exact absurd ⟨hpp, hal, hfo⟩ hnb
  | none =>
    rw [Option.none_or]
    simp only [polyFuns, hpo, hok, hc, hu, hq, hat, Option.isNone_none, Bool.and_true, ↓reduceIte,
      polyEntry_eq hP hf, List.length_map, hl]

theorem sigOf_total_gen_of (hpo : polyOk C = true) {is : List Nat} (hl : is.length = xs.length)
    (hok : (okArgs C (is.map (elemsAt C)) || polyPassed C f && (is.map (elemsAt C)).all (noBag C.names)) = true)
    (hu : C.sig.sig.unint f is = none) (hq : polyQOk C f is = true) (hat : argTysAt C f (is.map (elemsAt C)) = true)
    (ht : C.sig.sig.total f js = true) : (sigOf C).total f is = true := by
  rw [sigOf_total]
  cases hc : C.sig.sig.funs f is with
  | some x =>
    obtain ⟨ks', k'⟩ := x
    obtain ⟨-, -, e, -⟩ := hP.others is ks' k' hc
    rw [e, ht, Bool.true_or, Bool.true_or]
  | none =>
    simp only [polyFuns, hpo, hok, hc, hu, hq, hat, Option.isNone_none, Bool.and_true, ↓reduceIte, Bool.true_or,
      polyEntry_eq hP hf, List.length_map, hl, Option.isSome_some, polyTotal_eq hP hf, ht, Bool.or_true]

end

theorem okNoBags {C : Coverage} {us : List Ty} {p : Prop}
    (h : okArgs C us = true ∨ p ∧ us.all (noBag C.names) = true) : us.all (noBag C.names) = true :=
  h.elim (fun h => List.all_eq_true.2 fun t ht => by
    have := List.all_eq_true.1 h t ht
    simp only [okTy, Bool.and_eq_true] at this
    exact this.1.1.1) (·.2)

theorem unintEntry_eq {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind}
    (hP : UnintGen C f xs js ks k) (hu : unintTParams C f = some xs) (us : List Ty) :
    unintEntry C f us = if us.length = xs.length then
      some (ks.map (instSub C xs us).kind, (instSub C xs us).kind k) else none := by
  simp only [unintEntry, hu, hP.elems, hP.unint, Option.map_some]

theorem unintTotal_eq {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind}
    (hP : UnintGen C f xs js ks k) (hu : unintTParams C f = some xs) :
    unintTotal C f = C.sig.sig.total f js := by
  simp only [unintTotal, hu, hP.elems]

theorem unintEntry_none {f : Id} (hu : unintTParams C f = none) (us : List Ty) : unintEntry C f us = none := by
  simp only [unintEntry, hu]

theorem polyUnint_none {f : Id} (hu : unintTParams C f = none) (is : List Nat) : polyUnint C f is = none := by
  simp only [polyUnint, unintEntry_none hu]; split <;> rfl

section
variable {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind}
  (hP : UnintGen C f xs js ks k) (hu : unintTParams C f = some xs)
include hP hu

/-- The entries of `sigOf C` of an uninterpreted function with type parameters are what `instSub`
makes of its entry at the elements of its type parameters. -/
theorem sigOf_unint_gen {is : List Nat} {ks' : List Kind} {k' : Kind} (h : (sigOf C).unint f is = some (ks', k')) :
    is.length = xs.length ∧ k' = (instSub C xs (is.map (elemsAt C))).kind k ∧
      ks' = ks.map (instSub C xs (is.map (elemsAt C))).kind := by
  rw [sigOf_unint] at h
  cases hc : C.sig.sig.unint f is with
  | some x =>
    rw [hc] at h
    cases h
    obtain ⟨hl, -, e1, e2, -⟩ := hP.others is ks' k' hc
    exact ⟨hl, e1.symm, by rw [← e2, KSub.kinds_eq]⟩
  | none =>
    rw [hc, Option.none_or] at h
    unfold polyUnint at h
    split at h
    · rw [unintEntry_eq hP hu] at h
      split at h
      · next hl =>
        cases h
        exact ⟨by simpa using hl, rfl, rfl⟩
      · cases h
    · cases h

theorem sigOf_unint_gen_of (hpo : polyOk C = true) {is : List Nat} (hl : is.length = xs.length)
    (hok : (is.map (elemsAt C)).all (noBag C.names) = true) :
    (sigOf C).unint f is = some (ks.map (instSub C xs (is.map (elemsAt C))).kind,
      (instSub C xs (is.map (elemsAt C))).kind k) := by
  rw [sigOf_unint]
  cases hc : C.sig.sig.unint f is with
  | some x =>
    obtain ⟨ks', k'⟩ := x
    obtain ⟨-, -, e1, e2, -⟩ := hP.others is ks' k' hc
    rw [← e1, ← e2, KSub.kinds_eq]; rfl
  | none =>
    rw [Option.none_or]
    simp only [polyUnint, hpo, hok, hc, hP.noFun, Option.isNone_none, Bool.and_self, ↓reduceIte,
      unintEntry_eq hP hu, List.length_map, hl]

theorem sigOf_total_unint_of (hpo : polyOk C = true) {is : List Nat} (hl : is.length = xs.length)
    (hok : (is.map (elemsAt C)).all (noBag C.names) = true) (ht : C.sig.sig.total f js = true) :
    (sigOf C).total f is = true := by
  rw [sigOf_total]
  cases hc : C.sig.sig.unint f is with
  | some x =>
    obtain ⟨ks', k'⟩ := x
    obtain ⟨-, -, -, -, e⟩ := hP.others is ks' k' hc
    rw [e, ht, Bool.true_or, Bool.true_or]
  | none =>
    simp only [polyUnint, hpo, hok, hc, hP.noFun, Option.isNone_none, Bool.and_self, ↓reduceIte,
      unintEntry_eq hP hu, List.length_map, hl, Option.isSome_some, unintTotal_eq hP hu, ht, Bool.or_true]

end

theorem elemTys_mem {Te : Nat → Ty → Prop} : ∀ {is : List Nat} {tps : List Ty}, ElemTys Te is tps →
    ∀ i ∈ is, ∃ T, Te i T
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hT hr, i, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, hT⟩
    · exact elemTys_mem hr i h

theorem instBag_unmentioned {xs : List Id} (us : List Ty) {i : Nat} (h : mentionsIn xs (elemsAt C i) = false) :
    instBag C xs us i = i := by
  simp only [instBag, h, Bool.false_eq_true, ↓reduceIte]

theorem mentionsInL_mem {xs : List Id} : ∀ {ts : List Ty}, mentionsInL xs ts = false → ∀ t ∈ ts, mentionsIn xs t = false
  | _ :: _, h, _, .head _ => by simp only [mentionsInL, Bool.or_eq_false_iff] at h; exact h.1
  | _ :: _, h, _, .tail _ hm => by simp only [mentionsInL, Bool.or_eq_false_iff] at h; exact mentionsInL_mem h.2 _ hm

mutual
/-- A type of the type parameters `ys`, where types that don't mention `xs` stand for them, doesn't mention
`xs`. -/
theorem mentionsIn_subst {xs ys : List Id} {vs : List Ty} (hl : ys.length = vs.length)
    (hv : mentionsInL xs vs = false) : ∀ T : Ty, tpsIn ys T = true → mentionsIn xs (subst_type (zip_params ys vs) T) = false
  | .TypeParameter a, h => by
    obtain ⟨v, hc⟩ := ctx_type_zip_some_of hl (a := a) (by simpa only [tpsIn] using h)
    simp only [subst_type, hc]
    exact mentionsInL_mem hv v (ctx_type_zip_mem_of hc)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [tpsIn] at h; simp only [subst_type, mentionsIn, mentionsInL_subst hl hv ts h]
  | .SetType t, h | .BagType t, h | .RefinementType _ t _, h => by
    simp only [tpsIn] at h; simp only [subst_type, mentionsIn, mentionsIn_subst hl hv t h]
  | .MapType k v, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, mentionsIn, mentionsIn_subst hl hv k h.1, mentionsIn_subst hl hv v h.2, Bool.or_self]
  | .FunctionType ts t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, mentionsIn, mentionsInL_subst hl hv ts h.1, mentionsIn_subst hl hv t h.2, Bool.or_self]
  | .PiType ps t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, mentionsIn, mentionsInP_subst hl hv ps h.1, mentionsIn_subst hl hv t h.2, Bool.or_self]
  | .SigmaType ps t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, mentionsIn, mentionsInL_append, mentionsInL, mentionsInP_subst hl hv ps h.1,
      mentionsIn_subst hl hv t h.2, Bool.or_self]
theorem mentionsInL_subst {xs ys : List Id} {vs : List Ty} (hl : ys.length = vs.length)
    (hv : mentionsInL xs vs = false) : ∀ ts : List Ty, tpsInL ys ts = true →
    mentionsInL xs (subst_types (zip_params ys vs) ts) = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tpsInL, Bool.and_eq_true] at h
    simp only [subst_types, mentionsInL, mentionsIn_subst hl hv t h.1, mentionsInL_subst hl hv ts h.2, Bool.or_self]
theorem mentionsInP_subst {xs ys : List Id} {vs : List Ty} (hl : ys.length = vs.length)
    (hv : mentionsInL xs vs = false) : ∀ ps : List Param, tpsInP ys ps = true →
    mentionsInL xs (subst_params (zip_params ys vs) ps) = false
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [tpsInP, Bool.and_eq_true] at h
    simp only [subst_params, mentionsInL, mentionsIn_subst hl hv t h.1, mentionsInP_subst hl hv ps h.2, Bool.or_self]
end

theorem innerElems_unmentioned (C : Coverage) {xs : List Id} (s : Id) {ts : List Ty} (h : mentionsInL xs ts = false) :
    ∀ u ∈ innerElems C s ts, mentionsIn xs u = false := by
  intro u hu
  unfold innerElems at hu
  split at hu
  · split at hu
    · next hi =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
      rw [mentionsIn_erase]
      exact mentionsIn_subst hi.1 h _ (hi.2 b hb)
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hu; rfl
  · cases hu

mutual
theorem bagsAt_unmentioned (xs : List Id) : ∀ t : Ty, mentionsIn xs t = false → BagsAt C xs t
  | .BagType t, h => fun hm => by simp only [mentionsIn] at h; rw [h] at hm; cases hm
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ | .TypeParameter _, _ => trivial
  | .TupleType ts, h => bagsAtL_unmentioned xs ts h
  | .ADTType s ts, h => ⟨bagsAtL_unmentioned xs ts h, fun u hu hm => by
      rw [innerElems_unmentioned C s h u hu] at hm; cases hm⟩
  | .SetType t, h | .RefinementType _ t _, h => bagsAt_unmentioned xs t h
  | .MapType k v, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h
    exact ⟨bagsAt_unmentioned xs k h.1, bagsAt_unmentioned xs v h.2⟩
  | .FunctionType ts t, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h
    exact ⟨bagsAtL_unmentioned xs ts h.1, bagsAt_unmentioned xs t h.2⟩
  | .PiType ps t, h | .SigmaType ps t, h => by
    simp only [mentionsIn, Bool.or_eq_false_iff] at h
    exact ⟨bagsAtP_unmentioned xs ps h.1, bagsAt_unmentioned xs t h.2⟩
theorem bagsAtL_unmentioned (xs : List Id) : ∀ ts : List Ty, mentionsInL xs ts = false → BagsAtL C xs ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [mentionsInL, Bool.or_eq_false_iff] at h
    exact ⟨bagsAt_unmentioned xs t h.1, bagsAtL_unmentioned xs ts h.2⟩
theorem bagsAtP_unmentioned (xs : List Id) : ∀ ps : List Param, mentionsInP xs ps = false → BagsAtP C xs ps
  | [], _ => trivial
  | .Param _ t :: ps, h => by
    simp only [mentionsInP, Bool.or_eq_false_iff] at h
    exact ⟨bagsAt_unmentioned xs t h.1, bagsAtP_unmentioned xs ps h.2⟩
end

theorem sigOf_elemKind_fit (hfit : elemsFit C = true) (l : Nat) (hf : l < top C ∨ (sigOf C).foElem l = true) :
    (sigOf C).elemKind l = Encoded.kindOf (K_of C) (elemsAt C l) := by
  by_cases hl : l < top C
  · rw [sigOf_elemKind_lt hl, elemKind_fit hfit hl]
  · simp only [sigOf, hl, ↓reduceIte, foElem_ge_fn hl (hf.resolve_left hl), Bool.false_eq_true]

theorem kinds_fixed {xs : List Id} (hx : xs ∈ gens C) (us : List Ty) {ks : List Kind}
    (h : ∀ k' ∈ ks, fixedAll C k' = true) : ks.map (instSub C xs us).kind = ks := by
  conv => rhs; rw [← List.map_id ks]
  exact List.map_congr_left fun k' hk => fixedK_kind xs us k' (fixedAll_sound (h k' hk) hx)

theorem freeTPs_mem : ∀ {ts : List Ty}, freeTPs ts = false → ∀ v ∈ ts, freeTP v = false
  | [], _, _, h => by simp at h
  | t :: ts, h, v, hv => by
    simp only [freeTPs, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1
    · exact freeTPs_mem h.2 v hv

theorem erase_of_mem_erase_all : ∀ {ts : List Ty}, erase_all ts = ts → ∀ v ∈ ts, erase v = v
  | [], _, _, h => by simp at h
  | t :: ts, h, v, hv => by
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1
    · exact erase_of_mem_erase_all h.2 v hv

/-- `sigOf C` without the entries of functions with type parameters at type arguments (`polyAt`): the
signature in which the bodies of those functions are substituted (`instSub_fits`), since an entry at
type arguments that mention type parameters doesn't keep under their substitution. -/
@[reducible] noncomputable def sigOfN (C : Coverage) : Sig :=
  C.sig.sig.withElems (sigOf C).elemKind (fun f tps => (C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps))
    (fun f tps => C.sig.sig.total f [] || C.sig.sig.totalAt f tps) (sigOf C).quant (sigOf C).funs
    (sigOf C).flat (sigOf C).total (sigOf C).foElem (sigOf C).unint
    (sigOf C).lamTys (sigOf C).elemTys (sigOf C).keyTy

/-- What an instance of `f` at the types `us` asks of the element `i` of its body: the type that the
instance makes of it is of `okTy`, or the element is only passed around and `f` is of `polyPassed`, and
that type is without the datatype of the encoder. -/
def SubOk (C : Coverage) (f : Id) (xs : List Id) (us : List Ty) (i : Nat) : Prop :=
  okTy C (erase (subst_type (zip_params xs us) (elemsAt C i))) = true ∨
    (polyPassed C f = true ∧ C.sig.sig.foElem i = false ∧
      noBag C.names (erase (subst_type (zip_params xs us) (elemsAt C i))) = true)

theorem SubOk.noBag {f : Id} {xs : List Id} {us : List Ty} {i : Nat} (h : SubOk C f xs us i) :
    noBag C.names (erase (subst_type (zip_params xs us) (elemsAt C i))) = true :=
  h.elim (fun h => by simp only [okTy, Bool.and_eq_true] at h; exact h.1.1.1) (·.2.2)

/-- The elements that an instance makes of the elements of a body over which quantifiers range as over
the elements of their types (`qArg`). -/
theorem instBag_canon (hel : elemsOk C.plain = true) {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind}
    {k : Kind} {c : Scope} {ps : List Id} {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body')
    {us : List Ty} (hsub : ∀ i T, TeOf c.types i T → SubOk C f xs us i)
    {i : Nat} {T : Ty} (h : (i, T) ∈ c.types) (hpe : passedEl C i = false) :
    quantOf C (instBag C xs us i) = qArg C (elemsAt C (instBag C xs us i)) := by
  obtain ⟨hlt, hT, -, -, -⟩ := hP.types (i, T) h
  have hq := hP.qe (i, T) h
  have hT' : T = elemsAt C i := hT
  subst hT'
  cases hm : mentionsIn xs (elemsAt C i)
  · have hb : instBag C xs us i = i := by simp [instBag, hm]
    have hfo : C.sig.sig.foElem i = true := by
      simpa only [passedEl, hlt, ↓reduceIte, Bool.not_eq_false'] using hpe
    simp only [polyQElem, hm, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hfo, Bool.not_true,
      Bool.false_or] at hq
    rw [hb]; simp only [quantOf, hlt, ↓reduceIte, elemsAt_lt hlt, hq]
  · have hb : instBag C xs us i = bagOf C (erase (subst_type (zip_params xs us) (elemsAt C i))) := by
      simp [instBag, hm, hpe]
    have hok := (hsub i _ h).noBag
    rw [hb, quantOf_bagOf_nb hel (erase_erase _) hok, (elemsAt_bagOf_nb hel _ (erase_erase _) hok).1]

/-- The arguments of an instance of a function of `polyPassed` at the types of `polyFuns`. -/
theorem passArgs {g f : Id} {vs : List Ty}
    (h : okArgs C vs = true ∨ (polyPassed C f = true ∧ localPassed C g = true) ∧ vs.all (noBag C.names) = true) :
    (okArgs C vs || polyPassed C g && vs.all (noBag C.names)) = true := by
  rcases h with h | ⟨⟨hp, hl⟩, hn⟩
  · rw [h, Bool.true_or]
  · simp only [polyPassed, Bool.and_eq_true] at hp
    simp only [polyPassed, hl, hp.2, hn, Bool.and_self, Bool.or_true]

/-- **A function with type parameters that has an entry at an element that is only passed around only passes
around the values of the types that mention its type parameters**: a function that compares them
(`comparesTPs`) has entries only at first-order elements (`entriesFo`), and no instance at elements of type
parameters that are only passed around (`polyQOk_false_of_compared`). -/
theorem localPassed_of_entry (hel : elemsOk C.plain = true) (hfit : elemsFit C = true) {g : Id} {ys : List Id}
    {js' : List Nat} {ks_g : List Kind} {k_g : Kind} {c_g : Scope} {ps_g : List Id} {b_g b_g' : Expr}
    (hPg : PolyEntry C g ys js' ks_g k_g c_g ps_g b_g b_g') (hpg : polyOf C g = some ys) {is : List Nat}
    (hlen : is.length = ys.length) {l : Nat} (hli : l ∈ is) (hl : l < top C) (hn : C.sig.sig.foElem l = false)
    (hent : (C.sig.sig.funs g is).isSome ∨ polyQOk C g is = true) : localPassed C g = true := by
  rcases (localPassed_of_nonFo hfit hl hn).2 _ (lookup_mem hPg.defs) (polyOf_some hpg).1 with h | ⟨hcm, hef, htp⟩
  · exact h
  · exfalso
    rcases hent with he | hq
    · -- the entries of `g` are at first-order elements
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 he
      have hm := entryAt_mem (show entryAt C.sig.funs g is = some x from hx)
      simp only [entriesFo, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hef
      rcases hef _ hm with h | h
      · exact h rfl
      · rw [h l hli] at hn; cases hn
    · rw [polyQOk_false_of_compared hel hfit hPg hpg hcm hlen hli hl hn htp] at hq; cases hq

theorem polyPlain_sound {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope}
    {ps : List Id} {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs)
    (h : polyPlain C f = true) : ∀ p ∈ c.types, mentionsIn xs p.2 = false := by
  simp only [polyPlain, hf, hP.elems, hP.scope, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact h.2


/-- The element past the coverage of a type without the datatype of the encoder is of that type. -/
theorem elemsAt_passCode {u : Ty} (hn : noBag C.names u = true) (he : erase u = u) :
    elemsAt C (passCode C u) = u := by
  have hlt : ¬ top C + 2 * tyCode u + 1 < top C := by omega
  simp only [elemsAt, passCode, hlt, ↓reduceIte, elemCode_pass, he, hn]

theorem paramTysOk_append {S : CSig} : ∀ {a b : List Ty}, paramTysOk S a = true → paramTysOk S b = true →
    paramTysOk S (append_types a b) = true
  | [], _, _, hb => by simpa only [append_types] using hb
  | t :: a, _, ha, hb => by
    simp only [paramTysOk, append_types, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, paramTysOk_append ha.2 hb⟩

mutual
/-- A substitution of types with the type arguments of their sorts keeps them. -/
theorem paramTyOk_subst {S : CSig} {s : List Param} (hs : ∀ x u, ctx_type s x = some u → paramTyOk S u = true) :
    ∀ t : Ty, paramTyOk S t = true → paramTyOk S (subst_type s t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases h : ctx_type s x with
    | some u => exact hs x u h
    | none => simp [paramTyOk]
  | .TupleType ts, h => by simp only [paramTyOk, subst_type] at h ⊢; exact paramTysOk_subst hs ts h
  | .SetType t, h => by simp only [paramTyOk, subst_type] at h ⊢; exact paramTyOk_subst hs t h
  | .BagType t, h => by simp only [paramTyOk, subst_type] at h ⊢; exact paramTyOk_subst hs t h
  | .RefinementType _ t _, h => by simp only [paramTyOk, subst_type] at h ⊢; exact paramTyOk_subst hs t h
  | .MapType a b, h => by
    simp only [paramTyOk, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨paramTyOk_subst hs a h.1, paramTyOk_subst hs b h.2⟩
  | .FunctionType ts t, h => by
    simp only [paramTyOk, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨paramTysOk_subst hs ts h.1, paramTyOk_subst hs t h.2⟩
  | .ADTType n ts, h => by
    simp only [paramTyOk, subst_type, Bool.and_eq_true] at h ⊢
    refine ⟨?_, paramTysOk_subst hs ts h.2⟩
    have hl := h.1
    split at hl <;> simp_all [Inox.QEquiv.subst_types_length]
  | .PiType ps t, h => by
    simp only [paramTyOk, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨paramPsOk_subst hs ps h.1, paramTyOk_subst hs t h.2⟩
  | .SigmaType ps t, h => by
    simp only [paramTyOk, subst_type, Bool.and_eq_true] at h ⊢
    exact paramTysOk_append (paramPsOk_subst hs ps h.1)
      (by simp only [paramTysOk, paramTyOk_subst hs t h.2, Bool.and_self])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by simp [subst_type, paramTyOk]
theorem paramTysOk_subst {S : CSig} {s : List Param} (hs : ∀ x u, ctx_type s x = some u → paramTyOk S u = true) :
    ∀ ts : List Ty, paramTysOk S ts = true → paramTysOk S (subst_types s ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [paramTysOk, subst_types, Bool.and_eq_true] at h ⊢
    exact ⟨paramTyOk_subst hs t h.1, paramTysOk_subst hs ts h.2⟩
theorem paramPsOk_subst {S : CSig} {s : List Param} (hs : ∀ x u, ctx_type s x = some u → paramTyOk S u = true) :
    ∀ ps : List Param, paramPsOk S ps = true → paramTysOk S (subst_params s ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [paramPsOk, subst_params, paramTysOk, Bool.and_eq_true] at h ⊢
    exact ⟨paramTyOk_subst hs t h.1, paramPsOk_subst hs ps h.2⟩
end


theorem argTysAt_params {f : Id} {tps : List Ty} (h : argTysAt C f tps = true) (hpl : polyPlain C f = false)
    (hne : C.sig.cmpArgs ≠ []) : ∀ t ∈ tps, paramTyOk C.sig t = true ∧ keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true := by
  unfold argTysAt at h
  rw [hpl] at h
  simp only [Bool.or_false, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.and_eq_true] at h
  exact fun t ht => ⟨h.1.resolve_left hne t ht, keyOkC_sound (h.2.resolve_left (by simp) t ht)⟩

/-- The type arguments of `argTysAt` have the sorts of the type arguments of the signature. -/
theorem argTysAt_keys {f : Id} {tps : List Ty} (h : argTysAt C f tps = true) (hpl : polyPlain C f = false) :
    ∀ t ∈ tps, keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true := by
  unfold argTysAt at h
  simp only [hpl, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
  exact fun t ht => keyOkC_sound (h.2 t ht)

theorem paramTysOk_mem {S : CSig} : ∀ {ts : List Ty}, paramTysOk S ts = true → ∀ t ∈ ts, paramTyOk S t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [paramTysOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact paramTysOk_mem h.2 t ht

mutual
/-- Erasing a type keeps the type arguments of its sorts. -/
theorem paramTyOk_erase {S : CSig} : ∀ t : Ty, paramTyOk S t = true → paramTyOk S (erase t) = true
  | .TupleType ts, h => by simp only [paramTyOk, erase] at h ⊢; exact paramTysOk_erase ts h
  | .ADTType n ts, h => by
    simp only [paramTyOk, erase, Bool.and_eq_true] at h ⊢
    refine ⟨?_, paramTysOk_erase ts h.2⟩
    have h1 := h.1
    cases hs : sortArity S n with
    | none => simp only
    | some m => simp only [hs, length_erase_all] at h1 ⊢; exact h1
  | .SetType t, h => by simp only [paramTyOk, erase] at h ⊢; exact paramTyOk_erase t h
  | .BagType t, h => by simp only [paramTyOk, erase] at h ⊢; exact paramTyOk_erase t h
  | .RefinementType _ t _, h => by simp only [paramTyOk, erase] at h ⊢; exact paramTyOk_erase t h
  | .MapType a b, h => by
    simp only [paramTyOk, erase, Bool.and_eq_true] at h ⊢
    exact ⟨paramTyOk_erase a h.1, paramTyOk_erase b h.2⟩
  | .FunctionType ts t, h => by
    simp only [paramTyOk, erase, Bool.and_eq_true] at h ⊢
    exact ⟨paramTysOk_erase ts h.1, paramTyOk_erase t h.2⟩
  | .PiType ps t, h => by
    simp only [paramTyOk, erase, Bool.and_eq_true] at h ⊢
    exact ⟨paramPsOk_erase ps h.1, paramTyOk_erase t h.2⟩
  | .SigmaType ps t, h => by
    simp only [paramTyOk, erase, Bool.and_eq_true] at h ⊢
    exact paramTysOk_append (paramPsOk_erase ps h.1) (by simp only [paramTysOk, paramTyOk_erase t h.2, Bool.and_self])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ | .TypeParameter _, _ => rfl
theorem paramTysOk_erase {S : CSig} : ∀ ts : List Ty, paramTysOk S ts = true → paramTysOk S (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [paramTysOk, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨paramTyOk_erase t h.1, paramTysOk_erase ts h.2⟩
theorem paramPsOk_erase {S : CSig} : ∀ ps : List Param, paramPsOk S ps = true → paramTysOk S (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [paramPsOk, erase_params, paramTysOk, Bool.and_eq_true] at h ⊢
    exact ⟨paramTyOk_erase t h.1, paramPsOk_erase ps h.2⟩
end

/-- **The substitution of an instance fits `sigOfN C`**: at types `us` that make types of `okTy` of the
elements of the entry of `f` at the elements of its type parameters, the substitution of kinds that
`us` make, from the types of those elements to the elements that `us` make of them. Where `f` isn't
`polyPlain` and the input compares functions, the types `us` have the type arguments of their sorts, which
the types of the elements of the calls of the body then have too (`argTysAt`). -/
theorem instSub_fits (hel : elemsOk C.plain = true) (hpo : polyOk C = true) (hfa : AtsOk C)
    {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope} {ps : List Id}
    {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs)
    {us : List Ty} (hsub : ∀ i T, TeOf c.types i T → SubOk C f xs us i)
    (hpu : polyPlain C f = false → C.sig.cmpArgs ≠ [] → ∀ u ∈ us, paramTyOk C.sig u = true)
    (hku : polyPlain C f = false → ∀ u ∈ us, keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) u = true) :
    (instSub C xs us).Fits C.names (sigOfN C) (TeOf c.types)
      (fun j T => ∃ i, (i, T) ∈ c.types ∧ j = instBag C xs us i) := by
  have hfit := polyOk_fit hpo
  have hxs := (polyOf_some hf).2.1
  have hty : ∀ i T, TeOf c.types i T → T = elemsAt C i ∧ BagsAt C xs (elemsAt C i) ∧
      okTy C (elemsAt C i) = true := fun i T h => by
    obtain ⟨-, e, -, hok, hB⟩ := hP.types (i, T) h
    exact ⟨e, e ▸ hB, e ▸ hok⟩
  have hinst : ∀ i T, TeOf c.types i T →
      elemsAt C (instBag C xs us i) = erase (subst_type (zip_params xs us) (elemsAt C i)) := fun i T h =>
    elemsAt_instBag_nb hel hfit (hsub i T h).noBag
  -- the elements of an instance of a function at elements of `Te`
  have hargs : ∀ {is tps}, ElemTys (TeOf c.types) is tps →
      (is.map (instBag C xs us)).map (elemsAt C) =
        (is.map (elemsAt C)).map (fun v => erase (subst_type (zip_params xs us) v)) ∧
      (okArgs C ((is.map (instBag C xs us)).map (elemsAt C)) = true ∨
        (polyPassed C f = true ∧ ∃ l ∈ is, l < top C ∧ C.sig.sig.foElem l = false) ∧
          ((is.map (instBag C xs us)).map (elemsAt C)).all (noBag C.names) = true) ∧
      ∀ v ∈ is.map (elemsAt C), BagsAt C xs v ∧ okTy C v = true := by
    intro is tps hE
    have hm := elemTys_mem hE
    have e : (is.map (instBag C xs us)).map (elemsAt C) =
        (is.map (elemsAt C)).map (fun v => erase (subst_type (zip_params xs us) v)) := by
      simp only [List.map_map]
      exact List.map_congr_left fun i hi => let ⟨T, hT⟩ := hm i hi; hinst i T hT
    refine ⟨e, ?_, fun v hv => ?_⟩
    · rw [e]
      by_cases hall : ∀ i ∈ is, okTy C (erase (subst_type (zip_params xs us) (elemsAt C i))) = true
      · refine .inl ?_
        simp only [okArgs, List.all_eq_true, List.mem_map]
        rintro _ ⟨v, ⟨i, hi, rfl⟩, rfl⟩
        exact hall i hi
      · push Not at hall
        obtain ⟨i, hi, hni⟩ := hall
        obtain ⟨T, hT⟩ := hm i hi
        have hs := (hsub i T hT).resolve_left hni
        refine .inr ⟨⟨hs.1, i, hi, (hP.types (i, T) hT).1, hs.2.1⟩, ?_⟩
        simp only [List.all_eq_true, List.mem_map]
        rintro _ ⟨v, ⟨i', hi', rfl⟩, rfl⟩
        obtain ⟨T', hT'⟩ := hm i' hi'
        exact (hsub i' T' hT').noBag
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      obtain ⟨T, hT⟩ := hm i hi
      exact ⟨(hty i T hT).2.1, (hty i T hT).2.2⟩
  -- the types of the elements of the calls of the body at an instance have the type arguments of their sorts
  have hats : ∀ {is tps}, ElemTys (TeOf c.types) is tps → ∀ g,
      argTysAt C g ((is.map (instBag C xs us)).map (elemsAt C)) = true := by
    intro is tps hE g
    unfold argTysAt
    obtain ⟨e, -, -⟩ := hargs hE
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    swap
    · rw [e, Bool.or_eq_true, List.all_eq_true]
      refine .inr fun v hv => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      obtain ⟨T, hT⟩ := elemTys_mem hE i hi
      have hTe : T = elemsAt C i := (hP.types (i, T) hT).2.1
      have hk : keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) (elemsAt C i) = true := by
        rw [← hTe]; exact hP.keys (i, T) hT
      refine keyOkC_of (paramKind_bags hel) ?_
      cases hm : mentionsIn xs (elemsAt C i)
      · rw [subst_unmentioned xs us _ hm, erase_erase, elemsAt_erase hel]; exact hk
      · have hpl : polyPlain C f = false := by
          cases hpp : polyPlain C f
          · rfl
          · have := polyPlain_sound hP hf hpp (i, T) hT
            simp only [hTe, hm, Bool.true_eq_false] at this
        exact keyOkK_erase (keyOkK_subst_zip (fun _ h => h) (hku hpl) hk)
    by_cases h0 : C.sig.cmpArgs = []
    · simp [h0]
    · rw [e]
      simp only [Bool.or_eq_true, List.all_eq_true]
      refine .inr fun v hv => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      obtain ⟨T, hT⟩ := elemTys_mem hE i hi
      have hTe : T = elemsAt C i := (hP.types (i, T) hT).2.1
      have hpi : paramTyOk C.sig (elemsAt C i) = true := by
        rw [← hTe]; exact (hP.ptys.resolve_left h0) (i, T) hT
      show paramTyOk C.sig (erase (subst_type (zip_params xs us) (elemsAt C i))) = true
      apply paramTyOk_erase
      cases hm : mentionsIn xs (elemsAt C i)
      · rw [subst_unmentioned xs us _ hm, elemsAt_erase hel]; exact hpi
      · have hpl : polyPlain C f = false := by
          cases hpp : polyPlain C f
          · rfl
          · have := polyPlain_sound hP hf hpp (i, T) hT
            simp only [hTe, hm, Bool.true_eq_false] at this
        exact paramTyOk_subst (fun _ u hx => hpu hpl h0 u (ctx_type_zip_mem_of hx)) _ hpi
  -- the calls of the body at the elements of an instance: where the coverage has elements that are only
  -- passed around, every function with type parameters passes so the values of the types that mention them
  have hcanon : ∀ {is tps}, ElemTys (TeOf c.types) is tps → ∀ {g ys js' ks_g k_g c_g ps_g b_g b_g'},
      PolyEntry C g ys js' ks_g k_g c_g ps_g b_g b_g' → polyOf C g = some ys → is.length = ys.length →
      ((C.sig.sig.funs g is).isSome ∨ polyQOk C g is = true) →
      polyQOk C g (is.map (instBag C xs us)) = true := by
    intro is tps hE g ys js' ks_g k_g c_g ps_g b_g b_g' hPg hpg hlen hent
    by_cases hall : ∀ l ∈ is, C.sig.sig.foElem l = true
    · refine polyQOk_canon hel hfit hPg hpg fun i' hi' => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hi'
      obtain ⟨T, hT⟩ := elemTys_mem hE i hi
      have hlt := (hP.types (i, T) hT).1
      exact instBag_canon hel hP hsub hT (by simp only [passedEl, hlt, ↓reduceIte, hall i hi, Bool.not_true])
    · push Not at hall
      obtain ⟨l, hli, hn⟩ := hall
      simp only [ne_eq, Bool.not_eq_true] at hn
      obtain ⟨T, hT⟩ := elemTys_mem hE l hli
      have hl := (hP.types (l, T) hT).1
      exact polyQOk_local hel hfit hPg hpg (localPassed_of_entry hel hfit hPg hpg hlen hli hl hn hent) _
  -- the instances of the functions that the body calls at elements that are only passed around
  have hpass : ∀ {is tps}, ElemTys (TeOf c.types) is tps → ∀ {g ys js' ks_g k_g c_g ps_g b_g b_g'},
      PolyEntry C g ys js' ks_g k_g c_g ps_g b_g b_g' → polyOf C g = some ys → is.length = ys.length →
      ((C.sig.sig.funs g is).isSome ∨ polyQOk C g is = true) →
      (okArgs C ((is.map (instBag C xs us)).map (elemsAt C)) ||
        polyPassed C g && ((is.map (instBag C xs us)).map (elemsAt C)).all (noBag C.names)) = true := by
    intro is tps hE g ys js' ks_g k_g c_g ps_g b_g b_g' hPg hpg hlen hent
    obtain ⟨-, hok, -⟩ := hargs hE
    rcases hok with h | ⟨⟨hpf, l, hli, hlt, hn⟩, hnb⟩
    · rw [h, Bool.true_or]
    · exact passArgs (.inr ⟨⟨hpf, localPassed_of_entry hel hfit hPg hpg hlen hli hlt hn hent⟩, hnb⟩)
  have hunint : ∀ g is ks' k', C.sig.sig.unint g is = some (ks', k') → unintTParams C g = none →
      is.map (instBag C xs us) = is := by
    intro g is ks' k' h hn
    obtain ⟨hi, -, -⟩ := polyOk_unint_plain hpo h hn
    conv => rhs; rw [← List.map_id is]
    exact List.map_congr_left fun i hm => instBag_unmentioned us ((hi i hm).2 xs hxs)
  -- the first-order elements of `Te` are sent to first-order elements
  have hfoI : ∀ i T, TeOf c.types i T → C.sig.sig.foElem i = true →
      (sigOf C).foElem (instBag C xs us i) = true := by
    intro i T h hn
    have hlt := (hP.types (i, T) h).1
    unfold instBag
    split
    · have hpe : passedEl C i = false := by simp only [passedEl, hlt, ↓reduceIte, hn, Bool.not_true]
      simp only [hpe, Bool.false_eq_true, ↓reduceIte]
      exact foElem_okTy (by
        rw [erase_erase]
        exact (hsub i T h).resolve_right fun ⟨_, hn', _⟩ => by rw [hn] at hn'; cases hn')
    · rw [sigOf_foElem_lt hlt]; exact hn
  have hfoT : ∀ i T, TeOf c.types i T → (sigOfN C).foElem i = true → C.sig.sig.foElem i = true := by
    intro i T h hk
    have hlt := (hP.types (i, T) h).1
    simpa only [sigOfN, Sig.withElems, sigOf, hlt, ↓reduceIte] using hk
  have hbagF : ∀ i T k', TeOf c.types i T → BagKind (sigOfN C) i k' →
      BagKind (sigOfN C) ((instSub C xs us).bag i) ((instSub C xs us).kind k') := by
    intro i T k' h hk
    have hfi : (sigOf C).foElem (instBag C xs us i) = true := hfoI i T h (hfoT i T h hk.2)
    rcases hk with ⟨rfl | hk, hki⟩
    · exact ⟨.inl rfl, hfi⟩
    · refine ⟨.inr ?_, hfi⟩
      show (instSub C xs us).kind k' = (sigOf C).elemKind (instBag C xs us i)
      rw [hk, sigOf_elemKind_fit hfit _ (.inr hki),
        sigOf_elemKind_fit hfit _ (.inr hfi), hinst i T h, Encoded.kindOf_erase,
        kindOf_subst hel xs us _ (hty i T h).2.1]
  have hpkF : (instSub C xs us).kind (sigOfN C).paramKind = (sigOfN C).paramKind :=
    fixedK_kind xs us _ (fixedAll_sound (polyOk_paramKind hpo) hxs)
  -- the elements that key types may hold are sent to such elements
  have hfeF : ∀ i T, TeOf c.types i T → keyElem C i = true →
      keyElem C ((instSub C xs us).bag i) = true ∧ (sigOfN C).foElem i = true := by
    intro i T h hk
    have hlt := (hP.types (i, T) h).1
    have hn : C.sig.sig.foElem i = true := by simpa only [keyElem, hlt, ↓reduceIte] using hk
    refine ⟨keyElem_of (hfoI i T h hn) fun _ => ?_, by
      simpa only [sigOfN, Sig.withElems, sigOf, hlt, ↓reduceIte] using hn⟩
    show keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) (elemsAt C (instBag C xs us i)) = true
    have hTe : T = elemsAt C i := (hP.types (i, T) h).2.1
    have hk' : keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) (elemsAt C i) = true := by
      rw [← hTe]; exact hP.keys (i, T) h
    rw [hinst i T h]
    cases hm : mentionsIn xs (elemsAt C i)
    · rw [subst_unmentioned xs us _ hm, erase_erase, elemsAt_erase hel]; exact hk'
    · have hpl : polyPlain C f = false := by
        cases hpp : polyPlain C f
        · rfl
        · have := polyPlain_sound hP hf hpp (i, T) h
          simp only [hTe, hm, Bool.true_eq_false] at this
      exact keyOkK_erase (keyOkK_subst_zip (fun _ h => h) (hku hpl) hk')
  have hkyF : ∀ k t, (sigOfN C).keyTy (TeOf c.types) k t →
      (sigOfN C).keyTy (fun j T => ∃ i, (i, T) ∈ c.types ∧ j = instBag C xs us i) ((instSub C xs us).kind k) t :=
    KeysK.subst (S := sigOfN C) (ar := C.sig.arity) (fe := keyElem C) (fun _ _ _ => Iff.rfl)
      (fun i T h => ⟨i, h, rfl⟩) hbagF hfeF hpkF
  refine ⟨instSub_closed xs us, fun i T h => ⟨i, h, rfl⟩, hbagF, ?funs, ?total, ?unint, ?funsAt, ?ctors,
    ?pctors, hpkF, fun _ _ h => h, (fun _ h => nomatch h), hkyF⟩
  case funs =>
    intro g is tps ks' k' hE hg
    rw [show (instSub C xs us).bag = instBag C xs us from rfl]
    cases hpg : polyOf C g with
    | none =>
      have hc : C.sig.sig.funs g is = some (ks', k') := by
        rw [sigOf_funs] at hg
        cases hc : C.sig.sig.funs g is with
        | some _ => rw [hc] at hg; exact hg
        | none =>
          rw [hc, Option.none_or] at hg
          simp only [polyFuns, polyEntry_none hpg] at hg
          split at hg <;> cases hg
      obtain ⟨rfl, hk, hks⟩ := polyOk_plain hpo hc hpg
      rw [List.map_nil, kinds_fixed hxs us hks, fixedK_kind xs us k' (fixedAll_sound hk hxs), hg]
    | some ys =>
      rcases polyOk_gen hel hpo hpg with hn | ⟨js', ks_g, k_g, c_g, ps_g, b_g, b_g', hPg⟩
      · rw [sigOf_funs, hn, Option.none_or] at hg
        simp only [polyFuns, polyEntry_none' hpg hn] at hg
        split at hg <;> cases hg
      · obtain ⟨hlen, hform⟩ := sigOf_funs_gen hPg hpg hg
        obtain ⟨e, hok, hv⟩ := hargs hE
        have hu' : C.sig.sig.unint g (is.map (instBag C xs us)) = none := by
          cases h' : C.sig.sig.unint g (is.map (instBag C xs us)) with
          | none => rfl
          | some x => obtain ⟨ks'', k''⟩ := x; rw [polyOk_unint hpo h'] at hpg; cases hpg
        have hl' : ys.length = (is.map (elemsAt C)).length := by simp [hlen]
        -- where `g` is of `polyPassed`, so is every function: the first-order elements of the body don't
        -- mention `xs`, and the instance keeps them
        have himg : allLocal C = true → ∀ i ∈ is, (C.sig.sig.foElem i = true ∨
            C.sig.sig.foElem (instBag C xs us i) = true) → instBag C xs us i = i ∧
              mentionsIn xs (elemsAt C i) = false := by
          intro hpp i hi hfo
          obtain ⟨T, hT⟩ := elemTys_mem hE i hi
          have hlt := (hP.types (i, T) hT).1
          have hTe : T = elemsAt C i := (hP.types (i, T) hT).2.1
          have hlf : localPassed C f = true := by
            simp only [allLocal, List.all_eq_true] at hpp
            have := hpp _ (lookup_mem hP.defs)
            simp only [Bool.or_eq_true, List.isEmpty_iff] at this
            exact this.resolve_left (polyOf_some hf).1
          simp only [localPassed, hf, hP.elems, hP.scope, List.all_eq_true, Bool.or_eq_true,
            Bool.not_eq_true'] at hlf
          cases hm : mentionsIn xs (elemsAt C i)
          · exact ⟨instBag_unmentioned us hm, rfl⟩
          · have hn : C.sig.sig.foElem i = false := by
              rcases hlf (i, T) hT with h' | h'
              · rw [hTe] at h'; rw [hm] at h'; cases h'
              · exact h'
            have hpe : passedEl C i = true := by simp only [passedEl, hlt, ↓reduceIte, hn, Bool.not_false]
            have hib : instBag C xs us i = passOf C (erase (subst_type (zip_params xs us) (elemsAt C i))) := by
              simp only [instBag, hm, ↓reduceIte, hpe]
            rw [hib, foElem_passOf, hn] at hfo
            simp at hfo
        rcases hform with ⟨rfl, rfl⟩ | ⟨-, -, hal, hfo, hk, hks⟩
        · by_cases hbf : polyPassed C g = true ∧ allLocal C = true ∧
              ∀ i ∈ is.map (instBag C xs us), C.sig.sig.foElem i = true
          · have hi' : ∀ i ∈ is, instBag C xs us i = i ∧ mentionsIn xs (elemsAt C i) = false := fun i hi =>
              himg hbf.2.1 i hi (.inr (hbf.2.2 _ (List.mem_map_of_mem hi)))
            have hmapi : is.map (instBag C xs us) = is := by
              conv => rhs; rw [← List.map_id is]
              exact List.map_congr_left fun i hi => (hi' i hi).1
            have hvs : (is.map (elemsAt C)).map (fun v => erase (subst_type (zip_params xs us) v)) =
                is.map (elemsAt C) := by
              rw [List.map_map]
              refine List.map_congr_left fun i hi => ?_
              simp only [Function.comp, subst_unmentioned xs us _ (hi' i hi).2, elemsAt_erase_fit hfit]
            rw [hmapi, hg, instSub_comp hel (us := us) hl' hv k_g hPg.gk, hvs]
            have := instSubs_comp hel (us := us) hl' hv ks_g hPg.gks
            simp only [KSub.kinds_eq, hvs] at this
            rw [this]
          · rw [sigOf_funs_gen_of hPg hpg hpo (by simpa using hlen) (hpass hE hPg hpg hlen (polyQOk_of_sigOf_funs hg)) hu'
              (hcanon hE hPg hpg hlen (polyQOk_of_sigOf_funs hg)) (hats hE g) hbf, e]
            rw [← instSub_comp hel (us := us) hl' hv k_g hPg.gk]
            congr 2
            have := instSubs_comp hel (us := us) hl' hv ks_g hPg.gks
            simp only [KSub.kinds_eq] at this
            exact this.symm
        · have hmapi : is.map (instBag C xs us) = is := by
            conv => rhs; rw [← List.map_id is]
            exact List.map_congr_left fun i hi => (himg hal i hi (.inl (hfo i hi))).1
          rw [hmapi, hg, kinds_fixed hxs us hks, fixedK_kind xs us _ (fixedAll_sound hk hxs)]
  case total =>
    intro g is tps hE ht
    rw [show (instSub C xs us).bag = instBag C xs us from rfl]
    have key : ∀ ys, polyOf C g = some ys → ∀ {js' ks_g k_g c_g ps_g b_g b_g'},
        PolyEntry C g ys js' ks_g k_g c_g ps_g b_g b_g' → is.length = ys.length →
        C.sig.sig.total g js' = true → ((C.sig.sig.funs g is).isSome ∨ polyQOk C g is = true) →
        (sigOf C).total g (is.map (instBag C xs us)) = true := by
      intro ys hpg js' ks_g k_g c_g ps_g b_g b_g' hPg hlen htj hent
      obtain ⟨-, hok, -⟩ := hargs hE
      have hu' : C.sig.sig.unint g (is.map (instBag C xs us)) = none := by
        cases h' : C.sig.sig.unint g (is.map (instBag C xs us)) with
        | none => rfl
        | some x => obtain ⟨ks'', k''⟩ := x; rw [polyOk_unint hpo h'] at hpg; cases hpg
      exact sigOf_total_gen_of hPg hpg hpo (by simpa using hlen) (hpass hE hPg hpg hlen hent) hu'
        (hcanon hE hPg hpg hlen hent) (hats hE g) htj
    have keyU : ∀ ys, unintTParams C g = some ys → ∀ {js' ks_g k_g}, UnintGen C g ys js' ks_g k_g →
        is.length = ys.length → C.sig.sig.total g js' = true → (sigOf C).total g (is.map (instBag C xs us)) = true := by
      intro ys hug js' ks_g k_g hPg hlen htj
      obtain ⟨-, hok, -⟩ := hargs hE
      exact sigOf_total_unint_of hPg hug hpo (by simpa using hlen) (okNoBags hok) htj
    rw [sigOf_total, Bool.or_eq_true, Bool.or_eq_true] at ht
    rcases ht with (ht | ht) | ht
    · rcases polyOk_total hpo ht with hc | hc
      · obtain ⟨⟨ks', k'⟩, hc⟩ := Option.isSome_iff_exists.1 hc
        cases hpg : polyOf C g with
        | none =>
          obtain ⟨rfl, -, -⟩ := polyOk_plain hpo hc hpg
          rw [List.map_nil, sigOf_total, ht, Bool.true_or, Bool.true_or]
        | some ys =>
          rcases polyOk_gen hel hpo hpg with hn | ⟨js', ks_g, k_g, c_g, ps_g, b_g, b_g', hPg⟩
          · rw [hn] at hc; cases hc
          · obtain ⟨hlen, -, htj, -⟩ := hPg.others is ks' k' hc
            exact key ys hpg hPg hlen (htj ▸ ht) (.inl (by rw [hc]; rfl))
      · obtain ⟨⟨ks', k'⟩, hc⟩ := Option.isSome_iff_exists.1 hc
        cases hug : unintTParams C g with
        | none => rw [hunint g is ks' k' hc hug, sigOf_total, ht, Bool.true_or, Bool.true_or]
        | some ys =>
          obtain ⟨js', ks_g, k_g, hPg⟩ := polyOk_unintGen hpo hel hug
          obtain ⟨hlen, -, -, -, htj⟩ := hPg.others is ks' k' hc
          exact keyU ys hug hPg hlen (htj ▸ ht)
    · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at ht
      obtain ⟨⟨x, hx⟩, hpt⟩ := ht
      unfold polyFuns at hx
      split at hx
      · next hcq =>
        have hq : polyQOk C g is = true := by simp only [Bool.and_eq_true] at hcq; exact hcq.1.2
        obtain ⟨ys, hpg, hlen⟩ := polyEntry_length hx
        rcases polyOk_gen hel hpo hpg with hn | ⟨js', ks_g, k_g, c_g, ps_g, b_g, b_g', hPg⟩
        · rw [polyEntry_none' hpg hn] at hx; cases hx
        · exact key ys hpg hPg (by simpa using hlen) (polyTotal_eq hPg hpg ▸ hpt) (.inr hq)
      · cases hx
    · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at ht
      obtain ⟨⟨x, hx⟩, hpt⟩ := ht
      cases hug : unintTParams C g with
      | none => rw [polyUnint_none hug] at hx; cases hx
      | some ys =>
        obtain ⟨js', ks_g, k_g, hPg⟩ := polyOk_unintGen hpo hel hug
        unfold polyUnint at hx
        split at hx
        · rw [unintEntry_eq hPg hug] at hx
          split at hx
          · next hl => exact keyU ys hug hPg (by simpa using hl) (unintTotal_eq hPg hug ▸ hpt)
          · cases hx
        · cases hx
  case unint =>
    intro g is tps ks' k' hE h
    rw [show (instSub C xs us).bag = instBag C xs us from rfl]
    show (sigOf C).unint g _ = _
    cases hug : unintTParams C g with
    | none =>
      have hc : C.sig.sig.unint g is = some (ks', k') := by
        have : (sigOf C).unint g is = some (ks', k') := h
        rwa [sigOf_unint, polyUnint_none hug, Option.or_none] at this
      obtain ⟨-, hk, hks⟩ := polyOk_unint_plain hpo hc hug
      rw [hunint g is ks' k' hc hug, kinds_fixed hxs us hks, fixedK_kind xs us k' (fixedAll_sound hk hxs),
        sigOf_unint, hc, Option.some_or]
    | some ys =>
      obtain ⟨js', ks_g, k_g, hPg⟩ := polyOk_unintGen hpo hel hug
      obtain ⟨hlen, rfl, rfl⟩ := sigOf_unint_gen hPg hug h
      obtain ⟨e, hok, hv⟩ := hargs hE
      rw [sigOf_unint_gen_of hPg hug hpo (by simpa using hlen) (okNoBags hok), e]
      have hl' : ys.length = (is.map (elemsAt C)).length := by simp [hlen]
      rw [← instSub_comp hel (us := us) hl' hv k_g hPg.gk]
      congr 2
      have := instSubs_comp hel (us := us) hl' hv ks_g hPg.gks
      simp only [KSub.kinds_eq] at this
      exact this.symm
  case funsAt =>
    intro g tps ks' k' h
    change (C.sig.sig.funs g []).or (C.sig.sig.funsAt g tps) = _ at h
    show (C.sig.sig.funs g []).or (C.sig.sig.funsAt g tps) = _
    cases hna : C.sig.sig.funsAt g tps with
    | some x =>
      obtain ⟨h0, -, hk, hks⟩ := hfa g tps x.1 x.2 (entryOf_mem hna)
      rw [hna, h0, Option.none_or] at h
      cases h
      rw [h0, Option.none_or, kinds_fixed hxs us hks, fixedK_kind xs us _ (fixedAll_sound hk hxs)]
    | none =>
    rw [hna, Option.or_none] at h
    rw [Option.or_none, h]
    cases hpg : polyOf C g with
    | none =>
      obtain ⟨-, hk, hks⟩ := polyOk_plain hpo h hpg
      rw [kinds_fixed hxs us hks, fixedK_kind xs us k' (fixedAll_sound hk hxs)]
    | some ys =>
      rcases polyOk_gen hel hpo hpg with hn | ⟨js', ks_g, k_g, c_g, ps_g, b_g, b_g', hPg⟩
      · rw [hn] at h; cases h
      · obtain ⟨hlen, -⟩ := hPg.others [] ks' k' h
        exact absurd (List.length_eq_zero_iff.1 hlen.symm) (polyOf_some hpg).1
  case ctors => exact fun c' s fs h p hp => fixedK_kind xs us p.2 (fixedAll_sound (polyOk_ctors hpo h p hp) hxs)
  case pctors => exact fun c' s fs h p hp => fixedK_kind xs us p.2 (fixedAll_sound (polyOk_pctors hpo h p hp) hxs)

/-! ## `sigOf C` keeps the signature of the coverage -/

theorem sigOf_eq : sigOf C = C.sig.sig.withElems (sigOf C).elemKind (sigOf C).funsAt (sigOf C).totalAt
    (sigOf C).quant (sigOf C).funs (sigOf C).flat (sigOf C).total (sigOf C).foElem (sigOf C).unint
    (sigOf C).lamTys (sigOf C).elemTys (sigOf C).keyTy (sigOf C).erased :=
  rfl

/-- `sigOf C` keeps the signature of the coverage. -/
theorem sigOf_extends (hfa : AtsOk C) :
    C.sig.sig.Extends (sigOf C).elemKind (sigOf C).funsAt (sigOf C).totalAt (sigOf C).quant
      (sigOf C).funs (sigOf C).flat (sigOf C).total (sigOf C).foElem (sigOf C).unint
      (sigOf C).lamTys (sigOf C).elemTys (sigOf C).keyTy (sigOf C).erased where
  bag i k h := by
    rcases h with ⟨h | h, hf⟩
    · exact ⟨.inl h, foElem_sigOf hf⟩
    · by_cases hi : i < top C
      · exact ⟨.inr (by rw [h]; exact (sigOf_elemKind_lt hi).symm), foElem_sigOf hf⟩
      · exact ⟨.inl (by rw [h, sig_elemKind_ge hi]), foElem_sigOf hf⟩
  quant i h := by
    have hi : i < top C := by
      by_contra hi
      rw [sig_quant_ge hi] at h
      cases h
    exact sigOf_elemKind_lt hi
  quantQ i h := by
    have hi : i < top C := by
      by_contra hi
      rw [sig_quant_ge hi] at h
      cases h
    rw [sigOf_quant_lt hi, h]
  funsAt f tps x h := by
    show ((C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps)).or (polyAt C f tps) = _
    rw [(hfa f tps x.1 x.2 (entryOf_mem h)).1, h, Option.none_or, Option.some_or]
  totalAt f tps h := by simp only [sigOf, h, Bool.or_true, Bool.true_or]
  funs f is x h := by rw [sigOf_funs, h, Option.some_or]
  total f is h := by rw [sigOf_total, h, Bool.true_or, Bool.true_or]
  fo i h := foElem_sigOf h
  unint f is x h := by rw [sigOf_unint, h, Option.some_or]
  lam _ _ _ _ := trivial
  tys _ _ := trivial
  keys _ _ _ h := keyTy_sigOf_of h
  keyBack _ N T0 hO _ := C.sig.keysK.at hO N T0
  erased _ h := by cases h

theorem sigOfN_extends (hfa : AtsOk C) :
    C.sig.sig.Extends (sigOf C).elemKind (fun f tps => (C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps))
      (fun f tps => C.sig.sig.total f [] || C.sig.sig.totalAt f tps) (sigOf C).quant
      (sigOf C).funs (sigOf C).flat (sigOf C).total (sigOf C).foElem (sigOf C).unint
      (sigOf C).lamTys (sigOf C).elemTys (sigOf C).keyTy where
  bag := (sigOf_extends hfa).bag
  quant := (sigOf_extends hfa).quant
  quantQ := (sigOf_extends hfa).quantQ
  funsAt f tps x h := by rw [(hfa f tps x.1 x.2 (entryOf_mem h)).1, h, Option.none_or]
  totalAt f tps h := by simp only [h, Bool.or_true]
  funs := (sigOf_extends hfa).funs
  total := (sigOf_extends hfa).total
  fo := (sigOf_extends hfa).fo
  unint := (sigOf_extends hfa).unint
  lam _ _ _ _ := trivial
  tys _ _ := trivial
  keys := (sigOf_extends hfa).keys
  keyBack := (sigOf_extends hfa).keyBack

/-- `sigOf C` extends `sigOfN C`. -/
theorem sigOfN_up : (sigOfN C).Extends (sigOf C).elemKind (sigOf C).funsAt (sigOf C).totalAt (sigOf C).quant
    (sigOf C).funs (sigOf C).flat (sigOf C).total (sigOf C).foElem (sigOf C).unint
      (sigOf C).lamTys (sigOf C).elemTys (sigOf C).keyTy (sigOf C).erased where
  bag i k h := h
  quant i _ := rfl
  quantQ i h := h
  funsAt f tps x h := by
    show ((C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps)).or _ = _
    change (C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps) = some x at h
    rw [h, Option.some_or]
  totalAt f tps h := by
    show (C.sig.sig.total f [] || C.sig.sig.totalAt f tps || _) = true
    change (C.sig.sig.total f [] || C.sig.sig.totalAt f tps) = true at h
    rw [h, Bool.true_or]
  funs f is x h := h
  flat f is h := h
  total f is h := h
  fo i h := h
  unint f is x h := h
  lam _ _ _ _ := trivial
  tys _ h := h
  erased _ h := by cases h

theorem sigOf_grows (hfa : AtsOk C) : C.sig.sig.Grows (sigOf C) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, sigOf_extends hfa⟩

/-- `ArgTy` in a signature with the same kinds of elements, the same elements that quantifiers range over and
the same first-order kinds. -/
theorem argTy_sig {S S' : Sig} {N : Names} {Te : Nat → Ty → Prop} (hb : ∀ i k, BagKind S i k → BagKind S' i k)
    (hq : ∀ i, S.quant i = true → S'.quant i = true) (hp : S'.paramKind = S.paramKind)
    (hf : ∀ k, Fo S k → Fo S' k) (hs : ∀ t, Inox.Typing.PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] t →
      Inox.Typing.PureTy S'.sorts S'.ok (Inox.CallPred.Pred S'.calls) [] t)
    (hi : ∀ {t k}, S.inst [] t k → S.PCtorsOk → (∀ d, S.sorts N.wbag ≠ some d) →
      S'.inst [] t k ∧ S'.PCtorsOk ∧ ∀ d, S'.sorts N.wbag ≠ some d)
    (hkt : ∀ k t, S.keyTy Te k t → S'.keyTy Te k t)
    {t : Ty} {k : Kind} (h : ArgTy S N Te t k) : ArgTy S' N Te t k := by
  induction h with
  | elem h hq' hk => exact .elem h (hq _ hq') (hb _ _ hk)
  | refine _ ih => exact .refine ih
  | pure h hc he => rw [← hp]; exact .pure (hs _ h) hc he
  | inst h hc he hPc hw =>
    obtain ⟨h', hPc', hw'⟩ := hi h hPc hw
    exact .inst h' hc he hPc' hw'
  | bag _ hk hT ih => exact .bag ih (hb _ _ hk) hT
  | set _ hk hn ih => exact .set ih (hf _ hk) hn
  | map _ _ hk hn hm hkk ih iv => exact .map ih iv (hf _ hk) hn hm (hkt _ _ hkk)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir => exact .tupleCons ih ir

theorem erase_all_append_congr : ∀ {a a' b b' : List Ty}, erase_all a = erase_all a' → erase_all b = erase_all b' →
    erase_all (append_types a b) = erase_all (append_types a' b')
  | [], [], _, _, _, hb => by simpa only [append_types] using hb
  | [], _ :: _, _, _, ha, _ => by simp [erase_all] at ha
  | _ :: _, [], _, _, ha, _ => by simp [erase_all] at ha
  | t :: a, t' :: a', _, _, ha, hb => by
    simp only [erase_all, List.cons.injEq] at ha
    simp only [append_types, erase_all, ha.1, erase_all_append_congr ha.2 hb]

mutual
/-- Two substitutions that erase to the same types at the type parameters `xs` erase to the same types at a
type whose type parameters are among `xs`. -/
theorem erase_subst_agree {s s' : List Param} {xs : List Id}
    (h : ∀ a ∈ xs, erase (subst_type s (.TypeParameter a)) = erase (subst_type s' (.TypeParameter a))) :
    ∀ t : Ty, tpsIn xs t = true → erase (subst_type s t) = erase (subst_type s' t)
  | .TypeParameter a, ht => h a (by simpa [tpsIn] using ht)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TupleType ts, ht => by
    simp only [tpsIn] at ht; simp only [subst_type, erase, erase_subst_agreeL h ts ht]
  | .ADTType _ ts, ht => by
    simp only [tpsIn] at ht; simp only [subst_type, erase, erase_subst_agreeL h ts ht]
  | .SetType t, ht => by simp only [tpsIn] at ht; simp only [subst_type, erase, erase_subst_agree h t ht]
  | .BagType t, ht => by simp only [tpsIn] at ht; simp only [subst_type, erase, erase_subst_agree h t ht]
  | .RefinementType _ t _, ht => by simp only [tpsIn] at ht; simp only [subst_type]; exact erase_subst_agree h t ht
  | .MapType a b, ht => by
    simp only [tpsIn, Bool.and_eq_true] at ht
    simp only [subst_type, erase, erase_subst_agree h a ht.1, erase_subst_agree h b ht.2]
  | .FunctionType ts t, ht => by
    simp only [tpsIn, Bool.and_eq_true] at ht
    simp only [subst_type, erase, erase_subst_agreeL h ts ht.1, erase_subst_agree h t ht.2]
  | .PiType ps t, ht => by
    simp only [tpsIn, Bool.and_eq_true] at ht
    simp only [subst_type, erase, erase_subst_agreeP h ps ht.1, erase_subst_agree h t ht.2]
  | .SigmaType ps t, ht => by
    simp only [tpsIn, Bool.and_eq_true] at ht
    simp only [subst_type, erase]
    rw [erase_all_append_congr (erase_subst_agreeP h ps ht.1)
      (show erase_all [subst_type s t] = erase_all [subst_type s' t] by
        simp only [erase_all, erase_subst_agree h t ht.2])]
theorem erase_subst_agreeL {s s' : List Param} {xs : List Id}
    (h : ∀ a ∈ xs, erase (subst_type s (.TypeParameter a)) = erase (subst_type s' (.TypeParameter a))) :
    ∀ ts : List Ty, tpsInL xs ts = true → erase_all (subst_types s ts) = erase_all (subst_types s' ts)
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [tpsInL, Bool.and_eq_true] at ht
    simp only [subst_types, erase_all, erase_subst_agree h t ht.1, erase_subst_agreeL h ts ht.2]
theorem erase_subst_agreeP {s s' : List Param} {xs : List Id}
    (h : ∀ a ∈ xs, erase (subst_type s (.TypeParameter a)) = erase (subst_type s' (.TypeParameter a))) :
    ∀ ps : List Param, tpsInP xs ps = true → erase_all (subst_params s ps) = erase_all (subst_params s' ps)
  | [], _ => rfl
  | .Param _ t :: ps, ht => by
    simp only [tpsInP, Bool.and_eq_true] at ht
    simp only [subst_params, erase_all, erase_subst_agree h t ht.1, erase_subst_agreeP h ps ht.2]
end

/-- **The lambdas of a body whose lambdas are of `lamTyOk` keep under the substitution of an instance**: their
kinds, and the types of the parameters of those that are compared. Those of `lamArgsOk` (where `rel`) have, at
the instance, the kinds of the types that the substitution makes of the types of their parameters, and these are
of `ArgTy` from their kinds at the types of elements `Te'` where these pin the type parameters (`hpin`), and
where `Te'` is no type of elements that lambdas are checked at (`hrel`). -/
theorem lamTyOk_fits (hel : elemsOk C.plain = true) (xs : List Id) (rel : Bool) (us : List Ty)
    (Te Te' : Nat → Ty → Prop) {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop}
    (hlt : ∀ ts ks, lt Te ts ks → lamTyOk C xs rel ts ks = true)
    (hlt' : ∀ ts ks, lamTyOk C xs rel ts ks = true → lt Te' ts ks)
    (hrel : rel = true → ∀ ts ks, lt Te' ts ks)
    (hpin : rel = true → ∀ x ∈ xs,
      Te' (passCode C (erase (subst_type (zip_params xs us) (.TypeParameter x)))) (.TypeParameter x))
    (hun : rel = true → C.sig.cmpArgs ≠ [] → (∀ ks ∈ C.sig.cmpArgs, argKindsOk C ks = true) ∧
      ∀ u ∈ us, noBag C.names u = true ∧ paramTyOk C.sig u = true ∧ keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) u = true) :
    (instSub C xs us).FitsCmp C.names { sigOfN C with lamTys := lt } Te Te' := by
  intro ks ts hl _
  have h := hlt ts ks hl
  have hk := h
  simp only [lamTyOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hk
  rcases hk with hk | ⟨hr, hla⟩
  · have e : ks.map (instSub C xs us).kind = ks := by rw [← KSub.kinds_eq]; exact fixedKs_kind xs us ks hk.1
    rw [e]
    refine ⟨hlt' ts ks h, fun hc O hO T0 _ het _ tys tys' _ => ?_⟩
    have het : T0 = elemsAt C := het
    subst het
    obtain ⟨⟨⟨⟨hcl, hp⟩, hpt⟩, hkt⟩, hka⟩ := hk.2.resolve_left (by rw [show C.sig.sig.cmpArgs ks = true from hc]; simp)
    have ek : kindsOf (K_of C) ts = ks := by
      split at hp
      · next l hl => rw [pkinds_kind C ts l hl, kindsEq_eq hp]
      · cases hp
    rw [← ek] at hka
    have ha := argTy_resolved hO (elemsAt_erase hel)
      (KeysK.at keysK_sigOf hO C.names (elemsAt C)) (tysAt_nil (C := C) (Q := fun _ => false) hO C.names (fun _ h => by cases h))
      (argTys_of_kind hel ts hpt (keyOksC_sound hkt) hka).1
    rw [resolve_closed hO tys (.TupleType ts) (by simpa [closedTy] using hcl)]
    rw [Inox.Bridge.resolve_empty hO, ek] at ha
    simp only [erase, erase_all_erase_all] at ha ⊢
    exact argTy_sig (S := sigOf C) (S' := { sigOfN C with lamTys := lt }) (fun _ _ h => h) (fun _ h => h) rfl
      (fun _ h => h) (fun _ h => h)
      (fun h hPc hw => ⟨h, hPc, hw⟩) (fun _ _ h => h) ha
  · simp only [lamArgsOk, Bool.and_eq_true, Bool.not_eq_true'] at hla
    obtain ⟨⟨⟨⟨⟨-, htp⟩, hbg⟩, hpt⟩, hkt⟩, hkk⟩ := hla
    have ek : kindsOf (K_of C) ts = ks := by
      split at hkk
      · next l hl => rw [pkinds_kind C ts l hl, kindsEq_eq hkk]
      · cases hkk
    have hkm : ks.map (instSub C xs us).kind = kindsOf (K_of C) (subst_types (zip_params xs us) ts) := by
      rw [kindsOf_subst hel xs us ts (bagsInL_sound hel xs ts hbg), ek]
    refine ⟨hrel hr ts _, fun hc O hO T0 _ het _ tys tys' hT => ?_⟩
    have het : T0 = elemsAt C := het
    subst het
    have hc' : C.sig.sig.cmpArgs (ks.map (instSub C xs us).kind) = true := hc
    have hne : C.sig.cmpArgs ≠ [] := fun e => by simp [CSig.sig, e] at hc'
    obtain ⟨hcmp, hu⟩ := hun hr hne
    have hσ : ∀ x u, ctx_type (zip_params xs us) x = some u → paramTyOk C.sig u = true := fun _ u hx =>
      (hu u (ctx_type_zip_mem_of hx)).2.1
    have hnb : ∀ x u, ctx_type (zip_params xs us) x = some u → noBag C.names u = true := fun _ u hx =>
      (hu u (ctx_type_zip_mem_of hx)).1
    have hc2 : (sigOf C).cmpArgs (kindsOf (K_of C) (subst_types (zip_params xs us) ts)) = true := by
      rw [← hkm]; exact hc'
    have ha := argTyAt_of_kinds hel hcmp (paramTysOk_subst hσ ts hpt)
      (keyOkKs_subst_zip (fun _ _ => rfl) (fun u hu' => (hu u hu').2.2) (keyOksC_sound hkt)) hc2 O hO (elemsAt C) (elemsAt_erase hel) rfl
      (KeysK.at keysK_sigOf hO C.names (elemsAt C)) [] [] (tysAt_nil (C := C) (Q := fun _ => false) hO C.names (fun _ h => by cases h))
    rw [Inox.Bridge.resolve_empty hO] at ha
    have hag : erase (O.resolve tys (.TupleType ts)) = erase (subst_type (zip_params xs us) (.TupleType ts)) := by
      rw [← erase_subst_resolve hO tys (.TupleType ts)]
      exact erase_subst_agree (s := env_subst O tys) (s' := zip_params xs us) (fun a ha => by
          rw [erase_subst_resolve hO tys, hT.1 _ _ (hpin hr a ha),
            elemsAt_passCode (noBag_erase _ _ (noBag_subst hnb _ (by simp [noBag]))) (erase_erase _)])
        (.TupleType ts) (by simpa only [tpsIn] using htp)
    rw [hag, hkm]
    exact argTy_sig (S := sigOf C) (S' := { sigOfN C with lamTys := lt }) (fun _ _ h => h) (fun _ h => h) rfl
      (fun _ h => h) (fun _ h => h)
      (fun h hPc hw => ⟨h, hPc, hw⟩) (fun _ _ h => h) ha

/-! ## The functions of the instances -/

theorem lookup_zip_ksub (σ : KSub) : ∀ (ps : List Id) (ks : List Kind) (x : Id),
    (ps.zip (ks.map σ.kind)).lookup x = ((ps.zip ks).lookup x).map σ.kind
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, k :: ks, x => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup]
    split
    · rfl
    · exact lookup_zip_ksub σ ps ks x

theorem mem_resolve_all {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) {t : Ty} :
    ∀ {tps : List Ty}, t ∈ tps → O.resolve tys t ∈ O.resolve_all tys tps
  | [], h => by simp at h
  | u :: tps, h => by
    rw [hO.resolve_all]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_resolve_all hO tys h)

/-- The types of the elements of an instance at the types `us` of a function of the coverage with the type
parameters `xs`, whose entry at the elements of these has the scope `c`: the elements of the instance of those of
`c`, and, where the body of the function has elements of its type parameters (not `polyPlain`), the elements past
the coverage of the types that the instance binds them to (`passCode`), which pin the type parameters for the
lambdas whose parameters mention them (`lamArgsOk`). -/
def instTe (C : Coverage) (f : Id) (xs : List Id) (us : List Ty) (c : Scope) (j : Nat) (T : Ty) : Prop :=
  (∃ i, (i, T) ∈ c.types ∧ j = instBag C xs us i) ∨
    (polyPlain C f = false ∧ ∃ x ∈ xs, T = .TypeParameter x ∧
      j = passCode C (erase (subst_type (zip_params xs us) (.TypeParameter x))))

/-- At a pin of `instTe`, the type that the instance binds the type parameter to is that of its element. -/
theorem elemsAt_pin {xs : List Id} {us : List Ty} (hu : ∀ u ∈ us, noBag C.names u = true) (x : Id) :
    elemsAt C (passCode C (erase (subst_type (zip_params xs us) (.TypeParameter x)))) =
      erase (subst_type (zip_params xs us) (.TypeParameter x)) :=
  elemsAt_passCode (noBag_erase _ _ (noBag_subst (fun _ u hx => hu u (ctx_type_zip_mem_of hx)) _ (by simp [noBag])))
    (erase_erase _)

/-- **The body of an instance**: at types `us` that make types of `okTy` of the elements of its body,
the body of a function with type parameters is encoded at `sigOf C` with the kinds that `instSub` makes
of its entry at the elements of its type parameters, at the elements of `instTe`. Where the function isn't
`polyPlain` and the input compares functions, the types `us` have the type arguments of their sorts. -/
theorem polyInst_enc (hok : C.Ok) (hpo : polyOk C = true) (hfa : AtsOk C)
    {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope} {ps : List Id}
    {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs)
    {us : List Ty} (hsub : ∀ i T, TeOf c.types i T → SubOk C f xs us i)
    (hun : polyPlain C f = false → C.sig.cmpArgs ≠ [] →
      ∀ u ∈ us, noBag C.names u = true ∧ paramTyOk C.sig u = true ∧ keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) u = true)
    (hku : polyPlain C f = false → ∀ u ∈ us, keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) u = true) :
    Encodes C.names (sigOf C) (instTe C f xs us c)
      (C.sig.sig.total f js) (fun x => (ps.zip (ks.map (instSub C xs us).kind)).lookup x) body body'
      ((instSub C xs us).kind k) false := by
  have hel := polyOk_elems hpo
  have hD := hok.2.1
  simp only [defsCheck, bodiesCheck, Bool.and_eq_true] at hD
  have hall := List.all_eq_true.1 hD.1.1 _ (entryAt_mem hP.funs)
  simp only [hP.defs, hP.scope] at hall
  have hfits0 := instSub_fits hel hpo hfa hP hf hsub (fun hp hne u hu => (hun hp hne u hu).2.1) hku
  have hfits : (instSub C xs us).Fits C.names (sigOfN C) (TeOf c.types) (instTe C f xs us c) :=
    ⟨hfits0.closed, fun i T h => .inl (hfits0.te i T h), hfits0.bag, hfits0.funs, hfits0.total, hfits0.unint,
      hfits0.funsAt, hfits0.ctors, hfits0.pctors, hfits0.paramKind, hfits0.mergeTys, hfits0.noFn,
      fun k t h => KTy.mono (fun _ _ h => ⟨.inl h.1, h.2⟩) (hfits0.keyTy k t h)⟩
  have hΓ : ∀ x, (ps.zip (ks.map (instSub C xs us).kind)).lookup x =
      ((ps.zip ks).lookup x).map (instSub C xs us).kind := fun x => lookup_zip_ksub _ ps ks x
  rcases hP.noL with hL | ⟨hL, hcmp⟩
  · have he := Encodes.move (sigOfN_extends hfa) (encodesCheck_sound hall)
    have hs := Encodes.subst hfits false (fun h => by cases h) (fun _ => rfl) he
      ⟨.inr hP.noQ, hL.imp (fun h ks t _ _ => ⟨trivial, fun hc => by simp [CSig.sig, h] at hc⟩) id⟩ hΓ
    rw [Bool.and_false] at hs
    exact Encodes.move sigOfN_up hs
  · -- the lambdas of the body are of `lamTyOk`
    have hX : (lamSig C xs (!polyPlain C f) c.types).sig.Extends (sigOf C).elemKind
        (fun f tps => (C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps))
        (fun f tps => C.sig.sig.total f [] || C.sig.sig.totalAt f tps) (sigOf C).quant
        (sigOf C).funs (sigOf C).flat (sigOf C).total (sigOf C).foElem (sigOf C).unint
        (lamSig C xs (!polyPlain C f) c.types).sig.lamTys (sigOf C).elemTys (sigOf C).keyTy :=
      { bag := (sigOfN_extends hfa).bag, quant := (sigOfN_extends hfa).quant
        quantQ := (sigOfN_extends hfa).quantQ, funsAt := (sigOfN_extends hfa).funsAt
        totalAt := (sigOfN_extends hfa).totalAt, funs := (sigOfN_extends hfa).funs
        flat := (sigOfN_extends hfa).flat, total := (sigOfN_extends hfa).total
        fo := (sigOfN_extends hfa).fo, unint := (sigOfN_extends hfa).unint
        lam := fun _ _ _ h => h, tys := fun _ _ => trivial, keys := (sigOfN_extends hfa).keys
        keyBack := fun O N T0 hO h => (sigOfN_extends hfa).keyBack O N T0 hO h }
    have hU : Sig.Extends { sigOfN C with lamTys := (lamSig C xs (!polyPlain C f) c.types).sig.lamTys }
        (sigOf C).elemKind
        (sigOf C).funsAt (sigOf C).totalAt (sigOf C).quant (sigOf C).funs (sigOf C).flat (sigOf C).total
        (sigOf C).foElem (sigOf C).unint (sigOf C).lamTys (sigOf C).elemTys (sigOf C).keyTy (sigOf C).erased :=
      { bag := sigOfN_up.bag, quant := sigOfN_up.quant, quantQ := sigOfN_up.quantQ
        funsAt := sigOfN_up.funsAt, totalAt := sigOfN_up.totalAt, funs := sigOfN_up.funs
        flat := sigOfN_up.flat, total := sigOfN_up.total, fo := sigOfN_up.fo, unint := sigOfN_up.unint
        lam := fun _ _ _ _ => trivial, tys := fun _ h => h, erased := sigOfN_up.erased }
    have hF : (instSub C xs us).Fits C.names
        { sigOfN C with lamTys := (lamSig C xs (!polyPlain C f) c.types).sig.lamTys }
        (TeOf c.types) (instTe C f xs us c) :=
      ⟨hfits.closed, hfits.te, hfits.bag, hfits.funs, hfits.total, hfits.unint, hfits.funsAt, hfits.ctors,
        hfits.pctors, hfits.paramKind, hfits.mergeTys, (fun _ h => nomatch h), hfits.keyTy⟩
    have hpl : (!polyPlain C f) = true → polyPlain C f = false := fun h => by simpa using h
    -- the elements of an instance of a function that isn't `polyPlain` aren't those that lambdas are checked at
    have hrel : (!polyPlain C f) = true → ∀ ts ks,
        (lamSig C xs (!polyPlain C f) c.types).sig.lamTys (instTe C f xs us c) ts ks := by
      intro hr ts ks L p e he
      cases e
      obtain ⟨x, hx⟩ : ∃ x, x ∈ xs := by
        cases hxs : xs with
        | nil => exact absurd hxs (polyOf_some hf).1
        | cons x _ => exact ⟨x, List.mem_cons_self⟩
      have hm : instTe C f xs us c (passCode C (erase (subst_type (zip_params xs us) (.TypeParameter x))))
          (.TypeParameter x) := .inr ⟨hpl hr, x, hx, rfl, rfl⟩
      rw [he] at hm
      have hlt := (hP.types _ hm).1
      simp only [passCode] at hlt
      omega
    have hs := Encodes.subst hF false (fun h => by cases h) (fun _ => rfl) (Encodes.move hX hL)
      ⟨.inr hP.noQ, .inl (lamTyOk_fits hel xs _ us _ _ (fun ts ks h => h _ _ rfl rfl)
        (fun ts ks h L p e _ => by cases e; exact h) hrel
        (fun hr x hx => .inr ⟨hpl hr, x, hx, rfl, rfl⟩)
        (fun hr hne => ⟨hcmp, hun (hpl hr) hne⟩))⟩ hΓ
    rw [Bool.and_false] at hs
    exact Encodes.move hU hs

mutual
/-- A type parameter that a type of `paramsAll p` mentions is of `p`. -/
theorem paramsAll_mention {p : Id → Bool} {a : Id} :
    ∀ T : Ty, paramsAll p T = true → mentionsIn [a] T = true → p a = true
  | .TypeParameter b, h, hm => by
    simp only [mentionsIn, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hm
    subst hm; simpa [paramsAll] using h
  | .TupleType ts, h, hm | .ADTType _ ts, h, hm => by
    simp only [paramsAll, mentionsIn] at h hm; exact paramsAllL_mention ts h hm
  | .SetType t, h, hm | .BagType t, h, hm | .RefinementType _ t _, h, hm => by
    simp only [paramsAll, mentionsIn] at h hm; exact paramsAll_mention t h hm
  | .MapType t t', h, hm => by
    simp only [paramsAll, mentionsIn, Bool.and_eq_true, Bool.or_eq_true] at h hm
    rcases hm with hm | hm
    · exact paramsAll_mention t h.1 hm
    · exact paramsAll_mention t' h.2 hm
  | .FunctionType ts t, h, hm => by
    simp only [paramsAll, mentionsIn, Bool.and_eq_true, Bool.or_eq_true] at h hm
    rcases hm with hm | hm
    · exact paramsAllL_mention ts h.1 hm
    · exact paramsAll_mention t h.2 hm
  | .PiType _ _, h, _ | .SigmaType _ _, h, _ => by simp [paramsAll] at h
  | .IntegerType, _, hm | .BooleanType, _, hm | .UnitType, _, hm | .CharType, _, hm | .RealType, _, hm
  | .StringType, _, hm | .BVType _ _, _, hm | .FPType _ _, _, hm | .RoundingModeType, _, hm
  | .PropType, _, hm => by simp [mentionsIn] at hm
theorem paramsAllL_mention {p : Id → Bool} {a : Id} :
    ∀ ts : List Ty, paramsAllL p ts = true → mentionsInL [a] ts = true → p a = true
  | [], _, hm => by simp [mentionsInL] at hm
  | t :: ts, h, hm => by
    simp only [paramsAllL, mentionsInL, Bool.and_eq_true, Bool.or_eq_true] at h hm
    rcases hm with hm | hm
    · exact paramsAll_mention t h.1 hm
    · exact paramsAllL_mention ts h.2 hm
end

mutual
/-- A type parameter that a type whose type parameters are of `xs` mentions is of `xs`. -/
theorem tpsIn_mention {xs : List Id} {a : Id} : ∀ T : Ty, tpsIn xs T = true → mentionsIn [a] T = true → a ∈ xs
  | .TypeParameter b, h, hm => by
    simp only [mentionsIn, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hm
    subst hm; simpa [tpsIn] using h
  | .TupleType ts, h, hm | .ADTType _ ts, h, hm => by
    simp only [tpsIn, mentionsIn] at h hm; exact tpsInL_mention ts h hm
  | .SetType t, h, hm | .BagType t, h, hm | .RefinementType _ t _, h, hm => by
    simp only [tpsIn, mentionsIn] at h hm; exact tpsIn_mention t h hm
  | .MapType t t', h, hm => by
    simp only [tpsIn, mentionsIn, Bool.and_eq_true, Bool.or_eq_true] at h hm
    rcases hm with hm | hm
    · exact tpsIn_mention t h.1 hm
    · exact tpsIn_mention t' h.2 hm
  | .FunctionType ts t, h, hm => by
    simp only [tpsIn, mentionsIn, Bool.and_eq_true, Bool.or_eq_true] at h hm
    rcases hm with hm | hm
    · exact tpsInL_mention ts h.1 hm
    · exact tpsIn_mention t h.2 hm
  | .PiType ps t, h, hm | .SigmaType ps t, h, hm => by
    simp only [tpsIn, mentionsIn, Bool.and_eq_true, Bool.or_eq_true] at h hm
    rcases hm with hm | hm
    · exact tpsInP_mention ps h.1 hm
    · exact tpsIn_mention t h.2 hm
  | .IntegerType, _, hm | .BooleanType, _, hm | .UnitType, _, hm | .CharType, _, hm | .RealType, _, hm
  | .StringType, _, hm | .BVType _ _, _, hm | .FPType _ _, _, hm | .RoundingModeType, _, hm
  | .PropType, _, hm => by simp [mentionsIn] at hm
theorem tpsInL_mention {xs : List Id} {a : Id} : ∀ ts : List Ty, tpsInL xs ts = true → mentionsInL [a] ts = true →
    a ∈ xs
  | [], _, hm => by simp [mentionsInL] at hm
  | t :: ts, h, hm => by
    simp only [tpsInL, mentionsInL, Bool.and_eq_true, Bool.or_eq_true] at h hm
    rcases hm with hm | hm
    · exact tpsIn_mention t h.1 hm
    · exact tpsInL_mention ts h.2 hm
theorem tpsInP_mention {xs : List Id} {a : Id} : ∀ ps : List Param, tpsInP xs ps = true →
    mentionsInP [a] ps = true → a ∈ xs
  | [], _, hm => by simp [mentionsInP] at hm
  | .Param _ t :: ps, h, hm => by
    simp only [tpsInP, mentionsInP, Bool.and_eq_true, Bool.or_eq_true] at h hm
    rcases hm with hm | hm
    · exact tpsIn_mention t h.1 hm
    · exact tpsInP_mention ps h.2 hm
end

/-- `xs` zips the elements of `xs` with values, where they are as many as these. -/
theorem lookup_zip_some {α : Type} {a : Id} : ∀ (xs : List Id) {l : List α}, l.length = xs.length → a ∈ xs →
    ∃ b, (xs.zip l).lookup a = some b
  | [], _, _, h => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, b :: l, h, hm => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hx : a = x
    · subst hx; exact ⟨b, by simp⟩
    · have hb : (a == x) = false := by simp [hx]
      rw [hb]
      exact lookup_zip_some xs (by simpa using h) ((List.mem_cons.mp hm).resolve_left hx)

/-- A type parameter that `xs` binds, at its first occurrence, to an argument at an element of `Q`
resolves exactly, where the arguments are those of the elements `is` and exactly these at the
elements of `Q`. -/
theorem bind_lookup_exact {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} {Q : Nat → Bool}
    {T0 : Nat → Ty} (he : ∀ i, erase (T0 i) = T0 i) {a : Id} {y : Id} {t : Ty} {env : List TypeBinding} :
    ∀ (xs : List Id) (tps : List Ty) (is : List Nat), ResElems Q T0 is (O.resolve_all tys tps) →
      (xs.zip (is.map Q)).lookup a = some true →
      lookup_type (bind_types xs tps tys) a = some (.TypeBinding y t env) →
      erase (O.resolve tys t) = O.resolve tys t
  | [], _, _, _, hq, _ => by simp at hq
  | _ :: _, _, [], _, hq, _ => by simp at hq
  | _ :: _, [], _ :: _, _, _, hl => by simp [bind_types, lookup_type] at hl
  | x :: xs, t' :: ts, i :: is, hr, hq, hl => by
    rw [hO.resolve_all] at hr
    cases hr with
    | cons hu hr =>
    by_cases hax : a = x
    · subst hax
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, beq_self_eq_true,
        Option.some.injEq] at hq
      simp only [bind_types, lookup_type, dite_true, Option.some.injEq,
        TypeBinding.TypeBinding.injEq] at hl
      obtain ⟨-, rfl, rfl⟩ := hl
      rw [hu.2 hq, he]
    · have hb : (a == x) = false := by simp [hax]
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, hb] at hq
      simp only [bind_types, lookup_type, hax, dite_false] at hl
      exact bind_lookup_exact hO he xs ts is hr hq hl

/-- The types of `okTy` make the elements of an instance of `SubOk`, and so do any types without the
datatype of the encoder for a function of `polyPassed`. -/
theorem subOk_of (hel : elemsOk C.plain = true) {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind}
    {k : Kind} {c : Scope} {ps : List Id} {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body')
    (hf : polyOf C f = some xs) {us : List Ty}
    (hu : (∀ u ∈ us, okTy C u = true) ∨ (polyPassed C f = true ∧ ∀ u ∈ us, noBag C.names u = true))
    {i : Nat} {T : Ty} (h : (i, T) ∈ c.types) : SubOk C f xs us i := by
  obtain ⟨-, hT, he, hokT, hB⟩ := hP.types (i, T) h
  have hT' : T = elemsAt C i := hT
  subst hT'
  rcases hu with hu | ⟨hp, hn⟩
  · exact .inl (okTy_subst hel hB hokT hu)
  · cases hm : mentionsIn xs (elemsAt C i)
    · left
      have he' : erase (elemsAt C i) = elemsAt C i := he
      have hk' : okTy C (elemsAt C i) = true := hokT
      calc okTy C (erase (subst_type (zip_params xs us) (elemsAt C i)))
          = okTy C (elemsAt C i) := by rw [subst_unmentioned xs us _ hm, erase_erase, he']
        _ = true := hk'
    · right
      refine ⟨hp, ?_, ?_⟩
      · have hl : localPassed C f = true := by simp only [polyPassed, Bool.and_eq_true] at hp; exact hp.1
        simp only [localPassed, hf, hP.elems, hP.scope, List.all_eq_true] at hl
        have := hl (i, elemsAt C i) h
        simpa only [hm, Bool.not_true, Bool.false_or, Bool.not_eq_true'] using this
      · refine noBag_erase _ _ (noBag_subst (fun x u hx => hn u (ctx_type_zip_mem_of hx)) _ ?_)
        simp only [okTy, Bool.and_eq_true] at hokT
        exact hokT.1.1.1

/-- `polyInst_enc` at types `us` of `okTy`, or without the datatype of the encoder for a function of
`polyPassed`, and the types of the elements resolve to those of the elements of the instance. -/
theorem polyInst {O : Oracle} (hO : O.Sound) (hok : C.Ok) (hpo : polyOk C = true) (hfa : AtsOk C)
    {f : Id} {xs : List Id} {js : List Nat} {ks : List Kind} {k : Kind} {c : Scope} {ps : List Id}
    {body body' : Expr} (hP : PolyEntry C f xs js ks k c ps body body') (hf : polyOf C f = some xs)
    {Ps P : Program} {T0 : Nat → Ty} (hFs : C.FunsDefs O Ps P T0)
    {us : List Ty} (hu : (∀ u ∈ us, okTy C u = true) ∨ (polyPassed C f = true ∧ ∀ u ∈ us, noBag C.names u = true))
    (hue : ∀ u ∈ us, erase u = u)
    (hpt : polyPlain C f = false → C.sig.cmpArgs ≠ [] → ∀ u ∈ us, paramTyOk C.sig u = true ∧ keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) u = true)
    (hku : polyPlain C f = false → ∀ u ∈ us, keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) u = true) :
    FunIn f xs ps body Ps ∧ FunIn f xs ps body' P ∧
      Encodes C.names (sigOf C) (instTe C f xs us c)
        (C.sig.sig.total f js) (fun x => (ps.zip (ks.map (instSub C xs us).kind)).lookup x) body body'
        ((instSub C xs us).kind k) false ∧
      ∀ tys tps, O.resolve_all tys tps = us → ∀ j T, instTe C f xs us c j T →
        O.resolve (bind_types xs tps tys) T = elemsAt C j := by
  have hel := polyOk_elems hpo
  have hfit := polyOk_fit hpo
  have hnb : ∀ u ∈ us, noBag C.names u = true := fun u h => by
    rcases hu with hu | ⟨-, hu⟩
    · have hokT := hu u h
      simp only [okTy, Bool.and_eq_true] at hokT
      exact hokT.1.1.1
    · exact hu u h
  obtain ⟨i1, i2, -⟩ := hFs.1 f js ks k xs ps body body' c hP.funs hP.defs hP.scope
  refine ⟨i1, i2, polyInst_enc hok hpo hfa hP hf (fun i T h => subOk_of hel hP hf hu h)
    (fun hp hne u h => ⟨hnb u h, hpt hp hne u h⟩) hku, ?_⟩
  · rintro tys tps hr j T (⟨i, hi, rfl⟩ | ⟨-, x, -, rfl, rfl⟩)
    swap
    · have hE : ∀ t ∈ tps, erase (O.resolve tys t) = O.resolve tys t := fun t ht =>
        hue _ (hr ▸ mem_resolve_all hO tys ht)
      rw [resolve_bind_subst hO tys xs tps hE (.TypeParameter x) rfl, hr, elemsAt_pin hnb]
    obtain ⟨-, hT, he, -, -⟩ := hP.types (i, T) hi
    have hE : ∀ t ∈ tps, erase (O.resolve tys t) = O.resolve tys t := fun t ht =>
      hue _ (hr ▸ mem_resolve_all hO tys ht)
    rw [resolve_bind_subst hO tys xs tps hE T he, hr, elemsAt_instBag_nb hel hfit (subOk_of hel hP hf hu hi).noBag, ← hT]

mutual
/-- A type whose type parameters are among `xs` and that doesn't mention them has none. -/
theorem freeTP_of_tpsIn (xs : List Id) : ∀ t : Ty, tpsIn xs t = true → mentionsIn xs t = false → freeTP t = false
  | .TypeParameter _, h, hm => by simp [tpsIn, mentionsIn] at h hm; exact absurd h hm
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ | .PropType, _, _ => rfl
  | .TupleType ts, h, hm | .ADTType _ ts, h, hm => by
    simp only [tpsIn, mentionsIn] at h hm; simp only [freeTP, freeTPs_of_tpsIn xs ts h hm]
  | .SetType t, h, hm | .BagType t, h, hm | .RefinementType _ t _, h, hm => by
    simp only [tpsIn, mentionsIn] at h hm; simp only [freeTP, freeTP_of_tpsIn xs t h hm]
  | .MapType k v, h, hm => by
    simp only [tpsIn, mentionsIn, Bool.and_eq_true, Bool.or_eq_false_iff] at h hm
    simp only [freeTP, freeTP_of_tpsIn xs k h.1 hm.1, freeTP_of_tpsIn xs v h.2 hm.2, Bool.or_self]
  | .FunctionType ts t, h, hm => by
    simp only [tpsIn, mentionsIn, Bool.and_eq_true, Bool.or_eq_false_iff] at h hm
    simp only [freeTP, freeTPs_of_tpsIn xs ts h.1 hm.1, freeTP_of_tpsIn xs t h.2 hm.2, Bool.or_self]
  | .PiType ps t, h, hm | .SigmaType ps t, h, hm => by
    simp only [tpsIn, mentionsIn, Bool.and_eq_true, Bool.or_eq_false_iff] at h hm
    simp only [freeTP, freeTPP_of_tpsIn xs ps h.1 hm.1, freeTP_of_tpsIn xs t h.2 hm.2, Bool.or_self]
theorem freeTPs_of_tpsIn (xs : List Id) : ∀ ts : List Ty, tpsInL xs ts = true → mentionsInL xs ts = false →
    freeTPs ts = false
  | [], _, _ => rfl
  | t :: ts, h, hm => by
    simp only [tpsInL, mentionsInL, Bool.and_eq_true, Bool.or_eq_false_iff] at h hm
    simp only [freeTPs, freeTP_of_tpsIn xs t h.1 hm.1, freeTPs_of_tpsIn xs ts h.2 hm.2, Bool.or_self]
theorem freeTPP_of_tpsIn (xs : List Id) : ∀ ps : List Param, tpsInP xs ps = true → mentionsInP xs ps = false →
    freeTPP ps = false
  | [], _, _ => rfl
  | .Param _ t :: ps, h, hm => by
    simp only [tpsInP, mentionsInP, Bool.and_eq_true, Bool.or_eq_false_iff] at h hm
    simp only [freeTPP, freeTP_of_tpsIn xs t h.1 hm.1, freeTPP_of_tpsIn xs ps h.2 hm.2, Bool.or_self]
end

/-- The functions of `polyFuns` are what `Funs` asks of the functions of `sigOf C`: at arguments of
the types of the elements up to refinements, and exactly these at the elements that quantifiers range
over, the types of the elements of the instance resolve to theirs up to refinements, and exactly to
these at the elements that quantifiers range over (`polyQOk`). -/
theorem polyFuns_funs {O : Oracle} (hO : O.Sound) (hok : C.Ok) (hfa : AtsOk C)
    {Ps P : Program} {T0 : Nat → Ty} (hFs : C.FunsDefs O Ps P T0) {f : Id} {is : List Nat} {ks' : List Kind}
    {k' : Kind} (h : polyFuns C f is = some (ks', k')) :
    ∃ Tf tparams params body body', FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
      Encodes C.names (sigOf C) Tf ((sigOf C).total f is) (fun x => (params.zip ks').lookup x) body body' k'
        ((sigOf C).flat f is) ∧
      ∀ tys tps, ResElems (sigOf C).quant (elemsAt C) is (O.resolve_all tys tps) →
        (∀ i T, Tf i T → erase (O.resolve (bind_types tparams tps tys) T) = elemsAt C i) ∧
          ∀ i T, Tf i T → (sigOf C).quant i = true → O.resolve (bind_types tparams tps tys) T = elemsAt C i := by
  unfold polyFuns at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨⟨⟨hpo, hoa⟩, hcf⟩, hcu⟩, hq⟩, hat⟩ := hc
    have hel := polyOk_elems hpo
    have hfit := polyOk_fit hpo
    obtain ⟨xs, hf, hlen⟩ := polyEntry_length h
    rcases polyOk_gen hel hpo hf with hn | ⟨js, ks, k, c, ps, body, body', hP⟩
    · rw [polyEntry_none' hf hn] at h; cases h
    · simp only [polyEntry_eq hP hf, hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hu : (∀ u ∈ is.map (elemsAt C), okTy C u = true) ∨
          (polyPassed C f = true ∧ ∀ u ∈ is.map (elemsAt C), noBag C.names u = true) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, okArgs, List.all_eq_true] at hoa
        exact hoa
      have hue : ∀ u ∈ is.map (elemsAt C), erase u = u := fun u hu' => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu'
        exact elemsAt_erase_fit hfit i
      have hnbu : ∀ u ∈ is.map (elemsAt C), noBag C.names u = true := fun u h => by
        rcases hu with hu | ⟨-, hu⟩
        · have hokT := hu u h
          simp only [okTy, Bool.and_eq_true] at hokT
          exact hokT.1.1.1
        · exact hu u h
      obtain ⟨i1, i2, he, -⟩ := polyInst hO hok hpo hfa hP hf hFs hu hue
        (fun hp hne => argTysAt_params hat hp hne) (argTysAt_keys hat)
      have ht : (sigOf C).total f is = C.sig.sig.total f js := by
        have hct : C.sig.sig.total f is = false := by
          cases ht : C.sig.sig.total f is
          · rfl
          · rcases polyOk_total hpo ht with h' | h' <;> simp [hcf, hcu] at h'
        rw [sigOf_total, hct, Bool.false_or]
        simp only [polyFuns, hpo, hoa, hcf, hcu, hq, hat, Option.isNone_none, Bool.and_self, ↓reduceIte,
          polyEntry_eq hP hf, hlen, Option.isSome_some, Bool.true_and, polyTotal_eq hP hf,
          polyUnint_none (unintTParams_poly hpo hf), Option.isSome_none, Bool.false_and, Bool.or_false]
      have hfl : (sigOf C).flat f is = false := by
        show C.sig.sig.flat f is = false
        cases ht : C.sig.sig.flat f is
        · rfl
        · rcases polyOk_flat hpo ht with h' | h' <;> simp [hcf, hcu] at h'
      have herase : ∀ tys tps, ResElems (sigOf C).quant (elemsAt C) is (O.resolve_all tys tps) →
          ∀ i T, (i, T) ∈ c.types → erase (O.resolve (bind_types xs tps tys) T) =
            elemsAt C (instBag C xs (is.map (elemsAt C)) i) := by
        intro tys tps hr i T hi
        obtain ⟨-, hT, hE, hokT, hB⟩ := hP.types (i, T) hi
        rw [resolve_bind_erase hO tys xs tps T hE, hr.erase_all,
          elemsAt_instBag_nb hel hfit (subOk_of hel hP hf hu hi).noBag, ← hT]
      refine ⟨_, xs, ps, body, body', i1, i2, by rw [ht, hfl]; exact he, fun tys tps hr => ⟨?_, ?_⟩⟩
      · rintro j T (⟨i, hi, rfl⟩ | ⟨-, x, -, rfl, rfl⟩)
        · exact herase tys tps hr i T hi
        · rw [resolve_bind_erase hO tys xs tps (.TypeParameter x) rfl, hr.erase_all, elemsAt_pin hnbu]
      · rintro j T (⟨i, hi, rfl⟩ | ⟨-, x, -, rfl, rfl⟩) hqj
        swap
        · exact absurd hqj (by rw [show (sigOf C).quant = quantOf C from rfl, quantOf_passCode]; decide)
        obtain ⟨-, hT, hE, -, -⟩ := hP.types (i, T) hi
        have hT' : T = elemsAt C i := hT
        simp only [polyQOk, hf, hP.elems, hP.scope, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at hq
        rcases hq (i, T) hi with (h' | h') | hpa
        · exact absurd hqj (by rw [show (sigOf C).quant = quantOf C from rfl, h']; decide)
        · rw [instBag_unmentioned _ (by rw [← hT']; exact h'), resolve_bind_unmentioned hO _ xs tps T h']
          exact hT'
        · have e := resolve_bind_subst_of hO tys xs tps T hE fun a y t env hm hl => by
            have hax := mem_of_lookup_bind hO _ xs tps hl
            obtain ⟨b, hb⟩ := lookup_zip_some (l := is.map (quantOf C)) xs (by simpa using hlen) hax
            have h := paramsAll_mention T hpa hm
            rw [hb] at h
            cases b
            · simp at h
            · exact bind_lookup_exact hO (elemsAt_erase_fit hfit) xs tps is hr hb hl
          rw [← herase tys tps hr i T hi, e, erase_erase]
  · cases h

/-- The functions of `polyAt` are what `Funs` asks of the functions at type arguments of `sigOf C`. -/
theorem polyAt_funs {O : Oracle} (hO : O.Sound) (hok : C.Ok) (hfa : AtsOk C)
    {Ps P : Program} {T0 : Nat → Ty} (hFs : C.FunsDefs O Ps P T0) {f : Id} {tps : List Ty} {ks' : List Kind}
    {k' : Kind} (h : polyAt C f tps = some (ks', k')) :
    ∃ Tf tparams params body body', FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
      Encodes C.names (sigOf C) Tf ((sigOf C).totalAt f tps) (fun x => (params.zip ks').lookup x) body body' k'
        false ∧
      ∀ tys i T, Tf i T → O.resolve (bind_types tparams tps tys) T = elemsAt C i := by
  have hpa := h
  unfold polyAt at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hc
    obtain ⟨⟨hpo, hpl⟩, hat⟩ := hc
    obtain ⟨xs, hf, hlen⟩ := polyEntry_length h
    rcases polyOk_gen (polyOk_elems hpo) hpo hf with hn | ⟨js, ks, k, c, ps, body, body', hP⟩
    · rw [polyEntry_none' hf hn] at h; cases h
    · simp only [polyEntry_eq hP hf, hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨i1, i2, -⟩ := hFs.1 f js ks k xs ps body body' c hP.funs hP.defs hP.scope
      have he : Encodes C.names (sigOf C) (instTe C f xs (erase_all tps) c)
          (C.sig.sig.total f js) (fun x => (ps.zip (ks.map (instSub C xs (erase_all tps)).kind)).lookup x) body body'
          ((instSub C xs (erase_all tps)).kind k) false := by
        refine polyInst_enc hok hpo hfa hP hf (fun i T hi => ?_) (fun hnp hne u hu => ?_) (fun hnp u hu => ?_)
        rotate_right
        · obtain ⟨t, ht, rfl⟩ := Inox.QEquiv.mem_erase_all hu
          exact keyOkK_erase (argTysAt_keys hat hnp t ht)
        swap
        · have hpt := argTysAt_params hat hnp hne
          rcases hpl with (hpl | ⟨⟨-, hoa⟩, hte⟩) | ⟨⟨-, hte⟩, hnb⟩
          · rw [hpl] at hnp; cases hnp
          · have hokT := List.all_eq_true.1 hoa u hu
            simp only [okTy, Bool.and_eq_true] at hokT
            exact ⟨hokT.1.1.1, hpt u (by rwa [tysEq_eq hte] at hu)⟩
          · rw [tysEq_eq hte] at hu
            exact ⟨List.all_eq_true.1 hnb u hu, hpt u hu⟩
        obtain ⟨-, hT, hE, hokT, -⟩ := hP.types (i, T) hi
        rcases hpl with (hpl | ⟨⟨hfr, hoa⟩, -⟩) | ⟨⟨⟨hpp, -⟩, -⟩, hnb⟩
        · left
          have hm := polyPlain_sound hP hf hpl (i, T) hi
          have hT' : T = elemsAt C i := hT
          rw [← hT', subst_unmentioned xs _ T hm, erase_erase, hE]
          exact hT' ▸ hokT
        · exact .inl (okTy_subst (polyOk_elems hpo) (hT ▸ (hP.types (i, T) hi).2.2.2.2) (hT ▸ hokT)
            (List.all_eq_true.1 hoa))
        · refine subOk_of (polyOk_elems hpo) hP hf (.inr ⟨hpp, fun u hu => ?_⟩) hi
          obtain ⟨t, ht, rfl⟩ := Inox.QEquiv.mem_erase_all hu
          exact noBag_erase _ _ (List.all_eq_true.1 hnb t ht)
      have ht : (sigOf C).totalAt f tps = C.sig.sig.total f js := by
        have h1 : C.sig.sig.total f [] = false := by
          cases ht : C.sig.sig.total f []
          · rfl
          · rcases polyOk_total hpo ht with h' | h'
            · obtain ⟨⟨a, b⟩, h'⟩ := Option.isSome_iff_exists.1 h'
              obtain ⟨hl0, -⟩ := hP.others [] a b h'
              exact absurd (List.length_eq_zero_iff.1 hl0.symm) (polyOf_some hf).1
            · obtain ⟨⟨a, b⟩, h'⟩ := Option.isSome_iff_exists.1 h'
              rw [polyOk_unint hpo h'] at hf; cases hf
        have h2 : C.sig.sig.totalAt f tps = true → polyTotal C f = true := by
          simp only [CSig.sig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          rintro ⟨e, he, hef, -⟩
          have := polyOk_totalAt hpo e he
          rw [hef, hf] at this
          exact this.resolve_left (by simp)
        show (C.sig.sig.total f [] || C.sig.sig.totalAt f tps || ((polyAt C f tps).isSome && polyTotal C f)) = _
        rw [← polyTotal_eq hP hf, h1, hpa, Option.isSome_some, Bool.true_and, Bool.false_or]
        cases ht : C.sig.sig.totalAt f tps
        · rw [Bool.false_or]
        · rw [h2 ht, Bool.true_or]
      refine ⟨_, xs, ps, body, body', i1, i2, by rw [ht]; exact he, fun tys j T hT => ?_⟩
      rcases hpl with (hpl | ⟨⟨hfr, hoa⟩, hte⟩) | ⟨⟨⟨hpp, hfr⟩, hte⟩, hnb⟩
      · rcases hT with ⟨i, hi, rfl⟩ | ⟨hnp, -⟩
        swap
        · rw [hpl] at hnp; cases hnp
        obtain ⟨-, hT, -, -, -⟩ := hP.types (i, T) hi
        have hm := polyPlain_sound hP hf hpl (i, T) hi
        have hT' : T = elemsAt C i := hT
        rw [instBag_unmentioned _ (by rw [← hT']; exact hm), resolve_bind_unmentioned hO _ xs tps T hm]
        exact hT'
      · have hu : ∀ u ∈ erase_all tps, okTy C u = true := List.all_eq_true.1 hoa
        obtain ⟨-, -, -, hr⟩ := polyInst hO hok hpo hfa hP hf hFs (.inl hu) (mem_erase_all_erase tps)
          (fun hnp hne u hu' => argTysAt_params hat hnp hne u (by rwa [tysEq_eq hte] at hu'))
          (fun hnp u hu' => argTysAt_keys hat hnp u (by rwa [tysEq_eq hte] at hu'))
        have hE := tysEq_eq hte
        rw [hE] at hr hT
        exact hr tys tps (resolve_all_noTP hO tys tps hfr) j T hT
      · have hu : ∀ u ∈ erase_all tps, noBag C.names u = true := fun u hu => by
          obtain ⟨t, ht, rfl⟩ := Inox.QEquiv.mem_erase_all hu
          exact noBag_erase _ _ (List.all_eq_true.1 hnb t ht)
        obtain ⟨-, -, -, hr⟩ := polyInst hO hok hpo hfa hP hf hFs (.inr ⟨hpp, hu⟩) (mem_erase_all_erase tps)
          (fun hnp hne u hu' => argTysAt_params hat hnp hne u (by rwa [tysEq_eq hte] at hu'))
          (fun hnp u hu' => argTysAt_keys hat hnp u (by rwa [tysEq_eq hte] at hu'))
        have hE := tysEq_eq hte
        rw [hE] at hr hT
        exact hr tys tps (resolve_all_noTP hO tys tps hfr) j T hT
  · cases h

end Inox.BagInput
