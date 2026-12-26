/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CheckEquiv
public import Inox.Intended
import all Inox.Semantics

@[expose] public section


/-!
# Types without refinements

A type without refinements is what it resolves to: the substitution of the type parameters gives
its resolution (`subst_simple`), and two such types match exactly when they resolve to the same type
(`pair_resolve_eq`, `pair_of_resolve`).
-/

namespace Inox.Quotient
open Inox.Semantics
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## Closed type arguments -/

mutual
/-- The type has no refinement and no dependent type. -/
def simpleT : Ty → Bool
  | .TupleType ts | .ADTType _ ts => simpleA ts
  | .SetType t | .BagType t => simpleT t
  | .MapType t u => simpleT t && simpleT u
  | .FunctionType ts u => simpleA ts && simpleT u
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | _ => true
def simpleA : List Ty → Bool
  | [] => true
  | t :: ts => simpleT t && simpleA ts
end

section
variable {O : Oracle} (hO : O.SoundRest) (tys : List TypeBinding)
include hO

mutual
theorem subst_simple : ∀ t : Ty, simpleT t = true →
    subst_type (env_subst O tys) t = O.resolve tys t
  | .TypeParameter x, _ => by
    simp only [subst_type, QEquiv.ctx_type_env_subst']
    rw [Intended.soundRest_resolve_eq hO]
    cases hl : lookup_type tys x with
    | none => rw [Intended.resolveT_tp_none hl]; rfl
    | some b =>
      obtain ⟨_, u, uenv⟩ := b
      rw [Intended.resolveT_tp_some hl]; rfl
  | .TupleType ts, h => by
    rw [hO.resolve]; simp only [subst_type, substA_simple ts (by simpa only [simpleT] using h)]
  | .SetType u, h | .BagType u, h => by
    rw [hO.resolve]; simp only [subst_type, subst_simple u (by simpa only [simpleT] using h)]
  | .MapType u w, h => by
    simp only [simpleT, Bool.and_eq_true] at h
    rw [hO.resolve]; simp only [subst_type, subst_simple u h.1, subst_simple w h.2]
  | .FunctionType ts u, h => by
    simp only [simpleT, Bool.and_eq_true] at h
    rw [hO.resolve]; simp only [subst_type, substA_simple ts h.1, subst_simple u h.2]
  | .ADTType _ ts, h => by
    rw [hO.resolve]; simp only [subst_type, substA_simple ts (by simpa only [simpleT] using h)]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [simpleT] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; rfl
theorem substA_simple : ∀ ts : List Ty, simpleA ts = true →
    subst_types (env_subst O tys) ts = O.resolve_all tys ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    simp only [simpleA, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp only [subst_types, subst_simple t h.1, substA_simple ts h.2]
end

omit hO in
theorem resolve_nil (hO : O.SoundRest) (t : Ty) : O.resolve [] t = t := by
  rw [Intended.soundRest_resolve_eq hO, QEquiv.resolveT_nil]
omit hO in
theorem resolveAll_nil (hO : O.SoundRest) (ts : List Ty) : O.resolve_all [] ts = ts := by
  rw [Intended.soundRest_resolve_all_eq hO, QEquiv.resolveA_nil]

omit hO in
/-- The substitution of the type environment of a body. -/
theorem env_subst_closed (hO : O.SoundRest) : ∀ (xs : List Id) (θ : List Ty),
    env_subst O (bind_types xs θ []) = zip_params xs θ
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, t :: θ => by
    simp only [bind_types, env_subst, zip_params, resolve_nil hO, env_subst_closed hO xs θ]

end

section
open Inox.QEquiv Inox.Equivalent Inox.Semantics.Intended

/-! ## Types that match -/

/-- Matching types resolve to types without refinements alike. -/
theorem pair_simple_k : ∀ (n : Nat) (tys1 tys2 : List TypeBinding),
    sizeOf tys1 + sizeOf tys2 < n → ∀ m : Nat,
    (∀ (t u : Ty) rho ps, sizeOf t < m → pair_type tys1 tys2 rho t u = some ps →
      simpleT (resolveT tys1 t) = simpleT (resolveT tys2 u)) ∧
    (∀ (ts us : List Ty) rho ps, sizeOf ts < m → pair_types tys1 tys2 rho ts us = some ps →
      simpleA (resolveA tys1 ts) = simpleA (resolveA tys2 us))
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, 0 =>
    ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, tys1, tys2, hn, m + 1 => by
    have ihO : ∀ a b, sizeOf a + sizeOf b < n → ∀ t u ps, pair_type a b [] t u = some ps →
        simpleT (resolveT a t) = simpleT (resolveT b u) := fun a b h t u ps hp =>
      (pair_simple_k n a b h (sizeOf t + 1)).1 t u [] ps (Nat.lt_succ_self _) hp
    have ihI := pair_simple_k (n + 1) tys1 tys2 hn m
    refine ⟨?_, ?_⟩
    · intro t u rho ps ht hp
      rw [pair_type_unfold] at hp
      by_cases h1 : bound tys1 t = true
      · obtain ⟨x, rfl⟩ := bound_tp h1
        obtain ⟨a, t1, tenv, hl1⟩ := bound_iff.1 h1
        rw [ite_eq_left h1] at hp
        rw [resolveT_tp_some hl1]
        have s1 := Inox.Equivalent.lookup_type_size hl1
        by_cases h2 : bound tys2 u = true
        · obtain ⟨y, rfl⟩ := bound_tp h2
          obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
          have s2 := Inox.Equivalent.lookup_type_size hl2
          rw [ite_eq_left h2, bound_left_eq, hl1] at hp
          dsimp only at hp
          rw [bound_right_eq, hl2] at hp
          dsimp only at hp
          rw [resolveT_tp_some hl2]
          cases hq : pair_type tenv uenv [] t1 u1 with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
        · rw [ite_eq_right h2, unfold_left_eq, hl1] at hp
          dsimp only at hp
          cases hq : pair_type tenv tys2 [] t1 u with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
      · rw [ite_eq_right h1] at hp
        by_cases h2 : bound tys2 u = true
        · obtain ⟨y, rfl⟩ := bound_tp h2
          obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
          have s2 := Inox.Equivalent.lookup_type_size hl2
          rw [ite_eq_left h2, unfold_right_eq, hl2] at hp
          dsimp only at hp
          rw [resolveT_tp_some hl2]
          cases hq : pair_type tys1 uenv [] t u1 with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
        · rw [ite_eq_right h2] at hp
          cases t <;> cases u <;> simp only [pair_shape, reduceCtorEq] at hp
          case TypeParameter.TypeParameter x y =>
            have e := Equivalent.pairs_if_some hp
            simp only [decide_eq_true_eq] at e
            obtain ⟨e, -⟩ := e
            subst e
            rw [resolveT_tp_none (lookup_none_of_not_bound h1),
              resolveT_tp_none (lookup_none_of_not_bound h2)]
          all_goals simp only [resolveT, simpleT]
          all_goals (simp only [Ty.TupleType.sizeOf_spec, Ty.SetType.sizeOf_spec,
            Ty.BagType.sizeOf_spec, Ty.MapType.sizeOf_spec, Ty.FunctionType.sizeOf_spec,
            Ty.ADTType.sizeOf_spec] at ht)
          all_goals first
            | rw [ihI.1 _ _ _ _ (by omega) hp]
            | rw [ihI.2 _ _ _ _ (by omega) hp]
            | (obtain ⟨xs, ys, h1', h2', -⟩ := join_some hp
               first
               | (have e1 := (Equivalent.pairs_if_some h1').1
                  simp only [decide_eq_true_eq] at e1
                  subst e1
                  rw [ihI.2 _ _ _ _ (by omega) h2'])
               | rw [ihI.1 _ _ _ _ (by omega) h1', ihI.1 _ _ _ _ (by omega) h2']
               | rw [ihI.2 _ _ _ _ (by omega) h1', ihI.1 _ _ _ _ (by omega) h2'])
    · intro ts us rho ps ht hp
      cases ts with
      | nil => cases us with
        | nil => simp only [resolveA, simpleA]
        | cons _ _ => simp [pair_types] at hp
      | cons t ts => cases us with
        | nil => simp [pair_types] at hp
        | cons u us =>
          simp only [pair_types] at hp
          obtain ⟨xs, ys, h1, h2, -⟩ := join_some hp
          simp only [List.cons.sizeOf_spec] at ht
          simp only [resolveA, simpleA]
          rw [ihI.1 t u rho xs (by omega) h1, ihI.2 ts us rho ys (by omega) h2]

mutual
theorem erase_simple : ∀ t : Ty, simpleT t = true → erase t = t
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [simpleT] at h; simp only [erase, erase_simpleA ts h]
  | .SetType t, h | .BagType t, h => by
    simp only [simpleT] at h; simp only [erase, erase_simple t h]
  | .MapType t u, h => by
    simp only [simpleT, Bool.and_eq_true] at h
    simp only [erase, erase_simple t h.1, erase_simple u h.2]
  | .FunctionType ts u, h => by
    simp only [simpleT, Bool.and_eq_true] at h
    simp only [erase, erase_simpleA ts h.1, erase_simple u h.2]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [simpleT] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp only [erase]
theorem erase_simpleA : ∀ ts : List Ty, simpleA ts = true → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [simpleA, Bool.and_eq_true] at h
    simp only [erase_all, erase_simple t h.1, erase_simpleA ts h.2]
end

/-- A type that matches one that resolves to a type without refinements resolves to it too. -/
theorem pair_resolve_eq {ta tb : List TypeBinding} {rho ps : List IdPair} {t u : Ty}
    (h : pair_type ta tb rho t u = some ps) (hs : simpleT (resolveT ta t) = true) :
    resolveT tb u = resolveT ta t := by
  have h1 := (pair_simple_k _ ta tb (Nat.lt_succ_self _) _).1 t u rho ps (Nat.lt_succ_self _) h
  have h2 := (pair_resolve_k _ ta tb (Nat.lt_succ_self _) _).1 t u rho ps (Nat.lt_succ_self _) h
  rw [erase_simple _ hs, erase_simple _ (h1 ▸ hs)] at h2
  exact h2.symm

/-- The resolution of a type is that of its parameters. -/
theorem resolve_congr {ta tb : List TypeBinding}
    (h : ∀ x, resolveT ta (.TypeParameter x) = resolveT tb (.TypeParameter x)) :
    ∀ n : Nat, (∀ t : Ty, sizeOf t < n → resolveT ta t = resolveT tb t) ∧
      (∀ ts : List Ty, sizeOf ts < n → resolveA ta ts = resolveA tb ts) ∧
      ∀ ps : List Param, sizeOf ps < n → resolveP ta ps = resolveP tb ps
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨i1, i2, i3⟩ := resolve_congr h n
    refine ⟨fun t ht => ?_, fun ts ht => ?_, fun ps ht => ?_⟩
    · cases t <;> first
        | exact h _
        | (simp only [resolveT]; done)
        | (simp only [Ty.TupleType.sizeOf_spec, Ty.SetType.sizeOf_spec, Ty.BagType.sizeOf_spec,
            Ty.MapType.sizeOf_spec, Ty.FunctionType.sizeOf_spec, Ty.ADTType.sizeOf_spec,
            Ty.RefinementType.sizeOf_spec, Ty.PiType.sizeOf_spec, Ty.SigmaType.sizeOf_spec] at ht
           simp only [resolveT]
           first
           | rw [i1 _ (by omega), i1 _ (by omega)]
           | rw [i2 _ (by omega), i1 _ (by omega)]
           | rw [i3 _ (by omega), i1 _ (by omega)]
           | rw [i1 _ (by omega)]
           | rw [i2 _ (by omega)])
    · cases ts with
      | nil => simp only [resolveA]
      | cons t ts =>
        simp only [List.cons.sizeOf_spec] at ht
        simp only [resolveA]
        rw [i1 _ (by omega), i2 _ (by omega)]
    · cases ps with
      | nil => simp only [resolveP]
      | cons p ps =>
        obtain ⟨x, t⟩ := p
        simp only [List.cons.sizeOf_spec, Param.Param.sizeOf_spec] at ht
        simp only [resolveP]
        rw [i1 _ (by omega), i3 _ (by omega)]

theorem resolve_bind {x y : Id} {xs : List Id} {t : Ty} {ts : List Ty} {tys : List TypeBinding} :
    resolveT (bind_types (y :: xs) (t :: ts) tys) (.TypeParameter x) =
      if x = y then resolveT tys t else resolveT (bind_types xs ts tys) (.TypeParameter x) := by
  by_cases e : x = y
  · rw [resolveT_tp_some (a := y) (u := t) (uenv := tys) (by simp [bind_types, lookup_type, e])]
    simp [e]
  · simp only [e, ite_false]
    cases hl : lookup_type (bind_types xs ts tys) x with
    | none => rw [resolveT_tp_none hl, resolveT_tp_none (by simp [bind_types, lookup_type, e, hl])]
    | some b =>
      obtain ⟨z, u, uenv⟩ := b
      rw [resolveT_tp_some hl, resolveT_tp_some (by simp only [bind_types, lookup_type, e, dite_false]; exact hl)]

/-- Type arguments that match, where the first resolve to types without refinements, are of the
same types. -/
theorem bind_resolve {ta tb : List TypeBinding} {rho : List IdPair} {x : Id} :
    ∀ {xs : List Id} {ts us : List Ty} {ps : List IdPair}, pair_types ta tb rho ts us = some ps →
      (x ∈ xs → simpleT (resolveT (bind_types xs ts ta) (.TypeParameter x)) = true) →
      resolveT (bind_types xs us tb) (.TypeParameter x) =
        resolveT (bind_types xs ts ta) (.TypeParameter x)
  | [], _, _, _, _, _ => by simp only [bind_types, resolveT_nil]
  | _ :: _, [], [], _, _, _ => by simp only [bind_types, resolveT_nil]
  | _ :: _, [], _ :: _, _, h, _ => by simp [pair_types] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [pair_types] at h
  | y :: xs, t :: ts, u :: us, ps, h, hs => by
    simp only [pair_types] at h
    obtain ⟨as, bs, h1, h2, -⟩ := join_some h
    simp only [resolve_bind] at hs ⊢
    split
    · next e => simp only [e, ite_true] at hs; exact pair_resolve_eq h1 (hs (.head _))
    · next e =>
      simp only [e, ite_false] at hs
      exact bind_resolve h2 fun m => hs (.tail _ m)

theorem bind_simple {x : Id} : ∀ {xs : List Id} {θ : List Ty}, simpleA θ = true →
    simpleT (resolveT (bind_types xs θ []) (.TypeParameter x)) = true
  | [], _, _ | _ :: _, [], _ => by simp only [bind_types, resolveT_nil, simpleT]
  | y :: xs, t :: θ, h => by
    simp only [simpleA, Bool.and_eq_true] at h
    rw [resolve_bind]
    split
    · rw [resolveT_nil]; exact h.1
    · exact bind_simple h.2

theorem pair_params_eq {ta tb : List TypeBinding} : ∀ {as bs : List Param} {rho ps : List IdPair},
    pair_params ta tb rho as bs = some ps → simpleA (resolveA ta (param_types as)) = true →
      resolveA tb (param_types bs) = resolveA ta (param_types as)
  | [], [], _, _, _, _ => by simp only [param_types, resolveA]
  | [], .Param _ _ :: _, _, _, h, _ | .Param _ _ :: _, [], _, _, h, _ => by
    simp [pair_params] at h
  | .Param _ _ :: _, .Param _ _ :: _, _, _, h, hs => by
    simp only [pair_params] at h
    obtain ⟨_, _, h1, h2, -⟩ := join_some h
    simp only [param_types, resolveA, simpleA, Bool.and_eq_true] at hs ⊢
    rw [pair_resolve_eq h1 hs.1, pair_params_eq h2 hs.2]

/-- Two types that resolve to the same type without refinements match, and capture no variable. -/
theorem pair_of_resolve_k : ∀ (n : Nat) (ta tb : List TypeBinding), sizeOf ta + sizeOf tb < n →
    ∀ m : Nat,
    (∀ (t u : Ty) rho, sizeOf t < m → simpleT (resolveT ta t) = true →
      resolveT ta t = resolveT tb u → pair_type ta tb rho t u = some []) ∧
    (∀ (ts us : List Ty) rho, sizeOf ts < m → simpleA (resolveA ta ts) = true →
      resolveA ta ts = resolveA tb us → pair_types ta tb rho ts us = some [])
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, 0 =>
    ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, ta, tb, hn, m + 1 => by
    have ihO : ∀ a b, sizeOf a + sizeOf b < n → ∀ t u, simpleT (resolveT a t) = true →
        resolveT a t = resolveT b u → pair_type a b [] t u = some [] := fun a b h t u =>
      (pair_of_resolve_k n a b h (sizeOf t + 1)).1 t u [] (Nat.lt_succ_self _)
    have ihI := pair_of_resolve_k (n + 1) ta tb hn m
    refine ⟨?_, ?_⟩
    · intro t u rho ht hs he
      rw [pair_type_unfold]
      by_cases h1 : bound ta t = true
      · obtain ⟨x, rfl⟩ := bound_tp h1
        obtain ⟨a, t1, tenv, hl1⟩ := bound_iff.1 h1
        rw [ite_eq_left h1]
        rw [resolveT_tp_some hl1] at he hs
        have s1 := Inox.Equivalent.lookup_type_size hl1
        by_cases h2 : bound tb u = true
        · obtain ⟨y, rfl⟩ := bound_tp h2
          obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
          have s2 := Inox.Equivalent.lookup_type_size hl2
          rw [ite_eq_left h2, bound_left_eq, hl1]
          dsimp only
          rw [bound_right_eq, hl2]
          dsimp only
          rw [resolveT_tp_some hl2] at he
          rw [ihO _ _ (by omega) _ _ hs he]; rfl
        · rw [ite_eq_right h2, unfold_left_eq, hl1]
          dsimp only
          rw [ihO _ _ (by omega) _ _ hs he]; rfl
      · rw [ite_eq_right h1]
        by_cases h2 : bound tb u = true
        · obtain ⟨y, rfl⟩ := bound_tp h2
          obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
          have s2 := Inox.Equivalent.lookup_type_size hl2
          rw [ite_eq_left h2, unfold_right_eq, hl2]
          dsimp only
          rw [resolveT_tp_some hl2] at he
          rw [ihO _ _ (by omega) _ _ hs he]; rfl
        · rw [ite_eq_right h2]
          cases t
          case TypeParameter x =>
            rw [resolveT_tp_none (lookup_none_of_not_bound h1)] at he
            cases u
            case TypeParameter y =>
              rw [resolveT_tp_none (lookup_none_of_not_bound h2)] at he
              cases he; simp [pair_shape]
            all_goals simp only [resolveT, reduceCtorEq] at he
          all_goals
            cases u
            case TypeParameter y =>
              rw [resolveT_tp_none (lookup_none_of_not_bound h2)] at he
              simp only [resolveT, reduceCtorEq] at he
            all_goals simp only [resolveT, reduceCtorEq, Ty.TupleType.injEq, Ty.SetType.injEq,
              Ty.BagType.injEq, Ty.MapType.injEq, Ty.FunctionType.injEq, Ty.ADTType.injEq,
              Ty.BVType.injEq, Ty.FPType.injEq] at he
          all_goals simp only [resolveT, simpleT, Bool.and_eq_true, Bool.false_eq_true] at hs
          all_goals try simp only [Ty.TupleType.sizeOf_spec, Ty.SetType.sizeOf_spec,
            Ty.BagType.sizeOf_spec, Ty.MapType.sizeOf_spec, Ty.FunctionType.sizeOf_spec,
            Ty.ADTType.sizeOf_spec] at ht
          all_goals simp only [pair_shape]
          all_goals first
            | done
            | rw [ihI.1 _ _ _ (by omega) hs he]
            | rw [ihI.2 _ _ _ (by omega) hs he]
            | (rw [ihI.2 _ _ _ (by omega) hs he.2]; simp [he.1])
            | (rw [ihI.1 _ _ _ (by omega) hs.1 he.1, ihI.1 _ _ _ (by omega) hs.2 he.2]; simp)
            | (rw [ihI.2 _ _ _ (by omega) hs.1 he.1, ihI.1 _ _ _ (by omega) hs.2 he.2]; simp)
            | simp [he.1, he.2]
    · intro ts us rho ht hs he
      cases ts with
      | nil => cases us with
        | nil => simp [pair_types]
        | cons _ _ => simp [resolveA] at he
      | cons t ts => cases us with
        | nil => simp [resolveA] at he
        | cons u us =>
          simp only [List.cons.sizeOf_spec] at ht
          simp only [resolveA, simpleA, Bool.and_eq_true, List.cons.injEq] at hs he
          simp only [pair_types]
          rw [ihI.1 t u rho (by omega) hs.1 he.1, ihI.2 ts us rho (by omega) hs.2 he.2]; simp

theorem pair_of_resolve {ta tb : List TypeBinding} {t u : Ty} (rho : List IdPair)
    (hs : simpleT (resolveT ta t) = true) (he : resolveT ta t = resolveT tb u) :
    pair_type ta tb rho t u = some [] :=
  (pair_of_resolve_k _ ta tb (Nat.lt_succ_self _) _).1 t u rho (Nat.lt_succ_self _) hs he

end

end Inox.Quotient
