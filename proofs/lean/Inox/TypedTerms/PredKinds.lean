/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingOf
public import Inox.Intended
public import Inox.Lowered.Eval
public import Inox.PrimsDistinct
public import Inox.Lowered.Values
import all Inox.Semantics

@[expose] public section


/-!
# The kinds of typed values

The lowering reads a variable at a kind, which says what its values are (`Has`) and how those of
the query relate to them (`VK`). A typed term gives less: a value of a type, and that the term holds
its lowering at the kind of the term, which may be the kind of any value.

- `hasK T k` checks that the values of the type `T` are of the kind `k`, by the unfolding of typing
  (`hasK_sound`);
- `relK k k'` checks that the lowerings of values of the kind `k'` at the kind `k` are their
  lowerings at the kind `k'` (`relK_sound`), where those at both have function values of codes
  that their dispatchers accept (`DCodes`);
- `bestK T k` gives the most precise kind that these find for a term of the type `T` and of the kind
  `k`, and `varK` is this kind where both checks accept it.

What they say of datatypes and of function values, whose kinds a link names, comes from the checks
`atomH` and `atomR` of these kinds, of which only `AtomsOk` matters.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

/-! ## The checks -/

/-- `f` holds of the elements of two lists, position by position, which are as many. -/
def all2 {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && all2 f as bs
  | _, _ => false

/-- The type `T`, in the type environment `tenv`, is of the erasure `A` of a kind (`StoredAt`). -/
def storedIn (tenv : List TypeBinding) (A : Option Ty) (T : Ty) : Bool :=
  A.isNone || optTyEq (some (erase (Intended.resolveT tenv T))) A

/-- The values of the type `T`, in the type environment `tenv`, are of the kind `k`. -/
def hasK (atomH : List TypeBinding → Ty → LK → Bool) :
    Nat → List TypeBinding → Ty → LK → Bool
  | 0, _, _, k => (k matches .any)
  | n + 1, tenv, T, k => (k matches .any) || match T with
    | .RefinementType _ U _ => hasK atomH n tenv U k
    | .TypeParameter x => match lookup_type tenv x with
      | some (.TypeBinding _ U uenv) => hasK atomH n uenv U k
      | none => match k with
        | .prim => true
        | .wrap w => w.1 == x
        | _ => false
    | .IntegerType => (k matches .int | .prim)
    | .BooleanType => (k matches .bool | .prim)
    | .RealType => (k matches .real | .prim)
    | .StringType => (k matches .str | .prim)
    | .CharType => (k matches .char | .prim)
    | .UnitType => (k matches .unit | .prim)
    | .RoundingModeType => (k matches .rm | .prim)
    | .BVType s w => match k with
      | .bv s' w' => decide (s = s' ∧ w = w' ∧ 0 < w)
      | .sbv w' => decide (s = true ∧ w = w' ∧ 0 < w)
      | .prim => true
      | _ => false
    | .FPType e s => match k with
      | .fp e' s' => decide (e = e' ∧ s = s')
      | .prim => true
      | _ => false
    | .TupleType Ts => match k with
      | .tuple ks | .tupd _ ks => all2 (hasK atomH n tenv) Ts ks
      | _ => false
    | .SigmaType ps U => match k with
      | .tuple ks | .tupd _ ks => all2 (hasK atomH n tenv) (param_types ps ++ [U]) ks
      | _ => false
    | .SetType U => match k with
      | .mset A e => hasK atomH n tenv U e && storedIn tenv A U
      | _ => false
    | .MapType U W => match k with
      | .mmap A B a b => hasK atomH n tenv U a && hasK atomH n tenv W b &&
          storedIn tenv A U && storedIn tenv B W
      | _ => false
    | T => atomH tenv T k

/-- The lowerings at the kind `k` of values of the kind `k'` are their lowerings at `k'`. -/
def relK (atomR : LK → Bool) : Nat → LK → LK → Bool
  | 0, _, _ => false
  | n + 1, k, k' => Sub k k' || match k' with
    | .tuple ks' => match k with
      | .tuple ks => all2 (relK atomR n) ks ks'
      | _ => Sub k .any && ks'.all (relK atomR n .any)
    | .data s => Sub k .any && atomR (.data s)
    | .code g => Sub k .any && atomR (.code g)
    | .mset _ e' => match k with
      | .mset _ e => relK atomR n e e'
      | _ => false
    | .mmap A' _ a' b' => match k with
      | .mmap A _ a b => (optTyEq A A' || A'.isNone) && Sub a a' && Sub b b' &&
        tabAtB A a == tabAtB A' a'
      | _ => false
    | k' => Sub k .any && k'.primLike

/-- The most precise kind of a term of the type `T` and of the kind `k`, where `atomC` gives those
to try for datatypes and functions. -/
def bestK (atomH : List TypeBinding → Ty → LK → Bool) (atomR : LK → Bool)
    (atomC : List TypeBinding → Ty → List LK) : Nat → List TypeBinding → Ty → LK → LK
  | 0, _, _, k => if Sub k .any then .any else k
  | n + 1, tenv, T, k => match T with
    | .RefinementType _ U _ => bestK atomH atomR atomC n tenv U k
    | .TypeParameter x => match lookup_type tenv x with
      | some (.TypeBinding _ U uenv) => bestK atomH atomR atomC n uenv U k
      | none => if Sub k .any then .prim else k
    | .IntegerType => if Sub k .any then .int else k
    | .BooleanType => if Sub k .any then .bool else k
    | .RealType => if Sub k .any then .real else k
    | .StringType => if Sub k .any then .str else k
    | .BVType s w => if Sub k .any then
        (if 0 < w then (match k with | .sbv _ => .sbv w | _ => .bv s w) else .prim)
      else k
    | .CharType | .UnitType | .RoundingModeType | .FPType _ _ => if Sub k .any then .prim else k
    | .TupleType Ts => .tuple (List.zipWith (bestK atomH atomR atomC n tenv) Ts (k.comps Ts.length))
    | .SigmaType ps U => .tuple (List.zipWith (bestK atomH atomR atomC n tenv)
        (param_types ps ++ [U]) (k.comps (ps.length + 1)))
    | .SetType U => match k with
      | .mset A e => .mset A (bestK atomH atomR atomC n tenv U e)
      | k => k
    | .MapType _ _ => k
    | T => if Sub k .any then
        ((k :: atomC tenv T).find? fun k' => atomH tenv T k' && relK atomR 1 k k').getD .any
      else k

/-- The kind at which the lowering reads a term of the type `T` and of the kind `k`. -/
def varK (atomH : List TypeBinding → Ty → LK → Bool) (atomR : LK → Bool)
    (atomC : List TypeBinding → Ty → List LK) (n : Nat) (tenv : List TypeBinding) (T : Ty)
    (k : LK) : Option LK :=
  let k' := bestK atomH atomR atomC n tenv T k
  if hasK atomH n tenv T k' && relK atomR (n + 1) k k' then some k'
  else if Sub k .any then some .any
  else none

/-! ## They are sound -/

/-- What the checks of the kinds of datatypes and of function values say: `atomH` of the values of
their types, and `atomR` that the lowerings of values of the kind at the kind of any value are
their lowerings at it; and `Cd.coll` holds of the elements of sets and the keys of maps that the
semantics finds distinct, as it does those of the values of types. -/
structure AtomsOk (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (N : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (CT : DCodes)
    (atomH : List TypeBinding → Ty → LK → Bool) (atomR : LK → Bool) : Prop where
  has : ∀ tenv T k, atomH tenv T k = true → ∀ bs v,
    O.has_type Ps (.Env tenv bs) v T = true → Has N Cd k v
  rel : ∀ k, atomR k = true → ∀ v w, Has N Cd k v → VK K C .any v w CT → VK K C k v w CT
  coll : Cd.DistColl O Ps

section Sound
variable {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {Ps : Program}
  {K : CMap} {C : Codes} {N : Id → List Ty → Option (Id × List LK)}
  {Cd : Vals} {CT : DCodes} {atomH : List TypeBinding → Ty → LK → Bool}
  {atomR : LK → Bool}

theorem pow2_toNat : ∀ (k : Nat) (w : Int), w.toNat = k → pow2 w = 2 ^ k
  | 0, w, hk => by rw [pow2, dite_eq_left (by omega)]; rfl
  | k + 1, w, hk => by
    rw [pow2, dite_eq_right (by omega), pow2_toNat k (w - 1) (by omega), Int.pow_succ,
      Int.mul_comm]

theorem has_tuple_of {f : Ty → LK → Bool} {Q : Ty → Value → Prop}
    (hf : ∀ T k, f T k = true → ∀ v, Q T v → Has N Cd k v) :
    ∀ {Ts : List Ty} {ks : List LK} {vs : List Value}, all2 f Ts ks = true →
      List.Forall₂ (fun v T => Q T v) vs Ts → Has N Cd (.tuple ks) (.TupleV vs)
  | [], [], _, _, .nil => .tupleNil
  | _ :: _, _ :: _, _, h, .cons h1 hs => by
    simp only [all2, Bool.and_eq_true] at h
    exact .tupleCons (hf _ _ h.1 _ h1) (has_tuple_of hf h.2 hs)
  | _ :: _, [], _, h, _ | [], _ :: _, _, h, _ => by simp [all2] at h

theorem sigmaTyped_forall {tenv : List TypeBinding} : ∀ {bs : List Binding} {vs : List Value}
    {ps : List Param} {U : Ty}, SigmaTyped O Ps (.Env tenv bs) vs ps U →
      List.Forall₂ (fun v T => ∃ bs, O.has_type Ps (.Env tenv bs) v T = true) vs
        (param_types ps ++ [U])
  | bs, [v], [], U, h => .cons ⟨bs, h⟩ .nil
  | bs, v :: vs, .Param x t :: ps, U, h => by
    simp only [SigmaTyped] at h
    exact .cons ⟨bs, h.1⟩ (sigmaTyped_forall (by simpa only [env_bind] using h.2))
  | _, [], [], _, h | _, [], .Param _ _ :: _, _, h | _, _ :: _ :: _, [], _, h => by
    simp [SigmaTyped] at h

theorem mem_map_keys : ∀ {xs : List MapEntry} {a : Value}, a ∈ map_keys xs →
    ∃ b, MapEntry.MapEntry a b ∈ xs
  | .MapEntry a' b :: xs, a, h => by
    simp only [map_keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, .head _⟩
    · obtain ⟨b, hb⟩ := mem_map_keys h; exact ⟨b, .tail _ hb⟩

theorem forall₂_lt {Q : Value → Ty → Prop} {m : Nat} : ∀ {vs : List Value} {Ts : List Ty},
    List.Forall₂ Q vs Ts → (∀ v ∈ vs, sizeOf v < m) →
      List.Forall₂ (fun v T => Q v T ∧ sizeOf v < m) vs Ts
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hm => .cons ⟨h, hm _ (.head _)⟩ (forall₂_lt hs fun v hv => hm v (.tail _ hv))

theorem entry_lt {a b : Value} {xs : List MapEntry} (h : MapEntry.MapEntry a b ∈ xs) :
    sizeOf a < sizeOf xs ∧ sizeOf b < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  simp only [MapEntry.MapEntry.sizeOf_spec] at this
  omega

include hO hTW in
/-- The values of a type are of the kinds that `hasK` accepts for it, where those of the types of
datatypes and functions, of sizes below `m`, are of those that `atomH` accepts. -/
theorem hasK_sound {m : Nat} (hc : Cd.DistColl O Ps) (hA : ∀ tenv T k, atomH tenv T k = true → ∀ bs v, sizeOf v < m →
      O.has_type Ps (.Env tenv bs) v T = true → Has N Cd k v) :
    ∀ (n : Nat) {tenv : List TypeBinding} {T : Ty} {k : LK}, hasK atomH n tenv T k = true →
      ∀ {bs : List Binding} {v : Value}, sizeOf v < m →
        O.has_type Ps (.Env tenv bs) v T = true → Has N Cd k v
  | 0, _, _, k, h, _, _, _, _ => by
    simp only [hasK] at h
    cases k <;> first | exact .any _ | simp at h
  | n + 1, tenv, T, k, h, bs, v, hm, hv => by
    have ih : ∀ {tenv : List TypeBinding} {T : Ty} {k : LK}, hasK atomH n tenv T k = true →
      ∀ {bs : List Binding} {v : Value}, sizeOf v < m →
        O.has_type Ps (.Env tenv bs) v T = true → Has N Cd k v :=
      hasK_sound hc hA n
    have hres : ∀ {b U : Ty}, erase b = erase (O.resolve tenv U) →
        ∀ {A : Option Ty}, storedIn tenv A U = true → StoredAt A b := by
      intro b U hb A he B hA
      subst hA
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at hb
      simp only [storedIn, Option.isNone_some, Bool.false_or] at he
      exact hb.trans (Option.some.inj (optTyEq_eq he))
    simp only [hasK, Bool.or_eq_true] at h
    rcases h with h | h
    · cases k <;> first | exact .any _ | simp at h
    split at h
    · exact ih h hm ((has_type_ref hO hTW).mp hv).1
    · split at h
      · next hl => exact ih h hm ((has_type_tparam_bound hO hTW
          (env := .Env tenv bs) hl).mp hv)
      · next hl =>
        obtain ⟨i, rfl⟩ := (has_type_tparam_free hO hTW (env := .Env tenv bs) hl).mp hv
        cases k <;> first | exact .prim rfl | (simp only [beq_iff_eq] at h; exact h ▸ .wrap _) | simp at h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      cases k <;> first | exact .int _ | exact .prim rfl | simp at h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      cases k <;> first | exact .bool _ | exact .prim rfl | simp at h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      cases k <;> first | exact .real hv | exact .prim rfl | simp at h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      cases k <;> first | exact .str (valid_chars_mem hv) | exact .prim rfl | simp at h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      cases k <;> first | exact .char hv | exact .prim rfl | simp at h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      cases k <;> first | exact .unit | exact .prim rfl | simp at h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      cases k <;> first | exact .rm _ | exact .prim rfl | simp at h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := hv
      split at h
      · obtain ⟨rfl, rfl, h0⟩ := of_decide_eq_true h
        exact .bv ⟨h0, h1, by rw [← pow2_toNat _ _ rfl]; exact h2⟩
      · obtain ⟨rfl, rfl, h0⟩ := of_decide_eq_true h
        exact .sbv ⟨h0, h1, by rw [← pow2_toNat _ _ rfl]; exact h2⟩
      · exact .prim rfl
      · cases h
    · have hv := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at hv
      obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := hv
      split at h
      · obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
        exact .fp ⟨h1, by rw [← pow2_toNat _ _ rfl]; exact h2⟩ h3.symm
      · exact .prim rfl
      · cases h
    · obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
      have hlt : ∀ v ∈ vs, sizeOf v < m := fun v hv => by
        have := List.sizeOf_lt_of_mem hv
        simp only [Value.TupleV.sizeOf_spec] at hm
        omega
      split at h
      · exact has_tuple_of (Q := fun T v => O.has_type Ps (.Env tenv bs) v T = true ∧ sizeOf v < m)
          (fun T k hk v hv => ih hk hv.2 hv.1) h (forall₂_lt hvs hlt)
      · exact .tupd (has_tuple_of
          (Q := fun T v => O.has_type Ps (.Env tenv bs) v T = true ∧ sizeOf v < m)
          (fun T k hk v hv => ih hk hv.2 hv.1) h (forall₂_lt hvs hlt))
      · cases h
    · obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hv
      have hlt : ∀ v ∈ vs, sizeOf v < m := fun v hv => by
        have := List.sizeOf_lt_of_mem hv
        simp only [Value.TupleV.sizeOf_spec] at hm
        omega
      split at h
      · exact has_tuple_of
          (Q := fun T v => (∃ bs, O.has_type Ps (.Env tenv bs) v T = true) ∧ sizeOf v < m)
          (fun T k hk v ⟨⟨_, hv⟩, hl⟩ => ih hk hl hv) h (forall₂_lt (sigmaTyped_forall hvs) hlt)
      · exact .tupd (has_tuple_of
          (Q := fun T v => (∃ bs, O.has_type Ps (.Env tenv bs) v T = true) ∧ sizeOf v < m)
          (fun T k hk v ⟨⟨_, hv⟩, hl⟩ => ih hk hl hv) h (forall₂_lt (sigmaTyped_forall hvs) hlt))
      · cases h
    · obtain ⟨b, xs, rfl, hb, hxs, fuel, hd⟩ := (has_type_set hO hTW).mp hv
      have hlt : ∀ v ∈ xs, sizeOf v < m := fun v hv => by
        have := List.sizeOf_lt_of_mem hv
        simp only [Value.SetV.sizeOf_spec] at hm
        omega
      split at h
      · simp only [Bool.and_eq_true] at h
        exact .mset (fun x hx => ih h.1 (hlt x hx) (hxs x hx)) (hres hb h.2)
          (prims_distinct_of_values hO.toSoundRest hd) (hc _ ⟨fuel, hd⟩)
      · cases h
    · obtain ⟨a, b, xs, d, rfl, ha, hb, hd, hxs, fuel, hds⟩ := (has_type_map hO hTW).mp hv
      have hld : sizeOf d < m := by simp only [Value.MapV.sizeOf_spec] at hm; omega
      have hlt : ∀ a b, MapEntry.MapEntry a b ∈ xs → sizeOf a < m ∧ sizeOf b < m :=
        fun a b hab => by
          have := entry_lt hab
          simp only [Value.MapV.sizeOf_spec] at hm
          omega
      split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        exact .mmap (fun a b hm => ih h1 (hlt a b hm).1 (hxs a b hm).1)
          (fun a b hm => ih h2 (hlt a b hm).2 (hxs a b hm).2) (ih h2 hld hd) (hres ha h3)
          (hres hb h4) (prims_distinct_of_values hO.toSoundRest hds) (hc _ ⟨fuel, hds⟩)
      · cases h
    · exact hA _ _ _ h _ _ hm hv

/-! ### The relations -/

/-- The components of a lowered tuple are the lowerings of its components, at their kinds. -/
theorem vks_of_tuple {ks : List LK} {vs : List Value} {w : Value}
    (h : VK K C (.tuple ks) (.TupleV vs) w CT) : ∃ ws, w = .TupleV ws ∧ VKs K C ks vs ws CT := by
  cases w <;> simp only [VK] at h
  exact ⟨_, rfl, h⟩

theorem vks_of {f : LK → LK → Bool} (hf : ∀ k k', f k k' = true → ∀ v w, Has N Cd k' v →
      VK K C k v w CT → VK K C k' v w CT) :
    ∀ {ks ks' : List LK} {vs ws : List Value}, all2 f ks ks' = true →
      Has N Cd (.tuple ks') (.TupleV vs) → VKs K C ks vs ws CT → VKs K C ks' vs ws CT
  | [], [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, h, hv, ⟨h1, h2⟩ => by
    simp only [all2, Bool.and_eq_true] at h
    cases hv with
    | tupleCons hv hvs => exact ⟨hf _ _ h.1 _ _ hv h1, vks_of hf h.2 hvs h2⟩
  | _ :: _, [], _, _, h, _, _ | [], _ :: _, _, _, h, _, _ => by simp [all2] at h

theorem vks_of_anyRs {f : LK → Bool} (hf : ∀ k', f k' = true → ∀ v w, Has N Cd k' v →
      VK K C .any v w CT → VK K C k' v w CT) :
    ∀ {ks' : List LK} {vs ws : List Value}, ks'.all f = true →
      Has N Cd (.tuple ks') (.TupleV vs) → AnyRs K C (fun k v v' => VK K C k v v' CT) vs ws → VKs K C ks' vs ws CT
  | [], _, _, _, .tupleNil, .nil => trivial
  | _ :: _, _, _, h, .tupleCons hv hvs, .cons h1 h2 => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨hf _ h.1 _ _ hv (vk_any.mpr h1), vks_of_anyRs hf h.2 hvs h2⟩

/-- The components of a tuple that is lowered at the kind of any value are so. -/
theorem anyRs_of_tuple {vs : List Value} {w : Value} (h : VK K C .any (.TupleV vs) w CT) :
    ∃ ws, w = .TupleV ws ∧ AnyRs K C (fun k v v' => VK K C k v v' CT) vs ws := by
  cases vk_any.mp h with
  | prim hp => simp [IsPrim] at hp
  | tuple hs => exact ⟨_, rfl, hs⟩
  | @kind k _ _ hk _ h =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    · cases vk_data.mp h
    all_goals exact h.elim

/-- The lowerings at a kind of values of a kind that `relK` accepts for it are their lowerings at
that kind. -/
theorem relK_sound (hA : AtomsOk O Ps K C N Cd CT atomH atomR) :
    ∀ (n : Nat) {k k' : LK}, relK atomR n k k' = true → ∀ {v w : Value}, Has N Cd k' v →
      VK K C k v w CT → VK K C k' v w CT
  | 0, _, _, h, _, _, _, _ => by simp [relK] at h
  | n + 1, k, k', h, v, w, hv, hw => by
    have ih : ∀ {k k' : LK}, relK atomR n k k' = true → ∀ {v w : Value}, Has N Cd k' v →
      VK K C k v w CT → VK K C k' v w CT := relK_sound hA n
    rw [relK.eq_def] at h
    dsimp only at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact vk_sub h hw
    split at h
    · next ks' =>
      have hvt : ∃ vs, v = .TupleV vs := by cases hv <;> exact ⟨_, rfl⟩
      obtain ⟨vs, rfl⟩ := hvt
      split at h
      · obtain ⟨ws, rfl, hvs⟩ := vks_of_tuple hw
        simp only [VK]
        exact vks_of (fun _ _ hk _ _ => ih hk) h hv hvs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨ws, rfl, hvs⟩ := anyRs_of_tuple (vk_sub h.1 hw)
        simp only [VK]
        exact vks_of_anyRs (fun _ hk _ _ => ih (k := .any) hk) h.2 hv hvs
    · simp only [Bool.and_eq_true] at h
      exact hA.rel _ h.2 _ _ hv (vk_sub h.1 hw)
    · simp only [Bool.and_eq_true] at h
      exact hA.rel _ h.2 _ _ hv (vk_sub h.1 hw)
    · split at h
      · cases hv with
        | mset hx _ _ =>
          cases w <;> try exact (hw : False).elim
          simp only [VK] at hw ⊢
          exact ⟨fun x hm => let ⟨x', hm', r⟩ := hw.1 x hm; ⟨x', hm', ih h (hx x hm) r⟩,
            fun x' hm' => let ⟨x, hm, r⟩ := hw.2 x' hm'; ⟨x, hm, ih h (hx x hm) r⟩⟩
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        cases v <;> cases w <;> try exact (hw : False).elim
        simp only [VK] at hw ⊢
        obtain ⟨_, hr, hw⟩ := hw
        cases hr with
        | leaf h => simp [isLeaf] at h
        | map h1 h2 =>
          exact ⟨_, .map h1 h2,
            ⟨CMap.keyTag_sub (by simpa using h.1.1.1) hw.1,
              mapLooks_sub h.1.1.2 (by simpa using h.2)
                (mapLooks_mono (fun _ _ => Own.vk_sub h.1.1.2) (fun _ _ => Own.vk_sub h.1.2) hw.2)⟩⟩
      · cases h
    · simp only [Bool.and_eq_true] at h
      rw [any_prim (vk_sub h.1 hw) (has_primLike h.2 hv)]
      exact vk_primLike h.2 hv

include hO hTW in
/-- A term of a type and of a kind is of the kind of `varK`, and holds the lowering of its value at
it. -/
theorem varK_sound (hA : AtomsOk O Ps K C N Cd CT atomH atomR)
    {atomC : List TypeBinding → Ty → List LK} {n : Nat} {tenv : List TypeBinding} {T : Ty}
    {k k' : LK} (h : varK atomH atomR atomC n tenv T k = some k') {bs : List Binding}
    {v w : Value} (hv : O.has_type Ps (.Env tenv bs) v T = true) (hw : VK K C k v w CT) :
    Has N Cd k' v ∧ VK K C k' v w CT := by
  simp only [varK] at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true] at hc
    have hh := hasK_sound hO hTW (m := sizeOf v + 1) hA.coll
      (fun tenv T k h bs v _ hv => hA.has tenv T k h bs v hv) n hc.1 (Nat.lt_succ_self _) hv
    exact ⟨hh, relK_sound hA _ hc.2 hh hw⟩
  · split at h
    · next hp => cases h; exact ⟨.any _, vk_sub hp hw⟩
    · cases h

end Sound

end Inox.TypedTerms
