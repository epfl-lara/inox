/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ElemLow
public import Inox.Joined.FoEq
public import Inox.Joined.Stored
public import Inox.Joined.ValueRange
public import Inox.Joined.LamTREval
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
# The kinds of types are those of their values

A value is of a type that has a kind (`kA`) exactly when it is of the kind (`kA_has`, `kA_ofTy`),
where the constructors of the datatypes are of the kinds of the types of their fields (`KindsA`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)
open Inox.Encoded (IsPrim)

/-- A type without the refinements around it, and with a dependent tuple as the tuple of its
components. -/
def bareTy : Ty → Ty
  | .RefinementType _ T _ => bareTy T
  | .SigmaType ps U => .TupleType (param_types ps ++ [U])
  | T => T

theorem bareTy_ne (x : Id) (U : Ty) (p : Expr) : ∀ T : Ty, bareTy T ≠ .RefinementType x U p
  | .RefinementType _ T _ => by simpa only [bareTy] using bareTy_ne x U p T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [bareTy]

theorem bareTy_ne_sigma (ps : List Param) (U : Ty) : ∀ T : Ty, bareTy T ≠ .SigmaType ps U
  | .RefinementType _ T _ => by simpa only [bareTy] using bareTy_ne_sigma ps U T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [bareTy]

/-- `bareTy` keeps the erasure of the type. -/
theorem erase_bareTy : ∀ T : Ty, erase (bareTy T) = erase T
  | .RefinementType _ T _ => by rw [bareTy, erase_bareTy T, erase_refinement]
  | .SigmaType ps U => by rw [bareTy, erase_sigma, erase]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ => rfl

/-- `bareTy` keeps the kind of the type. -/
theorem kA_bareTy {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} : ∀ T : Ty, kA τ dom nm cg (bareTy T) = kA τ dom nm cg T
  | .RefinementType _ T _ => by simpa only [bareTy, kA] using kA_bareTy T
  | .SigmaType ps U => by rw [bareTy, kA_sigma]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ => rfl

/-- The values of a type are those of its `bareTy`. -/
theorem ofTy_bareTy {cs : List Constructor} {ss : List ADTSort} {v : Value} :
    ∀ {T : Ty}, OfTy cs ss (bareTy T) v ↔ OfTy cs ss T v
  | .RefinementType _ T _ => by
    rw [bareTy, ofTy_bareTy]
    exact ⟨.refine, fun h => by cases h with | refine h => exact h⟩
  | .SigmaType ps U => by
    have key : ∀ {fs gs : List Param} {vs : List Value}, fs.map paramTy = gs.map paramTy →
        OfTys cs ss fs vs → OfTys cs ss gs vs := by
      intro fs
      induction fs with
      | nil => intro gs vs he h; cases gs <;> cases he; exact h
      | cons f fs ih =>
        intro gs vs he h
        cases gs with
        | nil => cases he
        | cons g gs =>
          obtain ⟨f, T⟩ := f; obtain ⟨g, U⟩ := g
          simp only [List.map_cons, paramTy, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          cases h with | cons h hs => exact .cons h (ih he hs)
    have he : ((param_types ps ++ [U]).map (Param.Param "")).map paramTy =
        (ps ++ [Param.Param "" U]).map paramTy := by rw [map_paramTy, map_paramTy_sigma]
    rw [bareTy]
    exact ⟨fun h => by cases h with | tuple h => exact .sigma (key he h),
      fun h => by cases h with | sigma h => exact .tuple (key he.symm h)⟩
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ => Iff.rfl

/-- Distinct values that the semantics compares as values are pairwise different. -/
theorem nodup_of_distinct {xs : List Value} (h : prims_distinct xs = true)
    (hp : ∀ x ∈ xs, Inox.Simplified.eqPrim x = true) : xs.Nodup := by
  refine ((prims_distinct_iff xs).mp h).imp_of_mem fun {a b} ha _ hn => hn ?_
  have := hp a ha
  cases a <;> simp_all [Inox.Simplified.eqPrim, eq_prim]

/-- The constructors of the datatypes of `dom`, and no others, are in `T` of these datatypes, with
fields of the kinds of the types of their fields. -/
structure KindsA (cs : List Constructor) (ss : List ADTSort)
    (T : Id → List Ty → Option (Id × List LK)) (τ : List (Id × Id)) (dom : Id → List Ty → Bool)
    (nm : Id → List Ty → Id) (cg : Ty → Option Id) : Prop where
  srt : ∀ s tps, dom s tps = true → ∃ tparams inv eq,
    lookup_sort ss s = .Ok (.Sort s tparams inv eq) ∧ tparams.length = tps.length
  fwd : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
    ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks ∧
      T c (erase_all tps) = some (nm s tps, ks)
  bwd : ∀ s tps, dom s tps = true → ∀ c t ks, T c t = some (nm s tps, ks) →
    t = erase_all tps ∧ ∃ fs, lookup_ctor cs c = .Ok (.Constructor c s fs)
  era : ∀ s tps, dom s tps = true → ∀ c fs tparams inv eq,
    lookup_ctor cs c = .Ok (.Constructor c s fs) → lookup_sort ss s = .Ok (.Sort s tparams inv eq) →
      ∀ f T, Param.Param f T ∈ fs → erase (Inox.Simplified.substTy (tparams.zip tps) T) =
        erase (esubst (fun x => (tparams.zip tps).lookup x) T)

section
variable {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {cs : List Constructor} {ss : List ADTSort} {τ : List (Id × Id)} {dom : Id → List Ty → Bool}
  {nm : Id → List Ty → Id} {cg : Ty → Option Id}

theorem has_tuple_of {ks : List LK} {vs : List Value} (h : List.Forall₂ (Lowered.Has T Cd) ks vs) :
    Lowered.Has T Cd (.tuple ks) (.TupleV vs) := by
  induction h with
  | nil => exact .tupleNil
  | cons h _ ih => exact .tupleCons h ih

theorem has_tuple_all : ∀ {ks : List LK} {x : Value}, Lowered.Has T Cd (.tuple ks) x →
    ∃ vs, x = .TupleV vs ∧ List.Forall₂ (Lowered.Has T Cd) ks vs
  | [], _, h => by cases h; exact ⟨_, rfl, .nil⟩
  | _ :: _, _, h => by
    cases h with
    | tupleCons h hr =>
      obtain ⟨vs, he, hs⟩ := has_tuple_all hr
      cases he; exact ⟨_, rfl, .cons h hs⟩

theorem forall_ofTys : ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
    List.Forall₂ (OfTy cs ss) (fs.map paramTy) vs
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons h (forall_ofTys hr)

theorem ofTys_forall : ∀ {fs : List Param} {vs : List Value},
    List.Forall₂ (OfTy cs ss) (fs.map paramTy) vs → OfTys cs ss fs vs
  | [], _, h => by cases h; exact .nil
  | .Param _ _ :: _, _, h => by cases h with | cons h hr => exact .cons h (ofTys_forall hr)

/-- `H` holds of the parts of the values that it holds of, at the types of the parts: the components
of tuples, the elements of sets, the keys, the values and the defaults of maps, and the fields of
datatypes. -/
structure PartsH (cs : List Constructor) (ss : List ADTSort) (dom : Id → List Ty → Bool)
    (H : Ty → Value → Prop) : Prop where
  refine : ∀ {x T p v}, H (.RefinementType x T p) v → H T v
  sigma : ∀ {ps U v}, H (.SigmaType ps U) v → H (.TupleType (param_types ps ++ [U])) v
  tuple : ∀ {Ts vs}, H (.TupleType Ts) (.TupleV vs) →
    List.Forall₂ H Ts vs
  set : ∀ {A t xs}, H (.SetType A) (.SetV t xs) → ∀ x ∈ xs, H A x
  map : ∀ {A B k t es d}, H (.MapType A B) (.MapV k t es d) →
    (∀ a b, MapEntry.MapEntry a b ∈ es → H A a ∧ H B b) ∧ H B d
  adt : ∀ {s tps c t vs}, dom s tps = true → H (.ADTType s tps) (.ADTV c t vs) →
    List.Forall₂ H (fieldsAt cs ss s tps c) vs

theorem forall₂_both {α β : Type} {R S : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) (h' : List.Forall₂ S as bs) :
    List.Forall₂ (fun a b => R a b ∧ S a b) as bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => cases h' with | cons h1 h2 => exact .cons ⟨h, h1⟩ (ih h2)

/-- The parts of a value of two predicates are of both. -/
theorem PartsH.and {H H' : Ty → Value → Prop} (h : PartsH cs ss dom H) (h' : PartsH cs ss dom H') :
    PartsH cs ss dom fun T v => H T v ∧ H' T v where
  refine hv := ⟨h.refine hv.1, h'.refine hv.2⟩
  sigma hv := ⟨h.sigma hv.1, h'.sigma hv.2⟩
  tuple hv := forall₂_both (h.tuple hv.1) (h'.tuple hv.2)
  set hv x hx := ⟨h.set hv.1 x hx, h'.set hv.2 x hx⟩
  map hv := ⟨fun a b hm => ⟨⟨((h.map hv.1).1 a b hm).1, ((h'.map hv.2).1 a b hm).1⟩,
    ⟨((h.map hv.1).1 a b hm).2, ((h'.map hv.2).1 a b hm).2⟩⟩, (h.map hv.1).2, (h'.map hv.2).2⟩
  adt hd hv := forall₂_both (h.adt hd hv.1) (h'.adt hd hv.2)

theorem PartsH.bare {H : Ty → Value → Prop} (hH : PartsH cs ss dom H) {v : Value} :
    ∀ {T : Ty}, H T v → H (bareTy T) v
  | .RefinementType _ T _, h => by rw [bareTy]; exact hH.bare (hH.refine h)
  | .SigmaType _ _, h => hH.sigma h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h => h

/-- The values of a type that has a kind are of the kind, where the code kinds hold of the
function values of `H`, and `Cd.coll` of the sets and maps of `H`. -/
theorem kA_hasH {H : Ty → Value → Prop} (hH : PartsH cs ss dom H) (hT : KindsA cs ss T τ dom nm cg)
    (hC : ∀ F g ps b e, cg (erase F) = some g →
      H F (.ClosureV ps b e) → Cd g (.ClosureV ps b e))
    (hCd : ∀ s tps c vtps vs, OfTy cs ss (.ADTType s tps) (.ADTV c vtps vs) →
      Cd.data (.ADTV c vtps vs))
    (hcl : ∀ A x, OfTy cs ss A x → H A x → Cd.CollOf x) :
    ∀ (n : Nat) (x : Value) (A : Ty), sizeOf x < n → OfTy cs ss A x → H A x → ∀ {k : LK},
      kA τ dom nm cg A = some k → Lowered.Has T Cd k x
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, A, hsz, hx, hh, k, hk => by
    have hl : ∀ (Ts : List Ty) (ys : List Value) (ks : List LK), (∀ y ∈ ys, sizeOf y < n) →
        List.Forall₂ (OfTy cs ss) Ts ys → List.Forall₂ H Ts ys → kAs τ dom nm cg Ts = some ks →
        List.Forall₂ (Lowered.Has T Cd) ks ys := by
      intro Ts ys ks hs h hh
      induction h generalizing ks with
      | nil => intro h; cases h; exact .nil
      | @cons A y Ts ys h _ ih =>
        intro h1
        cases hh with | cons hh hhr =>
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        exact .cons (kA_hasH hH hT hC hCd hcl n y A (hs _ (.head _)) h hh hk1)
          (ih _ (fun z hz => hs z (.tail _ hz)) hhr hks)
    replace hx := ofTy_bareTy.mpr hx
    replace hh := hH.bare hh
    rw [← kA_bareTy] at hk
    have hne := fun x U p => bareTy_ne x U p A
    have hns := fun ps U => bareTy_ne_sigma ps U A
    generalize bareTy A = A at hx hh hk hne hns
    cases hx with
    | int => cases hk; exact .int _
    | bool => cases hk; exact .bool _
    | real h => cases hk; obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
    | str h => cases hk; exact .str h
    | char h => cases hk; exact .char h
    | unit => cases hk; exact .unit
    | rm => cases hk; exact .rm _
    | @bv s w x h =>
      simp only [kA] at hk
      split at hk <;> cases hk
      cases s <;> first | exact .bv h | exact .sbv h
    | fp h hc hf =>
      simp only [kA, hf, and_self, ite_true] at hk
      cases hk
      exact .fp h hc
    | tparam =>
      obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact .wrap _
    | refine => exact absurd rfl (hne _ _ _)
    | fn | pi =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact .code (hC _ g _ _ _ hg hh)
    | sigma => exact absurd rfl (hns _ _)
    | bag | prop => simp [kA] at hk
    | tuple h =>
      have hh := hH.tuple hh
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      have h := forall_ofTys h
      rw [map_paramTy] at h
      refine has_tuple_of (hl _ _ ks (fun y hy => ?_) h hh hks)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | @set A A' xs h he hn =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hk
      refine .mset (fun y hy => kA_hasH hH hT hC hCd hcl n y A ?_ (h y hy) (hH.set hh y hy) hkk) (fun T hT => by cases hT; exact he)
        (prims_distinct_ofTy h hn) (hcl _ _ (.set h he hn) hh)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    | @map A B A' B' es d h1 h2 hd hA hB hn =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hk1 hk2 =>
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
        have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      exact .mmap (fun a b hm => kA_hasH hH hT hC hCd hcl n a A (hs a b hm).1 (h1 a b hm) ((hH.map hh).1 a b hm).1 hk1)
        (fun a b hm => kA_hasH hH hT hC hCd hcl n b B (hs a b hm).2 (h2 a b hm)
          ((hH.map hh).1 a b hm).2 hk2)
        (kA_hasH hH hT hC hCd hcl n d B (by omega) hd (hH.map hh).2 hk2) (fun T hT => by cases hT; exact hA)
        (fun T hT => by cases hT; exact hB) (prims_distinct_ofTy (fun x hm => by
          obtain ⟨w, hw⟩ := entryKeys_mem hm; exact h1 x w hw) hn) (hcl _ _ (.map h1 h2 hd hA hB hn) hh)
    | @adt c s tps fs vs tparams inv eq hc hs hlen hvs vtps he =>
      subst he
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      obtain ⟨ks, hks, hK⟩ := hT.fwd s tps hd c fs hc
      refine .data hK (has_tuple_of (hl _ _ ks (fun y hy => ?_) (forall_ofTys hvs)
        (by simpa only [fieldsAt, hc, hs] using hH.adt hd hh)
        (by simpa only [fieldsAt, hc, hs] using hks)))
        (hCd _ _ _ _ _ (.adt hc hs hlen hvs rfl))
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega

/-- The parts of the values of a type are of the types of the parts. -/
theorem partsH_ofTy : PartsH cs ss dom (OfTy cs ss) where
  refine h := by cases h with | refine h => exact h
  sigma h := ofTy_bareTy.mpr h
  tuple h := by
    cases h with
    | tuple h =>
      have h := forall_ofTys h
      rwa [map_paramTy] at h
  set h := by cases h with | set h => exact h
  map h := by cases h with | map h1 h2 hd => exact ⟨fun a b hm => ⟨h1 a b hm, h2 a b hm⟩, hd⟩
  adt _ h := by
    cases h with
    | adt hc hs _ h => simpa only [fieldsAt, hc, hs] using forall_ofTys h

/-- The values of a type that has a kind are of the kind, where the code kinds hold of all function
values. -/
theorem kA_has (hT : KindsA cs ss T τ dom nm cg)
    (hC : ∀ F g ps b e, cg (erase F) = some g → Cd g (.ClosureV ps b e))
    (hCd : ∀ s tps c vtps vs, OfTy cs ss (.ADTType s tps) (.ADTV c vtps vs) →
      Cd.data (.ADTV c vtps vs)) (hcl : ∀ A x, OfTy cs ss A x → Cd.CollOf x)
    (n : Nat) (x : Value) (A : Ty) (hn : sizeOf x < n) (hx : OfTy cs ss A x) {k : LK}
    (hk : kA τ dom nm cg A = some k) : Lowered.Has T Cd k x :=
  kA_hasH partsH_ofTy hT (fun F g ps b e hg _ => hC F g ps b e hg) hCd (fun A x h _ => hcl A x h) n x A
    hn hx hx hk

/-- The values of the kind of a type are of the type. -/
theorem kA_ofTy (hT : KindsA cs ss T τ dom nm cg)
    (hC : ∀ T g v, cg T = some g → Cd g v → ∃ ps b e, v = .ClosureV ps b e) :
    ∀ (n : Nat) (x : Value) (A : Ty), sizeOf x < n → ∀ {k : LK}, kA τ dom nm cg A = some k →
      Lowered.Has T Cd k x → OfTy cs ss A x
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, A, hsz, k, hk, hx => by
    have hl : ∀ (ks : List LK) (ys : List Value) (Ts : List Ty), (∀ y ∈ ys, sizeOf y < n) →
        List.Forall₂ (Lowered.Has T Cd) ks ys → kAs τ dom nm cg Ts = some ks →
        List.Forall₂ (OfTy cs ss) Ts ys := by
      intro ks ys Ts hs h
      induction h generalizing Ts with
      | nil =>
        intro h
        cases Ts with
        | nil => exact .nil
        | cons => simp only [kAs] at h; split at h <;> cases h
      | @cons k y ks ys h _ ih =>
        intro h1
        cases Ts with
        | nil => cases h1
        | cons A Ts =>
          simp only [kAs] at h1
          split at h1 <;> cases h1
          next hk1 hks =>
          exact .cons (kA_ofTy hT hC n y A (hs _ (.head _)) hk1 h)
            (ih _ (fun z hz => hs z (.tail _ hz)) hks)
    rw [← ofTy_bareTy]
    rw [← kA_bareTy] at hk
    have hne := fun x U p => bareTy_ne x U p A
    have hns := fun ps U => bareTy_ne_sigma ps U A
    generalize bareTy A = A at hk hne hns ⊢
    cases A with
    | RefinementType => exact absurd rfl (hne _ _ _)
    | SigmaType => exact absurd rfl (hns _ _)
    | IntegerType => cases hk; cases hx; exact .int _
    | BooleanType => cases hk; cases hx; exact .bool _
    | UnitType => cases hk; cases hx; exact .unit
    | CharType => cases hk; cases hx with | char h => exact .char h
    | RealType => cases hk; cases hx with | real h => exact .real (rat_of_canon h.1 h.2)
    | StringType => cases hk; cases hx with | str h => exact .str h
    | RoundingModeType => cases hk; cases hx with | rm m => exact .rm m
    | BVType s w =>
      simp only [kA] at hk
      split at hk <;> cases hk
      cases s
      · cases hx with | bv h => exact .bv h
      · cases hx with | sbv h => exact .bv h
    | FPType e s =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hes => cases hx with | fp h hc => exact .fp h hc hes
    | TypeParameter a =>
      obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases hx; exact .tparam _ _
    | FunctionType _ _ =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases hx with
      | code h =>
        obtain ⟨_, _, _, rfl⟩ := hC _ _ _ hg h
        exact .fn
    | «PiType» _ _ =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases hx with
      | code h =>
        obtain ⟨_, _, _, rfl⟩ := hC _ _ _ hg h
        exact .pi
    | TupleType Ts =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨vs, rfl, hvs⟩ := has_tuple_all hx
      refine .tuple (ofTys_forall ?_)
      rw [map_paramTy]
      refine hl ks vs Ts (fun y hy => ?_) hvs hks
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | SetType A =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases hx with
      | mset h hA hn =>
        refine .set (fun y hy => kA_ofTy hT hC n y A ?_ hkk (h y hy)) (hA _ rfl)
          (nodup_of_distinct hn)
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.SetV.sizeOf_spec] at hsz
        omega
    | MapType A B =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hk1 hk2 =>
      cases hx with
      | @mmap _ _ _ _ _ _ es d h1 h2 hd hA hB hn =>
        simp only [Value.MapV.sizeOf_spec] at hsz
        have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
          have := List.sizeOf_lt_of_mem h
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          omega
        exact .map (fun a b hm => kA_ofTy hT hC n a A (hs a b hm).1 hk1 (h1 a b hm))
          (fun a b hm => kA_ofTy hT hC n b B (hs a b hm).2 hk2 (h2 a b hm))
          (kA_ofTy hT hC n d B (by omega) hk2 hd) (hA _ rfl) (hB _ rfl)
          (nodup_of_distinct (by simpa only [entryKeys, map_keys_eq] using hn))
    | ADTType s tps =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      cases hx with
      | @data _ c t ks vs hc h =>
        obtain ⟨rfl, fs, hlc⟩ := hT.bwd s tps hd c t ks hc
        obtain ⟨ks', hks, hK⟩ := hT.fwd s tps hd c fs hlc
        rw [hc] at hK; cases hK
        obtain ⟨tparams, inv, eq, hls, hlen⟩ := hT.srt s tps hd
        obtain ⟨_, he, hvs⟩ := has_tuple_all h
        cases he
        refine .adt hlc hls hlen (ofTys_forall ?_)
        have := hl ks vs _ (fun y hy => ?_) hvs hks
        · simpa only [fieldsAt, hlc, hls] using this
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.ADTV.sizeOf_spec] at hsz
        omega
    | _ => simp [kA] at hk

/-- The values of a type that has a kind are values of the type without its refinements. -/
theorem kA_valTy (hT : KindsA cs ss T τ dom nm cg) :
    ∀ (n : Nat) (x : Value) (A : Ty), sizeOf x < n → OfTy cs ss A x → ∀ {k : LK},
      kA τ dom nm cg A = some k → valTy cs ss (erase A) x = true
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, A, hsz, hx, k, hk => by
    have hl : ∀ (Ts : List Ty) (ys : List Value) (ks : List LK), (∀ y ∈ ys, sizeOf y < n) →
        List.Forall₂ (OfTy cs ss) Ts ys → kAs τ dom nm cg Ts = some ks →
        valTys cs ss (erase_all Ts) ys = true := by
      intro Ts ys ks hs h
      induction h generalizing ks with
      | nil => intro _; simp [erase_all, valTys]
      | @cons A y Ts ys h _ ih =>
        intro h1
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        simp only [erase_all, valTys, Bool.and_eq_true]
        exact ⟨kA_valTy hT n y A (hs _ (.head _)) h hk1, ih _ (fun z hz => hs z (.tail _ hz)) hks⟩
    rw [← erase_bareTy]
    replace hx := ofTy_bareTy.mpr hx
    rw [← kA_bareTy] at hk
    have hne := fun x U p => bareTy_ne x U p A
    have hns := fun ps U => bareTy_ne_sigma ps U A
    generalize bareTy A = A at hx hk hne hns ⊢
    have hvr := vr_of_ofTy hx
    cases hx with
    | int | bool | real | str | char | unit | rm | bv | fp | tparam => simp_all [erase, valTy, baseV]
    | refine => exact absurd rfl (hne _ _ _)
    | fn | pi => simp [erase, valTy]
    | sigma => exact absurd rfl (hns _ _)
    | bag | prop => simp [kA] at hk
    | tuple h =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      have h := forall_ofTys h
      rw [map_paramTy] at h
      simp only [erase, valTy]
      refine hl _ _ ks (fun y hy => ?_) h hks
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | @set A A' xs h he hn =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hk
      simp only [erase, valTy, Bool.and_eq_true]
      refine ⟨valAll_iff.mpr fun y hy => kA_valTy hT n y A ?_ (h y hy) hkk,
        storedOk_iff.mpr ⟨he.trans (erase_erase A).symm, prims_distinct_ofTy h hn⟩⟩
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    | @map A B A' B' es d h1 h2 hd hA hB hn =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hk1 hk2 =>
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
        have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      simp only [erase, valTy, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨valMap_iff.mpr fun e he => ?_, kA_valTy hT n d B (by omega) hd hk2⟩,
        storedOk_iff.mpr ⟨hA.trans (erase_erase A).symm,
          prims_distinct_ofTy (cs := cs) (ss := ss) (T := A) (fun k hm => ?_) hn⟩⟩,
        by simpa only [erase_erase] using hB⟩
      · obtain ⟨a, b⟩ := e
        exact ⟨kA_valTy hT n a A (hs a b he).1 (h1 a b he) hk1,
          kA_valTy hT n b B (hs a b he).2 (h2 a b he) hk2⟩
      · obtain ⟨w, hm⟩ := mem_keys.mp hm; exact h1 k w hm
    | @adt c s tps fs vs tparams inv eq hc hs hlen hvs vtps he =>
      subst he
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      obtain ⟨ks, hks, hK⟩ := hT.fwd s tps hd c fs hc
      have hF : ctorTys cs ss s tps c =
          some ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x)) := by
        simp [ctorTys, hc, hs, hlen]
      obtain ⟨Fs', hF', he'⟩ := ctorTys_erase hF
      simp only [erase, valTy, hF', he', decide_true, Bool.true_and]
      have he : ∀ ps : List Param, (∀ f T, Param.Param f T ∈ ps →
          erase (Inox.Simplified.substTy (tparams.zip tps) T) =
            erase (esubst (fun x => (tparams.zip tps).lookup x) T)) →
          erase_all ((param_types ps).map (esubst fun x => (tparams.zip tps).lookup x)) =
            erase_all ((substParams (tparams.zip tps) ps).map paramTy) := by
        intro ps
        induction ps with
        | nil => intro _; simp [param_types, substParams]
        | cons p ps ih =>
          obtain ⟨f, T⟩ := p
          intro h
          simp only [param_types, substParams, List.map_cons, paramTy, erase_all,
            h f T (.head _), ih fun f T hm => h f T (.tail _ hm)]
      rw [he fs (hT.era s tps hd c fs tparams inv eq hc hs)]
      refine hl _ _ ks (fun y hy => ?_) (forall_ofTys hvs)
        (by simpa only [fieldsAt, hc, hs] using hks)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega

end

end Inox.Joined
