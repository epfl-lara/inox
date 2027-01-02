/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DefCodes
public import Inox.Joined.KindClasses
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
# Values lowered with the codes of their function values

A value is lowered to a value of the query that holds an integer in the place of each function
value in it, in the components of tuples, in the fields of data, in sets and as the values of maps.
The typing symbol of a type that isn't itself one of functions reads such an integer as the code of
a function value at any type (`codesT`). `coded_csame` says that this is enough: values of a type `T`
that are lowered to one value, at any kinds, are of one class at `T`, where the integers of one of
them stand for its function values at the types of their places (`Coded`).

The one alternative is that such an integer is the code of no function value of the type of its
place, and the function value there is the default one of that type (`DfltIn`). It is one of the
value whose integers are known, and not of the other one: the default function value of a type is
of no other type (`dfltV_ty`), so that an integer that stands for it as the default one at another
type isn't the code of a function value of the type of its place.

Without function values the kinds and the codes say nothing: values of a first-order type that are
lowered to one value have one normal form (`low_canonD`), and those of a type of `ToldTy` are the
same (`low_eq`). The latter are built of scalars, tuples and data, also of sorts with an equality of
their own, whose classes hold one value each: the bags of the query are data of such a sort. No
value that Inox has for bags is lowered to one (`low_bag`), so that types of bags are of `ToldTy`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Classes
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program} {br : ByResults} {cd : Ty → Value → Int}

/-! ## The default function value of a type is of no other type -/

theorem erases_esubst {σ : List (Id × Ty)}
    (hσ : ∀ T : Ty, erase (esubst (fun y => σ.lookup y) T) = erase T) : ∀ Ts : List Ty,
      erase_all (Ts.map (esubst fun y => σ.lookup y)) = erase_all Ts
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, erase_all, hσ T, erases_esubst hσ Ts]

/-- The variables of `dfltN` of the context are of the type parameters. -/
def DfltCtxOk (Γ : List (Id × Ty)) (L : List Id) : Prop :=
  ∀ a ∈ L, ∀ T, ibVarTy Γ (dfltN a) = some T → erase T = .TypeParameter a

theorem dfltN_ne (a : Id) : dfltN a ≠ "$x" := fun h => by
  have := congrArg (fun s : String => s.toList.head?) h
  simp [dfltN, String.toList_append] at this

theorem dfltCtxOk_params {Γ : List (Id × Ty)} {L : List Id} (h : DfltCtxOk Γ L) (Ts Us : List Ty) :
    DfltCtxOk ((param_ids (Ts.map (.Param "$x"))).zip Us ++ Γ) L := by
  have : ∀ (Ts Us : List Ty) (x : Id), x ≠ "$x" →
      ibVarTy ((param_ids (Ts.map (.Param "$x"))).zip Us ++ Γ) x = ibVarTy Γ x := by
    intro Ts
    induction Ts with
    | nil => intro Us x _; simp [param_ids]
    | cons T Ts ih =>
      intro Us x hx
      cases Us with
      | nil => simp [param_ids]
      | cons U Us =>
        simp only [List.map_cons, param_ids, List.zip_cons_cons, List.cons_append, ibVarTy, hx, ite_false]
        exact ih Us x hx
  intro a ha T hT
  rw [this _ _ _ (dfltN_ne a)] at hT
  exact h a ha T hT

/-- The expressions of `dfltE` are of no other types, in any context whose types of the variables of
`dfltN` are the type parameters. -/
theorem dfltE_ty {cs : List Constructor} {ss : List ADTSort} {S : List (Id × Id)} {L : List Id}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    (hσ : ∀ T : Ty, erase (esubst (fun y => σ.lookup y) T) = erase T) :
    ∀ (n : Nat) {seen : List Ty} {T A : Ty} {e : Expr} {Γ : List (Id × Ty)}, DfltCtxOk Γ L →
      dfltE cs ss S L n seen T = some e → tcE cs ss GT σ Γ e = some A → A = erase T := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T A e Γ hΓ h ht
    have ihL : ∀ {seen : List Ty} {Ts As : List Ty} {es : List Expr},
        allSome (dfltE cs ss S L n seen) Ts = some es → tcL cs ss GT σ Γ es = some As →
          As = erase_all Ts := by
      intro seen Ts
      induction Ts with
      | nil => intro As es h ht; cases h; simp only [tcL, Option.some.injEq] at ht; simp [← ht, erase_all]
      | cons T Ts ihT =>
        intro As es h ht
        simp only [allSome] at h
        split at h
        · next e es he hes =>
          cases h
          simp only [tcL] at ht
          split at ht
          · next B Bs hB hBs => cases ht; simp only [erase_all, ih hΓ he hB, ihT hes hBs]
          · cases ht
        · cases h
    cases T <;> simp only [dfltE, Option.some.injEq, reduceCtorEq] at h
    case IntegerType | BooleanType | UnitType | RealType | RoundingModeType =>
      subst h; simp only [tcE, Option.some.injEq] at ht; simp [← ht, erase]
    case CharType | StringType | BVType | FPType =>
      subst h
      simp only [tcE, Option.ite_none_right_eq_some, Option.some.injEq] at ht
      simp [← ht.2, erase]
    case TypeParameter a =>
      split at h
      · next ha =>
        cases h
        simp only [tcE, Option.map_eq_some_iff] at ht
        obtain ⟨B, hB, rfl⟩ := ht
        simpa only [erase] using hΓ a (by simpa using ha) B hB
      · cases h
    case SetType T =>
      subst h
      simp only [tcE, tcL, hσ T, List.all_nil, ite_true, Option.some.injEq] at ht
      simp [← ht, erase]
    case BagType T =>
      subst h
      simp only [tcE, hσ T, Option.ite_none_right_eq_some, Option.some.injEq] at ht
      simp [← ht.2, erase]
    case MapType K V =>
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [tcE, hσ K, hσ V] at ht
      split at ht
      · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        simp [← ht.2, erase]
      · cases ht
    case TupleType Ts =>
      obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [tcE, Option.map_eq_some_iff] at ht
      obtain ⟨As, hAs, rfl⟩ := ht
      simp only [erase, ihL hes hAs]
    case FunctionType Ts U =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [tcE] at ht
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp (ite_none_some ht)
      rw [ih (dfltCtxOk_params hΓ _ _) hb hB]
      simp only [param_types_dflt, erases_esubst hσ, erase]
    case ADTType s Us =>
      split at h
      · cases h
      · split at h
        · next c hc =>
          split at h
          · next Fs hF =>
            obtain ⟨es, -, rfl⟩ := Option.map_eq_some_iff.mp h
            have hs : ctorSortP cs c = some s := by
              unfold ctorTys at hF
              split at hF
              · next h1 _ =>
                split at hF
                · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp [ctorSortP, h1, hc.1]
                · cases hF
              · cases hF
            simp only [tcE, hs, erases_esubst hσ] at ht
            split at ht
            · split at ht
              · cases ht; simp [erase]
              · cases ht
            · cases ht
          · cases h
        · cases h

/-- The default function value of a type is of the type only. -/
theorem dfltV_ty {T A : Ty} {v : Value} (h : dfltV (pCs P) (pSs P) T = some v) (hv : TCV O P A v)
    (hA : isArrow A = true) : A = erase T := by
  cases T <;> simp only [dfltV, reduceCtorEq] at h
  case FunctionType Ts U =>
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hbE := (Option.filter_eq_some_iff.mp hb).1
  cases A <;> simp only [isArrow, Bool.false_eq_true] at hA
  · cases hv with
    | base h => simp [baseV] at h
    | clo GT hGT σ Γ hb' hbd hval hag =>
      have hσ : ∀ T : Ty, erase (esubst (fun y => σ.lookup y) T) = erase T := fun T =>
        (tyAgree_erase hag T).symm.trans ((tyAgree_erase tyAgree_nil T).trans
          (by rw [esubst_nil, erase_erase]))
      have hΓ : DfltCtxOk Γ (tyPars (erase U)) := fun a ha T hT => by
        have hl : ∀ L : List Id, a ∈ L → lookup_var (dfltVars L) (dfltN a) = .Ok (.GenericV a 0) := by
          intro L
          induction L with
          | nil => intro h; cases h
          | cons b L ih =>
            intro h
            simp only [dfltVars, List.map_cons, lookup_var]
            split
            · next hab =>
              have : a = b := by
                simpa [dfltN] using hab
              rw [this]
            · next hab =>
              refine ih ((List.mem_cons.mp h).resolve_left fun h => hab (by rw [h]))
        have h1 := hval _ _ _ hT (hl _ ha)
        generalize hT' : erase T = T' at h1
        cases h1 with
        | base h => cases T' <;> simp [baseV] at h; rw [h]
        | refine h => exact absurd hT' (erase_ne_refine _ _ _ T)
      rw [dfltE_ty hσ 100 (dfltCtxOk_params hΓ _ _) hbE hb']
      simp only [param_types_dflt, erases_esubst hσ, erase, erase_erase]
  · cases hv with
    | base h => simp [baseV] at h

/-! ## What values are lowered to, at every kind -/

/-- The value `v'` of the query is the integer `j`, or a closure that applies it through a
dispatcher. -/
def CarriesCode (v' : Value) (j : Int) : Prop := v' = .IntV j ∨ ∃ h ps, v' = mkClo h ps j

theorem carriesCode_uniq {a b : Value} {i j : Int} (ha : CarriesCode a i) (hb : CarriesCode b j)
    (h : canonD a = canonD b) : i = j := by
  rcases ha with rfl | ⟨g, ps, rfl⟩ <;> rcases hb with rfl | ⟨g', ps', rfl⟩
  · simpa [canonD] using h
  · simp [canonD, mkClo] at h
  · simp [canonD, mkClo] at h
  · simp only [mkClo, canonD, Value.ClosureV.injEq, Expr.FunctionInvocation.injEq,
      List.cons.injEq, Expr.IntegerLiteral.injEq] at h
    exact h.2.1.2.2.1

/-- The value `v'` of the query is a tuple of the components `ys`, or a value of a datatype for
the tuples. -/
def TupleOf (v' : Value) (ys : List Value) : Prop := v' = .TupleV ys ∨ ∃ c tps, v' = .ADTV c tps ys

theorem tupleOf_canonD {a b : Value} {as bs : List Value} (ha : TupleOf a as) (hb : TupleOf b bs)
    (h : canonD a = canonD b) : canonDs as = canonDs bs := by
  rcases ha with rfl | ⟨c, t, rfl⟩ <;> rcases hb with rfl | ⟨c', t', rfl⟩ <;>
    simp_all [canonD]

/-- The value `x` is the default `d` of a map of the entries `xs`, or the value of one of them. -/
def ValOf (xs : List MapEntry) (d x : Value) : Prop := x = d ∨ ∃ k, MapEntry.MapEntry k x ∈ xs

theorem mget_valOf (xs : List MapEntry) (d a : Value) : ValOf xs d (mget xs d a) :=
  (mget_mem xs d a).imp id fun ⟨b, h, _⟩ => ⟨b, h⟩

/-- What the scalar `v` may be lowered to: itself, or its encoding. -/
def ScalarLow (v a : Value) : Prop := a = v ∨ match v with
  | .CharV c => a = .BVV false 16 c
  | .UnitV => a = .TupleV []
  | .BVV s w x => s = true ∧ a = .BVV false w x
  | .FPV e s x => a = .BVV false (e + s) x
  | .RoundingModeV m => a = .BVV false 3 (rmCode m)
  | .GenericV _ i => ∃ c t, a = .ADTV c t [.IntV i]
  | _ => False

section Low
variable {K : CMap} {C : Codes} {CT : DCodes} {k : LK}

theorem own_anyRs_vks : ∀ {vs vs' : List Value},
    Own.AnyRs K C (fun k v v' => Own.VK K C k v v' CT) vs vs' →
      Own.VKs K C (List.replicate vs.length .any) vs vs' CT
  | [], [], _ => trivial
  | _ :: _, _ :: _, .cons h hs => ⟨Own.vk_any.mpr h, own_anyRs_vks hs⟩

theorem low_scalar {v a : Value} (hp : IsPrim v = true) (h : Own.VK K C k v a CT) : ScalarLow v a := by
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim => exact .inl rfl
    | adt | tuple | code | prop => simp [IsPrim] at hp
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h; simp [IsPrim] at hp
      all_goals cases v <;> simp [IsPrim] at hp <;> simp [Own.VK] at h
  | data => cases Own.vk_data.mp h; simp [IsPrim] at hp
  | code => simp only [Own.VK] at h; cases h; simp [IsPrim] at hp
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h; simp [IsPrim] at hp
  | prim | int | bool | bv | real | str => simp only [Own.VK] at h; exact .inl h.2
  | wrap => simp only [Own.VK] at h; obtain ⟨i, t, rfl, rfl⟩ := h; exact .inr ⟨_, _, rfl⟩
  | char => simp only [Own.VK] at h; obtain ⟨i, rfl, rfl, -⟩ := h; exact .inr rfl
  | unit => simp only [Own.VK] at h; obtain ⟨rfl, rfl⟩ := h; exact .inr rfl
  | sbv => simp only [Own.VK] at h; obtain ⟨i, rfl, rfl, -⟩ := h; exact .inr ⟨rfl, rfl⟩
  | fp => simp only [Own.VK] at h; obtain ⟨i, rfl, rfl, -⟩ := h; exact .inr rfl
  | rm => simp only [Own.VK] at h; obtain ⟨i, rfl, rfl⟩ := h; exact .inr rfl
  | truth => simp only [Own.VK] at h; obtain ⟨⟨_, _, rfl⟩, -⟩ := h; simp [IsPrim] at hp
  | tuple | tupd | mset | mmap => cases v <;> simp [IsPrim] at hp <;> simp [Own.VK] at h

/-- A closure of the input is lowered to an integer that stands for it, or to a closure that
applies this integer. -/
theorem low_clo {ps : List Param} {b : Expr} {e : Env} {v' : Value}
    (h : Own.VK K C k (.ClosureV ps b e) v' CT) :
    ∃ j B, CarriesCode v' j ∧ C j = some B ∧ B (.ClosureV ps b e) := by
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | code hj hb => exact ⟨_, _, .inl rfl, hj, hb⟩
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h
      all_goals simp [Own.VK] at h
  | data => cases Own.vk_data.mp h
  | code =>
    simp only [Own.VK] at h
    cases h with
    | mk hj hb =>
      obtain ⟨⟨B', hB, hb'⟩, -⟩ := codesAt_inv hj hb
      exact ⟨_, B', .inl rfl, hB, hb'⟩
  | fn =>
    simp only [Own.VK] at h
    obtain ⟨j, ps, h, rfl, -⟩ := h
    cases h with
    | mk hj hb =>
      obtain ⟨⟨B', hB, hb'⟩, -⟩ := codesAt_inv hj hb
      exact ⟨_, B', .inr ⟨_, _, rfl⟩, hB, hb'⟩
  | _ => simp [Own.VK, IsPrim] at h

/-- A tuple is lowered to a tuple, or to a value of a datatype, of the lowerings of its
components. -/
theorem low_tuple {xs : List Value} {a : Value} (h : Own.VK K C k (.TupleV xs) a CT) :
    ∃ ks as, TupleOf a as ∧ Own.VKs K C ks xs as CT := by
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | tuple hs => exact ⟨_, _, .inl rfl, own_anyRs_vks hs⟩
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h
      all_goals simp [Own.VK] at h
  | data => cases Own.vk_data.mp h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | tuple => cases a <;> simp only [Own.VK] at h; exact ⟨_, _, .inl rfl, h⟩
  | tupd => cases a <;> simp only [Own.VK] at h; exact ⟨_, _, .inr ⟨_, _, rfl⟩, h.2⟩
  | _ => simp [Own.VK, IsPrim] at h

/-- Data is lowered to data of the lowerings of its fields. -/
theorem low_adt {c : Id} {t : List Ty} {xs : List Value} {a : Value}
    (h : Own.VK K C k (.ADTV c t xs) a CT) :
    ∃ c' t' ks as, a = .ADTV c' t' as ∧ (∃ θ, K c θ = some c') ∧ Own.VKs K C ks xs as CT := by
  have data : ∀ {s}, Own.VK K C (.data s) (.ADTV c t xs) a CT →
      ∃ c' t' ks as, a = .ADTV c' t' as ∧ (∃ θ, K c θ = some c') ∧ Own.VKs K C ks xs as CT := fun h => by
    cases Own.vk_data.mp h with
    | mk hc hk hs => exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, Own.vks_rels.mpr hs⟩
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | adt hc hs => exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, own_anyRs_vks hs⟩
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · exact data h
      all_goals simp [Own.VK] at h
  | data => exact data h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | _ => simp [Own.VK, IsPrim] at h

/-- A set is lowered to a set of the lowerings of its elements. -/
theorem low_set {t : Ty} {xs : List Value} {a : Value} (h : Own.VK K C k (.SetV t xs) a CT) :
    ∃ e t' as, a = .SetV t' as ∧ Pm (fun x x' => Own.VK K C e x x' CT) xs as := by
  have set : ∀ {A e}, Own.VK K C (.mset A e) (.SetV t xs) a CT →
      ∃ e t' as, a = .SetV t' as ∧ Pm (fun x x' => Own.VK K C e x x' CT) xs as := fun h => by
    cases a <;> simp only [Own.VK] at h; exact ⟨_, _, _, rfl, h⟩
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h
      · exact set h
      · simp [Own.VK] at h
  | data => cases Own.vk_data.mp h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | mset => exact set h
  | _ => simp [Own.VK, IsPrim] at h

/-- A map is lowered to a map of the lowerings of its lookups. -/
theorem low_map {t u : Ty} {xs : List MapEntry} {d a : Value} (h : Own.VK K C k (.MapV t u xs d) a CT) :
    ∃ A e w t' u' as δ, a = .MapV t' u' as δ ∧
      MapLooks (fun x x' => Own.VK K C e x x' CT) (fun x x' => Own.VK K C w x x' CT) A e xs d as δ := by
  have map : ∀ {A B e w}, Own.VK K C (.mmap A B e w) (.MapV t u xs d) a CT →
      ∃ A e w t' u' as δ, a = .MapV t' u' as δ ∧
        MapLooks (fun x x' => Own.VK K C e x x' CT) (fun x x' => Own.VK K C w x x' CT) A e xs d as δ :=
    fun h => by
    cases a <;> simp only [Own.VK] at h; exact ⟨_, _, _, _, _, _, _, rfl, h.2⟩
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h
      · simp [Own.VK] at h
      · exact map h
  | data => cases Own.vk_data.mp h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | mmap => exact map h
  | _ => simp [Own.VK, IsPrim] at h

/-- No value that Inox has for bags is lowered to one: the query has the data that encodes them. -/
theorem low_bag {t : Ty} {xs : List BagEntry} {a : Value} : ¬ Own.VK K C k (.BagV t xs) a CT := by
  intro h
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h
      all_goals simp [Own.VK] at h
  | data => cases Own.vk_data.mp h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | _ => simp [Own.VK, IsPrim] at h

/-! ### Lowerings at kinds without tables -/

theorem tabFrees_replicate_any (n : Nat) : LK.tabFrees (List.replicate n .any) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, LK.tabFrees, LK.tabFree, ih]

/-- `low_tuple`, where the kind has no tables: neither have the kinds of the components. -/
theorem low_tupleT {xs : List Value} {a : Value} (hk : k.tabFree = true)
    (h : Own.VK K C k (.TupleV xs) a CT) :
    ∃ ks as, TupleOf a as ∧ Own.VKs K C ks xs as CT ∧ LK.tabFrees ks = true := by
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | tuple hs => exact ⟨_, _, .inl rfl, own_anyRs_vks hs, tabFrees_replicate_any _⟩
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h
      all_goals simp [Own.VK] at h
  | data => cases Own.vk_data.mp h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | tuple => cases a <;> simp only [Own.VK] at h; exact ⟨_, _, .inl rfl, h, by simpa [LK.tabFree] using hk⟩
  | tupd => cases a <;> simp only [Own.VK] at h; exact ⟨_, _, .inr ⟨_, _, rfl⟩, h.2, by simpa [LK.tabFree] using hk⟩
  | _ => simp [Own.VK, IsPrim] at h

/-- `low_adt`, where the kinds of the fields of constructors have no tables. -/
theorem low_adtT (hKT : ∀ c tps s ks, K.kinds c tps = some (s, ks) → LK.tabFrees ks = true)
    {c : Id} {t : List Ty} {xs : List Value} {a : Value}
    (h : Own.VK K C k (.ADTV c t xs) a CT) :
    ∃ c' t' ks as, a = .ADTV c' t' as ∧ (∃ θ, K c θ = some c') ∧ Own.VKs K C ks xs as CT ∧
      LK.tabFrees ks = true := by
  have data : ∀ {s}, Own.VK K C (.data s) (.ADTV c t xs) a CT →
      ∃ c' t' ks as, a = .ADTV c' t' as ∧ (∃ θ, K c θ = some c') ∧ Own.VKs K C ks xs as CT ∧
        LK.tabFrees ks = true := fun h => by
    cases Own.vk_data.mp h with
    | mk hc hk hs => exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, Own.vks_rels.mpr hs, hKT _ _ _ _ hk⟩
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | adt hc hs => exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, own_anyRs_vks hs, tabFrees_replicate_any _⟩
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · exact data h
      all_goals simp [Own.VK] at h
  | data => exact data h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | _ => simp [Own.VK, IsPrim] at h

/-- `low_set`, where the kind has no tables: neither has that of the elements. -/
theorem low_setT {t : Ty} {xs : List Value} {a : Value} (hk : k.tabFree = true)
    (h : Own.VK K C k (.SetV t xs) a CT) :
    ∃ e t' as, a = .SetV t' as ∧ Pm (fun x x' => Own.VK K C e x x' CT) xs as ∧ e.tabFree = true := by
  have set : ∀ {A e}, (LK.mset A e).tabFree = true → Own.VK K C (.mset A e) (.SetV t xs) a CT →
      ∃ e t' as, a = .SetV t' as ∧ Pm (fun x x' => Own.VK K C e x x' CT) xs as ∧ e.tabFree = true :=
    fun ht h => by
      cases a <;> simp only [Own.VK] at h; exact ⟨_, _, _, rfl, h, by simpa [LK.tabFree] using ht⟩
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | @kind k _ _ hk ht h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h
      · exact set ht h
      · simp [Own.VK] at h
  | data => cases Own.vk_data.mp h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | mset => exact set hk h
  | _ => simp [Own.VK, IsPrim] at h

/-- `low_map`, where the kind has no tables: the map is not one, and the kinds of its keys and its
values have none. -/
theorem low_mapT {t u : Ty} {xs : List MapEntry} {d a : Value} (hk : k.tabFree = true)
    (h : Own.VK K C k (.MapV t u xs d) a CT) :
    ∃ A e w t' u' as δ, a = .MapV t' u' as δ ∧
      MapLooks (fun x x' => Own.VK K C e x x' CT) (fun x x' => Own.VK K C w x x' CT) A e xs d as δ ∧
      Lowered.tabAt A e = none ∧ e.tabFree = true ∧ w.tabFree = true := by
  have map : ∀ {A B e w}, (LK.mmap A B e w).tabFree = true →
      Own.VK K C (.mmap A B e w) (.MapV t u xs d) a CT →
      ∃ A e w t' u' as δ, a = .MapV t' u' as δ ∧
        MapLooks (fun x x' => Own.VK K C e x x' CT) (fun x x' => Own.VK K C w x x' CT) A e xs d as δ ∧
        Lowered.tabAt A e = none ∧ e.tabFree = true ∧ w.tabFree = true :=
    fun ht h => by
      cases a <;> simp only [Own.VK] at h
      exact ⟨_, _, _, _, _, _, _, rfl, h.2, LK.tabFree_mmap ht⟩
  cases k with
  | any =>
    cases Own.vk_any.mp h with
    | prim hp => simp [IsPrim] at hp
    | @kind k _ _ hk ht h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases Own.vk_data.mp h
      · simp [Own.VK] at h
      · exact map ht h
  | data => cases Own.vk_data.mp h
  | code => simp only [Own.VK] at h; cases h
  | fn => simp only [Own.VK] at h; obtain ⟨_, _, h, -⟩ := h; cases h
  | mmap => exact map hk h
  | _ => simp [Own.VK, IsPrim] at h

end Low

/-! ## Values of one lowering, component by component -/

/-- The types of scalars. -/
def scalarT : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | _ => false

theorem scalarT_base {T : Ty} (hT : scalarT T = true) {v : Value} (h : TCV O P T v) :
    baseV T v = true := by
  cases h with
  | base h => exact h
  | _ => simp [scalarT] at hT

theorem baseV_prim {T : Ty} {v : Value} (h : baseV T v = true) : IsPrim v = true := by
  cases T <;> cases v <;> simp_all [baseV, IsPrim]

/-- Scalars of one type that are lowered to one value are the same. -/
theorem scalar_eq {T : Ty} {u v a b : Value} (hu : baseV T u = true) (hv : baseV T v = true)
    (h1 : ScalarLow u a) (h2 : ScalarLow v b) (h : canonD a = canonD b) : u = v := by
  cases T <;> cases u <;> simp only [baseV, Bool.false_eq_true] at hu <;>
    cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;>
    simp only [ScalarLow, or_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 hu hv
  case RoundingModeType m m' =>
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [canonD] at h
    · rw [h]
    · cases m <;> cases m' <;> simp_all [rmCode]
  case TypeParameter =>
    subst hu; subst hv
    rcases h1 with rfl | ⟨_, _, rfl⟩ <;> rcases h2 with rfl | ⟨_, _, rfl⟩ <;>
      simp_all [canonD, canonDs]
  all_goals
    first
      | (subst h1; subst h2; simpa [canonD] using h)
      | (rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2 <;> simp_all [canonD, canonDs])

/-- Lowerings position by position of lists of one normal form are lowerings of related lists, where
those of smaller values are. `A` holds of the second value and its lowering. -/
theorem vks_match {K : CMap} {C : Codes} {CT : DCodes} {E A : Ty → Value → Value → Prop}
    {V : Ty → Value → Prop} {Q : LK → Prop} {n : Nat}
    (ih : ∀ {T : Ty} {k : LK} {x y a b : Value}, sizeOf x < n → V T x → Own.VK K C k x a CT →
      Q k → A T y b → canonD a = canonD b → E T x y) :
    ∀ {Ts : List Ty} {ks : List LK} {xs ys as bs : List Value}, (∀ x ∈ xs, sizeOf x < n) →
      List.Forall₂ (fun x T => V T x) xs Ts → Own.VKs K C ks xs as CT → (∀ k ∈ ks, Q k) →
      RelTs A Ts ys bs → canonDs as = canonDs bs → RelTs E Ts xs ys
  | [], _, _, [], _, _, _, .nil, _, _, _, _ => trivial
  | [], _, _, _ :: _, _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, _, _, [], _, _, _, _, _, _, h, _ | _ :: _, _, _, _ :: _, _, [], _, _, _, _, h, _ => h.elim
  | T :: Ts, ks, x :: xs, y :: ys, as, b :: bs, hs, .cons tx txs, h1, hks, ⟨h2, h2'⟩, hc => by
    cases ks <;> cases as <;> simp only [Own.VKs] at h1
    simp only [canonDs, List.cons.injEq] at hc
    exact ⟨ih (hs _ (.head _)) tx h1.1 (hks _ (.head _)) h2 hc.1,
      vks_match @ih (fun v hv => hs v (.tail _ hv)) txs h1.2 (fun k hk => hks k (.tail _ hk)) h2' hc.2⟩

/-- What `LookRel` says of the values that lookups find: those of related keys are related, for each
key of the first map that finds another value than the default, and for each key of the second. -/
def Looks (Rk Rw : Value → Value → Prop) (xs : List MapEntry) (d : Value) (xs' : List MapEntry)
    (d' : Value) : Prop :=
  Rw d d' ∧ (∀ a ∈ entryKeys xs, canonD (mget xs d a) ≠ canonD d →
    ∃ a', Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a')) ∧
  ∀ a' ∈ entryKeys xs', ∃ a, Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a')

/-- The lookups are related also as values of the map. -/
theorem looks_of {Rk Rw : Value → Value → Prop} {xs xs' : List MapEntry} {d d' : Value}
    (h : LookRel Rk Rw xs d xs' d') : Looks Rk (fun a b => ValOf xs d a ∧ Rw a b) xs d xs' d' :=
  ⟨⟨.inl rfl, h.1⟩, fun a ha hn => let ⟨a', h1, h2⟩ := h.2.1 a ha hn; ⟨a', h1, mget_valOf _ _ _, h2⟩,
    fun a' ha => let ⟨a, _, h1, h2⟩ := h.2.2.1 a' ha; ⟨a, h1, mget_valOf _ _ _, h2⟩⟩

/-- `looks_of` where the maps are not tables. -/
theorem looks_of_mapLooks {Rk Rw : Value → Value → Prop} {A : Option Ty} {k : LK} {xs xs' : List MapEntry}
    {d d' : Value} (hL : Lowered.tabAt A k = none) (h : MapLooks Rk Rw A k xs d xs' d') :
    Looks Rk (fun a b => ValOf xs d a ∧ Rw a b) xs d xs' d' :=
  looks_of ((mapLooks_none hL).mp h)

/-- Maps whose lookups are related to those of maps of one normal form have related lookups: the
values that a key finds in both are related, or the one that it finds in the first map is related to
the default of the second. -/
theorem look_match {Rk Rw Rk' Rw' E : Value → Value → Prop} {xs xs' ys ys' : List MapEntry}
    {d δ d' δ' : Value} {A B A' B' : Ty} (h1 : Looks Rk Rw xs d xs' δ)
    (h2 : Looks Rk' Rw' ys d' ys' δ') (hc : canonD (.MapV A B xs' δ) = canonD (.MapV A' B' ys' δ'))
    (hl : LeftD Rk')
    (hk : ∀ p ∈ entryKeys xs, ∀ q ∈ entryKeys ys, ∀ c c', Rk p c → Rk' q c' → canonD c = canonD c' →
      canonD p = canonD q)
    (hd : ∀ x, ValOf xs d x → canonD x = canonD d → Rw x δ)
    (hw : ∀ x y c c', ValOf xs d x → ValOf ys d' y → ValOf xs' δ c → ValOf ys' δ' c' → Rw x c →
      Rw' y c' → canonD c = canonD c' → E x y) (κ : Value) :
    E (mget xs d κ) (mget ys d' κ) ∨ E (mget xs d κ) d' := by
  have hx := mget_valOf xs d κ
  by_cases hn : canonD (mget xs d κ) = canonD d
  · exact .inr (hw _ _ _ _ hx (.inl rfl) (.inl rfl) (.inl rfl) (hd _ hx hn) h2.1
      (canonD_map_cls.mp hc).1)
  obtain ⟨p, hp, he⟩ : ∃ p ∈ entryKeys xs, canonD p = canonD κ := by
    by_contra h; exact hn (by rw [mget_none h])
  obtain ⟨b, hb, hv⟩ := h1.2.1 p hp (by rwa [mget_congr he])
  rw [mget_congr he] at hv
  have hcb := mget_canonD hc b
  by_cases hq : ∃ b0 ∈ entryKeys ys', canonD b0 = canonD b
  · obtain ⟨b0, hb0, he0⟩ := hq
    obtain ⟨a, ha, hv'⟩ := h2.2.2 b0 hb0
    rw [mget_congr he0] at hv'
    by_cases hq : ∃ q ∈ entryKeys ys, canonD q = canonD a
    · obtain ⟨q, hq, hqa⟩ := hq
      have hpq := hk p hp q hq _ _ hb (hl _ _ _ ha hqa.symm) he0.symm
      rw [← mget_congr hqa, ← mget_congr hpq, mget_congr he] at hv'
      exact .inl (hw _ _ _ _ hx (mget_valOf _ _ _) (mget_valOf _ _ _) (mget_valOf _ _ _) hv hv' hcb)
    · rw [mget_none hq] at hv'
      exact .inr (hw _ _ _ _ hx (.inl rfl) (mget_valOf _ _ _) (mget_valOf _ _ _) hv hv' hcb)
  · rw [mget_none hq] at hcb
    exact .inr (hw _ _ _ _ hx (.inl rfl) (mget_valOf _ _ _) (.inl rfl) hv h2.1 hcb)

/-- `look_match` for an equivalence: the values that a key finds in both maps are related. -/
theorem look_match_eqv {Rk Rw Rk' Rw' E : Value → Value → Prop} {xs xs' ys ys' : List MapEntry}
    {d δ d' δ' : Value} {A B A' B' : Ty} (hs : ∀ {x y}, E x y → E y x)
    (ht : ∀ {x y z}, E x y → E y z → E x z) (h1 : Looks Rk Rw xs d xs' δ)
    (h2 : Looks Rk' Rw' ys d' ys' δ') (hc : canonD (.MapV A B xs' δ) = canonD (.MapV A' B' ys' δ'))
    (hl1 : LeftD Rk) (hl2 : LeftD Rk')
    (hk : ∀ p ∈ entryKeys xs, ∀ q ∈ entryKeys ys, ∀ c c', Rk p c → Rk' q c' → canonD c = canonD c' →
      canonD p = canonD q)
    (hd1 : ∀ x, ValOf xs d x → canonD x = canonD d → Rw x δ)
    (hd2 : ∀ y, ValOf ys d' y → canonD y = canonD d' → Rw' y δ')
    (hw : ∀ x y c c', ValOf xs d x → ValOf ys d' y → ValOf xs' δ c → ValOf ys' δ' c' → Rw x c →
      Rw' y c' → canonD c = canonD c' → E x y) (κ : Value) :
    E (mget xs d κ) (mget ys d' κ) := by
  have hdd : E d d' := hw _ _ _ _ (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl) h1.1 h2.1
    (canonD_map_cls.mp hc).1
  rcases look_match h1 h2 hc hl2 hk hd1 hw κ with h | h
  · exact h
  rcases look_match (E := fun y x => E x y) h2 h1 hc.symm hl1
    (fun q hq p hp c' c r' r he => (hk p hp q hq c c' r r' he.symm).symm) hd2
    (fun y x c' c hy hx hc' hc r' r he => hw x y c c' hx hy hc hc' r r' he.symm) κ with h' | h'
  · exact h'
  · exact ht h (ht (hs hdd) h')

theorem tcv_valOf {Q R : Value → Prop} {xs : List MapEntry} {d : Value}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ xs → Q k ∧ R w) (hd : R d) {x : Value}
    (hx : ValOf xs d x) : R x := by
  rcases hx with rfl | ⟨k, hm⟩
  · exact hd
  · exact (h _ _ hm).2

theorem sizeOf_valOf {t u : Ty} {xs : List MapEntry} {d x : Value} {n : Nat}
    (h : sizeOf (Value.MapV t u xs d) < n + 1) (hx : ValOf xs d x) : sizeOf x < n := by
  simp only [Value.MapV.sizeOf_spec] at h
  rcases hx with rfl | ⟨k, hm⟩
  · omega
  · have := List.sizeOf_lt_of_mem hm
    simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega

theorem sizeOf_key {t u : Ty} {xs : List MapEntry} {d x : Value} {n : Nat}
    (h : sizeOf (Value.MapV t u xs d) < n + 1) (hx : x ∈ entryKeys xs) : sizeOf x < n := by
  simp only [Value.MapV.sizeOf_spec] at h
  obtain ⟨w, hm⟩ := entryKeys_mem hx
  have := List.sizeOf_lt_of_mem hm
  simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega

/-! ## Types without function values -/

section Plain
variable {K : CMap} {C C' : Codes} {CT CT' : DCodes}

theorem relTs_mk {A : Ty → Value → Value → Prop}
    {F : Ty → Prop} {Q : LK → Prop} (h : ∀ {T k y b}, F T → TCV O P T y → Own.VK K C k y b CT → Q k →
      A T y b) :
    ∀ {Ts : List Ty} {ks : List LK} {ys bs : List Value}, (∀ T ∈ Ts, F T) → TCVL O P Ts ys →
      Own.VKs K C ks ys bs CT → (∀ k ∈ ks, Q k) → RelTs A Ts ys bs
  | _, ks, _, bs, _, .nil, h1, _ => by
    cases ks <;> cases bs <;> simp only [Own.VKs] at h1; trivial
  | _, ks, _, bs, hF, .cons ty tys, h1, hks => by
    cases ks <;> cases bs <;> simp only [Own.VKs] at h1
    exact ⟨h (hF _ (.head _)) ty h1.1 (hks _ (.head _)),
      relTs_mk h (fun T hT => hF T (.tail _ hT)) tys h1.2 fun k hk => hks k (.tail _ hk)⟩

theorem foTys_mem {ss : List ADTSort} {E : List Id} : ∀ {Ts : List Ty}, foTys ss E Ts = true →
    ∀ T ∈ Ts, foTy ss E T = true
  | [], _ => by simp
  | T :: Ts, h => by
    simp only [foTys, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨h.1, foTys_mem h.2⟩

theorem erase_all_fixed : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ T ∈ Ts, erase T = T
  | [], _ => by simp
  | T :: Ts, h => by
    simp only [erase_all, List.cons.injEq] at h
    exact List.forall_mem_cons.mpr ⟨h.1, erase_all_fixed h.2⟩

theorem canonDs_of_relTs : ∀ {Ts : List Ty} {xs ys : List Value},
    RelTs (fun _ x y => canonD x = canonD y) Ts xs ys → canonDs xs = canonDs ys
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by simp only [canonDs, h, canonDs_of_relTs t]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem eq_of_relTs : ∀ {Ts : List Ty} {xs ys : List Value},
    RelTs (fun _ x y => x = y) Ts xs ys → xs = ys
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by rw [h, eq_of_relTs t]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Values of a first-order type that are lowered to values of one normal form, at any kinds without
tables (`LK.tabFree`, also in the fields of constructors) and with any codes, are of one normal form. -/
theorem low_canonD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hKT : ∀ c tps s ks, K.kinds c tps = some (s, ks) → LK.tabFrees ks = true) {T : Ty} (hT : FoTy P T)
    (hE : erase T = T) {k k' : LK} {u v a b : Value} (tu : TCV O P T u) (tv : TCV O P T v)
    (hu : Own.VK K C k u a CT) (hk : k.tabFree = true) (hv : Own.VK K C' k' v b CT')
    (hk' : k'.tabFree = true) (hc : canonD a = canonD b) :
    canonD u = canonD v := by
  suffices H : ∀ n {T : Ty} {k : LK} {u v a b : Value}, sizeOf u < n → TCV O P T u →
      Own.VK K C k u a CT → k.tabFree = true →
      ((FoTy P T ∧ erase T = T) ∧ TCV O P T v ∧ ∃ k', Own.VK K C' k' v b CT' ∧ k'.tabFree = true) →
      canonD a = canonD b → canonD u = canonD v from
    H _ (Nat.lt_succ_self _) tu hu hk ⟨⟨hT, hE⟩, tv, _, hv, hk'⟩ hc
  intro n
  induction n with
  | zero => intro T k u v a b h; omega
  | succ n ih =>
    rintro T k u v a b hs tu hu hk ⟨⟨hT, hE⟩, tv, k', hv, hk'⟩ hc
    by_cases hsc : scalarT T = true
    · rw [scalar_eq (scalarT_base hsc tu) (scalarT_base hsc tv)
        (low_scalar (baseV_prim (scalarT_base hsc tu)) hu)
        (low_scalar (baseV_prim (scalarT_base hsc tv)) hv) hc]
    cases T <;> simp only [scalarT, not_true_eq_false] at hsc <;>
      simp only [FoTy, foTy, Bool.false_eq_true] at hT
    case TupleType Ts =>
      obtain ⟨xs, rfl, tx⟩ := tcv_tuple tu
      obtain ⟨ys, rfl, ty⟩ := tcv_tuple tv
      obtain ⟨ks, as, ha, h1, t1⟩ := low_tupleT hk hu
      obtain ⟨ks', bs, hb, h2, t2⟩ := low_tupleT hk' hv
      simp only [erase, Ty.TupleType.injEq] at hE
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [canonD, Value.TupleV.injEq]
      exact canonDs_of_relTs (vks_match (Q := fun k => k.tabFree = true) @ih
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (tcvl_iff_forall₂.1 tx) h1
        (LK.tabFrees_iff.mp t1)
        (relTs_mk (F := fun T => FoTy P T ∧ erase T = T) (Q := fun k => k.tabFree = true)
          (fun hF ty h hq => ⟨hF, ty, _, h, hq⟩)
          (fun T hm => ⟨foTys_mem hT T hm, erase_all_fixed hE T hm⟩) ty h2 (LK.tabFrees_iff.mp t2))
        (tupleOf_canonD ha hb hc))
    case ADTType s tps =>
      obtain ⟨c, xs, Fs, rfl, hF, tx⟩ := tcv_adt tu
      obtain ⟨d, ys, Fs', rfl, hF', ty⟩ := tcv_adt tv
      obtain ⟨c', _, ks, as, rfl, ⟨_, hc1⟩, h1, t1⟩ := low_adtT hKT hu
      obtain ⟨d', _, ks', bs, rfl, ⟨_, hd1⟩, h2, t2⟩ := low_adtT hKT hv
      simp only [canonD, Value.ADTV.injEq] at hc
      obtain ⟨rfl, -, hc⟩ := hc
      cases hK _ _ _ _ _ hc1 hd1
      cases hF.symm.trans hF'
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [canonD, Value.ADTV.injEq, true_and]
      exact canonDs_of_relTs (vks_match (Q := fun k => k.tabFree = true) @ih
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (tcvl_iff_forall₂.1 tx) h1
        (LK.tabFrees_iff.mp t1)
        (relTs_mk (F := fun T => FoTy P T ∧ erase T = T) (Q := fun k => k.tabFree = true)
          (fun hF ty h hq => ⟨hF, ty, _, h, hq⟩)
          (fun T hm => ⟨foTys_mem (ctorTys_foTys hF (by simpa only [foTy] using hT)) T hm,
            erase_all_fixed (erase_all_erase_all _) T hm⟩) ty h2 (LK.tabFrees_iff.mp t2)) hc)
    case SetType T =>
      simp only [erase, Ty.SetType.injEq] at hE
      obtain ⟨t, xs, rfl, tx, -⟩ := tcv_set tu
      obtain ⟨t', ys, rfl, ty, -⟩ := tcv_set tv
      obtain ⟨e, _, as, rfl, h1, t1⟩ := low_setT hk hu
      obtain ⟨e', _, bs, rfl, h2, t2⟩ := low_setT hk' hv
      obtain ⟨c1, c2⟩ := canonD_set_eq.mp hc
      simp only [Value.SetV.sizeOf_spec] at hs
      have H := fun x hx y hy a b (r1 : Own.VK K C e x a CT) (r2 : Own.VK K C' e' y b CT') h =>
        ih (by have := List.sizeOf_lt_of_mem hx; omega) (tx x hx) r1 t1 ⟨⟨hT, hE⟩, ty y hy, _, r2, t2⟩ h
      refine canonD_set_eq.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨a, ha, r1⟩ := h1.1 x hx
        obtain ⟨b, hb, he⟩ := c1 a ha
        obtain ⟨y, hy, r2⟩ := h2.2 b hb
        exact ⟨y, hy, (H x hx y hy a b r1 r2 he.symm).symm⟩
      · obtain ⟨b, hb, r2⟩ := h2.1 y hy
        obtain ⟨a, ha, he⟩ := c2 b hb
        obtain ⟨x, hx, r1⟩ := h1.2 a ha
        exact ⟨x, hx, H x hx y hy a b r1 r2 he⟩
    case MapType A B =>
      simp only [erase, Ty.MapType.injEq] at hE
      simp only [Bool.and_eq_true] at hT
      obtain ⟨_, _, xs, d, rfl, tx, td, -⟩ := tcv_map tu
      obtain ⟨_, _, ys, d', rfl, ty, td', -⟩ := tcv_map tv
      obtain ⟨_, e, w, _, _, as, δ, rfl, h1, l1, te, tw⟩ := low_mapT hk hu
      obtain ⟨_, e', w', _, _, bs, δ', rfl, h2, l2, te', tw'⟩ := low_mapT hk' hv
      have H := look_match_eqv (E := fun x y => canonD x = canonD y) (fun h => h.symm)
        (fun h h' => h.trans h') (looks_of_mapLooks l1 h1) (looks_of_mapLooks l2 h2) hc (Own.vk_leftD e) (Own.vk_leftD e')
        (fun p hp q hq c c' r1 r2 h => by
          obtain ⟨_, hm⟩ := entryKeys_mem hp
          obtain ⟨_, hm'⟩ := entryKeys_mem hq
          exact ih (sizeOf_key hs hp) (tx _ _ hm).1 r1 te ⟨⟨hT.1, hE.1⟩, (ty _ _ hm').1, _, r2, te'⟩ h)
        (fun x hx he => ⟨hx, Own.vk_leftD w _ _ _ (mapLooks_default l1 h1) he.symm⟩)
        (fun y hy he => ⟨hy, Own.vk_leftD w' _ _ _ (mapLooks_default l2 h2) he.symm⟩)
        fun x y c c' hx hy _ _ r1 r2 h => ih (sizeOf_valOf hs hx) (tcv_valOf tx td hx) r1.2 tw
          ⟨⟨hT.2, hE.2⟩, tcv_valOf ty td' hy, _, r2.2, tw'⟩ h
      exact canonD_map_get.mpr ⟨ih (sizeOf_valOf hs (.inl rfl)) td (mapLooks_default l1 h1) tw
        ⟨⟨hT.2, hE.2⟩, td', _, (mapLooks_default l2 h2), tw'⟩
        (canonD_map_cls.mp hc).1, fun κ _ => H κ⟩
    case RefinementType => simp only [erase] at hE; exact absurd hE (erase_ne_refine _ _ _ _)

/-- What the type `T` says for `T` to be a type of `ToldTy`, whose components are of `S`. -/
def ToldStep (P : Program) (S : Ty → Prop) : Ty → Prop
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .BagType _ => True
  | .ADTType s tps => ∀ c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | T => scalarT T = true

/-- Types whose values are the same where they are lowered to one value: those built of scalars and
bags by tuples and data, also of sorts with an equality of their own. The greatest such set of
types. -/
def ToldTy (P : Program) (T : Ty) : Prop := ∃ S : Ty → Prop, S T ∧ ∀ U, S U → ToldStep P S U

theorem ToldTy.step {T : Ty} (h : ToldTy P T) : ToldStep P (ToldTy P) T := by
  obtain ⟨S, hT, hS⟩ := h
  have h := hS _ hT
  cases T <;> simp only [ToldStep] at h ⊢ <;> try exact h
  · exact fun U hU => ⟨S, h U hU, hS⟩
  · exact fun c Fs hF F hm => ⟨S, h c Fs hF F hm, hS⟩

/-- Values of a type of `ToldTy` that are lowered to values of one normal form, at any kinds and with
any codes, are the same. -/
theorem low_eq (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {T : Ty} (hT : ToldTy P T)
    {k k' : LK} {u v a b : Value} (tu : TCV O P T u) (tv : TCV O P T v)
    (hu : Own.VK K C k u a CT) (hv : Own.VK K C' k' v b CT') (hc : canonD a = canonD b) : u = v := by
  suffices H : ∀ n {T : Ty} {k : LK} {u v a b : Value}, sizeOf u < n → TCV O P T u →
      Own.VK K C k u a CT → (ToldTy P T ∧ TCV O P T v ∧ ∃ k', Own.VK K C' k' v b CT') →
      canonD a = canonD b → u = v from H _ (Nat.lt_succ_self _) tu hu ⟨hT, tv, _, hv⟩ hc
  intro n
  induction n with
  | zero => intro T k u v a b h; omega
  | succ n ih =>
    rintro T k u v a b hs tu hu ⟨hT, tv, k', hv⟩ hc
    by_cases hsc : scalarT T = true
    · exact scalar_eq (scalarT_base hsc tu) (scalarT_base hsc tv)
        (low_scalar (baseV_prim (scalarT_base hsc tu)) hu)
        (low_scalar (baseV_prim (scalarT_base hsc tv)) hv) hc
    have hT := hT.step
    cases T <;> simp only [ToldStep] at hT <;> try exact absurd hT hsc
    case TupleType Ts =>
      obtain ⟨xs, rfl, tx⟩ := tcv_tuple tu
      obtain ⟨ys, rfl, ty⟩ := tcv_tuple tv
      obtain ⟨ks, as, ha, h1⟩ := low_tuple hu
      obtain ⟨ks', bs, hb, h2⟩ := low_tuple hv
      simp only [Value.TupleV.sizeOf_spec] at hs
      rw [eq_of_relTs (vks_match (E := fun _ x y => x = y) (A := fun T v b => ToldTy P T ∧ TCV O P T v ∧ ∃ k', Own.VK K C' k' v b CT') (Q := fun _ => True) (fun hs tx h1 _ h2 hc => ih hs tx h1 h2 hc) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (tcvl_iff_forall₂.1 tx) h1 (fun _ _ => trivial)
        (relTs_mk (F := ToldTy P) (Q := fun _ => True) (fun hF ty h _ => ⟨hF, ty, _, h⟩) hT ty h2 fun _ _ => trivial) (tupleOf_canonD ha hb hc))]
    case BagType =>
      cases tu with
      | base h => simp [baseV] at h
      | bag => exact absurd hu low_bag
    case ADTType s tps =>
      obtain ⟨c, xs, Fs, rfl, hF, tx⟩ := tcv_adt tu
      obtain ⟨d, ys, Fs', rfl, hF', ty⟩ := tcv_adt tv
      obtain ⟨c', _, ks, as, rfl, ⟨_, hc1⟩, h1⟩ := low_adt hu
      obtain ⟨d', _, ks', bs, rfl, ⟨_, hd1⟩, h2⟩ := low_adt hv
      simp only [canonD, Value.ADTV.injEq] at hc
      obtain ⟨rfl, -, hc⟩ := hc
      cases hK _ _ _ _ _ hc1 hd1
      cases hF.symm.trans hF'
      simp only [Value.ADTV.sizeOf_spec] at hs
      rw [eq_of_relTs (vks_match (E := fun _ x y => x = y) (A := fun T v b => ToldTy P T ∧ TCV O P T v ∧ ∃ k', Own.VK K C' k' v b CT') (Q := fun _ => True) (fun hs tx h1 _ h2 hc => ih hs tx h1 h2 hc) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (tcvl_iff_forall₂.1 tx) h1 (fun _ _ => trivial)
        (relTs_mk (F := ToldTy P) (Q := fun _ => True) (fun hF ty h _ => ⟨hF, ty, _, h⟩) (hT c Fs hF) ty h2 fun _ _ => trivial) hc)]

end Plain

/-! ## Values with the codes of their function values -/

mutual
/-- `v` is lowered to the value `v'` of the query, whose integers stand for the function values of `v`
at the types of their places in the type of `v`: the components of tuples, the fields of data, the
elements of sets and the values of maps. The other values are of first-order types or of types of
`ToldTy`, which data of sorts with an equality of their own is of. -/
inductive Coded [ByResults] (O : Oracle) (P : Program) (cd : Ty → Value → Int) (K : CMap) (CT : DCodes)
    (dt : Ty → Prop) :
    Ty → Value → Value → Prop where
  | fo {T : Ty} {k : LK} {v v' : Value} (hT : FoTy P T) (hTk : FoKeysB P T)
      (h : Own.VK K (codesT O P cd) k v v' CT) (hk : k.tabFree = true) :
      Coded O P cd K CT dt T v v'
  | same {T : Ty} {k : LK} {v v' : Value} (hT : ToldTy P T) (h : Own.VK K (codesT O P cd) k v v' CT) :
      Coded O P cd K CT dt T v v'
  | fn {Ts : List Ty} {U : Ty} {v v' : Value} {j : Int} (hj : CarriesCode v' j)
      (h : CodeAt O P cd dt (.FunctionType Ts U) v j) : Coded O P cd K CT dt (.FunctionType Ts U) v v'
  | tuple {Ts : List Ty} {xs ys : List Value} {v' : Value} (ht : TupleOf v' ys)
      (h : CodedL O P cd K CT dt Ts xs ys) : Coded O P cd K CT dt (.TupleType Ts) (.TupleV xs) v'
  | adt {s c c' : Id} {tps t t' θ Fs : List Ty} {xs ys : List Value} (hc : K c θ = some c')
      (hs : sortEq (pSs P) s = false) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
      (h : CodedL O P cd K CT dt (erase_all Fs) xs ys) :
      Coded O P cd K CT dt (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)
  | set {T t t' : Ty} {xs ys : List Value} {R : Value → Value → Prop} (hT : CmpP P T)
      (hR : ∀ a b, R a b → Coded O P cd K CT dt T a b) (h : Pm R xs ys) :
      Coded O P cd K CT dt (.SetType T) (.SetV t xs) (.SetV t' ys)
  | map {A B t u t' u' : Ty} {k : LK} {xs ys : List MapEntry} {d d' : Value}
      {R : Value → Value → Prop} (hA : keyTy A = true) (hAc : countless A = true) (hB : CmpP P B)
      (hR : ∀ a b, R a b → Coded O P cd K CT dt B a b)
      (h : Looks (fun a b => Own.VK K (codesT O P cd) k a b CT) R xs d ys d')
      (hd : ∀ x, ValOf xs d x → canonD x = canonD d → R x d') (hk : k.tabFree = true) :
      Coded O P cd K CT dt (.MapType A B) (.MapV t u xs d) (.MapV t' u' ys d')
/-- `Coded` position by position. -/
inductive CodedL [ByResults] (O : Oracle) (P : Program) (cd : Ty → Value → Int) (K : CMap) (CT : DCodes)
    (dt : Ty → Prop) :
    List Ty → List Value → List Value → Prop where
  | nil : CodedL O P cd K CT dt [] [] []
  | cons {T : Ty} {Ts : List Ty} {v v' : Value} {vs vs' : List Value} (h : Coded O P cd K CT dt T v v')
      (hs : CodedL O P cd K CT dt Ts vs vs') : CodedL O P cd K CT dt (T :: Ts) (v :: vs) (v' :: vs')
end

mutual
/-- In the place of a function value of `v` the value `v'` of the query holds an integer that is the
code of no function value of the type of the place, and the function value is the default one of
that type (`DfltAt`), at the erased types of `dt`. -/
inductive DfltIn [ByResults] (O : Oracle) (P : Program) (cd : Ty → Value → Int) (dt : Ty → Prop) :
    Ty → Value → Value → Prop where
  | here {Ts : List Ty} {U : Ty} {v v' : Value} {j : Int} (hj : CarriesCode v' j)
      (hq : dt (erase (.FunctionType Ts U))) (h : DfltAt O P cd (.FunctionType Ts U) v j) : DfltIn O P cd dt (.FunctionType Ts U) v v'
  | tuple {Ts : List Ty} {xs ys : List Value} {v' : Value} (ht : TupleOf v' ys)
      (h : DfltInL O P cd dt Ts xs ys) : DfltIn O P cd dt (.TupleType Ts) (.TupleV xs) v'
  | adt {s c c' : Id} {tps t t' Fs : List Ty} {xs ys : List Value}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : DfltInL O P cd dt (erase_all Fs) xs ys) :
      DfltIn O P cd dt (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)
  | set {T t t' : Ty} {xs ys : List Value} {x y : Value} (hx : x ∈ xs) (hy : y ∈ ys)
      (h : DfltIn O P cd dt T x y) : DfltIn O P cd dt (.SetType T) (.SetV t xs) (.SetV t' ys)
  | map {A B t u t' u' : Ty} {xs ys : List MapEntry} {d d' x y : Value} (hx : ValOf xs d x)
      (hy : ValOf ys d' y) (h : DfltIn O P cd dt B x y) :
      DfltIn O P cd dt (.MapType A B) (.MapV t u xs d) (.MapV t' u' ys d')
/-- `DfltIn` at some position. -/
inductive DfltInL [ByResults] (O : Oracle) (P : Program) (cd : Ty → Value → Int) (dt : Ty → Prop) :
    List Ty → List Value → List Value → Prop where
  | head {T : Ty} {Ts : List Ty} {v v' : Value} {vs vs' : List Value} (h : DfltIn O P cd dt T v v') :
      DfltInL O P cd dt (T :: Ts) (v :: vs) (v' :: vs')
  | tail {T : Ty} {Ts : List Ty} {v v' : Value} {vs vs' : List Value}
      (h : DfltInL O P cd dt Ts vs vs') : DfltInL O P cd dt (T :: Ts) (v :: vs) (v' :: vs')
end

/-! ## Values of one lowering are of one class -/

/-- Function values of one type that an integer stands for, the one at any type, and the other as its
code at their type, are of one class. -/
theorem csame_of_codes (hC : ClassCodes O P cd) {A : Ty} (hA : isArrow A = true) (hE : erase A = A)
    {u v : Value} {j : Int} (hu : ∃ T, CodeOf O P cd T u j) (hv : CodeOf O P cd A v j)
    (tu : CVal O P A u) (tv : CVal O P A v) : CSame O P A u v ∨ DfltAt O P cd A v j := by
  rcases hv with ⟨T', hT', hc⟩ | h
  · left
    obtain ⟨T, ⟨S, hS, hc'⟩ | ⟨hd, hn⟩⟩ := hu
    · have h := hC.same (A := A) (hc'.trans hc.symm) (hE.symm ▸ tu.selfT) (hE.symm ▸ tv.selfT)
      rwa [hE] at h
    · have he := dfltV_ty hd tu.1 hA
      rw [erase_erase] at he
      exact absurd hc (hn T' v (hT'.trans (hE.trans he)) (he ▸ tv))
  · exact .inr h

/-- `Coded` position by position, of typed values without default function values. -/
theorem codedL_rel {K : CMap} {CT : DCodes} {dt : Ty → Prop} : ∀ {Ts : List Ty} {ys bs : List Value},
    erase_all Ts = Ts → CVals O P Ts ys → CodedL O P cd K CT dt Ts ys bs → ¬ DfltInL O P cd dt Ts ys bs →
      RelTs (fun T y b => (erase T = T ∧ CVal O P T y) ∧ Coded O P cd K CT dt T y b ∧
        ¬ DfltIn O P cd dt T y b) Ts ys bs
  | _, _, _, _, _, .nil, _ => trivial
  | _, _, _, hE, ht, .cons h hs, hn => by
    obtain ⟨ty, tys⟩ := vals_cons ht
    simp only [erase_all, List.cons.injEq] at hE
    exact ⟨⟨⟨hE.1, ty⟩, h, fun h => hn (.head h)⟩, codedL_rel hE.2 tys hs fun h => hn (.tail h)⟩

/-- **Values of one type that are lowered to one value are of one class**, also with function values
in the components of tuples, in the fields of data, in sets and as the values of maps, which are
lowered to their codes at any type. The integers of the second one stand for its function values at
the types of their places; one of them may do so as the code of no function value of its type, for
the default one. The kinds that the values are lowered at don't matter. -/
theorem coded_csame [KeepsAdmitted O P] (hO : O.Sound) (hC : ClassCodes O P cd) {K : CMap}
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hKt0 : ∀ c tps s ks, K.kinds c tps = some (s, ks) → LK.tabFrees ks = true)
    {CT CT' : DCodes} {dt : Ty → Prop}
    {T : Ty} {k : LK}
    {u v a b : Value} (hE : erase T = T) (tu : CVal O P T u) (tv : CVal O P T v)
    (hu : Own.VK K (codesT O P cd) k u a CT) (hk : k.tabFree = true) (hv : Coded O P cd K CT' dt T v b)
    (hc : canonD a = canonD b) :
    CSame O P T u v ∨ DfltIn O P cd dt T v b := by
  suffices H : ∀ n {T : Ty} {k : LK} {u v a b : Value}, sizeOf u < n → CVal O P T u →
      Own.VK K (codesT O P cd) k u a CT → k.tabFree = true → ((erase T = T ∧ CVal O P T v) ∧ Coded O P cd K CT' dt T v b ∧
        ¬ DfltIn O P cd dt T v b) → canonD a = canonD b → CSame O P T u v from
    Classical.or_iff_not_imp_right.mpr fun hn =>
      H _ (Nat.lt_succ_self _) tu hu hk ⟨⟨hE, tv⟩, hv, hn⟩ hc
  intro n
  induction n with
  | zero => intro T k u v a b h; omega
  | succ n ih =>
    rintro T k u v a b hs tu hu hk ⟨⟨hE, tv⟩, hv, hn⟩ hc
    cases hv with
    | fo hT hTk hv hkv =>
      have wu := tcv_valTy tu.1
      have wv := tcv_valTy tv.1
      have h := low_canonD hK hKt0 hT hE tu.1 tv.1 hu hk hv hkv hc
      exact .step ⟨tu.selfT, tv.selfT, .inl (both_fo hT (FoKeys.of_foKeys hTk) wu wv h)⟩
    | same hT hv =>
      cases low_eq hK hT tu.1 tv.1 hu hv hc
      exact .step (cstep_self tu.selfT)
    | fn hj h =>
      obtain ⟨_, _, _, rfl⟩ := tcv_closure tu.1
      obtain ⟨i, B, hi, hB, hb⟩ := low_clo hu
      obtain rfl := carriesCode_uniq hi hj hc
      cases hB
      refine (csame_of_codes hC rfl hE hb h.codeOf tu tv).resolve_right fun hd => ?_
      rcases h with ⟨T', he, hc'⟩ | ⟨hq, hd⟩
      · exact hd.2 T' v he (hE.symm ▸ tv) hc'
      · exact hn (.here hj hq hd)
    | tuple ht h =>
      obtain ⟨xs, rfl, tx⟩ := val_tuple tu
      obtain ⟨_, e, ty⟩ := val_tuple tv; cases e
      obtain ⟨ks, as, ha, h1, t1⟩ := low_tupleT hk hu
      simp only [erase, Ty.TupleType.injEq] at hE
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact csame_tuple (vks_match (Q := fun k => k.tabFree = true) @ih
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (vals_iff_forall₂.1 tx) h1
        (LK.tabFrees_iff.mp t1)
        (codedL_rel hE ty h fun h => hn (.tuple ht h)) (tupleOf_canonD ha ht hc))
    | adt hcv hse hF h =>
      obtain ⟨c, xs, Fs1, rfl, hF1, tx, hfo⟩ := val_adt tu
      obtain ⟨_, _, Fs2, e, hF2, ty, -⟩ := val_adt tv; cases e
      obtain ⟨c', _, ks, as, rfl, ⟨_, hcu⟩, h1, t1⟩ := low_adtT hKt0 hu
      simp only [canonD, Value.ADTV.injEq] at hc
      obtain ⟨rfl, -, hc⟩ := hc
      cases hK _ _ _ _ _ hcu hcv
      cases hF.symm.trans hF1
      cases hF.symm.trans hF2
      simp only [Value.ADTV.sizeOf_spec] at hs
      exact csame_adt hF hse hfo (vks_match (Q := fun k => k.tabFree = true) @ih
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (vals_iff_forall₂.1 tx)
        h1 (LK.tabFrees_iff.mp t1) (codedL_rel (erase_all_erase_all _) ty h fun h => hn (.adt hF h)) hc)
    | @set T _ _ ys bs R hT hR h2 =>
      simp only [erase, Ty.SetType.injEq] at hE
      have dx := tu.1
      have dy := tv.1
      obtain ⟨t, xs, rfl, tx, ox, hfo⟩ := val_set tu
      obtain ⟨t', _, e, ty, oy, -⟩ := val_set tv; cases e
      replace dx := set_dist dx
      replace dy := set_dist dy
      obtain ⟨e, _, as, rfl, h1, t1⟩ := low_setT hk hu
      obtain ⟨c1, c2⟩ := canonD_set_eq.mp hc
      simp only [Value.SetV.sizeOf_spec] at hs
      have H := fun x hx y hy a b (r1 : Own.VK K (codesT O P cd) e x a CT) hb (r2 : R y b) h =>
        ih (by have := List.sizeOf_lt_of_mem hx; omega) (tx x hx) r1 t1
          ⟨⟨hE, ty y hy⟩, hR _ _ r2, fun h => hn (.set hy hb h)⟩ h
      refine csame_set hO hT hfo (fun x hx => ?_) (fun y hy => ?_) ox oy dx dy
      · obtain ⟨a, ha, r1⟩ := h1.1 x hx
        obtain ⟨b, hb, he⟩ := c1 a ha
        obtain ⟨y, hy, r2⟩ := h2.2 b hb
        exact ⟨y, hy, H x hx y hy a b r1 hb r2 he.symm⟩
      · obtain ⟨b, hb, r2⟩ := h2.1 y hy
        obtain ⟨a, ha, he⟩ := c2 b hb
        obtain ⟨x, hx, r1⟩ := h1.2 a ha
        exact ⟨x, hx, H x hx y hy a b r1 hb r2 he⟩
    | @map A B _ _ _ _ e' ys bs d' δ' R hA hAc hB hR h2 hd2 hke' =>
      simp only [erase, Ty.MapType.injEq] at hE
      have hKT : FoTy P A := foTy_of_keyTy hA
      obtain ⟨_, _, xs, d, rfl, tx, td, ox, hfo⟩ := val_map tu
      obtain ⟨_, _, _, _, e, ty, td', oy, -⟩ := val_map tv; cases e
      obtain ⟨_, e, w, _, _, as, δ, rfl, h1, l1, te, tw⟩ := low_mapT hk hu
      have H := look_match_eqv (E := CSame O P B) (fun h => .symm h) (fun h h' => .trans h h')
        (looks_of_mapLooks l1 h1) h2 hc
        (Own.vk_leftD e) (Own.vk_leftD e')
        (fun p hp q hq c c' r1 r2 h => by
          obtain ⟨_, hm⟩ := entryKeys_mem hp
          obtain ⟨_, hm'⟩ := entryKeys_mem hq
          exact low_canonD hK hKt0 hKT hE.1 (tx _ _ hm).1.1 (ty _ _ hm').1.1 r1 te r2 hke' h)
        (fun x hx he => ⟨hx, Own.vk_leftD w _ _ _ (mapLooks_default l1 h1) he.symm⟩) hd2
        fun x y c c' hx hy _ hc' r1 r2 h => ih (sizeOf_valOf hs hx) (tcv_valOf tx td hx) r1.2 tw
          ⟨⟨hE.2, tcv_valOf ty td' hy⟩, hR _ _ r2, fun h => hn (.map hy hc' h)⟩ h
      have hdd : CSame O P B d d' := ih (sizeOf_valOf hs (.inl rfl)) td (mapLooks_default l1 h1) tw
        ⟨⟨hE.2, td'⟩, hR _ _ h2.1, fun h => hn (.map (.inl rfl) (.inl rfl) h)⟩ (canonD_map_cls.mp hc).1
      have kf : ∀ {zs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ zs →
          CVal O P A k ∧ CVal O P B w) → ∀ e ∈ zs, TCV O P A (entryKey e) :=
        fun h ⟨k, w⟩ hm => (h k w hm).1.1
      have ho := fun {T t : Ty} {l : List Value} (h : storedOk T t l = true) =>
        show prims_distinct l = true by simp only [storedOk, Bool.and_eq_true] at h; exact h.2
      refine csame_map hO hKT (foKeys_map_iff.2 ⟨hAc, by cases A <;> simp_all [keyTy, foKeys, keyCTy]⟩) hB hfo
        (cls_of_prims (fun e he => keyTy_prim hA (kf tx e he)) (ho ox.1))
        (cls_of_prims (fun e he => keyTy_prim hA (kf ty e he)) (ho oy.1))
        (kf tx) (kf ty) (fun κ => ?_) hdd ⟨⟨ox.1, oy.1⟩, ox.2, oy.2⟩
      by_cases h : ∃ e, (e ∈ xs ∨ e ∈ ys) ∧ eqKey (entryKey e) = κ
      · obtain ⟨e, -, rfl⟩ := h
        rw [lookupK_eq_mget, lookupK_eq_mget]
        exact H _
      · have hnil : ∀ {zs : List MapEntry}, (∀ e ∈ zs, e ∈ xs ∨ e ∈ ys) → clsE κ zs = [] :=
          fun hz => List.filter_eq_nil_iff.mpr fun e he hκ => h ⟨e, hz e he, by simpa using hκ⟩
        rw [lookupK_nil (hnil fun _ => .inl), lookupK_nil (hnil fun _ => .inr)]
        exact hdd

end Inox.Joined
