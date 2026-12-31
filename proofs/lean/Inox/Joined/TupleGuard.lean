/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ForallTyped
public import Inox.Joined.PathTy
public import Inox.Joined.SameTrV
public import Inox.TypedTerms.PredKinds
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
# Guarded quantifiers over tuples

The parameter of a quantifier of the input may be of a type of tuples with refined components, or of
dependent pairs, of primitive values, which the query states at the sort of the tuples of the
components without their refinements, guarded by the typing symbol of the type (`guardedTup`). The
values of the type are lowered to themselves, and those of the sort are given by their SMT values, so
a value of the sort at which the typing symbol holds is a value of the type (`guardUp_tup`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

theorem sub_any_plain {k : LK} (h : k.plain = true) : Sub k .any = true := by
  cases k <;> first | rfl | simp [LK.plain] at h

theorem tupKinds_cons {T : Ty} {Ts : List Ty} {ks : List LK} (h : tupPrims (T :: Ts) = some ks) :
    ∃ k ks', ks = k :: ks' ∧ tupPrim T = some k ∧ tupPrims Ts = some ks' := by
  simp only [tupPrims] at h
  split at h
  · next k ks' h1 h2 => cases h; exact ⟨k, ks', rfl, h1, h2⟩
  · cases h

theorem tupKinds_append {Ts Us : List Ty} : ∀ {ks : List LK}, tupPrims (Ts ++ Us) = some ks →
    ∃ ks1 ks2, tupPrims Ts = some ks1 ∧ tupPrims Us = some ks2 := by
  induction Ts with
  | nil => intro ks h; exact ⟨[], ks, rfl, h⟩
  | cons T Ts ih =>
    intro ks h
    obtain ⟨k, ks', rfl, h1, h2⟩ := tupKinds_cons (by simpa using h)
    obtain ⟨ks1, ks2, h3, h4⟩ := ih h2
    exact ⟨k :: ks1, ks2, by simp [tupPrims, h1, h3], h4⟩

mutual
/-- The sorts of `tupPrim` whose tuples are datatypes of the query are of the bridge, with values
given by their SMT values. -/
theorem tupKind_frag {D : List Data} : ∀ {T : Ty} {k : LK}, tupPrim T = some k →
    tupFrag D T = true → FragTy D T ∧ plainQField [] T = true ∧ fieldTyN [] T = true
  | .TupleType Ts, k, h, hf => by
    obtain ⟨ks, hk, -⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    simp only [tupFrag, Bool.and_eq_true] at hf
    obtain ⟨h1, h2, h3⟩ := tupKinds_frag hk hf.1
    exact ⟨by simpa only [FragTy] using ⟨h1, hf.2⟩, by simpa only [plainQField] using h2,
      by simpa only [fieldTyN] using h3⟩
  | .RealType, _, _, _ => ⟨trivial, rfl, rfl⟩
  | .IntegerType, _, h, _ | .BooleanType, _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _
  | .StringType, _, h, _ | .BVType _ _, _, h, _ | .FPType _ _, _, h, _ | .RoundingModeType, _, h, _
  | .TypeParameter _, _, h, _ | .SetType _, _, h, _ | .BagType _, _, h, _ | .MapType _ _, _, h, _
  | .FunctionType _ _, _, h, _ | .ADTType _ _, _, h, _ | .RefinementType _ _ _, _, h, _
  | .PropType, _, h, _ | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    exact ⟨(collPrim_frag hp).1, (collPrim_spec hp).2.2, (collPrim_frag (D := D) hp).2.2⟩
/-- `tupKind_frag` of each type. -/
theorem tupKinds_frag {D : List Data} : ∀ {Ts : List Ty} {ks : List LK}, tupPrims Ts = some ks →
    tupFrags D Ts = true → FragTys D Ts ∧ plainQFields [] Ts = true ∧ fieldTyNL [] Ts = true
  | [], _, _, _ => ⟨trivial, rfl, rfl⟩
  | T :: Ts, _, h, hf => by
    obtain ⟨k, ks', -, h1, h2⟩ := tupKinds_cons h
    simp only [tupFrags, Bool.and_eq_true] at hf
    obtain ⟨a1, a2, a3⟩ := tupKind_frag h1 hf.1
    obtain ⟨b1, b2, b3⟩ := tupKinds_frag h2 hf.2
    exact ⟨⟨a1, b1⟩, by simp [plainQFields, a2, b2], by simp [fieldTyNL, a3, b3]⟩
end

mutual
/-- The typing at a sort of `tupPrim` is decided, in any program. -/
theorem tup_wf {O : Oracle} {P : Program} {E : Env} :
    ∀ {T : Ty} {k : LK} (v : Value), tupPrim T = some k → O.WF (.has_type P E v T)
  | .TupleType Ts, k, v, h => by
    obtain ⟨ks, hk, -⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    cases v
    case TupleV vs => exact wf_tuple_of (tups_wf vs hk)
    all_goals wf_leaf
  | .RealType, _, _, _ => by wf_leaf
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h | .RoundingModeType, _, _, h
  | .TypeParameter _, _, _, h | .SetType _, _, _, h | .BagType _, _, _, h | .MapType _ _, _, _, h
  | .FunctionType _ _, _, _, h | .ADTType _ _, _, _, h | .RefinementType _ _ _, _, _, h
  | .PropType, _, _, h | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h => by
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    exact has_type_wf_prim (collPrim_spec hp).1 _
/-- `tup_wf` of each value. -/
theorem tups_wf {O : Oracle} {P : Program} {E : Env} :
    ∀ {Ts : List Ty} {ks : List LK} (vs : List Value), tupPrims Ts = some ks →
      O.WF (.have_types P E vs Ts)
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, _, [], _ => by wf_leaf
  | T :: Ts, _, v :: vs, h => by
    obtain ⟨k, ks', -, h1, h2⟩ := tupKinds_cons h
    exact .have_types_cons (tup_wf v h1) (tups_wf vs h2)
end

mutual
/-- The values of a type whose sort is of `tupPrim` are values of the sort. -/
theorem tupPrim_hasV {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data} :
    ∀ {T : Ty} {k : LK} {E : Env} {v : Value}, tupPrim (erase T) = some k → FragTy D (erase T) →
      O.has_type P E v T = true → HasV D v (erase T)
  | .TupleType Ts, k, E, v, h, hF, hv => by
    simp only [erase] at h hF ⊢
    obtain ⟨ks, hk, -⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
    exact hasV_tuple_of hF (tupPrims_hasV hO hTW hk (fragTy_tuple hF).1 hvs)
  | .SigmaType ps U, k, E, v, h, hF, hv => by
    simp only [erase, append_types_eq] at h hF ⊢
    obtain ⟨ks, hk, -⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hv
    obtain ⟨ks1, ks2, h1, h2⟩ := tupKinds_append hk
    obtain ⟨k2, -, -, h2, -⟩ := tupKinds_cons h2
    exact hasV_tuple_of hF (sigma_hasV hO hTW h1 h2 (fragTy_tuple hF).1 hvs)
  | .RefinementType x U p, k, E, v, h, hF, hv => by
    simp only [erase] at h hF ⊢
    exact tupPrim_hasV hO hTW h hF ((has_type_ref hO hTW).mp hv).1
  | .RealType, _, _, _, _, _, hv => (real_has_type_iff hO).mp hv
  | .IntegerType, _, _, _, h, _, hv | .BooleanType, _, _, _, h, _, hv
  | .StringType, _, _, _, h, _, hv | .BVType _ _, _, _, _, h, _, hv => by
    simp only [erase] at h ⊢
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    exact collPrim_hasV hO hp hv
  | .UnitType, _, _, _, h, _, _ | .CharType, _, _, _, h, _, _ | .FPType _ _, _, _, _, h, _, _
  | .RoundingModeType, _, _, _, h, _, _ | .TypeParameter _, _, _, _, h, _, _
  | .SetType _, _, _, _, h, _, _ | .BagType _, _, _, _, h, _, _ | .MapType _ _, _, _, _, h, _, _
  | .FunctionType _ _, _, _, _, h, _, _ | .ADTType _ _, _, _, _, h, _, _
  | .PropType, _, _, _, h, _, _ | .PiType _ _, _, _, _, h, _, _ => by
    simp [erase, tupPrim, collPrim] at h
termination_by T => sizeOf T
/-- `tupPrim_hasV` of the components of a tuple. -/
theorem tupPrims_hasV {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data} :
    ∀ {Ts : List Ty} {ks : List LK} {E : Env} {vs : List Value}, tupPrims (erase_all Ts) = some ks →
      (∀ T ∈ erase_all Ts, FragTy D T) → List.Forall₂ (fun v T => O.has_type P E v T = true) vs Ts →
      List.Forall₂ (HasV D) vs (erase_all Ts)
  | [], _, _, _, _, _, h => by cases h; exact .nil
  | T :: Ts, _, _, _, hk, hF, h => by
    cases h with
    | cons h1 h2 =>
    simp only [erase_all] at hk hF ⊢
    obtain ⟨_, _, -, k1, k2⟩ := tupKinds_cons hk
    exact .cons (tupPrim_hasV hO hTW k1 (hF _ (.head _)) h1)
      (tupPrims_hasV hO hTW k2 (fun T hT => hF T (.tail _ hT)) h2)
termination_by Ts => sizeOf Ts
/-- `tupPrim_hasV` of the components of a dependent pair. -/
theorem sigma_hasV {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data} :
    ∀ {ps : List Param} {U : Ty} {ks : List LK} {k : LK} {E : Env} {vs : List Value},
      tupPrims (erase_params ps) = some ks → tupPrim (erase U) = some k →
      (∀ T ∈ erase_params ps ++ [erase U], FragTy D T) → SigmaTyped O P E vs ps U →
      List.Forall₂ (HasV D) vs (erase_params ps ++ [erase U])
  | [], U, _, _, E, vs, _, hk, hF, h => by
    match vs, h with
    | [v], h => exact .cons (tupPrim_hasV hO hTW hk (hF _ (by simp)) h) .nil
  | .Param x T :: ps, U, _, _, E, vs, hks, hk, hF, h => by
    match vs, h with
    | v :: vs, h =>
      simp only [SigmaTyped] at h
      simp only [erase_params] at hks hF ⊢
      obtain ⟨_, _, -, k1, k2⟩ := tupKinds_cons hks
      exact .cons (tupPrim_hasV hO hTW k1 (hF _ (by simp)) h.1)
        (sigma_hasV hO hTW k2 hk (fun T hT => hF T (by simp at hT ⊢; exact .inr hT)) h.2)
termination_by ps U => sizeOf ps + sizeOf U
end

mutual
/-- The values of a sort of `tupPrim` are of its kind, lowered to themselves alone, and are of the
sort in any program. -/
theorem tup_self {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data}
    {F : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap}
    {C : Codes} {CT : DCodes} :
    ∀ {T : Ty} {k : LK} {v : Value}, tupPrim T = some k → HasV D v T →
      Has F Cd k v ∧ VK K C k v v CT ∧ (∀ v', VK K C .any v v' CT → v' = v) ∧
        ∀ E, O.has_type P E v T = true
  | .TupleType Ts, k, v, h, hv => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    obtain ⟨vs, rfl, hvs⟩ := hasV_tuple hv
    obtain ⟨h1, h2, h3, h4⟩ := tups_self (P := P) (F := F) (Cd := Cd) (K := K) (C := C) (CT := CT)
      hO hTW hk hvs
    refine ⟨h1, by simpa only [VK] using h2, fun v' hr => ?_, fun E =>
      (has_type_tuple hO hTW).mpr ⟨vs, rfl, h4 E⟩⟩
    cases vk_any.mp hr with
    | prim h => simp [IsPrim] at h
    | tuple hrs => rw [h3 _ hrs]
    | @kind k _ _ hk _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
      · cases vk_data.mp h
      · simp [VK] at h
      · simp [VK] at h
  | .RealType, k, v, h, hv => by
    cases h
    cases v <;> simp only [HasV] at hv
    obtain ⟨q, rfl, rfl⟩ := hv
    exact ⟨.real (rat_canon q), vk_primLike rfl (T := F) (Cd := Cd) (.real (rat_canon q)), fun v' hr => any_prim hr rfl,
      fun E => (real_has_type_iff (D := D) hO).mpr (by simp only [HasV]; exact ⟨q, rfl, rfl⟩)⟩
  | .IntegerType, _, v, h, hv | .BooleanType, _, v, h, hv | .UnitType, _, v, h, hv
  | .CharType, _, v, h, hv | .StringType, _, v, h, hv | .BVType _ _, _, v, h, hv
  | .FPType _ _, _, v, h, hv | .RoundingModeType, _, v, h, hv | .TypeParameter _, _, v, h, hv
  | .SetType _, _, v, h, hv | .BagType _, _, v, h, hv | .MapType _ _, _, v, h, hv
  | .FunctionType _ _, _, v, h, hv | .ADTType _ _, _, v, h, hv
  | .RefinementType _ _ _, _, v, h, hv | .PropType, _, v, h, hv | .PiType _ _, _, v, h, hv
  | .SigmaType _ _, _, v, h, hv => by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [tupPrim] using h)
    obtain ⟨h1, h2⟩ := collPrim_has (T := F) (Cd := Cd) hp hv
    have hP : IsPrim v = true := isPrim_ofV h2
    refine ⟨h1, ?_, fun v' hr => any_prim hr hP, has_type_of_hasV_prim hO (collPrim_spec hp).1 hv⟩
    exact vk_primLike (PK.lk_primLike p) h1
/-- `tup_self` of each value. -/
theorem tups_self {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data}
    {F : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap}
    {C : Codes} {CT : DCodes} :
    ∀ {Ts : List Ty} {ks : List LK} {vs : List Value}, tupPrims Ts = some ks →
      List.Forall₂ (HasV D) vs Ts →
      Has F Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs vs CT ∧
        (∀ vs', AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs' → vs' = vs) ∧
        ∀ E, List.Forall₂ (fun v T => O.has_type P E v T = true) vs Ts
  | [], _, _, h, hv => by
    cases h; cases hv
    exact ⟨.tupleNil, by simp only [VKs], fun vs' hr => by cases hr; rfl, fun _ => .nil⟩
  | T :: Ts, _, _, h, hv => by
    cases hv with
    | cons hv hvs =>
    obtain ⟨k, ks, rfl, h1, h2⟩ := tupKinds_cons h
    obtain ⟨a1, a2, a3, a4⟩ := tup_self (P := P) (F := F) (Cd := Cd) (K := K) (C := C) (CT := CT)
      hO hTW h1 hv
    obtain ⟨b1, b2, b3, b4⟩ := tups_self (P := P) (F := F) (Cd := Cd) (K := K) (C := C) (CT := CT)
      hO hTW h2 hvs
    refine ⟨.tupleCons a1 b1, by simp only [VKs]; exact ⟨a2, b2⟩, fun vs' hr => ?_,
      fun E => .cons (a4 E) (b4 E)⟩
    cases hr with
    | cons hr hrs => rw [a3 _ (vk_any.mpr hr), b3 _ hrs]
end

theorem guardedTup_spec {T T' : Ty} {k : LK} (h : guardedTup T = some (T', k)) :
    erase T = T' ∧ tupPrim T' = some k ∧ ∃ Ts, T' = .TupleType Ts := by
  unfold guardedTup at h
  split at h
  · next Ts he =>
    obtain ⟨k', hk, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨he, hk, _, rfl⟩
  · cases h

theorem tupSym_spec {D : List Data} {T A : Ty} (h : tupSym D T A = true) :
    ∃ k, guardedTup T = some (A, k) ∧ FragTy D A ∧ plainQField [] A = true ∧
      fieldTyN [] A = true ∧ tupPrim A = some k := by
  unfold tupSym at h
  split at h
  · next T' k hg =>
    simp only [Bool.and_eq_true] at h
    cases Inox.Lowered.tyEq_eq _ _ _ h.1
    obtain ⟨-, hk, -⟩ := guardedTup_spec hg
    obtain ⟨h1, h2, h3⟩ := tupKind_frag hk h.2
    exact ⟨k, hg, h1, h2, h3, hk⟩
  · cases h

/-- The sort and the kind of the tuples of a type don't depend on the names of its variables. -/
theorem guardedTup_alpha {T U : Ty} (h : tyAlpha T U = true) : guardedTup T = guardedTup U := by
  unfold guardedTup; rw [tyAlpha_erase h]

theorem tupSym_alpha {D : List Data} {T U A : Ty} (h : tyAlpha T U = true)
    (hA : tupSym D T A = true) : tupSym D U A = true := by
  unfold tupSym at hA ⊢; rwa [← guardedTup_alpha h]

/-- `GuardUp` of a parameter of a type `T` of tuples (`guardedTup`), where the graph answers its
typing symbol by `typingGS` at a plain kind: the values of the sort of the query at which the symbol
is `true` are of the type `T`, and are lowered to themselves. -/
theorem guardUp_tup {G : Graph} {O : Oracle} (hO : O.Sound) {Ps P : Program}
    (hTW : O.TypingWF Ps) {D : List Data} (hD : DataOk D) (hPD : ProgData D P)
    {S : LSig} {C C' : Codes} {Cd : Vals} {CT : DCodes}
    {tys : List (Id × LK × Ty)} {g : Id} {T T' : Ty} {k : LK}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g0 k1 T1, tys.find? (·.1 == g) = some (g0, k1, T1) → tyAlpha T1 T = true →
      G g = some (typingGB (opn g) D O Ps S.cmap C' (.Env [] []) k1 T))
    (hg : tyGuard tys T g = true) (hcl : closedIn 100 [] T = true)
    (hA : tupSym D T T' = true) (hT : guardedTup T = some (T', k))
    (hinj : ∀ v v', plainQField [] T' = true → HasV D v T' → HasV D v' T' → trV D v = trV D v' →
      v = v') :
    GuardUp G O Ps P S C Cd CT (some g) T T' k := by
  unfold tyGuard at hg
  split at hg
  case h_2 => cases hg
  case h_1 g1 k1 T1 hf =>
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨hnf, hpl⟩, hTT⟩ := hg
  have hGg := hG _ _ _ hf hTT
  obtain ⟨k', hT', hF, hpq, hfN, hk⟩ := tupSym_spec hA
  cases hT'.symm.trans hT
  obtain ⟨he, -, Ts, hTs⟩ := guardedTup_spec hT
  have hnfn : isFnTy T = false := by
    cases hf : isFnTy T with
    | false => rfl
    | true => have := isFnTy_erase hf; rw [he, hTs] at this; cases this
  intro E' w
  have hwf : O.WF (.has_type P E' w T') := tup_wf w hk
  refine ⟨hwf, fun hwt => ⟨_, Inox.Lowered.guardVal_graph hGg rfl, fun hb E hE0 => ?_⟩⟩
  have hw : HasV D w T' :=
    hasV_of_has_type_k (ns := []) hO hD (by simp [fieldDataN]) hPD (sizeOf w + 1) w _ E'
      (Nat.lt_succ_self _) hfN hF hwf hwt
  obtain ⟨v', htr, k2, hlk, v, ht, hvk⟩ :=
    typingGB_noFn hnfn (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
  cases like_eq hnf hlk
  have hv : HasV D v T' := he ▸ tupPrim_hasV hO hTW (he ▸ hk) (he ▸ hF) ht
  obtain ⟨h1, h2, h3, -⟩ := tup_self (P := Ps) (F := S.kinds) (Cd := Cd) (K := S.cmap) (C := C)
    (CT := CT) hO hTW hk hw
  obtain ⟨-, -, h4, -⟩ := tup_self (P := Ps) (F := S.kinds) (Cd := Cd) (K := S.cmap) (C := C')
    (CT := .all) hO hTW hk hv
  rw [h4 _ (vk_sub (sub_any_plain hpl) hvk)] at htr
  rw [hinj _ _ hpq hv hw htr] at ht
  suffices h : O.has_type Ps E w T = true from
    ⟨w, hTW.not_false (q := .has_type Ps E w T) h, h1, h2, fun _ => h⟩
  cases E with
  | Env tys vars =>
  simp only [env_types] at hE0
  subst hE0
  have := hTW.respecting _ _ (sq_has_type_closed (P := Ps) (v := w) (tys := [])
    (E := []) (E' := vars) hcl)
  simp only [Oracle.answer] at this ⊢
  rw [← this]; exact ht

end Inox.Joined
