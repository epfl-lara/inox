/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ChainLower
import Inox.Joined.FoEq

/-!
# Lowering values of one class without collections

`lowerT_csame` leaves the lowering of sets, bags, maps and propositions to a hypothesis, since
`lowerT` keeps their elements as they are. Values without these outside closures (`NoColl`)
never reach them: values of one class at an erased type, the first without collections, are
lowered alike by codes that give the function values of one class one code.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Lowered (keyNF keyNFs mapEntryKey)

mutual
/-- `v` holds no function value, bag, proposition, set nor map: values related by `TR` to such a
value are that value (`tr_plain`), as sets and maps are the only values that `TR` relates up to
order. -/
def Plain : Value → Prop
  | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ | .SetV _ _ | .MapV _ _ _ _ => False
  | .TupleV vs | .ADTV _ _ vs => Plains vs
  | _ => True
/-- `Plain` of each value. -/
def Plains : List Value → Prop
  | [] => True
  | v :: vs => Plain v ∧ Plains vs
/-- `Plain` of the keys and the values of the entries of a map. -/
def PlainEs : List MapEntry → Prop
  | [] => True
  | .MapEntry a b :: es => Plain a ∧ Plain b ∧ PlainEs es
end

theorem plains_iff : ∀ {xs : List Value}, Plains xs ↔ ∀ x ∈ xs, Plain x
  | [] => by simp [Plains]
  | _ :: _ => by simp only [Plains, List.mem_cons, forall_eq_or_imp]; rw [plains_iff]

theorem plainEs_iff : ∀ {es : List MapEntry},
    PlainEs es ↔ ∀ k w, MapEntry.MapEntry k w ∈ es → Plain k ∧ Plain w
  | [] => by simp [PlainEs]
  | .MapEntry a b :: es => by
    simp only [PlainEs, List.mem_cons, MapEntry.MapEntry.injEq]
    rw [plainEs_iff]
    constructor
    · rintro ⟨ha, hb, h⟩ k w (⟨rfl, rfl⟩ | hm)
      · exact ⟨ha, hb⟩
      · exact h k w hm
    · intro h
      exact ⟨(h a b (.inl ⟨rfl, rfl⟩)).1, (h a b (.inl ⟨rfl, rfl⟩)).2,
        fun k w hm => h k w (.inr hm)⟩

theorem plain_of_prim {v : Value} (h : Inox.Encoded.IsPrim v = true) : Plain v := by
  cases v <;> simp_all [Inox.Encoded.IsPrim, Plain]

mutual
/-- `v` holds no bag, proposition, set nor map outside closures: `lowerT` lowers values related by
`TR` alike (`lowerT_cstepN`), as it keeps sets and maps as they are. -/
def NoColl : Value → Prop
  | .SetV _ _ | .MapV _ _ _ _ | .BagV _ _ | .PropV _ _ => False
  | .TupleV vs => NoColls vs
  | .ADTV _ _ vs => NoColls vs
  | _ => True
/-- `NoColl` of each value. -/
def NoColls : List Value → Prop
  | [] => True
  | v :: vs => NoColl v ∧ NoColls vs
end

/-- Erasing gives no refinement type. -/
theorem erase_ne_refine (x : Id) (U : Ty) (p : Expr) : ∀ T : Ty, erase T ≠ .RefinementType x U p
  | .RefinementType _ T _ => by rw [erase_refinement]; exact erase_ne_refine x U p T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [erase]

mutual
/-- A plain value is its normal form up to order. -/
theorem canonP_plain : ∀ (v : Value), Plain v → canonP v = v
  | .TupleV xs, h => by simp only [Plain] at h; simp only [canonP, canonPs_plain xs h]
  | .ADTV c t xs, h => by simp only [Plain] at h; simp only [canonP, canonPs_plain xs h]
  | .SetV _ _, h | .MapV _ _ _ _, h | .ClosureV _ _ _, h | .PropV _ _, h | .BagV _ _, h => by
    simp [Plain] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ => by simp [canonP]
theorem canonPs_plain : ∀ (xs : List Value), Plains xs → canonPs xs = xs
  | [], _ => by simp [canonPs]
  | x :: xs, h => by
    simp only [Plains] at h
    simp only [canonPs, canonP_plain x h.1, canonPs_plain xs h.2]
end

mutual
/-- A value whose normal form up to order is plain is plain. -/
theorem plain_of_canonP : ∀ (v : Value), Plain (canonP v) → Plain v
  | .TupleV xs, h => by simp only [canonP, Plain] at h ⊢; exact plains_of_canonPs xs h
  | .ADTV c t xs, h => by simp only [canonP, Plain] at h ⊢; exact plains_of_canonPs xs h
  | .SetV _ _, h | .MapV _ _ _ _, h => by simp [canonP, Plain] at h
  | .ClosureV _ _ _, h | .PropV _ _, h | .BagV _ _, h => by simp [canonP] at h; exact h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ => by simp [Plain]
theorem plains_of_canonPs : ∀ (xs : List Value), Plains (canonPs xs) → Plains xs
  | [], _ => by simp [Plains]
  | x :: xs, h => by
    simp only [canonPs, Plains] at h ⊢
    exact ⟨plain_of_canonP x h.1, plains_of_canonPs xs h.2⟩
end

mutual
/-- A value without collections outside closures is its normal form up to order. -/
theorem canonP_noColl : ∀ (v : Value), NoColl v → canonP v = v
  | .TupleV xs, h => by simp only [NoColl] at h; simp only [canonP, canonPs_noColls xs h]
  | .ADTV c t xs, h => by simp only [NoColl] at h; simp only [canonP, canonPs_noColls xs h]
  | .SetV _ _, h | .MapV _ _ _ _, h | .PropV _ _, h | .BagV _ _, h => by simp [NoColl] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .ClosureV _ _ _, _ => by simp [canonP]
theorem canonPs_noColls : ∀ (xs : List Value), NoColls xs → canonPs xs = xs
  | [], _ => by simp [canonPs]
  | x :: xs, h => by
    simp only [NoColls] at h
    simp only [canonPs, canonP_noColl x h.1, canonPs_noColls xs h.2]
end

mutual
/-- A value holds collections outside closures as its normal form up to order does. -/
theorem noColl_canonP : ∀ (v : Value), NoColl (canonP v) ↔ NoColl v
  | .TupleV xs => by simp only [canonP, NoColl]; exact noColls_canonPs xs
  | .ADTV c t xs => by simp only [canonP, NoColl]; exact noColls_canonPs xs
  | .SetV _ _ | .MapV _ _ _ _ => by simp [canonP, NoColl]
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ => by simp [canonP]
theorem noColls_canonPs : ∀ (xs : List Value), NoColls (canonPs xs) ↔ NoColls xs
  | [] => by simp [canonPs]
  | x :: xs => by simp only [canonPs, NoColls]; rw [noColl_canonP x, noColls_canonPs xs]
end

variable {O : Oracle} {P : Program}

mutual
/-- Values related by `TR`, one of them plain, are the same value. -/
theorem tr_plain : ∀ {T : Ty} {a b : Value}, TR O P T a b → Plain a ∨ Plain b → a = b
  | _, _, _, .base _, _ => rfl
  | _, _, _, .refine h, hp => tr_plain h hp
  | _, a, b, .perm _ _ _ h, hp => by
    rcases hp with hp | hp
    · rw [canonP_plain a hp] at h
      have hb := plain_of_canonP b (h ▸ hp)
      rw [canonP_plain b hb] at h
      exact h
    · rw [canonP_plain b hp] at h
      have ha := plain_of_canonP a (h ▸ hp)
      rw [canonP_plain a ha] at h
      exact h
  | _, _, _, .mapS .., hp => by simp [Plain] at hp
  | _, _, _, .fo _ _ _ _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩, hp => by
    subst hf hg; simp [Plain] at hp
  | _, _, _, .clo .., hp | _, _, _, .prop .., hp | _, _, _, .bag _, hp => by simp [Plain] at hp
  | _, _, _, .tuple h, hp => by simp only [Plain] at hp; rw [trl_plain h hp]
  | _, _, _, .adt _ h _ _, hp => by simp only [Plain] at hp; rw [trl_plain h hp]
  | _, _, _, .set _, hp | _, _, _, .map _ _, hp => by simp [Plain] at hp
theorem trl_plain : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    Plains xs ∨ Plains ys → xs = ys
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hp => by
    simp only [Plains] at hp
    rw [tr_plain h (hp.imp (·.1) (·.1)), trl_plain t (hp.imp (·.2) (·.2))]
theorem tre_plain : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys →
    Plains xs ∨ Plains ys → xs = ys
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hp => by
    simp only [Plains] at hp
    rw [tr_plain h (hp.imp (·.1) (·.1)), tre_plain t (hp.imp (·.2) (·.2))]
theorem trm_plain : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    PlainEs xs ∨ PlainEs ys → xs = ys
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons h hv t, hp => by
    simp only [PlainEs] at hp
    rw [tr_plain h (hp.imp (·.1) (·.1)), tr_plain hv (hp.imp (·.2.1) (·.2.1)),
      trm_plain t (hp.imp (·.2.2) (·.2.2))]
end

/-- Values of one class, one of them plain, are the same value. -/
theorem csame_plain {T : Ty} {a b : Value} (h : CSame O P T a b) : Plain a ∨ Plain b → a = b := by
  induction h with
  | step h => exact tr_plain h.1
  | symm _ ih => exact fun hp => (ih hp.symm).symm
  | trans _ _ ih1 ih2 =>
    rintro (hp | hp)
    · have e1 := ih1 (.inl hp); subst e1; exact ih2 (.inl hp)
    · have e2 := ih2 (.inr hp); subst e2; exact ih1 (.inr hp)

mutual
/-- Values related by `TR` hold collections outside closures alike. -/
theorem noColl_tr : ∀ {T : Ty} {a b : Value}, TR O P T a b → (NoColl a ↔ NoColl b)
  | _, _, _, .base _ => Iff.rfl
  | _, _, _, .tuple h => by simp only [NoColl]; exact noColls_trl h
  | _, _, _, .adt _ h _ _ => by simp only [NoColl]; exact noColls_trl h
  | _, _, _, .fo _ _ _ _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩ => by subst hf hg; simp [NoColl]
  | _, _, _, .prop .. => by simp [NoColl]
  | _, _, _, .set _ | _, _, _, .bag _ | _, _, _, .map _ _ | _, _, _, .mapS .. => by simp [NoColl]
  | _, _, _, .refine h => noColl_tr h
  | _, a, b, .perm _ _ _ h => by rw [← noColl_canonP a, h, noColl_canonP b]
  | _, _, _, .clo .. => by simp [NoColl]
/-- `noColl_tr` position by position. -/
theorem noColls_trl : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    (NoColls xs ↔ NoColls ys)
  | _, _, _, .nil => Iff.rfl
  | _, _, _, .cons h t => by simp only [NoColls]; rw [noColl_tr h, noColls_trl t]
end

/-- Values of one class hold collections outside closures alike. -/
theorem noColl_csame {T : Ty} {a b : Value} (h : CSame O P T a b) : NoColl a ↔ NoColl b := by
  induction h with
  | step h => exact noColl_tr h.1
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

section
variable {c : Ty → Value → Int} {K : Id → Option Id}
  (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
    CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b)

include hF

omit hF in
mutual
/-- Values of one step of a class at an erased type, without collections, are lowered alike. -/
theorem lowerT_cstepN
    (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b) :
    ∀ {T : Ty} {a b : Value}, erase T = T → TR O P T a b → TR O P T b a →
    TR O P T a a → TR O P T b b → NoColl a →
    lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b
  | _, _, _, hT, .tuple h1, h2, h3, h4, hN => by
    simp only [erase, Ty.TupleType.injEq] at hT
    simp only [lowerT]
    rw [lowerTs_cstepN hF hT h1 (tr_tuple_inv h2) (tr_tuple_inv h3) (tr_tuple_inv h4) hN]
  | _, _, _, _, .adt (Fs := Fs) (xs := xs) (ys := ys) hF1 h1 _ _, h2, h3, h4, hN => by
    obtain ⟨-, -, Fs2, hF2, h2⟩ := tr_adt_inv h2
    obtain ⟨-, -, Fs3, hF3, h3⟩ := tr_adt_inv h3
    obtain ⟨-, -, Fs4, hF4, h4⟩ := tr_adt_inv h4
    rw [hF1] at hF2 hF3 hF4
    cases hF2; cases hF3; cases hF4
    simp only [lowerT, hF1]
    rw [lowerTs_erase Fs xs, lowerTs_erase Fs ys,
      lowerTs_cstepN hF (erase_all_erase_all Fs) h1 h2 h3 h4 hN]
  | _, _, _, hT, .fo hlev res bnd hrel hev ⟨ps, b, e, hf⟩ ⟨ps', b', e', hg⟩, h2, h3, h4, _ => by
    subst hf hg
    simp only [lowerT]
    rw [hT, hF _ _ _ _ hT ⟨.fo hlev res bnd hrel hev ⟨ps, b, e, rfl⟩ ⟨ps', b', e', rfl⟩, h2, h3, h4⟩]
  | _, _, _, hT, h1@(.clo ..), h2, h3, h4, _ => by
    simp only [lowerT]
    rw [hT, hF _ _ _ _ hT ⟨h1, h2, h3, h4⟩]
  | _, _, _, _, .base _, _, _, _, _ => rfl
  | _, _, _, hT, .refine _, _, _, _, _ => absurd hT (erase_ne_refine _ _ _ _)
  | _, _, _, _, .prop .., _, _, _, hN => by simp [NoColl] at hN
  | _, _, _, _, .set _, _, _, _, hN | _, _, _, _, .bag _, _, _, _, hN
  | _, _, _, _, .mapS .., _, _, _, hN | _, _, _, _, .map _ _, _, _, _, hN => by simp [NoColl] at hN
  | _, a, b, _, .perm _ _ _ h, _, _, _, hN => by
    have hb : NoColl b := (noColl_canonP b).mp (h ▸ (noColl_canonP a).mpr hN)
    have e : a = b := by rw [← canonP_noColl a hN, h, canonP_noColl b hb]
    rw [e]
/-- `lowerT_cstepN` position by position. -/
theorem lowerTs_cstepN
    (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b) :
    ∀ {Ts : List Ty} {xs ys : List Value}, erase_all Ts = Ts →
    TRL O P Ts xs ys → TRL O P Ts ys xs → TRL O P Ts xs xs → TRL O P Ts ys ys → NoColls xs →
    lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts xs =
      lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts ys
  | _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, hT, .cons h t, h2, h3, h4, hN => by
    simp only [erase_all_cons, List.cons.injEq] at hT
    obtain ⟨h2, t2⟩ := trl_inv h2
    obtain ⟨h3, t3⟩ := trl_inv h3
    obtain ⟨h4, t4⟩ := trl_inv h4
    simp only [NoColls] at hN
    simp only [lowerTs]
    rw [lowerT_cstepN hF hT.1 h h2 h3 h4 hN.1, lowerTs_cstepN hF hT.2 t t2 t3 t4 hN.2]
end

/-- Values of one class at an erased type, the first without collections, are lowered alike. -/
theorem lowerT_csameN {T : Ty} (hT : erase T = T) {a b : Value} (h : CSame O P T a b)
    (hN : NoColl a) :
    lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b := by
  induction h with
  | step h => exact lowerT_cstepN hF hT h.1 h.2.1 h.2.2.1 h.2.2.2 hN
  | symm h ih => exact (ih ((noColl_csame h).mpr hN)).symm
  | trans h _ ih1 ih2 => exact (ih1 hN).trans (ih2 ((noColl_csame h).mp hN))

end

theorem tparam_perm {x : Id} {a b : Value} (ha : valTy (pCs P) (pSs P) (.TypeParameter x) a = true)
    (hb : valTy (pCs P) (pSs P) (.TypeParameter x) b = true) (hc : canonP a = canonP b) : a = b := by
  cases a <;> cases b <;> simp_all [valTy, baseV, canonP]

/-- Values of one class at a type parameter are the same value. -/
theorem csame_tparam {x : Id} {a b : Value} (h : CSame O P (.TypeParameter x) a b) : a = b := by
  induction h with
  | step h =>
    obtain ⟨h1, -⟩ := h
    cases h1 with
    | base _ => rfl
    | perm _ ha hb hc => exact tparam_perm ha hb hc
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Values of one class at the erasure of `U`, the second without collections, are lowered
alike at `U`, as the results of applications are, by codes at erased types that give the function
values of one class one code. -/
theorem lowerIn_csame {c : Ty → Value → Int} {K : Id → Option Id} {τ : List (Id × Id)}
    (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b)
    {U : Ty} {a b : Value} (h : CSame O P (erase U) a b) (hN : NoColl b) :
    lowerIn (pCs P) (pSs P) (fun T => c (erase T)) K τ U a =
      lowerIn (pCs P) (pSs P) (fun T => c (erase T)) K τ U b := by
  cases hw : wrapTy τ U with
  | some d =>
    cases U <;> simp only [wrapTy, reduceCtorEq] at hw
    rw [csame_tparam h]
  | none =>
    rw [lowerIn_none hw, lowerIn_none hw, lowerT_erase U a, lowerT_erase U b]
    exact lowerT_csameN hF (erase_erase U) h ((noColl_csame h).mpr hN)

/-- Entries of a map whose keys and values are plain. -/
def PlainE (es : List MapEntry) : Prop := ∀ a b, MapEntry.MapEntry a b ∈ es → Plain a ∧ Plain b

/-- A result of the type `U` without collections outside closures, but for sets and maps, which
`lowerR` lowers member by member: their elements, and the keys, values and defaults of maps, are
plain. -/
def NoCollR (U : Ty) (v : Value) : Prop :=
  match U, v with
  | .SetType _, .SetV _ xs => ∀ x ∈ xs, Plain x
  | .MapType _ _, .MapV _ _ es d => PlainE es ∧ Plain d
  | _, _ => NoColl v

theorem noCollR_other {U : Ty} (h : lowR U = false) (v : Value) : NoCollR U v ↔ NoColl v := by
  cases U <;> simp_all [NoCollR, lowR]

/-- Values with the same normal form up to order, one of them plain, are the same value. -/
theorem eq_of_canonP {a b : Value} (h : canonP a = canonP b) (hp : Plain a ∨ Plain b) : a = b := by
  rcases hp with hp | hp
  · rw [canonP_plain a hp] at h
    have hb := plain_of_canonP b (h ▸ hp)
    rw [canonP_plain b hb] at h
    exact h
  · rw [canonP_plain b hp] at h
    have ha := plain_of_canonP a (h ▸ hp)
    rw [canonP_plain a ha] at h
    exact h

/-- Lists of the same classes, one of plain values, are of plain values with the same members. -/
theorem classEq_plain {xs ys : List Value} (h : ClassEq xs ys) (hy : ∀ y ∈ ys, Plain y) :
    (∀ x ∈ xs, Plain x) ∧ ∀ z, z ∈ xs ↔ z ∈ ys := by
  have hc : ∀ κ, (cls κ xs).map canonP = cls κ ys := fun κ => by
    have e := h κ
    rw [canonPs_eq_map, canonPs_eq_map] at e
    rw [e]
    conv_rhs => rw [← List.map_id (cls κ ys)]
    exact List.map_congr_left fun y hm => canonP_plain y (hy y (List.mem_of_mem_filter hm))
  have hpx : ∀ x ∈ xs, Plain x ∧ canonP x ∈ ys := by
    intro x hx
    have hm : canonP x ∈ (cls (eqKey x) xs).map canonP :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, by simp⟩)
    rw [hc] at hm
    have hy' := List.mem_of_mem_filter hm
    exact ⟨plain_of_canonP x (hy _ hy'), hy'⟩
  refine ⟨fun x hx => (hpx x hx).1, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rw [← canonP_plain z (hpx z hz).1]; exact (hpx z hz).2
  · have hm : z ∈ cls (eqKey z) ys := List.mem_filter.mpr ⟨hz, by simp⟩
    rw [← hc] at hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hxs := List.mem_of_mem_filter hx
    rw [canonP_plain x (hpx x hxs).1]; exact hxs

theorem canonPE_plainE : ∀ {es : List MapEntry}, PlainE es → canonPE es = es
  | [], _ => by simp [canonPE]
  | .MapEntry a b :: es, h => by
    have hab := h a b (.head _)
    simp only [canonPE, canonP_plain a hab.1, canonP_plain b hab.2,
      canonPE_plainE (fun x y hm => h x y (.tail _ hm))]

theorem plainE_of_canonPE : ∀ {es : List MapEntry}, PlainE (canonPE es) → PlainE es
  | [], _ => fun _ _ h => by cases h
  | .MapEntry a b :: es, h => by
    simp only [canonPE] at h
    have hab := h _ _ (.head _)
    have ih := plainE_of_canonPE (es := es) fun x y hm => h x y (.tail _ hm)
    intro x y hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ⟨plain_of_canonP _ hab.1, plain_of_canonP _ hab.2⟩
    · exact ih x y hm

theorem plainE_clsE {es : List MapEntry} (h : PlainE es) (κ : Int) : PlainE (clsE κ es) :=
  fun a b hm => h a b (List.mem_of_mem_filter hm)

/-- Entries of the same classes of keys as plain ones are plain. -/
theorem plainE_of_clsE {xs ys : List MapEntry} (h : ∀ κ, clsE κ xs = clsE κ ys) (hy : PlainE ys) :
    PlainE xs := fun a b hm => by
  have hm' : MapEntry.MapEntry a b ∈ clsE (eqKey a) xs :=
    List.mem_filter.mpr ⟨hm, by simp [entryKey]⟩
  rw [h] at hm'
  exact hy a b (List.mem_of_mem_filter hm')

/-- Entries of the same classes of keys up to order, one of them plain, are plain, with the same
entries of each class. -/
theorem mapClassEq_plain {xs ys : List MapEntry} (h : MapClassEqX xs ys) (hy : PlainE ys) :
    PlainE xs ∧ ∀ κ, clsE κ xs = clsE κ ys := by
  have hc : ∀ κ, clsE κ xs = clsE κ ys := fun κ => by
    have e := h κ
    rw [canonPE_plainE (plainE_clsE hy κ)] at e
    have hx : PlainE (clsE κ xs) := plainE_of_canonPE (by rw [e]; exact plainE_clsE hy κ)
    rwa [canonPE_plainE hx] at e
  exact ⟨plainE_of_clsE hc hy, hc⟩

/-- Sets related by `TR`, the elements of one of them plain, have plain elements, the same. -/
theorem tr_set_plain {E : Ty} {a b : Value} (h : TR O P (.SetType E) a b) :
    ∃ t xs t' ys, a = .SetV t xs ∧ b = .SetV t' ys ∧
      ((∀ x ∈ xs, Plain x) ∨ (∀ y ∈ ys, Plain y) →
        (∀ x ∈ xs, Plain x) ∧ (∀ y ∈ ys, Plain y) ∧ ∀ z, z ∈ xs ↔ z ∈ ys) := by
  cases h with
  | base h => cases a <;> simp [baseV] at h
  | set h =>
    refine ⟨_, _, _, _, rfl, rfl, fun hp => ?_⟩
    have e := tre_plain h (hp.imp plains_iff.mpr plains_iff.mpr)
    subst e
    have hq := hp.elim id id
    exact ⟨hq, hq, fun _ => Iff.rfl⟩
  | perm _ ha hb h =>
    cases a <;> simp [valTy, baseV] at ha
    cases b <;> simp [valTy, baseV] at hb
    refine ⟨_, _, _, _, rfl, rfl, fun hp => ?_⟩
    have hc := (canonP_set_iff.mp h).2
    rcases hp with hx | hy
    · obtain ⟨hy, hm⟩ := classEq_plain (classEq_symm hc) hx
      exact ⟨hx, hy, fun z => (hm z).symm⟩
    · obtain ⟨hx, hm⟩ := classEq_plain hc hy
      exact ⟨hx, hy, hm⟩

mutual
/-- Dropping the type arguments of datatype values keeps their normal form for the equality. -/
theorem canonD_keyNF : ∀ v : Value, canonD (keyNF v) = canonD v
  | .ADTV c _ vs => by simp only [keyNF, canonD, canonDs_keyNFs]
  | .TupleV vs => by simp only [keyNF, canonD, canonDs_keyNFs]
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .ClosureV _ _ _ | .BagV _ _ | .PropV _ _ | .MapV _ _ _ _ => by
    simp only [keyNF]
  | .SetV t xs => by
    have h := canonDs_keyNFs xs
    simp only [keyNF, canonD, Value.SetV.injEq, true_and]
    rw [sortV_dedup_eq_iff]
    intro v
    rw [← h]
    simp only [canonDs_eq_map, List.mem_map, Lowered.mem_setRep]
/-- `canonD_keyNF` of each value. -/
theorem canonDs_keyNFs : ∀ vs : List Value, canonDs (keyNFs vs) = canonDs vs
  | [] => by simp only [keyNFs]
  | v :: vs => by simp only [keyNFs, canonDs, canonD_keyNF v, canonDs_keyNFs vs]
end

theorem eqKey_of_keyNF {a b : Value} (h : keyNF a = keyNF b) : eqKey a = eqKey b := by
  simp only [eqKey]; rw [← canonD_keyNF a, ← canonD_keyNF b, h]

open Classical in
/-- The entries of a class of the equality whose keys are of the class `keyNF` of one of them are
those of the map. -/
theorem keyCls_clsE {κ : Int} {e : MapEntry} (he : eqKey (entryKey e) = κ) (l : List MapEntry) :
    Lowered.keyCls (keyNF (mapEntryKey e)) (clsE κ l) = Lowered.keyCls (keyNF (mapEntryKey e)) l := by
  simp only [Lowered.keyCls, clsE, List.filter_filter]
  apply List.filter_congr
  intro f _
  by_cases hf : keyNF (mapEntryKey f) = keyNF (mapEntryKey e)
  · have : eqKey (entryKey f) = κ := by
      rw [← he]; cases f; cases e; exact eqKey_of_keyNF hf
    simp [hf, this]
  · simp [hf]

open Classical in
/-- Dropping the lone entries of the default keeps the classes of the equality apart. -/
theorem clsE_dropX (d : Value) (κ : Int) (l : List MapEntry) :
    clsE κ (Lowered.dropX d l) = Lowered.dropX d (clsE κ l) := by
  have hk := fun e (he : eqKey (entryKey e) = κ) => keyCls_clsE (l := l) he
  simp only [clsE] at hk
  simp only [Lowered.dropX, clsE, List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases he : eqKey (entryKey e) = κ
  · simp [he, hk e he]
  · simp [he]

/-- Maps with the same entries of each class of keys have the same entries in the order of the
codes of their keys. -/
theorem sortKeys_eq {xs ys : List MapEntry} (h : ∀ κ, clsE κ xs = clsE κ ys) :
    sortKeys xs = sortKeys ys := by
  have hs : ∀ es, sortKeys es = sortBy (fun e => vcode (keyNF (mapEntryKey e))) es := fun _ => rfl
  rw [hs, hs, sortBy_eq_iff (fun e => vcode (keyNF (mapEntryKey e)))]
  intro γ
  by_cases hx : ∃ e ∈ xs ++ ys, vcode (keyNF (mapEntryKey e)) = γ
  · obtain ⟨e₀, -, he₀⟩ := hx
    have hk : ∀ e, vcode (keyNF (mapEntryKey e)) = γ → eqKey (entryKey e) = eqKey (entryKey e₀) := by
      intro e he
      have := congrArg canonD (vcode_inj (he.trans he₀.symm))
      rw [canonD_keyNF, canonD_keyNF] at this
      cases e; cases e₀; simp only [mapEntryKey, entryKey, eqKey] at this ⊢; rw [this]
    have hf : ∀ l : List MapEntry, l.filter (fun e => decide (vcode (keyNF (mapEntryKey e)) = γ)) =
        (clsE (eqKey (entryKey e₀)) l).filter
          (fun e => decide (vcode (keyNF (mapEntryKey e)) = γ)) := by
      intro l
      simp only [clsE, List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases he : vcode (keyNF (mapEntryKey e)) = γ
      · simp [he, hk e he]
      · simp [he]
    rw [hf xs, hf ys, h]
  · push Not at hx
    rw [List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr]
    · intro e he; simpa using hx e (List.mem_append_right _ he)
    · intro e he; simpa using hx e (List.mem_append_left _ he)

mutual
/-- The normal form of a plain value for the equality is that of the keys of maps. -/
theorem canonD_plain : ∀ v : Value, Plain v → canonD v = keyNF v
  | .TupleV xs, h => by simp only [Plain] at h; simp only [canonD, keyNF, canonDs_plain xs h]
  | .ADTV c t xs, h => by simp only [Plain] at h; simp only [canonD, keyNF, canonDs_plain xs h]
  | .SetV _ _, h | .MapV _ _ _ _, h | .ClosureV _ _ _, h | .PropV _ _, h | .BagV _ _, h => by
    simp [Plain] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ => by simp [canonD, keyNF]
/-- `canonD_plain` of each value. -/
theorem canonDs_plain : ∀ vs : List Value, Plains vs → canonDs vs = keyNFs vs
  | [], _ => by simp [canonDs, keyNFs]
  | v :: vs, h => by
    simp only [Plains] at h
    simp only [canonDs, keyNFs, canonD_plain v h.1, canonDs_plain vs h.2]
end

/-- Plain keys of one class of the equality have the same normal form of keys. -/
theorem keyNF_of_eqKey {a b : Value} (ha : Plain a) (hb : Plain b) (h : eqKey a = eqKey b) :
    keyNF a = keyNF b := by
  rw [← canonD_plain a ha, ← canonD_plain b hb]; exact eqKey_eq_iff.mp h

/-- A key of `scalarK` is plain. -/
theorem plain_of_scalarK : ∀ {v : Value}, scalarK v = true → Plain v
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ => by simp [Plain]
  | .TupleV _, h | .ADTV _ _ _, h | .SetV _ _, h | .MapV _ _ _ _, h | .ClosureV _ _ _, h
  | .PropV _ _, h | .BagV _ _, h => by simp [scalarK] at h

/-- Entries that are plain but for a lone entry of the plain value `δ` at a key of `scalarK` are
plain. -/
theorem plainE_of_dropC {δ : Value} (hδ : Plain δ) :
    ∀ {l : List MapEntry}, PlainE (dropC δ l) → PlainE l
  | [], _ => fun _ _ h => by cases h
  | [.MapEntry a b], h => by
    by_cases hx : entryVal (.MapEntry a b) = δ ∧ scalarK (entryKey (.MapEntry a b)) = true
    · intro a' b' hm
      simp only [List.mem_singleton, MapEntry.MapEntry.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [entryVal, entryKey] at hx
      exact ⟨plain_of_scalarK hx.2, hx.1 ▸ hδ⟩
    · simpa only [dropC, ite_eq_right hx] using h
  | _ :: _ :: _, h => h

open Classical in
/-- A plain class of keys of the equality is one class of the normal form of keys, of which
`Lowered.dropX` drops a lone entry of the default. -/
theorem dropX_cls {d : Value} {κ : Int} {l : List MapEntry} (hp : PlainE l)
    (hk : ∀ e ∈ l, eqKey (entryKey e) = κ) : Lowered.dropX d l = Lowered.dropC d l := by
  cases l with
  | nil => simp [Lowered.dropX, Lowered.dropC]
  | cons e0 l0 =>
    have hpk : ∀ e ∈ e0 :: l0, Plain (entryKey e) := fun e he => by
      cases e; exact (hp _ _ he).1
    have hall : ∀ e ∈ e0 :: l0,
        Lowered.keyCls (keyNF (Lowered.mapEntryKey e)) (e0 :: l0) = e0 :: l0 := fun e he => by
      simp only [Lowered.keyCls]
      refine List.filter_eq_self.mpr fun f hf => ?_
      have := keyNF_of_eqKey (hpk f hf) (hpk e he) ((hk f hf).trans (hk e he).symm)
      cases e; cases f
      simp only [Lowered.mapEntryKey, entryKey] at this ⊢
      simp [this]
    simp only [Lowered.dropX]
    have : ∀ f ∈ e0 :: l0, (!decide ((Lowered.keyCls (keyNF (Lowered.mapEntryKey f)) (e0 :: l0)).length = 1 ∧
        Lowered.mapEntryVal f = d)) = !decide ((e0 :: l0).length = 1 ∧ Lowered.mapEntryVal f = d) :=
      fun f hf => by rw [hall f hf]
    rw [List.filter_congr this]
    cases l0 with
    | nil => by_cases h0 : Lowered.mapEntryVal e0 = d <;> simp [Lowered.dropC, h0]
    | cons e1 l1 => simp [Lowered.dropC]

/-- `Lowered.dropC` drops what `dropC` drops. -/
theorem lowDropC_dropC (d : Value) : ∀ l : List MapEntry,
    Lowered.dropC d (dropC d l) = Lowered.dropC d l
  | [] => rfl
  | [e] => by
    by_cases hx : entryVal e = d ∧ scalarK (entryKey e) = true
    · have hv : Lowered.mapEntryVal e = d := by cases e; exact hx.1
      simp only [dropC, ite_eq_left hx]; simp [Lowered.dropC, hv]
    · simp only [dropC, ite_eq_right hx]
  | _ :: _ :: _ => rfl

/-- Entries of the same classes of keys up to order and lone entries of the plain default `d`
at keys of `scalarK`, one of them plain, are plain, with the same entries of each class once the
lone entries of `d` are dropped. -/
theorem mapClassEq_plainD {d : Value} (hd : Plain d) {xs ys : List MapEntry}
    (h : MapClassEq d xs ys) (hy : PlainE ys) :
    PlainE xs ∧ ∀ κ, clsE κ (Lowered.dropX d xs) = clsE κ (Lowered.dropX d ys) := by
  have hcy : ∀ κ, canonPE (clsE κ ys) = clsE κ ys := fun κ => canonPE_plainE (plainE_clsE hy κ)
  have hsub : ∀ l : List MapEntry, PlainE l → PlainE (dropC d l) := fun l hl => by
    match l with
    | [] => exact hl
    | [e] =>
      simp only [dropC]
      split
      · exact fun _ _ h => by cases h
      · exact hl
    | _ :: _ :: _ => exact hl
  have hcx : ∀ κ, PlainE (clsE κ xs) := fun κ => by
    have e := h κ
    rw [hcy] at e
    exact plainE_of_canonPE (plainE_of_dropC hd (by rw [e]; exact hsub _ (plainE_clsE hy κ)))
  have hx : PlainE xs := fun a b hm => hcx (eqKey a) a b (List.mem_filter.mpr ⟨hm, by simp [entryKey]⟩)
  refine ⟨hx, fun κ => ?_⟩
  have hk : ∀ l : List MapEntry, ∀ e ∈ clsE κ l, eqKey (entryKey e) = κ := fun l e he => by
    simpa using (List.mem_filter.mp he).2
  rw [clsE_dropX, clsE_dropX, dropX_cls (plainE_clsE hx κ) (hk xs),
    dropX_cls (plainE_clsE hy κ) (hk ys), ← lowDropC_dropC, ← lowDropC_dropC d (clsE κ ys)]
  have e := h κ
  rw [hcy, canonPE_plainE (plainE_clsE hx κ)] at e
  rw [e]

/-- Maps related by `TR`, the entries and default of one of them plain, have plain entries and
defaults, the same default and the same entries of each class of keys once the lone entries of the
default are dropped (`Lowered.dropX`), as the lowering drops them. -/
theorem tr_map_plain {A B : Ty} {a b : Value} (h : TR O P (.MapType A B) a b) :
    ∃ t u xs d t' u' ys d', a = .MapV t u xs d ∧ b = .MapV t' u' ys d' ∧
      ((PlainE xs ∧ Plain d) ∨ (PlainE ys ∧ Plain d') →
        PlainE xs ∧ Plain d ∧ PlainE ys ∧ Plain d' ∧ d = d' ∧
          ∀ κ, clsE κ (Lowered.dropX d xs) = clsE κ (Lowered.dropX d ys)) := by
  cases h with
  | base h => cases a <;> simp [baseV] at h
  | map h hd =>
    refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun hp => ?_⟩
    have e1 := trm_plain h (hp.imp (fun p => plainEs_iff.mpr p.1) (fun p => plainEs_iff.mpr p.1))
    have e2 := tr_plain hd (hp.imp (·.2) (·.2))
    subst e1 e2
    have hq := hp.elim id id
    exact ⟨hq.1, hq.2, hq.1, hq.2, rfl, fun _ => rfl⟩
  | mapS _ h hd =>
    refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun hp => ?_⟩
    have e2 := tr_plain hd (hp.imp (·.2) (·.2))
    subst e2
    have hc := fun κ => trm_plain (h κ) (hp.imp (fun p => plainEs_iff.mpr (plainE_clsE p.1 κ))
      (fun p => plainEs_iff.mpr (plainE_clsE p.1 κ)))
    rcases hp with ⟨hx, hd⟩ | ⟨hy, hd⟩
    · exact ⟨hx, hd, plainE_of_clsE (fun κ => (hc κ).symm) hx, hd, rfl,
        fun κ => by rw [clsE_dropX, clsE_dropX, hc κ]⟩
    · exact ⟨plainE_of_clsE hc hy, hd, hy, hd, rfl, fun κ => by rw [clsE_dropX, clsE_dropX, hc κ]⟩
  | perm _ ha hb h =>
    cases a <;> simp [valTy, baseV] at ha
    cases b <;> simp [valTy, baseV] at hb
    refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun hp => ?_⟩
    obtain ⟨-, -, hm, hd⟩ := canonP_map_iff.mp h
    rcases hp with ⟨hx, hdx⟩ | ⟨hy, hdy⟩
    · have hdy := plain_of_canonP _ (by rw [← hd, canonP_plain _ hdx]; exact hdx)
      have e : _ = _ := (canonP_plain _ hdx).symm.trans (hd.trans (canonP_plain _ hdy))
      subst e
      rw [canonP_plain _ hdx] at hm
      obtain ⟨hy, hc⟩ := mapClassEq_plainD hdx (fun κ => (hm κ).symm) hx
      exact ⟨hx, hdx, hy, hdx, rfl, fun κ => (hc κ).symm⟩
    · have hdx := plain_of_canonP _ (by rw [hd, canonP_plain _ hdy]; exact hdy)
      have e : _ = _ := (canonP_plain _ hdx).symm.trans (hd.trans (canonP_plain _ hdy))
      subst e
      rw [canonP_plain _ hdx] at hm
      obtain ⟨hx, hc⟩ := mapClassEq_plainD hdx hm hy
      exact ⟨hx, hdx, hy, hdx, rfl, hc⟩

section
variable {c : Ty → Value → Int} {K : Id → Option Id} {τ : List (Id × Id)}
  (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
    CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b)

include hF

/-- Values of one class at the erasure of `U`, the second without collections outside closures
but for sets and maps of plain values (`NoCollR`), are lowered alike at `U` by `lowerR`. -/
theorem lowerR_csame {τs : List (Id × Id)} {M : List (Ty × Id)} {U : Ty} {a b : Value}
    (h : CSame O P (erase U) a b) (hN : NoCollR U b) :
    lowerR (pCs P) (pSs P) (fun T => c (erase T)) K τ τs M U a =
      lowerR (pCs P) (pSs P) (fun T => c (erase T)) K τ τs M U b := by
  cases U with
  | SetType E =>
    simp only [erase] at h
    suffices key : ∀ a b, CSame O P (.SetType (erase E)) a b →
        (NoCollR (.SetType E) a ↔ NoCollR (.SetType E) b) ∧ (NoCollR (.SetType E) b →
        lowerR (pCs P) (pSs P) (fun T => c (erase T)) K τ τs M (.SetType E) a =
          lowerR (pCs P) (pSs P) (fun T => c (erase T)) K τ τs M (.SetType E) b) from
      (key a b h).2 hN
    intro a b h
    induction h with
    | step h =>
      obtain ⟨t, xs, t', ys, rfl, rfl, hp⟩ := tr_set_plain h.1
      simp only [NoCollR, lowerR]
      refine ⟨⟨fun hx => (hp (.inl hx)).2.1, fun hy => (hp (.inr hy)).1⟩, fun hy => ?_⟩
      have hm := (hp (.inr hy)).2.2
      have hz : ∀ z, z ∈ xs.map (lowerIn (pCs P) (pSs P) (fun T => c (erase T)) K τ E) ↔
          z ∈ ys.map (lowerIn (pCs P) (pSs P) (fun T => c (erase T)) K τ E) := fun z => by
        simp only [List.mem_map]
        exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (hm x).mp hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (hm x).mpr hx, e⟩⟩
      rw [canonL_eq hz]
    | symm _ ih => exact ⟨ih.1.symm, fun hN => (ih.2 (ih.1.mp hN)).symm⟩
    | trans _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hN => (ih1.2 (ih2.1.mpr hN)).trans (ih2.2 hN)⟩
  | MapType A B =>
    simp only [erase] at h
    suffices key : ∀ a b, CSame O P (.MapType (erase A) (erase B)) a b →
        (NoCollR (.MapType A B) a ↔ NoCollR (.MapType A B) b) ∧ (NoCollR (.MapType A B) b →
        lowerR (pCs P) (pSs P) (fun T => c (erase T)) K τ τs M (.MapType A B) a =
          lowerR (pCs P) (pSs P) (fun T => c (erase T)) K τ τs M (.MapType A B) b) from
      (key a b h).2 hN
    intro a b h
    induction h with
    | step h =>
      obtain ⟨t, u, xs, d, t', u', ys, d', rfl, rfl, hp⟩ := tr_map_plain h.1
      simp only [NoCollR, lowerR]
      refine ⟨⟨fun hx => ⟨(hp (.inl hx)).2.2.1, (hp (.inl hx)).2.2.2.1⟩,
        fun hy => ⟨(hp (.inr hy)).1, (hp (.inr hy)).2.1⟩⟩, fun hy => ?_⟩
      obtain ⟨-, -, -, -, e, hc⟩ := hp (.inr hy)
      subst e
      rw [sortKeys_eq (xs := Lowered.dropX d xs) (ys := Lowered.dropX d ys) hc]
    | symm _ ih => exact ⟨ih.1.symm, fun hN => (ih.2 (ih.1.mp hN)).symm⟩
    | trans _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hN => (ih1.2 (ih2.1.mpr hN)).trans (ih2.2 hN)⟩
  | _ =>
    rw [lowerR_other (by simp [lowR]), lowerR_other (by simp [lowR])]
    exact lowerIn_csame hF h ((noCollR_other (by simp [lowR]) b).mp hN)

end

/-- The codes by classes give the function values of one class one code. -/
theorem chainCodeT_cstep {Ts : List Ty} {U : Ty} {a b : Value}
    (_hT : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (h : CStep O P (.FunctionType Ts U) a b) :
    chainCodeT O P (.FunctionType Ts U) a = chainCodeT O P (.FunctionType Ts U) b := by
  have := chainCodeT_eq (O := O) (P := P) (Gen.step h)
  exact this

/-- Codes by classes at erased types: of the values of one code, at types of one erasure, of one
class there; and taken at the erasure of their type, of one code on the steps of a class at an
erased function type. -/
def ClassCd (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Prop :=
  ClassCodes O P cd ∧ ∃ c : Ty → Value → Int, cd = (fun T => c (erase T)) ∧
    ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b

/-- The codes by classes are `ClassCd`. -/
theorem classCd_chain : ClassCd O P (fun T => chainCodeT O P (erase T)) :=
  ⟨classCodes_chain, _, rfl, fun _ _ _ _ hT h => chainCodeT_cstep hT h⟩

/-- `lowerIn_csame` for `ClassCd`. -/
theorem lowerIn_csame_cd {cd : Ty → Value → Int} (hC : ClassCd O P cd) {K : Id → Option Id}
    {τ : List (Id × Id)} {U : Ty} {a b : Value} (h : CSame O P (erase U) a b) (hN : NoColl b) :
    lowerIn (pCs P) (pSs P) cd K τ U a = lowerIn (pCs P) (pSs P) cd K τ U b := by
  obtain ⟨-, c, rfl, hF⟩ := hC
  exact lowerIn_csame hF h hN

/-- With `ClassCd`, values of one class at an erased function type have one code there. -/
theorem cd_cstep {cd : Ty → Value → Int} (hC : ClassCd O P cd) {Ts : List Ty} {U : Ty}
    {a b : Value} (h : CSame O P (erase (.FunctionType Ts U)) a b) :
    cd (.FunctionType Ts U) a = cd (.FunctionType Ts U) b := by
  obtain ⟨-, c, rfl, hF⟩ := hC
  have hE : erase (erase (.FunctionType Ts U)) = erase (.FunctionType Ts U) := erase_erase _
  simp only [erase] at hE h ⊢
  induction h with
  | step h => exact hF _ _ _ _ hE h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Inox.Joined
