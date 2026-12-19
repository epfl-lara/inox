/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ChainLower

/-!
# Lowering values of one class without collections

`lowerT_csame` leaves the lowering of sets, bags, maps and propositions to a hypothesis, since
`lowerT` keeps their elements as they are. Values without these outside closures (`NoColl`)
never reach them: values of one class at an erased type, the first without collections, are
lowered alike by codes that give the function values of one class one code.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The elements of a set are primitive values. -/
def PrimEls (xs : List Value) : Prop := ∀ x ∈ xs, Inox.Encoded.IsPrim x = true

/-- The keys and the values of the entries of a map are primitive values. -/
def PrimEnts (es : List MapEntry) : Prop :=
  ∀ k w, MapEntry.MapEntry k w ∈ es → Inox.Encoded.IsPrim k = true ∧ Inox.Encoded.IsPrim w = true

mutual
/-- `v` holds no bag nor proposition outside closures, and no set or map other than of primitive
values, which `lowerT` keeps as they are. -/
def NoColl : Value → Prop
  | .SetV _ xs => PrimEls xs
  | .MapV _ _ es d => PrimEnts es ∧ Inox.Encoded.IsPrim d = true
  | .BagV _ _ | .PropV _ _ => False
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

variable {O : Oracle} {P : Program}

/-- Values related by `TR`, one of them primitive, are the same value. -/
theorem tr_prim : ∀ {T : Ty} {a b : Value}, TR O P T a b →
    Inox.Encoded.IsPrim a = true ∨ Inox.Encoded.IsPrim b = true → a = b
  | _, _, _, .base _, _ => rfl
  | _, _, _, .refine h, hp => tr_prim h hp
  | _, _, _, .fo _ _ _ _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩, hp => by
    subst hf hg; simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .tuple _, hp | _, _, _, .adt .., hp | _, _, _, .prop .., hp | _, _, _, .set _, hp
  | _, _, _, .bag _, hp | _, _, _, .map _ _, hp | _, _, _, .clo .., hp => by
    simp [Inox.Encoded.IsPrim] at hp

/-- Elements of sets related by `TRE`, those of one of them primitive, are the same. -/
theorem tre_prim : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys → PrimEls xs ∨ PrimEls ys →
    xs = ys
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hp => by
    simp only [PrimEls, List.mem_cons, forall_eq_or_imp] at hp
    rw [tr_prim h (hp.imp (·.1) (·.1)),
      tre_prim t (hp.imp (fun h => fun x hx => h.2 x hx) (fun h => fun x hx => h.2 x hx))]

/-- Entries of maps related by `TRM`, those of one of them primitive, are the same. -/
theorem trm_prim : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    PrimEnts xs ∨ PrimEnts ys → xs = ys
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons h hv t, hp => by
    simp only [PrimEnts, List.mem_cons, MapEntry.MapEntry.injEq] at hp
    have h0 : ∀ {es : List MapEntry} {a c : Value}, (∀ k w, (k = a ∧ w = c) ∨
        MapEntry.MapEntry k w ∈ es → Inox.Encoded.IsPrim k = true ∧
          Inox.Encoded.IsPrim w = true) →
        (Inox.Encoded.IsPrim a = true ∧ Inox.Encoded.IsPrim c = true) ∧ PrimEnts es :=
      fun h => ⟨h _ _ (.inl ⟨rfl, rfl⟩), fun k w hm => h k w (.inr hm)⟩
    rcases hp with hp | hp
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h0 hp
      rw [tr_prim h (.inl h1), tr_prim hv (.inl h2), trm_prim t (.inl h3)]
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h0 hp
      rw [tr_prim h (.inr h1), tr_prim hv (.inr h2), trm_prim t (.inr h3)]

mutual
/-- Values related by `TR` hold collections outside closures alike. -/
theorem noColl_tr : ∀ {T : Ty} {a b : Value}, TR O P T a b → (NoColl a ↔ NoColl b)
  | _, _, _, .base _ => Iff.rfl
  | _, _, _, .tuple h => by simp only [NoColl]; exact noColls_trl h
  | _, _, _, .adt _ h _ => by simp only [NoColl]; exact noColls_trl h
  | _, _, _, .fo _ _ _ _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩ => by subst hf hg; simp [NoColl]
  | _, _, _, .prop .. => by simp [NoColl]
  | _, _, _, .set h => by
    simp only [NoColl]
    exact ⟨fun hx => tre_prim h (.inl hx) ▸ hx, fun hy => (tre_prim h (.inr hy)) ▸ hy⟩
  | _, _, _, .bag _ => by simp [NoColl]
  | _, _, _, .map h hd => by
    simp only [NoColl]
    exact ⟨fun hx => by rw [← trm_prim h (.inl hx.1), ← tr_prim hd (.inl hx.2)]; exact hx,
      fun hy => by rw [trm_prim h (.inr hy.1), tr_prim hd (.inr hy.2)]; exact hy⟩
  | _, _, _, .refine h => noColl_tr h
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

mutual
/-- Values of one step of a class at an erased type, without collections, are lowered alike. -/
theorem lowerT_cstepN : ∀ {T : Ty} {a b : Value}, erase T = T → TR O P T a b → TR O P T b a →
    TR O P T a a → TR O P T b b → NoColl a →
    lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b
  | _, _, _, hT, .tuple h1, h2, h3, h4, hN => by
    simp only [erase, Ty.TupleType.injEq] at hT
    simp only [lowerT]
    rw [lowerTs_cstepN hT h1 (tr_tuple_inv h2) (tr_tuple_inv h3) (tr_tuple_inv h4) hN]
  | _, _, _, _, .adt (Fs := Fs) (xs := xs) (ys := ys) hF1 h1 _, h2, h3, h4, hN => by
    obtain ⟨-, -, Fs2, hF2, h2⟩ := tr_adt_inv h2
    obtain ⟨-, -, Fs3, hF3, h3⟩ := tr_adt_inv h3
    obtain ⟨-, -, Fs4, hF4, h4⟩ := tr_adt_inv h4
    rw [hF1] at hF2 hF3 hF4
    cases hF2; cases hF3; cases hF4
    simp only [lowerT, hF1]
    rw [lowerTs_erase Fs xs, lowerTs_erase Fs ys,
      lowerTs_cstepN (erase_all_erase_all Fs) h1 h2 h3 h4 hN]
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
  | _, _, _, _, .set h, _, _, _, hN => by
    simp only [NoColl] at hN
    rw [tre_prim h (.inl hN)]
  | _, _, _, _, .bag _, _, _, _, hN => by simp [NoColl] at hN
  | _, _, _, _, .map h hd, _, _, _, hN => by
    simp only [NoColl] at hN
    rw [trm_prim h (.inl hN.1), tr_prim hd (.inl hN.2)]
/-- `lowerT_cstepN` position by position. -/
theorem lowerTs_cstepN : ∀ {Ts : List Ty} {xs ys : List Value}, erase_all Ts = Ts →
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
    rw [lowerT_cstepN hT.1 h h2 h3 h4 hN.1, lowerTs_cstepN hT.2 t t2 t3 t4 hN.2]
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

/-- Values of one class at a type parameter are the same value. -/
theorem csame_tparam {x : Id} {a b : Value} (h : CSame O P (.TypeParameter x) a b) : a = b := by
  induction h with
  | step h => cases h.1; rfl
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

/-- The codes by classes give the function values of one class one code. -/
theorem chainCodeT_cstep {Ts : List Ty} {U : Ty} {a b : Value}
    (hT : erase (.FunctionType Ts U) = .FunctionType Ts U)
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
