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

mutual
/-- `v` holds no function value, bag nor proposition, even inside sets and maps: values related by
`TR` to such a value are that value (`tr_plain`). -/
def Plain : Value → Prop
  | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ => False
  | .TupleV vs | .ADTV _ _ vs | .SetV _ vs => Plains vs
  | .MapV _ _ es d => PlainEs es ∧ Plain d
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
/-- `v` holds no bag nor proposition outside closures, and no set or map other than of plain
values (`Plain`), which `lowerT` keeps as they are. -/
def NoColl : Value → Prop
  | .SetV _ xs => Plains xs
  | .MapV _ _ es d => PlainEs es ∧ Plain d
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

mutual
/-- Values related by `TR`, one of them plain, are the same value. -/
theorem tr_plain : ∀ {T : Ty} {a b : Value}, TR O P T a b → Plain a ∨ Plain b → a = b
  | _, _, _, .base _, _ => rfl
  | _, _, _, .refine h, hp => tr_plain h hp
  | _, _, _, .perm .., _ => sorry -- TODO(lowering): sets and maps related up to order (`TR.perm`) need the canonL rework
  | _, _, _, .mapS .., _ => sorry -- TODO(lowering): maps related key class by key class (`TR.mapS`) need the canonL rework
  | _, _, _, .fo _ _ _ _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩, hp => by
    subst hf hg; simp [Plain] at hp
  | _, _, _, .clo .., hp | _, _, _, .prop .., hp | _, _, _, .bag _, hp => by simp [Plain] at hp
  | _, _, _, .tuple h, hp => by simp only [Plain] at hp; rw [trl_plain h hp]
  | _, _, _, .adt _ h _, hp => by simp only [Plain] at hp; rw [trl_plain h hp]
  | _, _, _, .set h, hp => by simp only [Plain] at hp; rw [tre_plain h hp]
  | _, _, _, .map h hd, hp => by
    simp only [Plain] at hp
    rw [trm_plain h (hp.imp (·.1) (·.1)), tr_plain hd (hp.imp (·.2) (·.2))]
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
  | _, _, _, .adt _ h _ => by simp only [NoColl]; exact noColls_trl h
  | _, _, _, .fo _ _ _ _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩ => by subst hf hg; simp [NoColl]
  | _, _, _, .prop .. => by simp [NoColl]
  | _, _, _, .set h => by
    simp only [NoColl]
    exact ⟨fun hx => tre_plain h (.inl hx) ▸ hx, fun hy => (tre_plain h (.inr hy)) ▸ hy⟩
  | _, _, _, .bag _ => by simp [NoColl]
  | _, _, _, .map h hd => by
    simp only [NoColl]
    exact ⟨fun hx => by rw [← trm_plain h (.inl hx.1), ← tr_plain hd (.inl hx.2)]; exact hx,
      fun hy => by rw [trm_plain h (.inr hy.1), tr_plain hd (.inr hy.2)]; exact hy⟩
  | _, _, _, .refine h => noColl_tr h
  | _, _, _, .perm .. => sorry -- TODO(lowering): sets and maps related up to order (`TR.perm`) need the canonL rework
  | _, _, _, .mapS .. => sorry -- TODO(lowering): maps related key class by key class (`TR.mapS`) need the canonL rework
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
    rw [tre_plain h (.inl hN)]
  | _, _, _, _, .bag _, _, _, _, hN => by simp [NoColl] at hN
  | _, _, _, _, .perm .., _, _, _, _ => sorry -- TODO(lowering): sets and maps related up to order (`TR.perm`) need the canonL rework
  | _, _, _, _, .mapS .., _, _, _, _ => sorry -- TODO(lowering): maps related key class by key class (`TR.mapS`) need the canonL rework
  | _, _, _, _, .map h hd, _, _, _, hN => by
    simp only [NoColl] at hN
    rw [trm_plain h (.inl hN.1), tr_plain hd (.inl hN.2)]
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

/-- A result of the type `U` without collections outside closures, but for the elements of a set
of the type `U`, which `lowerR` lowers at their type: those are without collections outside
closures. -/
def NoCollR (U : Ty) (v : Value) : Prop :=
  match U, v with
  | .SetType _, .SetV _ xs => ∀ x ∈ xs, NoColl x
  | .MapType A B, .MapV t u es d => if smMapTy A B then
      (∀ a b, .MapEntry a b ∈ es → NoColl a ∧ NoColl b) ∧ NoColl d
    else NoColl (.MapV t u es d)
  | _, _ => NoColl v

theorem noCollR_other {U : Ty} (h : lowR U = false) (v : Value) : NoCollR U v ↔ NoColl v := by
  cases U <;> simp_all [NoCollR, lowR]
  cases v <;> simp_all

theorem tr_set_inv {E : Ty} {a b : Value} (h : TR O P (.SetType E) a b) :
    ∃ t xs ys, a = .SetV t xs ∧ b = .SetV t ys ∧ TRE O P E xs ys := by
  cases h with
  | base h => cases a <;> simp [baseV] at h
  | set h => exact ⟨_, _, _, rfl, rfl, h⟩
  | perm => sorry -- TODO(lowering): sets and maps related up to order (`TR.perm`) need the canonL rework

theorem tre_cons_inv {T : Ty} {x y : Value} {xs ys : List Value}
    (h : TRE O P T (x :: xs) (y :: ys)) : TR O P T x y ∧ TRE O P T xs ys := by
  cases h with
  | cons h t => exact ⟨h, t⟩

theorem tr_map_invM {A B : Ty} {a b : Value} (h : TR O P (.MapType A B) a b) :
    ∃ t u xs ys d d', a = .MapV t u xs d ∧ b = .MapV t u ys d' ∧ TRM O P A B xs ys ∧
      TR O P B d d' := by
  cases h with
  | base h => cases a <;> simp [baseV] at h
  | map h hd => exact ⟨_, _, _, _, _, _, rfl, rfl, h, hd⟩
  | perm => sorry -- TODO(lowering): sets and maps related up to order (`TR.perm`) need the canonL rework
  | mapS => sorry -- TODO(lowering): maps related key class by key class (`TR.mapS`) need the canonL rework

theorem trm_cons_inv {A B : Ty} {a b c d : Value} {xs ys : List MapEntry}
    (h : TRM O P A B (.MapEntry a c :: xs) (.MapEntry b d :: ys)) :
    TR O P A a b ∧ TR O P B c d ∧ TRM O P A B xs ys := by
  cases h with
  | cons h hv t => exact ⟨h, hv, t⟩

/-- Entries related by `TRM` hold collections outside closures alike. -/
theorem noColl_trm : ∀ {A B : Ty} {xs ys : List MapEntry}, TRM O P A B xs ys →
    ((∀ a b, .MapEntry a b ∈ xs → NoColl a ∧ NoColl b) ↔
      ∀ a b, .MapEntry a b ∈ ys → NoColl a ∧ NoColl b)
  | _, _, _, _, .nil => by simp
  | _, _, _, _, .cons h hv t => by
    have ih := noColl_trm t
    constructor
    · intro H a b hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e
        exact ⟨(noColl_tr h).mp (H _ _ (.head _)).1, (noColl_tr hv).mp (H _ _ (.head _)).2⟩
      · exact ih.mp (fun a b hm => H a b (.tail _ hm)) a b hm
    · intro H a b hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e
        exact ⟨(noColl_tr h).mpr (H _ _ (.head _)).1, (noColl_tr hv).mpr (H _ _ (.head _)).2⟩
      · exact ih.mpr (fun a b hm => H a b (.tail _ hm)) a b hm

/-- Elements related by `TRE` hold collections outside closures alike. -/
theorem noColl_tre : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys →
    ((∀ x ∈ xs, NoColl x) ↔ ∀ y ∈ ys, NoColl y)
  | _, _, _, .nil => by simp
  | _, _, _, .cons h t => by
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [noColl_tr h, noColl_tre t]

section
variable {c : Ty → Value → Int} {K : Id → Option Id} {τ : List (Id × Id)}
  (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
    CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b)

include hF

/-- Elements of sets of one step of a class, without collections outside closures, are lowered
alike at their type. -/
theorem lowerIn_tre {E : Ty} : ∀ {xs ys : List Value}, TRE O P (erase E) xs ys →
    TRE O P (erase E) ys xs → TRE O P (erase E) xs xs → TRE O P (erase E) ys ys →
    (∀ y ∈ ys, NoColl y) →
    xs.map (lowerIn (pCs P) (pSs P) (fun T => c (erase T)) K τ E) =
      ys.map (lowerIn (pCs P) (pSs P) (fun T => c (erase T)) K τ E)
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .cons h t, h2, h3, h4, hN => by
    obtain ⟨h2, t2⟩ := tre_cons_inv h2
    obtain ⟨h3, t3⟩ := tre_cons_inv h3
    obtain ⟨h4, t4⟩ := tre_cons_inv h4
    simp only [List.mem_cons, forall_eq_or_imp] at hN
    simp only [List.map_cons]
    rw [lowerIn_csame hF (.step ⟨h, h2, h3, h4⟩) hN.1, lowerIn_tre t t2 t3 t4 hN.2]

theorem lowerIn_trm {A B : Ty} : ∀ {xs ys : List MapEntry}, TRM O P (erase A) (erase B) xs ys →
    TRM O P (erase A) (erase B) ys xs → TRM O P (erase A) (erase B) xs xs →
    TRM O P (erase A) (erase B) ys ys →
    (∀ a b, .MapEntry a b ∈ ys → NoColl a ∧ NoColl b) →
    xs.map (lowEntIn (pCs P) (pSs P) (fun T => c (erase T)) K τ A B) =
      ys.map (lowEntIn (pCs P) (pSs P) (fun T => c (erase T)) K τ A B)
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .cons h hv t, h2, h3, h4, hN => by
    obtain ⟨h2, h2v, t2⟩ := trm_cons_inv h2
    obtain ⟨h3, h3v, t3⟩ := trm_cons_inv h3
    obtain ⟨h4, h4v, t4⟩ := trm_cons_inv h4
    simp only [List.map_cons, lowEntIn]
    rw [lowerIn_csame hF (.step ⟨h, h2, h3, h4⟩) (hN _ _ (.head _)).1,
      lowerIn_csame hF (.step ⟨hv, h2v, h3v, h4v⟩) (hN _ _ (.head _)).2,
      lowerIn_trm t t2 t3 t4 fun a b hm => hN a b (.tail _ hm)]

/-- Values of one class at the erasure of `U`, the second without collections outside closures
but for the elements of a set (`NoCollR`), are lowered alike at `U` by `lowerR`. -/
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
      obtain ⟨t, xs, ys, rfl, rfl, h1⟩ := tr_set_inv h.1
      obtain ⟨t2, ys2, xs2, he2, he2', h2⟩ := tr_set_inv h.2.1
      obtain ⟨t3, xs3, xs3', he3, he3', h3⟩ := tr_set_inv h.2.2.1
      obtain ⟨t4, ys4, ys4', he4, he4', h4⟩ := tr_set_inv h.2.2.2
      simp only [Value.SetV.injEq] at he2 he2' he3 he3' he4 he4'
      obtain ⟨-, rfl⟩ := he2; obtain ⟨-, rfl⟩ := he2'
      obtain ⟨-, rfl⟩ := he3; obtain ⟨-, rfl⟩ := he3'
      obtain ⟨-, rfl⟩ := he4; obtain ⟨-, rfl⟩ := he4'
      simp only [NoCollR, lowerR]
      exact ⟨noColl_tre h1, fun hN => by rw [lowerIn_tre hF h1 h2 h3 h4 hN]⟩
    | symm _ ih => exact ⟨ih.1.symm, fun hN => (ih.2 (ih.1.mp hN)).symm⟩
    | trans _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hN => (ih1.2 (ih2.1.mpr hN)).trans (ih2.2 hN)⟩
  | MapType A B =>
    by_cases hm : smMapTy A B = true
    · simp only [erase] at h
      suffices key : ∀ a b, CSame O P (.MapType (erase A) (erase B)) a b →
          (NoCollR (.MapType A B) a ↔ NoCollR (.MapType A B) b) ∧ (NoCollR (.MapType A B) b →
          lowerR (pCs P) (pSs P) (fun T => c (erase T)) K τ τs M (.MapType A B) a =
            lowerR (pCs P) (pSs P) (fun T => c (erase T)) K τ τs M (.MapType A B) b) from
        (key a b h).2 hN
      intro a b h
      induction h with
      | step h =>
        obtain ⟨t, u, xs, ys, d, d', rfl, rfl, h1, hd1⟩ := tr_map_invM h.1
        obtain ⟨t2, u2, ys2, xs2, d2, d2', he2, he2', h2, hd2⟩ := tr_map_invM h.2.1
        obtain ⟨t3, u3, xs3, xs3', d3, d3', he3, he3', h3, hd3⟩ := tr_map_invM h.2.2.1
        obtain ⟨t4, u4, ys4, ys4', d4, d4', he4, he4', h4, hd4⟩ := tr_map_invM h.2.2.2
        simp only [Value.MapV.injEq] at he2 he2' he3 he3' he4 he4'
        obtain ⟨-, -, rfl, rfl⟩ := he2; obtain ⟨-, -, rfl, rfl⟩ := he2'
        obtain ⟨-, -, rfl, rfl⟩ := he3; obtain ⟨-, -, rfl, rfl⟩ := he3'
        obtain ⟨-, -, rfl, rfl⟩ := he4; obtain ⟨-, -, rfl, rfl⟩ := he4'
        simp only [NoCollR, lowerR, hm, ite_true]
        exact ⟨and_congr (noColl_trm h1) (noColl_tr hd1), fun hN => by
          rw [lowerIn_trm hF h1 h2 h3 h4 hN.1,
            lowerIn_csame hF (.step ⟨hd1, hd2, hd3, hd4⟩) hN.2]⟩
      | symm _ ih => exact ⟨ih.1.symm, fun hN => (ih.2 (ih.1.mp hN)).symm⟩
      | trans _ _ ih1 ih2 =>
        exact ⟨ih1.1.trans ih2.1, fun hN => (ih1.2 (ih2.1.mpr hN)).trans (ih2.2 hN)⟩
    · have hl : lowR (.MapType A B) = false := by simpa [lowR] using hm
      rw [lowerR_other hl, lowerR_other hl]
      exact lowerIn_csame hF h ((noCollR_other hl b).mp hN)
  | _ =>
    rw [lowerR_other (by simp [lowR]), lowerR_other (by simp [lowR])]
    exact lowerIn_csame hF h ((noCollR_other (by simp [lowR]) b).mp hN)

end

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
