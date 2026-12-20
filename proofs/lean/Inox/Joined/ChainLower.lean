/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ChainCodes

/-!
# Lowering along types respects classes

With codes that give function values of one step of a class one code (`CStep`), `lowerT` lowers
the values of one class at a type to one value: through tuples and data values position by
position, at function types by the codes. The other types are left to a hypothesis, which holds
where their lowering codes what they hold by classes too.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

theorem tr_tuple_inv {Ts : List Ty} {xs ys : List Value}
    (h : TR O P (.TupleType Ts) (.TupleV xs) (.TupleV ys)) : TRL O P Ts xs ys := by
  obtain ⟨_, _, h1, h2, h⟩ := tr_tuple_cases h
  cases h1; cases h2; exact h

theorem tr_adt_inv {s : Id} {tps : List Ty} {c c' : Id} {t t' : List Ty} {xs ys : List Value}
    (h : TR O P (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)) :
    c = c' ∧ t = t' ∧ ∃ Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ TRL O P (erase_all Fs) xs ys := by
  obtain ⟨_, _, _, _, Fs, h1, h2, hF, h, -⟩ := tr_adt_cases h
  cases h1; cases h2; exact ⟨rfl, rfl, Fs, hF, h⟩

theorem trl_inv {T : Ty} {Ts : List Ty} {x y : Value} {xs ys : List Value}
    (h : TRL O P (T :: Ts) (x :: xs) (y :: ys)) : TR O P T x y ∧ TRL O P Ts xs ys := by
  cases h with
  | cons h t => exact ⟨h, t⟩

theorem tr_refine_inv {x : Id} {T : Ty} {p : Expr} {a b : Value}
    (h : TR O P (.RefinementType x T p) a b) : TR O P T a b := by
  cases h with
  | base h => simp [baseV] at h
  | refine h => exact h
  | perm hT ha hb hc =>
    exact .perm (by simpa only [foTy] using hT) (by rwa [valTy_refine] at ha) (by rwa [valTy_refine] at hb) hc

theorem lowerT_unref {cd : Ty → Value → Int} {K : Id → Option Id} : ∀ (T : Ty) (v : Value),
    lowerT (pCs P) (pSs P) cd K (unrefTy T) v = lowerT (pCs P) (pSs P) cd K T v
  | .RefinementType _ T _, v => by simp only [unrefTy, lowerT]; exact lowerT_unref T v
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType .., _ | .FPType .., _ | .RoundingModeType, _ | .TypeParameter _, _
  | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType .., _ | .FunctionType .., _
  | .PropType, _ | .PiType .., _ | .SigmaType .., _ | .ADTType .., _ => rfl

/-! ## Lowering along erased types -/

/-- The type and value shapes along which `lowerT` does not lower as `lowerV` with the codes of
the type. -/
def lowSpec : Ty → Value → Bool
  | .TupleType _, .TupleV _ | .ADTType _ _, .ADTV _ _ _ | .FunctionType _ _, .ClosureV _ _ _
  | .RefinementType _ _ _, _ | .SigmaType _ _, .TupleV _ | .PiType _ _, .ClosureV _ _ _ => true
  | _, _ => false

theorem lowerT_dflt {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → Option Id} {T : Ty} {v : Value} (h : lowSpec T v = false) :
    lowerT cs ss cd K T v = lowerV (cd T) K v := by
  cases T <;> cases v <;> simp_all [lowSpec, lowerT]

theorem lowSpec_erase {T : Ty} {v : Value} (h : lowSpec T v = false) : lowSpec (erase T) v = false := by
  cases T <;> cases v <;> simp_all [lowSpec, erase]

section
variable {cs : List Constructor} {ss : List ADTSort} {c : Ty → Value → Int} {K : Id → Option Id}

theorem ctorTys_erase_none {s d : Id} {tps : List Ty} (h : ctorTys cs ss s tps d = none) :
    ctorTys cs ss s (erase_all tps) d = none := by
  unfold ctorTys at h ⊢
  split at h
  · split at h
    · cases h
    · simp_all
  · first | rfl

mutual
/-- With codes that read only the erased type, lowering along a type is lowering along its
erasure. -/
theorem lowerT_erase (T : Ty) (v : Value) :
    lowerT cs ss (fun T => c (erase T)) K T v = lowerT cs ss (fun T => c (erase T)) K (erase T) v := by
  by_cases hs : lowSpec T v = true
  · cases T
    case RefinementType x T p =>
      rw [show erase (Ty.RefinementType x T p) = erase T from rfl]
      simp only [lowerT]
      exact lowerT_erase T v
    all_goals cases v <;> simp [lowSpec] at hs
    case TupleType.TupleV Ts vs =>
      simp only [lowerT, erase]; rw [lowerTs_erase Ts vs]
    case SigmaType.TupleV ps U vs => simp only [lowerT, erase]
    case FunctionType.ClosureV Ts U ps b e => simp only [lowerT, erase, erase_erase, erase_all_erase_all]
    case PiType.ClosureV qs U ps b e => simp only [lowerT, erase, lowerV, erase_erase, erase_all_erase_params]
    case ADTType.ADTV s tps d t vs =>
      simp only [erase]
      cases h : ctorTys cs ss s tps d with
      | some Fs =>
        obtain ⟨Fs', h', he⟩ := ctorTys_erase h
        simp only [lowerT, h, h']
        rw [lowerTs_erase Fs vs, lowerTs_erase Fs' vs, he]
      | none =>
        simp only [lowerT, h, ctorTys_erase_none h, erase, erase_all_erase_all]
  · simp only [Bool.not_eq_true] at hs
    rw [lowerT_dflt hs, lowerT_dflt (lowSpec_erase hs)]
    simp only [erase_erase]
termination_by (sizeOf v, sizeOf T)
decreasing_by all_goals simp_wf; omega

theorem lowerTs_erase (Ts : List Ty) (vs : List Value) :
    lowerTs cs ss (fun T => c (erase T)) K Ts vs =
      lowerTs cs ss (fun T => c (erase T)) K (erase_all Ts) vs := by
  match Ts, vs with
  | T :: Ts, v :: vs =>
    simp only [erase_all_cons, lowerTs]; rw [lowerT_erase T v, lowerTs_erase Ts vs]
  | [], vs => rfl
  | _ :: _, [] => simp [lowerTs]
termination_by (sizeOf vs, 0)
decreasing_by all_goals simp_wf; omega
end

end

section
variable {c : Ty → Value → Int} {K : Id → Option Id}
  (hF : ∀ Ts U a b, CStep O P (.FunctionType Ts U) a b →
    c (erase (.FunctionType Ts U)) a = c (erase (.FunctionType Ts U)) b)
  (hX : ∀ T a b, CStep O P T a b → (∀ Ts, T ≠ .TupleType Ts) → (∀ s tps, T ≠ .ADTType s tps) →
    (∀ Ts U, T ≠ .FunctionType Ts U) →
    lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a = lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b)
include hF hX

omit hF in
/-- Values of a first-order type with the same normal forms up to order are lowered alike. -/
theorem lowerT_fo : ∀ (s : Nat) (T : Ty) (a b : Value), sizeOf a < s →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → valTy (pCs P) (pSs P) T a = true →
    valTy (pCs P) (pSs P) T b = true → canonP a = canonP b →
    lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a = lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b := by
  intro s
  induction s with
  | zero => intro _ _ _ h; omega
  | succ s ih =>
    intro T0 a b hs hT0 ha0 hb0 hc
    obtain ⟨hfu, hva, hnr⟩ := unref_fo_valTy (cs := pCs P) (E := foSorts (pCs P) (pSs P)) T0 a
    obtain ⟨-, hvb, -⟩ := unref_fo_valTy (cs := pCs P) (E := foSorts (pCs P) (pSs P)) T0 b
    rw [← lowerT_unref T0 a, ← lowerT_unref T0 b]
    rw [← hfu] at hT0; rw [← hva] at ha0; rw [← hvb] at hb0
    generalize unrefTy T0 = T at hT0 ha0 hb0 hnr
    have hLs : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → valTys (pCs P) (pSs P) Ts xs = true →
        valTys (pCs P) (pSs P) Ts ys = true → canonPs xs = canonPs ys →
        lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts xs =
          lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ hx hy _; cases xs <;> cases ys <;> simp_all [valTys]
      | cons U Us ihs =>
        intro xs ys hsz hT hx hy hc
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true] at hx hy
        simp only [foTys, canonPs, Bool.and_eq_true, List.cons.injEq] at hx hy hT hc
        simp only [lowerTs]
        rw [ih U _ _ (hsz _ List.mem_cons_self) hT.1 hx.1 hy.1 hc.1,
          ihs _ _ (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hT.2 hx.2 hy.2 hc.2]
    have hsz : ∀ {xs : List Value}, sizeOf xs < s + 1 → ∀ x ∈ xs, sizeOf x < s := fun h x hx => by
      have := List.sizeOf_lt_of_mem hx; omega
    cases T
    case TupleType Ts =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha0
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb0
      simp only [canonP, Value.TupleV.injEq] at hc
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [lowerT]
      rw [hLs _ _ _ (hsz (by omega)) (by simpa only [foTy] using hT0) ha0 hb0 hc]
    case ADTType st tps =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha0
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb0
      simp only [canonP, Value.ADTV.injEq] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      simp only [Value.ADTV.sizeOf_spec] at hs
      split at ha0
      · rename_i Fs hF
        rw [hF] at hb0
        simp only [lowerT, hF]
        simp only [Bool.and_eq_true] at ha0 hb0
        rw [lowerTs_erase Fs, lowerTs_erase Fs,
          hLs _ _ _ (hsz (by omega)) (ctorTys_foTys hF hT0) ha0.2 hb0.2 hc]
      · simp at ha0
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    all_goals try (simp [foTy] at hT0; done)
    all_goals
      exact hX _ a b ⟨.perm hT0 ha0 hb0 hc, .perm hT0 hb0 ha0 hc.symm, .perm hT0 ha0 ha0 rfl,
        .perm hT0 hb0 hb0 rfl⟩ (by simp) (by simp) (by simp)

omit hF hX in
mutual
/-- Values of one step of a class at `T` are lowered alike at `T`. -/
theorem lowerT_cstep
    (hF : ∀ Ts U a b, CStep O P (.FunctionType Ts U) a b →
      c (erase (.FunctionType Ts U)) a = c (erase (.FunctionType Ts U)) b)
    (hX : ∀ T a b, CStep O P T a b → (∀ Ts, T ≠ .TupleType Ts) → (∀ s tps, T ≠ .ADTType s tps) →
      (∀ Ts U, T ≠ .FunctionType Ts U) →
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a = lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b) :
    ∀ {T : Ty} {a b : Value}, TR O P T a b → TR O P T b a → TR O P T a a →
    TR O P T b b → lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a = lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b
  | _, _, _, .tuple h1, h2, h3, h4 => by
    simp only [lowerT]
    rw [lowerTs_cstep hF hX h1 (tr_tuple_inv h2) (tr_tuple_inv h3) (tr_tuple_inv h4)]
  | _, _, _, .adt (Fs := Fs) (xs := xs) (ys := ys) hF1 h1 _ _, h2, h3, h4 => by
    obtain ⟨-, -, Fs2, hF2, h2⟩ := tr_adt_inv h2
    obtain ⟨-, -, Fs3, hF3, h3⟩ := tr_adt_inv h3
    obtain ⟨-, -, Fs4, hF4, h4⟩ := tr_adt_inv h4
    rw [hF1] at hF2 hF3 hF4
    cases hF2; cases hF3; cases hF4
    simp only [lowerT, hF1]
    rw [lowerTs_erase Fs xs, lowerTs_erase Fs ys, lowerTs_cstep hF hX h1 h2 h3 h4]
  | _, _, _, .fo hlev res bnd hrel hev ⟨ps, b, e, hf⟩ ⟨ps', b', e', hg⟩, h2, h3, h4 => by
    subst hf hg
    simp only [lowerT]
    rw [hF _ _ _ _ ⟨.fo hlev res bnd hrel hev ⟨ps, b, e, rfl⟩ ⟨ps', b', e', rfl⟩, h2, h3, h4⟩]
  | _, _, _, h1@(.clo ..), h2, h3, h4 => by
    simp only [lowerT]
    rw [hF _ _ _ _ ⟨h1, h2, h3, h4⟩]
  | _, _, _, h1@(.base _), h2, h3, h4 => rfl
  | _, _, _, .refine h1, h2, h3, h4 => by
    simp only [lowerT]
    exact lowerT_cstep hF hX h1 (tr_refine_inv h2) (tr_refine_inv h3) (tr_refine_inv h4)
  | _, _, _, h1@(.prop ..), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
  | _, _, _, h1@(.set _), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
  | _, _, _, h1@(.bag _), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
  | _, _, _, h1@(.map _ _), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
  | _, _, _, h1@(.mapS _ _ _), h2, h3, h4 => hX _ _ _ ⟨h1, h2, h3, h4⟩ (by simp) (by simp) (by simp)
  | _, _, _, .perm hT ha hb hc, _, _, _ => lowerT_fo hX _ _ _ _ (Nat.lt_succ_self _) hT ha hb hc
/-- `lowerT_cstep` position by position. -/
theorem lowerTs_cstep
    (hF : ∀ Ts U a b, CStep O P (.FunctionType Ts U) a b →
      c (erase (.FunctionType Ts U)) a = c (erase (.FunctionType Ts U)) b)
    (hX : ∀ T a b, CStep O P T a b → (∀ Ts, T ≠ .TupleType Ts) → (∀ s tps, T ≠ .ADTType s tps) →
      (∀ Ts U, T ≠ .FunctionType Ts U) →
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a = lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b) :
    ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    TRL O P Ts ys xs → TRL O P Ts xs xs → TRL O P Ts ys ys →
    lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts xs = lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts ys
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, _, .cons h t, h2, h3, h4 => by
    obtain ⟨h2, t2⟩ := trl_inv h2
    obtain ⟨h3, t3⟩ := trl_inv h3
    obtain ⟨h4, t4⟩ := trl_inv h4
    simp only [lowerTs]
    rw [lowerT_cstep hF hX h h2 h3 h4, lowerTs_cstep hF hX t t2 t3 t4]
end

/-- Values of one class at `T` are lowered alike at `T`. -/
theorem lowerT_csame {T : Ty} {a b : Value} (h : CSame O P T a b) :
    lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a = lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b := by
  induction h with
  | step h => exact lowerT_cstep hF hX h.1 h.2.1 h.2.2.1 h.2.2.2
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end

/-! ## Codes by classes that tell their type -/

open Classical in
/-- The code of a value used at the type `T`, which tells `T`: odd from the class of the value
at `T` where it is related to itself at `T`, even from the value otherwise, each with `T`. -/
noncomputable def chainCodeT (O : Oracle) (P : Program) (T : Ty) (v : Value) : Int :=
  if TR O P T v v then 2 * Inox.Countable.valueCode (.SetV T [crep O P T v]) + 1
  else 2 * Inox.Countable.valueCode (.SetV T [v])

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCodeT_eq {T : Ty} {v w : Value} (h : CSame O P T v w) :
    chainCodeT O P T v = chainCodeT O P T w := by
  unfold chainCodeT
  rw [ite_eq_left (csame_self h).1, ite_eq_left (csame_self h).2, crep_eq h]

/-- Values of one code, at any types, are at one type, and are the same value or of one class
at that type. -/
theorem chainCodeT_inv {T T' : Ty} {v w : Value} (h : chainCodeT O P T v = chainCodeT O P T' w) :
    T = T' ∧ (v = w ∨ CSame O P T v w) := by
  unfold chainCodeT at h
  by_cases hv : TR O P T v v <;> by_cases hw : TR O P T' w w
  · rw [ite_eq_left hv, ite_eq_left hw] at h
    have hr := Inox.Countable.valueCode_inj (show Inox.Countable.valueCode (.SetV T [crep O P T v])
      = Inox.Countable.valueCode (.SetV T' [crep O P T' w]) by omega)
    simp only [Value.SetV.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, hr⟩ := hr
    exact ⟨rfl, .inr (.trans (crep_same hv) (hr ▸ .symm (crep_same hw)))⟩
  · rw [ite_eq_left hv, ite_eq_right hw] at h; omega
  · rw [ite_eq_right hv, ite_eq_left hw] at h; omega
  · rw [ite_eq_right hv, ite_eq_right hw] at h
    have hr := Inox.Countable.valueCode_inj (show Inox.Countable.valueCode (.SetV T [v])
      = Inox.Countable.valueCode (.SetV T' [w]) by omega)
    simp only [Value.SetV.injEq, List.cons.injEq, and_true] at hr
    exact ⟨hr.1, .inl hr.2⟩

/-- Function values of one code at their type, applied to arguments of one class position by
position, have results of one class at the type of the results, the function value of the code
being related to itself. -/
theorem chainCodeT_apply (hO : O.Sound) {Ts : List Ty} {U : Ty} {f g : Value}
    (hc : chainCodeT O P (.FunctionType Ts U) f = chainCodeT O P (.FunctionType Ts U) g)
    (hg : TR O P (.FunctionType Ts U) g g) {xs ys : List Value} (hx : RelTs (CSame O P) Ts xs ys)
    {n m : Int} {a b : Value} (ha : apply O P true n f xs = .Ok a)
    (hb : apply O P true m g ys = .Ok b) : CSame O P U a b := by
  have hfg : CSame O P (.FunctionType Ts U) f g := by
    rcases (chainCodeT_inv hc).2 with rfl | h
    · exact .step ⟨hg, hg, hg, hg⟩
    · exact h
  obtain ⟨m', b', hb', hab⟩ := csame_apply hO hfg hx ha
  rw [apply_ok_unique hO hb' hb] at hab
  exact hab

/-- Codes that tell the erased type they were made at, and the class there of the values that
have them. -/
def ClassCodes (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Prop :=
  ∀ {T T' : Ty} {u w : Value}, cd T u = cd T' w →
    erase T = erase T' ∧ (u = w ∨ CSame O P (erase T) u w)

/-- The codes by classes at the erased type. -/
theorem classCodes_chain : ClassCodes O P (fun T => chainCodeT O P (erase T)) :=
  fun h => chainCodeT_inv h

/-- Function values of one code made at the erased type of a function, the second related to
itself there: of one class at that type. -/
theorem classCodes_csame {cd : Ty → Value → Int} (hC : ClassCodes O P cd) {T T' T'' : Ty}
    {u w : Value} (hu : cd T u = cd T'' w) (hT : erase T = erase T')
    (hw : TR O P (erase T') w w) : CSame O P (erase T') u w := by
  obtain ⟨-, h | h⟩ := hC hu
  · subst h; exact .step ⟨hw, hw, hw, hw⟩
  · exact hT ▸ h

/-- Two values whose codes are the code of `v` made at `T`: of one class at the erasure of `T`,
the first related to itself there. -/
theorem classCodes_join {cd : Ty → Value → Int} (hC : ClassCodes O P cd) {T Tu Tw : Ty}
    {u w v : Value} (hu : cd Tu u = cd T v) (hw : cd Tw w = cd T v)
    (hself : TR O P (erase T) u u) : CSame O P (erase T) u w := by
  obtain ⟨e1, h1⟩ := hC hu
  obtain ⟨e2, h2⟩ := hC hw
  rw [e1] at h1; rw [e2] at h2
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact .step ⟨hself, hself, hself, hself⟩
  · exact .symm h2
  · exact h1
  · exact .trans h1 (.symm h2)

/-! ## Values of type-checked closures

Admissible solutions give function values that are closures of type-checked bodies (`tcE`),
whose captured values are such values at their types, recursively. Such values are related to
themselves (`tcv_tr`): `TR` by its syntactic cases only. -/

mutual
/-- `v` is a value of `T` whose closures have type-checked bodies, as far as `TR` goes by its
syntactic cases. -/
inductive TCV (O : Oracle) (P : Program) : Ty → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : TCV O P T v
  | tuple {Ts : List Ty} {xs : List Value} (h : TCVL O P Ts xs) : TCV O P (.TupleType Ts) (.TupleV xs)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TCVL O P (erase_all Fs) xs)
      (hta : t = tps) :
      TCV O P (.ADTType s tps) (.ADTV c t xs)
  | prop {e : Expr} {tys : List TypeBinding} {vs : List Binding} (Γ : List (Id × Ty))
      (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true)
      (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a) :
      TCV O P .PropType (.PropV e (.Env tys vs))
  | set {T t : Ty} {xs : List Value} (h : TCVE O P T xs) : TCV O P (.SetType T) (.SetV t xs)
  | bag {T t : Ty} {xs : List BagEntry} (h : TCVB O P T xs) : TCV O P (.BagType T) (.BagV t xs)
  | map {K V k t : Ty} {xs : List MapEntry} {d : Value} (h : TCVM O P K V xs) (hd : TCV O P V d) :
      TCV O P (.MapType K V) (.MapV k t xs d)
  | refine {x : Id} {T : Ty} {p : Expr} {v : Value} (h : TCV O P T v) :
      TCV O P (.RefinementType x T p) v
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs : List Binding}
      (GT : List (Id × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
      (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
      (hag : TyAgree σ tys) :
      TCV O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U))
        (.ClosureV ps b (.Env tys vs))
/-- `TCV` position by position. -/
inductive TCVL (O : Oracle) (P : Program) : List Ty → List Value → Prop where
  | nil : TCVL O P [] []
  | cons {T : Ty} {Ts : List Ty} {a : Value} {as : List Value} (h : TCV O P T a)
      (t : TCVL O P Ts as) : TCVL O P (T :: Ts) (a :: as)
/-- Elements of sets of `TCV` at `T`. -/
inductive TCVE (O : Oracle) (P : Program) : Ty → List Value → Prop where
  | nil {T : Ty} : TCVE O P T []
  | cons {T : Ty} {a : Value} {as : List Value} (h : TCV O P T a) (t : TCVE O P T as) :
      TCVE O P T (a :: as)
/-- Entries of bags of `TCV` at `T`. -/
inductive TCVB (O : Oracle) (P : Program) : Ty → List BagEntry → Prop where
  | nil {T : Ty} : TCVB O P T []
  | cons {T : Ty} {a : Value} {k : Int} {as : List BagEntry} (h : TCV O P T a)
      (t : TCVB O P T as) : TCVB O P T (.BagEntry a k :: as)
/-- Entries of maps of `TCV` keys at `K` and values at `V`. -/
inductive TCVM (O : Oracle) (P : Program) : Ty → Ty → List MapEntry → Prop where
  | nil {K V : Ty} : TCVM O P K V []
  | cons {K V : Ty} {a c : Value} {as : List MapEntry} (h : TCV O P K a) (hv : TCV O P V c)
      (t : TCVM O P K V as) : TCVM O P K V (.MapEntry a c :: as)
end

mutual
/-- Values of type-checked closures are related to themselves. -/
theorem tcv_tr : ∀ {T : Ty} {v : Value}, TCV O P T v → TR O P T v v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvl_tr h)
  | _, _, .adt hF h hta => .adt hF (tcvl_tr h) (fun _ => rfl) hta
  | _, _, .prop Γ hfv hval => .prop Γ hfv (fun _ _ _ _ ha => by simp [ha])
      (fun x T a a' hx ha ha' => by rw [ha] at ha'; cases ha'; exact tcv_tr (hval x T a hx ha))
      (fun _ _ _ h => h)
  | _, _, .set h => .set (tcve_tr h)
  | _, _, .bag h => .bag (tcvb_tr h)
  | _, _, .map h hd => .map (tcvm_tr h) (tcv_tr hd)
  | _, _, .refine h => .refine (tcv_tr h)
  | _, _, .clo GT hGT σ Γ hb hval hag => .clo GT hGT σ Γ hb (fun _ _ _ _ ha => by simp [ha])
      (fun x T a a' hx ha ha' => by rw [ha] at ha'; cases ha'; exact tcv_tr (hval x T a hx ha))
      (fun _ _ _ h => h) hag
theorem tcvl_tr : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → TRL O P Ts xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcvl_tr t)
theorem tcve_tr : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs → TRE O P T xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcve_tr t)
theorem tcvb_tr : ∀ {T : Ty} {xs : List BagEntry}, TCVB O P T xs → TRB O P T xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcvb_tr t)
theorem tcvm_tr : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs → TRM O P K V xs xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcv_tr h) (tcv_tr hv) (tcvm_tr t)
end

end Inox.Joined
