import Inox.Lowered.MapEq

/-! The kinds whose equality the lowering keeps, composite ones included: values of these kinds
compare as their lowerings do, so an equality of two of them is lowered to the equality of their
lowerings. -/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)


variable {O : Oracle} {CT : DCodes}

/-- Values of the kind `k` compare as their lowerings do. -/
def EqK (O : Oracle) (Ps P : Program) (T : Id → Option (Id × List Ty × List LK))
    (Cd : Id → Value → Prop) (K : Id → Option Id) (C : Codes) (CT : DCodes) (k : LK) : Prop :=
  ∀ {fuel : Int} {a a' b b' : Value} {r : Bool}, Has T Cd k a → Has T Cd k b → VK K C k a a' CT →
    VK K C k b b' CT → O.value_eq Ps fuel a b = .Ok r → O.value_eq P fuel a' b' = .Ok r

/-- Lists of values of the kinds `ks` compare as their lowerings do. -/
def EqKs (O : Oracle) (Ps P : Program) (T : Id → Option (Id × List Ty × List LK))
    (Cd : Id → Value → Prop) (K : Id → Option Id) (C : Codes) (CT : DCodes) (ks : List LK) : Prop :=
  ∀ {fuel : Int} {vs vs' ws ws' : List Value} {r : Bool}, Has T Cd (.tuple ks) (.TupleV vs) →
    Has T Cd (.tuple ks) (.TupleV ws) → VKs K C ks vs vs' CT → VKs K C ks ws ws' CT →
    O.values_eq Ps fuel vs ws = .Ok r → O.values_eq P fuel vs' ws' = .Ok r

/-- Primitive values compare alike in every program. -/
theorem value_eq_prims (hO : O.Sound) {Ps P : Program} {fuel : Int} {a b : Value}
    (ha : IsPrim a = true) (_hb : IsPrim b = true) :
    O.value_eq Ps fuel a b = O.value_eq P fuel a b := by
  rw [hO.value_eq, hO.value_eq (P := P)]
  cases a <;> simp_all [IsPrim]

section
variable (hO : O.Sound) {Ps P : Program} {T : Id → Option (Id × List Ty × List LK)}
  {Cd : Id → Value → Prop} {E : Id → Bool} {K : Id → Option Id} {C : Codes}
  (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
  (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none)
  (hQ : ∀ {e : EK}, e.ok E = true → EqOn O Ps P (VH T Cd K C e))

include hO in
theorem eqK_prim {k : LK} (hk : ∀ v, Has T Cd k v → IsPrim v = true)
    (hv : ∀ v v', Has T Cd k v → VK K C k v v' CT → v' = v) : EqK O Ps P T Cd K C CT k := by
  intro fuel a a' b b' r ha hb ra rb h
  rw [hv _ _ ha ra, hv _ _ hb rb, ← value_eq_prims hO (hk _ ha) (hk _ hb)]
  exact h

include hQ in
theorem eqK_ek {e : EK} (hok : e.ok E = true) : EqK O Ps P T Cd K C CT e.lk := by
  intro fuel a a' b b' r ha hb ra rb h
  obtain ⟨q, q1, q2⟩ := hQ hok (fuel := fuel) (lk_vh ha ra) (lk_vh hb rb)
  rw [h] at q1; cases q1; exact q2

include hO hE hs hQ in
theorem eqK_mmap {kk w : EK} (hk : kk.ok E = true) (hw : w.ok E = true) :
    EqK O Ps P T Cd K C CT (.mmap kk w) := by
  intro fuel a a' b b' r ha hb ra rb h
  cases ha with
  | mmap hxk hxw hxd =>
  cases hb with
  | mmap hyk hyw hyd =>
  cases a' <;> try (simp only [VK] at ra; done)
  cases b' <;> try (simp only [VK] at rb; done)
  simp only [VK] at ra rb
  obtain ⟨rd, zs, hzs, hzst, rz, -⟩ := ra
  obtain ⟨re, ws, hws, hwst, rw', -⟩ := rb
  obtain ⟨q, q1, q2⟩ := mapeq_mmap hO hE hs hk hw (hQ hk) (hQ hw) (fuel := fuel)
    (fun a b hm => ⟨hxk a b hm, hxw a b hm⟩) (fun a b hm => ⟨hyk a b hm, hyw a b hm⟩)
    hxd hyd hzs hzst hws hwst rz rw' rd re
  rw [h] at q1; cases q1; exact q2

include hO in
mutual
/-- Values of the kinds whose equality the lowering keeps compare as their lowerings do. -/
theorem eqK_of
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none)
    (hQ : ∀ {e : EK}, e.ok E = true → EqOn O Ps P (VH T Cd K C e)) :
    ∀ (k : LK), eqLK E k = true → EqK O Ps P T Cd K C CT k
  | .int, h0 => eqK_ek hQ (e := .prim .int) rfl
  | .bool, h0 => eqK_ek hQ (e := .prim .bool) rfl
  | .real, h0 => eqK_ek hQ (e := .prim .real) rfl
  | .bv s w, h0 => eqK_ek hQ (e := .prim (.bv s w)) rfl
  | .wrap c, h0 => eqK_ek hQ (e := .wrap c) rfl
  | .data s, h => eqK_ek hQ (e := .data s) h
  | .mset e, h => eqK_ek hQ (e := .set e) h
  | .set e, h => by
    rename_i fuel a a' b b' r
    intro ha hb ra rb hr
    have hsub : Sub (.set e) (EK.lk (.set e)) = true := by simp [Sub, EK.lk]
    exact eqK_ek hQ (e := .set e) h (has_sub hsub ha) (has_sub hsub hb)
      (vk_sub hsub ra) (vk_sub hsub rb) hr
  | .mmap kk w, h => by
    simp only [eqLK, Bool.and_eq_true] at h
    exact eqK_mmap hO hE hs hQ h.1 h.2
  | .map kk w, h => by
    simp only [eqLK, Bool.and_eq_true] at h
    rename_i fuel a a' b b' r
    intro ha hb ra rb hr
    have hsub : Sub (.map kk w) (.mmap kk w) = true := by simp [Sub]
    exact eqK_mmap hO hE hs hQ h.1 h.2 (has_sub hsub ha) (has_sub hsub hb)
      (vk_sub hsub ra) (vk_sub hsub rb) hr
  | .prim, h0 => eqK_prim hO (fun v h => by cases h; assumption)
      (fun v v' h r => vr_has (by simpa [VK] using r) h (.inr rfl))
  | .str, h0 => eqK_prim hO (fun v h => by cases h; rfl)
      (fun v v' h r => by cases h; exact vr_prim (by simpa [VK] using r) rfl)
  | .char, h0 => by
    rename_i fuel a a' b b' r
    intro ha hb ra rb hr
    obtain ⟨x, rfl, rfl⟩ := ra
    obtain ⟨y, rfl, rfl⟩ := rb
    rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
    simp
  | .unit, h0 => by
    rename_i fuel a a' b b' r
    intro ha hb ra rb hr
    obtain ⟨rfl, rfl⟩ := ra
    obtain ⟨rfl, rfl⟩ := rb
    rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
    simp only [decide_true]
    rw [hO.values_eq]
  | .tuple ks, h => by
    rename_i fuel a a' b b' r
    intro ha hb ra rb hr
    cases a <;> cases a' <;> simp only [VK] at ra
    cases b <;> cases b' <;> simp only [VK] at rb
    rw [hO.value_eq] at hr
    rw [hO.value_eq]
    exact eqKs_of hE hs hQ ks (by simpa [eqLK] using h) ha hb ra rb hr
  | .sbv w, h0 => by
    rename_i fuel a a' b b' r
    intro ha hb ra rb hr
    obtain ⟨x, rfl, rfl⟩ := ra
    obtain ⟨y, rfl, rfl⟩ := rb
    rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
    simp
  | .fp e s, h0 => by
    -- `Expr.Equals` uses structural `value_eq` on `FPV` bit patterns (distinct from IEEE-754
    -- `Expr.FPEquals`), matching the lowered unsigned bit-vector equality including `-0.0` vs
    -- `+0.0` and canonical `NaN`.
    rename_i fuel a a' b b' r
    intro ha hb ra rb hr
    obtain ⟨x, rfl, rfl⟩ := ra
    obtain ⟨y, rfl, rfl⟩ := rb
    rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
    simp
  | .rm, h0 => by
    rename_i fuel a a' b b' r
    intro ha hb ra rb hr
    obtain ⟨m1, rfl, rfl⟩ := ra
    obtain ⟨m2, rfl, rfl⟩ := rb
    rw [← hr, hO.value_eq, hO.value_eq (P := Ps)]
    have hiff : (Value.BVV false 3 (rmCode m1) = Value.BVV false 3 (rmCode m2)) ↔
        (Value.RoundingModeV m1 = Value.RoundingModeV m2) := by
      constructor
      · intro h
        have h' : rmCode m1 = rmCode m2 := (Value.BVV.inj h).2.2
        have h'' := congrArg rmOfCode h'
        rw [rmOfCode_rmCode, rmOfCode_rmCode] at h''
        exact congrArg Value.RoundingModeV (Option.some.inj h'')
      · intro h
        injection h with hm
        rw [hm]
    exact congrArg Result.Ok (decide_eq_decide.mpr hiff)
  | .any, h | .code _, h | .fn _ _, h => by simp [eqLK] at h

theorem eqKs_of
    (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none)
    (hQ : ∀ {e : EK}, e.ok E = true → EqOn O Ps P (VH T Cd K C e)) :
    ∀ (ks : List LK), eqLKs E ks = true → EqKs O Ps P T Cd K C CT ks
  | [], h0 => by
    rename_i fuel vs vs' ws ws' r
    intro hv hw rv rw hr
    cases hv; cases hw
    cases vs' <;> simp only [VKs] at rv
    cases ws' <;> simp only [VKs] at rw
    rw [hO.values_eq] at hr ⊢
    exact hr
  | k :: ks, h => by
    rename_i fuel vs vs' ws ws' r
    intro hv hw rv rw hr
    simp only [eqLKs, Bool.and_eq_true] at h
    cases hv with
    | tupleCons hv1 hvr =>
    cases hw with
    | tupleCons hw1 hwr =>
    cases vs' <;> simp only [VKs] at rv
    cases ws' <;> simp only [VKs] at rw
    rw [hO.values_eq] at hr
    rw [hO.values_eq]
    simp only [] at hr ⊢
    split at hr
    · next b hb =>
      rw [eqK_of hE hs hQ k h.1 hv1 hw1 rv.1 rw.1 hb]
      cases b
      · simpa using hr
      · simp only [dite_true] at hr ⊢
        exact eqKs_of hE hs hQ ks h.2 hvr hwr rv.2 rw.2 hr
    · cases hr
    · cases hr
end

end

end Inox.Lowered
