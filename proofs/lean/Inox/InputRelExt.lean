/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelResp
public import Inox.InputRelTruth
public import Inox.Founded
import all Inox.Semantics
import all Inox.FEval
import all Inox.Founded
import all Inox.InputNorm
import all Inox.InputNormOps
import all Inox.InputNormResp
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelResp
import all Inox.InputRelTruth

@[expose] public section

/-!
# The extensional comparisons of related values, where they run no code

The extensional equality of two values (`Question.ext_equal`) runs code in two places only: the
comparison of closures where the program compares functions extensionally, and the equality of a
sort that has one of its own. In a program with neither (`ExtFree`), every extensional
comparison is determined (`Oracle.Det`), as its definition consults only the comparisons of the
parts of the values, and the comparison of the other values is `value_eq`, whose answers a sound
oracle gives by their data alone. So related values in a related program (`ProgR`) compare alike,
and the oracle decides their extensional comparisons alike (`extR_of_extFree`).
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.Bridge

/-! ## Flipping the relation -/

section
variable {R : Expr → Expr → Prop}

mutual
theorem RV.flip : ∀ {v v' : Value}, RV R v v' → RV (fun b b' => R b' b) v' v
  | _, _, .scalar h => .scalar h
  | _, _, .tuple h => .tuple (RVs.flip h)
  | _, _, .closure h1 h2 => .closure h1 (REnv.flip h2)
  | _, _, .set h => .set (RVs.flip h)
  | _, _, .bag h => .bag (RBag.flip h)
  | _, _, .map h1 h2 => .map (RMap.flip h1) (RV.flip h2)
  | _, _, .adt h => .adt (RVs.flip h)
  | _, _, .prop h1 h2 => .prop h1 (REnv.flip h2)

theorem RVs.flip : ∀ {vs vs' : List Value}, RVs R vs vs' → RVs (fun b b' => R b' b) vs' vs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (RV.flip h) (RVs.flip hs)

theorem RBag.flip : ∀ {es es' : List BagEntry}, RBag R es es' →
    RBag (fun b b' => R b' b) es' es
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (RV.flip h) (RBag.flip hs)

theorem RMap.flip : ∀ {es es' : List MapEntry}, RMap R es es' →
    RMap (fun b b' => R b' b) es' es
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 hs => .cons (RV.flip h1) (RV.flip h2) (RMap.flip hs)

theorem RBinds.flip : ∀ {bs bs' : List Binding}, RBinds R bs bs' →
    RBinds (fun b b' => R b' b) bs' bs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (RV.flip h) (RBinds.flip hs)

theorem REnv.flip : ∀ {e e' : Env}, REnv R e e' → REnv (fun b b' => R b' b) e' e
  | _, _, .env h => .env (RBinds.flip h)
end

theorem ProgR.flip {P P' : Program} (hP : ProgR R P P') : ProgR (fun b b' => R b' b) P' P := by
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
    subst h2 h3 h5 h6
    refine ⟨?_, rfl, rfl, ?_, rfl, rfl⟩
    · refine List.Forall₂.flip (List.Forall₂.imp (fun a b h => ?_) h1)
      cases a; cases b
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
      exact ⟨e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6⟩
    · refine List.Forall₂.flip (List.Forall₂.imp (fun a b h => ?_) h4)
      cases a; cases b
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
      exact ⟨e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6⟩
end

/-! ## The relation of equality -/

mutual
theorem RV.eq : ∀ {v v' : Value}, RV (fun b b' => b' = b) v v' → v' = v
  | _, _, .scalar _ => rfl
  | _, _, .tuple h => by rw [RVs.eq h]
  | _, _, .closure h1 h2 => by rw [h1, REnv.eq h2]
  | _, _, .set h => by rw [RVs.eq h]
  | _, _, .bag h => by rw [RBag.eq h]
  | _, _, .map h1 h2 => by rw [RMap.eq h1, RV.eq h2]
  | _, _, .adt h => by rw [RVs.eq h]
  | _, _, .prop h1 h2 => by rw [h1, REnv.eq h2]

theorem RVs.eq : ∀ {vs vs' : List Value}, RVs (fun b b' => b' = b) vs vs' → vs' = vs
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [RV.eq h, RVs.eq hs]

theorem RBag.eq : ∀ {es es' : List BagEntry}, RBag (fun b b' => b' = b) es es' → es' = es
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [RV.eq h, RBag.eq hs]

theorem RMap.eq : ∀ {es es' : List MapEntry}, RMap (fun b b' => b' = b) es es' → es' = es
  | _, _, .nil => rfl
  | _, _, .cons h1 h2 hs => by rw [RV.eq h1, RV.eq h2, RMap.eq hs]

theorem RBinds.eq : ∀ {bs bs' : List Binding}, RBinds (fun b b' => b' = b) bs bs' → bs' = bs
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [RV.eq h, RBinds.eq hs]

theorem REnv.eq : ∀ {e e' : Env}, REnv (fun b b' => b' = b) e e' → e' = e
  | _, _, .env h => by rw [RBinds.eq h]
end

theorem progR_eq (P : Program) : ProgR (fun b b' => b' = b) P P := by
  cases P with
  | Program fs cs ss is eq ft =>
    refine ⟨List.forall₂_same.2 fun fd _ => ?_, rfl, rfl, List.forall₂_same.2 fun i _ => ?_,
      rfl, rfl⟩
    · cases fd; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases i; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Programs whose extensional comparisons run no code -/

/-- The program compares no functions extensionally, and gives no sort an equality of its own. -/
def ExtFree (P : Program) : Prop :=
  (match P with | .Program _ _ _ _ eq _ => eq = .NoFunctionEquality) ∧
    ∀ c, sort_equality P c = none

variable {R : Expr → Expr → Prop} {O : Oracle} {P P' : Program}

theorem extFree_progR (hP : ProgR R P P') (h : ExtFree P) : ExtFree P' := by
  refine ⟨?_, fun c => (sort_equality_progR hP c).trans (h.2 c)⟩
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
    obtain ⟨-, -, -, -, h5, -⟩ := hP
    subst h5
    exact h.1

/-- A sound oracle finds related values in a related program equal where it finds the values
equal, and the other way around, where no sort has an equality of its own. -/
theorem value_eq_true_iff (hO : O.SoundRest) (hP : ProgR R P P')
    (hEq : ∀ c, sort_equality P c = none) {fuel : Int} {a a' b b' : Value} (ha : RV R a a')
    (hb : RV R b b') :
    O.value_eq P' fuel a' b' = .Ok true ↔ O.value_eq P fuel a b = .Ok true :=
  ⟨(respR_of_noEq hO hP.flip fun c => (sort_equality_progR hP c).trans (hEq c)).value_eq
      fuel a' a b' b true ha.flip hb.flip,
    (respR_of_noEq hO hP hEq).value_eq fuel a a' b b' true ha hb⟩

/-! ## The definitions of the extensional comparisons of related values -/

section
variable {qa qa' : Question → Bool}

theorem r_all_ext {xs0 ys0 : List Value}
    (hq : ∀ x x' y y', x ∈ xs0 → y ∈ ys0 → RV R x x' → RV R y y' →
      qa (.ext_equal P x y) = qa' (.ext_equal P' x' y')) :
    ∀ {xs xs' ys ys' : List Value}, RVs R xs xs' → RVs R ys ys' → (∀ x ∈ xs, x ∈ xs0) →
    (∀ y ∈ ys, y ∈ ys0) →
    all_ext_equal_with O qa P xs ys = all_ext_equal_with O qa' P' xs' ys'
  | _, _, _, _, .nil, .nil, _, _ => rfl
  | _, _, _, _, .nil, .cons _ _, _, _ => rfl
  | _, _, _, _, .cons _ _, .nil, _, _ => rfl
  | x :: _, _, y :: _, _, .cons hx hxs, .cons hy hys, hmx, hm => by
    simp only [all_ext_equal_with]
    rw [hq _ _ _ _ (hmx x List.mem_cons_self) (hm y List.mem_cons_self) hx hy,
      r_all_ext hq hxs hys (fun z hz => hmx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hm z (List.mem_cons_of_mem _ hz))]

theorem r_ext_member {v v' : Value} (hv : RV R v v') {xs0 : List Value}
    (hq : ∀ x x', x ∈ xs0 → RV R x x' → qa (.ext_equal P v x) = qa' (.ext_equal P' v' x')) :
    ∀ {xs xs' : List Value}, RVs R xs xs' → (∀ x ∈ xs, x ∈ xs0) →
    ext_member_with O qa P xs v = ext_member_with O qa' P' xs' v'
  | _, _, .nil, _ => rfl
  | x :: _, _, .cons hx hxs, hm => by
    simp only [ext_member_with]
    rw [hq _ _ (hm x List.mem_cons_self) hx,
      r_ext_member hv hq hxs (fun z hz => hm z (List.mem_cons_of_mem _ hz))]

theorem r_ext_subset {ys ys' : List Value} (hys : RVs R ys ys') {xs0 : List Value}
    (hq : ∀ x x' y y', x ∈ xs0 → y ∈ ys → RV R x x' → RV R y y' →
      qa (.ext_equal P x y) = qa' (.ext_equal P' x' y')) :
    ∀ {xs xs' : List Value}, RVs R xs xs' → (∀ x ∈ xs, x ∈ xs0) →
    ext_subset_with O qa P xs ys = ext_subset_with O qa' P' xs' ys'
  | _, _, .nil, _ => rfl
  | x :: _, _, .cons hx hxs, hm => by
    simp only [ext_subset_with]
    rw [r_ext_member hx (fun y y' hy hy' => hq _ _ _ _ (hm x List.mem_cons_self) hy hx hy') hys
        (fun _ h => h),
      r_ext_subset hys hq hxs (fun z hz => hm z (List.mem_cons_of_mem _ hz))]

end

/-- The definition of the extensional equality of related values in a related program is that of
the values, where the comparisons of their parts below `N` answer alike, and the program runs no
code to compare values. -/
theorem r_ext_rhs (hO : O.SoundRest) (hP : ProgR R P P') (hF : ExtFree P) {qa qa' : Question → Bool}
    {N : Nat}
    (hq : ∀ x x' y y', sizeOf x < N → sizeOf y < N → RV R x x' → RV R y y' →
      qa (.ext_equal P x y) = qa' (.ext_equal P' x' y'))
    {a a' b b' : Value} (hsa : sizeOf a ≤ N) (hsb : sizeOf b ≤ N) (ha : RV R a a')
    (hb : RV R b b') :
    O.rhsWith qa (.ext_equal P a b) = O.rhsWith qa' (.ext_equal P' a' b') := by
  have hF' := extFree_progR hP hF
  have hve : ∀ fuel, O.value_eq P' fuel a' b' = .Ok true ↔ O.value_eq P fuel a b = .Ok true :=
    fun _ => value_eq_true_iff hO hP hF.2 ha hb
  have e1 : P.5 = .NoFunctionEquality := by cases P; exact hF.1
  have e2 : P'.5 = .NoFunctionEquality := by cases P'; exact hF'.1
  have hs1 := hF.2
  have hs2 := hF'.2
  simp only [Oracle.rhsWith]
  -- the parts of the values are below `N`
  have hlt : ∀ {x : Value} {xs : List Value}, x ∈ xs → sizeOf xs < N → sizeOf x < N :=
    fun hx h => by have := sizeOf_mem_lt hx; omega
  cases ha with
  | scalar h1 => cases a <;> simp only [Scalar, reduceCtorEq] at h1 <;> (rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, hve])
  | closure =>
    cases hb with
    | scalar h1 => cases b <;> simp only [Scalar, reduceCtorEq] at h1 <;> rfl
    | closure => simp only [e1, e2]
    | _ => rfl
  | tuple hxs =>
    rename_i xs xs'
    cases hb with
    | scalar h1 => cases b <;> simp only [Scalar, reduceCtorEq] at h1 <;> rfl
    | tuple hys =>
      rename_i ys ys'
      simp only [Value.TupleV.sizeOf_spec] at hsa hsb
      exact r_all_ext (fun x x' y y' hx hy hx' hy' =>
        hq x x' y y' (hlt hx (by omega)) (hlt hy (by omega)) hx' hy') hxs hys
        (fun _ h => h) (fun _ h => h)
    | _ => rfl
  | set hxs =>
    rename_i xs xs'
    cases hb with
    | scalar h1 => cases b <;> simp only [Scalar, reduceCtorEq] at h1 <;> rfl
    | set hys =>
      rename_i ys ys'
      simp only [Value.SetV.sizeOf_spec] at hsa hsb
      dsimp only
      rw [r_ext_subset hys (fun x x' y y' hx hy hx' hy' =>
          hq x x' y y' (hlt hx (by omega)) (hlt hy (by omega)) hx' hy') hxs (fun _ h => h),
        r_ext_subset hxs (fun x x' y y' hx hy hx' hy' =>
          hq x x' y y' (hlt hx (by omega)) (hlt hy (by omega)) hx' hy') hys (fun _ h => h)]
    | _ => rfl
  | bag => (rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, hve])
  | map => (rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, hve])
  | prop => (rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, hve])
  | adt hxs =>
    rename_i c tps xs xs'
    dsimp only
    rw [hs1 c, hs2 c]
    cases hb with
    | scalar h1 => cases b <;> simp only [Scalar, reduceCtorEq] at h1 <;> rfl
    | adt hys =>
      rename_i d tps' ys ys'
      simp only [Value.ADTV.sizeOf_spec] at hsa hsb
      dsimp only
      rw [r_all_ext (fun x x' y y' hx hy hx' hy' =>
        hq x x' y y' (hlt hx (by omega)) (hlt hy (by omega)) hx' hy') hxs hys
        (fun _ h => h) (fun _ h => h)]
    | _ => rfl

/-! ## Every extensional comparison is determined, and related values compare alike -/

/-- In a program whose extensional comparisons run no code, every extensional comparison is
determined, as its definition with the oracle's answers gives it. -/
theorem ext_det (hO : O.Sound) {Q : Program} (hF : ExtFree Q) : ∀ N : Nat, ∀ a b : Value,
    sizeOf a < N → sizeOf b < N →
    O.Det (.ext_equal Q a b) (O.ext_equal Q a b) ∧
      O.ext_equal Q a b = O.rhsWith O.answer (.ext_equal Q a b)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hs, hs' => by
    have ih := ext_det hO hF N
    have hd : O.Det (.ext_equal Q a b) (O.rhsWith O.answer (.ext_equal Q a b)) :=
      Oracle.Det.step fun qa hqa =>
        r_ext_rhs (R := fun b b' => b' = b) hO.toSoundRest (progR_eq Q) hF
          (fun x x' y y' hx hy hx' hy' => by
            rw [RV.eq hx', RV.eq hy']
            exact hqa _ _ (ih x y hx hy).1)
          (by omega) (by omega) (rv_refl (R := fun b b' => b' = b) (fun _ => rfl) a)
          (rv_refl (R := fun b b' => b' = b) (fun _ => rfl) b)
    have e : O.ext_equal Q a b = O.rhsWith O.answer (.ext_equal Q a b) := hO.det hd
    exact ⟨e ▸ hd, e⟩

/-- Related values in a related program, whose extensional comparisons run no code, compare
extensionally alike. -/
theorem ext_equal_r (hO : O.Sound) (hP : ProgR R P P') (hF : ExtFree P) : ∀ N : Nat,
    ∀ a b : Value, sizeOf a < N → sizeOf b < N → ∀ a' b', RV R a a' → RV R b b' →
    O.ext_equal P' a' b' = O.ext_equal P a b
  | 0, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hs, hs', a', b', ha, hb => by
    have ih := ext_equal_r hO hP hF N
    rw [(ext_det hO hF (N + 1) a b hs hs').2,
      (ext_det hO (extFree_progR hP hF) (sizeOf a' + sizeOf b' + 1) a' b' (by omega)
        (by omega)).2]
    exact (r_ext_rhs hO.toSoundRest hP hF (qa := O.answer) (qa' := O.answer)
      (fun x x' y y' hx hy hx' hy' => (ih x y hx hy x' y' hx' hy').symm)
      (by omega) (by omega) ha hb).symm

theorem ext_member_r (hO : O.Sound) (hP : ProgR R P P') (hF : ExtFree P) {a a' : Value}
    (ha : RV R a a') : ∀ {xs xs' : List Value}, RVs R xs xs' →
    ext_member O P' xs' a' = ext_member O P xs a
  | _, _, .nil => rfl
  | x :: _, _, .cons hx hxs => by
    simp only [ext_member]
    rw [ext_equal_r hO hP hF (sizeOf a + sizeOf x + 1) a x (by omega) (by omega) _ _ ha hx,
      ext_member_r hO hP hF ha hxs]

theorem ext_subset_r (hO : O.Sound) (hP : ProgR R P P') (hF : ExtFree P) {ys ys' : List Value}
    (hys : RVs R ys ys') : ∀ {xs xs' : List Value}, RVs R xs xs' →
    ext_subset O P' xs' ys' = ext_subset O P xs ys
  | _, _, .nil => rfl
  | _, _, .cons hx hxs => by
    simp only [ext_subset]
    rw [ext_member_r hO hP hF hx hys, ext_subset_r hO hP hF hys hxs]

/-- A sound oracle decides the extensional comparisons of related values in a related program as
those of the values, where the program compares no functions extensionally and gives no sort an
equality of its own. -/
theorem extR_of_extFree (hO : O.Sound) (hP : ProgR R P P') (hF : ExtFree P) : ExtR R O P P' := by
  have hF' := extFree_progR hP hF
  have hdet : ∀ a b, O.Det (.ext_equal P' a b) (O.ext_equal P' a b) := fun a b =>
    (ext_det hO hF' (sizeOf a + sizeOf b + 1) a b (by omega) (by omega)).1
  have hmem : ∀ xs a, ExtMemDet O P' xs a := fun xs a => .inl fun x _ => hdet a x
  exact {
    ext_equal := fun a a' b b' ha hb _ =>
      ⟨.inl (hdet a' b'),
        ext_equal_r hO hP hF (sizeOf a + sizeOf b + 1) a b (by omega) (by omega) _ _ ha hb⟩
    member := fun xs xs' a a' hxs ha _ => ⟨hmem xs' a', ext_member_r hO hP hF ha hxs⟩
    subset := fun xs xs' ys ys' hxs hys _ =>
      ⟨.inl fun x _ => hmem ys' x, ext_subset_r hO hP hF hys hxs⟩ }

end Inox.InputNorm
