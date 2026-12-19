/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEquivalent
import Inox.Classes
import Inox.ClassCodes
import Inox.ExtCoherent
import Inox.IntendedClass
import Inox.Lowered.Intended
import Inox.Lowered.IntendedClasses

/-!
# Bridges from oracle laws, `dispG`, and `lamG` to `FRespects`

Constructs `ExtRespects`, `TypesRespect`, `GraphRespects`, and `FRespects` without depending on
`Inox.Lowered.IntendedBridge`:

- `extRespects_of_noExt`, `extRespects_of_oracle`, `extRespects_of_sq`, `typesRespect_of_oracle`,
  and `typesRespect_of_sq` derive `ExtRespects` and `TypesRespect` from oracle laws (`O.Sound`,
  `O.Respects`, `O.TypingWF`) together with the extensional/type well-foundedness transfer or
  `NoFunctionEquality`;
- `graphRespects_noGraph`, `fRespects_noGraph`, and general `graphRespects_of_equiv` /
  `graphRespects_of_eq`;
- `vr_ev`, `ve_ev`, `vk_ev`, `vks_ev` preserve `VR`/`VE`/`VK`/`VKs` under right-hand value
  equivalence `EV` for all non-function kinds (`noFnLK`) without `EK` case splits;
- `graphRespects_dispG` and `graphRespects_lamG` prove `GraphRespects` for `dispG` (under
  `AppTyped`, `AppCongr`, and `VKs` equivalence stability) and `lamG` (under `LamCongr`,
  `LamClass`, code-disjointness, and `EVs`-compatibility, specialized cleanly to `classCodes`);
- `fRespects_of_graph` packages `GraphRespects G` and oracle laws into `FRespects G O P`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inox.Rules

open Inox.Semantics
open Inox.Encoded
open Inox.Equivalent
open Inox.FEquivalent
open Inox.FMono
open Inox.Classes
open Inox.QEquiv
open Inox.Lowered

section OracleBridges

/-- A program has no extensional equality (`FunctionEquality.NoFunctionEquality`). -/
def NoExt (P : Program) : Prop :=
  match P with
  | .Program _ _ _ _ eq _ => eq = .NoFunctionEquality

private theorem all_ext_equal_with_agree {O : Oracle} {P : Program} {qa : Question → Bool}
    (hqa : O.Consistent qa) :
    ∀ {xs ys : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, O.WF (.ext_equal P x y)) →
      all_ext_equal_with O qa P xs ys = all_ext_equal_with O O.detAnswer P xs ys
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, hwf => by
    simp only [all_ext_equal_with]
    have hxy := hwf x (by simp) y (by simp)
    rw [hxy.agree hqa Oracle.consistent_detAnswer,
      all_ext_equal_with_agree hqa fun x' hx' y' hy' =>
        hwf x' (by simp [hx']) y' (by simp [hy'])]

private theorem ext_member_with_agree {O : Oracle} {P : Program} {qa : Question → Bool}
    (hqa : O.Consistent qa) {v : Value} :
    ∀ {ys : List Value}, (∀ y ∈ ys, O.WF (.ext_equal P v y)) →
      ext_member_with O qa P ys v = ext_member_with O O.detAnswer P ys v
  | [], _ => rfl
  | y :: ys, hwf => by
    simp only [ext_member_with]
    rw [(hwf y (by simp)).agree hqa Oracle.consistent_detAnswer,
      ext_member_with_agree hqa fun y' hy' => hwf y' (by simp [hy'])]

private theorem ext_subset_with_agree {O : Oracle} {P : Program} {qa : Question → Bool}
    (hqa : O.Consistent qa) {ys : List Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, O.WF (.ext_equal P x y)) →
      ext_subset_with O qa P xs ys = ext_subset_with O O.detAnswer P xs ys
  | [], _ => rfl
  | x :: xs, hwf => by
    simp only [ext_subset_with]
    rw [ext_member_with_agree hqa fun y hy => hwf x (by simp) y hy,
      ext_subset_with_agree hqa fun x' hx' y hy => hwf x' (by simp [hx']) y hy]

private theorem noExt_ext_wf_aux (O : Oracle) {P : Program} (hNE : NoExt P) :
    ∀ (n : Nat) (a b : Value), sizeOf a + sizeOf b ≤ n → O.WF (.ext_equal P a b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hsz
    cases a with
    | ClosureV _ _ _ =>
      cases b <;>
        first
        | wf_leaf
        | (obtain ⟨nm, cs, ss, fs, eq, ft⟩ := P
           simp only [NoExt] at hNE
           subst hNE
           wf_leaf)
    | TupleV xs =>
      cases b with
      | TupleV ys =>
        refine Oracle.WF.intro fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        refine all_ext_equal_with_agree hqa fun x hx y hy => ?_
        have hx' : sizeOf x < sizeOf (Value.TupleV xs) := by
          have := List.sizeOf_lt_of_mem hx
          simp only [Value.TupleV.sizeOf_spec]
          omega
        have hy' : sizeOf y < sizeOf (Value.TupleV ys) := by
          have := List.sizeOf_lt_of_mem hy
          simp only [Value.TupleV.sizeOf_spec]
          omega
        exact ih (sizeOf x + sizeOf y) (by omega) x y (Nat.le_refl _)
      | _ => wf_leaf
    | SetV t xs =>
      cases b with
      | SetV u ys =>
        refine Oracle.WF.intro fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        have hsx : ∀ x ∈ xs, sizeOf x < sizeOf (Value.SetV t xs) := fun x hx => by
          have := List.sizeOf_lt_of_mem hx
          simp only [Value.SetV.sizeOf_spec]
          omega
        have hsy : ∀ y ∈ ys, sizeOf y < sizeOf (Value.SetV u ys) := fun y hy => by
          have := List.sizeOf_lt_of_mem hy
          simp only [Value.SetV.sizeOf_spec]
          omega
        rw [ext_subset_with_agree hqa fun x hx y hy =>
            ih (sizeOf x + sizeOf y) (by have := hsx x hx; have := hsy y hy; omega) x y
              (Nat.le_refl _),
          ext_subset_with_agree hqa fun y hy x hx =>
            ih (sizeOf y + sizeOf x) (by have := hsx x hx; have := hsy y hy; omega) y x
              (Nat.le_refl _)]
      | _ => wf_leaf
    | ADTV c tps xs =>
      cases hse : sort_equality P c with
      | some _ =>
        refine Oracle.WF.intro fun qa _ => ?_
        simp only [Oracle.rhsWith, hse]
      | none =>
        cases b with
        | ADTV d tps' ys =>
          refine Oracle.WF.intro fun qa hqa => ?_
          simp only [Oracle.rhsWith, hse]
          congr 1
          refine all_ext_equal_with_agree hqa fun x hx y hy => ?_
          have hx' : sizeOf x < sizeOf (Value.ADTV c tps xs) := by
            have := List.sizeOf_lt_of_mem hx
            simp only [Value.ADTV.sizeOf_spec]
            omega
          have hy' : sizeOf y < sizeOf (Value.ADTV d tps' ys) := by
            have := List.sizeOf_lt_of_mem hy
            simp only [Value.ADTV.sizeOf_spec]
            omega
          exact ih (sizeOf x + sizeOf y) (by omega) x y (Nat.le_refl _)
        | _ => wf_leaf
    | IntV _ | BoolV _ | UnitV | CharV _ | RealV _ _ | StringV _ | BVV _ _ _
    | FPV _ _ _ | RoundingModeV _ | BagV _ _ | MapV _ _ _ _ | PropV _ _ =>
      wf_leaf

/-- Under `NoExt P`, every extensional equality question `.ext_equal P a b` is well-founded. -/
theorem noExt_ext_wf (O : Oracle) {P : Program} (hNE : NoExt P) (a b : Value) :
    O.WF (.ext_equal P a b) :=
  noExt_ext_wf_aux O hNE (sizeOf a + sizeOf b) a b (Nat.le_refl _)

private theorem ev_closure_inv {ps : List Param} {b : Expr} {e : Env} {w : Value}
    (h : EV (.ClosureV ps b e) w) : ∃ ps' b' e', w = .ClosureV ps' b' e' := by
  cases e
  rw [EV, eqv_iff] at h
  obtain ⟨qs, c, _, vars2, _, rfl, _, _⟩ := h
  exact ⟨_, _, _, rfl⟩

private theorem ev_not_closure {v w : Value} (h : EV v w) :
    (∃ ps b e, v = .ClosureV ps b e) ↔ (∃ ps b e, w = .ClosureV ps b e) :=
  ⟨fun ⟨_, _, _, hv⟩ => ev_closure_inv (hv ▸ h),
   fun ⟨_, _, _, hw⟩ => ev_closure_inv (hw ▸ eqv_symm h)⟩

private theorem ev_tuple_inv {xs : List Value} {w : Value} (h : EV (.TupleV xs) w) :
    ∃ ys, w = .TupleV ys ∧ EVs xs ys := by
  rw [EV, eqv_iff] at h
  exact h

private theorem ev_not_tuple {v w : Value} (h : EV v w) :
    (∃ xs, v = .TupleV xs) ↔ (∃ ys, w = .TupleV ys) :=
  ⟨fun ⟨_, hv⟩ => let ⟨ys, hw, _⟩ := ev_tuple_inv (hv ▸ h); ⟨ys, hw⟩,
   fun ⟨_, hw⟩ => let ⟨xs, hv, _⟩ := ev_tuple_inv (hw ▸ eqv_symm h); ⟨xs, hv⟩⟩

private theorem ev_adt_inv {c : Id} {tps : List Ty} {xs : List Value} {w : Value}
    (h : EV (.ADTV c tps xs) w) :
    ∃ ys, w = .ADTV c tps ys ∧ EVs xs ys := by
  rw [EV, eqv_iff] at h
  exact h

private theorem ev_not_adt {v w : Value} (h : EV v w) :
    (∃ c tps xs, v = .ADTV c tps xs) ↔ (∃ c tps ys, w = .ADTV c tps ys) :=
  ⟨fun ⟨c, tps, _, hv⟩ => let ⟨ys, hw, _⟩ := ev_adt_inv (hv ▸ h); ⟨c, tps, ys, hw⟩,
   fun ⟨c, tps, _, hw⟩ => let ⟨xs, hv, _⟩ := ev_adt_inv (hw ▸ eqv_symm h); ⟨c, tps, xs, hv⟩⟩

private theorem ev_scalar_eq' {v w : Value} (hs : scalar v = true) (h : EV v w) : w = v := by
  rcases eqv_scalar_or h with rfl | ⟨h1, _⟩
  · rfl
  · rw [hs] at h1; cases h1

private theorem ev_set_inv {t : Ty} {xs : List Value} {w : Value} (h : EV (.SetV t xs) w) :
    ∃ u ys, w = .SetV u ys ∧ EVs xs ys := by
  rw [EV, eqv_iff] at h
  obtain ⟨u, ys, rfl, _, h⟩ := h
  exact ⟨u, ys, rfl, h⟩

private theorem ev_not_set {v w : Value} (h : EV v w) :
    (∃ t xs, v = .SetV t xs) ↔ (∃ u ys, w = .SetV u ys) :=
  ⟨fun ⟨_, _, hv⟩ => let ⟨u, ys, hw, _⟩ := ev_set_inv (hv ▸ h); ⟨u, ys, hw⟩,
   fun ⟨_, _, hw⟩ => let ⟨t, xs, hv, _⟩ := ev_set_inv (hw ▸ eqv_symm h); ⟨t, xs, hv⟩⟩

private theorem ext_member_with_congr {O : Oracle} {qa : Question → Bool} {P : Program}
    {v v' : Value} : ∀ {zs zs' : List Value}, EVs zs zs' →
      (∀ z ∈ zs, ∀ z', EV z z' → qa (.ext_equal P v' z') = qa (.ext_equal P v z)) →
      ext_member_with O qa P zs' v' = ext_member_with O qa P zs v
  | [], zs', h, _ => by
    cases zs' with
    | nil => rfl
    | cons _ _ => simp [EVs] at h
  | z :: zs, zs', h, hq => by
    cases zs' with
    | nil => simp [EVs] at h
    | cons z' zs' =>
      simp only [EVs, equiv_values, Bool.and_eq_true] at h
      simp only [ext_member_with]
      rw [hq z (by simp) z' h.1, ext_member_with_congr h.2 fun y hy y' => hq y (by simp [hy]) y']

private theorem ext_subset_with_congr {O : Oracle} {qa : Question → Bool} {P : Program}
    {ys ys' : List Value} (hy : EVs ys ys') : ∀ {xs xs' : List Value}, EVs xs xs' →
      (∀ x ∈ xs, ∀ y ∈ ys, ∀ x' y', EV x x' → EV y y' →
        qa (.ext_equal P x' y') = qa (.ext_equal P x y)) →
      ext_subset_with O qa P xs' ys' = ext_subset_with O qa P xs ys
  | [], xs', h, _ => by
    cases xs' with
    | nil => rfl
    | cons _ _ => simp [EVs] at h
  | x :: xs, xs', h, hq => by
    cases xs' with
    | nil => simp [EVs] at h
    | cons x' xs' =>
      simp only [EVs, equiv_values, Bool.and_eq_true] at h
      simp only [ext_subset_with]
      rw [ext_member_with_congr hy fun y hy y' hyy => hq x (by simp) y hy x' y' h.1 hyy,
        ext_subset_with_congr hy h.2 fun u hu => hq u (by simp [hu])]

private theorem evs_cons_inv {x : Value} {xs ys : List Value} (h : EVs (x :: xs) ys) :
    ∃ y ys', ys = y :: ys' ∧ EV x y ∧ EVs xs ys' := by
  cases ys with
  | nil => simp [EVs] at h
  | cons y ys' =>
    simp only [EVs, equiv_values, Bool.and_eq_true] at h
    exact ⟨y, ys', rfl, h.1, h.2⟩

private theorem evs_nil_inv {ys : List Value} (h : EVs [] ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons _ _ => simp [EVs] at h

private theorem noExt_ext_equal_ev_aux {O : Oracle} (hO : O.Sound) (hR : O.Respects)
    {P : Program} (hNE : NoExt P) :
    ∀ (n : Nat) (a a' b b' : Value), sizeOf a + sizeOf b ≤ n → EV a a' → EV b b' →
      O.ext_equal P a' b' = O.ext_equal P a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a a' b b' hsz ha hb
    have hwa := hO.det_answer (noExt_ext_wf O hNE a b)
    have hwa' := hO.det_answer (noExt_ext_wf O hNE a' b')
    have hr1 : O.ext_equal P a b = O.rhsWith O.answer (.ext_equal P a b) :=
      (hwa.rhs hO.consistent).symm
    have hr2 : O.ext_equal P a' b' = O.rhsWith O.answer (.ext_equal P a' b') :=
      (hwa'.rhs hO.consistent).symm
    rw [hr1, hr2]
    have hvalEq : ∀ fuel, O.value_eq P fuel a' b' = O.value_eq P fuel a b := by
      intro fuel
      have hrv := hR.value_eq P fuel a b a' b'
      simp only [respects_value_eq, ha, hb, Bool.and_self, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at hrv
      exact hrv.symm
    have hlist : ∀ xs xs' ys ys',
        (∀ x ∈ xs, sizeOf x < sizeOf a) → (∀ y ∈ ys, sizeOf y < sizeOf b) →
        EVs xs xs' → EVs ys ys' →
        all_ext_equal_with O O.answer P xs' ys' = all_ext_equal_with O O.answer P xs ys := by
      intro xs xs' ys ys' hxs hys hxs' hys'
      induction xs generalizing xs' ys ys' with
      | nil =>
        obtain rfl := evs_nil_inv hxs'
        cases ys with
        | nil =>
          obtain rfl := evs_nil_inv hys'
          rfl
        | cons y ys =>
          obtain ⟨y', ys', rfl, _, _⟩ := evs_cons_inv hys'
          rfl
      | cons x xs ihxs =>
        obtain ⟨x', xs', rfl, hxx', hxs''⟩ := evs_cons_inv hxs'
        cases ys with
        | nil =>
          obtain rfl := evs_nil_inv hys'
          rfl
        | cons y ys =>
          obtain ⟨y', ys', rfl, hyy', hys''⟩ := evs_cons_inv hys'
          simp only [all_ext_equal_with]
          have hfx := ih (sizeOf x + sizeOf y)
            (by have := hxs x (by simp); have := hys y (by simp); omega)
            x x' y y' (Nat.le_refl _) hxx' hyy'
          change O.answer (.ext_equal P x' y') = O.answer (.ext_equal P x y) at hfx
          rw [hfx, ihxs xs' ys ys' (fun u hu => hxs u (by simp [hu]))
            (fun v hv => hys v (by simp [hv])) hxs'' hys'']
    cases a with
    | ClosureV ps body env =>
      have ⟨ps', body', env', ha'⟩ := (ev_not_closure ha).mp ⟨ps, body, env, rfl⟩
      subst ha'
      cases P with
      | Program nm cs ss fs eq ft =>
        simp only [NoExt] at hNE
        subst hNE
        by_cases hcb : ∃ p1 b1 e1, b = .ClosureV p1 b1 e1
        · obtain ⟨p1, b1, e1, rfl⟩ := hcb
          obtain ⟨p2, b2, e2, hb'⟩ := (ev_not_closure hb).mp ⟨p1, b1, e1, rfl⟩
          subst hb'
          simp [Oracle.rhsWith]
        · cases b with
          | IntV _ | BoolV _ | UnitV | CharV _ | RealV _ _ | StringV _ | BVV _ _ _
          | FPV _ _ _ | RoundingModeV _ =>
            obtain rfl := ev_scalar_eq' rfl hb
            first | (simp only [Oracle.rhsWith]; done) |
              (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
          | TupleV _ =>
            obtain ⟨ys', rfl, _⟩ := ev_tuple_inv hb
            first | (simp only [Oracle.rhsWith]; done) |
              (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
          | ClosureV p1 b1 e1 => exact absurd ⟨p1, b1, e1, rfl⟩ hcb
          | ADTV _ _ _ =>
            obtain ⟨ys', rfl, _⟩ := ev_adt_inv hb
            first | (simp only [Oracle.rhsWith]; done) |
              (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
          | SetV _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
            first | (simp only [Oracle.rhsWith]; done) |
              (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
          | BagV _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
            first | (simp only [Oracle.rhsWith]; done) |
              (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
          | MapV _ _ _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _, _, _⟩ := hb
            first | (simp only [Oracle.rhsWith]; done) |
              (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
          | PropV _ env0 =>
            cases env0; rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _⟩ := hb
            first | (simp only [Oracle.rhsWith]; done) |
              (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
    | TupleV xs =>
      obtain ⟨xs', rfl, hxs'⟩ := ev_tuple_inv ha
      by_cases htb : ∃ ys, b = .TupleV ys
      · obtain ⟨ys, rfl⟩ := htb
        obtain ⟨ys', rfl, hys'⟩ := ev_tuple_inv hb
        simp only [Oracle.rhsWith]
        refine hlist xs xs' ys ys'
          (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp; omega)
          (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp; omega)
          hxs' hys'
      · cases b with
        | IntV _ | BoolV _ | UnitV | CharV _ | RealV _ _ | StringV _ | BVV _ _ _
        | FPV _ _ _ | RoundingModeV _ =>
          obtain rfl := ev_scalar_eq' rfl hb
          first | (simp only [Oracle.rhsWith]; done) |
            (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
        | TupleV ys => exact absurd ⟨ys, rfl⟩ htb
        | ClosureV p1 b1 e1 =>
          obtain ⟨p2, b2, e2, hb'⟩ := (ev_not_closure hb).mp ⟨p1, b1, e1, rfl⟩
          subst hb'
          first | (simp only [Oracle.rhsWith]; done) |
            (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
        | ADTV _ _ _ =>
          obtain ⟨ys', rfl, _⟩ := ev_adt_inv hb
          first | (simp only [Oracle.rhsWith]; done) |
            (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
        | SetV _ _ =>
          rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
          first | (simp only [Oracle.rhsWith]; done) |
            (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
        | BagV _ _ =>
          rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
          first | (simp only [Oracle.rhsWith]; done) |
            (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
        | MapV _ _ _ _ =>
          rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _, _, _⟩ := hb
          first | (simp only [Oracle.rhsWith]; done) |
            (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
        | PropV _ env0 =>
          cases env0; rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _⟩ := hb
          first | (simp only [Oracle.rhsWith]; done) |
            (simp only [Oracle.rhsWith]; congr 1; funext fuel; exact hvalEq fuel)
    | ADTV c tps xs =>
      obtain ⟨xs', rfl, hxs'⟩ := ev_adt_inv ha
      cases hse : sort_equality P c with
      | some _ =>
        simp only [Oracle.rhsWith, hse, decide_eq_decide, decide_eq_true_eq, hvalEq]
      | none =>
        by_cases hab : ∃ d tps2 ys, b = .ADTV d tps2 ys
        · obtain ⟨d, tps2, ys, rfl⟩ := hab
          obtain ⟨ys', rfl, hys'⟩ := ev_adt_inv hb
          simp only [Oracle.rhsWith, hse]
          congr 1
          refine hlist xs xs' ys ys'
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp; omega)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp; omega)
            hxs' hys'
        · cases b with
          | IntV _ | BoolV _ | UnitV | CharV _ | RealV _ _ | StringV _ | BVV _ _ _
          | FPV _ _ _ | RoundingModeV _ =>
            obtain rfl := ev_scalar_eq' rfl hb
            first | (simp only [Oracle.rhsWith, hse]; done) |
              (simp only [Oracle.rhsWith, hse]; congr 1; funext fuel; exact hvalEq fuel)
          | TupleV _ =>
            obtain ⟨ys', rfl, _⟩ := ev_tuple_inv hb
            first | (simp only [Oracle.rhsWith, hse]; done) |
              (simp only [Oracle.rhsWith, hse]; congr 1; funext fuel; exact hvalEq fuel)
          | ClosureV p1 b1 e1 =>
            obtain ⟨p2, b2, e2, hb'⟩ := (ev_not_closure hb).mp ⟨p1, b1, e1, rfl⟩
            subst hb'
            first | (simp only [Oracle.rhsWith, hse]; done) |
              (simp only [Oracle.rhsWith, hse]; congr 1; funext fuel; exact hvalEq fuel)
          | ADTV d tps2 ys => exact absurd ⟨d, tps2, ys, rfl⟩ hab
          | SetV _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
            first | (simp only [Oracle.rhsWith, hse]; done) |
              (simp only [Oracle.rhsWith, hse]; congr 1; funext fuel; exact hvalEq fuel)
          | BagV _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
            first | (simp only [Oracle.rhsWith, hse]; done) |
              (simp only [Oracle.rhsWith, hse]; congr 1; funext fuel; exact hvalEq fuel)
          | MapV _ _ _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _, _, _⟩ := hb
            first | (simp only [Oracle.rhsWith, hse]; done) |
              (simp only [Oracle.rhsWith, hse]; congr 1; funext fuel; exact hvalEq fuel)
          | PropV _ env0 =>
            cases env0; rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _⟩ := hb
            first | (simp only [Oracle.rhsWith, hse]; done) |
              (simp only [Oracle.rhsWith, hse]; congr 1; funext fuel; exact hvalEq fuel)
    | IntV _ | BoolV _ | UnitV | CharV _ | RealV _ _ | StringV _ | BVV _ _ _
    | FPV _ _ _ | RoundingModeV _ =>
      obtain rfl := ev_scalar_eq' rfl ha
      simp only [Oracle.rhsWith, decide_eq_decide, decide_eq_true_eq, hvalEq]
    | SetV t xs =>
      obtain ⟨t2, xs2, rfl, hxs2⟩ := ev_set_inv ha
      by_cases hbs : ∃ u ys, b = .SetV u ys
      · obtain ⟨u, ys, rfl⟩ := hbs
        obtain ⟨u2, ys2, rfl, hys2⟩ := ev_set_inv hb
        simp only [Oracle.rhsWith]
        simp only [Value.SetV.sizeOf_spec] at hsz
        rw [ext_subset_with_congr hys2 hxs2 fun x hx y hy x' y' h1 h2 =>
            ih (sizeOf x + sizeOf y)
              (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
              x x' y y' (Nat.le_refl _) h1 h2,
          ext_subset_with_congr hxs2 hys2 fun y hy x hx y' x' h1 h2 =>
            ih (sizeOf y + sizeOf x)
              (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
              y y' x x' (Nat.le_refl _) h1 h2]
      · have hbs' : ¬∃ u ys, b' = .SetV u ys := fun h => hbs ((ev_not_set hb).mpr h)
        cases b <;> cases b' <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hbs |
          exact absurd ⟨_, _, rfl⟩ hbs'
    | BagV t xs =>
      rw [EV, eqv_iff] at ha
      obtain ⟨t2, xs2, rfl, _, _⟩ := ha
      simp only [Oracle.rhsWith, decide_eq_decide, decide_eq_true_eq, hvalEq]
    | MapV k t xs d =>
      rw [EV, eqv_iff] at ha
      obtain ⟨k2, t2, ys, e, rfl, _, _, _, _⟩ := ha
      simp only [Oracle.rhsWith, decide_eq_decide, decide_eq_true_eq, hvalEq]
    | PropV p env =>
      cases env
      rw [EV, eqv_iff] at ha
      obtain ⟨q, _, vars2, pairs, rfl, _, _⟩ := ha
      simp only [Oracle.rhsWith, decide_eq_decide, decide_eq_true_eq, hvalEq]

/-- Derives `ExtRespects O P` unconditionally from `O.Sound`, `O.Respects`, and `NoExt P`. -/
theorem extRespects_of_noExt {O : Oracle} (hO : O.Sound) (hR : O.Respects) {P : Program}
    (hNE : NoExt P) : ExtRespects O P where
  ext_equal a a' b b' ha hb _ :=
    ⟨hO.det_answer (noExt_ext_wf O hNE a' b'),
     noExt_ext_equal_ev_aux hO hR hNE (sizeOf a + sizeOf b) a a' b b' (Nat.le_refl _) ha hb⟩

/-- Derives `ExtRespects O P` from `O.Sound`, `O.TypingWF PW`, and well-foundedness preservation
on `EV`-related `.ext_equal` questions. -/
theorem extRespects_of_oracle {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program}
    (hWF : ∀ a a' b b', EV a a' → EV b b' →
      O.Det (.ext_equal P a b) (O.ext_equal P a b) → O.WF (.ext_equal P a' b')) :
    ExtRespects O P where
  ext_equal a a' b b' ha hb hdet :=
    ⟨hO.det_answer (hWF a a' b b' ha hb hdet),
     (qe_eq hTW.respecting (.ext_equal ha hb)).symm⟩

/-- Derives `ExtRespects O P` from `O.Sound`, `O.TypingWF PW`, and `QEquiv.SQ`-invariance of
`O.WF`. -/
theorem extRespects_of_sq {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} (hSQ : ∀ q q', SQ q q' → O.WF q → O.WF q') :
    ExtRespects O P :=
  extRespects_of_oracle hO hTW fun a a' b b' ha hb hdet =>
    hSQ _ _ (.inr (.step (.ext_equal ha hb))) ⟨_, hdet⟩

private theorem forall_true_env_raw {ps qs : List Param} {e1 e2 : Env}
    (h : EV (.PropV (.Forall ps (.BooleanLiteral true)) e1)
            (.PropV (.Forall qs (.BooleanLiteral true)) e2)) :
    EnvM (fun ta tb rho => pair_params ta tb rho ps qs) e1 e2 := by
  obtain ⟨tys, v1⟩ := e1
  obtain ⟨tys2, v2⟩ := e2
  obtain ⟨u', _, vars2, pairs, he, hm, hc⟩ := (eqv_iff _ _).1 h
  cases he
  rw [pair_forall, pair_true] at hm
  obtain ⟨xs, ys, hx, hy, rfl⟩ := join_some hm
  cases hy
  exact ⟨tys, tys2, _, _, [], rfl, rfl, xs, hx, Rel.of_captures (by simpa using hc)⟩

/-- Derives `TypesRespect O P` from `O.TypingWF PW` and well-foundedness preservation across
`EV`-related universal parameter binders. -/
theorem typesRespect_of_oracle {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    (hWF : ∀ (penv1 penv2 : Env) (ps qs : List Param) (vs : List Value),
      EV (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
         (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types P penv1 vs ps) → O.WF (.params_have_types P penv2 vs qs)) :
    TypesRespect O P := by
  intro penv1 penv2 ps qs vs h
  refine ⟨fun hw => hWF penv1 penv2 ps qs vs h hw, ?_⟩
  exact qe_eq hTW.respecting (.params_have_types (values_refl' vs) (forall_true_env_raw h))

/-- Derives `TypesRespect O P` from `O.TypingWF PW` and `QEquiv.SQ`-invariance of `O.WF`. -/
theorem typesRespect_of_sq {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    (hSQ : ∀ q q', SQ q q' → O.WF q → O.WF q') :
    TypesRespect O P :=
  typesRespect_of_oracle hTW fun _ _ _ _ vs h =>
    hSQ _ _ (.inr (.step (.params_have_types (values_refl' vs) (forall_true_env_raw h))))

end OracleBridges

section GraphRespectsBuilders

/-- The empty graph respects equivalent values. -/
theorem graphRespects_noGraph : GraphRespects noGraph := by
  intro f g h
  simp [noGraph] at h

/-- Any graph whose functions preserve `RL EV` respects equivalent values. -/
theorem graphRespects_of_equiv {Gr : Graph}
    (hGr : ∀ f g, Gr f = some g → ∀ vs ws, EVs vs ws →
      g vs = .OutOfFuel ∨ (g vs = .Stuck ∧ g ws = .Stuck) ∨
        ∃ v w, g vs = .Ok v ∧ g ws = .Ok w ∧ EV v w) :
    GraphRespects Gr := by
  intro f g hg vs ws hvs
  rcases hGr f g hg vs ws hvs with h | ⟨h1, h2⟩ | ⟨v, w, h1, h2, hvw⟩
  · exact .inl h
  · exact .inr (by simp [h1, h2, RR])
  · exact .inr (by simp [h1, h2, RR]; exact hvw)

/-- Any graph whose functions return equal results on `EVs`-equivalent inputs respects
equivalent values. -/
theorem graphRespects_of_eq {Gr : Graph}
    (hGr : ∀ f g, Gr f = some g → ∀ vs ws, EVs vs ws → g vs = g ws) :
    GraphRespects Gr := by
  intro f g hg vs ws hvs
  rw [hGr f g hg vs ws hvs]
  exact RL.refl_ev _

/-- Packages `GraphRespects Gr` with oracle laws into `FRespects Gr O P`. -/
theorem fRespects_of_graph {Gr : Graph} {O : Oracle} {P : Program}
    (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr)
    (hExt : ExtRespects O P) (hTy : TypesRespect O P) :
    FRespects Gr O P :=
  { sound := hO, oracle := hR, graph := hG, ext := hExt, types := hTy }

/-- Packages `GraphRespects Gr` with `NoExt P`, `O.TypingWF PW`, and `WF`-transfer on
`params_have_types` into `FRespects Gr O P`. -/
theorem fRespects_of_graph_noExt {Gr : Graph} {O : Oracle} {PW P : Program}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF PW) (hNE : NoExt P)
    (hG : GraphRespects Gr)
    (hWF : ∀ (penv1 penv2 : Env) (ps qs : List Param) (vs : List Value),
      EV (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
         (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types P penv1 vs ps) → O.WF (.params_have_types P penv2 vs qs)) :
    FRespects Gr O P :=
  fRespects_of_graph hO hR hG (extRespects_of_noExt hO hR hNE) (typesRespect_of_oracle hTW hWF)

/-- Packages `GraphRespects Gr` with `O.TypingWF PW` and `QEquiv.SQ`-invariance of `O.WF` into
`FRespects Gr O P`. -/
theorem fRespects_of_graph_sq {Gr : Graph} {O : Oracle} {PW P : Program}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF PW)
    (hSQ : ∀ q q', SQ q q' → O.WF q → O.WF q') (hG : GraphRespects Gr) :
    FRespects Gr O P :=
  fRespects_of_graph hO hR hG (extRespects_of_sq hO hTW hSQ) (typesRespect_of_sq hTW hSQ)

/-- `FRespects noGraph O P` from `ExtRespects` and `TypesRespect`. -/
theorem fRespects_noGraph {O : Oracle} {P : Program}
    (hO : O.Sound) (hR : O.Respects) (hExt : ExtRespects O P) (hTy : TypesRespect O P) :
    FRespects noGraph O P :=
  fRespects_of_graph hO hR graphRespects_noGraph hExt hTy

/-- `FRespects noGraph O P` from `NoExt P`, `O.TypingWF PW`, and parameter `WF` transfer. -/
theorem fRespects_noGraph_noExt {O : Oracle} {PW P : Program}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF PW) (hNE : NoExt P)
    (hWF : ∀ (penv1 penv2 : Env) (ps qs : List Param) (vs : List Value),
      EV (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
         (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
      O.WF (.params_have_types P penv1 vs ps) → O.WF (.params_have_types P penv2 vs qs)) :
    FRespects noGraph O P :=
  fRespects_of_graph_noExt hO hR hTW hNE graphRespects_noGraph hWF

/-- `FRespects noGraph O P` from `O.TypingWF PW` and `QEquiv.SQ`-invariance of `O.WF`. -/
theorem fRespects_noGraph_sq {O : Oracle} {PW P : Program}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF PW)
    (hSQ : ∀ q q', SQ q q' → O.WF q → O.WF q') :
    FRespects noGraph O P :=
  fRespects_of_graph_sq hO hR hTW hSQ graphRespects_noGraph

end GraphRespectsBuilders

section LoweringEVStability

private theorem scalar_of_isPrim {v : Value} (h : IsPrim v = true) : scalar v = true := by
  cases v <;> simp [IsPrim] at h <;> rfl

private theorem scalar_of_pk {p : PK} {v : Value} (h : p.ofV v) : scalar v = true := by
  cases p with
  | int => obtain ⟨i, hi⟩ := h; rw [hi]; rfl
  | bool => obtain ⟨b, hb⟩ := h; rw [hb]; rfl
  | real => obtain ⟨n, d, hr⟩ := h; rw [hr]; rfl
  | bv _ _ => obtain ⟨x, hx⟩ := h; rw [hx]; rfl

mutual
/-- `noFnLK k` holds when the lowered kind `k` involves no function lowering `.fn _ _`. -/
def noFnLK : LK → Bool
  | .fn _ _ => false
  | .tuple ks => noFnLKs ks
  | _ => true

/-- `noFnLK` of each kind in `ks`. -/
def noFnLKs : List LK → Bool
  | [] => true
  | k :: ks => noFnLK k && noFnLKs ks
end

theorem noFnLK_of_plain : ∀ {k : LK}, k.plain = true → noFnLK k = true
  | .int, _ | .prim, _ | .any, _ | .data _, _ | .code _, _ | .bool, _
  | .bv _ _, _ | .real, _ | .str, _ => rfl

mutual
theorem noFnLK_of_FK : ∀ {k : LK}, FK k = true → noFnLK k = true
  | .int, _ | .prim, _ | .bool, _ | .bv _ _, _ | .real, _ | .char, _ | .unit, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ | .wrap _, _ | .code _, _ | .data _, _
  | .set _, _ | .map _ _, _ => by simp [noFnLK]
  | .tuple ks, h => by simpa [FK, noFnLK] using noFnLKs_of_FKs h
  | .any, h | .mset _, h | .mmap _ _, h | .fn _ _, h | .str, h => by simp [FK] at h

theorem noFnLKs_of_FKs : ∀ {ks : List LK}, FKs ks = true → noFnLKs ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [FKs, Bool.and_eq_true] at h
    simp only [noFnLKs, Bool.and_eq_true]
    exact ⟨noFnLK_of_FK h.1, noFnLKs_of_FKs h.2⟩
end

theorem noFnLKs_of_plain : ∀ {ks : List LK}, ks.all LK.plain = true → noFnLKs ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [noFnLKs, Bool.and_eq_true]
    exact ⟨noFnLK_of_plain h.1, noFnLKs_of_plain h.2⟩

private theorem evs_prims_eq : ∀ {xs ys : List Value}, (∀ x ∈ xs, IsPrim x = true) →
    EVs xs ys → ys = xs
  | [], _, _, h => evs_nil_inv h
  | x :: xs, _, hp, h => by
    obtain ⟨y, ys', rfl, h1, h2⟩ := evs_cons_inv h
    rw [ev_scalar_eq' (scalar_of_isPrim (hp x (by simp))) h1,
      evs_prims_eq (fun z hz => hp z (by simp [hz])) h2]

mutual
/-- `VR` is stable under `EV` on the lowered value. -/
theorem vr_ev {K : Id → Option Id} {C : Codes} :
    ∀ {v v' w' : Value}, VR K C v v' → EV v' w' → VR K C v w'
  | v, _, w', .prim hp, hev => by
    obtain rfl := ev_scalar_eq' (scalar_of_isPrim hp) hev
    exact .prim hp
  | _, _, w', .adt hK hvs, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨ws', rfl, hevs⟩ := hev
    exact .adt hK (vrs_ev hvs hevs)
  | _, _, w', .tuple hvs, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨ws', rfl, hevs⟩ := hev
    exact .tuple (vrs_ev hvs hevs)
  | _, _, w', .code (j := j) hC hB, hev => by
    obtain rfl := ev_scalar_eq' (v := .IntV j) rfl hev
    exact .code hC hB
  | _, _, w', .prop p p' env env', hev => by
    cases env'
    rw [EV, eqv_iff] at hev
    obtain ⟨p'', _, vars2, _, rfl, _, _⟩ := hev
    exact .prop p p'' env (.Env _ vars2)
  | _, _, w', .set he hp, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨u, ws', rfl, hb, hevs⟩ := hev
    obtain rfl := evs_prims_eq hp hevs
    exact .set (he.trans hb) hp
  | _, _, w', .map hA hB hp hd, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨k2, t2, ys, e, rfl, hk, ht, hem, hde⟩ := hev
    obtain rfl := Inox.Lowered.entries_same_prims hp (Inox.Lowered.em_forall₂ hem)
    obtain rfl := ev_scalar_eq' (scalar_of_isPrim hd) hde
    exact .map (hA.trans hk) (hB.trans ht) hp hd

/-- `VRs` is stable under `EVs` on the lowered values. -/
theorem vrs_ev {K : Id → Option Id} {C : Codes} :
    ∀ {vs vs' ws' : List Value}, VRs K C vs vs' → EVs vs' ws' → VRs K C vs ws'
  | [], [], [], .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons hv hvs, hev => by
    simp only [EVs, equiv_values, Bool.and_eq_true] at hev
    exact .cons (vr_ev hv hev.1) (vrs_ev hvs hev.2)
  | [], [], _ :: _, _, hev | _ :: _, _ :: _, [], _, hev => by
    simp [EVs] at hev
end

private theorem evs_mem_fwd {xs' ys' : List Value} (hev : EVs xs' ys') :
    ∀ x' ∈ xs', ∃ y' ∈ ys', EV x' y' := by
  induction xs' generalizing ys' with
  | nil =>
    cases ys' with
    | nil => intro _ h; cases h
    | cons _ _ => simp [EVs] at hev
  | cons x xs' ih =>
    cases ys' with
    | nil => simp [EVs] at hev
    | cons y ys' =>
      simp only [EVs, equiv_values, Bool.and_eq_true] at hev
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, .head _, hev.1⟩
      · obtain ⟨y', hy', hzy⟩ := ih hev.2 z hz
        exact ⟨y', .tail _ hy', hzy⟩

private theorem evs_mem_bwd {xs' ys' : List Value} (hev : EVs xs' ys') :
    ∀ y' ∈ ys', ∃ x' ∈ xs', EV x' y' := by
  induction xs' generalizing ys' with
  | nil =>
    cases ys' with
    | nil => intro _ h; cases h
    | cons _ _ => simp [EVs] at hev
  | cons x xs' ih =>
    cases ys' with
    | nil => simp [EVs] at hev
    | cons y ys' =>
      simp only [EVs, equiv_values, Bool.and_eq_true] at hev
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, .head _, hev.1⟩
      · obtain ⟨x', hx', hxz⟩ := ih hev.2 z hz
        exact ⟨x', .tail _ hx', hxz⟩

/-- `VE` is stable under `EV` on the lowered value without any `EK` case splits by callers. -/
theorem ve_ev {K : Id → Option Id} {C : Codes} :
    ∀ {e : EK} {v v' w' : Value}, VE K C e v v' → EV v' w' → VE K C e v w'
  | .prim p, v, v', w', hve, hev => by
    rcases hve with ⟨hp, rfl⟩
    obtain rfl := ev_scalar_eq' (scalar_of_pk hp) hev
    exact ⟨hp, rfl⟩
  | .wrap c, _, _, w', ⟨i, tps, rfl, rfl⟩, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨ws', rfl, hevs⟩ := hev
    cases ws' with
    | nil => simp at hevs
    | cons u rest =>
      cases rest with
      | cons _ _ => simp at hevs
      | nil =>
        simp only [equiv_values, Bool.and_true] at hevs
        obtain rfl := ev_scalar_eq' (v := .IntV i) rfl hevs
        exact ⟨i, tps, rfl, rfl⟩
  | .data _, _, _, _, hvr, hev => vr_ev hvr hev
  | .set e, v, v', w', hve, hev => by
    cases v with
    | SetV _ xs =>
      cases v' with
      | SetV _ xs' =>
        rw [EV, eqv_iff] at hev
        obtain ⟨_, ys', rfl, _, hevs⟩ := hev
        refine ⟨fun x hx => ?_, fun y' hy' => ?_⟩
        · obtain ⟨x', hx', hve'⟩ := hve.1 x hx
          obtain ⟨y', hy', hev'⟩ := evs_mem_fwd hevs x' hx'
          exact ⟨y', hy', ve_ev hve' hev'⟩
        · obtain ⟨x', hx', hev'⟩ := evs_mem_bwd hevs y' hy'
          obtain ⟨x, hx, hve'⟩ := hve.2 x' hx'
          exact ⟨x, hx, ve_ev hve' hev'⟩
      | _ => simp [VE] at hve
    | _ => simp [VE] at hve

private theorem ves_ev {K : Id → Option Id} {C : Codes} {e : EK} :
    ∀ {xs xs' ys' : List Value}, VEs K C e xs xs' → EVs xs' ys' → VEs K C e xs ys'
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩, hev => by
    simp only [EVs, equiv_values, Bool.and_eq_true] at hev
    exact ⟨ve_ev h1 hev.1, ves_ev h2 hev.2⟩
  | [], [], _ :: _, _, hev | _ :: _, _ :: _, [], _, hev => by
    simp [EVs] at hev
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by
    simp [VEs, Pw] at h

private theorem ventries_ev {K : Id → Option Id} {C : Codes} {k w : EK} :
    ∀ {xs xs' ys' : List MapEntry}, VEntries K C k w xs xs' → EM xs' ys' →
      VEntries K C k w xs ys'
  | [], [], [], _, _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h1, h2, h3⟩, hem => by
    simp only [EM, equiv_map, Bool.and_eq_true] at hem
    exact ⟨ve_ev h1 hem.1.1, ve_ev h2 hem.1.2, ventries_ev h3 hem.2⟩
  | [], [], _ :: _, _, hem | _ :: _, _ :: _, [], _, hem => by
    simp [EM] at hem
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by
    simp [VEntries, PwE] at h

private theorem ms_ev {K : Id → Option Id} {C : Codes} {e : EK} {xs xs' ys' : List Value}
    (hms : MS K C e xs xs') (hev : EVs xs' ys') : MS K C e xs ys' := by
  refine ⟨fun x hx => ?_, fun y' hy' => ?_⟩
  · obtain ⟨x', hx', hve⟩ := hms.1 x hx
    obtain ⟨y', hy', hev'⟩ := evs_mem_fwd hev x' hx'
    exact ⟨y', hy', ve_ev hve hev'⟩
  · obtain ⟨x', hx', hev'⟩ := evs_mem_bwd hev y' hy'
    obtain ⟨x, hx, hve⟩ := hms.2 x' hx'
    exact ⟨x, hx, ve_ev hve hev'⟩

mutual
/-- `VK` is stable under `EV` on the lowered value whenever `noFnLK k = true`. -/
theorem vk_ev {K : Id → Option Id} {C : Codes} :
    ∀ {k : LK} {v v' w' : Value}, noFnLK k = true → VK K C k v v' → EV v' w' → VK K C k v w'
  | .int, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .prim, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .any, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .data _, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .code _, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .bool, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .bv _ _, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .real, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .str, _, _, _, _, hvk, hev => vr_ev hvk hev
  | .wrap c, _, _, w', _, ⟨i, tps, rfl, rfl⟩, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨ws', rfl, hevs⟩ := hev
    cases ws' with
    | nil => simp at hevs
    | cons u rest =>
      cases rest with
      | cons _ _ => simp at hevs
      | nil =>
        simp only [equiv_values, Bool.and_true] at hevs
        obtain rfl := ev_scalar_eq' (v := .IntV i) rfl hevs
        exact ⟨i, tps, rfl, rfl⟩
  | .tuple ks, .TupleV vs, .TupleV vs', w', hk, hvk, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨ws', rfl, hevs⟩ := hev
    exact vks_ev hk hvk hevs
  | .tuple _, .IntV _, _, _, _, h, _ | .tuple _, .BoolV _, _, _, _, h, _
  | .tuple _, .UnitV, _, _, _, h, _ | .tuple _, .CharV _, _, _, _, h, _
  | .tuple _, .RealV _ _, _, _, _, h, _ | .tuple _, .StringV _, _, _, _, h, _
  | .tuple _, .BVV _ _ _, _, _, _, h, _ | .tuple _, .FPV _ _ _, _, _, _, h, _
  | .tuple _, .RoundingModeV _, _, _, _, h, _ | .tuple _, .ClosureV _ _ _, _, _, _, h, _
  | .tuple _, .SetV _ _, _, _, _, h, _ | .tuple _, .BagV _ _, _, _, _, h, _
  | .tuple _, .MapV _ _ _ _, _, _, _, h, _ | .tuple _, .ADTV _ _ _, _, _, _, h, _
  | .tuple _, .PropV _ _, _, _, _, h, _
  | .tuple _, .TupleV _, .IntV _, _, _, h, _ | .tuple _, .TupleV _, .BoolV _, _, _, h, _
  | .tuple _, .TupleV _, .UnitV, _, _, h, _ | .tuple _, .TupleV _, .CharV _, _, _, h, _
  | .tuple _, .TupleV _, .RealV _ _, _, _, h, _ | .tuple _, .TupleV _, .StringV _, _, _, h, _
  | .tuple _, .TupleV _, .BVV _ _ _, _, _, h, _ | .tuple _, .TupleV _, .FPV _ _ _, _, _, h, _
  | .tuple _, .TupleV _, .RoundingModeV _, _, _, h, _ | .tuple _, .TupleV _, .ClosureV _ _ _, _, _, h, _
  | .tuple _, .TupleV _, .SetV _ _, _, _, h, _ | .tuple _, .TupleV _, .BagV _ _, _, _, h, _
  | .tuple _, .TupleV _, .MapV _ _ _ _, _, _, h, _ | .tuple _, .TupleV _, .ADTV _ _ _, _, _, h, _
  | .tuple _, .TupleV _, .PropV _ _, _, _, h, _ => by simp [VK] at h
  | .set e, .SetV _ xs, .SetV _ xs', w', _, hvk, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨_, ys', rfl, _, hevs⟩ := hev
    exact ves_ev hvk hevs
  | .set _, .IntV _, _, _, _, h, _ | .set _, .BoolV _, _, _, _, h, _
  | .set _, .UnitV, _, _, _, h, _ | .set _, .CharV _, _, _, _, h, _
  | .set _, .RealV _ _, _, _, _, h, _ | .set _, .StringV _, _, _, _, h, _
  | .set _, .BVV _ _ _, _, _, _, h, _ | .set _, .FPV _ _ _, _, _, _, h, _
  | .set _, .RoundingModeV _, _, _, _, h, _ | .set _, .ClosureV _ _ _, _, _, _, h, _
  | .set _, .TupleV _, _, _, _, h, _ | .set _, .BagV _ _, _, _, _, h, _
  | .set _, .MapV _ _ _ _, _, _, _, h, _ | .set _, .ADTV _ _ _, _, _, _, h, _
  | .set _, .PropV _ _, _, _, _, h, _
  | .set _, .SetV _ _, .IntV _, _, _, h, _ | .set _, .SetV _ _, .BoolV _, _, _, h, _
  | .set _, .SetV _ _, .UnitV, _, _, h, _ | .set _, .SetV _ _, .CharV _, _, _, h, _
  | .set _, .SetV _ _, .RealV _ _, _, _, h, _ | .set _, .SetV _ _, .StringV _, _, _, h, _
  | .set _, .SetV _ _, .BVV _ _ _, _, _, h, _ | .set _, .SetV _ _, .FPV _ _ _, _, _, h, _
  | .set _, .SetV _ _, .RoundingModeV _, _, _, h, _ | .set _, .SetV _ _, .ClosureV _ _ _, _, _, h, _
  | .set _, .SetV _ _, .TupleV _, _, _, h, _ | .set _, .SetV _ _, .BagV _ _, _, _, h, _
  | .set _, .SetV _ _, .MapV _ _ _ _, _, _, h, _ | .set _, .SetV _ _, .ADTV _ _ _, _, _, h, _
  | .set _, .SetV _ _, .PropV _ _, _, _, h, _ => by simp [VK] at h
  | .map k w, .MapV _ _ xs d, .MapV _ _ xs' d', w', _, ⟨hve, hvd⟩, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨_, _, ys', e', rfl, _, _, hem, hed⟩ := hev
    exact ⟨ventries_ev hve hem, ve_ev hvd hed⟩
  | .map _ _, .IntV _, _, _, _, h, _ | .map _ _, .BoolV _, _, _, _, h, _
  | .map _ _, .UnitV, _, _, _, h, _ | .map _ _, .CharV _, _, _, _, h, _
  | .map _ _, .RealV _ _, _, _, _, h, _ | .map _ _, .StringV _, _, _, _, h, _
  | .map _ _, .BVV _ _ _, _, _, _, h, _ | .map _ _, .FPV _ _ _, _, _, _, h, _
  | .map _ _, .RoundingModeV _, _, _, _, h, _ | .map _ _, .ClosureV _ _ _, _, _, _, h, _
  | .map _ _, .TupleV _, _, _, _, h, _ | .map _ _, .SetV _ _, _, _, _, h, _
  | .map _ _, .BagV _ _, _, _, _, h, _ | .map _ _, .ADTV _ _ _, _, _, _, h, _
  | .map _ _, .PropV _ _, _, _, _, h, _
  | .map _ _, .MapV _ _ _ _, .IntV _, _, _, h, _ | .map _ _, .MapV _ _ _ _, .BoolV _, _, _, h, _
  | .map _ _, .MapV _ _ _ _, .UnitV, _, _, h, _ | .map _ _, .MapV _ _ _ _, .CharV _, _, _, h, _
  | .map _ _, .MapV _ _ _ _, .RealV _ _, _, _, h, _ | .map _ _, .MapV _ _ _ _, .StringV _, _, _, h, _
  | .map _ _, .MapV _ _ _ _, .BVV _ _ _, _, _, h, _ | .map _ _, .MapV _ _ _ _, .FPV _ _ _, _, _, h, _
  | .map _ _, .MapV _ _ _ _, .RoundingModeV _, _, _, h, _ | .map _ _, .MapV _ _ _ _, .ClosureV _ _ _, _, _, h, _
  | .map _ _, .MapV _ _ _ _, .TupleV _, _, _, h, _ | .map _ _, .MapV _ _ _ _, .SetV _ _, _, _, h, _
  | .map _ _, .MapV _ _ _ _, .BagV _ _, _, _, h, _ | .map _ _, .MapV _ _ _ _, .ADTV _ _ _, _, _, h, _
  | .map _ _, .MapV _ _ _ _, .PropV _ _, _, _, h, _ => by simp [VK] at h
  | .mset e, .SetV _ xs, .SetV _ xs', w', _, hvk, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨_, ys', rfl, _, hevs⟩ := hev
    exact ms_ev hvk hevs
  | .mset _, .IntV _, _, _, _, h, _ | .mset _, .BoolV _, _, _, _, h, _
  | .mset _, .UnitV, _, _, _, h, _ | .mset _, .CharV _, _, _, _, h, _
  | .mset _, .RealV _ _, _, _, _, h, _ | .mset _, .StringV _, _, _, _, h, _
  | .mset _, .BVV _ _ _, _, _, _, h, _ | .mset _, .FPV _ _ _, _, _, _, h, _
  | .mset _, .RoundingModeV _, _, _, _, h, _ | .mset _, .ClosureV _ _ _, _, _, _, h, _
  | .mset _, .TupleV _, _, _, _, h, _ | .mset _, .BagV _ _, _, _, _, h, _
  | .mset _, .MapV _ _ _ _, _, _, _, h, _ | .mset _, .ADTV _ _ _, _, _, _, h, _
  | .mset _, .PropV _ _, _, _, _, h, _
  | .mset _, .SetV _ _, .IntV _, _, _, h, _ | .mset _, .SetV _ _, .BoolV _, _, _, h, _
  | .mset _, .SetV _ _, .UnitV, _, _, h, _ | .mset _, .SetV _ _, .CharV _, _, _, h, _
  | .mset _, .SetV _ _, .RealV _ _, _, _, h, _ | .mset _, .SetV _ _, .StringV _, _, _, h, _
  | .mset _, .SetV _ _, .BVV _ _ _, _, _, h, _ | .mset _, .SetV _ _, .FPV _ _ _, _, _, h, _
  | .mset _, .SetV _ _, .RoundingModeV _, _, _, h, _ | .mset _, .SetV _ _, .ClosureV _ _ _, _, _, h, _
  | .mset _, .SetV _ _, .TupleV _, _, _, h, _ | .mset _, .SetV _ _, .BagV _ _, _, _, h, _
  | .mset _, .SetV _ _, .MapV _ _ _ _, _, _, h, _ | .mset _, .SetV _ _, .ADTV _ _ _, _, _, h, _
  | .mset _, .SetV _ _, .PropV _ _, _, _, h, _ => by simp [VK] at h
  | .mmap _ _, v, v', w', _, h, hev => by
    cases v <;> cases v' <;> simp only [VK] at h
    obtain ⟨hvd, ys, hsub, hp, hve, -⟩ := h
    rw [EV, eqv_iff] at hev
    obtain ⟨_, _, ys', e', rfl, _, _, hem, hed⟩ := hev
    simp only [VK]
    exact ⟨ve_ev hvd hed, ys, hsub, hp, ventries_ev hve hem, .inl rfl⟩
  | .char, _, _, w', _, ⟨c, rfl, rfl⟩, hev => by
    obtain rfl := ev_scalar_eq' (v := .BVV false 16 c) rfl hev
    exact ⟨c, rfl, rfl⟩
  | .unit, _, _, w', _, ⟨rfl, rfl⟩, hev => by
    rw [EV, eqv_iff] at hev
    obtain ⟨ys, rfl, hevs⟩ := hev
    obtain rfl := evs_nil_inv hevs
    exact ⟨rfl, rfl⟩
  | .sbv w, _, _, w', _, ⟨x, rfl, rfl⟩, hev => by
    obtain rfl := ev_scalar_eq' (v := .BVV false w x) rfl hev
    exact ⟨x, rfl, rfl⟩
  | .fp e s, _, _, w', _, ⟨x, rfl, rfl⟩, hev => by
    obtain rfl := ev_scalar_eq' (v := .BVV false (e + s) x) rfl hev
    exact ⟨x, rfl, rfl⟩
  | .rm, _, _, w', _, ⟨m, rfl, rfl⟩, hev => by
    obtain rfl := ev_scalar_eq' (v := .BVV false 3 (rmCode m)) rfl hev
    exact ⟨m, rfl, rfl⟩
  | .fn _ _, _, _, _, hk, _, _ => by simp [noFnLK] at hk

/-- `VKs` is stable under `EVs` on the lowered values whenever `noFnLKs ks = true`. -/
theorem vks_ev {K : Id → Option Id} {C : Codes} :
    ∀ {ks : List LK} {vs vs' ws' : List Value}, noFnLKs ks = true →
      VKs K C ks vs vs' → EVs vs' ws' → VKs K C ks vs ws'
  | [], [], [], [], _, _, _ => trivial
  | k :: ks, v :: vs, v' :: vs', w' :: ws', hks, ⟨hv, hvs⟩, hev => by
    simp only [noFnLKs, Bool.and_eq_true] at hks
    simp only [EVs, equiv_values, Bool.and_eq_true] at hev
    exact ⟨vk_ev hks.1 hv hev.1, vks_ev hks.2 hvs hev.2⟩
  | [], [], [], _ :: _, _, _, hev | _ :: _, _ :: _, _ :: _, [], _, _, hev => by
    simp [EVs] at hev
  | [], _ :: _, _, _, _, h, _ | [], _, _ :: _, _, _, h, _
  | _ :: _, [], _, _, _, h, _ | _ :: _, _, [], _, _, h, _ => by
    simp [VKs] at h
end

end LoweringEVStability

section DispAndLamBridges

/-- `DispRes` is invariant under `EVs`-equivalent lowered arguments whenever `VKs` is stable under
`EVs`. -/
theorem dispRes_iff_of_vks {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {Dm : Id → List Value → Prop} {g : Id} {ks : List LK} {k : LK}
    {j : Int} (hStab : ∀ vs vs' ws', EVs vs' ws' → VKs S.ctors C ks vs vs' → VKs S.ctors C ks vs ws')
    {vs' ws' : List Value} (hevs : EVs vs' ws') :
    ∀ r', DispRes O Ps S C Cd Dm g ks k j vs' r' ↔ DispRes O Ps S C Cd Dm g ks k j ws' r' := by
  intro r'
  constructor
  · rintro ⟨B, w, vs, fuel, r, hj, hB, hw, hvs, hd, hvk, hr, hrr⟩
    exact ⟨B, w, vs, fuel, r, hj, hB, hw, hvs, hd, hStab vs vs' ws' hevs hvk, hr, hrr⟩
  · rintro ⟨B, w, vs, fuel, r, hj, hB, hw, hvs, hd, hvk, hr, hrr⟩
    exact ⟨B, w, vs, fuel, r, hj, hB, hw, hvs, hd,
      hStab vs ws' vs' (values_symm' hevs) hvk, hr, hrr⟩

/-- `dispG` gives equal results on `EVs`-equivalent argument lists whenever `VKs S.ctors C ks`
is `EVs`-stable. -/
theorem dispG_eq_of_vks {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {Dm : Id → List Value → Prop} {g : Id} {ks : List LK} {k : LK}
    (hStab : ∀ vs vs' ws', EVs vs' ws' → VKs S.ctors C ks vs vs' → VKs S.ctors C ks vs ws')
    {args1 args2 : List Value} (hevs : EVs args1 args2) :
    dispG O Ps S C Cd Dm g ks k args1 = dispG O Ps S C Cd Dm g ks k args2 := by
  cases args1 with
  | nil =>
    obtain rfl := evs_nil_inv hevs
    rfl
  | cons a1 vs' =>
    obtain ⟨a2, ws', rfl, ha, hvs'⟩ := evs_cons_inv hevs
    cases a1 with
    | IntV j =>
      obtain rfl := ev_scalar_eq' (v := .IntV j) rfl ha
      classical
      have hpred : (fun r' => DispRes O Ps S C Cd Dm g ks k j vs' r') =
          (fun r' => DispRes O Ps S C Cd Dm g ks k j ws' r') :=
        funext fun r' => propext (dispRes_iff_of_vks hStab hvs' r')
      have hchoose : ∀ {P Q : Value → Prop}
          [dP : Decidable (∃ r', P r')] [dQ : Decidable (∃ r', Q r')], P = Q →
          (if h : ∃ r', P r' then Result.Ok h.choose else Result.Stuck) =
            (if h : ∃ r', Q r' then Result.Ok h.choose else Result.Stuck) := by
        intro P Q dP dQ hpq
        subst hpq
        cases dP with
        | isFalse hp =>
          cases dQ with
          | isFalse _ => rfl
          | isTrue hq => exact absurd hq hp
        | isTrue hp =>
          cases dQ with
          | isFalse hq => exact absurd hp hq
          | isTrue _ => rfl
      simpa [dispG] using hchoose hpred
    | _ =>
      have hni : ∀ j, a2 ≠ .IntV j := by
        rintro j rfl
        have h := ev_scalar_eq' (v := .IntV j) rfl (eqv_symm ha)
        cases h
      cases a2 <;> simp_all [dispG]

/-- `dispG` respects `EVs` under `AppTyped`, `AppCongr`, and `VKs` equivalence stability. -/
theorem dispG_respects_of_vks {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {Dm : Id → List Value → Prop} {g : Id} {ks : List LK} {k : LK}
    (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm)
    (hStab : ∀ vs vs' ws', EVs vs' ws' → VKs S.ctors C ks vs vs' → VKs S.ctors C ks vs ws')
    {args1 args2 : List Value} (hevs : EVs args1 args2) :
    RL EV (dispG O Ps S C Cd Dm g ks k args1) (dispG O Ps S C Cd Dm g ks k args2) := by
  rw [dispG_eq_of_vks hStab hevs]
  exact RL.refl_ev _

/-- `dispG` respects `EVs` under `AppTyped`, `AppCongr`, and `noFnLKs ks = true`. -/
theorem dispG_respects {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {Dm : Id → List Value → Prop} {g : Id} {ks : List LK} {k : LK}
    (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm) (hk : noFnLKs ks = true)
    {args1 args2 : List Value} (hevs : EVs args1 args2) :
    RL EV (dispG O Ps S C Cd Dm g ks k args1) (dispG O Ps S C Cd Dm g ks k args2) :=
  dispG_respects_of_vks hT hQ (fun _ _ _ hevs' hvk => vks_ev hk hvk hevs') hevs

/-- The canonical graph mapping each dispatcher of `S.apps` to its `dispG` function. -/
noncomputable def dispGraph (O : Oracle) (Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (Dm : Id → List Value → Prop) : Graph :=
  fun g => (S.apps g).map fun (ks, k) => dispG O Ps S C Cd Dm g ks k

theorem dispGraph_disp (O : Oracle) (Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (Dm : Id → List Value → Prop) :
    DispGraph (dispGraph O Ps S C Cd Dm) O Ps S C Cd Dm := by
  intro g ks k hg
  simp [dispGraph, hg]

/-- `GraphRespects` for `dispGraph` under `AppTyped`, `AppCongr`, and `noFnLKs`. -/
theorem graphRespects_dispGraph {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {Dm : Id → List Value → Prop}
    (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm)
    (hNoFn : ∀ g ks k, S.apps g = some (ks, k) → noFnLKs ks = true) :
    GraphRespects (dispGraph O Ps S C Cd Dm) := by
  intro f fn hf vs ws hevs
  simp only [dispGraph, Option.map_eq_some_iff] at hf
  obtain ⟨⟨ks, k⟩, hg, rfl⟩ := hf
  exact dispG_respects hT hQ (hNoFn f ks k hg) hevs

/-- `GraphRespects` for any dispatcher graph `G` satisfying `DispGraph` with no extra entries. -/
theorem graphRespects_dispG {G : Graph} {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {Dm : Id → List Value → Prop}
    (hG : DispGraph G O Ps S C Cd Dm)
    (hOnly : ∀ g fn, G g = some fn → ∃ ks k, S.apps g = some (ks, k))
    (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm)
    (hNoFn : ∀ g ks k, S.apps g = some (ks, k) → noFnLKs ks = true) :
    GraphRespects G := by
  intro f fn hf vs ws hevs
  obtain ⟨ks, k, hg⟩ := hOnly f fn hf
  have hgd := hG f ks k hg
  rw [hf] at hgd
  cases hgd
  exact dispG_respects hT hQ (hNoFn f ks k hg) hevs

/-- Variant of `graphRespects_dispG` requiring `FKs ks = true` (which implies `noFnLKs ks = true`). -/
theorem graphRespects_dispG_of_FK {G : Graph} {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {Dm : Id → List Value → Prop}
    (hG : DispGraph G O Ps S C Cd Dm)
    (hOnly : ∀ g fn, G g = some fn → ∃ ks k, S.apps g = some (ks, k))
    (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm)
    (hFK : ∀ g ks k, S.apps g = some (ks, k) → FKs ks = true) :
    GraphRespects G :=
  graphRespects_dispG hG hOnly hT hQ fun g ks k hg => noFnLKs_of_FKs (hFK g ks k hg)

/-- `lamG` returns equal codes on `EVs`-equivalent capture lists when `C` is code-disjoint and `E`
is `EVs`-compatible with `C`-membership. -/
theorem lamG_ev_eq {C : Codes} {E : List Value → Value → Prop}
    (hQ : LamCongr C E) (hK : LamClass C E)
    (hDisj : ∀ j1 j2 B1 B2 w, C j1 = some B1 → C j2 = some B2 → B1 w → B2 w → j1 = j2)
    (hEv : ∀ vs ws w, EVs vs ws → E vs w → ∃ w', E ws w' ∧ ∀ j B, C j = some B → B w → B w')
    {vs ws : List Value} (hevs : EVs vs ws) :
    lamG C E vs = lamG C E ws := by
  have hiff : (∃ j B w, E vs w ∧ C j = some B ∧ B w) ↔
      (∃ j B w, E ws w ∧ C j = some B ∧ B w) := by
    constructor <;> rintro ⟨j, B, w, hE, hC, hB⟩
    · obtain ⟨w', hEw', hBw'⟩ := hEv vs ws w hevs hE
      exact ⟨j, B, w', hEw', hC, hBw' j B hC hB⟩
    · obtain ⟨w', hEw', hBw'⟩ := hEv ws vs w (values_symm' hevs) hE
      exact ⟨j, B, w', hEw', hC, hBw' j B hC hB⟩
  by_cases h1 : ∃ j B w, E vs w ∧ C j = some B ∧ B w
  · have h2 : ∃ j B w, E ws w ∧ C j = some B ∧ B w := hiff.mp h1
    simp only [lamG, h1, h2, dite_true]
    obtain ⟨B1, w1, hE1, hC1, hB1⟩ := h1.choose_spec
    obtain ⟨B2, w2, hE2, hC2, hB2⟩ := h2.choose_spec
    obtain ⟨w1', hEw1', hBw1'⟩ := hEv vs ws w1 hevs hE1
    have hB1' : B1 w1' := hBw1' _ B1 hC1 hB1
    have hB2' : B2 w1' := hQ ws w1' w2 h2.choose B2 hEw1' hE2 hC2 hB2
    rw [hDisj h1.choose h2.choose B1 B2 w1' hC1 hC2 hB1' hB2']
  · have h2 : ¬ ∃ j B w, E ws w ∧ C j = some B ∧ B w := fun h => h1 (hiff.mpr h)
    simp [lamG, h1, h2]

/-- Single-function `GraphRespects` form for `lamG`. -/
theorem graphRespects_lamG_fn {C : Codes} {E : List Value → Value → Prop}
    (hQ : LamCongr C E) (hK : LamClass C E)
    (hDisj : ∀ j1 j2 B1 B2 w, C j1 = some B1 → C j2 = some B2 → B1 w → B2 w → j1 = j2)
    (hEv : ∀ vs ws w, EVs vs ws → E vs w → ∃ w', E ws w' ∧ ∀ j B, C j = some B → B w → B w')
    {vs ws : List Value} (hevs : EVs vs ws) :
    RL EV (lamG C E vs) (lamG C E ws) := by
  rw [lamG_ev_eq hQ hK hDisj hEv hevs]
  exact RL.refl_ev _

/-- `GraphRespects` for a graph whose entries are `lamG` lambdas satisfying `LamCongr`, `LamClass`,
code-disjointness, and `EVs`-compatibility. -/
theorem graphRespects_lamG {G : Graph} {C : Codes}
    (hDisj : ∀ j1 j2 B1 B2 w, C j1 = some B1 → C j2 = some B2 → B1 w → B2 w → j1 = j2)
    (hL : ∀ f g, G f = some g → ∃ E, g = lamG C E ∧ LamCongr C E ∧ LamClass C E ∧
      ∀ vs ws w, EVs vs ws → E vs w → ∃ w', E ws w' ∧ ∀ j B, C j = some B → B w → B w') :
    GraphRespects G := by
  intro f g hg vs ws hevs
  obtain ⟨E, rfl, hQ, hK, hEv⟩ := hL f g hg
  exact graphRespects_lamG_fn hQ hK hDisj hEv hevs

/-- `classCodes` is code-disjoint and maps equivalent values to the same classes. -/
theorem classCodes_disj :
    ∀ j1 j2 B1 B2 w, classCodes j1 = some B1 → classCodes j2 = some B2 →
      B1 w → B2 w → j1 = j2 := by
  intro j1 j2 B1 B2 w h1 h2 hw1 hw2
  simp only [classCodes] at h1 h2
  split at h1 <;> cases h1
  split at h2 <;> cases h2
  exact hw1.symm.trans hw2

/-- Specialization of `lamG_ev_eq` to `C = classCodes`: `Same`-preserving `EVs`-compatibility
suffices. -/
theorem lamG_ev_eq_classCodes {E : List Value → Value → Prop}
    (hQ : LamCongr classCodes E) (hK : LamClass classCodes E)
    (hEv : ∀ vs ws w, EVs vs ws → E vs w → ∃ w', E ws w' ∧ Same w w')
    {vs ws : List Value} (hevs : EVs vs ws) :
    lamG classCodes E vs = lamG classCodes E ws := by
  refine lamG_ev_eq hQ hK classCodes_disj ?_ hevs
  intro vs' ws' w hev hE
  obtain ⟨w', hEw', hSame⟩ := hEv vs' ws' w hev hE
  refine ⟨w', hEw', fun j B hC hB => ?_⟩
  simp only [classCodes] at hC
  split at hC <;> cases hC
  exact ((classCode_eq_iff.mpr hSame).symm.trans hB)

/-- Specialization of `graphRespects_lamG` to `C = classCodes`. -/
theorem graphRespects_lamG_classCodes {G : Graph}
    (hL : ∀ f g, G f = some g → ∃ E, g = lamG classCodes E ∧ LamCongr classCodes E ∧
      LamClass classCodes E ∧ ∀ vs ws w, EVs vs ws → E vs w → ∃ w', E ws w' ∧ Same w w') :
    GraphRespects G :=
  graphRespects_lamG classCodes_disj fun f g hg => by
    obtain ⟨E, rfl, hQ, hK, hEv⟩ := hL f g hg
    refine ⟨E, rfl, hQ, hK, fun vs ws w hev hE => ?_⟩
    obtain ⟨w', hEw', hSame⟩ := hEv vs ws w hev hE
    refine ⟨w', hEw', fun j B hC hB => ?_⟩
    simp only [classCodes] at hC
    split at hC <;> cases hC
    exact ((classCode_eq_iff.mpr hSame).symm.trans hB)

/-- Combined `GraphRespects G` when every entry of `G` is either a `dispG` dispatcher of `S.apps`
or a `lamG` lambda entry (or any `EVs`-respecting function). -/
theorem graphRespects_disp_lam {G : Graph} {O : Oracle} {Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {Dm : Id → List Value → Prop}
    (hG : DispGraph G O Ps S C Cd Dm)
    (hT : AppTyped O Ps S C Cd Dm) (hQ : AppCongr O Ps S C Cd Dm)
    (hNoFn : ∀ g ks k, S.apps g = some (ks, k) → noFnLKs ks = true)
    (hRest : ∀ f fn, G f = some fn → (∃ ks k, S.apps f = some (ks, k)) ∨
      ∀ vs ws, EVs vs ws → RL EV (fn vs) (fn ws)) :
    GraphRespects G := by
  intro f fn hf vs ws hevs
  rcases hRest f fn hf with ⟨ks, k, hg⟩ | hr
  · have hgd := hG f ks k hg
    rw [hf] at hgd
    cases hgd
    exact dispG_respects hT hQ (hNoFn f ks k hg) hevs
  · exact hr vs ws hevs

end DispAndLamBridges

end Inox.Rules
