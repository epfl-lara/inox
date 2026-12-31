/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEquivalent
public import Inox.Classes
public import Inox.IntendedClass
import all Inox.Semantics

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inox.Rules

open Inox.Semantics
open Inox.Equivalent
open Inox.FEquivalent
open Inox.FMono
open Inox.Classes
open Inox.QEquiv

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

/-- The truth of each call of an equivalence of a quotient of `P` that is a proposition is a
well-founded question: `ext_equal` reads it of the values of such a quotient. It holds of a
program without quotients, and of one whose equivalences give Booleans. -/
def EqvPropsWF (O : Oracle) (P : Program) : Prop :=
  ∀ c f, sort_equality P c = some f → ∀ fuel tps vs t cenv,
    call O P false fuel f tps [] vs = .Ok (.PropV t cenv) → O.WF (.prop_holds P cenv t)

/-- The expression `e` is an equality or a conjunction: its values are Booleans. -/
def boolB : Expr → Bool
  | .Equals _ _ | .And _ => true
  | _ => false

theorem eval_and_bool' {O : Oracle} {P : Program} {gd : Bool} {n : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, eval_and O P gd n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_and] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [eval_and] at h
    split at h
    · split at h
      · exact eval_and_bool' h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem eval_boolB {O : Oracle} {P : Program} {gd : Bool} {n : Int} {env : Env} {e : Expr}
    (he : boolB e = true) {v : Value} (h : eval O P gd n env e = .Ok v) : ∃ b, v = .BoolV b := by
  cases e <;> simp only [boolB, Bool.false_eq_true] at he
  · simp only [eval] at h
    split at h
    · split at h
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h
  · simp only [eval] at h
    exact eval_and_bool' h

/-- The equivalences of a program whose bodies are equalities or conjunctions give no
propositions. -/
theorem eqvPropsWF_of_bool {O : Oracle} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
    (h : ∀ c f, sort_equality (.Program fs cs ss is eq ft) c = some f →
      ∀ g tps ps pts r b, lookup_fun fs f = .Ok (.FunDef g tps ps pts r b) → boolB b = true) :
    EqvPropsWF O (.Program fs cs ss is eq ft) := by
  intro c f hse fuel tps vs t cenv hc
  exfalso
  rw [call] at hc
  split at hc
  · cases hc
  · simp only at hc
    split at hc
    · next fd hl =>
      obtain ⟨g, tps', ps, pts, r, b⟩ := fd
      simp only at hc
      split at hc
      · obtain ⟨_, e⟩ := eval_boolB (h c f hse _ _ _ _ _ _ hl) hc
        cases e
      · cases hc
      · cases hc
    · cases hc
    · cases hc

private theorem noExt_ext_wf_aux (O : Oracle) {P : Program} (hNE : NoExt P)
    (hPW : EqvPropsWF O P) :
    ∀ (n : Nat) (a b : Value), sizeOf a + sizeOf b ≤ n → O.WF (.ext_equal P a b) := by
  intro n
  induction n using Nat.strongRecOn with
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
      | some f =>
        refine Oracle.WF.intro fun qa hqa => ?_
        simp only [Oracle.rhsWith, hse]
        congr 1
        split
        · split
          · simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨fuel, t, cenv, h1, h2⟩
              exact ⟨fuel, t, cenv, h1,
                ((hPW _ _ hse _ _ _ _ _ h1).agree hqa Oracle.consistent_detAnswer).symm.trans h2⟩
            · rintro ⟨fuel, t, cenv, h1, h2⟩
              exact ⟨fuel, t, cenv, h1,
                ((hPW _ _ hse _ _ _ _ _ h1).agree hqa Oracle.consistent_detAnswer).trans h2⟩
          · rfl
        · rfl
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
    | FPV _ _ _ | RoundingModeV _ | GenericV _ _ | BagV _ _ | MapV _ _ _ _ | PropV _ _ =>
      wf_leaf

/-- Under `NoExt P`, every extensional equality question `.ext_equal P a b` is well-founded. -/
theorem noExt_ext_wf (O : Oracle) {P : Program} (hNE : NoExt P) (hPW : EqvPropsWF O P)
    (a b : Value) : O.WF (.ext_equal P a b) :=
  noExt_ext_wf_aux O hNE hPW (sizeOf a + sizeOf b) a b (Nat.le_refl _)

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

private theorem ev_adt_inv {c : Id} {tps : List Ty} {xs : List Value} {w : Value}
    (h : EV (.ADTV c tps xs) w) :
    ∃ ys, w = .ADTV c tps ys ∧ EVs xs ys := by
  rw [EV, eqv_iff] at h
  exact h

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
    {P : Program} (hNE : NoExt P) (hPW : EqvPropsWF O P) :
    ∀ (n : Nat) (a a' b b' : Value), sizeOf a + sizeOf b ≤ n → EV a a' → EV b b' →
      O.ext_equal P a' b' = O.ext_equal P a b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a a' b b' hsz ha hb
    have hwa := hO.det_answer (noExt_ext_wf O hNE hPW a b)
    have hwa' := hO.det_answer (noExt_ext_wf O hNE hPW a' b')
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
          | FPV _ _ _ | RoundingModeV _ | GenericV _ _ =>
            obtain rfl := ev_scalar_eq' rfl hb
            simp only [Oracle.rhsWith]
          | TupleV _ =>
            obtain ⟨ys', rfl, _⟩ := ev_tuple_inv hb
            simp only [Oracle.rhsWith]
          | ClosureV p1 b1 e1 => exact absurd ⟨p1, b1, e1, rfl⟩ hcb
          | ADTV _ _ _ =>
            obtain ⟨ys', rfl, _⟩ := ev_adt_inv hb
            simp only [Oracle.rhsWith]
          | SetV _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
            simp only [Oracle.rhsWith]
          | BagV _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
            simp only [Oracle.rhsWith]
          | MapV _ _ _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _, _, _⟩ := hb
            simp only [Oracle.rhsWith]
          | PropV _ env0 =>
            cases env0; rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _⟩ := hb
            simp only [Oracle.rhsWith]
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
        | FPV _ _ _ | RoundingModeV _ | GenericV _ _ =>
          obtain rfl := ev_scalar_eq' rfl hb
          simp only [Oracle.rhsWith]
        | TupleV ys => exact absurd ⟨ys, rfl⟩ htb
        | ClosureV p1 b1 e1 =>
          obtain ⟨p2, b2, e2, hb'⟩ := (ev_not_closure hb).mp ⟨p1, b1, e1, rfl⟩
          subst hb'
          simp only [Oracle.rhsWith]
        | ADTV _ _ _ =>
          obtain ⟨ys', rfl, _⟩ := ev_adt_inv hb
          simp only [Oracle.rhsWith]
        | SetV _ _ =>
          rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
          simp only [Oracle.rhsWith]
        | BagV _ _ =>
          rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
          simp only [Oracle.rhsWith]
        | MapV _ _ _ _ =>
          rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _, _, _⟩ := hb
          simp only [Oracle.rhsWith]
        | PropV _ env0 =>
          cases env0; rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _⟩ := hb
          simp only [Oracle.rhsWith]
    | ADTV c tps xs =>
      obtain ⟨xs', rfl, hxs'⟩ := ev_adt_inv ha
      cases hse : sort_equality P c with
      | some f =>
        have hans : ∀ {t u : Expr} {c0 c1 : Env}, EV (.PropV t c0) (.PropV u c1) →
            O.WF (.prop_holds P c0 t) → O.WF (.prop_holds P c1 u) →
            O.answer (.prop_holds P c0 t) = O.answer (.prop_holds P c1 u) :=
          fun h w w' => (hO.det_answer w).agree_sq hO.toSoundRest hR
            (.inr (.step (.prop_holds h))) (hO.det_answer w')
        have hc : ∀ {ys ys' : List Value}, EVs ys ys' →
            ((∃ fuel t cenv, call O P false fuel f tps [] ys = .Ok (.PropV t cenv) ∧
              O.answer (.prop_holds P cenv t) = true) ↔
            (∃ fuel t cenv, call O P false fuel f tps [] ys' = .Ok (.PropV t cenv) ∧
              O.answer (.prop_holds P cenv t) = true)) := fun {ys ys'} hy => by
          have hcr := fun n => (eqr_iff _ _).1 (call_respects (P := P) (gd := false) hR n f tps [] hy)
          constructor
          · rintro ⟨n, t, c0, h1, h2⟩
            obtain ⟨w, hw, he⟩ := (hcr n).ok h1
            obtain ⟨u, c1, rfl⟩ := Inox.QEquiv.ev_prop_right he
            exact ⟨n, u, c1, hw,
              (hans he (hPW _ _ hse _ _ _ _ _ h1) (hPW _ _ hse _ _ _ _ _ hw)).symm.trans h2⟩
          · rintro ⟨n, u, c1, h1, h2⟩
            have hr := hcr n
            rw [h1] at hr
            cases hl : call O P false n f tps [] ys with
            | Ok v =>
              rw [hl] at hr
              obtain ⟨t, c0, rfl⟩ := Inox.QEquiv.ev_prop_left hr
              exact ⟨n, t, c0, hl,
                (hans hr (hPW _ _ hse _ _ _ _ _ hl) (hPW _ _ hse _ _ _ _ _ h1)).trans h2⟩
            | Stuck => rw [hl] at hr; simp [RR] at hr
            | OutOfFuel => rw [hl] at hr; simp [RR] at hr
        simp only [Oracle.rhsWith, hse]
        change (_ || Inox.QEquiv.eqvHolds O O.answer P f tps xs' b') =
          (_ || Inox.QEquiv.eqvHolds O O.answer P f tps xs b)
        rw [(Inox.QEquiv.eqvHolds_eq_of hc hxs' hb).symm]
        congr 1
        simp only [decide_eq_decide, decide_eq_true_eq, hvalEq]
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
          | FPV _ _ _ | RoundingModeV _ | GenericV _ _ =>
            obtain rfl := ev_scalar_eq' rfl hb
            simp only [Oracle.rhsWith, hse]
          | TupleV _ =>
            obtain ⟨ys', rfl, _⟩ := ev_tuple_inv hb
            simp only [Oracle.rhsWith, hse]
          | ClosureV p1 b1 e1 =>
            obtain ⟨p2, b2, e2, hb'⟩ := (ev_not_closure hb).mp ⟨p1, b1, e1, rfl⟩
            subst hb'
            simp only [Oracle.rhsWith, hse]
          | ADTV d tps2 ys => exact absurd ⟨d, tps2, ys, rfl⟩ hab
          | SetV _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
            simp only [Oracle.rhsWith, hse]
          | BagV _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, rfl, _, _⟩ := hb
            simp only [Oracle.rhsWith, hse]
          | MapV _ _ _ _ =>
            rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _, _, _⟩ := hb
            simp only [Oracle.rhsWith, hse]
          | PropV _ env0 =>
            cases env0; rw [EV, eqv_iff] at hb; obtain ⟨_, _, _, _, rfl, _, _⟩ := hb
            simp only [Oracle.rhsWith, hse]
    | IntV _ | BoolV _ | UnitV | CharV _ | RealV _ _ | StringV _ | BVV _ _ _
    | FPV _ _ _ | RoundingModeV _ | GenericV _ _ =>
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
    (hNE : NoExt P) (hPW : EqvPropsWF O P) : ExtRespects O P where
  det_wfc _ _ h := ⟨_, h.detC QEquiv.sq_equivalence (Inox.QEquiv.rhs_sq hO.toSoundRest hR)⟩
  ext_wfc a a' b b' ha hb hw :=
    ⟨hw.elim fun β hβ =>
      ⟨β, hβ.inv (Inox.QEquiv.rhs_sq hO.toSoundRest hR) (.inr (.step (.ext_equal ha hb)))⟩,
     noExt_ext_equal_ev_aux hO hR hNE hPW (sizeOf a + sizeOf b) a a' b b' (Nat.le_refl _) ha hb⟩

/-- Derives `ExtRespects O P` from `O.Answered`. -/
theorem extRespects_of_answered {O : Oracle} (hTW : O.Answered) {P : Program} : ExtRespects O P where
  det_wfc _ _ h := ⟨_, h.detC QEquiv.sq_equivalence hTW.rhs_sq⟩
  ext_wfc a a' b b' ha hb hw :=
    ⟨hw.elim fun β hβ => ⟨β, hβ.inv hTW.rhs_sq (.inr (.step (.ext_equal ha hb)))⟩,
     (qe_eq hTW.respecting (.ext_equal ha hb)).symm⟩


theorem forall_true_env_raw {ps qs : List Param} {e1 e2 : Env}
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

/-- Derives `TypesRespect O P` from `O.Answered`. -/
theorem typesRespect_of_answered {O : Oracle} (hTW : O.Answered) {P : Program} : TypesRespect O P :=
  fun _ _ _ _ vs h => qe_eq hTW.respecting (.params_have_types (values_refl' vs) (forall_true_env_raw h))

end OracleBridges

section GraphRespectsBuilders

/-- The empty graph respects equivalent values. -/
theorem graphRespects_noGraph : GraphRespects noGraph := by
  refine ⟨fun f g h => ?_, fun _ _ _ => .inl ⟨rfl, rfl⟩, fun _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ h => h⟩
  all_goals simp at h

/-- Packages `GraphRespects Gr` with oracle laws into `FRespects Gr O P`. -/
theorem fRespects_of_graph {Gr : Graph} {O : Oracle} {P : Program}
    (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr)
    (hExt : ExtRespects O P) (hTy : TypesRespect O P) :
    FRespects Gr O P :=
  { sound := hO, oracle := hR, graph := hG, ext := hExt, types := hTy }

/-- Packages `GraphRespects Gr` with `O.Answered` into `FRespects Gr O P`. -/
theorem fRespects_of_answered {Gr : Graph} {O : Oracle} {P : Program}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hG : GraphRespects Gr) : FRespects Gr O P :=
  fRespects_of_graph hO hR hG (extRespects_of_answered hTW) (typesRespect_of_answered hTW)

/-- `FRespects noGraph O P` from `O.Answered`. -/
theorem fRespects_noGraph_answered {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects)
    (hTW : O.Answered) : FRespects noGraph O P :=
  fRespects_of_answered hO hR hTW graphRespects_noGraph

end GraphRespectsBuilders

end Inox.Rules
