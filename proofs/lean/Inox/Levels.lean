/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
import Mathlib.SetTheory.Ordinal.Family
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Levels of the truth of quantifiers and of assumptions

The truth of quantifiers and of assumptions (`asmC`) is above its approximations at each depth
(`asmD`), and proofs about it are by induction on the depth. There, the depth of each instance is
chosen for the quantifier: another quantifier that holds alike, such as the one that a
simplification makes of it, is given nothing by the same choice.

The approximations here, the levels (`Lv`), are for all quantifiers and assumptions at once. A
level is given by levels below it (`asmL`): a quantifier holds there when each of its instances
holds at one of these, and an assumption is what the proposition is at one of these. Quantifiers
whose instances hold alike at the lower levels hold alike at the level, and so do assumptions. Any
two of the lower levels are below one of them, so that propositions that hold at lower levels hold
together at one. The truth of quantifiers and of assumptions is itself a level (`Lv.asmC`): one of
those that the ordinals count (`lam`).
-/

namespace Inox.FMono

open Inox.Semantics Inox.FLocal

/-- What makes the values `vs` count for a quantifier over `ps` that holds: they aren't determined
to be of other types than those of the parameters. -/
def MayHave (O : Oracle) (P : Program) (env : Env) (ps : List Param) (vs : List Value) : Prop :=
  O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
    O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true

/-- The values `vs` are determined to be of the types of the parameters `ps`. -/
def MustHave (O : Oracle) (P : Program) (env : Env) (ps : List Param) (vs : List Value) : Prop :=
  O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧
    O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true

/-- The instance of a quantifier at `vs` doesn't count, where functions are partial: it gets
stuck. -/
def Skips (A : Asm) (G : Graph) (O : Oracle) (P : Program) (env : Env) (ps : List Param) (b : Expr)
    (vs : List Value) : Prop :=
  partialFns P = true ∧ (∃ bs, bind_all (param_ids ps) vs = .Ok bs) ∧
    ∃ m, finstanceA A G O P m env ps vs b = .Stuck

section
open Classical

/-- The truth of quantifiers and of assumptions whose instances and propositions hold or fail at
one of the levels `L`. -/
noncomputable def asmL (G : Graph) (O : Oracle) (P : Program) (L : Asm → Prop) : Asm :=
  ⟨fun env ps b =>
    if ∃ vs, MustHave O P env ps vs ∧ ∃ B, L B ∧ ∃ m, ftinstanceA B G O P m env ps vs b = .Ok false then
      some false
    else if ∀ vs, MayHave O P env ps vs →
        ∃ B, L B ∧ (Skips B G O P env ps b vs ∨ ∃ m, ftinstanceA B G O P m env ps vs b = .Ok true) then
      some true
    else none,
  fun env p =>
    if ∃ B, L B ∧ ∃ m, ftruthA B G O P m env p = .Ok true then some true
    else if ∃ B, L B ∧ ∃ m, ftruthA B G O P m env p = .Ok false then some false
    else none⟩

end

/-- The levels: the one that says nothing, and the truth of quantifiers and of assumptions over
levels that are below it, any two of which are below one of them. -/
inductive Lv (G : Graph) (O : Oracle) (P : Program) : Asm → Prop
  | zero : Lv G O P ⟨fun _ _ _ => none, fun _ _ => none⟩
  | mk (L : Asm → Prop) : (∀ B, L B → Lv G O P B) → (∀ B, L B → B.Le (asmL G O P L)) →
      (∀ B B', L B → L B' → ∃ C, L C ∧ B.Le C ∧ B'.Le C) → Lv G O P (asmL G O P L)

section
variable {G : Graph} {O : Oracle} {P : Program}

theorem asm_ext {A B : Asm} (h : A.Le B) (h' : B.Le A) : A = B := by
  have key : ∀ {x y : Option Bool}, (∀ r, x = some r → y = some r) →
      (∀ r, y = some r → x = some r) → x = y := by
    intro x y h h'
    cases x with
    | some r => exact (h r rfl).symm
    | none => cases y with
      | none => rfl
      | some r => exact h' r rfl
  obtain ⟨f, a⟩ := A
  obtain ⟨f', a'⟩ := B
  have h1 : f = f' := by funext env ps b; exact key (h.1 env ps b) (h'.1 env ps b)
  have h2 : a = a' := by funext env p; exact key (h.2 env p) (h'.2 env p)
  rw [h1, h2]

theorem skips_mono (hO : O.Sound) {A B : Asm} (hA : A.Le B) {env : Env} {ps : List Param} {b : Expr}
    {vs : List Value} (h : Skips A G O P env ps b vs) : Skips B G O P env ps b vs :=
  ⟨h.1, h.2.1, h.2.2.imp fun m hm => (finstance_mono hO hA (Int.le_refl m) _ ps vs b).stuck hm⟩

/-- An instance that is skipped neither holds nor fails. -/
theorem skips_not (hO : O.Sound) {A : Asm} {env : Env} {ps : List Param} {b : Expr}
    {vs : List Value} {m : Int} {r : Bool} (h : Skips A G O P env ps b vs)
    (ht : ftinstanceA A G O P m env ps vs b = .Ok r) : False :=
  ftinstance_not_stuck hO ht h.2.2

section
variable {L : Asm → Prop}

/-- An assumption at a level is what its proposition is at one of those that give it. -/
theorem asmL_as_iff (hO : O.Sound) (hle : ∀ B, L B → B.Le (asmC G O P)) {env : Env} {p : Expr}
    {r : Bool} : (asmL G O P L).as env p = some r ↔
      ∃ B, L B ∧ ∃ m, ftruthA B G O P m env p = .Ok r := by
  have det : ∀ {B B' m m' r r'}, L B → L B' → ftruthA B G O P m env p = .Ok r →
      ftruthA B' G O P m' env p = .Ok r' → r = r' := fun hB hB' h h' =>
    ftruth_detA hO (ftruth_le hO (hle _ hB) h) (ftruth_le hO (hle _ hB') h')
  simp only [asmL]
  constructor
  · intro h
    split at h
    · next ht => cases h; exact ht
    · split at h
      · next hf => cases h; exact hf
      · cases h
  · rintro ⟨B, hB, m, hm⟩
    cases r
    · rw [ite_eq_right, ite_eq_left ⟨B, hB, m, hm⟩]
      rintro ⟨B', hB', m', hm'⟩
      cases det hB hB' hm hm'
    · rw [ite_eq_left ⟨B, hB, m, hm⟩]

theorem asmL_false_iff {env : Env} {ps : List Param} {b : Expr} :
    asmL G O P L env ps b = some false ↔ ∃ vs, MustHave O P env ps vs ∧
      ∃ B, L B ∧ ∃ m, ftinstanceA B G O P m env ps vs b = .Ok false := by
  simp only [asmL]
  constructor
  · intro h
    split at h
    · next hf => exact hf
    · split at h <;> cases h
  · intro h; rw [ite_eq_left h]

theorem asmL_true_iff (hO : O.Sound) (hle : ∀ B, L B → B.Le (asmC G O P)) {env : Env}
    {ps : List Param} {b : Expr} :
    asmL G O P L env ps b = some true ↔ ∀ vs, MayHave O P env ps vs →
      ∃ B, L B ∧ (Skips B G O P env ps b vs ∨ ∃ m, ftinstanceA B G O P m env ps vs b = .Ok true) := by
  simp only [asmL]
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · next ht => exact ht
      · cases h
  · intro h
    rw [ite_eq_right, ite_eq_left h]
    rintro ⟨vs, hvs, B, hB, m, hm⟩
    have hm := ftinstance_le hO (hle B hB) hm
    obtain ⟨B', hB', h' | ⟨m', hm'⟩⟩ := h vs fun _ => hvs.2
    · exact skips_not hO (skips_mono hO (hle B' hB') h') hm
    · cases ftinstance_det hO hm (ftinstance_le hO (hle B' hB') hm')

theorem asmL_le_asmC (hO : O.Sound) (hle : ∀ B, L B → B.Le (asmC G O P)) :
    (asmL G O P L).Le (asmC G O P) := by
  refine ⟨fun env ps b r hr => ?_, fun env p r hr => ?_⟩
  · cases r with
    | false =>
      obtain ⟨vs, ⟨h1, h2⟩, B, hB, m, hm⟩ := asmL_false_iff.1 hr
      exact (FLocal.asmC_false_iff hO).2 ⟨vs, h1, h2, m, ftinstance_le hO (hle B hB) hm⟩
    | true =>
      refine (FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
      obtain ⟨B, hB, h | ⟨m, hm⟩⟩ := (asmL_true_iff hO hle).1 hr vs hvs
      · have h := skips_mono hO (hle B hB) h
        exact absurd h.2.2 (hns h.1 h.2.1)
      · exact ⟨m, ftinstance_le hO (hle B hB) hm⟩
  · obtain ⟨B, hB, m, hm⟩ := (asmL_as_iff hO hle).1 hr
    exact (asmC_as_iff hO).2 ⟨m, ftruth_le hO (hle B hB) hm⟩

theorem asmL_mono (hO : O.Sound) {L' : Asm → Prop} (hle : ∀ B, L' B → B.Le (asmC G O P))
    (h : ∀ B, L B → ∃ B', L' B' ∧ B.Le B') : (asmL G O P L).Le (asmL G O P L') := by
  have hle0 : ∀ B, L B → B.Le (asmC G O P) := fun B hB =>
    let ⟨B', hB', hl⟩ := h B hB
    hl.trans (hle B' hB')
  refine ⟨fun env ps b r hr => ?_, fun env p r hr => ?_⟩
  · cases r with
    | false =>
      obtain ⟨vs, hvs, B, hB, m, hm⟩ := asmL_false_iff.1 hr
      obtain ⟨B', hB', hl⟩ := h B hB
      exact asmL_false_iff.2 ⟨vs, hvs, B', hB', m, ftinstance_le hO hl hm⟩
    | true =>
      refine (asmL_true_iff hO hle).2 fun vs hvs => ?_
      obtain ⟨B, hB, hs⟩ := (asmL_true_iff hO hle0).1 hr vs hvs
      obtain ⟨B', hB', hl⟩ := h B hB
      exact ⟨B', hB', hs.imp (skips_mono hO hl) fun ⟨m, hm⟩ => ⟨m, ftinstance_le hO hl hm⟩⟩
  · obtain ⟨B, hB, m, hm⟩ := (asmL_as_iff hO hle0).1 hr
    obtain ⟨B', hB', hl⟩ := h B hB
    exact (asmL_as_iff hO hle).2 ⟨B', hB', m, ftruth_le hO hl hm⟩

theorem mayHave_local {tys : List TypeBinding} {v1 v2 : List Binding} {ps : List Param} {b : Expr}
    (h : Local.Agree (.Forall ps b) v1 v2) {vs : List Value} :
    (MayHave O P (.Env tys v1) ps vs ↔ MayHave O P (.Env tys v2) ps vs) ∧
      (MustHave O P (.Env tys v1) ps vs ↔ MustHave O P (.Env tys v2) ps vs) := by
  have h1 := capture_params (.Env tys v1) ps b
  have h2 := capture_params (.Env tys v2) ps b
  have he := h.capture_eq tys
  rw [he, h2] at h1
  simp only [MayHave, MustHave, h1, and_self]

theorem asmL_local (hO : O.Sound) (hle : ∀ B, L B → B.Le (asmC G O P)) (hloc : ∀ B, L B → ALocal B) :
    ALocal (asmL G O P L) := by
  have ho : ∀ {x y : Option Bool}, (∀ r, x = some r ↔ y = some r) → x = y := by
    intro x y h
    cases x with
    | some r => exact ((h r).1 rfl).symm
    | none => cases y with
      | none => rfl
      | some r => exact (h r).2 rfl
  refine ⟨fun tys v1 v2 ps b hag => ho fun r => ?_, fun tys v1 v2 p hag => ho fun r => ?_⟩
  · have hc := hag.capture_eq tys
    have ht : ∀ B, L B → ∀ m vs, ftinstanceA B G O P m (.Env tys v1) ps vs b =
        ftinstanceA B G O P m (.Env tys v2) ps vs b := fun B hB m vs => by
      rw [← ftinstance_capture (hloc B hB), hc, ftinstance_capture (hloc B hB)]
    have hi : ∀ B, L B → ∀ m vs, finstanceA B G O P m (.Env tys v1) ps vs b =
        finstanceA B G O P m (.Env tys v2) ps vs b := fun B hB m vs => by
      rw [← finstance_capture (hloc B hB), hc, finstance_capture (hloc B hB)]
    have hty := fun vs => mayHave_local (O := O) (P := P) (tys := tys) (vs := vs) hag
    cases r with
    | false =>
      simp only [asmL_false_iff]
      refine exists_congr fun vs => and_congr (hty vs).2 (exists_congr fun B =>
        and_congr_right fun hB => ?_)
      simp only [ht B hB]
    | true =>
      simp only [asmL_true_iff hO hle]
      refine forall_congr' fun vs => imp_congr (hty vs).1 (exists_congr fun B =>
        and_congr_right fun hB => ?_)
      simp only [ht B hB, Skips, hi B hB]
  · simp only [asmL_as_iff hO hle]
    refine exists_congr fun B => and_congr_right fun hB => ?_
    simp only [← ftruth_capture (hloc B hB) _ (.Env tys v1), hag.capture_eq tys,
      ftruth_capture (hloc B hB)]

end

/-- A level is below the truth of quantifiers and of assumptions. -/
theorem Lv.le (hO : O.Sound) {A : Asm} (h : Lv G O P A) : A.Le (asmC G O P) := by
  induction h with
  | zero => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | mk L _ _ _ ih => exact asmL_le_asmC hO ih

/-- A level reads only what the quantifiers and the propositions capture. -/
theorem Lv.local (hO : O.Sound) {A : Asm} (h : Lv G O P A) : ALocal A := by
  induction h with
  | zero => exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | mk L hL _ _ ih => exact asmL_local hO (fun B hB => (hL B hB).le hO) ih

/-- The level of an ordinal, over those of the smaller ones. -/
private noncomputable def lam (G : Graph) (O : Oracle) (P : Program) (α : Ordinal.{0}) : Asm :=
  asmL G O P fun B => ∃ β, ∃ _ : β < α, B = lam G O P β
termination_by α

private theorem lam_eq (α : Ordinal.{0}) : lam G O P α = asmL G O P fun B => ∃ β < α, B = lam G O P β := by
  rw [lam]
  simp only [exists_prop]

private theorem lam_le_asmC (hO : O.Sound) (α : Ordinal.{0}) : (lam G O P α).Le (asmC G O P) := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    rw [lam_eq]
    exact asmL_le_asmC hO (by rintro B ⟨β, hβ, rfl⟩; exact ih β hβ)

private theorem lam_mono (hO : O.Sound) {α β : Ordinal.{0}} (h : α ≤ β) : (lam G O P α).Le (lam G O P β) := by
  rw [lam_eq, lam_eq]
  refine asmL_mono hO (by rintro B ⟨γ, -, rfl⟩; exact lam_le_asmC hO γ) ?_
  rintro B ⟨γ, hγ, rfl⟩
  exact ⟨_, ⟨γ, lt_of_lt_of_le hγ h, rfl⟩, .refl _⟩

private theorem Lv.lam (hO : O.Sound) (α : Ordinal.{0}) : Lv G O P (lam G O P α) := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    rw [lam_eq]
    refine .mk _ (by rintro B ⟨β, hβ, rfl⟩; exact ih β hβ) ?_ ?_
    · rintro B ⟨β, hβ, rfl⟩
      rw [← lam_eq]
      exact lam_mono hO (le_of_lt hβ)
    · rintro B B' ⟨β, hβ, rfl⟩ ⟨γ, hγ, rfl⟩
      rcases le_total β γ with h | h
      · exact ⟨_, ⟨γ, hγ, rfl⟩, lam_mono hO h, .refl _⟩
      · exact ⟨_, ⟨β, hβ, rfl⟩, .refl _, lam_mono hO h⟩

/-- Each depth is below the level of an ordinal. -/
private theorem lam_depth (hO : O.Sound) : ∀ d : Depth, ∃ α, (asmD G O P d).Le (lam G O P α)
  | .zero => ⟨0, fun _ _ _ _ h => by simp [asmD] at h, fun _ _ _ h => by simp [asmD] at h⟩
  | .node g => by
    have ih := fun env ps b vs => lam_depth hO (g env ps b vs)
    let I := Env × List Param × Expr × List Value
    let f : I → Ordinal.{0} := fun i => Classical.choose (ih i.1 i.2.1 i.2.2.1 i.2.2.2)
    have hf : ∀ i : I, (asmD G O P (g i.1 i.2.1 i.2.2.1 i.2.2.2)).Le (lam G O P (f i)) := fun i =>
      Classical.choose_spec (ih i.1 i.2.1 i.2.2.1 i.2.2.2)
    let α := Order.succ (⨆ i, f i)
    have hα : ∀ i, f i < α := fun i => Order.lt_succ_of_le (Ordinal.le_iSup f i)
    let L : Asm → Prop := fun B => ∃ β < α, B = lam G O P β
    have hle : ∀ B, L B → B.Le (asmC G O P) := by rintro B ⟨β, -, rfl⟩; exact lam_le_asmC hO β
    refine ⟨α, ?_⟩
    rw [lam_eq]
    refine ⟨?_, ?_⟩
    · intro env ps b r hr
      have hw := fun vs => hf (capture env (.Forall ps b), ps, b, vs)
      have hin : ∀ vs, L (lam G O P (f (capture env (.Forall ps b), ps, b, vs))) := fun vs =>
        ⟨_, hα _, rfl⟩
      have hloc := fun vs => asmD_local (G := G) (O := O) (P := P) (g (capture env (.Forall ps b)) ps b vs)
      obtain ⟨rfl, vs, hwv, hvs, m, hm⟩ | ⟨rfl, ht⟩ := asmD_node_inv hr
      · rw [ftinstance_capture (hloc vs)] at hm
        exact asmL_false_iff.2 ⟨vs, ⟨hwv, hvs⟩, _, hin vs, m, ftinstance_le hO (hw vs) hm⟩
      · refine (asmL_true_iff hO hle).2 fun vs hvs => ⟨_, hin vs, ?_⟩
        by_cases hs : Skips (asmD G O P (g (capture env (.Forall ps b)) ps b vs)) G O P env ps b vs
        · exact .inl (skips_mono hO (hw vs) hs)
        · obtain ⟨m, hm⟩ := ht vs hvs fun hp hb hst => hs ⟨hp, hb, by
            simpa only [finstance_capture (hloc vs)] using hst⟩
          rw [ftinstance_capture (hloc vs)] at hm
          exact .inr ⟨m, ftinstance_le hO (hw vs) hm⟩
    · intro env p r hr
      obtain ⟨m, hm⟩ := asmD_node_as_inv hr
      rw [ftruth_capture (asmD_local _)] at hm
      exact (asmL_as_iff hO hle).2 ⟨_, ⟨_, hα (capture env p, [], p, []), rfl⟩, m,
        ftruth_le hO (hf (capture env p, [], p, [])) hm⟩

/-- **The truth of quantifiers and of assumptions is a level.** -/
theorem Lv.asmC (hO : O.Sound) : Lv G O P (asmC G O P) := by
  obtain ⟨α, h⟩ := lam_depth (G := G) (P := P) hO (dstar G O P)
  exact asm_ext (B := Semantics.asmC G O P) (lam_le_asmC hO α) h ▸ Lv.lam hO α

end

end Inox.FMono
