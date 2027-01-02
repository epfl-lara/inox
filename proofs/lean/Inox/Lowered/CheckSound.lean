/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Relation
import all Inox.Semantics

@[expose] public section


/-!
# The check of the lowering decides the relation

`lowers_sound`: where `lowersCheck` holds of two expressions, `Lowers` relates them.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)
/-- A bound of the fuel for each element of a list is a bound for all of them. -/
theorem bound_all {α : Type} {Q : α → Int → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ B : Int, ∀ f, B ≤ f → Q a f) →
      ∃ B : Int, ∀ f, B ≤ f → ∀ a ∈ l, Q a f
  | [], _ => ⟨0, fun _ _ a ha => by simp at ha⟩
  | x :: xs, h => by
    obtain ⟨B1, h1⟩ := h x (by simp)
    obtain ⟨B2, h2⟩ := bound_all (l := xs) (fun a ha => h a (by simp [ha]))
    refine ⟨max B1 B2, fun f hf a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1 f (by omega)
    · exact h2 f (by omega) a ha

/-- Expressions that are lowered position by position, of a kind, are lowered as a tuple. -/
theorem lowers_tuple {S : LSig} {Γ : Id → Option (Expr × LK)} {k : LK}
    {chk : Expr → Expr → Bool} (h : ∀ x x', chk x x' = true → Lowers S Γ x x' k) :
    ∀ {es es1 : List Expr}, AllRel chk es es1 →
      Lowers S Γ (.Tuple es) (.Tuple es1) (.tuple (es.map fun _ => k))
  | [], [], _ => .tupleNil
  | _ :: _, _ :: _, ⟨h1, h2⟩ => .tupleCons (h _ _ h1) (lowers_tuple h h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [AllRel] at h

theorem foldArm_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {chk : LK → Expr → Expr → Bool}
    {k : LK} {e e' : Expr} (h : ∀ el x x', chk el x x' = true → Lowers S Γ x x' el)
    (hc : foldArm S Γ chk k e e' = true) : Lowers S Γ e e' k := by
  unfold foldArm at hc
  split at hc
  · next A el es es' hf hf' =>
    simp only [Bool.and_eq_true, Bool.or_eq_true (_ && _)] at hc
    obtain ⟨T, hT⟩ := flatTy_of_flat hf
    obtain ⟨⟨hok, hst⟩, ⟨hv, hfo⟩ | hl⟩ := hc
    · obtain ⟨es1, h1, h2, h3⟩ := foldOk_spec hfo
      exact .foldSet hok hf hT (by simpa [hT] using hst) (lowers_tuple (h el) h1) hf' h2 h3
        fun hp => .inl fun a ha => varAt_spec (List.all_eq_true.mp (by
          simpa [show S.isPartial = true from hp] using hv) a ha)
    · obtain ⟨es2, es1, T', hlo, hf2, rfl, h1⟩ := litArm_spec hl
      cases hf.symm.trans hf2
      cases hf'
      exact .foldSet hok hf hT (by simpa [hT] using hst) (lowers_tuple (h el) h1) rfl
        (fun _ h => h) (fun _ h => h) fun _ => .inr ⟨hlo, _, rfl⟩
  · cases hc

/-- The checks of operands that the lowering drops or inlines under partial functions. -/
theorem chk_total {S : LSig} {Γ : Id → Option (Expr × LK)} {a : Expr}
    (h : (!S.strict || totalB 1000 Γ a .any) = true) : S.strict = true → TotalK Γ a .any :=
  fun hp => totalB_sound (by simpa [hp] using h)

/-- Where the check of `lowersCheck` of the arguments `es` of a function that is inlined holds, none
can get stuck, or `o`, which is lowered to what the call is, reads those that can. -/
theorem strict_args {S : LSig} {n : Nat} {Γ : Id → Option (Expr × LK)} {es : List Expr} {e' : Expr}
    {k : LK} {o : Option Expr}
    (ih : ∀ e, lowersCheck S n Γ e e' k = true → Lowers S Γ e e' k)
    (h : (!S.strict || es.all (totalB 1000 Γ · .any) || match o with
      | some b0 => es.all (fun a => totalB 1000 Γ a .any || dropB S.noInvB 1000 Γ a b0) &&
        lowersCheck S n Γ b0 e' k
      | none => false) = true) :
    ∃ st b0, (st = true → Lowers S Γ b0 e' k) ∧ (S.strict = true → ∀ a ∈ es,
      TotalK Γ a .any ∨ st = true ∧ ∃ m, dropB S.noInvB m Γ a b0 = true) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · refine ⟨false, .Error, nofun, fun hp a ha => .inl ?_⟩
    simp only [hp, Bool.not_true, Bool.false_or, List.all_eq_true] at h
    exact totalB_sound (h a ha)
  · split at h
    · next b0 _ =>
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
      exact ⟨true, b0, fun _ => ih _ h.2, fun _ a ha => (h.1 a ha).imp
        totalB_sound fun h => ⟨rfl, _, h⟩⟩
    · cases h

theorem chk_args {S : LSig} {Γ : Id → Option (Expr × LK)} {es : List Expr}
    (h : (!S.strict || es.all (totalB 1000 Γ · .any)) = true) : ArgsTotal S Γ es :=
  fun hp a ha => totalB_sound (by simp [hp] at h; exact h a ha)

/-- The check of the arguments that the calls of the typing symbols of the parameters pass over. -/
theorem chk_free {S : LSig} {n : Nat} {Γ : Id → Option (Expr × LK)}
    {ts : List (Option Id)} {es es' : List Expr}
    (h : (!S.isPartial || (es.length == es'.length && (guardFree ts es es').all fun p =>
      lowersCheck S n Γ p.1 p.2 .any && totalB 1000 Γ p.1 .any)) = true) :
    S.isPartial = true → es.length = es'.length ∧ ∀ p ∈ guardFree ts es es',
      lowersCheck S n Γ p.1 p.2 .any = true ∧ totalB 1000 Γ p.1 .any = true := by
  intro hp
  simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  exact h

theorem chk_noInv {S : LSig} {c : Id} {es : List Expr} (h : (!S.isPartial || S.invTrue c es) = true) :
    S.isPartial = true → S.invTrue c es = true :=
  fun hp => by simp [hp] at h; exact h

theorem chk_beta {S : LSig} {Γ : Id → Option (Expr × LK)} {ps : List Param} {es : List Expr}
    (h : (!S.isPartial || (ps.length == es.length && (!S.strict || es.all (totalB 1000 Γ · .any)))) = true) :
    ArgsTotal S Γ es ∧ (S.isPartial = true → ps.length = es.length) :=
  ⟨fun hp a ha => totalB_sound (by simp [hp, LSig.strict_partial hp] at h; exact h.2 a ha),
    fun hp => by simp [hp] at h; exact h.1⟩

theorem chk_sel {S : LSig} {Γ : Id → Option (Expr × LK)} {es : List Expr} {e : Expr}
    (h : (!S.strict || es.all fun a => exprEq 1000 a e || totalB 1000 Γ a .any) = true) :
    S.strict = true → ∀ a ∈ es, a = e ∨ TotalK Γ a .any := by
  intro hp a ha
  simp [hp] at h
  rcases h a ha with h1 | h1
  · exact .inl (exprEq_eq _ _ _ h1)
  · exact .inr (totalB_sound h1)

theorem chk_error {S : LSig} {e' : Expr}
    (h : (!S.isPartial || match e' with
      | .Assume (.BooleanLiteral false) _ => true
      | _ => false) = true) :
    S.isPartial = true → ∃ x, e' = .Assume (.BooleanLiteral false) x := by
  intro hp
  rw [hp] at h
  simp only [Bool.not_true, Bool.false_or] at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- The rules of the operations on bit-vectors are sound where the check of the operands is. -/
theorem bvArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} (h : bvArm rec Γ e e' (opK S) = true) : Lowers S Γ e e' .prim := by
  unfold bvArm at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · split at h
    · next o a b o' a' b' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      rw [binOf_spec he, binOf_spec he']
      exact .bin o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
    · cases h
  · split at h
    · next o a b e'' he =>
      split at h
      · next o' a' b' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ha⟩, hb⟩ := h
        rw [binOf_spec he, binOf_spec he'']
        exact .binSigned o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
      · cases h
    · cases h
  · split at h
    · next o a o' a' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, ha⟩ := h
      rw [unOf_spec he, unOf_spec he']
      exact .un o (ih _ _ _ _ ha)
    · cases h
  · split at h
    · next o a e'' he =>
      split at h
      · next o' a' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ho⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he'']
        exact .unSigned o ho (ih _ _ _ _ ha)
      · cases h
    · cases h
  · split at h
    · next a v a' v' =>
      split at h
      · next u hw =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hv⟩, ha⟩ := h
        exact .narrowSigned (ih _ _ _ _ ha) hw hv
      · cases h
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .resign (ih _ _ _ _ h.2) h.1
    · cases h
  · split at h
    · exact .pullIte (ih _ _ _ _ h)
    · cases h

theorem strArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : strArm rec Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold strArm at h
  split at h
  · split at h
    · simp only [strBounded, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨rfl, hb⟩ := h
      exact .strLitS hb
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨ha, h | hb⟩ := h
      · split at h
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
          obtain ⟨rfl, hb⟩ := h
          have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .strConcatS (.concatNil (.weaken ha rfl) (.weaken hb rfl)) ha hb
        · cases h
      · have ha := ih _ _ _ _ ha
        have hb := ih _ _ _ _ hb
        exact .strConcatS (.strConcat (.weaken ha rfl) (.weaken hb rfl)) ha hb
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, hc⟩ := h
      have ha := ih _ _ _ _ ha
      exact .substrS (.substr (.weaken ha rfl) (ih _ _ _ _ hb) (ih _ _ _ _ hc)) ha
    · cases h
  · cases h

/-- The rules of floating-point numbers are sound where the check of the operands is. -/
theorem fpArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : fpArm S rec Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold fpArm at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      exact .weaken (.fpLit (bitsOk_spec hb)) hk
    · cases h
  · split at h
    · next m sg w c hm =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hk⟩ := h
      rw [rmOf_spec hm]
      exact .weaken (.rmLit m) hk
    · cases h
  · split at h
    · next c a b g tps a' b' hc =>
      split at h
      · next c' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, ha⟩, hb⟩, hk⟩ := h
        rw [cmpOf_spec hc]
        exact .weaken (.fpCmp hg (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hk
      · cases h
    · cases h
  · split at h
    · next c a g tps a' hc =>
      split at h
      · next c' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ha⟩, hk⟩ := h
        rw [clsOf_spec hc]
        exact .weaken (.fpCls hg (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next u a g tps a' hc =>
      split at h
      · next u' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, hes⟩, ha⟩, hk⟩ := h
        rw [fpuOf_spec hc]
        exact .weaken (.fpUn hg hes (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next o a b g tps a' b' hc =>
      split at h
      · next o' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hes⟩, ha⟩, hb⟩, hk⟩ := h
        rw [fpbOf_spec hc]
        exact .weaken (.fpBin hg hes (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hk
      · cases h
    · cases h
  · split at h
    · next u r a g tps r' a' hc =>
      split at h
      · next u' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hes⟩, hr⟩, ha⟩, hk⟩ := h
        rw [fpruOf_spec hc]
        exact .weaken (.fpRUn hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next o r a b g tps r' a' b' hc =>
      split at h
      · next o' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, hes⟩, hr⟩, ha⟩, hb⟩, hk⟩ := h
        rw [fprbOf_spec hc]
        exact .weaken (.fpRBin hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hk
      · cases h
    · cases h
  · split at h
    · next r a b c g tps r' a' b' c' =>
      split at h
      · next es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨hes, hr⟩, ha⟩, hb⟩, hc⟩, hk⟩ := h
        exact .weaken (.fpFma hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          (ih _ _ _ _ hc)) hk
      · cases h
    · cases h
  · split at h
    · next es ss r a g tps r' a' =>
      split at h
      · next es' ss' e2 s2 hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpCast hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · next sg w es' ss' hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpOfBv hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · next es' ss' hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpOfReal hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next es ss a g tps a' =>
      split at h
      · next es' ss' hg =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hes⟩, ha⟩, hk⟩ := h
        rcases ha with ha | ha
        · exact .weaken (.fpFromBits hg hes (ih _ _ _ _ ha)) hk
        · exact .weaken (.fpFromBits hg hes (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next a g tps a' =>
      split at h
      · next es ss hg =>
        simp only [Bool.and_eq_true] at h
        exact .weaken (.fpToReal hg (ih _ _ _ _ h.1)) h.2
      · cases h
    · cases h
  · split at h
    · split at h
      · rename_i hg
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpToBvU hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · cases h
    · split at h
      · rename_i hg
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpToBvS hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hes, hrl⟩, ha⟩, he⟩ := h
        exact .fpToBvEnc hes (ih _ _ _ _ ha) (ih _ _ _ _ he) (chk_rm hrl)
      · cases h
    · cases h

/-- The rules of the bit-vectors of a width are sound where the check of the operands is. -/
theorem bvWArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : bvWArm rec Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold bvWArm at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      exact .weaken (.bvLitW (bitsOk_spec hb)) hk
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      exact .weaken (.bvSignedLitW (bitsOk_spec hb)) hk
    · cases h
  · split at h
    · next o a b o' a' b'' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next b' w hn =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hk, ha⟩, hb⟩ := h
        obtain ⟨n, rfl, hu⟩ := neutralOf_spec hn
        rw [binOf_spec he, binOf_spec he']
        exact .weaken (.binW o (ih _ _ _ _ ha) (.neutral o hu (ih _ _ _ _ hb))) hk
      · cases h
    · cases h
  · split at h
    · next o a b e'' he =>
      split at h
      · next o' a' b'' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · next b' w hn =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hk, ha⟩, hb⟩ := h
          obtain ⟨n, rfl, hu⟩ := neutralOf_spec hn
          rw [binOf_spec he, binOf_spec he'']
          exact .weaken (.binSignedW o (ih _ _ _ _ ha) (.neutralSigned o hu (ih _ _ _ _ hb))) hk
        · cases h
      · cases h
    · cases h
  · split at h
    · next w o a b o' a' b' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      rw [binOf_spec he, binOf_spec he']
      exact .binW o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
    · cases h
  · split at h
    · next w o a b e'' he =>
      split at h
      · next o' a' b' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ha⟩, hb⟩ := h
        rw [binOf_spec he, binOf_spec he'']
        exact .binSignedW o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
      · cases h
    · cases h
  · split at h
    · next o a o' a' sv v he he' hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next su u hu =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hw, hk⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he']
        exact .weaken (.unW o hw (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next o a e'' he =>
      split at h
      · next o' a' su u he'' hu =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, ho⟩, hk⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he'']
        exact .weaken (.unSignedW o ho (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next a v a' v' =>
      split at h
      · next su u hu =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hv0⟩, hvu⟩, hk⟩, ha⟩ := h
        exact .weaken (.narrowSignedW (ih _ _ _ _ ha) hv0 hvu) hk
      · cases h
    · cases h
  · split at h
    · exact .pullIte (ih _ _ _ _ h)
    · cases h

/-- Conjunctions and disjunctions of propositions whose operands are lowered to those at the
same positions. -/
theorem lowers_propConn {S : LSig} {Γ : Id → Option (Expr × LK)} :
    ∀ {es es' : List Expr}, es.length = es'.length →
      (∀ p ∈ es.zip es', Lowers S Γ p.1 p.2 (propK p.1)) →
      Lowers S Γ (.PropAnd es) (.PropAnd es') .any ∧ Lowers S Γ (.PropOr es) (.PropOr es') .any
  | [], [], _, _ => ⟨.propAndNil, .propOrNil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: es, a' :: es', hl, h => by
    have ha := h (a, a') (by simp)
    have hr := lowers_propConn (es := es) (es' := es') (by simpa using hl)
      fun p hp => h p (by simp [hp])
    exact ⟨.propAndCons ha hr.1, .propOrCons ha hr.2⟩

theorem inlineArm_sound {S : LSig} {n : Nat} {Γ : Id → Option (Expr × LK)} {k : LK} {f : Id}
    {tps : List Ty} {es : List Expr} {e' : Expr}
    (ih : ∀ S Γ' a a' k', lowersCheck S n Γ' a a' k' = true → Lowers S Γ' a a' k')
    (h : inlineArm S (lowersCheck S n) (lowersCheck (S.at (S.inlEnv S.tenv f tps)) n) Γ k f es e'
      = true) :
    Lowers S Γ (.FunctionInvocation f tps es) e' k := by
  unfold inlineArm at h
  split at h
  · next ps b hi =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases Bool.or_eq_true_iff.mp h.2 with h2 | h2
    · obtain ⟨h3, h2⟩ := Bool.and_eq_true_iff.mp h2
      exact .inline hi h.1 (ih _ _ _ _ _ h2) (chk_args h3)
    · obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
      obtain ⟨st, b0, hs1, hs2⟩ := strict_args (ih _ _ · _ _) h3
      refine .inlineArgs (A := fun p => ((ps.zip es).lookup p).getD .Error) hi h.1
        ?_ ?_ (ih _ _ _ _ _ (Bool.and_eq_true_iff.mp h2).2) hs1 hs2
      · intro p a' ka hp
        obtain ⟨a, ha, -⟩ := argLows_spec hp
        rw [ha]; rfl
      · intro p a' ka hp
        obtain ⟨a, ha, hc⟩ := argLows_spec hp
        rw [ha]; exact ih _ _ _ _ _ hc
  · cases h

theorem adtInvLetArm_sound {S : LSig} {Γ : Id → Option (Expr × LK)}
    {chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {args : List Expr → List Expr → List LK → Bool} {k : LK} {c : Id} {tps : List Ty}
    {es : List Expr} {e' : Expr} {n : Nat}
    (hchk : ∀ Γ' a a' k', chk Γ' a a' k' = true → Lowers S Γ' a a' k')
    (hargs : ∀ es es' ks, args es es' ks = true → Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
    (h : adtInvLetArm S chk (lowersCheck S.invB n) args k c tps es e' = true) :
    Lowers S Γ (.ADT c tps es) e' k := by
  have eB : ((S.at []).at S.tenv).invB = S.invB := by cases S; rfl
  obtain ⟨-, he⟩ := unlets_spec e'
  unfold adtInvLetArm at h
  simp only [] at h
  split at h
  · next J c' tps' vs hb =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hc, hv⟩, hlo⟩, h⟩ := h
    replace hc := ctorAtB_spec hc
    obtain ⟨hn, hlen, hf⟩ := letsOk_spec hlo
    rw [varsEq_eq hv] at hb
    rw [he, hb]
    rcases h with h | h
    · split at h
      · next s0 ks hk =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨⟨⟨hs, ha⟩, hlk⟩, hJ⟩ := h
        obtain ⟨hcl, hk⟩ := kindsAt_spec hk
        rcases hJ with hJ | hJ
        · obtain ⟨p, fields, B, I, hiv, hq, hI, hJ⟩ := invLetChk_spec hJ
          exact .weaken (.adtInvLet hc hiv hq hn hlen hlk hf hI (hchk _ _ _ _ hJ) (hargs _ _ _ ha)
            (.inr ⟨s0, rfl, hk, hcl⟩)) hs
        · obtain ⟨g, hg, ⟨hsep, hJ⟩ | ⟨hsep, hJ⟩⟩ := invCallChk_spec hJ
          · exact .weaken (.adtInvCall hc hg hsep hn hlen hlk hf (hchk _ _ _ _ hJ) (hargs _ _ _ ha)
              (.inr ⟨s0, rfl, hk, hcl⟩)) hs
          · exact .weaken (.adtInvCallB hc hg hsep hn hlen hlk hf (by rw [eB]; exact hJ)
              (hargs _ _ _ ha) (.inr ⟨s0, rfl, hk, hcl⟩)) hs
      · cases h
    · obtain ⟨⟨⟨hs, ha⟩, hlk⟩, hJ⟩ := h
      rcases hJ with hJ | hJ
      · obtain ⟨p, fields, B, I, hiv, hq, hI, hJ⟩ := invLetChk_spec hJ
        exact .weaken (.adtInvLet hc hiv hq hn hlen (by simpa using hlk) hf hI (hchk _ _ _ _ hJ)
          (hargs _ _ _ ha) (.inl ⟨rfl, subAny_map es⟩)) hs
      · obtain ⟨g, hg, ⟨hsep, hJ⟩ | ⟨hsep, hJ⟩⟩ := invCallChk_spec hJ
        · exact .weaken (.adtInvCall hc hg hsep hn hlen (by simpa using hlk) hf (hchk _ _ _ _ hJ)
            (hargs _ _ _ ha) (.inl ⟨rfl, subAny_map es⟩)) hs
        · exact .weaken (.adtInvCallB hc hg hsep hn hlen (by simpa using hlk) hf (by rw [eB]; exact hJ)
            (hargs _ _ _ ha) (.inl ⟨rfl, subAny_map es⟩)) hs
  · next J c' tps' vs hb =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hpa, hsep⟩, hc⟩, hv⟩, hlo⟩, h⟩ := h
    replace hc := ctorAtB_spec hc
    obtain ⟨hn, hlen, hf⟩ := letsOk_spec hlo
    rcases h with h | h
    · split at h
      · next s0 ks hk =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hs, hJ⟩, ha⟩, hlk⟩ := h
        obtain ⟨f, g, kp, hif, hig, hkp, rfl⟩ := invPropChk_spec hJ
        rw [varsEq_eq hv] at hb
        rw [he, hb]
        obtain ⟨hcl, hk⟩ := kindsAt_spec hk
        exact .weaken (.adtInvProp (S := S.at []) hc hif hig hkp hsep hpa hn hlen hlk hf (hargs _ _ _ ha)
          (.inr ⟨s0, rfl, hk, hcl⟩)) hs
      · cases h
    · obtain ⟨⟨⟨hs, hJ⟩, ha⟩, hlk⟩ := h
      obtain ⟨f, g, kp, hif, hig, hkp, rfl⟩ := invPropChk_spec hJ
      rw [varsEq_eq hv] at hb
      rw [he, hb]
      exact .weaken (.adtInvProp (S := S.at []) hc hif hig hkp hsep hpa hn hlen (by simpa using hlk) hf
        (hargs _ _ _ ha) (.inl ⟨rfl, subAny_map es⟩)) hs
  · cases h

theorem unintRefLetArm_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {n : Nat}
    {args : List Expr → List Expr → List LK → Bool} {k : LK} {f : Id} {tps : List Ty}
    {es : List Expr} {e' : Expr}
    (hargs : ∀ es es' ks, args es es' ks = true → Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
    (h : unintRefLetArm S (lowersCheck S.base n) args k f tps es e' = true) :
    Lowers S Γ (.UninterpretedCall f tps es) e' k := by
  obtain ⟨-, he⟩ := unlets_spec e'
  unfold unintRefLetArm at h
  simp only [] at h
  split at h
  · next p' r1 r' rys g tpsg c' vs res hb h1 h2 =>
    split at h
    · next θ c g' ks k0 hu hg =>
      obtain ⟨hu, htt, hte⟩ := unintOf_spec hu
      split at h
      rotate_left
      · cases h
      next xs r pred hr =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hn⟩, hs⟩, rfl⟩, hv⟩, hr'⟩, hlo⟩, ha⟩, hpq⟩, hp⟩ := h
      replace hpq := (Bool.not_eq_true' _).mp hpq
      obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
      obtain ⟨hnd, hlen, hf⟩ := letsOk_spec hlo
      have e1 : (unlets e').1 = rys.reverse ++ [r1] := by
        rw [← List.reverse_reverse (unlets e').1, h1]; simp
      have e2 : (unlets e').2.1 =
          res.reverse ++ [.FunctionInvocation g' tpsg (.FunctionInvocation c tpc [] :: vs)] := by
        rw [← List.reverse_reverse (unlets e').2.1, h2]; simp
      rw [he, hb, e1, e2, lets_append _ _ _ hlen, varsEq_eq hv]
      split at hp
      · next q hq =>
        have hy := List.nodup_cons.mpr ⟨by simpa using hr', hnd⟩
        obtain ⟨p0, hp0, hto⟩ := typedRefB_spec hp
        rcases underGuard_spec hq with ⟨hug, rfl⟩ | ⟨ts, hug, rfl⟩
        · exact .weaken (.unintRefLet hu htt hte hg hr hpq (hargs _ _ _ ha) hy hlen hf hp0 hug hto) hs
        · exact .weaken (.unintRefGuardLet hu htt hte hg hr hpq (hargs _ _ _ ha) hy hlen hf hp0 hug hto) hs
      · cases hp
    · cases h
  · next p' r1 r' rys g tpsg c' vs res hb h1 h2 =>
    split at h
    · next θ c g' ks k0 hu hg =>
      obtain ⟨hu, htt, hte⟩ := unintOf_spec hu
      split at h
      rotate_left
      · cases h
      next xs r pred hr =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hn⟩, hs⟩, rfl⟩, hv⟩, hr'⟩, hlo⟩, ha⟩, hpq⟩, hp⟩ := h
      obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
      obtain ⟨hnd, hlen, hf⟩ := letsOk_spec hlo
      have e1 : (unlets e').1 = rys.reverse ++ [r1] := by
        rw [← List.reverse_reverse (unlets e').1, h1]; simp
      have e2 : (unlets e').2.1 =
          res.reverse ++ [.FunctionInvocation g' tpsg (.FunctionInvocation c tpc [] :: vs)] := by
        rw [← List.reverse_reverse (unlets e').2.1, h2]; simp
      rw [he, hb, e1, e2, lets_append _ _ _ hlen, varsEq_eq hv]
      split at hp
      · next q hq =>
        have hy := List.nodup_cons.mpr ⟨by simpa using hr', hnd⟩
        obtain rfl := underGuardP_guarded hq
        exact .weaken (.unintRefPropLet hu htt hte hg hr hpq (hargs _ _ _ ha) hy hlen hf hp) hs
      · cases hp
    · cases h
  · cases h

theorem mapLetArm_sound {S : LSig} {Γ : Id → Option (Expr × LK)}
    {chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {args : List Expr → List Expr → List LK → Bool} {k : LK} {ps : List ExprPair} {d : Expr}
    {K V : Ty} {e' : Expr}
    (hchk : ∀ Γ' a a' k', chk Γ' a a' k' = true → Lowers S Γ' a a' k')
    (hargs : ∀ es es' ks, args es es' ks = true → Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
    (h : mapLetArm S chk Γ args k ps d K V e' = true) : Lowers S Γ (.FiniteMap ps d K V) e' k := by
  obtain ⟨-, he⟩ := unlets_spec e'
  unfold mapLetArm at h
  simp only [] at h
  split at h
  · next kk w z rws hK hr =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hlo, hw⟩, hok⟩, ha⟩, hkf⟩, hb⟩ := h
    obtain ⟨hnd, hlen, hf⟩ := letsOk_spec hlo
    have e1 : (unlets e').1 = rws.reverse ++ [z] := by
      rw [← List.reverse_reverse (unlets e').1, hr]; simp
    rw [e1] at hnd hlen hf hb
    rw [he, e1]
    exact .finiteMapLet hok (fun x y hm => hchk _ _ _ _ (hkf x (mem_pairKeys hm))) hnd hlen
      (by simp [pairKs_length]; omega) (by simpa using hw) hf (hargs _ _ _ ha) (hchk _ _ _ _ hb)
  · cases h

theorem setLetArm_sound {S : LSig} {Γ : Id → Option (Expr × LK)}
    {chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {args : List Expr → List Expr → List LK → Bool} {k : LK} {t e' : Expr}
    (hchk : ∀ Γ' a a' k', chk Γ' a a' k' = true → Lowers S Γ' a a' k')
    (hargs : ∀ es es' ks, args es es' ks = true → Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
    (h : setLetArm S chk Γ args k t e' = true) : Lowers S Γ t e' k := by
  obtain ⟨-, he⟩ := unlets_spec e'
  unfold setLetArm at h
  simp only [] at h
  split at h
  · next es el hs _ =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hlo, hle⟩, hok⟩, ha⟩, hef⟩, hb⟩ := h
    obtain ⟨hnd, hlen, hf⟩ := letsOk_spec hlo
    rw [he]
    exact .setLet hok hs (fun x hx => hchk _ _ _ _ (hef x hx)) hnd hlen
      (by simp [hle]) hf (hargs _ _ _ ha) (hchk _ _ _ _ hb)
  · cases h

theorem at_asLam {S : LSig} {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} : ∀ {n : Nat} {e : Expr},
    (S.at Θ).asLam Γ n e = S.asLam Γ n e
  | 0, e => by unfold LSig.asLam; cases e <;> first | rfl | (rename_i a _; cases a <;> rfl)
  | n + 1, e => by
    have ih : (S.at Θ).asLam Γ n = S.asLam Γ n := funext fun _ => at_asLam
    unfold LSig.asLam
    cases e <;> try rfl
    next a f =>
    cases a <;> try rfl
    next c tps as =>
    change (match S.selAt Γ c tps as f with
      | some a => (S.at Θ).asLam Γ n a
      | none => none) = _
    rw [ih]
    rfl

theorem at_trueB {S : LSig} {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} : ∀ {n : Nat} {e : Expr},
    (S.at Θ).trueB Γ n e = S.trueB Γ n e
  | 0, e => by unfold LSig.trueB; simp only [at_asLam]; cases e <;> rfl
  | n + 1, e => by
    have ih : (S.at Θ).trueB Γ n = S.trueB Γ n := funext fun _ => at_trueB
    unfold LSig.trueB
    simp only [at_asLam]
    cases e <;> try rfl
    next es =>
    change es.all ((S.at Θ).trueB Γ n) = _
    rw [ih]

/-- What `ctorArm` accepts is lowered. -/
theorem ctorArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : ctorArm S rec Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold ctorArm at h
  split at h
  · split at h
    · next hs => exact .selCtor hs (ih _ _ _ _ h)
    · cases h
  · simp only [Bool.and_eq_true] at h
    exact .weaken (.impTrue (at_trueB.trans h.1.2) (ih _ _ _ _ h.2)) h.1.1
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hsk, h⟩ := h
    split at h
    · next j c a hf =>
      split at h
      · next es he =>
        obtain ⟨i, -, h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hc, ha⟩ := h
        obtain rfl := junctOf_eq he
        refine .weaken ?_ hsk
        rw [← List.take_append_drop i es]
        rcases ha with ha | ⟨hb, ha⟩
        · exact .iteJunct hf (.inl rfl) (unspread_spec _ _) (unspread_spec _ _)
            (ih _ _ _ _ hc) (ih _ _ _ _ ha)
        · exact .iteJunct hf (.inr ⟨hb, rfl⟩) (unspread_spec _ _) (unspread_spec _ _)
            (ih _ _ _ _ hc) (ih _ _ _ _ ha)
      · cases h
    · cases h
  · cases h

theorem bvIntArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : bvIntArm rec Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold bvIntArm at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hs, ha⟩ := h
    split at ha
    · next a' w hw =>
      rw [signedIntOf_spec hw]
      exact .weaken (.bv2intSigned (ih _ _ _ _ ha)) hs
    · cases ha
  · cases h

theorem lemmaArm_sound {S : LSig} {chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (hchk : ∀ Γ e e' k, chk Γ e e' k = true → Lowers S Γ e e' k)
    (h : lemmaArm S chk Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold lemmaArm at h
  split at h
  · split at h
    · next hl =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨hpa, ⟨rfl, hfr⟩, ha⟩, hb⟩ := h
      exact .lemmaAssume hpa hl hfr (hchk _ _ _ _ ha) (hchk _ _ _ _ hb)
    · simp at h
  · cases h

theorem quotInvChk_sound {S : LSig} {chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {Γ : Id → Option (Expr × LK)} {c : Id} {tps : List Ty} {a J e1 : Expr} {l : Option (Id × Expr)} {k : LK}
    (hchk : ∀ Γ e e' k, chk Γ e e' k = true → Lowers S Γ e e' k)
    (h : quotInvChk S chk Γ c tps a l J e1 k = true) :
    Lowers S Γ (.ADT c tps [a]) (match l with
      | none => .Assume J e1
      | some (x, a') => .Let x a' (.Assume J e1)) k := by
  unfold quotInvChk at h
  split at h
  · next g tps' c' tps0 b' g0 s k0 f hq hf _ =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hnp, rfl⟩, hc⟩, hs⟩, hl⟩, hi⟩ := h
    replace hnp : S.isPartial = true → S.partInv c = true ∧ invStuckB g0 c' b' J = true := fun hp => by
      simpa [hp] using hnp
    obtain ⟨hcl, hq⟩ := absAt_spec hq
    have hi := hchk _ _ _ _ hi
    cases l with
    | none =>
      exact .weaken (.quotInv (xs := []) (es' := []) hnp hq hcl hc hf (.inl ⟨rfl, rfl, rfl⟩) hi
        (hchk _ _ _ _ hl)) hs
    | some p =>
      obtain ⟨x, a'⟩ := p
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
      obtain ⟨⟨hb, hfr⟩, ha⟩ := hl
      split at hb
      · next y =>
        cases eq_of_beq hb
        exact .weaken (.quotInv (xs := [_]) (es' := [a']) hnp hq hcl hc hf
          (.inr ⟨_, rfl, rfl, rfl, hfr⟩) hi (hchk _ _ _ _ ha)) hs
      · cases hb
  · cases h

theorem quotArm_sound {S : LSig} {chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (hchk : ∀ Γ e e' k, chk Γ e e' k = true → Lowers S Γ e e' k)
    (h : quotArm S chk Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold quotArm at h
  split at h
  · split at h
    · next hq =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, hc⟩, hni⟩, hs⟩, ha⟩ := h
      obtain ⟨hcl, hq⟩ := absAt_spec hq
      exact .weaken (.quot hq hcl hc (hchk _ _ _ _ ha) fun hp => by
        have hp : S.isPartial = true := hp
        rw [hp] at hni
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hni
        exact hni) hs
    · cases h
  · exact quotInvChk_sound (l := none) hchk h
  · exact quotInvChk_sound (l := some _) hchk h
  · obtain ⟨s0, -, h⟩ := List.any_eq_true.mp h
    split at h
    · next hr =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hs⟩, ha⟩ := h
      exact .weaken (.read hr (hchk _ _ _ _ ha)) hs
    · cases h
  · cases h

theorem guardArm_sound {S : LSig} {chk : Expr → Expr → LK → Bool} {Γ : Id → Option (Expr × LK)}
    (hchk : ∀ e e' k, chk e e' k = true → Lowers S Γ e e' k) {e g p e' : Expr} {k : LK}
    (hpf : Inox.FMono.propForm e = false) (hg : guardArm S chk Γ e g e' = true)
    (h : Lowers S Γ e e' k) (hp : Lowers S Γ e (.Assume p e') k) :
    Lowers S Γ e (.Assume (.Implies g p) e') k := by
  unfold guardArm at hg
  simp only at hg
  split at hg
  swap
  · cases hg
  next gs hm =>
  clear hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨hge, hall⟩, hat⟩ := hg
  rw [exprEq_eq _ _ _ hge]
  refine .guardTyp (ks := gs.map (·.2.2.2)) (as := gs.map (·.2.1)) hpf (fun t ht => ?_) ?_ ?_ h hp
  · obtain ⟨q, hq, he⟩ := List.mem_map.mp ht
    have := (hall q hq).1
    rw [he] at this
    exact this
  · clear hat hge
    induction gs with
    | nil => exact .tupleNil
    | cons q gs ih =>
      exact .tupleCons (hchk _ _ _ (hall q List.mem_cons_self).2)
        (ih fun q hq => hall q (List.mem_cons_of_mem _ hq))
  · rcases hat with hat | ⟨hnp, hat⟩
    · refine .inl ?_
      clear hall hge
      induction gs with
      | nil => exact .nil
      | cons q gs ih =>
        exact .cons (totalB_sound (hat q List.mem_cons_self))
          (ih fun q hq => hat q (List.mem_cons_of_mem _ hq))
    · split at hat
      · refine .inr ⟨hnp, _, _, rfl, fun a ha => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b, hb, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hat q hq)
        rw [exprEq_eq _ _ _ he]
        exact hb
      · cases hat

/-- What `uconstArm` checks of a constant under an assumption. -/
theorem uconstRef_spec {S : LSig} {chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    {f c : Id} {tps θ tpc : List Ty} {k : LK} {p' : Expr} {prop : Bool}
    (h : (match S.uconstAt f tps with
      | some (c0, g) => c0 == c && match S.apps g with
        | some ([], k0) => Sub k0 k && uconstRef S chk prop f θ k0 (.FunctionInvocation c tpc []) p'
        | _ => false
      | none => false) = true) :
    ∃ g k0, S.uconstAt f tps = some (c, g) ∧ S.apps g = some ([], k0) ∧ Sub k0 k = true ∧
      ∃ xs r pred, S.uref f θ = some (xs, r, pred) ∧ Inox.FMono.propForm pred = prop ∧
        (S.isPartial = false ∨ prop = false ∧
          strictB (fun _ _ => false) 1000 (fun _ => none) (.FunctionInvocation c tpc []) p' = true) ∧
        chk (refCtx [] [] [] r k0 (.FunctionInvocation c tpc [])) pred p' .any = true := by
  split at h
  · next c0 g hu =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next k0 hg =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hs, h⟩ := h
      unfold uconstRef at h
      split at h
      · next xs r pred hr =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
        exact ⟨g, k0, hu, hg, hs, xs, r, pred, hr, h.1.1, h.1.2, h.2⟩
      · cases h
    · cases h
  · cases h

theorem uconstArm_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    {n : Nat} (h : uconstArm S (lowersCheck S.base n) e e' k = true) : Lowers S Γ e e' k := by
  unfold uconstArm at h
  split at h
  · split at h
    · next c0 g hu =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next k0 hg =>
        obtain ⟨θ, hu, ht, hte⟩ := uconstAt_spec hu
        exact .weaken (.uconst hu ht hte hg) h
      · cases h
    · cases h
  · obtain ⟨g, k0, hu, hg, hs, xs, r, pred, hr, hq, hst, hp⟩ := uconstRef_spec h
    obtain ⟨hu, ht, hte⟩ := uconstAt_at hu
    exact .weaken (.uconstRef hu ht hte hg hr (by simpa using hq) hp fun h =>
      (hst.resolve_left (by simp [LSig.at] at h; simp [h])).2) hs
  · obtain ⟨g, k0, hu, hg, hs, xs, r, pred, hr, hq, hst, hp⟩ := uconstRef_spec h
    obtain ⟨hu, ht, hte⟩ := uconstAt_at hu
    exact .weaken (.uconstRefProp hu ht hte hg hr (by simpa using hq) hp
      (hst.resolve_right fun h => by simp at h)) hs
  · cases h

theorem lowers_sound (S : LSig) : ∀ n : Nat,
    (∀ Γ e e' k, lowersCheck S n Γ e e' k = true → Lowers S Γ e e' k) ∧
    (∀ Γ es es', lowersAll S n Γ es es' = true →
      Lowers S Γ (.And es) (.And es') .prim ∧ Lowers S Γ (.Or es) (.Or es') .prim) ∧
    (∀ Γ es es' ks, lowersArgs S n Γ es es' ks = true →
      Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
  | 0 => ⟨fun _ _ _ _ h => by (unfold lowersCheck at h; cases h),
      fun _ _ _ h => by (unfold lowersAll at h; cases h),
      fun _ _ _ _ h => by (unfold lowersArgs at h; cases h)⟩
  | n + 1 => by
    have ihS := fun S => (lowers_sound S n).1
    obtain ⟨ih, iha, ihs⟩ := lowers_sound S n
    refine ⟨fun Γ e e' k h => ?_, fun Γ es es' h => ?_, fun Γ es es' ks h => ?_⟩
    · unfold lowersCheck at h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      swap
      · split at h
        · next hk =>
          obtain ⟨hp, rfl⟩ := known?_spec hk
          exact .known hp (ih _ _ _ _ h)
        · cases h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      swap
      · split at h
        · simp only [Bool.and_eq_true] at h
          exact .sbvOf (ih _ _ _ _ h.2)
        · cases h
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
        Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
      rotate_left
      · exact quotArm_sound ih h
      · exact bvIntArm_sound ih h
      · exact lemmaArm_sound ih h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, hh⟩, ha⟩ := h
          exact .weaken (.notNot hh (ih _ _ _ _ ha)) hs
        · cases h
      · exact ctorArm_sound ih h
      · exact uconstArm_sound h
      rotate_right
      · split at h
        · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true] at h
          obtain ⟨⟨hp, (⟨kk, hk, hx⟩ | ⟨y, -, hy⟩) | hr⟩, he⟩ := h
          · rcases hx with hx | hx
            · exact .valTyp hp hk (ih _ _ _ _ hx) (ih _ _ _ _ he)
            · split at hx
              · exact .appTyp hk (ih _ _ _ _ hx) (ih _ _ _ _ he)
              · cases hx
          · split at hy
            · next y' ky hΓy =>
              simp only [Bool.and_eq_true, List.any_eq_true] at hy
              obtain ⟨hxe, kk, hk, hkk⟩ := hy
              obtain rfl := exprEq_eq _ _ _ hxe
              obtain rfl := LK.eqB_eq _ _ hkk
              exact .varTyp hp hΓy hk (ih _ _ _ _ he)
            · cases hy
          · split at hr
            · split at hr
              · next hg =>
                simp only [Bool.and_eq_true] at hr
                obtain ⟨⟨ht, hf⟩, ha⟩ := hr
                exact .appResTyp hg ht (ih _ _ _ _ hf) (ihs _ _ _ _ ha)
                  (.app (ih _ _ _ _ hf) hg (ihs _ _ _ _ ha)) (ih _ _ _ _ he)
              · cases hr
            · cases hr
        · next g p e0 =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          obtain ⟨⟨⟨hpf, hg⟩, he⟩, hp⟩ := h
          exact guardArm_sound (ih Γ) hpf hg (ih _ _ _ _ he) (ih _ _ _ _ hp)
        · cases h
      · simp only [Bool.and_eq_true, Option.any_eq_true] at h
        obtain ⟨⟨k', hk, he⟩, h⟩ := h
        rw [← LK.eqB_eq _ _ he]
        exact .shape (ih _ _ _ _ h) hk
      split at h
      · exact .error _ _ (chk_error h)
      · split at h
        · next hx =>
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨he, hs⟩ := h
            rw [← exprEq_eq _ _ _ he]
            exact .weaken (.var hx) hs
          · split at h
            · simp only [Bool.and_eq_true] at h
              obtain ⟨he, hs⟩ := h
              rw [← exprEq_eq _ _ _ he]
              exact .weaken (.ofSbv (.var hx)) hs
            · cases h
        · cases h
      · rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
        rcases h with (((h | h) | h) | h) | h
        rotate_right 2
        · rw [Bool.and_eq_true] at h
          obtain ⟨-, h⟩ := h
          split at h
          · split at h
            · next b' hs =>
              simp only [Bool.and_eq_true, List.any_eq_true] at h
              obtain ⟨⟨-, y', -, s, hs1, hy⟩, hb⟩ := h
              obtain ⟨-, hc⟩ := List.mem_filter.mp hs1
              split at hc
              · simp only [List.any_eq_true, Bool.and_eq_true] at hc
                obtain ⟨_, -, g, -, hfg, hst⟩ := hc
                exact .letSib hs (ih _ _ _ _ hy) hfg hst (ih _ _ _ _ hb)
              · cases hc
            · cases h
          · cases h
        · split at h
          · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
            obtain ⟨⟨-, hx⟩, ka, -, ha, hb⟩ := h
            exact .letSeq hx (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · cases h
        rotate_right
        · rw [Bool.and_eq_true] at h
          obtain ⟨-, h⟩ := h
          split at h
          · rw [Bool.and_eq_true] at h
            exact .letSubst ‹_› (ih _ _ _ _ h.2) fun _ => .inr ⟨_, h.1⟩
          · cases h
        · split at h
          · split at h
            · split at h
              · next hl =>
                simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
                obtain ⟨⟨⟨⟨hs, rfl⟩, hv⟩, hT⟩, ha⟩ := h
                exact .weaken (.lamLet (S := S.at []) (LSig.lamOf_spec hl) (capsEq_spec (S := S) hv) ha
                  fun (hp : S.strict = true) => letsTotalB_sound (by simpa [hp] using hT)) hs
              · cases h
            · cases h
          · rw [Bool.and_eq_true] at h
            obtain ⟨hl, h⟩ := h
            split at h
            · refine .letSubst ‹_› (ih _ _ _ _ h) fun _ => .inl ?_
              split at hl
              · exact .lambda _ _
              · cases hl
            · cases h
        · rw [Bool.and_eq_true] at h
          obtain ⟨ht, h⟩ := h
          have ht := chk_total ht
          rcases Bool.or_eq_true_iff.mp h with h | h
          · split at h
            · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
              rcases h with ((((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨⟨-, ha⟩, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩) | h
              · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb) ht
              · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb) ht
              · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb) ht
              · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb) ht
              · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb) ht
              · split at h
                · simp only [Bool.and_eq_true] at h
                  exact .letIn (ih _ _ _ _ h.1) (ih _ _ _ _ h.2) ht
                · cases h
            · exact .letDrop (ih _ _ _ _ h) ht
          · rw [Bool.and_eq_true] at h
            obtain ⟨-, h⟩ := h
            split at h
            · exact .letSubst ‹_› (ih _ _ _ _ h) fun hp => .inl (ht hp)
            · cases h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hs⟩ := h
        exact .weaken (.int _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hs⟩ := h
        exact .weaken (.bool _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hs⟩ := h
        exact .weaken (.frac _ _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h0⟩, h1⟩, hs⟩ := h
        exact .weaken (.charLit ⟨h0, h1⟩) hs
      · exact .weaken .unitLit h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩ := h
          exact .weaken (.bvLit _ _ _) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
          obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hs⟩ := h
          exact .weaken (.bvSignedLit _ _) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.toUnsigned (ih _ _ _ _ ha)) hs
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨hs, ha⟩ := h
          split at ha
          · exact .weaken (.toSigned _ (ih _ _ _ _ ha)) hs
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
            exact .weaken (.toSigned 0 (by
              rw [show sK (S.at []) 0 = sK S 0 from rfl]
              unfold sK; simp only [ha.1]; exact ih _ _ _ _ ha.2)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hp, hs⟩, ha⟩ := h
          split at ha
          · next w hw =>
            exact .weaken (.toSigned w (by
              rw [show sK (S.at []) w = sK S w from rfl]
              unfold sK; rw [ite_eq_left hp]; exact .bvTyped (ih _ _ _ _ ha) hw)) hs
          · cases ha
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.bv2int (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hs⟩, ha⟩ := h
        exact .weaken (.int2bv _ _ (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩, ha⟩ := h
        exact .weaken (.int2bvSigned _ (ih _ _ _ _ ha)) hs
      · rw [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, hs⟩ := h
          exact .weaken (.strLit _) hs
        · exact strArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · rw [Bool.or_eq_true] at h
        rcases h with h | h
        rotate_left
        · exact strArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hm
            obtain ⟨rfl, hb⟩ := hm
            exact .weaken (.concatNil (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.strConcat (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.strLen (ih _ _ _ _ ha)) hs
      · rw [Bool.or_eq_true] at h
        rcases h with h | h
        rotate_left
        · exact strArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs, ha⟩, hb⟩, hc⟩ := h
        exact .weaken (.substr (ih _ _ _ _ ha) (ih _ _ _ _ hb) (ih _ _ _ _ hc)) hs
      · simp only [Bool.or_eq_true] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hm
            obtain ⟨⟨rfl, hd⟩, hb⟩ := hm
            exact .weaken (.plusZeroReal hd (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            obtain ⟨rfl, hb⟩ := hm
            exact .weaken (.plusZero (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.plusInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.plus (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .weaken (.ratBin (.plus (.weaken ha (sub_opK_of_prim S rfl)) (.weaken hb (sub_opK_of_prim S rfl))) rfl ha hb) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.minusInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.minus (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .weaken (.ratBin (.minus (.weaken ha (sub_opK_of_prim S rfl)) (.weaken hb (sub_opK_of_prim S rfl))) rfl ha hb) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hm
            obtain ⟨⟨rfl, hd⟩, hb⟩ := hm
            exact .weaken (.timesOneReal hd (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            obtain ⟨rfl, hb⟩ := hm
            exact .weaken (.timesOne (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.timesInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.times (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .weaken (.ratBin (.times (.weaken ha (sub_opK_of_prim S rfl)) (.weaken hb (sub_opK_of_prim S rfl))) rfl ha hb) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.uminusInt (ih _ _ _ _ h.2)) h.1
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.uminus (ih _ _ _ _ h.2)) h.1
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.ratNeg (ih _ _ _ _ h.2)) h.1
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with (⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩) | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.divInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.div (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .weaken (.ratBin (.div (.weaken ha (sub_opK_of_prim S rfl)) (.weaken hb (sub_opK_of_prim S rfl))) rfl ha hb) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.remInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.rem (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.modInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.mod (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.lt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.gt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.le (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.ge (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with (⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩) | ⟨hs, h⟩
        · exact .weaken (.eq (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.eqSigned (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqKept h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
          · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.not (ih _ _ _ _ ha)) hs
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ht⟩, hb⟩
        · exact .weaken (.implies (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · rw [isTrueLit_eq ht]
          exact .weaken (.implTrue (ih _ _ _ _ hb)) hs
      · rw [Bool.or_eq_true] at h
        rcases h with h | hg
        swap
        · split at hg
          · next ys _ =>
            simp only [Bool.and_eq_true] at hg
            exact .andGroup ys.length (ih _ _ _ _ hg.2)
          · cases hg
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hs, ha | ha⟩ := h
        · exact .weaken (iha _ _ _ ha).1 hs
        · split at ha
          · simp only [Bool.and_eq_true] at ha
            obtain ⟨⟨h1, h2⟩, h3⟩ := ha
            exact .weaken (.andGuard (ih _ _ _ _ h1) (ih _ _ _ _ h2) (ih _ _ _ _ h3)) hs
          · cases ha
      · rw [Bool.or_eq_true, Bool.or_eq_true] at h
        rcases h with (h | hl) | hg
        rotate_left
        · split at hl
          · simp only [Bool.and_eq_true, List.any_eq_true] at hl
            obtain ⟨⟨he, s, -, hf, hy⟩, hb⟩ := hl
            obtain rfl := exprEq_eq _ _ _ he
            split at hb
            · exact .orGuardLet (ih _ _ _ _ hy) hf ‹_› (ih _ _ _ _ hb)
            · cases hb
          · cases hl
        · split at hg
          · next ys _ =>
            simp only [Bool.and_eq_true] at hg
            exact .orGroup ys.length (ih _ _ _ _ hg.2)
          · cases hg
        simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (iha _ _ _ ha).2 hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨⟨hc, hb⟩, ha | ha⟩ := h
        · exact .ite (ih _ _ _ _ hc) (ih _ _ _ _ ha) (ih _ _ _ _ hb)
        · split at ha
          · exact .iteVar (ih _ _ _ _ hc) (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · cases ha
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        rcases h with ⟨hp, ha⟩ | ⟨hnp, ha⟩
        · exact .assume (ih _ _ _ _ hp) (ih _ _ _ _ ha)
        · exact .dropAssume hnp (ih _ _ _ _ ha)
      · rcases Bool.or_eq_true_iff.mp h with h | h
        swap
        · exact inlineArm_sound ihS h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · split at h
          · next hf =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨rfl, hs⟩, ha⟩ := h
            obtain ⟨o, ho, hi⟩ := funAt_spec hf
            exact .weaken (.call ho hi (ihs _ _ _ _ ha)) hs
          · cases h
        · split at h
          · next hf =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨rfl, hs⟩, ha⟩ := h
            exact .weaken (.callG hf (ihs _ _ _ _ ha)) hs
          · cases h
      · split at h
        · next ks k0 hg =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hf, hs⟩, ha⟩ := h
          exact .weaken (.app (ih _ _ _ _ hf) hg (ihs _ _ _ _ ha)) hs
        · split at h
          · rw [Bool.and_eq_true] at h
            exact .beta (Bool.and_eq_true_iff.1 h.1).1 (ih _ _ _ _ h.2) (chk_beta (Bool.and_eq_true_iff.1 h.1).2).1
              (chk_beta (Bool.and_eq_true_iff.1 h.1).2).2
          · split at h
            · next ps b hf =>
              rw [Bool.and_eq_true, Bool.and_eq_true] at h
              exact .betaInl hf h.1.1 (ihS _ _ _ _ _ h.2) (chk_beta h.1.2).1 (chk_beta h.1.2).2
            · cases h
          · cases h
      · split at h
        · split at h
          · next ks k0 hg =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨hn, hf⟩, hs⟩, ha⟩ := h
            exact .weaken (.appFn (ih _ _ _ _ hf) hg hn (ihs _ _ _ _ ha)) hs
          · cases h
        · cases h
      · rw [Bool.and_eq_true] at h
        exact .beta (Bool.and_eq_true_iff.1 h.1).1 (ih _ _ _ _ h.2) (chk_beta (Bool.and_eq_true_iff.1 h.1).2).1
          (chk_beta (Bool.and_eq_true_iff.1 h.1).2).2
      · split at h
        · next ps b hf =>
          rw [Bool.and_eq_true, Bool.and_eq_true] at h
          exact .betaInl hf h.1.1 (ihS _ _ _ _ _ h.2) (chk_beta h.1.2).1 (chk_beta h.1.2).2
        · cases h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · split at h
          · next c g' ks k0 hu hg =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
            obtain ⟨⟨⟨⟨rfl, rfl⟩, hn⟩, hs⟩, ha⟩ := h
            obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
            exact .weaken (.unint hu hg (ihs _ _ _ _ ha)) hs
          · cases h
        · split at h
          · next c g' ks k0 hu hg =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨rfl, hn⟩, hs⟩, ha⟩ := h
            obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
            obtain ⟨θ, hu, ht, hte⟩ := unintAt_spec hu
            exact .weaken (.unintT hu ht hte hg (ihs _ _ _ _ ha)) hs
          · cases h
      · rw [Bool.or_eq_true, Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · split at h
          · split at h
            · next θ c g' ks k0 hu hg =>
              obtain ⟨hu, htt, hte⟩ := unintOf_spec hu
              split at h
              rotate_left
              · cases h
              next xs r pred hr =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨⟨⟨rfl, hn⟩, hs⟩, ha⟩, hpq⟩, hp⟩ := h
              replace hpq := (Bool.not_eq_true' _).mp hpq
              obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
              rcases Bool.or_eq_true_iff.mp hp with hq1 | hp
              · obtain ⟨hq2, hnp⟩ := Bool.and_eq_true_iff.mp hq1
                split at hq2
                · next q hq =>
                  rcases underGuard_spec hq with ⟨hug, rfl⟩ | ⟨ts, hug, rfl⟩
                  · exact .weaken (.unintRef hu htt hte hg hr hpq (ihs _ _ _ _ ha) hq2 (by simpa [LSig.at] using hnp)
                      hug) hs
                  · exact .weaken (.unintRefGuard hu htt hte hg hr hpq (ihs _ _ _ _ ha) hq2
                      (by simpa [LSig.at] using hnp) hug) hs
                · cases hq2
              · obtain ⟨hgd, hp2⟩ := Bool.and_eq_true_iff.mp hp
                have hgd' := chk_free hgd
                split at hp2
                · next hq0 _ =>
                  obtain rfl := underGuard_guarded hq0
                  simp only [Bool.and_eq_true, beq_iff_eq] at hp2
                  obtain ⟨⟨⟨⟨rfl, rfl⟩, hn2⟩, ha2⟩, hq⟩ := hp2
                  obtain ⟨tpc2, rfl⟩ := nullaryOf_spec hn2
                  rcases Bool.or_eq_true_iff.mp hq with hq | hq
                  · exact .weaken (.unintRefTyp hu htt hte hg hr hpq ‹_› (ihs _ _ _ _ ha)
                      (ihs _ _ _ _ ha2) (.inl hq) (fun h => (hgd' h).1)
                      (fun h p hp => ih _ _ _ _ ((hgd' h).2 p hp).1)
                      (fun h p hp => totalB_sound ((hgd' h).2 p hp).2)) hs
                  · split at hq
                    · exact .weaken (.unintRefTyp hu htt hte hg hr hpq ‹_› (ihs _ _ _ _ ha)
                        (ihs _ _ _ _ ha2) (.inr ⟨_, rfl, hq⟩) (fun h => (hgd' h).1)
                        (fun h p hp => ih _ _ _ _ ((hgd' h).2 p hp).1)
                        (fun h p hp => totalB_sound ((hgd' h).2 p hp).2)) hs
                    · cases hq
                · cases hp2
            · cases h
          · cases h
        · split at h
          · next hu =>
            obtain ⟨hu, htt, hte⟩ := unintOf_spec hu
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨ht, hn⟩, he⟩ := h
            obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
            exact .unintTyp hu htt hte ht (ih _ _ _ _ he)
          · cases h
        · split at h
          · next θ c g' hu =>
            obtain ⟨hu, htt, hte⟩ := unintOf_spec hu
            split at h
            · next t tpt g tps' c' es2 heq =>
              split at h
              · next ks _ _ hg hq =>
                have hpg := underGuard_guarded hq
                rw [underGuard_eq_body hq, heq] at hpg
                simp only [Bool.and_eq_true, beq_iff_eq] at h
                obtain ⟨⟨⟨⟨⟨hguard, ht⟩, rfl⟩, hn⟩, ha⟩, he⟩ := h
                obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
                rw [hpg]
                refine .unintRes hu htt hte hg ht (ihs _ _ _ _ ha) (ih _ _ _ _ he)
                  (fun ts hug u hu' => ?_) (fun ts hug hp => ?_)
                  (fun ts hug hp p hp' => ?_) (fun ts hug hp p hp' => ?_)
                · dsimp only [LSig.at] at hug
                  rw [hug] at hguard
                  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hguard).1 (some u) hu'
                · dsimp only [LSig.at] at hug hp
                  rw [hug] at hguard
                  exact (chk_free (Bool.and_eq_true_iff.mp hguard).2 hp).1
                · dsimp only [LSig.at] at hug hp
                  rw [hug] at hguard
                  exact ih _ _ _ _ ((chk_free (Bool.and_eq_true_iff.mp hguard).2 hp).2 p hp').1
                · dsimp only [LSig.at] at hug hp
                  rw [hug] at hguard
                  exact totalB_sound ((chk_free (Bool.and_eq_true_iff.mp hguard).2 hp).2 p hp').2
              · cases h
            · cases h
          · cases h
      · split at h
        · next θ c g' ks k0 hu hg =>
          obtain ⟨hu, htt, hte⟩ := unintOf_spec hu
          split at h
          · next xs r pred hr =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨⟨⟨⟨hnp, rfl⟩, hn⟩, hs⟩, ha⟩, hpq⟩, hp⟩ := h
            obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
            split at hp
            · next q hq =>
              obtain rfl := underGuardP_guarded hq
              exact .weaken (.unintRefProp hu htt hte hg hr hpq (ihs _ _ _ _ ha) hp
                (by simpa [LSig.at] using hnp)) hs
            · cases hp
          · cases h
        · cases h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · exact inlineArm_sound ihS h
        · split at h
          · simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨rfl, hs⟩, ha⟩ := h
            obtain ⟨o, ho, hi⟩ := funAt_spec ‹S.funAt _ _ = some _›
            exact .weaken (.ofSbv (.call ho hi (ihs _ _ _ _ ha))) hs
          · cases h
      · exact adtInvLetArm_sound (fun _ _ _ _ h => ih _ _ _ _ h) (fun _ _ _ h => ihs _ _ _ _ h) h
      · exact setLetArm_sound ih
          (fun _ _ _ h => ihs _ _ _ _ h) h
      · exact setLetArm_sound ih
          (fun _ _ _ h => ihs _ _ _ _ h) h
      · exact mapLetArm_sound ih
          (fun _ _ _ h => ihs _ _ _ _ h) h
      · exact unintRefLetArm_sound (fun _ _ _ h => ihs _ _ _ _ h) h
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨⟨hc, hni⟩, h⟩ := h
        rename_i c tps es c' _ es'
        replace hni := chk_noInv (by simpa using hni)
        rcases h with h | ⟨hs, ha⟩
        · split at h
          · next s0 ks hk =>
            simp only [Bool.and_eq_true] at h
            obtain ⟨hs, ha⟩ := h
            obtain ⟨hcl, hk⟩ := kindsAt_spec hk
            exact .weaken (.adtData (ctorAtB_spec hc) hk hcl (ihs _ _ _ _ ha)
              hni) hs
          · cases h
        · exact .weaken (.adt (ctorAtB_spec hc) (ihs _ _ _ _ ha) (subAny_map _)
            hni) hs
      · split at h
        · next p fields B hv =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨⟨⟨hc, hta⟩, hI⟩, h⟩ := h
          split at hI
          · next I hI0 =>
            simp only [Bool.and_eq_true] at hI
            obtain ⟨hq, hI⟩ := hI
            rcases h with h | ⟨hs, ha⟩
            · split at h
              · next s0 ks hk =>
                simp only [Bool.and_eq_true] at h
                obtain ⟨hs, ha⟩ := h
                obtain ⟨hcl, hk⟩ := kindsAt_spec hk
                exact .weaken (.adtInv (ctorAtB_spec hc) hv hq hI0 (ih _ _ _ _ hI) (ihs _ _ _ _ ha)
                  (.inr ⟨s0, rfl, hk, hcl⟩) (chk_args (Bool.or_eq_true _ _ ▸ hta))) hs
              · cases h
            · exact .weaken (.adtInv (ctorAtB_spec hc) hv hq hI0 (ih _ _ _ _ hI) (ihs _ _ _ _ ha)
                (.inl ⟨rfl, subAny_map _⟩) (chk_args (Bool.or_eq_true _ _ ▸ hta))) hs
          · cases hI
        · cases h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
        obtain ⟨hs, ⟨hc, ha⟩ | ⟨s0, -, hc, ha⟩⟩ := h
        · exact .weaken (.isCtor hc (ih _ _ _ _ ha)) hs
        · exact .weaken (.isCtorData hc (ih _ _ _ _ ha)) hs
      · rcases Bool.or_eq_true _ _ ▸ h with h | h
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
          obtain ⟨hqf, h⟩ := h
          replace hqf := Eq.mp (Bool.not_eq_true' _) hqf
          rcases h with ⟨s0, -, hf, h⟩ | ⟨⟨hf, hs⟩, ha⟩
          · split at h
            · next kf hk =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨hs, ha⟩ := h
              exact .weaken (.selData hf hk hqf (ih _ _ _ _ ha)) hs
            · cases h
          · exact .weaken (.sel hf hqf (ih _ _ _ _ ha)) hs
        · obtain ⟨s0, -, h⟩ := List.any_eq_true.mp h
          split at h
          · next hr =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨rfl, hs⟩, ha⟩ := h
            exact .weaken (.selRead hr (ih _ _ _ _ ha)) hs
          · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, hl⟩, h⟩ := h
        split at h
        · next ks gs hks =>
          obtain ⟨b1, hb1, h⟩ := (Option.any_eq_true _ _).mp h
          obtain ⟨hT, hq, hn⟩ := quantKs_spec hks
          rw [bodyUnder_spec hb1]
          exact .weaken (.forallQ (Bool.not_eq_true' _ ▸ hl) hT hq hn (ih _ _ _ _ h)) hs
        · cases h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        rcases h with h | ⟨hnp, ha⟩
        · exact .propAssume h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)
        · exact .dropPropAssume (.inl hnp) (ih _ _ _ _ ha)
      · simp only [Bool.and_eq_true] at h
        exact .weaken (.propNot (ih _ _ _ _ h.2)) h.1
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.propImplies (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.propEquals (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs, hc⟩, ha⟩, hb⟩ := h
        exact .weaken (.propIf (ih _ _ _ _ hc) (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨hs, hl⟩, h⟩ := h
        exact .weaken (lowers_propConn hl fun p hp => ih _ _ _ _ (h p hp)).1 hs
      · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨hs, hl⟩, h⟩ := h
        exact .weaken (lowers_propConn hl fun p hp => ih _ _ _ _ (h p hp)).2 hs
      · split at h
        · next e hi =>
          rw [Bool.and_eq_true] at h
          exact .tupleSel hi (ih _ _ _ _ h.2) (chk_sel h.1)
        · cases h
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨rfl, h⟩ := h
        rcases h with ⟨hs, ha⟩ | h
        · exact .weaken (.tupSel (ih _ _ _ _ ha)) hs
        · split at h
          · split at h
            · next k0 hk =>
              simp only [Bool.and_eq_true] at h
              exact .weaken (.tupSelK (ih _ _ _ _ h.2) hk) h.1
            · cases h
          · cases h
      · split at h
        · next c ks _ =>
          split at h
          · next fs k0 hc hk0 =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨hf, hs⟩, ha⟩ := h
            exact .weaken (.tdSel (ih _ _ _ _ ha) hc hf hk0) hs
          · cases h
        · cases h
      · split at h
        · next c ks =>
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
          obtain ⟨⟨rfl, fs, hc⟩, ha⟩ := h
          exact .tdMk (ihs _ _ _ _ ha) hc
        · cases h
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · exact .weaken (.tupAny (ihs _ _ _ _ h.2) (subAny_map _)) h.1
        · split at h
          · exact ihs _ _ _ _ h
          · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notGt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notGe (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notLt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notLe (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.notTrue (ih _ _ _ _ ha)) hs
      · exact .weaken .notAndNil h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hr⟩ := h
        exact .weaken (.notAndCons (ih _ _ _ _ ha) (ih _ _ _ _ hr)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.implOr (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs, hh⟩, hc⟩, ha⟩ := h
        exact .weaken (.iteOr hh (ih _ _ _ _ hc) (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs, hh⟩, hc⟩, hb⟩ := h
        exact .weaken (.iteOrElse hh (ih _ _ _ _ hc) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notImpl (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, h⟩ := h
        split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.member h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
        · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, h⟩ := h
        split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.subset h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          obtain ⟨hs, h | h⟩ := h
          · exact .weaken (foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h) hs
          · exact .weaken (.setAdd h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.setUnion h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.setInter h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.setDiff h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h.2) h.1
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h.2) h.1
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h.2) h.1
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.mapApply h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨hs, hok⟩, hm⟩, hx⟩, hy⟩ := h
          exact .weaken (.mapUpdated hok (ih _ _ _ _ hm) (ih _ _ _ _ hx) (ih _ _ _ _ hy)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨hg, hs⟩, ht⟩, ha⟩, hb⟩, hkk⟩, hw⟩, htab⟩ := h
          exact .weaken (.mapMerge hg hkk hw (by simpa using htab) rfl (ih _ _ _ _ ht) (ih _ _ _ _ ha)
            (ih _ _ _ _ hb)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨hg, hs⟩, hK⟩, hV⟩, hk⟩, hd⟩ := h
          exact .weaken (.constMap hg hK hV hk (ih _ _ _ _ hd)) hs
        · cases h
      · split at h
        · next x y revInit hrev =>
          split at h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨⟨⟨⟨⟨hok, hs⟩, hdt⟩, hm⟩, hx⟩, hy⟩ := h
            have hps := congrArg List.reverse hrev
            rw [List.reverse_reverse, List.reverse_cons] at hps
            rw [hps]
            exact .weaken (.finiteMapCons hok (ih _ _ _ _ hm) (ih _ _ _ _ hx) (ih _ _ _ _ hy)
              (chk_def hdt)) hs
          · cases h
        · cases h
      · split at h
        · next k0 hl =>
          simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
          obtain ⟨⟨⟨hs, ht⟩, hv⟩, ha⟩ := h
          subst ht
          exact .weaken (.lam (S := S.at []) (LSig.lamOf_spec hl) (capsEq_spec (S := S) hv) ha) hs
        · cases h
      · simp only [Bool.or_eq_true] at h
        rcases h with (((((h | h) | h) | h) | h) | h) | h
        rotate_right
        · split at h
          · next a =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
            exact .dropAssume h.1 (ih _ _ _ _ h.2)
          · next =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
            exact .dropPropAssume h.1 (ih _ _ _ _ h.2)
          · cases h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (bvArm_sound ih h.2) h.1
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
        · exact fpArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.plusZeroId (ih _ _ _ _ h.2)) h.1
          · cases h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.minusZeroNeg (ih _ _ _ _ h.2)) h.1
          · cases h
        · split at h
          · split at h
            · simp only [Bool.and_eq_true] at h
              exact .weaken (.ofSbv (ih _ _ _ _ h.2)) h.1
            · cases h
          · cases h
    · cases es with
      | nil =>
        cases es' with
        | nil => exact ⟨.andNil, .orNil⟩
        | cons _ _ => simp [lowersAll] at h
      | cons a es =>
        cases es' with
        | nil => simp [lowersAll] at h
        | cons a' es' =>
          simp only [lowersAll, Bool.and_eq_true] at h
          obtain ⟨ha, hr⟩ := h
          exact ⟨.andCons (ih _ _ _ _ ha) (iha _ _ _ hr).1,
            .orCons (ih _ _ _ _ ha) (iha _ _ _ hr).2⟩
    · cases es with
      | nil =>
        cases es' with
        | nil =>
          cases ks with
          | nil => exact .tupleNil
          | cons _ _ => simp [lowersArgs] at h
        | cons _ _ => simp [lowersArgs] at h
      | cons a es =>
        cases es' with
        | nil => simp [lowersArgs] at h
        | cons a' es' =>
          cases ks with
          | nil => simp [lowersArgs] at h
          | cons k ks =>
            simp only [lowersArgs, Bool.and_eq_true] at h
            obtain ⟨ha, hr⟩ := h
            refine .tupleCons ?_ (ihs _ _ _ _ hr)
            cases k
            case sbv w => exact .sbvOf (ih _ _ _ _ ha)
            all_goals exact ih _ _ _ _ ha

end Inox.Lowered
