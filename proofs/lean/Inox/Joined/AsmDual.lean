/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmDetermined
public import Inox.QClass
import all Inox.Semantics

@[expose] public section

/-!
# What is determined to hold doesn't fail

Consistent answers may say of a proposition that it holds and that it fails, where neither is determined. But if one is determined,
the other is determined not to be so (`dual_det`), whatever the expressions of the proposition: by induction on
determination.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.QEquiv Inox.AsmConverse

/-- The question that asks the opposite. -/
def dualQ : Question → Option Question
  | .holds P env p => some (.fails P env p)
  | .fails P env p => some (.holds P env p)
  | .prop_holds P env p => some (.prop_fails P env p)
  | .prop_fails P env p => some (.prop_holds P env p)
  | .assumption_holds P env p => some (.assumption_fails P env p)
  | .assumption_fails P env p => some (.assumption_holds P env p)
  | _ => none

theorem dualQ_none {q q' : Question} (h : SQ q q') : dualQ q = none ↔ dualQ q' = none := by
  rcases h with rfl | h
  · rfl
  · induction h with
    | step h => cases h <;> simp [dualQ]
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- What `classAnswers` answers `true` is `true` for a question of the class. -/
theorem classAnswers_true {S : Question → Question → Prop} {E E' : Question → Bool → Prop} {r : Question}
    (h : classAnswers S E E' r = true) : (∃ r0, S r0 r ∧ E r0 true) ∨ ∃ r0, S r0 r ∧ E' r0 true := by
  unfold classAnswers at h
  split at h
  · next hx =>
    have := Classical.choose_spec (Classical.choose_spec hx)
    rw [h] at this; exact .inl ⟨_, this⟩
  · split at h
    · next hx =>
      have := Classical.choose_spec (Classical.choose_spec hx)
      rw [h] at this; exact .inr ⟨_, this⟩
    · cases h

section
variable {O : Oracle} {P : Program} {C : Id → Nat}

/-- A question whose definition holds with all consistent answers is determined to hold. -/
theorem det_of_rhs (hT : O.Answered) {r : Question} {β : Bool} (h : ∀ qa, O.ConsistentC qa → O.rhsWith qa r = β) :
    O.DetC SQ r β :=
  Oracle.DetC.closed ⟨O.DetC SQ, fun _ _ h => h, fun _ _ _ _ hr e e' => Oracle.DetC.classFun sq_equivalence hT.rhs_sq e hr e',
    fun qa hqa he => h qa ⟨hqa, he⟩⟩

/-- What is determined has the definition that says so. -/
theorem rhs_of_detC {r : Question} {β : Bool} (h : O.DetC SQ r β) {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    O.rhsWith qa r = β :=
  let ⟨_, hE, _, hs⟩ := h.unfold
  hs qa hqa.1 fun _ _ e => hqa.2 _ _ (hE _ _ e)

end

section
variable {O : Oracle} {P : Program} {qa1 qa2 : Question → Bool}

/-- The answers `qa` say that a question is true only where that is determined, and its opposite is determined to be false. -/
def Opposed (O : Oracle) (qa : Question → Bool) : Prop :=
  ∀ x y, qa x = true → dualQ x = some y → O.DetC SQ x true ∧ O.DetC SQ y false

theorem Opposed.ansTo (h : Opposed O qa1) (h2 : O.ConsistentC qa2) : AnsTo P qa1 qa2 :=
  ⟨fun _ _ e => h2.2 _ _ (h _ _ e rfl).1, fun _ _ e => h2.2 _ _ (h _ _ e rfl).2⟩

theorem Opposed.not (h : Opposed O qa1) (h2 : O.ConsistentC qa2) {x y : Question} (e : dualQ x = some y) (h1 : qa1 x = true)
    (h' : qa2 y = true) : False := by
  rw [h2.2 _ _ (h _ _ h1 e).2] at h'; cases h'
theorem lists_dual (h : Opposed O qa1) (h2 : O.ConsistentC qa2) {c : Env} : ∀ es : List Expr,
    (all_hold_with O qa1 P c es = true → some_fails_with O qa2 P c es = true → False) ∧
      (some_holds_with O qa1 P c es = true → all_fail_with O qa2 P c es = true → False) ∧
      (all_fail_with O qa1 P c es = true → some_holds_with O qa2 P c es = true → False) ∧
      (some_fails_with O qa1 P c es = true → all_hold_with O qa2 P c es = true → False)
  | [] => by simp [all_hold_with, some_holds_with, all_fail_with, some_fails_with]
  | e :: es => by
    obtain ⟨h1, h2', h3, h4⟩ := lists_dual h h2 (c := c) es
    have ha : qa1 (.holds P c e) = true → qa2 (.fails P c e) = true → False := h.not h2 rfl
    have hb : qa1 (.fails P c e) = true → qa2 (.holds P c e) = true → False := h.not h2 rfl
    simp only [all_hold_with, some_holds_with, all_fail_with, some_fails_with, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun h h' => h'.elim (ha h.1) fun h' => h1 h.2 h'.2, fun h h' => h.elim (ha · h'.1) fun h => h2' h.2 h'.2,
      fun h h' => h'.elim (hb h.1) fun h' => h3 h.2 h'.2, fun h h' => h.elim (hb · h'.1) fun h => h4 h.2 h'.2⟩

/-- What a quantifier that holds says of its body for values that it ranges over, whose bindings are in `env`: the body holds,
or with partial functions, it ends, and its values hold. -/
def BodyHolds (O : Oracle) (P : Program) (qa : Question → Bool) (env : Env) (b : Expr) : Prop :=
  (progPartial P = false → qa (.holds P env b) = true) ∧
    (progPartial P = true → ∃ n, eval_with O qa P true n env b ≠ .OutOfFuel) ∧
    ∀ n r, eval_with O qa P true n env b = .Ok r → value_holds_with O qa P r = true

theorem member_agree (hx : ∀ a b, qa1 (.ext_equal P a b) = qa2 (.ext_equal P a b)) {v : Value} :
    ∀ {xs : List Value}, ext_member_with O qa1 P xs v = ext_member_with O qa2 P xs v
  | [] => by simp only [ext_member_with]
  | x :: xs => by simp only [ext_member_with, hx, member_agree hx (xs := xs)]

theorem subset_agree (hx : ∀ a b, qa1 (.ext_equal P a b) = qa2 (.ext_equal P a b)) {ys : List Value} :
    ∀ {xs : List Value}, ext_subset_with O qa1 P xs ys = ext_subset_with O qa2 P xs ys
  | [] => by simp only [ext_subset_with]
  | x :: xs => by simp only [ext_subset_with, member_agree hx, subset_agree hx (xs := xs)]

/-- No value holds and fails. -/
theorem valT_dual (h : Opposed O qa1) (h2 : O.ConsistentC qa2) {pos : Bool} {v : Value} (e1 : valT O qa1 P pos v = true)
    (e2 : valT O qa2 P (!pos) v = true) : False := by
  cases pos <;> cases v <;> simp [valT, value_holds_with, value_fails_with] at e1 e2
  case false.BoolV b => rw [e1] at e2; cases e2
  case true.BoolV b => rw [e1] at e2; cases e2
  case false.PropV | true.PropV => exact h.not h2 rfl e1 e2

/-- An expression whose value with `qa1` holds has none that fails with consistent answers, and the other way around. -/
theorem oper_dual (hO : O.Sound) (h : Opposed O qa1) (h2 : O.ConsistentC qa2) {pos : Bool} {env : Env} {e : Expr}
    (e1 : O.rhsWith qa1 (asksHolds P pos env e) = true) (e2 : O.rhsWith qa2 (asksHolds P (!pos) env e) = true) : False := by
  obtain ⟨n, v, hv, e1⟩ := (rhs_holds_iff pos).1 e1
  obtain ⟨m, w, hw, e2⟩ := (rhs_holds_iff (!pos)).1 e2
  have hv := eval_with_ok_of_holds (h.ansTo (P := P) h2).holds hv
  have := Inox.BridgeWith.eval_det hO (by rw [hw]; simp) (by rw [hv]; simp)
  rw [hw, hv] at this
  cases this
  exact valT_dual h h2 e1 e2

/-- No proposition whose definition holds with `qa1` fails with `qa2`, nor the other way around. -/
theorem prop_dual (hO : O.Sound) (h : Opposed O qa1) (h2 : O.ConsistentC qa2) (hT : O.Answered)
    (hn : ∀ x, dualQ x = none → qa1 x = qa2 x)
    {pos : Bool} {env : Env} {p : Expr}
    (e1 : O.rhsWith qa1 (propQ P pos env p) = true) (e2 : O.rhsWith qa2 (propQ P (!pos) env p) = true) : False := by
  obtain ⟨tys, vs⟩ := env
  have two : ∀ e env, (qa1 (.holds P env e) = true → qa2 (.fails P env e) = true → False) ∧
      (qa1 (.fails P env e) = true → qa2 (.holds P env e) = true → False) := fun e env => ⟨h.not h2 rfl, h.not h2 rfl⟩
  have det : ∀ {e n m env a b}, eval_with O qa1 P true n env e = .Ok a → eval_with O qa2 P true m env e = .Ok b → a = b := by
    intro e n m env a b ha hb
    have ha := eval_with_ok_of_holds (h.ansTo (P := P) h2).holds ha
    have := Inox.BridgeWith.eval_det hO (by rw [ha]; simp) (by rw [hb]; simp)
    rw [ha, hb] at this
    exact Result.Ok.inj this
  have hx : ∀ a b, qa1 (.ext_equal P a b) = qa2 (.ext_equal P a b) := fun _ _ => hn _ rfl
  cases p
  case Forall ps b =>
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, Bool.not_false, Bool.not_true, ite_true] at e1 e2
    · obtain ⟨xs, bs, h3, h4, h5⟩ := rhs_forall_fails.1 e1
      obtain ⟨bs', hbs, hh⟩ := rhs_forall_iff.1 e2 xs ((hn _ rfl).symm.trans h3)
      cases h4.symm.trans hbs
      -- the body fails, so it has a value, which doesn't hold
      have hd := h _ _ h5 rfl
      obtain ⟨n, v, hv, hv'⟩ := (rhs_holds_iff (pos := false)).1 (rhs_of_detC hd.1 h2)
      have := (rhs_holds_iff (pos := true)).2 ⟨n, v, hv, by simpa only [valT, ite_true] using hh.2.2 n v hv⟩
      simp only [ite_true] at this
      rw [rhs_of_detC hd.2 h2] at this; cases this
    · obtain ⟨xs, bs, h3, h4, h5⟩ := rhs_forall_fails.1 e2
      obtain ⟨bs', hbs, hh⟩ := rhs_forall_iff.1 e1 xs ((hn _ rfl).trans h3)
      cases h4.symm.trans hbs
      -- the body is determined not to fail
      suffices hd : O.DetC SQ (.fails P (.Env tys (append_env bs (cvars tys vs (.Forall ps b)))) b) false by
        rw [h2.2 _ _ hd] at h5; cases h5
      by_cases hpp : progPartial P = true
      · refine det_of_rhs hT fun q hq => Bool.eq_false_iff.2 fun hr => ?_
        obtain ⟨m, w, hw, hw'⟩ := (rhs_holds_iff (pos := false)).1 hr
        obtain ⟨n, hn⟩ := hh.2.1 hpp
        cases hv : eval_with O qa1 P true n (.Env tys (append_env bs (cvars tys vs (.Forall ps b)))) b with
        | OutOfFuel => exact hn hv
        | Stuck =>
          rw [eval_with_eq] at hv hw
          exact (h.ansTo hq).not_stuck hO hv hw
        | Ok v =>
          exact oper_dual hO h hq (pos := true) ((rhs_holds_iff (pos := true)).2
            ⟨n, v, hv, by simpa only [valT, ite_true] using hh.2.2 n v hv⟩) hr
      · exact (h _ _ (hh.1 (by simpa using hpp)) rfl).2
  case PropAnd es | PropOr es =>
    have := lists_dual (P := P) h h2 (c := .Env tys (cvars tys vs (.PropAnd es))) es
    have := lists_dual (P := P) h h2 (c := .Env tys (cvars tys vs (.PropOr es))) es
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env,
      Bool.not_true, Bool.not_false] at e1 e2 <;> simp_all
  case PropNot a =>
    have := two a (.Env tys (cvars tys vs (.PropNot a)))
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env,
      Bool.not_true, Bool.not_false] at e1 e2
    · exact this.1 e1 e2
    · exact this.2 e1 e2
  case PropImplies a b =>
    have ha := two a (.Env tys (cvars tys vs (.PropImplies a b)))
    have hb := two b (.Env tys (cvars tys vs (.PropImplies a b)))
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, Bool.not_false] at e1 e2
    · exact e2.elim (ha.1 e1.1) fun h' => hb.2 e1.2 h'.2
    · exact e1.elim (ha.2 · e2.1) fun h => hb.1 h.2 e2.2
  case PropEquals a b =>
    have ha := two a (.Env tys (cvars tys vs (.PropEquals a b)))
    have hb := two b (.Env tys (cvars tys vs (.PropEquals a b)))
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, Bool.not_false] at e1 e2
    · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact hb.2 e1.2 e2.2
      · exact ha.1 e1.1 e2.1
      · exact ha.2 e1.1 e2.1
      · exact hb.1 e1.2 e2.2
    · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact hb.1 e1.2 e2.2
      · exact ha.1 e1.1 e2.1
      · exact ha.2 e1.1 e2.1
      · exact hb.2 e1.2 e2.2
  case PropIf c a b =>
    have hc := two c (.Env tys (cvars tys vs (.PropIf c a b)))
    have ha := two a (.Env tys (cvars tys vs (.PropIf c a b)))
    have hb := two b (.Env tys (cvars tys vs (.PropIf c a b)))
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Inox.AsmConverse.capture_env,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, Bool.not_false] at e1 e2
    · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact ha.2 e1.2 e2.2
      · exact hc.1 e1.1 e2.1
      · exact hc.2 e1.1 e2.1
      · exact hb.2 e1.2 e2.2
    · rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact ha.1 e1.2 e2.2
      · exact hc.1 e1.1 e2.1
      · exact hc.2 e1.1 e2.1
      · exact hb.1 e1.2 e2.2
  case ExtEquals a b =>
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Bool.not_true, Bool.not_false,
      decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at e1 e2 <;>
    · obtain ⟨n, x, y, ⟨d1, d2⟩, d3⟩ := e1
      obtain ⟨m, x', y', ⟨c1, c2⟩, c3⟩ := e2
      cases det d1 c1; cases det d2 c2
      rw [hx, c3] at d3; cases d3
  case ExtElementOfSet a b =>
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Bool.not_true, Bool.not_false,
      decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at e1 e2 <;>
    · obtain ⟨n, x, t, y, ⟨d1, d2⟩, d3⟩ := e1
      obtain ⟨m, x', t', y', ⟨c1, c2⟩, c3⟩ := e2
      cases det d1 c1; cases det d2 c2
      rw [member_agree hx, c3] at d3; cases d3
  case ExtSubsetOf a b =>
    cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith, Bool.not_true, Bool.not_false,
      decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at e1 e2 <;>
    · obtain ⟨n, x, t, y, u, ⟨d1, d2⟩, d3⟩ := e1
      obtain ⟨m, x', t', y', u', ⟨c1, c2⟩, c3⟩ := e2
      cases det d1 c1; cases det d2 c2
      rw [subset_agree hx, c3] at d3; cases d3
  all_goals cases pos <;> simp only [propQ, Bool.false_eq_true, ite_false, ite_true, Oracle.rhsWith] at e1
/-- **What is determined to hold is determined not to fail, and the other way around.** -/
theorem dual_det (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) {x y : Question} (hxy : dualQ x = some y)
    (h : O.DetC SQ x true) : O.DetC SQ y false := by
  have key := Oracle.DetC.induct (S := SQ) (fun r β => O.DetC SQ r β ∧ (β = true →
    ∀ x, SQ r x → ∀ y, dualQ x = some y → O.DetC SQ y false)) ?_ h
  · exact key.2 rfl x (.inl rfl) y hxy
  rintro r β ⟨E, hE, hf, hs⟩
  refine ⟨Oracle.DetC.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩, ?_⟩
  rintro rfl x hx y hxy
  refine det_of_rhs hT fun q hq => Bool.eq_false_iff.2 fun hy => ?_
  -- the answers of the step, and those of `q` on the questions without an opposite
  let E' : Question → Bool → Prop := fun r γ => dualQ r = none ∧ q r = γ
  obtain ⟨hq1, hq2, hq3⟩ := classAnswers_spec (S := SQ) sq_equivalence (E := E) (E' := E') hf
    (fun _ _ _ _ hs d d' => d.2.symm.trans ((hq.1 _ _ hs).trans d'.2))
    fun _ _ _ _ hs d d' => (hq.2 _ _ (hE _ _ d).1).symm.trans ((hq.1 _ _ hs).trans d'.2)
  have hr : O.rhsWith (classAnswers SQ E E') x = true := (hT.rhs_sq _ _ _ hx hq1).symm.trans (hs _ hq1 hq2)
  have hop : Opposed O (classAnswers SQ E E') := fun a b ha hab => by
    rcases classAnswers_true ha with ⟨r0, hs, h⟩ | ⟨r0, hs, h⟩
    · exact ⟨(hE _ _ h).1.inv hT.rhs_sq hs, (hE _ _ h).2 rfl _ hs _ hab⟩
    · rw [(dualQ_none hs).1 h.1] at hab; cases hab
  have hn : ∀ x, dualQ x = none → classAnswers SQ E E' x = q x := fun x h => hq3 _ _ ⟨h, rfl⟩
  have asm : ∀ {P : Program} {env : Env} {p : Expr} (pos : Bool),
      O.rhsWith (classAnswers SQ E E') (if pos then .assumption_holds P env p else .assumption_fails P env p) = true →
      O.rhsWith q (if !pos then .assumption_holds P env p else .assumption_fails P env p) = true → False := by
    intro P env p pos h1 h2
    rw [rhs_asm hR hq1] at h1
    rw [rhs_asm hR hq.1] at h2
    exact oper_dual hO hop hq h1 h2
  cases x <;> cases hxy
  · exact oper_dual hO hop hq (pos := true) hr hy
  · exact asm true hr hy
  · exact asm false hr hy
  · exact prop_dual hO hop hq hT hn (pos := true) hr hy
  · exact prop_dual hO hop hq hT hn (pos := false) hr hy
  · exact oper_dual hO hop hq (pos := false) hr hy
end

end Inox.Joined
