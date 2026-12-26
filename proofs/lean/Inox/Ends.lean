/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.AsmPartial
public import Inox.AsmFlip
import all Inox.Semantics

@[expose] public section


/-!
# Encodings keep the end of evaluations

`EndsFwd` and `EndsBack` (`Inox/AsmPartial.lean`) say that where an expression of the input
ends, that is, has a value or gets stuck, its encoding with the converse ends too, and conversely,
under answers to the assumptions that relate by `Stops`: where one side's assumption stops the
evaluation, so does the other's, and where it lets it go on, the other's is answered.

## Values

Where one side has a value, the other has a value that relates, or is stuck (`ok_fwd`,
`ok_back`). This comes from `encodes_both` and `encodes_back`, which take answers that agree,
through `AsmFlip`: an evaluation that has a value reads only assumptions that hold. On the side
that has a value, the answers are cut down to those that hold; on the other side, an assumption
holds where one that relates to it holds on the first side. Then the other side's own answers say
of these that they hold or fail (`Stops`), which keeps the value or gets stuck.
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.FMono Inox.Bags

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- The assumptions of `A` that hold, without quantifiers. -/
def holdsOf (A : Asm) : Asm :=
  ⟨fun _ _ _ => none, fun env p => if A.as env p = some true then some true else none⟩

theorem holdsOf_keeps (A : Asm) : ∀ env p, A.as env p = some true → (holdsOf A).as env p = some true :=
  fun env p h => by simp [holdsOf, h]

theorem holdsOf_some {A : Asm} {env : Env} {p : Expr} {r : Bool} (h : (holdsOf A).as env p = some r) :
    r = true ∧ A.as env p = some true := by
  simp only [holdsOf] at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

variable (O P N R E T0 S) in
/-- Some assumption of the input that relates to `p'` in `env'` holds in `A`. -/
def RelHolds (A : Asm) (env' : Env) (p' : Expr) : Prop :=
  ∃ (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) (p : Expr) (kp : Kind) (u : Bool) (env : Env),
    Encodes N S Te true Γ p p' kp u ∧ TruthKind kp p u true ∧
      EnvAlike O P N R E T0 S Te Γ env env' ∧ A.as env p = some true

variable (O P N R E T0 S) in
/-- Some encoded assumption that relates to `p` in `env` holds in `A'`. -/
def RelHoldsBack (A' : Asm) (env : Env) (p : Expr) : Prop :=
  ∃ (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) (p' : Expr) (kp : Kind) (u : Bool) (env' : Env),
    Encodes N S Te true Γ p p' kp u ∧ TruthKind kp p u true ∧
      EnvAlike O P N R E T0 S Te Γ env env' ∧ A'.as env' p' = some true

open Classical in
variable (O P N R E T0 S) in
/-- The answers of the encoded program for `encodes_both`: an assumption holds where one of the
input that relates to it holds in `A`, and is answered as `A'` does elsewhere. -/
noncomputable def fwdAsm (A A' : Asm) : Asm :=
  ⟨fun _ _ _ => none, fun env' p' =>
    if RelHolds O P N R E T0 S A env' p' then some true else A'.as env' p'⟩

open Classical in
variable (O P N R E T0 S) in
/-- The answers of the input for `encodes_back`: an assumption holds where an encoded one that
relates to it holds in `A'`. -/
noncomputable def backAsm (A' : Asm) : Asm :=
  ⟨fun _ _ _ => none, fun env p =>
    if RelHoldsBack O P N R E T0 S A' env p then some true else none⟩

/-- Where an expression of the input has a value, its encoding with the converse has one that
relates at every fuel from some fuel on, or gets stuck. -/
theorem ok_fwd (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S Stops A A') {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
    {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te true Γ e e' k u) {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} {v : Value}
    (hv : fevalA A noGraph O Ps fuel env e = .Ok v) :
    (∃ v' m, Rel O P N R E T0 S k v v' ∧ ∀ f, m ≤ f → fevalA A' noGraph O P f env' e' = .Ok v') ∨
      ∃ m, fevalA A' noGraph O P m env' e' = .Stuck := by
  have hv1 := ok_of_keeps (holdsOf_keeps A) hv
  have both := encodes_both (w := true) (A := holdsOf A) (A' := fwdAsm O P N R E T0 S A A')
    hB hSo hF (fun _ _ _ _ _ _ r hr => by simp [holdsOf] at hr) (fun h => by cases h)
    (fun h => by cases h)
    (fun hw {Te cl Γ p p' kp u} hp hcl hkp env env' hT hΓ r hr => by
      obtain ⟨rfl, hr2⟩ := holdsOf_some hr
      have hc := hcl (hw.resolve_left (by simp))
      subst hc
      have hrel : RelHolds O P N R E T0 S A env' p' := ⟨Te, Γ, p, kp, u, env, hp, hkp, ⟨hT, hΓ⟩, hr2⟩
      simp [fwdAsm, hrel])
    fuel.toNat h (fun _ => rfl)
  obtain ⟨v', m, _, hR, ev⟩ := both.1 env env' hE.1 hE.2 fuel (Int.self_le_toNat fuel) v hv1
  have hstop : ∀ env' p', (fwdAsm O P N R E T0 S A A').as env' p' = some true →
      A'.as env' p' ≠ none := fun env' p' hp => by
    simp only [fwdAsm] at hp
    split at hp
    · next hr =>
      obtain ⟨Te, Γ, p, kp, u, env, hp, hkp, hE, hr⟩ := hr
      exact (hA hp hkp env env' hE).1 hr
    · rw [hp]; simp
  rcases ok_or_stuck hstop (ev m (Int.le_refl m)) with e1 | e1
  · exact .inl ⟨v', m, hR, fun f hf => (feval_mono_all hB.sound hf e' env').ok e1⟩
  · exact .inr ⟨m, e1⟩

/-- Where an encoding with the converse has a value, the expression of the input has one that
relates at the same fuel, or gets stuck. -/
theorem ok_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (h0 : ∀ s, S.eqs s = none) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S (fun a b => Stops b a) A A') {Te : Nat → Ty → Prop}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te true Γ e e' k u)
    {env env' : Env} (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} {v' : Value}
    (hv' : fevalA A' noGraph O P fuel env' e' = .Ok v') :
    (∃ v, Rel O P N R E T0 S k v v' ∧ fevalA A noGraph O Ps fuel env e = .Ok v) ∨
      fevalA A noGraph O Ps fuel env e = .Stuck := by
  have hv1 := ok_of_keeps (holdsOf_keeps A') hv'
  have hFw : AsmFwd true (backAsm O P N R E T0 S A') allHold O Ps P N R E T0 S :=
    ⟨fun _ _ _ _ _ _ r hr => (by cases hr),
      fun _ {_ _ _ _ _ _ _} _ _ _ _ _ _ _ r hr => (by
        have : r = true := by
          revert hr; unfold backAsm; dsimp only; split <;> intro hr <;> cases hr; rfl
        subst this; rfl),
      fun h => (by cases h), fun h => (by cases h)⟩
  have hle : (holdsOf A').Le allHold :=
    ⟨fun _ _ _ _ hr => by simp [holdsOf] at hr,
      fun _ _ _ hr => by obtain ⟨rfl, _⟩ := holdsOf_some hr; rfl⟩
  have hBk : AsmBack true (backAsm O P N R E T0 S A') (holdsOf A') O P N R E T0 S :=
    ⟨fun _ _ _ _ _ _ r hr => by simp [holdsOf] at hr,
      fun _ {Te cl Γ p p' kp u} hp _ hcl hkp env env' hT hΓ r hr => by
        obtain ⟨rfl, hr2⟩ := holdsOf_some hr
        have hc := hcl hasms
        subst hc
        have hrel : RelHoldsBack O P N R E T0 S A' env p := ⟨Te, Γ, p', kp, u, env', hp, hkp, ⟨hT, hΓ⟩, hr2⟩
        exact ⟨true, by simp [backAsm, hrel]⟩⟩
  obtain ⟨v, ev⟩ := (encodes_back hB h0 hSo hF hFw hle hBk fuel.toNat h ⟨.inr rfl, fun _ => rfl⟩).1
    env env' hE.1 hE.2 fuel (Int.self_le_toNat fuel) v' hv1
  have hR := fwd_rel hB hSo hF hFw hle h ⟨.inr rfl, fun _ => rfl⟩ hE.1 hE.2 ev hv1
  have hstop : ∀ env p, (backAsm O P N R E T0 S A').as env p = some true →
      A.as env p ≠ none := fun env p hp => by
    simp only [backAsm] at hp
    split at hp
    · next hr =>
      obtain ⟨Te, Γ, p', kp, u, env', hp, hkp, hE, hr⟩ := hr
      exact (hA hp hkp env env' hE).1 hr
    · cases hp
  rcases ok_or_stuck hstop ev with e1 | e1
  · exact .inl ⟨v, hR, e1⟩
  · exact .inr e1

end

end Inox.AsmConverse
