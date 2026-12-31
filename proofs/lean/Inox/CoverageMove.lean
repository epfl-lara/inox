module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.Input
public import Inox.EncodesMove
import all Inox.Semantics

@[expose] public section


/-!
# The constraints of a coverage at a signature with more elements

`Coverage.encoded` at `C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er`, a signature that keeps that of the coverage
(`Sig.Extends`) and may have more elements and functions at type arguments: the encodings that the checks
of the coverage give carry over to it (`Encodes.move`).
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing Logos

/-- A proposition in a position where its truth is read, at a signature that keeps that of the coverage. -/
theorem _root_.Inox.Encoded.TruthEnc.move {S : Encoded.Sig} {N : Names} {Te : Nat → Ty → Prop} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {Γ : Id → Option Kind} {e e' : Expr} (h : TruthEnc N S Te Γ e e') :
    TruthEnc N (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) Te Γ e e' := by
  induction h with
  | enc h hcl hk => exact .enc (h.move hX) hcl hk
  | forall_ hk _ hs ih =>
    exact .forall_ (hk.move hX) ih fun h => let ⟨kb, ub, h1, h2⟩ := hs h; ⟨kb, ub, h1, h2.move hX⟩
  | forallUnused hps _ hs ih =>
    exact .forallUnused (fun p hp => (hps p hp).move hX) ih
      fun h => let ⟨kb, ub, h1, h2⟩ := hs h; ⟨kb, ub, h1, h2.move hX⟩
  | not _ ih => exact .not ih
  | implies _ _ iha ihb => exact .implies iha ihb
  | equals _ _ iha ihb => exact .equals iha ihb
  | ite _ _ _ ihc iha ihb => exact .ite ihc iha ihb
  | andNil => exact .andNil
  | andCons _ _ iha ihr => exact .andCons iha ihr
  | orNil => exact .orNil
  | orCons _ _ iha ihr => exact .orCons iha ihr

/-- `Coverage.encoded` at a signature that keeps that of the coverage. -/
theorem Coverage.encoded_at {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot fe un lt et ky er)
    (hB : Base O Ps P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) inv bi eq b1 b2)
    (hF : Funs O Ps P C.names T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er))
    (hW : OneWay O Ps P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er))
    (hpe : partialFns P = partialFns Ps) (hsk : partialFns P = true → C.sig.skips = true) {env env' : Env}
    (hT : TysAt O C.names qt (TeOf C.elems) T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, C.vars.lookup x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧
        Rel O P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) k v v')
    (hsol : ∀ p ∈ C.covered, ∃ n, ftruth noGraph O Ps n env p.1 = .Ok true) :
    ∀ p ∈ C.covered, ∃ n, ftruth noGraph O P n env' p.2 = .Ok true := by
  intro p hp
  obtain ⟨n, hn⟩ := hsol p hp
  have hSo : (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er).Ok := sigOk_sound hC.1
  obtain ⟨m, hm⟩ := encodes_truth_at hB hSo hF hW (ext_alike hB hSo hF) hpe hsk
    ((truthCheck_sound _ (Nat.lt_succ_self _) (hC.2.2.1 p hp)).move hX) hT hΓ hn
  exact ⟨m, hm m (Int.le_refl m)⟩

end Inox.Input
