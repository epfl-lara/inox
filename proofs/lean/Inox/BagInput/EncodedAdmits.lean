/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodedLams
public import Inox.BagInput.CapturedLams
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The oracle of the encoded program admits the closures of its lambdas

`encOracle_admitsLams` proves `Oracle.AdmitsLams` of the oracle of an encoded program, where `encLamsCheck` holds
of its lambdas. At what the encoder makes of the types of `G`, that oracle admits only encodings: each closure
encodes one of a lambda of the input (`encLamsCheck_sound`, `encOracle_closure`), where the closures of that
lambda are of its type in the input. At every other type it admits what `O` admits.
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

theorem admissible_erase {O : Oracle} {P : Program} {L : List LambdaEntry} {t u : Ty} {v : Value}
    (h : erase t = erase u) : admissible O P L t v = admissible O P L u v := by
  unfold admissible; rw [h]

section
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S0 : Sig}
  {G : List (Ty × Kind)} {L : List LambdaEntry}

/-- The oracle of the encoded program admits in the input what `O` does. -/
theorem encOracle_admissible_Ps (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (t : Ty) (v : Value) :
    admissible (encOracle O Ps P N R E T0 S G L) Ps ((encOracle O Ps P N R E T0 S G L).lambdas Ps) t v =
      admissible O Ps (O.lambdas Ps) t v := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hl : (encOracle O Ps P N R E T0 S G L).lambdas Ps = O.lambdas Ps := by
    simp [encOracle, Oracle.splice, Oracle.withAnswers, hne]
  rw [hl, ← admissible_oracle hO.toSoundRest hO1.toSoundRest]

/-- **The oracle of the encoded program admits the closures of its lambdas** (`Oracle.AdmitsLams`), where
`encLamsCheck` holds of them, the values of the types of the variables that they capture relate to values of the
input (`hcap`), the closures of the lambdas of the input are admitted (`hin`), and are of the types of `G` where
they relate to such closures (`hback`), and `O` admits the closures of the lambdas at the other types (`hP`), whose
values hold no functions (`hfr`). -/
theorem encOracle_admitsLams (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    {Gi Ge : List Inst} (hGi : InstsHold Ps Gi) (hGe : InstsHold P Ge)
    {S : CSig} (hS : S.sig.Grows S0) {Te : Types} {g : List (Id × Kind) → Expr → Kind}
    {base : Ty → Kind → Bool} {Cc : List (LambdaEntry × LamCert)} {es : List LamEntry}
    (hc : encLamsCheck Ps P Gi Ge N S Te g base Cc G es = true)
    (hT0 : ∀ i, erase (T0 i) = T0 i)
    (hky : ∀ O' : Oracle, O'.Sound → KeyAt O' N S0 T0)
    (hG : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ G → erase (.FunctionType ts u) = .FunctionType ts u)
    (hTy : TysAt O N S0.quant (TeOf Te) T0 [] [])
    (hcap : ∀ T k, base T k = true → erase T = T → ∀ v',
      (encOracle O Ps P N R E T0 S0 G L).has_type P (.Env [] []) v' (encTy N T) = true →
        ∃ v, (encOracle O Ps P N R E T0 S0 G L).has_type Ps (.Env [] []) v T = true ∧
          RelE (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 k v v' ∧
          admissible (encOracle O Ps P N R E T0 S0 G L) Ps ((encOracle O Ps P N R E T0 S0 G L).lambdas Ps)
            T v = true)
    (hin : O.AdmitsTyped Ps (Cc.map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx)))
    (hback : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ G → ∀ f f',
      RelE (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 (.fn ks k) f f' →
      admitted (encOracle O Ps P N R E T0 S0 G L) Ps (.FunctionType ts u) f = true →
      (encOracle O Ps P N R E T0 S0 G L).function_has_type P (.Env [] []) f' (encTys N ts) (encTy N u) = true →
      (encOracle O Ps P N R E T0 S0 G L).function_terminates P (.Env [] []) f' (encTys N ts) = true →
      (encOracle O Ps P N R E T0 S0 G L).congruent P f' = true →
        (encOracle O Ps P N R E T0 S0 G L).has_type Ps (.Env [] []) f (.FunctionType ts u) = true)
    (hP : ∀ t v, O.admits P t v = true) (hfr : otherLamsCheck P Ge N G es = true) :
    (encOracle O Ps P N R E T0 S0 G L).AdmitsLams P es := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO hT hR hne
  have hT1 := encOracle_answered (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO hT hR hne
  intro ps' b' ctx' hmem vs Ts U hct herA hbt hadmis h1 h2 hcg
  by_cases hGt : ∃ T k, (T, k) ∈ G ∧ erase (.FunctionType Ts U) = encTy N T
  swap
  · unfold admitted
    simp only [hadmis, Bool.true_and, Bool.or_eq_true]
    right
    rw [encOracle_admits_eq, encAdmits, ite_eq_right (fun h => hGt h.2), ite_eq_right ?_,
      tagAdmits_eq (by simp [erase])]
    · exact hP _ _
    · rintro ⟨-, ts, u, k, hm, hh⟩
      simp only [erase] at hh hGt
      cases hh with
      | fn e => exact hGt ⟨_, _, hm, e.symm⟩
      | res hh => exact otherLamsCheck_sound hGe hfr hmem hbt (by rwa [herA]) hh
  obtain ⟨T, k, hTk, heT⟩ := hGt
  obtain ⟨ts, u, ks, k, rfl, rfl⟩ : ∃ ts u ks k', T = .FunctionType ts u ∧ k = .fn ks k' := by
    have h := List.all_eq_true.1 hc _ hTk
    split at h
    · next e => cases e; exact ⟨_, _, _, _, rfl, rfl⟩
    · cases h
  have hee := hG _ _ _ _ hTk
  have he2 := hee
  simp only [erase, Ty.FunctionType.injEq] at he2
  simp only [erase, encTy, Ty.FunctionType.injEq] at heT
  have hbt' : BodyTyped P ctx' ps' b' (encTy N u) := by
    unfold BodyTyped at hbt ⊢
    rwa [erase_enc, he2.2, ← heT.2]
  obtain ⟨ps, b, ctx, c, hl, hpt, hty, henc, hcmp, hcaps⟩ :=
    encLamsCheck_sound hGi hGe hS hc hmem hTk he2.2 (herA.trans heT.1) hbt'
  have hef : erase (Ty.FunctionType Ts U) = erase (encTy N (.FunctionType ts u)) := by
    rw [erase_enc, hee]; simp only [erase, encTy, heT]
  rw [admitted_erase hef]
  have hpf : erase (.FunctionType (param_types ps) u) = erase (.FunctionType ts u) := by
    simp only [erase, hpt, he2.1]
  refine encOracle_closure hO hT hR hne hTk hee henc hTy (fun h => argTy_resolved hO hT0 (hky _ hO) hTy (hcmp h))
    (Q := fun x v => ∃ T, ctx_type ctx x = some T ∧ (∀ E, O.has_type Ps (.Env [] E) v (erase T) = true) ∧
      admissible O Ps (O.lambdas Ps) (erase T) v = true)
    (fun x kx hx hf => ?_) (fun vars hq hr => ?_) ?_
  · obtain ⟨kx', T, T', e1, e2, e3, e4, e5, e6⟩ := hcaps x hf
    rw [e1] at hx
    cases hx
    obtain ⟨T'', w, e7, hw, ht⟩ := hct x e6
    rw [e3] at e7
    cases e7
    obtain ⟨v, hv, hr, hva⟩ := hcap _ _ e5 (erase_erase T) w (by rw [e4]; exact ht [])
    exact ⟨v, w, hw, ⟨T, e2, fun V => by
      rw [← encOracle_has_type (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S0) (G := G) (L := L),
        has_type_vars hO1 hT1 (erase_erase T) Ps V []]
      exact hv, by rwa [← encOracle_admissible_Ps hO hT hR hne]⟩, hr⟩
  · refine hback _ _ _ _ hTk _ _ hr ?_ ?_ ?_ hcg
    · rw [encOracle_admitted_Ps hO hT hR hne, ← admitted_erase hpf]
      refine hin ps b ctx (List.mem_map.2 ⟨_, hl, rfl⟩) vars u (fun x hx => ?_) (fun x hx => ?_) hty
      · obtain ⟨kx, T, -, e1, e2, -⟩ := hcaps x hx
        obtain ⟨v, hv, T', e2', ht, -⟩ := hq x kx e1 hx
        rw [e2] at e2'
        cases e2'
        exact ⟨T, v, e2, hv, ht⟩
      · obtain ⟨kx, T, -, e1, e2, -⟩ := hcaps x hx
        obtain ⟨v, hv, T', e2', -, ha⟩ := hq x kx e1 hx
        rw [e2] at e2'
        cases e2'
        exact ⟨T, v, e2, hv, ha⟩
    · have := h1 []
      rwa [heT.1, heT.2] at this
    · have := h2 []
      rwa [heT.1] at this
  · rw [← admissible_erase hef]
    exact hadmis

end

end Inox.BagInput
