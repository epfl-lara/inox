/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.EncodedAdmits
public import Inox.Joined.TypesLamsOf
import all Inox.Semantics

@[expose] public section

/-!
# The encoding keeps the types of lambdas

The closures of a lambda of the encoded program are of its type as Inox types them where those of the lambda
of the input that it encodes are (`encOracle_typesLams`): that the function has a value at every argument and
gives equal results at equal arguments is proved of the input, whose bags are those of the semantics, and holds
of its encoding. So nothing has to be known of what the body does with the trees of the encoder.
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- Whether the encoder makes the type of the lambda `e` of the encoded program `P` of the type `t`. -/
def lamAtTy (P : Program) (Ge : List Inst) (N : Inox.Bags.Names) (t : Ty) (e : LamEntry) : Bool :=
  match t, lamBodyTy P Ge e with
  | .FunctionType ts u, some U => tysEq (erase_all (param_types e.1)) (encTys N ts) && tyEq U (encTy N u)
  | _, _ => false

/-- The lambdas of `es` of the encoded program `P` that lambdas of `Cc` of the input `P0` encode to, at the types of
functions of `G` that the encoder makes theirs of. -/
def typedLams (P0 P : Program) (Gi Ge : List Inst) (N : Inox.Bags.Names) (S : CSig) (Te : Types)
    (g : List (Id × Kind) → Expr → Kind) (base : Ty → Kind → Bool) (Cc : List (LambdaEntry × LamCert))
    (G : List (Ty × Kind)) (es : List LamEntry) : List LamEntry :=
  es.filter fun e => G.any fun p => lamAtTy P Ge N p.1 e && encLamsCheck P0 P Gi Ge N S Te g base Cc [p] [e]

section
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S0 : Sig}
  {G : List (Ty × Kind)} {L : List LambdaEntry}

/-- **The oracle of the encoded program types the closures of the lambdas of `typedLams`**, where those of
the lambdas `Cc` of the input have values of their types (`hnat`) and are congruent (`hcg`), and the oracle of the input
admits them (`hin`), and the encoding of a function of a type of `G'`
is of what the encoder makes of the type (`hpair`). -/
theorem encOracle_typesLams (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    {Gi Ge : List Inst} (hGi : InstsHold Ps Gi) (hGe : InstsHold P Ge)
    {S : CSig} (hS : S.sig.Grows S0) {Te : Types} {g : List (Id × Kind) → Expr → Kind}
    {base : Ty → Kind → Bool} {Cc : List (LambdaEntry × LamCert)} {es : List LamEntry} {G' : List (Ty × Kind)}
    (hT0 : ∀ i, erase (T0 i) = T0 i)
    (hky : ∀ O' : Oracle, O'.Sound → KeyAt O' N S0 T0)
    (hG : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ G' → erase (.FunctionType ts u) = .FunctionType ts u)
    (hTy : TysAt O N S0.quant (TeOf Te) T0 [] [])
    (hcap : ∀ T k, base T k = true → erase T = T → ∀ v',
      (encOracle O Ps P N R E T0 S0 G L).has_type P (.Env [] []) v' (encTy N T) = true →
        ∃ v, (encOracle O Ps P N R E T0 S0 G L).has_type Ps (.Env [] []) v T = true ∧
          RelE (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 k v v' ∧
          admissible (encOracle O Ps P N R E T0 S0 G L) Ps ((encOracle O Ps P N R E T0 S0 G L).lambdas Ps)
            T v = true)
    (hin : O.AdmitsTyped Ps (Cc.map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx)))
    (hnat : O.RunsLams Ps (Cc.map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx)))
    (hcg : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ G' → ∀ f f',
      RelE (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 (.fn ks k) f f' →
      admissible O Ps (O.lambdas Ps) (.FunctionType ts u) f = true → FnRuns O Ps ts u f → O.congruent Ps f = true)
    (hpair : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ G' → ∀ f f',
      RelE (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 (.fn ks k) f f' →
      admissible (encOracle O Ps P N R E T0 S0 G L) P ((encOracle O Ps P N R E T0 S0 G L).lambdas P)
        (encTy N (.FunctionType ts u)) f' = true →
      (encOracle O Ps P N R E T0 S0 G L).has_type Ps (.Env [] []) f (.FunctionType ts u) = true →
        (encOracle O Ps P N R E T0 S0 G L).has_type P (.Env [] []) f' (encTy N (.FunctionType ts u)) = true) :
    (encOracle O Ps P N R E T0 S0 G L).TypesLams P (typedLams Ps P Gi Ge N S Te g base Cc G' es) := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO hT hR hne
  have hT1 := encOracle_answered (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO hT hR hne
  intro ps' b' ctx' hmem vs Ts U hct _ herA hbt hadmis E'
  obtain ⟨-, hmem⟩ := List.mem_filter.1 hmem
  obtain ⟨⟨T, k⟩, hTk, hm⟩ := List.any_eq_true.1 hmem
  obtain ⟨hat, hc⟩ := Bool.and_eq_true_iff.1 hm
  obtain ⟨ts, u, ks, k, rfl, rfl⟩ : ∃ ts u ks k', T = .FunctionType ts u ∧ k = .fn ks k' := by
    have h := List.all_eq_true.1 hc _ (.head _)
    split at h
    · next e => cases e; exact ⟨_, _, _, _, rfl, rfl⟩
    · cases h
  have hee := hG _ _ _ _ hTk
  have he2 := hee
  simp only [erase, Ty.FunctionType.injEq] at he2
  have heT : erase_all Ts = encTys N ts ∧ erase U = encTy N u := by
    unfold lamAtTy at hat
    split at hat
    · next ts1 u1 U1 e1 hl =>
      cases e1
      obtain ⟨_, g1, h1⟩ := lamBodyTy_sound hGe hl
      obtain ⟨_, g2, h2⟩ := hbt
      cases tcE_unique_gt g1 g2 h1 h2
      simp only [Bool.and_eq_true] at hat
      exact ⟨herA ▸ tysEq_eq hat.1, tyEq_eq hat.2⟩
    · cases hat
  have hbt' : BodyTyped P ctx' ps' b' (encTy N u) := by
    unfold BodyTyped at hbt ⊢
    rwa [erase_enc, he2.2, ← heT.2]
  obtain ⟨ps, b, ctx, c, hl, hpt, hty, henc, hcmp, hcaps⟩ :=
    encLamsCheck_sound hGi hGe hS hc (.head _) (.head _) he2.2 (herA.trans heT.1) hbt'
  have hef : erase (Ty.FunctionType Ts U) = erase (encTy N (.FunctionType ts u)) := by
    rw [erase_enc, hee]; simp only [erase, encTy, heT]
  have hpf : erase (.FunctionType (param_types ps) u) = erase (.FunctionType ts u) := by
    simp only [erase, hpt, he2.1]
  have hen : encTy N (.FunctionType ts u) = .FunctionType (erase_all Ts) (erase U) := by rw [encTy, heT.1, heT.2]
  rw [admissible_erase hef] at hadmis
  rw [← hen, has_type_vars hO1 hT1 (by rw [erase_enc, hee]) P E' []]
  have hrel := rel_oracle (encOracle_same (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S0)
  -- the closure of the input that it encodes, of values of the input
  obtain ⟨vars, hq, hf⟩ := lambda_back (O := O) (P := P) (R := R) (E := E) henc hTy
    (fun h => argTy_resolved hO hT0 (hky _ hO) hTy (hcmp h))
    (Q := fun x v => ∃ T, ctx_type ctx x = some T ∧ (∀ E, O.has_type Ps (.Env [] E) v (erase T) = true) ∧
      admissible O Ps (O.lambdas Ps) (erase T) v = true)
    (vars' := vs) (fun x kx hx hf => by
      obtain ⟨kx', T, T', e1, e2, e3, e4, e5, e6⟩ := hcaps x hf
      rw [e1] at hx
      cases hx
      obtain ⟨T'', w, e7, hw, ht⟩ := hct x e6
      rw [e3] at e7
      cases e7
      obtain ⟨v, hv, ⟨w', hr, e⟩, hva⟩ := hcap _ _ e5 (erase_erase T) w (by rw [e4]; exact ht [])
      exact ⟨v, w, hw, ⟨T, e2, fun V => by
        rw [← encOracle_has_type (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S0) (G := G) (L := L),
          has_type_vars hO1 hT1 (erase_erase T) Ps V []]
        exact hv, by rwa [← encOracle_admissible_Ps hO hT hR hne]⟩, w', hrel ▸ hr, e⟩)
  obtain ⟨f0, hg, e⟩ := hf
  refine hpair _ _ _ _ hTk _ _ ⟨f0, hrel ▸ hg, e⟩ hadmis ?_
  have hct0 : CtxTyped O Ps ctx ps b vars := fun x hx => by
    obtain ⟨kx, T, -, e1, e2, -⟩ := hcaps x hx
    obtain ⟨v, hv, T', e2', ht, -⟩ := hq x kx e1 hx
    rw [e2] at e2'
    cases e2'
    exact ⟨T, v, e2, hv, ht⟩
  have hca0 : CtxAdm O Ps ctx ps b vars := fun x hx => by
    obtain ⟨kx, T, -, e1, e2, -⟩ := hcaps x hx
    obtain ⟨v, hv, T', e2', -, ha⟩ := hq x kx e1 hx
    rw [e2] at e2'
    cases e2'
    exact ⟨T, v, e2, hv, ha⟩
  have hmc : (ps, b, ctx) ∈ Cc.map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx) :=
    List.mem_map.2 ⟨_, hl, rfl⟩
  have hadm0 := admissible_of_admitted (hin ps b ctx hmc vars u hct0 hca0 hty)
  have hrun := hnat ps b ctx hmc vars (param_types ps) u hct0 hca0 rfl hty hadm0
  rw [hpt, he2.2] at hrun
  rw [admissible_erase hpf] at hadm0
  rw [encOracle_has_type]
  exact hT.detC _ _ (hrun.hasType (hcg _ _ _ _ hTk _ _ ⟨f0, hrel ▸ hg, e⟩ hadm0 hrun) [])

end

end Inox.BagInput
