module

public import Inox.Joined.LamTREval.Ops
public import Inox.Joined.LamTREval.Bits
public import Inox.Joined.LamTREval.Floats
public import Inox.Joined.LamTREval.Casts
public import Inox.Joined.LamTREval.Rounding
public import Inox.Joined.LamTREval.Data
public import Inox.Joined.LamTREval.Colls
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Evaluation keeps the typed relation

A body that type checks (`tcE`), in two environments of `TEnv`, eventually has in the second a
value related (`TR`) to the one it has in the first (`tr_congr`). The proof is by induction on the
fuel, then on the body: values of the scalar types are the same on both sides, a
lambda's closures are related by `TRq.clo`, applications go through `tr_apply` and calls of the
instances of the program functions through `tr_call`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} (hO : O.SoundRest) (hM : CallMono O P)
  {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {Q : Parts} {I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop}
  (hS : StepOk Ws O P l n GT σ Q I) (hC : EqResp O P n)
  (hGT : ∃ GT', GTOk P GT' ∧ InstAgree GT GT')
include hO hM hS hC hGT

/-- Evaluation of an expression of the parts `Q` with the fuel `n` keeps the typed relation. -/
theorem tr_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → StepAt Ws O P l n GT σ Q I e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs
    match h : evalPart e with
    | 0 => exact stepAt_ops hM hS hC hGT ih h hs
    | 1 => exact stepAt_bits hS ih h hs
    | 2 => exact stepAt_floats hS ih h hs
    | 3 => exact stepAt_casts hS ih h hs
    | 4 => exact stepAt_rounding hS ih h hs
    | 5 => exact stepAt_data hO hM hS hC hGT ih h hs
    | 6 => exact stepAt_colls hO hM hS hC ih h hs
    | k + 7 => exact absurd h (by cases e <;> simp [evalPart])
end

theorem tr_step {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} (hW : Ws O) (hO : O.SoundRest) (hM : CallMono O P)
    (hl : LeafOk Ws P l) {n : Int} (hpred : 0 < n → TvHq Ws O P l (n - 1))
    (hU : 0 < n → TvHq (· = O.unguarded) O.unguarded P none (n - 1)) : TvHq Ws O P l n :=
  fun GT hGT σ Γ e T tys vs1 vs2 hok hE hag htys hB => by
    have hG : leafEnv l Γ vs1 ∧ leafEnv l Γ vs2 :=
      ⟨fun x T a hx hw L h => (hB.out L h).2.1.1 x T a hx hw L h,
        fun x T a hx hw L h => (hB.out L h).2.1.2 x T a hx hw L h⟩
    obtain ⟨r, hr, hQ⟩ : ∃ r : Root,
        Side l (r.tys = tys ∧ Rooted r.ctx r.vs1 Γ vs1 ∧ Rooted r.ctx r.vs2 Γ vs2) ∧
          partsOk (leafParts l GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true := by
      cases l with
      | none => exact ⟨⟨[], tys, vs1, vs2⟩, inferInstance, by rw [leafParts_none]; exact partsOk_all _ _⟩
      | some L =>
        obtain ⟨r, hr, hq⟩ := (hB.out L rfl).2.2
        exact ⟨r, ⟨fun _ h => by cases h; exact hr⟩, hq⟩
    refine tr_step_s (Q := leafParts l GT σ r)
      (I := fun tys' Γ' ws1 ws2 => Side l (r.tys = tys' ∧ Rooted r.ctx r.vs1 Γ' ws1 ∧
        Rooted r.ctx r.vs2 Γ' ws2)) hO hM
      { app := fun h h' => tr_apply_leaf hW hpred hl h h'
        call := fun _ hg tps0 tenv => fun hxy hx hy hag htd =>
          have := htd
          tr_call hpred hl hGT hg tps0 tenv hxy hx hy hag
        interp := fun _ => tr_interp hpred hl hGT
        ctor := fun _ _ => rfl
        lam := fun {Γ' ps b U tys' w1 w2} hQ' hw hU hE hG1 hG2 hag htys hB' => by
          have : SideC l (CloSide P l GT σ Γ' ps b U tys' w1 w2) := ⟨fun L h => by
            subst h
            obtain ⟨ws1, ws2, hI, hx⟩ := hw
            obtain ⟨hrt, h1, h2⟩ := hI.out _ rfl
            subst hrt
            have hL := leafParts_lam.1 hQ' _ rfl
            have r1 := h1.at (e := .Lambda ps b) fun x hx' => (hx x hx').1
            have r2 := h2.at (e := .Lambda ps b) fun x hx' => (hx x hx').2
            exact ⟨(hl _ rfl).1, hB'.out _ rfl, ⟨hG1, hG2⟩,
              ⟨fun L h => by
                cases h
                exact (hl _ rfl).2.1.clo hGT hU hG1 (hB'.out _ rfl).1 hag (htys _ rfl) hL.1 r1,
               fun L h => by
                cases h
                exact (hl _ rfl).2.1.clo hGT hU hG2 (hB'.out _ rfl).2 hag (htys _ rfl) hL.2 r2⟩,
              (hl _ rfl).2.1.body hGT hU hG1 hG2 (hB'.out _ rfl).1 (hB'.out _ rfl).2 hag (htys _ rfl)
                hL.1 r1 hL.2 r2, htys⟩⟩
          exact .clo GT hGT _ _ hU hE.1 hE.2.1 hE.2.2 hag
        prop := fun _ L h => (hl L h).1
        keeps := fun L h => (hl L h).2.1
        asks := fun hok hQ' hI hor hG hB' hag htys hv L h => by
          subst h
          obtain ⟨hrt, h1, h2⟩ := hI.out _ rfl
          exact (hl _ rfl).2.1.eval hW hGT hok hQ' hrt
            (by rcases hor with rfl | rfl; exacts [.inl h1, .inr h2]) hG (hB'.out _ rfl) hag
            (htys _ rfl) hv
        icons := fun y U a a' hI => ⟨fun L h =>
          have ⟨hrt, h1, h2⟩ := hI.out L h
          ⟨hrt, h1.cons y U a, h2.cons y U a'⟩⟩ }
      (eqResp_of hO hU) ⟨GT, hGT, instAgree_refl GT⟩ _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE hG.1 hG.2 hag htys
      ⟨fun L h => (hB.out L h).1⟩ hQ hr

/-- By induction on the fuel, for all oracles at once: the custom equalities evaluate unguarded,
which is guarded evaluation with another oracle, one fuel lower. -/
theorem tr_congr_k {P : Program} : ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ {Ws : Oracle → Prop}
    {O : Oracle} {l : Leaf}, Ws O → O.SoundRest → CallMono O P → LeafOk Ws P l → TvHq Ws O P l n
  | 0, _, hk, _, _, _, hW, hO, hM, hl =>
    tr_step hW hO hM hl (fun h => absurd hk (by omega)) (fun h => absurd hk (by omega))
  | k + 1, n, hk, _, _, _, hW, hO, hM, hl =>
    tr_step hW hO hM hl (fun _ => tr_congr_k k (n - 1) (by omega) hW hO hM hl)
      (fun _ => tr_congr_k k (n - 1) (by omega) rfl hO.unguarded (callMono_unguarded hM) leafOk_none)

/-- Type-checked bodies, in environments of `TEnvq`, eventually have values related to those they
have in the first. -/
theorem tr_congr_leaf {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} (hW : Ws O) (hO : O.SoundRest) (hM : CallMono O P)
    (hl : LeafOk Ws P l) (n : Int) : TvHq Ws O P l n :=
  tr_congr_k _ n (Nat.le_refl _) hW hO hM hl

/-- Type-checked bodies, in environments of `TEnv`, eventually have values related to those they
have in the first. -/
theorem tr_congr {Ws : Oracle → Prop} {O : Oracle} {P : Program} (hW : Ws O) (hO : O.SoundRest) (hM : CallMono O P) (n : Int) :
    TvH Ws O P n :=
  tvh_iff.mpr (tr_congr_leaf hW hO hM leafOk_none n)

end Inox.Joined
