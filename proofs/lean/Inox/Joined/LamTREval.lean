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
variable {Ws : Oracle → Prop} {Os O Ot : Oracle} {P : Program} {l : Leaf} (hO : O.SoundRest) (hM : CallMono O P)
  {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {Q : Parts} {I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop}
  (hS : StepOk Ws Os O Ot P l n GT σ Q I) (hC : EqResp O P n)
  (hGT : ∃ GT', GTOk P GT' ∧ InstAgree GT GT')
include hO hM hS hC hGT

/-- Evaluation of an expression of the parts `Q` with the fuel `n` keeps the typed relation. -/
theorem tr_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → StepAt Ws Os O Ot P l n GT σ Q I e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs
    have ih' : ∀ a ∈ kidsE e, StepAt Ws Os O Ot P l n GT σ Q I a := fun a ha =>
      ih a (by have := sizeOf_kidsE ha; omega)
    match h : evalPart e with
    | 0 => exact stepAt_ops hM hC hGT hS.near (fun _ => hS) ih' h
    | 1 => exact stepAt_bits hS.near ih' h
    | 2 => exact stepAt_floats hS.near ih' h
    | 3 => exact stepAt_casts hS.near ih' h
    | 4 => exact stepAt_rounding hS.near ih' h
    | 5 => exact stepAt_data hO hM hC hGT hS.near (fun _ => hS) ih' h
    | 6 => exact stepAt_colls hO hM hC hS.near (fun _ => hS) ih' h
    | k + 7 => exact absurd h (by cases e <;> simp [evalPart])
end

/-- Assumptions of unguarded evaluation hold in all environments. -/
theorem asmAt_unguarded {Ws : Oracle → Prop} {Os O : Oracle} {P : Program} {l : Leaf} :
    AsmAt Ws Os O.unguarded P l := fun _ _ {_ _ _ _ _ _} _ _ _ _ _ _ _ _ _ _ => rfl

/-- An oracle is one with its own answers. -/
theorem withAnswers_self (O : Oracle) : O.withAnswers O.answer = O := rfl

/-- What holds with the answers `qs` of the assumptions of `P` holds with `qt`. -/
def HoldsLe (P : Program) (qs qt : Question → Bool) : Prop :=
  ∀ env p, qs (.assumption_holds P env p) = true → qt (.assumption_holds P env p) = true

/-- More true answers keep the values of applications. -/
theorem applyAns_mono {O : Oracle} {P : Program} {qs qt : Question → Bool}
    (hq : HoldsLe P qs qt) {n : Int} {f r : Value} {xs : List Value}
    (h : apply (O.withAnswers qs) P true n f xs = .Ok r) :
    apply (O.withAnswers qt) P true n f xs = .Ok r := by
  rw [← Inox.QEquiv.apply_with_eq] at h ⊢
  exact apply_with_ok_of_holds hq h

/-- More true answers keep the values of expressions. -/
theorem evalAns_mono {O : Oracle} {P : Program} {qs qt : Question → Bool}
    (hq : HoldsLe P qs qt) {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval (O.withAnswers qs) P true n env e = .Ok v) :
    eval (O.withAnswers qt) P true n env e = .Ok v := by
  rw [← Inox.QEquiv.eval_with_eq] at h ⊢
  exact eval_with_ok_of_holds hq h

/-- The environments that evaluation comes to from those of the root `r`. -/
abbrev leafInv (l : Leaf) (r : Root) (tys : List TypeBinding) (Γ : List (Id × Ty)) (ws1 ws2 : List Binding) : Prop :=
  Side l (r.tys = tys ∧ Rooted r.ctx r.vs1 Γ ws1 ∧ Rooted r.ctx r.vs2 Γ ws2)

/-- What `StepOk` asks, where the evaluation with less fuel keeps the relation, and assumptions hold alike. The first
evaluation has fewer true answers than the second, so the leaf relation need only keep the evaluations of the second. -/
theorem stepOk_leaf {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} {qs qt : Question → Bool}
    (hWt : Ws (O.withAnswers qt)) (hq : HoldsLe P qs qt) (hl : LeafOk Ws P l)
    (hA : AsmAt Ws (O.withAnswers qs) (O.withAnswers qt) P l) {n : Int}
    (hpred : 0 < n → TvHt Ws (O.withAnswers qs) (O.withAnswers qt) P l (n - 1))
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) (σ : List (Id × Ty)) (r : Root) :
    StepOk Ws (O.withAnswers qs) O (O.withAnswers qt) P l n GT σ (leafParts l GT σ r) (leafInv l r) where
  app := fun h h' => tr_apply_leaf hWt (fun _ => applyAns_mono hq) hpred hl h h'
  call := fun _ hg tps0 tenv => fun hxy hx hy hag htd =>
    have := htd
    tr_call hpred hl hGT hg tps0 tenv hxy hx hy hag
  interp := fun _ hg tps0 tenv => fun hxy hx hy htps =>
    tr_interp hpred hl hGT hg tps0 tenv hxy hx hy htps rfl
  near := ⟨⟨qs, rfl⟩, ⟨qt, rfl⟩⟩
  asm := by
    intro Γ p tys vs1 vs2 hQ' hp hE hG1 hG2 hag htys hB' hI h
    cases he : eqVarsE (pCs P) (pSs P) Γ p with
    | true => rw [← capture_eqVars hE.erased he tys]; exact hq _ _ h
    | false =>
      exact hA GT hGT (hp.resolve_left fun h => by simp [eqVarsE_of h] at he) hE hG1 hG2 hag htys
        (fun L hL => (hI.out L hL).1 ▸ leafParts_asm.1 hQ' L hL) he hB' h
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
    exact (hl _ rfl).2.1.eval hWt hGT hok hQ' hrt
      (by rcases hor with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [.inl h1, .inr h2]) hG (hB'.out _ rfl) hag
      (htys _ rfl) (by rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [evalAns_mono hq hv, hv])
  icons := fun y U a a' hI => ⟨fun L h =>
    have ⟨hrt, h1, h2⟩ := hI.out L h
    ⟨hrt, h1.cons y U a, h2.cons y U a'⟩⟩

/-- The root that the side condition of `TvHt` gives. -/
theorem leaf_root {l : Leaf} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr}
    {tys : List TypeBinding} {vs1 vs2 : List Binding}
    (hB : Side l ((CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) ∧ (leafEnv l Γ vs1 ∧ leafEnv l Γ vs2) ∧
      ∃ r : Root, (r.tys = tys ∧ Rooted r.ctx r.vs1 Γ vs1 ∧ Rooted r.ctx r.vs2 Γ vs2) ∧
        partsOk (leafParts l GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true)) :
    (leafEnv l Γ vs1 ∧ leafEnv l Γ vs2) ∧ ∃ r : Root, leafInv l r tys Γ vs1 vs2 ∧
      partsOk (leafParts l GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true := by
  refine ⟨⟨fun x T a hx hw L h => (hB.out L h).2.1.1 x T a hx hw L h,
    fun x T a hx hw L h => (hB.out L h).2.1.2 x T a hx hw L h⟩, ?_⟩
  cases l with
  | none => exact ⟨⟨[], tys, vs1, vs2⟩, inferInstance, by rw [leafParts_none]; exact partsOk_all _ _⟩
  | some L =>
    obtain ⟨r, hr, hq⟩ := (hB.out L rfl).2.2
    exact ⟨r, ⟨fun _ h => by cases h; exact hr⟩, hq⟩

theorem tr_step {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} {qs qt : Question → Bool}
    (hWt : Ws (O.withAnswers qt)) (hq : HoldsLe P qs qt)
    (hO : O.SoundRest) (hM : CallMono O P) (hl : LeafOk Ws P l)
    (hA : AsmAt Ws (O.withAnswers qs) (O.withAnswers qt) P l) {n : Int}
    (hpred : 0 < n → TvHt Ws (O.withAnswers qs) (O.withAnswers qt) P l (n - 1))
    (hU : 0 < n → TvHq (· = O.unguarded) O.unguarded P none (n - 1)) :
    TvHt Ws (O.withAnswers qs) (O.withAnswers qt) P l n :=
  fun GT hGT σ Γ e T tys vs1 vs2 hok hE hag htys hB => by
    obtain ⟨hG, r, hr, hQ⟩ := leaf_root hB
    exact tr_step_s hO hM (stepOk_leaf hWt hq hl hA hpred hGT σ r)
      (eqResp_of hO hU) ⟨GT, hGT, instAgree_refl GT⟩ _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE hG.1 hG.2 hag htys
      ⟨fun L h => (hB.out L h).1⟩ hQ hr

/-- Unguarded evaluation keeps the relation, by induction on the fuel. -/
theorem tr_congr_unguarded {P : Program} {O : Oracle} (hO : O.SoundRest) (hM : CallMono O P) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → TvHq (· = O.unguarded) O.unguarded P none n
  | 0, _, hk =>
    tr_step (Ws := (· = O.unguarded)) (O := O.unguarded) (qs := O.unguarded.answer) (qt := O.unguarded.answer) rfl (fun _ _ h => h)
      hO.unguarded (callMono_unguarded hM) leafOk_none asmAt_unguarded (fun h => absurd hk (by omega))
      (fun h => absurd hk (by omega))
  | k + 1, n, hk =>
    tr_step (Ws := (· = O.unguarded)) (O := O.unguarded) (qs := O.unguarded.answer) (qt := O.unguarded.answer) rfl (fun _ _ h => h)
      hO.unguarded (callMono_unguarded hM) leafOk_none asmAt_unguarded
      (fun _ => tr_congr_unguarded hO hM k (n - 1) (by omega))
      (fun _ => tr_congr_unguarded hO hM k (n - 1) (by omega))

/-- By induction on the fuel. The custom equalities evaluate unguarded, which is guarded evaluation
with another oracle, one fuel lower. -/
theorem tr_congr_k {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} {qs qt : Question → Bool}
    (hWt : Ws (O.withAnswers qt)) (hq : HoldsLe P qs qt)
    (hO : O.SoundRest) (hM : CallMono O P) (hl : LeafOk Ws P l)
    (hA : AsmAt Ws (O.withAnswers qs) (O.withAnswers qt) P l) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → TvHt Ws (O.withAnswers qs) (O.withAnswers qt) P l n
  | 0, _, hk =>
    tr_step hWt hq hO hM hl hA (fun h => absurd hk (by omega)) (fun h => absurd hk (by omega))
  | k + 1, n, hk =>
    tr_step hWt hq hO hM hl hA (fun _ => tr_congr_k hWt hq hO hM hl hA k (n - 1) (by omega))
      (fun _ => tr_congr_unguarded hO hM _ (n - 1) (Nat.le_refl _))

/-- Type-checked bodies, in environments of `TEnvq`, eventually have values related to those they
have in the first, where what they assume holds alike (`AsmAt`). -/
theorem tr_congr_leaf {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} (hW : Ws O) (hO : O.SoundRest) (hM : CallMono O P)
    (hl : LeafOk Ws P l) (hA : AsmAt Ws O O P l) (n : Int) : TvHq Ws O P l n :=
  tr_congr_k (qs := O.answer) (qt := O.answer) hW (fun _ _ h => h) hO hM hl hA _ n (Nat.le_refl _)

/-- Type-checked bodies, in environments of `TEnv`, eventually have values related to those they
have in the first, where what they assume holds alike. -/
theorem tr_congr {Ws : Oracle → Prop} {O : Oracle} {P : Program} (hW : Ws O) (hO : O.SoundRest) (hM : CallMono O P)
    (hA : AsmAt Ws O O P none) (n : Int) : TvH Ws O P n :=
  tvh_iff.mpr (tr_congr_leaf hW hO hM leafOk_none hA n)

/-- What type-checked bodies evaluate to is related to some value at their type, whatever they
assume: to the one that unguarded evaluation finds in a related environment. -/
theorem tr_typed {Ws : Oracle → Prop} {O : Oracle} {P : Program} (hW' : Ws O.unguarded)
    (hO : O.SoundRest) (hM : CallMono O P) {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding}
    {vs1 vs2 : List Binding} (hok : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hE : TEnv Ws P Γ vs1 vs2)
    (hag : TyAgree σ tys) {v : Value} (hv : eval O P true n (.Env tys vs1) e = .Ok v) :
    ∃ w, TR Ws P (erase T) v w := by
  obtain ⟨-, w, hw, -⟩ := tr_congr_k (qs := O.answer) (qt := O.unguarded.answer) (l := none) hW'
    (fun _ _ _ => rfl) hO hM leafOk_none asmAt_unguarded _ n
    (Nat.le_refl _) GT hGT σ Γ e T tys vs1 vs2 hok hE hag leafTys_none inferInstance v hv
  exact ⟨w, hw⟩

end Inox.Joined
