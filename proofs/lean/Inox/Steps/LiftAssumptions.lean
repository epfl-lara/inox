/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Drop

/-!
# Steps of the rule `lift-assumptions`

The assumption of the body of a quantifier that doesn't read the parameters of the quantifier is
one of the quantifier: Inox's simplifier makes `assume (and p q) (forall ps b)` of
`assume p (forall ps (assume q b))` (`liftAsm`). Where the source holds or fails, `p` is `true`
and the quantifier over `assume q b` holds or fails; an instance of it, which there is where the
types of the parameters have values, gives that `q` is `true`, as `q` has the value in each
instance that it has outside (`Drop.feval_avoids`). Then each instance of `assume q b` holds or
fails as that of `b` does (`assume_inv`, `assume_of`), and so do the quantifiers.

The condition `q` is of the fragment of `Drop.avoids`, and the types of the parameters are those
of `Drop.inhab`.
-/

namespace Inox.Steps.LiftAsm

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem bool_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {c : Bool}
    (h : feval_boolA A G O P n env e = .Ok c) : feval_boolA A G O P m env e = .Ok c := by
  unfold feval_boolA at h ⊢
  cases hv : fevalA A G O P n env e with
  | Ok v =>
    rw [(Inox.FMono.feval_mono_all (A := A) (G := G) hO hnm e env).ok hv]
    rw [hv] at h
    exact h
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h

/-- An assumption whose condition is `true` evaluates as its body. -/
theorem feval_assume_true {n : Int} {env : Env} {q b : Expr}
    (hq : feval_boolA A G O P n env q = .Ok true) :
    fevalA A G O P n env (.Assume q b) = fevalA A G O P n env b := by
  simp [fevalA, hq]

/-- An assumption has a value only where its condition is `true`. -/
theorem feval_assume_cond {n : Int} {env : Env} {q b : Expr} {v : Value}
    (h : fevalA A G O P n env (.Assume q b) = .Ok v) :
    feval_boolA A G O P n env q = .Ok true := by
  cases hq : feval_boolA A G O P n env q with
  | Ok c =>
    cases c with
    | true => rfl
    | false => simp [fevalA, hq] at h
  | Stuck => simp [fevalA, hq] at h
  | OutOfFuel => simp [fevalA, hq] at h

/-- An assumption holds or fails only where its condition is `true`, as its body does. -/
theorem assume_inv {n : Int} {env : Env} {q b : Expr} {c : Bool}
    (h : ftruthA A G O P n env (.Assume q b) = .Ok c) :
    feval_boolA A G O P n env q = .Ok true ∧ ∃ m, ftruthA A G O P m env b = .Ok c := by
  have hf : Inox.FMono.propForm (.Assume q b) = false := rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf] at h
  obtain ⟨v, hv⟩ : ∃ v, fevalA A G O P n env (.Assume q b) = .Ok v := by
    cases hr : fevalA A G O P n env (.Assume q b) with
    | Ok v => exact ⟨v, rfl⟩
    | Stuck => rw [hr] at h; simp [Inox.FMono.leafT] at h
    | OutOfFuel => rw [hr] at h; simp [Inox.FMono.leafT] at h
  have hq := feval_assume_cond hv
  refine ⟨hq, ?_⟩
  rw [feval_assume_true hq] at h
  cases hpb : Inox.FMono.propForm b with
  | false =>
    rw [← Inox.FMono.ftruthA_leaf A G O P n env hpb] at h
    exact ⟨n, h⟩
  | true =>
    rw [Inox.FMono.feval_propForm hpb] at h
    simp only [Inox.FMono.leafT] at h
    split at h
    · cases h
    · exact ⟨n - 1, h⟩

/-- An assumption whose condition is `true` holds or fails as its body does. -/
theorem assume_of (hO : O.Sound) {n k : Int} {env : Env} {q b : Expr} {c : Bool}
    (hq : feval_boolA A G O P n env q = .Ok true) (hb : ftruthA A G O P k env b = .Ok c) :
    ∃ m, ftruthA A G O P m env (.Assume q b) = .Ok c := by
  refine ⟨max (max n (k + 1)) 1, ?_⟩
  have hf : Inox.FMono.propForm (.Assume q b) = false := rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf, feval_assume_true (bool_mono hO (show n ≤ max (max n (k + 1)) 1 by omega) hq)]
  cases hpb : Inox.FMono.propForm b with
  | false =>
    have hb' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (show k ≤ max (max n (k + 1)) 1 by omega) b env).ok hb
    rwa [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpb] at hb'
  | true =>
    rw [Inox.FMono.feval_propForm hpb]
    simp only [Inox.FMono.leafT]
    have hb' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _)
      (show k ≤ max (max n (k + 1)) 1 - 1 by omega) b env).ok hb
    split
    · omega
    · first
        | exact hb'
        | (split
           · exact hb'
           · next hn => exact absurd hpb hn)

end

/-- `lift-assumptions`: the assumption of `p` on a quantifier over parameters whose types have
values, of the assumption of `q` on `b`, where `q` doesn't read the parameters, is the assumption
of `p` and `q` on the quantifier of `b`. -/
def liftAsm (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Assume p (.Forall ps (.Assume q b)), .Assume (.And [p', q']) f' =>
    exprEq 1000 p p' && exprEq 1000 q q' && exprEq 1000 (.Forall ps b) f' &&
      avoids (param_ids ps) q && inhab ps
  | _, _ => false

theorem liftAsm_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : liftAsm Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold liftAsm at h
  split at h
  · next p ps q b p' q' f' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hp, hq⟩, hf⟩, hav⟩, hin⟩ := h
    rw [← exprEq_eq _ _ _ hp, ← exprEq_eq _ _ _ hq, ← exprEq_eq _ _ _ hf]
    obtain ⟨hpt, n1, hF⟩ := assume_inv ht
    rw [Inox.FMono.ftruth_forall] at hF
    cases env with
    | Env tys vars =>
    -- An instance binds the parameters, which `q` doesn't read.
    have hagree : ∀ vs, O.params_have_types P (.Env tys vars) vs ps = true →
        ∃ bs, (∀ m e, ftinstance noGraph O P m (.Env tys vars) ps vs e =
            ftruth noGraph O P m (.Env tys (append_env bs vars)) e) ∧
          ∀ m, feval_bool noGraph O P m (.Env tys (append_env bs vars)) q =
            feval_bool noGraph O P m (.Env tys vars) q := by
      intro vs hvs
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      refine ⟨bs, fun m e => by simp only [ftinstanceA, hbs], fun m => ?_⟩
      unfold feval_boolA
      rw [feval_avoids (fun x hx => lookup_append_out bs vars x
        (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)) q hav]
    -- `q` is `true`: an instance of the quantifier holds or fails.
    obtain ⟨mq, hqt⟩ : ∃ mq, feval_bool noGraph O P mq (.Env tys vars) q = .Ok true := by
      obtain ⟨vs, hvs, m, hm⟩ : ∃ vs, O.params_have_types P (.Env tys vars) vs ps = true ∧
          ∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs (.Assume q b) = .Ok r := by
        cases r with
        | false =>
          obtain ⟨_, vs, hvs, m, hm⟩ := (Inox.FMono.asmC_false_iff hO).1 hF
          exact ⟨vs, hvs, m, hm⟩
        | true =>
          obtain ⟨_, hall⟩ := (Inox.FMono.asmC_true_iff hO).1 hF
          obtain ⟨vs, hvs⟩ := inhab_vals hO ps hin (.Env tys vars)
          exact ⟨vs, hvs, hall vs hvs⟩
      obtain ⟨bs, hi, hqe⟩ := hagree vs hvs
      rw [hi] at hm
      exact ⟨m, by rw [← hqe m]; exact (assume_inv hm).1⟩
    -- Each instance of `assume q b` holds or fails as that of `b` does.
    have trans : ∀ vs c, O.params_have_types P (.Env tys vars) vs ps = true →
        (∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs (.Assume q b) = .Ok c) →
          ∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs b = .Ok c := by
      intro vs c hvs ⟨m, hm⟩
      obtain ⟨bs, hi, _⟩ := hagree vs hvs
      rw [hi] at hm
      obtain ⟨m', hm'⟩ := (assume_inv hm).2
      exact ⟨m', by rw [hi]; exact hm'⟩
    have hFb : asmC noGraph O P (.Env tys vars) ps b = some r := by
      cases r with
      | false =>
        obtain ⟨hw, vs, hvs, hm⟩ := (Inox.FMono.asmC_false_iff hO).1 hF
        exact (Inox.FMono.asmC_false_iff hO).2 ⟨hw, vs, hvs, trans vs false hvs hm⟩
      | true =>
        obtain ⟨hw, hall⟩ := (Inox.FMono.asmC_true_iff hO).1 hF
        exact (Inox.FMono.asmC_true_iff hO).2 ⟨hw, fun vs hvs => trans vs true hvs (hall vs hvs)⟩
    have hF' : ftruth noGraph O P 0 (.Env tys vars) (.Forall ps b) = .Ok r :=
      (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2 hFb
    have h1 := bool_mono hO (show fuel ≤ max mq fuel by omega) hpt
    have h2 := bool_mono hO (show mq ≤ max mq fuel by omega) hqt
    have hand : feval_bool noGraph O P (max mq fuel) (.Env tys vars) (.And [p, q]) = .Ok true := by
      unfold feval_boolA
      rw [fevalA]
      simp [feval_andA, h1, h2]
    exact assume_of hO hand hF'
  · cases h

end Inox.Steps.LiftAsm
