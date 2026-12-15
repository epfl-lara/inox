/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Drop
import Inox.TypingClass

/-!
# Steps of the rule `lift-assumptions`

The assumption of the body of a quantifier that doesn't read the parameters of the quantifier is
one of the quantifier: Inox's simplifier makes `assume (and p q) (forall ps b)` of
`assume p (forall ps (assume q b))` (`liftAsm`). Where the source holds or fails, `p` is `true`
and the quantifier over `assume q b` holds or fails; an instance of it, which there is where the
types of the parameters have values, gives that `q` is `true`, as `q` has the value in each
instance that it has outside (`Drop.feval_avoids`). Then each instance of `assume q b` holds or
fails as that of `b` does (`assume_inv`, `assume_of`), and so do the quantifiers.

The condition `q` is of the fragment of `Drop.avoids`, or of any form where no parameter is free in
it (`Drop.offX`, through the locality of evaluation), and the types of the parameters are those of
`Drop.inhab`.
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
theorem assume_inv (hA : Inox.FLocal.ALocal A) {n : Int} {env : Env} {q b : Expr} {c : Bool}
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
    · exact ⟨n - 1, by rw [← Inox.FLocal.ftruth_capture hA]; exact h⟩

/-- An assumption whose condition is `true` holds or fails as its body does. -/
theorem assume_of (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {n k : Int} {env : Env} {q b : Expr} {c : Bool}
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
    · rw [Inox.FLocal.ftruth_capture hA]; exact hb'

end

/-- The assumptions of `qs`, in order, on `b`. -/
def asmChain : List Expr → Expr → Expr
  | [], b => b
  | q :: qs, b => .Assume q (asmChain qs b)

/-- The first `n` assumptions of `e`, and their body. -/
def peel : Nat → Expr → Option (List Expr × Expr)
  | 0, b => some ([], b)
  | n + 1, .Assume q b => (peel n b).map fun r => (q :: r.1, r.2)
  | _ + 1, _ => none

theorem peel_eq : ∀ {n : Nat} {e : Expr} {qs : List Expr} {b : Expr},
    peel n e = some (qs, b) → e = asmChain qs b
  | 0, e, qs, b, h => by
    simp only [peel, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | n + 1, e, qs, b, h => by
    cases e with
    | Assume q b0 =>
      simp only [peel] at h
      cases hp : peel n b0 with
      | none => simp [hp] at h
      | some r =>
        obtain ⟨qs', b'⟩ := r
        simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [peel_eq hp]
        rfl
    | _ => simp [peel] at h

/-- The conjunction of `ss`, or its only operand. -/
def andJoin : List Expr → Expr
  | [s] => s
  | ss => .And ss

/-- The conditions that the assumptions of `qs` after those of `seen` become when lifted: each
under the conjunction of those before it. -/
def lifts (seen : List Expr) : List Expr → List Expr
  | [] => []
  | q :: qs => (if seen.isEmpty then q else .Implies (andJoin seen) q) :: lifts (seen ++ [q]) qs

/-- `lift-assumptions`: the assumption of `p` on a quantifier over parameters whose types have
values, of assumptions of `q1, ..., qn` on `b`, where the `qs` don't read the parameters, is the
assumption of `p`, `q1`, `q1 => q2`, ... on the quantifier of `b`. -/
def liftAsm (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Assume p (.Forall ps B), .Assume (.And (p' :: cs)) f' =>
    match peel cs.length B with
    | some (qs, b) =>
      exprEq 1000 p p' && exprEq 1000 (.And (lifts [] qs)) (.And cs) &&
        exprEq 1000 (.Forall ps b) f' &&
        qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q) && inhab ps
    | none => false
  | _, _ => false

section
variable {O : Oracle} {P : Program}

/-- The assumptions of a chain that holds or fails are `true`, and the body holds or fails. -/
theorem chain_inv {E : Env} : ∀ {qs : List Expr} {b : Expr} {n : Int} {c : Bool},
    ftruth noGraph O P n E (asmChain qs b) = .Ok c →
      (∀ q ∈ qs, ∃ k, feval_bool noGraph O P k E q = .Ok true) ∧
        ∃ m, ftruth noGraph O P m E b = .Ok c
  | [], _, n, _, h => ⟨fun _ hq => by simp at hq, n, h⟩
  | q :: qs, b, n, c, h => by
    obtain ⟨hq, m, hm⟩ := assume_inv Inox.FLocal.asmC_local h
    obtain ⟨hqs, m', hm'⟩ := chain_inv (qs := qs) hm
    refine ⟨fun q' hq' => ?_, m', hm'⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact ⟨n, hq⟩
    · exact hqs q' hq'

/-- Conditions that are each `true` with some fuel are all `true` with one. -/
theorem common_fuel (hO : O.Sound) {E : Env} : ∀ (qs : List Expr),
    (∀ q ∈ qs, ∃ k, feval_bool noGraph O P k E q = .Ok true) →
      ∃ K, ∀ q ∈ qs, feval_bool noGraph O P K E q = .Ok true
  | [], _ => ⟨0, fun _ hq => by simp at hq⟩
  | q :: qs, h => by
    obtain ⟨k, hk⟩ := h q List.mem_cons_self
    obtain ⟨K, hK⟩ := common_fuel hO qs fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    refine ⟨max k K, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact bool_mono hO (show k ≤ max k K by omega) hk
    · exact bool_mono hO (show K ≤ max k K by omega) (hK q' hq')

theorem and_val {n : Int} {E : Env} : ∀ {es : List Expr},
    (∀ q ∈ es, feval_bool noGraph O P n E q = .Ok true) →
      feval noGraph O P n E (.And es) = .Ok (.BoolV true)
  | [], _ => by simp [fevalA, feval_andA]
  | e :: es, h => by
    have ih := and_val (es := es) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have he := h e List.mem_cons_self
    simp only [fevalA] at ih ⊢
    rw [feval_andA]
    simp [he, ih]

theorem bool_of_val {n : Int} {E : Env} {e : Expr} {c : Bool}
    (h : feval noGraph O P n E e = .Ok (.BoolV c)) : feval_bool noGraph O P n E e = .Ok c := by
  unfold feval_boolA
  rw [h]

theorem and_true {n : Int} {E : Env} {es : List Expr}
    (h : ∀ q ∈ es, feval_bool noGraph O P n E q = .Ok true) :
    feval_bool noGraph O P n E (.And es) = .Ok true :=
  bool_of_val (and_val h)

theorem andJoin_true {n : Int} {E : Env} {ss : List Expr}
    (h : ∀ q ∈ ss, feval_bool noGraph O P n E q = .Ok true) :
    feval_bool noGraph O P n E (andJoin ss) = .Ok true := by
  unfold andJoin
  split
  · exact h _ List.mem_cons_self
  · exact and_true h

theorem lifts_true {n : Int} {E : Env} : ∀ (seen qs : List Expr),
    (∀ q ∈ seen ++ qs, feval_bool noGraph O P n E q = .Ok true) →
      ∀ c ∈ lifts seen qs, feval_bool noGraph O P n E c = .Ok true
  | _, [], _, c, hc => by simp [lifts] at hc
  | seen, q :: qs, h, c, hc => by
    simp only [lifts, List.mem_cons] at hc
    rcases hc with rfl | hc
    · have hq := h q (by simp)
      split
      · exact hq
      · have hs := andJoin_true (n := n) (E := E) (ss := seen) fun s hs => h s (by simp [hs])
        apply bool_of_val
        simp only [fevalA]
        simp [hs, hq]
    · exact lifts_true (seen ++ [q]) qs (fun s hs => h s (by simp at hs ⊢; exact hs)) c hc

end

theorem liftAsm_sound {O : Oracle} {P : Program} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {Fs : List Fact}
    {t t' : Expr} (h : liftAsm Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold liftAsm at h
  split at h
  · next p ps B p' cs f' =>
    split at h
    · next qs b hpeel =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hp, hcs⟩, hf⟩, hav⟩, hin⟩ := h
      have hcs' := exprEq_eq _ _ _ hcs
      simp only [Expr.And.injEq] at hcs'
      rw [← exprEq_eq _ _ _ hp, ← hcs', ← exprEq_eq _ _ _ hf]
      rw [peel_eq hpeel] at ht
      have havq : ∀ q ∈ qs, (avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
        fun q hq => List.all_eq_true.mp hav q hq
      obtain ⟨hpt, n1, hF⟩ := assume_inv Inox.FLocal.asmC_local ht
      rw [Inox.FMono.ftruth_forall] at hF
      cases env with
      | Env tys vars =>
      -- An instance binds the parameters, which the conditions don't read.
      have hagree : ∀ vs, (O.WFC (.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
            O.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) →
          ∃ bs, (∀ m e, ftinstance noGraph O P m (.Env tys vars) ps vs e =
              ftruth noGraph O P m (.Env tys (append_env bs vars)) e) ∧
            ∀ q ∈ qs, ∀ m, feval_bool noGraph O P m (.Env tys (append_env bs vars)) q =
              feval_bool noGraph O P m (.Env tys vars) q := by
        intro vs hvs
        obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
          (by rw [param_ids_length]; exact hTW.length_of_open hvs)
        refine ⟨bs, fun m e => by simp only [ftinstanceA, hbs], fun q hq m => ?_⟩
        unfold feval_boolA
        rcases Bool.or_eq_true_iff.mp (havq q hq) with hq' | hq'
        · rw [feval_avoids (fun x hx => lookup_append_out bs vars x
            (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)) q hq']
        · rw [(Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 q (Nat.lt_succ_self _) m tys _ _
            (agree_off hq' bs vars (fun x hx => by rwa [Inox.Scoped.bind_all_keys hbs] at hx))]
      -- The conditions are `true`: an instance of the quantifier holds or fails.
      obtain ⟨K, hK⟩ : ∃ K, ∀ q ∈ qs, feval_bool noGraph O P K (.Env tys vars) q = .Ok true := by
        obtain ⟨vs, hvs, m, hm⟩ : ∃ vs, (O.WFC (.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
            O.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) ∧
            ∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs (asmChain qs b) = .Ok r := by
          cases r with
          | false =>
            obtain ⟨vs, -, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hF
            exact ⟨vs, fun _ => hvs, m, hm⟩
          | true =>
            have hall := (Inox.FLocal.asmC_true_iff hO).1 hF
            obtain ⟨vs, hvs⟩ := inhab_vals hO ps hin (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))
            exact ⟨vs, fun _ => hvs, hall vs fun _ => hvs⟩
        obtain ⟨bs, hi, hqe⟩ := hagree vs hvs
        rw [hi] at hm
        refine common_fuel hO qs fun q hq => ?_
        obtain ⟨k, hk⟩ := (chain_inv hm).1 q hq
        exact ⟨k, by rw [← hqe q hq k]; exact hk⟩
      -- Each instance of the chain holds or fails as that of `b` does.
      have trans : ∀ vs c, (O.WFC (.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
            O.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) →
          (∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs (asmChain qs b) = .Ok c) →
            ∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs b = .Ok c := by
        intro vs c hvs ⟨m, hm⟩
        obtain ⟨bs, hi, _⟩ := hagree vs hvs
        rw [hi] at hm
        obtain ⟨m', hm'⟩ := (chain_inv hm).2
        exact ⟨m', by rw [hi]; exact hm'⟩
      have hFb : asmC noGraph O P (.Env tys vars) ps b = some r := by
        cases r with
        | false =>
          obtain ⟨vs, hw, hvs, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hF
          exact (Inox.FLocal.asmC_false_iff hO).2 ⟨vs, hw, hvs, trans vs false (fun _ => hvs) hm⟩
        | true =>
          have hall := (Inox.FLocal.asmC_true_iff hO).1 hF
          exact (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs => trans vs true hvs (hall vs hvs)
      have hF' : ftruth noGraph O P 0 (.Env tys vars) (.Forall ps b) = .Ok r :=
        (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2 hFb
      have h1 := bool_mono hO (show fuel ≤ max K fuel by omega) hpt
      have hand : feval_bool noGraph O P (max K fuel) (.Env tys vars) (.And (p :: lifts [] qs)) =
          .Ok true := by
        refine and_true fun c hc => ?_
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h1
        · exact lifts_true [] qs (fun q hq => bool_mono hO (show K ≤ max K fuel by omega)
            (hK q (by simpa using hq))) c hc
      exact assume_of hO Inox.FLocal.asmC_local hand hF'
    · cases h
  · cases h

end Inox.Steps.LiftAsm
