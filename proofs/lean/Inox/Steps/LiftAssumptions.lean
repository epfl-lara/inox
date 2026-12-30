/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Drop
public import Inox.TypingClass
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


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

theorem liftAsm_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {Fs : List Fact}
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
            have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hF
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
          have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hF
          exact (Inox.FLocal.asmC_true_iff_total hO hpf).2 fun vs hvs => trans vs true hvs (hall vs hvs)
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

/-! ## Bare `Forall` lifting and `PropAssume` / `PropAnd` / `PropImplies` combinations -/

/-- A nested chain of boolean `Assume` and propositional `PropAssume` assumptions. -/
def pAsmChain : List (Bool × Expr) → Expr → Expr
  | [], b => b
  | (false, q) :: pqs, b => .Assume q (pAsmChain pqs b)
  | (true, q) :: pqs, b => .PropAssume q (pAsmChain pqs b)

/-- Peel `n` boolean (`Assume`) or propositional (`PropAssume`) assumptions off an expression. -/
def peelP : Nat → Expr → Option (List (Bool × Expr) × Expr)
  | 0, b => some ([], b)
  | n + 1, .Assume q b => (peelP n b).map fun r => ((false, q) :: r.1, r.2)
  | n + 1, .PropAssume q b => (peelP n b).map fun r => ((true, q) :: r.1, r.2)
  | _ + 1, _ => none

theorem peelP_eq : ∀ {n : Nat} {e : Expr} {pqs : List (Bool × Expr)} {b : Expr},
    peelP n e = some (pqs, b) → e = pAsmChain pqs b
  | 0, e, pqs, b, h => by
    simp only [peelP, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | n + 1, e, pqs, b, h => by
    cases e with
    | Assume q body =>
      simp only [peelP, Option.map_eq_some_iff] at h
      obtain ⟨⟨pqs', b'⟩, hp, hr⟩ := h
      simp only [Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      simp only [pAsmChain, peelP_eq hp]
    | PropAssume q body =>
      simp only [peelP, Option.map_eq_some_iff] at h
      obtain ⟨⟨pqs', b'⟩, hp, hr⟩ := h
      simp only [Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      simp only [pAsmChain, peelP_eq hp]
    | _ => simp [peelP] at h

theorem pAsmChain_false : ∀ (qs : List Expr) (b : Expr),
    pAsmChain (qs.map (false, ·)) b = asmChain qs b
  | [], _ => rfl
  | q :: qs, b => by simp only [List.map, pAsmChain, asmChain, pAsmChain_false qs b]

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem ftruth_of_feval_bool {n : Int} {env : Env} {q : Expr} {b : Bool}
    (h : feval_boolA A G O P n env q = .Ok b) : ftruthA A G O P n env q = .Ok b := by
  unfold feval_boolA at h
  cases hv : fevalA A G O P n env q with
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h
  | Ok v =>
    rw [hv] at h
    cases v <;> simp at h; subst h
    exact Inox.FMono.ftruth_of_bool hv

theorem truth_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {c : Bool}
    (h : ftruth noGraph O P n env e = .Ok c) : ftruth noGraph O P m env e = .Ok c :=
  (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hnm e env).ok h

/-- The truth of a propositional assumption requires its condition to be true at some fuel and
its body to have that truth at some fuel. -/
theorem propAssume_inv (hO : O.Sound) {n : Int} {env : Env} {q b : Expr} {c : Bool}
    (h : ftruth noGraph O P n env (.PropAssume q b) = .Ok c) :
    (∃ k, ftruth noGraph O P k env q = .Ok true) ∧ ∃ m, ftruth noGraph O P m env b = .Ok c := by
  have hf : Inox.FMono.propForm (.PropAssume q b) = false := rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf] at h
  cases hv : fevalA (asmC noGraph O P) noGraph O P n env (.PropAssume q b) with
  | Stuck => rw [hv] at h; simp [Inox.FMono.leafT] at h
  | OutOfFuel => rw [hv] at h; simp [Inox.FMono.leafT] at h
  | Ok v =>
    rw [hv] at h
    unfold Inox.FMono.leafT at h
    rw [fevalA] at hv
    cases hq : (asmC noGraph O P).as env q with
    | none => rw [hq] at hv; simp at hv
    | some bb =>
      rw [hq] at hv
      cases bb with
      | false => simp at hv
      | true =>
        simp only at hv
        refine ⟨(Inox.FMono.asmC_as_iff hO).1 hq, ?_⟩
        by_cases hpb : Inox.FMono.propForm b = true
        · rw [Inox.FMono.feval_propForm hpb] at hv
          cases hv
          dsimp only at h
          split at h
          · cases h
          · exact ⟨n - 1, by rw [← Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]; exact h⟩
        · have hb : Inox.FMono.propForm b = false := Bool.eq_false_iff.mpr hpb
          refine ⟨n, ?_⟩
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hb, hv]
          simpa [Inox.FMono.leafT] using h

/-- A propositional assumption whose condition is true and whose body has truth `c` has truth `c`
at some fuel. -/
theorem propAssume_of (hO : O.Sound) {n k : Int} {env : Env}
    {q b : Expr} {c : Bool} (hq : ftruth noGraph O P n env q = .Ok true)
    (hb : ftruth noGraph O P k env b = .Ok c) :
    ∃ m, ftruth noGraph O P m env (.PropAssume q b) = .Ok c := by
  refine ⟨max (k + 1) 1, ?_⟩
  have hm : ¬ max (k + 1) 1 ≤ 0 := by omega
  have hf : Inox.FMono.propForm (.PropAssume q b) = false := rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf]
  have hev : fevalA (asmC noGraph O P) noGraph O P (max (k + 1) 1) env (.PropAssume q b) =
      fevalA (asmC noGraph O P) noGraph O P (max (k + 1) 1) env b := by
    rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨n, hq⟩]
  rw [hev]
  by_cases hpb : Inox.FMono.propForm b = true
  · have hb' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _)
      (show k ≤ max (k + 1) 1 - 1 by omega) b env).ok hb
    rw [Inox.FMono.feval_propForm hpb]
    simp only [Inox.FMono.leafT, hm, ↓reduceIte, hpb,
      Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
    exact hb'
  · have hb_f : Inox.FMono.propForm b = false := Bool.eq_false_iff.mpr hpb
    have hb' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _)
      (show k ≤ max (k + 1) 1 by omega) b env).ok hb
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hb_f] at hb'
    exact hb'

end

section
variable {O : Oracle} {P : Program}

theorem pChain_inv (hO : O.Sound) {E : Env} : ∀ {pqs : List (Bool × Expr)} {b : Expr} {n : Int} {c : Bool},
    ftruth noGraph O P n E (pAsmChain pqs b) = .Ok c →
      (∀ pq ∈ pqs, ∃ k, ftruth noGraph O P k E pq.2 = .Ok true ∧
          (pq.1 = false → feval_bool noGraph O P k E pq.2 = .Ok true)) ∧
        ∃ m, ftruth noGraph O P m E b = .Ok c
  | [], _, n, _, h => ⟨fun _ hm => by simp at hm, n, h⟩
  | (false, q) :: pqs, b, _, _, h => by
    obtain ⟨hq, _, hm⟩ := assume_inv Inox.FLocal.asmC_local h
    have hih := pChain_inv hO hm
    refine ⟨fun x hx => ?_, hih.2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, ftruth_of_feval_bool hq, fun _ => hq⟩
    · exact hih.1 x hx
  | (true, q) :: pqs, b, _, _, h => by
    obtain ⟨⟨k, hq⟩, _, hm⟩ := propAssume_inv hO h
    have hih := pChain_inv hO hm
    refine ⟨fun x hx => ?_, hih.2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨k, hq, fun h0 => by cases h0⟩
    · exact hih.1 x hx

theorem common_truth_fuel (hO : O.Sound) {E : Env} : ∀ (pqs : List (Bool × Expr)),
    (∀ pq ∈ pqs, ∃ k, ftruth noGraph O P k E pq.2 = .Ok true ∧
        (pq.1 = false → feval_bool noGraph O P k E pq.2 = .Ok true)) →
      ∃ K, ∀ pq ∈ pqs, ftruth noGraph O P K E pq.2 = .Ok true ∧
          (pq.1 = false → feval_bool noGraph O P K E pq.2 = .Ok true)
  | [], _ => ⟨0, fun _ h => by simp at h⟩
  | pq :: pqs, h => by
    obtain ⟨k, hkt, hkb⟩ := h pq List.mem_cons_self
    obtain ⟨K, hK⟩ := common_truth_fuel hO pqs fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨max k K, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨truth_mono hO (by omega) hkt, fun h0 => bool_mono hO (by omega) (hkb h0)⟩
    · obtain ⟨hxt, hxb⟩ := hK x hx
      exact ⟨truth_mono hO (by omega) hxt, fun h0 => bool_mono hO (by omega) (hxb h0)⟩

theorem forall_lift_core (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered)
    {ps : List Param} {pqs : List (Bool × Expr)} {b : Expr}
    {tys : List TypeBinding} {vars : List Binding} {r : Bool}
    (hav : pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true)
    (hin : inhab ps = true)
    (hF : asmC noGraph O P (.Env tys vars) ps (pAsmChain pqs b) = some r) :
    (∃ K, ∀ pq ∈ pqs, ftruth noGraph O P K (.Env tys vars) pq.2 = .Ok true ∧
        (pq.1 = false → feval_bool noGraph O P K (.Env tys vars) pq.2 = .Ok true)) ∧
      ftruth noGraph O P 0 (.Env tys vars) (.Forall ps b) = .Ok r := by
  have havq := List.all_eq_true.mp hav
  have hagree : ∀ vs, (O.WFC (.params_have_types P
        (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P
        (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) →
      ∃ bs, (∀ m e, ftinstance noGraph O P m (.Env tys vars) ps vs e =
          ftruth noGraph O P m (.Env tys (append_env bs vars)) e) ∧
        ∀ pq ∈ pqs, ∀ m,
          ftruth noGraph O P m (.Env tys (append_env bs vars)) pq.2 =
            ftruth noGraph O P m (.Env tys vars) pq.2 ∧
          feval_bool noGraph O P m (.Env tys (append_env bs vars)) pq.2 =
            feval_bool noGraph O P m (.Env tys vars) pq.2 := by
    intro vs hvs
    obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
      (by rw [param_ids_length]; exact hTW.length_of_open hvs)
    refine ⟨bs, fun m e => by simp only [ftinstanceA, hbs], fun pq hpq m => ?_⟩
    rcases Bool.or_eq_true_iff.mp (havq pq hpq) with hq' | hq'
    · have hlk : ∀ x, x ∉ param_ids ps →
          lookup_var (append_env bs vars) x = lookup_var vars x := fun x hx =>
        lookup_append_out bs vars x (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)
      refine ⟨ftruth_avoids hlk hq', ?_⟩
      unfold feval_boolA
      rw [feval_avoids hlk pq.2 hq']
    · have hagr := agree_off hq' bs vars
        (fun x hx => by rwa [Inox.Scoped.bind_all_keys hbs] at hx)
      refine ⟨(Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 pq.2 (Nat.lt_succ_self _)
        m tys _ _ hagr, ?_⟩
      unfold feval_boolA
      rw [(Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 pq.2 (Nat.lt_succ_self _)
        m tys _ _ hagr]
  obtain ⟨K, hK⟩ : ∃ K, ∀ pq ∈ pqs, ftruth noGraph O P K (.Env tys vars) pq.2 = .Ok true ∧
      (pq.1 = false → feval_bool noGraph O P K (.Env tys vars) pq.2 = .Ok true) := by
    obtain ⟨vs, hvs, m, hm⟩ : ∃ vs, (O.WFC (.params_have_types P
          (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
        O.params_have_types P
          (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) ∧
        ∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs (pAsmChain pqs b) = .Ok r := by
      cases r with
      | false =>
        obtain ⟨vs, -, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hF
        exact ⟨vs, fun _ => hvs, m, hm⟩
      | true =>
        have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hF
        obtain ⟨vs, hvs⟩ := inhab_vals hO ps hin
          (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))
        exact ⟨vs, fun _ => hvs, hall vs fun _ => hvs⟩
    obtain ⟨bs, hi, heq⟩ := hagree vs hvs
    rw [hi] at hm
    obtain ⟨hpqs, _⟩ := pChain_inv hO hm
    refine common_truth_fuel hO pqs fun pq hpq => ?_
    obtain ⟨k, hkt, hkb⟩ := hpqs pq hpq
    rw [(heq pq hpq k).1, (heq pq hpq k).2] at *
    exact ⟨k, hkt, hkb⟩
  have trans : ∀ vs c, (O.WFC (.params_have_types P
        (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P
        (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) →
      (∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs (pAsmChain pqs b) = .Ok c) →
        ∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs b = .Ok c := by
    intro vs c hvs ⟨m, hm⟩
    obtain ⟨bs, hi, _⟩ := hagree vs hvs
    rw [hi] at hm
    obtain ⟨m', hm'⟩ := (pChain_inv hO hm).2
    exact ⟨m', by rw [hi]; exact hm'⟩
  have hFb : asmC noGraph O P (.Env tys vars) ps b = some r := by
    cases r with
    | false =>
      obtain ⟨vs, hwv, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hF
      exact (Inox.FLocal.asmC_false_iff hO).2 ⟨vs, hwv, hvs, trans vs false (fun _ => hvs) ⟨m, hm⟩⟩
    | true =>
      have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hF
      exact (Inox.FLocal.asmC_true_iff_total hO hpf).2 fun vs hvs => trans vs true hvs (hall vs hvs)
  exact ⟨⟨K, hK⟩, (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2 hFb⟩

def propJoin : List Expr → Expr
  | [s] => s
  | ss => .PropAnd ss

theorem propAnd_true {n : Int} {E : Env} : ∀ {es : List Expr},
    (∀ q ∈ es, ftruth noGraph O P n E q = .Ok true) →
      ftruth noGraph O P n E (.PropAnd es) = .Ok true
  | [], _ => by rw [ftruthA, ftruth_allA]
  | e :: es, h => by
    rw [ftruthA, ftruth_allA]
    have h1 := h e List.mem_cons_self
    have h2 : ftruth noGraph O P n E (.PropAnd es) = .Ok true :=
      propAnd_true (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [ftruthA] at h2
    simp [h1, h2]

theorem propJoin_true {n : Int} {E : Env} {ss : List Expr}
    (h : ∀ q ∈ ss, ftruth noGraph O P n E q = .Ok true) :
    ftruth noGraph O P n E (propJoin ss) = .Ok true := by
  unfold propJoin
  split
  · exact h _ List.mem_cons_self
  · exact propAnd_true h

theorem propImplies_true {n : Int} {E : Env} {a b : Expr}
    (ha : ftruth noGraph O P n E a = .Ok true) (hb : ftruth noGraph O P n E b = .Ok true) :
    ftruth noGraph O P n E (.PropImplies a b) = .Ok true := by
  rw [ftruthA]; simp [ha, hb]

theorem implies_true {n : Int} {E : Env} {a b : Expr}
    (ha : feval_bool noGraph O P n E a = .Ok true)
    (hb : feval_bool noGraph O P n E b = .Ok true) :
    feval_bool noGraph O P n E (.Implies a b) = .Ok true := by
  unfold feval_boolA
  rw [fevalA, ha]
  simp only [↓reduceDIte, hb]

theorem eval_and_mem {n : Int} {E : Env} : ∀ {es : List Expr},
    feval_bool noGraph O P n E (.And es) = .Ok true →
      ∀ e ∈ es, feval_bool noGraph O P n E e = .Ok true
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
    unfold feval_boolA at h
    rw [fevalA, feval_andA] at h
    cases ha : feval_bool noGraph O P n E a with
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h
    | Ok ba =>
      rw [ha] at h
      cases ba
      · simp at h
      · simp only [↓reduceDIte] at h
        have h' : feval_bool noGraph O P n E (.And es) = .Ok true := by
          unfold feval_boolA; rw [fevalA]; exact h
        rcases List.mem_cons.mp he with rfl | he
        · exact ha
        · exact eval_and_mem h' e he

theorem ftruth_and_mem {n : Int} {E : Env} : ∀ {es : List Expr},
    ftruth noGraph O P n E (.PropAnd es) = .Ok true →
      ∀ e ∈ es, ftruth noGraph O P n E e = .Ok true
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
    rw [ftruthA, ftruth_allA] at h
    cases ha : ftruth noGraph O P n E a with
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h
    | Ok ba =>
      rw [ha] at h
      cases ba
      · simp at h
      · simp only [↓reduceDIte] at h
        have h' : ftruth noGraph O P n E (.PropAnd es) = .Ok true := by
          rw [ftruthA]; exact h
        rcases List.mem_cons.mp he with rfl | he
        · exact ha
        · exact ftruth_and_mem h' e he

end

/-- `lift-assumptions` on bare quantifiers `(forall ps (assume qs b))` (without an outer `Assume`),
lifting `qs` outside the quantifier as `Assume (andJoin (lifts [] qs)) (Forall ps b)` or
`Assume (And qs) (Forall ps b)`. -/
def liftAsmBare (_ : List Fact) (t t' : Expr) : Bool :=
  (match t, t' with
  | .Forall ps B, .Assume (.And cs) f' =>
    !cs.isEmpty &&
    match peel cs.length B with
    | some (qs, b) =>
      (exprEq 1000 (.And (lifts [] qs)) (.And cs) || exprEq 1000 (.And qs) (.And cs)) &&
        exprEq 1000 (.Forall ps b) f' &&
        qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q) && inhab ps
    | none => false
  | _, _ => false) ||
  (match t, t' with
  | .Forall ps B, .Assume q' f' =>
    match peel 1 B with
    | some ([q], b) =>
      exprEq 1000 q q' && exprEq 1000 (.Forall ps b) f' &&
        (avoids (param_ids ps) q || offX (param_ids ps) q) && inhab ps
    | _ => false
  | _, _ => false)

theorem liftAsmBare_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {Fs : List Fact} {t t' : Expr} (h : liftAsmBare Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold liftAsmBare at h
  rcases env with ⟨tys, vars⟩
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · split at h1
    · next ps B cs f' =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with ⟨_, h1⟩
      cases hp : peel cs.length B with
      | none => simp [hp] at h1
      | some r0 =>
        rcases r0 with ⟨qs, b⟩
        simp only [hp, Bool.and_eq_true, Bool.or_eq_true] at h1
        rcases h1 with ⟨⟨⟨heq, hf⟩, hav⟩, hin⟩
        have hB : B = pAsmChain (qs.map (false, ·)) b := by
          rw [pAsmChain_false, peel_eq hp]
        rw [← exprEq_eq _ _ _ hf]
        have hF : asmC noGraph O P (.Env tys vars) ps (pAsmChain (qs.map (false, ·)) b) = some r := by
          rw [← hB]; exact (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 ht
        have hav' : (qs.map (false, ·)).all
            (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true := by
          simpa [List.all_map] using hav
        obtain ⟨⟨K, hK⟩, hF'⟩ := forall_lift_core hO hpf hTW hav' hin hF
        have hKb : ∀ q ∈ qs, feval_bool noGraph O P K (.Env tys vars) q = .Ok true :=
          fun q hq => (hK (false, q) (List.mem_map_of_mem hq)).2 rfl
        have hand : feval_bool noGraph O P K (.Env tys vars) (.And cs) = .Ok true := by
          rcases heq with heq | heq
          · rw [← exprEq_eq _ _ _ heq]
            exact and_true fun c hc => lifts_true [] qs (fun q hq => hKb q (by simpa using hq)) c hc
          · rw [← exprEq_eq _ _ _ heq]
            exact and_true hKb
        exact assume_of hO Inox.FLocal.asmC_local hand hF'
    · cases h1
  · split at h2
    · next ps B q' f' =>
      cases hp : peel 1 B with
      | none => simp [hp] at h2
      | some r0 =>
        rcases r0 with ⟨qs, b⟩
        cases qs with
        | nil => simp [hp] at h2
        | cons q qs1 =>
          cases qs1 with
          | cons _ _ => simp [hp] at h2
          | nil =>
            simp only [hp, Bool.and_eq_true] at h2
            rcases h2 with ⟨⟨⟨hq, hf⟩, hav⟩, hin⟩
            rw [← exprEq_eq _ _ _ hq, ← exprEq_eq _ _ _ hf]
            have hB : B = pAsmChain [(false, q)] b := by
              simpa [pAsmChain, asmChain] using peel_eq hp
            have hF : asmC noGraph O P (.Env tys vars) ps (pAsmChain [(false, q)] b) = some r := by
              rw [← hB]; exact (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 ht
            have hav' : [(false, q)].all
                (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true := by
              simpa using hav
            obtain ⟨⟨K, hK⟩, hF'⟩ := forall_lift_core hO hpf hTW hav' hin hF
            have hqK := (hK (false, q) List.mem_cons_self).2 rfl
            exact assume_of hO Inox.FLocal.asmC_local hqK hF'
    · cases h2

def propMatchConj (seen : List (Bool × Expr)) (e : Expr) : Bool :=
  let es := seen.map Prod.snd
  (seen.all (fun x => !x.1) && (exprEq 1000 (andJoin es) e || exprEq 1000 (.And es) e)) ||
    exprEq 1000 (propJoin es) e || exprEq 1000 (.PropAnd es) e

def propMatchOne (onlyBool : Bool) (seen : List (Bool × Expr)) (pq : Bool × Expr) (c : Expr) : Bool :=
  exprEq 1000 pq.2 c ||
  (!seen.isEmpty && match c with
    | .Implies l r =>
      !pq.1 && seen.all (fun x => !x.1) &&
      (exprEq 1000 (andJoin (seen.map Prod.snd)) l ||
        exprEq 1000 (.And (seen.map Prod.snd)) l) &&
      exprEq 1000 pq.2 r
    | .PropImplies l r => !onlyBool && propMatchConj seen l && exprEq 1000 pq.2 r
    | _ => false)

def propMatchStep (onlyBool : Bool) (seen : List (Bool × Expr)) :
    List (Bool × Expr) → List Expr → Bool
  | [], [] => true
  | pq :: pqs, c :: cs =>
    (!onlyBool || !pq.1) && propMatchOne onlyBool seen pq c &&
      propMatchStep onlyBool (seen ++ [pq]) pqs cs
  | _, _ => false

def stripPrefix : List Expr → List Expr → Option (List Expr)
  | [], cs => some cs
  | p :: ps, c :: cs => if exprEq 1000 p c then stripPrefix ps cs else none
  | _, _ => none

theorem propMatchConj_true {O : Oracle} {P : Program} {n : Int} {E : Env}
    {seen : List (Bool × Expr)} {e : Expr} (h : propMatchConj seen e = true)
    (hs : ∀ x ∈ seen, ftruth noGraph O P n E x.2 = .Ok true ∧
      (x.1 = false → feval_bool noGraph O P n E x.2 = .Ok true)) :
    ftruth noGraph O P n E e = .Ok true := by
  unfold propMatchConj at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((⟨hb, heq | heq⟩ | heq) | heq)
  · rw [← exprEq_eq _ _ _ heq]
    refine ftruth_of_feval_bool (andJoin_true fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hs y hy).2 (by simpa using (List.all_eq_true.mp hb y hy))
  · rw [← exprEq_eq _ _ _ heq]
    refine ftruth_of_feval_bool (and_true fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hs y hy).2 (by simpa using (List.all_eq_true.mp hb y hy))
  · rw [← exprEq_eq _ _ _ heq]
    refine propJoin_true fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hs y hy).1
  · rw [← exprEq_eq _ _ _ heq]
    refine propAnd_true fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hs y hy).1

theorem propMatchOne_true {O : Oracle} {P : Program} {n : Int} {E : Env}
    {onlyBool : Bool} {seen : List (Bool × Expr)} {pq : Bool × Expr} {c : Expr}
    (hb : (!onlyBool || !pq.1) = true) (hm : propMatchOne onlyBool seen pq c = true)
    (hpq : ftruth noGraph O P n E pq.2 = .Ok true ∧
      (pq.1 = false → feval_bool noGraph O P n E pq.2 = .Ok true))
    (hs : ∀ x ∈ seen, ftruth noGraph O P n E x.2 = .Ok true ∧
      (x.1 = false → feval_bool noGraph O P n E x.2 = .Ok true)) :
    ftruth noGraph O P n E c = .Ok true ∧
      (onlyBool = true → feval_bool noGraph O P n E c = .Ok true) := by
  unfold propMatchOne at hm
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
  rcases hm with hm | ⟨-, hm⟩
  · rw [← exprEq_eq _ _ _ hm]
    refine ⟨hpq.1, fun ho => ?_⟩
    subst ho
    simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hb
    exact hpq.2 hb
  · split at hm
    · next l r =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hm
      rcases hm with ⟨⟨⟨hp1, hsb⟩, hl⟩, hr⟩
      have hp1' : pq.1 = false := by simpa using hp1
      have hrb : feval_bool noGraph O P n E r = .Ok true := by
        rw [← exprEq_eq _ _ _ hr]; exact hpq.2 hp1'
      have hlb : feval_bool noGraph O P n E l = .Ok true := by
        rcases hl with hl | hl
        · rw [← exprEq_eq _ _ _ hl]
          refine andJoin_true fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact (hs y hy).2 (by simpa using (List.all_eq_true.mp hsb y hy))
        · rw [← exprEq_eq _ _ _ hl]
          refine and_true fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact (hs y hy).2 (by simpa using (List.all_eq_true.mp hsb y hy))
      have him := implies_true hlb hrb
      exact ⟨ftruth_of_feval_bool him, fun _ => him⟩
    · next l r =>
      simp only [Bool.and_eq_true] at hm
      rcases hm with ⟨⟨hno, hconj⟩, hr⟩
      have hl : ftruth noGraph O P n E l = .Ok true := propMatchConj_true hconj hs
      have hr' : ftruth noGraph O P n E r = .Ok true := by
        rw [← exprEq_eq _ _ _ hr]; exact hpq.1
      have him := propImplies_true hl hr'
      exact ⟨him, fun ho => by subst ho; simp at hno⟩
    · cases hm

theorem propMatchStep_true {O : Oracle} {P : Program} {n : Int} {E : Env}
    {onlyBool : Bool} : ∀ (seen pqs : List (Bool × Expr)) (cs : List Expr),
    propMatchStep onlyBool seen pqs cs = true →
    (∀ x ∈ seen ++ pqs, ftruth noGraph O P n E x.2 = .Ok true ∧
      (x.1 = false → feval_bool noGraph O P n E x.2 = .Ok true)) →
    ∀ c ∈ cs, ftruth noGraph O P n E c = .Ok true ∧
      (onlyBool = true → feval_bool noGraph O P n E c = .Ok true)
  | _, [], [], _, _, c, hc => by simp at hc
  | _, [], _ :: _, h, _, _, _ => by simp [propMatchStep] at h
  | _, _ :: _, [], h, _, _, _ => by simp [propMatchStep] at h
  | seen, pq :: pqs, c :: cs, h, hall, c0, hc0 => by
    simp only [propMatchStep, Bool.and_eq_true] at h
    rcases h with ⟨⟨hb, hm⟩, hrest⟩
    rcases List.mem_cons.mp hc0 with rfl | hc0
    · exact propMatchOne_true hb hm (hall pq (by simp)) (fun x hx => hall x (by simp [hx]))
    · exact propMatchStep_true (seen ++ [pq]) pqs cs hrest
        (fun x hx => hall x (by simpa [List.mem_append, List.mem_cons, or_assoc] using hx)) c0 hc0

theorem stripPrefix_eq : ∀ {ps cs rem : List Expr},
    stripPrefix ps cs = some rem → cs = ps ++ rem
  | [], cs, rem, h => by simp [stripPrefix] at h; subst h; rfl
  | _ :: _, [], _, h => by simp [stripPrefix] at h
  | p :: ps, c :: cs, rem, h => by
    simp only [stripPrefix] at h
    split at h
    · next hp =>
      have hp' := exprEq_eq _ _ _ hp; subst hp'
      rw [stripPrefix_eq h]; rfl
    · cases h

def propOuterCheck (ps0 : List (Bool × Expr)) (ps : List Param) (B : Expr)
    (onlyBool : Bool) (cs_all : List Expr) (f' : Expr) : Bool :=
  match stripPrefix (ps0.map Prod.snd) cs_all with
  | some cs =>
    !cs.isEmpty &&
    match peelP cs.length B with
    | some (pqs, b) =>
      propMatchStep onlyBool [] pqs cs && exprEq 1000 (.Forall ps b) f' &&
        pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) && inhab ps
    | none => false
  | none => false

def propOuterPrefixes (pIsProp : Bool) (p : Expr) : List (List (Bool × Expr)) :=
  if pIsProp then
    match p with
    | .PropAnd es => [[(true, .PropAnd es)], es.map (true, ·)]
    | _ => [[(true, p)]]
  else
    match p with
    | .And es => [[(false, .And es)], es.map (false, ·)]
    | _ => [[(false, p)]]

/-- `lift-assumptions` for combinations involving `PropAssume`, `PropAnd`, `PropImplies`, and
flattened outer conjunctions, both with and without an outer assumption. -/
def liftPropAsm (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .PropAssume p (.Forall ps B), .PropAssume (.PropAnd cs_all) f' =>
    (propOuterPrefixes true p).any fun ps0 => propOuterCheck ps0 ps B false cs_all f'
  | .Assume p (.Forall ps B), .PropAssume r' f' =>
    match r' with
    | .PropAnd cs_all =>
      (propOuterPrefixes false p).any fun ps0 => propOuterCheck ps0 ps B false cs_all f'
    | .And cs_all =>
      (propOuterPrefixes false p).any fun ps0 => propOuterCheck ps0 ps B true cs_all f'
    | _ => false
  | .Assume p (.Forall ps B), .Assume (.And cs_all) f' =>
    (propOuterPrefixes false p).any fun ps0 => propOuterCheck ps0 ps B true cs_all f'
  | .Forall ps B, .PropAssume q' f' =>
    (match q' with
    | .PropAnd cs => propOuterCheck [] ps B false cs f'
    | _ => false) ||
    (match peelP 1 B with
    | some ([(_, q)], b) =>
      exprEq 1000 q q' && exprEq 1000 (.Forall ps b) f' &&
        (avoids (param_ids ps) q || offX (param_ids ps) q) && inhab ps
    | _ => false)
  | _, _ => false

theorem propOuterPrefixes_true {O : Oracle} {P : Program} {n : Int} {E : Env}
    {pIsProp : Bool} {p : Expr} {ps0 : List (Bool × Expr)}
    (hps0 : ps0 ∈ propOuterPrefixes pIsProp p)
    (ht : ftruth noGraph O P n E p = .Ok true)
    (hb : pIsProp = false → feval_bool noGraph O P n E p = .Ok true) :
    ∀ x ∈ ps0, ftruth noGraph O P n E x.2 = .Ok true ∧
      (x.1 = false → feval_bool noGraph O P n E x.2 = .Ok true) := by
  unfold propOuterPrefixes at hps0
  split at hps0
  · next htr =>
    subst htr
    split at hps0
    · next es =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hps0
      rcases hps0 with rfl | rfl
      · intro x hx; simp at hx; subst hx; exact ⟨ht, hb⟩
      · intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have het : ftruth noGraph O P n E e = .Ok true := ftruth_and_mem ht e he
        exact ⟨het, fun h0 => by cases h0⟩
    · simp only [List.mem_singleton] at hps0; subst hps0
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨ht, hb⟩
  · next hfl =>
    simp only [Bool.not_eq_true] at hfl
    subst hfl
    split at hps0
    · next es =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hps0
      rcases hps0 with rfl | rfl
      · intro x hx; simp at hx; subst hx; exact ⟨ht, hb⟩
      · intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have heb : feval_bool noGraph O P n E e = .Ok true := eval_and_mem (hb rfl) e he
        exact ⟨ftruth_of_feval_bool heb, fun _ => heb⟩
    · simp only [List.mem_singleton] at hps0; subst hps0
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨ht, hb⟩

theorem propOuterPrefixes_false {p : Expr} {ps0 : List (Bool × Expr)}
    (hps0 : ps0 ∈ propOuterPrefixes false p) : ∀ x ∈ ps0, x.1 = false := by
  simp only [propOuterPrefixes, Bool.false_eq_true, ↓reduceIte] at hps0
  split at hps0
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hps0
    rcases hps0 with rfl | rfl
    · intro x hx; simp at hx; subst hx; rfl
    · intro x hx; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; rfl
  · simp only [List.mem_singleton] at hps0; subst hps0
    intro x hx; simp at hx; subst hx; rfl

theorem propOuterCheck_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {ps0 : List (Bool × Expr)} {ps : List Param} {B : Expr}
    {onlyBool : Bool} {cs_all : List Expr} {f' : Expr} {m0 : Int}
    {tys : List TypeBinding} {vars : List Binding} {r : Bool}
    (hchk : propOuterCheck ps0 ps B onlyBool cs_all f' = true)
    (hpb : onlyBool = true → ∀ x ∈ ps0, x.1 = false)
    (hps0 : ∀ x ∈ ps0, ftruth noGraph O P m0 (.Env tys vars) x.2 = .Ok true ∧
      (x.1 = false → feval_bool noGraph O P m0 (.Env tys vars) x.2 = .Ok true))
    (hF : ftruth noGraph O P m0 (.Env tys vars) (.Forall ps B) = .Ok r) :
    ∃ K, (∀ c ∈ cs_all, ftruth noGraph O P K (.Env tys vars) c = .Ok true ∧
        (onlyBool = true → feval_bool noGraph O P K (.Env tys vars) c = .Ok true)) ∧
      ftruth noGraph O P 0 (.Env tys vars) f' = .Ok r := by
  unfold propOuterCheck at hchk
  cases hs : stripPrefix (ps0.map Prod.snd) cs_all with
  | none => simp [hs] at hchk
  | some cs =>
    simp only [hs, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨_, hchk⟩
    cases hp : peelP cs.length B with
    | none => simp [hp] at hchk
    | some r0 =>
      rcases r0 with ⟨pqs, b⟩
      simp only [hp, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hm, hf⟩, hav⟩, hin⟩
      rw [← exprEq_eq _ _ _ hf]
      have hB : B = pAsmChain pqs b := peelP_eq hp
      have hFc : asmC noGraph O P (.Env tys vars) ps (pAsmChain pqs b) = some r := by
        rw [← hB]
        exact (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 hF
      obtain ⟨⟨K, hK⟩, hF'⟩ := forall_lift_core hO hpf hTW hav hin hFc
      refine ⟨max K m0, fun c hc => ?_, hF'⟩
      rw [stripPrefix_eq hs] at hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        obtain ⟨htx, hbx⟩ := hps0 x hx
        refine ⟨truth_mono hO (show m0 ≤ max K m0 by omega) htx, fun ho =>
          bool_mono hO (show m0 ≤ max K m0 by omega) (hbx (hpb ho x hx))⟩
      · refine propMatchStep_true [] pqs cs hm (fun x hx => ?_) c hc
        simp only [List.nil_append] at hx
        obtain ⟨hxt, hxb⟩ := hK x hx
        exact ⟨truth_mono hO (show K ≤ max K m0 by omega) hxt,
          fun h0 => bool_mono hO (show K ≤ max K m0 by omega) (hxb h0)⟩

theorem liftPropAsm_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {Fs : List Fact} {t t' : Expr} (h : liftPropAsm Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold liftPropAsm at h
  rcases env with ⟨tys, vars⟩
  split at h
  · next p ps B cs_all f' =>
    obtain ⟨ps0, hps0_mem, hchk⟩ := List.any_eq_true.mp h
    obtain ⟨⟨k0, hpt⟩, m0, hFm⟩ := propAssume_inv hO ht
    have hpt' := truth_mono hO (show k0 ≤ max k0 m0 by omega) hpt
    have hps0 := propOuterPrefixes_true hps0_mem hpt' (fun h0 => by cases h0)
    have hFm' := truth_mono hO (show m0 ≤ max k0 m0 by omega) hFm
    obtain ⟨K, hK, hF'⟩ := propOuterCheck_sound hO hpf hTW hchk
      (fun ho => by cases ho) hps0 hFm'
    exact propAssume_of hO (propAnd_true fun c hc => (hK c hc).1) hF'
  · next p ps B r' f' =>
    split at h
    · next cs_all =>
      obtain ⟨ps0, hps0_mem, hchk⟩ := List.any_eq_true.mp h
      obtain ⟨hpb, m0, hFm⟩ := assume_inv Inox.FLocal.asmC_local ht
      have hpt := ftruth_of_feval_bool hpb
      have hpt' := truth_mono hO (show fuel ≤ max fuel m0 by omega) hpt
      have hpb' := bool_mono hO (show fuel ≤ max fuel m0 by omega) hpb
      have hps0 := propOuterPrefixes_true hps0_mem hpt' (fun _ => hpb')
      have hFm' := truth_mono hO (show m0 ≤ max fuel m0 by omega) hFm
      obtain ⟨K, hK, hF'⟩ := propOuterCheck_sound hO hpf hTW hchk
        (fun ho => by cases ho) hps0 hFm'
      exact propAssume_of hO (propAnd_true fun c hc => (hK c hc).1) hF'
    · next cs_all =>
      obtain ⟨ps0, hps0_mem, hchk⟩ := List.any_eq_true.mp h
      obtain ⟨hpb, m0, hFm⟩ := assume_inv Inox.FLocal.asmC_local ht
      have hpt := ftruth_of_feval_bool hpb
      have hpt' := truth_mono hO (show fuel ≤ max fuel m0 by omega) hpt
      have hpb' := bool_mono hO (show fuel ≤ max fuel m0 by omega) hpb
      have hps0 := propOuterPrefixes_true hps0_mem hpt' (fun _ => hpb')
      have hFm' := truth_mono hO (show m0 ≤ max fuel m0 by omega) hFm
      obtain ⟨K, hK, hF'⟩ := propOuterCheck_sound hO hpf hTW hchk
        (fun _ => propOuterPrefixes_false hps0_mem) hps0 hFm'
      exact propAssume_of hO
        (ftruth_of_feval_bool (and_true fun c hc => (hK c hc).2 rfl)) hF'
    · cases h
  · next p ps B cs_all f' =>
    obtain ⟨ps0, hps0_mem, hchk⟩ := List.any_eq_true.mp h
    obtain ⟨hpb, m0, hFm⟩ := assume_inv Inox.FLocal.asmC_local ht
    have hpt := ftruth_of_feval_bool hpb
    have hpt' := truth_mono hO (show fuel ≤ max fuel m0 by omega) hpt
    have hpb' := bool_mono hO (show fuel ≤ max fuel m0 by omega) hpb
    have hps0 := propOuterPrefixes_true hps0_mem hpt' (fun _ => hpb')
    have hFm' := truth_mono hO (show m0 ≤ max fuel m0 by omega) hFm
    obtain ⟨K, hK, hF'⟩ := propOuterCheck_sound hO hpf hTW hchk
      (fun _ => propOuterPrefixes_false hps0_mem) hps0 hFm'
    exact assume_of hO Inox.FLocal.asmC_local
      (and_true fun c hc => (hK c hc).2 rfl) hF'
  · next ps B q' f' =>
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · split at h1
      · next cs =>
        obtain ⟨K, hK, hF'⟩ := propOuterCheck_sound hO hpf hTW h1
          (fun ho => by cases ho) (fun _ hx => by simp at hx) ht
        exact propAssume_of hO (propAnd_true fun c hc => (hK c hc).1) hF'
      · cases h1
    · cases hp : peelP 1 B with
      | none => simp [hp] at h2
      | some r0 =>
        rcases r0 with ⟨pqs, b⟩
        cases pqs with
        | nil => simp [hp] at h2
        | cons pq pqs1 =>
          cases pqs1 with
          | cons _ _ => simp [hp] at h2
          | nil =>
            simp only [hp, Bool.and_eq_true] at h2
            rcases h2 with ⟨⟨⟨hq, hf⟩, hav⟩, hin⟩
            rw [← exprEq_eq _ _ _ hq, ← exprEq_eq _ _ _ hf]
            have hB : B = pAsmChain [pq] b := peelP_eq hp
            have hF : asmC noGraph O P (.Env tys vars) ps (pAsmChain [pq] b) = some r := by
              rw [← hB]; exact (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 ht
            have hav' : [pq].all
                (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true := by
              simpa using hav
            obtain ⟨⟨K, hK⟩, hF'⟩ := forall_lift_core hO hpf hTW hav' hin hF
            have hqK := (hK pq List.mem_cons_self).1
            exact propAssume_of hO hqK hF'
  · cases h

/-! ## Nested universal quantifiers and lifting from under connectives -/

/-- A chain of nested universal quantifiers over `pss` on `b`. -/
def forallChain : List (List Param) → Expr → Expr
  | [], b => b
  | ps :: pss, b => .Forall ps (forallChain pss b)

/-- Match equal quantifier prefixes of `t` and `f'`, returning the shared parameter lists and the
corresponding inner bodies. -/
def matchForallPrefix : Expr → Expr → Option (List (List Param) × Expr × Expr)
  | .Forall ps t', .Forall ps' f' =>
    if exprEq 1000 (.Forall ps (.BooleanLiteral true)) (.Forall ps' (.BooleanLiteral true)) then
      match matchForallPrefix t' f' with
      | some (pss, B, b) => some (ps :: pss, B, b)
      | none => some ([ps], t', f')
    else none
  | _, _ => none

theorem matchForallPrefix_eq {t f' : Expr} {pss : List (List Param)} {B b : Expr}
    (h : matchForallPrefix t f' = some (pss, B, b)) :
    t = forallChain pss B ∧ f' = forallChain pss b := by
  unfold matchForallPrefix at h
  split at h
  · next ps t' ps' f' =>
    by_cases hps :
        exprEq 1000 (.Forall ps (.BooleanLiteral true)) (.Forall ps' (.BooleanLiteral true)) = true
    · have he := exprEq_eq _ _ _ hps
      simp only [Expr.Forall.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp only [hps, ↓reduceIte] at h
      cases hm : matchForallPrefix t' f' with
      | some r =>
        obtain ⟨pss', B', b'⟩ := r
        simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := matchForallPrefix_eq hm
        exact ⟨by simp [forallChain, h1], by simp [forallChain, h2]⟩
      | none =>
        simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    · simp [hps] at h
  · cases h
termination_by t

theorem forallChain_lift_core {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false)
    (hTW : O.Answered) : ∀ (pss : List (List Param)) {pqs : List (Bool × Expr)} {b : Expr}
      {tys : List TypeBinding} {vars : List Binding} {n : Int} {r : Bool},
    (∀ ps ∈ pss, pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true) →
    (∀ ps ∈ pss, inhab ps = true) →
    ftruth noGraph O P n (.Env tys vars) (forallChain pss (pAsmChain pqs b)) = .Ok r →
    (∃ K, ∀ pq ∈ pqs, ftruth noGraph O P K (.Env tys vars) pq.2 = .Ok true ∧
        (pq.1 = false → feval_bool noGraph O P K (.Env tys vars) pq.2 = .Ok true)) ∧
      ∃ m, ftruth noGraph O P m (.Env tys vars) (forallChain pss b) = .Ok r
  | [], pqs, _, _, _, _, _, _, _, ht => by
    obtain ⟨hpqs, m, hm⟩ := pChain_inv hO ht
    exact ⟨common_truth_fuel hO pqs hpqs, m, hm⟩
  | ps :: pss, pqs, b, tys, vars, _, r, hav, hin, ht => by
    have hav_ps := List.all_eq_true.mp (hav ps List.mem_cons_self)
    have hin_ps := hin ps List.mem_cons_self
    have hav_rest : ∀ ps' ∈ pss,
        pqs.all (fun pq => avoids (param_ids ps') pq.2 || offX (param_ids ps') pq.2) = true :=
      fun ps' hps' => hav ps' (List.mem_cons_of_mem _ hps')
    have hin_rest : ∀ ps' ∈ pss, inhab ps' = true :=
      fun ps' hps' => hin ps' (List.mem_cons_of_mem _ hps')
    have hF : asmC noGraph O P (.Env tys vars) ps (forallChain pss (pAsmChain pqs b)) = some r :=
      (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 ht
    have hagree : ∀ vs, (O.WFC (.params_have_types P
          (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
        O.params_have_types P
          (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        ∃ bs, (∀ m e, ftinstance noGraph O P m (.Env tys vars) ps vs e =
            ftruth noGraph O P m (.Env tys (append_env bs vars)) e) ∧
          ∀ pq ∈ pqs, ∀ m,
            ftruth noGraph O P m (.Env tys (append_env bs vars)) pq.2 =
              ftruth noGraph O P m (.Env tys vars) pq.2 ∧
            feval_bool noGraph O P m (.Env tys (append_env bs vars)) pq.2 =
              feval_bool noGraph O P m (.Env tys vars) pq.2 := by
      intro vs hvs
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact hTW.length_of_open hvs)
      refine ⟨bs, fun m e => by simp only [ftinstanceA, hbs], fun pq hpq m => ?_⟩
      rcases Bool.or_eq_true_iff.mp (hav_ps pq hpq) with hq' | hq'
      · have hlk : ∀ x, x ∉ param_ids ps →
            lookup_var (append_env bs vars) x = lookup_var vars x := fun x hx =>
          lookup_append_out bs vars x (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)
        refine ⟨ftruth_avoids hlk hq', ?_⟩
        unfold feval_boolA
        rw [feval_avoids hlk pq.2 hq']
      · have hagr := agree_off hq' bs vars
          (fun x hx => by rwa [Inox.Scoped.bind_all_keys hbs] at hx)
        refine ⟨(Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 pq.2 (Nat.lt_succ_self _)
          m tys _ _ hagr, ?_⟩
        unfold feval_boolA
        rw [(Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 pq.2 (Nat.lt_succ_self _)
          m tys _ _ hagr]
    obtain ⟨K, hK⟩ : ∃ K, ∀ pq ∈ pqs, ftruth noGraph O P K (.Env tys vars) pq.2 = .Ok true ∧
        (pq.1 = false → feval_bool noGraph O P K (.Env tys vars) pq.2 = .Ok true) := by
      obtain ⟨vs, hvs, m, hm⟩ : ∃ vs, (O.WFC (.params_have_types P
            (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
          O.params_have_types P
            (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) ∧
          ∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs
            (forallChain pss (pAsmChain pqs b)) = .Ok r := by
        cases r with
        | false =>
          obtain ⟨vs, -, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hF
          exact ⟨vs, fun _ => hvs, m, hm⟩
        | true =>
          have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hF
          obtain ⟨vs, hvs⟩ := inhab_vals hO ps hin_ps
            (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))
          exact ⟨vs, fun _ => hvs, hall vs fun _ => hvs⟩
      obtain ⟨bs, hi, heq⟩ := hagree vs hvs
      rw [hi] at hm
      obtain ⟨⟨K, hK⟩, _⟩ := forallChain_lift_core hO hpf hTW pss hav_rest hin_rest hm
      refine ⟨K, fun pq hpq => ?_⟩
      obtain ⟨hkt, hkb⟩ := hK pq hpq
      exact ⟨by rw [← (heq pq hpq K).1]; exact hkt,
        fun h0 => by rw [← (heq pq hpq K).2]; exact hkb h0⟩
    have trans : ∀ vs c, (O.WFC (.params_have_types P
          (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
        O.params_have_types P
          (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        (∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs
          (forallChain pss (pAsmChain pqs b)) = .Ok c) →
          ∃ m, ftinstance noGraph O P m (.Env tys vars) ps vs (forallChain pss b) = .Ok c := by
      intro vs c hvs ⟨m, hm⟩
      obtain ⟨bs, hi, _⟩ := hagree vs hvs
      rw [hi] at hm
      obtain ⟨_, m', hm'⟩ := forallChain_lift_core hO hpf hTW pss hav_rest hin_rest hm
      exact ⟨m', by rw [hi]; exact hm'⟩
    have hFb : asmC noGraph O P (.Env tys vars) ps (forallChain pss b) = some r := by
      cases r with
      | false =>
        obtain ⟨vs, hwv, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hF
        exact (Inox.FLocal.asmC_false_iff hO).2 ⟨vs, hwv, hvs, trans vs false (fun _ => hvs) ⟨m, hm⟩⟩
      | true =>
        have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hF
        exact (Inox.FLocal.asmC_true_iff_total hO hpf).2 fun vs hvs =>
          trans vs true hvs (hall vs hvs)
    exact ⟨⟨K, hK⟩, 0, (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2 hFb⟩

/-- `lift-assumptions` for lifting assumptions out of nested universal quantifiers
`(forall ps1 ... (forall psn (assume qs b)))` (with `n ≥ 1`). -/
def liftForallChain (_ : List Fact) (t t' : Expr) : Bool :=
  match t' with
  | .PropAssume q' f' =>
    match matchForallPrefix t f' with
    | some (pss, B, b) =>
      (match q' with
      | .PropAnd cs =>
        !cs.isEmpty &&
        match peelP cs.length B with
        | some (pqs, b') =>
          exprEq 1000 b b' &&
          propMatchStep false [] pqs cs &&
          pss.all (fun ps => pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2)) &&
          pss.all inhab
        | none => false
      | _ => false) ||
      (match peelP 1 B with
      | some ([pq], b') =>
        exprEq 1000 b b' && exprEq 1000 pq.2 q' &&
        pss.all (fun ps => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) &&
        pss.all inhab
      | _ => false)
    | none => false
  | .Assume q' f' =>
    match matchForallPrefix t f' with
    | some (pss, B, b) =>
      (match q' with
      | .And cs =>
        !cs.isEmpty &&
        match peel cs.length B with
        | some (qs, b') =>
          exprEq 1000 b b' &&
          (exprEq 1000 (.And (lifts [] qs)) (.And cs) || exprEq 1000 (.And qs) (.And cs)) &&
          pss.all (fun ps => qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q)) &&
          pss.all inhab
        | none => false
      | _ => false) ||
      (match peel 1 B with
      | some ([q], b') =>
        exprEq 1000 b b' && exprEq 1000 q q' &&
        pss.all (fun ps => avoids (param_ids ps) q || offX (param_ids ps) q) &&
        pss.all inhab
      | _ => false)
    | none => false
  | _ => false

theorem liftForallChain_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false)
    (hTW : O.Answered) {Fs : List Fact} {t t' : Expr} (h : liftForallChain Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  rcases env with ⟨tys, vars⟩
  unfold liftForallChain at h
  split at h
  · next q' f' =>
    cases hm : matchForallPrefix t f' with
    | none => simp [hm] at h
    | some r0 =>
      rcases r0 with ⟨pss, B, b⟩
      obtain ⟨ht_eq, hf_eq⟩ := matchForallPrefix_eq hm
      simp only [hm] at h
      rw [ht_eq] at ht
      rw [hf_eq]
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · split at h1
        · next cs =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
          rcases h1 with ⟨_, h1⟩
          cases hp : peelP cs.length B with
          | none => simp [hp] at h1
          | some r1 =>
            rcases r1 with ⟨pqs, b'⟩
            simp only [hp, Bool.and_eq_true] at h1
            rcases h1 with ⟨⟨⟨hbb, hpm⟩, hav⟩, hin⟩
            rw [peelP_eq hp, ← exprEq_eq _ _ _ hbb] at ht
            have hav' : ∀ ps ∈ pss,
                pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
              List.all_eq_true.mp hav
            have hin' : ∀ ps ∈ pss, inhab ps = true := List.all_eq_true.mp hin
            obtain ⟨⟨K, hK⟩, _, hF'⟩ := forallChain_lift_core hO hpf hTW pss hav' hin' ht
            have hand : ftruth noGraph O P K (.Env tys vars) (.PropAnd cs) = .Ok true :=
              propAnd_true fun c hc => (propMatchStep_true [] pqs cs hpm
                (fun x hx => by simp only [List.nil_append] at hx; exact hK x hx) c hc).1
            exact propAssume_of hO hand hF'
        · cases h1
      · cases hp : peelP 1 B with
        | none => simp [hp] at h2
        | some r1 =>
          rcases r1 with ⟨pqs, b'⟩
          cases pqs with
          | nil => simp [hp] at h2
          | cons pq pqs1 =>
            cases pqs1 with
            | cons _ _ => simp [hp] at h2
            | nil =>
              simp only [hp, Bool.and_eq_true] at h2
              rcases h2 with ⟨⟨⟨hbb, hq⟩, hav⟩, hin⟩
              rw [← exprEq_eq _ _ _ hq]
              rw [peelP_eq hp, ← exprEq_eq _ _ _ hbb] at ht
              have hav' : ∀ ps ∈ pss,
                  [pq].all (fun x => avoids (param_ids ps) x.2 || offX (param_ids ps) x.2) = true :=
                fun ps hps => by simpa using List.all_eq_true.mp hav ps hps
              have hin' : ∀ ps ∈ pss, inhab ps = true := List.all_eq_true.mp hin
              obtain ⟨⟨K, hK⟩, _, hF'⟩ := forallChain_lift_core hO hpf hTW pss hav' hin' ht
              exact propAssume_of hO (hK pq List.mem_cons_self).1 hF'
  · next q' f' =>
    cases hm : matchForallPrefix t f' with
    | none => simp [hm] at h
    | some r0 =>
      rcases r0 with ⟨pss, B, b⟩
      obtain ⟨ht_eq, hf_eq⟩ := matchForallPrefix_eq hm
      simp only [hm] at h
      rw [ht_eq] at ht
      rw [hf_eq]
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · split at h1
        · next cs =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
          rcases h1 with ⟨_, h1⟩
          cases hp : peel cs.length B with
          | none => simp [hp] at h1
          | some r1 =>
            rcases r1 with ⟨qs, b'⟩
            simp only [hp, Bool.and_eq_true, Bool.or_eq_true] at h1
            rcases h1 with ⟨⟨⟨hbb, heq⟩, hav⟩, hin⟩
            rw [peel_eq hp, ← exprEq_eq _ _ _ hbb, ← pAsmChain_false] at ht
            have hav' : ∀ ps ∈ pss, (qs.map (false, ·)).all
                (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
              fun ps hps => by simpa [List.all_map] using List.all_eq_true.mp hav ps hps
            have hin' : ∀ ps ∈ pss, inhab ps = true := List.all_eq_true.mp hin
            obtain ⟨⟨K, hK⟩, _, hF'⟩ := forallChain_lift_core hO hpf hTW pss hav' hin' ht
            have hKb : ∀ q ∈ qs, feval_bool noGraph O P K (.Env tys vars) q = .Ok true :=
              fun q hq => (hK (false, q) (List.mem_map_of_mem hq)).2 rfl
            have hand : feval_bool noGraph O P K (.Env tys vars) (.And cs) = .Ok true := by
              rcases heq with heq | heq
              · rw [← exprEq_eq _ _ _ heq]
                exact and_true fun c hc =>
                  lifts_true [] qs (fun q hq => hKb q (by simpa using hq)) c hc
              · rw [← exprEq_eq _ _ _ heq]
                exact and_true hKb
            exact assume_of hO Inox.FLocal.asmC_local hand hF'
        · cases h1
      · cases hp : peel 1 B with
        | none => simp [hp] at h2
        | some r1 =>
          rcases r1 with ⟨qs, b'⟩
          cases qs with
          | nil => simp [hp] at h2
          | cons q qs1 =>
            cases qs1 with
            | cons _ _ => simp [hp] at h2
            | nil =>
              simp only [hp, Bool.and_eq_true] at h2
              rcases h2 with ⟨⟨⟨hbb, hq⟩, hav⟩, hin⟩
              rw [← exprEq_eq _ _ _ hq]
              rw [peel_eq hp, ← exprEq_eq _ _ _ hbb, ← pAsmChain_false] at ht
              have hav' : ∀ ps ∈ pss, [(false, q)].all
                  (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
                fun ps hps => by simpa using List.all_eq_true.mp hav ps hps
              have hin' : ∀ ps ∈ pss, inhab ps = true := List.all_eq_true.mp hin
              obtain ⟨⟨K, hK⟩, _, hF'⟩ := forallChain_lift_core hO hpf hTW pss hav' hin' ht
              exact assume_of hO Inox.FLocal.asmC_local
                ((hK (false, q) List.mem_cons_self).2 rfl) hF'
  · cases h

section
variable {O : Oracle} {P : Program}

theorem propImplies_of_false {n : Int} {E : Env} {a b : Expr}
    (ha : ftruth noGraph O P n E a = .Ok false) :
    ftruth noGraph O P n E (.PropImplies a b) = .Ok true := by
  rw [ftruthA]; simp [ha]

theorem propImplies_of_true {n : Int} {E : Env} {a b : Expr} {c : Bool}
    (ha : ftruth noGraph O P n E a = .Ok true) (hb : ftruth noGraph O P n E b = .Ok c) :
    ftruth noGraph O P n E (.PropImplies a b) = .Ok c := by
  rw [ftruthA]; simp [ha, hb]

theorem propAnd2_of_false {n : Int} {E : Env} {a b : Expr}
    (ha : ftruth noGraph O P n E a = .Ok false) :
    ftruth noGraph O P n E (.PropAnd [a, b]) = .Ok false := by
  rw [ftruthA, ftruth_allA]; simp [ha]

theorem propAnd2_of_true {n : Int} {E : Env} {a b : Expr} {c : Bool}
    (ha : ftruth noGraph O P n E a = .Ok true) (hb : ftruth noGraph O P n E b = .Ok c) :
    ftruth noGraph O P n E (.PropAnd [a, b]) = .Ok c := by
  rw [ftruthA, ftruth_allA, ha]; simp only [↓reduceDIte]
  rw [ftruth_allA, hb]
  cases c with
  | false => simp
  | true => simp [ftruth_allA]

theorem bool_implies_of_false {n : Int} {E : Env} {a b : Expr}
    (ha : feval_bool noGraph O P n E a = .Ok false) :
    feval_bool noGraph O P n E (.Implies a b) = .Ok true := by
  unfold feval_boolA; rw [fevalA, ha]; simp

theorem bool_implies_of_true {n : Int} {E : Env} {a b : Expr} {c : Bool}
    (ha : feval_bool noGraph O P n E a = .Ok true) (hb : feval_bool noGraph O P n E b = .Ok c) :
    feval_bool noGraph O P n E (.Implies a b) = .Ok c := by
  unfold feval_boolA; rw [fevalA, ha]; simp [hb]

theorem bool_and2_of_false {n : Int} {E : Env} {a b : Expr}
    (ha : feval_bool noGraph O P n E a = .Ok false) :
    feval_bool noGraph O P n E (.And [a, b]) = .Ok false := by
  unfold feval_boolA; rw [fevalA, feval_andA, ha]; simp

theorem bool_and2_of_true {n : Int} {E : Env} {a b : Expr} {c : Bool}
    (ha : feval_bool noGraph O P n E a = .Ok true) (hb : feval_bool noGraph O P n E b = .Ok c) :
    feval_bool noGraph O P n E (.And [a, b]) = .Ok c := by
  unfold feval_boolA; rw [fevalA, feval_andA, ha]; simp only [↓reduceDIte]
  rw [feval_andA, hb]
  cases c with
  | false => simp
  | true => simp [feval_andA]

theorem feval_bool_assume_inv {n : Int} {env : Env} {q b : Expr} {c : Bool}
    (h : feval_bool noGraph O P n env (.Assume q b) = .Ok c) :
    feval_bool noGraph O P n env q = .Ok true ∧ feval_bool noGraph O P n env b = .Ok c := by
  cases hq : feval_bool noGraph O P n env q with
  | Stuck => unfold feval_boolA at h; rw [fevalA, hq] at h; cases h
  | OutOfFuel => unfold feval_boolA at h; rw [fevalA, hq] at h; cases h
  | Ok qb =>
    cases qb with
    | false => unfold feval_boolA at h; rw [fevalA, hq] at h; cases h
    | true =>
      unfold feval_boolA at h
      rw [fevalA, hq] at h
      dsimp only at h
      rw [dite_eq_left rfl] at h
      exact ⟨rfl, by unfold feval_boolA; exact h⟩

end

/-- `lift-assumptions` for lifting an assumption out from under the right operand of a
two-element conjunction or the conclusion of an implication, guarding the lifted assumption with
the left operand or antecedent. Sound without assuming total functions. -/
def liftConnRight (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .PropImplies a (.PropAssume q b), .PropAssume (.PropImplies a1 q') (.PropImplies a2 b') =>
    exprEq 1000 a a1 && exprEq 1000 a a2 && exprEq 1000 q q' && exprEq 1000 b b'
  | .Implies a (.Assume q b), .Assume (.Implies a1 q') (.Implies a2 b') =>
    exprEq 1000 a a1 && exprEq 1000 a a2 && exprEq 1000 q q' && exprEq 1000 b b'
  | .PropAnd [a, .PropAssume q b], .PropAssume (.PropImplies a1 q') (.PropAnd [a2, b']) =>
    exprEq 1000 a a1 && exprEq 1000 a a2 && exprEq 1000 q q' && exprEq 1000 b b'
  | .And [a, .Assume q b], .Assume (.Implies a1 q') (.And [a2, b']) =>
    exprEq 1000 a a1 && exprEq 1000 a a2 && exprEq 1000 q q' && exprEq 1000 b b'
  | _, _ => false

/-- `lift-assumptions` for lifting an assumption out from under the left operand of a
two-element conjunction. Sound without assuming total functions. -/
def liftConnLeft (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .PropAnd [.PropAssume q b, a], .PropAssume q' (.PropAnd [b', a']) =>
    exprEq 1000 q q' && exprEq 1000 b b' && exprEq 1000 a a'
  | .And [.Assume q b, a], .Assume q' (.And [b', a']) =>
    exprEq 1000 q q' && exprEq 1000 b b' && exprEq 1000 a a'
  | _, _ => false

/-- `lift-assumptions` for lifting an assumption out from under either operand of a
two-element conjunction or the conclusion of an implication, guarding the lifted assumption with
the left operand or antecedent when lifted from the right. Sound without assuming total
functions. -/
def liftConn (Fs : List Fact) (t t' : Expr) : Bool :=
  liftConnRight Fs t t' || liftConnLeft Fs t t'

theorem liftConnRight_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : liftConnRight Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold liftConnRight at h
  split at h
  · next a q b a1 q' a2 b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3, ← exprEq_eq _ _ _ h4]
    rw [ftruthA] at ht
    cases ha : ftruth noGraph O P fuel env a with
    | Stuck => rw [ha] at ht; cases ht
    | OutOfFuel => rw [ha] at ht; cases ht
    | Ok ba =>
      rw [ha] at ht
      cases ba with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at ht
        subst ht
        exact propAssume_of hO (propImplies_of_false ha) (propImplies_of_false ha)
      | true =>
        simp only [↓reduceDIte] at ht
        obtain ⟨⟨k, hq⟩, m, hb⟩ := propAssume_inv hO ht
        have ha1 := truth_mono hO (show fuel ≤ max fuel k by omega) ha
        have hq1 := truth_mono hO (show k ≤ max fuel k by omega) hq
        have ha2 := truth_mono hO (show fuel ≤ max fuel m by omega) ha
        have hb2 := truth_mono hO (show m ≤ max fuel m by omega) hb
        exact propAssume_of hO (propImplies_of_true ha1 hq1) (propImplies_of_true ha2 hb2)
  · next a q b a1 q' a2 b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3, ← exprEq_eq _ _ _ h4]
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _
      (rfl : Inox.FMono.propForm (.Implies a (.Assume q b)) = false)] at ht
    rw [fevalA] at ht
    cases ha : feval_bool noGraph O P fuel env a with
    | Stuck => rw [ha] at ht; simp [Inox.FMono.leafT] at ht
    | OutOfFuel => rw [ha] at ht; simp [Inox.FMono.leafT] at ht
    | Ok ba =>
      rw [ha] at ht
      cases ba with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte, Inox.FMono.leafT, Result.Ok.injEq] at ht
        subst ht
        exact assume_of hO Inox.FLocal.asmC_local (bool_implies_of_false ha)
          (ftruth_of_feval_bool (bool_implies_of_false ha))
      | true =>
        simp only [↓reduceDIte] at ht
        cases hr : feval_bool noGraph O P fuel env (.Assume q b) with
        | Stuck => rw [hr] at ht; simp [Inox.FMono.leafT] at ht
        | OutOfFuel => rw [hr] at ht; simp [Inox.FMono.leafT] at ht
        | Ok br =>
          rw [hr] at ht
          simp only [Inox.FMono.leafT, Result.Ok.injEq] at ht
          subst ht
          obtain ⟨hq, hb⟩ := feval_bool_assume_inv hr
          exact assume_of hO Inox.FLocal.asmC_local (bool_implies_of_true ha hq)
            (ftruth_of_feval_bool (bool_implies_of_true ha hb))
  · next a q b a1 q' a2 b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3, ← exprEq_eq _ _ _ h4]
    rw [ftruthA, ftruth_allA] at ht
    cases ha : ftruth noGraph O P fuel env a with
    | Stuck => rw [ha] at ht; cases ht
    | OutOfFuel => rw [ha] at ht; cases ht
    | Ok ba =>
      rw [ha] at ht
      cases ba with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at ht
        subst ht
        exact propAssume_of hO (propImplies_of_false ha) (propAnd2_of_false ha)
      | true =>
        simp only [↓reduceDIte] at ht
        rw [ftruth_allA] at ht
        cases hr : ftruth noGraph O P fuel env (.PropAssume q b) with
        | Stuck => rw [hr] at ht; cases ht
        | OutOfFuel => rw [hr] at ht; cases ht
        | Ok br =>
          rw [hr] at ht
          have hbr : br = r := by
            cases br with
            | false => simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at ht; exact ht
            | true => simp only [↓reduceDIte, ftruth_allA, Result.Ok.injEq] at ht; exact ht
          subst hbr
          obtain ⟨⟨k, hq⟩, m, hb⟩ := propAssume_inv hO hr
          have ha1 := truth_mono hO (show fuel ≤ max fuel k by omega) ha
          have hq1 := truth_mono hO (show k ≤ max fuel k by omega) hq
          have ha2 := truth_mono hO (show fuel ≤ max fuel m by omega) ha
          have hb2 := truth_mono hO (show m ≤ max fuel m by omega) hb
          exact propAssume_of hO (propImplies_of_true ha1 hq1) (propAnd2_of_true ha2 hb2)
  · next a q b a1 q' a2 b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3, ← exprEq_eq _ _ _ h4]
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _
      (rfl : Inox.FMono.propForm (.And [a, .Assume q b]) = false)] at ht
    rw [fevalA, feval_andA] at ht
    cases ha : feval_bool noGraph O P fuel env a with
    | Stuck => rw [ha] at ht; simp [Inox.FMono.leafT] at ht
    | OutOfFuel => rw [ha] at ht; simp [Inox.FMono.leafT] at ht
    | Ok ba =>
      rw [ha] at ht
      cases ba with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte, Inox.FMono.leafT, Result.Ok.injEq] at ht
        subst ht
        exact assume_of hO Inox.FLocal.asmC_local (bool_implies_of_false ha)
          (ftruth_of_feval_bool (bool_and2_of_false ha))
      | true =>
        simp only [↓reduceDIte] at ht
        rw [feval_andA] at ht
        cases hr : feval_bool noGraph O P fuel env (.Assume q b) with
        | Stuck => rw [hr] at ht; simp [Inox.FMono.leafT] at ht
        | OutOfFuel => rw [hr] at ht; simp [Inox.FMono.leafT] at ht
        | Ok br =>
          rw [hr] at ht
          have hbr : br = r := by
            cases br with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceDIte, Inox.FMono.leafT, Result.Ok.injEq] at ht
              exact ht
            | true =>
              simp only [↓reduceDIte, feval_andA, Inox.FMono.leafT, Result.Ok.injEq] at ht
              exact ht
          subst hbr
          obtain ⟨hq, hb⟩ := feval_bool_assume_inv hr
          exact assume_of hO Inox.FLocal.asmC_local (bool_implies_of_true ha hq)
            (ftruth_of_feval_bool (bool_and2_of_true ha hb))
  · cases h

theorem liftConnLeft_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : liftConnLeft Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  cases t with
  | PropAnd es =>
    cases es with
    | nil => simp [liftConnLeft] at h
    | cons lhs rest =>
      cases lhs with
      | PropAssume q b =>
        cases rest with
        | nil => simp [liftConnLeft] at h
        | cons a rest' =>
          cases rest' with
          | cons _ _ => simp [liftConnLeft] at h
          | nil =>
            cases t' with
            | PropAssume q' body' =>
              cases body' with
              | PropAnd es' =>
                cases es' with
                | nil => simp [liftConnLeft] at h
                | cons b' r' =>
                  cases r' with
                  | nil => simp [liftConnLeft] at h
                  | cons a' r'' =>
                    cases r'' with
                    | cons _ _ => simp [liftConnLeft] at h
                    | nil =>
                      simp only [liftConnLeft, Bool.and_eq_true] at h
                      obtain ⟨⟨h1, h2⟩, h3⟩ := h
                      rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3]
                      rw [ftruthA, ftruth_allA] at ht
                      cases hr : ftruth noGraph O P fuel env (.PropAssume q b) with
                      | Stuck => rw [hr] at ht; cases ht
                      | OutOfFuel => rw [hr] at ht; cases ht
                      | Ok br =>
                        rw [hr] at ht
                        obtain ⟨⟨k, hq⟩, m, hb⟩ := propAssume_inv hO hr
                        cases br with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at ht
                          subst ht
                          exact propAssume_of hO hq (propAnd2_of_false hb)
                        | true =>
                          simp only [↓reduceDIte, ftruth_allA] at ht
                          cases ha : ftruth noGraph O P fuel env a with
                          | Stuck => rw [ha] at ht; cases ht
                          | OutOfFuel => rw [ha] at ht; cases ht
                          | Ok ba =>
                            rw [ha] at ht
                            have hba : ba = r := by
                              cases ba with
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at ht
                                exact ht
                              | true =>
                                simp only [↓reduceDIte, Result.Ok.injEq] at ht
                                exact ht
                            subst hba
                            have hb1 := truth_mono hO (show m ≤ max m fuel by omega) hb
                            have ha1 := truth_mono hO (show fuel ≤ max m fuel by omega) ha
                            exact propAssume_of hO hq (propAnd2_of_true hb1 ha1)
              | _ => simp [liftConnLeft] at h
            | _ => simp [liftConnLeft] at h
      | _ => simp [liftConnLeft] at h
  | And es =>
    cases es with
    | nil => simp [liftConnLeft] at h
    | cons lhs rest =>
      cases lhs with
      | Assume q b =>
        cases rest with
        | nil => simp [liftConnLeft] at h
        | cons a rest' =>
          cases rest' with
          | cons _ _ => simp [liftConnLeft] at h
          | nil =>
            cases t' with
            | Assume q' body' =>
              cases body' with
              | And es' =>
                cases es' with
                | nil => simp [liftConnLeft] at h
                | cons b' r' =>
                  cases r' with
                  | nil => simp [liftConnLeft] at h
                  | cons a' r'' =>
                    cases r'' with
                    | cons _ _ => simp [liftConnLeft] at h
                    | nil =>
                      simp only [liftConnLeft, Bool.and_eq_true] at h
                      obtain ⟨⟨h1, h2⟩, h3⟩ := h
                      rw [← exprEq_eq _ _ _ h1, ← exprEq_eq _ _ _ h2, ← exprEq_eq _ _ _ h3]
                      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _
                        (rfl : Inox.FMono.propForm (.And [.Assume q b, a]) = false)] at ht
                      rw [fevalA, feval_andA] at ht
                      cases hr : feval_bool noGraph O P fuel env (.Assume q b) with
                      | Stuck => rw [hr] at ht; simp [Inox.FMono.leafT] at ht
                      | OutOfFuel => rw [hr] at ht; simp [Inox.FMono.leafT] at ht
                      | Ok br =>
                        rw [hr] at ht
                        obtain ⟨hq, hb⟩ := feval_bool_assume_inv hr
                        cases br with
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceDIte, Inox.FMono.leafT,
                            Result.Ok.injEq] at ht
                          subst ht
                          exact assume_of hO Inox.FLocal.asmC_local hq
                            (ftruth_of_feval_bool (bool_and2_of_false hb))
                        | true =>
                          simp only [↓reduceDIte, feval_andA] at ht
                          cases ha : feval_bool noGraph O P fuel env a with
                          | Stuck => rw [ha] at ht; simp [Inox.FMono.leafT] at ht
                          | OutOfFuel => rw [ha] at ht; simp [Inox.FMono.leafT] at ht
                          | Ok ba =>
                            rw [ha] at ht
                            have hba : ba = r := by
                              cases ba with
                              | false =>
                                simp only [Bool.false_eq_true, ↓reduceDIte, Inox.FMono.leafT,
                                  Result.Ok.injEq] at ht
                                exact ht
                              | true =>
                                simp only [↓reduceDIte, Inox.FMono.leafT,
                                  Result.Ok.injEq] at ht
                                exact ht
                            subst hba
                            exact assume_of hO Inox.FLocal.asmC_local hq
                              (ftruth_of_feval_bool (bool_and2_of_true hb ha))
              | _ => simp [liftConnLeft] at h
            | _ => simp [liftConnLeft] at h
      | _ => simp [liftConnLeft] at h
  | _ => simp [liftConnLeft] at h

theorem liftConn_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : liftConn Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  unfold liftConn at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact liftConnRight_sound hO h
  · exact liftConnLeft_sound hO h

end Inox.Steps.LiftAsm
