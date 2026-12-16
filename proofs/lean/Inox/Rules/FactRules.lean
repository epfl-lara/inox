/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Typed
import Inox.Rules.CycleBlock
import Inox.Rules.Complete

/-!
# Guarded ADT invariant, unreachable path, assumption, root, and uninterpreted-call fact rules

This module formalizes computable `Bool` recognizers and `Intended`-model soundness proofs closing
the remaining uncovered fact families beyond `coveredITX`:

1. **Guarded ADT invariants and recursive field refinements (`type-adttype guarded`, `typing holds`,
   `typing result`)**:
   Using `AdtOk` (typed query variables), `has_type_fields`, `sel_sound`, and constructor/selector
   refinement chains (`Refinement`), recognizes and proves:
   - guarded ADT invariant predicates `(=> g (inv x))` (`adtInvFunOkB`, plus optional explicit
     invariant hints `invs : List (Id × Id)` via `AdtInvsOk`),
   - general pure constructor field refinement predicates from `Refinement` (`pureRefPredB`,
     `pIntKind`, unary `totalFns`) propagated to arbitrary depth along `DtSel` chains and equality
     classes `eqClose K` in `p.under g`, and
   - `typing holds` and `typing result` obligations closed via derived ADT/field facts,
     defined-symbol equalities, and `entailedBy`.
2. **Contradictory / unreachable path, assumption, root, and uninterpreted-call refinement rules
   (`Unreachable`, `assume holds`, `root holds`, `uninterpreted-call refinement`)**:
   Collects assumptions (`Assume` conditions including lowered `Error` / `Assume false`, division /
   modulo guards) reached along `p.under g` in `queryEv` and reached `funEqs` calls (`assumesW`,
   `assumesBody`), failure predicates (`p.failsAt`), `ResultRef` (`Rr`) and `AppRef` (`Ra`)
   refinements along `reachedByEq` / `eqClose K`, defined/base/fresh clauses, and unfolded `funEqs`
   equations at reached calls. Any contradiction (`clash`, `Assume false`, contradictory
   assumption, or `entailedBy [] C_ctx K (.Boolean false)`) proves `(=> g false)`, `(not g)`, and
   `(=> g ψ)`. Full `entailedBy [] C_ctx K`, equality congruence (`termEqAltsK`), and `withSubstSmt`
   wrappers close `assume holds`, `root holds`, and `uninterpreted-call refinement`.
3. **Top-level compositional theorem**:
   Packages all recognizers into `factRulesB` (`factRulesWithB`), proves `holds_factRulesB` in
   `Intended G O P D S Γ env r`, and composes `no_agreeing_model_of_rulesFactRules` cleanly with
   `Inox.Rules.no_agreeing_model_of_rulesITK`.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-! ## Pure term utilities, guard closure, equality congruence, and call unfolding -/

section Helpers

/-- Collects all syntactic subterms of `t` (deduplicated). -/
def subtermsSmt : SmtTerm → List SmtTerm
  | .Apply f a => (SmtTerm.Apply f a :: (subtermsSmt f ++ subtermsSmt a)).eraseDups
  | .not u => (SmtTerm.not u :: subtermsSmt u).eraseDups
  | .and a b => (SmtTerm.and a b :: (subtermsSmt a ++ subtermsSmt b)).eraseDups
  | .or a b => (SmtTerm.or a b :: (subtermsSmt a ++ subtermsSmt b)).eraseDups
  | .imp a b => (SmtTerm.imp a b :: (subtermsSmt a ++ subtermsSmt b)).eraseDups
  | .eq a b => (SmtTerm.eq a b :: (subtermsSmt a ++ subtermsSmt b)).eraseDups
  | .ite c a b =>
    (SmtTerm.ite c a b :: (subtermsSmt c ++ subtermsSmt a ++ subtermsSmt b)).eraseDups
  | t => [t]

/-- Whether an `SmtTerm` is an application spine headed by a `UConst`. -/
def isConstSpine (t : SmtTerm) : Bool :=
  match smtHead t with
  | .UConst _ _ => true
  | _ => false

/-- All `UConst`-headed application spines occurring in `ts`. -/
def callsInTerms (ts : List SmtTerm) : List SmtTerm :=
  ((ts.flatMap subtermsSmt).filter isConstSpine).eraseDups

/-- All subterms occurring in the literal list `K`. -/
def termsInK (K : List (SmtTerm × Bool)) : List SmtTerm :=
  (K.flatMap fun q => subtermsSmt q.1).eraseDups

/-- Guard-closure matching `Paths.under` starting from an arbitrary literal list `K`. -/
def closeUnder (p : Paths) (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  let K1 := closeK (p.defs ++ p.ones) (p.defs.length + p.ones.length) K ++ p.K0
  K1 ++ testerUnits K1

/-- Extends `K` with guard `g` and closes under `p`'s definitions, unit lemmas, and testers. -/
def addGuardK (p : Paths) (K : List (SmtTerm × Bool)) (g : SmtTerm) : List (SmtTerm × Bool) :=
  closeUnder p (Inox.lits g true ++ K)

/-- Unwraps `substituted` and `foldedE` certificate wrappers around an `SmtTerm` recognizer. -/
def withSubstSmt (r : TermSteps) (fn : SmtTerm → Bool) (t : Term) : Bool :=
  let u := __eo_to_smt t
  fn u ||
    (substituted r).any (fun q => q.1 == t && fn q.2) ||
    (foldedE r).any (fun q => q.1 == t && fn q.2.1)

/-- Variable substitution by a non-binding expression `s` in `Expr`. -/
def substExpr (x : Id) (s : Expr) : Expr → Expr
  | .Variable y => if y == x then s else .Variable y
  | .Let y v b =>
    .Let y (substExpr x s v) (if y == x then b else substExpr x s b)
  | .IfExpr c t el => .IfExpr (substExpr x s c) (substExpr x s t) (substExpr x s el)
  | .And es => .And (es.map (substExpr x s))
  | .Or es => .Or (es.map (substExpr x s))
  | .Implies a b => .Implies (substExpr x s a) (substExpr x s b)
  | .Not a => .Not (substExpr x s a)
  | .Equals a b => .Equals (substExpr x s a) (substExpr x s b)
  | .Plus a b => .Plus (substExpr x s a) (substExpr x s b)
  | .Minus a b => .Minus (substExpr x s a) (substExpr x s b)
  | .Times a b => .Times (substExpr x s a) (substExpr x s b)
  | .Division a b => .Division (substExpr x s a) (substExpr x s b)
  | .Remainder a b => .Remainder (substExpr x s a) (substExpr x s b)
  | .Modulo a b => .Modulo (substExpr x s a) (substExpr x s b)
  | .UMinus a => .UMinus (substExpr x s a)
  | .LessThan a b => .LessThan (substExpr x s a) (substExpr x s b)
  | .GreaterThan a b => .GreaterThan (substExpr x s a) (substExpr x s b)
  | .LessEquals a b => .LessEquals (substExpr x s a) (substExpr x s b)
  | .GreaterEquals a b => .GreaterEquals (substExpr x s a) (substExpr x s b)
  | .StringConcat a b => .StringConcat (substExpr x s a) (substExpr x s b)
  | .StringLength a => .StringLength (substExpr x s a)
  | .SubString a b c => .SubString (substExpr x s a) (substExpr x s b) (substExpr x s c)
  | .ADT c tps es => .ADT c tps (es.map (substExpr x s))
  | .IsConstructor a c => .IsConstructor (substExpr x s a) c
  | .ADTSelector a f => .ADTSelector (substExpr x s a) f
  | .Tuple es => .Tuple (es.map (substExpr x s))
  | .TupleSelect a i => .TupleSelect (substExpr x s a) i
  | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map (substExpr x s))
  | .Assume a b => .Assume (substExpr x s a) (substExpr x s b)
  | .BVNot a => .BVNot (substExpr x s a)
  | .BVAnd a b => .BVAnd (substExpr x s a) (substExpr x s b)
  | .BVOr a b => .BVOr (substExpr x s a) (substExpr x s b)
  | .BVXor a b => .BVXor (substExpr x s a) (substExpr x s b)
  | .BVShiftLeft a b => .BVShiftLeft (substExpr x s a) (substExpr x s b)
  | .BVAShiftRight a b => .BVAShiftRight (substExpr x s a) (substExpr x s b)
  | .BVLShiftRight a b => .BVLShiftRight (substExpr x s a) (substExpr x s b)
  | .BVNarrowingCast a w => .BVNarrowingCast (substExpr x s a) w
  | .BVWideningCast a w => .BVWideningCast (substExpr x s a) w
  | .BVUnsignedToSigned a => .BVUnsignedToSigned (substExpr x s a)
  | .BVSignedToUnsigned a => .BVSignedToUnsigned (substExpr x s a)
  | .BVToInt a => .BVToInt (substExpr x s a)
  | .IntToBV w sg a => .IntToBV w sg (substExpr x s a)
  | e => e

/-- Instantiates the defining equation `e ∈ eqs` at a call `c` using `Inox.eqInstB`. -/
def eqInstOfCall? (eqs : List Equation) (c : SmtTerm) : Option SmtTerm :=
  eqs.findSome? fun e =>
    match __eo_to_smt e.term with
    | .eq _ rhs =>
      let us := smtArgs c
      let inst := substSmt (Inox.bindParams e.params us) rhs
      if decide (smtHead (lhsOf e) = smtHead c) &&
          Inox.eqInstB e (.eq c inst) us &&
          noBinder (.eq c inst) then
        some (.eq c inst)
      else none
    | _ => none

/-- Equation instances for all calls `cs`. -/
def eqInstClauses (eqs : List Equation) (cs : List SmtTerm) : List SmtTerm :=
  (cs.filterMap (eqInstOfCall? eqs)).eraseDups

section HelperProofs

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

private theorem spine_append : ∀ (f : SmtTerm) (xs ys : List SmtTerm),
    spine f (xs ++ ys) = spine (spine f xs) ys
  | _, [], _ => rfl
  | f, x :: xs, ys => spine_append (.Apply f x) xs ys

private def applyDepth : SmtTerm → Nat
  | .Apply f _ => applyDepth f + 1
  | _ => 0

theorem spine_smtHead_smtArgs (c : SmtTerm) : spine (smtHead c) (smtArgs c) = c := by
  have haux : ∀ n t, applyDepth t ≤ n → spine (smtHead t) (smtArgs t) = t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hle
      unfold smtHead
      split
      · next f a =>
        have hlt : applyDepth f < n := by change applyDepth f + 1 ≤ n at hle; omega
        change spine (smtHead f) (smtArgs f ++ [a]) = .Apply f a
        rw [spine_append, ih (applyDepth f) hlt f (Nat.le_refl _)]; rfl
      · next t' hne =>
        unfold smtArgs
        split
        · next f a => exact absurd rfl (hne f a)
        · rfl
  exact haux (applyDepth c) c (Nat.le_refl _)

private theorem smtHead_nonApply {t : SmtTerm} (h : ∀ f a, t ≠ .Apply f a) :
    smtHead t = t ∧ smtArgs t = [] := by
  constructor
  · unfold smtHead
    split
    · next f a => exact absurd rfl (h f a)
    · rfl
  · unfold smtArgs
    split
    · next f a => exact absurd rfl (h f a)
    · rfl

theorem smtHead_idem (c : SmtTerm) : smtHead (smtHead c) = smtHead c := by
  have haux : ∀ n t, applyDepth t ≤ n → smtHead (smtHead t) = smtHead t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hle
      by_cases h : ∃ f a, t = .Apply f a
      · obtain ⟨f, _, rfl⟩ := h
        have hlt : applyDepth f < n := by change applyDepth f + 1 ≤ n at hle; omega
        exact ih (applyDepth f) hlt f (Nat.le_refl _)
      · have hna : ∀ f a, t ≠ .Apply f a := fun f a heq => h ⟨f, a, heq⟩
        rw [(smtHead_nonApply hna).1, (smtHead_nonApply hna).1]
  exact haux (applyDepth c) c (Nat.le_refl _)

theorem smtArgs_smtHead (c : SmtTerm) : smtArgs (smtHead c) = [] := by
  have haux : ∀ n t, applyDepth t ≤ n → smtArgs (smtHead t) = [] := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hle
      by_cases h : ∃ f a, t = .Apply f a
      · obtain ⟨f, _, rfl⟩ := h
        have hlt : applyDepth f < n := by change applyDepth f + 1 ≤ n at hle; omega
        exact ih (applyDepth f) hlt f (Nat.le_refl _)
      · have hna : ∀ f a, t ≠ .Apply f a := fun f a heq => h ⟨f, a, heq⟩
        rw [(smtHead_nonApply hna).1, (smtHead_nonApply hna).2]
  exact haux (applyDepth c) c (Nat.le_refl _)

theorem kSound_lits_list {M : SmtModel} : ∀ {gs : List SmtTerm},
    (∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true) →
    KSound M (gs.flatMap fun g => Inox.lits g true)
  | [], _ => fun _ h => by cases h
  | g :: gs, hg => by
    simp only [List.flatMap_cons]
    exact Inox.kSound_append
      (Inox.lits_sound g true (hg g List.mem_cons_self))
      (kSound_lits_list fun x hx => hg x (List.mem_cons_of_mem _ hx))

theorem kSound_closeUnder {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hty : LogosTyping)
    (hC : Ctx G O P D S Γ env p M) {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    KSound M (closeUnder p K) :=
  kSound_under hty hC.wf
    (Inox.kSound_append (kSound_closeK hC.close (p.defs.length + p.ones.length) hK) hC.known)

theorem kSound_addGuardK {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hty : LogosTyping)
    (hC : Ctx G O P D S Γ env p M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {g : SmtTerm} (hg : __smtx_model_eval M g = SmtValue.Boolean true) :
    KSound M (addGuardK p K g) :=
  kSound_closeUnder hty hC (Inox.kSound_append (Inox.lits_sound g true hg) hK)

/-- Symmetric non-`RegLan` equality invariant transferred across `eqClose` and `termEqAltsK`. -/
private def SameNonRegM (M : SmtModel) (u w : SmtTerm) : Prop :=
  ((∀ r, __smtx_model_eval M u ≠ .RegLan r) ↔ (∀ r, __smtx_model_eval M w ≠ .RegLan r)) ∧
  ((∀ r, __smtx_model_eval M w ≠ .RegLan r) → __smtx_model_eval M u = __smtx_model_eval M w)

private theorem sameNonRegM_refl (M : SmtModel) (u : SmtTerm) : SameNonRegM M u u :=
  ⟨Iff.rfl, fun _ => rfl⟩

private theorem sameNonRegM_trans {M : SmtModel} {a b c : SmtTerm}
    (hab : SameNonRegM M a b) (hbc : SameNonRegM M b c) : SameNonRegM M a c :=
  ⟨hab.1.trans hbc.1, fun hc => (hab.2 (hbc.1.mpr hc)).trans (hbc.2 hc)⟩

private theorem eval_eq_symm_ne_reg {M : SmtModel} {x y : SmtTerm}
    (hxy : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true) :
    ((∀ r, __smtx_model_eval M x ≠ .RegLan r) →
      __smtx_model_eval M y = __smtx_model_eval M x ∧ ∀ r, __smtx_model_eval M y ≠ .RegLan r) ∧
    ((∀ r, __smtx_model_eval M y ≠ .RegLan r) →
      __smtx_model_eval M x = __smtx_model_eval M y ∧ ∀ r, __smtx_model_eval M x ≠ .RegLan r) := by
  constructor
  · intro hneX
    have heq : __smtx_model_eval M y = __smtx_model_eval M x := by
      simp only [__smtx_model_eval] at hxy
      unfold __smtx_model_eval_eq at hxy
      split at hxy
      · next r1 _ hx _ => exact absurd hx (hneX r1)
      · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hxy
        exact hxy.symm
    exact ⟨heq, fun r hr => hneX r (heq ▸ hr)⟩
  · intro hneY
    have heq : __smtx_model_eval M x = __smtx_model_eval M y := by
      simp only [__smtx_model_eval] at hxy
      unfold __smtx_model_eval_eq at hxy
      split at hxy
      · next _ r2 _ hy => exact absurd hy (hneY r2)
      · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hxy
        exact hxy
    exact ⟨heq, fun r hr => hneY r (heq ▸ hr)⟩

private theorem sameNonRegM_of_eq {M : SmtModel} {x y : SmtTerm}
    (hxy : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true) :
    SameNonRegM M x y ∧ SameNonRegM M y x := by
  have hev := eval_eq_symm_ne_reg hxy
  have hiff : (∀ r, __smtx_model_eval M x ≠ .RegLan r) ↔
      (∀ r, __smtx_model_eval M y ≠ .RegLan r) :=
    ⟨fun hx => (hev.1 hx).2, fun hy => (hev.2 hy).2⟩
  exact ⟨⟨hiff, fun hy => (hev.2 hy).1⟩, ⟨hiff.symm, fun hx => (hev.1 hx).1⟩⟩

private theorem sameNonRegM_of_eqStep {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {pairs : List (SmtTerm × SmtTerm)} (hpairs : ∀ p ∈ pairs, p ∈ eqPairs K)
    {u : SmtTerm} {acc : List SmtTerm} (hacc : ∀ w ∈ acc, SameNonRegM M u w) :
    ∀ w ∈ eqStepTerms pairs acc, SameNonRegM M u w := by
  intro w hw
  have hmem := List.mem_eraseDups.mp hw
  rcases List.mem_append.mp hmem with ha | hf
  · exact hacc w ha
  · obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.mp hf
    have hpK := hpairs p hp
    simp only [eqPairs, List.mem_filterMap] at hpK
    obtain ⟨⟨t, bl⟩, hq, hqp⟩ := hpK
    have hqt : __smtx_model_eval M t = SmtValue.Boolean bl := hK _ hq
    cases t <;> cases bl <;> simp only [reduceCtorEq, Option.some.injEq] at hqp
    subst hqp
    rename_i x y
    have hxy := sameNonRegM_of_eq hqt
    split at hw'
    · next hcx =>
      simp only [List.mem_singleton] at hw'; subst hw'
      exact sameNonRegM_trans (hacc x (List.contains_iff_mem.mp hcx)) hxy.1
    · split at hw'
      · next hcy =>
        simp only [List.mem_singleton] at hw'; subst hw'
        exact sameNonRegM_trans (hacc y (List.contains_iff_mem.mp hcy)) hxy.2
      · cases hw'

theorem sameNonRegM_of_mem_eqClose {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {u w : SmtTerm} (hw : w ∈ eqClose K u) : SameNonRegM M u w := by
  unfold eqClose at hw
  suffices h : ∀ (n : Nat) (acc : List SmtTerm),
      (∀ z ∈ acc, SameNonRegM M u z) → ∀ z ∈ eqCloseLoop (eqPairs K) n acc, SameNonRegM M u z from
    h (eqPairs K).length [u] (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact sameNonRegM_refl M z) w hw
  intro n
  induction n with
  | zero => intro acc hacc z hz; exact hacc z hz
  | succ n ih =>
    intro acc hacc z hz
    simp only [eqCloseLoop] at hz
    split at hz
    · exact hacc z hz
    · exact ih _ (sameNonRegM_of_eqStep hK (fun _ hp => hp) hacc) z hz

private theorem eval_ne_reg_of_nonRegB (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {t : SmtTerm} (h : nonRegTermB t = true) :
    ∀ r, __smtx_model_eval M t ≠ .RegLan r := by
  simp only [nonRegTermB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  intro r hr
  have ht := (hty.1 M t hwf h.1).1
  rw [hr] at ht
  exact h.2 (by simpa [__smtx_typeof_value] using ht.symm)

theorem sameNonRegM_of_mem_termEqAltsK (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    ∀ (d : Nat) {u w : SmtTerm}, w ∈ termEqAltsK K d u → SameNonRegM M u w
  | 0, u, w, hw => sameNonRegM_of_mem_eqClose hK hw
  | d + 1, u, w, hw => by
    simp only [termEqAltsK] at hw
    have hmem := List.mem_eraseDups.mp hw
    rcases List.mem_append.mp hmem with hc0 | hdeep
    · exact sameNonRegM_of_mem_eqClose hK hc0
    · obtain ⟨w0, hw0, hfa⟩ := List.mem_flatMap.mp hdeep
      have hw0S := sameNonRegM_of_mem_eqClose hK hw0
      split at hfa
      · next f a =>
        split at hfa
        · next hnr =>
          simp only [Bool.and_eq_true] at hnr
          obtain ⟨f', hfMem, hrest⟩ := List.mem_flatMap.mp hfa
          obtain ⟨hf', hpF'⟩ := List.mem_filter.mp hfMem
          obtain ⟨a'', ha'', hclose⟩ := List.mem_flatMap.mp hrest
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha''
          have hfS := sameNonRegM_of_mem_termEqAltsK hty hwf hK d hf'
          have haS := sameNonRegM_of_mem_termEqAltsK hty hwf hK d ha'
          have hneF := eval_ne_reg_of_nonRegB hty hwf hnr.1.2
          have hneA := eval_ne_reg_of_nonRegB hty hwf hnr.2
          have hfEq : __smtx_model_eval M f = __smtx_model_eval M f' := hfS.2 (hfS.1.mp hneF)
          have haEq : __smtx_model_eval M a = __smtx_model_eval M a' := haS.2 (haS.1.mp hneA)
          have happ : __smtx_model_eval M (SmtTerm.Apply f a) =
              __smtx_model_eval M (SmtTerm.Apply f' a') := by
            rw [eval_apply_plain M hnr.1.1, eval_apply_plain M hpF', hfEq, haEq]
          have hApp : SameNonRegM M (SmtTerm.Apply f a) (SmtTerm.Apply f' a') :=
            ⟨⟨fun h r hr => h r (happ ▸ hr), fun h r hr => h r (happ.symm ▸ hr)⟩,
              fun _ => happ⟩
          exact sameNonRegM_trans (sameNonRegM_trans hw0S hApp) (sameNonRegM_of_mem_eqClose hK hclose)
        · cases hfa
      · cases hfa

theorem eval_eq_of_eqClose {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {u w : SmtTerm} (hw : w ∈ eqClose K u) (hne : ∀ r, __smtx_model_eval M u ≠ .RegLan r) :
    __smtx_model_eval M u = __smtx_model_eval M w :=
  let h := sameNonRegM_of_mem_eqClose hK hw
  h.2 (h.1.mp hne)

theorem eval_eq_of_termEqAltsK (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {d : Nat} {u w : SmtTerm}
    (hw : w ∈ termEqAltsK K d u) (hne : ∀ r, __smtx_model_eval M u ≠ .RegLan r) :
    __smtx_model_eval M u = __smtx_model_eval M w :=
  let h := sameNonRegM_of_mem_termEqAltsK hty hwf hK d hw
  h.2 (h.1.mp hne)

private theorem map_eval_eq_of_callEqAlts (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {D : List Data} {vs : List Value} :
    ∀ {us : List SmtTerm} {d : Nat} {us' : List SmtTerm},
      us' ∈ listProd (us.map (termEqAltsK K d)) →
      List.map (__smtx_model_eval M) us' = List.map (trV D) vs →
      List.map (__smtx_model_eval M) us = List.map (trV D) vs
  | [], _, [], _, h => h
  | [], _, _ :: _, hm, _ => by simp [listProd] at hm
  | _ :: _, _, [], hm, h => by
    simp only [List.map_cons, listProd, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨_, _, _, _, he⟩ := hm; cases he
  | u :: us, d, u' :: us', hm, h => by
    simp only [List.map_cons, listProd, List.mem_flatMap, List.mem_map, List.cons.injEq] at hm h
    obtain ⟨x, hx, xs, hxs, hxu, hxss⟩ := hm
    subst hxu hxss
    have huEq : __smtx_model_eval M u = __smtx_model_eval M x := by
      have hS := sameNonRegM_of_mem_termEqAltsK hty hwf hK d hx
      cases vs with
      | nil => cases h
      | cons v vs' =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact hS.2 (fun r hr => trV_ne_regLanV D v r (h.1.symm.trans hr))
    cases vs with
    | nil => cases h
    | cons v vs' =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨huEq.trans h.1, map_eval_eq_of_callEqAlts hty hwf hK hxs h.2⟩

theorem called_of_reachedByEq {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {c : SmtTerm}
    (hr : reachedByEq p.eqs p.base p.alls J K c = true) : Called G O P D S M c := by
  simp only [reachedByEq, callEqAlts, List.any_eq_true, List.mem_map] at hr
  obtain ⟨c', ⟨args', hargs', rfl⟩, hc'⟩ := hr
  obtain ⟨s, hs, us, vs, hcEq, hus, hvs, hn⟩ :=
    called_of_reachedBy0 hO hTW hty hS hP hEnv hM hJ hK hc'
  have hhead : smtHead (spine (smtHead c) args') = .UConst (nm s.name) (s.toDef D).ty := by
    rw [hcEq, smtHead_spine]; rfl
  have hargsEq : smtArgs (spine (smtHead c) args') = us := by
    rw [hcEq, smtArgs_spine]; rfl
  rw [smtHead_spine, smtHead_idem] at hhead
  rw [smtArgs_spine, smtArgs_smtHead, List.nil_append] at hargsEq
  subst hargsEq
  refine ⟨s, hs, smtArgs c, vs, ?_, map_eval_eq_of_callEqAlts hty hM.wf hK hargs' hus, hvs, hn⟩
  rw [← hhead, spine_smtHead_smtArgs]

theorem eqInstOfCall?_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e) {M : SmtModel} (hwf : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {c φ : SmtTerm} (hC : Called G O P D S M c)
    (hinst : eqInstOfCall? eqs c = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [eqInstOfCall?, List.findSome?_eq_some_iff] at hinst
  obtain ⟨pre, e, suf, heq, hSome, -⟩ := hinst
  have he : e ∈ eqs := by rw [heq]; simp
  split at hSome
  · next lhs rhs hterm =>
    split at hSome
    · next hcond =>
      simp only [Option.some.injEq] at hSome
      subst hSome
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hhd, hinstB⟩, -⟩ := hcond
      simp only [Inox.eqInstB, Bool.and_eq_true, decide_eq_true_eq] at hinstB
      obtain ⟨⟨hparams, hnb⟩, hsubst⟩ := hinstB
      obtain ⟨hσ, htyped⟩ := Inox.params_of_paramsB hty hwf hparams
      have hgood := goodOn_callsV hO hty hS hP hE hwf hcalls e he _ htyped
      have hs : __smtx_model_eval M (.eq c (substSmt (Inox.bindParams e.params (smtArgs c)) rhs)) =
          __smtx_model_eval (setConsts M (Inox.bindValues e.params ((smtArgs c).map (__smtx_model_eval M))))
            (__eo_to_smt e.term) := by
        rw [← hsubst, Inox.Fresh.eval_subst hσ M _ hnb, Inox.bindingValues_bindParams]
      rw [hs]
      refine hgood.2 fun s hs hfor => ?_
      obtain ⟨s', hs', us, vs, hl, hus, hvs, n, v, hres⟩ := hC
      obtain ⟨-, body, hbody, _, _, hterm2⟩ := hfor
      have hhead : smtHead c = .UConst (nm s'.name) (s'.toDef D).ty := by
        rw [hl, smtHead_spine]; rfl
      have hargs : smtArgs c = us := by
        rw [hl, smtArgs_spine]; rfl
      have hheadL : smtHead (lhsOf e) = .UConst (nm s.name) (s.toDef D).ty := by
        simp [lhsOf, hterm2, smtHead_spine]; rfl
      rw [hheadL, hhead] at hhd
      have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhd))
      subst hss
      rw [hargs]
      exact ⟨vs, hvs, hus, n, v, hres.call hP hs hbody⟩
    · cases hSome
  · cases hSome

end HelperProofs

end Helpers

/-! ## Part 1: Guarded ADT invariants & recursive field refinements -/

section AdtAndFieldRules

/-- Pure fragment of `Expr` expressions whose `Semantics.eval` and `FEval.fevalA` agree and
never produce a `PropV` value. -/
def pureRefPredB (eqSyms : List Id) : List Id → Expr → Bool
  | _, .BooleanLiteral _ | _, .IntegerLiteral _ | _, .StringLiteral _
  | _, .CharLiteral _ | _, .BVLiteral _ _ _ | _, .FractionLiteral _ _
  | _, .UnitLiteral => true
  | bound, .Variable x => bound.contains x
  | bound, .Let x v b => pureRefPredB eqSyms bound v && pureRefPredB eqSyms (x :: bound) b
  | bound, .IfExpr c t el =>
    pureRefPredB eqSyms bound c && pureRefPredB eqSyms bound t && pureRefPredB eqSyms bound el
  | bound, .Not a | bound, .UMinus a | bound, .BVNot a | bound, .StringLength a
  | bound, .IsConstructor a _ | bound, .ADTSelector a _ | bound, .TupleSelect a _
  | bound, .BVNarrowingCast a _ | bound, .BVWideningCast a _
  | bound, .BVUnsignedToSigned a | bound, .BVSignedToUnsigned a
  | bound, .BVToInt a | bound, .IntToBV _ _ a => pureRefPredB eqSyms bound a
  | bound, .Equals a b | bound, .Implies a b | bound, .Plus a b | bound, .Minus a b
  | bound, .Times a b | bound, .Division a b | bound, .Remainder a b | bound, .Modulo a b
  | bound, .LessThan a b | bound, .GreaterThan a b | bound, .LessEquals a b
  | bound, .GreaterEquals a b | bound, .StringConcat a b | bound, .BVAnd a b | bound, .BVOr a b
  | bound, .BVXor a b | bound, .BVShiftLeft a b | bound, .BVAShiftRight a b
  | bound, .BVLShiftRight a b =>
    pureRefPredB eqSyms bound a && pureRefPredB eqSyms bound b
  | bound, .SubString a b c =>
    pureRefPredB eqSyms bound a && pureRefPredB eqSyms bound b && pureRefPredB eqSyms bound c
  | bound, .And es | bound, .Or es | bound, .Tuple es =>
    es.all (pureRefPredB eqSyms bound)
  | bound, .FunctionInvocation f tps args =>
    tps.isEmpty && eqSyms.contains f && args.all (pureRefPredB eqSyms bound)
  | _, _ => false

/-- Loops down from `init` to a closed subset of `funEqs` equations whose bodies lie in
`pureRefPredB`. -/
def pureEqSymsLoop (eqs : List Equation) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, syms =>
    let next := syms.filter fun f =>
      eqs.any fun e =>
        (sigOf e).name == f && !(sigOf e).prop &&
          pureRefPredB syms ((sigOf e).params.map Prod.fst) (bodyOf e)
    if next.length == syms.length then syms else pureEqSymsLoop eqs n next

/-- Closed list of equation function names usable inside `pureRefPredB`. -/
def pureEqSyms (eqs : List Equation) : List Id :=
  let init := (eqs.filter fun e => !(sigOf e).prop).map fun e => (sigOf e).name
  pureEqSymsLoop eqs (init.length + 1) init

/-- Decidable syntactic check ensuring an expression contains no `Let`, `Lambda`, `Forall`, or
`PropAssume` binder. -/
def noLetExpr : Expr → Bool
  | .Let _ _ _ | .Lambda _ _ | .Forall _ _ | .PropAssume _ _ => false
  | .Assume a b | .Equals a b | .Implies a b | .Plus a b | .Minus a b | .Times a b
  | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .StringConcat a b | .BVAnd a b | .BVOr a b
  | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .MapApply a b =>
    noLetExpr a && noLetExpr b
  | .IfExpr c a b | .SubString c a b | .MapUpdated c a b =>
    noLetExpr c && noLetExpr a && noLetExpr b
  | .Not a | .UMinus a | .BVNot a | .StringLength a | .IsConstructor a _ | .ADTSelector a _
  | .TupleSelect a _ | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a =>
    noLetExpr a
  | .And es | .Or es | .Tuple es | .ADT _ _ es | .FiniteSet es _
  | .FunctionInvocation _ _ es => es.all noLetExpr
  | .Application f es => noLetExpr f && es.all noLetExpr
  | _ => true

/-- Checks whether a constructor-field expression matches a field refinement of constructor `c`
or a recursive ADT invariant call on field `f` of the same sort `a`. -/
def symInvLeafOkB (D : List Data) (S : List Sig) (Rf : List Refinement) (eqSyms : List Id)
    (invId a x0 c : Id) (fs : List (Id × Ty)) (e : Expr) : Bool :=
  (match e with
   | .BooleanLiteral true => true
   | .Not (.IsConstructor (.Variable x) c') => x == x0 && c != c'
   | .FunctionInvocation g tps [.ADTSelector (.Variable x) f] =>
     tps.isEmpty && g == invId && x == x0 &&
       fs.any (fun p => p.1 == f && match p.2 with | .ADTType a' [] => a' == a | _ => false)
   | _ => false) ||
  fs.any fun (f, A) =>
    match Rf.find? (fun rf => rf.1 == c && rf.2.1 == f) with
    | some (_, _, y, pred) =>
      pureRefPredB eqSyms [y] pred &&
      decide (infer D S [(y, A)] pred = some .bool) &&
      noLetExpr pred &&
      exprBeq e (substExpr y (.ADTSelector (.Variable x0) f) pred)
    | none => false

/-- Decidable check that `substExpr` handles every constructor of `e` and no `Let` binder shadows
`x0`. -/
def substSafeExpr (x0 : Id) : Expr → Bool
  | .Variable _ | .BooleanLiteral _ | .IntegerLiteral _ | .StringLiteral _
  | .CharLiteral _ | .BVLiteral _ _ _ | .FractionLiteral _ _ | .FPLiteral _ _ _
  | .UnitLiteral | .RoundNearestTiesToEven | .RoundNearestTiesToAway
  | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero | .Error => true
  | .Let y v b => y != x0 && substSafeExpr x0 v && substSafeExpr x0 b
  | .IfExpr c t el | .SubString c t el =>
    substSafeExpr x0 c && substSafeExpr x0 t && substSafeExpr x0 el
  | .Not a | .UMinus a | .BVNot a | .StringLength a | .IsConstructor a _ | .ADTSelector a _
  | .TupleSelect a _ | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a =>
    substSafeExpr x0 a
  | .Assume a b | .Equals a b | .Implies a b | .Plus a b | .Minus a b | .Times a b
  | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .StringConcat a b | .BVAnd a b | .BVOr a b
  | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b =>
    substSafeExpr x0 a && substSafeExpr x0 b
  | .And es | .Or es | .Tuple es | .ADT _ _ es | .FunctionInvocation _ _ es =>
    es.all (substSafeExpr x0)
  | _ => false

/-- Symbolic verifier showing that on constructor `c` with fields `fs`, the invariant function
body evaluates to `true` from `Rf` field refinements and structural recursive `invId` calls. -/
def symInvOkB (D : List Data) (S : List Sig) (Rf : List Refinement) (eqSyms : List Id)
    (invId a x0 c : Id) (fs : List (Id × Ty)) : Nat → Expr → Bool
  | 0, e => symInvLeafOkB D S Rf eqSyms invId a x0 c fs e
  | d + 1, e =>
    symInvLeafOkB D S Rf eqSyms invId a x0 c fs e ||
    match e with
    | .And es => es.all (symInvOkB D S Rf eqSyms invId a x0 c fs d)
    | .Implies (.IsConstructor (.Variable x) c') rhs =>
      x == x0 && (if c == c' then symInvOkB D S Rf eqSyms invId a x0 c fs d rhs else true)
    | .IfExpr (.IsConstructor (.Variable x) c') t el =>
      x == x0 &&
      (if c == c' then symInvOkB D S Rf eqSyms invId a x0 c fs d t
       else symInvOkB D S Rf eqSyms invId a x0 c fs d el)
    | .Let z (.ADTSelector (.Variable x) f) b =>
      z != x0 && x == x0 && fs.any (fun p => p.1 == f) && substSafeExpr x0 b &&
        symInvOkB D S Rf eqSyms invId a x0 c fs d (substExpr z (.ADTSelector (.Variable x0) f) b)
    | .Let z (.Variable x) b =>
      z != x0 && x == x0 && substSafeExpr x0 b &&
        symInvOkB D S Rf eqSyms invId a x0 c fs d (substExpr z (.Variable x0) b)
    | _ => false

/-- Checks whether signature `s` is a non-propositional unary Boolean predicate on ADT sort `a`. -/
def isAdt1Sig (s : Sig) (a : Id) : Bool :=
  !s.prop && match s.params, s.ret with
  | [(_, .ADTType a' [])], .BooleanType => a' == a
  | _, _ => false

/-- Computable verifier checking that unary Boolean function `invId` in `eqs` enforces an
inductive ADT sort invariant on sort `a` derivable from constructor field refinements `Rf`. -/
def adtInvFunOkB (D : List Data) (S : List Sig) (Rf : List Refinement) (eqs : List Equation)
    (invId a : Id) : Bool :=
  let eqSyms := pureEqSyms eqs
  dataCheck D &&
  match findSig S invId, findData D a, eqs.find? (fun e => (sigOf e).name == invId) with
  | some s, some d, some e =>
    isAdt1Sig s a &&
    eqSyms.contains invId &&
    match (sigOf e).params with
    | [(x0, .ADTType a' [])] =>
      a' == a &&
      d.ctors.all fun (c, fs) => symInvOkB D S Rf eqSyms invId a x0 c fs 32 (bodyOf e)
    | _ => false
  | _, _, _ => false

/-- Proven typed term discovered along query variables, constructor selectors, and equalities. -/
structure TypedInfo where
  term : SmtTerm
  ty : Ty
  srcCtorField : Option (Id × Id) := none

/-- Deduplicates `TypedInfo` nodes without requiring `LawfulBEq TypedInfo`. -/
def dedupInfos : List TypedInfo → List TypedInfo
  | [] => []
  | x :: xs =>
    let r := dedupInfos xs
    if r.any (fun y => y.term == x.term && Inox.Input.tyEq y.ty x.ty &&
        decide (y.srcCtorField = x.srcCtorField)) then r else x :: r

/-- Collects all `TypedInfo` nodes reachable from `Γ` and `DtSel` chains in `pool` modulo
`eqClose K` along constructors tested (or unique) in `K`. -/
def collectTypedStep (D : List Data) (K : List (SmtTerm × Bool)) (pool : List SmtTerm)
    (acc : List TypedInfo) : List TypedInfo :=
  let sels : List TypedInfo := acc.flatMap fun info =>
    match info.ty with
    | .ADTType a [] =>
      (eqClose K info.term).flatMap fun obj' =>
        pool.filterMap fun u =>
          match u with
          | .Apply (.DtSel s dd i j) arg =>
            if arg == obj' then
              match dataOfSort D s dd with
              | some d =>
                if d.name == a then
                  match d.ctors[i]? with
                  | some (c, fs) =>
                    match fs[j]? with
                    | some (f, A) =>
                      let testerOk :=
                        decide (d.ctors.length = 1) ||
                        decide (((SmtTerm.DtTester s dd i).Apply obj', true) ∈ K) ||
                        entailedBy [] [] K ((SmtTerm.DtTester s dd i).Apply obj')
                      if testerOk then some ⟨u, A, some (c, f)⟩ else none
                    | none => none
                  | none => none
                else none
              | none => none
            else none
          | _ => none
    | _ => []
  let expanded : List TypedInfo := sels.flatMap fun info =>
    (eqClose K info.term).map fun w => { info with term := w }
  dedupInfos (acc ++ expanded)

/-- Loop helper iterating `collectTypedStep`. -/
def collectTypedLoop (D : List Data) (K : List (SmtTerm × Bool)) (pool : List SmtTerm) :
    Nat → List TypedInfo → List TypedInfo
  | 0, acc => acc
  | n + 1, acc =>
    let next := collectTypedStep D K pool acc
    if next.length == acc.length then acc else collectTypedLoop D K pool n next

/-- Iterates `collectTypedStep` up to `steps` rounds starting from `Γ`'s flat-typed variables. -/
def collectTypedTerms (D : List Data) (Γ : List (Id × Ty)) (K : List (SmtTerm × Bool))
    (pool : List SmtTerm) (steps : Nat := 12) : List TypedInfo :=
  let base : List TypedInfo := (Γ.map Prod.fst).eraseDups.flatMap fun x =>
    match Γ.lookup x with
    | some A =>
      if flatTy A then
        let u0 := SmtTerm.UConst (nm x) (trT D A)
        (eqClose K u0).map fun w => ⟨w, A, none⟩
      else []
    | none => []
  collectTypedLoop D K pool steps (dedupInfos base)

/-- Emits all guarded ADT invariants (`type-adttype guarded`) and constructor field refinement
facts (`Refinement`, `pureRefPredB`, unary `pureEqSyms`) provable on typed terms `pool`. -/
def adtFactsUnder (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (Rf : List Refinement)
    (eqs : List Equation) (typed : Bool) (invs : List (Id × Id))
    (K : List (SmtTerm × Bool)) (pool : List SmtTerm) : List SmtTerm :=
  if !typed || !dataCheck D then [] else
  let eqSyms := pureEqSyms eqs
  let invFuns := eqs.filterMap fun e =>
    match (sigOf e).params with
    | [(_, .ADTType a [])] =>
      if adtInvFunOkB D S Rf eqs (sigOf e).name a then some (a, (sigOf e).name) else none
    | _ => none
  let allInvs := invFuns ++ invs
  let infos := collectTypedTerms D Γ K pool
  (infos.flatMap fun info =>
    let invClauses := match info.ty with
      | .ADTType a [] =>
        allInvs.filterMap fun (a', g) =>
          if a' == a then
            match findSig S g with
            | some sg =>
              if isAdt1Sig sg a then
                some ((SmtTerm.UConst (nm g) (sg.toDef D).ty).Apply info.term)
              else none
            | none => none
          else none
      | _ => []
    let refClauses := match info.srcCtorField with
      | some (c, f) =>
        match Rf.find? (fun rf => rf.1 == c && rf.2.1 == f) with
        | some (_, _, y, pred) =>
          let pureC :=
            if pureRefPredB eqSyms [y] pred &&
                decide (infer D S [(y, info.ty)] pred = some .bool) &&
                decide (Unreserved (nm y)) &&
                S.all (fun s => decide (nm s.name ≠ nm y ∨ (s.toDef D).ty ≠ trT D info.ty)) &&
                decide (__smtx_typeof info.term = trT D info.ty) &&
                plainHead info.term then
              let smtPred := tr D S [(y, info.ty)] pred
              if noBinder smtPred then
                [substSmt [(nm y, trT D info.ty, info.term)] smtPred]
              else []
            else []
          let totC := match info.ty, pred with
            | .ADTType a [], .FunctionInvocation g [] [.Variable y'] =>
              if y' == y && eqSyms.contains g then
                match findSig S g with
                | some sg =>
                  if isAdt1Sig sg a then
                    [(SmtTerm.UConst (nm g) (sg.toDef D).ty).Apply info.term]
                  else []
                | none => []
              else []
            | _, _ => []
          pureC ++ totC
        | none => []
      | none => []
    invClauses ++ refClauses).eraseDups

set_option linter.concreteInstances false in
/-- Semantic precondition for optional external invariant hints `(a, inv) ∈ invs`. -/
def AdtInvsOk [FunTyping] [FunCodes] (G : Graph) (O : Oracle) (P : Program) (D : List Data)
    (S : List Sig) (invs : List (Id × Id)) : Prop :=
  ∀ a inv, (a, inv) ∈ invs → ∃ s ∈ S, s.name = inv ∧ s.prop = false ∧
    (∃ x, s.params = [(x, .ADTType a [])]) ∧ s.ret = .BooleanType ∧
    ∀ v, HasV D v (.ADTType a []) →
      (∃ E, O.DetC QEquiv.SQ (.has_type P E v (.ADTType a [])) true) →
      ∃ n : Nat, fcallA (asmC G O P) G O P n inv [] [] [v] = .Ok (.BoolV true)

section AdtAndFieldProofs

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

private theorem mem_filter_length_eq {α : Type _} (p : α → Bool) :
    ∀ {xs : List α}, (xs.filter p).length = xs.length → ∀ x ∈ xs, p x = true
  | [], _, _, hx => by cases hx
  | a :: xs, hlen, x, hx => by
    cases hpa : p a
    · exfalso
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
      have hle := List.length_filter_le p xs
      omega
    · simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpa
      · exact mem_filter_length_eq p hlen x hx

theorem pureEqSymsLoop_spec {eqs : List Equation} :
    ∀ n syms f, f ∈ pureEqSymsLoop eqs n syms →
      ∃ e ∈ eqs, (sigOf e).name = f ∧ (sigOf e).prop = false ∧
        pureRefPredB (pureEqSymsLoop eqs n syms) ((sigOf e).params.map Prod.fst) (bodyOf e) = true
  | 0, _, f, hf => by simp [pureEqSymsLoop] at hf
  | n + 1, syms, f, hf => by
    simp only [pureEqSymsLoop] at hf ⊢
    split at hf
    · next hlen =>
      have hmem := mem_filter_length_eq _ (beq_iff_eq.mp hlen) f hf
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hmem
      obtain ⟨e, he, ⟨rfl, hprop⟩, hp⟩ := hmem
      exact ⟨e, he, rfl, hprop, by simp [hlen, hp]⟩
    · next hne =>
      have ih := pureEqSymsLoop_spec n _ f hf
      simpa [hne] using ih

theorem pureEqSyms_spec {eqs : List Equation} {f : Id} (hf : f ∈ pureEqSyms eqs) :
    ∃ e ∈ eqs, (sigOf e).name = f ∧ (sigOf e).prop = false ∧
      pureRefPredB (pureEqSyms eqs) ((sigOf e).params.map Prod.fst) (bodyOf e) = true :=
  pureEqSymsLoop_spec _ _ f hf

theorem hTy_of_adtOk {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {env : Env}
    {typed : Bool}
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    (ht : typed = true) :
    ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w ∧
        O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) w A) true := by
  intro x A hflat hx
  obtain ⟨w, hw⟩ := hbound ht x A hflat hx
  exact ⟨w, hw, hAdt ht x A w hx hw⟩

theorem has_type_refinement {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {E : Env} {v : Value} {y : Id} {A : Ty} {pred : Expr}
    (h : O.DetC QEquiv.SQ (.has_type P E v (.RefinementType y A pred)) true) :
    ∃ fuel w, eval O P true fuel (env_bind E y v) pred = .Ok w ∧ value_holds O P w = true := by
  have ht : O.has_type P E v (.RefinementType y A pred) = true := hTW.detC _ _ h
  have hwfT := hTW.wf (q := .has_type P E v (.RefinementType y A pred)) ht
  rw [(hTW.so hO).has_type _ _ _ _ hwfT] at ht
  simp only [Bool.and_eq_true] at ht
  have hholds : O.holds P (env_bind E y v) pred = true := ht.2
  have hwfH := hTW.wf (q := .holds P (env_bind E y v) pred) hholds
  rw [(hTW.so hO).holds _ _ _ hwfH] at hholds
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hholds
  obtain ⟨fuel, w, hw, hvh⟩ := hholds
  exact ⟨fuel, w, hw, hvh⟩

private theorem pureRefPredB_all_mem {eqSyms bound : List Id} :
    ∀ {es : List Expr} {e : Expr}, es.all (pureRefPredB eqSyms bound) = true → e ∈ es →
      pureRefPredB eqSyms bound e = true
  | _, _, h, he => List.all_eq_true.mp h _ he

private theorem lookup_var_env_bind_eq {vars1 vars2 : List Binding} {x : Id} {v : Value}
    {bound : List Id}
    (hvars : ∀ z ∈ bound, lookup_var vars1 z = lookup_var vars2 z) :
    ∀ z ∈ x :: bound, lookup_var (Binding.Binding x v :: vars1) z =
      lookup_var (Binding.Binding x v :: vars2) z := by
  intro z hz
  simp only [lookup_var]
  by_cases hzx : z = x
  · subst hzx; simp
  · rcases List.mem_cons.mp hz with rfl | hzb
    · exact absurd rfl hzx
    · simp only [hzx, dite_false]
      exact hvars z hzb

private theorem eval_call_eq_fcall {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {eqs : List Equation} {eqSyms : List Id}
    (hEq : ∀ f ∈ eqSyms, ∃ e ∈ eqs, (sigOf e).name = f ∧ EqBody G P D S e ∧
      pureRefPredB eqSyms ((sigOf e).params.map Prod.fst) (bodyOf e) = true)
    {k : Nat}
    (ihK : ∀ (fuel : Int) (e : Expr) (env1 env2 : Env) (bound : List Id),
      fuel.toNat ≤ k → pureRefPredB eqSyms bound e = true →
      (∀ x ∈ bound, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x) →
      eval O P true fuel env1 e = fevalA A G O P fuel (.Env [] (env_vars env2)) e) :
    ∀ (fuel : Int) (f : Id) (tenv : List TypeBinding) (vs : List Value),
      fuel.toNat ≤ k + 1 → f ∈ eqSyms →
      call O P true fuel f [] tenv vs = fcallA A G O P fuel f [] [] vs := by
  intro fuel f tenv vs hfuel hf
  by_cases hf0 : fuel ≤ 0
  · rw [Inox.Semantics.call]; simp only [hf0, ↓reduceDIte]
    rw [fcallA]; simp only [hf0, ↓reduceDIte]
  · obtain ⟨e, -, rfl, hEB, hpure⟩ := hEq f hf
    obtain ⟨_, hbody, _, _, _, _⟩ := hEB
    obtain ⟨hG, hlu⟩ := hbody
    cases P with
    | Program fs cs ss is eqsP ft =>
      dsimp only at hlu
      rw [Inox.Semantics.call]; simp only [hf0, ↓reduceDIte, hlu, bind_types]
      rw [fcallA]; simp only [hf0, ↓reduceDIte, hG, hlu, bind_types]
      cases hba : bind_all ((sigOf e).params.map Prod.fst) vs with
      | Ok bs =>
        exact ihK (fuel - 1) (bodyOf e) _ (.Env [] bs) ((sigOf e).params.map Prod.fst)
          (by omega) hpure (fun _ _ => rfl)
      | Stuck => rfl
      | OutOfFuel => rfl

private theorem eval_eq_feval_pure_step {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {eqSyms : List Id} {fuel : Int}
    (hCall : ∀ f tenv vs, f ∈ eqSyms →
      call O P true fuel f [] tenv vs = fcallA A G O P fuel f [] [] vs) :
    ∀ (s : Nat) (e : Expr) (env1 env2 : Env) (bound : List Id),
      sizeOf e ≤ s → pureRefPredB eqSyms bound e = true →
      (∀ x ∈ bound, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x) →
      eval O P true fuel env1 e = fevalA A G O P fuel (.Env [] (env_vars env2)) e := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ihS =>
    intro e env1 env2 bound hsize hp hvars
    have hlist : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < s) →
        (∀ a ∈ es, pureRefPredB eqSyms bound a = true) →
        eval_list O P true fuel env1 es = feval_listA A G O P fuel (.Env [] (env_vars env2)) es := by
      intro es hs ha
      induction es with
      | nil => simp [eval_list, feval_listA]
      | cons a es ihE =>
        simp only [eval_list, feval_listA]
        rw [ihS (sizeOf a) (hs a (.head _)) a env1 env2 bound (Nat.le_refl _)
          (ha a (.head _)) hvars,
          ihE (fun b hb => hs b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))]
        cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
        | Ok _ => cases feval_listA A G O P fuel (.Env [] (env_vars env2)) es <;> rfl
        | Stuck => rfl
        | OutOfFuel => rfl
    have hand : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < s) →
        (∀ a ∈ es, pureRefPredB eqSyms bound a = true) →
        eval_and O P true fuel env1 es = feval_andA A G O P fuel (.Env [] (env_vars env2)) es := by
      intro es hs ha
      induction es with
      | nil => simp [eval_and, feval_andA]
      | cons a es ihE =>
        simp only [eval_and, feval_andA, Inox.Semantics.eval_bool, feval_boolA]
        rw [ihS (sizeOf a) (hs a (.head _)) a env1 env2 bound (Nat.le_refl _)
          (ha a (.head _)) hvars]
        cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
        | Ok v =>
          cases v with
          | BoolV b =>
            cases b with
            | false => rfl
            | true => exact ihE (fun b hb => hs b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))
          | _ => rfl
        | Stuck => rfl
        | OutOfFuel => rfl
    have hor : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < s) →
        (∀ a ∈ es, pureRefPredB eqSyms bound a = true) →
        eval_or O P true fuel env1 es = feval_orA A G O P fuel (.Env [] (env_vars env2)) es := by
      intro es hs ha
      induction es with
      | nil => simp [eval_or, feval_orA]
      | cons a es ihE =>
        simp only [eval_or, feval_orA, Inox.Semantics.eval_bool, feval_boolA]
        rw [ihS (sizeOf a) (hs a (.head _)) a env1 env2 bound (Nat.le_refl _)
          (ha a (.head _)) hvars]
        cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
        | Ok v =>
          cases v with
          | BoolV b =>
            cases b with
            | true => rfl
            | false => exact ihE (fun b hb => hs b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))
          | _ => rfl
        | Stuck => rfl
        | OutOfFuel => rfl
    cases e with
    | BooleanLiteral _ | IntegerLiteral _ | StringLiteral _ | CharLiteral _
    | BVLiteral _ _ _ | FractionLiteral _ _ | UnitLiteral =>
      simp [eval, fevalA]
    | Variable x =>
      simp only [pureRefPredB, List.contains_iff_mem] at hp
      rw [eval, fevalA]
      simp only [env_vars]
      exact hvars x hp
    | Let x v b =>
      simp only [pureRefPredB, Bool.and_eq_true] at hp
      simp only [Expr.Let.sizeOf_spec] at hsize
      rw [eval, fevalA, ihS (sizeOf v) (by omega) v env1 env2 bound (Nat.le_refl _) hp.1 hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) v with
      | Ok w =>
        dsimp only
        have hEb : Env.Env [] (env_vars (env_bind env2 x w)) =
            env_bind (.Env [] (env_vars env2)) x w := by cases env2; rfl
        rw [← hEb]
        exact ihS (sizeOf b) (by omega) b (env_bind env1 x w) (env_bind env2 x w) (x :: bound)
          (Nat.le_refl _) hp.2 (fun z hz => by
            cases env1; cases env2; exact lookup_var_env_bind_eq hvars z hz)
      | Stuck => rfl
      | OutOfFuel => rfl
    | IfExpr c t el =>
      simp only [pureRefPredB, Bool.and_eq_true] at hp
      simp only [Expr.IfExpr.sizeOf_spec] at hsize
      rw [eval, fevalA]
      simp only [Inox.Semantics.eval_bool, feval_boolA,
        ihS (sizeOf c) (by omega) c env1 env2 bound (Nat.le_refl _) hp.1.1 hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) c with
      | Ok v =>
        cases v with
        | BoolV b =>
          cases b with
          | true => exact ihS (sizeOf t) (by omega) t env1 env2 bound (Nat.le_refl _) hp.1.2 hvars
          | false => exact ihS (sizeOf el) (by omega) el env1 env2 bound (Nat.le_refl _) hp.2 hvars
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | FunctionInvocation f tps args =>
      simp only [pureRefPredB, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem,
        List.all_eq_true] at hp
      rcases hp with ⟨⟨rfl, hfIn⟩, ha⟩
      simp only [Expr.FunctionInvocation.sizeOf_spec] at hsize
      rw [eval, fevalA,
        hlist args (fun a haM => by have := List.sizeOf_lt_of_mem haM; omega) ha]
      cases feval_listA A G O P fuel (.Env [] (env_vars env2)) args with
      | Ok vs => exact hCall f (env_types env1) vs hfIn
      | Stuck => rfl
      | OutOfFuel => rfl
    | And es =>
      simp only [pureRefPredB, List.all_eq_true] at hp
      simp only [Expr.And.sizeOf_spec] at hsize
      rw [eval, fevalA]
      exact hand es (fun a haM => by have := List.sizeOf_lt_of_mem haM; omega) hp
    | Or es =>
      simp only [pureRefPredB, List.all_eq_true] at hp
      simp only [Expr.Or.sizeOf_spec] at hsize
      rw [eval, fevalA]
      exact hor es (fun a haM => by have := List.sizeOf_lt_of_mem haM; omega) hp
    | Tuple es =>
      simp only [pureRefPredB, List.all_eq_true] at hp
      simp only [Expr.Tuple.sizeOf_spec] at hsize
      rw [eval, fevalA,
        hlist es (fun a haM => by have := List.sizeOf_lt_of_mem haM; omega) hp]
      cases feval_listA A G O P fuel (.Env [] (env_vars env2)) es <;> rfl
    | SubString a b c =>
      simp only [pureRefPredB, Bool.and_eq_true] at hp
      simp only [Expr.SubString.sizeOf_spec] at hsize
      rw [eval, fevalA]
      simp only [Inox.Semantics.eval_string, feval_stringA, Inox.Semantics.eval_int, feval_intA,
        ihS (sizeOf a) (by omega) a env1 env2 bound (Nat.le_refl _) hp.1.1 hvars,
        ihS (sizeOf b) (by omega) b env1 env2 bound (Nat.le_refl _) hp.1.2 hvars,
        ihS (sizeOf c) (by omega) c env1 env2 bound (Nat.le_refl _) hp.2 hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
      | Ok va =>
        cases va with
        | StringV _ =>
          cases fevalA A G O P fuel (.Env [] (env_vars env2)) b with
          | Ok vb =>
            cases vb with
            | IntV _ =>
              cases fevalA A G O P fuel (.Env [] (env_vars env2)) c with
              | Ok vc => cases vc <;> rfl
              | Stuck => rfl
              | OutOfFuel => rfl
            | _ => rfl
          | Stuck => rfl
          | OutOfFuel => rfl
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | Not a =>
      simp only [pureRefPredB] at hp
      rw [eval, fevalA]
      simp only [Inox.Semantics.eval_bool, feval_boolA,
        ihS (sizeOf a) (by simp at hsize; omega) a env1 env2 bound (Nat.le_refl _) hp hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
      | Ok v => cases v <;> rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | StringLength a =>
      simp only [pureRefPredB] at hp
      rw [eval, fevalA]
      simp only [Inox.Semantics.eval_string, feval_stringA,
        ihS (sizeOf a) (by simp at hsize; omega) a env1 env2 bound (Nat.le_refl _) hp hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
      | Ok v => cases v <;> rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | IntToBV _ _ a =>
      simp only [pureRefPredB] at hp
      rw [eval, fevalA]
      simp only [Inox.Semantics.eval_int, feval_intA,
        ihS (sizeOf a) (by simp at hsize; omega) a env1 env2 bound (Nat.le_refl _) hp hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
      | Ok v => cases v <;> rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | UMinus a | BVNot a | IsConstructor a _ | ADTSelector a _ | TupleSelect a _
    | BVNarrowingCast a _ | BVWideningCast a _ | BVUnsignedToSigned a | BVSignedToUnsigned a
    | BVToInt a =>
      simp only [pureRefPredB] at hp
      rw [eval, fevalA,
        ihS (sizeOf a) (by simp at hsize; omega) a env1 env2 bound (Nat.le_refl _) hp hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) a <;> rfl
    | Implies a b =>
      simp only [pureRefPredB, Bool.and_eq_true] at hp
      simp only [Expr.Implies.sizeOf_spec] at hsize
      rw [eval, fevalA]
      simp only [Inox.Semantics.eval_bool, feval_boolA,
        ihS (sizeOf a) (by omega) a env1 env2 bound (Nat.le_refl _) hp.1 hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
      | Ok va =>
        cases va with
        | BoolV ca =>
          cases ca with
          | false => rfl
          | true =>
            rw [ihS (sizeOf b) (by omega) b env1 env2 bound (Nat.le_refl _) hp.2 hvars]
            cases fevalA A G O P fuel (.Env [] (env_vars env2)) b <;> rfl
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | StringConcat a b =>
      simp only [pureRefPredB, Bool.and_eq_true] at hp
      simp only [Expr.StringConcat.sizeOf_spec] at hsize
      rw [eval, fevalA]
      simp only [Inox.Semantics.eval_string, feval_stringA,
        ihS (sizeOf a) (by omega) a env1 env2 bound (Nat.le_refl _) hp.1 hvars,
        ihS (sizeOf b) (by omega) b env1 env2 bound (Nat.le_refl _) hp.2 hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
      | Ok va =>
        cases va with
        | StringV _ =>
          cases fevalA A G O P fuel (.Env [] (env_vars env2)) b with
          | Ok vb => cases vb <;> rfl
          | Stuck => rfl
          | OutOfFuel => rfl
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | Equals a b | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b
    | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b | BVAnd a b | BVOr a b
    | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
      simp only [pureRefPredB, Bool.and_eq_true] at hp
      rw [eval, fevalA,
        ihS (sizeOf a) (by simp at hsize; omega) a env1 env2 bound (Nat.le_refl _) hp.1 hvars]
      cases fevalA A G O P fuel (.Env [] (env_vars env2)) a with
      | Ok _ =>
        rw [ihS (sizeOf b) (by simp at hsize; omega) b env1 env2 bound (Nat.le_refl _) hp.2 hvars]
        cases fevalA A G O P fuel (.Env [] (env_vars env2)) b <;> rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | _ => simp [pureRefPredB] at hp

private theorem eval_eq_feval_pure_Aux {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {eqs : List Equation} {eqSyms : List Id}
    (hEq : ∀ f ∈ eqSyms, ∃ e ∈ eqs, (sigOf e).name = f ∧ EqBody G P D S e ∧
      pureRefPredB eqSyms ((sigOf e).params.map Prod.fst) (bodyOf e) = true) :
    ∀ (k s : Nat) (fuel : Int) (e : Expr) (env1 env2 : Env) (bound : List Id),
      fuel.toNat ≤ k → sizeOf e ≤ s →
      pureRefPredB eqSyms bound e = true →
      (∀ x ∈ bound, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x) →
      eval O P true fuel env1 e = fevalA A G O P fuel (.Env [] (env_vars env2)) e := by
  intro k
  induction k with
  | zero =>
    intro s fuel e env1 env2 bound hfuel hsize hp hvars
    have hf0 : fuel ≤ 0 := by omega
    exact eval_eq_feval_pure_step (fun f tenv vs _ => by
      rw [Inox.Semantics.call, fcallA]; simp [hf0]) s e env1 env2 bound hsize hp hvars
  | succ k ihK =>
    intro s fuel e env1 env2 bound hfuel hsize hp hvars
    exact eval_eq_feval_pure_step (eval_call_eq_fcall hEq
      (fun fuel' e' env1' env2' bound' hf' => ihK (sizeOf e') fuel' e' env1' env2' bound' hf' (Nat.le_refl _))
      fuel · · · hfuel) s e env1 env2 bound hsize hp hvars

theorem eval_eq_feval_pure {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {eqs : List Equation} {eqSyms : List Id}
    (hEq : ∀ f ∈ eqSyms, ∃ e ∈ eqs, (sigOf e).name = f ∧ EqBody G P D S e ∧
      pureRefPredB eqSyms ((sigOf e).params.map Prod.fst) (bodyOf e) = true)
    {fuel : Int} {e : Expr} {env1 env2 : Env} {bound : List Id}
    (hp : pureRefPredB eqSyms bound e = true)
    (hvars : ∀ x ∈ bound, lookup_var (env_vars env1) x = lookup_var (env_vars env2) x) :
    eval O P true fuel env1 e = fevalA A G O P fuel (.Env [] (env_vars env2)) e :=
  eval_eq_feval_pure_Aux hEq fuel.toNat (sizeOf e) fuel e env1 env2 bound
    (Nat.le_refl _) (Nat.le_refl _) hp hvars

private theorem hasTy_bool_of_infer {D : List Data} {S : List Sig} (hD : DataOk D) (hF : FoData D)
    {Γ : List (Id × Ty)} {e : Expr} (h : infer D S Γ e = some .bool) :
    HasTy D S Γ e .BooleanType :=
  infer_sound hD hF S Γ e .bool h

private theorem eval_pure_bool_value {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hF : FoData D) {eqs : List Equation} {eqSyms : List Id}
    (hEq : ∀ f ∈ eqSyms, ∃ e ∈ eqs, (sigOf e).name = f ∧ EqBody G P D S e ∧
      pureRefPredB eqSyms ((sigOf e).params.map Prod.fst) (bodyOf e) = true)
    {E : Env} {y : Id} {A : Ty} {v w : Value} {pred : Expr} {fuel : Int}
    (hvA : HasV D v A) (hpure : pureRefPredB eqSyms [y] pred = true)
    (hinf : infer D S [(y, A)] pred = some .bool)
    (hev : eval O P true fuel (env_bind E y v) pred = .Ok w)
    (hvh : value_holds O P w = true) :
    w = .BoolV true ∧ feval G O P fuel (.Env [] [Binding.Binding y v]) pred = .Ok (.BoolV true) := by
  have hfev : feval G O P fuel (.Env [] [Binding.Binding y v]) pred = .Ok w := by
    have htmp := eval_eq_feval_pure (A := asmC G O P) (O := O) hEq (fuel := fuel) (e := pred)
      (env1 := env_bind E y v) (env2 := .Env [] [Binding.Binding y v]) (bound := [y]) hpure
      (fun x hx => by
        simp only [List.mem_singleton] at hx
        subst hx
        cases E with
        | Env tys vars => simp [env_bind, env_vars, lookup_var])
    exact htmp.symm.trans hev
  have htyP : HasTy D S [(y, A)] pred .BooleanType := hasTy_bool_of_infer hS.data hF hinf
  have hEnv : EnvTy D [(y, A)] (.Env [] [Binding.Binding y v]) := by
    intro x T hx u hu
    rw [List.lookup_cons] at hx
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      subst hx
      simp only [env_vars, lookup_var, dite_true] at hu
      cases hu; exact hvA
    · simp [beq_false_of_ne hxy] at hx
  obtain ⟨hwB, _⟩ := Inox.Bridge.ev hO hty hS hP.data (call_ty' hO hty hS hP fuel) htyP _ w hEnv hfev
  obtain ⟨b, rfl⟩ := hasV_bool hwB
  cases b with
  | false => simp [value_holds] at hvh
  | true => exact ⟨rfl, hfev⟩

theorem refinement_eval_true {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hF : FoData D)
    {eqs : List Equation} {eqSyms : List Id}
    (hEq : ∀ f ∈ eqSyms, ∃ e ∈ eqs, (sigOf e).name = f ∧ EqBody G P D S e ∧
      pureRefPredB eqSyms ((sigOf e).params.map Prod.fst) (bodyOf e) = true)
    {M : SmtModel} (hwf : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {E : Env} {v : Value} {y : Id} {A : Ty} {pred : Expr} {u : SmtTerm}
    (huM : __smtx_model_eval M u = trV D v)
    (hvA : HasV D v A) (hDet : O.DetC QEquiv.SQ (.has_type P E v (.RefinementType y A pred)) true)
    (hpure : pureRefPredB eqSyms [y] pred = true) (hinf : infer D S [(y, A)] pred = some .bool)
    (hunr : Unreserved (nm y))
    (hdisj : ∀ s ∈ S, nm s.name ≠ nm y ∨ (s.toDef D).ty ≠ trT D A)
    (_huTy : __smtx_typeof u = trT D A) (hplain : plainHead u = true)
    (hnb : noBinder (tr D S [(y, A)] pred) = true) :
    __smtx_model_eval M (substSmt [(nm y, trT D A, u)] (tr D S [(y, A)] pred)) =
      SmtValue.Boolean true := by
  obtain ⟨fuel, w, hev, hvh⟩ := has_type_refinement hO hTW hDet
  obtain ⟨_, hfev⟩ := eval_pure_bool_value hO hty hS hP hF hEq hvA hpure hinf hev hvh
  have htyP : HasTy D S [(y, A)] pred .BooleanType := hasTy_bool_of_infer hS.data hF hinf
  have hEnv : EnvTy D [(y, A)] (.Env [] [Binding.Binding y v]) := by
    intro x T hx z hz
    rw [List.lookup_cons] at hx
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      subst hx
      simp only [env_vars, lookup_var, dite_true] at hz
      cases hz; exact hvA
    · simp [beq_false_of_ne hxy] at hx
  obtain ⟨_, hEvM⟩ := Inox.Bridge.ev hO hty hS hP.data (call_ty' hO hty hS hP fuel) htyP _ _ hEnv hfev
  have hσ : ∀ e ∈ [(nm y, trT D A, u)], Unreserved e.1 ∧ plainHead e.2.2 = true := by
    intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨hunr, hplain⟩
  rw [Inox.Fresh.eval_subst hσ M _ hnb]
  have hag := agrees_trV hS.data M.usortDom v A hvA
  have hval : bindingValues M [(nm y, trT D A, u)] = [(nm y, trT D A, trV D v)] := by
    simp [bindingValues, huM]
  rw [hval]
  let M' := setConsts M [(nm y, trT D A, trV D v)]
  have hwf' : model_wf M' := wf_setConsts hwf (by
    intro e he; simp only [List.mem_singleton] at he; subst he; exact hag)
  have hc' : CallsOk G O P D S fuel M' := by
    refine (hcalls fuel).of_same fun s hs ws => ?_
    simp only [__smtx_model_eval, M', applyAll_setConsts, lookup_setConsts]
    have hnone : bindingOf [(nm y, trT D A, trV D v)] (nm s.name) (s.toDef D).ty = none := by
      simp only [bindingOf, List.find?_cons, List.find?_nil]
      split
      · next hk =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        rcases hdisj s hs with hne | hne
        · exact absurd hk.1.symm hne
        · exact absurd hk.2.symm hne
      · rfl
    rw [hnone]
  have hV' : VarsOk D [(y, A)] (.Env [] [Binding.Binding y v]) M' := by
    intro x T hx z hz
    rw [List.lookup_cons] at hx
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      subst hx
      simp only [env_vars, lookup_var, dite_true] at hz
      cases hz
      simp only [__smtx_model_eval, M', lookup_setConsts, bindingOf, beq_self_eq_true, Bool.and_self,
        List.find?_cons]
    · simp [beq_false_of_ne hxy] at hx
  exact hEvM M' hwf' hc' hV'

private theorem substSafeExpr_of_pureRefPredB {eqSyms bound : List Id} {x0 : Id} :
    ∀ {e : Expr}, pureRefPredB eqSyms bound e = true → noLetExpr e = true →
      substSafeExpr x0 e = true := by
  have haux : ∀ (sz : Nat) (e : Expr), sizeOf e ≤ sz →
      pureRefPredB eqSyms bound e = true → noLetExpr e = true →
      substSafeExpr x0 e = true := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | ind sz ih =>
      intro e hsz hp hnl
      cases e with
      | BooleanLiteral _ | IntegerLiteral _ | StringLiteral _ | CharLiteral _
      | BVLiteral _ _ _ | FractionLiteral _ _ | UnitLiteral | Variable _ =>
        simp [substSafeExpr]
      | Let _ _ _ => simp [noLetExpr] at hnl
      | IfExpr c t el =>
        simp only [pureRefPredB, noLetExpr, Bool.and_eq_true] at hp hnl
        simp only [Expr.IfExpr.sizeOf_spec] at hsz
        simp [substSafeExpr, ih (sizeOf c) (by omega) c (Nat.le_refl _) hp.1.1 hnl.1.1,
          ih (sizeOf t) (by omega) t (Nat.le_refl _) hp.1.2 hnl.1.2,
          ih (sizeOf el) (by omega) el (Nat.le_refl _) hp.2 hnl.2]
      | SubString c t el =>
        simp only [pureRefPredB, noLetExpr, Bool.and_eq_true] at hp hnl
        simp only [Expr.SubString.sizeOf_spec] at hsz
        simp [substSafeExpr, ih (sizeOf c) (by omega) c (Nat.le_refl _) hp.1.1 hnl.1.1,
          ih (sizeOf t) (by omega) t (Nat.le_refl _) hp.1.2 hnl.1.2,
          ih (sizeOf el) (by omega) el (Nat.le_refl _) hp.2 hnl.2]
      | Not a | UMinus a | BVNot a | StringLength a | IsConstructor a _ | ADTSelector a _
      | TupleSelect a _ | BVNarrowingCast a _ | BVWideningCast a _ | BVUnsignedToSigned a
      | BVSignedToUnsigned a | BVToInt a | IntToBV _ _ a =>
        simp only [pureRefPredB, noLetExpr] at hp hnl
        simp [substSafeExpr, ih (sizeOf a) (by simp at hsz; omega) a (Nat.le_refl _) hp hnl]
      | Equals a b | Implies a b | Plus a b | Minus a b | Times a b | Division a b
      | Remainder a b | Modulo a b | LessThan a b | GreaterThan a b | LessEquals a b
      | GreaterEquals a b | StringConcat a b | BVAnd a b | BVOr a b | BVXor a b
      | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
        simp only [pureRefPredB, noLetExpr, Bool.and_eq_true] at hp hnl
        simp [substSafeExpr,
          ih (sizeOf a) (by simp at hsz; omega) a (Nat.le_refl _) hp.1 hnl.1,
          ih (sizeOf b) (by simp at hsz; omega) b (Nat.le_refl _) hp.2 hnl.2]
      | And es | Or es | Tuple es =>
        simp only [pureRefPredB, noLetExpr, List.all_eq_true] at hp hnl
        simp only [substSafeExpr, List.all_eq_true]
        intro a ha
        have hlt := List.sizeOf_lt_of_mem ha
        exact ih (sizeOf a) (by simp at hsz; omega) a (Nat.le_refl _) (hp a ha) (hnl a ha)
      | FunctionInvocation _ _ es =>
        simp only [pureRefPredB, noLetExpr, Bool.and_eq_true, List.all_eq_true] at hp hnl
        simp only [substSafeExpr, List.all_eq_true]
        intro a ha
        have hlt := List.sizeOf_lt_of_mem ha
        exact ih (sizeOf a) (by simp at hsz; omega) a (Nat.le_refl _) (hp.2 a ha) (hnl a ha)
      | _ => simp [pureRefPredB] at hp
  intro e hp hnl
  exact haux (sizeOf e) e (Nat.le_refl _) hp hnl

private theorem env_bind_eq_vars {env1 env2 : Env} {y : Id} {v : Value}
    (htys : env_types env1 = env_types env2)
    (hvars : ∀ w, lookup_var (env_vars env1) w = lookup_var (env_vars env2) w) :
    env_types (env_bind env1 y v) = env_types (env_bind env2 y v) ∧
      ∀ w, lookup_var (env_vars (env_bind env1 y v)) w =
        lookup_var (env_vars (env_bind env2 y v)) w := by
  cases env1 with
  | Env t1 vs1 =>
    cases env2 with
    | Env t2 vs2 =>
      dsimp only [env_types] at htys
      subst htys
      refine ⟨rfl, fun w => ?_⟩
      simp only [env_bind, env_vars, lookup_var]
      by_cases hwy : w = y
      · simp [hwy]
      · have hw := hvars w
        simpa [hwy, env_vars] using hw

private theorem fevalA_env_equiv {A : Asm} {G : Graph} {O : Oracle} {P : Program} {x0 : Id} :
    ∀ (sz : Nat) (e : Expr) (fuel : Int) (env1 env2 : Env),
      sizeOf e ≤ sz → substSafeExpr x0 e = true →
      env_types env1 = env_types env2 →
      (∀ w, lookup_var (env_vars env1) w = lookup_var (env_vars env2) w) →
      fevalA A G O P fuel env1 e = fevalA A G O P fuel env2 e := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro e fuel env1 env2 hsz hsafe htys hvars
    have hlist : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < sz) →
        (∀ a ∈ es, substSafeExpr x0 a = true) →
        feval_listA A G O P fuel env1 es = feval_listA A G O P fuel env2 es := by
      intro es hs ha
      induction es with
      | nil => simp [feval_listA]
      | cons a es ihE =>
        simp only [feval_listA]
        rw [ih (sizeOf a) (hs a (.head _)) a fuel env1 env2 (Nat.le_refl _) (ha a (.head _))
          htys hvars, ihE (fun b hb => hs b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))]
    have hand : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < sz) →
        (∀ a ∈ es, substSafeExpr x0 a = true) →
        feval_andA A G O P fuel env1 es = feval_andA A G O P fuel env2 es := by
      intro es hs ha
      induction es with
      | nil => simp [feval_andA]
      | cons a es ihE =>
        simp only [feval_andA, feval_boolA]
        rw [ih (sizeOf a) (hs a (.head _)) a fuel env1 env2 (Nat.le_refl _) (ha a (.head _))
          htys hvars]
        cases fevalA A G O P fuel env2 a with
        | Ok v =>
          cases v with
          | BoolV b =>
            cases b with
            | false => rfl
            | true => exact ihE (fun b hb => hs b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))
          | _ => rfl
        | Stuck => rfl
        | OutOfFuel => rfl
    have hor : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < sz) →
        (∀ a ∈ es, substSafeExpr x0 a = true) →
        feval_orA A G O P fuel env1 es = feval_orA A G O P fuel env2 es := by
      intro es hs ha
      induction es with
      | nil => simp [feval_orA]
      | cons a es ihE =>
        simp only [feval_orA, feval_boolA]
        rw [ih (sizeOf a) (hs a (.head _)) a fuel env1 env2 (Nat.le_refl _) (ha a (.head _))
          htys hvars]
        cases fevalA A G O P fuel env2 a with
        | Ok v =>
          cases v with
          | BoolV b =>
            cases b with
            | true => rfl
            | false => exact ihE (fun b hb => hs b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))
          | _ => rfl
        | Stuck => rfl
        | OutOfFuel => rfl
    cases e with
    | Variable w => simp only [fevalA, env_vars]; exact hvars w
    | BooleanLiteral _ | IntegerLiteral _ | StringLiteral _ | CharLiteral _
    | BVLiteral _ _ _ | FractionLiteral _ _ | FPLiteral _ _ _ | UnitLiteral
    | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
    | RoundTowardNegative | RoundTowardZero | Error =>
      simp [fevalA]
    | Let y v b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.Let.sizeOf_spec] at hsz
      rw [fevalA, fevalA,
        ih (sizeOf v) (by omega) v fuel env1 env2 (Nat.le_refl _) hsafe.1.2 htys hvars]
      cases fevalA A G O P fuel env2 v with
      | Ok val =>
        have hbd := env_bind_eq_vars (y := y) (v := val) htys hvars
        exact ih (sizeOf b) (by omega) b fuel _ _ (Nat.le_refl _) hsafe.2 hbd.1 hbd.2
      | Stuck => rfl
      | OutOfFuel => rfl
    | IfExpr c t el =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.IfExpr.sizeOf_spec] at hsz
      rw [fevalA, fevalA]
      simp only [feval_boolA,
        ih (sizeOf c) (by omega) c fuel env1 env2 (Nat.le_refl _) hsafe.1.1 htys hvars]
      cases fevalA A G O P fuel env2 c with
      | Ok v =>
        cases v with
        | BoolV b =>
          cases b with
          | true => exact ih (sizeOf t) (by omega) t fuel env1 env2 (Nat.le_refl _) hsafe.1.2 htys hvars
          | false => exact ih (sizeOf el) (by omega) el fuel env1 env2 (Nat.le_refl _) hsafe.2 htys hvars
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | SubString a b c =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.SubString.sizeOf_spec] at hsz
      rw [fevalA, fevalA]
      simp only [feval_stringA, feval_intA,
        ih (sizeOf a) (by omega) a fuel env1 env2 (Nat.le_refl _) hsafe.1.1 htys hvars,
        ih (sizeOf b) (by omega) b fuel env1 env2 (Nat.le_refl _) hsafe.1.2 htys hvars,
        ih (sizeOf c) (by omega) c fuel env1 env2 (Nat.le_refl _) hsafe.2 htys hvars]
    | And es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.And.sizeOf_spec] at hsz
      rw [fevalA, fevalA]
      exact hand es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe
    | Or es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.Or.sizeOf_spec] at hsz
      rw [fevalA, fevalA]
      exact hor es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe
    | Tuple es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.Tuple.sizeOf_spec] at hsz
      rw [fevalA, fevalA, hlist es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe]
    | ADT c tps es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.ADT.sizeOf_spec] at hsz
      rw [fevalA, fevalA, hlist es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe]
      cases feval_listA A G O P fuel env2 es with
      | Ok _ => unfold fconstructA; rw [htys]
      | Stuck => rfl
      | OutOfFuel => rfl
    | FunctionInvocation f tps es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.FunctionInvocation.sizeOf_spec] at hsz
      rw [fevalA, fevalA, hlist es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe,
        htys]
    | Not a =>
      simp only [substSafeExpr] at hsafe
      rw [fevalA, fevalA]
      simp only [feval_boolA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env1 env2 (Nat.le_refl _) hsafe htys hvars]
    | StringLength a =>
      simp only [substSafeExpr] at hsafe
      rw [fevalA, fevalA]
      simp only [feval_stringA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env1 env2 (Nat.le_refl _) hsafe htys hvars]
    | IntToBV _ _ a =>
      simp only [substSafeExpr] at hsafe
      rw [fevalA, fevalA]
      simp only [feval_intA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env1 env2 (Nat.le_refl _) hsafe htys hvars]
    | UMinus a | BVNot a | IsConstructor a _ | ADTSelector a _ | TupleSelect a _
    | BVNarrowingCast a _ | BVWideningCast a _ | BVUnsignedToSigned a | BVSignedToUnsigned a
    | BVToInt a =>
      simp only [substSafeExpr] at hsafe
      rw [fevalA, fevalA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env1 env2 (Nat.le_refl _) hsafe htys hvars]
    | Assume a b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.Assume.sizeOf_spec] at hsz
      rw [fevalA, fevalA]
      simp only [feval_boolA,
        ih (sizeOf a) (by omega) a fuel env1 env2 (Nat.le_refl _) hsafe.1 htys hvars]
      cases fevalA A G O P fuel env2 a with
      | Ok v =>
        cases v with
        | BoolV ca =>
          cases ca with
          | false => rfl
          | true => exact ih (sizeOf b) (by omega) b fuel env1 env2 (Nat.le_refl _) hsafe.2 htys hvars
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | Implies a b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.Implies.sizeOf_spec] at hsz
      rw [fevalA, fevalA]
      simp only [feval_boolA,
        ih (sizeOf a) (by omega) a fuel env1 env2 (Nat.le_refl _) hsafe.1 htys hvars]
      cases fevalA A G O P fuel env2 a with
      | Ok v =>
        cases v with
        | BoolV ca =>
          cases ca with
          | false => rfl
          | true =>
            simp only [ih (sizeOf b) (by omega) b fuel env1 env2 (Nat.le_refl _) hsafe.2 htys hvars]
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | StringConcat a b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.StringConcat.sizeOf_spec] at hsz
      rw [fevalA, fevalA]
      simp only [feval_stringA,
        ih (sizeOf a) (by omega) a fuel env1 env2 (Nat.le_refl _) hsafe.1 htys hvars,
        ih (sizeOf b) (by omega) b fuel env1 env2 (Nat.le_refl _) hsafe.2 htys hvars]
    | Equals a b | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b
    | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b | BVAnd a b | BVOr a b
    | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      rw [fevalA, fevalA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env1 env2 (Nat.le_refl _) hsafe.1 htys hvars]
      cases fevalA A G O P fuel env2 a with
      | Ok _ =>
        rw [ih (sizeOf b) (by simp at hsz; omega) b fuel env1 env2 (Nat.le_refl _) hsafe.2 htys hvars]
      | Stuck => rfl
      | OutOfFuel => rfl
    | _ => simp [substSafeExpr] at hsafe

private theorem feval_substExpr_safe {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {x0 z : Id} {s : Expr} {v vs : Value}
    (hs : ∀ (fuel' : Int) (env' : Env),
      lookup_var (env_vars env') x0 = .Ok v → fevalA A G O P fuel' env' s = .Ok vs) :
    ∀ (sz : Nat) (e : Expr) (fuel : Int) (env : Env),
      sizeOf e ≤ sz → substSafeExpr x0 e = true →
      lookup_var (env_vars env) x0 = .Ok v →
      fevalA A G O P fuel env (substExpr z s e) = fevalA A G O P fuel (env_bind env z vs) e := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro e fuel env hsz hsafe hvx
    have hlist : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < sz) →
        (∀ a ∈ es, substSafeExpr x0 a = true) →
        feval_listA A G O P fuel env (es.map (substExpr z s)) =
          feval_listA A G O P fuel (env_bind env z vs) es := by
      intro es hsE ha
      induction es with
      | nil => simp [feval_listA]
      | cons a es ihE =>
        simp only [List.map_cons, feval_listA]
        rw [ih (sizeOf a) (hsE a (.head _)) a fuel env (Nat.le_refl _) (ha a (.head _)) hvx,
          ihE (fun b hb => hsE b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))]
    have hand : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < sz) →
        (∀ a ∈ es, substSafeExpr x0 a = true) →
        feval_andA A G O P fuel env (es.map (substExpr z s)) =
          feval_andA A G O P fuel (env_bind env z vs) es := by
      intro es hsE ha
      induction es with
      | nil => simp [feval_andA]
      | cons a es ihE =>
        simp only [List.map_cons, feval_andA, feval_boolA]
        rw [ih (sizeOf a) (hsE a (.head _)) a fuel env (Nat.le_refl _) (ha a (.head _)) hvx]
        cases fevalA A G O P fuel (env_bind env z vs) a with
        | Ok v =>
          cases v with
          | BoolV b =>
            cases b with
            | false => rfl
            | true => exact ihE (fun b hb => hsE b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))
          | _ => rfl
        | Stuck => rfl
        | OutOfFuel => rfl
    have hor : ∀ (es : List Expr), (∀ a ∈ es, sizeOf a < sz) →
        (∀ a ∈ es, substSafeExpr x0 a = true) →
        feval_orA A G O P fuel env (es.map (substExpr z s)) =
          feval_orA A G O P fuel (env_bind env z vs) es := by
      intro es hsE ha
      induction es with
      | nil => simp [feval_orA]
      | cons a es ihE =>
        simp only [List.map_cons, feval_orA, feval_boolA]
        rw [ih (sizeOf a) (hsE a (.head _)) a fuel env (Nat.le_refl _) (ha a (.head _)) hvx]
        cases fevalA A G O P fuel (env_bind env z vs) a with
        | Ok v =>
          cases v with
          | BoolV b =>
            cases b with
            | true => rfl
            | false => exact ihE (fun b hb => hsE b (.tail _ hb)) (fun b hb => ha b (.tail _ hb))
          | _ => rfl
        | Stuck => rfl
        | OutOfFuel => rfl
    cases e with
    | Variable w =>
      simp only [substExpr]
      by_cases hwz : w = z
      · subst hwz
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hs fuel env hvx]
        cases env with
        | Env tys vars => simp [fevalA, env_bind, env_vars, lookup_var]
      · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ↓reduceIte]
        cases env with
        | Env tys vars => simp [fevalA, env_bind, env_vars, lookup_var, hwz]
    | BooleanLiteral _ | IntegerLiteral _ | StringLiteral _ | CharLiteral _
    | BVLiteral _ _ _ | FractionLiteral _ _ | FPLiteral _ _ _ | UnitLiteral
    | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
    | RoundTowardNegative | RoundTowardZero | Error =>
      simp [substExpr, fevalA]
    | Let w val body =>
      simp only [substSafeExpr, Bool.and_eq_true, bne_iff_ne, ne_eq] at hsafe
      simp only [Expr.Let.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA,
        ih (sizeOf val) (by omega) val fuel env (Nat.le_refl _) hsafe.1.2 hvx]
      cases fevalA A G O P fuel (env_bind env z vs) val with
      | Ok vw =>
        by_cases hwz : w = z
        · subst hwz
          simp only [beq_self_eq_true, ↓reduceIte]
          refine fevalA_env_equiv (x0 := x0) (sizeOf body) body fuel _ _ (Nat.le_refl _) hsafe.2 ?_ ?_
          · cases env; rfl
          · intro u
            cases env with
            | Env tys vars =>
              simp only [env_bind, env_vars, lookup_var]
              by_cases hu : u = w <;> simp [hu]
        · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ↓reduceIte]
          have hvx' : lookup_var (env_vars (env_bind env w vw)) x0 = .Ok v := by
            cases env with
            | Env tys vars =>
              simp only [env_bind, env_vars, lookup_var, Ne.symm hsafe.1.1, ↓reduceDIte] at hvx ⊢
              exact hvx
          rw [ih (sizeOf body) (by omega) body fuel (env_bind env w vw) (Nat.le_refl _) hsafe.2 hvx']
          refine fevalA_env_equiv (x0 := x0) (sizeOf body) body fuel _ _ (Nat.le_refl _) hsafe.2 ?_ ?_
          · cases env; rfl
          · intro u
            cases env with
            | Env tys vars =>
              simp only [env_bind, env_vars, lookup_var]
              by_cases huw : u = w
              · subst huw; simp [hwz]
              · by_cases huz : u = z
                · subst huz; simp [huw]
                · simp [huw, huz]
      | Stuck => rfl
      | OutOfFuel => rfl
    | IfExpr c t el =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.IfExpr.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA]
      simp only [feval_boolA,
        ih (sizeOf c) (by omega) c fuel env (Nat.le_refl _) hsafe.1.1 hvx]
      cases fevalA A G O P fuel (env_bind env z vs) c with
      | Ok v =>
        cases v with
        | BoolV b =>
          cases b with
          | true => exact ih (sizeOf t) (by omega) t fuel env (Nat.le_refl _) hsafe.1.2 hvx
          | false => exact ih (sizeOf el) (by omega) el fuel env (Nat.le_refl _) hsafe.2 hvx
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | SubString a b c =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.SubString.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA]
      simp only [feval_stringA, feval_intA,
        ih (sizeOf a) (by omega) a fuel env (Nat.le_refl _) hsafe.1.1 hvx,
        ih (sizeOf b) (by omega) b fuel env (Nat.le_refl _) hsafe.1.2 hvx,
        ih (sizeOf c) (by omega) c fuel env (Nat.le_refl _) hsafe.2 hvx]
    | And es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.And.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA]
      exact hand es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe
    | Or es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.Or.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA]
      exact hor es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe
    | Tuple es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.Tuple.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA,
        hlist es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe]
    | ADT c tps es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.ADT.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA,
        hlist es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe]
      cases feval_listA A G O P fuel (env_bind env z vs) es with
      | Ok _ =>
        cases env
        unfold fconstructA
        rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | FunctionInvocation f tps es =>
      simp only [substSafeExpr, List.all_eq_true] at hsafe
      simp only [Expr.FunctionInvocation.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA,
        hlist es (fun a ha => by have := List.sizeOf_lt_of_mem ha; omega) hsafe]
      have htyEq : env_types env = env_types (env_bind env z vs) := by cases env; rfl
      rw [htyEq]
    | Not a =>
      simp only [substSafeExpr] at hsafe
      rw [substExpr, fevalA, fevalA]
      simp only [feval_boolA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env (Nat.le_refl _) hsafe hvx]
    | StringLength a =>
      simp only [substSafeExpr] at hsafe
      rw [substExpr, fevalA, fevalA]
      simp only [feval_stringA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env (Nat.le_refl _) hsafe hvx]
    | IntToBV _ _ a =>
      simp only [substSafeExpr] at hsafe
      rw [substExpr, fevalA, fevalA]
      simp only [feval_intA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env (Nat.le_refl _) hsafe hvx]
    | UMinus a | BVNot a | IsConstructor a _ | ADTSelector a _ | TupleSelect a _
    | BVNarrowingCast a _ | BVWideningCast a _ | BVUnsignedToSigned a | BVSignedToUnsigned a
    | BVToInt a =>
      simp only [substSafeExpr] at hsafe
      rw [substExpr, fevalA, fevalA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env (Nat.le_refl _) hsafe hvx]
    | Assume a b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.Assume.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA]
      simp only [feval_boolA, ih (sizeOf a) (by omega) a fuel env (Nat.le_refl _) hsafe.1 hvx]
      cases fevalA A G O P fuel (env_bind env z vs) a with
      | Ok v =>
        cases v with
        | BoolV ca =>
          cases ca with
          | false => rfl
          | true => exact ih (sizeOf b) (by omega) b fuel env (Nat.le_refl _) hsafe.2 hvx
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | Implies a b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.Implies.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA]
      simp only [feval_boolA, ih (sizeOf a) (by omega) a fuel env (Nat.le_refl _) hsafe.1 hvx]
      cases fevalA A G O P fuel (env_bind env z vs) a with
      | Ok v =>
        cases v with
        | BoolV ca =>
          cases ca with
          | false => rfl
          | true => simp only [ih (sizeOf b) (by omega) b fuel env (Nat.le_refl _) hsafe.2 hvx]
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    | StringConcat a b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      simp only [Expr.StringConcat.sizeOf_spec] at hsz
      rw [substExpr, fevalA, fevalA]
      simp only [feval_stringA,
        ih (sizeOf a) (by omega) a fuel env (Nat.le_refl _) hsafe.1 hvx,
        ih (sizeOf b) (by omega) b fuel env (Nat.le_refl _) hsafe.2 hvx]
    | Equals a b | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b
    | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b | BVAnd a b | BVOr a b
    | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
      simp only [substSafeExpr, Bool.and_eq_true] at hsafe
      rw [substExpr, fevalA, fevalA,
        ih (sizeOf a) (by simp at hsz; omega) a fuel env (Nat.le_refl _) hsafe.1 hvx]
      cases fevalA A G O P fuel (env_bind env z vs) a with
      | Ok _ =>
        rw [ih (sizeOf b) (by simp at hsz; omega) b fuel env (Nat.le_refl _) hsafe.2 hvx]
      | Stuck => rfl
      | OutOfFuel => rfl
    | _ => simp [substSafeExpr] at hsafe

private theorem select_field_refineParams (Rf : List Refinement) :
    ∀ (c : Id) (fs : List (Id × Ty)) (vs : List Value) (f : Id),
      select_field (refineParams Rf c fs) vs f =
        select_field (fs.map fun p => Param.Param p.1 p.2) vs f
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | c, (x, T) :: fs, v :: vs, f => by
    simp only [refineParams, List.map_cons, select_field]
    split <;> [rfl; exact select_field_refineParams Rf c fs vs f]

private theorem feval_andA_all_true {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {fuel : Int} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, fevalA A G O P fuel env e = .Ok (.BoolV true)) →
    feval_andA A G O P fuel env es = .Ok (.BoolV true)
  | [], _ => by simp [feval_andA]
  | e :: es, h => by
    simp only [feval_andA, feval_boolA, h e (.head _), ↓reduceDIte]
    exact feval_andA_all_true fun x hx => h x (.tail _ hx)

private theorem nodup_map_fst_of_sels {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D)
    {c : Id} {fs : List (Id × Ty)} (hmem : (c, fs) ∈ d.ctors) :
    (fs.map Prod.fst).Nodup := by
  have hnd := sels_nodup hD hd
  exact ((List.nodup_flatMap.mp hnd).1 (c, fs) hmem)

private theorem adtInv_sound_aux {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqsP extra fe) {eqs : List Equation}
    (hEB : ∀ e ∈ eqs, EqBody G P D S e)
    {invId a x0 : Id} {d : Data} {eInv : Equation}
    (hDc : dataCheck D = true) (hda : findData D a = some d)
    (heInv : eInv ∈ eqs) (heName : (sigOf eInv).name = invId)
    (heParams : (sigOf eInv).params = [(x0, .ADTType a [])])
    (hEq : ∀ f ∈ pureEqSyms eqs, ∃ e ∈ eqs, (sigOf e).name = f ∧ EqBody G P D S e ∧
      pureRefPredB (pureEqSyms eqs) ((sigOf e).params.map Prod.fst) (bodyOf e) = true)
    (hCtors : ∀ c fs, (c, fs) ∈ d.ctors →
      symInvOkB D S Rf (pureEqSyms eqs) invId a x0 c fs 32 (bodyOf eInv) = true) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz →
      HasV D v (.ADTType a []) →
      (∃ E, O.DetC QEquiv.SQ (.has_type P E v (.ADTType a [])) true) →
      ∃ n : Nat, ∀ fuel : Int, (n : Int) ≤ fuel →
        fcallA (asmC G O P) G O P fuel invId [] [] [v] = .Ok (.BoolV true) := by
  have hD : DataOk D := dataOk_of_check hDc
  have hF : FoData D := foData_of_check hDc
  obtain ⟨hdD, rfl⟩ := findData_spec hda
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ihSz =>
    intro v hsz hvA ⟨E, hDet⟩
    obtain ⟨c, vs, d', i, fs, rfl, hc', hd'n, hvs⟩ := hasV_data hvA
    obtain ⟨hd'D, hct⟩ := findCtor_spec hc'
    have hdeq : d' = d := data_eq_of_name hD.nodup hd'D hdD hd'n
    subst hdeq
    have hmemC : (c, fs) ∈ d'.ctors := List.mem_of_getElem? hct
    have hndFs : (fs.map Prod.fst).Nodup := nodup_map_fst_of_sels hD hdD hmemC
    have hsym := hCtors c fs hmemC
    have hSelFn : ∀ {f : Id} {A : Ty} {j : Nat}, fs[j]? = some (f, A) →
        ∃ vf, vs[j]? = some vf ∧ HasV D vf A ∧
          (∃ E', O.DetC QEquiv.SQ (.has_type P E' vf (refineTy Rf c f A)) true) ∧
          ∀ (fuel' : Int) (env' : Env), lookup_var (env_vars env') x0 = .Ok (.ADTV c [] vs) →
            fevalA (asmC G O P) G O P fuel' env' (.ADTSelector (.Variable x0) f) = .Ok vf := by
      intro f A j hfj
      have hlen : vs.length = fs.length := by simpa using hvs.length_eq
      have hjLt : j < fs.length := (List.getElem?_eq_some_iff.mp hfj).1
      obtain ⟨vf, hvf⟩ : ∃ vf, vs[j]? = some vf :=
        ⟨vs[j], List.getElem?_eq_getElem (by omega)⟩
      have hvfA : HasV D vf A := forall₂_getElem? hvs hvf (by simp [hfj])
      have hDetAdt : O.DetC QEquiv.SQ
          (.has_type (programWithR D Rf eqsP extra fe) E (.ADTV c [] vs) (.ADTType d'.name [])) true := by
        simpa [hpw] using hDet
      obtain ⟨E1, hps⟩ := has_type_fields hO hTW hc' hDetAdt
      obtain ⟨E2, hft⟩ := Inox.Bridge.params_field hO hTW hps hvf hfj
      refine ⟨vf, hvf, hvfA, ⟨E2, by simpa [hpw] using hft⟩, fun fuel' env' hlu => ?_⟩
      cases env' with
      | Env tys' vars' =>
        simp only [fevalA, env_vars] at hlu ⊢
        rw [hlu, hpw]
        simp only [programWithR, lookup_ctor_ofR Rf hc', select_field_refineParams]
        exact select_field_get fs vs j f A vf hndFs hlen.symm hfj hvf
    have hSymLemma : ∀ (k : Nat) (expr : Expr),
        symInvOkB D S Rf (pureEqSyms eqs) invId d'.name x0 c fs k expr = true →
        ∃ n : Nat, ∀ (fuel : Int) (env : Env),
          env_types env = [] →
          lookup_var (env_vars env) x0 = .Ok (.ADTV c [] vs) →
          (n : Int) ≤ fuel →
          fevalA (asmC G O P) G O P fuel env expr = .Ok (.BoolV true) := by
      have hLeaf : ∀ (expr : Expr),
          symInvLeafOkB D S Rf (pureEqSyms eqs) invId d'.name x0 c fs expr = true →
          ∃ n : Nat, ∀ (fuel : Int) (env : Env),
            env_types env = [] →
            lookup_var (env_vars env) x0 = .Ok (.ADTV c [] vs) →
            (n : Int) ≤ fuel →
            fevalA (asmC G O P) G O P fuel env expr = .Ok (.BoolV true) := by
        have hRefLeaf : ∀ (expr : Expr),
            (fs.any fun (f, A) =>
              match Rf.find? (fun rf => rf.1 == c && rf.2.1 == f) with
              | some (_, _, y, pred) =>
                pureRefPredB (pureEqSyms eqs) [y] pred &&
                decide (infer D S [(y, A)] pred = some .bool) &&
                noLetExpr pred &&
                exprBeq expr (substExpr y (.ADTSelector (.Variable x0) f) pred)
              | none => false) = true →
            ∃ n : Nat, ∀ (fuel : Int) (env : Env),
              env_types env = [] →
              lookup_var (env_vars env) x0 = .Ok (.ADTV c [] vs) →
              (n : Int) ≤ fuel →
              fevalA (asmC G O P) G O P fuel env expr = .Ok (.BoolV true) := by
          intro expr hrf
          simp only [List.any_eq_true] at hrf
          obtain ⟨⟨f, A⟩, hmemF, hrf⟩ := hrf
          split at hrf
          · next c' f' y pred hfind =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrf
            obtain ⟨⟨⟨hpure, hinf⟩, hnol⟩, heqB⟩ := hrf
            have heq := exprBeq_eq _ _ heqB
            obtain ⟨j, hfj⟩ := List.mem_iff_getElem?.mp hmemF
            obtain ⟨vf, _, hvfA, ⟨E', hDetR⟩, hSel⟩ := hSelFn hfj
            have hcf := List.find?_some hfind
            simp only [Bool.and_eq_true, beq_iff_eq] at hcf
            have hrt : refineTy Rf c f A = .RefinementType y A pred := by
              simp only [refineTy, hcf.1, hcf.2, hfind]
            rw [hrt] at hDetR
            obtain ⟨fuel_ref, w, hev, hvh⟩ := has_type_refinement hO hTW hDetR
            obtain ⟨rfl, _⟩ := eval_pure_bool_value hO hty hS hP hF hEq hvfA hpure hinf hev hvh
            refine ⟨fuel_ref.toNat, fun fuel env htys hlu hle => ?_⟩
            rw [heq, feval_substExpr_safe (A := asmC G O P) (x0 := x0) (z := y)
              (v := .ADTV c [] vs) (vs := vf) hSel (sizeOf pred) pred fuel env (Nat.le_refl _)
              (substSafeExpr_of_pureRefPredB hpure hnol) hlu]
            have hEqEv : eval O P true fuel_ref (env_bind E' y vf) pred =
                fevalA (asmC G O P) G O P fuel_ref (env_bind env y vf) pred := by
              have htmp := eval_eq_feval_pure (A := asmC G O P) (O := O) hEq
                (fuel := fuel_ref) (e := pred) (env1 := env_bind E' y vf) (env2 := env_bind env y vf)
                (bound := [y]) hpure (fun z hz => by
                  simp only [List.mem_singleton] at hz; subst hz
                  cases E'; cases env; simp [env_bind, env_vars, lookup_var])
              have htyB : .Env [] (env_vars (env_bind env y vf)) = env_bind env y vf := by
                cases env with
                | Env tys vars =>
                  dsimp only [env_types] at htys
                  subst htys; rfl
              rwa [htyB] at htmp
            have hRefOk :
                fevalA (asmC G O P) G O P fuel_ref (env_bind env y vf) pred = .Ok (.BoolV true) := by
              rw [← hEqEv, hev]
            exact (Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (O := O) (P := P) hO
              (by omega) pred (env_bind env y vf)).ok hRefOk
          · cases hrf
        intro expr hl
        simp only [symInvLeafOkB, Bool.or_eq_true] at hl
        rcases hl with hlMatch | hlRef
        · cases expr with
          | BooleanLiteral b =>
            cases b with
            | true => exact ⟨0, fun _ _ _ _ _ => by simp [fevalA]⟩
            | false => simp at hlMatch
          | Not a =>
            cases a with
            | IsConstructor a1 c' =>
              cases a1 with
              | Variable x =>
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hlMatch
                rcases hlMatch with ⟨hxEq, hne⟩
                subst hxEq
                refine ⟨0, fun fuel env _ hlu _ => ?_⟩
                cases env with
                | Env tys vars =>
                  simp only [fevalA, feval_boolA, env_vars] at hlu ⊢
                  rw [hlu]
                  simp [decide_eq_false (Ne.symm hne)]
              | _ => simp at hlMatch
            | _ => simp at hlMatch
          | FunctionInvocation g tps args =>
            cases args with
            | cons a1 rest =>
              cases rest with
              | nil =>
                cases a1 with
                | ADTSelector a2 f =>
                  cases a2 with
                  | Variable x =>
                    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.any_eq_true] at hlMatch
                    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨f0, A0⟩, hmemF, hfeq, hT⟩ := hlMatch
                    have hfeq' : f0 = f := hfeq
                    subst hfeq'
                    have hA0 : A0 = .ADTType d'.name [] := by
                      cases A0 with
                      | ADTType a' ts =>
                        cases ts with
                        | nil => simp only [beq_iff_eq] at hT; subst hT; rfl
                        | cons _ _ => simp at hT
                      | _ => simp at hT
                    subst hA0
                    obtain ⟨j, hfj⟩ := List.mem_iff_getElem?.mp hmemF
                    obtain ⟨vf, hvf, hvfA, ⟨E', hDetF⟩, hSel⟩ := hSelFn hfj
                    have hDetF' : ∃ E'', O.DetC QEquiv.SQ (.has_type P E'' vf (.ADTType d'.name [])) true :=
                      ⟨E', has_type_unrefine hO hTW hDetF⟩
                    have hvfMem : vf ∈ vs := List.mem_of_getElem? hvf
                    have hltSz : sizeOf vf < sizeOf (Value.ADTV c [] vs) := by
                      have hl := List.sizeOf_lt_of_mem hvfMem
                      simp only [Value.ADTV.sizeOf_spec]; omega
                    have hvSz : sizeOf (Value.ADTV c [] vs) ≤ sz := hsz
                    obtain ⟨nRec, hnRec⟩ := ihSz (sizeOf vf) (by omega) vf (Nat.le_refl _) hvfA hDetF'
                    refine ⟨nRec, fun fuel env htys hlu hle => ?_⟩
                    rw [fevalA]
                    simp only [feval_listA, hSel fuel env hlu, htys]
                    exact hnRec fuel hle
                  | _ => simp at hlMatch
                | _ => simp at hlMatch
              | _ => simp at hlMatch
            | _ => simp at hlMatch
          | _ => simp at hlMatch
        · exact hRefLeaf expr hlRef
      intro k
      induction k with
      | zero =>
        intro expr hs
        exact hLeaf expr (by simpa [symInvOkB] using hs)
      | succ k ihK =>
        intro expr hs
        simp only [symInvOkB, Bool.or_eq_true] at hs
        rcases hs with hl | hr
        · exact hLeaf expr hl
        · cases expr with
          | And es =>
            simp only [List.all_eq_true] at hr
            have hAll : ∀ e ∈ es, ∃ n : Nat, ∀ (fuel : Int) (env : Env),
                env_types env = [] → lookup_var (env_vars env) x0 = .Ok (.ADTV c [] vs) →
                (n : Int) ≤ fuel → fevalA (asmC G O P) G O P fuel env e = .Ok (.BoolV true) :=
              fun e he => ihK e (hr e he)
            clear hr ihK
            induction es with
            | nil => exact ⟨0, fun _ _ _ _ _ => by simp [fevalA, feval_andA]⟩
            | cons e es ihEs =>
              obtain ⟨n1, hn1⟩ := hAll e (.head _)
              obtain ⟨n2, hn2⟩ := ihEs (fun x hx => hAll x (.tail _ hx))
              refine ⟨max n1 n2, fun fuel env htys hlu hle => ?_⟩
              rw [fevalA, feval_andA, feval_boolA]
              have he1 := hn1 fuel env htys hlu (by omega)
              rw [he1]
              dsimp only
              simp only [↓reduceDIte]
              have heRest := hn2 fuel env htys hlu (by omega)
              simpa [fevalA] using heRest
          | Implies lhs rhs =>
            cases lhs with
            | IsConstructor a c' =>
              cases a with
              | Variable x =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hr
                obtain ⟨hxEq, hrhs⟩ := hr
                subst hxEq
                by_cases hcc : c = c'
                · subst hcc
                  simp only [↓reduceIte] at hrhs
                  obtain ⟨nR, hnR⟩ := ihK rhs hrhs
                  refine ⟨nR, fun fuel env htys hlu hle => ?_⟩
                  cases env with
                  | Env tys vars =>
                    simp only [fevalA, feval_boolA, env_vars] at hlu ⊢
                    rw [hlu]
                    simp [decide_true, hnR fuel (.Env tys vars) htys hlu hle]
                · refine ⟨0, fun fuel env _ hlu _ => ?_⟩
                  cases env with
                  | Env tys vars =>
                    simp only [fevalA, feval_boolA, env_vars] at hlu ⊢
                    rw [hlu]
                    simp [decide_eq_false (Ne.symm hcc)]
              | _ => simp at hr
            | _ => simp at hr
          | IfExpr cond t el =>
            cases cond with
            | IsConstructor a c' =>
              cases a with
              | Variable x =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hr
                obtain ⟨hxEq, hbr⟩ := hr
                subst hxEq
                by_cases hcc : c = c'
                · subst hcc
                  simp only [↓reduceIte] at hbr
                  obtain ⟨nT, hnT⟩ := ihK t hbr
                  refine ⟨nT, fun fuel env htys hlu hle => ?_⟩
                  cases env with
                  | Env tys vars =>
                    simp only [fevalA, feval_boolA, env_vars] at hlu ⊢
                    rw [hlu]
                    simp [decide_true]
                    exact hnT fuel (.Env tys vars) htys hlu hle
                · simp only [hcc, ↓reduceIte] at hbr
                  obtain ⟨nE, hnE⟩ := ihK el hbr
                  refine ⟨nE, fun fuel env htys hlu hle => ?_⟩
                  cases env with
                  | Env tys vars =>
                    simp only [fevalA, feval_boolA, env_vars] at hlu ⊢
                    rw [hlu]
                    simp [decide_eq_false (Ne.symm hcc)]
                    exact hnE fuel (.Env tys vars) htys hlu hle
              | _ => simp at hr
            | _ => simp at hr
          | Let z val b =>
            cases val with
            | ADTSelector a f =>
              cases a with
              | Variable x' =>
                simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hr
                obtain ⟨⟨⟨⟨_, hxEq⟩, ⟨⟨f0, A0⟩, hmemF, hfEq⟩⟩, hsafe⟩, hsubB⟩ := hr
                have hxEq' : x' = x0 := hxEq
                subst x'
                have hfEq' : f0 = f := hfEq
                subst f0
                obtain ⟨j, hfj⟩ := List.mem_iff_getElem?.mp hmemF
                obtain ⟨vf, _, _, _, hSel⟩ := hSelFn hfj
                obtain ⟨nB, hnB⟩ := ihK _ hsubB
                refine ⟨nB, fun fuel env htys hlu hle => ?_⟩
                rw [fevalA, hSel fuel env hlu]
                dsimp only
                rw [← feval_substExpr_safe (A := asmC G O P) (x0 := x0) (z := z)
                  (v := .ADTV c [] vs) (vs := vf) hSel (sizeOf b) b fuel env (Nat.le_refl _)
                  hsafe hlu]
                exact hnB fuel env htys hlu hle
              | _ => simp at hr
            | Variable x' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hr
              obtain ⟨⟨⟨_, hxEq⟩, hsafe⟩, hsubB⟩ := hr
              have hxEq' : x' = x0 := hxEq
              subst x'
              obtain ⟨nB, hnB⟩ := ihK _ hsubB
              have hVar : ∀ (fuel' : Int) (env' : Env),
                  lookup_var (env_vars env') x0 = .Ok (.ADTV c [] vs) →
                  fevalA (asmC G O P) G O P fuel' env' (.Variable x0) = .Ok (.ADTV c [] vs) := by
                intro _ env' hlu'
                cases env'
                simp only [fevalA, env_vars] at hlu' ⊢
                exact hlu'
              refine ⟨nB, fun fuel env htys hlu hle => ?_⟩
              rw [fevalA, hVar fuel env hlu]
              dsimp only
              rw [← feval_substExpr_safe (A := asmC G O P) (x0 := x0) (z := z)
                (v := .ADTV c [] vs) (vs := .ADTV c [] vs) hVar (sizeOf b) b fuel env
                (Nat.le_refl _) hsafe hlu]
              exact hnB fuel env htys hlu hle
            | _ => simp at hr
          | _ => simp at hr
    obtain ⟨nB, hnB⟩ := hSymLemma 32 (bodyOf eInv) hsym
    have hEBinv := hEB eInv heInv
    obtain ⟨_, hbody, _, _, _, _⟩ := hEBinv
    obtain ⟨hG, hluFn⟩ := hbody
    rw [heName] at hG hluFn
    simp only [heParams, List.map] at hluFn
    cases P with
    | Program fsP csP ssP isP eqsP ftP =>
      dsimp only at hluFn
      refine ⟨max 1 (nB + 1), fun fuel hle => ?_⟩
      have hfPos : ¬ fuel ≤ 0 := by omega
      rw [fcallA]
      simp only [hfPos, ↓reduceDIte, hG, hluFn, bind_types, bind_all]
      exact hnB (fuel - 1) (.Env [] [Binding.Binding x0 (.ADTV c [] vs)]) rfl
        (by simp [env_vars, lookup_var]) (by omega)

private theorem isAdt1Sig_spec {s : Sig} {a : Id} (h : isAdt1Sig s a = true) :
    s.prop = false ∧ s.params.map Prod.snd = [.ADTType a []] ∧ s.ret = .BooleanType := by
  simp only [isAdt1Sig, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  have hr := h.2
  split at hr
  · next a' hpars hret =>
    have ha : a' = a := beq_iff_eq.mp hr
    subst ha
    simp [hpars, hret]
  · cases hr

private theorem mem_dedupInfos : ∀ {xs : List TypedInfo} {x : TypedInfo},
    x ∈ dedupInfos xs → x ∈ xs
  | [], _, h => by cases h
  | y :: xs, x, h => by
    simp only [dedupInfos] at h
    split at h
    · exact .tail _ (mem_dedupInfos h)
    · rcases List.mem_cons.mp h with rfl | h'
      · exact .head _
      · exact .tail _ (mem_dedupInfos h')

theorem adtInv_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqsP extra fe) {eqs : List Equation}
    (hEB : ∀ e ∈ eqs, EqBody G P D S e)
    {invId a : Id} (hok : adtInvFunOkB D S Rf eqs invId a = true) :
    ∃ s ∈ S, s.name = invId ∧ s.prop = false ∧ s.params.map Prod.snd = [.ADTType a []] ∧
      s.ret = .BooleanType ∧
      ∀ (v : Value), HasV D v (.ADTType a []) →
        (∃ E, O.DetC QEquiv.SQ (.has_type P E v (.ADTType a [])) true) →
        ∃ n : Nat, fcall G O P n invId [] [] [v] = .Ok (.BoolV true) := by
  simp only [adtInvFunOkB, Bool.and_eq_true] at hok
  obtain ⟨hDc, hmatch⟩ := hok
  split at hmatch
  · next s d eInv hs hda heInv =>
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨⟨hs1, _⟩, hrest⟩ := hmatch
    obtain ⟨hsProp, hsPars, hsRet⟩ := isAdt1Sig_spec hs1
    split at hrest
    · next x0 a' hparsE =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrest
      obtain ⟨rfl, hCtors⟩ := hrest
      obtain ⟨hsS, hsName⟩ := findSig_spec hs
      have heMem := List.mem_of_find?_eq_some heInv
      have heName : (sigOf eInv).name = invId := by
        have hp := List.find?_some heInv
        simpa [beq_iff_eq] using hp
      have hEq : ∀ f ∈ pureEqSyms eqs, ∃ e ∈ eqs, (sigOf e).name = f ∧ EqBody G P D S e ∧
          pureRefPredB (pureEqSyms eqs) ((sigOf e).params.map Prod.fst) (bodyOf e) = true := by
        intro f hf
        obtain ⟨e, he, hn, _, hp⟩ := pureEqSyms_spec hf
        exact ⟨e, he, hn, hEB e he, hp⟩
      refine ⟨s, hsS, hsName, hsProp, hsPars, hsRet, fun v hvA hDet => ?_⟩
      obtain ⟨n, hn⟩ := adtInv_sound_aux hO hTW hty hS hP hpw hEB hDc hda heMem heName hparsE hEq
        (fun c fs hcf => hCtors (c, fs) hcf) (sizeOf v) v (Nat.le_refl _) hvA hDet
      exact ⟨n, hn n (Int.le_refl _)⟩
    · cases hrest
  · cases hmatch

theorem dtTester_single_ctor {D : List Data} (hD : DataOk D) {M : SmtModel}
    {s : native_String} {dd : SmtDatatypeDecl} {d : Data} {t : SmtTerm} {v : Value}
    (hds : dataOfSort D s dd = some d) (hlen : d.ctors.length = 1)
    (hv : __smtx_model_eval M t = trV D v) (hvT : HasV D v (.ADTType d.name [])) :
    __smtx_model_eval M (.Apply (.DtTester s dd 0) t) = SmtValue.Boolean true := by
  obtain ⟨hd, rfl, rfl⟩ := dataOfSort_spec hds
  obtain ⟨c', vs, d', i', fs', rfl, hc', hname, _⟩ := hasV_data hvT
  obtain ⟨hd', hi'⟩ := findCtor_spec hc'
  have hdeq : d' = d := data_eq_of_name hD.nodup hd' hd hname
  subst hdeq
  have hi0 : i' = 0 := by
    have hlt := (List.getElem?_eq_some_iff.mp hi').1
    omega
  subst hi0
  simp only [__smtx_model_eval, hv, __smtx_model_eval_dt_tester, trV, hc', trVs_eq, head_applyVs,
    __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq]

private def TypedInfoOk (O : Oracle) (P : Program) (D : List Data) (Rf : List Refinement)
    (M : SmtModel) (info : TypedInfo) : Prop :=
  ∃ v E, __smtx_model_eval M info.term = trV D v ∧ HasV D v info.ty ∧
    O.DetC QEquiv.SQ (.has_type P E v info.ty) true ∧
    ∀ c f, info.srcCtorField = some (c, f) →
      O.DetC QEquiv.SQ (.has_type P E v (refineTy Rf c f info.ty)) true

private theorem collectTypedStep_sound {O : Oracle} (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping) {P : Program} {D : List Data} (hD : DataOk D)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) (pool : List SmtTerm)
    {acc : List TypedInfo} (hacc : ∀ info ∈ acc, TypedInfoOk O P D Rf M info) :
    ∀ info ∈ collectTypedStep D K pool acc, TypedInfoOk O P D Rf M info := by
  intro info hinfo
  simp only [collectTypedStep] at hinfo
  have hmem := mem_dedupInfos hinfo
  rcases List.mem_append.mp hmem with ha | hexp
  · exact hacc info ha
  · simp only [List.mem_flatMap, List.mem_map] at hexp
    obtain ⟨info0, hi0, hw, hwEq, rfl⟩ := hexp
    obtain ⟨src, hsrc, hsels⟩ := hi0
    obtain ⟨vSrc, E0, hvSrc, hvSrcT, hDetSrc, _⟩ := hacc src hsrc
    cases htySrc : src.ty with
    | ADTType a args =>
      cases args with
      | nil =>
        simp only [htySrc, List.mem_flatMap, List.mem_filterMap] at hsels
        obtain ⟨obj', hobj', u, huPool, huSome⟩ := hsels
        split at huSome
        · next s dd i j arg =>
          split at huSome
          · next harg =>
            have hargEq : arg = obj' := beq_iff_eq.mp harg
            split at huSome
            · next d hds =>
              split at huSome
              · next hda =>
                have hdaEq : d.name = a := beq_iff_eq.mp hda
                split at huSome
                · next c fs hci =>
                  split at huSome
                  · next f A hfj =>
                    split at huSome
                    · next htst =>
                      have hinfoEq : info0 = ⟨.Apply (.DtSel s dd i j) arg, A, some (c, f)⟩ :=
                        (Option.some.inj huSome).symm
                      have hobjVal : __smtx_model_eval M obj' = trV D vSrc := by
                        have h1 := eval_eq_of_eqClose hK hobj'
                          (fun r hr => trV_ne_regLanV D vSrc r (hvSrc.symm.trans hr))
                        exact h1.symm.trans hvSrc
                      have hvSrcT' : HasV D vSrc (.ADTType d.name []) := by
                        simpa [htySrc, hdaEq] using hvSrcT
                      have hDetSrc' : O.DetC QEquiv.SQ
                          (.has_type (programWithR D Rf eqs extra fe) E0 vSrc (.ADTType d.name [])) true := by
                        simpa [hpw, htySrc, hdaEq] using hDetSrc
                      have htester :
                          __smtx_model_eval M ((SmtTerm.DtTester s dd i).Apply arg) =
                            SmtValue.Boolean true := by
                        have htst0 : __smtx_model_eval M ((SmtTerm.DtTester s dd i).Apply obj') =
                            SmtValue.Boolean true := by
                          rcases Bool.or_eq_true_iff.mp htst with htst1 | hent
                          · rcases Bool.or_eq_true_iff.mp htst1 with hlen1 | hkmem
                            · have hlen : d.ctors.length = 1 := of_decide_eq_true hlen1
                              obtain ⟨hiLt, _⟩ := List.getElem?_eq_some_iff.mp hci
                              rw [hlen] at hiLt
                              have hi0 : i = 0 := Nat.lt_one_iff.mp hiLt
                              subst hi0
                              exact dtTester_single_ctor hD hds hlen hobjVal hvSrcT'
                            · exact hK _ (of_decide_eq_true hkmem)
                          · exact entailedBy_sound (eqs := []) (C := [])
                              (φ := (SmtTerm.DtTester s dd i).Apply obj')
                              hty (fun _ h => by cases h) hwf (fun _ h => by cases h) hK hent
                        rw [hargEq]
                        exact htst0
                      have hargVal : __smtx_model_eval M arg = trV D vSrc := by
                        rw [hargEq]; exact hobjVal
                      obtain ⟨vj, E', hvjVal, hvjT, hDetRef⟩ :=
                        sel_sound hO hTW hD hargVal hvSrcT' hDetSrc' hds hci hfj htester
                      have hDetA : O.DetC QEquiv.SQ (.has_type P E' vj A) true :=
                        has_type_unrefine hO hTW (by simpa [hpw] using hDetRef)
                      have hwEq' : hw ∈ eqClose K (.Apply (.DtSel s dd i j) arg) := by
                        rw [hinfoEq] at hwEq; exact hwEq
                      have hwVal : __smtx_model_eval M hw = trV D vj := by
                        have h1 := eval_eq_of_eqClose hK hwEq'
                          (fun r hr => trV_ne_regLanV D vj r (hvjVal.symm.trans hr))
                        exact h1.symm.trans hvjVal
                      rw [hinfoEq]
                      refine ⟨vj, E', hwVal, hvjT, hDetA, fun c' f' hcf => ?_⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hcf
                      obtain ⟨rfl, rfl⟩ := hcf
                      simpa [hpw] using hDetRef
                    · cases huSome
                  · cases huSome
                · cases huSome
              · cases huSome
            · cases huSome
          · cases huSome
        · cases huSome
      | cons _ _ => simp [htySrc] at hsels
    | _ => simp [htySrc] at hsels

private theorem collectTypedTerms_sound {O : Oracle} (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping) {P : Program} {D : List Data} (hD : DataOk D)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe) {M : SmtModel} (hwf : model_wf M)
    (hvars : VarsOk D Γ env M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    (hTy : ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w ∧
        O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) w A) true)
    (pool : List SmtTerm) (steps : Nat) :
    ∀ info ∈ collectTypedTerms D Γ K pool steps, TypedInfoOk O P D Rf M info := by
  have hbase : ∀ info ∈ dedupInfos ((Γ.map Prod.fst).eraseDups.flatMap fun x =>
      match Γ.lookup x with
      | some A =>
        if flatTy A then (eqClose K (.UConst (nm x) (trT D A))).map fun w => ⟨w, A, none⟩
        else []
      | none => []), TypedInfoOk O P D Rf M info := by
    intro info hinfo
    have hmem := mem_dedupInfos hinfo
    simp only [List.mem_flatMap] at hmem
    obtain ⟨x, _, hif⟩ := hmem
    split at hif
    · next A hlu =>
      split at hif
      · next hflat =>
        simp only [List.mem_map] at hif
        obtain ⟨w, hw, rfl⟩ := hif
        obtain ⟨v, hvv, hDetV⟩ := hTy x A hflat hlu
        have hvT : HasV D v A := hEnv x A hlu v hvv
        have hu0 : __smtx_model_eval M (.UConst (nm x) (trT D A)) = trV D v := hvars x A hlu v hvv
        have hwVal : __smtx_model_eval M w = trV D v :=
          (eval_eq_of_eqClose hK hw (fun r hr => trV_ne_regLanV D v r (hu0.symm.trans hr))).symm.trans hu0
        exact ⟨v, .Env [] [], hwVal, hvT, hDetV, fun _ _ h => by cases h⟩
      · cases hif
    · cases hif
  unfold collectTypedTerms
  suffices hloop : ∀ (n : Nat) (acc : List TypedInfo),
      (∀ info ∈ acc, TypedInfoOk O P D Rf M info) →
      ∀ info ∈ collectTypedLoop D K pool n acc, TypedInfoOk O P D Rf M info from
    hloop steps _ hbase
  intro n
  induction n with
  | zero => intro acc hacc info hi; exact hacc info hi
  | succ n ih =>
    intro acc hacc info hi
    simp only [collectTypedLoop] at hi
    split at hi
    · exact hacc info hi
    · exact ih _ (collectTypedStep_sound hO hTW hty hD hpw hwf hK pool hacc) info hi

theorem adtFactsUnder_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {Rf : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqsP extra fe) {eqs : List Equation}
    (hEB : ∀ e ∈ eqs, EqBody G P D S e)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {invs : List (Id × Id)} (hInvs : AdtInvsOk G O P D S invs)
    {M : SmtModel} (hwf : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    (hvars : VarsOk D Γ env M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {pool : List SmtTerm} {t : SmtTerm}
    (ht : t ∈ adtFactsUnder D S Γ Rf eqs typed invs K pool) :
    __smtx_model_eval M t = SmtValue.Boolean true := by
  unfold adtFactsUnder at ht
  split at ht
  · cases ht
  · next hcond =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hcond
    have htyped : typed = true := by
      cases typed <;> simp_all
    have hDc : dataCheck D = true := by
      cases hdc : dataCheck D <;> simp_all
    have hD : DataOk D := dataOk_of_check hDc
    have hF : FoData D := foData_of_check hDc
    have hEq : ∀ f ∈ pureEqSyms eqs, ∃ e ∈ eqs, (sigOf e).name = f ∧ EqBody G P D S e ∧
        pureRefPredB (pureEqSyms eqs) ((sigOf e).params.map Prod.fst) (bodyOf e) = true := by
      intro f hf
      obtain ⟨e, he, hn, _, hp⟩ := pureEqSyms_spec hf
      exact ⟨e, he, hn, hEB e he, hp⟩
    have hTy := hTy_of_adtOk hbound hAdt htyped
    have ht' := List.mem_eraseDups.mp ht
    obtain ⟨info, hinfo, hmem⟩ := List.mem_flatMap.mp ht'
    obtain ⟨v, E, hvVal, hvT, hDet, hRefDet⟩ :=
      collectTypedTerms_sound hO hTW hty hD hEnv hpw hwf hvars hK hTy pool 12 info hinfo
    rcases List.mem_append.mp hmem with hinv | href
    · cases hITy : info.ty with
      | ADTType a ts =>
        cases ts with
        | nil =>
          simp only [hITy, List.mem_filterMap] at hinv
          obtain ⟨⟨a', g⟩, hallMem, hinvEq⟩ := hinv
          split at hinvEq
          · next haEq =>
            have ha' : a' = a := beq_iff_eq.mp haEq
            subst ha'
            split at hinvEq
            · next sg hsg =>
              split at hinvEq
              · next hsgCond =>
                simp only [Option.some.injEq] at hinvEq
                subst hinvEq
                obtain ⟨hsgProp, hsgPars, _⟩ := isAdt1Sig_spec hsgCond
                obtain ⟨hsgS, hsgName⟩ := findSig_spec hsg
                have hCallTrue : ∃ n : Nat, fcall G O P n g [] [] [v] = .Ok (.BoolV true) := by
                  rcases List.mem_append.mp hallMem with hfun | hext
                  · simp only [List.mem_filterMap] at hfun
                    obtain ⟨e, he, heRes⟩ := hfun
                    split at heRes
                    · next a0 =>
                      split at heRes
                      · next hok =>
                        simp only [Option.some.injEq, Prod.mk.injEq] at heRes
                        obtain ⟨rfl, rfl⟩ := heRes
                        obtain ⟨s, _, _, _, _, _, hFn⟩ := adtInv_sound hO hTW hty hS hP hpw hEB hok
                        exact hFn v (by simpa [hITy] using hvT) ⟨E, by simpa [hITy] using hDet⟩
                      · cases heRes
                    · cases heRes
                  · obtain ⟨_, _, _, _, _, _, hExt⟩ := hInvs a' g hext
                    exact hExt v (by simpa [hITy] using hvT) ⟨E, by simpa [hITy] using hDet⟩
                obtain ⟨n, hn⟩ := hCallTrue
                have hvs : List.Forall₂ (HasV D) [v] (sg.params.map Prod.snd) := by
                  rw [hsgPars]; exact List.Forall₂.cons (by simpa [hITy] using hvT) .nil
                have happ := (hcalls n).1 sg hsgS hsgProp [] [v] (.BoolV true) hvs
                  (by rw [hsgName]; exact hn)
                rw [eval_apply_plain M (f := .UConst (nm g) (sg.toDef D).ty) rfl info.term, hvVal]
                simpa [applyAll, hsgName, trV] using happ
              · cases hinvEq
            · cases hinvEq
          · cases hinvEq
        | cons _ _ => simp [hITy] at hinv
      | _ => simp [hITy] at hinv
    · cases hSrc : info.srcCtorField with
      | none => simp [hSrc] at href
      | some cf =>
        rcases cf with ⟨c, f⟩
        simp only [hSrc] at href
        split at href
        · next c0 f0 y pred hfind =>
          have hcf0 := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hcf0
          have hDetR := hRefDet c f hSrc
          have hrt : refineTy Rf c f info.ty = .RefinementType y info.ty pred := by
            simp only [refineTy, hcf0.1, hcf0.2, hfind]
          rw [hrt] at hDetR
          rcases List.mem_append.mp href with hpureC | htotC
          · split at hpureC
            · next hcnd =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcnd
              obtain ⟨⟨⟨⟨⟨hpure, hinf⟩, hunr⟩, hdisj⟩, huTy⟩, hplain⟩ := hcnd
              split at hpureC
              · next hnb =>
                simp only [List.mem_singleton] at hpureC
                subst hpureC
                exact refinement_eval_true hO hTW hty hS hP hF hEq hwf hcalls hvVal hvT hDetR
                  hpure hinf hunr hdisj huTy hplain hnb
              · cases hpureC
            · cases hpureC
          · cases hITy : info.ty with
            | ADTType a ts =>
              cases ts with
              | nil =>
                cases hPred : pred with
                | FunctionInvocation g tps args =>
                  cases tps with
                  | nil =>
                    cases args with
                    | cons a0 rest =>
                      cases rest with
                      | nil =>
                        cases a0 with
                        | Variable y' =>
                          simp only [hITy, hPred] at htotC
                          split at htotC
                          · next hcond =>
                            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcond
                            obtain ⟨hyEq, hgMem⟩ := hcond
                            subst hyEq
                            split at htotC
                            · next sg hsg =>
                              split at htotC
                              · next hsgCond =>
                                simp only [List.mem_singleton] at htotC
                                subst htotC
                                obtain ⟨hsgProp, hsgPars, hsgRet⟩ := isAdt1Sig_spec hsgCond
                                obtain ⟨hsgS, hsgName⟩ := findSig_spec hsg
                                rw [hPred] at hDetR
                                obtain ⟨fuel, w, hev, hvh⟩ := has_type_refinement hO hTW hDetR
                                have hPureCall : pureRefPredB (pureEqSyms eqs) [y']
                                    (.FunctionInvocation g [] [.Variable y']) = true := by
                                  simp [pureRefPredB, hgMem]
                                have hfev : fevalA (asmC G O P) G O P fuel (.Env [] [Binding.Binding y' v])
                                    (.FunctionInvocation g [] [.Variable y']) = .Ok w := by
                                  have htmp := eval_eq_feval_pure (A := asmC G O P) (O := O) hEq
                                    (fuel := fuel) (e := .FunctionInvocation g [] [.Variable y'])
                                    (env1 := env_bind E y' v) (env2 := .Env [] [Binding.Binding y' v])
                                    (bound := [y']) hPureCall (fun z hz => by
                                      simp only [List.mem_singleton] at hz; subst hz
                                      cases E; simp [env_bind, env_vars, lookup_var])
                                  exact htmp.symm.trans hev
                                have hcall : fcall G O P fuel g [] [] [v] = .Ok w := by
                                  simpa [fevalA, feval_listA, env_vars, lookup_var, env_types] using hfev
                                have hvs : List.Forall₂ (HasV D) [v] (sg.params.map Prod.snd) := by
                                  rw [hsgPars]; exact List.Forall₂.cons (by simpa [hITy] using hvT) .nil
                                have hwT : HasV D w .BooleanType := by
                                  have := (call_ty' hO hty hS hP fuel).1 sg hsgS hsgProp [] [v] w hvs
                                    (by rw [hsgName]; exact hcall)
                                  rwa [hsgRet] at this
                                obtain ⟨b, rfl⟩ := hasV_bool hwT
                                have hb : b = true := by
                                  cases b with
                                  | false => simp [value_holds] at hvh
                                  | true => rfl
                                subst hb
                                have happ := (hcalls fuel).1 sg hsgS hsgProp [] [v] (.BoolV true) hvs
                                  (by rw [hsgName]; exact hcall)
                                rw [eval_apply_plain M (f := .UConst (nm g) (sg.toDef D).ty) rfl info.term,
                                  hvVal]
                                simpa [applyAll, hsgName, trV] using happ
                              · cases htotC
                            · cases htotC
                          · cases htotC
                        | _ => simp [hITy, hPred] at htotC
                      | cons _ _ => simp [hITy, hPred] at htotC
                    | nil => simp [hITy, hPred] at htotC
                  | cons _ _ => simp [hITy, hPred] at htotC
                | _ => simp [hITy, hPred] at htotC
              | cons _ _ => simp [hITy] at htotC
            | _ => simp [hITy] at htotC
        · cases href

end AdtAndFieldProofs

end AdtAndFieldRules

/-! ## Part 2: Contradictory / unreachable path, assumption, root, and uninterpreted-call rules -/

section AssumUnreachUnintRules

/-- Boolean conjunction encoding all well-typed Boolean literals `(u, b) ∈ K`. -/
def litsTerm (K : List (SmtTerm × Bool)) : SmtTerm :=
  andT ((K.filter (fun q => decide (__smtx_typeof q.1 = .Bool))).map fun q =>
    if q.2 then q.1 else .not q.1)

mutual
/-- Collects candidate assumption SMT formulas (under translation transformer `w`) from `e`
for `assume holds` and division/modulo preconditions. -/
def candAssumsW (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (w : SmtTerm → SmtTerm) : Expr → List SmtTerm
  | .Assume p b | .PropAssume p b =>
    w (tr D S Γ p) :: (candAssumsW D S Γ w p ++ candAssumsW D S Γ w b)
  | .Let x v b =>
    candAssumsW D S Γ w v ++ candAssumsW D S ((x, tyE D S Γ v) :: Γ) w b
  | .IfExpr c t el | .SubString c t el | .MapUpdated c t el
  | .MapMerge c t el | .PropIf c t el =>
    candAssumsW D S Γ w c ++ candAssumsW D S Γ w t ++ candAssumsW D S Γ w el
  | .Division a b | .Remainder a b | .Modulo a b =>
    let tb := w (tr D S Γ b)
    [.not (.eq tb (.Numeral 0)), .not (.eq tb (.Rational 0)), .not (.eq (.Numeral 0) tb)] ++
      candAssumsW D S Γ w a ++ candAssumsW D S Γ w b
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .SetAdd a b | .ElementOfSet a b
  | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
  | .MapApply a b | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .PropImplies a b | .PropEquals a b | .ExtEquals a b
  | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    candAssumsW D S Γ w a ++ candAssumsW D S Γ w b
  | .Not a | .PropNot a | .UMinus a | .BVNot a | .StringLength a | .IsConstructor a _
  | .ADTSelector a _ | .TupleSelect a _ | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a =>
    candAssumsW D S Γ w a
  | .And es | .Or es | .PropAnd es | .PropOr es | .Tuple es | .ADT _ _ es
  | .FiniteSet es _ | .FunctionInvocation _ _ es =>
    candAssumsList D S Γ w es
  | .FiniteBag ps _ =>
    candAssumsPairs D S Γ w ps
  | .FiniteMap ps d _ _ =>
    candAssumsPairs D S Γ w ps ++ candAssumsW D S Γ w d
  | .Application f es =>
    candAssumsW D S Γ w f ++ candAssumsList D S Γ w es
  | _ => []

/-- List traversal helper for `candAssumsW`. -/
def candAssumsList (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (w : SmtTerm → SmtTerm) : List Expr → List SmtTerm
  | [] => []
  | e :: es => candAssumsW D S Γ w e ++ candAssumsList D S Γ w es

/-- Pair-list traversal helper for `candAssumsW` on bags and maps. -/
def candAssumsPairs (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (w : SmtTerm → SmtTerm) : List ExprPair → List SmtTerm
  | [] => []
  | .ExprPair a b :: ps =>
    candAssumsW D S Γ w a ++ candAssumsW D S Γ w b ++ candAssumsPairs D S Γ w ps
end

/-- Non-quantified `Bool` query assumptions accepted by `assumesW` under `K`. -/
def assumeQueryFactsUnder (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List Expr) (K : List (SmtTerm × Bool)) : List SmtTerm :=
  let cands := (SmtTerm.Boolean false :: qs.flatMap (candAssumsW D S Γ id)).eraseDups
  cands.filter fun ψ =>
    decide (__smtx_typeof ψ = .Bool) && !isQuant ψ &&
    qs.any fun q => assumesW D S Γ (fun t => t) K ψ q

/-- Body assumptions of reached function calls `q ∈ J` accepted by `assumesBody` under `K`. -/
def assumeBodyFactsUnder (D : List Data) (S : List Sig) (p : Paths)
    (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) : List SmtTerm :=
  let cands := (SmtTerm.Boolean false :: J.flatMap fun q =>
    if known K q.1 = some true then
      p.eqs.flatMap fun e =>
        candAssumsW D S (sigOf e).params
          (substSmt (Inox.bindParams e.params (smtArgs q.2))) (bodyOf e)
    else []).eraseDups
  cands.filter fun ψ =>
    decide (__smtx_typeof ψ = .Bool) && noBinder ψ &&
    J.any fun q =>
      decide (known K q.1 = some true) && assumesBody D S p.eqs K ψ q.2

/-- Negated failure-call terms `(not c)` for calls rejected by `p.failsAt` under `K`. -/
def failsAtTermsIn (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (pool : List SmtTerm) : List SmtTerm :=
  ((p.defs.map Prod.fst ++ pool).eraseDups.filter fun c =>
    decide (__smtx_typeof c = .Bool) && p.failsAt D S J K c).map SmtTerm.not

/-- Candidate result-refinement clauses built from `p.defs` and `Rr`. -/
def rrCandClauses (p : Paths) (Rr : List ResultRef) : List SmtTerm :=
  (Rr.flatMap fun e => p.defs.flatMap fun d =>
    let us := smtArgs d.2
    [trP (e.xs.zip us ++ [(e.y, d.2)]) e.p,
     trP (e.xs.zip us ++ [(e.y, d.1)]) e.p]).eraseDups

/-- Direct result-refinement facts for unguarded `Rr` entries at calls reached modulo `K`. -/
def rrEqDirectClauses (p : Paths) (J : List (SmtTerm × SmtTerm))
    (Rr : List ResultRef) (K : List (SmtTerm × Bool)) (pool : List SmtTerm) : List SmtTerm :=
  let calls := (J.map Prod.snd ++ p.defs.map Prod.snd ++ callsInTerms pool).eraseDups
  (Rr.flatMap fun e =>
    if e.guard.isNone then
      calls.filterMap fun c =>
        let us := smtArgs c
        if (match smtHead c with
            | .UConst f _ => decide (f = nm e.g)
            | _ => false) &&
            decide (us.length = e.xs.length) &&
            reachedByEq p.eqs p.base p.alls J K c then
          some (trP (e.xs.zip us ++ [(e.y, c)]) e.p)
        else none
    else []).eraseDups

/-- All `ResultRef` facts valid along `p` under guard term `gTop` and literal context `K`. -/
def rrFactsUnder (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm))
    (Rr : List ResultRef) (K : List (SmtTerm × Bool)) (gTop : SmtTerm)
    (pool : List SmtTerm) : List SmtTerm :=
  ((rrCandClauses p Rr).filter (fun ψ => p.refined D S J Rr (.imp gTop ψ)) ++
    rrEqDirectClauses p J Rr K pool).eraseDups

/-- Candidate application-refinement clauses built from `p.defs` and `Ra`. -/
def raCandClauses (p : Paths) (D : List Data) (Γ : List (Id × Ty))
    (Ra : List AppRef) : List SmtTerm :=
  (Ra.flatMap fun e => p.defs.flatMap fun d =>
    let us := smtArgs d.2
    let σ0 := selTermsA e.sels (e.xs.zip us) ++ e.xs.zip us
    let out := outerTerms D Γ e.os
    let φ2 := trP (σ0 ++ (e.y, d.2) :: out) e.p
    let φ1 := trP (σ0 ++ (e.y, d.1) :: out) e.p
    match e.d with
    | none => [φ2, φ1]
    | some q =>
      let δ := trP (σ0 ++ out) q
      [.or (.not δ) φ2, .or (.not δ) φ1]).eraseDups

/-- All `AppRef` facts valid along `p` under guard term `gTop`. -/
def raFactsUnder (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (J : List (SmtTerm × SmtTerm)) (Ra : List AppRef) (gTop : SmtTerm) : List SmtTerm :=
  (raCandClauses p D Γ Ra).filter fun ψ => p.refinedA D S Γ J Ra (.imp gTop ψ)

/-- Collects all `noBinder` semantic context clauses derivable along `p := pathsI r` under `K`,
spanning `baseCtx`, path `defs`, `substituted`/`foldedE`, unfolded `funEqs` equations, query and
body assumptions, `failsAt`, guarded ADT invariants and field refinements, `ResultRef`, and
`AppRef`. -/
def pathContextClauses (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (invs : List (Id × Id))
    (K : List (SmtTerm × Bool)) (seeds : List SmtTerm) : List SmtTerm :=
  let p := pathsI r
  let J := callsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let gTop := litsTerm K
  let pool := ((seeds ++ [SmtTerm.Boolean false] ++ termsInK K ++ p.defs.map Prod.fst ++
    p.defs.map Prod.snd ++ J.map Prod.snd ++ baseCtx r).flatMap subtermsSmt).eraseDups
  let rootClauses := (baseCtx r).filter noBinder
  let defClauses := (p.defs.map fun d => SmtTerm.eq d.1 d.2).filter noBinder
  let subClauses := ((substituted r).map (fun q => SmtTerm.eq (__eo_to_smt q.1) q.2) ++
    (foldedE r).map (fun q => SmtTerm.eq (__eo_to_smt q.1) q.2.1)).filter noBinder
  let eqClauses := (((p.defs.map Prod.snd ++ callsInTerms pool).eraseDups).filter fun c =>
    reachedByEq p.eqs p.base p.alls J K c).filterMap (eqInstOfCall? p.eqs)
  let qAssums := assumeQueryFactsUnder D S Γ (queryEv r) K
  let bAssums := assumeBodyFactsUnder D S p J K
  let failClauses := failsAtTermsIn p D S J K pool
  let adtClauses := adtFactsUnder D S Γ Rf p.eqs typed invs K pool
  let rrClauses := rrFactsUnder p D S J Rr K gTop pool
  let raClauses := raFactsUnder p D S Γ J Ra gTop
  ((rootClauses ++ defClauses ++ subClauses ++ eqClauses ++ qAssums ++ bAssums ++
    failClauses ++ adtClauses ++ rrClauses ++ raClauses).filter noBinder).eraseDups

/-- Syntactic literal clash in `K`. -/
def clashKB (K : List (SmtTerm × Bool)) : Bool :=
  K.any (fun q => K.contains (q.1, !q.2)) ||
    K.contains (.Boolean false, true) || K.contains (.Boolean true, false)

/-- Checks whether literal context `K` and derived clauses `C` are inconsistent. -/
def unreachWithCtxB (C : List SmtTerm) (K : List (SmtTerm × Bool)) : Bool :=
  clashKB K || entailedBy [] C K (.Boolean false)

/-- Recognizes whether guard list `gs` induces an unreachable / contradictory path in `r`. -/
def unreachPathB (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (invs : List (Id × Id)) (gs : List SmtTerm) : Bool :=
  let K := closeUnder (pathsI r) (gs.flatMap fun g => Inox.lits g true)
  let C := pathContextClauses r Rf Rr typed Ra invs K gs
  unreachWithCtxB C K

/-- Checks whether Boolean goal `ψ` holds given derived clauses `C` and literal context `K`,
using unreachability (`Ex falso`), `known`, membership in `C`, `entailedBy`, or equality congruence
(`termEqAltsK`). -/
def goalWithCtxB (C : List SmtTerm) (K : List (SmtTerm × Bool)) (ψ : SmtTerm) : Bool :=
  unreachWithCtxB C K ||
  decide (known K ψ = some true) ||
  C.contains ψ ||
  entailedBy [] C K ψ ||
  match ψ with
  | .eq a b =>
    decide (a = b) ||
    (nonRegTermB a && ((eqClose K a).contains b || (termEqAltsK K 2 a).contains b)) ||
    (nonRegTermB b && ((eqClose K b).contains a || (termEqAltsK K 2 b).contains a))
  | _ => false

/-- Checks whether non-compound Boolean goal `ψ` holds under guard list `gs`. -/
def leafGoalInPathB (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (invs : List (Id × Id))
    (gs : List SmtTerm) (ψ : SmtTerm) : Bool :=
  decide (__smtx_typeof ψ = .Bool) &&
  let K := closeUnder (pathsI r) (gs.flatMap fun g => Inox.lits g true)
  let C := pathContextClauses r Rf Rr typed Ra invs K (gs ++ [ψ])
  goalWithCtxB C K ψ

/-- Bounded path-sensitive recognizer peeling guarded implications, negated implications `(or (not g)
φ)`, conjunctions, and negations (`Unreachable` / `not`) down to `leafGoalInPathB`. -/
def factTermWithFuelB (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (invs : List (Id × Id)) :
    Nat → List SmtTerm → SmtTerm → Bool
  | 0, gs, ψ => leafGoalInPathB r Rf Rr typed Ra invs gs ψ
  | d + 1, gs, ψ =>
    decide (__smtx_typeof ψ = .Bool) &&
    match ψ with
    | .imp g φ =>
      decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof φ = .Bool) &&
      factTermWithFuelB r Rf Rr typed Ra invs d (g :: gs) φ
    | .or (.not g) φ =>
      decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof φ = .Bool) &&
      factTermWithFuelB r Rf Rr typed Ra invs d (g :: gs) φ
    | .and a b =>
      factTermWithFuelB r Rf Rr typed Ra invs d gs a &&
      factTermWithFuelB r Rf Rr typed Ra invs d gs b
    | .not g =>
      (decide (__smtx_typeof g = .Bool) &&
        unreachPathB r Rf Rr typed Ra invs (g :: gs)) ||
      leafGoalInPathB r Rf Rr typed Ra invs gs (.not g)
    | _ => leafGoalInPathB r Rf Rr typed Ra invs gs ψ

/-- Top-level SMT fact recognizer under empty initial guard list with peel depth `16`. -/
def factTermB (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (invs : List (Id × Id)) (ψ : SmtTerm) : Bool :=
  factTermWithFuelB r Rf Rr typed Ra invs 16 [] ψ

section AssumUnreachUnintProofs

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

private theorem andT_typeof : ∀ {ts : List SmtTerm},
    (∀ t ∈ ts, __smtx_typeof t = .Bool) → __smtx_typeof (andT ts) = .Bool
  | [], _ => rfl
  | t :: ts, h => by
    simp only [andT, __smtx_typeof, h t (.head _),
      andT_typeof (ts := ts) fun x hx => h x (.tail _ hx)]
    rfl

theorem litsTerm_typeof (K : List (SmtTerm × Bool)) : __smtx_typeof (litsTerm K) = .Bool := by
  refine andT_typeof fun t ht => ?_
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
  obtain ⟨⟨u, b⟩, ⟨_, hty⟩, rfl⟩ := ht
  cases b <;> simp [__smtx_typeof, hty, native_ite]

theorem litsTerm_eval_true {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K) :
    __smtx_model_eval M (litsTerm K) = SmtValue.Boolean true := by
  refine andT_true M _ fun t ht => ?_
  simp only [List.mem_map, List.mem_filter] at ht
  obtain ⟨⟨u, b⟩, ⟨huK, _⟩, rfl⟩ := ht
  have hv := hK (u, b) huK
  cases b with
  | true => exact hv
  | false => simp [__smtx_model_eval, hv]; rfl

theorem assumeQueryFactsUnder_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {M : SmtModel} (hwf : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    (hvars : VarsOk D Γ env M)
    {qs : List Expr}
    (hqs : ∀ q ∈ qs, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {ψ : SmtTerm}
    (hmem : ψ ∈ assumeQueryFactsUnder D S Γ qs K) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [assumeQueryFactsUnder, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.any_eq_true] at hmem
  obtain ⟨_, ⟨⟨_, hnq⟩, q, hqMem, hass⟩⟩ := hmem
  obtain ⟨⟨q', hqt⟩, n, v, hn⟩ := hqs q hqMem
  have hct : ∀ m, CallTy G O P D S m := fun m => call_ty' hO hty hS hP m
  have hQ := q_assumes hO hty hS hP.data (hct n) hqt env v hEnv hn M hwf (hcalls n) hvars _ hK
    _ hass
  rcases hQ with hT | ⟨_, _, _, _, hq⟩
  · exact hT
  · exact absurd hq (by simp [hnq])

theorem assumeBodyFactsUnder_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {p : Paths} (hE : ∀ e ∈ p.eqs, EqBody G P D S e)
    {M : SmtModel} (hwf : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {ψ : SmtTerm}
    (hmem : ψ ∈ assumeBodyFactsUnder D S p J K) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [assumeBodyFactsUnder, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hmem
  obtain ⟨_, ⟨_, _⟩, q, hqMem, hkn, hass⟩ := hmem
  have hqTrue : __smtx_model_eval M q.1 = SmtValue.Boolean true := hK (q.1, true) (known_mem hkn)
  have hPar : Called G O P D S M q.2 := hJ q hqMem hqTrue
  exact assumesBody_sound hO hty hS hP hE hwf hcalls hK hPar hass

theorem failsAtTermsIn_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel} (hC : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {pool : List SmtTerm} {u : SmtTerm}
    (hmem : u ∈ failsAtTermsIn p D S J K pool) :
    __smtx_model_eval M u = SmtValue.Boolean true := by
  simp only [failsAtTermsIn, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at hmem
  obtain ⟨c, ⟨_, _, hfails⟩, rfl⟩ := hmem
  have hf := failsAt_sound hO hTW hty hS hP hEnv hC hJ hK hfails
  simp [__smtx_model_eval, hf]; rfl

private theorem lookup_zip_eq_eval {M : SmtModel} {D : List Data} {y : Id} {v : Value}
    {c : SmtTerm} (hc : __smtx_model_eval M c = trV D v) :
    ∀ (xs : List Id) (us : List SmtTerm) (vs : List Value),
      us.length = xs.length →
      us.map (__smtx_model_eval M) = vs.map (trV D) →
      ∀ z w, (xs.zip vs ++ [(y, v)]).lookup z = some w →
        ∃ u, (xs.zip us ++ [(y, c)]).lookup z = some u ∧ __smtx_model_eval M u = trV D w
  | [], [], [], _, _, z, w, hlu => by
    simp only [List.zip_nil_left, List.nil_append, List.lookup_cons] at hlu ⊢
    by_cases hzy : (z == y) = true
    · simp only [hzy] at hlu ⊢
      cases hlu
      exact ⟨c, rfl, hc⟩
    · simp [hzy] at hlu
  | x :: xs, u :: us, v0 :: vs, hlen, hmap, z, w, hlu => by
    simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons] at hlu ⊢
    simp only [List.map_cons, List.cons.injEq] at hmap
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true] at hlu ⊢
      cases hlu
      exact ⟨u, rfl, hmap.1⟩
    · simp only [beq_false_of_ne hzx] at hlu ⊢
      exact lookup_zip_eq_eval hc xs us vs (by simpa using hlen) hmap.2 z w hlu
  | [], _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, hmap, _, _, _ => by simp at hmap

theorem rrEqDirectClauses_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Rr : List ResultRef} (hRr : RrOk G O P D S Rr)
    (hNA : Rr ≠ [] → NoApp S) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {p : Paths} {M : SmtModel} (hC : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {pool : List SmtTerm} {ψ : SmtTerm}
    (hmem : ψ ∈ rrEqDirectClauses p J Rr K pool) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [rrEqDirectClauses] at hmem
  have hmem' := List.mem_eraseDups.mp hmem
  simp only [List.mem_flatMap] at hmem'
  obtain ⟨e, heRr, hbranch⟩ := hmem'
  split at hbranch
  · next hguard =>
    simp only [List.mem_filterMap] at hbranch
    obtain ⟨c, _, hc⟩ := hbranch
    by_cases hcond : ((match smtHead c with
        | .UConst f _ => decide (f = nm e.g)
        | _ => false) &&
        decide ((smtArgs c).length = e.xs.length) &&
        reachedByEq p.eqs p.base p.alls J K c) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hhead, hlenXs⟩, hreach⟩ := hcond
      have hCalled := called_of_reachedByEq hO hTW hty hS hP hEnv hC hJ hK hreach
      obtain ⟨s, hs, us, vs, hcEq, hus, hvs, n, v, hres⟩ := hCalled
      have hUsArgs : smtArgs c = us := by
        rw [hcEq, smtArgs_spine]; rfl
      have hHeadS : smtHead c = .UConst (nm s.name) (s.toDef D).ty := by
        rw [hcEq, smtHead_spine]; rfl
      rw [hHeadS] at hhead
      have hsName : s.name = e.g := nm_inj (by simpa [decide_eq_true_eq] using hhead)
      have hNoApp := hNA (List.ne_nil_of_mem heRr) s hs
      rcases hres with ⟨hsProp, hfcall⟩ | ⟨happ, _⟩
      · have hfc : fcall G O P n e.g [] [] vs = .Ok v := by rwa [← hsName]
        have hlenVs : vs.length = e.xs.length := by
          have h1 : us.length = vs.length := by
            have := congrArg List.length hus
            simpa using this
          have h2 : us.length = e.xs.length := hUsArgs ▸ hlenXs
          omega
        have hpe := hRr e heRr s hs hsName n vs v hvs hfc hlenVs
        rw [Option.isNone_iff_eq_none.mp hguard] at hpe
        dsimp only at hpe
        have hcVal : __smtx_model_eval M c = trV D v := by
          have happ := (hC.calls n).sres hs hvs (.inl ⟨hsProp, hfcall⟩)
          have hsp := eval_spine M (.UConst (nm s.name) (s.toDef D).ty) us rfl
          rw [← hcEq] at hsp
          rw [hsp, hus]
          exact happ
        have hσ : ∀ z w, (e.xs.zip vs ++ [(e.y, v)]).lookup z = some w →
            ∃ u, (e.xs.zip (smtArgs c) ++ [(e.y, c)]).lookup z = some u ∧
              __smtx_model_eval M u = trV D w :=
          lookup_zip_eq_eval hcVal e.xs (smtArgs c) vs hlenXs (by rw [hUsArgs]; exact hus)
        have hEv := eval_trP hσ e.p hpe
        simpa [trV] using hEv
      · simp [hNoApp] at happ
    · simp [hcond] at hc
  · cases hbranch

theorem rrFactsUnder_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Rr : List ResultRef} (hRr : RrOk G O P D S Rr)
    (hNA : Rr ≠ [] → NoApp S) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {p : Paths} {M : SmtModel} (hC : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {gTop : SmtTerm} (hg : __smtx_model_eval M gTop = SmtValue.Boolean true)
    {pool : List SmtTerm} {ψ : SmtTerm} (hmem : ψ ∈ rrFactsUnder p D S J Rr K gTop pool) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [rrFactsUnder] at hmem
  rcases List.mem_append.mp (List.mem_eraseDups.mp hmem) with h1 | h2
  · have href := (List.mem_filter.mp h1).2
    have himp := refined_sound hO hTW hty hS hP hNA hEnv hC hJ hRr href
    simp only [Paths.refined, Bool.and_eq_true, decide_eq_true_eq] at href
    obtain ⟨⟨_, hψTy⟩, _⟩ := href
    obtain ⟨b, hb⟩ := Inox.Extend.eval_bool hty hC.wf hψTy
    cases b with
    | true => exact hb
    | false =>
      have hfalse : __smtx_model_eval M (gTop.imp ψ) = SmtValue.Boolean false := by
        simp only [__smtx_model_eval, hg, hb]; rfl
      rw [hfalse] at himp
      cases himp
  · exact rrEqDirectClauses_sound hO hTW hty hS hP hRr hNA hEnv hC hJ hK h2

theorem raFactsUnder_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Ra : List AppRef} {Γ : List (Id × Ty)}
    {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hC : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hRa : RaOk G O P D S env Ra) {gTop : SmtTerm}
    (hg : __smtx_model_eval M gTop = SmtValue.Boolean true) {ψ : SmtTerm}
    (hmem : ψ ∈ raFactsUnder p D S Γ J Ra gTop) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  have href := (List.mem_filter.mp hmem).2
  have himp := refinedA_sound hO hTW hty hS hP hEnv hC hJ hRa href
  simp only [Paths.refinedA, Bool.and_eq_true, decide_eq_true_eq] at href
  obtain ⟨⟨_, hψTy⟩, _⟩ := href
  obtain ⟨b, hb⟩ := Inox.Extend.eval_bool hty hC.wf hψTy
  cases b with
  | true => exact hb
  | false =>
    have hfalse : __smtx_model_eval M (gTop.imp ψ) = SmtValue.Boolean false := by
      simp only [__smtx_model_eval, hg, hb]; rfl
    rw [hfalse] at himp
    cases himp

private theorem eval_of_foldedE_intended {G : Graph} {O : Oracle} {P : Program}
    (hO : O.Sound) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env (pathsI r) M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {q : Term × SmtTerm × Term} (hq : q ∈ foldedE r) :
    __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2.1 := by
  unfold foldedE at hq
  dsimp only at hq
  split at hq
  · cases hq
  · have hR : realFreeB (dataOf r) = true := by
      cases h : realFreeB (dataOf r) <;> simp_all
    simp only [List.mem_flatMap] at hq
    obtain ⟨⟨defs, cs⟩, _, hq⟩ := hq
    dsimp only at hq
    split at hq
    · cases hq
    · simp only [List.mem_map, List.mem_filter] at hq
      obtain ⟨c', ⟨_, hnb⟩, rfl⟩ := hq
      refine (eval_subst2 ?_ hnb).symm
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
        obtain ⟨d, hd, hf⟩ := List.mem_filterMap.mp hf
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact foldOf_sound hO hty hS hP hE hR hM hf (hsat.2 d (hsub hd.2))
      · obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp hb
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))

theorem pathContextClauses_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    {Rf : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqsP extra fe)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {invs : List (Id × Id)} (hInvs : AdtInvsOk G O P D S invs)
    {M : SmtModel} (hC : Ctx G O P D S Γ env (pathsI r) M)
    (hJ : Inv G O P D S M (callsI r))
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {seeds : List SmtTerm}
    {u : SmtTerm}
    (hu : u ∈ pathContextClauses r Rf Rr typed Ra invs K seeds) :
    noBinder u = true ∧ __smtx_model_eval M u = SmtValue.Boolean true := by
  simp only [pathContextClauses] at hu
  have hu' := List.mem_filter.mp (List.mem_eraseDups.mp hu)
  refine ⟨hu'.2, ?_⟩
  have hm := hu'.1
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · rcases List.mem_append.mp hm with hm | hm
              · rcases List.mem_append.mp hm with hm | hm
                · rcases List.mem_append.mp hm with hm | hm
                  · exact eval_baseCtx hsat hsub u (List.mem_filter.mp hm).1
                  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
                    exact hC.defs d hd
                · rcases List.mem_append.mp (List.mem_filter.mp hm).1 with hsub' | hfold
                  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hsub'
                    simp only [__smtx_model_eval, eval_of_substituted hty hsub hsat hq]
                    exact eval_eq_self _
                  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hfold
                    have hqEq : __smtx_model_eval M (__eo_to_smt q.1) =
                        __smtx_model_eval M q.2.1 := by
                      subst hDr hSr
                      exact eval_of_foldedE_intended hO hty hS hP hEB hC hsub hsat hq
                    simp only [__smtx_model_eval, hqEq]
                    exact eval_eq_self _
              · simp only [List.mem_filterMap, List.mem_filter,
                  List.mem_eraseDups] at hm
                obtain ⟨c, ⟨_, hreach⟩, hinst⟩ := hm
                have hCalled := called_of_reachedByEq hO hTW hty hS hP hEnv hC hJ hK hreach
                exact eqInstOfCall?_sound hO hty hS hP hE hC.wf hC.calls hCalled hinst
            · subst hDr hSr hΓr
              exact assumeQueryFactsUnder_sound hO hty hS hP hEnv hC.wf hC.calls hC.vars hqs hK hm
          · subst hDr hSr
            exact assumeBodyFactsUnder_sound hO hty hS hP hEB hC.wf hC.calls hJ hK hm
        · subst hDr hSr hΓr
          exact failsAtTermsIn_sound hO hTW hty hS hP hEnv hC hJ hK hm
      · subst hDr hSr hΓr
        exact adtFactsUnder_sound hO hTW hty hS hP hEnv hpw hEB hbound hAdt hInvs
          hC.wf hC.calls hC.vars hK hm
    · subst hDr hSr hΓr
      exact rrFactsUnder_sound hO hTW hty hS hP hRr hNA hEnv hC hJ hK (litsTerm_eval_true hK) hm
  · subst hDr hSr hΓr
    exact raFactsUnder_sound hO hTW hty hS hP hEnv hC hJ hRa (litsTerm_eval_true hK) hm

theorem false_of_clashKB {M : SmtModel} {K : List (SmtTerm × Bool)}
    (hK : KSound M K) (hclash : clashKB K = true) : False := by
  simp only [clashKB, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at hclash
  rcases hclash with (⟨⟨u, b⟩, hmem1, hmem2⟩ | hf) | ht
  · have h1 := hK _ hmem1
    have h2 := hK _ hmem2
    cases b <;> simp [h1] at h2
  · have h := hK _ hf
    simp [__smtx_model_eval] at h
  · have h := hK _ ht
    simp [__smtx_model_eval] at h

theorem false_of_unreachWithCtxB (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} (hC : ∀ u ∈ C, __smtx_model_eval M u = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    (hunr : unreachWithCtxB C K = true) : False := by
  simp only [unreachWithCtxB, Bool.or_eq_true] at hunr
  rcases hunr with hcl | hent
  · exact false_of_clashKB hK hcl
  · have hF := entailedBy_sound (eqs := []) (C := C) (φ := .Boolean false)
      hty (fun _ h => by cases h) hwf hC hK hent
    simp [__smtx_model_eval] at hF

theorem goalWithCtxB_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} (hC : ∀ u ∈ C, __smtx_model_eval M u = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {ψ : SmtTerm}
    (hg : goalWithCtxB C K ψ = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [goalWithCtxB, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hg
  rcases hg with (((hunr | hkn) | hmem) | hent) | heq
  · exact absurd (false_of_unreachWithCtxB hty hwf hC hK hunr) id
  · exact hK _ (known_mem hkn)
  · exact hC _ hmem
  · exact entailedBy_sound (eqs := []) (C := C) hty (fun _ h => by cases h) hwf hC hK hent
  · split at heq
    · next a b =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.contains_iff_mem] at heq
      rcases heq with (rfl | ⟨hna, hca⟩) | ⟨hnb, hcb⟩
      · exact eval_eq_self _
      · have hneR := eval_ne_reg_of_nonRegB hty hwf hna
        have hEqAB : __smtx_model_eval M a = __smtx_model_eval M b := by
          rcases hca with hclose | halt
          · exact eval_eq_of_eqClose hK hclose hneR
          · exact eval_eq_of_termEqAltsK hty hwf hK halt hneR
        simp only [__smtx_model_eval, hEqAB]
        exact eval_eq_self _
      · have hneR := eval_ne_reg_of_nonRegB hty hwf hnb
        have hEqBA : __smtx_model_eval M b = __smtx_model_eval M a := by
          rcases hcb with hclose | halt
          · exact eval_eq_of_eqClose hK hclose hneR
          · exact eval_eq_of_termEqAltsK hty hwf hK halt hneR
        simp only [__smtx_model_eval, hEqBA]
        exact eval_eq_self _
    · cases heq

theorem factTermWithFuelB_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    {Rf : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqsP extra fe)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {invs : List (Id × Id)} (hInvs : AdtInvsOk G O P D S invs)
    {M : SmtModel} (hC : Ctx G O P D S Γ env (pathsI r) M)
    (hJ : Inv G O P D S M (callsI r))
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums) :
    ∀ (d : Nat) (gs : List SmtTerm) (ψ : SmtTerm),
      (∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true) →
      factTermWithFuelB r Rf Rr typed Ra invs d gs ψ = true →
      __smtx_model_eval M ψ = SmtValue.Boolean true := by
  have hLeaf : ∀ (gs : List SmtTerm) (ψ : SmtTerm),
      (∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true) →
      leafGoalInPathB r Rf Rr typed Ra invs gs ψ = true →
      __smtx_model_eval M ψ = SmtValue.Boolean true := by
    intro gs ψ hgs hl
    simp only [leafGoalInPathB, Bool.and_eq_true] at hl
    have hK := kSound_closeUnder hty hC (kSound_lits_list hgs)
    have hCtx : ∀ u ∈ pathContextClauses r Rf Rr typed Ra invs
        (closeUnder (pathsI r) (gs.flatMap fun g => Inox.lits g true)) (gs ++ [ψ]),
        __smtx_model_eval M u = SmtValue.Boolean true :=
      fun u hu => (pathContextClauses_sound hO hTW hty hS hP hEnv hDr hSr hΓr hpw
        hE hEB hqs hRr hNA hbound hAdt hRa hInvs hC hJ hsub hsat hK hu).2
    exact goalWithCtxB_sound hty hC.wf hCtx hK hl.2
  have hUnr : ∀ (gs : List SmtTerm),
      (∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true) →
      unreachPathB r Rf Rr typed Ra invs gs = true → False := by
    intro gs hgs hu
    have hK := kSound_closeUnder hty hC (kSound_lits_list hgs)
    have hCtx : ∀ u ∈ pathContextClauses r Rf Rr typed Ra invs
        (closeUnder (pathsI r) (gs.flatMap fun g => Inox.lits g true)) gs,
        __smtx_model_eval M u = SmtValue.Boolean true :=
      fun u hu' => (pathContextClauses_sound hO hTW hty hS hP hEnv hDr hSr hΓr hpw
        hE hEB hqs hRr hNA hbound hAdt hRa hInvs hC hJ hsub hsat hK hu').2
    exact false_of_unreachWithCtxB hty hC.wf hCtx hK hu
  intro d
  induction d with
  | zero => exact hLeaf
  | succ d ih =>
    intro gs ψ hgs hf
    simp only [factTermWithFuelB, Bool.and_eq_true, decide_eq_true_eq] at hf
    rcases hf with ⟨hψTy, hrest⟩
    clear hψTy
    split at hrest
    · next g φ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hgTy, hφTy⟩, hrec⟩ := hrest
      obtain ⟨bg, hbg⟩ := Inox.Extend.eval_bool hty hC.wf hgTy
      cases bg with
      | false =>
        obtain ⟨bφ, hbφ⟩ := Inox.Extend.eval_bool hty hC.wf hφTy
        simp only [__smtx_model_eval, hbg, hbφ]; rfl
      | true =>
        have hgs' : ∀ g' ∈ g :: gs, __smtx_model_eval M g' = SmtValue.Boolean true := by
          intro g' hg'
          rcases List.mem_cons.mp hg' with rfl | hmem
          · exact hbg
          · exact hgs g' hmem
        have hφ := ih (g :: gs) φ hgs' hrec
        simp only [__smtx_model_eval, hbg, hφ]; rfl
    · next g φ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hgTy, hφTy⟩, hrec⟩ := hrest
      obtain ⟨bg, hbg⟩ := Inox.Extend.eval_bool hty hC.wf hgTy
      cases bg with
      | false =>
        obtain ⟨bφ, hbφ⟩ := Inox.Extend.eval_bool hty hC.wf hφTy
        simp only [__smtx_model_eval, hbg, hbφ]; rfl
      | true =>
        have hgs' : ∀ g' ∈ g :: gs, __smtx_model_eval M g' = SmtValue.Boolean true := by
          intro g' hg'
          rcases List.mem_cons.mp hg' with rfl | hmem
          · exact hbg
          · exact hgs g' hmem
        have hφ := ih (g :: gs) φ hgs' hrec
        simp only [__smtx_model_eval, hbg, hφ]; rfl
    · next a b =>
      simp only [Bool.and_eq_true] at hrest
      have ha := ih gs a hgs hrest.1
      have hb := ih gs b hgs hrest.2
      simp only [__smtx_model_eval, ha, hb]; rfl
    · next g =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrest
      rcases hrest with ⟨hgTy, hun⟩ | hleaf
      · obtain ⟨bg, hbg⟩ := Inox.Extend.eval_bool hty hC.wf hgTy
        cases bg with
        | false => simp only [__smtx_model_eval, hbg]; rfl
        | true =>
          exfalso
          refine hUnr (g :: gs) (fun g' hg' => ?_) hun
          rcases List.mem_cons.mp hg' with rfl | hmem
          · exact hbg
          · exact hgs g' hmem
      · exact hLeaf gs (.not g) hgs hleaf
    · exact hLeaf gs _ hgs hrest

theorem factTermB_sound {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    {Rf : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqsP extra fe)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {invs : List (Id × Id)} (hInvs : AdtInvsOk G O P D S invs)
    {M : SmtModel} (hC : Ctx G O P D S Γ env (pathsI r) M)
    (hJ : Inv G O P D S M (callsI r))
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {ψ : SmtTerm} (hf : factTermB r Rf Rr typed Ra invs ψ = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true :=
  factTermWithFuelB_sound hO hTW hty hS hP hEnv hDr hSr hΓr hpw hE hEB hqs hRr hNA
    hbound hAdt hRa hInvs hC hJ hsub hsat 16 [] ψ (fun _ h => by cases h) hf

end AssumUnreachUnintProofs

end AssumUnreachUnintRules

/-! ## Part 3: Compositional checkers and top-level refutation theorems -/

section Composition

/-- Top-level computable `Bool` fact recognizer parameterized by external ADT invariant hints
`invs : List (Id × Id)`. -/
def factRulesWithB (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (invs : List (Id × Id)) (t : Term) : Bool :=
  factTermB r Rf Rr typed Ra invs (__eo_to_smt t)

/-- Top-level computable `Bool` fact recognizer covering guarded ADT invariants, constructor field
refinements, unreachable/contradictory paths, assumptions, root facts, and uninterpreted calls. -/
def factRulesB (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (t : Term) : Bool :=
  factRulesWithB r Rf Rr typed Ra [] t

/-- Joint coverage predicate composing `coveredITX` and `factRulesWithB`. -/
def coveredFactRulesWith (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (invs : List (Id × Id)) (X : List SmtTerm)
    (t : Term) : Bool :=
  coveredITX r Rf Rr typed Ra X t || factRulesWithB r Rf Rr typed Ra invs t

/-- Joint coverage predicate composing `coveredIT` and `factRulesB`. -/
def coveredFactRules (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (t : Term) : Bool :=
  coveredFactRulesWith r Rf Rr typed Ra [] [] t

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

/-- Soundness of `factRulesWithB` in `Intended G O P D S Γ env r`. -/
theorem holds_factRulesWithB {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {invs : List (Id × Id)} (hInvs : AdtInvsOk G O P D S invs)
    {t : Term} (hf : factRulesWithB r Rf Rr typed Ra invs t = true)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  have hnd : (targetsOf r.fresh).Nodup := by
    simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact hin.1
  have hC := ctx_intended hM hnd hsub hsat hbase hE halls
  have hJ := inv_intended hM
  exact factTermB_sound hO hTW hty hS hP hEnv hDr hSr hΓr hpw hE hEB hqs hRr hNA
    hbound hAdt hRa hInvs hC hJ hsub hsat hf

/-- Soundness of `factRulesB` in `Intended G O P D S Γ env r`. -/
theorem holds_factRulesB {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {t : Term} (hf : factRulesB r Rf Rr typed Ra t = true)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t :=
  holds_factRulesWithB hO hTW hty hS hP hEnv hin hDr hSr hΓr hbase hE hEB halls hpw
    hqs hRr hNA hbound hAdt hRa (fun _ _ h => by cases h) hf hsub

/-- Refutation theorem composing `coveredITX` and `factRulesWithB` cleanly with
`Inox.Rules.no_agreeing_model_of_rulesITK`. -/
theorem no_agreeing_model_of_rulesFactRulesWith (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {invs : List (Id × Id)} (hInvs : AdtInvsOk G O P D S invs)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (coveredFactRulesWith r Rf Rr typed Ra invs X) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base := by
  have hfacts0 : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (coveredFactRulesWith r Rf Rr typed Ra invs X) (extend r.base r.fresh ++ []) r.facts := by
    simpa using hfacts
  have hfactsW := Inox.Justified.factsHoldExcept_weaken (L := r.facts)
    (cov1 := coveredITX r Rf Rr typed Ra X)
    (cov2 := coveredFactRulesWith r Rf Rr typed Ra invs X)
    (fun t ht => by
      simp only [coveredFactRulesWith, Bool.or_eq_true] at ht
      rcases ht with hc | hf
      · exact Or.inl hc
      · refine Or.inr fun assums hass => ?_
        have hsub : extend r.base r.fresh ⊆ assums := fun a ha =>
          hass a (List.mem_append_left _ ha)
        have hH := holds_factRulesWithB hO hTW hty hS hP hEnv hin hDr hSr hΓr hbase hE hEB
          halls hpw hqs hRr hNA hbound hAdt hRa hInvs hf hsub
        exact fun M hM hsat => hH M hM.1 hsat)
    [] r.facts rfl hfacts0
  have hfacts' : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (coveredITX r Rf Rr typed Ra X) (extend r.base r.fresh) r.facts := by
    simpa using hfactsW
  exact no_agreeing_model_of_rulesITK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart
    hin hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hRr hNA htys hbound hAdt hRa hK hX hfacts'

/-- Top-level refutation theorem composing `coveredIT` and `factRulesB` cleanly with
`Inox.Rules.no_agreeing_model_of_rulesITK`. -/
theorem no_agreeing_model_of_rulesFactRules (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r)
      (coveredFactRules r Rf Rr typed Ra) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := fun M hA =>
  no_agreeing_model_of_rulesFactRulesWith sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust
    hapart hin hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hRr hNA htys hbound hAdt hRa
    (invs := []) (fun _ _ h => by cases h)
    (K := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (X := [])
    (fun _ _ _ _ c hc => by simp at hc)
    (factsHoldExcept_mono (fun M hM => hM.1) (fun _ h => h) hfacts) M hA trivial

end Composition

end Inox.Rules



