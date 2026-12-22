/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Equality
import Inox.Rules.Kinds

/-!
# Soundness of the equality rule checks in the intended model

Decidable recognizers for `Symmetry`, `Transitivity`, and `Reflexivity` clauses in the intended
model (`pathsI` / `callsI`), proved sound under `EqLaws` using `Inox/Rules/Equality.lean`.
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

section EqualityCheck

/-- Decomposes an implication `.imp p q` into `(p, q)`. -/
def asImp : SmtTerm → Option (SmtTerm × SmtTerm)
  | .imp p q => some (p, q)
  | _ => none

theorem asImp_eq {t p q : SmtTerm} (h : asImp t = some (p, q)) : t = .imp p q := by
  unfold asImp at h
  split at h <;> cases h
  rfl

/-- Decomposes an equality `.eq x y` into `(x, y)`. -/
def asEq : SmtTerm → Option (SmtTerm × SmtTerm)
  | .eq x y => some (x, y)
  | _ => none

theorem asEq_eq {t x y : SmtTerm} (h : asEq t = some (x, y)) : t = .eq x y := by
  unfold asEq at h
  split at h <;> cases h
  rfl

/-- Decomposes a binary call `spine (.UConst a A) [u1, u2]` into `(a, A, u1, u2)`. -/
def eqCallArgs : SmtTerm → Option (native_String × SmtType × SmtTerm × SmtTerm)
  | .Apply (.Apply (.UConst a A) u1) u2 => some (a, A, u1, u2)
  | _ => none

theorem eqCallArgs_eq {t : SmtTerm} {a : native_String} {A : SmtType} {u1 u2 : SmtTerm}
    (h : eqCallArgs t = some (a, A, u1, u2)) :
    t = spine (.UConst a A) [u1, u2] := by
  unfold eqCallArgs at h
  split at h <;> cases h
  rfl

/-- Checks that `a` is the SMT name of one of the equality symbols in `eqs`. -/
def eqSigIn (eqs : List Id) (a : native_String) : Bool :=
  eqs.any fun id => decide (nm id = a)

theorem eqName_of_eqSigIn {S : List Sig} {eqs : List Id} {a : native_String}
    (h : eqSigIn eqs a = true) :
    ∀ s ∈ S, nm s.name = a → s.name ∈ eqs := by
  obtain ⟨id, hid, heq⟩ := List.any_eq_true.mp h
  intro s _ ha
  have hsid : s.name = id := nm_inj (ha.trans (of_decide_eq_true heq).symm)
  subst hsid
  exact hid

/-- Checks whether `call` is called whenever `q` holds: either `(q, call)` is in `J` directly, or
`call` is reached under `p.under q`. -/
def callReached (p : Paths) (J : List (SmtTerm × SmtTerm)) (q call : SmtTerm) : Bool :=
  J.contains (q, call) || reachedBy p.eqs p.base p.alls J (p.under q) call

/-- A `Symmetry` clause `(=> q (= (eq u1 u2) (eq u2 u1)))` where `eq` is in `eqs` and either
`(eq u1 u2)` or `(eq u2 u1)` is reached under `q`. -/
def symmetryBP (p : Paths) (J : List (SmtTerm × SmtTerm)) (eqs : List Id) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (q, conc) =>
    match asEq conc with
    | some (lhs, rhs) =>
      match eqCallArgs lhs with
      | some (a, A, u1, u2) =>
        decide (rhs = spine (.UConst a A) [u2, u1]) &&
        eqSigIn eqs a &&
        (callReached p J q lhs || callReached p J q rhs)
      | none => false
    | none => false
  | none => false

/-- `symmetryBP` at `pathsI r` and `callsI r`. -/
def symmetryB (r : TermSteps) (eqs : List Id) (t : Term) : Bool :=
  symmetryBP (pathsI r) (callsI r) eqs t

/-- A `Transitivity` clause `(=> prem (eq u1 u3))` where `eq` is in `eqs` and `p.under prem`
makes `(eq u1 u2)` and `(eq u2 u3)` true and called for some `u2`. -/
def transitivityBP (p : Paths) (J : List (SmtTerm × SmtTerm)) (eqs : List Id) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, rhs) =>
    match eqCallArgs rhs with
    | some (a, A, u1, u3) =>
      let K := p.under prem
      eqSigIn eqs a &&
      K.any fun kb =>
        kb.2 &&
        match eqCallArgs kb.1 with
        | some (a', A', u1', u2) =>
          let e12 := spine (.UConst a A) [u1, u2]
          let e23 := spine (.UConst a A) [u2, u3]
          decide (a' = a ∧ A' = A ∧ u1' = u1) &&
          K.contains (e23, true) &&
          (callReached p J prem e12 || callReached p J prem (spine (.UConst a A) [u2, u1])) &&
          (callReached p J prem e23 || callReached p J prem (spine (.UConst a A) [u3, u2]))
        | none => false
    | none => false
  | none => false

/-- `transitivityBP` at `pathsI r` and `callsI r`. -/
def transitivityB (r : TermSteps) (eqs : List Id) (t : Term) : Bool :=
  transitivityBP (pathsI r) (callsI r) eqs t

/-- A `Reflexivity` clause `(=> prem (eq u1 u2))` where `eq` is in `eqs`, `prem` equates `u1` and
`u2`, and `(eq u1 u2)` (or `(eq u2 u1)`) is reached under `prem`. -/
def reflexivityBP (p : Paths) (J : List (SmtTerm × SmtTerm)) (eqs : List Id) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, rhs) =>
    match eqCallArgs rhs with
    | some (a, A, u1, u2) =>
      let K := p.under prem
      eqSigIn eqs a &&
      (decide (u1 = u2) || K.contains (.eq u1 u2, true) || K.contains (.eq u2 u1, true)) &&
      (callReached p J prem rhs || callReached p J prem (spine (.UConst a A) [u2, u1]))
    | none => false
  | none => false

/-- `reflexivityBP` at `pathsI r` and `callsI r`. -/
def reflexivityB (r : TermSteps) (eqs : List Id) (t : Term) : Bool :=
  reflexivityBP (pathsI r) (callsI r) eqs t

/-- Combined equality clause check in the intended model (`Symmetry`, `Transitivity`, `Reflexivity`). -/
def equalityI (r : TermSteps) (eqs : List Id) (t : Term) : Bool :=
  symmetryB r eqs t || transitivityB r eqs t || reflexivityB r eqs t

section Soundness

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

private theorem eval_imp_of (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {p q : SmtTerm}
    (hbool : __smtx_typeof (.imp p q) = SmtType.Bool)
    (hpq : __smtx_model_eval M p = SmtValue.Boolean true →
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.imp p q) = SmtValue.Boolean true := by
  have ⟨hp, hq⟩ := typeof_imp_bool hbool
  obtain ⟨bp, hbp⟩ := eval_bool hty hwf hp
  cases bp
  · obtain ⟨bq, hbq⟩ := eval_bool hty hwf hq
    cases bq <;> simp [__smtx_model_eval, hbp, hbq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, SmtEval.native_not, SmtEval.native_or]
  · rw [__smtx_model_eval, hpq hbp]
    exact eval_imp_true hty hwf hp

private theorem kSound_under_prem (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env} {p : Paths}
    {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {q : SmtTerm}
    (hq : __smtx_model_eval M q = SmtValue.Boolean true) :
    KSound M (p.under q) :=
  kSound_under hty hctx.wf
    (kSound_append (kSound_closeK hctx.close (p.defs.length + p.ones.length) (lits_sound q true hq))
      hctx.known)

private theorem called_of_callReached (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) (hJ : Inv G O P D S M J) {q call : SmtTerm}
    (hq : __smtx_model_eval M q = SmtValue.Boolean true)
    (h : callReached p J q call = true) :
    Called G O P D S M call := by
  simp only [callReached, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact hJ (q, call) h hq
  · exact called_of_reachedBy hO hTW hty hS hP hEnv hctx hJ (kSound_under_prem hty hctx hq) h

private theorem called_swap {M : SmtModel} {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {a : native_String} {A : SmtType} {u1 u2 : SmtTerm}
    (hname : ∀ s ∈ S, nm s.name = a → s.name ∈ eqs)
    (h : Called G O P D S M (spine (.UConst a A) [u2, u1])) :
    Called G O P D S M (spine (.UConst a A) [u1, u2]) := by
  obtain ⟨s, hs, rfl, rfl, x, y, h2, h1, hvs, n, v, hres⟩ := called2 h
  have hseq : s.name ∈ eqs := hname s hs rfl
  obtain ⟨T, hT⟩ := hlaws.params s hs hseq
  rw [hT] at hvs
  obtain ⟨hx, hy⟩ := hasV_two hvs
  obtain ⟨m, hm⟩ := hlaws.symm s hs hseq T n x y v hT hx hy hres
  exact ⟨s, hs, [u1, u2], [y, x], rfl, by simp [h1, h2],
    by rw [hT]; exact .cons hy (.cons hx .nil), m, v, hm⟩

private theorem holds_symmetryBP (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {M : SmtModel} (hcalls : ∀ m, CallsOk G O P D S m M)
    (hctx : Ctx G O P D S Γ env p M) (hJ : Inv G O P D S M J)
    {t : Term} (h : symmetryBP p J eqs t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [symmetryBP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some qp =>
    rcases qp with ⟨q, conc⟩
    simp only [himp] at h
    cases heqc : asEq conc with
    | none => simp [heqc] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heqc] at h
      cases hargs : eqCallArgs lhs with
      | none => simp [hargs] at h
      | some qa =>
        rcases qa with ⟨a, A, u1, u2⟩
        simp only [hargs, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
        obtain ⟨⟨hrhs, heq⟩, hc⟩ := h
        have hφ := asImp_eq himp
        have hconc := asEq_eq heqc
        have hlhs := eqCallArgs_eq hargs
        have hname := eqName_of_eqSigIn (S := S) heq
        rw [hφ, hconc, hlhs, hrhs] at hbool ⊢
        refine eval_imp_of hty hctx.wf hbool fun hq => ?_
        have hsymm : __smtx_model_eval M (spine (.UConst a A) [u1, u2]) =
            __smtx_model_eval M (spine (.UConst a A) [u2, u1]) := by
          rcases hc with h12 | h21
          · exact symmetry_eval hcalls hlaws hname
              (called_of_callReached hO hTW hty hS hP hEnv hctx hJ hq (hlhs ▸ h12))
          · exact (symmetry_eval hcalls hlaws hname
              (called_of_callReached hO hTW hty hS hP hEnv hctx hJ hq (hrhs ▸ h21))).symm
        simp [__smtx_model_eval, hsymm, eval_eq_refl]

private theorem holds_transitivityBP (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {M : SmtModel} (hcalls : ∀ m, CallsOk G O P D S m M)
    (hctx : Ctx G O P D S Γ env p M) (hJ : Inv G O P D S M J)
    {t : Term} (h : transitivityBP p J eqs t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [transitivityBP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some qp =>
    rcases qp with ⟨prem, rhs⟩
    simp only [himp] at h
    cases hargs : eqCallArgs rhs with
    | none => simp [hargs] at h
    | some qa =>
      rcases qa with ⟨a, A, u1, u3⟩
      simp only [hargs, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨heq, kb, hkb, hmem⟩ := h
      have hφ := asImp_eq himp
      have hrhs := eqCallArgs_eq hargs
      have hname := eqName_of_eqSigIn (S := S) heq
      rcases kb with ⟨k1, k2⟩
      dsimp only at hmem
      obtain ⟨hk2, hmatch⟩ := hmem
      cases hka : eqCallArgs k1 with
      | none => simp [hka] at hmatch
      | some ka =>
        rcases ka with ⟨a', A', u1', u2⟩
        simp only [hka, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
          Bool.or_eq_true] at hmatch
        obtain ⟨⟨⟨⟨ha', hA', hu1'⟩, he23⟩, hc12⟩, hc23⟩ := hmatch
        have hk1 : k1 = spine (.UConst a A) [u1, u2] := by
          rw [eqCallArgs_eq hka, ha', hA', hu1']
        subst hk1 hk2
        rw [hφ, hrhs] at hbool ⊢
        refine eval_imp_of hty hctx.wf hbool fun hprem => ?_
        have hK := kSound_under_prem hty hctx hprem
        have hv12 : __smtx_model_eval M (spine (.UConst a A) [u1, u2]) = SmtValue.Boolean true :=
          hK _ hkb
        have hv23 : __smtx_model_eval M (spine (.UConst a A) [u2, u3]) = SmtValue.Boolean true :=
          hK _ he23
        have hcalled12 : Called G O P D S M (spine (.UConst a A) [u1, u2]) := by
          rcases hc12 with h1 | h2
          · exact called_of_callReached hO hTW hty hS hP hEnv hctx hJ hprem h1
          · exact called_swap hlaws hname (called_of_callReached hO hTW hty hS hP hEnv hctx hJ hprem h2)
        have hcalled23 : Called G O P D S M (spine (.UConst a A) [u2, u3]) := by
          rcases hc23 with h1 | h2
          · exact called_of_callReached hO hTW hty hS hP hEnv hctx hJ hprem h1
          · exact called_swap hlaws hname (called_of_callReached hO hTW hty hS hP hEnv hctx hJ hprem h2)
        exact transitivity_eval hS hcalls hlaws hname hcalled12 hcalled23 hv12 hv23

private theorem holds_reflexivityBP (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {M : SmtModel} (hcalls : ∀ m, CallsOk G O P D S m M)
    (hctx : Ctx G O P D S Γ env p M) (hJ : Inv G O P D S M J)
    {t : Term} (h : reflexivityBP p J eqs t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [reflexivityBP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some qp =>
    rcases qp with ⟨prem, rhs⟩
    simp only [himp] at h
    cases hargs : eqCallArgs rhs with
    | none => simp [hargs] at h
    | some qa =>
      rcases qa with ⟨a, A, u1, u2⟩
      simp only [hargs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.contains_iff_mem] at h
      obtain ⟨⟨heq, heq12⟩, hc⟩ := h
      have hφ := asImp_eq himp
      have hrhs := eqCallArgs_eq hargs
      have hname := eqName_of_eqSigIn (S := S) heq
      rw [hφ, hrhs] at hbool ⊢
      refine eval_imp_of hty hctx.wf hbool fun hprem => ?_
      have hK := kSound_under_prem hty hctx hprem
      have hcalled : Called G O P D S M (spine (.UConst a A) [u1, u2]) := by
        rcases hc with h1 | h2
        · exact called_of_callReached hO hTW hty hS hP hEnv hctx hJ hprem (hrhs ▸ h1)
        · exact called_swap hlaws hname (called_of_callReached hO hTW hty hS hP hEnv hctx hJ hprem h2)
      obtain ⟨s, hs, rfl, rfl, x, y, hx, hy, hvs, _⟩ := called2 hcalled
      have hseq : s.name ∈ eqs := hname s hs rfl
      obtain ⟨T, hT⟩ := hlaws.params s hs hseq
      rw [hT] at hvs
      obtain ⟨hxT, hyT⟩ := hasV_two hvs
      have hu : __smtx_model_eval M u1 = __smtx_model_eval M u2 := by
        rcases heq12 with (hu12 | hmem) | hmem
        · rw [hu12]
        · exact eval_eq_true_eq (hK _ hmem) (by rw [hy]; exact trV_ne_regLanV D y)
        · exact (eval_eq_true_eq (hK _ hmem) (by rw [hx]; exact trV_ne_regLanV D x)).symm
      exact reflexivity_eval hcalls hlaws hs hseq hT hxT hyT hx hy hu

/-- A `Symmetry` fact that `symmetryB` accepts holds in the intended models under `EqLaws`. -/
theorem holds_symmetryB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {t : Term} (h : symmetryB r eqs t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := fun _ hM hsat =>
  holds_symmetryBP hO hTW hty hS hP hEnv hlaws hM.1.1
    (ctx_intended hty hM hnd hsub hsat hbase hE halls)
    (inv_callsI hO hTW hty hS hP hEnv hDr hSr hEB hM (ctx_intended hty hM hnd hsub hsat hbase hE halls)) h

/-- A `Transitivity` fact that `transitivityB` accepts holds in the intended models under `EqLaws`. -/
theorem holds_transitivityB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {t : Term} (h : transitivityB r eqs t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := fun _ hM hsat =>
  holds_transitivityBP hO hTW hty hS hP hEnv hlaws hM.1.1
    (ctx_intended hty hM hnd hsub hsat hbase hE halls)
    (inv_callsI hO hTW hty hS hP hEnv hDr hSr hEB hM (ctx_intended hty hM hnd hsub hsat hbase hE halls)) h

/-- A `Reflexivity` fact that `reflexivityB` accepts holds in the intended models under `EqLaws`. -/
theorem holds_reflexivityB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {t : Term} (h : reflexivityB r eqs t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := fun _ hM hsat =>
  holds_reflexivityBP hO hTW hty hS hP hEnv hlaws hM.1.1
    (ctx_intended hty hM hnd hsub hsat hbase hE halls)
    (inv_callsI hO hTW hty hS hP hEnv hDr hSr hEB hM (ctx_intended hty hM hnd hsub hsat hbase hE halls)) h

/-- An equality fact that `equalityI` accepts holds in the intended models under `EqLaws`. -/
theorem holds_equalityI (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {eqs : List Id} (hlaws : EqLaws G O P D S eqs)
    {t : Term} (h : equalityI r eqs t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  simp only [equalityI, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact holds_symmetryB hO hTW hty hS hP hEnv hDr hSr hnd hbase hE hEB halls hlaws h hsub
  · exact holds_transitivityB hO hTW hty hS hP hEnv hDr hSr hnd hbase hE hEB halls hlaws h hsub
  · exact holds_reflexivityB hO hTW hty hS hP hEnv hDr hSr hnd hbase hE hEB halls hlaws h hsub

end Soundness

end EqualityCheck

end Inox.Rules
