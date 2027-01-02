/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ApplyLams
import all Inox.Semantics

@[expose] public section

/-!
# Evaluation keeps the closures of an oracle that lists the lambdas of the program

`evalAdmits_lamsListed`: evaluation keeps the closures that a sound oracle admits, with distinct evaluation and
well-typed answers, whose lambdas at the program are, as a membership test, those of `lamEntries P`
(`LamsListed`), such as `Oracle.listing`, or an oracle that answers as another about other programs, or lists more
lambdas there, as that of an encoded program does. The interpretations may have quantifiers: their lambdas are then
listed, and declare their types (`InterpsWf`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Equivalent (EV)

variable {O : Oracle} {P : Program}

/-- The lambdas that `O` lists at `P` are, as a membership test, those of the program, with the
types `S` of its uninterpreted functions. -/
def LamsListed (O : Oracle) (P : Program) (S : USig) : Prop :=
  ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true ↔
    ∃ Δ, ctx = lamFrees Δ ps b ∧ (Δ, ps, b) ∈ listedLams P S

/-- The oracle admits the closures of the lambdas of `P` that type check, whatever the other oracle that
says so: those that a sound oracle lists, where these are the lambdas of `P`, and those of pure
lambdas. An oracle that admits every closure does. -/
def _root_.Inox.Semantics.Oracle.AdmitsListed (O : Oracle) (P : Program) : Prop :=
  ∀ (O' : Oracle) (S : USig), O'.SoundRest → LamsListed O' P S → ∀ T v,
    admissible O' P (O'.lambdas P) T v = true → O.admits P (erase T) v = true

theorem _root_.Inox.Semantics.Oracle.AdmitsAll.listed (h : O.AdmitsAll P) : O.AdmitsListed P :=
  fun _ _ _ _ T v _ => h (erase T) v

/-- An oracle that lists the lambdas of `P` admits the closures that check, where it admits what
one that admits those of the lambdas of `P` does. -/
theorem _root_.Inox.Semantics.Oracle.AdmitsListed.checked {O' : Oracle} {S : USig}
    (h : O.AdmitsListed P) (hO : O'.SoundRest) (hLL : LamsListed O' P S)
    (ha : ∀ T v, O.admits P T v = true → O'.admits P T v = true) : O'.AdmitsChecked P :=
  fun T v hv => ha _ _ (h O' S hO hLL T v hv)

theorem lamsListed_listing (P : Program) : LamsListed Oracle.listing P (genSig P) :=
  fun _ _ _ => by rw [show Oracle.listing.lambdas P = lamEntries P from rfl, mem_lamEntries]; rfl

/-- A closure of a lambda of `listedLams P S`, at a context whose types are those of the listed one with
the type parameters replaced as `σ` says, in an environment of admitted values of these types, with
type bindings of declared types that agree with `σ`, is admitted by the oracle. -/
theorem admissible_lamsListed {S : USig}
    (hO : O.SoundRest) (hD : DistinctEv O P) (hLL : LamsListed O P S)
    (hG : GenericWith P S)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Δ0 Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding}
    {vs : List Binding} (hl : (Δ0, ps, b) ∈ listedLams P S) (hC : CtxSubst σ Δ0 Γ)
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ tys)
    (hd : ∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
      declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true)
    (hbd : CtxBound Γ vs (.Lambda ps b)) (hval : CtxVA (.admissible O P) P Γ vs) :
    admissible O P (O.lambdas P) (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true :=
  admissible_of_listed hO hD hGT hb hag hbd hval
    ((hLL _ _ _).2 ⟨Δ0, rfl, hl⟩)
    (progLams_declared hG hl) (declared_env_subst hO hd) (ctx_subst_free hO hag hC ps b)

/-- The closures of the lambdas that an expression comes to are admitted by the oracle, with
captured variables of declared types, where these lambdas are listed at contexts whose types are
those of the listed ones with the type parameters replaced as `σ` says. -/
theorem lams_admitted_lamsListed {S : USig}
    (hO : O.SoundRest) (hD : DistinctEv O P) (hLL : LamsListed O P S)
    (hG : GenericWith P S) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    (hL : ∀ Δ ps b, LamIn P GT σ Γ e Δ ps b →
      ∃ Δ0, (Δ0, ps, b) ∈ listedLams P S ∧ CtxSubst σ Δ0 Δ)
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr} (hm : LamIn P GT σ Γ e Δ ps b) {U : Ty}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Δ) b = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree σ tys)
    (hd : ∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
      declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true)
    (hbd : CtxBound Δ vs (.Lambda ps b)) (hval : CtxVA (.admissible O P) P Δ vs) :
    (∀ x T, ibVarTy Δ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type (pSs P) (erase T) = true) ∧
    admissible O P (O.lambdas P) (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true :=
  let ⟨_, hl, hC⟩ := hL Δ ps b hm
  ⟨ctxDecl_listed hO hG hl hC hag (declared_env_subst hO hd),
    admissible_lamsListed hO hD hLL hG
      hGT hl hC hb hag hd hbd hval⟩

open Classical in
/-- What the lambda of an admissible closure assumes matches what the program does. -/
theorem asmFrom_admissible {S : USig} (hLL : LamsListed O P S) {Ts : List Ty} {U : Ty} {ps : List Param} {b p : Expr}
    {tys : List TypeBinding} {vs : List Binding}
    (h0 : admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) = true)
    (hp : Assumed p b) : AsmFrom P tys p := by
  unfold admissible at h0
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h0
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hev, -, hk⟩ := hg
  obtain ⟨qs, c, tw, vw, pairs, rfl, -, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
  obtain ⟨_, _, _, _, pairs', he, hj, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm hev)
  cases he
  obtain ⟨xs, ys, -, hj, -⟩ := Inox.QEquiv.join_iff.1 hj
  obtain ⟨q, rho, ps', hc, hpq⟩ := assumed_pair hp hj
  simp only [erase] at hk
  rw [value_checks] at hk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
  obtain ⟨-, h | h⟩ := hk
  · rw [not_assumed_of_pure hc] at h
    simp at h
  · obtain ⟨cx0, h⟩ := of_decide_eq_true h
    obtain ⟨Δ0, -, hl⟩ := (hLL _ _ _).1 h.1.1.1.1
    exact ⟨q, tw, rho, ps', progAssumes_listed hl hc, hpq⟩

open Classical in
/-- The closures of the lambdas that evaluating the body of a closure that the oracle
admits comes to, in environments of admitted values that agree with that of the closure outside
the binders that evaluation adds, are admitted, with free variables of declared types. -/
theorem apply_lamsListed {S : USig}
    (hO : O.SoundRest) (hD : DistinctEv O P) (hLL : LamsListed O P S)
    (hG : GenericWith P S)
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param}
    {b : Expr} {tys : List TypeBinding} {vs : List Binding} {U : Ty} (hGT : GTOk P GT)
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hbd : CtxBound Γ vs (.Lambda ps b)) (hval : CtxVA (.admissible O P) P Γ vs)
    (hag : TyAgree σ tys)
    (hadm : Ask.admissible O P (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs))) :
    LamsAt (.admissible O P) P GT σ Γ tys vs ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b := by
  refine ⟨?_, fun Δ p hp => .inr (.inr (asmFrom_admissible hLL hadm hp.assumed))⟩
  have hAC := askChecked_admissible hD
  intro Δ ps2 b2 hin U2 hb2 _ ws hbd2 hval2 hroot
  have h0 : admissible _ _ _ _ _ = true := hadm
  unfold admissible at h0
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h0
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hev, hgt, hk⟩ := hg
  obtain ⟨qs, c, tw, vw, pairs, rfl, hj, hcap⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
  have hGT' := gtOk_of_instances_ok hgt
  have key := fun (cx : List Param) (hbw : CtxBound (ctxL cx) vw (.Lambda qs c))
      (hkw : captured_typed O P gt (O.lambdas P) cx [] vw = true) (u : Ty)
      (hu : type_of P gt (env_subst O tw) (append_params (zip_params (param_ids qs)
        (erase_all (subst_types (env_subst O tw) (param_types qs)))) cx) c = some u) =>
    clo_transport hO hAC hGT hb hbd hval hag hj hcap hgt hbw hkw hu hin hb2 hbd2 hval2 hroot
  have hfin : ∀ {qs2 c2 ws2}, EV (.ClosureV ps2 b2 (.Env tys ws)) (.ClosureV qs2 c2 (.Env tw ws2)) →
      erase_all ((param_types ps2).map (esubst fun x => σ.lookup x)) =
        erase_all ((param_types qs2).map
          (esubst fun x => (ctxL (env_subst O tw)).lookup x)) →
      admissible O P (O.lambdas P) (.FunctionType
        (erase_all ((param_types qs2).map
          (esubst fun x => (ctxL (env_subst O tw)).lookup x))) (erase U2))
        (.ClosureV qs2 c2 (.Env tw ws2)) = true →
      Ask.admissible O P (.FunctionType
        (erase_all ((param_types ps2).map (esubst fun x => σ.lookup x))) (erase U2))
        (.ClosureV ps2 b2 (.Env tys ws)) := fun hev2 hpe hw => by
    show admissible _ _ _ _ _ = true
    rw [Inox.QEquiv.admissible_ev P _ _ hev2, hpe]
    exact hw
  simp only [erase] at hk
  rw [value_checks] at hk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
  obtain ⟨-, h | h⟩ := hk
  · -- a closure of a pure lambda, without type bindings
    obtain ⟨⟨⟨hpu, -⟩, hntb⟩, hc⟩ := h
    obtain ⟨cx, hc⟩ := of_decide_eq_true hc
    obtain ⟨⟨⟨⟨hb0, hcv⟩, -⟩, hkw⟩, hu⟩ := hc
    cases tw with
    | cons _ _ => simp [no_type_bindings] at hntb
    | nil =>
    simp only [is_type] at hu
    split at hu
    · rename_i u hu'
      obtain ⟨Δ2, qs2, c2, ws2, hin2, htc, hev2, hpe, hbw2, hvw2, hdc⟩ :=
        key cx (ctxBound_of hb0 hcv) hkw u hu'
      obtain ⟨hpc, hpd⟩ := pure_lamIn hin2 hpu
      have hDF := declFree_lamIn hin2 (tcE_of_type_of hu')
      have hw := admissible_of_clo hD hO hGT' htc (tyAgree_env_subst hO []) hpc
        (reads_declared_of_declared hpd) hbw2 hDF hvw2
      exact .inl (hfin hev2 hpe hw)
    · cases hu
  · -- a closure of a listed lambda
    obtain ⟨cx0, hc⟩ := of_decide_eq_true h
    obtain ⟨⟨⟨⟨hmem, hd⟩, hs⟩, ⟨hb0, hcv⟩, hkw⟩, hu⟩ := hc
    simp only [is_type] at hu
    split at hu
    · rename_i u hu'
      obtain ⟨Δ2, qs2, c2, ws2, hin2, htc, hev2, hpe, hbw2, hvw2, hdc⟩ :=
        key _ (ctxBound_of hb0 hcv) hkw u hu'
      rw [hLL] at hmem
      obtain ⟨Δ0, rfl, hl⟩ := hmem
      obtain ⟨Δ1, hl1, hC1⟩ := lamIn_listed hO hG hGT' hl
        (ctxSubst_body _ qs _) hin2
      have hag' := tyAgree_env_subst hO tw
      have hw := admissible_of_listed hO hD hGT' htc hag' hbw2 hvw2
        ((hLL _ _ _).2 ⟨Δ1, rfl, hl1⟩) (progLams_declared hG hl1)
        hs (ctx_subst_free hO hag' hC1 qs2 c2)
      exact .inl (hfin hev2 hpe hw)
    · cases hu

/-- Evaluation keeps the closures that the oracle admits, for a program whose bodies type
check generically, whose type check is closed, and whose interpretations declare the types of their lambdas:
the oracle lists the lambdas of those that are not pure. -/
theorem evalAdmits_lamsListed {S : USig}
    (hO : O.SoundRest) (hD : DistinctEv O P) (hLL : LamsListed O P S)
    (hG : GenericWith P S) (hcl : closedTC P = true) (hIP : InterpsWf P) :
    EvalAdmits (.admissible O P) P where
  apply hGT hb hbd hval hag hA := apply_lamsListed hO hD hLL hG hGT hb hbd hval hag (CloAsk.admissible hA)
  call hGT _ hq _ hg _ _ _ _ _ _ hf := ⟨fun _ _ _ hm _ hU _ _ hag hT hbd hval =>
    let ⟨_, ha⟩ := lams_admitted_lamsListed hO hD hLL hG
      hGT (call_lams_admitted hG hcl hGT hq hg hf) hm hU hag hT.2
      hbd hval
    .inl ha, fun _ _ hp tys => .inr (.inr (ProgAssumes.from (.inl
      ⟨_, _, _, _, _, _, lookup_fun_mem' hf, hp.assumed⟩) tys))⟩
  interp {GT} hGT q hq f hf f' us qs pts r body hl := by
    cases hp : pure_expr (pSs P) body with
    | true => exact interp_lamsOk_pure hO hD hGT hq hf hl hp
    | false =>
      refine ⟨?_, fun Δ p h tys => .inr (.inr (ProgAssumes.from (.inr
        ⟨_, _, _, _, _, _, lookup_interpretation_mem' hl, h.assumed⟩) tys))⟩
      intro Δ ps b hm U hU tys vs hag hT hbd hval
      exact .inl (lams_admitted_lamsListed hO hD hLL hG hGT (interp_lams_admitted hG hcl hIP hGT hq hf hl hp) hm hU
        hag hT.2 hbd hval).2


end Inox.Joined
