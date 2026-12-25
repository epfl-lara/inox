/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.DeclaredChecks
public import Inox.TypeOfDeclared
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.EvalAdmitted
public import Inox.Joined.KeptAdmitted
public import Inox.Joined.ProgramLams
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
# Closures of listed lambdas are admitted

A closure of a lambda that the oracle lists, in an environment of admitted values of the types of
its context, with type bindings of declared types, is admissible (`admissible_of_listed`). For the
oracle `Oracle.listing`, the lambdas that the bodies of a program come to are listed, in contexts
whose types are those of the instance (`admitted_listing`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program}

/-- The type bindings of declared types give a declared substitution. -/
theorem declared_env_subst (hO : O.SoundRest) : ∀ {tys : List TypeBinding},
    (∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
      declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true) →
    declared_params (pSs P) (env_subst O tys) = true
  | [], _ => by simp [env_subst, declared_params]
  | .TypeBinding x u uenv :: rest, h => by
    simp only [env_subst, declared_params, Bool.and_eq_true]
    refine ⟨?_, declared_env_subst hO fun y v venv hm => h y v venv (.tail _ hm)⟩
    rw [Intended.soundRest_resolve_eq hO]
    exact Inox.Encoded.declared_of_erase _ (h x u uenv (.head _))


theorem declared_ctx_type {ss : List ADTSort} {x : Id} {u : Ty} : ∀ {s : List Param},
    declared_params ss s = true → ctx_type s x = some u → declared_type ss u = true
  | [], _, h => by simp [ctx_type] at h
  | .Param y t :: rest, hd, h => by
    simp only [declared_params, Bool.and_eq_true] at hd
    simp only [ctx_type] at h
    split at h
    · cases h; exact hd.1
    · exact declared_ctx_type hd.2 h

theorem declared_zip_type {ss : List ADTSort} {x : Id} {u : Ty} : ∀ {ids : List Id} {ts : List Ty},
    declared_types ss ts = true → ctx_type (zip_params ids ts) x = some u → declared_type ss u = true
  | [], _, _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], _, h => by simp [zip_params, ctx_type] at h
  | y :: ids, t :: ts, hd, h => by
    simp only [declared_types, Bool.and_eq_true] at hd
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact hd.1
    · exact declared_zip_type hd.2 h

/-- The free variables of a listed lambda have declared types in a context whose types are those
of the listed one with the type parameters replaced by declared types. -/
theorem ctxDecl_listed {S : USig} (hO : O.SoundRest) (hG : GenericWith P S) {σ Δ0 Γ : List (Id × Ty)}
    {ps : List Param} {b : Expr} {tys : List TypeBinding} (hl : (Δ0, ps, b) ∈ listedLams P S)
    (hC : CtxSubst σ Δ0 Γ) (hag : TyAgree σ tys)
    (hsd : declared_params (pSs P) (env_subst O tys) = true) :
    ∀ x T, ibVarTy Γ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type (pSs P) (erase T) = true := fun x T hT hx => by
  have h := ctx_subst_free hO hag hC ps b x
  simp only [hx, ↓reduceIte, hT, Option.map_some] at h
  exact declared_zip_type (declared_erase_all _ _ (declared_subst_params
    (fun _ _ h => declared_ctx_type hsd h) _ (progLams_declared hG hl))) h

open Classical in
/-- A closure of a listed lambda, whose listed context gives its free variables the types of `Γ`
up to erasure, in an environment of admitted values of these types, is admissible. -/
theorem admissible_of_listed (hO : O.SoundRest) (hR : DistinctEv O P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding}
    {vs : List Binding} {ctx : List Param}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ tys) (hbd : CtxBound Γ vs (.Lambda ps b))
    {A : Ask} [AsksAdmissible A O P] (hval : CtxVA A P Γ vs)
    (hmem : mem_lambda ps b ctx (O.lambdas P) = true)
    (hcd : declared_params (pSs P) ctx = true)
    (hsd : declared_params (pSs P) (env_subst O tys) = true)
    (hct : ∀ x, ctx_type (zip_params (param_ids ctx) (erase_all (subst_params (env_subst O tys) ctx))) x =
      if occurs_free x (.Lambda ps b) then (ibVarTy Γ x).map erase else none) :
    admissible O P (O.lambdas P) (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true := by
  obtain ⟨gt0, rfl⟩ : ∃ gt, instL gt = GT := ⟨_, instL_surj GT⟩
  obtain ⟨gt1, hg1, hk⟩ := goodInsts_all (P := P) (Q := fun gt (x : Id) => ∀ T a, ibVarTy Γ x = some T →
      lookup_var vs x = .Ok a → ChecksEv O P gt (erase T) a)
    (fun hA h T a hT ha => (h T a hT ha).mono hA) (Γ.map Prod.fst) fun x _ => by
      by_cases h : ∃ T a, ibVarTy Γ x = some T ∧ lookup_var vs x = .Ok a
      · obtain ⟨T, a, hT, ha⟩ := h
        obtain ⟨gt, hg, hk⟩ := checks_of_tcv hR (hval x T a hT ha) (erase_erase T)
        exact ⟨gt, hg, fun T' a' h h' => by
          rw [hT] at h; rw [ha] at h'; cases h; cases h'; exact hk⟩
      · exact ⟨[], goodInsts_nil, fun T a hT ha => absurd ⟨T, a, hT, ha⟩ h⟩
  obtain ⟨gt, hg, hA0, hA1⟩ := (instances_ok_of_gtOk hGT).merge hg1
  obtain ⟨w, h1, h2⟩ := listed_clo_checks hO hA0 hb hag hbd (fun x T a hT ha => by
    obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hT
    exact (hk _ (List.mem_map_of_mem hp) T a hT ha).mono hA1) hmem hcd hsd hct
  unfold admissible
  refine decide_eq_true ⟨w, gt, ?_⟩
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨h1, hg, by simpa only [erase, erase_erase, erase_all_erase_all] using h2⟩

theorem listing_lambdas (P : Program) : Oracle.listing.lambdas P = lamEntries P := rfl

/-- `Oracle.listing` admits every closure. -/
theorem listing_checked (P : Program) : Oracle.listing.AdmitsChecked P := fun _ _ _ => rfl

/-- A closure of a lambda of `progLams P`, at a context whose types are those of the listed one with
the type parameters replaced as `σ` says, in an environment of admitted values of these types, with
type bindings of declared types that agree with `σ`, is admitted by `Oracle.listing`. -/
theorem admitted_listing (hG : GenericBodies P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Δ0 Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding}
    {vs : List Binding} (hl : (Δ0, ps, b) ∈ progLams P) (hC : CtxSubst σ Δ0 Γ)
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ tys)
    (hd : ∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
      declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true)
    (hbd : CtxBound Γ vs (.Lambda ps b)) {A : Ask} [AsksAdmissible A Oracle.listing P] (hval : CtxVA A P Γ vs) :
    admitted Oracle.listing P (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true :=
  have hO := Oracle.listing_sound.toSoundRest
  admitted_of_checked (listing_checked P) _ _ _ _
    (admissible_of_listed hO (distinctEv_of_respects Oracle.listing_respects) hGT hb hag hbd hval
      (by rw [listing_lambdas]; exact mem_lamEntries.2 ⟨Δ0, rfl, hl⟩)
      (progLams_declared (genSig_spec hG) hl) (declared_env_subst hO hd) (ctx_subst_free hO hag hC ps b))

/-- The closures of the lambdas that an expression comes to are admitted by `Oracle.listing`, with
captured variables of declared types, where these lambdas are listed at contexts whose types are
those of the listed ones with the type parameters replaced as `σ` says. -/
theorem lams_admitted (hG : GenericBodies P) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    (hL : ∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → ∃ Δ0, (Δ0, ps, b) ∈ progLams P ∧ CtxSubst σ Δ0 Δ)
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr} (hm : LamIn P GT σ Γ e Δ ps b) {U : Ty}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Δ) b = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree σ tys)
    (hd : ∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
      declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true)
    (hbd : CtxBound Δ vs (.Lambda ps b)) {A : Ask} [AsksAdmissible A Oracle.listing P] (hval : CtxVA A P Δ vs) :
    (∀ x T, ibVarTy Δ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type (pSs P) (erase T) = true) ∧
    admitted Oracle.listing P (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true :=
  have hO := Oracle.listing_sound.toSoundRest
  let ⟨_, hl, hC⟩ := hL Δ ps b hm
  ⟨ctxDecl_listed hO (genSig_spec hG) hl hC hag (declared_env_subst hO hd),
    admitted_listing hG hGT hl hC hb hag hd hbd hval⟩

/-- `lams_admitted`, for the body of a function of the program at an instance of `GT`. -/
theorem call_lams_admitted {S : USig} (hG : GenericWith P S) (hcl : closedTC P = true)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {g : Id} (hg : q.1 = .DefinedFun g)
    {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body)) :
    ∀ Δ ps b, LamIn P GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body Δ ps b →
      ∃ Δ0, (Δ0, ps, b) ∈ listedLams P S ∧ CtxSubst (tparams.zip q.2.1) Δ0 Δ :=
  fun _ _ _ h => lamIn_call hG hcl hGT hq hg hl h

/-- `lams_admitted`, for the body of an interpretation at an instance of `GT`. -/
theorem interp_lams_admitted {S : USig} (hG : GenericWith P S) (hcl : closedTC P = true)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {f : Id} (hf : q.1 = .UninterpretedFun f)
    {f' : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_interpretation (pIs P) f (erase_all q.2.1) =
      .Ok (.Interpretation f' us qs pts r body)) :
    ∀ Δ ps b, LamIn P GT [] (qs.zip q.2.2.1) body Δ ps b →
      ∃ Δ0, (Δ0, ps, b) ∈ progLamsWith P S ∧ CtxSubst [] Δ0 Δ :=
  fun _ _ _ h => lamIn_interp hG hcl hGT hq hf hl h

/-! ## Pure closures -/

section Pure
variable {ss : List ADTSort}

theorem pure_exprs_iff : ∀ {es : List Expr}, pure_exprs ss es = true ↔ ∀ a ∈ es, pure_expr ss a = true
  | [] => by simp [pure_exprs]
  | e :: es => by simp [pure_exprs, pure_exprs_iff (es := es)]

theorem pure_entries_iff : ∀ {es : List ExprPair}, pure_entries ss es = true ↔
    ∀ a ∈ es.flatMap (fun | .ExprPair a b => [a, b]), pure_expr ss a = true
  | [] => by simp [pure_entries]
  | .ExprPair a b :: es => by
    simp [pure_entries, pure_entries_iff (es := es), or_imp, forall_and, and_assoc]

set_option linter.unusedTactic false in
/-- The expressions that the evaluation of a pure expression comes to are pure. -/
theorem pure_kid {e a : Expr} (h : pure_expr ss e = true) (ha : a ∈ valKids e) :
    pure_expr ss a = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [pure_expr, Bool.and_eq_true, pure_exprs_iff, pure_entries_iff] at h <;>
    first
    | exact h _ ha
    | exact h.2 _ ha
    | exact h.1 _ ha
    | exact h.1.1 _ ha
    | (rcases ha with rfl | ha
       · first | exact h.1 | exact h.1.2 | exact h.2
       · first | exact h.2 _ ha | exact h.1.1 _ ha)
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp_all)

theorem occurs_free_exprs_of {x : Id} : ∀ {es : List Expr} {a : Expr}, a ∈ es →
    occurs_free x a = true → occurs_free_exprs x es = true
  | e :: es, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [occurs_free_exprs, h]
    · simp [occurs_free_exprs, occurs_free_exprs_of ha h]

theorem occurs_free_entries_of {x : Id} : ∀ {es : List ExprPair} {a : Expr},
    a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) → occurs_free x a = true →
      occurs_free_entries x es = true
  | .ExprPair c d :: es, a, ha, h => by
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · simp [occurs_free_entries, h]
    · simp [occurs_free_entries, h]
    · simp [occurs_free_entries, occurs_free_entries_of ha h]

set_option linter.unusedTactic false in
/-- The free variables of the expressions that the evaluation of `e` comes to are free in `e`. -/
theorem occurs_kid {x : Id} {e a : Expr} (ha : a ∈ valKids e) (h : occurs_free x a = true) :
    occurs_free x e = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [occurs_free, Bool.or_eq_true] <;>
    first
    | exact .inr (occurs_free_exprs_of ha h)
    | exact .inl (occurs_free_exprs_of ha h)
    | exact .inl (.inr (occurs_free_exprs_of ha h))
    | exact .inl (occurs_free_entries_of ha h)
    | exact occurs_free_exprs_of ha h
    | (rcases ha with rfl | ha
       · simp [h]
       · first
         | simp [occurs_free_exprs_of ha h]
         | simp [occurs_free_entries_of ha h])
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp [h])

/-- The lambdas that the evaluation of a pure expression comes to have pure bodies and declared
parameters. -/
theorem pure_lamIn {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)}
    {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b)
    (hp : pure_expr (pSs P) e = true) :
    pure_expr (pSs P) b = true ∧ declared_params (pSs P) ps = true := by
  induction h with
  | lam => simp only [pure_expr, Bool.and_eq_true] at hp; exact ⟨hp.2, hp.1⟩
  | kid ha _ ih => exact ih (pure_kid hp ha)
  | letV _ _ ih => simp only [pure_expr, Bool.and_eq_true] at hp; exact ih hp.2
  | letA _ ih => simp only [pure_expr, Bool.and_eq_true] at hp; exact ih hp.1

theorem ibVarTy_filter_free {a : Expr} {x : Id} : ∀ Γ : List (Id × Ty),
    ibVarTy (Γ.filter fun q => occurs_free q.1 a) x = if occurs_free x a then ibVarTy Γ x else none
  | [] => by simp [ibVarTy]
  | (y, T) :: Γ => by
    have ih := ibVarTy_filter_free (a := a) (x := x) Γ
    by_cases hx : x = y
    · subst hx
      cases hy : occurs_free x a <;> simp_all [ibVarTy]
    · cases hy : occurs_free y a <;> simp_all [ibVarTy]

/-- The free variables of `e` that `Γ` types are at declared types, up to erasure. -/
def DeclFree (ss : List ADTSort) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ x T, ibVarTy Γ x = some T → occurs_free x e = true → declared_type ss (erase T) = true

/-- The type that the type check gives a pure expression is declared, where the program declares
its constructor fields and the results of the instances, and the substitution and the free
variables have declared types. -/
theorem declared_tcE (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ pCs P →
      declared_params (pSs P) fl = true)
    {GT : List (Callee × List Ty × List Ty × Ty)}
    (hgt : Inox.Encoded.InstResults (declared_type (pSs P)) (GT.map tupInst)) {σ Γ : List (Id × Ty)}
    (hσ : ∀ x u, ibVarTy σ x = some u → declared_type (pSs P) u = true) {a : Expr} {U : Ty}
    (hΓ : DeclFree (pSs P) Γ a) (hp : pure_expr (pSs P) a = true)
    (hU : tcE (pCs P) (pSs P) GT σ Γ a = some U) : declared_type (pSs P) (erase U) = true := by
  have hO := Oracle.listing_sound.toSoundRest
  rw [tcE_free_congr hO (Γ' := Γ.filter fun q => occurs_free q.1 a) fun x hx => by
    simp only [ibVarTy_filter_free, hx, ↓reduceIte]] at hU
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  dsimp only [pCs, pSs] at hU hcs hgt hσ hΓ hp ⊢
  have e2 := type_of_eq fs cs ss is eqs fx (GT.map tupInst) _ a (Nat.lt_succ_self _) (pCtx σ)
    (pCtx (Γ.filter fun q => occurs_free q.1 a))
  rw [instL_surj, ctxL_pCtx, ctxL_pCtx] at e2
  rw [← e2] at hU
  refine declared_erase _ _ (type_of_declared' hcs hgt (fun x u h => ?_) (fun x u h => ?_) hp hU)
  · rw [ctx_type_eq, ctxL_pCtx] at h; exact hσ x u h
  · rw [ctx_type_eq, ctxL_pCtx, ibVarTy_filter_free] at h
    split at h
    · exact Inox.Encoded.declared_of_erase _ (hΓ x u h ‹_›)
    · cases h

/-- The lambdas that the evaluation of a pure expression comes to capture variables of declared
types, where the free variables of the expression have declared types. -/
theorem declFree_lamIn (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ pCs P →
      declared_params (pSs P) fl = true)
    {GT : List (Callee × List Ty × List Ty × Ty)}
    (hgt : Inox.Encoded.InstResults (declared_type (pSs P)) (GT.map tupInst)) {σ : List (Id × Ty)}
    (hσ : ∀ x u, ibVarTy σ x = some u → declared_type (pSs P) u = true) {Γ Δ : List (Id × Ty)}
    {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) :
    pure_expr (pSs P) e = true → DeclFree (pSs P) Γ e → DeclFree (pSs P) Δ (.Lambda ps b) := by
  induction h with
  | lam => exact fun _ h => h
  | kid ha _ ih => exact fun hp hΓ => ih (pure_kid hp ha) fun x T hx hf => hΓ x T hx (occurs_kid ha hf)
  | @letV Γ _ y a c U _ _ hU _ ih =>
    intro hp hΓ
    simp only [pure_expr, Bool.and_eq_true] at hp
    refine ih hp.2 fun x T hx hf => ?_
    by_cases hxy : x = y
    · subst hxy
      simp only [ibVarTy, ite_true, Option.some.injEq] at hx
      subst hx
      exact declared_tcE hcs hgt hσ (fun z T hz hf => hΓ z T hz (by simp [occurs_free, hf])) hp.1 hU
    · simp only [ibVarTy, hxy, ite_false] at hx
      exact hΓ x T hx (by simp [occurs_free, hxy, hf])
  | letA _ ih =>
    intro hp hΓ
    simp only [pure_expr, Bool.and_eq_true] at hp
    exact ih hp.1 fun x T hx hf => hΓ x T hx (by simp [occurs_free, hf])

theorem lookup_interpretation_eq : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {f' : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr},
    lookup_interpretation is f tps = .Ok (.Interpretation f' us qs pts r body) → f' = f ∧ us = tps
  | [], _, _, _, _, _, _, _, _, h => by simp [lookup_interpretation] at h
  | .Interpretation g vs _ _ _ _ :: is, f, tps, _, _, _, _, _, _, h => by
    rw [lookup_interpretation] at h
    split at h
    · next hh => cases h; exact ⟨hh.1.symm, hh.2.symm⟩
    · exact lookup_interpretation_eq h

/-- Replacing type parameters by declared types keeps a type declared. -/
theorem declared_esubst_zip {ss : List ADTSort} {tparams : List Id} {tps : List Ty}
    (hd : declared_types ss tps = true) {T : Ty} (hT : declared_type ss T = true) :
    declared_type ss (esubst (fun x => (tparams.zip tps).lookup x) T) = true := by
  have e := subst_type_esubst (pCtx (tparams.zip tps)) T
  rw [ctxL_pCtx] at e
  rw [← e]
  refine declared_subst (fun x u h => ?_) T hT
  rw [ctx_type_eq, ctxL_pCtx] at h
  exact declared_types_mem ss hd u (mem_of_zip_some h)

/-- The results of the instances of `GT` are declared, where the program declares its types. -/
theorem instResults_of {S : USig} (hG : GenericWith P S) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) : Inox.Encoded.InstResults (declared_type (pSs P)) (GT.map tupInst) := by
  have hS := hG
  have hD := tysDeclared hG
  refine ⟨fun g us ts u hm => ?_, fun f us ts u hm => ?_⟩
  · obtain ⟨⟨k, tps, Ts, U⟩, hq, he⟩ := List.mem_map.1 hm
    cases k <;> simp only [tupInst, Inst.Instance.injEq, reduceCtorEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    obtain ⟨nm, tparams, ids, pts, r, body, hl, -, ⟨-, hU, hd, -⟩, -⟩ := hGT _ hq
    refine Inox.Encoded.declared_of_erase _ ?_
    rw [hU]
    exact declared_erase _ _ (declared_esubst_zip hd
      (hD.2.1 _ _ _ _ _ _ (Inox.Bridge.lookup_fun_mem hl)))
  · obtain ⟨⟨k, tps, Ts, U⟩, hq, he⟩ := List.mem_map.1 hm
    cases k <;> simp only [tupInst, Inst.Interp.injEq, reduceCtorEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    obtain ⟨hd, f', us', qs, pts, r, body, hl, -, ⟨-, hU⟩, -⟩ := hGT _ hq
    obtain ⟨rfl, rfl⟩ := lookup_interpretation_eq hl
    have := (hS.1.2 _ _ _ _ _ _ (lookup_interpretation_mem' hl)).2.2
    refine Inox.Encoded.declared_of_erase _ ?_
    rw [hU, this]
    exact declared_erase _ _ (declared_esubst_zip (declared_erase_all _ _ hd)
      (Inox.Encoded.declared_of_erase _ (hD.2.2 _)))

/-- The closures of the lambdas that the evaluation of a pure expression comes to, without type
parameters for the type check to replace, are admitted by `Oracle.listing` in environments of
admitted values without type bindings, where the program declares its types and the free variables
of the expression are of declared types. -/
theorem pure_lams_admitted (hG : GenericBodies P) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr}
    (hm : LamIn P GT [] Γ e Δ ps b) (hp : pure_expr (pSs P) e = true) (hΓ : DeclFree (pSs P) Γ e)
    {U : Ty} (hb : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => List.lookup x []))) ++ Δ) b = some U)
    {vs : List Binding} (hbd : CtxBound Δ vs (.Lambda ps b))
    {A : Ask} [AsksAdmissible A Oracle.listing P] (hval : CtxVA A P Δ vs) :
    DeclFree (pSs P) Δ (.Lambda ps b) ∧
    admitted Oracle.listing P (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => List.lookup x []))) (erase U))
      (.ClosureV ps b (.Env [] vs)) = true := by
  have hD := declFree_lamIn (tysDeclared (genSig_spec hG)).1 (instResults_of (genSig_spec hG) hGT)
    (fun _ _ h => by simp [ibVarTy] at h) hm hp hΓ
  obtain ⟨hpb, hps⟩ := pure_lamIn hm hp
  refine ⟨hD, admitted_of_checked (listing_checked P) _ _ _ _ ?_⟩
  exact admissible_of_clo (distinctEv_of_respects Oracle.listing_respects)
    Oracle.listing_sound.toSoundRest hGT hb tyAgree_nil hpb (reads_declared_of_declared hps) hbd
    hD hval

/-- The closures of the lambdas that evaluating the body of an interpretation at an instance comes
to are admitted, with free variables of declared types, by an oracle that admits the closures that
check, where the interpretations of the program have pure bodies (`InterpsPure`): they are closures
of pure lambdas, which the oracle need not list. -/
theorem interp_lamsOk_pure {S : USig} (hO : O.SoundRest) (hD : DistinctEv O P)
    (hG : GenericWith P S) (hIP : InterpsPure P) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {f : Id}
    (hf : q.1 = .UninterpretedFun f) {f' : Id} {us : List Ty} {qs : List Id} {pts : List Ty}
    {r : Ty} {body : Expr}
    (hl : lookup_interpretation (pIs P) f (erase_all q.2.1) =
      .Ok (.Interpretation f' us qs pts r body)) :
    LamsOk (.admissible O P) P GT [] (qs.zip q.2.2.1) body := by
  intro Δ ps b hm U hU tys vs hag hT hbd hval
  obtain rfl := hT.1 rfl
  obtain ⟨hpb, hdt⟩ := hIP _ _ _ _ _ _ (lookup_interpretation_mem' hl)
  obtain ⟨-, f2, us2, qs2, pts2, r2, body2, hl2, -, ⟨hTs, -⟩, -⟩ := hGT.unint hq hf
  rw [hl] at hl2
  cases hl2
  have hΓ : DeclFree (pSs P) (qs.zip q.2.2.1) body := fun x T hx _ => by
    have hdt := hdt ⟨_, _, _, _, _, _, hm⟩
    rw [← hTs] at hdt
    exact declared_types_mem _ hdt _ (Inox.Encoded.erase_mem_erase_all (mem_of_zip_some hx))
  have hDF := declFree_lamIn (tysDeclared hG).1 (instResults_of hG hGT)
    (fun _ _ h => by simp [ibVarTy] at h) hm hpb hΓ
  obtain ⟨hpc, hpd⟩ := pure_lamIn hm hpb
  exact .inl (admissible_of_clo hD hO hGT hU tyAgree_nil hpc
    (reads_declared_of_declared hpd) hbd hDF hval)

end Pure

/-! ## Closures of listed lambdas of their own contexts -/

theorem ctx_type_zip_subst_nil (x : Id) : ∀ ctx : List Param,
    ctx_type (zip_params (param_ids ctx) (erase_all (subst_params [] ctx))) x =
      (ctx_type ctx x).map erase
  | [] => by simp [param_ids, subst_params, zip_params, ctx_type]
  | .Param y t :: ctx => by
    have ih := ctx_type_zip_subst_nil x ctx
    have e : erase (subst_type [] t) = erase t := by
      rw [subst_type_esubst]
      show erase (esubst (fun x => List.lookup x []) t) = _
      rw [esubst_nil, erase_erase]
    simp only [param_ids, subst_params, erase_all, zip_params, ctx_type]
    split
    · simp [e]
    · exact ih

/-- A closure without type bindings of a lambda that the oracle lists at the context `ctx`, which
types exactly the free variables of the lambda at declared types, whose captured values are
values of type-checked closures of their types in `ctx`, and whose body type checks in `ctx`, is
admitted by an oracle that admits every closure that checks. -/
theorem admitted_of_listed_ctx {O : Oracle} (hO : O.SoundRest) (hCh : O.AdmitsChecked P)
    (hR : DistinctEv O P) {ps : List Param} {b : Expr} {ctx : List Param}
    (hmem : mem_lambda ps b ctx (O.lambdas P) = true) (hcd : declared_params (pSs P) ctx = true)
    (hfree : ∀ x, occurs_free x (.Lambda ps b) = false → ctx_type ctx x = none) {vs : List Binding}
    (hcap : ∀ x, occurs_free x (.Lambda ps b) = true → ∃ T w, ctx_type ctx x = some T ∧
      lookup_var vs x = .Ok w ∧ TCVA (.admitted O P) P (erase T) w)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {U : Ty}
    (hb : tcE (pCs P) (pSs P) GT [] (lamCtx ps (ctxL ctx)) b = some (erase U)) :
    admitted O P (.FunctionType (param_types ps) U) (.ClosureV ps b (.Env [] vs)) = true := by
  have hb' : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => List.lookup x []))) ++ ctxL ctx) b =
      some (erase U) := by
    rw [esubsts_nil]; exact hb
  have h := admissible_of_listed (tys := []) hO hR hGT hb' tyAgree_nil
    (fun x hx => by
      obtain ⟨T, w, hT, hw, -⟩ := hcap x hx
      rw [← ctx_type_eq, hT]; exact ⟨fun _ => ⟨w, hw⟩, fun _ => rfl⟩)
    (fun x T a hT ha => by
      rw [← ctx_type_eq] at hT
      cases hx : occurs_free x (.Lambda ps b)
      · rw [hfree x hx] at hT; cases hT
      · obtain ⟨T', w, hT', hw, hv⟩ := hcap x hx
        rw [hT] at hT'; rw [hw] at ha; cases hT'; cases ha; exact hv)
    hmem hcd (by simp [env_subst, declared_params]) (fun x => by
      simp only [env_subst]
      rw [ctx_type_zip_subst_nil, ← ctx_type_eq]
      cases hx : occurs_free x (.Lambda ps b)
      · simp [hfree x hx]
      · simp)
  refine admitted_of_checked hCh _ _ _ _ ?_
  rw [Inox.QEquiv.admissible_erase (u := .FunctionType
    (erase_all ((param_types ps).map (esubst fun x => List.lookup x []))) (erase (erase U)))]
  · exact h
  · simp only [erase, erase_erase, erase_all_erase_all, esubsts_nil]

end Inox.Joined
