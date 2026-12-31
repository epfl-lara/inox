/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamsGeneric
public import Inox.Joined.TcESubst
public import Inox.Joined.ScopedTyping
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
# The lambdas of the instances of functions are listed

The bodies of the functions of a program type check generically (`GenericBodies`): with the type
parameters for themselves, and the types of the parameters as written. Evaluating a body at an
instance of its function then comes to the lambdas of `progLams P`, in contexts whose types are
those of the listed ones with the type parameters replaced by the type arguments of the instance
(`lamIn_call`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem lookup_zip_tp : ∀ (xs : List Id) (x : Id),
    (xs.zip (xs.map Ty.TypeParameter)).lookup x = none ∨
      (xs.zip (xs.map Ty.TypeParameter)).lookup x = some (Ty.TypeParameter x)
  | [], _ => .inl rfl
  | y :: xs, x => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases h : x = y
    · subst h; exact .inr (by simp)
    · have : (x == y) = false := by simpa using h
      rw [this]; exact lookup_zip_tp xs x

mutual
theorem tsubst_tps {f : Id → Option Ty} (hf : ∀ x, f x = none ∨ f x = some (Ty.TypeParameter x)) :
    ∀ t : Ty, Inox.Local.tsubst f t = t
  | .TypeParameter x => by
    rcases hf x with h | h <;> simp [Inox.Local.tsubst, h]
  | .TupleType ts => by simp [Inox.Local.tsubst, tsubsts_tps hf ts]
  | .SetType u => by simp [Inox.Local.tsubst, tsubst_tps hf u]
  | .BagType u => by simp [Inox.Local.tsubst, tsubst_tps hf u]
  | .MapType u w => by simp [Inox.Local.tsubst, tsubst_tps hf u, tsubst_tps hf w]
  | .FunctionType ts u => by simp [Inox.Local.tsubst, tsubsts_tps hf ts, tsubst_tps hf u]
  | .ADTType s ts => by simp [Inox.Local.tsubst, tsubsts_tps hf ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .RefinementType _ _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [Inox.Local.tsubst]
theorem tsubsts_tps {f : Id → Option Ty} (hf : ∀ x, f x = none ∨ f x = some (Ty.TypeParameter x)) :
    ∀ ts : List Ty, Inox.Local.tsubsts f ts = ts
  | [] => rfl
  | t :: ts => by simp [Inox.Local.tsubsts, tsubst_tps hf t, tsubsts_tps hf ts]
end

/-- Substituting the type parameters for themselves only removes refinements. -/
theorem esubst_tps (xs : List Id) (T : Ty) :
    esubst (fun x => (xs.zip (xs.map Ty.TypeParameter)).lookup x) T = erase T :=
  tsubst_tps (lookup_zip_tp xs) _

/-- `tcE_subst` as `TysSubst`. -/
theorem tysSubst_of {P : Program} {S : USig} {GT0 GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {dF dU dS : Id → Bool} (h0 : GTSig P S GT0) (h : GTSig P S GT)
    (hO : OpsFit P S σ dF dU dS) : TysSubst P dF dU dS GT0 GT σ := fun e Γ0 Γ T0 T ho hC hT0 hT => by
  rw [tcE_subst h0 h hO e ho (fun x U0 U hx hy => by
    have := hC x
    rw [hx, hy] at this
    exact Option.some.inj this) hT0 hT, erase_erase]

/-- The parameters of an instance, against those of the generic body. -/
theorem ctxSubst_zip {σ : List (Id × Ty)} : ∀ (ids : List Id) {Ts0 Ts : List Ty},
    erase_all Ts = erase_all (Ts0.map (esubst fun y => σ.lookup y)) →
      CtxSubst σ (ids.zip (erase_all Ts0)) (ids.zip Ts)
  | [], _, _, _ => fun x => by simp [ibVarTy]
  | _ :: _, [], [], _ => fun x => by simp [erase_all, ibVarTy]
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [erase_all] at h
  | y :: ids, T0 :: Ts0, T :: Ts, h => by
    simp only [List.map_cons, erase_all, List.cons.injEq] at h
    simp only [erase_all, List.zip_cons_cons]
    refine (ctxSubst_zip ids h.2).cons ?_
    rw [h.1]
    simp only [esubst, erase_erase]

/-- Evaluating the body of a function at an instance comes to lambdas of `progLams P`, in contexts
whose types are those of the listed ones with the type parameters replaced by the type arguments
of the instance. -/
theorem lamIn_call {P : Program} {S : USig} (hG : GenericWith P S) (hcl : closedTC P = true)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {g : Id} (hg : q.1 = .DefinedFun g)
    {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body))
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body Δ ps b) :
    ∃ Δ0, (Δ0, ps, b) ∈ listedLams P S ∧ CtxSubst (tparams.zip q.2.1) Δ0 Δ := by
  have hS := hG
  obtain ⟨GT0, T0, h0, hT0⟩ := hS.2.1 _ _ _ _ _ _ _ hl ⟨_, _, _, _, _, _, h⟩
  obtain ⟨nm', tparams', ids', pts', r', body', hl', -, ⟨hTs, -⟩, -⟩ := hGT.fn hq hg
  rw [hl] at hl'
  cases hl'
  have hb : ∀ x, ((tparams.zip q.2.1).lookup x).isSome = true → (boundTps P).contains x = true := fun x hx => by
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hT
    have hm : (x, T) ∈ tparams.zip q.2.1 := by rw [e]; simp
    exact List.contains_iff_mem.2 (List.mem_flatMap.2 ⟨_, lookup_fun_mem' hl, (List.of_mem_zip hm).1⟩)
  obtain ⟨Δ0, h0', hr⟩ := lamIn_generic (tysSubst_of h0 (hGT.sig hS.1) (opsFit_free hb hcl hS.1)) h (opsE_true _)
    (ctxSubst_zip ids hTs) hT0
  exact ⟨Δ0, progLams_fn hG h0 hl h0', hr⟩

theorem lookup_interpretation_mem' : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {i : Interpretation}, lookup_interpretation is f tps = .Ok i → i ∈ is
  | [], _, _, _, h => by simp [lookup_interpretation] at h
  | .Interpretation g us ps pts r b :: is, f, tps, i, h => by
    rw [lookup_interpretation] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_interpretation_mem' h)

theorem zip_map_erase : ∀ (qs : List Id) (Ts : List Ty),
    (qs.zip Ts).map (fun p => (p.1, erase p.2)) = qs.zip (erase_all Ts)
  | [], _ => rfl
  | _ :: _, [] => by simp [erase_all]
  | q :: qs, T :: Ts => by simp [erase_all, zip_map_erase qs Ts]

/-- Evaluating the body of an interpretation that is not pure at an instance comes to listed lambdas, in
contexts whose types are those of the listed ones without refinements. -/
theorem lamIn_interp {P : Program} {S : USig} (hG : GenericWith P S) (hcl : closedTC P = true)
    {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT)
    {f : Id} (hf : q.1 = .UninterpretedFun f)
    {f' : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_interpretation (pIs P) f (erase_all q.2.1) =
      .Ok (.Interpretation f' us qs pts r body)) (hp : pure_expr (pSs P) body = false)
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT [] (qs.zip q.2.2.1) body Δ ps b) :
    ∃ Δ0, (Δ0, ps, b) ∈ listedLams P S ∧ CtxSubst [] Δ0 Δ := by
  have hS := hG
  have hm := lookup_interpretation_mem' hl
  obtain ⟨-, f2, us2, qs2, pts2, r2, body2, hl2, -, ⟨hTs, -⟩, hT⟩ := hGT.unint hq hf
  rw [hl] at hl2
  cases hl2
  have hT0 : tcE (pCs P) (pSs P) GT [] (qs.zip (erase_all pts)) body = some (erase q.2.2.2) := by
    rw [← hTs, ← zip_map_erase]
    exact tcE_mono_of (instAgree_refl GT) (substAgree_refl []) body (ctxAgree_erase _) _ hT
  have hsig := hGT.sig hS.1
  obtain ⟨Δ0, h0', hr⟩ := lamIn_generic (tysSubst_of hsig hsig
    (opsFit_free (fun _ hx => by simp at hx) hcl hS.1)) h (opsE_true _)
    (ctxSubst_zip qs (by rw [hTs, esubsts_nil])) hT0
  exact ⟨Δ0, listedLams_interp hsig hm hp hT0 h0', hr⟩

/-- The types of a context, with the type parameters replaced and refinements removed. -/
theorem ctx_type_subst_ctx (sub : List Param) (x : Id) : ∀ ctx : List Param,
    ctx_type (zip_params (param_ids ctx) (erase_all (subst_params sub ctx))) x =
      (ctx_type ctx x).map fun t => erase (subst_type sub t)
  | [] => by simp [param_ids, subst_params, zip_params, ctx_type]
  | .Param y t :: ctx => by
    simp only [param_ids, subst_params, erase_all, zip_params, ctx_type]
    split
    · rfl
    · exact ctx_type_subst_ctx sub x ctx

theorem subst_type_esubst (s : List Param) (t : Ty) :
    subst_type s t = esubst (fun x => (ctxL s).lookup x) t := by
  have := subst_types_map s [t]
  simpa [subst_types] using this

/-- The listed context of a lambda, with the type parameters replaced as the type bindings of a
closure say, gives its free variables the types of the context of the instance. -/
theorem ctx_subst_free {O : Oracle} (hO : O.SoundRest) {σ : List (Id × Ty)} {tys : List TypeBinding}
    (hag : TyAgree σ tys) {Δ0 Δ : List (Id × Ty)} (hr : CtxSubst σ Δ0 Δ) (ps : List Param)
    (b : Expr) (x : Id) :
    ctx_type (zip_params (param_ids (lamFrees Δ0 ps b))
      (erase_all (subst_params (env_subst O tys) (lamFrees Δ0 ps b)))) x =
      if occurs_free x (.Lambda ps b) then (ibVarTy Δ x).map erase else none := by
  have hσ : SubstAgree σ (ctxL (env_subst O tys)) := fun T =>
    (tyAgree_erase (tyAgree_env_subst hO tys) T).symm.trans (tyAgree_erase hag T)
  rw [ctx_type_subst_ctx, lamFrees, freeCtx_type, ctx_type_eCtx]
  split
  · rw [hr x, Option.map_map]
    congr 1
    funext T0
    simp only [Function.comp, subst_type_esubst, esubst, erase_erase]
    exact hσ T0
  · rfl

/-- The context of the types `Γ`. -/
def pCtx (Γ : List (Id × Ty)) : List Param := Γ.map fun p => .Param p.1 p.2

theorem ctxL_pCtx : ∀ Γ : List (Id × Ty), ctxL (pCtx Γ) = Γ
  | [] => rfl
  | (x, T) :: Γ => by
    have ih := ctxL_pCtx Γ
    simp only [pCtx, ctxL, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

/-- The type check reads the types of the free variables alone. -/
theorem tcE_free_congr {O : Oracle} (hO : O.SoundRest) {P : Program}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Γ' : List (Id × Ty)} {e : Expr}
    (h : ∀ x, occurs_free x e = true → ibVarTy Γ x = ibVarTy Γ' x) :
    tcE (pCs P) (pSs P) GT σ Γ e = tcE (pCs P) (pSs P) GT σ Γ' e := by
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  have e1 := type_of_eq fs cs ss is eqs fx (GT.map tupInst) _ e (Nat.lt_succ_self _) (pCtx σ) (pCtx Γ)
  have e2 := type_of_eq fs cs ss is eqs fx (GT.map tupInst) _ e (Nat.lt_succ_self _) (pCtx σ) (pCtx Γ')
  rw [instL_surj, ctxL_pCtx, ctxL_pCtx] at e1 e2
  show tcE cs ss GT σ Γ e = tcE cs ss GT σ Γ' e
  rw [← e1, ← e2]
  exact Inox.QEquiv.type_of_ctx_congr _ _ hO _ e _ _ fun x hx => by
    rw [ctx_type_eq, ctx_type_eq, ctxL_pCtx, ctxL_pCtx]; exact h x hx

theorem ibVarTy_append (x : Id) : ∀ (A B : List (Id × Ty)),
    ibVarTy (A ++ B) x = (ibVarTy A x).or (ibVarTy B x)
  | [], _ => by simp [ibVarTy]
  | (y, T) :: A, B => by
    simp only [List.cons_append, ibVarTy]
    split
    · rfl
    · exact ibVarTy_append x A B

theorem mem_id_of_zip_none {x : Id} : ∀ {ids : List Id} {Ts : List Ty}, ids.length = Ts.length →
    ibVarTy (ids.zip Ts) x = none → mem_id x ids = false
  | [], _, _, _ => rfl
  | _ :: _, [], hl, _ => by simp at hl
  | y :: ids, T :: Ts, hl, h => by
    simp only [List.zip_cons_cons, ibVarTy] at h
    split at h
    · cases h
    · rename_i hx
      simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨hx, mem_id_of_zip_none (by simpa using hl) h⟩

theorem ids_len_param_types : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simpa [param_ids, param_types] using ids_len_param_types ps

/-- The body of a lambda that type checks generically in an erased context type checks in the
context of its parameters and of its free variables. -/
theorem body_lamCtx {O : Oracle} (hO : O.SoundRest) {P : Program}
    {GT : List (Callee × List Ty × List Ty × Ty)} {Γ : List (Id × Ty)}
    (hΓ : ∀ x U, ibVarTy Γ x = some U → erase U = U) {ps : List Param} {b : Expr} {T : Ty}
    (h : tcE (pCs P) (pSs P) GT [] Γ (.Lambda ps b) = some T) :
    ∃ U, tcE (pCs P) (pSs P) GT [] (lamCtx ps (ctxL (lamFrees Γ ps b))) b = some U := by
  simp only [tcE] at h
  obtain ⟨U, hU, -⟩ := Option.map_eq_some_iff.mp h
  refine ⟨U, ?_⟩
  rw [← hU]
  symm
  apply tcE_free_congr hO
  intro x hx
  have hl : (param_ids ps).length = (erase_all (param_types ps)).length := by
    rw [erase_all_len, ids_len_param_types]
  have e1 : erase_all ((param_types ps).map (esubst fun x => List.lookup x [])) =
      erase_all (param_types ps) := esubsts_nil _
  rw [e1, ibVarTy_append, lamCtx, ibVarTy_append]
  cases hz : ibVarTy ((param_ids ps).zip (erase_all (param_types ps))) x with
  | some V => rfl
  | none =>
    have hm := mem_id_of_zip_none hl hz
    simp only [Option.none_or]
    rw [← ctx_type_eq, lamFrees, freeCtx_type, ctx_type_eCtx,
      ite_eq_left (by simp [occurs_free, hm, hx])]
    cases hv : ibVarTy Γ x with
    | none => rfl
    | some V => simp [hΓ x V hv]

theorem mem_of_zip_some {x : Id} {U : Ty} : ∀ {ids : List Id} {Ts : List Ty},
    ibVarTy (ids.zip Ts) x = some U → U ∈ Ts
  | [], _, h => by simp [ibVarTy] at h
  | _ :: _, [], h => by simp [ibVarTy] at h
  | y :: ids, T :: Ts, h => by
    simp only [List.zip_cons_cons, ibVarTy] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_zip_some h)

theorem erased_of_mem_erase_all {U : Ty} : ∀ {Ts : List Ty}, U ∈ erase_all Ts → erase U = U
  | [], h => by simp [erase_all] at h
  | T :: Ts, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact erase_erase T
    · exact erased_of_mem_erase_all h

/-- The context of the body of a listed lambda has erased types. -/
theorem lamCtx_erased {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} :
    ∀ x U, ibVarTy (lamCtx ps (ctxL (lamFrees Γ ps b))) x = some U → erase U = U := by
  intro x U h
  rw [lamCtx, ibVarTy_append] at h
  cases hz : ibVarTy ((param_ids ps).zip (erase_all (param_types ps))) x with
  | some V =>
    rw [hz] at h; cases h; exact erased_of_mem_erase_all (mem_of_zip_some hz)
  | none =>
    rw [hz, Option.none_or, ← ctx_type_eq, lamFrees, freeCtx_type, ctx_type_eCtx] at h
    split at h
    · obtain ⟨V, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact erase_erase V
    · cases h

theorem lamsOf_error {P : Program} {Γ : List (Id × Ty)} {S : USig} : ∀ n, lamsOf P S n Γ .Error = []
  | 0 => rfl
  | _ + 1 => rfl

set_option maxHeartbeats 2000000 in
/-- The bodies of the lambdas that `lamsOf` lists for an expression that type checks generically,
in an erased context, type check generically in the context of their parameters and free
variables. -/
theorem lamsOf_typed {O : Oracle} {S : USig} (hO : O.SoundRest) {P : Program}
    {GT0 : List (Callee × List Ty × List Ty × Ty)} (h0 : GTSig P S GT0) :
    ∀ (n : Nat) {Γ : List (Id × Ty)} {e : Expr} {T : Ty},
      (∀ x U, ibVarTy Γ x = some U → erase U = U) →
      tcE (pCs P) (pSs P) GT0 [] Γ e = some T → ∀ {Δ : List (Id × Ty)} {ps : List Param} {b : Expr},
        (Δ, ps, b) ∈ lamsOf P S n Γ e →
          ∃ U, tcE (pCs P) (pSs P) GT0 [] (lamCtx ps (ctxL (lamFrees Δ ps b))) b = some U
  | 0, _, _, _, _, _, _, _, _, h => by simp [lamsOf] at h
  | n + 1, Γ, e, T, hΓ, hT, Δ, ps, b, h => by
    cases e
    case Lambda qs c =>
      rcases List.mem_cons.1 h with h | h
      · cases h; exact body_lamCtx hO hΓ hT
      · obtain ⟨U, hU⟩ := body_lamCtx hO hΓ hT
        exact lamsOf_typed hO h0 n lamCtx_erased hU h
    case Let y a c =>
      simp only [tcE] at hT
      split at hT
      · rename_i U0 hU0
        rcases List.mem_append.1 h with h | h
        · exact lamsOf_typed hO h0 n hΓ hU0 h
        · rw [someTy_eq h0 hU0] at h
          refine lamsOf_typed hO h0 n (fun x U hx => ?_) hT h
          simp only [ibVarTy] at hx
          split at hx
          · cases hx; exact tcE_erased' hU0
          · exact hΓ x U hx
      · cases hT
    all_goals
      obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
      have hne : isError a = false := by
        cases a <;> first | rfl | simp [lamsOf_error] at hm
      obtain ⟨U, hU⟩ := tcE_kid hT ha hne
      exact lamsOf_typed hO h0 n hΓ hU hm

theorem zip_erase_all_erased {ids : List Id} {Ts : List Ty} :
    ∀ x U, ibVarTy (ids.zip (erase_all Ts)) x = some U → erase U = U :=
  fun _ _ h => erased_of_mem_erase_all (mem_of_zip_some h)

/-- The bodies of the listed lambdas type check generically in the context of their
parameters and free variables. -/
theorem progLams_typed {O : Oracle} {S : USig} (hO : O.SoundRest) {P : Program} {Δ : List (Id × Ty)}
    {ps : List Param} {b : Expr} (h : (Δ, ps, b) ∈ listedLams P S) :
    ∃ GT0 U, GTSig P S GT0 ∧
      tcE (pCs P) (pSs P) GT0 [] (lamCtx ps (ctxL (lamFrees Δ ps b))) b = some U := by
  rcases List.mem_append.1 h with h | h <;> obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 h
  · obtain ⟨nm, tparams, ids, pts, r, body⟩ := d
    obtain ⟨⟨GT0, T0, h0, hT0⟩, hm⟩ := mem_genLams.1 hm
    obtain ⟨U, hU⟩ := lamsOf_typed hO h0 _ zip_erase_all_erased hT0 hm
    exact ⟨GT0, U, h0, hU⟩
  · obtain ⟨f, us, qs, pts, r, body⟩ := d
    dsimp only at hm
    split at hm
    · cases hm
    obtain ⟨⟨GT0, T0, h0, hT0⟩, hm⟩ := mem_genLams.1 hm
    obtain ⟨U, hU⟩ := lamsOf_typed hO h0 _ (fun _ _ h => by simp [ibVarTy] at h) hT0 hm
    exact ⟨GT0, U, h0, hU⟩

/-- Evaluating the body of a listed lambda, in a context whose types are those of the listed one
with the type parameters replaced by the types of `σ`, comes to lambdas of `progLams P`, in
contexts related alike. -/
theorem lamIn_listed {O : Oracle} {S : USig} (hO : O.SoundRest) {P : Program}
    (hG : GenericWith P S) {σ : List (Id × Ty)}
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Δ0 : List (Id × Ty)} {ps : List Param} {b : Expr} (hl : (Δ0, ps, b) ∈ listedLams P S)
    {Γ Δ : List (Id × Ty)} (hC : CtxSubst σ (lamCtx ps (ctxL (lamFrees Δ0 ps b))) Γ)
    {qs : List Param} {c : Expr} (h : LamIn P GT σ Γ b Δ qs c) :
    ∃ Δ1, (Δ1, qs, c) ∈ listedLams P S ∧ CtxSubst σ Δ1 Δ := by
  obtain ⟨GT0, U0, h0, hU0⟩ := progLams_typed hO hl
  obtain ⟨Δ1, h1, hr⟩ := lamIn_generic (tysSubst_of h0 (hGT.sig hG.1) (opsFit_closed P S σ)) h
    (progLams_ops hG hl ⟨_, _, _, _, _, _, h⟩) hC hU0
  exact ⟨Δ1, listedLams_closed h0 hl h1, hr⟩

end Inox.Joined
