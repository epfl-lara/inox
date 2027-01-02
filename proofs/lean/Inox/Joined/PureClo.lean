/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PureTys
public import Inox.Joined.InstTyping
public import Inox.Joined.ApplyAdmitted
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
# The closures of pure lambdas

The semantics admits the closures of pure lambdas that type check, without type bindings. A closure with type bindings is
equivalent to one without, of the lambda with the types that they give in place of its type parameters (`ev_given`), where
these have no refinements. So it is admitted too (`admissible_pure`), whether the program has this lambda or not.
-/

namespace Inox.Joined

open Inox.Semantics Inox.TypeSubst
open Inox.Quotient (simpleT simpleA)
open Inox.Semantics.Intended (resolveT resolveA)

theorem tsubOn_given (tys : List TypeBinding) : TSubOn (plainS tys) (givenS tys) tys [] := fun x hx => by
  have h : simpleT (resolveT tys (.TypeParameter x)) = true := hx
  obtain ⟨h1, h2⟩ := (pair_resolved _ tys (Nat.lt_succ_self _) _).1 (.TypeParameter x)
    (Nat.lt_succ_self _) (Inox.Quotient.erase_simple _ h)
  rw [(simple_subst tys _ h).2, h2, h1]

/-- A closure is equivalent to that of the lambda with the types that the type bindings give in place of its type parameters,
without type bindings. -/
theorem ev_given {tys : List TypeBinding} {ps : List Param} {b : Expr} (hp : psubst (outS (plainS tys)) ps = ps)
    (hb : Inox.TypeSubst.esubst (outS (plainS tys)) b = b) (vars : List Binding) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env tys vars))
      (.ClosureV (psubst (givenS tys) ps) (Inox.TypeSubst.esubst (givenS tys) b) (.Env [] vars)) := by
  have hS := tsubOn_given tys
  obtain ⟨xs, hx, dx⟩ := Equivalent.refl_params ps [] Equivalent.Diag.nil fun x t _ rho hd =>
    Equivalent.refl_type (Equivalent.TEq.self tys) hd t
  obtain ⟨ys, hy, dy⟩ :=
    Equivalent.refl_expr (Equivalent.TEq.self tys) (Equivalent.Diag.bind Equivalent.Diag.nil ps) b
  refine Equivalent.ev_closure (pairs := xs ++ ys) ?_ ?_
  · rw [inst_params ps [] hp fun x t _ => (inst_all hS _).2 t (Nat.lt_succ_self _),
      bind_pairs_psubst, (inst_all hS _).1 b (Nat.lt_succ_self _) hb, hx, hy]
    simp [join_pairs]
  · rw [Equivalent.captures_iff]
    intro x y hm
    have hxy : x = y := by
      rcases List.mem_append.1 hm with hm | hm
      · exact dx x y hm
      · exact dy x y hm
    subst hxy
    exact Equivalent.lookup_refl _ _ fun v _ => Equivalent.eqv_refl v

section
variable {O : Oracle} {P : Program}

/-- An expression type checks with the types that the type bindings give in place of its type parameters, where it does with these as
their types. -/
theorem tcE_given (hO : O.SoundRest) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) {e : Expr} {U : Ty}
    (hX : Inox.TypeSubst.esubst (outS (plainS tys)) e = e) (hT : tcE (pCs P) (pSs P) GT σ Γ e = some U) :
    ∃ GT', GTOk P GT' ∧ InstAgree GT GT' ∧ tcE (pCs P) (pSs P) GT' [] Γ (Inox.TypeSubst.esubst (givenS tys) e) = some U := by
  obtain ⟨gt, hg, hA, -⟩ := gtOk_merge hGT hGT
  obtain ⟨ps, hp, hd⟩ : ∃ ps, pair_expr tys [] [] e (Inox.TypeSubst.esubst (givenS tys) e) = some ps ∧ Inox.Equivalent.Diag ps := by
    obtain ⟨ys, hy, dy⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil e
    exact ⟨ys, by rw [(inst_all (tsubOn_given tys) _).1 e (Nat.lt_succ_self _) hX, hy], dy⟩
  obtain ⟨gt', hg', hA', H⟩ := exists_variants hg (Inox.QEquiv.subPair_env hO tys []) e
    (Inox.TypeSubst.esubst (givenS tys) e)
  have hc : Inox.QEquiv.CRel [] ps (pCtx Γ) (pCtx Γ) := fun x y qs hq hm => by
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    rw [hd x y (hm _ List.mem_cons_self)]
  have e1 := H [] ps _ _ hp hc
  refine ⟨instL gt', gtOk_of_instances_ok hg', instAgree_trans hA hA', ?_⟩
  have hσ : SubstAgree σ (ctxL (env_subst O tys)) := fun T =>
    (tyAgree_erase (tyAgree_env_subst hO tys) T).symm.trans (tyAgree_erase hag T)
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  simp only [pCs, pSs] at hT ⊢
  rw [type_of_eq fs cs ss is eqs fx gt' _ e (Nat.lt_succ_self _),
    type_of_eq fs cs ss is eqs fx gt' _ _ (Nat.lt_succ_self _), ctxL_pCtx,
    show ctxL (env_subst O []) = [] by simp [env_subst, ctxL],
    tcE_mono_of (instAgree_trans hA hA') hσ e (ctxAgree_refl _) U hT] at e1
  exact e1.symm

/-- The types that the parameters of a pure lambda stand for are those that the type bindings give. -/
theorem given_types {σ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) : ∀ {Ts : List Ty},
    Ts.all (argAt (pSs P) tys) = true → erase_all ((dsubsts (givenS tys) Ts).map (esubst fun x => List.lookup x [])) =
      erase_all (Ts.map (esubst fun x => σ.lookup x))
  | [], _ => by simp [dsubsts]
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := (Bool.and_eq_true _ _ ▸ (show argAt (pSs P) tys T = true from h.1)).1
    simp only [dsubsts, List.map_cons, erase_all, given_types hag h.2, List.cons.injEq, and_true]
    rw [(simple_subst tys T h1).2, ← tyAgree_erase hag T, esubst_nil, erase_erase]

/-- **The semantics admits the closures of pure lambdas that type check**, where their types stand for declared types
without refinements: the program need not have these lambdas. -/
theorem admissible_pure (hO : O.SoundRest) (hD : DistinctEv O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding} {vs : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ tys) (ht : typesE (argAt (pSs P) tys) (.Lambda ps b) = true) (hbd : CtxBound Γ vs (.Lambda ps b))
    (hdecl : DeclFree (pSs P) Γ (.Lambda ps b)) {A : Ask} [AsksAdmissible A O P] (hval : CtxVA A P Γ vs) :
    admissible O P (O.lambdas P) (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true := by
  have hid := typesE_id (σ := outS (plainS tys)) (fun T hT => (simple_subst tys T (by
    simp only [argAt, Bool.and_eq_true] at hT; exact hT.1)).1) _ ht
  have hdt := typesE_subst (σ := givenS tys) (q' := declared_type (pSs P)) (fun T hT => by
    simp only [argAt, Bool.and_eq_true] at hT
    rw [(simple_subst tys T hT.1).2]; exact hT.2) _ ht
  have hocc := fun z => occ_inst (givenS_erased tys) z (.Lambda ps b)
  simp only [Inox.TypeSubst.esubst, Expr.Lambda.injEq] at hid hdt hocc
  simp only [typesE, Bool.and_eq_true] at ht hdt
  obtain ⟨GT', hGT', -, hU⟩ := tcE_given hO hGT hag hid.2 hb
  have hE := given_types (P := P) hag ht.1
  rw [← param_types_psubst] at hE
  rw [Inox.QEquiv.admissible_ev P _ _ (ev_given hid.1 hid.2 vs), ← hE]
  refine admissible_of_clo (A := A) hD hO hGT' (σ := []) (Γ := Γ) ?_ tyAgree_nil (typesE_pure (fun _ h => h) _ hdt.2)
    (reads_declared_of_declared (declared_params_all (fun _ h => h) hdt.1))
    (fun x hx => hbd x (by rw [← hocc]; exact hx)) (fun x T hT hx => hdecl x T hT (by rw [← hocc]; exact hx)) hval
  rw [param_ids_psubst, hE]; exact hU
end

end Inox.Joined
