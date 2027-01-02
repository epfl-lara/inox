/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.DeclaredErase
public import Inox.Joined.AsmTyped
import all Inox.Semantics

@[expose] public section

/-!
# What a program assumes, checked once with its type parameters

`FoAsms` asks that what the code of the program assumes of values that evaluation tells apart type checks, at each instance
of the functions, and in each closure that the semantics admits. The program has finitely many bodies, and its closures match
listed lambdas up to names and type bindings. So it is enough to ask it of the bodies of the functions, of the
interpretations and of the listed lambdas, with their type parameters for themselves (`RootOk`):

- an instance of a body comes to the assumptions of the body, in contexts where the type parameters are replaced
  (`asmOf_generic`);
- the body of a closure comes to assumptions that match those of the body that it matches (`asmOf_pair`), and they
  type check alike (`opT_pair`).

`foAsms_of_roots` puts these together.
-/

namespace Inox.Joined

open Inox.Semantics Inox.QEquiv
open Inox.Equivalent (EV)

section
variable {P : Program}

/-- The instance of a body comes to the assumptions of the body, in contexts with its type parameters replaced. -/
theorem asmOf_generic {GT0 GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {dF dU dS : Id → Bool}
    (hs : TysSubst P dF dU dS GT0 GT σ) {Γ Δ : List (Id × Ty)} {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) :
    ∀ {Γ0 : List (Id × Ty)} {T0 : Ty}, opsE dF dU dS e = true → CtxSubst σ Γ0 Γ →
      tcE (pCs P) (pSs P) GT0 [] Γ0 e = some T0 → ∃ Δ0, AsmOf P GT0 [] Γ0 e Δ0 p ∧ CtxSubst σ Δ0 Δ := by
  induction h with
  | here => exact fun _ hC _ => ⟨_, .here, hC⟩
  | kid ha hk ih =>
    intro Γ0 T0 ho hC hT
    obtain ⟨U0, hU0⟩ := tcE_kid hT ha (asmOf_not_error hk)
    obtain ⟨Δ0, h0, hr⟩ := ih (opsE_kid ho ha) hC hU0
    exact ⟨Δ0, .kid ha h0, hr⟩
  | letV ha _ ih =>
    intro Γ0 T0 ho hC hT
    simp only [opsE, Bool.and_eq_true] at ho
    simp only [tcE] at hT
    split at hT
    · rename_i U0 hU0
      obtain ⟨Δ0, h0, hr⟩ := ih ho.2 (hC.cons (hs _ ho.1 hC hU0 ha)) hT
      exact ⟨Δ0, .letV hU0 h0, hr⟩
    · cases hT
  | letA _ ih =>
    intro Γ0 T0 ho hC hT
    simp only [opsE, Bool.and_eq_true] at ho
    simp only [tcE] at hT
    split at hT
    · rename_i U0 hU0
      obtain ⟨Δ0, h0, hr⟩ := ih ho.1 hC hU0
      exact ⟨Δ0, .letA h0, hr⟩
    · cases hT
  | @lam Γ Δ p ps b _ ih =>
    intro Γ0 T0 ho hC hT
    simp only [opsE] at ho
    obtain ⟨U0, hU0⟩ := tcE_lam_typed hT
    have hp : CtxSubst σ (paramCtx [] ps) (paramCtx σ ps) := by
      simp only [paramCtx]
      rw [esubsts_nil]
      exact ctxSubst_zip _ (by rw [erase_all_erase_all])
    obtain ⟨Δ0, h0, hr⟩ := ih ho (hp.append hC) hU0
    exact ⟨Δ0, .lam h0, hr⟩

/-! ## Assumptions of matching expressions -/

/-- Types that match stand for the same type. -/
def TysPair (σ σ' : List (Id × Ty)) (ta tb : List TypeBinding) : Prop :=
  ∀ (rho : List IdPair) (t u : Ty) (ps : List IdPair), pair_type ta tb rho t u = some ps →
    erase (esubst (fun x => σ.lookup x) t) = erase (esubst (fun x => σ'.lookup x) u)

section
variable {σ σ' : List (Id × Ty)} {ta tb : List TypeBinding} {GT GT' : List (Callee × List Ty × List Ty × Ty)}

theorem TysPair.params (H : TysPair σ σ' ta tb) : ∀ {ps qs : List Param} {rho xs : List IdPair},
    pair_params ta tb rho ps qs = some xs → erase_all ((param_types ps).map (esubst fun x => σ.lookup x)) =
      erase_all ((param_types qs).map (esubst fun x => σ'.lookup x))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [pair_params] at h
  | .Param _ _ :: _, [], _, _, h => by simp [pair_params] at h
  | .Param x t :: ps, .Param y u :: qs, rho, _, h => by
    simp only [pair_params] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := join_iff.1 h
    simp only [param_types, List.map_cons, erase_all, H _ _ _ _ h1, H.params h2]

theorem tysPair_of {O : Oracle} (hO : O.SoundRest) (hag : TyAgree σ ta) (hag' : TyAgree σ' tb) : TysPair σ σ' ta tb := by
  intro rho t u ps h
  have hσ : ∀ {σ : List (Id × Ty)} {tys : List TypeBinding}, TyAgree σ tys → ∀ T,
      erase (subst_type (env_subst O tys) T) = erase (esubst (fun x => σ.lookup x) T) := fun {σ tys} hag T => by
    rw [subst_type_eq]; exact (tyAgree_erase (tyAgree_env_subst hO tys) T).symm.trans (tyAgree_erase hag T)
  rw [← hσ hag, ← hσ hag']
  exact Inox.QEquiv.subPair_env hO ta tb rho t u ps h

/-- The contexts of the bodies of matching lambdas are related by their match. -/
theorem crel_body {rho xs Q : List IdPair} {ps qs : List Param} {Γ1 Γ2 : List (Id × Ty)} (H : TysPair σ σ' ta tb)
    (h : pair_params ta tb rho ps qs = some xs) (hc : CRel rho Q (eCtx Γ1) (eCtx Γ2)) :
    CRel (bind_pairs ps qs rho) Q (eCtx (paramCtx σ ps ++ Γ1)) (eCtx (paramCtx σ' qs ++ Γ2)) := by
  have hlen := Inox.Equivalent.pair_params_length h
  have hl : (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))).length = ps.length := by
    simp only [erase_all_len, List.length_map, Inox.QEquiv.param_types_length]
  refine crel_congr (Inox.QEquiv.CRel.binds ps qs _ hlen hl hc) ?_ ?_
  · rw [ctxL_append, ctxL_zip, eCtx_eq, eCtx_eq, paramCtx, List.map_append, zip_map_erase, erase_all_erase_all]
  · rw [ctxL_append, ctxL_zip, eCtx_eq, eCtx_eq, paramCtx, List.map_append, zip_map_erase, erase_all_erase_all, H.params h]

/-- **The assumptions that an expression comes to, a matching one that type checks comes to as well**: matching ones, in
contexts that the match relates. -/
theorem asmOf_pair (HT : LetsPair P GT GT' σ σ' ta tb) (H : TysPair σ σ' ta tb) {Q : List IdPair} {Γ1 Δ1 : List (Id × Ty)}
    {e1 p1 : Expr} (h : AsmOf P GT σ Γ1 e1 Δ1 p1) :
    ∀ {rho ps : List IdPair} {e2 : Expr} {Γ2 : List (Id × Ty)} {T2 : Ty}, pair_expr ta tb rho e1 e2 = some ps →
      (∀ q ∈ ps, q ∈ Q) → CRel rho Q (eCtx Γ1) (eCtx Γ2) → tcE (pCs P) (pSs P) GT' σ' Γ2 e2 = some T2 →
        ∃ Δ2 p2 rho' ps', AsmOf P GT' σ' Γ2 e2 Δ2 p2 ∧ pair_expr ta tb rho' p1 p2 = some ps' ∧ (∀ q ∈ ps', q ∈ Q) ∧
          CRel rho' Q (eCtx Δ1) (eCtx Δ2) := by
  induction h with
  | here =>
    intro rho ps e2 Γ2 T2 hp hQ hc _
    cases e2 <;> unfold pair_expr at hp <;> try cases hp
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 hp
    exact ⟨_, _, rho, xs, .here, h1, fun q h => hQ q (List.mem_append_left _ h), hc⟩
  | kid ha hin ih =>
    intro rho ps e2 Γ2 T2 hp hQ hc ht
    obtain ⟨a2, ha2, qs, hq, hm⟩ := forall₂_mem_rel (pair_valKids hp) ha
    have hne : isError a2 = false := by
      cases h : isError a2
      · rfl
      · rw [isError_iff] at h; subst h
        have := asmOf_not_error hin
        rw [pair_error_inv hq] at this; cases this
    obtain ⟨U, hU⟩ := tcE_kid ht ha2 hne
    obtain ⟨Δ2, p2, rho', ps', h1, h2⟩ := ih hq (fun q h => hQ q (hm q h)) hc hU
    exact ⟨Δ2, p2, rho', ps', .kid ha2 h1, h2⟩
  | @letV Γ Δ p y a c U ha hin ih =>
    intro rho ps e2 Γ2 T2 hp hQ hc ht
    obtain ⟨y', a', c', xs, ys, rfl, h1, h2, rfl⟩ := pair_let_inv hp
    obtain ⟨U', hU', hc'⟩ := tcE_let_inv ht
    have hE := HT rho xs _ _ _ _ _ _ h1 (hc.mono fun q h => hQ q (List.mem_append_left _ h)) ha hU'
    have hc2 : CRel (.IdPair y y' :: rho) Q (eCtx ((y, U) :: Γ)) (eCtx ((y', U') :: Γ2)) := by
      rw [eCtx_cons, eCtx_cons, ← hE]; exact hc.cons _ _ _
    obtain ⟨Δ2, p2, rho', ps', r1, r2⟩ := ih h2 (fun q h => hQ q (List.mem_append_right _ h)) hc2 hc'
    exact ⟨_, p2, _, ps', .letV hU' r1, r2⟩
  | letA hin ih =>
    intro rho ps e2 Γ2 T2 hp hQ hc ht
    obtain ⟨y', a', c', xs, ys, rfl, h1, h2, rfl⟩ := pair_let_inv hp
    obtain ⟨U', hU', -⟩ := tcE_let_inv ht
    obtain ⟨Δ2, p2, rho', ps', r1, r2⟩ := ih h1 (fun q h => hQ q (List.mem_append_left _ h)) hc hU'
    exact ⟨Δ2, p2, rho', ps', .letA r1, r2⟩
  | @lam Γ Δ p qs b hin ih =>
    intro rho ps e2 Γ2 T2 hp hQ hc ht
    obtain ⟨qs', c, rfl⟩ := pair_lambda_inv hp
    unfold pair_expr at hp
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 hp
    obtain ⟨U', hU'⟩ := tcE_lam_typed ht
    obtain ⟨Δ2, p2, rho', ps', r1, r2⟩ := ih h2 (fun q h => hQ q (List.mem_append_right _ h)) (crel_body H h1 hc) hU'
    exact ⟨Δ2, p2, rho', ps', .lam r1, r2⟩
end
end

/-! ## Bodies that are checked once -/

section
variable {P : Program}

/-- The types of `σ` are of the sorts of the program. -/
def SubDecl (P : Program) (σ : List (Id × Ty)) : Prop :=
  ∀ x T, σ.lookup x = some T → declared_type (pSs P) (erase T) = true

theorem subDecl_zip (xs : List Id) {Ts : List Ty} (h : declared_types (pSs P) Ts = true) : SubDecl P (xs.zip Ts) := by
  intro x T hT
  obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hT
  have hm : (x, T) ∈ xs.zip Ts := by rw [e]; simp
  exact Inox.Semantics.declared_erase _ _ (Inox.Semantics.declared_types_mem _ h T (List.of_mem_zip hm).2)

theorem subDecl_ctxL : ∀ {s : List Param}, declared_params (pSs P) s = true → SubDecl P (ctxL s)
  | [], _, _, _, h => by simp [ctxL] at h
  | .Param y U :: s, hd, x, T, h => by
    simp only [declared_params, Bool.and_eq_true] at hd
    simp only [ctxL, List.map_cons, List.lookup_cons] at h
    split at h
    · cases h; exact Inox.Semantics.declared_erase _ _ hd.1
    · exact subDecl_ctxL hd.2 x T h

/-- The proposition `p` of the context `Δ0` is about values that evaluation tells apart only where it type checks, whatever
its type parameters stand for. -/
def FoSpec (P : Program) (Δ0 : List (Id × Ty)) (p : Expr) : Prop :=
  ∀ σ Δ, SubDecl P σ → CtxSubst σ Δ0 Δ → eqVarsE (pCs P) (pSs P) Δ p = true → ∃ GT', GTOk P GT' ∧ opT P GT' σ (eraseCtx Δ) p = true

/-- The body `e` type checks with its type parameters for themselves, and what it assumes is of `FoSpec`. -/
def RootOk (P : Program) (S : USig) (Γ0 : List (Id × Ty)) (e : Expr) : Prop :=
  ∃ GT0 T0, GTSig P S GT0 ∧ tcE (pCs P) (pSs P) GT0 [] Γ0 e = some T0 ∧ ∀ Δ0 p, AsmOf P GT0 [] Γ0 e Δ0 p → FoSpec P Δ0 p

/-- `RootOk` of the bodies of the functions, of the interpretations and of the listed lambdas that assume something. The
functions that such a lambda calls have results that mention only their own type parameters (`LamDeclares`). The bodies may type
check with other types `S0` of the uninterpreted functions than those with which the lambdas are listed. -/
structure RootsOk (P : Program) (S0 S : USig) : Prop where
  sigs0 : SigsOk P S0
  sigs : SigsOk P S
  closed : closedTC P = true
  fn : ∀ f tparams ids pts r body, FunDef.FunDef f tparams ids pts r body ∈ progFuns P → (∃ p, Assumed p body) →
    RootOk P S0 (ids.zip (erase_all pts)) body
  it : ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P → (∃ p, Assumed p body) →
    RootOk P S0 (qs.zip (erase_all pts)) body
  lams : ∀ Δ ps b, (Δ, ps, b) ∈ listedLams P S → (∃ p, Assumed p b) →
    opsE (fnFits P) (sigFits S) (selFits P) b = true ∧ RootOk P S (lamCtx ps (ctxL (lamFrees Δ ps b))) b

theorem eqVarsE_crel {cs : List Constructor} {ss : List ADTSort} {ta tb : List TypeBinding} {rho ps : List IdPair}
    {Δ1 Δ2 : List (Id × Ty)} {p q : Expr} (hp : pair_expr ta tb rho p q = some ps) (hc : CRel rho ps (eCtx Δ1) (eCtx Δ2))
    (h : eqVarsE cs ss Δ1 p = true) : eqVarsE cs ss Δ2 q = true := by
  simp only [eqVarsE, eqVars, List.all_eq_true] at h ⊢
  intro y hy
  obtain ⟨x, qs, hq, hm, hx⟩ := (Inox.QEquiv.cv_expr hp).2 y (fvE_complete q hy)
  have h := h x (fvE_sound p hx)
  have e := hc x y qs hq hm
  rw [ctx_type_eCtx, ctx_type_eCtx] at e
  rw [ibVarTy_map_erase] at h ⊢
  rw [← e]; exact h

/-- What the instance of a body that is checked once assumes type checks. -/
theorem foTyped_of_root {S : USig} (hS : SigsOk P S) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ0 Γ : List (Id × Ty)} {e : Expr} {dF dU dS : Id → Bool} (hfit : OpsFit P S σ dF dU dS) (hops : opsE dF dU dS e = true)
    (hR : (∃ p, Assumed p e) → RootOk P S Γ0 e) (hd : SubDecl P σ) (hC : CtxSubst σ Γ0 Γ) : FoTyped P GT σ Γ e := by
  intro Δ p hp he
  obtain ⟨GT0, T0, h0, hT0, hF⟩ := hR ⟨p, hp.assumed⟩
  obtain ⟨Δ0, hp0, hr⟩ := asmOf_generic (tysSubst_of h0 (hGT.sig hS) hfit) hp hops hC hT0
  exact hF Δ0 p hp0 σ Δ hd hr (eqVarsE_of he)

theorem zip_tps_bound {tparams : List Id} {f : Id} {ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hm : FunDef.FunDef f tparams ids pts r body ∈ progFuns P) {tps : List Ty} (x : Id)
    (hx : ((tparams.zip tps).lookup x).isSome = true) : (boundTps P).contains x = true := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hT
  have h : (x, T) ∈ tparams.zip tps := by rw [e]; simp
  exact List.contains_iff_mem.2 (List.mem_flatMap.2 ⟨_, hm, (List.of_mem_zip h).1⟩)

open Classical in
/-- **What a program assumes of values that evaluation tells apart type checks**, where its bodies and its listed lambdas do
with their type parameters for themselves. -/
theorem foAsms_of_roots {O : Oracle} (hO : O.Sound) {S0 S : USig} (hLL : LamsListed O P S)
    (hR : RootsOk P S0 S) : FoAsms O P where
  fn {GT} hGT q hq g hg {nm tparams ids pts t body} hl := by
    obtain ⟨_, _, _, _, _, _, hl', -, ⟨hTs, -, hd, -⟩, -⟩ := hGT.fn hq hg
    cases hl.symm.trans hl'
    obtain ⟨rfl, hmem⟩ := lookup_fun_mem_na hl
    exact foTyped_of_root hR.sigs0 hGT (opsFit_free (zip_tps_bound hmem) hR.closed hR.sigs0) (opsE_true _)
      (hR.fn _ _ _ _ _ _ hmem) (subDecl_zip _ hd) (ctxSubst_zip ids hTs)
  it {GT} hGT q hq f hf {f' us ps pts t body} hl := by
    obtain ⟨-, f2, us2, qs2, pts2, r2, body2, hl2, -, ⟨hTs, -⟩, -⟩ := hGT.unint hq hf
    cases hl.symm.trans hl2
    obtain ⟨rfl, -, hmem⟩ := lookup_interpretation_spec hl
    exact foTyped_of_root hR.sigs0 hGT (opsFit_free (fun _ hx => by simp at hx) hR.closed hR.sigs0) (opsE_true _)
      (hR.it _ _ _ _ _ _ hmem) (fun _ _ h => by simp at h) (ctxSubst_zip ps (by rw [hTs, esubsts_nil]))
  clo {GT σ Γ ps b U tys vs} hGT hU hbd hval hag h0 := by
    intro Δ p hin he
    have hO := hO.toSoundRest
    unfold admissible at h0
    obtain ⟨w, gt, hg⟩ := of_decide_eq_true h0
    simp only [Bool.and_eq_true] at hg
    obtain ⟨hev, hgt, hk⟩ := hg
    obtain ⟨qs, c, tw, vw, pairs, rfl, hj, hcap⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 hj
    have hag' := tyAgree_env_subst hO tw
    simp only [erase] at hk
    rw [value_checks] at hk
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
    obtain ⟨-, hk | hk⟩ := hk
    · -- a pure lambda assumes nothing
      obtain ⟨_, _, _, _, pairs', e', hj', -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm hev)
      cases e'
      obtain ⟨_, _, -, hj', -⟩ := join_iff.1 hj'
      obtain ⟨q, _, _, hc, -⟩ := assumed_pair hin.assumed hj'
      have := not_assumed_of_pure (ss := program_sorts P) hc
      rw [hk.1.1.1] at this; cases this
    · obtain ⟨cx0, hk⟩ := of_decide_eq_true hk
      obtain ⟨⟨⟨⟨hmem, -⟩, hsd⟩, ⟨hb0, hcv⟩, hkw⟩, hu⟩ := hk
      simp only [is_type] at hu
      split at hu
      swap
      · cases hu
      next u hu' =>
      have hbw := ctxBound_of hb0 hcv
      obtain ⟨gt0, rfl⟩ : ∃ gt, instL gt = GT := ⟨_, instL_surj hGT.shape⟩
      obtain ⟨gt3, hg3, hA, hA'⟩ := (instances_ok_of_gtOk hGT).merge hgt
      have hcr0 : CRel [] (xs ++ ys) (eCtx Γ) (eCtx (ctxL _)) :=
        crel_of (pair_lambda hj) hcap hbd hbw fun x T a y T' b' hT ha hT' hb' hab => by
          have h1 := (hval x T a hT ha).weak (O := O)
          have h2 : TCW O P (erase T') b' := tcva_of_checks hO askChecked_none hgt _ b'
            (Nat.lt_succ_self _) _ (erase_erase T') (captured_vals hkw y T' b' rfl hT' hb')
          simpa only [erase_erase] using tcv_type_ev hO h1 h2 hab
      have hTP := tysPair_of hO hag hag'
      have hc := crel_body hTP h1 hcr0
      have ht := tcE_of_type_of hu'
      have hctx : ∀ cx, ctxL (append_params (zip_params (param_ids qs)
          (erase_all (subst_types (env_subst O tw) (param_types qs)))) cx) =
            paramCtx (ctxL (env_subst O tw)) qs ++ ctxL cx := fun cx => by
        rw [ctxL_append, ctxL_zip, paramCtx, subst_types_map]
      rw [hctx] at ht
      obtain ⟨Δ2, q, rho', ps', hin2, hpq, hQ, hc'⟩ := asmOf_pair (letsPair_of hO hg3 hA hA' hag hag') hTP hin h2
        (fun q h => List.mem_append_right _ h) hc ht
      obtain ⟨Δ0, rfl, hl⟩ := (hLL _ _ _).1 hmem
      obtain ⟨hops, GT0, T0, h0, hT0, hF⟩ := hR.lams _ _ _ hl ⟨q, hin2.assumed⟩
      have hCs := ctxSubst_body (env_subst O tw) qs (lamFrees Δ0 qs c)
      rw [hctx] at hCs
      have hGT' := gtOk_of_instances_ok hgt
      obtain ⟨Δ01, hp0, hr⟩ := asmOf_generic (tysSubst_of h0 (hGT'.sig hR.sigs) (opsFit_closed P S _)) hin2
        hops hCs hT0
      have hcp := hc'.mono hQ
      obtain ⟨GT1, hG1, ht1⟩ := hF Δ01 q hp0 _ _ (subDecl_ctxL hsd) hr (eqVarsE_crel hpq hcp (eqVarsE_of he))
      -- back to the closure
      obtain ⟨ps'', hqp, hsw⟩ := (Inox.PairTrans.sw_all _ tys tw (Nat.lt_succ_self _) _).1 p (Nat.lt_succ_self _) rho' q ps' hpq
      have hcs := crel_swap hcp hsw
      obtain ⟨g1, rfl⟩ : ∃ gt, instL gt = GT1 := ⟨_, instL_surj hG1.shape⟩
      rw [eraseCtx, ← eCtx_eq] at ht1
      obtain ⟨gt', hg', -, ht2⟩ := opT_pair (subPair_swap (Inox.QEquiv.subPair_env hO tys tw)) _ q p (Nat.lt_succ_self _)
        (instances_ok_of_gtOk hG1) hqp hcs ht1
      refine ⟨instL gt', gtOk_of_instances_ok hg', ?_⟩
      rw [eCtx_eq] at ht2
      exact opT_mono_of (σ := ctxL (env_subst O tys)) (σ' := σ) (instAgree_refl _) (fun T =>
        (tyAgree_erase hag T).symm.trans (tyAgree_erase (tyAgree_env_subst hO tys) T)) _ p (Nat.lt_succ_self _) (ctxAgree_refl _) ht2
end

end Inox.Joined
