/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmSpec
public import Inox.Joined.EvalAdmitted
import all Inox.Semantics

@[expose] public section

/-!
# What a program assumes, checked in its bodies

`RootsOk` asks for the type check of what the bodies of the functions, the interpretations and the listed lambdas of a program
assume. The listed lambdas are those of the bodies, in the contexts of their free variables, so what they assume is what the
bodies assume, in contexts that agree on its free variables (`asmOf_free`). So it is enough to check the bodies of the functions
and of the interpretations (`BodiesOk`, `rootsOk_of_bodies`).
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {P : Program}

/-- The assumption `p` of the context `Δ` isn't about values that evaluation tells apart, or type checks once. -/
def AsmChecked (P : Program) (Δ : List (Id × Ty)) (p : Expr) : Prop := eqVarsE (pCs P) (pSs P) Δ p = false ∨ SpecOk P Δ p

/-- The body `e` type checks with its type parameters for themselves, and so does what it assumes. -/
def BodyOk (P : Program) (S : USig) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∃ GT T, GTSig P S GT ∧ tcE (pCs P) (pSs P) GT [] Γ e = some T ∧ ∀ Δ p, AsmOf P GT [] Γ e Δ p → AsmChecked P Δ p

/-- Contexts that agree on the variables of `fvE p` have the same types for them. -/
theorem fvCtx_congr {Δ Δ' : List (Id × Ty)} {p : Expr} (h : ∀ x ∈ fvE p, ibVarTy Δ x = ibVarTy Δ' x) :
    fvCtx Δ p = fvCtx Δ' p ∧ varTps Δ p = varTps Δ' p := by
  unfold fvCtx varTps
  generalize fvE p = l at h
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons z l ih =>
    have ih := ih fun x hx => h x (.tail _ hx)
    simp only [List.filterMap_cons, List.flatMap_cons, h z (.head _), ih.1, ih.2, and_self]

theorem AsmChecked.congr {Δ Δ' : List (Id × Ty)} {p : Expr} (h : ∀ x, occurs_free x p = true → ibVarTy Δ x = ibVarTy Δ' x)
    (hp : AsmChecked P Δ p) : AsmChecked P Δ' p := by
  have h : ∀ x ∈ fvE p, ibVarTy Δ x = ibVarTy Δ' x := fun x hx => h x (fvE_complete p hx)
  refine hp.imp (fun hp => ?_) fun ⟨G, h1, h2, h3⟩ => ?_
  · rw [← hp]
    simp only [eqVarsE, eqVars, ibVarTy_map_erase]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun x hx => by rw [h x hx]
  · obtain ⟨e1, e2⟩ := fvCtx_congr h
    exact ⟨G, h1, e1 ▸ h2, e2 ▸ h3⟩

/-- **What an expression assumes, it assumes in contexts that agree on its free variables**, in such contexts. -/
theorem asmOf_free {O : Oracle} (hO : O.SoundRest) {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)}
    {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) : ∀ {Γ' : List (Id × Ty)}, (∀ x, occurs_free x e = true → ibVarTy Γ x = ibVarTy Γ' x) →
      ∃ Δ', AsmOf P GT σ Γ' e Δ' p ∧ ∀ x, occurs_free x p = true → ibVarTy Δ x = ibVarTy Δ' x := by
  induction h with
  | here => exact fun h => ⟨_, .here, fun x hx => h x (by simp [occurs_free, hx])⟩
  | kid ha _ ih =>
    intro Γ' h
    obtain ⟨Δ', h1, h2⟩ := ih fun x hx => h x (occurs_kid ha hx)
    exact ⟨Δ', .kid ha h1, h2⟩
  | @letV Γ Δ p y a c U ha _ ih =>
    intro Γ' h
    obtain ⟨Δ', h1, h2⟩ := ih (Γ' := (y, U) :: Γ') fun x hx => by
      simp only [ibVarTy]
      split
      · rfl
      · rename_i hne; exact h x (by simp [occurs_free, hx, hne])
    exact ⟨Δ', .letV ((tcE_free_congr hO fun x hx => h x (by simp [occurs_free, hx])).symm.trans ha) h1, h2⟩
  | letA _ ih =>
    intro Γ' h
    obtain ⟨Δ', h1, h2⟩ := ih fun x hx => h x (by simp [occurs_free, hx])
    exact ⟨Δ', .letA h1, h2⟩
  | @lam Γ Δ p ps b _ ih =>
    intro Γ' h
    obtain ⟨Δ', h1, h2⟩ := ih (Γ' := (param_ids ps).zip (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ')
      fun x hx => by
        rw [ibVarTy_append, ibVarTy_append]
        cases hz : ibVarTy ((param_ids ps).zip (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))) x with
        | some V => rfl
        | none =>
          have hm := mem_id_of_zip_none (by rw [erase_all_len, List.length_map, ids_len_param_types]) hz
          simp only [Option.none_or]
          exact h x (by simp [occurs_free, hm, hx])
    exact ⟨Δ', .lam h1, h2⟩

/-- What an expression that type checks with consistent instances assumes with others, it assumes with them. -/
theorem AsmOf.sig {S : USig} {GT1 GT2 : List (Callee × List Ty × List Ty × Ty)} (h1 : GTSig P S GT1) (h2 : GTSig P S GT2)
    {σ Γ Δ : List (Id × Ty)} {e p : Expr} {T : Ty} (hT : tcE (pCs P) (pSs P) GT1 σ Γ e = some T)
    (h : AsmOf P GT2 σ Γ e Δ p) : AsmOf P GT1 σ Γ e Δ p :=
  (h.mono (instAgree_shadow_sig h1 h2)).back (instAgree_append GT1 GT2) hT

theorem BodyOk.lambda {S : USig} {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} (hg : Generic P S Γ (.Lambda ps b))
    (h : BodyOk P S (paramCtx [] ps ++ Γ) b) : BodyOk P S Γ (.Lambda ps b) := by
  obtain ⟨GT, T, hGT, hT⟩ := hg
  obtain ⟨GT1, T1, hGT1, hT1, hA⟩ := h
  refine ⟨GT, T, hGT, hT, fun Δ p hp => ?_⟩
  cases hp with
  | kid ha => simp [valKids] at ha
  | lam hp => exact hA Δ p (hp.sig hGT1 hGT hT1)

/-- What holds of a lambda holds of its body, in the context of the free variables of the lambda. -/
theorem BodyOk.body {O : Oracle} (hO : O.SoundRest) {S : USig} {Γ : List (Id × Ty)}
    (hΓ : ∀ x U, ibVarTy Γ x = some U → erase U = U) {ps : List Param} {b : Expr} (h : BodyOk P S Γ (.Lambda ps b)) :
    BodyOk P S (lamCtx ps (ctxL (lamFrees Γ ps b))) b := by
  obtain ⟨GT, T, hGT, hT, hA⟩ := h
  obtain ⟨U, hU⟩ := body_lamCtx hO hΓ hT
  refine ⟨GT, U, hGT, hU, fun Δ p hp => ?_⟩
  have hl : (param_ids ps).length = (erase_all (param_types ps)).length := by
    rw [erase_all_len, ids_len_param_types]
  obtain ⟨Δ', h1, h2⟩ := asmOf_free hO hp (Γ' := paramCtx [] ps ++ Γ) fun x hx => by
    have e1 : paramCtx [] ps = (param_ids ps).zip (erase_all (param_types ps)) := by rw [paramCtx]; rw [esubsts_nil]
    rw [e1, ibVarTy_append, lamCtx, ibVarTy_append]
    cases hz : ibVarTy ((param_ids ps).zip (erase_all (param_types ps))) x with
    | some V => rfl
    | none =>
      have hm := mem_id_of_zip_none hl hz
      simp only [Option.none_or]
      rw [← ctx_type_eq, lamFrees, freeCtx_type, ctx_type_eCtx, ite_eq_left (by simp [occurs_free, hm, hx])]
      cases hv : ibVarTy Γ x with
      | none => rfl
      | some V => simp [hΓ x V hv]
  exact (hA Δ' p (.lam h1)).congr fun x hx => (h2 x hx).symm

theorem erased_cons {Γ : List (Id × Ty)} (hΓ : ∀ x U, ibVarTy Γ x = some U → erase U = U) {y : Id} {V : Ty} (hV : erase V = V) :
    ∀ x U, ibVarTy ((y, V) :: Γ) x = some U → erase U = U := fun x U h => by
  simp only [ibVarTy] at h
  split at h
  · cases h; exact hV
  · exact hΓ x U h

/-- **The lambdas that a body comes to are checked where the body is.** -/
theorem bodyOk_lamsOf {O : Oracle} (hO : O.SoundRest) {S : USig} : ∀ (n : Nat) {Γ : List (Id × Ty)} {e : Expr},
    BodyOk P S Γ e → (∀ x U, ibVarTy Γ x = some U → erase U = U) → ∀ {Δ : List (Id × Ty)} {ps : List Param} {b : Expr},
      (Δ, ps, b) ∈ lamsOf P S n Γ e → isError e = false → BodyOk P S (lamCtx ps (ctxL (lamFrees Δ ps b))) b
  | 0, _, _, _, _, _, _, _, h, _ => by cases h
  | n + 1, Γ, e, hB, hΓ, Δ, ps, b, h, hne => by
    by_cases hl : ∃ qs c, e = .Lambda qs c
    · obtain ⟨qs, c, rfl⟩ := hl
      simp only [lamsOf, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact hB.body hO hΓ
      · cases hc : isError c with
        | true => cases c <;> simp [isError] at hc; cases n <;> simp [lamsOf, valKids] at h
        | false => exact bodyOk_lamsOf hO n (hB.body hO hΓ) lamCtx_erased h hc
    by_cases hy : ∃ y a c, e = .Let y a c
    · obtain ⟨y, a, c, rfl⟩ := hy
      obtain ⟨GT, T, hGT, hT, hA⟩ := hB
      obtain ⟨U, hU, hc⟩ := tcE_let_inv hT
      simp only [lamsOf, List.mem_append, someTy_eq hGT hU] at h
      rcases h with h | h
      · cases ha : isError a with
        | true => cases a <;> simp [isError] at ha; cases n <;> simp [lamsOf, valKids] at h
        | false => exact bodyOk_lamsOf hO n ⟨GT, U, hGT, hU, fun Δ p hp => hA Δ p (.letA hp)⟩ hΓ h ha
      · cases ha : isError c with
        | true => cases c <;> simp [isError] at ha; cases n <;> simp [lamsOf, valKids] at h
        | false => exact bodyOk_lamsOf hO n ⟨GT, T, hGT, hc, fun Δ p hp => hA Δ p (.letV hU hp)⟩ (erased_cons hΓ (tcE_erased' hU)) h ha
    have hk : ∃ a ∈ valKids e, (Δ, ps, b) ∈ lamsOf P S n Γ a := by
      cases e <;> first
        | exact absurd ⟨_, _, rfl⟩ hl
        | exact absurd ⟨_, _, _, rfl⟩ hy
        | exact List.mem_flatMap.1 h
    obtain ⟨a, ha, h⟩ := hk
    cases hae : isError a with
    | true => cases a <;> simp [isError] at hae; cases n <;> simp [lamsOf, valKids] at h
    | false =>
      obtain ⟨GT, T, hGT, hT, hA⟩ := hB
      obtain ⟨U, hU⟩ := tcE_kid hT ha hae
      exact bodyOk_lamsOf hO n ⟨GT, U, hGT, hU, fun Δ p hp => hA Δ p (.kid ha hp)⟩ hΓ h hae

/-- The functions that the lambdas of a body call, and the fields that they select, are among those of the body. -/
theorem opsE_lamsOf {S : USig} {dF dU dS : Id → Bool} : ∀ (n : Nat) {Γ : List (Id × Ty)} {e : Expr}, opsE dF dU dS e = true →
    ∀ {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}, (Δ, ps, b) ∈ lamsOf P S n Γ e → opsE dF dU dS b = true
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, Γ, e, ho, Δ, ps, b, h => by
    cases e
    case Lambda qs c =>
      simp only [lamsOf, List.mem_cons] at h
      simp only [opsE] at ho
      rcases h with h | h
      · cases h; exact ho
      · exact opsE_lamsOf n ho h
    case Let y a c =>
      simp only [lamsOf, List.mem_append] at h
      simp only [opsE, Bool.and_eq_true] at ho
      exact h.elim (opsE_lamsOf n ho.1) (opsE_lamsOf n ho.2)
    all_goals
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      exact opsE_lamsOf n (opsE_kid ho ha) h

/-- A lambda that evaluating the expression comes to assumes `p`. -/
inductive LamAssumed (p : Expr) : Expr → Prop
  | lam {ps : List Param} {b : Expr} (h : Assumed p b) : LamAssumed p (.Lambda ps b)
  | kid {e a : Expr} (ha : a ∈ valKids e) (h : LamAssumed p a) : LamAssumed p e
  | letA {y : Id} {a c : Expr} (h : LamAssumed p a) : LamAssumed p (.Let y a c)
  | letB {y : Id} {a c : Expr} (h : LamAssumed p c) : LamAssumed p (.Let y a c)

theorem LamAssumed.assumed {p e : Expr} (h : LamAssumed p e) : Assumed p e := by
  induction h with
  | lam h => exact .lam h
  | kid ha _ ih => exact .kid ha ih
  | letA _ ih => exact .letA ih
  | letB _ ih => exact .letB ih

theorem lamsOf_lamAssumed {S : USig} {p : Expr} : ∀ {n : Nat} {Γ Δ : List (Id × Ty)} {e : Expr}
    {ps : List Param} {b : Expr}, (Δ, ps, b) ∈ lamsOf P S n Γ e → Assumed p b → LamAssumed p e
  | 0, _, _, _, _, _, h, _ => by cases h
  | n + 1, Γ, Δ, e, ps, b, h, hb => by
    cases e
    case Lambda qs c =>
      rcases List.mem_cons.1 h with h | h
      · cases h; exact .lam hb
      · exact .lam (lamsOf_assumed h hb)
    case Let y a c =>
      rcases List.mem_append.1 h with h | h
      · exact .letA (lamsOf_lamAssumed h hb)
      · exact .letB (lamsOf_lamAssumed h hb)
    all_goals
      obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
      exact .kid ha (lamsOf_lamAssumed hm hb)

/-- What is asked of a program, of the bodies of its functions and of its interpretations that assume something: that they, and
what they assume, type check once, and that the functions that they call have results that mention only their own type
parameters. The bodies type check with types `S0` of the uninterpreted functions, and those with lambdas that assume something also with
the types `S` with which the lambdas are listed. -/
structure BodiesOk (P : Program) (S0 S : USig) : Prop where
  sigs0 : SigsOk P S0
  sigs : SigsOk P S
  closed : closedTC P = true
  fn : ∀ f tparams ids pts r body, FunDef.FunDef f tparams ids pts r body ∈ progFuns P → (∃ p, Assumed p body) →
    BodyOk P S0 (ids.zip (erase_all pts)) body
  fnLam : ∀ f tparams ids pts r body, FunDef.FunDef f tparams ids pts r body ∈ progFuns P → (∃ p, LamAssumed p body) →
    opsE (fnFits P) (sigFits S) (selFits P) body = true ∧ BodyOk P S (ids.zip (erase_all pts)) body
  it : ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P → (∃ p, Assumed p body) →
    BodyOk P S0 (qs.zip (erase_all pts)) body ∧ opsE (fnFits P) (sigFits S) (selFits P) body = true ∧
      BodyOk P S (qs.zip (erase_all pts)) body

theorem BodyOk.root (hcl : closedTC P = true) {S : USig} {Γ : List (Id × Ty)} {e : Expr} (h : BodyOk P S Γ e) : RootOk P S Γ e := by
  obtain ⟨GT, T, hGT, hT, hA⟩ := h
  refine ⟨GT, T, hGT, hT, fun Δ p hp => ?_⟩
  rcases hA Δ p hp with h | h
  · intro σ Δ' _ hC he
    have : eqVarsE (pCs P) (pSs P) Δ p = true := by
      simp only [eqVarsE, eqVars, List.all_eq_true, ibVarTy_map_erase] at he ⊢
      intro z hz
      have he := he z hz
      rw [hC z] at he
      cases h0 : ibVarTy Δ z with
      | none => rw [h0] at he; cases he
      | some T0 => rw [h0] at he; exact (eqTy_imgT (τ := σ) he).1
    rw [h] at this; cases this
  · exact foSpec_of_specOk hcl h

theorem not_error_of_assumed {p e : Expr} (h : Assumed p e) : isError e = false := by
  cases e <;> first | rfl | (cases h; simp [valKids] at *)

/-- **The listed lambdas are checked where the bodies of the program are.** -/
theorem rootsOk_of_bodies {O : Oracle} (hO : O.SoundRest) {S0 S : USig} (h : BodiesOk P S0 S) : RootsOk P S0 S where
  sigs0 := h.sigs0
  sigs := h.sigs
  closed := h.closed
  fn f tparams ids pts r body hm ha := (h.fn f tparams ids pts r body hm ha).root h.closed
  it f us qs pts r body hm ha := (h.it f us qs pts r body hm ha).1.root h.closed
  lams Δ ps b hm ha := by
    have hz : ∀ (ids : List Id) (pts : List Ty) x U, ibVarTy (ids.zip (erase_all pts)) x = some U → erase U = U :=
      fun ids pts x U hx => by
        have e := congrArg (Option.map erase) hx
        rw [← ibVarTy_map_erase, zip_map_erase, erase_all_erase_all, hx] at e
        exact (Option.some.inj e).symm
    obtain ⟨p, ha⟩ := ha
    rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 hm
    · obtain ⟨f, tparams, ids, pts, r, body⟩ := d
      have hm := (mem_genLams.1 hm).2
      have hb := lamsOf_assumed hm ha
      obtain ⟨ho, hB⟩ := h.fnLam _ _ _ _ _ _ hd ⟨p, lamsOf_lamAssumed hm ha⟩
      exact ⟨opsE_lamsOf _ ho hm, (bodyOk_lamsOf hO _ hB (hz ids pts) hm (not_error_of_assumed hb)).root h.closed⟩
    · obtain ⟨f, us, qs, pts, r, body⟩ := d
      dsimp only at hm
      split at hm
      · cases hm
      · obtain ⟨hg, hm⟩ := mem_genLams.1 hm
        have hb : Assumed p body := by
          cases lamsOf_assumed hm ha with
          | kid ha => simp [valKids] at ha
          | lam h => exact h
        obtain ⟨-, ho, hB⟩ := h.it _ _ _ _ _ _ hd ⟨p, hb⟩
        have hc : paramCtx [] (zip_params qs (erase_all pts)) ++ [] = qs.zip (erase_all pts) := by
          have := lamCtx_zip [] qs pts
          rw [List.append_nil] at this
          rw [← this, lamCtx, paramCtx, esubsts_nil]
        exact ⟨opsE_lamsOf _ (by simpa only [opsE] using ho) hm,
          (bodyOk_lamsOf hO _ (.lambda hg (by rw [hc]; exact hB)) (fun x U h => by cases h) hm rfl).root h.closed⟩
end

end Inox.Joined
