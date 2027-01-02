/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.DeclaredErase
public import Inox.Joined.AsmGeneric
public import Inox.Joined.TcESpec
public import Inox.Joined.ScopedTyping
public import Inox.Joined.TypeImages
import all Inox.Semantics

@[expose] public section

/-!
# A table of instances over type parameters

What an assumption calls type checks at finitely many instances. `gtImg` takes such a table `G`, over the type parameters of
the code that assumes it, to the one where the types of `τ` are in their places. Its instances of functions are the images of
those of `G`, and an assumption of `G` is one of the image wherever the code of `G` may come to it (`specPairs`). The image is
consistent with the program where `G` is (`gtOk_img`), as type checks survive such replacements (`Specs`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The expression `e` names no other type parameters than those of `X`. -/
def OnlyTps (X : List Id) (e : Expr) : Prop := Inox.TypeSubst.esubst (Inox.TypeSubst.outS fun x => X.contains x) e = e

/-- An instance with the types of `τ` for its type parameters. -/
abbrev instImg (τ : List (Id × Ty)) (q : Callee × List Ty × List Ty × Ty) : Callee × List Ty × List Ty × Ty :=
  (q.1, q.2.1.map (imgT τ), q.2.2.1.map (imgT τ), imgT τ q.2.2.2)

/-- The context with the types of `τ` for its type parameters. -/
abbrev ctxImg (τ Γ : List (Id × Ty)) : List (Id × Ty) := Γ.map fun p => (p.1, imgT τ p.2)

/-- What is not an assumption. -/
def notAsm : Callee → Bool
  | .Assumption _ _ _ => false
  | _ => true

/-- The instances of `G` that are no assumptions have their images in `GT`. -/
def Imgs (τ : List (Id × Ty)) (G GT : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∀ c tps Ts U, notAsm c = true → findK G c (erase_all tps) = some (Ts, U) →
    ∃ Ts' U', findK GT c (erase_all (tps.map (imgT τ))) = some (Ts', U') ∧ erase_all Ts' = Ts.map (imgT τ) ∧ erase U' = imgT τ U

/-- What `G` assumes at `s0`, `GT` assumes at `s`, of expressions that name the type parameters `X` only. -/
def AsmImgs (τ : List (Id × Ty)) (G GT : List (Callee × List Ty × List Ty × Ty)) (X : List Id) (s0 s : List (Id × Ty)) : Prop :=
  ∀ Γ0 Γ p, OnlyTps X p → CtxSubst τ Γ0 Γ → assumedAt G s0 Γ0 p = true → assumedAt GT s Γ p = true

/-- The types of the context have no refinements. -/
def Erased (Γ : List (Id × Ty)) : Prop := ∀ x U, ibVarTy Γ x = some U → erase U = U

/-- **Type checks survive the replacement of type parameters by the types of `τ`**, of expressions that merge no maps. -/
def Specs (P : Program) (τ : List (Id × Ty)) : Prop :=
  ∀ G GT X s0 s, RelOn X τ s0 s → Imgs τ G GT → AsmImgs τ G GT X s0 s → ∀ Γ0 Γ e, OnlyTps X e → mmE false e = true →
    CtxSubst τ Γ0 Γ → Erased Γ →
    (∀ T0, tcE (pCs P) (pSs P) G s0 Γ0 e = some T0 → tcE (pCs P) (pSs P) GT s Γ e = some (imgT τ T0)) ∧
    (propTc (pCs P) (pSs P) G s0 Γ0 e = true → propTc (pCs P) (pSs P) GT s Γ e = true)

theorem erase_imgT (τ : List (Id × Ty)) (T : Ty) : erase (imgT τ T) = imgT τ T := erase_erase _

theorem imgT_erase (τ : List (Id × Ty)) (T : Ty) : imgT τ (erase T) = imgT τ T := by simp only [imgT, esubst, erase_erase]

theorem erase_imgTs (τ : List (Id × Ty)) : ∀ Ts : List Ty, erase_all (Ts.map (imgT τ)) = Ts.map (imgT τ)
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, erase_all, erase_imgT, erase_imgTs τ Ts]

theorem imgTs_erase (τ : List (Id × Ty)) : ∀ Ts : List Ty, (erase_all Ts).map (imgT τ) = Ts.map (imgT τ)
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, erase_all, imgT_erase, imgTs_erase τ Ts]

theorem erased_img (τ Γ : List (Id × Ty)) : Erased (ctxImg τ Γ) := fun x U h => by
  have : ∀ Γ : List (Id × Ty), ibVarTy (ctxImg τ Γ) x = some U → erase U = U := fun Γ => by
    induction Γ with
    | nil => intro h; cases h
    | cons p Γ ih =>
      intro h
      simp only [ctxImg, List.map_cons, ibVarTy] at h
      split at h
      · cases h; exact erase_imgT _ _
      · exact ih h
  exact this Γ h

theorem erased_zip_img (ids : List Id) (Ts : List Ty) : Erased (ids.zip (Ts.map (imgT τ))) := fun x U h => by
  have e : ids.zip (Ts.map (imgT τ)) = ctxImg τ (ids.zip Ts) := by
    rw [← List.map_id ids, List.zip_map, List.map_id]; rfl
  rw [e] at h
  exact erased_img τ _ x U h

theorem erased_params {σ Γ : List (Id × Ty)} (h : Erased Γ) (ps : List Param) : Erased (paramCtx σ ps ++ Γ) := fun x U hx => by
  rw [ibVarTy_append] at hx
  cases hz : ibVarTy (paramCtx σ ps) x with
  | none => rw [hz] at hx; exact h x U hx
  | some V =>
    rw [hz] at hx; cases hx
    have hz' := congrArg (Option.map erase) hz
    rw [← ibVarTy_map_erase, paramCtx, zip_map_erase, erase_all_erase_all, ← paramCtx, hz] at hz'
    exact (Option.some.inj hz').symm

/-- A type without type parameters is its own image. -/
theorem imgT_closed {τ : List (Id × Ty)} {T : Ty} (h : tyParsIn (erase T) = []) : imgT τ T = erase T := by
  have := tsubst_comp (s := fun _ => none) (s0 := fun _ => none) (f := fun y => τ.lookup y) (erase T) (erase_erase T)
    fun x hx => by rw [h] at hx; cases hx
  have hn : ∀ T, Inox.Local.tsubst (fun _ => none) T = T := Inox.Local.tsubst_noS
  rw [hn, erase_erase] at this
  exact this.symm

theorem ibVarTy_ctxImg (τ : List (Id × Ty)) (x : Id) : ∀ Γ : List (Id × Ty),
    ibVarTy (ctxImg τ Γ) x = (ibVarTy Γ x).map (imgT τ)
  | [] => rfl
  | (y, T) :: Γ => by
    have ih := ibVarTy_ctxImg τ x Γ
    simp only [ctxImg, List.map_cons, ibVarTy] at ih ⊢
    split
    · rfl
    · exact ih

theorem ctxSubst_img (τ Γ : List (Id × Ty)) : CtxSubst τ Γ (ctxImg τ Γ) := fun x => by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    obtain ⟨y, T⟩ := p
    simp only [ctxImg, List.map_cons, ibVarTy] at ih ⊢
    split
    · simp only [Option.map_some, erase_imgT]; rfl
    · exact ih

theorem ctxSubst_zip_img {τ : List (Id × Ty)} : ∀ (ids : List Id) (Ts : List Ty),
    CtxSubst τ (ids.zip Ts) (ids.zip (Ts.map (imgT τ)))
  | [], _ | _ :: _, [] => fun x => by simp [ibVarTy]
  | y :: ids, T :: Ts => by
    simp only [List.map_cons, List.zip_cons_cons]
    exact (ctxSubst_zip_img ids Ts).cons (erase_imgT _ _)

/-- **Type checks survive the replacement of type parameters of functions by declared types with an equality.** -/
theorem specs_of {P : Program} {τ : List (Id × Ty)} (hcl : closedTC P = true)
    (h : ∀ x T, τ.lookup x = some T → (boundTps P).contains x = true ∧ erase T = T ∧
      eqTy (pSs P) (eqSorts (pCs P) (pSs P) false) false T = true ∧ declared_type (pSs P) T = true) : Specs P τ := by
  have hT : TauOk P τ := .of_eqTy (fun x => by
    simp only [img, esubst_tp]
    cases hx : τ.lookup x with
    | none => rfl
    | some T => obtain ⟨-, h1, h2, -⟩ := h x T hx; simpa [h1] using h2) fun x U hx => (h x U hx).2.2.2
  have hF : FieldsFit P τ := fieldsFit_of_closed (fun x hx => by
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hx; exact (h x T hT).1) hcl
  intro G GT X s0 s hr hI hA Γ0 Γ e ho hm hC hE
  have hC' : CtxI P τ Γ0 Γ := ⟨fun x hx => by have := hC x; rw [hx] at this; simpa using this, fun x U0 hx => by
    have := hC x
    rw [hx] at this
    obtain ⟨U, hU, hu⟩ := Option.map_eq_some_iff.1 this
    refine ⟨U, hU, hu, fun h => ?_⟩
    rw [← hE x U hU, hu]
    exact eqTy_img hT.eqF _ h⟩
  have hK : ∀ {c K0 Ts0 U0}, notAsm c = true → findK G c K0 = some (Ts0, U0) → ∃ Ts U,
      findK GT c (K0.map (img τ)) = some (Ts, U) ∧ erase_all Ts = Ts0.map (img τ) ∧ erase U = img τ U0 := fun {c K0 Ts0 U0} hc hf => by
    obtain ⟨q, -, -, hk, -⟩ := findK_spec hf
    subst hk
    obtain ⟨Ts, U, h1, h2, h3⟩ := hI c q.2.1 Ts0 U0 hc hf
    rw [erase_imgTs] at h1
    exact ⟨Ts, U, by rw [show (erase_all q.2.1).map (img τ) = q.2.1.map (imgT τ) from imgTs_erase τ _]; exact h1, h2, h3⟩
  have hR : InstR P τ G GT s0 s fun x => X.contains x := ⟨fun h => hK rfl h, fun h => hK rfl h, fun {Δ0 Δ p} hp hD => hA Δ0 Δ p hp fun x => by
    cases hx : ibVarTy Δ0 x with
    | none => rw [hD.1 x hx]; rfl
    | some U0 => obtain ⟨U, h1, h2, -⟩ := hD.2 x U0 hx; rw [h1]; exact congrArg some h2⟩
  have hr' : ∀ x, X.contains x = true → erase (esubst (fun y => s.lookup y) (.TypeParameter x)) =
      img τ (erase (esubst (fun y => s0.lookup y) (.TypeParameter x))) := fun x hx => hr x (List.contains_iff_mem.1 hx)
  exact ⟨fun T0 h => tcE_spec hR hF hT hr' (fun h => by cases h) e Γ0 Γ T0 ho hm hC' h,
    fun h => propTc_spec hR hF hT hr' (fun h => by cases h) e ho hm hC' h⟩

section
variable (P : Program) (D : List Id) (τ σ : List (Id × Ty)) (G : List (Callee × List Ty × List Ty × Ty))

/-- The type parameters that the code whose types `G` lists may name, the types that they have there, and those that they
have in the image: for the root, which the types `σ` instantiate, for the interpretations and for the functions of `G`. -/
def specPairs : List (List Id × List (Id × Ty) × List (Id × Ty)) :=
  (D, [], σ) :: ([], [], []) :: G.flatMap fun q => match q.1 with
    | .DefinedFun g => match lookup_fun (progFuns P) g with
      | .Ok (.FunDef _ tparams _ _ _ _) => [(tparams, tparams.zip q.2.1, tparams.zip (q.2.1.map (imgT τ)))]
      | _ => []
    | _ => []

open Classical in
/-- The table `G` with the types of `τ` for its type parameters. -/
noncomputable def gtImg : List (Callee × List Ty × List Ty × Ty) :=
  G.flatMap fun q => match q.1 with
    | .Assumption p s1 Γ1 => (specPairs P D τ σ G).filterMap fun r =>
        if substSame s1 r.2.1 = true ∧ OnlyTps r.1 p then some (.Assumption p r.2.2 (ctxImg τ Γ1), [], [], .BooleanType) else none
    | _ => [instImg τ q]

/-- What the table `G` is checked for: it is consistent with the program, the bodies of its functions name only their own type
parameters, its instances of uninterpreted functions are at types without type parameters, as their interpretations are, and
its assumptions type check. -/
structure TabOk : Prop where
  ok : GTOk P G
  fn : ∀ q ∈ G, ∀ g, q.1 = .DefinedFun g → ∀ nm tparams ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
    (OnlyTps tparams body ∧ mmE false body = true) ∧ (∀ T ∈ pts, ∀ x ∈ tyParsIn (erase T), x ∈ tparams) ∧ ∀ x ∈ tyParsIn (erase r), x ∈ tparams
  it : ∀ q ∈ G, ∀ f, q.1 = .UninterpretedFun f → (∀ T ∈ q.2.1, tyParsIn (erase T) = []) ∧
    (∀ T ∈ q.2.2.1, tyParsIn (erase T) = []) ∧ tyParsIn (erase q.2.2.2) = [] ∧ ∀ f' us ps pts r body,
      lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) → OnlyTps [] body ∧ mmE false body = true
  asm : ∀ q ∈ G, ∀ p s1 Γ1, q.1 = .Assumption p s1 Γ1 → mmE false p = true ∧ eqVarsE (pCs P) (pSs P) Γ1 p = false ∧
    fnsAssume (progFuns P) p = true ∧ propTc (pCs P) (pSs P) G s1 Γ1 p = true
end

section
variable {P : Program} {D : List Id} {τ σ : List (Id × Ty)} {G : List (Callee × List Ty × List Ty × Ty)}

theorem relOn_zip {τ : List (Id × Ty)} : ∀ {xs : List Id} {Ts : List Ty}, xs.length = Ts.length →
    RelOn xs τ (xs.zip Ts) (xs.zip (Ts.map (imgT τ)))
  | [], _, _ => fun _ h => by cases h
  | y :: xs, [], h => by simp at h
  | y :: xs, T :: Ts, h => fun x hx => by
    have ih := relOn_zip (τ := τ) (xs := xs) (Ts := Ts) (by simpa using h)
    simp only [List.map_cons, List.zip_cons_cons, esubst_tp, List.lookup_cons]
    by_cases he : x = y
    · subst he; simp [erase_imgT, imgT_erase]
    · have := ih x ((List.mem_cons.1 hx).resolve_left he)
      simpa only [esubst_tp, beq_eq_false_iff_ne.2 he] using this

/-- The pairs of types are related, at the type parameters that the code names. -/
theorem relOn_pairs (hG : GTOk P G) (hr : RelOn D τ [] σ) {r : List Id × List (Id × Ty) × List (Id × Ty)}
    (h : r ∈ specPairs P D τ σ G) : RelOn r.1 τ r.2.1 r.2.2 := by
  simp only [specPairs, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | rfl | ⟨q, hq, h⟩
  · exact hr
  · intro x hx; cases hx
  · split at h
    · rename_i g hg
      obtain ⟨_, _, _, _, _, _, hl, -, ⟨-, -, -, hlen⟩, -⟩ := hG.fn hq hg
      rw [hl] at h
      simp only [List.mem_singleton] at h
      subst h
      exact relOn_zip hlen
    · cases h

theorem mem_gtImg_fn {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ G) (hn : notAsm q.1 = true) :
    instImg τ q ∈ gtImg P D τ σ G := by
  refine List.mem_flatMap.2 ⟨q, hq, ?_⟩
  obtain ⟨c, _⟩ := q
  cases c <;> first | exact List.mem_singleton.2 rfl | cases hn

theorem mem_gtImg_asm {p : Expr} {s1 Γ1 : List (Id × Ty)} {t : List Ty × List Ty × Ty} (hq : (.Assumption p s1 Γ1, t) ∈ G)
    {r : List Id × List (Id × Ty) × List (Id × Ty)} (hr : r ∈ specPairs P D τ σ G) (hs : substSame s1 r.2.1 = true)
    (hp : OnlyTps r.1 p) : (.Assumption p r.2.2 (ctxImg τ Γ1), [], [], .BooleanType) ∈ gtImg P D τ σ G :=
  List.mem_flatMap.2 ⟨_, hq, List.mem_filterMap.2 ⟨r, hr, by simp [hs, hp]⟩⟩

/-- The instances of the image. -/
theorem gtImg_cases {q' : Callee × List Ty × List Ty × Ty} (h : q' ∈ gtImg P D τ σ G) :
    (∃ q ∈ G, notAsm q.1 = true ∧ q' = instImg τ q) ∨
    ∃ p s1 Γ1 t, (.Assumption p s1 Γ1, t) ∈ G ∧ ∃ r ∈ specPairs P D τ σ G, substSame s1 r.2.1 = true ∧ OnlyTps r.1 p ∧
      q' = (.Assumption p r.2.2 (ctxImg τ Γ1), [], [], .BooleanType) := by
  obtain ⟨⟨c, t⟩, hq, h⟩ := List.mem_flatMap.1 h
  cases c with
  | Assumption p s1 Γ1 =>
    obtain ⟨r, hr, h⟩ := List.mem_filterMap.1 h
    split at h
    · rename_i hc; cases h; exact .inr ⟨p, s1, Γ1, t, hq, r, hr, hc.1, hc.2, rfl⟩
    · cases h
  | _ => exact .inl ⟨_, hq, rfl, List.mem_singleton.1 h⟩

/-- **The image assumes what the table does**, where the code of the table may come to it. -/
theorem asmImgs_pairs {X : List Id} {s0 s : List (Id × Ty)} (hr : (X, s0, s) ∈ specPairs P D τ σ G) :
    AsmImgs τ G (gtImg P D τ σ G) X s0 s := by
  intro Γ0 Γ p hp hC h
  simp only [assumedAt, List.any_eq_true] at h ⊢
  obtain ⟨⟨c, t⟩, hq, h⟩ := h
  cases c with
  | Assumption p' s1 Γ1 =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain rfl := exprBeq_eq _ _ h1
    refine ⟨_, mem_gtImg_asm hq hr h2 hp, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨h1, List.all_eq_true.2 fun _ _ => ebeq_erase _⟩, ?_⟩
    simp only [ctxSame, List.all_eq_true] at h3 ⊢
    intro z hz
    have h3 := h3 z hz
    have e1 := ctxSubst_img τ Γ1 z
    have e2 := hC z
    cases h4 : ibVarTy Γ1 z with
    | none => simp [h4] at h3
    | some T1 => cases h5 : ibVarTy Γ0 z with
      | none => simp [h4, h5] at h3
      | some T0 =>
        rw [h4, h5] at h3
        have h3 := ebeq_sound h3
        rw [h4, Option.map_some, Option.map_eq_some_iff] at e1
        rw [h5, Option.map_some, Option.map_eq_some_iff] at e2
        obtain ⟨T1', h6, e1⟩ := e1
        obtain ⟨T0', h7, e2⟩ := e2
        rw [h6, h7]
        dsimp only
        have : erase T1' = erase T0' := by
          rw [e1, e2]
          exact (imgT_erase τ T1).symm.trans ((congrArg (imgT τ) h3).trans (imgT_erase τ T0))
        rw [this]; exact ebeq_erase _
  | _ => cases h

/-- Two instances of a consistent table of one callee, at type arguments with the same images, have types with the same images. -/
theorem instImg_det (hT : TabOk P G) {q q1 : Callee × List Ty × List Ty × Ty} (hq : q ∈ G) (hq1 : q1 ∈ G) (hc : q1.1 = q.1)
    (hn : notAsm q.1 = true) (he : q1.2.1.map (imgT τ) = q.2.1.map (imgT τ)) :
    q1.2.2.1.map (imgT τ) = q.2.2.1.map (imgT τ) ∧ imgT τ q1.2.2.2 = imgT τ q.2.2.2 := by
  cases hk : q.1 with
  | Assumption => rw [hk] at hn; cases hn
  | DefinedFun g =>
    obtain ⟨_, tparams, _, pts, r, _, hl, -, ⟨h1, h2, -, hlen⟩, -⟩ := hT.ok.fn hq hk
    obtain ⟨_, _, _, _, _, _, hl', -, ⟨h1', h2', -, hlen'⟩, -⟩ := hT.ok.fn hq1 (hc.trans hk)
    cases hl.symm.trans hl'
    obtain ⟨-, hp, hr⟩ := hT.fn q hq g hk _ _ _ _ _ _ hl
    have key : ∀ T, (∀ x ∈ tyParsIn (erase T), x ∈ tparams) →
        imgT τ (esubst (fun x => (tparams.zip q1.2.1).lookup x) T) = imgT τ (esubst (fun x => (tparams.zip q.2.1).lookup x) T) :=
      fun T hx => by
        have a := imgT_comp (relOn_zip (τ := τ) hlen') hx
        have b := imgT_comp (relOn_zip (τ := τ) hlen) hx
        rw [imgT_erase] at a b
        rw [← a, ← b, he]
    refine ⟨?_, ?_⟩
    · rw [← imgTs_erase τ q1.2.2.1, ← imgTs_erase τ q.2.2.1, h1, h1', imgTs_erase, imgTs_erase, List.map_map, List.map_map]
      exact List.map_congr_left fun T hm => key T (hp T hm)
    · rw [← imgT_erase τ q1.2.2.2, ← imgT_erase τ q.2.2.2, h2, h2', imgT_erase, imgT_erase]
      exact key r hr
  | UninterpretedFun f =>
    obtain ⟨-, _, _, _, _, _, _, hl, -, ⟨h1, h2⟩, -⟩ := hT.ok.unint hq hk
    obtain ⟨-, _, _, _, _, _, _, hl', -, ⟨h1', h2'⟩, -⟩ := hT.ok.unint hq1 (hc.trans hk)
    have hcl : ∀ q ∈ G, q.1 = .UninterpretedFun f → q.2.1.map (imgT τ) = erase_all q.2.1 := fun q hq hk => by
      have := (hT.it q hq f hk).1
      generalize q.2.1 = l at this
      induction l with
      | nil => rfl
      | cons T l ih =>
        simp only [List.map_cons, erase_all, imgT_closed (this T (.head _)),
          ih fun T h => this T (.tail _ h)]
    rw [hcl q hq hk, hcl q1 hq1 (hc.trans hk)] at he
    rw [he] at hl'
    cases hl.symm.trans hl'
    refine ⟨?_, ?_⟩
    · rw [← imgTs_erase τ q1.2.2.1, ← imgTs_erase τ q.2.2.1, h1, h1']
    · rw [← imgT_erase τ q1.2.2.2, ← imgT_erase τ q.2.2.2, h2, h2']

theorem imgs_gtImg (hT : TabOk P G) : Imgs τ G (gtImg P D τ σ G) := by
  intro c tps Ts U hn hf
  unfold findK at hf ⊢
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hf
  have hm := List.mem_of_find?_eq_some hq
  have hp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, hp⟩ := hp
  have hp := ebeqs_sound hp
  have hi : ((gtImg P D τ σ G).find? fun q' => q'.1 == q.1 && ebeqs (erase_all q'.2.1) (erase_all (tps.map (imgT τ)))).isSome := by
    rw [List.find?_isSome]
    refine ⟨_, mem_gtImg_fn hm hn, ?_⟩
    simp only [beq_self_eq_true, Bool.true_and]
    rw [erase_imgTs, erase_imgTs, ← imgTs_erase τ q.2.1, hp, imgTs_erase, ← erase_imgTs]
    exact ebeqs_erase _
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 hi
  have hm' := List.mem_of_find?_eq_some hq'
  have hp' := List.find?_some hq'
  simp only [Bool.and_eq_true, beq_iff_eq] at hp'
  obtain ⟨hc, hp'⟩ := hp'
  have hp' := ebeqs_sound hp'
  rw [hq']
  refine ⟨_, _, rfl, ?_⟩
  obtain ⟨q1, hq1, -, rfl⟩ | ⟨_, _, _, _, -, _, -, -, -, rfl⟩ := gtImg_cases hm'
  · have hd := instImg_det (τ := τ) hT hm hq1 hc hn (by
      rw [erase_imgTs, erase_imgTs] at hp'
      rw [hp', ← imgTs_erase τ q.2.1, hp, imgTs_erase])
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp only at e1 e2
    rw [erase_imgTs, erase_imgT, hd.1, hd.2, e1, e2]
    exact ⟨rfl, rfl⟩
  · rw [← hc] at hn; cases hn

/-- The variables of a proposition that evaluation may tell apart have such types in the image, as well. -/
theorem eqVars_imgT {cs : List Constructor} {ss : List ADTSort} {Γ : List (Id × Ty)} {p : Expr}
    (h : eqVars cs ss (Γ.map fun q => (q.1, erase q.2)) p = false) : eqVars cs ss (ctxImg τ Γ) p = false := by
  rw [Bool.eq_false_iff] at h ⊢
  intro hi
  refine h ?_
  simp only [eqVars, List.all_eq_true] at hi ⊢
  intro z hz
  have hi := hi z hz
  have e := ctxSubst_img τ Γ z
  rw [ibVarTy_map_erase]
  cases h1 : ibVarTy Γ z with
  | none => rw [h1] at e; cases h2 : ibVarTy (ctxImg τ Γ) z with
    | none => rw [h2] at hi; cases hi
    | some T => rw [h2] at e; cases e
  | some T =>
    rw [h1] at e
    cases h2 : ibVarTy (ctxImg τ Γ) z with
    | none => rw [h2] at e; cases e
    | some T' =>
      rw [h2] at e hi
      have e := Option.some.inj e
      have hT' : erase T' = T' := by
        rw [ibVarTy_ctxImg, h1] at h2
        obtain rfl := Option.some.inj h2
        exact erase_imgT _ _
      dsimp only at hi
      rw [← hT', e] at hi
      exact (eqTy_imgT hi).1

/-- **The image of a table is consistent with the program.** -/
theorem gtOk_img (hS : Specs P τ) (hT : TabOk P G) (hr : RelOn D τ [] σ)
    (hd : ∀ x T, τ.lookup x = some T → declared_type (pSs P) T = true) : GTOk P (gtImg P D τ σ G) := by
  have hI := imgs_gtImg (D := D) (τ := τ) (σ := σ) hT
  have hdi : ∀ T, declared_type (pSs P) T = true → declared_type (pSs P) (imgT τ T) = true := fun T h => by
    have := declared_subst (ss := pSs P) (s := pCtx τ) (fun x u hu => hd x u (by
      rw [ctx_type_eq, ctxL_pCtx, ibVarTy_lookup] at hu; exact hu)) (erase T) (declared_erase _ T h)
    rw [subst_type_eq, ctxL_pCtx] at this
    exact declared_erase _ _ (by simpa only [esubst, erase_erase] using this)
  have hds : ∀ Ts, declared_types (pSs P) Ts = true → declared_types (pSs P) (Ts.map (imgT τ)) = true := fun Ts h =>
    declared_types_of_mem _ fun t ht => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 ht
      exact hdi T (declared_types_mem _ h T hT)
  intro q' hq'
  obtain ⟨q, hq, hn, rfl⟩ | ⟨p, s1, Γ1, t, hq, r, hrm, hs, hp, rfl⟩ := gtImg_cases hq'
  · cases hk : q.1 with
    | Assumption => rw [hk] at hn; cases hn
    | DefinedFun g =>
      obtain ⟨nm, tparams, ids, pts, r, body, hl, hids, ⟨h1, h2, h3, hlen⟩, ht⟩ := hT.ok.fn hq hk
      obtain ⟨hob, hp, hrr⟩ := hT.fn q hq g hk _ _ _ _ _ _ hl
      have hrel := relOn_zip (τ := τ) hlen
      have hpm : (tparams, tparams.zip q.2.1, tparams.zip (q.2.1.map (imgT τ))) ∈ specPairs P D τ σ G :=
        .tail _ (.tail _ (List.mem_flatMap.2 ⟨q, hq, by simp [hk, hl]⟩))
      simp only [instImg, hk]
      refine ⟨nm, tparams, ids, pts, r, body, hl, by simpa using hids, ⟨?_, ?_, hds _ h3, by simpa using hlen⟩, ?_⟩
      · rw [erase_imgTs, ← imgTs_erase, h1, imgTs_erase, List.map_map]
        have : ∀ l : List Ty, (∀ T ∈ l, ∀ x ∈ tyParsIn (erase T), x ∈ tparams) →
            l.map (imgT τ ∘ esubst fun x => (tparams.zip q.2.1).lookup x) =
              erase_all (l.map (esubst fun x => (tparams.zip (q.2.1.map (imgT τ))).lookup x)) := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons T l ih =>
            intro h
            simp only [List.map_cons, erase_all, Function.comp, imgT_comp hrel (h T (.head _)), imgT_erase]
            exact congrArg _ (ih fun T h' => h T (.tail _ h'))
        exact this pts hp
      · rw [erase_imgT, ← imgT_erase, h2, ← imgT_comp hrel hrr]
      · have := (hS G _ tparams _ _ hrel hI (asmImgs_pairs hpm) (ids.zip q.2.2.1) (ids.zip (q.2.2.1.map (imgT τ))) body hob.1 hob.2
          (ctxSubst_zip_img ids q.2.2.1) (erased_zip_img ids q.2.2.1)).1 _ ht
        rw [this, erase_imgT, imgT_erase]
    | UninterpretedFun f =>
      obtain ⟨h0, f', us, ps, pts, r, body, hl, hlen, ⟨h1, h2⟩, ht⟩ := hT.ok.unint hq hk
      obtain ⟨c1, c2, c3, hob⟩ := hT.it q hq f hk
      have hcl : ∀ l : List Ty, (∀ T ∈ l, tyParsIn (erase T) = []) → l.map (imgT τ) = erase_all l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons T l ih => intro h; simp only [List.map_cons, erase_all, imgT_closed (h T (.head _)), ih fun T h' => h T (.tail _ h')]
      have hpm : ([], [], []) ∈ specPairs P D τ σ G := .tail _ (.head _)
      simp only [instImg, hk]
      refine ⟨hds _ h0, f', us, ps, pts, r, body, ?_, by simpa using hlen, ⟨?_, ?_⟩, ?_⟩
      · rw [erase_imgTs, hcl _ c1]; exact hl
      · rw [erase_imgTs, hcl _ c2, h1]
      · rw [erase_imgT, imgT_closed c3, h2]
      · have := (hS G _ [] [] [] (fun _ h => by cases h) hI (asmImgs_pairs hpm) (ps.zip q.2.2.1) (ps.zip (q.2.2.1.map (imgT τ)))
          body (hob _ _ _ _ _ _ hl).1 (hob _ _ _ _ _ _ hl).2 (ctxSubst_zip_img ps q.2.2.1) (erased_zip_img ps q.2.2.1)).1 _ ht
        rw [this, erase_imgT, imgT_erase]
  · obtain ⟨hm, hv, hf, ht⟩ := hT.asm _ hq p s1 Γ1 rfl
    have hsub : SubstAgree s1 r.2.1 := fun T => (substSame_all hs T).symm
    refine ⟨⟨rfl, rfl, rfl⟩, .base (eqVars_imgT hv) hf ?_⟩
    refine (hS G _ r.1 s1 r.2.2 (fun x hx => ?_) hI (fun Γ0 Γ q hq' hC h => ?_) Γ1 _ p hp hm (ctxSubst_img τ Γ1) (erased_img τ Γ1)).2 ht
    · rw [relOn_pairs hT.ok hr hrm x hx, substSame_all hs]
    · exact asmImgs_pairs (X := r.1) (s0 := r.2.1) (s := r.2.2) hrm Γ0 Γ q hq' hC
        (assumedAt_mono (instAgree_refl G) hsub (ctxAgree_refl Γ0) h)
end

/-! ## The types that an expression names -/

section
variable {X : List Id}

/-- The substitution that replaces the type parameters outside of `X`. -/
abbrev outX (X : List Id) : Id → Option Ty := Inox.TypeSubst.outS fun x => X.contains x

mutual
/-- A type that names only type parameters of `X` has none others. -/
theorem tyParsIn_out : ∀ {T : Ty}, Inox.TypeSubst.dsubst (outX X) T = T → ∀ x ∈ tyParsIn (erase T), x ∈ X
  | .TypeParameter y, h => fun x hx => by
    simp only [erase, tyParsIn, List.mem_singleton] at hx
    subst hx
    by_cases hc : X.contains x = true
    · exact List.contains_iff_mem.1 hc
    · have hm : x ∉ X := fun h => hc (List.contains_iff_mem.2 h)
      simp [Inox.TypeSubst.dsubst, Inox.TypeSubst.outS, hm] at h
  | .TupleType Ts, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.TupleType.injEq] at h
    simpa only [erase, tyParsIn] using tyParsInL_out h
  | .ADTType s Ts, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.ADTType.injEq, true_and] at h
    simpa only [erase, tyParsIn] using tyParsInL_out h
  | .SetType u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.SetType.injEq] at h
    simpa only [erase, tyParsIn] using tyParsIn_out h
  | .BagType u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.BagType.injEq] at h
    simpa only [erase, tyParsIn] using tyParsIn_out h
  | .MapType u w, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.MapType.injEq] at h
    simp only [erase, tyParsIn, List.mem_append]
    exact fun x hx => hx.elim (tyParsIn_out h.1 x) (tyParsIn_out h.2 x)
  | .FunctionType ts u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.FunctionType.injEq] at h
    simp only [erase, tyParsIn, List.mem_append]
    exact fun x hx => hx.elim (tyParsInL_out h.1 x) (tyParsIn_out h.2 x)
  | .RefinementType x u p, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.RefinementType.injEq, true_and] at h
    simpa only [erase] using tyParsIn_out h.1
  | .PiType ps u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.PiType.injEq] at h
    simp only [erase, tyParsIn, List.mem_append]
    exact fun x hx => hx.elim (tyParsInP_out h.1 x) (tyParsIn_out h.2 x)
  | .SigmaType ps u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.SigmaType.injEq] at h
    simp only [erase, tyParsIn]
    exact tyParsInL_append (tyParsInP_out h.1) fun x hx => by
      simp only [tyParsInL, List.append_nil] at hx; exact tyParsIn_out h.2 x hx
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [erase, tyParsIn]
theorem tyParsInL_out : ∀ {Ts : List Ty}, Inox.TypeSubst.dsubsts (outX X) Ts = Ts → ∀ x ∈ tyParsInL (erase_all Ts), x ∈ X
  | [], _ => by simp [erase_all, tyParsInL]
  | T :: Ts, h => by
    simp only [Inox.TypeSubst.dsubsts, List.cons.injEq] at h
    simp only [erase_all, tyParsInL, List.mem_append]
    exact fun x hx => hx.elim (tyParsIn_out h.1 x) (tyParsInL_out h.2 x)
theorem tyParsInP_out : ∀ {ps : List Param}, Inox.TypeSubst.psubst (outX X) ps = ps → ∀ x ∈ tyParsInL (erase_params ps), x ∈ X
  | [], _ => by simp [erase_params, tyParsInL]
  | .Param y T :: ps, h => by
    simp only [Inox.TypeSubst.psubst, List.cons.injEq, Param.Param.injEq, true_and] at h
    simp only [erase_params, tyParsInL, List.mem_append]
    exact fun x hx => hx.elim (tyParsIn_out h.1 x) (tyParsInP_out h.2 x)
theorem tyParsInL_append : ∀ {Ts Us : List Ty}, (∀ x ∈ tyParsInL Ts, x ∈ X) → (∀ x ∈ tyParsInL Us, x ∈ X) →
    ∀ x ∈ tyParsInL (append_types Ts Us), x ∈ X
  | [], _, _, hU => by simpa only [append_types] using hU
  | T :: Ts, _, h, hU => by
    simp only [tyParsInL, List.mem_append] at h
    simp only [append_types, tyParsInL, List.mem_append]
    exact fun x hx => hx.elim (fun hx => h x (.inl hx)) (tyParsInL_append (fun x hx => h x (.inr hx)) hU x)
end
end

section
variable {P : Program} {τ : List (Id × Ty)} {X : List Id} {s0 s : List (Id × Ty)}

/-- The contexts of a body with parameters are related where those around it are. -/
theorem ctxSubst_params (hr : RelOn X τ s0 s) {Γ0 Γ : List (Id × Ty)} (hC : CtxSubst τ Γ0 Γ) {ps : List Param}
    (hp : Inox.TypeSubst.psubst (outX X) ps = ps) : CtxSubst τ (paramCtx s0 ps ++ Γ0) (paramCtx s ps ++ Γ) := by
  simp only [paramCtx]
  induction ps with
  | nil => exact hC
  | cons p ps ih =>
    obtain ⟨y, T⟩ := p
    simp only [Inox.TypeSubst.psubst, List.cons.injEq, Param.Param.injEq, true_and] at hp
    simp only [param_ids, param_types, List.map_cons, erase_all, List.zip_cons_cons, List.cons_append]
    refine (ih hp.2).cons ?_
    rw [erase_erase, imgT_comp hr (tyParsIn_out hp.1)]
    rfl

/-- **Propositions whose operands type check keep such operands with types in the places of their type parameters.** -/
theorem opT_img {G GT : List (Callee × List Ty × List Ty × Ty)} (hS : Specs P τ) (hr : RelOn X τ s0 s) (hI : Imgs τ G GT)
    (hA : AsmImgs τ G GT X s0 s) : ∀ (n : Nat) (e : Expr), sizeOf e < n → OnlyTps X e → mmE false e = true →
      ∀ {Γ0 Γ : List (Id × Ty)}, CtxSubst τ Γ0 Γ → Erased Γ → opT P G s0 Γ0 e = true → opT P GT s Γ e = true
  | 0, _, h => by omega
  | n + 1, e, hs => by
    intro ho hm Γ0 Γ hC hE h
    have ih : ∀ a : Expr, sizeOf a < n → OnlyTps X a → mmE false a = true → ∀ {Γ0 Γ : List (Id × Ty)}, CtxSubst τ Γ0 Γ → Erased Γ →
        operT P G s0 (fun _ _ => true) Γ0 a = true → operT P GT s (fun _ _ => true) Γ a = true :=
      fun a ha ho hm _ _ hC hE h => opT_img hS hr hI hA n a ha ho hm hC hE h
    have ihL : ∀ es : List Expr, sizeOf es < n → Inox.TypeSubst.esubsts (outX X) es = es → mmL false es = true →
        opersT P G s0 (fun _ _ => true) Γ0 es = true → opersT P GT s (fun _ _ => true) Γ es = true := by
      intro es
      induction es with
      | nil => exact fun _ _ _ _ => rfl
      | cons a es iha =>
        intro hs ho hm h
        simp only [mmL, Bool.and_eq_true] at hm
        simp only [Inox.TypeSubst.esubsts, List.cons.injEq] at ho
        simp only [opersT, Bool.and_eq_true] at h ⊢
        simp only [List.cons.sizeOf_spec] at hs
        exact ⟨ih a (by omega) ho.1 hm.1 hC hE h.1, iha (by omega) ho.2 hm.2 h.2⟩
    have hb : isTy .BooleanType (tcE (pCs P) (pSs P) G s0 Γ0 e) = true →
        isTy .BooleanType (tcE (pCs P) (pSs P) GT s Γ e) = true := fun h => by
      rw [(hS G GT X s0 s hr hI hA Γ0 Γ e ho hm hC hE).1 _ (isTy_some h)]
      simp [imgT, esubst, erase, Inox.Local.tsubst, isTy, ebeq]
    unfold opT at h ⊢
    have ho' := ho
    unfold OnlyTps at ho'
    cases e <;> simp only [operT, Bool.and_true, Bool.and_eq_true] at h ⊢ <;>
      first
        | exact hb h
        | (simp only [Inox.TypeSubst.esubst, Expr.PropAnd.injEq, Expr.PropOr.injEq] at ho'
           simp only [mmE, Bool.and_eq_true] at hm
           simp at hs; exact ihL _ (by omega) ho' hm h)
        | (simp only [Inox.TypeSubst.esubst, Expr.PropNot.injEq] at ho'
           simp only [mmE, Bool.and_eq_true] at hm
           simp at hs; exact ih _ (by omega) ho' hm hC hE h)
        | (simp only [Inox.TypeSubst.esubst, Expr.PropImplies.injEq, Expr.PropEquals.injEq] at ho'
           simp only [mmE, Bool.and_eq_true] at hm
           simp at hs; exact ⟨ih _ (by omega) ho'.1 hm.1 hC hE h.1, ih _ (by omega) ho'.2 hm.2 hC hE h.2⟩)
        | (simp only [Inox.TypeSubst.esubst, Expr.PropIf.injEq] at ho'
           simp only [mmE, Bool.and_eq_true] at hm
           simp at hs
           exact ⟨⟨ih _ (by omega) ho'.1 hm.1.1 hC hE h.1.1, ih _ (by omega) ho'.2.1 hm.1.2 hC hE h.1.2⟩,
             ih _ (by omega) ho'.2.2 hm.2 hC hE h.2⟩)
        | (simp only [Inox.TypeSubst.esubst, Expr.Forall.injEq] at ho'
           simp only [mmE, Bool.and_eq_true] at hm
           simp at hs
           exact ih _ (by omega) ho'.2 hm.2 (ctxSubst_params hr hC ho'.1) (erased_params hE _) h)
end

/-! ## Assumptions that are checked once -/

section
variable {P : Program}

/-- The type parameters in the types of the free variables of `p`. -/
def varTps (Γ : List (Id × Ty)) (p : Expr) : List Id :=
  (fvE p).flatMap fun z => match ibVarTy Γ z with
    | some T => tyParsIn (erase T)
    | none => []

/-- The types of the free variables of `p`, without refinements. -/
def fvCtx (Γ : List (Id × Ty)) (p : Expr) : List (Id × Ty) :=
  (fvE p).filterMap fun z => (ibVarTy Γ z).map fun T => (z, erase T)

theorem ibVarTy_fvCtx {Γ : List (Id × Ty)} {p : Expr} {x : Id} {T : Ty} (h : ibVarTy (fvCtx Γ p) x = some T) :
    x ∈ fvE p ∧ (ibVarTy Γ x).map erase = some T := by
  unfold fvCtx at h
  generalize fvE p = l at h
  induction l with
  | nil => cases h
  | cons z l ih =>
    simp only [List.filterMap_cons] at h
    cases h1 : ibVarTy Γ z with
    | none =>
      simp only [h1, Option.map_none] at h
      exact ⟨.tail _ (ih h).1, (ih h).2⟩
    | some U =>
      simp only [h1, Option.map_some, ibVarTy] at h
      split at h
      · rename_i e; subst e; cases h; exact ⟨.head _, by rw [h1]; rfl⟩
      · exact ⟨.tail _ (ih h).1, (ih h).2⟩

/-- **The assumption `p` of the context `Δ0` type checks with its type parameters for themselves**, with a table of instances
over them, and it names no other type parameters than the types of its free variables. -/
def SpecOk (P : Program) (Δ0 : List (Id × Ty)) (p : Expr) : Prop :=
  ∃ G, TabOk P G ∧ opT P G [] (fvCtx Δ0 p) p = true ∧ OnlyTps (varTps Δ0 p) p ∧
    mmE false p = true ∧ ∀ x ∈ varTps Δ0 p, (boundTps P).contains x = true

/-- **An assumption that type checks once does so wherever it is about values that evaluation tells apart**, as type checks
survive the replacement of type parameters by types with an equality. -/
theorem foSpec_of_specOk (hcl : closedTC P = true) {Δ0 : List (Id × Ty)} {p : Expr} (h : SpecOk P Δ0 p) :
    FoSpec P Δ0 p := by
  intro σ Δ hd hC he
  obtain ⟨G, hT, hp, ho, hm, hb⟩ := h
  let D := varTps Δ0 p
  let τ : List (Id × Ty) := D.map fun x => (x, imgT σ (.TypeParameter x))
  have hl : ∀ x, τ.lookup x = if x ∈ D then some (imgT σ (.TypeParameter x)) else none := fun x => by
    show (D.map _).lookup x = _
    generalize D = l
    induction l with
    | nil => rfl
    | cons y l ih =>
      simp only [List.map_cons, List.lookup_cons, ih, List.mem_cons]
      by_cases hx : x = y
      · subst hx; simp
      · simp [hx, beq_eq_false_iff_ne.2 hx]
  have hτ : ∀ x ∈ D, imgT τ (.TypeParameter x) = imgT σ (.TypeParameter x) := fun x hx => by
    have : imgT τ (.TypeParameter x) = erase (imgT σ (.TypeParameter x)) := by
      simp only [imgT, esubst_tp, hl, hx, ite_true, Option.getD_some]
    rw [this, erase_imgT]
  have hr : RelOn D τ [] σ := fun x hx => by
    show imgT σ (.TypeParameter x) = _
    rw [← hτ x hx]; simp [esubst_tp]
  have hdecl : ∀ x, declared_type (pSs P) (imgT σ (.TypeParameter x)) = true := fun x => by
    simp only [imgT, esubst_tp]
    cases hx : σ.lookup x with
    | none => simp [declared_type]
    | some T => exact hd x T hx
  have hT' : ∀ x T, τ.lookup x = some T → x ∈ D ∧ eqTy (pSs P) (eqSorts (pCs P) (pSs P) false) false T = true ∧
      declared_type (pSs P) T = true := fun x T hx => by
    rw [hl] at hx
    split at hx
    · rename_i hxD
      cases hx
      refine ⟨hxD, ?_, hdecl x⟩
      obtain ⟨z, hz, hxz⟩ := List.mem_flatMap.1 hxD
      have e := hC z
      simp only [eqVarsE, eqVars, List.all_eq_true] at he
      have he := he z hz
      rw [ibVarTy_map_erase, e] at he
      cases h0 : ibVarTy Δ0 z with
      | none => rw [h0] at hxz; cases hxz
      | some T0 =>
        rw [h0] at hxz he
        exact (eqTy_imgT (τ := σ) he).2 x hxz
    · cases hx
  have hSp := specs_of hcl fun x T hx => by
    obtain ⟨h1, h2, h3⟩ := hT' x T hx
    rw [hl, ite_eq_left h1] at hx
    cases hx
    exact ⟨hb x h1, erase_imgT _ _, h2, h3⟩
  have hI := imgs_gtImg (D := D) (τ := τ) (σ := σ) hT
  refine ⟨gtImg P D τ σ G, gtOk_img hSp hT hr fun x T hx => (hT' x T hx).2.2, ?_⟩
  have h1 := opT_img hSp hr hI (asmImgs_pairs (List.mem_cons_self ..)) _ p (Nat.lt_succ_self _) ho hm
    (ctxSubst_img τ (fvCtx Δ0 p)) (erased_img τ (fvCtx Δ0 p)) hp
  refine opT_mono_of (instAgree_refl _) (substAgree_refl _) _ p (Nat.lt_succ_self _) (fun x T hx => ?_) h1
  rw [ibVarTy_ctxImg] at hx
  obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨hxp, hU⟩ := ibVarTy_fvCtx hU
  obtain ⟨U0, h0, rfl⟩ := Option.map_eq_some_iff.1 hU
  have e := hC x
  rw [h0, Option.map_some] at e
  have hc : erase (esubst (fun y => σ.lookup y) U0) = imgT τ U0 := by
    have := imgT_comp hr (T := U0) fun y hy => List.mem_flatMap.2 ⟨x, hxp, by rw [h0]; exact hy⟩
    rw [this, esubst_nil, erase_erase, imgT_erase]
  refine ⟨imgT τ U0, ?_, by rw [imgT_erase], fun _ _ _ h => by rw [imgT_erase] at h; exact h⟩
  rw [eraseCtx, ibVarTy_map_erase, e, hc]
end

end Inox.Joined
