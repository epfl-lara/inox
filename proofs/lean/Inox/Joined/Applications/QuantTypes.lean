/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Guards
public import Inox.ResolvedTyping
public import Inox.Joined.TypingsTrue
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The types of quantifiers in the bodies of functions

A quantifier in the body of a function of the input over a type `T` is lowered to one of the query over
the type that `T` is lowered to (`Link.qtyElem`), and the one holds exactly where the other does: a value
of the type of the query is what a value of `T` is lowered to (`guardUp_free_link`), and a value of `T` is
lowered to a value that the program of the query types (`lowA_typed`). `T` may be a type of integers,
datatypes, sets, maps, tuples and function values, nested in any way.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]
open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)

/-- `guardedParam` reads four parts of the signature. -/
theorem guardedParam_congr {S S' : LSig} (h1 : S.wraps = S'.wraps) (h2 : S.qfn = S'.qfn)
    (h3 : S.instOf = S'.instOf) (h4 : ∀ T, guardedFn S T = guardedFn S' T)
    {M : List (Id × List Ty × Id)} {tys : List (Id × LK × Ty)} {ge fe : Ty → Option (Ty × LK)}
    {γ : List (Id × Id)} {x : Id} {T : Ty} :
    guardedParam S M tys ge fe γ x T = guardedParam S' M tys ge fe γ x T := by
  unfold guardedParam
  rw [h1, h2, h3, h4]

mutual
/-- `tagsB` reads the types that the signature gives keys. -/
theorem tagsB_congr {S S' : LSig} (h : S.keyTyB = S'.keyTyB) {ds : List Id} :
    ∀ (k : LK) (T : Ty), tagsB S ds k T = tagsB S' ds k T
  | .mmap _ _ k w, T => by
    cases T <;> simp only [tagsB, h, tagsB_congr h k, tagsB_congr h w]
  | .tuple ks, T => by cases T <;> simp only [tagsB, tagsBs_congr h ks]
  | .mset _ e, T => by cases T <;> simp only [tagsB, tagsB_congr h e]
  | .data _, _ | .tupd _ _, _ | .any, _ => by simp only [tagsB]
  | .int, _ | .prim, _ | .code _, _ | .wrap _, _ | .bool, _ | .bv _ _, _ | .char, _ | .real, _ | .unit, _
  | .sbv _, _ | .fn _ _, _ | .fp _ _, _ | .rm, _ | .str, _
  | .truth, _ => by simp only [tagsB]
/-- `tagsB_congr` position by position. -/
theorem tagsBs_congr {S S' : LSig} (h : S.keyTyB = S'.keyTyB) {ds : List Id} :
    ∀ (ks : List LK) (Ts : List Ty), tagsBs S ds ks Ts = tagsBs S' ds ks Ts
  | [], _ | _ :: _, [] => by simp only [tagsBs]
  | k :: ks, T :: Ts => by simp only [tagsBs, tagsB_congr h k T, tagsBs_congr h ks Ts]
end

section QtyOkLinks
variable {R : InputRead} {r : TermSteps} {L : Link} {bs : List Binding}
  {u : List (Id × List Id × Id × Expr)} {f : List Id}

-- the links of these lemmas differ only in fields that `Link.rtypSym` doesn't read
unseal Link.rtypSym

theorem linkProgram_withUr : linkProgram R r ({ L with ur := u, rf := f } : Link) = linkProgram R r L := rfl

theorem freeBodies_withUr : freeBodies R r ({ L with ur := u, rf := f } : Link) = freeBodies R r L := rfl

theorem lowM_withUr : lowM R r ({ L with ur := u, rf := f } : Link) = lowM R r L := by
  unfold lowM
  rw [show linkProgram R r ({ L with ur := u, rf := f } : Link) = linkProgram R r L from rfl]
  rfl

theorem guardTab_withUr : ({ L with ur := u, rf := f } : Link).guardTab R r = L.guardTab R r := by
  funext T
  have h1 : ({ L with ur := u, rf := f } : Link).witDs R = L.witDs R := rfl
  have h2 : ({ L with ur := u, rf := f } : Link).tabSort R r T = L.tabSort R r T := rfl
  have h3 : ({ L with ur := u, rf := f } : Link).tabRight R r = L.tabRight R r := rfl
  have h11 : (({ L with ur := u, rf := f } : Link).sig R).eqSorts = (L.sig R).eqSorts := rfl
  have h12 : tagsB (({ L with ur := u, rf := f } : Link).sig R) = tagsB (L.sig R) := by
    funext ds k T; exact tagsB_congr (by funext A B; unfold LSig.keyTyB; rfl) k T
  unfold Link.guardTab
  rw [h1, h2, h3, h11, h12]

theorem guardFn_withUr : ({ L with ur := u, rf := f } : Link).guardFn R r = L.guardFn R r := by
  funext T
  have h2 : ({ L with ur := u, rf := f } : Link).guardSort R r T = L.guardSort R r T := rfl
  have h5 : ({ L with ur := u, rf := f } : Link).gk R T = L.gk R T := rfl
  have h6 : ({ L with ur := u, rf := f } : Link).cgFn R = L.cgFn R := rfl
  have h7 : ({ L with ur := u, rf := f } : Link).ontoKf R r = L.ontoKf R r := rfl
  have h8 : ({ L with ur := u, rf := f } : Link).ontoFn R = L.ontoFn R := rfl
  have h9 : ({ L with ur := u, rf := f } : Link).rightKf R r = L.rightKf R r := rfl
  have h10 : ({ L with ur := u, rf := f } : Link).kfdom = L.kfdom := rfl
  have h11 : (({ L with ur := u, rf := f } : Link).sig R).eqSorts = (L.sig R).eqSorts := rfl
  have h12 : tagsB (({ L with ur := u, rf := f } : Link).sig R) = tagsB (L.sig R) := by
    funext ds k T; exact tagsB_congr (by funext A B; unfold LSig.keyTyB; rfl) k T
  unfold Link.guardFn
  rw [h2, h5, h6, h7, h8, h9, h10, h11, h12]
  rfl

theorem guardElem_withUr : ({ L with ur := u, rf := f } : Link).guardElem R r = L.guardElem R r := by
  funext T
  have h1 : ({ L with ur := u, rf := f } : Link).witDs R = L.witDs R := rfl
  have h2 : ({ L with ur := u, rf := f } : Link).guardSort R r T = L.guardSort R r T := rfl
  have h3 : ({ L with ur := u, rf := f } : Link).ontoData R r = L.ontoData R r := rfl
  have h4 : ({ L with ur := u, rf := f } : Link).rightKd R r = L.rightKd R r := rfl
  have h11 : (({ L with ur := u, rf := f } : Link).sig R).eqSorts = (L.sig R).eqSorts := rfl
  have h12 : tagsB (({ L with ur := u, rf := f } : Link).sig R) = tagsB (L.sig R) := by
    funext ds k T; exact tagsB_congr (by funext A B; unfold LSig.keyTyB; rfl) k T
  unfold Link.guardElem
  rw [h1, h2, h3, h4, h11, h12, guardTab_withUr, guardFn_withUr]

theorem qtyGuard_withUr (T : Ty) (g : Id) :
    ({ L with ur := u, rf := f } : Link).qtyGuard R r T g = L.qtyGuard R r T g := by
  unfold Link.qtyGuard
  rw [lowM_withUr, guardElem_withUr,
    show ({ L with ur := u, rf := f } : Link).freeElem R r = L.freeElem R r from rfl,
    show ({ L with ur := u, rf := f } : Link).sortTyped R r T = L.sortTyped R r T from rfl,
    show ({ L with ur := u, rf := f } : Link).qk R T = L.qk R T from rfl,
    show ({ L with ur := u, rf := f } : Link).freeKf R = L.freeKf R from rfl,
    show ({ L with ur := u, rf := f } : Link).cgFn R = L.cgFn R from rfl,
    guardedParam_congr (S := ({ L with ur := u, rf := f } : Link).sig R) (S' := L.sig R)
      rfl rfl rfl fun _ => rfl]
  rfl

theorem qtyElem_withUr (T : Ty) :
    ({ L with ur := u, rf := f } : Link).qtyElem R r T = L.qtyElem R r T := by
  unfold Link.qtyElem; rfl

theorem qtyGuard_inBs (T : Ty) (g : Id) :
    (L.withInBs bs).qtyGuard R r T g = L.qtyGuard R r T g := by
  unfold Link.qtyGuard
  rw [lowM_inBs, guardElem_inBs]
  rfl

theorem guardTy_withUr (g : Id) :
    ({ L with ur := u, rf := f } : Link).guardTy R r g = L.guardTy R r g := by
  unfold Link.guardTy
  rw [lowM_withUr, guardElem_withUr]
  rfl

theorem guardTy_inBs (g : Id) : (L.withInBs bs).guardTy R r g = L.guardTy R r g := by
  unfold Link.guardTy
  rw [lowM_inBs, guardElem_inBs, sig_inBs]
  rfl

theorem qtyTypFn_withUr (T : Ty) (g : Id) :
    ({ L with ur := u, rf := f } : Link).qtyTypFn R r T g = L.qtyTypFn R r T g := by
  unfold Link.qtyTypFn; rfl

theorem qtyTypFn_inBs (T : Ty) (g : Id) :
    (L.withInBs bs).qtyTypFn R r T g = L.qtyTypFn R r T g := by
  unfold Link.qtyTypFn; rfl

/-- The check of the types of quantifiers reads what the link gives each type and symbol. -/
theorem qtyOk_congr {L' : Link} (h1 : ∀ T, L'.qtyElem R r T = L.qtyElem R r T)
    (h2 : ∀ T g, L'.qtyGuard R r T g = L.qtyGuard R r T g)
    (h3 : ∀ T g, L'.qtyTypFn R r T g = L.qtyTypFn R r T g) :
    Link.qtyOk R r L' = Link.qtyOk R r L := by
  funext p
  unfold Link.qtyOk
  simp only [h1, h2, h3]

theorem qtyOk_withUr : Link.qtyOk R r ({ L with ur := u, rf := f } : Link) = Link.qtyOk R r L :=
  qtyOk_congr qtyElem_withUr qtyGuard_withUr qtyTypFn_withUr

theorem qtyOk_withRefs : Link.qtyOk R r (L.withRefs R r) = Link.qtyOk R r L := by
  unfold Link.withRefs
  exact qtyOk_withUr (L := L) (u := L.refsOf R) (f := _)

theorem qtyOk_inBs : Link.qtyOk R r (L.withInBs bs) = Link.qtyOk R r L :=
  qtyOk_congr (fun _ => rfl) qtyGuard_inBs qtyTypFn_inBs
end QtyOkLinks

theorem qk_spec {R : InputRead} {L : Link} {T : Ty} {k : LK} (h : L.qk R T = some k) :
    R.clTy T = true ∧ L.innerTy R T T = true ∧ L.fnK R T = some k := by
  unfold Link.qk at h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.1.1, hc.1.2, h⟩

/-- The codes at the type `T` itself (`Link.fnCodes`) lower the values that those of all types do, at
the kind of the values of `T` (`Link.fnK`): a dispatcher applies the codes at its own type only. -/
theorem vk_fnCodes {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {C : Codes}
    {K : CMap} {T : Ty} {k : LK} (hk : L.fnK R T = some k) (he : erase T = T) {u w : Value}
    (h : VK K C k u w (linkCT O cd R L)) : VK K (L.fnCodes O cd R C T) k u w (linkCT O cd R L) := by
  cases hg : fnTyGraph (L.cg R) T with
  | none => rwa [fnCodes_none (by rw [hg]; rfl)]
  | some g =>
  obtain ⟨Ts, U, -, hT, -⟩ := fnTyGraph_cg hg
  rw [he, erase] at hT
  obtain ⟨-, hkA, -⟩ := fnK_spec hk
  have hk' : (L.cgFn R (erase T)).map .code = some k := by
    rw [← hT] at hkA ⊢; simpa only [kA] using hkA
  obtain ⟨g1, hg1, rfl⟩ := Option.map_eq_some_iff.mp hk'
  have hd := cgFn_dTy hg1
  cases h with
  | mk hj hb =>
  obtain ⟨-, hct⟩ := codesAt_inv hj hb
  simp only [linkCT, decide_eq_true_eq] at hct
  have hS : L.StandsFor O cd R T _ _ := standsFor_erase hd.symm hct
  obtain ⟨B, hB, hb'⟩ := codesAt_mk (CT := linkCT O cd R L) (h := g1) (C := L.fnCodes O cd R C T)
    (B := fun v => L.StandsFor O cd R T v _) (by
      unfold Link.fnCodes; rw [ite_eq_left (by rw [hg]; rfl)]) hS (by
      simp only [linkCT, decide_eq_true_eq]; exact hct)
  exact .mk hB hb'

/-- The values that Inox gives a type of `Link.qk` are of type-checked closures of the classes of values. -/
theorem qk_val {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {L : Link} [PerLink O R L] {T : Ty} {k : LK} (h : L.qk R T = some k)
    {E : List Binding} {v : Value} (ht : O.has_type R.program (.Env [] E) v T = true) :
    CVal O R.program (erase T) v := by
  have htc := tcv_of_clTy hO hTW (qk_spec h).1 ht
  refine ⟨htc, fun on => ?_⟩
  unfold Link.qk at h
  obtain ⟨hc, -⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, PerLink.qtOn (O := O) (R := R) (L := L) on, Bool.not_true,
    Bool.false_eq_true, false_or] at hc
  rcases hc.2 with hf | ⟨he, hT⟩
  · exact (val_fo (P := R.program) hf.1 hf.2 htc).2 on
  · rw [Inox.Lowered.tyEq_eq _ _ _ he]
    exact (((PerLink.res (L := L) on).told.1 _ (PerLink.looses (O := O) (R := R) (L := L) on ▸ hT) _ v).1 ht).2 on

/-- `refPos` and `refSelf` of a constructor whose fields the query doesn't refine. -/
theorem refPos_none {F : List FunDef} {Rf : List Refinement} {I : Id → Option Id} {c' : Id}
    {σ : List (Id × Ty)} (h : ∀ r ∈ Rf, r.1 ≠ c') :
    ∀ {fs : List Param} {fs' : List (Id × Ty)}, fs.length = fs'.length →
      refPos F Rf I c' σ fs fs' = true ∧ refSelf Rf c' σ fs fs' = true := by
  have hf : ∀ f', Rf.find? (fun r => r.1 == c' && r.2.1 == f') = none := fun f' =>
    List.find?_eq_none.mpr fun r hr => by simp [h r hr]
  intro fs
  induction fs with
  | nil => intro fs' hl; cases fs' <;> simp [refPos, refSelf] at hl ⊢
  | cons p fs ih =>
    intro fs' hl
    cases p with
    | Param x T =>
    cases fs' with
    | nil => simp at hl
    | cons p' fs' =>
      obtain ⟨f', T'⟩ := p'
      have := ih (fs' := fs') (by simpa using hl)
      simp [refPos, refSelf, hf, this]

theorem substParams_length (σ : List (Id × Ty)) : ∀ fs, (substParams σ fs).length = fs.length
  | [] => rfl
  | .Param _ _ :: fs => by simp [substParams, substParams_length σ fs]

/-- What `Link.freeKf` says of a datatype. -/
theorem freeKf_spec {R : InputRead} {L : Link} {s : Id} {Us : List Ty} (h : L.freeKf R s Us = true) :
    L.kfdom s Us = true ∧ (∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      (∃ ks, kAs L.τ (L.freeKf R) L.nmE (L.cgFn R) (fieldsAt R.ctors R.sorts s Us c) = some ks) ∧
      ∀ r ∈ L.refinements R, r.1 ≠ ((L.sig R).ctors c (erase_all Us)).getD c) := by
  obtain ⟨hd, h⟩ := instFix_spec h
  rw [Bool.and_eq_true] at h
  refine ⟨hd, fun c fs hc => ⟨Option.isSome_iff_exists.mp (ctorFieldsAll_spec h.1 hc), ?_⟩⟩
  have := List.all_eq_true.mp h.2 _ (Inox.Simplified.lookup_ctor_mem hc).1
  simpa using this

/-- A value of a type without refinements whose values are all lowered to ones that the program of the
query types (`Link.freeKf`) is lowered to one of the type that its type is lowered to. -/
theorem low_typed_link {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link}
    [PerLink O R L] [KeepsAdmitted O R.program] {cd : Ty → Value → Int}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) (hD : DataOk (dataOf r))
    (hF : FoData (dataOf r)) (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hwr : ∀ p ∈ L.τ, (L.refinements R).all (·.1 != p.2) = true) {T : Ty} {k : LK}
    (hkA : (kA L.τ (L.freeKf R) L.nmE (L.cgFn R) T).isSome = true) (hqk : L.qk R T = some k)
    (hok : ekTyOk (dataOf r) L.τ L.τs L.μ T = true) {u : Value}
    (hu : O.has_type R.program (.Env [] []) u T = true) :
    ∃ w, (∀ E', O.has_type (linkProgram R r L0) E' w (lowTy L.τs L.μ T) = true) ∧
      Has (L.sig R).kinds (CodeTy O R L) k u ∧
      VK (L.sig R).cmap (codesT O R.program cd) k u w (linkCT O cd R L) := by
  have hP : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
    unfold linkProgram; rw [hLrefs]
  have hcv := qk_val hO hTW hqk hu
  have hof : OfTy R.ctors R.sorts T u := ofTy_of_tcv hcv.1
  refine ⟨lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T u, fun E' => ?_,
    innerTy_has hO hTW (qk_spec hqk).2.2 (qk_spec hqk).2.1 rfl hcv hu,
    fnK_vk hC.ctorInj (qk_spec hqk).2.2 (fun F g ps b e h => by
      obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := g)
        (T := F) (cgFn_dTy h) (.ClosureV ps b e)
      exact vk_code_of hB0 hb0) (rep_self hof)⟩
  rw [hP]
  rw [hP] at hTQ
  have hDt := dataTyF_link hrmF
  exact lowA_typed (I := fun _ => none) (H := OfTy R.ctors R.sorts) (fns := R.funs) (is := R.interps)
    (eqm := _) hO hTW hTQ hD hF
    (fun s tps hd => hDt s tps (freeKf_spec hd).1)
    (fun s tps hd c fs hc => ((freeKf_spec hd).2 c fs hc).1)
    (fun s tps hd c fs d i fs' s0 tparams inv eq hc hs hfc => by
      refine refPos_none ((freeKf_spec hd).2 c fs hc).2 ?_
      obtain ⟨d1, i1, fs1, hfc1, -, hm, -⟩ := hDt s tps (freeKf_spec hd).1 c fs hc
      rw [hfc] at hfc1
      cases hfc1
      have := congrArg List.length hm
      simpa [lowTys_length, fieldsAt, hc, hs, substParams_length] using this.symm)
    (fun c s h hw i env' => by
      obtain ⟨a, ha⟩ := h
      exact wrap_has_type hO hTQ hw (hwr (a, c) (Inox.Lowered.mem_of_lookup ha)) i env')
    (fun _ _ h => by cases h) partsH_ofTy (sizeOf u + 1) u (Nat.lt_succ_self _) T (.Env [] []) E' hu T
    (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]) hof hof
    (Option.isSome_iff_exists.mp hkA) hok

/-- A call without type arguments doesn't depend on the types of the type parameters around it. -/
theorem fcall_noTys {A : Asm} {G : Graph} {O : Oracle} {P : Program} (n : Int) (g : Id)
    (t1 t2 : List TypeBinding) (vs : List Value) :
    fcallA A G O P n g [] t1 vs = fcallA A G O P n g [] t2 vs := by
  have h : ∀ (xs : List Id) (t : List TypeBinding), bind_types xs [] t = [] := fun xs t => by
    cases xs <;> simp [bind_types]
  unfold fcallA
  simp only [h]

/-- The types of quantifiers that the link pairs (`Link.qtyOk`) have the same values, among those that the
typing symbol of the pair holds of. -/
theorem qtysOk_link {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link}
    [PerLink O R L] [KeepsAdmitted O R.program] {cd : Ty → Value → Int}
    (hO : O.Sound) (hnq : L.quots = none) (hTW : O.TypingWF R.program)
    (hCd : ClassCodes O R.program cd) (hTQ : O.TypingWF (linkProgram R r L0)) (hD : DataOk (dataOf r))
    (hF : FoData (dataOf r)) (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hwr : ∀ p ∈ L.τ, (L.refinements R).all (·.1 != p.2) = true)
    (hTys : ∀ g g0 k T, L.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (L.mngC O cd R g) (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T))
    (hTc : ∀ t ∈ L.tys, tysCheck R r L t = true) {up : Value → Value}
    (hU : UpOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) up
      (lowM R r L) (linkCT O cd R L))
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hWW : ∀ a c s', (L.sig R).wraps a = some (c, s') → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hTr : ∀ v, TrueAt (asmC G O (linkProgram R r L0)) G O R.program (linkProgram R r L0) L.typFns L.nm
      (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) [] v)
    (hq : ∀ p ∈ L.qe, L.qtyOk R r p = true) :
    QTysOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) := by
  intro T T' k gd hT
  simp only [Link.sig, hnq, Option.isSome_none, Bool.false_eq_true, ite_false] at hT
  obtain ⟨⟨T1, T2, k1, gd1⟩, hf, he⟩ := Option.map_eq_some_iff.mp hT
  cases he
  have h1 := List.find?_some hf
  cases Inox.Lowered.tyEq_eq _ _ _ h1
  replace hq := hq _ (List.mem_of_find?_eq_some hf)
  unfold Link.qtyOk at hq
  split at hq
  rotate_left
  · cases hq
  next U k0 hel =>
  simp only [Bool.and_eq_true] at hq
  obtain ⟨hU1, hk1⟩ := hq
  cases Inox.Lowered.tyEq_eq _ _ _ hU1
  cases LK.eqB_eq _ _ hk1
  -- the typing at a type that the environment makes `T1` of
  have hres : erase T1 = T1 → ∀ E T0, O.resolve (env_types E) T0 = T1 → ∀ v,
      O.has_type R.program E v T0 = O.has_type R.program (.Env [] []) v T1 := by
    intro her E T0 h v
    cases E with
    | Env tys vars =>
    simp only [env_types] at h
    rw [hTW.toAnswered.has_type_resolved hO (by rw [h]; exact her) R.program vars [] v, h]
  cases gd with
  | some g =>
    -- the values of the type that the typing symbol holds of
    dsimp only at hel
    rcases Option.or_eq_some_iff.mp hel with hel | ⟨-, hel⟩
    swap
    · -- the values of the type that the typing function holds of
      unfold Link.qtyTypFn at hel
      obtain ⟨hc, hel⟩ := Option.ite_none_right_eq_some.mp hel
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hkA, her⟩, hst⟩ := hc
      have her := Inox.Lowered.tyEq_eq _ _ _ her
      split at hel
      rotate_left
      · cases hel
      next g' s' k2 hfg hqk =>
      obtain ⟨hc, hel⟩ := Option.ite_none_right_eq_some.mp hel
      cases hel
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, hT'⟩, hkk⟩ := hc
      cases LK.eqB_eq _ _ hkk
      have hmem := typFnOf_mem hfg
      have hT' := Inox.Lowered.tyEq_eq _ _ _ hT'
      have hok : ekTyOk (dataOf r) L.τ L.τs L.μ T1 = true := by
        simp only [Link.sortTyped, Bool.and_eq_true] at hst
        exact hst.1.1.1
      refine ⟨fun E' w => hTW.wfc (hT' ▸ sortTyped_wf hO hD hLrefs hst E' w), fun E T0 h0 =>
        ⟨fun E' w hw => ?_, fun u hu => ?_⟩⟩
      · obtain ⟨b, f0, hb⟩ := hU.total w T1 _ s' E' [] (List.mem_append_left _ hmem) hw
        refine ⟨b, ⟨f0, fun f hf tenv => (fcall_noTys f _ tenv [] _).trans (hb f hf)⟩, fun hbt => ?_⟩
        subst hbt
        obtain ⟨h1, h2, h3⟩ := hU.guarded w T1 _ s' (.Env [] []) E' (List.mem_append_left _ hmem) rfl hw ⟨f0, [], hb _ (Int.le_refl _)⟩
        exact ⟨_, by rw [hres her E T0 h0]; exact h1, h2, h3⟩
      · rw [hres her E T0 h0] at hu
        obtain ⟨w, hw, hk, hv⟩ := low_typed_link (cd := cd) hO hTW hTQ hD hF hC hrmF hLrefs hwr hkA hqk hok hu
        have hw' : ∀ E', O.has_type (linkProgram R r L0) E' w (.ADTType s' []) = true := fun E' => by
          rw [hT']; exact hw E'
        obtain ⟨f0, hb⟩ := hTr w u T1 _ s' (.Env [] []) T1 (.Env [] []) hmem (resolve_nil hO _) hu hv (hw' _)
        exact ⟨w, hw', ⟨f0, fun f hf tenv => (fcall_noTys f _ tenv [] _).trans (hb f hf)⟩, hk, hv⟩
    unfold Link.qtyGuard at hel
    obtain ⟨hc, hel⟩ := Option.ite_none_right_eq_some.mp hel
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hkA, her⟩, hst⟩ := hc
    have her := Inox.Lowered.tyEq_eq _ _ _ her
    split at hel
    rotate_left
    · cases hel
    next x T'' k' g' g0 k1 T2 k2 hgp hfg hqk =>
    obtain ⟨hc, hel⟩ := Option.ite_none_right_eq_some.mp hel
    cases hel
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨rfl, hT'⟩, hkk1⟩, hkk2⟩, hal⟩ := hc
    cases LK.eqB_eq _ _ hkk1
    cases LK.eqB_eq _ _ hkk2
    obtain ⟨T3, hp, hg⟩ := guardUp_link hO hnq hTW hCd hTQ hD hdm hC hrm hrmF hLrefs hTys hTc hU hWF hWW rfl rfl
      _ _ _ _ _ hgp
    cases hp
    refine ⟨fun E' w => hTW.wfc (hg E' w).1, fun E T0 h0 => ⟨fun E' w hw => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨bb, hv, h⟩ := (hg E' w).2 hw
      refine ⟨bb, hv, fun hb => ?_⟩
      obtain ⟨u, -, hk, hv, ht⟩ := h hb (.Env [] []) rfl
      refine ⟨u, ?_, hk, hv⟩
      rw [hres her E T0 h0]
      exact ht.elim id fun h => her ▸ h.2
    · rw [hres her E T0 h0] at hu
      simp only [Link.sortTyped, Bool.and_eq_true] at hst
      obtain ⟨w, hw, hk, hv⟩ := low_typed_link (cd := cd) hO hTW hTQ hD hF hC hrmF hLrefs hwr hkA hqk
        hst.1.1.1 hu
      have hG := hTys _ _ _ _ hfg
      rw [typingGB_alpha hTW hal, ← fnCodes_erase T2, tyAlpha_erase hal, fnCodes_erase] at hG
      exact ⟨w, fun E' => by rw [Inox.Lowered.tyEq_eq _ _ _ hT']; exact hw E',
        Inox.Lowered.guardVal_graph hG (typingGB_of ⟨_, like_refl _, u, hu,
          vk_fnCodes (qk_spec hqk).2.2 her hv⟩), hk, hv⟩
  | none =>
  dsimp only at hel
  unfold Link.qtyElem at hel
  obtain ⟨hc, hel⟩ := Option.ite_none_right_eq_some.mp hel
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hkA, hqk⟩ := hc
  obtain ⟨kq, hqk⟩ := Option.isSome_iff_exists.mp hqk
  have hg := guardUp_free_link (G := G) hO hnq hTW hCd hTQ hD hC hrmF hLrefs hU.wrap hel
  -- what `Link.freeElem` says of the type
  have hel' := hel
  unfold Link.freeElem at hel'
  obtain ⟨hc, hel'⟩ := Option.ite_none_right_eq_some.mp hel'
  obtain ⟨k', hk, he⟩ := Option.map_eq_some_iff.mp hel'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [(qk_spec hqk).2.2] at hk
  cases hk
  simp only [Bool.and_eq_true, Link.typesTcv, Link.sortTyped] at hc
  have her := Inox.Lowered.tyEq_eq _ _ _ hc.1.1.1
  have hok := hc.1.2.1.1.1
  refine ⟨fun E' w => hTW.wfc (hg E' w).1, fun E T0 h0 => ⟨fun E' w hw => ⟨true, rfl, fun _ => ?_⟩,
    fun u hu => ?_⟩⟩
  · -- a value of the type of the query is what a value of the type is lowered to
    obtain ⟨_, rfl, h⟩ := (hg E' w).2 hw
    obtain ⟨u, -, hk, hv, ht⟩ := h rfl (.Env [] []) rfl
    exact ⟨u, by rw [hres her E T0 h0]; exact ht.elim id fun h => her ▸ h.2, hk, hv⟩
  · -- and a value of the type is lowered to one of the type of the query
    rw [hres her E T0 h0] at hu
    obtain ⟨w, hw, hk, hv⟩ := low_typed_link (cd := cd) hO hTW hTQ hD hF hC hrmF hLrefs hwr hkA hqk hok hu
    exact ⟨w, hw, rfl, hk, hv⟩

end Inox.Joined
