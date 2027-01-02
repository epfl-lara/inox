/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Down
public import Inox.Joined.FalseSound
public import Inox.Joined.Applications.CaptureKinds
public import Inox.Joined.Applications.Refined
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Quantifiers that hold, at the variables that witness their parameters

The query has an instance of a quantifier of the input in its place, at a variable for each parameter. Where
the quantifier fails, these variables are its witnesses, and the instance fails. Where it holds, they have any
values of the types of the parameters (`Link.dfltWit`), so that the instance holds too: `instQ_sound`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos Smtm
variable [Inox.Bridge.FunTyping] [ByResults]

omit [Inox.Bridge.FunTyping] [ByResults] in
/-- A value of a type that mentions no variable is of it in any environment without types. -/
theorem has_type_closed_any {O : Oracle} (hT : O.Answered) {P : Program} {E E' : List Binding} {v : Value}
    {T : Ty} {n : Nat} (hc : closedIn n [] T = true) (ht : O.has_type P (.Env [] E) v T = true) :
    O.has_type P (.Env [] E') v T = true := by
  have := hT.respecting _ _ (sq_has_type_closed (P := P) (v := v) (tys := []) (E := E) (E' := E') hc)
  simp only [Oracle.answer] at this
  rw [← this]; exact ht

omit [Inox.Bridge.FunTyping] [ByResults] in
/-- Parameters whose types have values, where `W` holds of those of the variables of the query that witness
them, have values of their types in any environment, and `W` holds of them. -/
theorem params_inst {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {cg : Wits}
    {ω : List (Id × Id)} {W : Id × Value → Prop} : ∀ {ps : List Param},
    (∀ x U, .Param x U ∈ ps → closedIn 100 [] U = true ∧ ∃ v, O.has_type P (.Env [] []) v U = true ∧
      ∀ y k, witVar cg ω x U = some (y, k) → W (y, v)) →
    ∃ vs, (∀ vars, O.params_have_types P (.Env [] vars) vs ps = true) ∧ ∀ p ∈ named cg ω ps vs, W p
  | [], _ => ⟨[], fun vars => by rw [(hTW.so hO).params_have_types]; twf, fun p hp => by simp [named] at hp⟩
  | .Param x U :: ps, h => by
    obtain ⟨hc, v, hv, hW⟩ := h x U List.mem_cons_self
    obtain ⟨vs, hvs, hWs⟩ := params_inst hO hTW fun x' U' hm => h x' U' (List.mem_cons_of_mem _ hm)
    refine ⟨v :: vs, fun vars => ?_, fun p hp => ?_⟩
    · up_typing
      simp only [Bool.and_eq_true]
      exact ⟨has_type_closed_any hTW.toAnswered hc hv, hvs _⟩
    · simp only [named, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hp
      rcases hp with ⟨⟨y, k⟩, hy, rfl⟩ | hp
      · exact hW y k hy
      · exact hWs p hp

omit [ByResults] in
/-- **A quantifier that holds, as its instance at the variables of the query that witness its parameters**: the
instance holds where these have values of the types of the parameters (`hV`), and where the query guards
it, so do the typings of the parameters. -/
theorem instQ_sound {O : Oracle} (hO : O.Sound) {Gs G : Graph} {Ps P : Program} (hTW : O.TypingWF Ps)
    {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {cg : Wits} {ω : List (Id × Id)} {bs : List Binding} {env' : Env} {τok : TypGuards}
    (hCg : WitsOk O Ps cg S.kinds Cd)
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Ps E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    (hTk : TypGuardsOk G O P Ps S C Cd CT B env' τok)
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ (.Env [] bs) env' CT) {ps : List Param} {b : Expr}
    (hV : ∀ x U, .Param x U ∈ ps → closedIn 100 [] U = true ∧ ∃ v, O.has_type Ps (.Env [] []) v U = true ∧
      ∀ y k, witVar cg ω x U = some (y, k) → WitL S.cmap C env' (y, v) cg ω CT (witInst S cg.dk))
    (hK : KeysIn CT cg (keysOf cg ω ps))
    {nx : QInsts} (hNx : NoStuckAt nx Gs O Ps (.Env [] bs))
    (hs : partialFns Ps = false ∨ nx.ok ps b = true)
    {f : Int} (hq : ftruth Gs O Ps f (.Env [] bs) (.Forall ps b) = .Ok true) :
    ∃ vars : List Binding, (∃ m : Int, 0 ≤ m ∧ ftruth Gs O Ps m (.Env [] vars) b = .Ok true) ∧
      ∀ Γ' ∈ [wctx Γ cg ω ps, wctxD S Γ cg ω ps],
        EnvOk G O P S.cmap C S.kinds Cd B Γ' (.Env [] vars) env' CT ∧
      ∀ τ, typedGuardsOk τok Γ' ps τ = true →
        ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' τ = .Ok (.BoolV true) := by
  obtain ⟨vs, hvs, hW⟩ := params_inst (cg := cg) (ω := ω)
    (W := fun p => WitL S.cmap C env' p cg ω CT (witInst S cg.dk)) hO hTW hV
  rw [Inox.FMono.ftruth_forall] at hq
  obtain ⟨m, hm⟩ := (Inox.FLocal.asmC_true_iff hO).1 hq vs (fun _ => by simp only [capture]; exact hvs _)
    fun hp _ hst => by
      rcases hs with hs | hs
      · rw [hs] at hp; cases hp
      · exact hNx.1 ps b vs hs (by simp only [capture]; exact hvs _) hst
  simp only [ftinstanceA] at hm
  split at hm
  · next bw hbw =>
    refine ⟨append_env bw bs, ⟨max m 0, le_max_right _ _,
      (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) _ _).ok hm⟩, fun Γ' hΓ => ?_⟩
    have hE' : EnvOk G O P S.cmap C S.kinds Cd B Γ' (.Env [] (append_env bw bs)) env' CT := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΓ
      rcases hΓ with rfl | rfl
      · exact envOk_wctx (E := .Env [] []) hO hTW hCg rfl hE (hvs _) hbw hW (fnKeys_of hK)
      · exact envOk_wctxD (E := .Env [] []) hO hTW hCg hDK rfl hE (hvs _) hbw hW (fnKeys_of hK)
    refine ⟨hE', fun τ hτ => ?_⟩
    obtain ⟨N, hN⟩ := typedGuardsOk_true (E := .Env [] []) hO hTW hTk hτ rfl (hvs _) hbw hE'
    exact ⟨N, fun m hm => Inox.Lowered.eval_bool_ok (hN m hm)⟩
  · cases hm
  · cases hm

/-- **The value of a witness of a datatype, at the kind of its sort**: that of `dsorts`, in any environment, or
of `Link.witDK`, in one without types. -/
theorem witInst_vk {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} [PerLink O R L] (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    {cd : Ty → Value → Int} {dk : Id → List Ty → Option Id} {s i : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : witInst (L.sig R) dk s tps = some i) (hcl : closedTys tps = true)
    (hdk : dk s tps = some i → L.witDK R s tps = some i ∧ ∃ vars, E = .Env [] vars)
    (ht : O.has_type R.program E v (.ADTType s tps) = true)
    (hvr : VR (L.sig R).cmap (codesT O R.program cd) v
      (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s tps) v)) :
    VK (L.sig R).cmap (codesT O R.program cd) (.data i) v
      (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s tps) v) (linkCT O cd R L) := by
  rcases Option.or_eq_some_iff.mp hd with hd | ⟨-, hd⟩
  · by_cases hds : dataWit (L.sig R) s tps = true
    swap
    · simp [dataWitI, hds] at hd
    rw [dataWitI_eq hds] at hd
    cases hd
    simp only [dataWit, Bool.and_eq_true] at hds
    exact vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R) (fun _ _ h => codeTy_clo h)
      (dsorts_notRich hds.1) hvr (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hds.1 hcl ht)
      (.noClo (dsorts_noCloT hO hTW hds.1 hcl ht))
  · obtain ⟨hd, vars, rfl⟩ := hdk hd
    obtain ⟨hh, hdf⟩ := witDK_of_has_type hO hTW hψ hd hcl ht
    exact vk_of_vr_df codesT_plain (sig_plain L R)
      (fun g w h => codeTy_clo (CodeTyE.codeTy g w h)) (witDK_notRich hd) hvr hh (hdf cd)

/-- The value of a variable of the query that witnesses a parameter of the type `T` is the lowering of its
value `v`, so the parameter with the value `v` is lowered to it. -/
theorem witL_of_awOk {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} [PerLink O R L] (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    {cd : Ty → Value → Int} {env' : Env} {y : Id} {T : Ty} {v : Value}
    (hT : (L.wkeys R).lookup y = some T) {vars : List Binding}
    (ht : O.has_type R.program (.Env [] vars) v T = true)
    (h : AwOk O cd R L (codesT O R.program cd) (linkCT O cd R L) T v)
    (hl : lookup_var (env_vars env') y = .Ok (witLow cd R L T v)) :
    WitL (L.sig R).cmap (codesT O R.program cd) env' (y, v) (L.wits R) L.ω (linkCT O cd R L)
      (witInst (L.sig R) (L.wits R).dk) := by
  obtain ⟨hwv, h1, h2⟩ := h
  refine ⟨_, hl, fun T' k hT' hk => ?_, .inr fun s tps i hT' hd hcl => ?_, fun hn => ?_⟩
  · obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
    exact (h2 k hk).2
  · obtain rfl : T = .ADTType s tps := Option.some.inj (hT.symm.trans hT')
    have hek := witInst_ek (e := .BooleanLiteral true) hd hcl
    obtain ⟨-, hvr⟩ := h1 hek
    rw [witLow_none hek]
    exact witInst_vk hO hTW hψ hd hcl (fun h => ⟨h, vars, rfl⟩) ht
      (hvr.resolve_right fun ⟨_, _, h⟩ => collV_not_adt hO hTW h ht)
  · have hek := hn T hT
    obtain ⟨ha, hvr0⟩ := h1 hek
    rw [witLow_none hek]
    refine ⟨ha, .inr ⟨fun T' g hT' hg => ?_, fun U k hcv => collV_lowT hcv⟩⟩
    obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
    have hvr := hvr0.resolve_right fun ⟨_, _, h⟩ => by
      obtain ⟨_, _, _, h'⟩ := awit_clo hO hTW (witFnKind_shape hg).1 hwv
      rw [h'] at h; simp [CollV] at h
    exact vk_of_vr_df codesT_plain
      (Cd := { code := fun _ w => ∃ ps b e, w = .ClosureV ps b e }) (sig_plain L R)
      (fun _ _ h => h) rfl hvr (.code (awit_clo hO hTW (witFnKind_shape hg).1 hwv))
      (by have := df_witFn (O := O) (cd := cd) (K := (L.sig R).ctors) hT hg (v := v)
          rwa [show L.witCodeTy R y = T by simp [Link.witCodeTy, hT]] at this)

/-- **The values of the variables of the query that witness parameters**: each has the value of one of the type
of its parameter, whether the quantifier holds or not (`Link.instKey`). -/
theorem inst_vals {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} [PerLink O R L] (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    {cd : Ty → Value → Int} {bs bsQ : List Binding} {AWg : List (Id × Value)} {A : List (Id × Value)}
    {WD : Id → Option Bool} {y : Id} {T : Ty} (hk : L.instKey R y T = true)
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) (hT : (y, T) ∈ L.wkeys R) (hpre : L.pre y = none)
    (hA : ∀ p ∈ A, ∃ e ∈ Link.exs R, ∃ U, (p.1, U) ∈ witKeysC R.funs (L.wits R) L.ω e ∧
      ((∃ ps b, e = .Forall ps b) → ∃ vars, O.has_type R.program (.Env [] vars) p.2 U = true))
    (hAv : ∀ T v, (L.allWits O R A).lookup y = some v → (L.wkeys R).lookup y = some T →
      AwOk O cd R L (codesT O R.program cd) (linkCT O cd R L) T v)
    (hl : lookup_var bsQ y = .Ok (queryVal O cd R r L bs (L.allWits O R A) AWg WD y)) :
    ∃ v, O.has_type R.program (.Env [] []) v T = true ∧
      WitL (L.sig R).cmap (codesT O R.program cd) (.Env [] bsQ) (y, v) (L.wits R) L.ω (linkCT O cd R L)
        (witInst (L.sig R) (L.wits R).dk) := by
  have hTl := lookup_nodup hnd hT
  simp only [Link.instKey, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨hc, hd⟩, hex⟩ := hk
  cases hW : (L.allWits O R A).lookup y with
  | some v =>
    have hv : ∃ vars, O.has_type R.program (.Env [] vars) v T = true := by
      obtain ⟨⟨z, U⟩, hz, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hW)
      obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp he
      cases he
      simp only at hw
      have hU := lookup_nodup hnd hz
      rw [hTl] at hU
      cases hU
      rcases Option.or_eq_some_iff.mp hw with hw | ⟨-, hw⟩
      · obtain ⟨e, he, U, hU, ht⟩ := hA _ (Inox.Lowered.mem_of_lookup hw)
        have hU' := lookup_nodup hnd (show (_, U) ∈ L.wkeys R from List.mem_flatMap.mpr ⟨e, he, hU⟩)
        rw [hTl] at hU'
        cases hU'
        refine ht ?_
        have := hex e he
        split at this
        · exact ⟨_, _, rfl⟩
        · simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
          exact absurd rfl (this _ hU)
      · exact ⟨[], (Link.dfltWit_has hw).2⟩
    obtain ⟨vars, hv⟩ := hv
    refine ⟨v, has_type_closed_any hTW.toAnswered hc hv, witL_of_awOk hO hTW hψ hTl hv (hAv _ _ hW hTl) ?_⟩
    simp only [env_vars, hl, queryVal, hpre, hW, Link.witCodeTy, hTl, Option.getD_some]
  | none =>
    have hkp : keptTy T = true := by
      refine hd.resolve_right fun hd => ?_
      obtain ⟨v, hv⟩ := Link.dfltWit_some hO hd
      have hm : ∃ w, (y, w) ∈ L.allWits O R A := by
        cases hAl : A.lookup y with
        | some w => exact ⟨w, List.mem_filterMap.mpr ⟨_, hT, by simp [hAl]⟩⟩
        | none => exact ⟨v, List.mem_filterMap.mpr ⟨_, hT, by simp [hAl, hv]⟩⟩
      obtain ⟨w, hm⟩ := hm
      obtain ⟨b, hb, -⟩ := lookup_of_mem hm
      rw [hW] at hb
      cases hb
    obtain ⟨w, hw, hlw⟩ : ∃ w, WitV.WitV0 w T ∧ lookup_var bsQ y = .Ok w := by
      simp only [queryVal, hpre, hW, hTl] at hl
      cases T <;> simp only [keptTy, Bool.false_eq_true] at hkp <;>
        first
        | exact ⟨_, ⟨rfl, rfl⟩, hl⟩
        | exact ⟨_, dfltW_witV0 (by simp [keptTy, hkp]), by simpa [witFnKind] using hl⟩
    have hp := witV0_prim hw
    have hek : (L.wits R).ek T = none := by
      cases T <;> simp only [keptTy, Bool.false_eq_true] at hkp <;>
        simp [Link.wits, Link.witRich, witKindT, ewitKind, witKind, keptTy, hkp]
    exact ⟨w, witV_has_type hO hTW ((witV_kept hkp).mpr hw), _, hlw,
      fun T' k hT' hk => (by rw [show T' = T from Option.some.inj (hT'.symm.trans hTl), hek] at hk; cases hk),
      .inl hp, fun _ => ⟨vk_any_of_vr (.prim hp), .inl hp⟩⟩

/-- A witness of a quantifier, not of a predicate that it calls at type arguments, is of its type in an
environment without variables of types. -/
theorem awit_has_nil {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {ek : Ty → Option LK}
    {v : Value} {T : Ty} {p : Prop} (hp : p) (h : AWitV O Q ek v T p) :
    ∃ vars, O.has_type Q (.Env [] vars) v T = true := by
  rcases h with h | ⟨s, tps, ⟨tys, vars⟩, rfl, -, ht, hE⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨-, vars, ht⟩
  · exact ⟨[], witV_has_type hO hTW h⟩
  · obtain rfl : tys = [] := hE (.inl hp)
    exact ⟨vars, ht⟩
  · exact ⟨vars, ht⟩
  · exact ⟨[], collV_has_type hO hTW hk⟩
  · exact ⟨vars, ht⟩

omit [Inox.Bridge.FunTyping] [ByResults] in
/-- The variable of the query that witnesses a parameter is among those of the quantifier. -/
theorem mem_keysOf {cg : Wits} {ω : List (Id × Id)} {x y : Id} {U : Ty} {k : LK} :
    ∀ {ps : List Param}, .Param x U ∈ ps → witVar cg ω x U = some (y, k) →
      (y, witKeyTy (baseTy U)) ∈ keysOf cg ω ps
  | .Param x' U' :: ps, hx, hy => by
    simp only [keysOf, List.mem_append]
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx
      exact .inl (by simp [hy])
    · exact .inr (mem_keysOf hx hy)

omit [Inox.Bridge.FunTyping] [ByResults] in
/-- An implication holds where its condition and its conclusion do. -/
theorem implies_holds {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {a b : Expr}
    (h1 : feval_boolA A G O P m env a = .Ok true) (h2 : fevalA A G O P m env b = .Ok (.BoolV true)) :
    fevalA A G O P m env (.Implies a b) = .Ok (.BoolV true) := by
  have h2' : feval_boolA A G O P m env b = .Ok true := by unfold feval_boolA; rw [h2]
  simp only [fevalA, h1, h2']
  rfl

omit [Inox.Bridge.FunTyping] [ByResults] in
theorem instPs_keys {R : InputRead} {L : Link} {ps : List Param} {b : Expr} (_ : .Forall ps b ∈ Link.exs R) :
    ∀ k ∈ keysOf (L.wits R) L.ω ps, k ∈ witKeysP R.program (L.wits R) L.ω (.Forall ps b) := by
  intro k hk
  rw [witKeysP_forall]
  simp only [witKeys]
  exact List.mem_append_left _ hk

omit [Inox.Bridge.FunTyping] [ByResults] in
/-- **The values of the parameters of `Link.instPs`**: whether the quantifier holds or not, each has one of its
type, that of the variable of the query that witnesses it, if there is one. -/
theorem instPs_vals {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {W : Id × Value → Prop}
    {ps : List Param} {b : Expr} (he : .Forall ps b ∈ Link.exs R) (hps : L.instPs R ps = true)
    (hInst : ∀ y T, (y, T) ∈ L.wkeys R → L.instKey R y T = true →
      ∃ v, O.has_type R.program (.Env [] []) v T = true ∧ W (y, v)) :
    ∀ x U, .Param x U ∈ ps → closedIn 100 [] U = true ∧ ∃ v, O.has_type R.program (.Env [] []) v U = true ∧
      ∀ y k, witVar (L.wits R) L.ω x U = some (y, k) → W (y, v) := by
  intro x U hx
  have hp := List.all_eq_true.mp hps _ hx
  simp only at hp
  split at hp
  · next y k hy =>
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hU, hk⟩ := hp
    have hU := Inox.Lowered.tyEq_eq _ _ _ hU
    have hkm : (y, U) ∈ L.wkeys R := List.mem_flatMap.mpr ⟨_, he, instPs_keys he _ (by
      rw [← hU]
      exact mem_keysOf hx hy)⟩
    obtain ⟨v, hv, hW⟩ := hInst y U hkm hk
    refine ⟨by simp only [Link.instKey, Bool.and_eq_true] at hk; exact hk.1.1, v, hv, fun y' k' hy' => ?_⟩
    rw [hy] at hy'
    cases hy'
    exact hW
  · next hy =>
    simp only [Bool.and_eq_true] at hp
    obtain ⟨v, hv⟩ := Inox.Steps.InhabProg.inhabTyP_det (P := R.program) hO rfl rfl 100 U hp.2 (.Env [] [])
    exact ⟨hp.1, v, hO.det hv, fun y' k' hy' => by rw [hy] at hy'; cases hy'⟩

omit [ByResults] in
/-- **`instHeld` is sound**: where the quantifier `e` holds, so does the expression `e'` of the query, the
instance of its body at the variables of the query that witness its parameters. -/
theorem instHeld_sound {O : Oracle} (hO : O.Sound) {Gs G : Graph} {P : Program} {R : InputRead}
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} {C : Codes} {Cd : Vals} {CT : DCodes}
    {bs : List Binding} {env' : Env}
    (hCg : WitsOk O R.program (L.wits R) (L.sig R).kinds Cd)
    (hDK : ∀ s tps E v, (L.sig R).dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type R.program E v (.ADTType s tps) = true →
      Has (L.sig R).kinds Cd (.data ((L.sig R).instOf s (erase_all tps))) v ∧ contains_function v = false)
    (hTk : TypGuardsOk G O P R.program (L.sig R) C Cd CT 0 env' (typGuards R r L))
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd 0 (L.ctx R) (.Env [] bs) env' CT)
    (hInst : ∀ y T, (y, T) ∈ L.wkeys R → L.instKey R y T = true →
      ∃ v, O.has_type R.program (.Env [] []) v T = true ∧ WitL (L.sig R).cmap C env' (y, v) (L.wits R) L.ω CT
        (witInst (L.sig R) (L.wits R).dk))
    (hK : ∀ e ∈ Link.exs R, KeysIn CT (L.wits R) (witKeysP R.program (L.wits R) L.ω e))
    (hNx : NoStuckAt (nsQ R) Gs O R.program (.Env [] bs))
    (hLow : ∀ (Γ : Id → Option (Expr × LK)) vars e e' fuel, 0 ≤ fuel →
      EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd 0 Γ (.Env [] vars) env' CT →
      lowersCheck (L.sig R) 1000 Γ e e' .prim = true → ftruth Gs O R.program fuel (.Env [] vars) e = .Ok true →
      ∃ B' : Int, ∀ m, B' ≤ m → feval G O P m env' e' = .Ok (.BoolV true))
    (hLS : ∀ e', (∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' (lamSub L e') = .Ok (.BoolV true)) →
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' e' = .Ok (.BoolV true))
    {e e' : Expr} (h : instHeld R r L e e' = true)
    {f : Int} (hq : ftruth Gs O R.program f (.Env [] bs) e = .Ok true) :
    ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' e' = .Ok (.BoolV true) := by
  unfold instHeld at h
  split at h
  · next ps b =>
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨e0, he0, hee⟩, hns⟩, hps⟩, hlow⟩ := h
    obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
    have hks := instPs_keys (L := L) he0
    obtain ⟨vars, ⟨m, hm0, hm⟩, hΓs⟩ := instQ_sound hO hTW hCg hDK hTk hE (ps := ps) (b := b)
      (instPs_vals (W := fun p => WitL (L.sig R).cmap C env' p (L.wits R) L.ω CT
        (witInst (L.sig R) (L.wits R).dk)) hO he0 hps hInst)
      ((hK _ he0).mono hks) hNx
      ((Bool.or_eq_true_iff.mp hns).imp (fun h => by simp only [InputRead.program, h, ite_true]; rfl) id)
      hq
    obtain ⟨Γ', hΓ, hlow⟩ := hlow
    obtain ⟨hE', hτ⟩ := hΓs Γ' hΓ
    have hLowB := fun b' hb => hLS b' (hLow _ vars b (lamSub L b') m hm0 hE' hb hm)
    rcases Bool.or_eq_true_iff.mp hlow with hlow | hlow
    · exact hLowB _ hlow
    split at hlow
    · next b' =>
      obtain ⟨N, hN⟩ := hLowB _ hlow
      exact ⟨N, fun m hm => implies_holds (by unfold feval_boolA; rw [fevalA]) (hN m hm)⟩
    · next b' _ =>
      simp only [Bool.and_eq_true] at hlow
      obtain ⟨N1, hN1⟩ := hτ _ hlow.1
      obtain ⟨N2, hN2⟩ := hLowB _ hlow.2
      exact ⟨max N1 N2, fun m hm => implies_holds (by unfold feval_boolA; rw [hN1 m (le_trans (le_max_left _ _) hm)])
        (hN2 m (le_trans (le_max_right _ _) hm))⟩
    · cases hlow
  · cases h

end Inox.Joined
