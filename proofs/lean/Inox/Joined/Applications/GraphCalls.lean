/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Dispatchers
public import Inox.Joined.Applications.Unfolded
public import Inox.Joined.Applications.Refined
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

/-! The calls of the functions of the input that the graph of the link answers by the graph of the
applications of the closures that call them (`giInfo`, `giCheck`, `giGraph`): the closure of the
lambda of the parameters of such a function that calls it is a function value of the type of the
function, whose applications are the calls of the function, so the graph answers the calls as it
answers the applications of the codes of function values, by the classes of the function values
(`appFun`). -/

@[expose] public section

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]
open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)
variable {cd : Ty → Value → Int}

/-- What `giCheck` checks of a function of the input. -/
theorem giCheck_spec {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L] {f : Id}
    {ps : List Id} {Ts : List Ty} {U : Ty} (hi : giInfo R f = some (ps, Ts, U))
    (hc : giCheck R r L f = true) :
    L.plainFn f = true ∧ LamWf R [] (giLam f ps Ts) (.FunctionType Ts U) ∧
    (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
    (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨ fnArg (L.cg R) T = true) ∧
    (ByResults.on → perTys R.program (erase_all Ts) = true) ∧
    (∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s = true) ∧
    L.compGs R U = [] := by
  unfold giCheck at hc
  rw [hi] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, List.any_eq_true] at hc
  obtain ⟨hpf, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcl, hsb⟩, htc⟩, hp⟩, hq⟩, hS⟩, hTs⟩, hper⟩, ⟨s, -, hU⟩⟩, hcg⟩⟩ := hc
  refine ⟨hpf, ⟨hcl, _, lamGtU_ok R _, ?_, fun on => ?_, hp, hq⟩, List.all_eq_true.mpr hS,
    fun T hT => by rcases hTs T hT with (h | h) | h <;> simp [h],
    fun on => ?_, ⟨s, hU⟩, hcg⟩
  · split at htc
    · next T hT => simp only [List.map_nil]; rw [hT, (ebeq_iff_r (erase_erase _)).mp htc]
    · cases htc
  · have hqt := PerLink.qtOn (O := O) (R := R) (L := L) on
    rcases hsb with h | h
    · rw [hqt] at h; cases h
    · simp only [List.map_nil]
      exact (sameB_defs _ _).trans h
  · have hqt := PerLink.qtOn (O := O) (R := R) (L := L) on
    rcases hper with h | h
    · rw [hqt] at h; cases h
    · exact h

/-- The closure that calls the function is the value of its lambda. -/
theorem giClo_eval {O : Oracle} {P : Program} {n : Int} (f : Id) (ps : List Id) (Ts : List Ty) :
    eval O P true n (.Env [] []) (giLam f ps Ts) = .Ok (giClo f ps Ts) := by
  simp only [giLam, eval, giClo, capture, trim_vars, sort_bindings]

/-- A call of a function of no type parameters doesn't depend on the types it is called at. -/
theorem call_noTps {O : Oracle} {g : Bool} {P : Program} {f : Id} {ps : List Id} {b : Expr}
    (h : FunIn f [] ps b P) (n : Int) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call O P g n f tps tenv vs = call O P g n f [] [] vs := by
  cases P with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f [] ps pts r b) := h
  rw [call, call]
  simp only [h, bind_types]

/-- An application of the closure that calls the function is the call, with one more fuel. -/
theorem giClo_apply {O : Oracle} {P : Program} {f : Id} {ps : List Id} {Ts : List Ty}
    {b : Expr} (h : FunIn f [] ps b P) (hnd : ps.Nodup) (hlen : ps.length = Ts.length)
    {xs : List Value} (hxs : xs.length = ps.length) {n : Int} (hn : 0 ≤ n)
    (tps : List Ty) (tenv : List TypeBinding) :
    apply O P true (n + 1) (giClo f ps Ts) xs = call O P true n f tps tenv xs := by
  have hids : param_ids (ps.zipWith .Param Ts) = ps := by
    clear h hnd hxs
    induction ps generalizing Ts with
    | nil => simp [param_ids]
    | cons p ps ih =>
      cases Ts with
      | nil => simp at hlen
      | cons T Ts =>
        simp only [List.zipWith_cons_cons, param_ids, List.cons.injEq, true_and]
        exact ih (by simpa using hlen)
  obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := xs) hxs.symm
  rw [giClo, apply]
  simp only [show ¬ n + 1 ≤ 0 by omega, dite_false, hids, hbs, append_env_nil, Int.add_sub_cancel]
  rw [call_noTps h, eval]
  simp only [eval_vars_sem (Inox.Lowered.bind_lookups hnd hbs), env_types]

/-- The facts of the closure that calls a function of `giCheck`: a function value of the type of
the function, of one class with itself where the classes go by results. -/
theorem giClo_plain {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    {f : Id} {ps : List Id} {Ts : List Ty} {U : Ty}
    (hw : LamWf R [] (giLam f ps Ts) (.FunctionType Ts U)) :
    FunPlain O R (.FunctionType Ts U) (giClo f ps Ts) ∧
      (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (giClo f ps Ts) (giClo f ps Ts)) :=
  (lamWf_val (vs1 := []) (vs2 := []) hO hTW hR hw (fun p hp => by simp at hp)
    (fun x T hx => by simp [ibVarTy] at hx) (.inl rfl) (giClo_eval (n := 0) f ps Ts)).1

/-- The code of the closure that calls a function of `giInfo`, which the graph applies in its place. -/
noncomputable def giCode (cd : Ty → Value → Int) (f : Id) (ps : List Id) (Ts : List Ty) (U : Ty) : Int :=
  cd (.FunctionType Ts U) (giClo f ps Ts)

/-- The graph that answers the calls of a function of `giInfo`. -/
noncomputable def giFn (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (f : Id) (ps : List Id) (Ts : List Ty) (U : Ty) : List Value → Result Value := fun vs =>
  appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R)
    (L.argTyped R) (L.argsW cd O R C Ts) Ts U (.IntV (giCode cd f ps Ts U) :: vs)

/-- **The calls of a function of `giCheck` have values of the kind of its result, whose lowerings
the graph answers the lowerings of the arguments with**: the calls are the applications of the
closure that calls the function, which the graph answers by the classes of function values, as it
answers the applications of the codes of function values (`app_link_has`). -/
theorem gi_link_has {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps}
    {L : Link} [PerLink O R L]
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds)
    {f : Id} {ps : List Id} {Ts : List Ty} {U : Ty} (hi : giInfo R f = some (ps, Ts, U))
    (hc : giCheck R r L f = true) {xs : List Value}
    (hxs : Has (L.sig R).kinds (CodeTy O R L)
      (.tuple (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)))) (.TupleV xs))
    {fuel : Int} {tps : List Ty} {tenv : List TypeBinding} {v : Value}
    (hv : call O R.program true fuel f tps tenv xs = .Ok v) :
    Has (L.sig R).kinds (CodeTy O R L) (resKindF L.τ (L.ds R) L.fg (L.cg R) (L.resData R) U) v ∧
      ∀ xs', VKs (L.sig R).cmap (codesT O R.program cd)
        (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R))) xs xs' (linkCT O cd R L) →
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd)
          (resKindF L.τ (L.ds R) L.fg (L.cg R) (L.resData R) U) v v' (linkCT O cd R L) ∧
          giFn cd O R L (codesT O R.program cd) f ps Ts U xs' = .Ok v' := by
  obtain ⟨-, hwf, hS, hTs, hper, ⟨s, hU⟩, hcg⟩ := giCheck_spec (O := O) hi hc
  obtain ⟨b, hfl, hnd, hlen⟩ := giInfo_spec hi
  have hfin : FunIn f [] ps b R.program := ⟨Ts, U, hfl⟩
  have hcl := cloSorts_spec hψ (cloSorts_ok L R)
  have hC : ClassCodes O R.program cd := hCC.1
  obtain ⟨hw, hwS⟩ := giClo_plain hO hTW (PerLink.res (O := O) (R := R) (L := L)) hwf
  have hjw : TypedCodeAt O R.program cd (linkCT O cd R L).df (.FunctionType Ts U) (giClo f ps Ts)
      (giCode cd f ps Ts U) := ⟨.inl ⟨_, rfl, rfl⟩, hw.2, hwS⟩
  have hxa := args_of_has_fn hS hcl hgt hTs hper hxs
  have hpos := (call_inv_sem hfin hv).1
  have hxl : xs.length = ps.length := by rw [hlen]; exact hxa.1.length_eq
  have hv : apply O R.program true (fuel + 1) (giClo f ps Ts) xs = .Ok v := by
    rw [giClo_apply (O := O) hfin hnd hlen hxl (by omega) tps tenv]; exact hv
  have hnf : fnRes L.fg U = none := fnRes_resOk hU
  rw [resKindF_none hnf]
  have h0 := (funPlain_res hO hw (args_of_argT hxa.2)).answer hTW (fuel + 1) v hv |>.1
  have hr : OfTy R.ctors R.sorts U v := by rw [← baseTy_of_resOk hU]; exact h0
  obtain ⟨hk1, hk2⟩ := resOk_vk (K := (L.sig R).cmap) (D := dataOf r) hdm
    (codesT_code _) (resTyped_link hO hTW hψ) codesT_plain (lowRes_link hO hTW hK)
    (dataHas_link hK hdm) hDE hK hU hr
    ⟨⟨((funPlain_res hO hw (args_of_argT hxa.2)).answer hTW (fuel + 1) v hv).2,
      apply_per_self hO hwS hxa.2 hv⟩, .inr fun g hg => by simp [hcg] at hg⟩
  exact ⟨hk1, fun xs' hvr => ⟨_, hk2, appFun_app_classN hO hTW hCC hjw
    (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hO hK hC hS rfl hxa.1 hxs0
      (fun T0 hT0 => argCase hgt (hTs T0 hT0)) (args_vals hxa.2) hvr hvr0)
    hvr hxa.2 (args_self hxa.2)
    ⟨hxs, _, rfl, hvr⟩ hv hr
    fun _ hc => resOk_csame (K := (L.sig R).cmap) (D := dataOf r) (M := L.μ) hCC hdm
      (fun _ h => ⟨InputRead.fo_fo h, FoKeysB.keys (InputRead.fo_keys h)⟩)
      (fun hk _ hc => fnK_csame (worlds_world hO hTW).fits hCC hK (cgFn_vk (O := O)) (lowK_spec hk)
        (lowK_noFin hk).1 (lowK_noFin hk).2 hc) hU hr hc⟩⟩

/-- Without a graph, a value of a call in the evaluator of the proofs is its value in guarded
evaluation. -/
theorem fcall_sound_guarded {O : Oracle} {P : Program} (hO : O.Sound) (hT : O.Answered) {n : Int}
    {f : Id} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (h : fcall noGraph O P n f tps tenv vs = .Ok v) : call O P true n f tps tenv vs = .Ok v := by
  have := Inox.FMono.fcall_sound_with (qa := O.answer) (g := true)
    (fun _ => Inox.Truth.guardOk_consistent hO hT hT.consistentC) h
  rwa [call_with_answer'] at this

/-- Without a graph, a call that the evaluator of the proofs gets stuck on has no value in guarded
evaluation, whatever the fuel. -/
theorem fcall_stuck_no_call {O : Oracle} {P : Program} (hO : O.Sound) (hT : O.Answered) {n : Int}
    {f : Id} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value}
    (h : fcall noGraph O P n f tps tenv vs = .Stuck) (m : Int) (r : Value) :
    call O P true m f tps tenv vs ≠ .Ok r := by
  intro hm
  have hs : call_with O O.answer P true n f tps tenv vs = .Stuck := by
    rw [Inox.FMono.feq_call (fun _ env e => Inox.FMono.feval_eq_asmC O P (n - 1) env e)] at h
    exact (Inox.AnswerMono.le_call_of (Int.le_refl n) (fun _ e env =>
      Inox.AnswerMono.eval_mono hO (Inox.Truth.ansLe_asmC hO hT hT.consistentC) (Int.le_refl _) e env)
        f tps tenv vs).stuck h
  rw [← call_with_answer'] at hm
  have h1 := (Inox.BridgeWith.call_mono_all (O := O) (P := P) (qa := O.answer) hO
    (Int.le_max_left m n) f tps tenv vs).ok hm
  have h2 := (Inox.BridgeWith.call_mono_all (O := O) (P := P) (qa := O.answer) hO
    (Int.le_max_right m n) f tps tenv vs).stuck hs
  rw [h1] at h2
  cases h2

/-- **The graph answers the calls of a function of `giCheck` only where they have values, and gets
stuck where they have none**: a value of the graph is the lowering of that of an application of a
function value of one class with the closure that calls the function, at arguments of one class
with those of the call, so the application of the closure, which is the call, has one too
(`app_link_ex`). -/
theorem gi_link_ex {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps}
    {L : Link} [PerLink O R L]
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    {f : Id} {ps : List Id} {Ts : List Ty} {U : Ty} (hi : giInfo R f = some (ps, Ts, U))
    (hc : giCheck R r L f = true) {xs xs' : List Value}
    (hxs : Has (L.sig R).kinds (CodeTy O R L)
      (.tuple (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)))) (.TupleV xs))
    (hvr : VKs (L.sig R).cmap (codesT O R.program cd)
      (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R))) xs xs' (linkCT O cd R L))
    (tps : List Ty) (tenv : List TypeBinding) :
    (∀ q, giFn cd O R L (codesT O R.program cd) f ps Ts U xs' = .Ok q →
      ∃ n v, call O R.program true n f tps tenv xs = .Ok v) ∧
    ((∀ n v, call O R.program true n f tps tenv xs ≠ .Ok v) →
      giFn cd O R L (codesT O R.program cd) f ps Ts U xs' = .Stuck) := by
  suffices h : ∀ q, giFn cd O R L (codesT O R.program cd) f ps Ts U xs' = .Ok q →
      ∃ n v, call O R.program true n f tps tenv xs = .Ok v from
    ⟨h, fun hn => appFun_stuck fun q hq => (h q hq).elim fun n h => h.elim (hn n)⟩
  intro q hq
  obtain ⟨-, hwf, hS, hTs, hper, -, -⟩ := giCheck_spec (O := O) hi hc
  obtain ⟨b, hfl, hnd, hlen⟩ := giInfo_spec hi
  have hfin : FunIn f [] ps b R.program := ⟨Ts, U, hfl⟩
  have hcl := cloSorts_spec hψ (cloSorts_ok L R)
  have hC : ClassCodes O R.program cd := hCC.1
  obtain ⟨hw, hwS⟩ := giClo_plain hO hTW (PerLink.res (O := O) (R := R) (L := L)) hwf
  have hjw : TypedCodeAt O R.program cd (linkCT O cd R L).df (.FunctionType Ts U) (giClo f ps Ts)
      (giCode cd f ps Ts U) := ⟨.inl ⟨_, rfl, rfl⟩, hw.2, hwS⟩
  obtain ⟨w0, r0, xs0, hb0, hvr0, hxs0, ⟨n0, ha0⟩, -⟩ := appFun_okA hq
  have hxa := args_of_has_fn hS hcl hgt hTs hper hxs
  have hargs := csames_of_vks (ds := L.ds R) hO hK hC hS rfl hxa.1 hxs0
    (fun T0 hT0 => argCase hgt (hTs T0 hT0)) (args_vals hxa.2) hvr hvr0
  have hf := hb0.typed.csame hC hjw.typed
  simp only [erase] at hf
  obtain ⟨m, v, hb, -⟩ := csame_apply hO hTW hf hargs ha0
  have hm : 0 < m := by
    by_contra hm
    have hm0 : m ≤ 0 := by omega
    simp only [giClo, apply, hm0, dite_true, reduceCtorEq] at hb
  have hxl : xs.length = ps.length := by rw [hlen]; exact hxa.1.length_eq
  rw [show m = (m - 1) + 1 by omega, giClo_apply (O := O) hfin hnd hlen hxl (by omega) tps tenv] at hb
  exact ⟨_, _, hb⟩

/-- The graph of a free function of `gf` of a function of `giInfo`, as `gfCheck` checks. -/
theorem gi_graph_check {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    {D : List Data} {f g : Id} (hnd : (L.gf.map Prod.snd).Nodup) (hm : (f, g) ∈ L.gf)
    (hi0 : gfInfo R f = none) (hc : gfCheck R r L (f, g) = true) :
    ∃ ps Ts U, giInfo R f = some (ps, Ts, U) ∧
      appGraph cd O R L C D g = some (giFn cd O R L C f ps Ts U) := by
  obtain ⟨hgi, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ := gfCheck_spec hc
  rcases hgi with ⟨_, _, _, h, -⟩ | ⟨-, ps, Ts, U, hi, -, -, hnf, huk⟩
  · rw [hi0] at h; cases h
  · exact ⟨ps, Ts, U, hi, gi_graph hnd hm hi0 hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0 hnf huk⟩

/-- A free function of `gf` of a function of `giInfo` is of the type of its signature, and is the
same SMT value at arguments with the same SMT values. -/
theorem gi_ty {O : Oracle} {R : InputRead} {r : TermSteps} (hD : DataOk (dataOf r))
    (hF : FoData (dataOf r)) {L : Link} {C : Codes}
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    {s : Sig} (hs : s ∈ freeSigs r) {f : Id} (hnd : (L.gf.map Prod.snd).Nodup)
    (hm : (f, s.name) ∈ L.gf) (hi0 : gfInfo R f = none) (hc : gfCheck R r L (f, s.name) = true) :
    GraphTy (appGraph cd O R L C (dataOf r)) (dataOf r) s := by
  obtain ⟨ps, Ts, U, hi, hG⟩ := gi_graph_check (cd := cd) (O := O) (C := C) (D := dataOf r) hnd hm hi0 hc
  obtain ⟨hgi, -⟩ := gfCheck_spec hc
  rcases hgi with ⟨_, _, _, h, -⟩ | ⟨-, ps', Ts', U', hi', hSD, hsig, -, -⟩
  · rw [hi0] at h; cases h
  rw [hi] at hi'
  simp only [Option.some.injEq, Prod.mk.injEq] at hi'
  obtain ⟨rfl, rfl, rfl⟩ := hi'
  obtain ⟨-, -, hq, hU⟩ := hsig s hs rfl
  refine ⟨_, hG, fun vs v hvs hv => ⟨appFun_ty hM hF (dataHasV_link hM hF hrm) (lowHasV_link hF hrf)
    hU _ v hv, fun vs' v' hvs' he hv' => ?_⟩⟩
  have hca := trVs_canonAs hD hSD Ts vs vs' _ hq (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') he
  have : giFn cd O R L C f ps Ts U vs = giFn cd O R L C f ps Ts U vs' :=
    appFun_congr_canonA argsRel_argsW rfl hca
  rw [this, hv'] at hv
  cases hv
  rfl

/-- The functions of `gf` of functions of `giInfo` are those of `giCheck`. -/
theorem giCheck_of_ok {R : InputRead} {r : TermSteps} {L : Link} (h : giOk R r L = true) {f g : Id}
    (hm : (f, g) ∈ L.gf) (hi0 : gfInfo R f = none) : giCheck R r L f = true := by
  have := List.all_eq_true.mp h _ hm
  simpa [hi0] using this

/-- **The graph of the link answers the calls of the functions of the input that `gf` lowers the
calls of**, in the semantics, with the lowerings of their values, which are of the kinds of their
results. -/
theorem gfSem_link {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd)
    (hit : R.InterpsTyped O) {r : TermSteps} {L : Link} [PerLink O R L]
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds)
    (hgf : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true)
    (hgi : giOk R r L = true) :
    ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs vs' v,
      Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
      VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
      call O R.program true fuel f tps tenv vs = .Ok v →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
          ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧ gg vs' = .Ok v' := by
  intro f g ks k h fuel tps tenv vs vs' v hHas hvks hv
  rcases hi : gfInfo R f with _ | ⟨u, Ts, U⟩
  · obtain ⟨hl, ps, Ts, U, hgi', rfl, rfl⟩ := gfuns_gi hi h
    have hm := Inox.Lowered.mem_of_lookup hl
    obtain ⟨ps', Ts', U', hgi'', hG⟩ := gi_graph_check (cd := cd) (O := O)
      (C := codesT O R.program cd) (D := dataOf r) hgf.1 hm hi (hgf.2 _ hm)
    rw [hgi'] at hgi''
    simp only [Option.some.injEq, Prod.mk.injEq] at hgi''
    obtain ⟨rfl, rfl, rfl⟩ := hgi''
    obtain ⟨hk, hvk⟩ := gi_link_has hO hTW hCC hdm hψ hgt hK hDE hgi' (giCheck_of_ok hgi hm hi)
      hHas hv
    obtain ⟨v', hVK, hq⟩ := hvk vs' hvks
    exact ⟨hk, v', hVK, _, hG, hq⟩
  · obtain ⟨hl, rfl, rfl⟩ := gfuns_gf hi h
    have hv' : vs' = vs := vks_primLike_eq (List.all_eq_true.mpr fun k hk => by
      obtain ⟨T, -, rfl⟩ := List.mem_map.mp hk; exact primK_primLike T) hvks
    subst hv'
    obtain ⟨⟨ps, pts, rt, hfl, hnd, -⟩, -, hTs, hU⟩ := gfInfo_spec hi
    have hpr := has_primKs hTs hHas
    obtain ⟨-, bs, hbs, hb⟩ := call_inv_sem
      (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
        ⟨pts, rt, hfl⟩) hv
    rw [eval_unint_sem hO (eval_vars_sem (Inox.Lowered.bind_lookups hnd hbs))] at hb
    have hsv := gf_unint_ofTy_sem hO hTW hit hi hpr hb
    have hm := Inox.Lowered.mem_of_lookup hl
    obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ := gfCheck_spec (hgf.2 _ hm)
    have hk := has_primK (K := (L.sig R).kinds) (Cd := CodeTy O R L) hU hsv
    exact ⟨hk, v, vk_primLike (primK_primLike _) hk, _,
      gf_graph hgf.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0, gfFn_eq_sem hO hb hsv⟩

/-- `gfSem_link` in the evaluator of the proofs. -/
theorem gfCalls_link {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd)
    (hit : R.InterpsTyped O) {r : TermSteps} {L : Link} [PerLink O R L]
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds)
    (hgf : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true)
    (hgi : giOk R r L = true) :
    GfCalls noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
      (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) :=
  fun f g ks k h fuel tps tenv vs vs' v hHas hvks hv =>
    gfSem_link hO hTW hCC hit hdm hψ hgt hK hDE hgf hgi f g ks k h fuel tps tenv vs vs' v hHas hvks
      (fcall_sound_guarded hO hTW.toAnswered hv)

/-- **The graph of the link gets stuck on the lowered arguments of the calls of the functions of
`gf` that get stuck.** -/
theorem gfStuck_link {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd)
    {r : TermSteps} {L : Link} [PerLink O R L]
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hgf : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true)
    (hgi : giOk R r L = true) :
    GfStuck noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
      (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
  intro f g ks k h fuel tps tenv vs vs' hHas hvks hs
  rcases hi : gfInfo R f with _ | ⟨u, Ts, U⟩
  · obtain ⟨hl, ps, Ts, U, hgi', rfl, rfl⟩ := gfuns_gi hi h
    have hm := Inox.Lowered.mem_of_lookup hl
    obtain ⟨ps', Ts', U', hgi'', hG⟩ := gi_graph_check (cd := cd) (O := O)
      (C := codesT O R.program cd) (D := dataOf r) hgf.1 hm hi (hgf.2 _ hm)
    rw [hgi'] at hgi''
    simp only [Option.some.injEq, Prod.mk.injEq] at hgi''
    obtain ⟨rfl, rfl, rfl⟩ := hgi''
    exact ⟨_, hG, (gi_link_ex hO hTW hCC hψ hgt hK hgi' (giCheck_of_ok hgi hm hi) hHas hvks tps
      tenv).2 fun n v => fcall_stuck_no_call hO hTW.toAnswered hs n v⟩
  · obtain ⟨hl, rfl, rfl⟩ := gfuns_gf hi h
    have hv' : vs' = vs := vks_primLike_eq (List.all_eq_true.mpr fun k hk => by
      obtain ⟨T, -, rfl⟩ := List.mem_map.mp hk; exact primK_primLike T) hvks
    subst hv'
    have hm := Inox.Lowered.mem_of_lookup hl
    obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ := gfCheck_spec (hgf.2 _ hm)
    exact ⟨_, gf_graph hgf.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
      gfFn_stuck hO hTW hi (has_primKs (gfInfo_spec hi).2.2.1 hHas) hs⟩

/-- **The graph of the link answers the calls of the functions of `gf` only where they have
values.** -/
theorem gfsTruth_link' {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd)
    {r : TermSteps} {L : Link} [PerLink O R L]
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hgf : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true)
    (hgi : giOk R r L = true) :
    GfsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L (codesT O R.program cd)
      (CodeTy O R L) (linkCT O cd R L) := by
  refine gfsTruth_link hO hgf fun f g ks k h hi => ?_
  obtain ⟨hl, ps, Ts, U, hgi', rfl, rfl⟩ := gfuns_gi hi h
  have hm := Inox.Lowered.mem_of_lookup hl
  obtain ⟨ps', Ts', U', hgi'', hG⟩ := gi_graph_check (cd := cd) (O := O)
    (C := codesT O R.program cd) (D := dataOf r) hgf.1 hm hi (hgf.2 _ hm)
  rw [hgi'] at hgi''
  simp only [Option.some.injEq, Prod.mk.injEq] at hgi''
  obtain ⟨rfl, rfl, rfl⟩ := hgi''
  exact ⟨_, hG, fun tps tenv vs vs' q hHas hvks hq =>
    (gi_link_ex hO hTW hCC hψ hgt hK hgi' (giCheck_of_ok hgi hm hi) hHas hvks tps tenv).1 q hq⟩

section
variable (R : InputRead) (L : Link) (u : List (Id × List Id × Id × Expr)) (fr : List Id)

mutual
theorem argN_withUr : ∀ T : Ty, ({ L with ur := u, rf := fr } : Link).argN R T = L.argN R T
  | .RefinementType _ T _ => by simp only [Link.argN, argN_withUr T]
  | .TupleType Ts => by simp only [Link.argN, argNs_withUr Ts]
  | .SetType E => by simp only [Link.argN, argN_withUr E]; rfl
  | .MapType A B => by simp only [Link.argN, argN_withUr B]; rfl
  | .FunctionType _ _ | .ADTType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp only [Link.argN]; rfl

theorem argNs_withUr : ∀ Ts : List Ty, ({ L with ur := u, rf := fr } : Link).argNs R Ts = L.argNs R Ts
  | [] => by simp only [Link.argNs]
  | T :: Ts => by simp only [Link.argNs, argN_withUr T, argNs_withUr Ts]
end

theorem argC_withUr : ({ L with ur := u, rf := fr } : Link).argC R = L.argC R := by
  funext T; simp only [Link.argC, argN_withUr]

end

/-- `giOk` doesn't look at the bindings of the variables of the input. -/
theorem giOk_inBs (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    giOk R r (L.withInBs bs) = giOk R r L := by
  unfold giOk giCheck
  simp only [argC_inBs]
  rfl

/-- `giOk` doesn't look at the refinements of the results of calls that the link assumes. -/
theorem giOk_withUr (R : InputRead) (r : TermSteps) (L : Link) (u : List (Id × List Id × Id × Expr))
    (f : List Id) : giOk R r ({ L with ur := u, rf := f } : Link) = giOk R r L := by
  unfold giOk giCheck
  simp only [argC_withUr]
  rfl

/-- `giOk` of the links that the check accepts. -/
theorem giOk_accepted {R : InputRead} {r : TermSteps} {L : Link} (bs : List Binding)
    (h : giOk R r L = true) :
    giOk R r (Link.withInBs { L with ur := [] } bs) = true ∧
      giOk R r ((L.withRefs R r).withInBs bs) = true := by
  refine ⟨?_, ?_⟩
  · rw [giOk_inBs, show ({ L with ur := [] } : Link) = { L with ur := [], rf := L.rf } from rfl,
      giOk_withUr]
    exact h
  · rw [giOk_inBs, Link.withRefs, giOk_withUr, giOk_withUr]
    exact h

end Inox.Joined
