/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Reflect
public import Inox.Joined.ArgKinds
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

@[expose] public section


/-!
# Where the applications of a lambda fail

An application of a closure that applies the code of a lambda has no value exactly where the
lowered body of the lambda has none (`LamCode.FailsOn`), for a body whose lowering has a value only
where it has one (`reflB`), at arguments that values of the input are lowered to.

Neither premise can go. The lambda `y => let x = 1 / 0 in y` has the lowered body `y`, which always
has a value, and its applications have none. And an application to an integer that is the code of
no function value has no value, as the graph of the link answers none, where the body may ignore
that argument. `lamArgsB` gives the second premise from the types of the arguments, where these have
no function values (`Inox/Joined/ArgKinds.lean`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge Inox.FMono Inox.Extend Inox.Rules
open Smtm Eo SmtEval

set_option linter.unusedSectionVars false

section
variable [FunTyping]

theorem vks_length {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {vs vs' : List Value}, VKs K C ks vs vs' CT → vs.length = vs'.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    simp [vks_length h.2]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

variable {cd : Ty → Value → Int}

/-- **An application of the code of a lambda has a value exactly where its lowered body does**, at
arguments `ws` that values `xs` of the input are lowered to. The function value `w` of the code has
a value only where the lambda of the body `b` has one, and has one where that of `b'` does: bodies
that the steps of the simplification of its own give. -/
theorem answer_iff [ByResults] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {R : InputRead} {L : Link}
    (hD : Decides O R.program) {D : List Data} {G : Graph} [G.Unfolds] {P : Program}
    (hsim : LinkSim noGraph G O P R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L))
    (hAB : ∀ h ks k, (L.sig R).apps h = some (ks, k) → AppsBoth G O R.program (L.sig R).cmap
      (L.sig R).kinds (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) h ks k)
    {F' : Id → Option (List Id × Expr)} (hF' : Defines G P F') {q : LamCode} {h : Id}
    {ps : List Param} {b b' : Expr} {Γ : Id → Option (Expr × LK)} {xs0 : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    {cs : List (Id × List Id)} (hl : LamLow R L cs D q h ps b Γ xs0 Ts U ks k)
    {e' : Expr} (he' : e' ∈ lamBodies cs xs0 (Inox.Bridge.bodyOf q.eq))
    (hr : reflB R (L.sig R) F' 1000
      (lamBodyCtx Γ (param_ids ps) (xs0.map Prod.fst) ks) b' e' = true)
    (hlen : ps.length = xs0.length)
    {vs : List Binding} {i : Int} {w : Value}
    {B : Value → Prop} (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) i = some B)
    (hB : B w) (hcd : CodeTy O R L h w)
    {x : Bool} {e0 : Expr} {A : List Value → Prop} (hA : A = BodyArgs (CtxH O R.program
      (bodyTys R L Γ (param_ids ps) (xs0.map Prod.fst) ks e0)) ps (.Env [] vs))
    (hb1 : AppsTo O R.program A x w (.ClosureV ps b (.Env [] vs)))
    (hb2 : AppsTo O R.program A false (.ClosureV ps b' (.Env [] vs)) w)
    {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT O cd R L)) (hcs : Inox.Subst.ConstsOk G cs vars)
    {xs ws : List Value} (hH : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs))
    (hV : VKs (L.sig R).cmap (codesT O R.program cd) ks xs ws (linkCT O cd R L))
    {bs : List Binding} (hbs : bind_all (xs0.map Prod.fst) ws = .Ok bs) :
    ∃ gg, G h = some gg ∧ ((∃ a, gg (.IntV i :: ws) = .Ok a) ↔
      HasVal G O P (.Env tys (append_env bs vars)) (Inox.Bridge.bodyOf q.eq)) := by
  have hrefl := appRefl_of_apps hO hD (fun _ _ => clo_of_code) hAB
  obtain ⟨gg, hgg, hback⟩ := hrefl h ks k hl.kinds _ hcd _ (fun _ _ _ _ => ⟨_, _, rfl, hj, hB⟩)
    xs ws hH hV
  have hxl : xs.length = xs0.length := by
    have := bind_all_length hbs
    rw [← (vks_length hV)] at this
    simpa using this
  obtain ⟨bs1, hbs1⟩ := bind_all_ok' (ids := param_ids ps) (vs := xs)
    (by rw [Inox.Encoded.param_ids_length, hlen, hxl])
  have hE' := envOk_lamBody hE hl.ctx hl.nodup hH hV hbs1 hbs
  have hA : A xs := hA ▸ fun bs' hbs' =>
    ctxH_bodyTys (envOk_lamBody hE hl.ctx hl.nodup hH hV hbs' hbs) e0
  refine ⟨gg, hgg, ⟨fun ⟨a, ha⟩ => ?_, fun hv => ?_⟩⟩
  · obtain ⟨n, v, hv⟩ := hback a ha
    obtain ⟨_, v, hv, -⟩ := hb1 hA hv
    rw [fapplyA_closure] at hv
    split at hv
    · cases hv
    rw [hbs1] at hv
    obtain ⟨e1, he1, k0, hlow, -⟩ := hl.low
    obtain ⟨-, r1, -, N, hN⟩ := hlow.elim (fun h => hsim.low h hE' rfl _ _ hv)
      (fun h => hsim.low h (envOk_sbvView hE') rfl _ _ hv)
    exact ⟨max N 1, r1, (lamBodies_eval hO he1 hcs hbs (by omega) tys).trans (hN _ (by omega))⟩
  · replace hv : HasVal G O P (.Env tys (append_env bs vars)) e' := by
      obtain ⟨n, v, hv⟩ := hv
      exact ⟨max n 1, v, (lamBodies_eval hO he' hcs hbs (by omega) tys).symm.trans
        ((feval_mono_all hO (le_max_left n 1) _ _).ok hv)⟩
    obtain ⟨n, v, hv⟩ := reflB_sound hO hRsp hTW hsim.ops hsim.vals.pred (fun _ _ _ _ h => ⟨(kinds_targs h).1, kinds_ctorIn
        h⟩) hF' hrefl 1000 hr hE' (tyOk_abs hO _ rfl) hv
    have hf : fapply noGraph O R.program (max n 0 + 1) (.ClosureV ps b' (.Env [] vs)) xs = .Ok v := by
      rw [fapplyA_closure, dite_eq_right (by omega), hbs1]
      exact (feval_mono_all hO (by omega) b' _).ok hv
    obtain ⟨_, v, hf, -⟩ := hb2 hA hf
    obtain ⟨-, r2, -, gg', hgg', hans⟩ := hsim.app h ks k hl.kinds _ hcd i B hj hB xs ws hH hV _ _ hf
    rw [hgg] at hgg'
    cases hgg'
    exact ⟨r2, hans⟩

end

section
variable {cd : Ty → Value → Int}

/-- **The applications of a closure that applies the code of a lambda fail exactly where its lowered
body does**, at arguments that values of the input are lowered to: all those of the types of the
parameters are such where `lamArgsB` holds, and otherwise those of which `Q` holds. -/
theorem failsOn_of_clo [ByResults] {Hs : List Ty → Ty → Id → Prop} [inst : FunTyping] (hinst : inst = mkTyping Hs)
    {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {R : InputRead} {L : Link}
    (hD : Decides O R.program) {D : List Data} {S : List Sig} {G : Graph} [G.Unfolds] {P : Program}
    (hsim : LinkSim noGraph G O P R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L))
    (hAB : ∀ h ks k, (L.sig R).apps h = some (ks, k) → AppsBoth G O R.program (L.sig R).cmap
      (L.sig R).kinds (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) h ks k)
    {F' : Id → Option (List Id × Expr)} (hF' : Defines G P F') {q : LamCode} {h : Id}
    {ps : List Param} {b0 b b' : Expr} {Γ : Id → Option (Expr × LK)} {c : Id} {xs0 : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    {csN : List (Id × List Id)} (hl : LamLow R L csN D q h ps b Γ xs0 Ts U ks k) {As : List Ty} {B'
        : Ty}
    {e' : Expr} (he' : e' ∈ lamBodies csN xs0 (Inox.Bridge.bodyOf q.eq))
    (hpar : (sigOf q.eq).params = (c, .FunctionType As B') :: xs0) (hAs : xs0.map Prod.snd = As)
    {Q : List Value → Prop}
    (hargs : ∀ ws, List.Forall₂ (HasV D) ws (xs0.map Prod.snd) → Q ws →
      ∃ us, Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV us) ∧
        VKs (L.sig R).cmap (codesT O R.program cd) ks us ws (linkCT O cd R L))
    (hr : reflB R (L.sig R) F' 1000
      (lamBodyCtx Γ (param_ids ps) (xs0.map Prod.fst) ks) b' e' = true)
    (hlen : ps.length = xs0.length)
    {vs : List Binding} {j : Int}
    {B : Value → Prop} (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) j = some B)
    (hB : B (.ClosureV ps b0 (.Env [] vs))) (hcd : CodeTy O R L h (.ClosureV ps b0 (.Env [] vs)))
    {x : Bool} {e0 : Expr} {A : List Value → Prop} (hA : A = BodyArgs (CtxH O R.program
      (bodyTys R L Γ (param_ids ps) (xs0.map Prod.fst) ks e0)) ps (.Env [] vs))
    (hb1 : AppsTo O R.program A x (.ClosureV ps b0 (.Env [] vs)) (.ClosureV ps b (.Env [] vs)))
    (hb2 : AppsTo O R.program A false (.ClosureV ps b' (.Env [] vs)) (.ClosureV ps b0 (.Env [] vs)))
    {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env [] vars) (linkCT O cd R L)) (hcs : Inox.Subst.ConstsOk G csN vars) {M :
          SmtModel}
    (hEt : q.EnvOk D M [] vars)
    (hval : ∃ f, HasV D f (.FunctionType As B') ∧ trV D f = __smtx_model_eval M q.code)
    {ps0 : List Param} (hcode : __smtx_model_eval M q.code = trV D (mkClo h ps0 j)) :
    LamCode.FailsOn Q G O P D S q M := by
  intro _
  refine ⟨vars, hEt, fun c0 C0 xs s hh => ?_⟩
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  obtain ⟨f, hf, hfc⟩ := hval
  refine ⟨f, hf, hfc, fun ws hws hQ => ?_⟩
  obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hws.length_eq.symm)
  refine ⟨ws, bs, ⟨hws, rfl, hbs⟩, ?_⟩
  obtain ⟨us, hH, hV⟩ := hargs ws (List.forall₂_map_right_iff.mpr hws) hQ
  obtain ⟨gg, hgg, hiff⟩ := answer_iff hO hRsp hTW hD hsim hAB hF' hl he' hr hlen hj hB hcd
    hA hb1 hb2 hE hcs hH hV hbs
  subst hinst
  let _ := mkTyping Hs
  obtain ⟨h', qs, i, rfl, -, hnd, hlen'⟩ := mkTyping_fun hf
  obtain ⟨rfl, rfl⟩ : h' = h ∧ i = j := by
    rw [hcode] at hfc
    have hc : funCode (mkClo h' qs i) = funCode (mkClo h ps0 j) := by
      simp only [mkClo, trV] at hfc
      injection hfc
    exact mkClo_same (funCode_eq_iff.1 hc)
  have hap : (∃ n a, fapply G O P n (mkClo h' qs i) ws = .Ok a) ↔
      ∃ a, gg (.IntV i :: ws) = .Ok a := by
    have hlen'' : (param_ids qs).length = ws.length := hlen'.trans (by
      rw [← hAs, List.length_map, hws.length_eq])
    refine ⟨fun ⟨n, a, ha⟩ => ⟨a, ?_⟩, fun ⟨a, ha⟩ => ⟨2, a, ?_⟩⟩
    · rwa [fapply_mkClo hgg hnd i hlen'' (fapply_mkClo_fuel ha)] at ha
    · rwa [fapply_mkClo hgg hnd i hlen'' (by omega)]
  have := not_congr (hap.trans hiff)
  unfold Fails
  simpa only [HasVal, not_exists] using this

end

end Inox.Joined
