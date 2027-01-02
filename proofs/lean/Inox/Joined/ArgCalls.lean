/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AppResults
public import Inox.TypedTerms.PredCalls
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

@[expose] public section

/-!
# The calls of the refinements of parameters, at arguments

Whether an application is typed depends on the refinements of the parameters at its arguments, whose
predicates call functions of the input. Nothing says that they hold, so `leafCalls` gives none of
their calls. Where the predicate has a Boolean value at the values of the type that it refines
(`BuildSig.bools`), it holds or its negation does, and the calls that both go through have values
(`valuedCalls`). `argCalls` gives those of the parameters of one application, of which each is bound
where the next ones are read, whether its refinement holds or not, and `domCalls` those of the
applications of the function values and of the calls of the functions with contracts.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The operands of the Boolean operations at the top of `p`. -/
def boolAtoms : Nat → Expr → List Expr
  | 0, p => [p]
  | n + 1, p => match p with
    | .And es | .Or es => es.flatMap (boolAtoms n)
    | .Not a => boolAtoms n a
    | .Implies a b => boolAtoms n a ++ boolAtoms n b
    | p => [p]

/-- The calls that the operands of the predicate `p` go through whether they hold or not, where they have
Boolean values. -/
def valuedCalls (bools : List TypeBinding → List CVar → Expr → Bool) (pr : CallTr)
    (tenv : List TypeBinding) (ctx : List CVar) (p : Expr) : List (List SmtTerm × SmtTerm) :=
  (boolAtoms 32 p).flatMap fun q =>
    match pr tenv ctx q with
    | [] => []
    | Cs =>
      if bools tenv ctx q then
        let Ns := pr tenv ctx (.Not q)
        Cs.flatMap fun (G, a) => Ns.filterMap fun (G', a') =>
          if a' = a then some (G ++ G', a) else none
      else []

/-- The type that the refinements of `T` refine. -/
def unrefined : Ty → Ty
  | .RefinementType _ U _ => unrefined U
  | T => T

/-- The calls of the predicates of the refinements of `T` at the term `u`, each where `u` holds a
value of the type that it refines, as `ways` says. -/
def refCalls (ways : Ty → List (List SmtTerm × LK))
    (bools : List TypeBinding → List CVar → Expr → Bool) (pr : CallTr) (tenv : List TypeBinding)
    (ctx : List CVar) (u : SmtTerm) (A : Ty) : Ty → List (List SmtTerm × SmtTerm)
  | .RefinementType y U p =>
    ((ways U).flatMap fun (G, k0) =>
      (valuedCalls bools pr tenv (⟨y, k0, U, A, u⟩ :: ctx) p).map fun (G', a) => (G ++ G', a)) ++
    refCalls ways bools pr tenv ctx u A U
  | _ => []

/-- Whether a parameter is of a refined type. -/
def anyRefined (ps : List Param) : Bool := ps.any fun | .Param _ T => T matches .RefinementType ..

/-- The calls of the refinements of the parameters `ps` at the terms `us`. -/
def argCalls (c : BuildSig) (tot : Bool) (kindTo : KindTo) (known : List TRef) (pr : CallTr)
    (tenv : List TypeBinding) : List CVar → List Param → List Ty → List LK → List SmtTerm →
      List (List SmtTerm × SmtTerm)
  | ctx, .Param x T :: ps, A :: As, k :: ks, u :: us =>
    let ways := argWays c tot kindTo known tenv ctx u k
    refCalls (ways · A) c.bools pr tenv ctx u A T ++
      if anyRefined ps then
        ((ways (unrefined T) A).take 2).flatMap fun (G, k0) =>
          (argCalls c tot kindTo known pr tenv (⟨x, k0, unrefined T, A, u⟩ :: ctx) ps As ks us).map
            fun (G', a) => (G ++ G', a)
      else []
  | _, _, _, _, _ => []

/-- The calls of `argCalls` of the applications among `A` of the function values of the terms of `gs`. -/
def domCalls (R : InputRead) (r : TermSteps) (L : Link) (c : BuildSig) (known : List TRef) (pr : CallTr)
    (gs : List (List SmtTerm × TRef)) (A : List AppTerm) : List (List SmtTerm × SmtTerm) :=
  let D := dataOf r
  gs.flatMap fun (G, t) => match fnParts t.T with
    | none => []
    | some (ps, _, _) => if !anyRefined ps then [] else
      A.flatMap fun a => if a.z = t.z then
        match (appHead D a.s a.us.length t.k).bind (L.sig R).apps with
        | some (ks, _) =>
          (argCalls c R.total (linkKindTo R r L) known pr t.tenv t.ctx ps
            (a.s.params.map Prod.snd).tail ks a.us).map fun (G', q) => (G ++ (a.G ++ G'), q)
        | none => []
      else []

/-- The calls of `argCalls` of the calls among `A` of the functions of the input with contracts, where
`A` are the calls as applications of the term that is their first argument. -/
def contractArgCalls [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (c : BuildSig) (known : List TRef)
    (pr : CallTr) (J : List (SmtTerm × SmtTerm)) : List (List SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  (R.contracts.filter fun d => anyRefined d.ps).flatMap fun d =>
    (L.callInsts d.f).flatMap fun o =>
    match (L.sig R).funs d.f o with
    | some (g, ks, _) =>
      match S.find? fun s => decide (s.name = g) && !s.prop && !s.app with
      | some s =>
        let f := SmtTerm.UConst (nm s.name) (s.toDef D).ty
        J.flatMap fun (h, q) =>
          if spine f (smtArgs q) = q ∧ (h = .Boolean true ∨ __smtx_typeof h = .Bool) then
            (argCalls c R.total (linkKindTo R r L) known pr (bind_types d.tparams (o.getD []) []) [] d.ps
              (s.params.map Prod.snd) ks (smtArgs q)).map fun (G', a) =>
                ((if h = .Boolean true then [] else [.not h]) ++ G', a)
          else []
      | none => []
    | none => []

section Sound
variable [FunTyping]

section
variable [FunCodes] {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel} {G : Graph} {Pq : Program} {S : List Sig}
  {bools : List TypeBinding → List CVar → Expr → Bool} {pr : CallTr}

theorem valuedCalls_ok (hbl : Inox.TypedTerms.BoolsOk D O P K C CT M bools)
    (hpr : PredCallsEv D noGraph O P K C CT M (CalledUnder G O Pq D S M) pr)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding} {p : Expr}
    (hc : CtxOk D O P K C CT M tenv ctx bs) :
    ∀ q ∈ valuedCalls bools pr tenv ctx p, CalledUnder G O Pq D S M q := by
  intro q hq
  obtain ⟨e, -, hq⟩ := List.mem_flatMap.mp hq
  simp only at hq
  split at hq
  · cases hq
  split at hq
  swap
  · cases hq
  next hb =>
  obtain ⟨⟨G1, a⟩, h1, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨⟨G2, a'⟩, h2, hq⟩ := List.mem_filterMap.mp hq
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  obtain ⟨b, n, hn⟩ := hbl _ _ _ _ hb hc
  cases b
  · have hn' : feval noGraph O P n (.Env tenv bs) (.Not e) = .Ok (.BoolV true) := by
      rw [fevalA]
      simp only [feval_boolA, hn, Bool.not_false]
    exact (hpr _ _ _ _ hc ⟨n, Inox.FMono.ftruth_of_bool hn'⟩ _ h2).imp_left
      fun ⟨g, hg, h⟩ => ⟨g, List.mem_append_right _ hg, h⟩
  · exact (hpr _ _ _ _ hc ⟨n, Inox.FMono.ftruth_of_bool hn⟩ _ h1).imp_left
      fun ⟨g, hg, h⟩ => ⟨g, List.mem_append_left _ hg, h⟩

theorem refCalls_ok (hbl : Inox.TypedTerms.BoolsOk D O P K C CT M bools)
    (hpr : PredCallsEv D noGraph O P K C CT M (CalledUnder G O Pq D S M) pr)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding} {u : SmtTerm} {A : Ty}
    {ways : Ty → List (List SmtTerm × LK)} (hc : CtxOk D O P K C CT M tenv ctx bs)
    (hw : ∀ U Gs k0, (Gs, k0) ∈ ways U → (∃ g ∈ Gs, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt D O P K C CT M (.Env tenv bs) u k0 U A v w) :
    ∀ T, ∀ q ∈ refCalls ways bools pr tenv ctx u A T, CalledUnder G O Pq D S M q := by
  intro T
  fun_induction refCalls ways bools pr tenv ctx u A T with
  | case1 y U p ih =>
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨⟨G1, k0⟩, h1, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨⟨G2, a⟩, h2, rfl⟩ := List.mem_map.mp hq
      rcases hw _ _ _ h1 with ⟨g, hg, h⟩ | ⟨v, w, hv⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
      exact (valuedCalls_ok hbl hpr (ctx := ⟨y, k0, U, A, u⟩ :: ctx) (bs := .Binding y v :: bs) ⟨rfl, ⟨w, hv⟩, hc⟩ _ h2).imp_left
        fun ⟨g, hg, h⟩ => ⟨g, List.mem_append_right _ hg, h⟩
    · exact ih _ hq
  | case2 => intro q hq; cases hq

end

section
variable [FunCodes]
variable {c : BuildSig} {O : Oracle} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
  {C : Codes} {CT : DCodes} {M : SmtModel} {N : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {G : Graph} {Pq : Program} {S : List Sig} {pr : CallTr}

theorem argCalls_ok (hO : O.Sound) (hTW : O.TypingWF (.Program c.funs c.ctors c.sorts is fe ft))
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpe : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : Inox.TypedTerms.BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hap : AppsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.apps) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧
      HoldsEval noGraph O (.Program c.funs c.ctors c.sorts is fe ft))
    (hb : BuildXOk c O (.Program c.funs c.ctors c.sorts is fe ft) C CT M)
    {kindTo : KindTo}
    (hkt : KindToOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT N Cd kindTo) {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r)
    (hpr : PredCallsEv c.data noGraph O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
      (CalledUnder G O Pq c.data S M) pr) {tenv : List TypeBinding} :
    ∀ {ps : List Param} {As : List Ty} {ks : List LK} {us : List SmtTerm} {ctx : List CVar}
      {bs : List Binding} {ws0 : List Value},
      CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs →
      List.Forall₂ (HasV c.data) ws0 As → us.map (__smtx_model_eval M) = ws0.map (trV c.data) →
      ∀ q ∈ argCalls c tot kindTo known pr tenv ctx ps As ks us, CalledUnder G O Pq c.data S M q
  | .Param x T :: ps, A :: As, k :: ks, u :: us, ctx, bs, w0 :: ws0, hc, .cons hw hws, he, q, hq => by
    simp only [List.map_cons, List.cons.injEq] at he
    have hways := fun U Gs k0 h => argWays_ok (T := U) (G := Gs) (k0 := k0) (k := k) hO hTW hfk hpe hbl hap htot
      hb hkt hk hc ⟨w0, hw, he.1⟩ h
    simp only [argCalls] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact refCalls_ok hbl hpr hc hways _ _ hq
    split at hq
    swap
    · cases hq
    obtain ⟨⟨G1, k0⟩, h1, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨⟨G2, a⟩, h2, rfl⟩ := List.mem_map.mp hq
    rcases hways _ _ _ (List.mem_of_mem_take h1) with ⟨g, hg, h⟩ | ⟨v, w, hv⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
    exact (argCalls_ok hO hTW hfk hpe hbl hap htot hb hkt hk hpr (ctx := ⟨x, k0, unrefined T, A, u⟩ :: ctx)
      (bs := .Binding x v :: bs)
      ⟨rfl, ⟨w, hv⟩, hc⟩ hws he.2 _ h2).imp_left
        fun ⟨g, hg, h⟩ => ⟨g, List.mem_append_right _ hg, h⟩
  | [], _, _, _, _, _, _, _, _, _, _, hq => by simp [argCalls] at hq
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hq => by simp [argCalls] at hq
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, hq => by simp [argCalls] at hq
  | .Param _ _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, hq => by simp [argCalls] at hq

end

variable [ByResults] {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]

/-- The calls of `domCalls` and of `contractArgCalls` have values where their conditions don't hold. -/
theorem domCalls_ok [G.Reads] [G.Unfolds] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y gs : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    (hgs : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M gs)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    ∀ q ∈ domCalls R r L (appBuild R r L V Y []) known (linkPredCalls R r L) gs
        (appTermsOf (dataOf r) (sigsR r) J) ++
      contractArgCalls R r L (appBuild R r L V Y []) known (linkPredCalls R r L) J,
      CalledUnder G O (linkProgram R r L) (dataOf r) (sigsR r) M q := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hpc := linkPredCalls_ev hO hTW hty hsrc hP hL hM hw
  have hnil : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M [] := fun _ h => by cases h
  have hap := linkApps_ok hO hRsp hTW hty hsrc hP hL hM hnil
  have hA := appTermsOf_ok (S := sigsR r) hty hw hJ
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  have hb : BuildXOk (appBuild R r L V Y []) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M :=
    buildX_ok (c := appBuild R r L V Y []) hO hTW hty hw hD codesT_plain (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := V) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le
      (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts (hM.1 1) hY
  have key := fun tenv ps As ks us ctx bs ws0 => argCalls_ok (c := appBuild R r L V Y []) (tot := R.total)
    (tenv := tenv) (ps := ps) (As := As) (ks := ks) (us := us) (ctx := ctx) (bs := bs) (ws0 := ws0) hO hTW
    (fkOf_ok false _) hpr
    (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) hap
    (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩) hb
    (linkKindTo_ok (r := r) codesT_plain hO hTW) hk hpc
  -- the arguments of a call that has a value are of the types of its function
  have hargs : ∀ {s : Sig} {us : List SmtTerm}, s ∈ sigsR r →
      Called G O (linkProgram R r L) (dataOf r) (sigsR r) M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) us) →
      ∃ ws0, List.Forall₂ (HasV (dataOf r)) ws0 (s.params.map Prod.snd) ∧
        us.map (__smtx_model_eval M) = ws0.map (trV (dataOf r)) := by
    intro s us has hcall
    obtain ⟨s', hs', us', vs', hl, hus', hvs', -⟩ := hcall
    have hhead := congrArg smtHead hl
    have hargs := congrArg smtArgs hl
    simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
    have hss := sig_eq_of_name hS.nodup has hs' (nm_inj (uconst_inj hhead))
    subst hss hargs
    exact ⟨vs', hvs', hus'⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨⟨G1, t⟩, ht, hq⟩ := List.mem_flatMap.mp hq
    simp only at hq
    split at hq
    · cases hq
    split at hq
    · cases hq
    obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
    split at hq
    swap
    · cases hq
    split at hq
    swap
    · cases hq
    obtain ⟨⟨G2, c⟩, h2, rfl⟩ := List.mem_map.mp hq
    rcases hgs _ _ ht with ⟨g, hg, h⟩ | ⟨bs, hctx, -⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
    obtain ⟨has, hac, ⟨g, hg, h⟩ | hcall⟩ := hA a ha
    · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_left _ hg), h⟩
    obtain ⟨ws0, h1, h3⟩ := hargs has (hac ▸ hcall)
    generalize a.s.params.map Prod.snd = As at h1 h2
    cases h1 with
    | nil => cases h3
    | cons h1 h1' =>
      simp only [List.map_cons, List.cons.injEq] at h3
      exact (key _ _ _ _ _ _ _ _ hctx h1' h3.2 _ h2).imp_left
        fun ⟨g, hg, h⟩ => ⟨g, List.mem_append_right _ (List.mem_append_right _ hg), h⟩
  · obtain ⟨d, -, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨o, -, hq⟩ := List.mem_flatMap.mp hq
    simp only at hq
    split at hq
    swap
    · cases hq
    split at hq
    swap
    · cases hq
    next s hs =>
    obtain ⟨⟨h, c⟩, hc, hq⟩ := List.mem_flatMap.mp hq
    simp only at hq
    split at hq
    swap
    · cases hq
    next hsp =>
    obtain ⟨⟨G2, a⟩, h2, rfl⟩ := List.mem_map.mp hq
    by_cases hg : __smtx_model_eval M h = .Boolean true
    · have hcall : Called G O (linkProgram R r L) (dataOf r) (sigsR r) M c := hJ _ hc hg
      rw [← hsp.1] at hcall
      obtain ⟨ws0, h1, h3⟩ := hargs (List.mem_of_find?_eq_some hs) hcall
      exact (key _ _ _ _ _ [] [] _ trivial h1 h3 _ h2).imp_left
        fun ⟨g, hg, h⟩ => ⟨g, List.mem_append_right _ hg, h⟩
    · rcases hsp.2 with rfl | hb'
      · exact absurd rfl hg
      obtain ⟨d, hd⟩ := Inox.Extend.eval_bool hty hw hb'
      cases d
      · refine .inl ⟨.not h, List.mem_append_left _ ?_, by simp only [__smtx_model_eval, hd]; rfl⟩
        split
        · next he => subst he; exact absurd rfl hg
        · exact List.mem_singleton_self _
      · exact absurd hd hg

end Sound

section
variable (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) (c : BuildSig)
  (known : List TRef) (pr : CallTr)

theorem domCalls_interps (gs : List (List SmtTerm × TRef)) (A : List AppTerm) :
    domCalls { R with interps := is } r L c known pr gs A = domCalls R r L c known pr gs A := rfl

theorem contractArgCalls_interps [ByResults] (J : List (SmtTerm × SmtTerm)) :
    contractArgCalls { R with interps := is } r L c known pr J = contractArgCalls R r L c known pr J := rfl

end

end Inox.Joined
