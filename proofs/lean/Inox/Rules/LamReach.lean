/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.FactRules
public import Inox.Rules.Flat
public import Inox.Rules.LamExtract
public import Inox.Rules.LamMeaning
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
# The calls that evaluation goes through, also in the bodies of lambdas

`lamCalls` adds to calls that give values under their guards those that the lambdas of a query
(`LamCode`) make: evaluation goes through a call also where the body of a lambda does, at an
application of the lambda that it goes through, and the function value of an application may be any
term whose value is known to be the code, such as the call of a function that gives the lambda.
`inv_lamCalls` proves that the guards still imply that the calls give values, where the
applications of the codes run the bodies of their lambdas (`LamCode.Runs`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The sort of `t` is known, and isn't that of regular expressions. -/
def valueSortB (t : SmtTerm) : Bool :=
  !decide (__smtx_typeof t = SmtType.None) && !decide (__smtx_typeof t = SmtType.RegLan)

/-- The dispatcher of the lambda of `q`. -/
def LamCode.head (q : LamCode) (D : List Data) : SmtTerm :=
  .UConst (nm (sigOf q.eq).name) ((sigOf q.eq).toDef D).ty

/-- The parameters of the lambda of `q`. -/
def LamCode.lamPars (q : LamCode) : List (Id × Ty) := (sigOf q.eq).params.tail

/-- The body of the lambda of `q`, as a term. -/
def LamCode.bodyT (q : LamCode) (D : List Data) (S : List Sig) : SmtTerm :=
  tr D S (q.lamPars ++ q.ctx) (bodyOf q.eq)

/-! ## The check -/

/-- The constants that aren't Booleans, with their definitions. -/
def _root_.Inox.Bridge.Paths.binds (p : Paths) : List (native_String × SmtType × SmtTerm) :=
  p.defs.filterMap fun d => match d.1 with
    | .UConst s T => if decide (Unreserved s) && !decide (T = SmtType.Bool) && plainHead d.2 &&
        valueSortB d.2 then some (s, T, d.2) else none
    | _ => none

/-- The term `t` with the definitions `σ` in place, up to `n` times over. -/
def normT (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t =>
    if noBinder t then
      let t' := substSmt σ t
      if t' = t then t else normT σ n t'
    else t

/-- The term `t` with the definitions of `p` in place, and its sums, products, conjunctions and
disjunctions grouped to the right. -/
def _root_.Inox.Bridge.Paths.norm (p : Paths) (t : SmtTerm) : SmtTerm := flatT (normT p.binds 8 t)

/-- The terms `t` and `u` are the same with the definitions of `p` in place, or once they are reduced
under `K` too: Inox leaves out of a body the operands that the values of captured variables or of
arguments decide, such as `true` in a conjunction. -/
def _root_.Inox.Bridge.Paths.same (p : Paths) (K : List (SmtTerm × Bool)) (t u : SmtTerm) : Bool :=
  let t' := p.norm t
  let u' := p.norm u
  decide (t' = u') || decide (red K t' = red K u')

/-- The call `c` with the definitions of `p` in place in its arguments. -/
def _root_.Inox.Bridge.Paths.normCall (p : Paths) (c : SmtTerm) : SmtTerm :=
  spine (smtHead c) ((smtArgs c).map p.norm)

/-- The term `t`, or the branch that `K` chooses of the conditional that it is or that `p` defines it
as, `n` times over: the argument of a call that Inox makes of those of several branches is such a
constant. -/
def _root_.Inox.Bridge.Paths.pick (p : Paths) (K : List (SmtTerm × Bool)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t =>
    let of (d : SmtTerm) : SmtTerm := match d with
      | .ite c a b => match red K c with
        | .Boolean true => p.pick K n a
        | .Boolean false => p.pick K n b
        | _ => t
      | _ => t
    match p.defs.find? fun d => decide (d.1 = t) && valueSortB d.2 with
    | some d => of d.2
    | none => of t

/-- The call `c` with the branches that `K` chooses in its arguments (`Paths.pick`). -/
def _root_.Inox.Bridge.Paths.pickCall (p : Paths) (K : List (SmtTerm × Bool)) (c : SmtTerm) : SmtTerm :=
  spine (smtHead c) ((smtArgs c).map (p.pick K 8))

/-- The lambda of `q`, with the definitions of `p` in place in its terms. -/
def LamCode.norm (p : Paths) (q : LamCode) : LamCode :=
  { q with code := p.norm q.code, caps := q.caps.map fun z => (z.1, z.2.1, p.norm z.2.2) }

/-- The call `c` is one of `J`, whose guard `K` makes true. -/
def calledIn (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  J.any fun j => decide (j.2 = c) && decide (known K j.1 = some true)

/-- The terms that `K` makes the same as `t`. -/
def sameAs (K : List (SmtTerm × Bool)) (t : SmtTerm) : List SmtTerm :=
  if valueSortB t then termEqAltsK K 0 t else []

/-- The fields that the selectors of `t` read where `K` makes what they are applied to the same as
applications of constructors, with the terms that `K` makes the same as these. -/
def fieldAlts (K : List (SmtTerm × Bool)) : SmtTerm → List SmtTerm
  | .Apply (.DtSel s d i j) a =>
    ((sameAs K a ++ fieldAlts K a).filterMap (selArg s d i j)).flatMap fun t => t :: sameAs K t
  | _ => []

/-- The equalities of the terms of `hs` that follow from `K`. -/
def altEqs (K : List (SmtTerm × Bool)) (hs : List SmtTerm) : List (SmtTerm × Bool) :=
  hs.flatMap fun h => (sameAs K h ++ fieldAlts K h).map fun w => (.eq h w, true)

/-- The literals `K`, also with the definitions of constants in place, where that changes them. -/
def _root_.Inox.Bridge.Paths.withNorm (p : Paths) (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K ++ (K.map fun k => (p.norm k.1, k.2)).filter fun k => !K.contains k

/-- The literals `K`, with the constants whose definitions hold under these, such as the one that names
that an instance and what it is in are active, up to `n` times over. -/
def _root_.Inox.Bridge.Paths.withDefined (p : Paths) : Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    let new := p.defs.filter fun d => (known K d.1).isNone && conjunctsTrueIn K (.Boolean true) d.2
    if new.isEmpty then K else p.withDefined n (K ++ new.map fun d => (d.1, true))

/-- The literals `K`, with the definitions of constants, also in these, the equations at the calls of `hs` that
evaluation goes through, and the equalities of the terms of `hs` that follow from these. -/
def _root_.Inox.Bridge.Paths.knowEq (p : Paths) (J : List (SmtTerm × SmtTerm)) (hs : List SmtTerm)
    (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  let K := p.withDefined 8 K
  let K' := p.withNorm K ++ p.defs.map (fun d => (.eq d.1 d.2, true)) ++
    (hs.filter valueSortB).map (fun h => (.eq h (p.norm h), true)) ++
    ((hs.filter fun h => calledIn J K h || reachedBy p.eqs p.base p.alls J K h).filterMap (eqInstOfCall? p.eqs)).map (·, true)
  (K' ++ altEqs K' hs).eraseDups

/-- The lambdas of `qs` that the calls of `J` apply under `K`, with the arguments. -/
def lamAppsIn (D : List Data) (qs : List LamCode) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) : List (LamCode × List SmtTerm) :=
  (((J.filter fun j => decide (known K j.1 = some true)).map Prod.snd).eraseDups).flatMap fun c =>
    match smtArgs c with
    | u :: us => (qs.filter fun q => decide (c = q.call D (u :: us)) && valueSortB q.code &&
        termEqIn K u q.code && conjunctsTrueIn K (.Boolean true) q.guard &&
        paramsB q.eq.params (q.code :: us)).map (·, us)
    | [] => []

/-- What the lambdas of `qs` that the calls of `J` apply under `K` give: their bodies, with the
definitions of `p` in place too. -/
def _root_.Inox.Bridge.Paths.lamEqs (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  ((lamAppsIn D qs J K).filter fun a => noBinder (a.1.bodyT D S)).flatMap fun a =>
    let b := substSmt (a.1.subst D a.2) (a.1.bodyT D S)
    [(.eq (a.1.call D (a.1.code :: a.2)) b, true), (.eq (a.1.call D (a.1.code :: a.2)) (p.norm b), true)]

/-- `K`, with what the lambdas of `qs` give at the calls of `J` and the equalities of the terms of
`hs` that follow, up to `n` times over: a lambda may be the result of another, or a part of it. -/
def _root_.Inox.Bridge.Paths.lamIn (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (hs : List SmtTerm) :
    Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    let E := (p.lamEqs D S qs J K).filter fun e => !K.contains e
    if E.isEmpty then K else p.lamIn D S qs J hs n (((K ++ E) ++ altEqs (K ++ E) hs).eraseDups)

/-- What `knowEq` makes known, with what the lambdas of `qs` give at the calls of `J` (`lamIn`). -/
def _root_.Inox.Bridge.Paths.knowLam (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (hs : List SmtTerm) (K : List (SmtTerm × Bool)) :
    List (SmtTerm × Bool) :=
  p.lamIn D S qs J hs J.length (p.knowEq J hs K)

/-- Evaluation goes through the call `c` under `K`, or through one that `K` makes the same: as
`reachedBy` says, as a call of `J`, or in the body of a lambda that a call of `J` applies. -/
def _root_.Inox.Bridge.Paths.reachedLam (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  reachedBy p.eqs p.base p.alls J K c ||
    (c :: eqAlts K c).any fun c' =>
      calledIn J K c' ||
      (lamAppsIn D qs J K).any fun a =>
        reachesW (substSmt (a.1.subst D a.2)) K c' true (a.1.bodyT D S)

/-- What `g` makes known, in cases of which one holds: what it does by itself, and that with each
of the blockers of an activation literal that it makes true, or with each of the disjuncts of a
disjunction that it does, as the guard of a call that Inox makes of those of several branches. -/
def _root_.Inox.Bridge.Paths.casesOf (p : Paths) (g : SmtTerm) : List (List (List (SmtTerm × Bool))) :=
  let K := p.under g
  [K] :: (p.enab.filter fun x => decide (2 ≤ x.2.length) && decide (known K x.1 = some true)).map
      (fun x => x.2.map fun b => K ++ p.under b) ++
    (K.filter fun k => k.2 && decide (2 ≤ (disjuncts k.1).length)).map
      fun k => (disjuncts k.1).map fun b => K ++ p.under b

/-- `J`, with the calls `cs` that evaluation goes through where `g` holds. -/
def lamStep (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode) (hs : List SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (g : SmtTerm) (cs : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  let new := cs.filter fun c => !J.contains (g, c)
  if new.isEmpty then J
  else
    let KK := (p.casesOf g).map fun Ks => Ks.map (p.knowLam D S qs J hs)
    ((new.filter fun c => KK.any fun Ks => Ks.all fun K =>
      p.reachedLam D S qs J K c || p.reachedLam D S qs J K (p.normCall c) ||
        p.reachedLam D S qs J K (p.pickCall K c)).flatMap fun c =>
        [(g, c), (g, p.normCall c)]) ++ J

/-- `lamStep` over the calls `gs` with their guards, up to `n` times. -/
def lamIter (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode) (hs : List SmtTerm)
    (gs : List (SmtTerm × List SmtTerm)) : Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, J => J
  | n + 1, J =>
    let J' := gs.foldl (fun J g => lamStep p D S qs hs J g.1 g.2) J
    if J'.length = J.length then J else lamIter p D S qs hs gs n J'

/-- The calls of `cands` by their guards. -/
def byGuard (cands : List (SmtTerm × SmtTerm)) : List (SmtTerm × List SmtTerm) :=
  ((cands.map Prod.fst).eraseDups).map fun g =>
    (g, ((cands.filter fun q => decide (q.1 = g)).map Prod.snd).eraseDups)

/-- The function values that the calls `cs` apply, of the dispatchers of the lambdas `qs`, with the
calls in them. -/
def appliedValues (p : Paths) (D : List Data) (qs : List LamCode) (cs : List SmtTerm) : List SmtTerm :=
  ((cs.filter fun c => qs.any fun q => decide (smtHead c = q.head D)).flatMap fun c =>
    match smtArgs c with
    | u :: _ => u :: p.norm u :: appTerms (p.norm u)
    | [] => []).eraseDups

/-- The calls `J`, and the candidates of `r` that evaluation goes through given these, in the
bodies of the functions and of the lambdas `qs`. -/
def lamCalls (r : TermSteps) (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  if qs.isEmpty || !dataCheck D then J
  else
    let gs := byGuard (callCands r)
    lamIter p D S (((qs.filter (lamCodeB D S)).map (LamCode.norm p)).filter (lamCodeB D S)) (appliedValues p D qs
      ((r.facts.map __eo_to_smt).flatMap appTerms ++ p.defs.flatMap fun d => appTerms d.2)) gs
      gs.length (J ++ J.map fun j => (j.1, p.normCall j.2))

/-! ## Its soundness -/

section Sound
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

theorem ne_regLan_of_valueSortB (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t : SmtTerm}
    (h : valueSortB t = true) (r : SmtRegLan) : __smtx_model_eval M t ≠ .RegLan r := by
  simp only [valueSortB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  intro he
  have ht := (hty.1 M t hw h.1).1
  rw [he] at ht
  exact h.2 (by simpa [__smtx_typeof_value] using ht.symm)

/-- A call that the body of a lambda reaches, at an application of the lambda that gives a value,
gives a value. -/
theorem lamCode_reaches (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {q : LamCode} {c : Id} {C : Ty} {xs : List (Id × Ty)} {s : Sig}
    (hh : LamHead D S q c C xs s) (hq : q.Runs G O P D S M)
    (hg : __smtx_model_eval M q.guard = SmtValue.Boolean true) {us : List SmtTerm}
    (hpar : paramsB q.eq.params (q.code :: us) = true)
    (hcalled : Called G O P D S M (q.call D (q.code :: us)))
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : SmtTerm}
    (hr : reachesW (substSmt (q.subst D us)) K t true (q.bodyT D S) = true) :
    Called G O P D S M t := by
  have hxs' : q.lamPars = xs := by rw [LamCode.lamPars, hh.params]; rfl
  rw [LamCode.bodyT, hxs'] at hr
  obtain ⟨tys, vars, hE, hrun⟩ := hq hg
  obtain ⟨f, ws, n, a, hf, hfc, hus, hxs, hres⟩ := called_lam hS hh hcalled
  obtain ⟨ws', bs, m, a', hw', ha', -⟩ := hrun c C xs s hh f ws n a hf hfc hxs hres
  obtain ⟨M', hwf', hC', hV', hsub⟩ :=
    lam_model (G := G) (O := O) (P := P) hty hS hh hw hE hf hfc hw'.ty (hus.trans hw'.same.symm) hpar
  have hT : Through D S (xs ++ q.ctx) (substSmt (q.subst D us)) M M' := fun e' T' h' =>
    hsub _ (noBinder_tr h')
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0, hcall0⟩ :=
    called_of_reachesW hO hty hS hP (call_ty' hO hty hS hP m) hh.body _ a'
      (envTy_bounds hE.ty hw'.ty hw'.bind) ha' _ hwf' (hC' m (hC m)) (hV' bs hw'.bind) M _ hw hT K hK t hr
  refine ⟨s2, hs2, us0.map (substSmt (q.subst D us)), vs0, ?_, by rw [List.map_map]; exact hus0,
    hvs0, hcall0⟩
  rw [substSmt_spine]
  congr 1
  simp only [substSmt, substConst]
  rw [List.find?_eq_none.mpr]
  intro b hb hbe
  simp only [Bool.and_eq_true, beq_iff_eq] at hbe
  have hm := mem_bindParams hb
  rw [hh.eparams, show ptys D ((c, C) :: xs) ++ ptys D q.binds = ptys D ((c, C) :: xs ++ q.binds) by
    simp [ptys], ptys, List.mem_map] at hm
  obtain ⟨z, hz, hze⟩ := hm
  exact hh.fresh z hz s2 hs2 (nm_inj ((congrArg Prod.fst hze).trans hbe.1))

/-- A call stays one with arguments of the same values. -/
theorem Called.congr_args {M : SmtModel} {a : native_String} {A : SmtType} {us us' : List SmtTerm}
    (h : Called G O P D S M (spine (.UConst a A) us))
    (he : us.map (__smtx_model_eval M) = us'.map (__smtx_model_eval M)) :
    Called G O P D S M (spine (.UConst a A) us') := by
  obtain ⟨s, hs, us0, vs, hc, hus, hvs, hres⟩ := h
  have hh := congrArg smtHead hc
  have ha := congrArg smtArgs hc
  rw [smtHead_uconst_spine, smtHead_uconst_spine] at hh
  rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at ha
  subst ha
  exact ⟨s, hs, us', vs, by rw [hh], he ▸ hus, hvs, hres⟩

/-- A call stays one with a function value of the same value. -/
theorem Called.congr_head {M : SmtModel} {a : native_String} {A : SmtType} {u u' : SmtTerm}
    {us : List SmtTerm} (h : Called G O P D S M (spine (.UConst a A) (u :: us)))
    (he : __smtx_model_eval M u = __smtx_model_eval M u') :
    Called G O P D S M (spine (.UConst a A) (u' :: us)) :=
  Called.congr_args h (by simp only [List.map_cons, he])

/-- The definitions of `p` have the values of their constants. -/
theorem binds_sound {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hty : LogosTyping) : ∀ e ∈ p.binds, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  intro e he
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp he
  split at he
  · next s T hs =>
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h := hctx.defs d hd
      rw [hs] at h
      exact ⟨⟨hc.1.1.1, hc.1.2⟩, eval_eq_true_eq h (ne_regLan_of_valueSortB hty hctx.wf hc.2)⟩
    · cases he
  · cases he

theorem eval_normT {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm), __smtx_model_eval M (normT σ n t) = __smtx_model_eval M t
  | 0, _ => rfl
  | n + 1, t => by
    unfold normT
    split
    · next hnb =>
      dsimp only
      split
      · rfl
      · rw [eval_normT hσ n, eval_subst (fun e he => (hσ e he).1) M _ hnb]
        rw [setConsts_self]
        intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact (hσ e' he').2
    · rfl

theorem eval_norm {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) (hty : LogosTyping)
    (t : SmtTerm) : __smtx_model_eval M (p.norm t) = __smtx_model_eval M t :=
  (eval_flatT M _).trans (eval_normT (binds_sound hctx hty) 8 t)

/-- Terms that `Paths.same` relates have the same value where `K` holds. -/
theorem eval_same {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) (hty : LogosTyping)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t u : SmtTerm} (h : p.same K t u = true) :
    __smtx_model_eval M t = __smtx_model_eval M u := by
  simp only [Paths.same, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [← eval_norm hctx hty t, h, eval_norm hctx hty]
  · rw [← eval_norm hctx hty t, ← eval_red hty hctx.wf hK, h, eval_red hty hctx.wf hK,
      eval_norm hctx hty]

/-- A call stays one with arguments of the same values, and only then is one. -/
theorem called_map {M : SmtModel} {f : SmtTerm → SmtTerm}
    (hf : ∀ t, __smtx_model_eval M (f t) = __smtx_model_eval M t) {c : SmtTerm} :
    Called G O P D S M (spine (smtHead c) ((smtArgs c).map f)) ↔ Called G O P D S M c := by
  have he : (smtArgs c).map (__smtx_model_eval M) =
      ((smtArgs c).map f).map (__smtx_model_eval M) := by
    rw [List.map_map]
    exact List.map_congr_left fun t _ => (hf t).symm
  constructor
  · intro h
    obtain ⟨s, -, us, -, hc, -⟩ := id h
    have hh : smtHead c = .UConst (nm s.name) (s.toDef D).ty := by
      have := congrArg smtHead hc
      rw [smtHead_spine, smtHead_uconst_spine] at this
      rw [← this, smtHead_smtHead]
    rw [hh] at h
    have := Called.congr_args h he.symm
    rwa [← hh, spine_smtHead_smtArgs] at this
  · intro h
    obtain ⟨s, -, us, -, hc, -⟩ := id h
    have hh : smtHead c = .UConst (nm s.name) (s.toDef D).ty := by rw [hc, smtHead_uconst_spine]
    rw [← spine_smtHead_smtArgs c, hh] at h
    rw [hh]
    exact Called.congr_args h he

/-- The definitions in the arguments of a call don't change whether it gives a value. -/
theorem called_normCall {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hty : LogosTyping) {c : SmtTerm} :
    Called G O P D S M (p.normCall c) ↔ Called G O P D S M c :=
  called_map (eval_norm hctx hty)

/-- The branch that `K` chooses has the value of the term. -/
theorem eval_pick {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) (hty : LogosTyping)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : ∀ (n : Nat) (t : SmtTerm),
      __smtx_model_eval M (p.pick K n t) = __smtx_model_eval M t
  | 0, _ => rfl
  | n + 1, t => by
    have key : ∀ d, __smtx_model_eval M d = __smtx_model_eval M t →
        __smtx_model_eval M (match d with
          | .ite c a b => match red K c with
            | .Boolean true => p.pick K n a
            | .Boolean false => p.pick K n b
            | _ => t
          | _ => t) = __smtx_model_eval M t := by
      intro d hd
      split
      · next c a b =>
        have hc := eval_red hty hctx.wf hK c
        split
        · next hr =>
          rw [hr] at hc
          rw [eval_pick hctx hty hK n a, ← hd]
          simp only [__smtx_model_eval] at hc ⊢
          rw [← hc]; rfl
        · next hr =>
          rw [hr] at hc
          rw [eval_pick hctx hty hK n b, ← hd]
          simp only [__smtx_model_eval] at hc ⊢
          rw [← hc]; rfl
        · rfl
      · rfl
    rw [Paths.pick]
    split
    · next d hd =>
      have hc := List.find?_some hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h := hctx.defs d (List.mem_of_find?_eq_some hd)
      rw [hc.1] at h
      exact key d.2 (eval_eq_true_eq h (ne_regLan_of_valueSortB hty hctx.wf hc.2)).symm
    · exact key t rfl

/-- The applications of a code run the body of its lambda also where the code and the terms of the
captured variables are other terms of the same values. -/
theorem LamCode.Runs.norm {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hty : LogosTyping) (hS : SigOk D S) (hD : dataCheck D = true) {q : LamCode}
    (hc : lamCodeB D S q = true) (h : q.Runs G O P D S M) :
    (LamCode.norm p q).Runs G O P D S M := by
  intro hg
  obtain ⟨tys, vars, hE, hrun⟩ := h hg
  refine ⟨tys, vars, ⟨hE.ty, fun z T hz => ?_⟩, ?_⟩
  · obtain ⟨v, hv, hm⟩ := hE.val z T hz
    refine ⟨v, hv, Eq.trans ?_ hm⟩
    have hl : (LamCode.norm p q).caps.lookup z =
        (q.caps.lookup z).map fun u => (u.1, p.norm u.2) := by
      simp only [LamCode.norm]
      generalize q.caps = cs
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.map_cons, List.lookup]
        split
        · rfl
        · exact ih
    unfold LamCode.term
    rw [hl]
    cases q.caps.lookup z with
    | none => rfl
    | some u => exact eval_norm hctx hty u.2
  · intro c C xs s hh f ws n a hf hfc hws hres
    obtain ⟨c0, C0, xs0, s0, hh0⟩ :=
      lamHead_of_lamCodeB (dataOk_of_check hD) (foData_of_check hD) hc
    have hps := hh.params.symm.trans hh0.params
    cases hps
    cases sig_eq_of_name hS.nodup hh.mem hh0.mem (hh.name.trans hh0.name.symm)
    exact hrun c C xs s hh0 f ws n a hf (hfc.trans (eval_norm hctx hty q.code)) hws hres

theorem called_of_calledIn {M : SmtModel} {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm} (h : calledIn J K c = true) :
    Called G O P D S M c := by
  simp only [calledIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, rfl, hk⟩ := h
  exact hJ j hj (hK _ (known_mem hk))

section Calls
variable (C : RulesCtx G O P D S Γ env r Rf) {p : Paths} {M : SmtModel}
  (hctx : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
include C hctx hJ

omit hJ in
theorem eval_of_sameAs {K : List (SmtTerm × Bool)} (hK : KSound M K) {t w : SmtTerm}
    (h : w ∈ sameAs K t) : __smtx_model_eval M t = __smtx_model_eval M w := by
  unfold sameAs at h
  split at h
  · next hv =>
    exact eval_eq_of_termEqAltsK C.hty hctx.wf hK h (ne_regLan_of_valueSortB C.hty hctx.wf hv)
  · cases h

omit hJ in
theorem eval_of_fieldAlts {K : List (SmtTerm × Bool)} (hK : KSound M K) {t w : SmtTerm}
    (h : w ∈ fieldAlts K t) : __smtx_model_eval M t = __smtx_model_eval M w := by
  fun_induction fieldAlts K t generalizing w with
  | case1 s d i j a ih =>
    obtain ⟨u, hu, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, hs⟩ := List.mem_filterMap.mp hu
    have hab : __smtx_model_eval M a = __smtx_model_eval M b :=
      (List.mem_append.mp hb).elim (eval_of_sameAs C hctx hK) ih
    have hu : __smtx_model_eval M (.Apply (.DtSel s d i j) a) = __smtx_model_eval M u := by
      rw [← eval_selArg C.hty hctx.wf hs]
      simp only [__smtx_model_eval, hab]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hu
    · exact hu.trans (eval_of_sameAs C hctx hK hw)
  | case2 => cases h

omit hJ in
/-- What the terms of `hs` equal by what is known may be added to it. -/
theorem kSound_altEqs {K : List (SmtTerm × Bool)} (hK : KSound M K) (hs : List SmtTerm) :
    KSound M (altEqs K hs) := by
  intro d hd
  obtain ⟨h, -, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
  have he := (List.mem_append.mp hw).elim (eval_of_sameAs C hctx hK) (eval_of_fieldAlts C hctx hK)
  simp only [__smtx_model_eval, he]
  exact eval_eq_refl _

omit hJ in
theorem kSound_withNorm {K : List (SmtTerm × Bool)} (hK : KSound M K) : KSound M (p.withNorm K) := by
  refine kSound_append hK fun d hd => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hd)
  exact (eval_norm hctx C.hty e.1).trans (hK e he)

theorem kSound_withDefined : ∀ {n : Nat} {K : List (SmtTerm × Bool)}, KSound M K →
    KSound M (p.withDefined n K)
  | 0, _, hK => hK
  | n + 1, K, hK => by
    unfold Paths.withDefined
    extract_lets new
    split
    · exact hK
    · refine kSound_withDefined (kSound_append hK fun e he => ?_)
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      obtain ⟨hd, hc⟩ := List.mem_filter.mp hd
      have hv := eval_of_conjunctsTrueIn C.hty hctx.wf hK (prem := .Boolean true)
        (by simp [__smtx_model_eval]) (Bool.and_eq_true_iff.mp hc).2
      exact (eval_eq_true_eq (hctx.defs d hd) (by simp [hv])).trans hv

theorem kSound_knowEq {K : List (SmtTerm × Bool)} (hK : KSound M K) (hs : List SmtTerm) :
    KSound M (p.knowEq J hs K) := by
  obtain ⟨PW, hTW⟩ := C.hTW
  unfold Paths.knowEq
  dsimp only
  replace hK := kSound_withDefined C hctx hJ (n := 8) hK
  generalize p.withDefined 8 K = K at hK ⊢
  have hK' : KSound M (p.withNorm K ++ p.defs.map (fun d => (.eq d.1 d.2, true)) ++
      (hs.filter valueSortB).map (fun h => (.eq h (p.norm h), true)) ++
      ((hs.filter fun h => calledIn J K h || reachedBy p.eqs p.base p.alls J K h).filterMap
        (eqInstOfCall? p.eqs)).map (·, true)) := by
    refine kSound_append (kSound_append (kSound_append (kSound_withNorm C hctx hK) fun d hd => ?_) fun d hd => ?_)
      fun d hd => ?_
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact hctx.defs e he
    · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hd
      simp only [__smtx_model_eval, eval_norm hctx C.hty]
      exact eval_eq_refl _
    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      obtain ⟨c, hc, hinst⟩ := List.mem_filterMap.mp hφ
      exact eqInstOfCall?_sound C.hO C.hty C.hS C.hP hctx.eqs hctx.wf hctx.calls
        ((Bool.or_eq_true_iff.mp (List.mem_filter.mp hc).2).elim (called_of_calledIn hJ hK)
          (called_of_reachedBy C.hO hTW C.hty C.hS C.hP C.hEnv hctx hJ hK)) hinst
  exact fun e he => kSound_append hK' (kSound_altEqs C hctx hK' hs) e (List.mem_eraseDups.mp he)

/-- A lambda that a call of `J` applies under what is known has its guard, and is called at its
code. -/
theorem lamAppsIn_spec {qs : List LamCode} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {q : LamCode} {us : List SmtTerm} (h : (q, us) ∈ lamAppsIn D qs J K) :
    q ∈ qs ∧ __smtx_model_eval M q.guard = SmtValue.Boolean true ∧
      paramsB q.eq.params (q.code :: us) = true ∧ Called G O P D S M (q.call D (q.code :: us)) := by
  obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
  obtain ⟨hj, hk⟩ := List.mem_filter.mp hj
  have hcj := hJ j hj (hK _ (known_mem (of_decide_eq_true hk)))
  split at ha
  · next u us' _ =>
    obtain ⟨q', hq', hqe⟩ := List.mem_map.mp ha
    cases hqe
    obtain ⟨hq, hcond⟩ := List.mem_filter.mp hq'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨hjq, hv⟩, hu⟩, hg⟩, hpar⟩ := hcond
    rw [hjq] at hcj
    exact ⟨hq, eval_of_conjunctsTrueIn C.hty hctx.wf hK (by simp [__smtx_model_eval]) hg, hpar,
      Called.congr_head hcj
        (eval_eq_of_termEqIn_left hK hu (ne_regLan_of_valueSortB C.hty hctx.wf hv))⟩
  · cases ha

theorem kSound_lamEqs (hD : dataCheck D = true) {qs : List LamCode}
    (hqs : ∀ q ∈ qs, lamCodeB D S q = true ∧ q.Runs G O P D S M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) : KSound M (p.lamEqs D S qs J K) := by
  intro d hd
  obtain ⟨⟨q, us⟩, ha, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨ha, hnb⟩ := List.mem_filter.mp ha
  obtain ⟨hq, hg, hpar, hcalled⟩ := lamAppsIn_spec C hctx hJ hK ha
  obtain ⟨hcode, hrun⟩ := hqs q hq
  obtain ⟨c0, C0, xs, s, hh⟩ :=
    lamHead_of_lamCodeB (dataOk_of_check hD) (foData_of_check hD) hcode
  have hxs : xs = q.lamPars := by rw [LamCode.lamPars, hh.params]; rfl
  subst hxs
  obtain ⟨a, he, hb⟩ := lamCode_unfold C.hO C.hty C.hS C.hP hctx.wf hctx.calls hh hrun hg hpar hnb
    hcalled
  have hb : __smtx_model_eval M (substSmt (q.subst D us) (q.bodyT D S)) = trV D a := hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · simp only [__smtx_model_eval, he, hb]
    exact eval_eq_refl _
  · simp only [__smtx_model_eval, he, eval_norm hctx C.hty, hb]
    exact eval_eq_refl _

theorem kSound_lamIn (hD : dataCheck D = true) {qs : List LamCode}
    (hqs : ∀ q ∈ qs, lamCodeB D S q = true ∧ q.Runs G O P D S M) (hs : List SmtTerm) :
    ∀ (n : Nat) {K : List (SmtTerm × Bool)}, KSound M K → KSound M (p.lamIn D S qs J hs n K)
  | 0, _, hK => hK
  | n + 1, K, hK => by
    unfold Paths.lamIn
    dsimp only
    split
    · exact hK
    · have h : KSound M (K ++ (p.lamEqs D S qs J K).filter fun e => !K.contains e) :=
        kSound_append hK fun d hd =>
          kSound_lamEqs C hctx hJ hD hqs hK d (List.mem_filter.mp hd).1
      exact kSound_lamIn hD hqs hs n fun e he =>
        kSound_append h (kSound_altEqs C hctx h hs) e (List.mem_eraseDups.mp he)

theorem kSound_knowLam (hD : dataCheck D = true) {qs : List LamCode}
    (hqs : ∀ q ∈ qs, lamCodeB D S q = true ∧ q.Runs G O P D S M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) (hs : List SmtTerm) : KSound M (p.knowLam D S qs J hs K) :=
  kSound_lamIn C hctx hJ hD hqs hs _ (kSound_knowEq C hctx hJ hK hs)

theorem called_of_reachedLam (hD : dataCheck D = true) {qs : List LamCode}
    (hqs : ∀ q ∈ qs, lamCodeB D S q = true ∧ q.Runs G O P D S M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {c : SmtTerm} (h : p.reachedLam D S qs J K c = true) :
    Called G O P D S M c := by
  obtain ⟨PW, hTW⟩ := C.hTW
  simp only [Paths.reachedLam, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨c', hc', h⟩
  · exact called_of_reachedBy C.hO hTW C.hty C.hS C.hP C.hEnv hctx hJ hK h
  have hc : Called G O P D S M c' := by
    rcases h with h | ⟨⟨q, us⟩, ha, h⟩
    · exact called_of_calledIn hJ hK h
    · obtain ⟨hq, hg, hpar, hcj⟩ := lamAppsIn_spec C hctx hJ hK ha
      obtain ⟨hcode, hrun⟩ := hqs q hq
      obtain ⟨c0, C0, xs, s, hh⟩ :=
        lamHead_of_lamCodeB (dataOk_of_check hD) (foData_of_check hD) hcode
      exact lamCode_reaches C.hO C.hty C.hS C.hP hctx.wf hctx.calls hh hrun hg hpar hcj hK h
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact hc
  · exact called_of_eqAlts hK hc' hc

omit hJ in
/-- One of the cases of each list of `casesOf` holds. -/
theorem kSound_casesOf {g : SmtTerm} (hg : __smtx_model_eval M g = SmtValue.Boolean true)
    {Ks : List (List (SmtTerm × Bool))} (h : Ks ∈ p.casesOf g) : ∃ K ∈ Ks, KSound M K := by
  have hK := kSound_under_prem C.hty hctx hg
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨_, List.mem_singleton_self _, hK⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨hx, hc⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨b, hb, hbv⟩ := hctx.enab x hx (by intro h0; simp [h0] at hc) (hK _ (known_mem hc.2))
    exact ⟨_, List.mem_map_of_mem hb, kSound_append hK (kSound_under_prem C.hty hctx hbv)⟩
  · obtain ⟨⟨t, b⟩, hk, rfl⟩ := List.mem_map.mp h
    obtain ⟨hk, hc⟩ := List.mem_filter.mp hk
    simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, -⟩ := hc
    obtain ⟨d, hd, hdv⟩ := eval_of_disjuncts (hK _ hk)
    exact ⟨_, List.mem_map_of_mem hd, kSound_append hK (kSound_under_prem C.hty hctx hdv)⟩

theorem inv_lamStep (hD : dataCheck D = true) {qs : List LamCode}
    (hqs : ∀ q ∈ qs, lamCodeB D S q = true ∧ q.Runs G O P D S M) (hs : List SmtTerm) (g : SmtTerm)
    (cs : List SmtTerm) : Inv G O P D S M (lamStep p D S qs hs J g cs) := by
  unfold lamStep
  dsimp only
  split
  · exact hJ
  refine inv_append (fun q hq hd => ?_) hJ
  obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
  suffices h : Called G O P D S M c by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h
    · exact (called_normCall hctx C.hty).mpr h
  replace hd : __smtx_model_eval M g = SmtValue.Boolean true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact hd
  obtain ⟨KE, hKE, hall⟩ := List.any_eq_true.mp (List.mem_filter.mp hc).2
  obtain ⟨Ks, hKs, rfl⟩ := List.mem_map.mp hKE
  obtain ⟨K, hK, hKM⟩ := kSound_casesOf C hctx hd hKs
  have hKE := kSound_knowLam C hctx hJ hD hqs hKM hs
  have h := List.all_eq_true.mp hall _ (List.mem_map_of_mem hK)
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact called_of_reachedLam C hctx hJ hD hqs hKE h
  · exact (called_normCall hctx C.hty).mp (called_of_reachedLam C hctx hJ hD hqs hKE h)
  · exact (called_map (eval_pick hctx C.hty hKE 8)).mp (called_of_reachedLam C hctx hJ hD hqs hKE h)

omit hJ in
theorem inv_lamIter (hD : dataCheck D = true) {qs : List LamCode}
    (hqs : ∀ q ∈ qs, lamCodeB D S q = true ∧ q.Runs G O P D S M) (hs : List SmtTerm)
    (gs : List (SmtTerm × List SmtTerm)) : ∀ (n : Nat) {J : List (SmtTerm × SmtTerm)},
      Inv G O P D S M J → Inv G O P D S M (lamIter p D S qs hs gs n J)
  | 0, _, hJ => hJ
  | n + 1, J, hJ => by
    have hfold : ∀ (gs : List (SmtTerm × List SmtTerm)) {J : List (SmtTerm × SmtTerm)},
        Inv G O P D S M J →
          Inv G O P D S M (gs.foldl (fun J g => lamStep p D S qs hs J g.1 g.2) J) := by
      intro gs
      induction gs with
      | nil => exact fun h => h
      | cons g gs ih => exact fun h => ih (inv_lamStep C hctx h hD hqs hs g.1 g.2)
    unfold lamIter
    dsimp only
    split
    · exact hJ
    · exact inv_lamIter hD hqs hs gs n (hfold gs hJ)

/-- **The calls of the bodies of lambdas.** The guards of `lamCalls` imply that their calls give
values, in the models where the applications of the codes of `qs` run the bodies of their
lambdas. -/
theorem inv_lamCalls {qs : List LamCode} (hqs : ∀ q ∈ qs, q.Runs G O P D S M) :
    Inv G O P D S M (lamCalls r p D S qs J) := by
  unfold lamCalls
  split
  · exact hJ
  · next h =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
    refine inv_lamIter C hctx h.2 (fun q hq => ?_) _ _ _ (inv_append hJ fun q hq hd => ?_)
    · obtain ⟨hq, hc⟩ := List.mem_filter.mp hq
      obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
      obtain ⟨hq, hc'⟩ := List.mem_filter.mp hq'
      exact ⟨hc, LamCode.Runs.norm hctx C.hty C.hS h.2 hc' (hqs q hq)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact (called_normCall hctx C.hty).mpr (hJ j hj hd)

end Calls

end Sound

end Inox.Rules
