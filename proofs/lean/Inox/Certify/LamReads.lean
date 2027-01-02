/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltClauses
public import Inox.Rules.LamRule
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The applications of lambdas to values of quotients that are built in place

The solver unfolds the application of a lambda to a value of a quotient that is built from a
representation `k` with `k` for the reads of this argument, as it does in the calls of named functions
(`BuiltClauses.lean`). `LamReads` is the body of a lambda of the query with variables for the
representations of the arguments that it reads, and `LamReads.Runs` says that the body has the value of
the application with any representations of the classes of these arguments. `lamReadsWith` gives the
equations of the applications that have values, and `lamReadsWith_hold` proves them.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Rules (LamCode)

/-- The lambda of `code`, with its body where the variables `zs` stand for the representations of the
arguments and of the values of the captured variables `capd` that it reads: those at the places where `reads`,
which has the parameters before `capd`, has a quotient. -/
structure LamReads where
  code : LamCode
  capd : List (Id × Ty)
  zs : List (Id × Ty)
  reads : List (Option ClassSig)
  body : Expr

/-- The values `ms` are representations of the classes of the arguments `ws` that `qs` has quotients for. -/
inductive RawArgs [FunTyping] [FunCodes] (G : Graph) (O : Oracle) (P : Program) (D : List Data) :
    List (Option ClassSig) → List Value → List Value → Prop
  | nil : RawArgs G O P D [] [] []
  | skip {qs : List (Option ClassSig)} {w : Value} {ws ms : List Value} : RawArgs G O P D qs ws ms →
      RawArgs G O P D (none :: qs) (w :: ws) ms
  | read {q : ClassSig} {qs : List (Option ClassSig)} {w m : Value} {ws ms : List Value} :
      HasV D w (.ADTType q.d []) → HasV D (.ADTV q.c [] [m]) (.ADTType q.d []) →
      ClassOf G O P D q (.ADTV q.c [] [m]) w → RawArgs G O P D qs ws ms →
      RawArgs G O P D (some q :: qs) (w :: ws) (m :: ms)

namespace LamReads

/-- The lambda of `b` that captures the terms `its` for the variables of the representations. -/
def at_ (b : LamReads) (its : List SmtTerm) : LamCode :=
  { b.code with
    ctx := b.zs ++ b.code.ctx
    caps := (b.zs.zip its).map (fun p => (p.1.1, p.1.2, p.2)) ++ b.code.caps }

/-- The terms of the captured variables whose representations the lambda of `b` reads. -/
def capTms (D : List Data) (b : LamReads) : List SmtTerm := b.capd.map fun p => b.code.term D p.1 p.2

/-- Where the application of the lambda has a value, its body has this value, with any representations of the
classes of the arguments and of the captured values that it reads. -/
def Runs [FunTyping] [FunCodes] (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (b : LamReads) (M : SmtModel) : Prop :=
  __smtx_model_eval M b.code.guard = SmtValue.Boolean true →
    ∃ tys vars, b.code.EnvOk D M tys vars ∧ ∀ c C xs s, (sigOf b.code.eq).params = (c, C) :: xs → s ∈ S →
      s.name = (sigOf b.code.eq).name → s.params.map Prod.snd = C :: xs.map Prod.snd →
      s.ret = (sigOf b.code.eq).ret → ∀ f ws n a, HasV D f C →
      trV D f = __smtx_model_eval M b.code.code → List.Forall₂ (fun u p => HasV D u p.2) ws xs →
      SRes G O P n s (f :: ws) a → ∀ cs, List.Forall₂ (fun p v => lookup_var vars p.1 = .Ok v) b.capd cs →
      ∀ ms, RawArgs G O P D b.reads (ws ++ cs) ms →
      List.Forall₂ (HasV D) ms (b.zs.map Prod.snd) → ∀ bz bs, bind_all (b.zs.map Prod.fst) ms = .Ok bz →
      bind_all (xs.map Prod.fst) ws = .Ok bs →
      ∃ m a', feval G O P m (.Env tys (append_env bz (append_env bs vars))) b.body = .Ok a' ∧
        (HasV D a' (sigOf b.code.eq).ret → trV D a' = trV D a)

/-- What the equations need of the lambda of `b`, whose equation has the parameters `(c, C) :: xs` and calls
the dispatcher `s`. -/
structure Head (D : List Data) (S : List Sig) (b : LamReads) (c : Id) (C : Ty) (xs : List (Id × Ty))
    (s : Sig) : Prop where
  params : (sigOf b.code.eq).params = (c, C) :: xs
  mem : s ∈ S
  name : s.name = (sigOf b.code.eq).name
  tys : s.params.map Prod.snd = C :: xs.map Prod.snd
  ret : s.ret = (sigOf b.code.eq).ret
  nodup : (((c, C) :: xs ++ (b.zs ++ b.code.binds)).map Prod.fst).Nodup
  fresh : ∀ p ∈ (c, C) :: xs ++ (b.zs ++ b.code.binds), ∀ s' ∈ S, p.1 ≠ s'.name
  body : HasTy D S (xs ++ (b.zs ++ b.code.ctx)) b.body (sigOf b.code.eq).ret
  eparams : b.code.eq.params = ptys D ((c, C) :: xs)
  self : ∀ C', b.code.ctx.lookup c = some C' → C' = C ∧ b.code.term D c C = b.code.code
  binds : ∀ z T, (z, T) ∈ b.code.binds → b.code.ctx.lookup z = some T
  terms : paramsB (ptys D b.code.binds) b.code.capTerms = true
  capd : ∀ p ∈ b.capd, b.code.ctx.lookup p.1 = some p.2
  reads : ((xs ++ b.capd).map Prod.snd).length = b.reads.length ∧
    ∀ p ∈ ((xs ++ b.capd).map Prod.snd).zip b.reads, ∀ q, p.2 = some q → p.1 = .ADTType q.d []
  shapes : b.zs.length = (b.reads.filterMap id).length ∧
    ∀ p ∈ (b.reads.filterMap id).zip b.zs, ∃ k, classShape D S p.1 = some k ∧ k.T = p.2.2

/-- Decides `Head`. -/
def headB (D : List Data) (S : List Sig) (b : LamReads) : Bool :=
  match (sigOf b.code.eq).params with
  | (c, C) :: xs =>
    let ps := (c, C) :: xs ++ (b.zs ++ b.code.binds)
    (match b.code.ctx.lookup c with
      | some C' => tyEqB D C' C && decide (b.code.term D c C = b.code.code)
      | none => true) &&
    (S.any fun s => decide (s.name = (sigOf b.code.eq).name) &&
      tysEqB D (s.params.map Prod.snd) (C :: xs.map Prod.snd) && tyEqB D s.ret (sigOf b.code.eq).ret) &&
    decide (ps.map Prod.fst).Nodup && (ps.all fun p => S.all fun s' => p.1 != s'.name) &&
    (kind D (sigOf b.code.eq).ret).isSome &&
    decide (infer D S (xs ++ (b.zs ++ b.code.ctx)) b.body = kind D (sigOf b.code.eq).ret) &&
    decide (b.code.eq.params = ptys D ((c, C) :: xs)) &&
    (b.code.binds.all fun p => match b.code.ctx.lookup p.1 with
      | some T => tyEqB D T p.2
      | none => false) &&
    paramsB (ptys D b.code.binds) b.code.capTerms &&
    (b.capd.all fun p => match b.code.ctx.lookup p.1 with
      | some T => tyEqB D T p.2
      | none => false) &&
    (decide (((xs ++ b.capd).map Prod.snd).length = b.reads.length) &&
      (((xs ++ b.capd).map Prod.snd).zip b.reads).all fun p =>
      p.2.all fun q => tyBeq p.1 (.ADTType q.d [])) &&
    (decide (b.zs.length = (b.reads.filterMap id).length) && ((b.reads.filterMap id).zip b.zs).all fun p =>
      (classShape D S p.1).any fun k => tyBeq k.T p.2.2)
  | [] => false

theorem head_of_headB {D : List Data} (hD : DataOk D) (hF : FoData D) {S : List Sig} {b : LamReads}
    (h : b.headB D S = true) : ∃ c C xs s, b.Head D S c C xs s := by
  unfold headB at h
  split at h
  · next c C xs hps =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hself, s, hs, ⟨hn, hp⟩, hr⟩, hnd⟩, hfr⟩, hk⟩, hi⟩, hpe⟩, hb⟩, ht⟩, hcd⟩, hrd⟩, hsh⟩ := h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    rw [hk] at hi
    have hty := infer_sound hD hF S (xs ++ (b.zs ++ b.code.ctx)) _ k hi
    rw [← kind_spec hk] at hty
    refine ⟨c, C, xs, s, hps, hs, hn, tysEqB_eq hp, tyEqB_eq hr, hnd, hfr, hty, hpe, ?_, ?_, ht, ?_,
      ⟨hrd.1, fun p hp q hq => ?_⟩, ⟨hsh.1, fun p hp => ?_⟩⟩
    · intro C' hC'
      rw [hC'] at hself
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hself
      exact ⟨tyEqB_eq hself.1, hself.2⟩
    · intro z T hz
      have := hb _ hz
      dsimp only at this
      split at this
      · next T' hT' => rw [hT', tyEqB_eq this]
      · cases this
    · intro p hp
      have := hcd p hp
      split at this
      · next T' hT' => rw [hT', tyEqB_eq this]
      · cases this
    · have := hrd.2 p hp
      rw [hq] at this
      exact tyBeq_eq _ _ this
    · have := hsh.2 p hp
      obtain ⟨k, hk, hT⟩ := (Option.any_eq_true ..).mp this
      exact ⟨k, hk, tyBeq_eq _ _ hT⟩
  · cases h

end LamReads

/-- The hypotheses that the arguments `us` that `qs` has quotients for are the classes `its`. -/
def rawHyps : List (Option ClassSig) → List SmtTerm → List (SmtTerm × SmtTerm) → List SmtTerm
  | none :: qs, _ :: us, its => rawHyps qs us its
  | some _ :: qs, u :: us, it :: its => .eq u it.1 :: rawHyps qs us its
  | _, _, _ => []

/-- The equation of the application `c` of the lambda of `b`, whose body is the term `t`, under the guard
`g`, where the arguments that the body reads are the classes `its`. -/
def lamReadsClause (D : List Data) (b : LamReads) (t g c : SmtTerm) (its : List (SmtTerm × SmtTerm)) :
    Option SmtTerm :=
  match smtArgs c with
  | u :: us =>
    let q := b.at_ (its.map Prod.snd)
    let hs := g :: b.code.guard :: .eq b.code.code u :: rawHyps b.reads (us ++ b.capTms D) its
    let e := SmtTerm.eq c (substSmt (q.subst D us) t)
    if paramsB (ptys D q.binds) q.capTerms && paramsB b.code.eq.params (b.code.code :: us) &&
        (e :: hs).all fun t => decide (__smtx_typeof t = .Bool) then
      some (impsOf hs e)
    else none
  | [] => none

/-- The head of the applications of the lambda of `b`. -/
def LamReads.head (D : List Data) (b : LamReads) : SmtTerm :=
  .UConst (nm (sigOf b.code.eq).name) ((sigOf b.code.eq).toDef D).ty

/-- The equations of the applications of `J` of the lambdas `Bs`, with the classes of the terms `ts` and of the
variables `Γ` for the arguments that they read. -/
def lamReadsWith (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ts : List SmtTerm)
    (Bs : List LamReads) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  Bs.flatMap fun b =>
    let hd := b.head D
    let J' := J.filter fun q => decide (smtHead q.2 = hd)
    if J'.isEmpty then [] else
    let t := tr D S (((sigOf b.code.eq).params.tail) ++ (b.zs ++ b.code.ctx)) b.body
    if dataCheck D && b.headB D S && noBinder t then
      let its := choices ((b.reads.filterMap id).map fun q => (itemsOf D S Γ ts q).eraseDups)
      J'.flatMap fun (g, c) => its.filterMap (lamReadsClause D b t g c)
    else []

/-! ## The equations hold -/

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] [FunCodes] in
theorem LamReads.binds_at {b : LamReads} {its : List SmtTerm} (h : b.zs.length = its.length) :
    (b.at_ its).binds = b.zs ++ b.code.binds := by
  simp only [LamReads.at_, LamCode.binds, List.map_append, List.map_map]
  congr 1
  generalize b.zs = zs at h
  induction zs generalizing its with
  | nil => rfl
  | cons z zs ih => cases its with
    | nil => simp at h
    | cons i its =>
      simp only [List.zip_cons_cons, List.map_cons, Function.comp_apply]
      exact congrArg _ (ih (by simpa using h))

omit [FunTyping] [FunCodes] in
theorem LamReads.capTerms_at {b : LamReads} {its : List SmtTerm} (h : b.zs.length = its.length) :
    (b.at_ its).capTerms = its ++ b.code.capTerms := by
  simp only [LamReads.at_, LamCode.capTerms, List.map_append, List.map_map]
  congr 1
  generalize b.zs = zs at h
  induction zs generalizing its with
  | nil => cases its <;> simp_all
  | cons z zs ih => cases its with
    | nil => simp at h
    | cons i its =>
      simp only [List.zip_cons_cons, List.map_cons, Function.comp_apply]
      exact congrArg _ (ih (by simpa using h))

/-- The arguments of an application that the clauses take for classes have the representations of these. -/
theorem rawArgs_of_hyps {M : SmtModel} : ∀ {qs : List (Option ClassSig)} {us : List SmtTerm} {ws : List Value}
    {Ts : List Ty} {zs : List (Id × Ty)} {its : List (SmtTerm × SmtTerm)},
    us.map (__smtx_model_eval M) = ws.map (trV D) → List.Forall₂ (HasV D) ws Ts → Ts.length = qs.length →
    (∀ p ∈ Ts.zip qs, ∀ q, p.2 = some q → p.1 = .ADTType q.d []) →
    zs.length = (qs.filterMap id).length →
    (∀ p ∈ (qs.filterMap id).zip zs, ∃ k, classShape D S p.1 = some k ∧ k.T = p.2.2) →
    List.Forall₂ (fun q it => ItemOk G O P D q M it) (qs.filterMap id) its →
    (∀ h ∈ rawHyps qs us its, __smtx_model_eval M h = .Boolean true) →
    ∃ ms, its.map (fun it => __smtx_model_eval M it.2) = ms.map (trV D) ∧
      List.Forall₂ (HasV D) ms (zs.map Prod.snd) ∧ RawArgs G O P D qs ws ms
  | [], us, ws, Ts, zs, its, hus, hT, hl, _, hz, _, hi, _ => by
    cases hi
    have : Ts = [] := by simpa using hl
    subst this; cases hT
    have : zs = [] := by simpa using hz
    subst this
    exact ⟨[], rfl, .nil, .nil⟩
  | none :: qs, us, ws, Ts, zs, its, hus, hT, hl, hq, hz, hs, hi, hh => by
    cases hT with
    | nil => simp at hl
    | @cons w T ws Ts h1 h2 =>
    cases us with
    | nil => simp at hus
    | cons u us =>
    simp only [List.map_cons, List.cons.injEq] at hus
    obtain ⟨ms, a1, a2, a3⟩ := rawArgs_of_hyps (qs := qs) hus.2 h2 (by simpa using hl)
      (fun p hp => hq p (.tail _ hp)) hz hs hi hh
    exact ⟨ms, a1, a2, .skip a3⟩
  | some q :: qs, us, ws, Ts, zs, its, hus, hT, hl, hq, hz, hs, hi, hh => by
    cases hT with
    | nil => simp at hl
    | @cons w T ws Ts h1 h2 =>
    cases us with
    | nil => simp at hus
    | cons u us =>
    cases zs with
    | nil => simp at hz
    | cons z zs =>
    simp only [List.map_cons, List.cons.injEq] at hus
    simp only [List.filterMap_cons, id_eq] at hi hz hs
    cases hi with
    | @cons _ it _ its hit hi =>
    obtain ⟨ms, a1, a2, a3⟩ := rawArgs_of_hyps (qs := qs) (zs := zs) hus.2 h2 (by simpa using hl)
      (fun p hp => hq p (.tail _ hp)) (by simpa using hz) (fun p hp => hs p (.tail _ hp)) hi
      (fun h hm => hh h (.tail _ hm))
    obtain ⟨x, w', hx, ⟨n1, w1, hc1, hw1, hcl⟩, -, -, he1, he2⟩ := hit
    obtain ⟨k, hk, hkT⟩ := hs (q, z) (.head _)
    obtain ⟨fx, hf, -⟩ := classShape_spec hk
    obtain rfl : T = .ADTType q.d [] := hq (T, some q) (.head _) q rfl
    have heq := hh _ (.head _)
    simp only [__smtx_model_eval, hus.1, he1, eval_eq_trV', SmtValue.Boolean.injEq,
      decide_eq_true_eq] at heq
    exact ⟨x :: ms, by simp [he2, a1], .cons (hkT ▸ hasV_field hf hx) a2,
      .read h1 hx ⟨n1, w1, hc1, hw1, hcl.trans heq.symm⟩ a3⟩

/-- `Inox.Rules.lam_model`, of what the terms of the constants of a body need. -/
theorem body_model (hty : LogosTyping) (hS : SigOk D S) {q : LamCode} {c : Id} {C : Ty}
    {xs : List (Id × Ty)} (hnd : (((c, C) :: xs ++ q.binds).map Prod.fst).Nodup)
    (hfr : ∀ p ∈ (c, C) :: xs ++ q.binds, ∀ s' ∈ S, p.1 ≠ s'.name) (heq : q.eq.params = ptys D ((c, C) :: xs))
    (hself : ∀ C', q.ctx.lookup c = some C' → C' = C ∧ q.term D c C = q.code)
    (hb : ∀ z T, (z, T) ∈ q.binds → q.ctx.lookup z = some T) (hterms : paramsB (ptys D q.binds) q.capTerms = true) {M : SmtModel}
    (hw : model_wf M) {tys : List TypeBinding} {vars : List Binding}
    (hE : q.EnvOk D M tys vars) {f : Value} (hf : HasV D f C)
    (hfc : trV D f = __smtx_model_eval M q.code) {ws : List Value}
    (hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs) {us : List SmtTerm}
    (hus : us.map (__smtx_model_eval M) = ws.map (trV D))
    (hpar : paramsB q.eq.params (q.code :: us) = true) :
    ∃ M', model_wf M' ∧ (∀ m, CallsOk G O P D S m M → CallsOk G O P D S m M') ∧
      (∀ bs, bind_all (xs.map Prod.fst) ws = .Ok bs →
        VarsOk D (xs ++ q.ctx) (.Env tys (append_env bs vars)) M') ∧
      (∀ t, noBinder t = true → __smtx_model_eval M (substSmt (q.subst D us) t) =
        __smtx_model_eval M' t) := by
  have hn := hnd
  have hnb : (q.binds.map Prod.fst).Nodup := by
    rw [List.map_append] at hn
    exact (List.nodup_append.mp hn).2.1
  obtain ⟨ks, hk1, hk2, hk3⟩ := hE.caps hb hnb
  have hvs : List.Forall₂ (HasV D) (f :: ws ++ ks) (((c, C) :: xs ++ q.binds).map Prod.snd) := by
    rw [List.map_append]
    exact List.rel_append (.cons hf (List.forall₂_map_right_iff.mpr hxs)) hk1
  obtain ⟨hwf', hcalls, -⟩ := bound_model' (G := G) (O := O) (P := P) hS
    (s := { name := "", params := (c, C) :: xs ++ q.binds, ret := .BooleanType })
    hfr hw hvs
  refine ⟨_, hwf', hcalls, ?_, ?_⟩
  · intro bs hbs y U hy u hu
    simp only [env_vars] at hu
    simp only [__smtx_model_eval]
    rw [lookup_setConsts]
    have hlen : ((c, C) :: xs).length = (f :: ws).length := by
      simpa using hxs.length_eq.symm
    have hzip : ((c, C) :: xs ++ q.binds).zip (f :: ws ++ ks) =
        ((c, C) :: xs).zip (f :: ws) ++ q.binds.zip ks := List.zip_append hlen
    rcases bound_cases hxs y with ⟨T, u', h1, _, h3⟩ | ⟨h1, h2⟩
    · rw [lookup_append_some h1] at hy
      cases hy
      rw [lookup_bind_found vars hbs h3] at hu
      cases hu
      rw [Inox.Rules.bindingOf_zip hn (T := U) (v := u) (by
        rw [hzip]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some h3)))]
    · rw [lookup_append_none h1] at hy
      rw [lookup_bind_not vars hbs h2] at hu
      obtain ⟨v, hv, hm⟩ := hE.val y U hy
      rw [hu] at hv
      cases hv
      by_cases hyc : y = c
      · subst hyc
        obtain ⟨rfl, hself⟩ := hself U hy
        rw [Inox.Rules.bindingOf_zip hn (T := U) (v := f) (by rw [hzip]; simp)]
        rw [hself] at hm
        exact hfc.trans hm
      · by_cases hyb : y ∈ q.binds.map Prod.fst
        · obtain ⟨⟨y', T⟩, hp, rfl⟩ := List.mem_map.mp hyb
          have hT := hb _ _ hp
          rw [hy] at hT
          cases hT
          rw [Inox.Rules.bindingOf_zip hn (T := U) (v := u) (by
            rw [hzip]
            exact List.mem_append_right _ (hk3 _ _ hp u hu))]
        · rw [Inox.Rules.bindingOf_zip_none (by
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or]
            exact ⟨⟨hyc, h2⟩, hyb⟩)]
          have hcl : q.caps.lookup y = none := by
            rw [List.lookup_eq_none_iff]
            intro p hp
            refine bne_iff_ne.mpr fun he => ?_
            exact hyb (List.mem_map.mpr ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp, rfl⟩, he.symm⟩)
          simpa only [LamCode.term, hcl, __smtx_model_eval] using hm
  · intro t ht
    have hp2 := Inox.Rules.paramsB_append hpar hterms
    obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hp2
    rw [LamCode.subst, eval_subst hσ M t ht, bindingValues_bindParams, heq]
    simp only [List.map_append, List.map_cons, hus, hk2, ← hfc]
    rw [show ptys D ((c, C) :: xs) ++ ptys D q.binds = ptys D ((c, C) :: xs ++ q.binds) by
      simp [ptys]]


/-- The variables `zs` of the terms `its` have the values `ms` of these. -/
theorem zs_env {M : SmtModel} {vars : List Binding} : ∀ {zs : List (Id × Ty)} {its : List SmtTerm} {ms : List Value}
    {bz : List Binding}, its.map (__smtx_model_eval M) = ms.map (trV D) →
    List.Forall₂ (HasV D) ms (zs.map Prod.snd) → bind_all (zs.map Prod.fst) ms = .Ok bz → ∀ z,
    (∀ T, zs.lookup z = some T → ∃ t m, ((zs.zip its).map fun p => (p.1.1, p.1.2, p.2)).lookup z = some (T, t) ∧
      lookup_var (append_env bz vars) z = .Ok m ∧ HasV D m T ∧ __smtx_model_eval M t = trV D m) ∧
    (zs.lookup z = none → ((zs.zip its).map fun p => (p.1.1, p.1.2, p.2)).lookup z = none ∧
      lookup_var (append_env bz vars) z = lookup_var vars z)
  | [], its, ms, bz, h1, h2, h3, z => by
    cases h2
    simp only [List.map_nil, bind_all, Result.Ok.injEq] at h3
    subst h3
    simp [append_env]
  | (y, U) :: zs, its, ms, bz, h1, h2, h3, z => by
    cases h2 with
    | @cons m _ ms _ hm hms =>
    cases its with
    | nil => simp at h1
    | cons i its =>
    simp only [List.map_cons, List.cons.injEq] at h1
    rw [List.map_cons, bind_all] at h3
    split at h3 <;> cases h3
    next bz' hbz =>
    obtain ⟨a1, a2⟩ := zs_env (vars := vars) h1.2 hms hbz z
    by_cases hz : z = y
    · subst hz
      refine ⟨fun T hT => ?_, fun h => by simp at h⟩
      simp only [List.lookup_cons_self, Option.some.injEq] at hT
      subst hT
      exact ⟨i, m, by simp, by simp [append_env, lookup_var], hm, h1.1⟩
    · have hb : (z == y) = false := beq_eq_false_iff_ne.mpr hz
      refine ⟨fun T hT => ?_, fun h => ?_⟩
      · simp only [List.lookup_cons, hb] at hT
        obtain ⟨t, m', b1, b2, b3⟩ := a1 T hT
        exact ⟨t, m', by simpa [List.lookup_cons, hb] using b1, by simpa [append_env, lookup_var, hz] using b2, b3⟩
      · simp only [List.lookup_cons, hb] at h
        obtain ⟨b1, b2⟩ := a2 h
        exact ⟨by simpa [List.lookup_cons, hb] using b1, by simpa [append_env, lookup_var, hz] using b2⟩

omit [FunTyping] [FunCodes] in
theorem lookup_none_of_not_mem {α : Type} {z : Id} : ∀ {l : List (Id × α)}, z ∉ l.map Prod.fst → l.lookup z = none
  | [], _ => rfl
  | (y, a) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr h.1]
    exact lookup_none_of_not_mem h.2

omit [FunTyping] [FunCodes] in
theorem lookup_of_mem_nodup {α : Type} {z : Id} {a : α} : ∀ {l : List (Id × α)}, (l.map Prod.fst).Nodup →
    (z, a) ∈ l → l.lookup z = some a
  | (y, b) :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have hz : z ≠ y := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hz]
      exact lookup_of_mem_nodup hn.2 h

omit [FunTyping] [FunCodes] in
theorem lookup_agree {z : Id} : ∀ {ids : List Id} {vs : List Value} {bs vars vars' : List Binding},
    bind_all ids vs = .Ok bs → (z ∉ ids → lookup_var vars z = lookup_var vars' z) →
      lookup_var (append_env bs vars) z = lookup_var (append_env bs vars') z
  | [], vs, bs, _, _, h, hz => by
    cases vs <;> simp only [bind_all, reduceCtorEq, Result.Ok.injEq] at h
    subst h
    exact hz (by simp)
  | y :: ids, vs, bs, _, _, h, hz => by
    cases vs with
    | nil => simp [bind_all] at h
    | cons v vs =>
    rw [bind_all] at h
    split at h <;> cases h
    next bs' hb =>
    simp only [append_env, lookup_var]
    split
    · rfl
    · next hne => exact lookup_agree hb fun h => hz (by simp [h, hne])

omit [FunTyping] [FunCodes] in
/-- Bindings of other names can be made in any order. -/
theorem lookup_swap {xs ys : List Id} {vs ws : List Value} {bs cs vars : List Binding}
    (h1 : bind_all xs vs = .Ok bs) (h2 : bind_all ys ws = .Ok cs) (hd : ∀ z ∈ xs, z ∉ ys) (z : Id) :
    lookup_var (append_env bs (append_env cs vars)) z = lookup_var (append_env cs (append_env bs vars)) z := by
  by_cases hz : z ∈ xs
  · rw [lookup_bind_not _ h2 (hd z hz)]
    exact lookup_agree h1 fun h => absurd hz h
  · rw [lookup_bind_not _ h1 hz]
    exact lookup_agree h2 fun _ => (lookup_bind_not _ h1 hz).symm

/-- **The body of a lambda has the value of the application**, where the arguments that the body reads are the
classes `its`, with the representations of these for its reads. -/
theorem lamReads_run [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {b : LamReads} {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hb : b.Runs G O P D S M)
    (hg : __smtx_model_eval M b.code.guard = .Boolean true) {c0 : Id} {C : Ty} {xs : List (Id × Ty)} {s : Sig}
    (hh : b.Head D S c0 C xs s) {c u : SmtTerm} {us : List SmtTerm} (hhd : smtHead c = b.head D)
    (hargs : smtArgs c = u :: us) (hu : __smtx_model_eval M (.eq b.code.code u) = .Boolean true)
    (hgv : Called G O P D S M c) {its : List (SmtTerm × SmtTerm)}
    (hits : List.Forall₂ (fun q it => ItemOk G O P D q M it) (b.reads.filterMap id) its)
    (hh1 : ∀ h ∈ rawHyps b.reads (us ++ b.capTms D) its, __smtx_model_eval M h = .Boolean true)
    (hcap : paramsB (ptys D (b.at_ (its.map Prod.snd)).binds) (b.at_ (its.map Prod.snd)).capTerms = true)
    (hpar : paramsB b.code.eq.params (b.code.code :: us) = true)
    (hnb : noBinder (tr D S (xs ++ (b.zs ++ b.code.ctx)) b.body) = true) :
    ∃ a, __smtx_model_eval M c = trV D a ∧
      __smtx_model_eval M (substSmt ((b.at_ (its.map Prod.snd)).subst D us)
        (tr D S (xs ++ (b.zs ++ b.code.ctx)) b.body)) = trV D a := by
  obtain ⟨tys, vars, hE, hrun⟩ := hb hg
  obtain ⟨s', hs', us', vs', rfl, hus', hvs', n, a, hres⟩ := hgv
  -- the dispatcher and its arguments
  simp only [smtHead_spine, smtHead, LamReads.head] at hhd
  have hname : s'.name = s.name := (nm_inj (uconst_inj hhd)).trans hh.name.symm
  obtain rfl := sig_eq_of_name hS.nodup hs' hh.mem hname
  simp only [smtArgs_spine, smtArgs, List.nil_append] at hargs
  subst hargs
  rw [hh.tys] at hvs'
  cases hvs' with
  | @cons f _ ws _ hf hws =>
  simp only [List.map_cons, List.cons.injEq] at hus'
  obtain ⟨hfe, hus⟩ := hus'
  have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs := List.forall₂_map_right_iff.mp hws
  have hfc : trV D f = __smtx_model_eval M b.code.code := by
    rw [← hfe]; exact (eval_eq_true_eq hu (by rw [hfe]; exact trV_ne_regLanV D f)).symm
  obtain ⟨cs, hcs, hcT, hce⟩ : ∃ cs, List.Forall₂ (fun p v => lookup_var vars p.1 = .Ok v) b.capd cs ∧
      List.Forall₂ (HasV D) cs (b.capd.map Prod.snd) ∧
      (b.capTms D).map (__smtx_model_eval M) = cs.map (trV D) := by
    have hcd := hh.capd
    unfold LamReads.capTms
    generalize b.capd = l at hcd
    induction l with
    | nil => exact ⟨[], .nil, .nil, rfl⟩
    | cons p l ih =>
      obtain ⟨cs, h1, h2, h3⟩ := ih fun q hq => hcd q (.tail _ hq)
      obtain ⟨v, hv, he⟩ := hE.val _ _ (hcd p (.head _))
      exact ⟨v :: cs, .cons hv h1, .cons (hE.ty _ _ (hcd p (.head _)) v hv) h2, by simp only [List.map_cons, he, h3]⟩
  obtain ⟨ms, hms, hmT, hraw⟩ := rawArgs_of_hyps (us := us ++ b.capTms D) (ws := ws ++ cs)
    (Ts := (xs ++ b.capd).map Prod.snd) (by rw [List.map_append, List.map_append, hus, hce])
    (by rw [List.map_append]; exact List.rel_append hws hcT) hh.reads.1 hh.reads.2 hh.shapes.1 hh.shapes.2 hits hh1
  obtain ⟨bz, hbz⟩ := Inox.Bridge.bind_all_ok (ids := b.zs.map Prod.fst) (vs := ms) (by
    simpa using hmT.length_eq.symm)
  obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok (ids := xs.map Prod.fst) (vs := ws) (by
    simpa using hxs.length_eq.symm)
  obtain ⟨m, a', ha', hta⟩ := hrun c0 C xs s' hh.params hh.mem hh.name hh.tys hh.ret f ws n a hf hfc hxs hres cs
    hcs ms
    hraw hmT bz bs hbz hbs
  have hil : b.zs.length = (its.map Prod.snd).length := by
    rw [hh.shapes.1, hits.length_eq, List.length_map]
  have hbi := LamReads.binds_at hil
  have hZ := fun z => zs_env (vars := vars) (zs := b.zs) (its := its.map Prod.snd) (M := M) (by
    simpa [Function.comp_def] using hms) hmT hbz z
  have hnd := hh.nodup
  have hzn : ∀ p ∈ b.code.binds, p.1 ∉ b.zs.map Prod.fst := fun p hp hz => by
    simp only [List.map_append, List.map_cons] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 _ hz _ (List.mem_map_of_mem hp) rfl
  have hc0 : c0 ∉ b.zs.map Prod.fst := fun hz => by
    simp only [List.map_append, List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd
    exact hnd.1.2.1 hz
  have hterm : ∀ z T, b.zs.lookup z = none → (b.at_ (its.map Prod.snd)).term D z T = b.code.term D z T := by
    intro z T hz
    simp only [LamCode.term, LamReads.at_, List.lookup_append, ((hZ z).2 hz).1, Option.none_or]
  have hE' : (b.at_ (its.map Prod.snd)).EnvOk D M tys (append_env bz vars) := by
    refine ⟨fun z T hz v hv => ?_, fun z T hz => ?_⟩
    all_goals
      change (b.zs ++ b.code.ctx).lookup z = some T at hz
      cases hl : b.zs.lookup z with
      | some U =>
        rw [lookup_append_some hl] at hz
        cases hz
        obtain ⟨t, m', b1, b2, b3, b4⟩ := (hZ z).1 T hl
        first
        | (simp only [env_vars] at hv; rw [b2] at hv; cases hv; exact b3)
        | (refine ⟨m', b2, ?_⟩; simp only [LamCode.term, LamReads.at_, List.lookup_append, b1, Option.some_or]; exact b4)
      | none =>
        rw [lookup_append_none hl] at hz
        first
        | (simp only [env_vars] at hv; rw [((hZ z).2 hl).2] at hv; exact hE.ty z T hz v hv)
        | (rw [hterm z T hl, ((hZ z).2 hl).2]; exact hE.val z T hz)
  obtain ⟨M', hwf', hC', hV', hsub⟩ :=
    body_model (G := G) (O := O) (P := P) hty hS (q := b.at_ (its.map Prod.snd)) (by rw [hbi]; exact hnd)
      (by rw [hbi]; exact hh.fresh) hh.eparams (fun C' hl => by
        change (b.zs ++ b.code.ctx).lookup c0 = some C' at hl
        have hz := lookup_none_of_not_mem hc0
        rw [lookup_append_none hz] at hl
        rw [hterm c0 C hz]
        exact hh.self C' hl) (fun z T hz => by
        rw [hbi] at hz
        change (b.zs ++ b.code.ctx).lookup z = some T
        rcases List.mem_append.mp hz with hz | hz
        · refine lookup_append_some (lookup_of_mem_nodup ?_ hz)
          simp only [List.map_append, List.map_cons] at hnd
          exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
        · rw [lookup_append_none (lookup_none_of_not_mem (hzn _ hz))]
          exact hh.binds z T hz) hcap hw hE' hf hfc hxs hus hpar
  have hsw := fun z => lookup_swap (vars := vars) hbz hbs (fun z hz hx => by
    simp only [List.map_append, List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd
    exact (List.nodup_append.mp hnd.2).2.2 _ hx _ (List.mem_append_left _ hz) rfl) z
  have hEt := envTy_bounds hE'.ty hxs hbs
  have hEt' : EnvTy D (xs ++ (b.at_ (its.map Prod.snd)).ctx) (.Env tys (append_env bz (append_env bs vars))) :=
    fun z T hz v hv => hEt z T hz v (by simp only [env_vars] at hv ⊢; rw [← hsw z]; exact hv)
  obtain ⟨haT, hev⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hh.body _ a'
    hEt' ha'
  refine ⟨a, ?_, ?_⟩
  · rw [eval_spine _ _ _ rfl]
    simp only [List.map_cons, hfe, hus]
    exact Inox.Rules.eval_of_sres hC hh.mem (vs := f :: ws) (by
      rw [hh.tys]; exact .cons hf hws) hres
  · rw [hsub _ hnb, hev _ hwf' (hC' m (hC m)) (fun z T hz v hv => hV' bs hbs z T hz v (by simp only [env_vars] at hv ⊢; rw [← hsw z]; exact hv)), hta haT]

/-- **The equations of the applications of lambdas to values that are built in place hold** in a model of
a solution of the query, where the lambdas run their bodies with any representations of their arguments. -/
theorem lamReadsWith_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} {ts : List SmtTerm} {Bs : List LamReads} {M : SmtModel}
    (hB : ∀ b ∈ Bs, b.Runs G O P D S M)
    (hok : ∀ b ∈ Bs, ∀ q, some q ∈ b.reads → ClassOk G O P D q ∧ ∀ x, Γ.lookup x = some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v (.ADTType q.d []) ∧ ClassOf G O P D q v v)
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    ∀ c ∈ lamReadsWith D S Γ ts Bs J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  dsimp only at hc
  split at hc
  · cases hc
  split at hc
  swap
  · cases hc
  next hsh =>
  simp only [Bool.and_eq_true] at hsh
  obtain ⟨⟨hD, hhd⟩, hnb⟩ := hsh
  obtain ⟨c0, C, xs, s, hh⟩ := LamReads.head_of_headB (dataOk_of_check hD) (foData_of_check hD) hhd
  obtain ⟨⟨g, c'⟩, hq, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hq, hh0⟩ := List.mem_filter.mp hq
  obtain ⟨its, hits, hc⟩ := List.mem_filterMap.mp hc
  have hits := mem_choices hits
  rw [List.forall₂_map_left_iff] at hits
  have hits := Inox.Bridge.forall₂_imp_mem hits fun q hq it h =>
    itemsOf_ok hty (hok b hb q (by simpa using hq)).1 (hok b hb q (by simpa using hq)).2 hw hC hV it
      (List.mem_eraseDups.mp h)
  rw [hh.params] at hnb hc
  unfold lamReadsClause at hc
  split at hc
  swap
  · cases hc
  next u us hargs =>
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next hchk =>
  cases hc
  simp only [Bool.and_eq_true, List.all_cons, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hcap, hpar⟩, het, hgt, hgt', hut, hht⟩ := hchk
  refine impsOf_true hty hw het (fun h hh => ?_) fun hh1 => ?_
  · rcases List.mem_cons.mp hh with rfl | hh
    · exact hgt
    rcases List.mem_cons.mp hh with rfl | hh
    · exact hgt'
    rcases List.mem_cons.mp hh with rfl | hh
    · exact hut
    · exact hht h hh
  obtain ⟨a, h1, h2⟩ := lamReads_run hO hty hS hP hw hC (hB b hb) (hh1 _ (.tail _ (.head _))) hh
    (of_decide_eq_true hh0) hargs (hh1 _ (.tail _ (.tail _ (.head _)))) (hJ _ hq (hh1 _ (.head _))) hits
    (fun h hm => hh1 h (.tail _ (.tail _ (.tail _ hm)))) hcap hpar hnb
  exact Inox.Rules.eval_eq_of_eq (h1.trans h2.symm)

end Sound

end Inox.Certify
