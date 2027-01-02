/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamCheck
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
# What the code of a lambda means

The query knows a lambda by a term, its code: a variable of the query for a lambda that the query
creates, and a term over the arguments of an instance for a lambda that the body of a function
creates. The certificate gives the equation of the applications of the lambda, of its dispatcher
at the code and the parameters, whose right side is the body.

What the rules about lambdas need of a code is how its applications evaluate, not which value has
it (`LamCode.Runs`): where the application of a function value with that code to arguments of the
types of the parameters gives a value, the body gives the same value of Logos, in an environment
where the variables that the lambda captures have the values of their terms. An application is a
result of the dispatcher (`SRes`), so this doesn't depend on how the function values are read. It
covers

- the closure of the lambda, where the dispatcher applies function values;
- the closure that applies a code through a function of the graph (`Inox.Lowered.mkClo`), which
  the link gives a lambda of the input;
- the integer that is the code, where the dispatcher is a function on integers that the graph
  answers.

That evaluation gives equal values to function values with one code is part of what the bridge
asks of a dispatcher (`AppSig`), so nothing more is asked of the graph.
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

/-! ## Codes of lambdas -/

/-- A lambda that the query knows by the term `code`: under `guard`, `code` is the code of the
lambda of the equation `eq`, whose body reads the variables of the context `ctx`. The variables
that it captures are the constants of the query of their names, except those of `caps`, which are
the terms that `caps` gives: the arguments of an instance, for the parameters of the function
whose body creates the lambda. -/
structure LamCode where
  guard : SmtTerm
  ctx : List (Id × Ty)
  caps : List (Id × Ty × SmtTerm)
  code : SmtTerm
  eq : Equation

namespace LamCode

/-- The variables of `caps`, with their types. -/
def binds (q : LamCode) : List (Id × Ty) := q.caps.map fun p => (p.1, p.2.1)

/-- The terms of `caps`. -/
def capTerms (q : LamCode) : List SmtTerm := q.caps.map fun p => p.2.2

/-- The term of the variable `z` of type `T` that the lambda captures. -/
def term (q : LamCode) (D : List Data) (z : Id) (T : Ty) : SmtTerm :=
  match q.caps.lookup z with
  | some (_, u) => u
  | none => .UConst (nm z) (trT D T)

/-- The terms for the constants of the body of the lambda at the arguments `us`: its code, the
arguments and the terms of the variables that it captures. -/
def subst (q : LamCode) (D : List Data) (us : List SmtTerm) :
    List (native_String × SmtType × SmtTerm) :=
  bindParams (q.eq.params ++ ptys D q.binds) (q.code :: us ++ q.capTerms)

/-- The application of the dispatcher of the lambda to the terms `us`. -/
def call (q : LamCode) (D : List Data) (us : List SmtTerm) : SmtTerm :=
  spine (.UConst (nm (sigOf q.eq).name) ((sigOf q.eq).toDef D).ty) us

end LamCode

/-- What the equation of the lambda of `q` states, as the check of `lamCodeB` decides it: `s` is
its dispatcher, whose first parameter `c` of type `C` is the code of the lambda and whose others
`xs` are the parameters of the lambda, and the body is of its fragment. -/
structure LamHead (D : List Data) (S : List Sig) (q : LamCode) (c : Id) (C : Ty)
    (xs : List (Id × Ty)) (s : Sig) : Prop where
  params : (sigOf q.eq).params = (c, C) :: xs
  mem : s ∈ S
  name : s.name = (sigOf q.eq).name
  tys : s.params.map Prod.snd = C :: xs.map Prod.snd
  ret : s.ret = (sigOf q.eq).ret
  nodup : (((c, C) :: xs ++ q.binds).map Prod.fst).Nodup
  fresh : ∀ p ∈ (c, C) :: xs ++ q.binds, ∀ s' ∈ S, p.1 ≠ s'.name
  body : HasTy D S (xs ++ q.ctx) (bodyOf q.eq) (sigOf q.eq).ret
  eparams : q.eq.params = ptys D ((c, C) :: xs)
  self : ∀ C', q.ctx.lookup c = some C' → C' = C ∧ q.term D c C = q.code
  binds : ∀ z T, (z, T) ∈ q.binds → q.ctx.lookup z = some T
  terms : paramsB (ptys D q.binds) q.capTerms = true

/-- Whether the equation of the lambda of `q` is of the body that `LamHead` asks. -/
def lamCodeB (D : List Data) (S : List Sig) (q : LamCode) : Bool :=
  match (sigOf q.eq).params with
  | (c, C) :: xs =>
    (match q.ctx.lookup c with
      | some C' => tyEqB D C' C && decide (q.term D c C = q.code)
      | none => true) &&
    (S.any fun s => decide (s.name = (sigOf q.eq).name) &&
      tysEqB D (s.params.map Prod.snd) (C :: xs.map Prod.snd) &&
      tyEqB D s.ret (sigOf q.eq).ret) &&
    decide (((c, C) :: xs ++ q.binds).map Prod.fst).Nodup &&
    (((c, C) :: xs ++ q.binds).all fun p => S.all fun s' => p.1 != s'.name) &&
    (kind D (sigOf q.eq).ret).isSome &&
    decide (infer D S (xs ++ q.ctx) (bodyOf q.eq) = kind D (sigOf q.eq).ret) &&
    decide (q.eq.params = ptys D ((c, C) :: xs)) &&
    (q.binds.all fun p => match q.ctx.lookup p.1 with
      | some T => tyEqB D T p.2
      | none => false) &&
    paramsB (ptys D q.binds) q.capTerms
  | [] => false

theorem lamHead_of_lamCodeB {D : List Data} (hD : DataOk D) (hF : FoData D) {S : List Sig}
    {q : LamCode} (h : lamCodeB D S q = true) : ∃ c C xs s, LamHead D S q c C xs s := by
  unfold lamCodeB at h
  split at h
  · next c C xs hps =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hself, s, hs, ⟨hn, hp⟩, hr⟩, hnd⟩, hfr⟩, hk⟩, hi⟩, hpe⟩, hb⟩, ht⟩ := h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    rw [hk] at hi
    have hty := infer_sound hD hF S (xs ++ q.ctx) _ k hi
    rw [← kind_spec hk] at hty
    refine ⟨c, C, xs, s, hps, hs, hn, tysEqB_eq hp, tyEqB_eq hr, hnd, hfr, hty, hpe, ?_, ?_, ht⟩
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
  · cases h

/-! ## The values of the parameters and of the captured variables -/

section Binds
variable [FunTyping] [FunCodes] {D : List Data}

theorem bindingOf_zip : ∀ {ps : List (Id × Ty)} {vs : List Value} {x : Id} {T : Ty} {v : Value},
    (ps.map Prod.fst).Nodup → ((x, T), v) ∈ ps.zip vs →
    bindingOf (bindValues (ptys D ps) (vs.map (trV D))) (nm x) (trT D T) =
      some (nm x, trT D T, trV D v)
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | (y, U) :: ps, w :: vs, x, T, v, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · simp [bindingOf, bindValues, ptys]
    · have hyx : nm y ≠ nm x := fun e => hn.1 (nm_inj e ▸
        List.mem_map_of_mem (f := Prod.fst) (List.of_mem_zip h).1)
      have ih := bindingOf_zip hn.2 h
      simp only [bindingOf, bindValues, ptys, List.map_cons, List.zipWith_cons_cons,
        List.find?_cons, beq_eq_false_iff_ne.mpr hyx, Bool.false_and] at ih ⊢
      exact ih

theorem bindingOf_zip_none {ps : List (Id × Ty)} {vs : List Value} {x : Id}
    (h : x ∉ ps.map Prod.fst) (T : SmtType) :
    bindingOf (bindValues (ptys D ps) (vs.map (trV D))) (nm x) T = none := by
  unfold bindingOf
  apply List.find?_eq_none.mpr
  intro e he hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hm := mem_bindValues he
  simp only [ptys, List.mem_map] at hm
  obtain ⟨p, hp, hpe⟩ := hm
  exact h (List.mem_map.mpr ⟨p, hp, nm_inj ((congrArg Prod.fst hpe).trans hc.1)⟩)

theorem paramsB_append : ∀ {ps qs : List (native_String × SmtType)} {us ws : List SmtTerm},
    paramsB ps us = true → paramsB qs ws = true → paramsB (ps ++ qs) (us ++ ws) = true
  | [], _, [], _, _, h => h
  | [], _, _ :: _, _, h, _ => by simp [paramsB] at h
  | _ :: _, _, [], _, h, _ => by simp [paramsB] at h
  | _ :: _, _, _ :: _, _, h, h' => by
    simp only [paramsB, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, paramsB_append h.2 h'⟩

end Binds

/-! ## What the applications of a code evaluate to -/

section Meaning
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- An environment of the lambda of `q`: its variables have values of their types, which are the
values of their terms in `M`. -/
structure LamCode.EnvOk (D : List Data) (q : LamCode) (M : SmtModel) (tys : List TypeBinding)
    (vars : List Binding) : Prop where
  ty : EnvTy D q.ctx (.Env tys vars)
  val : ∀ z T, q.ctx.lookup z = some T → ∃ v, lookup_var vars z = .Ok v ∧
    __smtx_model_eval M (q.term D z T) = trV D v

/-- Values of the types of the parameters `xs` that are the same values of Logos as `ws`, bound to
the parameters by `bs`. -/
structure ArgsAs (D : List Data) (xs : List (Id × Ty)) (ws ws' : List Value) (bs : List Binding) :
    Prop where
  ty : List.Forall₂ (fun u p => HasV D u p.2) ws' xs
  same : ws'.map (trV D) = ws.map (trV D)
  bind : bind_all (xs.map Prod.fst) ws' = .Ok bs

/-- Where an application of a function value whose code is that of `q` to arguments `ws` of the
types of the parameters gives a value, the body of the lambda gives that value of Logos, at `ws`
or at other arguments that are the same values of Logos: a set of the input has its elements in
some order, and its value in Logos doesn't. -/
def LamCode.RunsIn (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (q : LamCode) (M : SmtModel) (tys : List TypeBinding) (vars : List Binding) : Prop :=
  ∀ c C xs s, LamHead D S q c C xs s → ∀ f ws n a, HasV D f C →
    trV D f = __smtx_model_eval M q.code → List.Forall₂ (fun u p => HasV D u p.2) ws xs →
    SRes G O P n s (f :: ws) a → ∃ ws' bs m a', ArgsAs D xs ws ws' bs ∧
      feval G O P m (.Env tys (append_env bs vars)) (bodyOf q.eq) = .Ok a' ∧ trV D a' = trV D a

/-- **The meaning of the code of a lambda.** Under the guard of `q`, its applications that give a
value evaluate its body (`RunsIn`) in an environment of the lambda. -/
def LamCode.Runs (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (q : LamCode) (M : SmtModel) : Prop :=
  __smtx_model_eval M q.guard = SmtValue.Boolean true →
    ∃ tys vars, q.EnvOk D M tys vars ∧ q.RunsIn G O P D S M tys vars

/-- **The failures of the applications of a lambda.** Under the guard of `q`, a function value
with its code gives no value at arguments of the types of the parameters of which `Q` holds exactly
where the body gives none, in an environment of the lambda. -/
def LamCode.FailsOn (Q : List Value → Prop) (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (q : LamCode) (M : SmtModel) : Prop :=
  __smtx_model_eval M q.guard = SmtValue.Boolean true →
    ∃ vars, q.EnvOk D M [] vars ∧ ∀ c C xs s, LamHead D S q c C xs s →
      ∃ f, HasV D f C ∧ trV D f = __smtx_model_eval M q.code ∧ ∀ ws,
        List.Forall₂ (fun u p => HasV D u p.2) ws xs → Q ws → ∃ ws' bs, ArgsAs D xs ws ws' bs ∧
        (Fails G O P f ws ↔
          ∀ k v, feval G O P k (.Env [] (append_env bs vars)) (bodyOf q.eq) ≠ .Ok v)

/-- `LamCode.FailsOn` at all arguments of the types of the parameters. -/
abbrev LamCode.FailsAs : Graph → Oracle → Program → List Data → List Sig → LamCode → SmtModel → Prop :=
  LamCode.FailsOn fun _ => True

theorem LamCode.FailsOn.mono {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {q : LamCode} {M : SmtModel} {Q Q' : List Value → Prop} (h : LamCode.FailsOn Q G O P D S q M)
    (hQ : ∀ ws, Q' ws → Q ws) : LamCode.FailsOn Q' G O P D S q M := fun hg =>
  let ⟨vars, hE, h⟩ := h hg
  ⟨vars, hE, fun c C xs s hh =>
    let ⟨f, hf, hc, h⟩ := h c C xs s hh
    ⟨f, hf, hc, fun ws hws hq => h ws hws (hQ ws hq)⟩⟩

/-- **The applications of a lambda that have values.** Under the guard of `q`, a function value with
its code has a value, by each dispatcher that `ok` accepts, at arguments of the types of the parameters
of which `Q` holds where the body has one, in an environment of the lambda. -/
def LamCode.ValuesOn (q : LamCode) (ok : Sig → Bool) (Q : List Value → Prop) (G : Graph) (O : Oracle)
    (P : Program) (D : List Data) (S : List Sig) (M : SmtModel) : Prop :=
  __smtx_model_eval M q.guard = SmtValue.Boolean true →
    ∃ vars, q.EnvOk D M [] vars ∧ ∀ c C xs s, LamHead D S q c C xs s → ok s = true →
      ∃ f, HasV D f C ∧ trV D f = __smtx_model_eval M q.code ∧ ∀ ws,
        List.Forall₂ (fun u p => HasV D u p.2) ws xs → Q ws → ∃ ws' bs, ArgsAs D xs ws ws' bs ∧
        ∀ k v, feval G O P k (.Env [] (append_env bs vars)) (bodyOf q.eq) = .Ok v →
          ∃ n a, SRes G O P n s (f :: ws) a

/-- The applications of function values run the lambdas that fail where their bodies do. -/
theorem LamCode.FailsOn.values {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {q : LamCode} {M : SmtModel} {Q : List Value → Prop} (h : LamCode.FailsOn Q G O P D S q M) :
    q.ValuesOn (·.app) Q G O P D S M := fun hg => by
  obtain ⟨vars, hE, h⟩ := h hg
  refine ⟨vars, hE, fun c C xs s hh hs => ?_⟩
  obtain ⟨f, hf, hfc, h⟩ := h c C xs s hh
  refine ⟨f, hf, hfc, fun ws hws hQ => ?_⟩
  obtain ⟨ws', bs, hw', hiff⟩ := h ws hws hQ
  refine ⟨ws', bs, hw', fun k v hv => ?_⟩
  have hnf : ¬ Fails G O P f ws := fun h => hiff.mp h k v hv
  simp only [Fails, ne_eq, not_forall, Classical.not_not] at hnf
  obtain ⟨m, x, hx⟩ := hnf
  exact ⟨m, x, .inr ⟨hs, f, ws, rfl, hx⟩⟩

/-- The values of the variables of `caps`, in an environment of the lambda. -/
theorem LamCode.EnvOk.caps {q : LamCode} {M : SmtModel} {tys : List TypeBinding}
    {vars : List Binding} (h : q.EnvOk D M tys vars)
    (hb : ∀ z T, (z, T) ∈ q.binds → q.ctx.lookup z = some T)
    (hn : (q.binds.map Prod.fst).Nodup) :
    ∃ ks, List.Forall₂ (HasV D) ks (q.binds.map Prod.snd) ∧
      q.capTerms.map (__smtx_model_eval M) = ks.map (trV D) ∧
      ∀ z T, (z, T) ∈ q.binds → ∀ v, lookup_var vars z = .Ok v → ((z, T), v) ∈ q.binds.zip ks := by
  have hval : ∀ p ∈ q.caps, ∃ v, lookup_var vars p.1 = .Ok v ∧ HasV D v p.2.1 ∧
      __smtx_model_eval M p.2.2 = trV D v := by
    intro p hp
    have hz : q.ctx.lookup p.1 = some p.2.1 := hb _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    obtain ⟨v, hv, hm⟩ := h.val _ _ hz
    have hl : q.caps.lookup p.1 = some p.2 := by
      clear hm hv hz hb
      unfold LamCode.binds at hn
      generalize q.caps = cs at hn hp
      induction cs with
      | nil => cases hp
      | cons a cs ih =>
        simp only [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.mp hp with rfl | hp'
        · simp [List.lookup]
        · have hne : (p.1 == a.1) = false := beq_eq_false_iff_ne.mpr fun e => hn.1 (by
            rw [← e]
            exact List.mem_map.mpr ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp', rfl⟩, rfl⟩)
          obtain ⟨a1, a2⟩ := a
          simp only [List.lookup, hne]
          exact ih hn.2 hp'
    refine ⟨v, hv, h.ty _ _ hz v hv, ?_⟩
    simpa only [LamCode.term, hl] using hm
  unfold LamCode.binds LamCode.capTerms
  generalize q.caps = cs at hval
  induction cs with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | cons a cs ih =>
    obtain ⟨ks, h1, h2, h3⟩ := ih fun p hp => hval p (List.mem_cons_of_mem _ hp)
    obtain ⟨v, hv, hvT, hm⟩ := hval a List.mem_cons_self
    refine ⟨v :: ks, .cons hvT h1, by simp only [List.map_cons, hm, h2], fun z T hz w hw => ?_⟩
    simp only [List.map_cons, List.mem_cons, Prod.mk.injEq, List.zip_cons_cons] at hz ⊢
    rcases hz with ⟨rfl, rfl⟩ | hz
    · rw [hv] at hw
      cases hw
      exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
    · exact .inr (h3 z T hz w hw)

/-- **The model of the body of a lambda.** At arguments `us` whose values are those of the values
`ws` of the types of the parameters, the body with the terms of its constants in place
(`LamCode.subst`) has the value of the body in a model where the calls agree still, and where the
parameters are `ws` and the captured variables have their values. -/
theorem lam_model (hty : LogosTyping) (hS : SigOk D S) {q : LamCode} {c : Id} {C : Ty}
    {xs : List (Id × Ty)} {s : Sig} (hh : LamHead D S q c C xs s) {M : SmtModel}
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
  have hn := hh.nodup
  have hnb : (q.binds.map Prod.fst).Nodup := by
    rw [List.map_append] at hn
    exact (List.nodup_append.mp hn).2.1
  obtain ⟨ks, hk1, hk2, hk3⟩ := hE.caps hh.binds hnb
  have hvs : List.Forall₂ (HasV D) (f :: ws ++ ks) (((c, C) :: xs ++ q.binds).map Prod.snd) := by
    rw [List.map_append]
    exact List.rel_append (.cons hf (List.forall₂_map_right_iff.mpr hxs)) hk1
  obtain ⟨hwf', hcalls, -⟩ := bound_model' (G := G) (O := O) (P := P) hS
    (s := { name := "", params := (c, C) :: xs ++ q.binds, ret := .BooleanType })
    hh.fresh hw hvs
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
      rw [bindingOf_zip hn (T := U) (v := u) (by
        rw [hzip]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_of_find?_eq_some h3)))]
    · rw [lookup_append_none h1] at hy
      rw [lookup_bind_not vars hbs h2] at hu
      obtain ⟨v, hv, hm⟩ := hE.val y U hy
      rw [hu] at hv
      cases hv
      by_cases hyc : y = c
      · subst hyc
        obtain ⟨rfl, hself⟩ := hh.self U hy
        rw [bindingOf_zip hn (T := U) (v := f) (by rw [hzip]; simp)]
        rw [hself] at hm
        exact hfc.trans hm
      · by_cases hyb : y ∈ q.binds.map Prod.fst
        · obtain ⟨⟨y', T⟩, hp, rfl⟩ := List.mem_map.mp hyb
          have hT := hh.binds _ _ hp
          rw [hy] at hT
          cases hT
          rw [bindingOf_zip hn (T := U) (v := u) (by
            rw [hzip]
            exact List.mem_append_right _ (hk3 _ _ hp u hu))]
        · rw [bindingOf_zip_none (by
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or]
            exact ⟨⟨hyc, h2⟩, hyb⟩)]
          have hcl : q.caps.lookup y = none := by
            rw [List.lookup_eq_none_iff]
            intro p hp
            refine bne_iff_ne.mpr fun he => ?_
            exact hyb (List.mem_map.mpr ⟨(p.1, p.2.1), List.mem_map.mpr ⟨p, hp, rfl⟩, he.symm⟩)
          simpa only [LamCode.term, hcl, __smtx_model_eval] using hm
  · intro t ht
    have hp2 := paramsB_append hpar hh.terms
    obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hp2
    rw [LamCode.subst, eval_subst hσ M t ht, bindingValues_bindParams, hh.eparams]
    simp only [List.map_append, List.map_cons, hus, hk2, ← hfc]
    rw [show ptys D ((c, C) :: xs) ++ ptys D q.binds = ptys D ((c, C) :: xs ++ q.binds) by
      simp [ptys]]

/-! ## The rules, from the meaning -/

/-- A result of a function is of its type of results. -/
theorem sres_hasV [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} (hs : s ∈ S) {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {n : Int} {a : Value}
    (h : SRes G O P n s vs a) : HasV D a s.ret := by
  rcases h with ⟨hp, h⟩ | ⟨ha, f, xs, rfl, h⟩
  · exact (call_ty' hO hty hS hP n).1 s hs hp _ _ _ hvs h
  · exact (call_ty' hO hty hS hP n).2.1 s hs ha _ _ _ hvs h

theorem LamHead.ty_eq {q : LamCode} {c : Id} {C : Ty} {xs : List (Id × Ty)} {s : Sig}
    (hh : LamHead D S q c C xs s) :
    SmtTerm.UConst (nm (sigOf q.eq).name) ((sigOf q.eq).toDef D).ty =
      .UConst (nm s.name) (s.toDef D).ty := by
  rw [hh.name, toDef_ty_eq (s := s) (s' := sigOf q.eq) (by rw [hh.tys, hh.params]; rfl) hh.ret]

/-- The application of the dispatcher of a lambda to its code that gives a value: that of a
function value with the code, to values of the types of the parameters. -/
theorem called_lam (hS : SigOk D S) {q : LamCode} {c : Id} {C : Ty} {xs : List (Id × Ty)}
    {s : Sig} (hh : LamHead D S q c C xs s) {M : SmtModel} {us : List SmtTerm}
    (h : Called G O P D S M (q.call D (q.code :: us))) :
    ∃ f ws n a, HasV D f C ∧ trV D f = __smtx_model_eval M q.code ∧
      us.map (__smtx_model_eval M) = ws.map (trV D) ∧
      List.Forall₂ (fun u p => HasV D u p.2) ws xs ∧
      SRes G O P n s (f :: ws) a := by
  obtain ⟨s', hs', us', vs', hsp, hus', hvs', n, a, hres⟩ := h
  unfold LamCode.call at hsp
  rw [hh.ty_eq] at hsp
  have hargs : us' = q.code :: us := by
    have := congrArg smtArgs hsp
    rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at this
    exact this.symm
  have hname : s.name = s'.name := by
    have := congrArg smtHead hsp
    rw [smtHead_uconst_spine, smtHead_uconst_spine] at this
    exact nm_inj (uconst_inj this)
  have hss := sig_eq_of_name hS.nodup hh.mem hs' hname
  subst hss
  subst hargs
  rw [hh.tys] at hvs'
  cases hvs' with
  | cons hf hws =>
    next f ws =>
    simp only [List.map_cons, List.cons.injEq] at hus'
    have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs := List.forall₂_map_right_iff.mp hws
    exact ⟨f, ws, n, a, hf, hus'.1.symm, hus'.2, hxs, hres⟩

/-- **Unfold, of the application of a lambda.** Where the application of the dispatcher of the
lambda of `q` to its code and the terms `us` gives a value (`Called`), it has the value of the
body with the terms of its constants in place (`LamCode.subst`). -/
theorem lamCode_unfold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {q : LamCode} {c : Id} {C : Ty} {xs : List (Id × Ty)} {s : Sig}
    (hh : LamHead D S q c C xs s) (hq : q.Runs G O P D S M)
    (hg : __smtx_model_eval M q.guard = SmtValue.Boolean true) {us : List SmtTerm}
    (hpar : paramsB q.eq.params (q.code :: us) = true)
    (hnb : noBinder (tr D S (xs ++ q.ctx) (bodyOf q.eq)) = true)
    (hcalled : Called G O P D S M (q.call D (q.code :: us))) :
    ∃ a, __smtx_model_eval M (q.call D (q.code :: us)) = trV D a ∧
      __smtx_model_eval M (substSmt (q.subst D us) (tr D S (xs ++ q.ctx) (bodyOf q.eq))) =
        trV D a := by
  obtain ⟨tys, vars, hE, hrun⟩ := hq hg
  obtain ⟨f, ws, n, a, hf, hfc, hus, hxs, hres⟩ := called_lam hS hh hcalled
  obtain ⟨ws', bs, m, a', hw', ha', hta⟩ := hrun c C xs s hh f ws n a hf hfc hxs hres
  obtain ⟨M', hwf', hC', hV', hsub⟩ :=
    lam_model (G := G) (O := O) (P := P) hty hS hh hw hE hf hfc hw'.ty (hus.trans hw'.same.symm) hpar
  obtain ⟨-, hev⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hh.body _ a'
    (envTy_bounds hE.ty hw'.ty hw'.bind) ha'
  refine ⟨a, ?_, ?_⟩
  · rw [LamCode.call, hh.ty_eq, eval_spine _ _ _ rfl]
    simp only [List.map_cons]
    rw [← hfc, hus]
    exact eval_of_sres hC hh.mem (vs := f :: ws)
      (by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hxs)) hres
  · rw [hsub _ hnb, hev _ hwf' (hC' m (hC m)) (hV' bs hw'.bind), hta]

/-- **The assumptions of the application of a lambda.** Where the application of the dispatcher
of the lambda of `q` to its code and the terms `us` gives a value, each assumption that the
evaluation of the body goes through, with the terms of its constants in place and under literals
`K` that have their values, holds: a precondition, an `Assume` of the body, or a divisor that
isn't zero. -/
theorem lamCode_assumed [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {q : LamCode} {c : Id} {C : Ty} {xs : List (Id × Ty)} {s : Sig}
    (hh : LamHead D S q c C xs s) (hq : q.Runs G O P D S M)
    (hg : __smtx_model_eval M q.guard = SmtValue.Boolean true) {us : List SmtTerm}
    (hpar : paramsB q.eq.params (q.code :: us) = true)
    (hcalled : Called G O P D S M (q.call D (q.code :: us)))
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {ψ : SmtTerm}
    (hr : assumesW D S (xs ++ q.ctx) (substSmt (q.subst D us)) K ψ (bodyOf q.eq) = true)
    (hnbψ : noBinder ψ = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  obtain ⟨tys, vars, hE, hrun⟩ := hq hg
  obtain ⟨f, ws, n, a, hf, hfc, hus, hxs, hres⟩ := called_lam hS hh hcalled
  obtain ⟨ws', bs, m, a', hw', ha', -⟩ := hrun c C xs s hh f ws n a hf hfc hxs hres
  obtain ⟨M', hwf', hC', hV', hsub⟩ :=
    lam_model (G := G) (O := O) (P := P) hty hS hh hw hE hf hfc hw'.ty (hus.trans hw'.same.symm) hpar
  have hT : Through D S (xs ++ q.ctx) (substSmt (q.subst D us)) M M' := fun e' T' h' =>
    hsub _ (noBinder_tr h')
  obtain h | ⟨x, T, q', _, _, _, rfl, _⟩ | ⟨ps, q', hl, _, _, _, _, rfl, _⟩ :=
    holds_of_assumesW hO hty hS hP.data (call_ty' hO hty hS hP m) hh.body _ a'
      (envTy_bounds hE.ty hw'.ty hw'.bind) ha' _ hwf' (hC' m (hC m)) (hV' bs hw'.bind) M _ hw hT K hK ψ hr
  · exact h.2
  · simp [tr, exs, ptys, paramPairs, substSmt, noBinder] at hnbψ
  · match ps, hl with
    | _ :: _ :: _, _ => simp [tr, exs, ptys, paramPairs, paramPairs_map, substSmt, noBinder] at hnbψ

/-- The term that says where the application of the variable `c` of `Γ` to `ts` has no value: the
application of a function of the failures of the applications of its type (`FailSig`). -/
def failApp (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (c : Id) (ts : List SmtTerm) :
    Option SmtTerm :=
  match Γ.lookup c with
  | some (.FunctionType As B) =>
    (S.find? fun s => s.fail && tysEqB D (s.params.map Prod.snd) (.FunctionType As B :: As)).map
      fun s => spine (.UConst (nm s.name) (s.toDef D).ty) (.UConst (nm c) (trT D (.FunctionType As B)) :: ts)
  | _ => none

theorem failApp_spec {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hC : ∀ n, CallsOk G O P D S n M) (hE : EnvTy D Γ env) (hV : VarsOk D Γ env M)
    (hval : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) :
    AppSpec G O P D (failApp D S Γ) Γ env M := by
  intro c As B ts vs t hc hvs hts ht
  unfold failApp at ht
  rw [hc] at ht
  simp only [Option.map_eq_some_iff] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  have hp := List.find?_some hs
  simp only [Bool.and_eq_true] at hp
  obtain ⟨w, hwv⟩ := hval c _ hc
  have h := (hC 0).2.2.1 s (List.mem_of_find?_eq_some hs) hp.1 w vs
    (by rw [tysEqB_eq hp.2]; exact .cons (hE _ _ hc w hwv) hvs)
  refine ⟨decide (Fails G O P w vs), ?_, ?_⟩
  · rw [eval_spine _ _ _ rfl]
    simp only [List.map_cons]
    rw [hV _ _ hc w hwv, hts]
    exact h
  · rw [decide_eq_false_iff_not]
    unfold Fails
    constructor
    · intro hf
      simp only [ne_eq, not_forall, Classical.not_not] at hf
      obtain ⟨n, a, ha⟩ := hf
      exact ⟨n, w, a, hwv, ha⟩
    · rintro ⟨n, w', a, hw', ha⟩ hf
      rw [hwv] at hw'
      cases hw'
      exact hf n a ha

/-- **DispatchFailure, of a lambda.** The function `sF` of the failures of the applications of the
dispatcher of the lambda of `q`, at its code and at terms `us` whose values are of the types of
the parameters, is the term of the failure of the body with the terms of its constants in place:
an application dispatched to the lambda evaluates its body, so it fails exactly where the body
does. -/
theorem lamCode_fails [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {q : LamCode} {c : Id} {C : Ty} {xs : List (Id × Ty)} {s : Sig}
    (hh : LamHead D S q c C xs s) {Q : List Value → Prop} (hq : LamCode.FailsOn Q G O P D S q M)
    (hg : __smtx_model_eval M q.guard = SmtValue.Boolean true) {us : List SmtTerm}
    (hpar : paramsB q.eq.params (q.code :: us) = true) {sF : Sig} (hsF : sF ∈ S)
    (hfail : sF.fail = true) (htys : sF.params.map Prod.snd = C :: xs.map Prod.snd)
    {ws : List Value} (hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs) (hQ : Q ws)
    (hus : us.map (__smtx_model_eval M) = ws.map (trV D))
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) {ft : SmtTerm}
    (hft : failT D S call (failApp D S (xs ++ q.ctx)) (xs ++ q.ctx) (bodyOf q.eq) = some ft)
    (hnb : noBinder ft = true) :
    ∃ b, __smtx_model_eval M (spine (.UConst (nm sF.name) (sF.toDef D).ty) (q.code :: us)) =
        .Boolean b ∧ __smtx_model_eval M (substSmt (q.subst D us) ft) = .Boolean b := by
  obtain ⟨vars, hE, hf0⟩ := hq hg
  obtain ⟨f, hf, hfc, hiff⟩ := hf0 c C xs s hh
  obtain ⟨ws', bs, hw', hiff⟩ := hiff ws hxs hQ
  obtain ⟨M', hwf', hC', hV', hsub⟩ :=
    lam_model (G := G) (O := O) (P := P) hty hS hh hw hE hf hfc hw'.ty (hus.trans hw'.same.symm) hpar
  have hEb := envTy_bounds hE.ty hw'.ty hw'.bind
  have htot : ∀ x T, (xs ++ q.ctx).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env [] (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hw'.ty x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hw'.bind h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hw'.bind h2]
      obtain ⟨v, hv, -⟩ := hE.val x T hx
      exact ⟨v, hv⟩
  have hCM := fun m => hC' m (hC m)
  obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hh.body hEb htot hwf' hCM (hV' bs hw'.bind)
    (failApp_spec hCM hEb (hV' bs hw'.bind) htot) hft
  refine ⟨b', ?_, by rw [hsub _ hnb, hb']⟩
  have h := (hC 0).2.2.1 sF hsF hfail f ws
    (by rw [htys]; exact .cons hf (List.forall₂_map_right_iff.mpr hxs))
  rw [eval_spine _ _ _ rfl]
  simp only [List.map_cons]
  rw [← hfc, hus]
  simp only [List.map_cons] at h
  rw [h, SmtValue.Boolean.injEq]
  have hv : Val G O P (.Env [] (append_env bs vars)) (bodyOf q.eq) ↔ ¬ Fails G O P f ws := by
    rw [hiff]
    simp only [ne_eq, not_forall, Classical.not_not]
    rfl
  by_cases hF : Fails G O P f ws
  · rw [decide_eq_true hF]
    cases b' with
    | true => rfl
    | false => exact absurd hF (hv.mp (hbf.mp rfl))
  · rw [decide_eq_false hF, hbf.mpr (hv.mpr hF)]

/-! ## The equality of lambdas -/

/-- The lambdas of `q1` and `q2` are of one dispatcher, with the parameters `xs` and one body, and
capture variables of the same types. -/
structure LamTwin (D : List Data) (S : List Sig) (q1 q2 : LamCode) (xs : List (Id × Ty)) : Prop where
  head : ∃ c1 c2 C s, LamHead D S q1 c1 C xs s ∧ LamHead D S q2 c2 C xs s
  body : bodyOf q1.eq = bodyOf q2.eq
  ctx : ∀ z ∈ lamFVs xs (bodyOf q1.eq), ∃ T, q1.ctx.lookup z = some T ∧ q2.ctx.lookup z = some T

/-- The variables that the lambdas of `q1` and `q2` capture have the same values in `M`. -/
def LamCode.SameCaps (D : List Data) (q1 q2 : LamCode) (xs : List (Id × Ty)) (M : SmtModel) :
    Prop :=
  ∀ z ∈ lamFVs xs (bodyOf q1.eq), ∀ T, q1.ctx.lookup z = some T → q2.ctx.lookup z = some T →
    __smtx_model_eval M (q1.term D z T) = __smtx_model_eval M (q2.term D z T)

/-- **Equal closures give equal lambdas**: two lambdas of `qs` that `E` pairs, with one dispatcher,
one body and the same values of the variables that they capture, have the same code.

`E` pairs those that come from one lambda of the input. The bodies here are lowered, and lambdas of
the input that fail on different arguments can have one lowered body, but not one code. -/
def LamsSame (D : List Data) (S : List Sig) (qs : List LamCode) (E : LamCode → LamCode → Bool)
    (M : SmtModel) : Prop :=
  ∀ q1 ∈ qs, ∀ q2 ∈ qs, E q1 q2 = true → __smtx_model_eval M q1.guard = SmtValue.Boolean true →
    __smtx_model_eval M q2.guard = SmtValue.Boolean true → ∀ xs, LamTwin D S q1 q2 xs →
    LamCode.SameCaps D q1 q2 xs M → __smtx_model_eval M q1.code = __smtx_model_eval M q2.code

/-- **Function values compared by their lambdas.** The coding of the lambdas of `qs` is
injective: where two of one dispatcher and one body have the same code, the variables that they
capture have the same values, and lambdas that don't match (`pair_expr`) have different codes.

It isn't so of every coding: one that gives function values with the same results one code, as that
of the link does (`Inox.Joined.linkCd`), gives the lambdas of `y + 1` and `1 + y` the same code. -/
structure LamsApart (D : List Data) (S : List Sig) (qs : List LamCode) (M : SmtModel) : Prop where
  caps : ∀ q1 ∈ qs, ∀ q2 ∈ qs, __smtx_model_eval M q1.guard = SmtValue.Boolean true →
    __smtx_model_eval M q2.guard = SmtValue.Boolean true → ∀ xs, LamTwin D S q1 q2 xs →
    __smtx_model_eval M q1.code = __smtx_model_eval M q2.code → ∀ z T, z ∉ xs.map Prod.fst →
    occursFree z (bodyOf q1.eq) = true → q1.ctx.lookup z = some T → q2.ctx.lookup z = some T →
    __smtx_model_eval M (q1.term D z T) = __smtx_model_eval M (q2.term D z T)
  codes : ∀ q1 ∈ qs, ∀ q2 ∈ qs, __smtx_model_eval M q1.guard = SmtValue.Boolean true →
    __smtx_model_eval M q2.guard = SmtValue.Boolean true → ∀ c1 c2 C xs ys s1 s2,
    LamHead D S q1 c1 C xs s1 → LamHead D S q2 c2 C ys s2 → (∀ tys,
    pair_expr tys tys [] (.Lambda (lamParams xs) (bodyOf q1.eq))
      (.Lambda (lamParams ys) (bodyOf q2.eq)) = none) →
    __smtx_model_eval M q1.code ≠ __smtx_model_eval M q2.code

end Meaning

end Inox.Rules
