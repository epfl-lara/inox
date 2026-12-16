/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Theorem

/-!
# Function-body lambda sites (`BodyLam`)

Models lambda closures created inside `Unfold` instances of enclosing function bodies (`doc/rules.md`
lines 238–263):

1. `BodyLamSpec` pairs an enclosing function equation `fnEq ∈ funEqs r`, an `Unfold` start literal
   `start : Term` (`Step.enables start bs ∈ r.fresh`, `(__eo_to_smt start, call) ∈ startCands r`),
   and a lambda equation `lamEq` whose captured free variables draw from `(sigOf fnEq).params`
   (and outer query variables `Γ`), mapped via `CapSite.caps` to `argTerms := smtArgs call`.
2. In `Intended G O P D S Γ env r M`, whenever `start` holds in `M`, `called_of_start` yields
   `Called G O P D S M call`, giving well-typed semantic argument values matching `argTerms` in
   `M` (`HasV D` and `__smtx_model_eval`), and therefore an environment `env_fn` satisfying
   `EnvTy D (sigOf fnEq).params env_fn`, `SiteEnvOk`, `SiteTysOk`, and `CapVarsOk D [capSite] M`.
3. Computable extraction `bodyLamSpecs r` and environment-free capture sites `bodyCapSites0 r`
   drive `lamCapI` (`lamCapI_skel_eq`), yielding `holds_bodyLamCap` under `FunCodes.classes` and
   top-level `no_agreeing_model_of_rulesBodyLam` / `no_agreeing_model_of_rulesBodyEqLam` composing
   with `no_agreeing_model_of_rulesCap` / `no_agreeing_model_of_rulesEqCap`.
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

/-! ## Function-body lambda specifications and computable extraction -/

mutual
private def beqFnTy : FnTy → FnTy → Bool
  | .base t1, .base t2 => decide (t1 = t2)
  | .fn a1 b1, .fn a2 b2 => beqFnTyList a1 a2 && beqFnTy b1 b2
  | .set a1, .set a2 => beqFnTy a1 a2
  | _, _ => false

private def beqFnTyList : List FnTy → List FnTy → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqFnTy x y && beqFnTyList xs ys
  | _, _ => false
end

private def beqFnHints (h1 h2 : FnHints) : Bool :=
  h1.vars.length == h2.vars.length &&
  (h1.vars.zip h2.vars).all (fun p => decide (p.1.1 = p.2.1) && beqFnTy p.1.2 p.2.2) &&
  h1.apps.length == h2.apps.length &&
  (h1.apps.zip h2.apps).all (fun p => decide (p.1.1 = p.2.1) && beqFnTy p.1.2 p.2.2) &&
  h1.fails.length == h2.fails.length &&
  (h1.fails.zip h2.fails).all (fun p => decide (p.1.1 = p.2.1) && beqFnTy p.1.2 p.2.2) &&
  h1.ords.length == h2.ords.length &&
  (h1.ords.zip h2.ords).all (fun p => decide (p.1.1 = p.2.1) && beqFnTy p.1.2 p.2.2) &&
  h1.fields.length == h2.fields.length &&
  (h1.fields.zip h2.fields).all (fun p => decide (p.1.1 = p.2.1) && beqFnTy p.1.2 p.2.2) &&
  h1.fold == h2.fold &&
  h1.negs == h2.negs

private def beqEquation (e1 e2 : Equation) : Bool :=
  decide (e1.term = e2.term) &&
  decide (e1.args = e2.args) &&
  decide (e1.params = e2.params) &&
  decide (e1.source = e2.source) &&
  decide (e1.tuples = e2.tuples) &&
  beqFnHints e1.fns e2.fns &&
  decide (e1.locals = e2.locals)

/-- Specification of a lambda closure created inside an `Unfold` instance of `fnEq` under
activation literal `start` and call `call`. -/
structure BodyLamSpec where
  fnEq : Equation
  start : Term
  call : SmtTerm
  lamEq : Equation

/-- The SMT argument terms of `sp.call`. -/
def BodyLamSpec.argTerms (sp : BodyLamSpec) : List SmtTerm :=
  smtArgs sp.call

/-- The combined parameter-plus-outer context `(sigOf sp.fnEq).params ++ Γ` of `sp`. -/
def BodyLamSpec.ctx (Γ : List (Id × Ty)) (sp : BodyLamSpec) : List (Id × Ty) :=
  (sigOf sp.fnEq).params ++ Γ

/-- Explicit capture map assigning `sp.argTerms` to the formal parameters `(sigOf sp.fnEq).params`
while leaving outer query variables unmapped so `capTerm` defaults to their SMT constants. -/
def BodyLamSpec.caps (sp : BodyLamSpec) : List (Id × SmtTerm) :=
  ((sigOf sp.fnEq).params.map Prod.fst).zip sp.argTerms

/-- Builds the `LamSite` of `sp` with outer context `Γ` and environment `env`. -/
def BodyLamSpec.toSite (Γ : List (Id × Ty)) (env : Env) (sp : BodyLamSpec) : LamSite where
  guard := __eo_to_smt sp.start
  ctx := sp.ctx Γ
  env := env
  eq := sp.lamEq

/-- Builds the `CapSite` of `sp` with outer context `Γ` and environment `env`. -/
def BodyLamSpec.toCapSite (Γ : List (Id × Ty)) (env : Env) (sp : BodyLamSpec) : CapSite where
  site := sp.toSite Γ env
  caps := sp.caps

/-- Computable syntactic well-formedness check for a `BodyLamSpec`. -/
def BodyLamSpec.okB (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (sp : BodyLamSpec) : Bool :=
  (funEqs r).any (fun e => beqEquation e sp.fnEq) &&
  r.fresh.any (fun st => match st with
    | .enables st' _ => decide (st' = sp.start)
    | _ => false) &&
  (startCands r).contains (__eo_to_smt sp.start, sp.call) &&
  decide (smtHead sp.call = .UConst (nm (sigOf sp.fnEq).name) ((sigOf sp.fnEq).toDef D).ty) &&
  decide (sp.argTerms.length = (sigOf sp.fnEq).params.length) &&
  decide ((sigOf sp.fnEq).params.map Prod.fst).Nodup &&
  S.any (fun s => decide (s.name = (sigOf sp.fnEq).name) &&
    tysBeq (s.params.map Prod.snd) ((sigOf sp.fnEq).params.map Prod.snd)) &&
  match lamSigSplit sp.lamEq with
  | some (_, _, xs) =>
    (lamFVs xs (bodyOf sp.lamEq)).all fun z => ((sp.ctx Γ).map Prod.fst).contains z
  | none => false

/-- Extracts candidate `BodyLamSpec` records for `r` at `(D, S, Γ)` from `funEqs r`, `r.fresh`,
`startCands r`, and `r.lambdas`, keeping those whose lambda code occurs in `fnEq` and that pass
`BodyLamSpec.okB`. -/
def bodyLamSpecsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List BodyLamSpec :=
  let starts := r.fresh.filterMap fun st => match st with
    | .enables st' _ => some st'
    | _ => none
  (funEqs r).flatMap fun fnEq =>
    starts.flatMap fun start =>
      (startCands r).flatMap fun q =>
        if decide (q.1 = __eo_to_smt start) then
          r.lambdas.filterMap fun lamEq =>
            match lamSigSplit lamEq with
            | some (c, _, _) =>
              let sp : BodyLamSpec := ⟨fnEq, start, q.2, lamEq⟩
              if mentionsName (nm c) (__eo_to_smt fnEq.term) && sp.okB r D S Γ then
                some sp
              else none
            | none => none
        else []

/-- Default computable extraction of `BodyLamSpec` records from a certificate `r`. -/
def bodyLamSpecs (r : TermSteps) : List BodyLamSpec :=
  bodyLamSpecsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)

/-- Builds `CapSite` entries for `specs` with context `Γ` and environment `env`. -/
def bodyCapSitesOf (Γ : List (Id × Ty)) (env : Env) (specs : List BodyLamSpec) : List CapSite :=
  specs.map (·.toCapSite Γ env)

/-- Builds environment-free `CapSite` entries for syntactic checking (`lamCapI`). -/
def bodyCapSites0With (Γ : List (Id × Ty)) (specs : List BodyLamSpec) : List CapSite :=
  bodyCapSitesOf Γ (.Env [] []) specs

/-- Default environment-free capture sites extracted from `r`. -/
def bodyCapSites0 (r : TermSteps) : List CapSite :=
  bodyCapSites0With (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (bodyLamSpecs r)

theorem bodyLamSpecsOf_okB (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ sp ∈ bodyLamSpecsOf r D S Γ, sp.okB r D S Γ = true := by
  intro sp hsp
  simp only [bodyLamSpecsOf, List.mem_flatMap, List.mem_filterMap] at hsp
  obtain ⟨fnEq, _, start, _, q, _, hq⟩ := hsp
  split at hq
  · simp only [List.mem_filterMap] at hq
    obtain ⟨lamEq, _, hres⟩ := hq
    split at hres
    · split at hres
      · next hok =>
        cases hres
        exact (Bool.and_eq_true _ _ |>.mp hok).2
      · cases hres
    · cases hres
  · cases hq

theorem bodyLamSpecs_okB (r : TermSteps) :
    ∀ sp ∈ bodyLamSpecs r,
      sp.okB r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = true :=
  bodyLamSpecsOf_okB r (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)

/-! ## Invariance of `lamCapI` in `site.env` -/

/-- Two `CapSite` records agree on every syntactic field used by `lamCapI` (ignoring `site.env`). -/
def CapSkel (c1 c2 : CapSite) : Prop :=
  c1.site.guard = c2.site.guard ∧ c1.site.ctx = c2.site.ctx ∧
    c1.site.eq = c2.site.eq ∧ c1.caps = c2.caps

private theorem list_any_congr₂ {α : Type _} {f g : α → Bool} :
    ∀ {xs ys : List α},
      List.Forall₂ (fun a b => f a = g b) xs ys → xs.any f = ys.any g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hxy htl => by
    simp only [List.any_cons, hxy, list_any_congr₂ htl]

/-- `lamCapI` depends only on the `CapSkel` fields (`guard`, `ctx`, `eq`, `caps`), not `site.env`. -/
theorem lamCapI_skel_eq (r : TermSteps) (D : List Data) (S : List Sig)
    {cs1 cs2 : List CapSite} (hrel : List.Forall₂ CapSkel cs1 cs2) (t : Term) :
    lamCapI r D S cs1 t = lamCapI r D S cs2 t := by
  have hunfold : lamUnfoldB r D S (cs1.map (·.site)) t =
      lamUnfoldB r D S (cs2.map (·.site)) t := by
    unfold lamUnfoldB lamUnfoldBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    congr 1
    simp only [List.any_map]
    exact list_any_congr₂ (hrel.imp fun {a b} ⟨hg, hc, heq, _⟩ => by
      simp [lamUnfoldSiteB, hg, hc, heq])
  have hfails : lamFailsB r D S (cs1.map (·.site)) t =
      lamFailsB r D S (cs2.map (·.site)) t := by
    unfold lamFailsB lamFailsBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    congr 1
    simp only [List.any_map]
    exact list_any_congr₂ (hrel.imp fun {a b} ⟨hg, hc, heq, _⟩ => by
      simp [lamFailsSiteB, hg, hc, heq])
  have hne : lamNeIntB r D (cs1.map (·.site)) t =
      lamNeIntB r D (cs2.map (·.site)) t := by
    unfold lamNeIntB lamNeIntBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    congr 1
    simp only [List.any_map]
    exact list_any_congr₂ (hrel.imp fun {a b} ⟨hg1, _, heq1, _⟩ =>
      list_any_congr₂ (hrel.imp fun {c d} ⟨hg2, _, heq2, _⟩ => by
        simp [lamNeIntSiteB, hg1, hg2, heq1, heq2]))
  have heqExt : lamEqExtCapB r D cs1 t = lamEqExtCapB r D cs2 t := by
    unfold lamEqExtCapB lamEqExtCapBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    congr 1
    exact list_any_congr₂ (hrel.imp fun {a b} h1 =>
      list_any_congr₂ (hrel.imp fun {c d} h2 => by
        simp only [lamEqExtCapSiteB, fvsAgreeIn, h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1,
          h1.2.2.2, h2.2.2.2, capTerm]))
  have heqInt : lamEqIntCapB r D cs1 t = lamEqIntCapB r D cs2 t := by
    have hany : ∀ u1 u2 u3 u4,
        cs1.any (fun c1 => cs1.any fun c2 => lamEqIntCapSiteB (pathsI r) D u1 u2 u3 u4 c1 c2) =
        cs2.any (fun c1 => cs2.any fun c2 => lamEqIntCapSiteB (pathsI r) D u1 u2 u3 u4 c1 c2) := by
      intro u1 u2 u3 u4
      exact list_any_congr₂ (hrel.imp fun {a b} h1 =>
        list_any_congr₂ (hrel.imp fun {c d} h2 => by
          simp only [lamEqIntCapSiteB, fvsAgreeIn, eqsFromCapturesIn, h1.1, h2.1, h1.2.1, h2.2.1,
            h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2, capTerm]))
    unfold lamEqIntCapB lamEqIntCapBP
    dsimp only
    simp only [hany]
  simp only [lamCapI, hunfold, hfails, heqExt, heqInt, hne]

theorem bodyCapSites_skel_for₂ (Γ : List (Id × Ty)) :
    ∀ {specs : List BodyLamSpec} {envs : List Env},
      envs.length = specs.length →
      List.Forall₂ CapSkel
        (List.zipWith (fun sp env => sp.toCapSite Γ env) specs envs)
        (bodyCapSites0With Γ specs)
  | [], [], _ => .nil
  | _ :: sps, _ :: envs, hlen =>
    .cons ⟨rfl, rfl, rfl, rfl⟩
      (bodyCapSites_skel_for₂ Γ (by simp only [List.length_cons] at hlen; omega))

theorem lamCapI_bodyCapSites_eq (r : TermSteps) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) {specs : List BodyLamSpec} {envs : List Env}
    (hlen : envs.length = specs.length) (t : Term) :
    lamCapI r D S (List.zipWith (fun sp env => sp.toCapSite Γ env) specs envs) t =
      lamCapI r D S (bodyCapSites0With Γ specs) t :=
  lamCapI_skel_eq r D S (bodyCapSites_skel_for₂ Γ hlen) t

/-! ## Semantic environments and `CapVarsOk` under `Intended` -/

section BodyLamSound

set_option linter.unusedSectionVars false
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

private theorem lookup_var_bind_split :
    ∀ (ids : List Id) (vs : List Value) (bs rest : List Binding) (z : Id),
      bind_all ids vs = .Ok bs →
      (z ∈ ids → ∃ v, lookup_var bs z = .Ok v ∧ lookup_var (bs ++ rest) z = .Ok v) ∧
      (z ∉ ids → lookup_var bs z = .Stuck ∧ lookup_var (bs ++ rest) z = lookup_var rest z)
  | [], [], bs, rest, z, hba => by
    simp only [bind_all, Result.Ok.injEq] at hba
    subst hba
    exact ⟨fun hz => False.elim (by cases hz), fun _ => ⟨rfl, rfl⟩⟩
  | [], _ :: _, _, _, _, hba => by simp [bind_all] at hba
  | _ :: _, [], _, _, _, hba => by simp [bind_all] at hba
  | y :: ids, v :: vs, bs, rest, z, hba => by
    simp only [bind_all] at hba
    cases hrest : bind_all ids vs with
    | Stuck => simp [hrest] at hba
    | OutOfFuel => simp [hrest] at hba
    | Ok bs' =>
      simp only [hrest, Result.Ok.injEq] at hba
      subst hba
      have ih := lookup_var_bind_split ids vs bs' rest z hrest
      by_cases hzy : z = y
      · subst hzy
        refine ⟨fun _ => ⟨v, by simp [lookup_var], by simp [lookup_var]⟩,
          fun hno => absurd List.mem_cons_self hno⟩
      · refine ⟨fun hmem => ?_, fun hno => ?_⟩
        · have hmem' : z ∈ ids := (List.mem_cons.mp hmem).resolve_left hzy
          obtain ⟨w, hw1, hw2⟩ := ih.1 hmem'
          exact ⟨w, by simp [lookup_var, hzy, hw1], by simp [lookup_var, hzy, hw2]⟩
        · have hno' : z ∉ ids := fun hm => hno (List.mem_cons_of_mem _ hm)
          obtain ⟨hw1, hw2⟩ := ih.2 hno'
          exact ⟨by simp [lookup_var, hzy, hw1], by simp [lookup_var, hzy, hw2]⟩

private theorem bind_all_of_forall₂ {vs : List Value}
    (ids : List Id) {Ts : List Ty} (hlen : ids.length = Ts.length)
    (hvs : List.Forall₂ (HasV D) vs Ts) : ∃ bs, bind_all ids vs = .Ok bs := by
  induction hvs generalizing ids with
  | nil =>
    cases ids with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ => simp at hlen
  | @cons v _ _ _ _ hvs ih =>
    cases ids with
    | nil => simp at hlen
    | cons x ids' =>
      obtain ⟨bs, hbs⟩ := ih ids' (by simp at hlen; exact hlen)
      exact ⟨.Binding x v :: bs, by simp [bind_all, hbs]⟩

private theorem param_lookup_eval (M : SmtModel) :
    ∀ (ps : List (Id × Ty)) (us : List SmtTerm) (vs : List Value) (bs : List Binding),
      (ps.map Prod.fst).Nodup →
      List.Forall₂ (HasV D) vs (ps.map Prod.snd) →
      us.length = ps.length →
      us.map (__smtx_model_eval M) = vs.map (trV D) →
      bind_all (ps.map Prod.fst) vs = .Ok bs →
      ∀ z T, ps.lookup z = some T →
        ∃ u v, ((ps.map Prod.fst).zip us).lookup z = some u ∧
          lookup_var bs z = .Ok v ∧ HasV D v T ∧
          __smtx_model_eval M u = trV D v
  | [], _, _, _, _, _, _, _, _, z, T, hz => by simp at hz
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, hvs, _, _, _, _, _, _ => by cases hvs
  | (y, U) :: ps, u :: us, v :: vs, bs, hnd, .cons hv hvs, hlen, hm, hba, z, T, hz => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, bind_all] at hba
    cases hrest : bind_all (ps.map Prod.fst) vs with
    | Stuck => simp [hrest] at hba
    | OutOfFuel => simp [hrest] at hba
    | Ok bs' =>
      simp only [hrest, Result.Ok.injEq] at hba
      subst hba
      simp only [List.map_cons, List.cons.injEq] at hm
      by_cases hzy : z = y
      · subst hzy
        simp only [List.lookup_cons_self, Option.some.injEq] at hz
        subst hz
        exact ⟨u, v, by simp, by simp [lookup_var], hv, hm.1⟩
      · have hneB : (z == y) = false := beq_false_of_ne hzy
        have hz' : ps.lookup z = some T := by simpa [List.lookup, hneB] using hz
        obtain ⟨u', v', hzip, hvar, hvT, heval⟩ :=
          param_lookup_eval M ps us vs bs' hnd.2 hvs (by simp at hlen; omega) hm.2 hrest z T hz'
        exact ⟨u', v', by simp only [List.map_cons, List.zip_cons_cons, List.lookup, hneB, hzip],
          by simp [lookup_var, hzy, hvar], hvT, heval⟩

private theorem mem_fst_of_lookup_some {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {z : α} {T : β}, xs.lookup z = some T → z ∈ xs.map Prod.fst
  | [], _, _, h => by simp at h
  | (y, _) :: xs, z, T, h => by
    by_cases hzy : z = y
    · subst hzy; exact List.mem_cons_self
    · have hne : (z == y) = false := beq_false_of_ne hzy
      exact List.mem_cons_of_mem _ (mem_fst_of_lookup_some (by simpa [List.lookup, hne] using h))

private theorem not_mem_fst_of_lookup_none {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List (α × β)} {z : α}, xs.lookup z = none → z ∉ xs.map Prod.fst
  | [], _, _ => by simp
  | (y, _) :: xs, z, h => by
    by_cases hzy : z = y
    · subst hzy; simp at h
    · have hne : (z == y) = false := beq_false_of_ne hzy
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hzy rfl
      · exact not_mem_fst_of_lookup_none (by simpa [List.lookup, hne] using h) hm

private theorem lookup_append_left_some {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ (xs ys : List (α × β)) (z : α) (T : β),
      xs.lookup z = some T → (xs ++ ys).lookup z = some T
  | [], _, _, _, h => by simp at h
  | (y, U) :: xs, ys, z, T, h => by
    by_cases hzy : z = y
    · subst hzy; simpa using h
    · have hne : (z == y) = false := beq_false_of_ne hzy
      simpa [List.lookup, hne] using lookup_append_left_some xs ys z T (by simpa [List.lookup, hne] using h)

private theorem lookup_append_left_none {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ (xs ys : List (α × β)) (z : α),
      xs.lookup z = none → (xs ++ ys).lookup z = ys.lookup z
  | [], _, _, _ => rfl
  | (y, U) :: xs, ys, z, h => by
    by_cases hzy : z = y
    · subst hzy; simp at h
    · have hne : (z == y) = false := beq_false_of_ne hzy
      simpa [List.lookup, hne] using lookup_append_left_none xs ys z (by simpa [List.lookup, hne] using h)

private theorem sig_unique_of_SigOk (hS : SigOk D S) {s1 s2 : Sig} (hs1 : s1 ∈ S) (hs2 : s2 ∈ S)
    (hname : s1.name = s2.name) : s1 = s2 := by
  have hnd := hS.nodup
  suffices h : ∀ (L : List Sig), (L.map Sig.name).Nodup → s1 ∈ L → s2 ∈ L → s1.name = s2.name →
      s1 = s2 from h S hnd hs1 hs2 hname
  intro L hndL h1 h2 hn
  induction L with
  | nil => cases h1
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hndL
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (hn ▸ List.mem_map_of_mem h2') hndL.1
    · exact absurd (hn.symm ▸ List.mem_map_of_mem h1') hndL.1
    · exact ih hndL.2 h1' h2'

/-- Under `Intended G O P D S Γ env r M`, whenever the `Unfold` start literal `sp.start` holds in
`M`, `called_of_start` extracts well-typed semantic argument values matching `sp.argTerms` in `M`
and constructs an environment `env_fn` satisfying `EnvTy D (sigOf sp.fnEq).params env_fn`,
`SiteEnvOk D [capSite.site]`, `SiteTysOk [capSite.site]`, and `CapVarsOk D [capSite] M`. -/
theorem bodyLamSpec_env_of_start (hS : SigOk D S)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} {M : SmtModel} (hAg : Agrees G O P D S Γ env M)
    (hI : Intended G O P D S Γ env r M)
    {sp : BodyLamSpec} (hok : sp.okB r D S Γ = true)
    (hstart : __smtx_model_eval M (__eo_to_smt sp.start) = SmtValue.Boolean true) :
    ∃ (vs : List Value) (bs_fn : List Binding),
      List.Forall₂ (HasV D) vs ((sigOf sp.fnEq).params.map Prod.snd) ∧
      sp.argTerms.map (__smtx_model_eval M) = vs.map (trV D) ∧
      bind_all ((sigOf sp.fnEq).params.map Prod.fst) vs = .Ok bs_fn ∧
      let env_fn := Env.Env (env_types env) (bs_fn ++ env_vars env)
      let capSite := sp.toCapSite Γ env_fn
      EnvTy D (sigOf sp.fnEq).params env_fn ∧
      SiteEnvOk D [capSite.site] ∧
      SiteTysOk [capSite.site] ∧
      CapVarsOk D [capSite] M := by
  simp only [BodyLamSpec.okB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, st, hst, hstc⟩, hcand⟩, hhead⟩, hlen⟩, hnd⟩, s', hs', hsn', hsTpB⟩, _⟩ := hok
  cases st <;> simp only [Bool.false_eq_true] at hstc
  case enables st' bs =>
    have hstEq : st' = sp.start := of_decide_eq_true hstc
    subst hstEq
    have hcalled : Called G O P D S M sp.call := called_of_start hI hst hstart hcand rfl
    obtain ⟨s, hs, us, vs, hsp, hus, hvs, _, _, _⟩ := hcalled
    have husEq : sp.argTerms = us := by
      have := congrArg smtArgs hsp
      simpa [BodyLamSpec.argTerms, smtArgs_uconst_spine] using this
    have hhdEq : smtHead sp.call = .UConst (nm s.name) (s.toDef D).ty := by
      have := congrArg smtHead hsp
      simpa [smtHead_uconst_spine] using this
    rw [hhead] at hhdEq
    simp only [SmtTerm.UConst.injEq] at hhdEq
    have hsName : s.name = s'.name := (nm_inj hhdEq.1).symm.trans hsn'.symm
    have hss' : s = s' := sig_unique_of_SigOk hS hs hs' hsName
    subst hss'
    have htpEq : s.params.map Prod.snd = (sigOf sp.fnEq).params.map Prod.snd :=
      tysBeq_eq _ _ hsTpB
    rw [htpEq] at hvs
    obtain ⟨bs_fn, hba⟩ := bind_all_of_forall₂ ((sigOf sp.fnEq).params.map Prod.fst)
      (by simp) hvs
    refine ⟨vs, bs_fn, hvs, husEq ▸ hus, hba, ?_⟩
    dsimp only
    set env_fn : Env := Env.Env (env_types env) (bs_fn ++ env_vars env)
    set capSite : CapSite := sp.toCapSite Γ env_fn
    have hEnvFn : EnvTy D (sigOf sp.fnEq).params env_fn := by
      intro x T hx v hv
      have hmem := mem_fst_of_lookup_some hx
      obtain ⟨_, w, _, hw, hwT, _⟩ :=
        param_lookup_eval M (sigOf sp.fnEq).params sp.argTerms vs bs_fn hnd hvs hlen
          (husEq ▸ hus) hba x T hx
      have hsplit := (lookup_var_bind_split ((sigOf sp.fnEq).params.map Prod.fst) vs bs_fn
        (env_vars env) x hba).1 hmem
      obtain ⟨w', hw'1, hw'2⟩ := hsplit
      have hv' : lookup_var (bs_fn ++ env_vars env) x = .Ok v := hv
      rw [hw] at hw'1
      cases hw'1
      rw [hw'2] at hv'
      cases hv'
      exact hwT
    have hSiteEnv : SiteEnvOk D [capSite.site] := by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      intro z T hz v hv
      simp only [capSite, BodyLamSpec.toCapSite, BodyLamSpec.toSite, BodyLamSpec.ctx] at hz
      cases hfp : (sigOf sp.fnEq).params.lookup z with
      | some _ =>
        rw [lookup_append_left_some _ _ _ _ hfp] at hz
        cases hz
        exact hEnvFn z T hfp v hv
      | none =>
        rw [lookup_append_left_none _ _ _ hfp] at hz
        have hnot := not_mem_fst_of_lookup_none hfp
        have hsplit := (lookup_var_bind_split ((sigOf sp.fnEq).params.map Prod.fst) vs bs_fn
          (env_vars env) z hba).2 hnot
        have hv' : lookup_var (bs_fn ++ env_vars env) z = .Ok v := hv
        rw [hsplit.2] at hv'
        exact hEnv z T hz v hv'
    have hSiteTys : SiteTysOk [capSite.site] := by
      intro q1 hq1 q2 hq2
      simp only [List.mem_singleton] at hq1 hq2
      subst hq1 hq2
      rfl
    have hCap : CapVarsOk D [capSite] M := by
      intro c hc _
      simp only [List.mem_singleton] at hc
      subst hc
      refine ⟨hSiteEnv capSite.site List.mem_cons_self, fun z T hz => ?_⟩
      simp only [capSite, BodyLamSpec.toCapSite, BodyLamSpec.toSite, BodyLamSpec.ctx] at hz ⊢
      cases hfp : (sigOf sp.fnEq).params.lookup z with
      | some _ =>
        rw [lookup_append_left_some _ _ _ _ hfp] at hz
        cases hz
        obtain ⟨_, w, hzip, hvar, _, heval⟩ :=
          param_lookup_eval M (sigOf sp.fnEq).params sp.argTerms vs bs_fn hnd hvs hlen
            (husEq ▸ hus) hba z T hfp
        have hsplit := (lookup_var_bind_split ((sigOf sp.fnEq).params.map Prod.fst) vs bs_fn
          (env_vars env) z hba).1 (mem_fst_of_lookup_some hfp)
        obtain ⟨w', hw'1, hw'2⟩ := hsplit
        rw [hvar] at hw'1
        cases hw'1
        refine ⟨w, hw'2, ?_⟩
        simp only [capTerm, BodyLamSpec.caps, hzip, Option.getD_some]
        exact heval
      | none =>
        rw [lookup_append_left_none _ _ _ hfp] at hz
        have hnot := not_mem_fst_of_lookup_none hfp
        have hsplit := (lookup_var_bind_split ((sigOf sp.fnEq).params.map Prod.fst) vs bs_fn
          (env_vars env) z hba).2 hnot
        have hzipNone : (((sigOf sp.fnEq).params.map Prod.fst).zip sp.argTerms).lookup z = none := by
          apply List.lookup_eq_none_iff.mpr
          intro b hb
          exact bne_iff_ne.mpr fun hzb => hnot (hzb ▸ (List.of_mem_zip hb).1)
        obtain ⟨v, hv⟩ := hΓVals z T hz
        have hv' : lookup_var (env_vars env_fn) z = .Ok v := by
          change lookup_var (bs_fn ++ env_vars env) z = .Ok v
          rw [hsplit.2]
          exact hv
        refine ⟨v, hv', ?_⟩
        simp only [capTerm, BodyLamSpec.caps, hzipNone, Option.getD_none]
        exact hAg.2.1 z T hz v hv
    exact ⟨hEnvFn, hSiteEnv, hSiteTys, hCap⟩

/-- Variant of `bodyLamSpec_env_of_start` using only `(sigOf sp.fnEq).params` as site context
(no outer query variables `Γ`), requiring no `hΓVals` hypothesis on `env`. -/
theorem bodyLamSpec_params_env_of_start (hS : SigOk D S)
    {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M)
    {sp : BodyLamSpec} (hok : sp.okB r D S [] = true)
    (hstart : __smtx_model_eval M (__eo_to_smt sp.start) = SmtValue.Boolean true) :
    ∃ (vs : List Value) (bs_fn : List Binding),
      List.Forall₂ (HasV D) vs ((sigOf sp.fnEq).params.map Prod.snd) ∧
      sp.argTerms.map (__smtx_model_eval M) = vs.map (trV D) ∧
      bind_all ((sigOf sp.fnEq).params.map Prod.fst) vs = .Ok bs_fn ∧
      let env_fn := Env.Env (env_types env) bs_fn
      let capSite : CapSite := ⟨⟨__eo_to_smt sp.start, (sigOf sp.fnEq).params, env_fn, sp.lamEq⟩,
        sp.caps⟩
      EnvTy D (sigOf sp.fnEq).params env_fn ∧
      SiteEnvOk D [capSite.site] ∧
      SiteTysOk [capSite.site] ∧
      CapVarsOk D [capSite] M := by
  simp only [BodyLamSpec.okB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, st, hst, hstc⟩, hcand⟩, hhead⟩, hlen⟩, hnd⟩, s', hs', hsn', hsTpB⟩, _⟩ := hok
  cases st <;> simp only [Bool.false_eq_true] at hstc
  case enables st' bs =>
    have hstEq : st' = sp.start := of_decide_eq_true hstc
    subst hstEq
    have hcalled : Called G O P D S M sp.call := called_of_start hI hst hstart hcand rfl
    obtain ⟨s, hs, us, vs, hsp, hus, hvs, _, _, _⟩ := hcalled
    have husEq : sp.argTerms = us := by
      have := congrArg smtArgs hsp
      simpa [BodyLamSpec.argTerms, smtArgs_uconst_spine] using this
    have hhdEq : smtHead sp.call = .UConst (nm s.name) (s.toDef D).ty := by
      have := congrArg smtHead hsp
      simpa [smtHead_uconst_spine] using this
    rw [hhead] at hhdEq
    simp only [SmtTerm.UConst.injEq] at hhdEq
    have hsName : s.name = s'.name := (nm_inj hhdEq.1).symm.trans hsn'.symm
    have hss' : s = s' := sig_unique_of_SigOk hS hs hs' hsName
    subst hss'
    have htpEq : s.params.map Prod.snd = (sigOf sp.fnEq).params.map Prod.snd :=
      tysBeq_eq _ _ hsTpB
    rw [htpEq] at hvs
    obtain ⟨bs_fn, hba⟩ := bind_all_of_forall₂ ((sigOf sp.fnEq).params.map Prod.fst)
      (by simp) hvs
    refine ⟨vs, bs_fn, hvs, husEq ▸ hus, hba, ?_⟩
    dsimp only
    set env_fn : Env := Env.Env (env_types env) bs_fn
    set capSite : CapSite := ⟨⟨__eo_to_smt sp.start, (sigOf sp.fnEq).params, env_fn, sp.lamEq⟩,
      sp.caps⟩
    have hEnvFn : EnvTy D (sigOf sp.fnEq).params env_fn := by
      intro x T hx v hv
      obtain ⟨_, w, _, hw, hwT, _⟩ :=
        param_lookup_eval M (sigOf sp.fnEq).params sp.argTerms vs bs_fn hnd hvs hlen
          (husEq ▸ hus) hba x T hx
      simp only [env_fn, env_vars] at hv
      rw [hw] at hv
      cases hv
      exact hwT
    have hSiteEnv : SiteEnvOk D [capSite.site] := by
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact hEnvFn
    have hSiteTys : SiteTysOk [capSite.site] := by
      intro q1 hq1 q2 hq2
      simp only [List.mem_singleton] at hq1 hq2
      subst hq1 hq2
      rfl
    have hCap : CapVarsOk D [capSite] M := by
      intro c hc _
      simp only [List.mem_singleton] at hc
      subst hc
      refine ⟨hEnvFn, fun z T hz => ?_⟩
      obtain ⟨_, w, hzip, hvar, _, heval⟩ :=
        param_lookup_eval M (sigOf sp.fnEq).params sp.argTerms vs bs_fn hnd hvs hlen
          (husEq ▸ hus) hba z T hz
      refine ⟨w, hvar, ?_⟩
      simp only [capSite, capTerm, BodyLamSpec.caps, hzip, Option.getD_some]
      exact heval
    exact ⟨hEnvFn, hSiteEnv, hSiteTys, hCap⟩

/-- Semantic environment chosen for a `BodyLamSpec` in `M`: binds `(sigOf sp.fnEq).params` to the
argument values given by `Called` when `sp.start` holds in `M`, and binds `[]` (trivially satisfying
`EnvTy`) otherwise. -/
noncomputable def bodyEnvFor (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} {M : SmtModel} (hAg : Agrees G O P D S Γ env M)
    (hI : Intended G O P D S Γ env r M) (sp : BodyLamSpec) : Env := by
  classical
  exact if h : sp.okB r D S Γ = true ∧
      __smtx_model_eval M (__eo_to_smt sp.start) = SmtValue.Boolean true then
    let hex := bodyLamSpec_env_of_start hS hEnv hΓVals hAg hI h.1 h.2
    let bs_fn := Classical.choose (Classical.choose_spec hex)
    Env.Env (env_types env) (bs_fn ++ env_vars env)
  else
    Env.Env (env_types env) []

/-- Semantic `CapSite` list instantiated in `M` for `specs : List BodyLamSpec`. -/
noncomputable def bodyCapSitesM (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} {M : SmtModel} (hAg : Agrees G O P D S Γ env M)
    (hI : Intended G O P D S Γ env r M) (specs : List BodyLamSpec) : List CapSite :=
  specs.map fun sp => sp.toCapSite Γ (bodyEnvFor hS hEnv hΓVals hAg hI sp)

theorem bodyCapSitesM_skel (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} {M : SmtModel} (hAg : Agrees G O P D S Γ env M)
    (hI : Intended G O P D S Γ env r M) :
    ∀ specs : List BodyLamSpec,
      List.Forall₂ CapSkel (bodyCapSitesM hS hEnv hΓVals hAg hI specs) (bodyCapSites0With Γ specs)
  | [] => .nil
  | _ :: specs => .cons ⟨rfl, rfl, rfl, rfl⟩ (bodyCapSitesM_skel hS hEnv hΓVals hAg hI specs)

theorem bodyCapSitesM_siteEnvOk (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} {M : SmtModel} (hAg : Agrees G O P D S Γ env M)
    (hI : Intended G O P D S Γ env r M) (specs : List BodyLamSpec) :
    SiteEnvOk D ((bodyCapSitesM hS hEnv hΓVals hAg hI specs).map (·.site)) := by
  classical
  intro q hq
  simp only [bodyCapSitesM, List.mem_map] at hq
  obtain ⟨c, hc, rfl⟩ := hq
  obtain ⟨sp, _, rfl⟩ := hc
  unfold bodyEnvFor
  split
  · next h =>
    have hsp := (Classical.choose_spec (Classical.choose_spec
      (bodyLamSpec_env_of_start hS hEnv hΓVals hAg hI h.1 h.2))).2.2.2.2.1
    exact hsp _ List.mem_cons_self
  · intro x T _ v hv
    simp [BodyLamSpec.toCapSite, BodyLamSpec.toSite, env_vars, lookup_var] at hv

theorem bodyCapSitesM_siteTysOk (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} {M : SmtModel} (hAg : Agrees G O P D S Γ env M)
    (hI : Intended G O P D S Γ env r M) (specs : List BodyLamSpec) :
    SiteTysOk ((bodyCapSitesM hS hEnv hΓVals hAg hI specs).map (·.site)) := by
  classical
  have hty_eq : ∀ sp : BodyLamSpec,
      env_types (bodyEnvFor hS hEnv hΓVals hAg hI sp) = env_types env := by
    intro sp
    unfold bodyEnvFor
    split <;> simp [env_types]
  intro q1 hq1 q2 hq2
  simp only [bodyCapSitesM, List.mem_map] at hq1 hq2
  obtain ⟨c1, hc1, rfl⟩ := hq1
  obtain ⟨c2, hc2, rfl⟩ := hq2
  obtain ⟨sp1, _, rfl⟩ := hc1
  obtain ⟨sp2, _, rfl⟩ := hc2
  simp only [BodyLamSpec.toCapSite, BodyLamSpec.toSite]
  rw [hty_eq sp1, hty_eq sp2]

theorem bodyCapSitesM_capVarsOk (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} {M : SmtModel} (hAg : Agrees G O P D S Γ env M)
    (hI : Intended G O P D S Γ env r M)
    {specs : List BodyLamSpec} (hall : ∀ sp ∈ specs, sp.okB r D S Γ = true) :
    CapVarsOk D (bodyCapSitesM hS hEnv hΓVals hAg hI specs) M := by
  classical
  intro c hc hg
  simp only [bodyCapSitesM, List.mem_map] at hc
  obtain ⟨sp, hsp, rfl⟩ := hc
  have hcond : sp.okB r D S Γ = true ∧
      __smtx_model_eval M (__eo_to_smt sp.start) = SmtValue.Boolean true :=
    ⟨hall sp hsp, hg⟩
  have hcap := (Classical.choose_spec (Classical.choose_spec
    (bodyLamSpec_env_of_start hS hEnv hΓVals hAg hI hcond.1 hcond.2))).2.2.2.2.2.2
  have hmem : sp.toCapSite Γ (bodyEnvFor hS hEnv hΓVals hAg hI sp) ∈
      [sp.toCapSite Γ (Env.Env (env_types env)
        (Classical.choose (Classical.choose_spec
          (bodyLamSpec_env_of_start hS hEnv hΓVals hAg hI hcond.1 hcond.2)) ++ env_vars env))] := by
    simp [bodyEnvFor, hcond]
  exact hcap _ hmem hg

/-- Generic soundness for `lamCapI` on an environment-free `bodyCapSites0With` check transferred
via `CapSkel` to any semantically populated `cs`. -/
theorem holds_bodyLamCap_skel (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {specs : List BodyLamSpec} {cs : List CapSite}
    (hskel : List.Forall₂ CapSkel cs (bodyCapSites0With Γ specs))
    (hSiteEnv : SiteEnvOk D (cs.map (·.site)))
    (hSiteTys : SiteTysOk (cs.map (·.site)))
    {t : Term} (h : lamCapI r D S (bodyCapSites0With Γ specs) t = true)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (fun M => IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧
       SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M) assums t) := by
  have h' : lamCapI r D S cs t = true :=
    (lamCapI_skel_eq r D S hskel t).trans h
  exact holds_lamCapI hO hTW hty hS hP hF hEnv hnd hbase hE hEB halls hSiteEnv hSiteTys h' hsub

/-- Soundness of `lamCapI` on `bodyCapSites0With Γ specs` under `FunCodes.classes` using the
automatically constructed `Intended`-derived `bodyCapSitesM` environment and `CapVarsOk`. -/
theorem holds_bodyLamCap (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {specs : List BodyLamSpec} (hall : ∀ sp ∈ specs, sp.okB r D S Γ = true)
    {t : Term} (ht : lamCapI r D S (bodyCapSites0With Γ specs) t = true)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     ∀ M, (hI : Intended G O P D S Γ env r M) →
       LamSites D S ((bodyCapSitesM hS hEnv hΓVals hI.1 hI specs).map (·.site)) M →
       SiteVarsOk D ((bodyCapSitesM hS hEnv hΓVals hI.1 hI specs).map (·.site)) M →
       Satisfies M assums →
       __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true) := by
  intro M hI hLS hSV hsat
  have hsk := bodyCapSitesM_skel hS hEnv hΓVals hI.1 hI specs
  have hSE := bodyCapSitesM_siteEnvOk hS hEnv hΓVals hI.1 hI specs
  have hST := bodyCapSitesM_siteTysOk hS hEnv hΓVals hI.1 hI specs
  have hCap := bodyCapSitesM_capVarsOk hS hEnv hΓVals hI.1 hI hall
  exact holds_bodyLamCap_skel hO hTW hty hS hP hF hEnv hnd hbase hE hEB halls hsk hSE hST ht hsub
    M ⟨⟨hI, hLS⟩, hSV, hCap⟩ hsat

/-! ## Top-level coverage & rules theorems (`BodyLam`) -/

/-- Base coverage plus `lamCapI` on environment-free `bodyCapSites0With Γ specs`. -/
def coveredIBodyCap (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (specs : List BodyLamSpec) (t : Term) : Bool :=
  coveredI r t || lamCapI r D S (bodyCapSites0With Γ specs) t

/-- Default base coverage plus `lamCapI` on `bodyCapSites0 r`. -/
def coveredIBody (r : TermSteps) (t : Term) : Bool :=
  coveredIBodyCap r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (bodyLamSpecs r) t

/-- Equality-law coverage plus `lamCapI` on environment-free `bodyCapSites0With Γ specs`. -/
def coveredIBodyEqCap (r : TermSteps) (eqs : List Id) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (specs : List BodyLamSpec) (t : Term) : Bool :=
  coveredIEq r eqs t || lamCapI r D S (bodyCapSites0With Γ specs) t

/-- Default equality-law coverage plus `lamCapI` on `bodyCapSites0 r`. -/
def coveredIBodyEq (r : TermSteps) (eqs : List Id) (t : Term) : Bool :=
  coveredIBodyEqCap r eqs (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (bodyLamSpecs r) t

/-- Top-level intended-model soundness with function-body lambda capture sites under
`FunCodes.classes`, composing cleanly with `no_agreeing_model_of_rulesCap` and using the
environment-free syntactic check `coveredIBodyCap`. -/
theorem no_agreeing_model_of_rulesBodyLam (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {specs : List BodyLamSpec} {cs : List CapSite}
    (hskel : List.Forall₂ CapSkel cs (bodyCapSites0With Γ specs))
    (hSiteEnv : SiteEnvOk D (cs.map (·.site)))
    (hSiteTys : SiteTysOk (cs.map (·.site)))
    (hCapK : ∀ st ∈ r.fresh, (letI := FunCodes.classes;
      KeepsConst (fun M => LamSites D S (cs.map (·.site)) M ∧
        SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M) st.const))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept (fun M => IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧
        SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M)
        (coveredIBodyCap r D S Γ specs) (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamSites D S (cs.map (·.site)) M →
       SiteVarsOk D (cs.map (·.site)) M → CapVarsOk D cs M → ¬ Satisfies M r.base) := by
  have hcovEq : coveredICap r D S cs = coveredIBodyCap r D S Γ specs := by
    funext t
    simp only [coveredICap, coveredIBodyCap, lamCapI_skel_eq r D S hskel t]
  rw [← hcovEq] at hfacts
  exact no_agreeing_model_of_rulesCap sound hO hTW hty hS hP hF hEnv hAccept hr hcheck htrust
    hapart hin hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hSiteEnv hSiteTys hCapK hfacts

/-- Top-level intended-model soundness combining equality laws `eqIds` and function-body lambda
capture sites under `FunCodes.classes`, composing cleanly with `no_agreeing_model_of_rulesEqCap`
and using the environment-free syntactic check `coveredIBodyEqCap`. -/
theorem no_agreeing_model_of_rulesBodyEqLam (sound : Inox.LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Inox.Checked} {r : TermSteps}
    (hAccept : Inox.accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : Inox.FnHints}
    (hr : Inox.termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Inox.Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List Inox.Semantics.FunDef}
    {fe : Inox.Semantics.FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {eqIds : List Id} (heq : (letI := FunCodes.classes; EqLaws G O P D S eqIds))
    {specs : List BodyLamSpec} {cs : List CapSite}
    (hskel : List.Forall₂ CapSkel cs (bodyCapSites0With Γ specs))
    (hSiteEnv : SiteEnvOk D (cs.map (·.site)))
    (hSiteTys : SiteTysOk (cs.map (·.site)))
    (hCapK : ∀ st ∈ r.fresh, (letI := FunCodes.classes;
      KeepsConst (fun M => LamSites D S (cs.map (·.site)) M ∧
        SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M) st.const))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept (fun M => IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧
        SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M)
        (coveredIBodyEqCap r eqIds D S Γ specs) (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamSites D S (cs.map (·.site)) M →
       SiteVarsOk D (cs.map (·.site)) M → CapVarsOk D cs M → ¬ Satisfies M r.base) := by
  have hcovEq : coveredIEqCap r eqIds D S cs = coveredIBodyEqCap r eqIds D S Γ specs := by
    funext t
    simp only [coveredIEqCap, coveredIBodyEqCap, lamCapI_skel_eq r D S hskel t]
  rw [← hcovEq] at hfacts
  exact no_agreeing_model_of_rulesEqCap sound hO hTW hty hS hP hF hEnv hAccept hr hcheck htrust
    hapart hin hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs heq hSiteEnv hSiteTys hCapK hfacts

end BodyLamSound

end Inox.Rules

