/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.FnForalls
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
# The negations of predicates that apply function values, at the applications of the query

Where functions may be partial, an application such as `h(0)` in a refinement of function values may
have no value. It has one where the query has the application of the term of `h` to the term of the
argument, unless a condition of that application holds (`AppsOk`). So the applications of a predicate
are named (`absE`), each name is a variable of the context whose term is that of the application
(`nameCtx`), and the negations of what is left are those of a predicate of integers and Booleans
(`negsNamed`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered

/-- The kind of the lowerings of the integers or the Booleans of a kind, and that of any value for
the others. -/
def skK : SK → LK
  | .int => .int
  | .bool => .bool
  | .nil | .cons _ _ => .any

/-- The applications of `apps` have values, which their terms hold, unless a condition holds. -/
def AppsOk [FunTyping] [FunCodes] (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (CT : DCodes) (M : SmtModel) (apps : AppWays) : Prop :=
  ∀ tenv ctx bs y as G t k, CtxOk D O Ps K C CT M tenv ctx bs → (G, t, k) ∈ apps tenv ctx y as →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ a, Evs O Ps (.Env tenv bs) (.Application (.Variable y) as) a ∧ k.has a ∧
        k.prim = true ∧ __smtx_model_eval M t = trV D a

/-- The contexts where the names of the applications `ds` are variables, whose terms are those of the
applications, each with the conditions under which one of these may have no value. -/
def nameCtx (apps : AppWays) (tenv : List TypeBinding) :
    Named → List CVar → List (List SmtTerm × List CVar)
  | [], ctx => [([], ctx)]
  | (z, .Application (.Variable y) as, _) :: ds, ctx =>
    (apps tenv ctx y as).flatMap fun (G, t, k) =>
      (nameCtx apps tenv ds (⟨z, skK k, skTy k, skTy k, t⟩ :: ctx)).map fun p => (G ++ p.1, p.2)
  | _ :: _, _ => []

/-- Conditions of which one holds unless the predicate `p` does, where `p` may apply the variable `y`,
a function value of the type `T`. -/
def negsNamed (c : BuildSig) (tenv : List TypeBinding) (ctx : List CVar) (y : Id) (T : Ty) (p : Expr) :
    List (List SmtTerm) :=
  let (p', ds) := absE true (fun _ => none) c.fk tenv y T (ctxK tenv ctx) p []
  if !ds.isEmpty && (unabs ds p').any (exprBeq p) then
    (nameCtx c.apps tenv ds ctx).flatMap fun (G, ctx') =>
      match (negsApp false (selK tenv ctx') (ctx'.map (·.x)) c.funs c.fk tenv y T (ctxK tenv ctx') p').bind
          (allSome fun q => ((c.pr tenv ctx' q).head?.map ([·]))) with
      | some ts => [G ++ ts]
      | none => []
  else []

section Sound
variable [FunTyping] [FunCodes]
variable {D : List Data} {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
  {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}

theorem appsOk_nil : AppsOk D O Ps K C CT M fun _ _ _ _ => [] :=
  fun _ _ _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

include hO hTW

/-- An integer or a Boolean that a term holds is of the kind and the type of its variable. -/
theorem holdsAt_prim {k : SK} (hk : k.prim = true) {a : Value} (ha : k.has a) {t : SmtTerm}
    (ht : __smtx_model_eval M t = trV D a) (env : Env) :
    HoldsAt D O Ps K C CT M env t (skK k) (skTy k) (skTy k) a a := by
  have hk := SK.prim_cases hk
  have hv : ∀ CT, VK K C (skK k) a a CT := by
    intro CT; rcases hk with rfl | rfl <;> obtain ⟨_, rfl⟩ := ha <;> simp [skK, VK]
  refine ⟨ht, ?_, ⟨?_, hv _⟩, hv _⟩
  · rcases hk with rfl | rfl <;> obtain ⟨_, rfl⟩ := ha <;> simp [skTy, HasV]
  · rcases hk with rfl | rfl <;> obtain ⟨_, rfl⟩ := ha <;> exact (has_type_prim hO hTW (by simp [skTy])).mpr rfl

/-- One of the conditions of `nameCtx` holds, or the names have the values of their applications: an
expression has there the value of the expression where the applications are in the place of their
names. -/
theorem nameCtx_ok {apps : AppWays} (hA : AppsOk D O Ps K C CT M apps) {tenv : List TypeBinding} :
    ∀ {ds : Named} {ctx : List CVar} {bs : List Binding} {G : List SmtTerm} {ctx' : List CVar},
      CtxOk D O Ps K C CT M tenv ctx bs → (G, ctx') ∈ nameCtx apps tenv ds ctx →
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ∃ bs', CtxOk D O Ps K C CT M tenv ctx' bs' ∧ ∀ e e' v, unabs ds e = some e' →
          Evs O Ps (.Env tenv bs') e v → Evs O Ps (.Env tenv bs) e' v := by
  intro ds
  induction ds with
  | nil =>
    intro ctx bs G ctx' hc h
    simp only [nameCtx, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨bs, hc, fun e e' v h hv => by cases h; exact hv⟩
  | cons d ds ih =>
    intro ctx bs G ctx' hc h
    unfold nameCtx at h
    split at h
    · next h1 => cases h1
    · next z y as k0 ds' h1 =>
      cases h1
      obtain ⟨⟨G1, t, k⟩, hG1, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨G2, ctx2⟩, hG2, h⟩ := List.mem_map.mp h
      cases h
      rcases hA _ _ _ _ _ _ _ _ hc hG1 with ⟨g, hg, h⟩ | ⟨a, ⟨N, ha⟩, hka, hpk, hta⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
      rcases ih (ctx := ⟨z, skK k, skTy k, skTy k, t⟩ :: _) (bs := .Binding z a :: bs)
        ⟨rfl, ⟨a, holdsAt_prim hO hTW hpk hka hta _⟩, hc⟩ hG2 with ⟨g, hg, h⟩ | ⟨bs', hc', hv'⟩
      · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
      refine .inr ⟨bs', hc', fun e e' v he hv => ?_⟩
      obtain ⟨e1, he1, he2⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨N', hv1⟩ := hv' e e1 v he1 hv
      refine ⟨max N N', ?_⟩
      rw [← Inox.Simplified.subst_eval (env := .Env tenv bs)
        (evs_mono hO (Int.le_max_left N N') ha) 1000 e1 e' he2]
      exact evs_mono hO (Int.le_max_right N N') hv1
    · cases h

end Sound

/-- One of the conditions of `negsNamed` holds, or the predicate does. -/
theorem negsNamed_ok [FunTyping] [FunCodes] {c : BuildSig} {O : Oracle} (hO : O.Sound)
    {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF (.Program c.funs c.ctors c.sorts is fe ft)) {C : Codes} {CT : DCodes} {M : SmtModel}
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hA : AppsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.apps)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs)
    {y : Id} {T : Ty} {p : Expr} {G : List SmtTerm} (hG : G ∈ negsNamed c tenv ctx y T p) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      Evs O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) p (.BoolV true) := by
  unfold negsNamed at hG
  generalize absE true (fun _ => none) c.fk tenv y T (ctxK tenv ctx) p [] = r at hG
  obtain ⟨p', ds⟩ := r
  simp only at hG
  split at hG
  swap
  · cases hG
  next hp =>
  simp only [Bool.and_eq_true, Option.any_eq_true] at hp
  obtain ⟨-, p1, hp1, hpp⟩ := hp
  obtain rfl := exprBeq_eq _ _ hpp
  obtain ⟨⟨G1, ctx'⟩, hG1, hG⟩ := List.mem_flatMap.mp hG
  simp only at hG
  split at hG
  swap
  · cases hG
  next ts hts =>
  obtain rfl := List.mem_singleton.mp hG
  rcases nameCtx_ok hO hTW hA hc hG1 with ⟨g, hg, h⟩ | ⟨bs', hc', hv⟩
  · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  obtain ⟨qs, hqs, hts⟩ := Option.bind_eq_some_iff.mp hts
  rcases negsApp_ok (f := .UnitV) (bs := []) hO hTW (fun h => by cases h) hfk (ctxK_ok hO hTW hc')
    (fun h => by cases h) (selK_ok hO hTW hc') hqs with h | ⟨q, hq, m, hm⟩
  · exact .inr (hv _ _ _ hp1 h)
  · obtain ⟨l, hl, hsub⟩ := allSome_spec hts q hq
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact .inl ⟨t, List.mem_append_right _ (hsub (List.mem_singleton_self _)),
      hpr tenv _ _ _ hc' ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t (List.mem_of_mem_head? ht)⟩

end Inox.TypedTerms
