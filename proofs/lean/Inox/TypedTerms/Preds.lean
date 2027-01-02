/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
public import Inox.TypedTerms.PredKinds
public import Inox.TypedTerms.PredQuants
public import Inox.Lowered.Check
public import Inox.Lowered.LowerSound
public import Inox.Lowered.ConjunctsSound
public import Inox.Reached.Steps
public import Inox.QuantSubst
public import Inox.Lowered.LowersBack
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
# The predicates of the input in typing clauses

A typing clause of a refinement is its predicate at a term of the script (`predLeaf`), and one of a
datatype with an invariant is the call of the function of the invariant there (`invLeaf`). `predTr`
translates any such predicate, as the translation of the rest of the input does:

- the variables of the predicate, which have the values that the terms of `ctx` hold, become fresh
  variables of the query, of the kinds that `varK` finds for their types;
- the predicate, a Boolean or a proposition, is lowered (`lower`) at the types that the type
  environment gives to its type parameters, with its calls, those of its functions and those of
  uninterpreted functions, as in the query;
- also the other forms of what it is lowered to that `alts` proposes, where `lowersCheck` relates the
  predicate to them, such as the lowering with the datatypes of the query in the types of the elements of
  its finite sets, where the lowering keeps those of the input (`linkPred`);
- what it is lowered to is translated (`tr`), and the terms of `ctx` replace the fresh variables in
  it, which are any terms without binders and variables: selections, elements that Logos chooses, …

It gives a clause for each conjunct of the predicate, and nothing for those that the lowering or
the translation refuses, or whose quantifiers range over types that reach a refined field, whose
values are fewer for the input than for the solver. A call of a function whose body is a
proposition is its body at the arguments.

`predTr_eval` is the one theorem about it (`PredEvalOk`): in each model where the calls of the
functions and of the predicates of the query agree with their evaluation, what it gives of a
predicate that the evaluator of the proofs evaluates to true is true. It asks of the lowering `LowerTruth`, which `lowerTruth_of` proves from the
hypotheses of `lowers_eval`. `envOk_ctx` is the bridge from the typed terms of the context to the
environment that the soundness of the lowering reads (`EnvOk`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered

variable {Gs : Graph}

open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

/-! ## The translation -/

/-- What `predTr` reads of a query: its datatypes and the signatures of its functions, those of the
lowering, the constants that it lowers lambdas to and its fuel, and the kinds of datatypes and
functions (`Inox.TypedTerms.varK`). -/
structure PredSig where
  data : List Data
  sigs : List Sig
  low : LSig
  lams : List Param → Expr → Option Id
  fuel : Nat := 1000
  /-- the values of a datatype or function type are of a kind -/
  atomH : List TypeBinding → Ty → LK → Bool := fun _ _ _ => false
  /-- the lowerings of values of a kind have function values of codes that their dispatchers
  accept -/
  atomR : LK → Bool := fun _ => false
  /-- the kinds to try for a datatype or function type -/
  atomC : List TypeBinding → Ty → List LK := fun _ _ => []
  /-- the depth of the types that the kinds read -/
  depth : Nat := 32
  /-- the program of the query has no refined field, so that its quantifiers may range over any
  type -/
  plain : Bool := false
  /-- the datatypes that quantifiers may range over where it has some: those that reach no refined
  field -/
  plainNs : List Id := []
  /-- other forms of what a part of a predicate is lowered to, such as with the types of the query in
  those of the elements of its literals, which the lowering keeps of the input: hints only, each of
  which `lowersCheck` decides -/
  alts : Expr → List Expr := fun _ => []

/-- The fresh variable of the query for the variable `i` of a context. -/
def ctxName (i : Nat) : Id := "inox.ctx." ++ toString i

/-- A variable of a context as the calls of the query read it. The signatures of the functions of
the query take signed bit-vectors as unsigned ones of the same bits (`LK.sbv`), so a variable that
holds a signed bit-vector as it is is read as one that holds the unsigned one, which has the same
term. -/
def atQuery (u : CVar) : CVar :=
  match u.k, u.A with
  | .bv true w, .BVType true _ => { u with k := .sbv w, A := .BVType false w }
  | _, _ => u

theorem atQuery_x (u : CVar) : (atQuery u).x = u.x := by
  unfold atQuery; split <;> rfl

theorem atQuery_t (u : CVar) : (atQuery u).t = u.t := by
  unfold atQuery; split <;> rfl

theorem atQuery_T (u : CVar) : (atQuery u).T = u.T := by
  unfold atQuery; split <;> rfl

/-- The variables of the query that the variables of `ctx` are lowered to, and their kinds. -/
def ctxLow (c : PredSig) (tenv : List TypeBinding) :
    List CVar → List Id → Id → Option (Expr × LK)
  | v :: ctx, q :: qs, x =>
    if x = v.x then
      (varK c.atomH c.atomR c.atomC c.depth tenv v.T (atQuery v).k).map fun k => (.Variable q, k)
    else ctxLow c tenv ctx qs x
  | _, _, _ => none

/-- The types of the fresh variables `qs` of `ctx` in the query. -/
def ctxTys (ctx : List CVar) (qs : List Id) : List (Id × Ty) :=
  List.zipWith (fun v q => (q, (atQuery v).A)) ctx qs

/-- The terms that replace the fresh variables `qs` of `ctx`. -/
def ctxSub (D : List Data) (ctx : List CVar) (qs : List Id) :
    List (native_String × SmtType × SmtTerm) :=
  List.zipWith (fun v q => (nm q, trT D (atQuery v).A, v.t)) ctx qs

/-- The types of the type parameters that `tenv` binds. -/
def tenvTys (tenv : List TypeBinding) : List (Id × Ty) :=
  tenv.map fun | .TypeBinding a _ _ => (a, Intended.resolveT tenv (.TypeParameter a))

/-- The parts of the proposition or Boolean `e` that hold where it holds, to the depth `n`: the
operands of its conjunctions, and what it assumes. -/
def conjs : Nat → Expr → List Expr
  | n + 1, .And es | n + 1, .PropAnd es => es.flatMap (conjs n)
  | n + 1, .Assume g p | n + 1, .PropAssume g p => conjs n g ++ conjs n p
  | _, e => [e]

/-- The types `tps` where the type parameters have the types `Θ`. -/
def instTys (Θ : List (Id × Ty)) (tps : List Ty) : List Ty :=
  tps.map fun | .TypeParameter a => (Θ.lookup a).getD (.TypeParameter a) | t => t

/-- `e` as a proposition. -/
def asProp (e : Expr) : Expr := if Inox.FMono.propForm e then e else .PropAnd [e]

/-- What the lowering gives of the parts of a predicate, in the environment `Γ` and where the type
parameters have the types `Θ`: the lowering of each part, or, of a call of a function whose body
is a proposition, those of the parts of its body at the arguments. -/
def lowPreds (c : PredSig) (Θ : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (p : Expr) :
    List Expr :=
  (conjs c.depth p).flatMap fun e =>
    match atK (lower (c.low.at Θ) c.lams c.fuel Γ e) (propK e) with
    | some e' => e' :: (c.alts e').filter fun e'' => lowersCheck (c.low.at Θ) c.fuel Γ e e'' (propK e)
    | none => match e with
      | .FunctionInvocation f tps es => match c.low.inl f, c.low.inlT f with
        | some (ps, b), some tparams =>
          if Inox.FMono.propForm b && tysAtB Θ tps (instTys Θ tps) then
            (conjs c.depth b).filterMap fun b' =>
              atK (lower (c.low.scope (some (instTys Θ tps)) tparams) c.lams c.fuel
                (inlineCtx Γ ps es) (asProp b')) .any
          else []
        | _, _ => []
      | _ => []

/-- The translation of the predicate `p` of the input in the type environment `tenv` at the terms
of `ctx`: a clause for each of its parts that the lowering and the translation cover. -/
def predTr (c : PredSig) : PredTr := fun tenv ctx p =>
  let qs := (List.range ctx.length).map ctxName
  if decide qs.Nodup &&
      (qs.all fun q => decide (Unreserved (nm q)) && c.sigs.all fun s => decide (q ≠ s.name)) &&
      (ctx.all fun v => plainHead v.t && noVarB v.t) then
    (lowPreds c (tenvTys tenv) (ctxLow c tenv ctx qs) p).filterMap fun p' =>
      let t := tr c.data c.sigs (ctxTys ctx qs) p'
      if pinfer c.data c.sigs true (ctxTys ctx qs) p' && quantOnly t &&
          quantsB (bindsOk c.plain c.plainNs c.data) p' then
        some (substSmt (ctxSub c.data ctx qs) t)
      else none
  else []

/-! ## The lowering of predicates -/

/-- The soundness of the lowering, as the predicates need it: lowered propositions and primitive
expressions hold where those of the input do, at each instance of the type parameters in scope
(`truth`, which `lowers_truth` gives), and so do the propositions that the body of a function
implies, lowered at the arguments of a call that holds (`inline`, which `inline_truth_imp`
gives). -/
structure LowerTruth (Gs G : Graph) (O : Oracle) (Ps P : Program) (C : Codes)
    (Cd : Vals) (S : LSig) (CT : DCodes) : Prop where
  truth : ∀ (Θ : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (e e' : Expr),
    Lowers (S.at Θ) Γ e e' (propK e) → ∀ (B : Int) (env env' : Env),
      EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → TyOk O Θ env →
        ∀ (fuel : Int), ftruth Gs O Ps fuel env e = .Ok true →
          ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' e' = .Ok true
  inline : ∀ (Θ : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (f : Id) (tps θ : List Ty)
    (es : List Expr) (ps tparams : List Id) (body body' p' : Expr), S.inl f = some (ps, body) →
      S.inlT f = some tparams → TysAt Θ tps θ → Inox.FMono.propForm body = true →
      Inox.FMono.propForm body' = true →
      (∀ fuel E, ftruth Gs O Ps fuel E body = .Ok true →
        ∃ m, ftruth Gs O Ps m E body' = .Ok true) →
      Lowers (S.scope (some θ) tparams) (inlineCtx Γ ps es) body' p' .any →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env →
        ∀ (fuel : Int), ftruth Gs O Ps fuel env (.FunctionInvocation f tps es) = .Ok true →
          ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' p' = .Ok true
  /-- an expression that has a value is lowered to one that has a value it relates to -/
  value : ∀ (Θ : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK),
    Lowers (S.at Θ) Γ e e' k → ∀ (B : Int) (env env' : Env),
      EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → TyOk O Θ env →
        ∀ (fuel : Int) (v : Value), feval Gs O Ps fuel env e = .Ok v →
          Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧
            ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok v'
  /-- under partial functions, the converse of the lowering holds where the graph answers only
  where the input halts (`Inox.Lowered.lowers_back`), without a graph of the input -/
  back : Gs = noGraph → partialFns Ps = true → S.isPartial = true → BackExtra G O Ps P S C Cd CT → BackHyps G O Ps P S C Cd CT

/-- What holds in the semantics of the program `P` of the input holds in the evaluator of the
proofs, with some fuel. -/
def HoldsEval (Gs : Graph) (O : Oracle) (P : Program) : Prop :=
  ∀ env e, O.holds P env e = true → ∃ n, ftruth Gs O P n env e = .Ok true

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {Ps P : Program} {C : Codes}
  {Cd : Vals} {CT : DCodes} {c : PredSig} {M : SmtModel}

/-- The type parameters of a type environment have their types there. -/
theorem tyOk_tenv (hO : O.Sound) (tenv : List TypeBinding) (bs : List Binding) :
    TyOk O (tenvTys tenv) (.Env tenv bs) := by
  intro a u h
  rw [Intended.soundRest_resolve_eq hO.toSoundRest]
  have hm := Inox.Lowered.mem_of_lookup h
  obtain ⟨⟨a', _, _⟩, -, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rfl

/-- The values of the fresh variables of a context, which hold the lowerings of those of the
variables of the input at the kinds that the lowering reads, and are the values of the terms of the
context. -/
structure CtxVals (c : PredSig) (C : Codes) (Cd : Vals) (CT : DCodes) (M : SmtModel)
    (tenv : List TypeBinding) (ctx : List CVar) (qs : List Id) (bs bs' : List Binding) : Prop where
  low : ∀ x y k, ctxLow c tenv ctx qs x = some (y, k) → ∃ v, lookup_var bs x = .Ok v ∧
    Has c.low.kinds Cd k v ∧ ∃ w, VK c.low.cmap C k v w CT ∧
      ∃ q ∈ qs, y = .Variable q ∧ lookup_var bs' q = .Ok w
  vars : ∀ q A, (ctxTys ctx qs).lookup q = some A → ∃ w t, lookup_var bs' q = .Ok w ∧
    HasV c.data w A ∧ bindingOf (ctxSub c.data ctx qs) (nm q) (trT c.data A) =
      some (nm q, trT c.data A, t) ∧ __smtx_model_eval M t = trV c.data w
  sub : ∀ e ∈ ctxSub c.data ctx qs, (∃ q ∈ qs, e.1 = nm q) ∧ ∃ w A, e.2.1 = trT c.data A ∧
    HasV c.data w A ∧ __smtx_model_eval M e.2.2 = trV c.data w

/-- What a variable of a context holds, it holds as the calls of the query read it. -/
theorem atQuery_holds {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    {u : CVar} {v w : Value} (he : __smtx_model_eval M u.t = trV D w) (hT : HasV D w u.A)
    (hVK : VK K C u.k v w CT) :
    ∃ w', __smtx_model_eval M u.t = trV D w' ∧ HasV D w' (atQuery u).A ∧
      VK K C (atQuery u).k v w' CT := by
  unfold atQuery
  split
  · next wd _ hk hA =>
    rw [hk] at hVK
    simp only [VK] at hVK
    obtain ⟨⟨x, rfl, hx⟩, rfl⟩ := hVK
    rw [hA] at hT
    simp only [HasV] at hT
    obtain ⟨-, rfl, hT⟩ := hT
    refine ⟨.BVV false wd x, by simpa [trV] using he, ?_, ?_⟩
    · simp only [HasV]
      exact ⟨trivial, trivial, hT⟩
    · simp only [VK]
      exact ⟨x, rfl, rfl, hx⟩
  · exact ⟨w, he, hT, hVK⟩

/-- The bridge from the typed terms of a context to values of fresh variables of the query. -/
theorem ctxVals_of (hO : O.Sound) (hTW : O.Answered)
    (hA : AtomsOk O Ps c.low.cmap C c.low.kinds Cd CT c.atomH c.atomR)
    {tenv : List TypeBinding} : ∀ {ctx : List CVar} {qs : List Id} {bs : List Binding},
      qs.Nodup → qs.length = ctx.length → CtxOk c.data O Ps c.low.cmap C CT M tenv ctx bs →
        ∃ bs', CtxVals c C Cd CT M tenv ctx qs bs bs'
  | [], _, _, _, _, _ => ⟨[],
      ⟨by simp [ctxLow], by simp [ctxTys], by simp [ctxSub]⟩⟩
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, h => by simp [CtxOk] at h
  | u :: ctx, q0 :: qs, .Binding x0 v0 :: bs, hn, hl, h => by
    obtain ⟨rfl, ⟨w0, he, hAt, hT, hVK⟩, hr⟩ := h
    simp only [List.nodup_cons] at hn
    obtain ⟨bs', hv⟩ := ctxVals_of hO hTW hA hn.2 (by simpa using hl) hr
    obtain ⟨w1, he1, hT1, hVK1⟩ := atQuery_holds he hAt hVK
    refine ⟨.Binding q0 w1 :: bs', ⟨?_, ?_, ?_⟩⟩
    · intro x y k hx
      simp only [ctxLow] at hx
      split at hx
      · next hxe =>
        subst hxe
        obtain ⟨k', hk, hyk⟩ := Option.map_eq_some_iff.mp hx
        cases hyk
        obtain ⟨h1, h2⟩ := varK_sound hO hTW hA hk hT.1 hVK1
        exact ⟨v0, by simp [lookup_var], h1, w1, h2, q0, .head _, rfl, by simp [lookup_var]⟩
      · next hxe =>
        obtain ⟨v, h1, h2, w, h3, q, hq, rfl, h4⟩ := hv.low x y k hx
        have hqn : q ≠ q0 := fun h => hn.1 (h ▸ hq)
        exact ⟨v, by simpa [lookup_var, hxe] using h1, h2, w, h3, q, .tail _ hq, rfl,
          by simpa [lookup_var, hqn] using h4⟩
    · intro q A hq
      simp only [ctxTys, List.zipWith_cons_cons, List.lookup_cons] at hq
      by_cases hqe : q = q0
      · subst hqe
        simp only [beq_self_eq_true, Option.some.injEq] at hq
        subst hq
        exact ⟨w1, u.t, by simp [lookup_var], hT1, by simp [ctxSub, bindingOf], he1⟩
      · simp only [beq_false_of_ne hqe] at hq
        obtain ⟨w, t, h1, h2, h3, h4⟩ := hv.vars q A hq
        have hne : (nm q0 == nm q) = false := beq_false_of_ne fun h => hqe (nm_inj h).symm
        refine ⟨w, t, by simpa [lookup_var, hqe] using h1, h2, ?_, h4⟩
        rw [← h3]
        simp [ctxSub, bindingOf, hne]
    · intro e he'
      simp only [ctxSub, List.zipWith_cons_cons, List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨⟨q0, .head _, rfl⟩, w1, (atQuery u).A, rfl, hT1, he1⟩
      · obtain ⟨⟨q, hq, h1⟩, h2⟩ := hv.sub e he'
        exact ⟨⟨q, .tail _ hq, h1⟩, h2⟩

/-- The environment that the soundness of the lowering reads: the variables of a context have the
values of the fresh variables of the query. -/
theorem envOk_ctx {tenv : List TypeBinding} {ctx : List CVar} {qs : List Id}
    {bs bs' : List Binding} (h : CtxVals c C Cd CT M tenv ctx qs bs bs') :
    EnvOk G O P c.low.cmap C c.low.kinds Cd 0 (ctxLow c tenv ctx qs) (.Env tenv bs) (.Env [] bs')
      CT := by
  intro x y k hx
  obtain ⟨v, h1, h2, w, h3, q, -, rfl, h4⟩ := h.low x y k hx
  exact ⟨v, h1, h2, w, h3, fun _ _ => by simp [fevalA, env_vars, h4]⟩

/-- The model where the fresh variables of a context have the values of its terms: it is
well-formed, the calls agree with it, and so do the fresh variables. -/
theorem ctxModel (hS : SigOk c.data c.sigs) {tenv : List TypeBinding} {ctx : List CVar}
    {qs : List Id} {bs bs' : List Binding} (h : CtxVals c C Cd CT M tenv ctx qs bs bs')
    (hq : ∀ q ∈ qs, ∀ s ∈ c.sigs, q ≠ s.name) (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P c.data c.sigs m M) (hp : ∀ m, PCallsOk G O P c.data c.sigs m M) :
    let M' := setConsts M (bindingValues M (ctxSub c.data ctx qs))
    model_wf M' ∧ (∀ m, CallsOk G O P c.data c.sigs m M') ∧
      (∀ m, PCallsOk G O P c.data c.sigs m M') ∧
      VarsOk c.data (ctxTys ctx qs) (.Env [] bs') M' := by
  intro M'
  have hsame : ∀ s ∈ c.sigs, ∀ ws,
      applyAll M' (__smtx_model_eval M' (.UConst (nm s.name) (s.toDef c.data).ty)) ws =
        applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef c.data).ty)) ws := by
    intro s hs ws
    have hno : bindingOf (bindingValues M (ctxSub c.data ctx qs)) (nm s.name)
        (s.toDef c.data).ty = none := by
      refine bindingOf_none _ fun e he hn => ?_
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨⟨q, hqm, hqe⟩, -⟩ := h.sub e' he'
      exact hq q hqm s hs (nm_inj (hqe.symm.trans hn))
    rw [applyAll_setConsts]
    simp only [M', __smtx_model_eval, lookup_setConsts, hno]
  refine ⟨wf_setConsts hw fun e he => ?_, fun m => (hc m).of_same hsame, ?_, ?_⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨-, w, A, h1, h2, h3⟩ := h.sub e' he'
    simp only [h1, h3]
    exact typed_trV hS.data M e'.1 h2
  · intro m s hs hpr tenv vs b hvs hb
    exact (hsame s hs _).trans (hp m s hs hpr tenv vs b hvs hb)
  · intro q A hqA v hv
    obtain ⟨w, t, h1, h2, h3, h4⟩ := h.vars q A hqA
    have : w = v := by
      have hv' : lookup_var bs' q = .Ok v := hv
      rw [h1] at hv'; cases hv'; rfl
    subst this
    simp only [M', __smtx_model_eval, lookup_setConsts, bindingOf_bindingValues, h3,
      Option.map_some, h4]

/-- The parts of what holds hold. -/
theorem conjs_true (hO : O.Sound) : ∀ (n : Nat) {e : Expr} {m : Int} {env : Env},
    ftruth Gs O Ps m env e = .Ok true → ∀ e' ∈ conjs n e,
      ∃ m', ftruth Gs O Ps m' env e' = .Ok true
  | 0, e, m, env, h, e', he => by
    simp only [conjs, List.mem_singleton] at he; subst he; exact ⟨m, h⟩
  | n + 1, e, m, env, h, e', he => by
    rw [conjs.eq_def] at he
    split at he
    · next k es hk =>
      cases hk
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at h
      have hv : feval_andA (asmC Gs O Ps) Gs O Ps m env es = .Ok (.BoolV true) := by
        cases hv : feval_andA (asmC Gs O Ps) Gs O Ps m env es with
        | Ok v =>
          obtain ⟨b, rfl⟩ := feval_andA_bool hv
          rw [hv] at h
          simp only [Inox.FMono.leafT, Result.Ok.injEq] at h
          rw [h]
        | _ => rw [hv] at h; simp [Inox.FMono.leafT] at h
      exact conjs_true hO n (Inox.FMono.ftruth_of_bool (feval_and_all_true hv a ha)) e' he
    · next k es hk =>
      cases hk
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
      rw [ftruthA] at h
      exact conjs_true hO n (ftruth_all_true h a ha) e' he
    · next k g p hk =>
      cases hk
      obtain ⟨hg, _, hp⟩ := ftruth_assume_inv h
      rcases List.mem_append.mp he with he | he
      · exact conjs_true hO n (Inox.FMono.ftruth_of_bool hg) e' he
      · exact conjs_true hO n hp e' he
    · next k g p hk =>
      cases hk
      obtain ⟨⟨_, hg⟩, _, hp⟩ := ftruth_propAssume_inv hO h
      rcases List.mem_append.mp he with he | he
      · exact conjs_true hO n hg e' he
      · exact conjs_true hO n hp e' he
    · simp only [List.mem_singleton] at he; subst he; exact ⟨m, h⟩

theorem asProp_true {m : Int} {env : Env} {e : Expr} (h : ftruth Gs O Ps m env e = .Ok true) :
    ftruth Gs O Ps m env (asProp e) = .Ok true := by
  unfold asProp
  split
  · exact h
  · rw [ftruthA, ftruth_allA, h]; simp [ftruth_allA]

theorem propForm_asProp (e : Expr) : Inox.FMono.propForm (asProp e) = true := by
  unfold asProp
  split
  · next h => exact h
  · rfl

/-- What the lowering gives of the parts of a predicate that holds is true in the query. -/
theorem lowPreds_true (hO : O.Sound) (hL : LowerTruth Gs G O Ps P C Cd c.low CT)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p : Expr} {B : Int} {env env' : Env}
    (hE : EnvOk G O P c.low.cmap C c.low.kinds Cd B Γ env env' CT)
    (hT : TyOk O Θ env) {n : Int} (h : ftruth Gs O Ps n env p = .Ok true) :
    ∀ p' ∈ lowPreds c Θ Γ p, ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' p' = .Ok true := by
  intro p' hp'
  obtain ⟨e, he, hp'⟩ := List.mem_flatMap.mp hp'
  obtain ⟨m, hm⟩ := conjs_true hO _ h e he
  split at hp'
  · next e' hl =>
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact hL.truth _ _ _ _ (atK_lowers (fun _ _ hr => lower_lowers _ hr) hl) B env env' hE hT m hm
    · exact hL.truth _ _ _ _ ((lowers_sound _ c.fuel).1 _ _ _ _ (List.mem_filter.mp hp').2) B env env' hE hT m hm
  · split at hp'
    · next f tps es _ =>
      split at hp'
      · next ps b tparams hf ht =>
        split at hp'
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨b', hb', hl⟩ := List.mem_filterMap.mp hp'
          exact hL.inline Θ Γ f tps (instTys Θ tps) es ps tparams b (asProp b') p' hf ht
            (tysAt_of hc.2) hc.1 (propForm_asProp b')
            (fun fuel E hE => (conjs_true hO _ hE b' hb').imp fun _ => asProp_true)
            (atK_lowers (fun _ _ hr => lower_lowers _ hr) hl) B env env' hE hT m hm
        · cases hp'
      · cases hp'
    · cases hp'

/-- The hypotheses of `lowers_eval` give the soundness of the lowering that predicates need. -/
theorem lowerTruth_of [G.Reads] [G.Unfolds] {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hNo : Gs = noGraph → ∀ f o g ks k, S.funs f o = some (g, ks, k) → G g = none) :
    LowerTruth Gs G O Ps P C Cd S CT where
  truth _ _ _ _ h _ _ _ hE hT _ hr := lowers_truth hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS h hE hT hr
  inline _ _ _ _ _ _ _ _ _ _ _ hf ht hθ hp hp' himp h _ _ _ hE hT _ hr :=
    inline_truth_imp hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hf ht hθ hp hp' himp h hE hT hr
  value _ _ _ _ _ h B env env' hE hT fuel v hv := by
    obtain ⟨hk, v', rv, B', -, e⟩ := lowers_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
      hMerge hBase hPS fuel.toNat h B env env' hE hT fuel (by omega) v hv
    exact ⟨hk, v', rv, max fuel B', e⟩
  back hGs hpS hSP hX := by
    subst hGs
    exact backHyps_of hO hTW hF hC (fun f o g ks k h _ => hNo rfl f o g ks k h) hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS
      hpS hSP hX

/-- What `predTr` gives of a predicate that evaluates to true is true, in the models where the calls
of the functions and of the predicates agree with their evaluation. -/
theorem predTr_eval [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk c.data c.sigs) (hFo : FoData c.data) (hPD : ProgData c.data P)
    (hpl : c.plain = true → ProgPlain c.data P) (hpn : PlainOn c.plainNs c.data P)
    (hct : ∀ m, CallTy G O P c.data c.sigs m)
    (hL : LowerTruth Gs G O Ps P C Cd c.low CT)
    (hA : AtomsOk O Ps c.low.cmap C c.low.kinds Cd CT c.atomH c.atomR)
    (hw : model_wf M) (hc : ∀ m, CallsOk G O P c.data c.sigs m M)
    (hp : ∀ m, PCallsOk G O P c.data c.sigs m M) :
    PredEvalOk Gs c.data O Ps c.low.cmap C CT M (predTr c) := by
  intro tenv ctx bs p hctx hold t ht
  simp only [predTr] at ht
  split at ht
  · next hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨hnd, hqs⟩, hts⟩ := hg
    obtain ⟨p', hp', ht⟩ := List.mem_filterMap.mp ht
    split at ht
    · next hpi =>
      simp only [Bool.and_eq_true] at hpi
      cases ht
      obtain ⟨bs', hv⟩ := ctxVals_of (M := M) hO hTW hA hnd (by simp) hctx
      obtain ⟨n, hn⟩ := hold
      obtain ⟨m, hm⟩ := lowPreds_true hO hL (envOk_ctx hv) (tyOk_tenv hO tenv bs) hn p' hp'
      obtain ⟨hw', hc', hpc', hV'⟩ := ctxModel (G := G) (O := O) (P := P) hS hv
        (fun q hq s hs => (hqs q hq).2 s hs) hw hc hp
      have hσ : ∀ e ∈ ctxSub c.data ctx ((List.range ctx.length).map ctxName),
          Unreserved e.1 ∧ plainHead e.2.2 = true ∧ noVarB e.2.2 = true := by
        intro e he
        obtain ⟨⟨q, hq, hqe⟩, -⟩ := hv.sub e he
        refine ⟨hqe ▸ (hqs q hq).1, ?_⟩
        obtain ⟨u, hu, hue⟩ : ∃ u ∈ ctx, e.2.2 = u.t := by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
          simp only [ctxSub, List.getElem?_zipWith_eq_some] at hi
          obtain ⟨u, q', h1, -, rfl⟩ := hi
          exact ⟨u, List.mem_of_getElem? h1, rfl⟩
        rw [hue]; exact hts u hu
      rw [eval_substQ hσ M _ hpi.1.2]
      exact pev_plain hO hTW hty hS hPD hpl hpn hct (pinfer_sound hS.data hFo _ _ _ _ hpi.1.1) hpi.2
        m _ true
        (fun q A hqA v hqv => by
          obtain ⟨w, _, h1, h2, -⟩ := hv.vars q A hqA
          have hqv' : lookup_var bs' q = .Ok v := hqv
          rw [h1] at hqv'; cases hqv'; exact h2)
        (fun q A hqA => by obtain ⟨w, _, h1, -, -⟩ := hv.vars q A hqA; exact ⟨w, h1⟩)
        (hm m (Int.le_refl _)) _ hw' hc' (fun _ => hpc') hV'
    · cases ht
  · cases ht

end Sound

end Inox.TypedTerms
