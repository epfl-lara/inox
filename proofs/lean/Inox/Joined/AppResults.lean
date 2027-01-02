/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.OneObject
public import Inox.CallTables
public import Inox.Uniq
public import Inox.Joined.CallArgs
public import Inox.Joined.ContractRuns
public import Inox.Joined.DecidedTypes
public import Inox.Joined.DeepRefs
public import Inox.Joined.DiffInput
public import Inox.Joined.PostTyped
public import Inox.Joined.TotalPred
public import Inox.Rules.NormSound
public import Inox.TypedTerms.CollWitness
public import Inox.TypedTerms.OpenArgs
public import Inox.TypedTerms.Refuted
public import Inox.TypedTerms.Symbols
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
# The typing of the results of function values in the query

Where the script has the application of a function value that a typed term holds, to terms that hold
values of the types of the parameters, the application holds a value of the type of the result, unless
it has none (`appStep`, `appStep_ok`): for the function values of a type of any parameters and of any
result that the link has, dependent or not, in either reading of the query, where they are codes that
a function of the query applies or function values that a dispatcher does. The clauses of the typings
of the query (`typedAppsX`) follow these applications as they follow the parts of values.

The calls of the uninterpreted functions of the input are such applications, of the codes of their
interpretations (`codeRefs`): their results are of the types of the results of the functions, of any
parameters and of any result, where the arguments are of the types of the parameters, and under total
functions whatever the refinements of the parameters (`givenAll`). So are, under total functions, those
of the applications of the values of the variables of the input, and of the function values that these
hold or give (`InputRead.CallsTyped`).

The contracts of the functions of the input hold (`InputRead.ContractsHold`): their calls at arguments
of the types of the parameters are of the types of the results, refinements included, those of the
parts of the result too, such as the elements of a set. Under total functions, these calls have values
in the input, whose lowerings the calls of the query hold (`contractResults`). Under partial functions,
they have values there where the calls of the query have them (`contractRuns`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- An application `c`, by the function `s` of the query, of the term `z` of a function value to the
terms `us`, which has a value unless one of the conditions `G` holds. -/
structure AppTerm where
  c : SmtTerm
  s : Sig
  z : SmtTerm
  us : List SmtTerm
  G : List SmtTerm

/-- The applications among the calls of `J`, which have values where their guards hold. -/
def appTermsOf (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) : List AppTerm :=
  J.filterMap fun (g, c) =>
    match S.find? fun s => decide (smtHead c = .UConst (nm s.name) (s.toDef D).ty), smtArgs c with
    | some s, z :: us => if spine (smtHead c) (smtArgs c) = c ∧
          (g = .Boolean true ∨ __smtx_typeof g = .Bool) then
        some ⟨c, s, z, us, if g = .Boolean true then [] else [.not g]⟩ else none
    | _, _ => none

/-- `appTermsOf`, which reads the functions and the sorts of the guards once for all calls. -/
def appTermsOfOnce (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) : List AppTerm :=
  let p := oneObject (S.map fun s => (SmtTerm.UConst (nm s.name) (s.toDef D).ty, s), J)
  let T := p.1; let J := p.2
  let m := boolTab (J.map Prod.fst)
  J.filterMap fun (g, c) =>
    let h := smtHead c
    match (T.find? fun q => decide (h = q.1)).map Prod.snd, smtArgs c with
    | some s, z :: us => if spine h (smtArgs c) = c ∧ (g = .Boolean true ∨ m.isBool g = true) then
        some ⟨c, s, z, us, if g = .Boolean true then [] else [.not g]⟩ else none
    | _, _ => none

@[csimp] theorem appTermsOf_eq_once : @appTermsOf = @appTermsOfOnce := by
  funext D S J
  simp only [appTermsOf, appTermsOfOnce, oneObject_eq, boolTab_isBool, decide_eq_true_eq, List.find?_map,
    Option.map_map, Function.comp_def, Option.map_id']

/-- The function of the link that the application by `s` of a function value of the kind `k` to `n`
arguments calls. -/
def appHead (D : List Data) (s : Sig) (n : Nat) : LK → Option Id
  | .code g => if !s.app && decide (s.name = g) &&
      (foDatas D).all (foData D (foDatas D)) &&
      (match s.params.map Prod.snd with
        | .IntegerType :: As => As.all (qArgF D (foDatas D))
        | _ => false) then some g else none
  | .fn g m => if s.app && decide (m = n) then some g else none
  | _ => none

/-- The term and the kind of an argument that is a literal or a variable of the context `ctx`. -/
def primTerm (tenv : List TypeBinding) (ctx : List CVar) : Expr → Option (SmtTerm × SK)
  | .IntegerLiteral i => some (.Numeral i, .int)
  | .BooleanLiteral b => some (.Boolean b, .bool)
  | .Variable x => (ctx.find? fun u => decide (u.x = x)).bind fun u =>
    if Sub u.k .any then (tyK 32 tenv u.T).map (u.t, ·) else none
  | _ => none

/-- `primTerm` of each argument. -/
def primTerms (tenv : List TypeBinding) (ctx : List CVar) : List Expr → Option (List (SmtTerm × SK))
  | [] => some []
  | e :: es => match primTerm tenv ctx e, primTerms tenv ctx es with
    | some p, some ps => some (p :: ps)
    | _, _ => none

/-- The arguments of a function, of the types `As` of the query and of the kinds `ks`, may be integers
and Booleans of the kinds `ss`. -/
def argKindsOk : List Ty → List LK → List SK → Bool
  | [], [], [] => true
  | A :: As, k :: ks, s :: ss => tyBeq A (skTy s) && s.prim && (match k with
    | .int => decide (s = .int)
    | .bool => decide (s = .bool)
    | .prim | .any => true
    | _ => false) && argKindsOk As ks ss
  | _, _, _ => false

/-- The applications `A` of the query as those of the function values of a context to integers and
Booleans, with integers and Booleans as results (`AppsOk`). -/
def linkApps (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) : AppWays :=
  fun tenv ctx y as => match ctx.find? fun u => decide (u.x = y), primTerms tenv ctx as with
    | some u, some us => A.flatMap fun a =>
      if a.z = u.t ∧ a.us = us.map Prod.fst ∧ linkKindTo R r L tenv u.T u.k u.k = true then
        match (appHead (dataOf r) a.s a.us.length u.k).bind (L.sig R).apps, a.s.params.map Prod.snd,
          appK tenv u.T (us.map Prod.snd) with
        | some (ks, k), A0 :: As, some k' =>
          if (tyBeq A0 u.A && Sub k .any && argKindsOk As ks (us.map Prod.snd)) = true then
            [(a.G, a.c, k')] else []
        | _, _, _ => []
      else []
    | _, _ => []

/-- `linkApps`, where `D`, `ap` and `kt` are what it reads of the query and of the link. -/
def linkAppsOf (D : List Data) (ap : Id → Option (List LK × LK)) (kt : KindTo) (A : List AppTerm) : AppWays :=
  fun tenv ctx y as => match ctx.find? fun u => decide (u.x = y), primTerms tenv ctx as with
    | some u, some us => A.flatMap fun a =>
      if a.z = u.t ∧ a.us = us.map Prod.fst ∧ kt tenv u.T u.k u.k = true then
        match (appHead D a.s a.us.length u.k).bind ap, a.s.params.map Prod.snd,
          appK tenv u.T (us.map Prod.snd) with
        | some (ks, k), A0 :: As, some k' =>
          if (tyBeq A0 u.A && Sub k .any && argKindsOk As ks (us.map Prod.snd)) = true then
            [(a.G, a.c, k')] else []
        | _, _, _ => []
      else []
    | _, _ => []

/-- What `build` reads, with the applications `A` of the query, the terms `Y` that hold values of their
types, and the predicates that have a Boolean value. -/
def appBuild [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (Y : List (List SmtTerm × TRef))
    (A : List AppTerm) : BuildSig :=
  { linkBuild R r L V with apps := linkApps R r L A, known := Y, bools := boolT R }

/-- The typings of the applications `A` of the function value of the term `t`, of a result of the type
`U`, which has the parameters bound to the arguments if `dep` says so, where `alts` gives the conditions
for the arguments, of the types and the kinds that the applied function reads. -/
def appStepWith (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm)
    (alts : List Ty → List LK → List SmtTerm → List (List SmtTerm × List CVar)) (t : TRef) (U : Ty)
    (dep : Bool) : List (List SmtTerm × TRef) :=
  A.flatMap fun a =>
    if a.z = t.z ∧ linkKindTo R r L t.tenv t.T t.k t.k = true then
      match (appHead (dataOf r) a.s a.us.length t.k).bind (L.sig R).apps, a.s.params.map Prod.snd with
      | some (ks, k), A0 :: As => if tyBeq A0 t.A then
          (alts As ks a.us).map
            fun (G, ctx') => (a.G ++ G, ⟨t.tenv, if dep then ctx' else t.ctx, a.c, k, U, a.s.ret⟩)
        else []
      | _, _ => []
    else []

/-- The typings of the applications `A` of the function value of the term `t`, of parameters `ps` and
of a result of the type `U`, which has the parameters bound to the arguments if `dep` says so, where
the terms `known` and `Y` hold values of their types. -/
def appStepAt [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (Y : List (List SmtTerm × TRef))
    (known : List TRef) (A : List AppTerm) (t : TRef) (ps : List Param) (U : Ty) (dep : Bool) : List (List SmtTerm × TRef) :=
  appStepWith R r L A (argAlts (appBuild R r L V Y A) R.total (linkKindTo R r L) known t.tenv t.ctx ps) t U
    dep

/-- The variables `u` and `u'` of contexts have the same value: their terms are one term of the query, and
only one value of their types is lowered to a value of it. -/
def linkSame (R : InputRead) (r : TermSteps) (L : Link) : CVar → CVar → Bool :=
  let P := linkPred R r L
  fun u u' => decide (u.t = u'.t) && (LK.eqB u.k u'.k && (tyBeq u.A u'.A &&
    (eqKindT (L.sig R).injSorts u.k && (hasK P.atomH P.depth [] u.T u.k && (hasK P.atomH P.depth [] u'.T u.k &&
      (plainQField (plainDatas (dataOf r)) u.A &&
        (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r)))))))))

/-- Those where an argument is a function value of `ws` whose typing isn't refuted. -/
def appOpenAt [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (Y : List (List SmtTerm × TRef))
    (known : List TRef) (ws : List ArgWit)
    (A : List AppTerm) (t : TRef) (ps : List Param) (U : Ty) (dep : Bool) :
    List (List SmtTerm × TRef) :=
  if ws.isEmpty then [] else
  appStepWith R r L A
    (openAlts (appBuild R r L V Y A) R.total (linkKindTo R r L) (linkSame R r L) known ws t.tenv U false []
      t.ctx ps) t U dep

/-- The typings of the applications `A` of the function value of the term `t`, where the terms
`known` hold values of their types and `ws` are the arguments where function values aren't of their
types. -/
def appStep [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (Y : List (List SmtTerm × TRef))
    (known : List TRef) (ws : List ArgWit)
    (A : List AppTerm) (t : TRef) : List (List SmtTerm × TRef) :=
  match fnParts t.T with
  | none => []
  | some (ps, U, dep) => appStepAt R r L V Y known A t ps U dep ++ appOpenAt R r L V Y known ws A t ps U dep

/-- The codes of the interpretations of the uninterpreted functions: the constants of the query that
the lowerings of their calls apply, function values of the types of the functions. Those of a
function at type arguments, which may have no interpretation, are such where one of the applications
`A` of the constant has a value. -/
def codeRefs (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) :
    List (List SmtTerm × TRef) :=
  L.υ.flatMap fun (f, c) =>
    match R.unintTys.find? (·.1 == L.fn f), L.ψ.lookup f,
      (sigsR r).find? fun s => decide (s.name = c) && s.params.isEmpty && !s.prop with
    | some (_, tps, T), some g, some s =>
      let t : TRef := ⟨[], [], .UConst (nm s.name) (s.toDef (dataOf r)).ty, .code g,
        tyAt (tps.zip ((L.θs.lookup f).getD [])) T, .IntegerType⟩
      if (L.θs.lookup f).isNone then [([], t)]
      else (A.filter fun a => decide (a.z = t.z) && decide (a.s.name = g) && !a.s.app &&
        ((a.s.params.map Prod.snd).head? matches some .IntegerType)).map fun a => (a.G, t)
    | _, _, _ => []

/-- The parameters of the type `T` of function values without their refinements. -/
def bareParams : Ty → Ty
  | .FunctionType Ts U => .FunctionType (Ts.map erase) U
  | .PiType ps U => .PiType (ps.map fun | .Param x T => .Param x (erase T)) U
  | T => T

/-- The variables among those `qs` of the query that `InputRead.CallsTyped` says of. -/
def givenVars (R : InputRead) (L : Link) (qs : List QVar) : List QVar :=
  let vs := R.vars.take L.outer
  qs.filter fun c => match vs.lookup c.x with
    | some T => tyBeq c.T (R.tyOf c.x T) && (fvT c.T).all (vs.map Prod.fst).contains
    | none => false

/-- The typed terms of the variables of `givenVars`. -/
def givenRefs (R : InputRead) (r : TermSteps) (L : Link) : List TRef :=
  let qs := qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
  declRefs ((givenVars R L qs).map (QVar.cvar (dataOf r))) (qs.map (QVar.cvar (dataOf r)))

/-- The typings of the applications `A` of the function value of the term `t`, whatever the
refinements of the parameters. -/
def givenStep [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (Y : List (List SmtTerm × TRef)) (known : List TRef) (A : List AppTerm) (t : TRef) : List (List SmtTerm × TRef) :=
  match fnParts (bareParams t.T) with
  | none => []
  | some (ps, U, dep) => appStepAt R r L V Y known A t ps U dep

/-- The typings of the parts and of the results of the interpretations of the uninterpreted functions
and of the values of the variables of the input: under total functions, those of the applications `A`
are of the types of the results whatever the refinements of the parameters
(`InputRead.CallsTyped`). -/
def givenAll [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (Y : List (List SmtTerm × TRef)) (known : List TRef) (A : List AppTerm) (sc : Scan) (n : Nat) : List (List SmtTerm × TRef) :=
  if R.total then
    let front := (givenRefs R r L).map (fun t => ([], t)) ++ codeRefs R r L A
    close (fun t => steps (dataOf r) R.ctors R.sorts (L.sig R).cmap sc t ++
      givenStep R r L V Y known A t) n front front
  else []

/-- The typing of the call `c` of the function of the query of the signature `s`, that the function of
the contract `d` is lowered to at the type arguments `θ`, of the kinds `ks` and `k`: where the
arguments are of the types of the parameters, the call holds a value of the type of the result. -/
def contractAt [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (Y : List (List SmtTerm × TRef))
    (known : List TRef) (s : Sig)
    (d : Contract) (θ : List Ty) (ks : List LK) (k : LK) (c : SmtTerm) :
    List (List SmtTerm × TRef) :=
  if spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (smtArgs c) = c then
    match valArgs V.vals (s.params.map Prod.snd) (smtArgs c) with
    | none => []
    | some N => (argAlts (appBuild R r L V Y []) R.total (linkKindTo R r L) known (bind_types d.tparams θ []) [] d.ps
      (s.params.map Prod.snd) ks (smtArgs c)).map
        fun (G, ctx') => (N ++ G, ⟨bind_types d.tparams θ [], ctx', c, k, d.U, s.ret⟩)
  else []

/-- The function of the contract `d` in the input has its body with the checks of the refinements of
its result, which have values where the refinements hold (`postTy`). -/
def contractOk (R : InputRead) (d : Contract) (θ : List Ty) : Bool :=
  (match lookup_fun R.funs d.f with
    | .Ok (.FunDef g tps ps _ _ b) => decide (g = d.f) && decide (tps = d.tparams) &&
        decide (ps = param_ids d.ps) && exprEq 1000 b (postBody d.U d.body)
    | _ => false) &&
  decide (param_ids d.ps).Nodup && (tenvOk R.sorts 32 (bind_types d.tparams θ []) &&
      hasTyFieldsB R.program && postTy R (bind_types d.tparams θ [])
        (paramsT R.program (bind_types d.tparams θ []) d.ps []) d.U) &&
    decide (d.tparams.length = θ.length) && tysAtB [] θ θ && R.contractArgs θ

/-- The typings of the calls among `C` of the functions of the input whose results are of refined
types, by their contracts (`InputRead.ContractsHold`), under total functions, where these calls have
values in the input. -/
def contractResults [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (Y : List (List SmtTerm × TRef))
    (known : List TRef)
    (C : List SmtTerm) : List (List SmtTerm × TRef) :=
  if R.total then R.contracts.flatMap fun d =>
    (L.callInsts d.f).flatMap fun o =>
    let θ := o.getD []
    match (L.sig R).funs d.f o with
    | some (g, ks, k) =>
      match (sigsR r).find? fun s => decide (s.name = g) && !s.prop with
      | some s => if contractOk R d θ then C.flatMap (contractAt R r L V Y known s d θ ks k) else []
      | none => []
    | none => []
  else []

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- What the applications of `A` say: they are calls of functions of the query, which have values
where their conditions don't hold. -/
def AppTermsOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (M : SmtModel)
    (A : List AppTerm) : Prop :=
  ∀ a ∈ A, a.s ∈ S ∧ a.c = spine (.UConst (nm a.s.name) (a.s.toDef D).ty) (a.z :: a.us) ∧
    ((∃ g ∈ a.G, __smtx_model_eval M g = .Boolean true) ∨ Called G O P D S M a.c)

omit [FunTyping] in
/-- The function that `appHead` gives, as the kind of the function value and the function of the
query say. -/
theorem appHead_spec {D : List Data} {s : Sig} {n : Nat} {k : LK} {g : Id}
    (h : appHead D s n k = some g) :
    (k = .code g ∧ s.app = false ∧ s.name = g ∧
      (foDatas D).all (foData D (foDatas D)) = true ∧
      ∃ As, s.params.map Prod.snd = .IntegerType :: As ∧ ∀ A ∈ As, qArgF D (foDatas D) A = true) ∨
    k = .fn g n ∧ s.app = true := by
  unfold appHead at h
  split at h
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := h
    split at h4
    · next As hA => exact .inl ⟨rfl, h1, h2, h3, As, hA, List.all_eq_true.mp h4⟩
    · cases h4
  · split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact .inr ⟨by rw [hc.2], hc.1⟩
    · cases h
  · cases h

/-- The application of the function value `v`, whose lowering the term `a.z` holds, to the values
`vs`, whose lowerings the terms `a.us` hold, has a value, whose lowering the term `a.c` holds, where
`a.c` is a call that has a value. -/
theorem app_value [G.Reads] [G.Unfolds] [ByResults] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    {M : SmtModel} (hc : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {s : Sig} (hs : s ∈ sigsR r) {z : SmtTerm} {us : List SmtTerm} {A0 : Ty} {As : List Ty}
    (hps : s.params.map Prod.snd = A0 :: As)
    (hcall : Called G O (linkProgram R r L) (dataOf r) (sigsR r) M
      (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)))
    {k0 : LK} {g : Id} (hg : appHead (dataOf r) s us.length k0 = some g) {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {v w : Value}
    (hz : __smtx_model_eval M z = trV (dataOf r) w) (hw : HasV (dataOf r) w A0)
    (hv : Has (L.sig R).kinds (CodeTy O R L) k0 v)
    (hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k0 v w
      (linkCT O (linkCd O R.program) R L)) {vs ws : List Value}
    (hus : us.map (__smtx_model_eval M) = ws.map (trV (dataOf r)))
    (hws : List.Forall₂ (HasV (dataOf r)) ws As)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) :
    ∃ n v' w', apply O R.program true n v vs = .Ok v' ∧
      __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)) =
        trV (dataOf r) w' ∧ HasV (dataOf r) w' s.ret ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v' w' (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨s', hs', us', vs', hl, hus', hvs', n, q, hres⟩ := hcall
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss hargs
  have hvs0 := hvs'
  rw [hps] at hvs0
  obtain ⟨f0, vs1, hf0, hvs1, rfl⟩ := List.forall₂_cons_right_iff.mp hvs0
  simp only [List.map_cons, List.cons.injEq] at hus'
  have htf : trV (dataOf r) f0 = trV (dataOf r) w := hus'.1.symm.trans hz
  have hta : vs1.map (trV (dataOf r)) = ws.map (trV (dataOf r)) := hus'.2.symm.trans hus
  have hev : ∀ x, applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef (dataOf r)).ty))
      ((f0 :: vs1).map (trV (dataOf r))) = x →
      __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)) = x := by
    intro x hx
    rw [eval_spine _ _ _ rfl]
    simp only [List.map_cons] at hx ⊢
    rw [hus'.1, hus'.2]
    exact hx
  have hct := call_ty' hO hty hS hP n
  rcases appHead_spec hg with ⟨rfl, happ, rfl, hpd, As', hps', hqa⟩ | ⟨rfl, happ⟩
  · -- a function of the query applies the code
    rw [hps] at hps'
    cases hps'
    rcases hres with ⟨hp, hf⟩ | ⟨ha, -⟩
    swap
    · rw [happ] at ha; cases ha
    have hcv : CodeTy O R L s.name v := by cases hv with | code h => exact h
    obtain ⟨ps, b, e, j, B, rfl, rfl, hj, hb⟩ := vk_code_clo hvk
    obtain ⟨i, rfl⟩ := hasV_int hf0
    simp only [trV, SmtValue.Numeral.injEq] at htf
    subst htf
    obtain ⟨gg, hgg, hcong, hex⟩ := hL.apps _ _ _ hk _ hcv _ _ hj hb _ _ hvs hvks
    have hn : ¬ n ≤ 0 := by
      intro h0; rw [fcallA, dite_eq_left h0] at hf; cases hf
    have hf' := hf
    rw [fcall_graph hgg hn] at hf'
    have hsd : DataOk (dataOf r) := hS.data
    have hse := trVs_canonDs hsd hpd vs1 ws As (fun T h => (qArgF_spec (hqa T h)).1)
      (fun T h => (qArgF_spec (hqa T h)).2) (hasVs_iff.mpr hvs1) (hasVs_iff.mpr hws) hta
    rw [hcong _ (.IntV i :: ws) (by simp only [canonDs, hse])] at hf'
    obtain ⟨m, v', hv', hvk'⟩ := hex _ hf'
    exact ⟨m, v', q, hv', hev _ ((hc n).1 s hs hp [] _ _ hvs' hf), hct.1 s hs hp [] _ _ hvs' hf, hvk'⟩
  · -- a dispatcher applies the function value
    obtain ⟨ha, f, xs, he, hf⟩ : s.app = true ∧ ∃ f xs, f0 :: vs1 = f :: xs ∧
        fapply G O (linkProgram R r L) n f xs = .Ok q := by
      rcases sres_cases hP hs hres with ⟨h, -⟩ | ⟨-, h⟩
      · rw [happ] at h; cases h
      · exact ⟨happ, h⟩
    cases he
    have hcv : CodeTy O R L g v := by cases hv with | fn h => exact h
    obtain ⟨j, ps, hvr, rfl, hnd, hlen⟩ := hvk
    have hAS := hP.app hs happ
    have hws' : List.Forall₂ (HasV (dataOf r)) (mkClo g ps j :: ws) (s.params.map Prod.snd) := by
      rw [hps]; exact .cons hw hws
    obtain ⟨m, q', hq', htq⟩ := hAS.2.2.2.2.1 n _ _ q _ ws hvs' hws'
      (by simp only [List.map_cons, htf, hta]) hf
    obtain ⟨ps', b, e, rfl⟩ := codeTy_clo hcv
    obtain ⟨B, hj, hb⟩ : ∃ B, codesAt (linkCT O (linkCd O R.program) R L) g
        (codesT O R.program (linkCd O R.program)) j = some B ∧ B (.ClosureV ps' b e) := by
      cases hvr with
      | mk hj hb => exact ⟨_, hj, hb⟩
    obtain ⟨gg, hgg, -, hex⟩ := hL.apps _ _ _ hk _ hcv _ _ hj hb _ _ hvs hvks
    have hm := fapply_mkClo_fuel hq'
    have hq2 := hq'
    rw [fapply_mkClo hgg hnd _ (by
      rw [hlen, ← List.length_map (f := __smtx_model_eval M), hus, List.length_map]) hm] at hq2
    obtain ⟨m', v', hv', hvk'⟩ := hex _ hq2
    refine ⟨m', v', q', hv', ?_, hAS.2.2.2.1 m _ _ q' hws' hq', hvk'⟩
    rw [← htq]
    exact hev _ ((hc n).2.1 s hs happ _ _ _ hvs' hf)

/-- The arguments of `primTerms` have values, integers and Booleans, which their terms hold. -/
theorem primTerms_ok (hO : O.Sound) (hTW : O.TypingWF R.program) {D : List Data} {K : CMap}
    {C : Codes} {CT : DCodes} {M : SmtModel} {tenv : List TypeBinding} {ctx : List CVar}
    {bs : List Binding} (hc : CtxOk D O R.program K C CT M tenv ctx bs) :
    ∀ {as : List Expr} {us : List (SmtTerm × SK)}, primTerms tenv ctx as = some us →
      ∃ vs, eval_list O R.program true 0 (.Env tenv bs) as = .Ok vs ∧
        (us.map Prod.fst).map (__smtx_model_eval M) = vs.map (trV D) ∧
        SK.hasL (us.map Prod.snd) vs := by
  intro as
  induction as with
  | nil => intro us h; cases h; exact ⟨[], by rw [eval_list], rfl, trivial⟩
  | cons e es ih =>
    intro us h
    unfold primTerms at h
    split at h
    swap
    · cases h
    next p ps hp hps =>
    cases h
    obtain ⟨vs, h1, h2, h3⟩ := ih hps
    obtain ⟨v, hv, hev, hk⟩ : ∃ v, eval O R.program true 0 (.Env tenv bs) e = .Ok v ∧
        __smtx_model_eval M p.1 = trV D v ∧ p.2.has v := by
      unfold primTerm at hp
      split at hp
      · cases hp; exact ⟨_, by rw [eval], by simp [__smtx_model_eval, trV], _, rfl⟩
      · cases hp; exact ⟨_, by rw [eval], by simp [__smtx_model_eval, trV], _, rfl⟩
      · obtain ⟨u, hu, hp⟩ := Option.bind_eq_some_iff.mp hp
        split at hp
        swap
        · cases hp
        next hpl =>
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
        obtain ⟨bs0, v, w, hl, he, -, ⟨ht, -⟩, hvk⟩ := ctx_find hc hu
        have hh := tyK_has hO hTW hk ht
        have hpv : Inox.Encoded.IsPrim v = true := by
          rcases SK.prim_cases (tyK_prim hk) with rfl | rfl <;> obtain ⟨_, rfl⟩ := hh <;> rfl
        rw [vk_prim_eq hvk hpv hpl] at he
        exact ⟨v, by rw [eval]; simp only [env_vars, hl], he, hh⟩
      · cases hp
    exact ⟨v :: vs, by rw [eval_list, hv, h1], by simp only [List.map_cons, hev, h2], hk, h3⟩

/-- Integers and Booleans that `argKindsOk` accepts are of the types and the kinds. -/
theorem argKindsOk_ok {D : List Data} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ {As : List Ty} {ks : List LK} {ss : List SK} {vs : List Value},
      argKindsOk As ks ss = true → SK.hasL ss vs →
      List.Forall₂ (HasV D) vs As ∧ Has T Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs vs CT
  | [], [], [], [], _, _ => ⟨.nil, .tupleNil, trivial⟩
  | A :: As, k :: ks, s :: ss, v :: vs, h, ⟨hv, hvs⟩ => by
    simp only [argKindsOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hA, hs⟩, hk⟩, h⟩ := h
    have hs := SK.prim_cases hs
    obtain ⟨h1, h2, h3⟩ := argKindsOk_ok (D := D) (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT) h hvs
    have hp : Inox.Encoded.IsPrim v = true := by
      rcases hs with rfl | rfl <;> obtain ⟨_, rfl⟩ := hv <;> rfl
    have hvv : VK K C k v v CT := by
      cases k <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hk
      · subst hk; obtain ⟨_, rfl⟩ := hv; exact ⟨⟨_, rfl⟩, rfl⟩
      · exact ⟨hp, rfl⟩
      · exact vk_any.mpr (.prim hp)
      · subst hk; obtain ⟨_, rfl⟩ := hv; exact ⟨⟨_, rfl⟩, rfl⟩
    have hh : Has T Cd k v := by
      cases k <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hk
      · subst hk; obtain ⟨_, rfl⟩ := hv; exact .int _
      · exact .prim hp
      · exact .any _
      · subst hk; obtain ⟨_, rfl⟩ := hv; exact .bool _
    refine ⟨.cons ?_ h1, .tupleCons hh h2, hvv, h3⟩
    rw [tyBeq_eq _ _ hA]
    rcases hs with rfl | rfl <;> obtain ⟨_, rfl⟩ := hv <;> simp [skTy, HasV]
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [SK.hasL] at h
  | [], [], [], _ :: _, _, h => by simp [SK.hasL] at h
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ => by simp [argKindsOk] at h

/-- The applications of the query are those that `linkApps` says. -/
theorem linkApps_ok [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    {A : List AppTerm} (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) :
    AppsOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (linkApps R r L A) := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  intro tenv ctx bs y as Gs t k hc hm
  unfold linkApps at hm
  split at hm
  swap
  · cases hm
  next u us hu hus =>
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
  split at hm
  swap
  · cases hm
  next hz =>
  obtain ⟨hz, hau, hkt⟩ := hz
  split at hm
  swap
  · cases hm
  next ks k1 A0 As k2 hhd hps hk2 =>
  split at hm
  swap
  · cases hm
  next hb =>
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨hA0, hpl⟩, hks⟩ := hb
  obtain h := List.mem_singleton.mp hm
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨has, hac, hcall⟩ := hA a ha
  rcases hcall with h | hcall
  · exact .inl h
  rw [hac] at hcall
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  obtain ⟨bs0, f, w, hl, hzv, hwA, ⟨hf, -⟩, hvk⟩ := ctx_find hc hu
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) codesT_plain hO hTW _ _ _ _ hkt bs0 f w hf hvk
  obtain ⟨vs, hvs, hevs, hkvs⟩ := primTerms_ok hO hTW hc hus
  obtain ⟨hws, hh, hvks⟩ := argKindsOk_ok (D := dataOf r) (T := (L.sig R).kinds) (Cd := CodeTy O R L)
    (K := (L.sig R).cmap) (C := codesT O R.program (linkCd O R.program))
    (CT := linkCT O (linkCd O R.program) R L) hks hkvs
  obtain ⟨n, v', w', hv', hev, -, hvk'⟩ :=
    app_value hO hty hS hP hL hM.1 has hps hcall hg hgk (hz ▸ hzv) (tyBeq_eq _ _ hA0 ▸ hwA) hvh hvk
      (hau ▸ hevs) hws hh hvks
  -- the value is an integer or a Boolean, as the type of the function value says
  have hk' : k.prim = true ∧ k.has v' := by
    unfold appK at hk2
    split at hk2
    swap
    · cases hk2
    next ps U dep hparts =>
    split at hk2
    swap
    · cases hk2
    next hpk =>
    have hf' := has_type_fnBase hO hTW hf
    exact ⟨tyK_prim hk2, tyK_has hO hTW hk2 (has_type_result hO hTW hparts hf'
      (paramsTyped_prims hO hTW (tenv := tenv) (bs := bs0) hpk hkvs) hv')⟩
  obtain ⟨hpk, hk'⟩ := hk'
  have hp : Inox.Encoded.IsPrim v' = true := by
    rcases SK.prim_cases hpk with rfl | rfl <;> obtain ⟨_, rfl⟩ := hk' <;> rfl
  rw [vk_prim_eq hvk' hp hpl] at hev
  exact .inr ⟨v', evs_of_apply hO hTW (holdsEval_program hO hRsp hTW) hl hvs hv' hpk hk', hk', hpk, hac ▸ hev⟩

/-- The typings that `appStepWith` gives of a term `t` hold where the term holds a value `v` of its
type, where one of the conditions of `alts` holds or the arguments have values of which `Q` is true
(`halts`), and where the results of `v` at such arguments are of the type `U`. -/
theorem appStepWith_okAt [ByResults] [PerLink O R L] [G.Reads] [G.Unfolds] [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {t : TRef}
    {bs : List Binding}
    (hctx : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t.tenv t.ctx bs) {v w : Value}
    (ht : HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (.Env t.tenv bs) t.z t.k t.T t.A v w)
    {ps : List Param} {U : Ty} {dep : Bool} {W : Env → Ty → Value → Prop} {Q : List Value → List CVar → Prop}
    {alts : List Ty → List LK → List SmtTerm → List (List SmtTerm × List CVar)}
    (halts : ∀ As ks us ws0 G ctx', List.Forall₂ (HasV (dataOf r)) ws0 As →
      us.map (__smtx_model_eval M) = ws0.map (trV (dataOf r)) → (G, ctx') ∈ alts As ks us →
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws, Q vs ctx' ∧ List.Forall₂ (HasV (dataOf r)) ws As ∧
          us.map (__smtx_model_eval M) = ws.map (trV (dataOf r)) ∧
          Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) ∧
          VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
            (linkCT O (linkCd O R.program) R L) ∧
          ∃ bs', CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
              (linkCT O (linkCd O R.program) R L) M t.tenv ctx' bs' ∧
            (∀ z ∈ fvT U, lookup_var (bindArgs ps vs bs) z = lookup_var bs' z) ∧
            ∀ q, W (.Env t.tenv (bindArgs ps vs bs)) U q → W (.Env t.tenv bs') U q)
    (hres : ∀ s n g ks k, appHead (dataOf r) s n t.k = some g → (L.sig R).apps g = some (ks, k) →
      Has (L.sig R).kinds (CodeTy O R L) t.k v → ∀ vs ctx', Q vs ctx' →
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ∀ m q,
          apply O R.program true m v vs = .Ok q →
            O.has_type R.program (.Env t.tenv (if dep then bindArgs ps vs bs else bs)) q U = true ∧
              W (.Env t.tenv (if dep then bindArgs ps vs bs else bs)) U q) :
    GHoldAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M W (appStepWith R r L A alts t U dep) := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro G' t' hG'
  unfold appStepWith at hG'
  obtain ⟨a, ha, hG'⟩ := List.mem_flatMap.mp hG'
  obtain ⟨has, hac, hcall⟩ := hA a ha
  split at hG'
  swap
  · cases hG'
  next hz =>
  obtain ⟨hz, hkt⟩ := hz
  split at hG'
  swap
  · cases hG'
  next ks k A0 As hhd hps =>
  split at hG'
  swap
  · cases hG'
  next hA0 =>
  obtain ⟨⟨G1, ctx'⟩, hG1, he⟩ := List.mem_map.mp hG'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  rcases hcall with ⟨x, hx, h⟩ | hcall
  · exact .inl ⟨x, List.mem_append_left _ hx, h⟩
  rw [hac] at hcall
  obtain ⟨hzv, hwA, ⟨hvT, -⟩, hvk⟩ := ht
  have hwA0 : HasV (dataOf r) w A0 := tyBeq_eq _ _ hA0 ▸ hwA
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) codesT_plain hO hTW _ _ _ _ hkt bs v w hvT hvk
  -- the arguments have values of the types of the parameters of the function of the query
  obtain ⟨ws0, hws0, hus0⟩ : ∃ ws0, List.Forall₂ (HasV (dataOf r)) ws0 As ∧
      a.us.map (__smtx_model_eval M) = ws0.map (trV (dataOf r)) := by
    obtain ⟨s', hs', us', vs', hl, hus', hvs', -⟩ := hcall
    have hhead := congrArg smtHead hl
    have hargs := congrArg smtArgs hl
    simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
    have hss := sig_eq_of_name hS.nodup has hs' (nm_inj (uconst_inj hhead))
    subst hss hargs
    rw [hps] at hvs'
    obtain ⟨f0, vs1, -, hvs1, rfl⟩ := List.forall₂_cons_right_iff.mp hvs'
    simp only [List.map_cons, List.cons.injEq] at hus'
    exact ⟨vs1, hvs1, hus'.2⟩
  rcases halts _ _ _ _ _ _ hws0 hus0
    hG1 with ⟨x, hx, h⟩ | ⟨vs, ws, hvs, hws, hus, hvh', hvks, bs', hctx', ha', hWb⟩
  · exact .inl ⟨x, List.mem_append_right _ hx, h⟩
  refine .inr ?_
  obtain ⟨n, v', w', hv', hev, hw', hvk'⟩ :=
    app_value hO hty hS hP hL hM.1 has hps hcall hg hgk (hz ▸ hzv) hwA0 hvh hvk hus hws hvh' hvks
  obtain ⟨hres', hW⟩ := hres _ _ _ _ _ hg hgk hvh vs ctx' hvs hvh' n v' hv'
  cases dep
  · exact ⟨bs, hctx, v', w', ⟨hac ▸ hev, hw', ⟨hres', vk_all hvk'⟩, hvk'⟩, hW⟩
  · exact ⟨bs', hctx', v', w', ⟨hac ▸ hev, hw',
      ⟨(has_type_agree hTW ha').symm.trans hres', vk_all hvk'⟩, hvk'⟩, hWb _ hW⟩

/-- The typings that `appStepAt` gives of a term `t` hold where the term holds a value `v` of its type,
and where the results of `v` at arguments of the types of the parameters `ps` are of the type `U`. -/
theorem appStepAt_okAt [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {t : TRef}
    {bs : List Binding}
    (hctx : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t.tenv t.ctx bs) {v w : Value}
    (ht : HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (.Env t.tenv bs) t.z t.k t.T t.A v w)
    {ps : List Param} {U : Ty} {dep : Bool} {W : Env → Ty → Value → Prop}
    (hres : ∀ s n g ks k, appHead (dataOf r) s n t.k = some g → (L.sig R).apps g = some (ks, k) →
      Has (L.sig R).kinds (CodeTy O R L) t.k v → ∀ vs, ParamsTyped O R.program (.Env t.tenv bs) vs ps →
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ∀ m q,
          apply O R.program true m v vs = .Ok q →
            O.has_type R.program (.Env t.tenv (if dep then bindArgs ps vs bs else bs)) q U = true ∧
              W (.Env t.tenv (if dep then bindArgs ps vs bs else bs)) U q) :
    GHoldAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M W (appStepAt R r L V Y known A t ps U dep) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hD := dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
  have hb : BuildXOk (appBuild R r L V Y A) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M :=
    buildX_ok (c := appBuild R r L V Y A) hO hTW hty hw hD codesT_plain (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := V) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts (hM.1 1) hY
  exact appStepWith_okAt hO hTW hty hsrc hP hL hM hA hctx ht
    (Q := fun vs _ => ParamsTyped O R.program (.Env t.tenv bs) vs ps)
    (fun _ _ _ _ _ _ hws0 hus0 hm => (argAlts_ok (c := appBuild R r L V Y A) hO hTW (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit)
      (linkApps_ok hO hRsp hTW hty hsrc hP hL hM hA)
      (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩) hb
      (linkKindTo_ok (r := r) codesT_plain hO hTW) hk hctx hws0 hus0 hm).imp_right
        fun ⟨vs, ws, h1, h2, h3, h4, h5, h6⟩ =>
          ⟨vs, ws, h1, h2, h3, h4, h5, _, h6, fun _ _ => rfl, fun _ h => h⟩)
    fun s n g ks k hg hgk hh vs _ hvs => hres s n g ks k hg hgk hh vs hvs

/-- `appStepAt_okAt`, of the types of the results only. -/
theorem appStepAt_ok [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {t : TRef}
    {bs : List Binding}
    (hctx : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t.tenv t.ctx bs) {v w : Value}
    (ht : HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (.Env t.tenv bs) t.z t.k t.T t.A v w)
    {ps : List Param} {U : Ty} {dep : Bool}
    (hres : ∀ s n g ks k, appHead (dataOf r) s n t.k = some g → (L.sig R).apps g = some (ks, k) →
      ∀ vs, ParamsTyped O R.program (.Env t.tenv bs) vs ps →
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ∀ m q,
          apply O R.program true m v vs = .Ok q →
            O.has_type R.program (.Env t.tenv (if dep then bindArgs ps vs bs else bs)) q U = true) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (appStepAt R r L V Y known A t ps U dep) :=
  (appStepAt_okAt hO hRsp hTW hty hsrc hP hG hL hM hw hit hvals hY hk hA hctx ht (W := fun _ _ _ => True)
    fun s n g ks k hg hgk _ vs hvs hh m q ha => ⟨hres s n g ks k hg hgk vs hvs hh m q ha, trivial⟩).hold

/-- The variables that `linkSame` accepts have the same value. -/
theorem linkSame_ok [ByResults] [PerLink O R L] (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hD : DataOk (dataOf r))
    (hT : LinkTyped O R r L) {M : SmtModel} :
    SameOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (linkSame R r L) := by
  rintro u u' h E E' v w v' w' ⟨he, hA, ⟨ht, -⟩, hr⟩ ⟨he', hA', ⟨ht', -⟩, hr'⟩
  simp only [linkSame, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hz, hk, hAA, heq, hk1, hk2, hqf, hpd⟩ := h
  have hAt := atomsOk_link (r := r) (L := L) (C := codesT O R.program (linkCd O R.program))
    (CT := linkCT O (linkCd O R.program) R L) hO hTW
    (Cd := CodeTy O R L) (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h)
    (fun _ _ _ _ _ _ _ => by rw [codesT_plain]) fun g T v h1 h2 h3 => codeTy_of_typed h1 h2 h3
  have hh : ∀ {T : Ty} {k : LK} {E : List Binding} {v : Value},
      hasK (linkPred R r L).atomH (linkPred R r L).depth [] T k = true →
      O.has_type R.program (.Env [] E) v T = true → Has (L.sig R).kinds (CodeTy O R L) k v :=
    fun h hv => hasK_sound (m := sizeOf _ + 1) hO hTW (fun _ h => h)
      (fun tenv T k h bs v _ hv => hAt.has tenv T k h bs v hv) _ h (Nat.lt_succ_self _) hv
  have hww : w = w' := trV_inj_plain hD hpd _ _ _ hqf hA (tyBeq_eq _ _ hAA ▸ hA')
    (he.symm.trans (hz ▸ he'))
  subst hww
  exact Inox.Lowered.vk_inj_eq hT.inj.1 hT.inj.2.1 hT.inj.2.2 codesT_plain (hh hk1 ht) heq (hh hk2 ht') hr (LK.eqB_eq _ _ hk ▸ hr')

/-- The typings that `appOpenAt` gives of a term hold where the term holds a value of its type. -/
theorem appOpenAt_ok [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {t : TRef}
    {bs : List Binding}
    (hctx : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t.tenv t.ctx bs) {v w : Value}
    (ht : HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (.Env t.tenv bs) t.z t.k t.T t.A v w)
    {ps : List Param} {U : Ty} {dep : Bool}
    (hparts : fnParts t.T = some (ps, U, dep)) {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (appOpenAt R r L V Y known ws A t ps U dep) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hD := dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
  have hb : BuildXOk (appBuild R r L V Y A) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M :=
    buildX_ok (c := appBuild R r L V Y A) hO hTW hty hw hD codesT_plain (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := V) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts (hM.1 1) hY
  unfold appOpenAt
  split
  · exact fun _ _ h => absurd h List.not_mem_nil
  exact (appStepWith_okAt hO hTW hty hsrc hP hL hM hA hctx ht (ps := ps) (W := fun _ _ _ => True)
    (Q := fun vs _ => ParamsOpen O R.program (.Env t.tenv bs) vs ps)
    (fun _ _ _ _ _ _ hws0 hus0 hm => (openAlts_ok (c := appBuild R r L V Y A) hO hTW (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit)
      (linkApps_ok hO hRsp hTW hty hsrc hP hL hM hA)
      (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩) hb hD (ownNames_plain codesT_plain)
      (fun _ => trivial) (linkKindTo_ok (r := r) codesT_plain hO hTW) hk (linkSame_ok hO hTW hD hL.typed) hws
      hctx (fun _ _ => rfl) hws0 hus0 hm).imp_right
        fun ⟨vs, ws, h1, h2, h3, h4, h5, bs1, h6, h7⟩ =>
          ⟨vs, ws, h1, h2, h3, h4, h5, bs1, h6, h7, fun _ _ => trivial⟩)
    fun _ _ _ _ _ _ _ _ _ _ hvs _ _ _ ha =>
      ⟨has_type_result_open hO hTW hparts ht.2.2.1.1 hvs ha, trivial⟩).hold

/-- The typings that `appStep` gives of a term hold where the term holds a value of its type. -/
theorem appStep_ok [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {t : TRef}
    (ht : RefHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t) {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (appStep R r L V Y known ws A t) := by
  obtain ⟨bs, hctx, v, w, hv⟩ := ht
  unfold appStep
  split
  · exact fun _ _ h => absurd h List.not_mem_nil
  · next hparts =>
    intro G' t' hm
    rcases List.mem_append.mp hm with hm | hm
    swap
    · exact appOpenAt_ok hO hRsp hTW hty hsrc hP hG hL hM hw hit hvals hY hk hA hctx hv hparts hws G' t' hm
    refine appStepAt_ok hO hRsp hTW hty hsrc hP hG hL hM hw hit hvals hY hk hA hctx hv
      (fun _ _ _ _ _ _ _ _ hvs _ _ _ ha => has_type_result hO hTW hparts hv.2.2.1.1 hvs ha) G' t' hm

/-- The constants of `codeRefs` hold the interpretations of the uninterpreted functions, at their types,
unless one of the conditions holds. -/
theorem codeRefs_ok [ByResults] (hL : LinkTruth O R r L G) {M : SmtModel}
    (hc : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hS : SigOk (dataOf r) (sigsR r)) {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A)
    {Gs : List SmtTerm} {t : TRef} (ht : (Gs, t) ∈ codeRefs R r L A) :
    t.tenv = [] ∧ t.ctx = [] ∧ ((∃ g ∈ Gs, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
          (linkCT O (linkCd O R.program) R L) M (.Env [] []) t.z t.k t.T t.A v w ∧
        R.InterpOf t.T v) := by
  obtain ⟨⟨f, c⟩, hm, ht⟩ := List.mem_flatMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next f' tps T g s hfd hg hs =>
  have hsm := List.mem_of_find?_eq_some hs
  have hsc := List.find?_some hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at hsc
  obtain ⟨⟨rfl, hsp⟩, hpr⟩ := hsc
  obtain ⟨gc, j, hgc, hj, hcase⟩ := (hL.codes f _ g hm hg).2 f' tps T hfd
  have hz : __smtx_model_eval M (.UConst (nm s.name) (s.toDef (dataOf r)).ty) =
      .Numeral j := by
    have h := (hc 1).1 s hsm hpr [] [] (.IntV j) (by rw [hsp]; exact .nil)
      (by rw [fcall_graph hgc (by decide)]; exact hj)
    simpa only [List.map_nil, applyAll, trV] using h
  have hint : HasV (dataOf r) (.IntV j) .IntegerType := by simp [HasV]
  split at ht
  · next hθ =>
    rw [List.mem_singleton] at ht
    cases ht
    refine ⟨rfl, rfl, .inr ?_⟩
    rcases hcase with ⟨w, B, hcd, hjB, hB, hT, hr, -⟩ | ⟨hn, -⟩
    · obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
      have hvk := vk_code_of (K := (L.sig R).cmap) hjB hB
      exact ⟨_, .IntV j, ⟨hz, hint, ⟨hT, vk_all hvk⟩, hvk⟩, hr⟩
    · exact absurd (Option.isNone_iff_eq_none.mp hθ) hn
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    cases he
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha
    obtain ⟨ham, ⟨⟨haz, hag⟩, haa⟩, hap⟩ := ha
    rcases hcase with ⟨w, B, hcd, hjB, hB, hT, hr, -⟩ | ⟨-, hst⟩
    · obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
      have hvk := vk_code_of (K := (L.sig R).cmap) hjB hB
      exact .inr ⟨_, .IntV j, ⟨hz, hint, ⟨hT, vk_all hvk⟩, hvk⟩, hr⟩
    -- without an interpretation, the application has no value
    obtain ⟨has, hac, hcall⟩ := hA a ham
    rcases hcall with h | hcall
    · exact .inl h
    exfalso
    rw [hac] at hcall
    obtain ⟨s', hs', us', vs', hl, hus', hvs', n, q, hres⟩ := hcall
    have hhead := congrArg smtHead hl
    have hargs := congrArg smtArgs hl
    simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
    have hss := sig_eq_of_name hS.nodup has hs' (nm_inj (uconst_inj hhead))
    subst hss hargs
    rcases hres with ⟨-, hf⟩ | ⟨h, -⟩
    swap
    · rw [haa] at h; cases h
    cases hps : a.s.params.map Prod.snd with
    | nil => rw [hps] at hap; simp at hap
    | cons A0 As =>
      rw [hps] at hap hvs'
      have hA0 : A0 = .IntegerType := by
        cases A0 <;> simp at hap ⊢
      subst hA0
      obtain ⟨f0, vs1, hf0, -, rfl⟩ := List.forall₂_cons_right_iff.mp hvs'
      obtain ⟨i, rfl⟩ := hasV_int hf0
      simp only [List.map_cons, List.cons.injEq, haz, hz, trV, SmtValue.Numeral.injEq] at hus'
      obtain ⟨gg, hgg, hstk⟩ := hst vs1
      have hn : ¬ n ≤ 0 := by
        intro h0; rw [fcallA, dite_eq_left h0] at hf; cases hf
      rw [hag, fcall_graph hgg hn, ← hus'.1, hstk] at hf
      cases hf

omit [FunTyping] in
theorem param_ids_bare : ∀ ps : List Param,
    param_ids (ps.map fun | .Param x T => .Param x (erase T)) = param_ids ps
  | [] => rfl
  | .Param _ _ :: ps => by simp only [List.map_cons, param_ids, param_ids_bare ps]

omit [FunTyping] in
/-- The type of the result of a function value at arguments of the types of the parameters of
`bareParams`. -/
theorem resultTy_bare (hO : O.Sound) (hTW : O.TypingWF R.program) {T : Ty} {ps : List Param} {U : Ty}
    {dep : Bool} (h : fnParts (bareParams T) = some (ps, U, dep)) {tenv : List TypeBinding}
    {vars : List Binding} {vs : List Value}
    (hvs : ParamsTyped O R.program (.Env tenv vars) vs ps) :
    ∃ vars', resultTy (.Env tenv vars) T vs = some (.Env tenv vars', U) ∧
      ∀ z, lookup_var (if dep then bindArgs ps vs vars else vars) z = lookup_var vars' z := by
  cases T <;> simp only [bareParams, fnParts, reduceCtorEq] at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨vars, rfl, fun _ => rfl⟩
    · cases h
  · split at h
    · next hn =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [decide_eq_true_eq] at hn
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids _) vs (by
        rw [Inox.Simplified.param_ids_length]
        exact Inox.Typing.params_have_types_length hO _ _ (params_have_types_of hTW hvs))
      refine ⟨append_env bs vars, ?_, fun z => (lookup_bindArgs hn hbs).symm⟩
      rw [param_ids_bare] at hbs
      simp only [resultTy, hbs]
    · cases h

/-- The typings of `givenStep` hold where the function value of the term is one of those that `S`
reaches, and those of its applications are such values. -/
theorem givenStep_ok [ByResults] [PerLink O R L] [G.Reads] [G.Unfolds] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A)
    {S : Env → Ty → Value → Prop} (hS : ResultsTyped O R.program S) {t : TRef}
    (ht : RefHoldAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (Reached O R.program S) t) :
    GHoldAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (Reached O R.program S) (givenStep R r L V Y known A t) := by
  unfold givenStep
  split
  · intro _ _ h; cases h
  next ps U dep hparts =>
  obtain ⟨bs, hctx, v, w, hv, hr⟩ := ht
  refine appStepAt_okAt hO hRsp hTW hty hsrc hP hG hL hM hw hit hvals hY hk hA hctx hv
    fun s n g ks k hg hgk hh vs hvs hHas m q ha => ?_
  have hcv : CodeTy O R L g v := by
    rcases appHead_spec hg with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hh <;> cases hh <;> assumption
  have hargs := hL.args g ks k v vs hgk hcv hHas
  obtain ⟨vars', hT, hl⟩ := resultTy_bare hO hTW hparts hvs
  exact ⟨(has_type_agree hTW fun z _ => hl z).trans (hS _ _ _ hr _ _ _ _ _ hT hargs ha),
    .agree (.result hr hT hargs ha) fun z _ => hl z⟩

/-- The typings of `givenAll` hold. -/
theorem givenAll_ok [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
        (R.CallsTyped O L.outer)
        (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) (n : Nat) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (givenAll R r L V Y known A (typedScan R r L) n) := by
  unfold givenAll
  split
  swap
  · intro _ _ h; cases h
  next htot =>
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hD := dataOk_of_check hsrc'.1.1.1.1
  have hSg := sigOk_of_check hD (foData_of_source hsrc) hsrc'.1.1.1.2
  obtain ⟨⟨E, hE, hC, -⟩, -⟩ := hV
  have hC := hC htot
  have h0 : GHoldAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (Reached O R.program (R.Given L.outer E))
      ((givenRefs R r L).map (fun t => ([], t)) ++ codeRefs R r L A) := by
    intro G' t' hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
      cases he
      have hvs := varsHold_of hE hM.2.1
      refine .inr (declRefs_holdAt hTW (fun c hc => (List.mem_append.mp hc).elim (fun hc => ?_) (hvs c))
        (fun c hc v bs hx hl => ?_) _ ht)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        exact hvs _ (List.mem_map_of_mem (List.mem_of_mem_filter hq))
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        have hq := (List.mem_filter.mp hq).2
        split at hq
        swap
        · cases hq
        next T hT =>
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hq
        have he := tyBeq_eq _ _ hq.1
        simp only [QVar.cvar] at hx hl ⊢
        rw [he] at hl hq ⊢
        exact .agree (.base (.var hT hq.2 hx)) hl
    · obtain ⟨hte, hct, h | ⟨v, w, hv, hi⟩⟩ := codeRefs_ok hL hM.1 hSg hA hm
      · exact .inl h
      · exact .inr ⟨[], by rw [hct]; trivial, v, w, by rw [hte]; exact hv, by
          rw [hte]; exact .base (.code hi)⟩
  refine (close_soundAt (fun t ht G' t' hm => ?_) _ _ _ h0 h0).hold
  rcases List.mem_append.mp hm with hm | hm
  · refine steps_soundAt hO hTW hD codesT_plain.repTyped hK (fun hp hr => .part hr hp) hty hsat.1
      (constDefs_ok hty hsat.1 fun c hc => ?_)
      (fun _ h => absurd h List.not_mem_nil) (foCtors_plain (plainSorts_ok L R)) (anyFields_link L R) ht G' t' hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact hsat.2 t ht
  · exact givenStep_ok hO hRsp hTW hty hsrc hP hG hL hM hsat.1 hit hvals hY hk hA hC ht G' t' hm

/-! ## The applications where function values fail -/

/-- The values of the type `T`, one of `clTy` without function values or where functions are partial, are
of its erasure too: they are the values of type-checked closures, and those of the erasure all are
(`totalTy`, `typedPart`). -/
def upTyped (R : InputRead) (T : Ty) : Bool :=
  R.clTy T && (!R.total && typedPart R.ctors R.sorts (erase T) ||
    totalTy R.ctors R.sorts (erase T))

omit [FunTyping] in
theorem upTyped_sound (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {T : Ty}
    (h : upTyped R T = true) {E : List Binding} (E' : List Binding) {v : Value}
    (hv : O.has_type R.program (.Env [] E) v T = true) :
    O.has_type R.program (.Env [] E') v (erase T) = true := by
  simp only [upTyped, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have ht := tcv_of_clTy hO hTW h.1 hv
  rcases h.2 with ⟨hp, hT⟩ | hT
  · exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hp]) hT
      (erase_erase T) E' ht
  · exact hTW.detC _ _ (typed_of_tcv hO hTW _ (.inr hT) (erase_erase T) E' ht)

mutual
/-- The values of the type are of its erasure too, where `tot` says that functions are total and `up` that
those of a type of datatypes, sets or maps are: those of a type of sets, bags or maps also are where the
values of the types of their parts are of the erasures of these. -/
def upErase (tot : Bool) (up : Ty → Bool) : Ty → Bool
  | .RefinementType _ U _ => upErase tot up U
  | .TupleType Ts => upErases tot up Ts
  | .FunctionType Ts U => !tot || totalFnTy (fun _ => false) (.FunctionType Ts U)
  | .PiType ps U => !tot || totalFnTy (fun _ => false) (.PiType ps U)
  | .SetType T => sameClosed [] (.SetType T) (erase (.SetType T)) || up (.SetType T) || upErase tot up T
  | .BagType T => sameClosed [] (.BagType T) (erase (.BagType T)) || up (.BagType T) || upErase tot up T
  | .MapType K V => sameClosed [] (.MapType K V) (erase (.MapType K V)) || up (.MapType K V) ||
      upErase tot up K && upErase tot up V
  | T => sameClosed [] T (erase T) || up T
/-- `upErase` of each type. -/
def upErases (tot : Bool) (up : Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => upErase tot up T && upErases tot up Ts
end

omit [FunTyping] in
mutual
theorem upErase_sound (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) :
    ∀ {T : Ty}, upErase R.total (upTyped R) T = true → ∀ {E : List Binding} (E' : List Binding) {v : Value},
      O.has_type R.program (.Env [] E) v T = true →
      O.has_type R.program (.Env [] E') v (erase T) = true
  | .RefinementType x U p, h, E, E', v, hv => by
    rw [upErase] at h
    rw [erase]
    (rw [(hTW.so hO).has_type] at hv <;> try twf)
    simp only [Bool.and_eq_true] at hv
    exact upErase_sound hO hTW h E' hv.1
  | .TupleType Ts, h, E, E', v, hv => by
    rw [upErase] at h
    rw [erase]
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
    exact (has_type_tuple hO hTW).mpr ⟨vs, rfl, upErases_sound hO hTW h E' hvs⟩
  | .FunctionType Ts U, h, E, E', v, hv => by
    rw [upErase, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact has_type_erase_isFn hO hTW rfl
      (fun ht => totalFnTy_mono (fun _ h => by cases h) (h.resolve_left (by simp [ht]))) hv E'
  | .PiType ps U, h, E, E', v, hv => by
    rw [upErase, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact has_type_erase_isFn hO hTW rfl
      (fun ht => totalFnTy_mono (fun _ h => by cases h) (h.resolve_left (by simp [ht]))) hv E'
  | .SetType T, h, E, E', v, hv => by
    rw [upErase, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact (has_type_sameClosed hTW h E E' v).symm.trans hv
    · exact upTyped_sound hO hTW h E' hv
    · obtain ⟨b, xs, rfl, he, hx, hd⟩ := (has_type_set hO hTW).1 hv
      rw [erase]
      refine (has_type_set hO hTW).2 ⟨b, xs, rfl, ?_, fun x hm => upErase_sound hO hTW h E' (hx x hm), hd⟩
      rw [env_types, resolve_empty hO] at he ⊢
      rw [he, erase_erase]
  | .BagType T, h, E, E', v, hv => by
    rw [upErase, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact (has_type_sameClosed hTW h E E' v).symm.trans hv
    · exact upTyped_sound hO hTW h E' hv
    · obtain ⟨b, xs, rfl, he, hx, hd⟩ := (has_type_bag hO hTW).1 hv
      rw [erase]
      refine (has_type_bag hO hTW).2 ⟨b, xs, rfl, ?_,
        fun x n hm => ⟨(hx x n hm).1, upErase_sound hO hTW h E' (hx x n hm).2⟩, hd⟩
      rw [env_types, resolve_empty hO] at he ⊢
      rw [he, erase_erase]
  | .MapType K V, h, E, E', v, hv => by
    rw [upErase, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | h
    · exact (has_type_sameClosed hTW h E E' v).symm.trans hv
    · exact upTyped_sound hO hTW h E' hv
    · obtain ⟨a, b, es, d, rfl, ha, hb, hd, hes, hn⟩ := (has_type_map hO hTW).1 hv
      rw [erase]
      refine (has_type_map hO hTW).2 ⟨a, b, es, d, rfl, ?_, ?_, upErase_sound hO hTW h.2 E' hd,
        fun k w hm => ⟨upErase_sound hO hTW h.1 E' (hes k w hm).1, upErase_sound hO hTW h.2 E' (hes k w hm).2⟩, hn⟩
      · rw [env_types, resolve_empty hO] at ha ⊢
        rw [ha, erase_erase]
      · rw [env_types, resolve_empty hO] at hb ⊢
        rw [hb, erase_erase]
  | .IntegerType, h, E, E', v, hv | .BooleanType, h, E, E', v, hv | .UnitType, h, E, E', v, hv
  | .CharType, h, E, E', v, hv | .RealType, h, E, E', v, hv | .StringType, h, E, E', v, hv
  | .BVType _ _, h, E, E', v, hv | .FPType _ _, h, E, E', v, hv | .RoundingModeType, h, E, E', v, hv
  | .TypeParameter _, h, E, E', v, hv | .ADTType _ _, h, E, E', v, hv | .PropType, h, E, E', v, hv
  | .SigmaType _ _, h, E, E', v, hv => by
    rw [upErase] at h
    · rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact (has_type_sameClosed hTW h E E' v).symm.trans hv
      · exact upTyped_sound hO hTW h E' hv
    all_goals simp
theorem upErases_sound (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) :
    ∀ {Ts : List Ty}, upErases R.total (upTyped R) Ts = true → ∀ {E : List Binding} (E' : List Binding)
      {vs : List Value}, List.Forall₂ (fun v t => O.has_type R.program (.Env [] E) v t = true) vs Ts →
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] E') v t = true) vs (erase_all Ts)
  | [], _, _, _, _, .nil => by rw [erase_all]; exact .nil
  | T :: Ts, h, E, E', v :: vs, .cons hv hvs => by
    rw [upErases, Bool.and_eq_true] at h
    rw [erase_all_cons]
    exact .cons (upErase_sound hO hTW h.1 E' hv) (upErases_sound hO hTW h.2 E' hvs)
end

omit [FunTyping] in
/-- The erasure of a type of function values is the type of its erased parts. -/
theorem erase_fnParts {T : Ty} {ps : List Param} {U : Ty} {dep : Bool}
    (hT : fnParts T = some (ps, U, dep)) :
    erase T = .FunctionType (erase_all (param_types ps)) (erase U) := by
  cases T <;> simp only [fnParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    have : param_types (Ts.map (.Param "")) = Ts := by
      induction Ts with
      | nil => rfl
      | cons T Ts ih => simp_all [param_types]
    rw [erase, this]
  · next qs W =>
    split at hT
    swap
    · cases hT
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    have : ∀ ps : List Param, erase_params ps = erase_all (param_types ps) := by
      intro ps
      induction ps with
      | nil => simp [erase_params, param_types]
      | cons p ps ih => cases p; simp [erase_params, param_types, ih]
    rw [erase, this]

omit [FunTyping] in
/-- The value of an application of a function value of the erasure of a type is of the erasure of the
type of the results, at arguments of the erasures of the types of the parameters. -/
theorem has_type_result_erase (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {T : Ty} {ps : List Param} {U : Ty} {dep : Bool} (hT : fnParts T = some (ps, U, dep))
    {E : List Binding} {f : Value} (hf : O.has_type P (.Env [] E) f (erase T) = true)
    {vs : List Value} (hvs : List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) vs
      (erase_all (param_types ps))) {n : Int} {r : Value} (ha : apply O P true n f vs = .Ok r)
    (E' : List Binding) : O.has_type P (.Env [] E') r (erase U) = true := by
  rw [erase_fnParts hT] at hf
  obtain ⟨qs, b, e, rfl, -, hf, -⟩ := (has_type_fn hO hTW).mp hf
  rw [← apply_with_answer'] at ha
  exact has_type_erase_env hTW
    ((fht_with hO hTW hf hTW.consistentC ha).2 ((have_types_iff hO hTW).mpr hvs))

/-- The constants `xs` are lowerings of values of the types of `ps`, of the kinds `ks`, of the types
`As` of the query. -/
def argsFit (tot : Bool) (up : Ty → Bool) (kt : KindTo) : List Param → List LK → List Ty → List ArgConst → Bool
  | [], [], [], [] => true
  | .Param _ T :: ps, k :: ks, A :: As, (_, k0, B) :: xs =>
    kt [] T k0 k && tyBeq A B && upErase tot up T && argsFit tot up kt ps ks As xs
  | _, _, _, _ => false

/-- The terms of the constants `xs`. -/
def argTerms (D : List Data) (xs : List ArgConst) : List SmtTerm :=
  xs.map fun x => .UConst x.1 (trT D x.2.2)

/-- The values that the constants of the arguments hold are those that the function value is applied
to. -/
theorem argsFit_sound (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {D : List Data}
    {K : CMap} {C : Codes} {CT : DCodes} {N : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {kt : KindTo} (hkt : KindToOk O R.program K C CT N Cd kt) {M : SmtModel} :
    ∀ {ps : List Param} {ks : List LK} {As : List Ty} {xs : List ArgConst} {ctx : List CVar}
      {vs : List Value} {E : List Binding}, argsFit R.total (upTyped R) kt ps ks As xs = true →
      vs.length = ps.length → CtxOk D O R.program K C CT M [] (argCtx D ctx ps xs) (bindArgs ps vs E) →
      CtxOk D O R.program K C CT M [] ctx E ∧
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] []) v t = true) vs
        (erase_all (param_types ps)) ∧
      ∃ ws, List.Forall₂ (HasV D) ws As ∧
        (argTerms D xs).map (__smtx_model_eval M) = ws.map (trV D) ∧
        Has N Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs ws CT
  | [], [], [], [], _, [], _, _, _, hc => by
    refine ⟨hc, by simp [param_types], [], .nil, rfl, .tupleNil, ?_⟩
    simp [VKs]
  | [], [], [], [], _, _ :: _, _, _, hl, _ => by simp at hl
  | .Param _ _ :: _, _ :: _, _ :: _, (_, _, _) :: _, _, [], _, _, hl, _ => by simp at hl
  | .Param x T :: ps, k :: ks, A :: As, (a, k0, B) :: xs, ctx, v :: vs, E, h, hl, hc => by
    simp only [argsFit, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hk, hA⟩, hT⟩, h⟩ := h
    have hA := tyBeq_eq _ _ hA
    subst hA
    obtain ⟨⟨-, ⟨w, he, hw, ⟨hv, -⟩, hvk⟩, hc⟩, hvs, ws, h1, h2, h3, h4⟩ :=
      argsFit_sound hO hTW hkt h (by simpa using hl) hc
    obtain ⟨hh, hvk⟩ := hkt _ _ _ _ hk _ v w hv hvk
    refine ⟨hc, ?_, w :: ws, .cons hw h1, ?_, .tupleCons hh h3, ?_⟩
    · rw [param_types, erase_all_cons]
      exact .cons (upErase_sound hO hTW hT [] hv) hvs
    · simp only [argTerms, List.map_cons, List.cons.injEq] at h2 ⊢
      exact ⟨he, h2⟩
    · simp only [VKs]; exact ⟨hvk, h4⟩
  | [], _ :: _, _, _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, _, h, _, _
  | [], [], [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, h, _, _
  | _ :: _, _ :: _, [], _, _, _, _, h, _, _ | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _ => by
    simp [argsFit] at h

/-- The values of the type `U` of the kind `k` that are lowered to the same value of the type `A` of
the query are the same. -/
def resultApart (R : InputRead) (r : TermSteps) (L : Link) (U : Ty) (k : LK) (A : Ty) : Bool :=
  let P := linkPred R r L
  eqKindT (L.sig R).injSorts k && hasK P.atomH P.depth [] U k &&
    hasK P.atomH P.depth [] (erase U) k && plainQField (plainDatas (dataOf r)) A &&
    (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r)))

/-- The conditions where the terms `a` and `b` don't hold the same value. -/
def notSame (a b : SmtTerm) : Option (List SmtTerm) :=
  if a = b then some []
  else if __smtx_typeof a = .RegLan ∨ __smtx_typeof a = .None then none
  else some [.not (.eq a b)]

omit [FunTyping] in
theorem notSame_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {a b : SmtTerm}
    {G : List SmtTerm} (h : notSame a b = some G) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      __smtx_model_eval M a = __smtx_model_eval M b := by
  unfold notSame at h
  split at h
  next hab => exact .inr (hab ▸ rfl)
  split at h
  · cases h
  next hT =>
  cases h
  obtain ⟨hR, hN⟩ := not_or.mp hT
  obtain ⟨b', hb⟩ := Inox.Extend.eval_eq_bool' (__smtx_model_eval M a) (__smtx_model_eval M b)
  cases b'
  · refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [__smtx_model_eval, hb]
    rfl
  · exact .inr (Inox.TypedTerms.eval_eq_of_def hty hw hR hN hb)

/-- The applications of `A` to the arguments `w` where a function value isn't of its type: where they
apply this value (`notSame`), these have no value of the type of the results, whose typing at the term of the application, where they had
one, one of the conditions of `linkBuild` contradicts. -/
def appFails [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (A : List AppTerm) (w : ArgWit) :
    List SmtTerm :=
  let D := dataOf r
  (A.flatMap fun a =>
    if (fnParts w.T).isSome = true ∧ a.us = argTerms D w.xs ∧
        linkKindTo R r L [] (erase w.T) w.t.k w.t.k = true then
      match notSame a.z w.t.z, (appHead D a.s a.us.length w.t.k).bind (L.sig R).apps,
        a.s.params.map Prod.snd with
      | some Z, some (ks, k), A0 :: As =>
        if tyBeq A0 w.t.A && argsFit R.total (upTyped R) (linkKindTo R r L) w.ps ks As w.xs then
          ((if sameClosed [] w.U (erase w.U) then [[]] else []) ++
            if resultApart R r L w.U k a.s.ret then
              build (linkBuild R r L V) 12 true [] (if w.dep then argCtx D w.ctx w.ps w.xs else w.ctx) a.c
                k w.U a.s.ret
            else []).map fun G => Inox.TypedTerms.orAll (a.G ++ (Z ++ G)) (.not w.con)
        else []
      | _, _, _ => []
    else []).filter fun c => decide (__smtx_typeof c = .Bool)

/-- What `appFails` says holds where the model takes the arguments of `w`. -/
theorem appFails_hold [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {w : ArgWit}
    (h : WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w) :
    ∀ c ∈ appFails R r L V A w, __smtx_model_eval M c = .Boolean true := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro c hc
  obtain ⟨hc, htb⟩ := List.mem_filter.mp hc
  rw [decide_eq_true_eq] at htb
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨has, hac, hcall⟩ := hA a ha
  split at hc
  swap
  · cases hc
  next hz =>
  obtain ⟨hT, hus, hkt⟩ := hz
  have hT := ArgWit.parts hT
  split at hc
  swap
  · cases hc
  next Z ks k A0 As hZ hhd hps =>
  split at hc
  swap
  · cases hc
  next hfit =>
  rw [Bool.and_eq_true] at hfit
  obtain ⟨hA0, hfit⟩ := hfit
  obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hc
  refine Inox.TypedTerms.orAll_true hty hw htb ?_
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  rcases hcall with ⟨x, hx, h⟩ | hcall
  · exact .inl ⟨x, List.mem_append_left _ hx, h⟩
  rw [hac] at hcall
  obtain ⟨E, f, f', hE, ⟨hzv, hwA, ⟨hfT, -⟩, hfk⟩, -, ⟨h0, -⟩ | ⟨-, vs, hlen, hctx, hfail⟩⟩ := h
  · right
    simp only [__smtx_model_eval, ArgWit.con] at h0 ⊢
    rw [h0]; rfl
  rcases notSame_ok hty hw hZ with ⟨x, hx, h⟩ | hz
  · exact .inl ⟨x, List.mem_append_right _ (List.mem_append_left _ hx), h⟩
  have hwA0 : HasV (dataOf r) f' A0 := tyBeq_eq _ _ hA0 ▸ hwA
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) codesT_plain hO hTW _ _ _ _ hkt E f f' hfT hfk
  obtain ⟨-, hvs, ws, hws, hev, hvh', hvks⟩ :=
    argsFit_sound hO hTW (linkKindTo_ok (r := r) codesT_plain hO hTW) hfit hlen hctx
  obtain ⟨n, v', w', hv', hev, hw', hvk'⟩ :=
    app_value hO hty hS hP hL hM.1 has hps hcall hg hgk (hz.trans hzv) hwA0 hvh hvk (hus ▸ hev) hws
      hvh' hvks
  have hre := fun E' => has_type_result_erase hO hTW hT (has_type_erase_env hTW (E' := []) hfT) hvs hv' E'
  have hno := hfail.2 n v' hv'
  rcases List.mem_append.mp hG1 with hG1 | hG1
  · -- the type of the results is its erasure
    split at hG1
    swap
    · cases hG1
    next hsame => exact absurd ((has_type_sameClosed hTW hsame _ [] v').trans (hre [])) hno
  split at hG1
  swap
  · cases hG1
  next hap =>
  simp only [resultApart, Bool.and_eq_true] at hap
  obtain ⟨⟨⟨⟨heq, hk1⟩, hk2⟩, hqf⟩, hpd⟩ := hap
  have hb := build_ok (c := linkBuild R r L V) hO hTW hty hw hD codesT_plain (fkOf_ok false _) hpr
    (fun _ _ _ _ h => by cases h) (cmpTy_ok hO hTW)
    (linkBuild_key (r := r) (V := V) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts
    (hM.1 1) (fun _ _ h => absurd h List.not_mem_nil) 12
  have hctx' : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M []
      (if w.dep then argCtx (dataOf r) w.ctx w.ps w.xs else w.ctx)
      (if w.dep then bindArgs w.ps vs E else E) := by
    cases w.dep
    · exact hE
    · exact hctx
  rcases hb _ _ _ _ _ _ _ _ _ hctx' ⟨w', hw', hac ▸ hev⟩ hG1 with ⟨x, hx, h⟩ | ⟨v0, w0, he0, hw0, hv0, hr0⟩
  · exact .inl ⟨x, List.mem_append_right _ (List.mem_append_right _ hx), h⟩
  refine absurd ?_ hno
  have hww : w' = w0 := trV_inj_plain hD hpd _ _ _ hqf hw' (hw0 rfl).1
    (hev.symm.trans ((congrArg (__smtx_model_eval M) hac).symm.trans he0))
  subst hww
  have hAt := atomsOk_link (r := r) (L := L) (C := codesT O R.program (linkCd O R.program))
    (CT := linkCT O (linkCd O R.program) R L) hO hTW
    (Cd := CodeTy O R L) (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h) (fun _ _ _ _ _ _ _ => rfl)
    fun g T v h1 h2 h3 => codeTy_of_typed h1 h2 h3
  have hh : ∀ {T : Ty} {E : List Binding} {v : Value},
      hasK (linkPred R r L).atomH (linkPred R r L).depth [] T k = true →
      O.has_type R.program (.Env [] E) v T = true → Has (L.sig R).kinds (CodeTy O R L) k v :=
    fun h hv => hasK_sound (m := sizeOf _ + 1) hO hTW (fun _ h => h)
      (fun tenv T k h bs v _ hv => hAt.has tenv T k h bs v hv) _ h (Nat.lt_succ_self _) hv
  have := Inox.Lowered.vk_inj_eq hL.typed.inj.1 hL.typed.inj.2.1 hL.typed.inj.2.2 codesT_plain
    (hh hk2 (hre [])) heq (hh hk1 hv0) hvk' hr0
  exact this ▸ hv0

/-- Where the call of a function of the input has a value, at values bound to the names `ids`, the call
of the function `g` of the query that it is lowered to has the lowering of this value at the lowerings
of the arguments, and the value is of the kind of the call. -/
theorem def_call_has [ByResults] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) {f g : Id} {ks : List LK} {k : LK}
    {o : Option (List Ty)} (hf : (L.sig R).funs f o = some (g, ks, k)) {θ : List Ty}
    (hθ : ∀ θ', o = some θ' → TysAt [] θ θ') {ids : List Id} (hnd : ids.Nodup)
    (hidl : ids.length = ks.length) {vs ws : List Value} {bs : List Binding}
    (hbs : bind_all ids vs = .Ok bs) (hlen : ids.length = ws.length)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) {n : Int} {a : Value}
    (ha : eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ (ids.map .Variable)) =
      .Ok a) :
    Has (L.sig R).kinds (CodeTy O R L) k a ∧ ∃ m q, fcall G O (linkProgram R r L) m g [] [] ws = .Ok q ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a q
        (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨bs', hbs'⟩ := bind_all_ok' (ids := ids) (vs := ws) hlen
  let Γ : Id → Option (Expr × LK) := fun x => ((ids.zip ks).lookup x).map fun k => (.Variable x, k)
  have hc : ((L.accepted R r).sig R).cmap = (L.sig R).cmap ∧
      ((L.accepted R r).sig R).kinds = (L.sig R).kinds := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have hf' : ((L.accepted R r).sig R).funs f o = some (g, ks, k) := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact hf
  have hlow : Lowers (((L.accepted R r).sig R).at []) Γ
      (.FunctionInvocation f θ (ids.map .Variable))
      (.FunctionInvocation g [] (ids.map .Variable)) k :=
    .call hf' hθ
      (lowers_vars (forall2_imp_mem (lookup_zip_kinds hnd hidl) fun x k' _ h => by
        simp only [Γ, h, Option.map_some]))
  have hEnv : EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).cmap
      (codesT O R.program (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) 0 Γ
      (.Env [] bs) (.Env [] bs') (linkCT O (linkCd O R.program) R L) := by
    rw [hc.1, hc.2]
    intro x y k' hx
    obtain ⟨k1, hk1, he⟩ := Option.map_eq_some_iff.mp hx
    cases he
    obtain ⟨v1, w1, h1, h2, h3, h4⟩ := lookup_kinds hbs hbs' hvs hvks x k' hk1
    exact ⟨v1, by simpa [env_vars] using h1, h3, w1, h4,
      fun _ _ => by rw [fevalA]; simpa [env_vars] using h2⟩
  obtain ⟨hh, q, hq, m, hm⟩ := hL.truth.value [] Γ _ _ k hlow 0 _ _ hEnv (tyOk_nil _ _) n a
    (Inox.Complete.feval_of_eval hO hRsp hTW ha)
  have hq' := hm m le_rfl
  rw [fevalA] at hq'
  have hl := Inox.Lowered.feval_list_vars (G := G) (O := O) (P := linkProgram R r L) (n := m)
    (env := .Env [] bs') (forall2_imp_mem (bind_lookups hnd hbs') fun x _ _ h => by
      simpa [env_vars] using h)
  simp only [hl] at hq'
  rw [hc.1] at hq
  rw [hc.2] at hh
  exact ⟨hh, m, q, hq', hq⟩

/-- Where the call of a function of the input has a value, at values bound to the names `ids`, the call
of the function `g` of the query that it is lowered to has the lowering of this value at the lowerings
of the arguments (`def_call_has`). -/
theorem def_call [ByResults] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) {f g : Id} {ks : List LK} {k : LK}
    {o : Option (List Ty)} (hf : (L.sig R).funs f o = some (g, ks, k)) {θ : List Ty}
    (hθ : ∀ θ', o = some θ' → TysAt [] θ θ') {ids : List Id} (hnd : ids.Nodup)
    (hidl : ids.length = ks.length) {vs ws : List Value} {bs : List Binding}
    (hbs : bind_all ids vs = .Ok bs) (hlen : ids.length = ws.length)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) {n : Int} {a : Value}
    (ha : eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ (ids.map .Variable)) =
      .Ok a) :
    ∃ m q, fcall G O (linkProgram R r L) m g [] [] ws = .Ok q ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a q
        (linkCT O (linkCd O R.program) R L) :=
  (def_call_has hO hRsp hTW hL hf hθ hnd hidl hbs hlen hvs hvks ha).2

/-- Where the contract of a function holds and the arguments are of the types of the parameters, its
call has a value in the input, of the type of the result, under total functions. -/
theorem contract_call (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hC : R.InterpsTyped O)
    (htot : R.total = true) {d : Contract} (hd : d ∈ R.contracts) {θ : List Ty}
    (hok : contractOk R d θ = true) {vs : List Value}
    (hvs : ParamsTyped O R.program (.Env (bind_types d.tparams θ []) []) vs d.ps) :
    ∃ n a bs, bind_all (param_ids d.ps) vs = .Ok bs ∧
      eval O R.program true n (.Env [] bs)
        (.FunctionInvocation d.f θ ((param_ids d.ps).map .Variable)) = .Ok a ∧
      O.has_type R.program (.Env (bind_types d.tparams θ []) (bindArgs d.ps vs [])) a d.U = true := by
  simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hfd, hnd⟩, ⟨hE, hF⟩, hpo⟩, hlθ⟩, -⟩, hθ⟩ := hok
  split at hfd
  swap
  · cases hfd
  next g tps ps pts rt b hlk =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfd
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := hfd
  have hb := exprEq_eq _ _ _ hb
  subst hb
  obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids d.ps) vs (by
    rw [Inox.Simplified.param_ids_length]
    exact Inox.Typing.params_have_types_length hO _ _ (params_have_types_of hTW.toAnswered hvs))
  have hdt := hC.1 d hd θ hlθ hθ vs bs hvs hbs
  obtain ⟨n', a, hev⟩ := hdt.2 htot
  have hres' := hdt.1 _ _ hev
  have hres : O.has_type R.program (.Env (bind_types d.tparams θ []) (bindArgs d.ps vs [])) a d.U =
      true := by
    rw [← hres']
    exact has_type_agree hTW fun z _ => by rw [← lookup_bindArgs (E := []) hnd hbs, append_env_nil]
  have hF := hasTyFieldsB_ok hF
  have hE := tenvOk_sound 32 hE
  have hEs : EnvT O R.program (paramsT R.program (bind_types d.tparams θ []) d.ps []) bs := by
    intro x T hx
    obtain ⟨v, hv, ht⟩ := paramsT_ok hO hTW hF hE envT_nil hvs x T hx
    exact ⟨v, by rw [← hv, ← lookup_bindArgs (E := []) hnd hbs, append_env_nil], ht⟩
  obtain ⟨m, hm⟩ := eval_postBody hO hTW hev (postTy_ok hO hRsp hTW hC hF hE hEs d.U hpo hres') hres'
  refine ⟨max m 0 + 1, a, bs, hbs, ?_, hres⟩
  have hl : eval_list O R.program true (max m 0 + 1) (.Env [] bs) ((param_ids d.ps).map .Variable) =
      .Ok vs := eval_list_vars (bind_lookups hnd hbs)
  rw [eval, hl]
  simp only [env_types]
  rw [call]
  have hlk' : lookup_fun R.funs d.f = .Ok (.FunDef d.f d.tparams (param_ids d.ps) pts rt
      (postBody d.U d.body)) := hlk
  simp only [show ¬ max m 0 + 1 ≤ 0 by omega, dite_false, InputRead.program, hlk', hbs]
  exact (eval_mono_all hO (by omega) _ _).ok hm

/-- The typings of `contractResults` hold: the calls of the functions of the input that have a value
of their declared type, at arguments of the types of the parameters, hold its lowering. -/
theorem contractResults_ok [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    (C : List SmtTerm) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (contractResults R r L V Y known C) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  have happs := linkApps_ok hO hRsp hTW hty hsrc hP hL hM (A := [])
    fun _ h => absurd h List.not_mem_nil
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro G' t' hG'
  unfold contractResults at hG'
  split at hG'
  swap
  · cases hG'
  next htot =>
  obtain ⟨d, hd, hG'⟩ := List.mem_flatMap.mp hG'
  obtain ⟨o, -, hG'⟩ := List.mem_flatMap.mp hG'
  simp only at hG'
  split at hG'
  swap
  · cases hG'
  next g ks k hf =>
  split at hG'
  swap
  · cases hG'
  next s hs =>
  split at hG'
  swap
  · cases hG'
  next hok =>
  obtain ⟨c, -, hG'⟩ := List.mem_flatMap.mp hG'
  unfold contractAt at hG'
  split at hG'
  swap
  · cases hG'
  next hsp =>
  split at hG'
  · cases hG'
  next N hN =>
  obtain ⟨⟨G1, ctx'⟩, hG1, he⟩ := List.mem_map.mp hG'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hsm := List.mem_of_find?_eq_some hs
  have hsc := List.find?_some hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsc
  obtain ⟨rfl, hpp⟩ := hsc
  rcases valArgs_ok hvals hN with ⟨x, hx, h⟩ | ⟨ws0, hws0, hus0⟩
  · exact .inl ⟨x, List.mem_append_left _ hx, h⟩
  have hb : BuildXOk (appBuild R r L V Y []) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M :=
    buildX_ok (c := appBuild R r L V Y []) hO hTW hty hw hD codesT_plain (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := V) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts (hM.1 1) hY
  rcases argAlts_ok (c := appBuild R r L V Y []) hO hTW (fkOf_ok false _) hpr
    (fun _ _ _ _ => boolT_ok hO hRsp hTW hit)
    happs
    (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩) hb
    (linkKindTo_ok (r := r) codesT_plain hO hTW) hk
    (bs := []) (ctx := []) trivial hws0 hus0 hG1 with ⟨x, hx, h⟩ | ⟨vs, ws, hvs, hws, hus, hvh, hvks, hctx'⟩
  · exact .inl ⟨x, List.mem_append_right _ hx, h⟩
  refine .inr ?_
  obtain ⟨n, a, bs0, hbs0, hev, hres⟩ := contract_call hO hRsp hTW hL.interps htot hd hok hvs
  simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, hnd⟩, -⟩, -⟩, hat⟩, -⟩ := hok
  have hidl := bind_all_length hbs0
  have hlen := Inox.Lowered.vks_length hvks
  obtain ⟨m, q, hq, hvk⟩ := def_call hO hRsp hTW hL hf (θ := o.getD [])
    (fun θ' h => by
      subst h
      exact tysAt_of hat) hnd (hidl.symm.trans hlen.2.symm) hbs0
    (hidl.symm.trans hlen.1) hvh hvks hev
  have hqv : HasV (dataOf r) q s.ret := (call_ty' hO hty hS hP m).1 s hsm hpp [] _ _ hws hq
  have hcv : __smtx_model_eval M c = trV (dataOf r) q := by
    rw [← hsp, eval_spine _ _ _ rfl, hus]
    exact (hM.1 m).1 s hsm hpp [] _ _ hws hq
  exact ⟨bindArgs d.ps vs [], hctx', a, q, hcv, hqv, ⟨hres, vk_all hvk⟩, hvk⟩

end Sound

/-- The function values of the arguments `w` at their type, unless they aren't of it, where the typing
of these values is decided (`has_type_of_open_fn`). -/
def fnRefs (R : InputRead) (w : ArgWit) : List (List SmtTerm × TRef) :=
  if w.det && (fnParts w.T).isSome &&
      decFnB R.ctors R.sorts (!R.total) (kindE (fkOf false R.program)) w.T &&
      domCheckP R.total w.ps then
    [([w.con], { w.t with tenv := [], ctx := w.ctx, T := w.T })]
  else []

/-- What `fnRefs` says holds where the model takes the arguments of `w`. -/
theorem fnRefs_hold [FunTyping] {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel} {w : ArgWit}
    (h : WitOk D O R.program K C CT M w) : GHold D O R.program K C CT M (fnRefs R w) := by
  intro G t hm
  unfold fnRefs at hm
  split at hm
  swap
  · cases hm
  next hc =>
  rw [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hd, hT⟩, hdec⟩, hdom⟩ := hc
  obtain ⟨E, f, f', hE, ⟨hz, hA, ⟨hfT, hall⟩, hk⟩, happ, ⟨-, hn⟩ | ⟨h1, -⟩⟩ := h
  · refine .inr ⟨E, hE, f, f', hz, hA, ⟨?_, hall⟩, hk⟩
    have : KeepsAdmitted O (.Program R.funs R.ctors R.sorts R.interps _ _) :=
      ‹KeepsAdmitted O R.program›
    exact has_type_of_open_fn hO hTW (part := !R.total) (fun hp => by
        cases ht : R.total <;> simp_all) (kindE_ok hO (fkOf_ok false _)) hdec (ArgWit.parts hT)
      (by
        have h := domCheckP_sound hdom
        cases ht : R.total <;> simpa [ht, totalFns] using h) (happ.1 hd) hfT hn
  · exact .inl ⟨_, List.mem_singleton_self _, h1⟩

/-- The calls of typing symbols that the definitions of the script name, and those on the sets whose
elements but one are the term of such a call. -/
def symCalls (r : TermSteps) : List SmtTerm :=
  let cs : List SmtTerm := (r.typingCalls.map __eo_to_smt).filterMap fun
    | .eq _ (.Apply h z) => some (.Apply h z)
    | _ => none
  (cs ++ cs.filterMap fun
    | .Apply h (.set_minus z _) => some (SmtTerm.Apply h z)
    | _ => none).eraseDups

/-- `appCall`, where the datatypes and the signatures of the query are `D` and `S`: read once for all
calls. -/
def appCallIn (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (c : SmtTerm) : Bool :=
  S.any fun s => decide (smtHead c = .UConst (nm s.name) (s.toDef D).ty) &&
    decide ((smtArgs c).length = s.params.length) && (s.app || ((L.sig R).apps s.name).isSome)

/-- `appCallIn`, which reads the call once for all signatures, and the type of a signature only where the name
is the one of the call. -/
def appCallInOnce (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (c : SmtTerm) : Bool :=
  match smtHead c with
  | .UConst n T =>
    let k := (smtArgs c).length
    S.any fun s => k == s.params.length && (n == nm s.name && decide (T = (s.toDef D).ty)) &&
      (s.app || ((L.sig R).apps s.name).isSome)
  | _ => false

@[csimp] theorem appCallIn_eq_once : @appCallIn = @appCallInOnce := by
  funext R L D S c
  unfold appCallIn appCallInOnce
  split
  · next n T h =>
    refine congrArg S.any (funext fun s => ?_)
    rw [h, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, SmtTerm.UConst.injEq]
    tauto
  · next h =>
    exact List.any_eq_false.mpr fun s _ => by simp [show smtHead c ≠ _ from fun e => h _ _ e]

/-- The call `c` is one of a function of the query that applies function values, to all its
arguments. -/
def appCall (R : InputRead) (r : TermSteps) (L : Link) (c : SmtTerm) : Bool :=
  appCallIn R L (dataOf r) (sigsR r) c

/-- The terms whose typings the definitions of the script name. -/
def typedArgs (r : TermSteps) : List SmtTerm :=
  ((r.typingCalls.map __eo_to_smt).filterMap fun
    | .eq _ (.Apply _ t) => some t
    | _ => none).eraseDups

/-- What a clause `(=> g (= a b))` of `E` says of the term of `t` where it is one of the sides: the
other side holds the same value where `g` holds, such as a call and the body of its function. -/
def eqSteps (E : List SmtTerm) (t : TRef) : List (List SmtTerm × TRef) :=
  E.filterMap fun
    | .imp g (.eq a b) =>
      if b = t.z ∨ a = t.z then
        if __smtx_typeof a ≠ .RegLan ∧ __smtx_typeof a ≠ .None ∧ __smtx_typeof g = .Bool then
          some (if g = .Boolean true then [] else [.not g], { t with z := if b = t.z then a else b })
        else none
      else none
    | _ => none

/-- `gs`, without those of the terms `seen` and with one of each term. -/
def firstOf (seen : List SmtTerm) : List (List SmtTerm × TRef) → List (List SmtTerm × TRef)
  | [] => []
  | g :: gs => if seen.contains g.2.z then firstOf seen gs else g :: firstOf (g.2.z :: seen) gs

theorem firstOf_sub : ∀ {gs : List (List SmtTerm × TRef)} {seen : List SmtTerm}, ∀ g ∈ firstOf seen gs, g ∈ gs
  | [], _, g, h => by cases h
  | g0 :: gs, seen, g, h => by
    unfold firstOf at h
    split at h
    · exact .tail _ (firstOf_sub g h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (firstOf_sub g h)

/-- What at most `n` steps of `eqSteps` from the terms `front` say, of the terms that they reach but those
`seen`: each term once, by the fewest steps. -/
def eqReach (E : List SmtTerm) : Nat → List SmtTerm → List (List SmtTerm × TRef) → List (List SmtTerm × TRef)
  | 0, _, _ => []
  | n + 1, seen, front =>
    let new := firstOf seen (close (eqSteps E) 1 [] front)
    if new.isEmpty then [] else new ++ eqReach E n (new.map (·.2.z) ++ seen) new

/-- What the equations of `E` say of the term of `t` at the terms that they relate it to, each by the
fewest equations: where every two of the terms have an equation, it is this one. -/
def eqPaths (E : List SmtTerm) (t : TRef) : List (List SmtTerm × TRef) :=
  eqReach E E.length [t.z] [([], t)]

/-- The typings that the calls of the typing symbols of types that are or hold function values give of
their terms (`deepRefs`, `symFnRefs`), where these hold values of the erased types by the typings `known` and `Y`
and through the applications `A`. -/
def deepSymRefs [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (Y : List (List SmtTerm × TRef))
    (known : List TRef) (A : List AppTerm) : List (List SmtTerm × TRef) :=
  let ways := argWays (appBuild R r L V Y A) R.total (linkKindTo R r L) known [] []
  deepRefs R r L V ways (symCalls r) ++ builtRefs R r L V ways (symCalls r) ++
    symFnRefs R r L V ways (symCalls r) ++ (guardRefs R r L ++ (freeRefs R r L (symCalls r)).map (([], ·)))

/-- The typing symbols of the types that mention variables of the input (`Link.tysD`), and none of the
parameters of dependent tuples, with the variables and their terms. -/
def depTys (R : InputRead) (r : TermSteps) (L : Link) : List (Id × LK × Ty × List CVar) :=
  let vs := (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).map
    (QVar.cvar (dataOf r))
  (L.tysD.map (·.1)).eraseDups.filterMap fun g =>
    if (L.tys.find? (·.1 == g)).isNone then
      match L.tysD.find? (·.1 == g) with
      | some (_, k, T, δ) =>
        if (fvT T).all fun x => δ.all (·.1 != x) then
          (ctxOver vs (fvT T)).map fun ctx => (g, k, T, ctx)
        else none
      | none => none
    else none

/-- The typings that the conditions of arguments read (`BuildSig.known`): those of the terms of the
typing symbols (`symRefs`, `deepSymRefs`), also of those of the types that mention variables of the
input (`depTys`), and the typings `kn`. -/
def knownRefs [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (kn : List (List SmtTerm × TRef))
    (known : List TRef) (A : List AppTerm) : List (List SmtTerm × TRef) :=
  let S := symRefs (linkBuild R r L V) (symCalls r) ++ ((depTys R r L).flatMap fun (g, k, T, ctx) =>
    symRefsIn (linkBuild R r L V) (symCalls r) g k T ctx) ++ kn
  S ++ deepSymRefs R r L V S known A

/-- A kind of function values, by their codes or as closures. -/
def fnValK : LK → Bool
  | .code _ | .fn _ _ => true
  | _ => false

/-- The arguments `us` of the types `As` of the query, of a function whose parameters are of the types
`Ts` in the input, that are function values of these types where the applications have values
(`Link.argTyped`), unless one of the conditions `G` holds. -/
def argRefsOf (R : InputRead) (L : Link) (G : List SmtTerm) :
    List Ty → List Ty → List SmtTerm → List (List SmtTerm × TRef)
  | T :: Ts, A :: As, u :: us =>
    let k := paramKind L.τ (L.ds R) L.fg (L.cg R) T
    (if isFnTy T && (L.argTyped R T && fnValK k) then
      [(G, ⟨[], [], u, k, erase T, A⟩)] else []) ++ argRefsOf R L G Ts As us
  | _, _, _ => []

/-- The typings of the arguments of the applications `A` of codes: where such an application has a
value, its arguments that are function values are of the types of the parameters of the function
values that it applies. -/
def argRefs (R : InputRead) (L : Link) (A : List AppTerm) : List (List SmtTerm × TRef) :=
  A.flatMap fun a =>
    if a.s.app then [] else
    match L.appTy R a.s.name, a.s.params.map Prod.snd with
    | some (.FunctionType Ts _), .IntegerType :: As => argRefsOf R L a.G Ts As a.us
    | _, _ => []

/-- The variables of the input of types of function values that have refinements, or that mention variables that
the query has no terms for, such as uninterpreted functions, at the erasure of these types, where the typings
give it: always under partial functions, and where the parameters have no refinements under total ones
(`has_type_erase_isFn`). -/
def openRefs (R : InputRead) (r : TermSteps) (L : Link) : List TRef :=
  let vs := (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).map (QVar.cvar (dataOf r))
  vs.filterMap fun c =>
    if ((ctxOver vs (fvT c.T)).isNone || !tyEq 100 (erase c.T) c.T) && isFnTy c.T && (!R.total || totalFnTy R.detTy c.T) then
      some ⟨[], [], c.t, c.k, erase c.T, c.A⟩ else none

/-- The definitions `defs` of constants as data, other than Booleans: as constructions, fields or conditionals. -/
def dataConsts (defs : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  defs.filter fun d => (match d.1 with
    | .UConst _ .Bool => false
    | _ => true) && match smtHead d.2 with
    | .DtCons _ _ _ | .DtSel _ _ _ _ | .ite _ _ _ => true
    | _ => false

/-- The definitions `defs` of constants as integers by calls or by constants, such as those of the codes of lambdas, and
those as data (`dataConsts`), such as of a bag that a lambda captures, with the definitions of the constants in them in
their places, where there are any. -/
def nestedConsts (defs : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  let ds := (defs.filter fun d => (match d.1 with
    | .UConst _ .Int => true
    | _ => false) && (match smtHead d.2 with
    | .UConst _ _ => true
    | _ => false)) ++ dataConsts defs
  let σ := Inox.Rules.bindsOf ds
  ds.filterMap fun d => let t := Inox.Rules.normT σ 8 d.2; if t = d.2 then none else some (d.1, t)

theorem nestedConsts_ok {M : SmtModel} {defs : List (SmtTerm × SmtTerm)} (h : DefsOk M defs) :
    DefsOk M (nestedConsts defs) := by
  intro p hp
  unfold nestedConsts at hp
  extract_lets ds σ at hp
  obtain ⟨d, hd, hp⟩ := List.mem_filterMap.mp hp
  dsimp only at hp
  split at hp
  · cases hp
  cases hp
  have hds : ∀ d ∈ ds, __smtx_model_eval M d.1 = __smtx_model_eval M d.2 := fun d hd =>
    (List.mem_append.mp hd).elim (fun hd => h d (List.mem_filter.mp hd).1) fun hd => h d (List.mem_filter.mp hd).1
  refine (hds d hd).trans (Inox.Rules.eval_normT (fun e he => ?_) 8 d.2).symm
  obtain ⟨d', hd', he⟩ := List.mem_filterMap.mp he
  split at he
  · next s T hs =>
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨⟨hc.1.1.1, hc.1.2⟩, ?_⟩
      have := hds d' hd'
      rw [hs, __smtx_model_eval] at this
      exact this
    · cases he
  · cases he

/-- The terms `rs`, and those that the definitions `defs` of the script say equal to them, such as the
constant that an instance names a lambda with, also with the definitions of the constants in these in place (`nestedConsts`). -/
def aliasRefs (defs : List (SmtTerm × SmtTerm)) (rs : List TRef) : List TRef :=
  let front := rs.map fun t => (([] : List SmtTerm), t)
  let defs := defs ++ nestedConsts defs
  (close (aliasSteps defs) defs.length front front).filterMap fun (G, t) =>
    if G.isEmpty then some t else none

/-- The terms of `aliasRefs` hold values of their types where those that it reads do. -/
theorem aliasRefs_hold [FunTyping] {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes}
    {CT : DCodes} {M : SmtModel} {defs : List (SmtTerm × SmtTerm)} (hd : DefsOk M defs) {rs : List TRef}
    (h : RefsHold D O P K C CT M rs) : RefsHold D O P K C CT M (aliasRefs defs rs) := by
  have hd : DefsOk M (defs ++ nestedConsts defs) := List.forall_mem_append.mpr ⟨hd, nestedConsts_ok hd⟩
  intro t ht
  obtain ⟨⟨G, t'⟩, hm, ht⟩ := List.mem_filterMap.mp ht
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, List.isEmpty_iff] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have h0 : GHold D O P K C CT M (rs.map fun t => (([] : List SmtTerm), t)) := fun G t hm => by
    obtain ⟨t', ht', he⟩ := List.mem_map.mp hm
    cases he
    exact .inr (h _ ht')
  rcases close_sound (fun _ hr => aliasSteps_sound hd hr) _ _ _ h0 h0 _ _ hm with ⟨_, hg, -⟩ | hr
  · cases hg
  · exact hr

/-- The term `t` of function values at the erasure of their type, where the typing gives it: always
under partial functions, and where the parameters have no refinements under total ones
(`has_type_erase_isFn`). -/
def eraseRef (R : InputRead) (t : TRef) : Option TRef :=
  if t.tenv.isEmpty && isFnTy t.T && (!R.total || totalFnTy R.detTy t.T) then
    some { t with T := erase t.T } else none

/-- The typings of `gs` of function values at types that have refinements, or that mention variables without
values, at the erasures of these (`eraseRef`): a script may type the results of a function at the types without
their refinements too. -/
def bareRefs (R : InputRead) (gs : List (List SmtTerm × TRef)) : List (List SmtTerm × TRef) :=
  gs.filterMap fun (G, t) =>
    if (fvT t.T).all (cnames t.ctx).contains && tyEq 100 (erase t.T) t.T then none else (eraseRef R t).map (G, ·)

/-- The typings of the terms of the query that those of the variables of the input, of the terms `ls`,
those of `openRefs`, of the terms that the script says equal to these (`aliasRefs`), of the terms of the typing symbols (`knownRefs`), of the uninterpreted functions and their results
(`codeRefs`), also at the erasures of their types (`bareRefs`), of the applications whatever the refinements of the parameters (`givenAll`) and of the results of the functions of the input (`contractResults`,
`contractRuns`)
give, through the parts of values and through the applications of function values among the calls of
`J` and among `B` (`appStep`); and those of the arguments `ws` where function values aren't of their
types (`witRefs`), and of the elements and the keys `es` where sets and maps aren't
(`collRefs`), also through the equations of the clauses `E` (`eqSteps`), and through
those of `F` once for each typing (`eqPaths`): the paths through equations between many terms are too many. -/
def typedAll [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (B : List AppTerm) (ls : List TRef) (ws : List ArgWit) (es : List CollWit := []) (E : List SmtTerm := [])
    (F : List SmtTerm := []) : List (List SmtTerm × TRef) :=
  let D := dataOf r
  let A := appTermsOf D (sigsR r) J ++ B
  let sc := typedScan R r L
  let rs := aliasRefs sc.defs (typedRefs R r L ++ (openRefs R r L ++ ls))
  let V := linkVals R r L J
  let Y := knownRefs R r L V (ws.flatMap (fnRefs R) ++ es.flatMap (collRefs (linkBuild R r L V))) rs A
  let us := codeRefs R r L A
  let cs := (us ++ bareRefs R us) ++ Y ++
    contractResults R r L V Y rs (J.map Prod.snd ++ typedArgs r).uniqT ++
    contractRuns R r L V Y rs J
  let n := typedDepth sc (rs ++ cs.map Prod.snd) + A.length + E.length
  let front := rs.map (fun t => ([], t)) ++ (cs ++ givenAll R r L V Y rs A sc n) ++
    ws.flatMap (witRefs D) ++ argRefs R L A
  let step := fun t => (steps D R.ctors R.sorts (L.sig R).cmap sc t ++ appStep R r L V Y rs ws A t) ++ eqSteps E t
  let ts := close step n front front
  if F.isEmpty then ts else
    let ts' := close (eqPaths F) 1 ts ts
    close step n ts' (ts'.drop ts.length)

/-- The calls of the typing symbols of `tys` that hold of the term `t` of function values, at the
erasure of its type: Inox types a function value whose results are refined at the types without the
refinements too. -/
def erasedLeaf (R : InputRead) (r : TermSteps) (tys : List (Id × LK × Ty)) (ok : Ty → LK → Bool) :
    TypedTerms.Leaf := fun t =>
  ((eraseRef R t).map (typingLeaf (dataOf r) (sigsR r) tys ok)).getD []

/-- `appBuild`, where the datatypes of the query are `D`. -/
def appBuildOf [ByResults] (D : List Data) (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (Y : List (List SmtTerm × TRef)) (A : List AppTerm) : BuildSig :=
  { linkBuild R r L V with
    apps := linkAppsOf D (L.sig R).apps (linkKindTo R r L) A, known := Y, bools := boolT R }

/-- `appStepWith`, where `D`, `ap` and `kt` are what it reads of the query and of the link. -/
def appStepOf (D : List Data) (ap : Id → Option (List LK × LK)) (kt : KindTo) (A : List AppTerm)
    (alts : List Ty → List LK → List SmtTerm → List (List SmtTerm × List CVar)) (t : TRef) (U : Ty)
    (dep : Bool) : List (List SmtTerm × TRef) :=
  A.flatMap fun a =>
    if a.z = t.z ∧ kt t.tenv t.T t.k t.k = true then
      match (appHead D a.s a.us.length t.k).bind ap, a.s.params.map Prod.snd with
      | some (ks, k), A0 :: As => if tyBeq A0 t.A then
          (alts As ks a.us).map
            fun (G, ctx') => (a.G ++ G, ⟨t.tenv, if dep then ctx' else t.ctx, a.c, k, U, a.s.ret⟩)
        else []
      | _, _ => []
    else []

/-- `givenAll`, where the datatypes of the query are `D` and what `argAlts` reads is `c`. -/
def givenAllOf (D : List Data) (c : BuildSig) (R : InputRead) (r : TermSteps) (L : Link)
    (known : List TRef) (A : List AppTerm) (us : List (List SmtTerm × TRef)) (sc : Scan) (n : Nat) :
    List (List SmtTerm × TRef) :=
  if R.total then
    let front := (givenRefs R r L).map (fun t => ([], t)) ++ us
    let ap := (L.sig R).apps
    let K := (L.sig R).cmap
    let kt := linkKindTo R r L
    close (fun t => steps D R.ctors R.sorts K sc t ++
      (match fnParts (bareParams t.T) with
      | none => []
      | some (ps, U, dep) => appStepOf D ap kt A (argAlts c R.total kt known t.tenv t.ctx ps) t U dep))
      n front front
  else []

/-- `contractAt`, where `f` is the function of the query, and `c` and `kt` are what `argAlts` reads. -/
def contractAtOf (c : BuildSig) (kt : KindTo) (tot : Bool) (V : ValSig) (known : List TRef) (f : SmtTerm)
    (s : Sig) (d : Contract) (θ : List Ty) (ks : List LK) (k : LK) (t : SmtTerm) :
    List (List SmtTerm × TRef) :=
  if spine f (smtArgs t) = t then
    match valArgs V.vals (s.params.map Prod.snd) (smtArgs t) with
    | none => []
    | some N => (argAlts c tot kt known (bind_types d.tparams θ []) [] d.ps
      (s.params.map Prod.snd) ks (smtArgs t)).map
        fun (G, ctx') => (N ++ G, ⟨bind_types d.tparams θ [], ctx', t, k, d.U, s.ret⟩)
  else []

/-- `contractResults`, where the datatypes and the signatures of the query are `D` and `S`. -/
def contractResultsOf [ByResults] (D : List Data) (S : List Sig) (R : InputRead) (r : TermSteps) (L : Link)
    (V : ValSig) (Y : List (List SmtTerm × TRef)) (known : List TRef) (C : List SmtTerm) :
    List (List SmtTerm × TRef) :=
  if R.total then
    let c := appBuildOf D R r L V Y []
    let F := (L.sig R).funs
    R.contracts.flatMap fun d =>
    (L.callInsts d.f).flatMap fun o =>
    let θ := o.getD []
    match F d.f o with
    | some (g, ks, k) =>
      match S.find? fun s => decide (s.name = g) && !s.prop with
      | some s => if contractOk R d θ then
          let f := SmtTerm.UConst (nm s.name) (s.toDef D).ty
          C.flatMap (contractAtOf c (linkKindTo R r L) R.total V known f s d θ ks k) else []
      | none => []
    | none => []
  else []

/-- `typedAll`, which reads the datatypes and the signatures of the query once. -/
def typedAllOnce [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (B : List AppTerm) (ls : List TRef) (ws : List ArgWit) (es : List CollWit := []) (E : List SmtTerm := [])
    (F : List SmtTerm := []) : List (List SmtTerm × TRef) :=
  let D := dataOf r
  let S := sigsR r
  let A := appTermsOf D S J ++ B
  let sc := typedScan R r L
  let rs := aliasRefs sc.defs (typedRefs R r L ++ (openRefs R r L ++ ls))
  let V := linkVals R r L J
  let Y := knownRefs R r L V (ws.flatMap (fnRefs R) ++ es.flatMap (collRefs (linkBuild R r L V))) rs A
  let us := codeRefs R r L A
  let c := appBuildOf D R r L V Y A
  let ap := (L.sig R).apps
  let K := (L.sig R).cmap
  let kt := linkKindTo R r L
  let cs := (us ++ bareRefs R us) ++ Y ++
    contractResultsOf D S R r L V Y rs (J.map Prod.snd ++ typedArgs r).uniqT ++
    contractRuns R r L V Y rs J
  let n := typedDepth sc (rs ++ cs.map Prod.snd) + A.length + E.length
  let front := rs.map (fun t => ([], t)) ++ (cs ++ givenAllOf D c R r L rs A us sc n) ++
    ws.flatMap (witRefs D) ++ argRefs R L A
  let step := fun t => (steps D R.ctors R.sorts K sc t ++ (match fnParts t.T with
    | none => []
    | some (ps, U, dep) => appStepOf D ap kt A (argAlts c R.total kt rs t.tenv t.ctx ps) t U dep ++
      (if ws.isEmpty then [] else
        appStepOf D ap kt A (openAlts c R.total kt (linkSame R r L) rs ws t.tenv U false []
          t.ctx ps) t U dep))) ++ eqSteps E t
  let ts := close step n front front
  if F.isEmpty then ts else
    let ts' := close (eqPaths F) 1 ts ts
    close step n ts' (ts'.drop ts.length)

@[csimp] theorem typedAll_eq_once : @typedAll = @typedAllOnce := rfl

/-- The clauses that the typings `gs` of the terms of the query give (`typedAll`): the calls of the
typing symbols, the predicates of the refinements and the invariants of the datatypes; and those that
the arguments `ws` where function values aren't of their types give. -/
def typedAppsX [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (B : List AppTerm) (ws : List ArgWit) (gs : List (List SmtTerm × TRef)) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let E := linkPredEval R r L
  leafClauses
    (fun t => typingLeaf D S L.tys (L.fnKindOk R) t ++
      (erasedLeaf R r L.tys (L.fnKindOk R) t ++
        (predLeaf E t ++ invLeaf R.sorts E t)))
    (dropRefuted gs) ++ chosenClauses (typedScan R r L) ++
    let V := linkVals R r L J
    ws.flatMap fun w => witTyping D S (L.openTys R) (L.fnKindOk R) w ++
      ((if w.typ then [.not w.con] else []) ++ appFails R r L V (appTermsOf D S J ++ B) w)

/-- `typedAppsX`, which reads the link for the predicates once. -/
def typedAppsXOnce [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (B : List AppTerm) (ws : List ArgWit) (gs : List (List SmtTerm × TRef)) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let c := Thunk.mk fun _ => Inox.TypedTerms.linkPred R r (L.accepted R r)
  let E := fun tenv ctx p => Inox.TypedTerms.predTr c.get tenv ctx p
  leafClauses
    (fun t => typingLeaf D S L.tys (L.fnKindOk R) t ++
      (erasedLeaf R r L.tys (L.fnKindOk R) t ++
        (predLeaf E t ++ invLeaf R.sorts E t)))
    (dropRefuted gs) ++ chosenClauses (typedScan R r L) ++
    let V := linkVals R r L J
    ws.flatMap fun w => witTyping D S (L.openTys R) (L.fnKindOk R) w ++
      ((if w.typ then [.not w.con] else []) ++ appFails R r L V (appTermsOf D S J ++ B) w)

@[csimp] theorem typedAppsX_eq_once : @typedAppsX = @typedAppsXOnce := rfl

/-- What the typings `gs` say by the typing symbols of the types of their terms. -/
def symTypings (R : InputRead) (r : TermSteps) (L : Link) (gs : List (List SmtTerm × TRef)) : List SmtTerm :=
  leafClauses (typingLeaf (dataOf r) (sigsR r) L.tys (L.fnKindOk R)) gs

/-- The types of the typing symbols of the link that all values of a sort are of (`freeTy`), with the sort and the
kind of their values. -/
def sortTypings (R : InputRead) (r : TermSteps) (L : Link) : List (Ty × Ty × LK) :=
  (L.tys.map (·.2.2)).filterMap fun T => (freeTy R r L T).map (T, ·)

/-- The calls of the typing symbols of the types `Ts` on the terms `zs`, such as the bound variables of a
quantifier, and on their fields, of the sorts that all values of are of these types (`sortTypings`). -/
def boundTypings (R : InputRead) (r : TermSteps) (L : Link) (Ts : List (Ty × Ty × LK)) (zs : List SmtTerm) :
    List SmtTerm :=
  (zs.flatMap (fieldParts 8)).flatMap fun z => Ts.flatMap fun (T, T', k) => (freeRef (dataOf r) z T T' k).toList.flatMap
    (typingLeaf (dataOf r) (sigsR r) L.tys (L.fnKindOk R))

/-- What the calls of the typing symbols `Ts` and `Tv` of `guardTys` on the terms `zs`, such as the bound variables of a
quantifier, say of their parts (`steps`): each implies those of the typing symbols of the types of the parts. Those of `Tv`
are of sorts with reals inside, where the terms have the values of ones of their types. -/
def boundGuards (R : InputRead) (r : TermSteps) (L : Link) (Ts Tv : List (Sig × Ty × Ty × LK))
    (zs : List (SmtTerm × Ty)) : List SmtTerm :=
  if Ts.isEmpty && Tv.isEmpty then [] else
  let D := dataOf r
  let us := zs.map Prod.fst
  let front := guardRefsAt D Ts us ++ guardRefsV D Tv zs
  if front.isEmpty then [] else
  let sc := Inox.TypedTerms.scanOf [] (us.flatMap (fieldParts 8)) [] ((L.plainSorts R).contains ·)
  leafClauses (typingLeaf D (sigsR r) L.tys (L.fnKindOk R))
    ((close (steps D R.ctors R.sorts (L.sig R).cmap sc) 8 front front).filter fun g => !us.contains g.2.z)

theorem boundGuards_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    boundGuards { R with interps := is } r L = boundGuards R r L := by
  funext Ts Tv zs
  simp only [boundGuards, sig_interps]
  rfl

theorem symTypings_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (gs : List (List SmtTerm × TRef)) :
    symTypings { R with interps := is } r L gs = symTypings R r L gs := rfl

theorem contractOk_interps (R : InputRead) (is : List Interpretation) (d : Contract) (θ : List Ty) :
    contractOk { R with interps := is } d θ = contractOk R d θ := by
  unfold contractOk
  rw [postTy_interps]
  simp only [InputRead.program, paramsT_interps (is := is) (is' := R.interps)]
  rfl

section
variable (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) (V : ValSig)
  (Y : List (List SmtTerm × TRef))

unseal Link.rtypSym in
theorem linkPred_interps : linkPred { R with interps := is } r L = linkPred R r L := by
  let _ : ByResults := ⟨false, [], []⟩
  unfold linkPred
  rw [refs_interps]
  rfl

theorem linkKindTo_interps : linkKindTo { R with interps := is } r L = linkKindTo R r L := by
  unfold linkKindTo
  rw [linkPred_interps]

theorem linkBuild_interps [ByResults] : linkBuild { R with interps := is } r L V = linkBuild R r L V := by
  unfold linkBuild
  rw [linkPredEval_interps]
  rfl

theorem appBuild_interps [ByResults] (A : List AppTerm) :
    appBuild { R with interps := is } r L V Y A = appBuild R r L V Y A := by
  unfold appBuild linkApps
  rw [linkBuild_interps, linkKindTo_interps, boolT_interps]
  rfl

theorem contractResults_interps [ByResults] (known : List TRef) (C : List SmtTerm) :
    contractResults { R with interps := is } r L V Y known C = contractResults R r L V Y known C := by
  unfold contractResults contractAt
  simp only [appBuild_interps, contractOk_interps, linkKindTo_interps]
  rfl

theorem appStep_interps [ByResults] (known : List TRef) (ws : List ArgWit) (A : List AppTerm) (t : TRef) :
    appStep { R with interps := is } r L V Y known ws A t = appStep R r L V Y known ws A t := by
  unfold appStep appStepAt appOpenAt appStepWith linkSame
  rw [linkKindTo_interps, appBuild_interps, linkPred_interps]
  rfl

theorem deepSymRefs_interps [ByResults] (known : List TRef) (A : List AppTerm) :
    deepSymRefs { R with interps := is } r L V Y known A = deepSymRefs R r L V Y known A := by
  unfold deepSymRefs
  simp only [linkKindTo_interps, appBuild_interps, deepRefs_interps, builtRefs_interps,
    symFnRefs_interps, freeRefs_interps, guardRefs_interps]

theorem depTys_interps : depTys { R with interps := is } r L = depTys R r L := rfl

theorem knownRefs_interps [ByResults] (kn : List (List SmtTerm × TRef)) (known : List TRef) (A : List AppTerm) :
    knownRefs { R with interps := is } r L V kn known A = knownRefs R r L V kn known A := by
  unfold knownRefs
  simp only [linkBuild_interps, deepSymRefs_interps, depTys_interps]

theorem givenAll_interps [ByResults] (known : List TRef) (A : List AppTerm) (sc : Scan) (n : Nat) :
    givenAll { R with interps := is } r L V Y known A sc n = givenAll R r L V Y known A sc n := by
  unfold givenAll givenStep appStepAt appStepWith
  rw [linkKindTo_interps, appBuild_interps]
  rfl

theorem appFails_interps [ByResults] (A : List AppTerm) (w : ArgWit) :
    appFails { R with interps := is } r L V A w = appFails R r L V A w := by
  unfold appFails resultApart
  rw [linkKindTo_interps, linkBuild_interps, linkPred_interps]
  rfl

theorem contractRuns_interps [ByResults] (known : List TRef) (J : List (SmtTerm × SmtTerm)) :
    contractRuns { R with interps := is } r L V Y known J = contractRuns R r L V Y known J := by
  unfold contractRuns contractRun knownBuild
  simp only [linkBuild_interps, linkKindTo_interps, boolT_interps]
  rfl

theorem argRefsOf_interps (G : List SmtTerm) : ∀ (Ts As : List Ty) (us : List SmtTerm),
    argRefsOf { R with interps := is } L G Ts As us = argRefsOf R L G Ts As us
  | [], _, _ => by simp only [argRefsOf]
  | _ :: _, [], _ => by simp only [argRefsOf]
  | _ :: _, _ :: _, [] => by simp only [argRefsOf]
  | T :: Ts, A :: As, u :: us => by
    simp only [argRefsOf]
    rw [argRefsOf_interps G Ts As us]
    rfl

theorem argRefs_interps (A : List AppTerm) :
    argRefs { R with interps := is } L A = argRefs R L A := by
  unfold argRefs
  simp only [argRefsOf_interps]
  rfl

theorem typedAll_interps [ByResults] (J : List (SmtTerm × SmtTerm)) (B : List AppTerm) (ls : List TRef)
    (ws : List ArgWit) (es : List CollWit) (E F : List SmtTerm) :
    typedAll { R with interps := is } r L J B ls ws es E F = typedAll R r L J B ls ws es E F := by
  unfold typedAll
  simp only [linkVals_interps, linkBuild_interps, appStep_interps, givenAll_interps, contractResults_interps,
    contractRuns_interps, knownRefs_interps, argRefs_interps]
  rfl

end

theorem typedAppsX_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) (B : List AppTerm) (ws : List ArgWit)
    (gs : List (List SmtTerm × TRef)) :
    typedAppsX { R with interps := is } r L J B ws gs = typedAppsX R r L J B ws gs := by
  unfold typedAppsX
  simp only [linkPredEval_interps, appFails_interps]
  rfl

/-- The calls of `J` that `appTermsOf` reads have values where the guards of `J` hold. -/
theorem appTermsOf_ok [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {M : SmtModel} {J : List (SmtTerm × SmtTerm)} (hty : LogosTyping) (hw : model_wf M)
    (hJ : Inv G O P D S M J) : AppTermsOk G O P D S M (appTermsOf D S J) := by
  intro a ha
  obtain ⟨⟨g, c⟩, hm, h⟩ := List.mem_filterMap.mp ha
  simp only at h
  split at h
  · next s z us hs hus =>
    split at h
    · next hsp =>
      obtain ⟨hsp, hgb⟩ := hsp
      cases h
      have hsm := List.mem_of_find?_eq_some hs
      have hhd := List.find?_some hs
      simp only [decide_eq_true_eq] at hhd
      refine ⟨hsm, by rw [← hsp, hhd, hus], ?_⟩
      by_cases hg : g = .Boolean true
      · exact .inr (hJ _ hm (by rw [hg]; simp [__smtx_model_eval]))
      · obtain ⟨b, hb⟩ := Inox.Extend.eval_bool hty hw (hgb.resolve_left hg)
        cases b with
        | true => exact .inr (hJ _ hm hb)
        | false =>
          exact .inl ⟨.not g, by simp [hg], 
            by simp only [__smtx_model_eval, hb]; rfl⟩
    · cases h
  · cases h

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- What `eqSteps` gives of a term that holds a value holds where the clauses of `E` do. -/
theorem eqSteps_ok {D : List Data} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    (hty : LogosTyping) (hw : model_wf M) {E : List SmtTerm}
    (hE : ∀ c ∈ E, __smtx_model_eval M c = SmtValue.Boolean true) {t : TRef}
    (ht : RefHold D O Ps K C CT M t) : GHold D O Ps K C CT M (eqSteps E t) := by
  intro G' t' hm
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp hm
  split at h
  swap
  · cases h
  next g a b =>
  split at h
  swap
  · cases h
  next hz =>
  split at h
  swap
  · cases h
  next hT =>
  obtain ⟨hT1, hT2, hg⟩ := hT
  cases h
  have himp := hE _ hc
  obtain ⟨bg, hbg⟩ := Inox.Extend.eval_bool hty hw hg
  cases bg with
  | false =>
    refine .inl ⟨.not g, ?_, by simp only [__smtx_model_eval, hbg]; rfl⟩
    rw [ite_eq_right (fun h => by subst h; simp [__smtx_model_eval] at hbg)]
    exact List.mem_singleton.mpr rfl
  | true =>
    have he : __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M b) =
        .Boolean true := by
      simp only [__smtx_model_eval, hbg] at himp
      revert himp
      cases __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M b) <;>
        simp [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_not, native_or]
    have hab := eval_eq_of_def hty hw hT1 hT2 he
    obtain ⟨bs, hctx, v, w, hev, h⟩ := ht
    refine .inr ⟨bs, hctx, v, w, ?_, h⟩
    simp only
    split
    · next hb => rw [hab, hb]; exact hev
    · next hb => rw [← hab, hz.resolve_left hb]; exact hev

/-- What `eqReach` says holds where the clauses of `E` and the typings `front` do. -/
theorem eqReach_ok {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    (hty : LogosTyping) (hw : model_wf M) {E : List SmtTerm}
    (hE : ∀ c ∈ E, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ (n : Nat) {seen : List SmtTerm} {front : List (List SmtTerm × TRef)}, GHold D O Ps K C CT M front →
      GHold D O Ps K C CT M (eqReach E n seen front)
  | 0, _, _, _ => fun _ _ h => by cases h
  | n + 1, seen, front, hf => by
    have h1 : GHold D O Ps K C CT M (firstOf seen (close (eqSteps E) 1 [] front)) := fun G t h =>
      close_sound (fun t ht => eqSteps_ok hty hw hE ht) 1 [] front (fun _ _ h => by cases h) hf G t
        (firstOf_sub _ h)
    intro G t h
    unfold eqReach at h
    dsimp only at h
    split at h
    · cases h
    · rcases List.mem_append.mp h with h | h
      · exact h1 G t h
      · exact eqReach_ok hty hw hE n h1 G t h

/-- What `eqPaths` says of a term that holds a value of its type holds, where the clauses of `E` do. -/
theorem eqPaths_ok {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    (hty : LogosTyping) (hw : model_wf M) {E : List SmtTerm}
    (hE : ∀ c ∈ E, __smtx_model_eval M c = SmtValue.Boolean true) {t : TRef}
    (ht : RefHold D O Ps K C CT M t) : GHold D O Ps K C CT M (eqPaths E t) :=
  eqReach_ok hty hw hE _ fun G t' h => by
    cases List.mem_singleton.mp h
    exact .inr ht

/-- The typings of `deepSymRefs` hold. -/
theorem deepSymRefs_ok [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O) {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {Y : List (List SmtTerm × TRef)} (hY : GHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (deepSymRefs R r L V Y known A) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hD := dataOk_of_check hsrc'.1.1.1.1
  have hb : BuildXOk (appBuild R r L V Y A) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M :=
    buildX_ok (c := appBuild R r L V Y A) hO hTW hty hw hD codesT_plain (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := V) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le
      (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts (hM.1 1) hY
  have hw' : ∀ z k T A', AtTy (dataOf r) M z A' → ∀ N k', (N, k') ∈ argWays (appBuild R r L V Y A) R.total
      (linkKindTo R r L) known [] [] z k T A' →
      (∃ g ∈ N, __smtx_model_eval M g = .Boolean true) ∨
        ∃ v w, HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
          (linkCT O (linkCd O R.program) R L) M (.Env [] []) z k' T A' v w :=
    fun z k T A' hz N k' hN => argWays_ok (c := appBuild R r L V Y A) (bs := []) hO hTW
      (fkOf_ok false _) hpr (fun _ _ _ _ => boolT_ok hO hRsp hTW hit)
      (linkApps_ok hO hRsp hTW hty hsrc hP hL hM hA)
      (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩) hb
      (linkKindTo_ok (r := r) codesT_plain hO hTW) hk (tenv := []) (ctx := []) trivial hz hN
  intro Gs t ht
  rcases List.mem_append.mp ht with ht | ht
  swap
  · rcases List.mem_append.mp ht with ht | ht
    · exact guardRefs_ok hO hTW hty hD hFo hL hw hG (hM.1 1) _ _ ht
    obtain ⟨t', ht', he⟩ := List.mem_map.mp ht
    cases he
    exact .inr (freeRefs_ok hO hTW hty hD hFo hL hw _ _ ht')
  rcases List.mem_append.mp ht with ht | ht
  swap
  · exact symFnRefs_ok hO hTW hG (hM.1 1) hvals hw' _ _ _ ht
  rcases List.mem_append.mp ht with ht | ht
  · exact deepRefs_ok hO hTW (sigOk_of_check hD hFo hsrc'.1.1.1.2) hFo hK hG (hM.1 1) hvals hw' _ _ _ ht
  · exact builtRefs_ok (L := L) hvals hw' _ _ _ ht

/-- The graph interprets each typing symbol of `depTys` by the typing of its type where the variables of
the input have values `E`, and the terms of its context hold those of the variables of the type. -/
theorem depTys_ok [ByResults] (hTW : O.TypingWF R.program) {env : Env} {M : SmtModel}
    (hvars : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
        (R.CallsTyped O L.outer) (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    {g : Id} {k : LK} {T : Ty} {ctx : List CVar} (hm : (g, k, T, ctx) ∈ depTys R r L) :
    ∃ bs E, CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M [] ctx bs ∧
      G g = some (typingGB ⟨true, none, .all⟩ (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program)) T)
        (.Env [] E) k T) ∧
      ∀ v, O.has_type R.program (.Env [] bs) v T = O.has_type R.program (.Env [] E) v T := by
  obtain ⟨g', -, hm⟩ := List.mem_filterMap.mp hm
  split at hm
  swap
  · cases hm
  next h0 =>
  split at hm
  swap
  · cases hm
  next g0 k0 T0 δ hf =>
  split at hm
  swap
  · cases hm
  next hδ =>
  obtain ⟨ctx0, hctx, he⟩ := Option.map_eq_some_iff.mp hm
  cases he
  obtain ⟨⟨E, hE, -, -, hDG⟩, -⟩ := hV
  obtain ⟨bs, hb, hl⟩ := ctxOver_ok hTW (varsHold_of hE hvars) hctx
  obtain ⟨-, W, hDG⟩ := hDG
  refine ⟨bs, _, hb, (hDG g g0 k T δ (by simpa using h0) hf).trans (congrArg some typingGB_open.symm),
    fun v => has_type_agree hTW fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := ctxOver_val (varsHold_of hE hvars) hctx z hz
  rw [hl z hz, lookup_depEnv fun d hd => ?_, hw, lookup_app_ok hw]
  simpa using List.all_eq_true.mp (List.all_eq_true.mp hδ z hz) d hd

/-- The graph interprets a typing symbol of a type that mentions variables of the input only by the typing of
its type at the values that the variables have in a solution of the input, which the variables of the
query hold. -/
theorem depGraph_ok [ByResults] (hTW : O.TypingWF R.program) {env : Env} {M : SmtModel}
    (hvars : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
        (R.CallsTyped O L.outer) (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    {g g0 : Id} {k : LK} {T : Ty} {δ : List (Id × Expr)} (h0 : L.tys.find? (·.1 == g) = none)
    (hf : L.tysD.find? (·.1 == g) = some (g0, k, T, δ))
    (hT : (fvT T).all (fun x => (R.vars.map Prod.fst).contains x && δ.all (·.1 != x)) = true) :
    ∃ E0 E, VarsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M E0
        ((qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).map (QVar.cvar (dataOf r))) ∧
      G g = some (typingGB ⟨true, none, .all⟩ (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program)) T)
        (.Env [] E) k T) ∧
      ∀ v, O.has_type R.program (.Env [] E0) v T = O.has_type R.program (.Env [] E) v T := by
  obtain ⟨⟨E, hE, -, -, hin, W, hDG⟩, -⟩ := hV
  refine ⟨E, _, varsHold_of hE hvars, (hDG g g0 k T δ h0 hf).trans (congrArg some typingGB_open.symm),
    fun v => has_type_agree hTW fun z hz => ?_⟩
  have h := List.all_eq_true.mp hT z hz
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨p, hp, rfl⟩, hδ⟩ := h
  obtain ⟨w, hw⟩ := hin p hp
  rw [lookup_depEnv fun d hd => ?_, hw, lookup_app_ok hw]
  simpa using List.all_eq_true.mp hδ d hd

/-- A term of function values is also one of the erasure of their type, where `eraseRef` gives it. -/
theorem eraseRef_hold (hO : O.Sound) (hTW : O.TypingWF R.program) {D : List Data} {K : CMap}
    {C : Codes} {CT : DCodes} {M : SmtModel} {t t' : TRef} (ht : RefHold D O R.program K C CT M t)
    (h : eraseRef R t = some t') : RefHold D O R.program K C CT M t' := by
  unfold eraseRef at h
  split at h
  swap
  · cases h
  next hcond =>
  cases h
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, Bool.not_eq_true'] at hcond
  obtain ⟨⟨hte, hT⟩, htot⟩ := hcond
  obtain ⟨bs, hctx, v, w, hz, hw, ⟨hvT, hall⟩, hvk⟩ := ht
  rw [hte] at hvT
  refine ⟨bs, hctx, v, w, hz, hw, ⟨?_, hall⟩, hvk⟩
  simp only [hte]
  exact has_type_erase_isFn hO hTW hT (fun h => htot.resolve_left (by simp [h])) hvT bs

/-- The typings of `bareRefs` hold where those that it reads do. -/
theorem bareRefs_hold (hO : O.Sound) (hTW : O.TypingWF R.program) {D : List Data} {K : CMap}
    {C : Codes} {CT : DCodes} {M : SmtModel} {gs : List (List SmtTerm × TRef)}
    (h : GHold D O R.program K C CT M gs) : GHold D O R.program K C CT M (bareRefs R gs) := by
  intro G t ht
  obtain ⟨⟨G', t'⟩, hm, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  split at ht
  · cases ht
  obtain ⟨t'', he, h'⟩ := Option.map_eq_some_iff.mp ht
  cases h'
  exact (h _ _ hm).imp_right fun hr => eraseRef_hold hO hTW hr he

/-- The variables of `openRefs` hold values of the erasures of their types. -/
theorem openRefs_hold {K : CMap} {C : Codes} {CT : DCodes} (hO : O.Sound) (hTW : O.TypingWF R.program) {env : Env}
    {M : SmtModel} (hvars : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    {X Q : List Binding → Prop} {ws : List (List QVar × List QVar)}
    (hV : QueryTyped (dataOf r) O R.program K C CT (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query X ws Q) :
    RefsHold (dataOf r) O R.program K C CT M (openRefs R r L) := by
  intro t ht
  obtain ⟨⟨E, hE, -⟩, -⟩ := hV
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp ht
  split at h
  swap
  · cases h
  next hcond =>
  cases h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
  obtain ⟨⟨-, hT⟩, htot⟩ := hcond
  obtain ⟨v, w, -, he, hA, ⟨ht, hall⟩, hvk⟩ := varsHold_of hE hvars c hc
  exact ⟨[], trivial, v, w, he, hA,
    ⟨has_type_erase_isFn hO hTW hT (fun h => htot.resolve_left (by simp [h])) ht [], hall⟩, hvk⟩

/-- The typings of `knownRefs` hold. -/
theorem knownRefs_ok [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
        (R.CallsTyped O L.outer) (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O) {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {kn : List (List SmtTerm × TRef)} (hkn : GHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M kn)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (knownRefs R r L V kn known A) := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hS := sigOk_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_source hsrc) hsrc'.1.1.1.2
  have hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M (symRefs (linkBuild R r L V) (symCalls r) ++
          ((depTys R r L).flatMap fun (g, k, T, ctx) =>
            symRefsIn (linkBuild R r L V) (symCalls r) g k T ctx) ++ kn) :=
    fun G t hm => (List.mem_append.mp hm).elim (fun hm => (List.mem_append.mp hm).elim
      (symRefs_ok (c := linkBuild R r L V) codesT_plain hO hTW hS hvals (anyFields_link L R) hG fnCodes_le (hM.1 1) _ G t)
      fun hm => by
        obtain ⟨⟨g, k, T, ctx⟩, hd, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨bs, E, hb, hGg, hE⟩ := depTys_ok hTW hM.2.1 hV hd
        exact symRefsIn_ok (c := linkBuild R r L V) codesT_plain hO hTW hS hvals (anyFields_link L R) hGg hb hE
          (fnCodes_le T) (hM.1 1) _ G t hm)
      (hkn G t)
  exact fun G t hm => (List.mem_append.mp hm).elim (hY G t)
    (deepSymRefs_ok hO hRsp hTW hty hsrc hK hP hG hL hM hw hit hvals hY hk hA G t)

/-- The function values that `argRefsOf` lists of the arguments `us` of the values `ys`, which are
lowerings of arguments of the types of the parameters, hold values of these types. -/
theorem argRefsOf_ok [ByResults] (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {M : SmtModel} {Gs : List SmtTerm} {t : TRef} {C : Codes} {CT : DCodes}
    {G0 : List SmtTerm} : ∀ {Ts As : List Ty} {us : List SmtTerm} {ys xs xs'' : List Value},
      canonAs Ts xs'' = canonAs Ts ys →
      VKs (L.sig R).cmap C (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R))) xs xs'' CT →
      List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts → List.Forall₂ (HasV (dataOf r)) ys As →
      us.map (__smtx_model_eval M) = ys.map (trV (dataOf r)) → (Gs, t) ∈ argRefsOf R L G0 Ts As us →
      RefHold (dataOf r) O R.program (L.sig R).cmap C CT M t
  | [], _, _, _, _, _, _, _, _, _, _, h => by simp only [argRefsOf] at h; cases h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h => by simp only [argRefsOf] at h; cases h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, h => by simp only [argRefsOf] at h; cases h
  | T :: Ts, A :: As, u :: us, _, _, xs'', hc, hvk, .cons hx hxs, .cons hy hys, hu, h => by
    match xs'', hvk with
    | x'' :: xs'', hvk =>
    simp only [List.map_cons, VKs] at hvk
    simp only [canonAs, List.cons.injEq] at hc
    simp only [List.map_cons, List.cons.injEq] at hu
    simp only [argRefsOf] at h
    rcases List.mem_append.mp h with h | h
    swap
    · exact argRefsOf_ok hO hTW hc.2 hvk.2 hxs hys hu.2 h
    split at h
    swap
    · cases h
    next hcond =>
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hf, hH, hk⟩ := hcond
    rw [List.mem_singleton] at h
    cases h
    have hT := hx.2.1 hf hH
    have hk' : ∃ h, paramKind L.τ (L.ds R) L.fg (L.cg R) T = .code h ∨
        ∃ n, paramKind L.τ (L.ds R) L.fg (L.cg R) T = .fn h n := by
      revert hk
      cases paramKind L.τ (L.ds R) L.fg (L.cg R) T <;> simp [fnValK]
    obtain ⟨g, hk'⟩ := hk'
    obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW (isFnTy_erase hf) (hT [])
    have hc1 := hc.1
    rw [canonA_none (tabKeyOf_fn hf), canonA_none (tabKeyOf_fn hf)] at hc1
    obtain rfl := vk_fn_canonD hk' hvk.1 hc1
    exact ⟨[], trivial, _, _, hu.1, hy, ⟨hT [], vk_all hvk.1⟩, hvk.1⟩

/-- The arguments that `argRefs` lists are function values of the types of the parameters, unless one
of the conditions of their application holds. -/
theorem argRefs_ok [ByResults] (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hS : SigOk (dataOf r) (sigsR r)) {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (argRefs R L A) := by
  intro Gs t ht
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  · cases ht
  next haa =>
  split at ht
  swap
  · cases ht
  next Ts U As hT hps =>
  obtain ⟨has, hac, hcall⟩ := hA a ha
  rcases hcall with h | hcall
  · have hG : ∀ {Ts As : List Ty} {us : List SmtTerm}, (Gs, t) ∈ argRefsOf R L a.G Ts As us → Gs = a.G := by
      intro Ts
      induction Ts with
      | nil => intro As us h; simp only [argRefsOf] at h; cases h
      | cons T Ts ih =>
        intro As us h
        cases As with
        | nil => simp only [argRefsOf] at h; cases h
        | cons A As =>
          cases us with
          | nil => simp only [argRefsOf] at h; cases h
          | cons u us =>
            simp only [argRefsOf] at h
            rcases List.mem_append.mp h with h | h
            · split at h
              · rw [List.mem_singleton] at h; cases h; rfl
              · cases h
            · exact ih h
    exact .inl (hG ht ▸ h)
  rw [hac] at hcall
  obtain ⟨s', hs', us', vs', hl, hus', hvs', n, q, hres⟩ := hcall
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss := sig_eq_of_name hS.nodup has hs' (nm_inj (uconst_inj hhead))
  subst hss hargs
  rcases hres with ⟨-, hf⟩ | ⟨h, -⟩
  swap
  · exact absurd h haa
  rw [hps] at hvs'
  obtain ⟨f0, ys, hf0, hys, rfl⟩ := List.forall₂_cons_right_iff.mp hvs'
  obtain ⟨j, rfl⟩ := hasV_int hf0
  simp only [List.map_cons, List.cons.injEq] at hus'
  obtain ⟨gg, hgg, hargs⟩ := hL.argTs _ _ _ hT
  have hn : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hf; cases hf
  rw [fcall_graph hgg hn] at hf
  obtain ⟨xs, xs'', hc, hvk, hxs⟩ := hargs _ _ _ hf
  exact .inr (argRefsOf_ok hO hTW hc hvk hxs hys hus'.2 ht)

/-- The typings of `typedAll` hold in the models of the base clauses and definitions of the script
that agree with the evaluation, where the graph interprets the typing symbols by `typingGS`, the
query holds where the input does (`LinkTruth`), the variables are lowerings of values of their
types, the calls of `J` have values where their guards hold, and the clauses of `E` and `F` hold. -/
theorem typedAll_ok [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query (R.CallsTyped O L.outer)
        (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    (hit : R.InterpsTyped O) (hVals : ValsHold G O R r L M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) {B : List AppTerm}
    (hB : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M B) {ls : List TRef}
    (hls : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M ls)
    {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w)
    {es : List CollWit}
    (hes : ∀ w ∈ es, CollOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w)
    {E F : List SmtTerm} (hE : ∀ c ∈ E, __smtx_model_eval M c = SmtValue.Boolean true)
    (hF : ∀ c ∈ F, __smtx_model_eval M c = SmtValue.Boolean true) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (typedAll R r L J B ls ws es E F) := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hdefs : DefsOk M (typedScan R r L).defs := constDefs_ok hty hsat.1 fun c hc => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact hsat.2 t ht
  have hrs := queryRefs_hold (tot := R.total) hO hTW
    (fun h => by simp [partialFns, h]) hV hM.2.1 (fun _ => rfl)
    ((r.typingCalls.map __eo_to_smt).filterMap fun
      | .eq _ (.Apply _ t) => some t
      | _ => none).eraseDups
  have hrs : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
      (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) := aliasRefs_hold hdefs fun t ht =>
    (List.mem_append.mp ht).elim (hrs t) fun ht => (List.mem_append.mp ht).elim
      (openRefs_hold hO hTW hM.2.1 hV t) (hls t)
  have hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M
      (appTermsOf (dataOf r) (sigsR r) J ++ B) := fun a ha =>
    (List.mem_append.mp ha).elim (appTermsOf_ok hty hsat.1 hJ a) (hB a)
  have hS := sigOk_of_check hD (foData_of_source hsrc') hsrc.1.1.1.2
  have hkn : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (ws.flatMap (fnRefs R) ++
        es.flatMap (collRefs (linkBuild R r L (linkVals R r L J)))) := fun G t h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
      exact fnRefs_hold hO hTW (hws w hw) G t h
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
      have hb := build_ok (c := linkBuild R r L (linkVals R r L J)) hO hTW hty hsat.1 hD codesT_plain (fkOf_ok false _)
        (linkPredEval_ok hO hTW hty hsrc' hP hL hM hsat.1) (fun _ _ _ _ h => by cases h)
        (cmpTy_ok hO hTW) (linkBuild_key (r := r) (V := linkVals R r L J) hO hTW codesT_plain hL.typed.inj.1)
        hL.typed.syms (hVals J hJ) hG fnCodes_le
        (linkBuild_fnSym (r := r) (V := linkVals R r L J) hO hTW) hL.consts
        (hM.1 1) (fun _ _ h => absurd h List.not_mem_nil) 12
      exact collRefs_hold (c := linkBuild R r L (linkVals R r L J)) hO hTW codesT_plain hD (hVals J hJ)
        (cmpTy_ok hO hTW) (linkBuild_key (r := r) (V := linkVals R r L J) hO hTW codesT_plain hL.typed.inj.1) hb
        (hes w hw) G t h
  have hY := knownRefs_ok hO hRsp hTW hty hsrc' hK hP hG hL hV hM hsat.1 hit (hVals J hJ) hkn hrs hA
  have h0 : ∀ n, GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M ((aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))).map (fun t => ([], t)) ++
        (((codeRefs R r L (appTermsOf (dataOf r) (sigsR r) J ++ B) ++
            bareRefs R (codeRefs R r L (appTermsOf (dataOf r) (sigsR r) J ++ B))) ++
            knownRefs R r L (linkVals R r L J) (ws.flatMap (fnRefs R) ++
              es.flatMap (collRefs (linkBuild R r L (linkVals R r L J)))) (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls)))
              (appTermsOf (dataOf r) (sigsR r) J ++ B) ++
            contractResults R r L (linkVals R r L J) (knownRefs R r L (linkVals R r L J)
              (ws.flatMap (fnRefs R) ++
              es.flatMap (collRefs (linkBuild R r L (linkVals R r L J)))) (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) (appTermsOf (dataOf r) (sigsR r) J ++ B))
              (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) (J.map Prod.snd ++ typedArgs r).uniqT ++
            contractRuns R r L (linkVals R r L J) (knownRefs R r L (linkVals R r L J)
              (ws.flatMap (fnRefs R) ++
              es.flatMap (collRefs (linkBuild R r L (linkVals R r L J)))) (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) (appTermsOf (dataOf r) (sigsR r) J ++ B))
              (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) J) ++
          givenAll R r L (linkVals R r L J) (knownRefs R r L (linkVals R r L J)
              (ws.flatMap (fnRefs R) ++
              es.flatMap (collRefs (linkBuild R r L (linkVals R r L J)))) (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) (appTermsOf (dataOf r) (sigsR r) J ++ B))
            (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) (appTermsOf (dataOf r) (sigsR r) J ++ B) (typedScan R r L) n) ++
        ws.flatMap (witRefs (dataOf r)) ++
          argRefs R L (appTermsOf (dataOf r) (sigsR r) J ++ B)) := by
    have hus : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M (codeRefs R r L (appTermsOf (dataOf r) (sigsR r) J ++ B)) :=
      fun _ _ hm => by
        obtain ⟨hte, hct, h | ⟨v, w, hv, -⟩⟩ := codeRefs_ok hL hM.1 hS hA hm
        · exact .inl h
        · exact .inr ⟨[], by rw [hct]; trivial, v, w, by rw [hte]; exact hv⟩
    intro n G r' hm
    rcases List.mem_append.mp hm with hm | hm
    swap
    · exact argRefs_ok hO hTW hL hS hA G r' hm
    rcases List.mem_append.mp hm with hm | hm
    swap
    · obtain ⟨w, hw, hm⟩ := List.mem_flatMap.mp hm
      exact witRefs_hold (hws w hw) G r' hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨r'', hr', heq⟩ := List.mem_map.mp hm
      cases heq
      exact .inr (hrs _ hr')
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      swap
      · exact contractRuns_ok hO hRsp hTW hty hsrc' hP hG hL hM hsat.1 hit (hVals J hJ) hY hrs hJ _ _ hm
      rcases List.mem_append.mp hm with hm | hm
      swap
      · exact contractResults_ok hO hRsp hTW hty hsrc' hP hG hL hM hsat.1 hit (hVals J hJ) hY hrs _ _ _ hm
      rcases List.mem_append.mp hm with hm | hm
      swap
      · exact hY _ _ hm
      exact (List.mem_append.mp hm).elim (hus _ _) (bareRefs_hold hO hTW hus _ _)
    · exact givenAll_ok hO hRsp hTW hty hsrc' hK hP hG hL hV hM hsat hit (hVals J hJ) hY hrs hA n _ _ hm
  have hst : ∀ t, RefHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t → GHold (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
        ((steps (dataOf r) R.ctors R.sorts (L.sig R).cmap (typedScan R r L) t ++
          appStep R r L (linkVals R r L J) (knownRefs R r L (linkVals R r L J) (ws.flatMap (fnRefs R) ++
              es.flatMap (collRefs (linkBuild R r L (linkVals R r L J))))
            (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) (appTermsOf (dataOf r) (sigsR r) J ++ B))
            (aliasRefs (typedScan R r L).defs (typedRefs R r L ++ (openRefs R r L ++ ls))) ws
            (appTermsOf (dataOf r) (sigsR r) J ++ B) t) ++ eqSteps E t) := fun t ht G' t' hm => by
    rcases List.mem_append.mp hm with hm | hm
    swap
    · exact eqSteps_ok hty hsat.1 hE ht G' t' hm
    rcases List.mem_append.mp hm with hm | hm
    · refine steps_sound hO hTW hD codesT_plain.repTyped hK hty hsat.1 hdefs
        (fun _ h => absurd h List.not_mem_nil) (foCtors_plain (plainSorts_ok L R)) (anyFields_link L R) ht G' t' hm
    · exact appStep_ok hO hRsp hTW hty hsrc' hP hG hL hM hsat.1 hit (hVals J hJ) hY hrs
        hA ht hws G' t' hm
  have h1 := fun n => close_sound hst n _ _ (h0 n) (h0 n)
  have h2 := fun n => close_sound (fun t ht => eqPaths_ok hty hsat.1 hF ht) 1 _ _ (h1 n) (h1 n)
  unfold typedAll
  dsimp only
  split
  · exact h1 _
  · exact close_sound hst _ _ _ (h2 _) fun G' t' h => h2 _ G' t' (List.mem_of_mem_drop h)

/-- `WitRef` of a term that holds a function value of the type of `w`. -/
theorem witRef_of_typed (hO : O.Sound) (hTW : O.TypingWF R.program) {D : List Data} {K : CMap}
    {C : Codes} {CT : DCodes} {M : SmtModel} {low : Ty → LK → Ty → Bool} {w : ArgWit}
    (hok : w.ok D low = true) (hd : w.det = false) {t : TRef} (ht : RefHold D O R.program K C CT M t)
    (he : eraseRef R t = some w.t) (hte : t.tenv = []) (hT : sameClosed [] t.T w.T = true)
    (hE : ∃ E, CtxOk D O R.program K C CT M [] w.ctx E) : WitRef D O R.program K C CT M w := by
  simp only [ArgWit.ok, Bool.and_eq_true] at hok
  have hs := hok.1.1.1.1.1.2
  unfold eraseRef at he
  split at he
  swap
  · cases he
  next hcond =>
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, Bool.not_eq_true'] at hcond
  obtain ⟨⟨-, hfn⟩, htot⟩ := hcond
  obtain ⟨bs, -, v, v', hz, hA, ⟨hvT, hall⟩, hvk⟩ := ht
  obtain ⟨E, hE⟩ := hE
  rw [hte] at hvT
  have h1 := has_type_erase_isFn hO hTW hfn (fun h => htot.resolve_left (by simp [h])) hvT bs
  rw [has_type_sameClosed hTW hT bs E] at hvT
  cases w with | mk c t0 ctx T xs det typ => ?_
  cases he
  simp only [hte] at hs
  rw [has_type_sameClosed hTW hs bs E] at h1
  exact ⟨E, v, v', hE, ⟨hz, hA, ⟨h1, hall⟩, hvk⟩, fun h => by (rw [hd] at h; cases h), fun _ => hvT⟩

/-- What `erasedLeaf` gives of a term holds where it holds a function value of its type. -/
theorem erasedLeaf_ok (hO : O.Sound) (hTW : O.TypingWF R.program) {D : List Data}
    {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel} {tys : List (Id × LK × Ty)}
    {ok : Ty → LK → Bool}
    (h : TypedTerms.LeafOk D O R.program K C CT M (typingLeaf (dataOf r) (sigsR r) tys ok)) :
    TypedTerms.LeafOk D O R.program K C CT M (erasedLeaf R r tys ok) := by
  intro t ht c hc
  unfold erasedLeaf at hc
  cases he : eraseRef R t with
  | none => simp [he] at hc
  | some t' => exact h t' (eraseRef_hold hO hTW ht he) c (by simpa [he] using hc)

/-- The clauses of `symTypings` hold where the typings `gs` do. -/
theorem symTypings_hold [ByResults] (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {gs : List (List SmtTerm × TRef)}
    (hgs : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M gs) :
    ∀ c ∈ symTypings R r L gs, __smtx_model_eval M c = SmtValue.Boolean true :=
  leafClauses_sound hty hw (typingLeaf_ok (S := sigsR r) (CT := linkCT O (linkCd O R.program) R L) hTW
    (codesAtTy_link hO hTW) (fun g g0 k T h => ⟨_, hG g g0 k T h, fun _ hv => typingGB_of hv⟩) (hM.1 1)) hgs

/-- The clauses of `boundTypings` hold in every model that the calls agree with, whatever the values of the terms. -/
theorem boundTypings_hold [ByResults] (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G)
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    {P : Program} {M : SmtModel} (hw : model_wf M) (hM : CallsOk G O P (dataOf r) (sigsR r) 1 M) (zs : List SmtTerm) :
    ∀ c ∈ boundTypings R r L (sortTypings R r L) zs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨z, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨T, T', k⟩, hT, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨T0, -, hT0⟩ := List.mem_filterMap.mp hT
  obtain ⟨⟨T1, k1⟩, hf, he⟩ := Option.map_eq_some_iff.mp hT0
  cases he
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
  exact typingLeaf_ok (S := sigsR r) (CT := linkCT O (linkCd O R.program) R L) hTW
    (codesAtTy_link hO hTW) (fun g g0 k T h => ⟨_, hG g g0 k T h, fun _ hv => typingGB_of hv⟩) hM t
    (freeRef_ok hO hTW hty hD hFo hL hw hf (Option.mem_toList.mp ht)) c hc

/-- The clauses of `boundGuards` hold in every model that the calls agree with, where the terms have the
values of ones of their types. -/
theorem boundGuards_hold [ByResults] (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G)
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    {P : Program} {M : SmtModel} (hw : model_wf M) (hM : CallsOk G O P (dataOf r) (sigsR r) 1 M)
    {zs : List (SmtTerm × Ty)} (hz : ∀ z ∈ zs, AtTy (dataOf r) M z.1 z.2) :
    ∀ c ∈ boundGuards R r L (guardTys R r L false) (guardTys R r L true) zs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold boundGuards at hc
  split at hc
  · cases hc
  dsimp only at hc
  split at hc
  · cases hc
  have h0 : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (guardRefsAt (dataOf r) (guardTys R r L false) (zs.map Prod.fst) ++
        guardRefsV (dataOf r) (guardTys R r L true) zs) := fun G t h => (List.mem_append.mp h).elim
    (guardRefsAt_ok hO hTW hty hD hFo hL hw hG hM _ G t) (guardRefsV_ok hO hTW hD hFo hL hG hM hz G t)
  have hs := close_sound (fun t ht => steps_sound hO hTW hD codesT_plain.repTyped hL.typed.inj.1 hty hw
    (constDefs_ok (Cs := []) hty hw (fun _ h => by cases h)) (fun _ h => absurd h List.not_mem_nil)
    (foCtors_plain (plainSorts_ok L R)) (anyFields_link L R)
    (K := (L.sig R).cmap) (sc := Inox.TypedTerms.scanOf [] ((zs.map Prod.fst).flatMap (fieldParts 8)) [] ((L.plainSorts R).contains ·)) ht) 8 _ _ h0 h0
  exact leafClauses_sound hty hw (typingLeaf_ok (S := sigsR r) (CT := linkCT O (linkCd O R.program) R L) hTW
    (codesAtTy_link hO hTW) (fun g g0 k T h => ⟨_, hG g g0 k T h, fun _ hv => typingGB_of hv⟩) hM)
    (fun G t h => hs G t (List.mem_of_mem_filter h)) c hc

/-- The clauses of `typedAppsX` hold in the models of the base clauses and definitions of the script
that agree with the evaluation, where the graph interprets the typing symbols by `typingGS`, the
query holds where the input does (`LinkTruth`), the terms `gs` hold values of their types where their
conditions don't hold, the calls of `J` have values where their guards hold,
and the applications `B` where their conditions don't,
the model takes the arguments of `ws` (`WitOk`), and the clauses of `E` hold. -/
theorem typedAppsX_hold [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    (hVals : ValsHold G O R r L M)
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) {B : List AppTerm}
    (hB : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M B)
    {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w)
    {gs : List (List SmtTerm × TRef)}
    (hgs : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M gs) :
    ∀ c ∈ typedAppsX R r L J B ws gs, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hpr := linkPredEval_holds hO hRsp hTW hty hsrc' hP hL hM hsat.1
  have hS := sigOk_of_check hD (foData_of_source hsrc') hsrc.1.1.1.2
  have hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M
      (appTermsOf (dataOf r) (sigsR r) J ++ B) := fun a ha =>
    (List.mem_append.mp ha).elim (appTermsOf_ok hty hsat.1 hJ a) (hB a)
  have ht := typingLeaf_ok (S := sigsR r) (CT := linkCT O (linkCd O R.program) R L) hTW
    (codesAtTy_link hO hTW) (fun g g0 k T h => ⟨_, hG g g0 k T h, fun _ hv => typingGB_of hv⟩) (hM.1 1)
  have hl := TypedTerms.LeafOk.append ht (.append (erasedLeaf_ok hO hTW ht)
    (.append (predLeaf_ok hO hTW codesT_plain.repTyped hpr) (invLeaf_ok hO hTW codesT_plain.repTyped hpr)))
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨w, hw, hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc | hc
    · exact witTyping_hold hty hsat.1 (codesAtTy_link hO hTW) fnCodes_erase
        (fun g g0 k T h => ⟨_, by
          exact hG g g0 k T (openTys_find h).1,
          fun _ hv => typingGB_of_open (openTys_find h).2 hv⟩) (hM.1 1) (hws w hw)
        c hc
    rcases List.mem_append.mp hc with hc | hc
    · split at hc
      · next hy =>
        obtain ⟨-, -, -, -, -, ⟨-, ht⟩, -⟩ := hws w hw
        rw [List.mem_singleton.mp hc]
        simp only [__smtx_model_eval, ht hy]
        rfl
      · cases hc
    · exact appFails_hold hO hTW hty hsrc' hP hG hL hM hsat.1 (hVals J hJ) hA
        (hws w hw) c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact leafClauses_sound hty hsat.1 hl
      (dropRefuted_ok hty hsat.1 hgs) c hc
  · exact chosenClauses_sound hty hsat.1 _ c hc

end Sound

end Inox.Joined
