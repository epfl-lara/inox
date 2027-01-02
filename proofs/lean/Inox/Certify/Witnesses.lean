/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Certify.CodeFails
public import Inox.Certify.LamRefs
public import Inox.Rules.Silent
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
# The lambdas of the query as typed terms, and the arguments where they aren't of their types

A constant of the query that names a lambda of the input holds the code of a closure of it, or the
closure that applies the code. Where Inox types the function values that its dispatcher applies
(`Link.clTyped`), it is a typed term of the query (`lamRefs`), like the variables of the input
(`typedRefs`).

`witsOf` are the arguments that the certificate names where a function value, of one of these terms,
isn't of a type of function values (`Inox.TypedTerms.ArgWit`). The model of the query takes them
(`wits_model`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.TypedTerms Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-! ## The lambdas of the query -/

/-- Inox types the closures of the lambda that the variable `c` of the query names (`codeTyped`), and the
link reads the variables that it captures. -/
def lamRefB (R : InputRead) (L : Link) (c : Id) : Bool :=
  match lamInfo L c with
  | some (_, ps, b, h) => codeTyped R L h && (lamCaps L c).all fun p =>
      occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) && L.capOk R c p
  | none => false

/-- The variable `c` of the query, of the type `C`, as a term of the type of the function values that
its dispatcher applies. -/
def lamRef (R : InputRead) (L : Link) (D : List Data) (c : Id) (C : Ty) : Option TRef :=
  (lamInfo L c).map fun (clo, ps, _, h) =>
    ⟨[], [], .UConst (nm c) (trT D C), if clo then .fn h ps.length else .code h,
      erase (L.dTy R h), C⟩

/-- The applications of the lambda `c` of the parameters `qs` and the body `b`, which captures `as` at the
kinds `kd`, have values at arguments of the types `Ts`: these are integers and Booleans, and the body is
of a kind (`kindE`), or these are of any types, and the body has values as `lamRuns` finds. -/
def lamDet (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (c : Id)
    (kd : Id → LK) (as : List (Id × Id)) (qs : List Param) (b : Expr) (Ts : List Ty) : Bool :=
  (match kindsOf Ts with
    | some ks => decide ((param_ids qs).length = ks.length) &&
        (kindE (fkOf false R.program) ((param_ids qs).zip ks ++ capKinds kd as) b).isSome
    | none => false) || lamRuns R L W V c kd as qs b Ts

/-- The applications of the lambda that the variable `c` of the query names have values, at arguments of
the erasures of the types of the parameters of `T` (`lamDet`). -/
def lamDetB (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (c : Id) (T : Ty) : Bool :=
  match lamInfo L c, fnParts T with
  | some (_, qs, b, _), some (ps, _, _) =>
    lamDet R L W V c ((L.sig R).lamKind c) (lamCaps L c) qs b (erase_params ps)
  | _, _ => false

/-- The variables of the query that name lambdas of the input whose closures Inox types whatever their
bodies are, at the types of the closures, with the types of parameters at which the applications of these
have values (`lamDetB`). -/
def clLamRefs (R : InputRead) (r : TermSteps) (L0 : Link) : List (TRef × (Ty → Bool)) :=
  let W := contractVals R (callTys L0)
  let V := contractTys R (callTys L0)
  let D := dataOf r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  Γ.filterMap fun (c, _) =>
    match Γ.lookup c with
    | some C => if lamRefB R { L0 with ur := [] } c && lamRefB R (L0.withRefs R r) c then
        (lamRef R L0 D c C).map (·, lamDetB R L0 W V c) else none
    | none => none

/-- `clLamRefs`, which reads the link with the refinements of results once. -/
def clLamRefsOnce (R : InputRead) (r : TermSteps) (L0 : Link) : List (TRef × (Ty → Bool)) :=
  let W := contractVals R (callTys L0)
  let V := contractTys R (callTys L0)
  let D := dataOf r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let L2 := L0.withRefs R r
  Γ.filterMap fun (c, _) =>
    match Γ.lookup c with
    | some C => if lamRefB R { L0 with ur := [] } c && lamRefB R L2 c then
        (lamRef R L0 D c C).map (·, lamDetB R L0 W V c) else none
    | none => none

omit [ByResults] in
@[csimp] theorem clLamRefs_eq_once : @clLamRefs = @clLamRefsOnce := rfl

/-- The lambda of the parameters `ps` and the body `b`, with the lets of `ds` around it, which captures
`as`, has only values of the type of functions from `Ts` to `U` (`typedAs_sound`). -/
def letsTyped (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (c : Id) (kd : Id → LK) (as : List (Id × Id))
    (ds : List (Id × Expr)) (ps : List Param) (b : Expr) (Ts : List Ty) (U : Ty) : Bool :=
  let Γ := capTys R L c kd as
  let e := letsE ds (.Lambda ps b)
  (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
    (ebeqs (erase_all Ts) Ts && ebeq (erase U) U) &&
    (fvE (.Lambda [] e)).all (fun x => (ibVarTy Γ x).isSome) &&
    withSems R (fun C => typedAs W V (parTF R) R.funs R.ctors R.sorts (R.stepGt (.Lambda [] e))
      (typedHeads R W V (R.stepGt (.Lambda [] e))) R.admits 200 (capHeads R L c kd as) []
      { funs := capFuns R L kd as, calls := C } Γ (capTyped R L kd as) e (.FunctionType Ts U)) &&
    lamNeed R L c kd as [] e

theorem letsTyped_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    letsTyped R (L.withInBs bs) = letsTyped R L := by
  funext W V c kd as ds ps b Ts U
  simp only [letsTyped, capHeads, capTys, capVTy_inBs, lamNeed_inBs]
  rfl

theorem letsTyped_interps {R : InputRead} {is : List Interpretation} {L : Link} :
    letsTyped { R with interps := is } L = letsTyped R L := by
  funext W V c kd as ds ps b Ts U
  simp only [letsTyped, capHeads, capTys, capVTy_interps, lamNeed_interps, typedHeads_interps, withSems_interps]
  rfl

/-- What an expression has as value is a closure that the typings need where that of the lambda without
parameters whose body it is is one. -/
theorem admitNeed_eval {O : Oracle} (hO : O.Sound) {P : Program} {vs : List Binding} {e : Expr}
    (h : O.AdmitNeed P (.ClosureV [] e (.Env [] vs))) {n : Int} {v : Value}
    (hv : eval O P true n (.Env [] vs) e = .Ok v) : O.AdmitNeed P v := by
  refine h.imp_right (Or.imp_right fun h => ?_)
  simp only [noAsmV, param_ids, Bool.and_eq_true, Bool.or_eq_true] at h
  rw [← eval_with_answer] at hv
  obtain ⟨h1, h2⟩ := h.elim (fun h => ⟨inert_noAsm h, (noAsmFree_iff _ _ _).2 fun x _ hx _ _ => by
    rw [inert_occurs h] at hx; cases hx⟩) id
  exact eval_with_noAsmV hO.toSoundRest (safeIn_safeAll P) (env := .Env [] vs) h1 h2 hv

/-- The values of the lambdas of `letsTyped` are of their types. -/
theorem letsTyped_ok [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program)
    (hcl : L.CloSorts R (L.cloSorts R)) {W : List (Callee × List Ty × List Ty)}
    (hW : CallsV O R.program (HeadV O R) W) (hDt : ByResults.on → partFns R.program = false → TypesDetR O R.program)
    {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O R.program V)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty}
    (hc : letsTyped R L W V c kd as ds ps b Ts U = true) {n : Int} {v : Value}
    (hv : eval O R.program true n (.Env [] vs) (letsE ds (.Lambda ps b)) = .Ok v)
    (htcv : TCV O R.program (.FunctionType Ts U) v) (E : List Binding) :
    O.has_type R.program (.Env [] E) v (.FunctionType Ts U) = true := by
  simp only [letsTyped, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hS, hT, hU⟩, hfv⟩, hb⟩, hnd⟩ := hc
  obtain ⟨hΓ, hbd⟩ := capTys_typed hcl hS h
  obtain ⟨C, hb, hCv, hCt⟩ := withSems_ok hO hRsp hTW hb
  have hN := lamNeed_ok hO hTW hR hcl hS h (fun x hx => by
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hfv x (fvE_sound _ hx))
      obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (ibVarTy_pair hT)
      obtain ⟨U, -, he⟩ := Option.map_eq_some_iff.mp he
      cases he; exact ⟨p, hp, rfl⟩) hnd
  exact hTW.detC _ _ (typedAs_sound hO hRsp hTW hW (stepGt_sub hO hTW (.Lambda [] (letsE ds (.Lambda ps b))))
    (rich_heads hO hTW (stepGt_sub hO hTW (.Lambda [] (letsE ds (.Lambda ps b)))) hRsp hW hV)
    (fun _ _ _ => HeadV.typed) InterpsOk.admits hV (parTF_ok hO hTW hDt) 200 _ tyAgree_nil _ _ _ _ _ _ hb (by rw [erase, ebeqs_sound hT, ebeq_sound hU]) hΓ
    (fun x hx => by
      have hs := List.all_eq_true.mp hfv x (fvE_sound _ (by simpa [occurs_free, occurs_free_params, param_ids, mem_id] using hx))
      exact ⟨hbd x, fun _ => hs⟩)
    (knownV_calls (capFuns_vals hO hTW hR h) hCv) (capHeads_ok hTW hR h) (capTyped_ok hTW hR h) hCt _ _ hv htcv (admitNeed_eval hO hN hv) E)

/-- The variables of `xs` that are variables of the input whose values Inox types (`givenTy`), with these types. -/
def givenCtx (R : InputRead) (xs : List Id) : List (Id × Ty) :=
  xs.filterMap fun x => (R.vars.lookup x).bind fun T => if givenTy R x T then some (x, erase T) else none

/-- A type that Inox gives to a value of the input, of the kind `k`, whose lowering the term `u` of the type `T` has: that
of a variable of the input, or of an expression of such variables whose values are data (`evalData`) or that is built of
what it reads from them (`builtOfTy`). -/
def termTy (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (k : LK) (T : Ty)
    (u : SmtTerm) : Option Ty :=
  (exprTerm? R L D S Γ L.pre (L.ctx R) k T u).bind fun e =>
    let Δ := givenCtx R (fvE e)
    match e with
    | .Variable x => Δ.lookup x
    | _ => if Inox.QaFree.qaFree ((Inox.Joined.qaFns R.funs).contains ·) e then
        ((tcE R.ctors R.sorts (R.stepGt e) [] Δ e).filter fun U =>
          Δ.all (fun p => tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase p.2)) &&
            (fvE e).all (fun x => (ibVarTy Δ x).isSome) && evalData R.funs R.ctors R.sorts (R.stepGt e) [] Δ Δ e U).or
        ((builtCand R.ctors R.sorts Δ 10 e).filter fun U =>
          tyBeq (erase U) U && qaFnsOk R.funs R.sorts (Inox.Joined.qaFns R.funs) &&
            builtOfTy R.funs R.ctors R.sorts Δ 10 e U)
      else none

/-- The lambda that the function `f` of the query lifts, of the parameters `ps` and the body `b`, whose
closures the dispatcher `h` applies, has values of its type, with the lets around it (`letsTyped`), if there
are any, and with these in its body (`lamValued`, `lamTold`). `told` gives the types of some of the captured values. -/
def liftValuedB [TypedLams] (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (told : Id × Id → Option Ty) (f : Id) (ps : List Param) (b : Expr)
    (h : Id) : Bool :=
  let ds := (L.sig R).lamDefs f
  let kd := (L.sig R).lamKind f
  let as := (L.sig R).lamArgs f
  as.all (fun p => occurs_free p.1 (.Lambda ps (letsE ds b))) &&
    match (L.appTy R h).map erase with
    | some (.FunctionType Ts U) => (lamValued R L W V f kd as ps (letsE ds b) Ts U ||
          lamTold R L told f kd as ps (letsE ds b) Ts U) &&
        (ds.isEmpty || letsTyped R L W V f kd as ds ps b Ts U)
    | _ => false

/-- The types of the values that a lambda captures (`termTy`), by the arguments of the call `u` of the function `s` of
the query that lifts it. -/
def argTellTys (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (s : Sig) (u : SmtTerm)
    (p : Id × Id) : Option Ty :=
  (((smtArgs u).zip (((L.sig R).lamArgs s.name).zip s.params)).find? fun a => a.2.1.1 == p.1).bind fun a =>
    termTy R L D S Γ ((L.sig R).lamKind s.name a.2.1.1) a.2.2.2 a.1

/-- The function that lifts a lambda of the body of a function of the input whose call the term `u`
is, at arguments that have values of the input, and the dispatcher of the code that the call gives,
whose function values Inox types, whatever the bodies of the lambdas are or as the body of this one has
values. -/
def liftRefB [TypedLams] (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (u : SmtTerm) : Option (Id × Id) :=
  S.findSome? fun s =>
    if !s.prop && decide (u = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs u)) &&
        tyBeq s.ret .IntegerType &&
        decide (((L.sig R).lamArgs s.name).length = s.params.length) &&
        decide ((smtArgs u).length = s.params.length) &&
        decide (((L.sig R).lamArgs s.name).map Prod.fst).Nodup &&
        ((smtArgs u).zip (((L.sig R).lamArgs s.name).zip s.params)).all fun a =>
          capTermB R L D S Γ [] [] 1000 ((L.sig R).lamKind s.name a.2.1.1) a.2.2.2 a.1
    then match (L.sig R).lams s.name with
      | some (ps, b, .code h) => if codeTyped R L h || liftValuedB R L W V (argTellTys R L D S Γ s u) s.name ps b h then
          some (s.name, h) else none
      | _ => none
    else none

/-- Whether the term `u` is the call of a function that lifts a lambda of the body of a function of the
input, at arguments that have values of the input, where it has a value, given the definitions `Δ` of constants. -/
def liftCallB (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Δ : List (SmtTerm × SmtTerm)) (u : SmtTerm) : Bool :=
  S.any fun s => ((L.sig R).lams s.name).isSome && !s.prop &&
    decide (u = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs u)) &&
    decide (((L.sig R).lamArgs s.name).length = s.params.length) &&
    decide ((smtArgs u).length = s.params.length) &&
    decide (((L.sig R).lamArgs s.name).map Prod.fst).Nodup &&
    ((smtArgs u).zip (((L.sig R).lamArgs s.name).zip s.params)).all fun a =>
      capTermB R L D S Γ Δ [] 1000 ((L.sig R).lamKind s.name a.2.1.1) a.2.2.2 a.1

/-- The codes of the lambdas of `liftLams` that read definitions of constants, each with the guard that these hold and
the definitions. -/
def definedLifts (r : TermSteps) (S : List Sig) (L : Link) (D : List Data) (Γ : List (Id × Ty)) :
    List (SmtTerm × List (SmtTerm × SmtTerm) × SmtTerm) :=
  (((liftLams r S L).filter fun l => !l.defs.isEmpty).map fun l =>
    (l.defs.foldr defGuard (.Boolean true), l.defs, (l.code D Γ).code)).dedup

/-- The calls of the script that lift lambdas, which have values under no guard (`liftCallB`), and those of
`definedLifts`. -/
def liftCalls (R : InputRead) (r : TermSteps) (L0 : Link) : List (SmtTerm × SmtTerm) :=
  if L0.lf.isEmpty then [] else
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  (((scriptTerms r).map fun u => (SmtTerm.Boolean true, ([] : List (SmtTerm × SmtTerm)), u)) ++ definedLifts r S L0 D Γ).filterMap fun (g, Δ, u) =>
    if liftCallB R { L0 with ur := [] } D S Γ Δ u && liftCallB R (L0.withRefs R r) D S Γ Δ u then some (g, u) else none

/-- `liftCalls`, which reads the link with the refinements of results once. -/
def liftCallsOnce (R : InputRead) (r : TermSteps) (L0 : Link) : List (SmtTerm × SmtTerm) :=
  if L0.lf.isEmpty then [] else
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let L2 := L0.withRefs R r
  (((scriptTerms r).map fun u => (SmtTerm.Boolean true, ([] : List (SmtTerm × SmtTerm)), u)) ++ definedLifts r S L0 D Γ).filterMap fun (g, Δ, u) =>
    if liftCallB R { L0 with ur := [] } D S Γ Δ u && liftCallB R L2 D S Γ Δ u then some (g, u) else none

omit [ByResults] in
@[csimp] theorem liftCalls_eq_once : @liftCalls = @liftCallsOnce := rfl

/-- The applications of the lambda that the function `f` of the query lifts have values, at
arguments of the erasures of the types of the parameters of `T`, as for `lamDetB`. -/
def liftDetB (R : InputRead) (L : Link) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (f : Id) (T : Ty) : Bool :=
  match (L.sig R).lams f, fnParts T with
  | some (qs, b, _), some (ps, _, _) =>
      let ds := (L.sig R).lamDefs f
      let b := letsE ds b
      letsIn qs ds && ((L.sig R).lamArgs f).all (fun p => occurs_free p.1 (.Lambda qs b)) &&
      lamDet R L W V f ((L.sig R).lamKind f) ((L.sig R).lamArgs f) qs b (erase_params ps)
  | _, _ => false

/-- The calls of the functions that lift lambdas of the bodies of functions of the input (`liftRefB`),
also with the definitions of the constants among their arguments in place (`nestedConsts`), at the types of the closures,
with the types of parameters at which the applications of these have values (`liftDetB`). -/
def liftLamRefs [TypedLams] (R : InputRead) (r : TermSteps) (L0 : Link) : List (TRef × (Ty → Bool)) :=
  if L0.lf.isEmpty then [] else
  let W := contractVals R (callTys L0)
  let V := contractTys R (callTys L0)
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  (scriptTerms r ++ (nestedConsts (typedScan R r L0).defs).map Prod.snd).filterMap fun u =>
    match liftRefB R { L0 with ur := [] } W V D S Γ u, liftRefB R (L0.withRefs R r) W V D S Γ u with
    | some (f, h), some q => if q = (f, h) then
        some (⟨[], [], u, .code h, erase (L0.dTy R h), .IntegerType⟩, liftDetB R L0 W V f) else none
    | _, _ => none

/-- `liftLamRefs`, which reads the link with the refinements of results once. -/
def liftLamRefsOnce [TypedLams] (R : InputRead) (r : TermSteps) (L0 : Link) : List (TRef × (Ty → Bool)) :=
  if L0.lf.isEmpty then [] else
  let W := contractVals R (callTys L0)
  let V := contractTys R (callTys L0)
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let L2 := L0.withRefs R r
  (scriptTerms r ++ (nestedConsts (typedScan R r L0).defs).map Prod.snd).filterMap fun u =>
    match liftRefB R { L0 with ur := [] } W V D S Γ u, liftRefB R L2 W V D S Γ u with
    | some (f, h), some q => if q = (f, h) then
        some (⟨[], [], u, .code h, erase (L0.dTy R h), .IntegerType⟩, liftDetB R L0 W V f) else none
    | _, _ => none

omit [ByResults] in
@[csimp] theorem liftLamRefs_eq_once : @liftLamRefs = @liftLamRefsOnce := rfl

/-- The variables of the query that name lambdas of the constraints that the semantics types by what these say
(`inLamTy`), at these types, where nothing else gives the types of the closures (`codeTyped`). -/
def inLamRefs (R : InputRead) (r : TermSteps) (L : Link) : List TRef :=
  if !R.total then [] else
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  L.lc.filterMap fun (c, _, _, h) =>
    match Γ.lookup c, (L.appTy R h).map erase with
    | some .IntegerType, some T => if !codeTyped R L h && inLamOk R r L c h T then
        some ⟨[], [], .UConst (nm c) (trT (dataOf r) .IntegerType), .code h, T, .IntegerType⟩ else none
    | _, _ => none

/-- The conditionals that the steps define constants as, of the types of the input that their expressions have (`termTy`), where
functions of the query lift lambdas, which may capture these constants: neither the variables of the input nor the calls
of its functions say what the types of these constants are. -/
def caseRefs (R : InputRead) (r : TermSteps) (L0 : Link) : List TRef :=
  if L0.lf.isEmpty then [] else
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let defs := (typedScan R r L0).defs
  (dataConsts (defs ++ nestedConsts defs)).flatMap fun d => match d with
    | (.UConst _ T, u@(.ite _ _ _)) => D.flatMap fun a =>
      let A := Ty.ADTType a.name []
      if a.tuple || decide (trT D A ≠ T) then [] else
      (L0.κ.map (·.1.2)).eraseDups.filterMap fun s =>
        match termTy R { L0 with ur := [] } D S Γ (.data s) A u, termTy R (L0.withRefs R r) D S Γ (.data s) A u with
        | some U, some V => if tyBeq U V then some ⟨[], [], u, .data s, erase U, A⟩ else none
        | _, _ => none
    | _ => []

/-- The variables of the query that name lambdas of the input, and the calls that lift lambdas of the
bodies of its functions, at the types of their closures, with
the types of parameters at which the applications of these have values. Inox also types a closure where its
applications have values of its type (`valLamRefs`), which it needs under total functions, as where the constraints
say why these have values (`inLamRefs`). The conditionals that lambdas may capture are also among these terms
(`caseRefs`). -/
def lamRefsD [TypedLams] (R : InputRead) (r : TermSteps) (L0 : Link) : List (TRef × (Ty → Bool)) :=
  clLamRefs R r L0 ++ liftLamRefs R r L0 ++ (valLamRefs R r L0 ++ (inLamRefs R r L0 ++ caseRefs R r L0)).map (·, fun _ => false)

/-- The variables of the query that name lambdas of the input, at the types of their closures. -/
def lamRefs [TypedLams] (R : InputRead) (r : TermSteps) (L0 : Link) : List TRef :=
  (lamRefsD R r L0).map Prod.fst

theorem lamRefB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamRefB R (L.withInBs bs) = lamRefB R L := by
  funext c
  have h : (L.withInBs bs).capData R = L.capData R := funext fun T =>
    capData_congr (L := L) (L' := L.withInBs bs) (R := R) (R' := R) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) T
  simp only [lamRefB, Link.capOk, h]
  rfl

/-- The terms of `ps` hold function values of their types, whose applications have values at arguments of
the erasures of the types of the parameters that `ps` says. -/
def FnRefsOk (D : List Data) (O : Oracle) [Inox.Bridge.FunTyping] (Ps : Program) (K : CMap)
    (C : Inox.Lowered.Codes) (CT : DCodes) (M : SmtModel) (ps : List (TRef × (Ty → Bool))) : Prop :=
  ∀ p ∈ ps, p.1.tenv = [] ∧ p.1.ctx = [] ∧ ∃ f f',
    HoldsAt D O Ps K C CT M (.Env [] []) p.1.z p.1.k p.1.T p.1.A f f' ∧
      ∀ T, p.2 T = true → AppsDet O Ps f (erase_params (((fnParts T).map (·.1)).getD []))

theorem FnRefsOk.refs [Inox.Bridge.FunTyping] {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Inox.Lowered.Codes} {CT : DCodes} {M : SmtModel} {ps : List (TRef × (Ty → Bool))}
    (h : FnRefsOk D O Ps K C CT M ps) : RefsHold D O Ps K C CT M (ps.map Prod.fst) := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨h1, h2, f, f', hf, -⟩ := h p hp
  exact ⟨[], by rw [h2]; trivial, f, f', by rw [h1]; exact hf⟩

/-- The arguments `w` of one of these terms. -/
theorem FnRefsOk.wit [Inox.Bridge.FunTyping] {D : List Data} {O : Oracle} {PW : Program}
    (hTW : O.TypingWF PW) {Ps : Program} {K : CMap}
    {C : Inox.Lowered.Codes} {CT : DCodes} {M : SmtModel} {ps : List (TRef × (Ty → Bool))}
    (h : FnRefsOk D O Ps K C CT M ps) {low : Ty → LK → Ty → Bool} {w : ArgWit}
    (hok : w.ok D low = true) {p : TRef × (Ty → Bool)} (hp : p ∈ ps) (ht : w.t = p.1)
    (hd : w.det = p.2 w.T) (hy : w.typ = false)
    (hE : ∃ E, CtxOk D O Ps K C CT M [] w.ctx E) : WitRef D O Ps K C CT M w := by
  simp only [ArgWit.ok, Bool.and_eq_true] at hok
  have hs := hok.1.1.1.1.1.2
  obtain ⟨h1, -, f, f', ⟨hz, hA, ⟨hfT, hall⟩, hk⟩, hf⟩ := h p hp
  rw [ht, h1] at hs
  obtain ⟨E, hE⟩ := hE
  rw [has_type_sameClosed hTW hs [] E] at hfT
  exact ⟨E, f, f', hE, by rw [ht]; exact ⟨hz, hA, ⟨hfT, hall⟩, hk⟩, fun h => hf _ (hd ▸ h),
    fun h => by rw [hy] at h; cases h⟩

/-- The captured variables of `capKinds` have values of these kinds where all of `as` have values of
the kinds that `kd` gives them. -/
theorem capKinds_ok {Tk : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {kd : Id → LK} {vs : List Binding} : ∀ {as : List (Id × Id)},
      (∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has Tk Cd (kd p.1) w) →
      EnvK (capKinds kd as) (.Env [] vs)
  | [], _ => fun _ _ h => by simp [capKinds] at h
  | p :: as, h0 => by
    obtain ⟨w, h1, h3⟩ := h0 p List.mem_cons_self
    have ih := capKinds_ok fun p hp => h0 p (List.mem_cons_of_mem _ hp)
    have key : ∀ k : SK, k.has w → EnvK ((p.1, k) :: capKinds kd as) (.Env [] vs) := by
      intro k hk x k' hx
      by_cases hxp : x = p.1
      · subst hxp
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hx
        subst hx
        exact ⟨w, h1, hk⟩
      · have : (x == p.1) = false := by simpa using hxp
        simp only [List.lookup_cons, this] at hx
        exact ih x k' hx
    unfold capKinds at ih key ⊢
    rw [List.filterMap_cons]
    cases hk : kd p.1 <;> simp only <;> first
      | exact ih
      | (rw [hk] at h3; cases h3; exact key _ ⟨_, rfl⟩)

theorem lamDet_ok [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hcl : L.CloSorts R (L.cloSorts R))
    {W : List (Callee × List Ty × List Ty)} (hW : CallsV O R.program (HeadV O R) W)
    {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O R.program V)
    (hDt : ByResults.on → partFns R.program = false → TypesDetR O R.program)
    {c : Id} {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has (L.sig R).kinds (CodeTy O R L) (kd p.1) w)
    {qs : List Param} {b : Expr} {Ts : List Ty} (hE1 : erase_all Ts = Ts)
    (hc : lamDet R L W V c kd as qs b Ts = true) :
    AppsDet O R.program (.ClosureV qs b (.Env [] vs)) Ts := by
  unfold lamDet at hc
  rcases Bool.or_eq_true _ _ ▸ hc with hc | hc
  · split at hc
    swap
    · cases hc
    next ks hks =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact appsDet_closure hO hTW (kindE_ok hO (fkOf_ok false _)) (capKinds_ok h) hks hc.1 hc.2
  · exact lamRuns_det hO hRsp hTW hR hcl hW hV hDt h hE1 hc

theorem lamDet_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamDet R (L.withInBs bs) = lamDet R L := by
  funext W V c kd as qs b Ts
  simp only [lamDet, lamRuns_inBs]

theorem lamDet_refs (R : InputRead) (L : Link) (u : List (Id × List Id × Id × Expr)) (rf : List Id) :
    lamDet R { L with ur := u, rf := rf } = lamDet R L := by
  funext W V c kd as qs b Ts
  simp only [lamDet, lamRuns_refs]

theorem lamDetB_refs (R : InputRead) (L : Link) (u : List (Id × List Id × Id × Expr)) (rf : List Id) :
    lamDetB R { L with ur := u, rf := rf } = lamDetB R L := by
  funext W V c T
  simp only [lamDetB, lamDet_refs]
  rfl

theorem lamDetB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamDetB R (L.withInBs bs) = lamDetB R L := by
  funext W V c T
  simp only [lamDetB, lamDet_inBs]
  rfl

theorem liftDetB_refs (R : InputRead) (L : Link) (u : List (Id × List Id × Id × Expr)) (rf : List Id) :
    liftDetB R { L with ur := u, rf := rf } = liftDetB R L := by
  funext W V f T
  simp only [liftDetB, lamDet_refs]
  rfl

theorem liftDetB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    liftDetB R (L.withInBs bs) = liftDetB R L := by
  funext W V f T
  simp only [liftDetB, lamDet_inBs]
  rfl

/-- The variables of the query that name lambdas hold function values of the types of `clLamRefs`, whose
applications have values where it says so. -/
theorem clLamRefs_hold [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hit : R.InterpsTyped O)
    (hDt : ByResults.on → partFns R.program = false → TypesDetR O R.program)
    {r : TermSteps} {L0 L : Link} (hcl0 : L0.CloSorts R (L0.cloSorts R)) {G : Graph} {vs : List Value}
    (hL : LamsLinked O R r L0 L G vs)
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) :
    FnRefsOk (dataOf r) O R.program (L0.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L0) M (clLamRefs R r L0) := by
  intro p hp
  obtain ⟨⟨c, C0⟩, -, hp⟩ := List.mem_filterMap.mp hp
  simp only at hp
  split at hp
  swap
  · cases hp
  next C hc =>
  split at hp
  swap
  · cases hp
  next hok =>
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hp
  simp only [Bool.and_eq_true] at hok
  -- the link of the graph reads the lambda as `L0` does
  obtain ⟨hB, hct, hcs, ht, hdet⟩ : lamRefB R L c = true ∧
      linkCT O (linkCd O R.program) R L0 = linkCT O (linkCd O R.program) R L ∧
      (L0.sig R).cmap = (L.sig R).cmap ∧ lamRef R L (dataOf r) c C = some t ∧
      lamDetB R L0 (contractVals R (callTys L0)) (contractTys R (callTys L0)) c =
        lamDetB R L (contractVals R (callTys L0)) (contractTys R (callTys L0)) c := by
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact ⟨(congrFun (lamRefB_inBs R _ _) c).trans hok.1, rfl, rfl, ht, by
        rw [lamDetB_inBs]; exact congrFun (congrFun (congrFun (lamDetB_refs R L0 _ _).symm _) _) _⟩
    · exact ⟨(congrFun (lamRefB_inBs R _ _) c).trans hok.2, rfl, rfl, ht, by
        rw [lamDetB_inBs]; exact congrFun (congrFun (congrFun (lamDetB_refs R L0 _ _).symm _) _) _⟩
  rw [hct, hcs, hdet]
  unfold lamRefB at hB
  unfold lamRef at ht
  split at hB
  swap
  · cases hB
  next clo ps b h hi =>
  simp only [Bool.and_eq_true] at hB
  rw [hi] at ht
  cases ht
  obtain ⟨ws0, ws, B, hcv, hj, hB', hcd, hcap⟩ := lamVar_of_info hL hbs hi hB.2
  obtain ⟨⟨B1, hB1, hb1⟩, -⟩ := codesAt_inv hj hB'
  have hA := hEnv c C hc _ hcv
  have hval := hV c C hc _ hcv
  have htyE : O.has_type R.program (.Env [] []) (.ClosureV ps b (.Env [] ws0))
      (erase (L.dTy R h)) = true := by
    obtain ⟨T, hT, -⟩ := id hcd
    rw [Link.dTy, hT]; exact codeTyped_ok hR hB.1 hcd hT []
  refine ⟨rfl, rfl, .ClosureV ps b (.Env [] ws0), _, ⟨hval, hA, ⟨htyE, ?_⟩, ?_⟩, fun T hd => ?_⟩
  · cases clo <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact vk_code_of (codesAt_some hB1) ⟨hb1, rfl⟩
    · exact ⟨_, _, .mk (codesAt_some hB1) ⟨hb1, rfl⟩, rfl,
        Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _⟩
  · cases clo <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact vk_code_of hj hB'
    · exact ⟨_, _, .mk hj hB', rfl, Inox.Lowered.fnParams_nodup _,
        Inox.Lowered.fnParams_length _⟩
  · unfold lamDetB at hd
    rw [hi] at hd
    simp only at hd
    split at hd
    swap
    · cases hd
    next he hT =>
    cases he
    rw [hT]
    have hclL : L.CloSorts R (L.cloSorts R) := by obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact hcl0
    exact lamDet_ok hO hRsp hTW hR hclL (contractVals_ok hO hRsp hTW hit headV_arrow _) (contractTys_ok hO hRsp hTW hit _) hDt (fun p hp => by
      obtain ⟨_, w, h1, -, h3⟩ := exists_of_forall₂ hcap p hp
      exact ⟨w, h1, h3.1⟩) (erase_all_erase_params _) hd

theorem liftValuedB_inBs [TypedLams] (R : InputRead) (L : Link) (bs : List Binding) :
    liftValuedB R (L.withInBs bs) = liftValuedB R L := by
  funext W V g f ps b h
  simp only [liftValuedB, sig_inBs, lamValued_inBs, lamTold_inBs, letsTyped_inBs]
  rfl

theorem termTy_inBs (R : InputRead) (L : Link) (bs : List Binding) : termTy R (L.withInBs bs) = termTy R L := by
  funext D S Γ k T u
  simp only [termTy, exprTerm?_inBs]
  rfl

theorem termTy_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    termTy { R with interps := is } L = termTy R L := by
  funext D S Γ k T u
  simp only [termTy, exprTerm?_interps]
  rfl

theorem argTellTys_inBs (R : InputRead) (L : Link) (bs : List Binding) : argTellTys R (L.withInBs bs) = argTellTys R L := by
  funext D S Γ s u p
  simp only [argTellTys, sig_inBs, termTy_inBs]

theorem argTellTys_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    argTellTys { R with interps := is } L = argTellTys R L := by
  funext D S Γ s u p
  simp only [argTellTys, sig_interps, termTy_interps]

theorem liftRefB_inBs [TypedLams] (R : InputRead) (L : Link) (bs : List Binding) :
    liftRefB R (L.withInBs bs) = liftRefB R L := by
  funext W V D S Γ u
  simp only [liftRefB, sig_inBs, capTermB_inBs, liftValuedB_inBs, argTellTys_inBs]
  rfl

theorem liftCallB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    liftCallB R (L.withInBs bs) = liftCallB R L := by
  funext D S Γ Δ u
  simp only [liftCallB, sig_inBs, capTermB_inBs]

/-- The calls of `liftCalls` have values. -/
theorem inv_liftCalls [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps}
    {L0 L : Link} {G : Graph} [G.Reads] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r)) (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] :
    Inox.Bridge.Inv G O (linkProgram R r L0) (dataOf r) (sigsR r) M (liftCalls R r L0) := by
  intro q hq hg
  unfold liftCalls at hq
  split at hq
  · cases hq
  obtain ⟨⟨g, Δ, u⟩, hm, hu⟩ := List.mem_filterMap.mp hq
  obtain ⟨h, hu⟩ := Option.ite_none_right_eq_some.mp hu
  cases hu
  have hΔ : ∀ d ∈ Δ, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true := by
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨_, -, he⟩ := List.mem_map.mp hm
      cases he
      exact fun _ h => absurd h List.not_mem_nil
    · obtain ⟨_, -, he⟩ := List.mem_map.mp (List.mem_dedup.mp hm)
      cases he
      exact (guard_defs hg).1
  have hB : liftCallB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Δ u = true := by
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · rw [liftCallB_inBs]; exact h.1
    · rw [liftCallB_inBs]; exact h.2
  obtain ⟨s, hs, hc⟩ := List.any_eq_true.mp hB
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Option.isSome_iff_exists] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ps, b, k⟩, hlk⟩, hsp⟩, hu⟩, hla⟩, hlu⟩, hnd⟩, hargs⟩ := hc
  obtain ⟨_, _, -, -, -, -, -, h⟩ := liftTerm_spec hO hL hty hS hP hcalls hs hsp hu hlk hla
    hlu hnd fun a ha => capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV
      hΔ (fun _ h => absurd h List.not_mem_nil) (hargs a ha)
  exact h

/-- The value of a term that `termTy` types, and the value of the input that it is the lowering of. -/
theorem termTy_spec [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r)) (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs))
    {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs) M)
    {k : LK} {T U : Ty} {u : SmtTerm}
    (h : termTy R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) k T u = some U) :
    ∃ v w, HasV (dataOf r) v T ∧ __smtx_model_eval M u = trV (dataOf r) v ∧ Has (L.sig R).kinds (CodeTy O R L) k w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w v (linkCT O (linkCd O R.program) R L) ∧
      ∀ E, O.has_type R.program (.Env [] E) w (erase U) = true := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bsI, B0, hE, hg⟩ := hL.given bs hbs
  obtain ⟨m, v, w, hev, h1, h2, h3, h4⟩ := exprTerm_spec hO hL hty hS hD hP hEnv hw hcalls hV hE he
  refine ⟨v, w, h1, h2, h3, h4, ?_⟩
  -- the variables of `givenCtx`, of their types
  have hgv : ∀ {xs x T}, (x, T) ∈ givenCtx R xs → erase T = T ∧ ∃ a, lookup_var bsI x = .Ok a ∧
      ∀ E, O.has_type R.program (.Env [] E) a T = true := by
    intro xs x T hm
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hm
    obtain ⟨T', hT', hy⟩ := Option.bind_eq_some_iff.mp hy
    split at hy
    · next hG =>
      cases hy
      exact ⟨erase_erase _, hg _ _ hT' hG⟩
    · cases hy
  simp only at h
  split at h
  · next x =>
    obtain ⟨hU, a, ha, ht⟩ := hgv (Inox.Lowered.mem_of_lookup h)
    have : w = a := by
      rw [fevalA] at hev
      simp only [env_vars] at hev
      rw [ha] at hev; cases hev; rfl
    rw [hU, this]; exact ht
  · split at h
    swap
    · cases h
    next hq =>
    rw [Inox.FMono.feval_eq_asmC] at hev
    have hevE : Inox.QaFree.QaProg ((Inox.Joined.qaFns R.funs).contains ·) R.program →
        eval O R.program true m (.Env [] bsI) e = .Ok w := fun hQ => by
      rw [← eval_with_answer_eq]
      rcases Inox.QaFree.eval_qaFree (qa := Inox.FMono.qaOf (asmC noGraph O R.program)) (qa' := O.answer) (g := true) hO hQ
        (Int.le_refl m) (.Env [] bsI) hq with h | h
      · rw [hev] at h; cases h
      · rw [h, hev]
    rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    swap
    · obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hU, hI⟩, h⟩ := h
      rw [tyBeq_eq _ _ hU]
      have := builtOfTy_ok (P := R.program) hO hRsp hTW (fun x T a hx ha E => by
        obtain ⟨-, a', h2, h3⟩ := hgv (Inox.Lowered.mem_of_lookup hx)
        rw [ha] at h2; cases h2
        exact hTW.true_detC _ (by simp [Question.IsExt]) (h3 E)) h (hevE (qaProg_of_qaFnsOk hI))
      exact fun E => hTW.detC _ _ (hTW.toAnswered.detC_congr (sq_erased (tyBeq_eq _ _ hU) [] E _)
        (hTW.true_detC (.has_type _ _ _ _) (by simp [Question.IsExt]) this))
    obtain ⟨hT, h⟩ := Option.filter_eq_some_iff.mp h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨ht, hb⟩, hd⟩ := h
    have hI : evalInvs R.funs R.ctors R.sorts = true := by
      simp only [evalData, Bool.and_eq_true] at hd
      have hd := hd.2
      split at hd
      · simp only [Bool.and_eq_true] at hd; exact hd.2
      · cases hd
    have hev' := hevE (evalInvs_ok (P := R.program) hO hI).1
    have hΔ : ∀ x T a, ibVarTy (givenCtx R (fvE e)) x = some T → lookup_var bsI x = .Ok a →
        erase T = T ∧ ∀ E, O.has_type R.program (.Env [] E) a T = true := fun x T a hx ha => by
      obtain ⟨h1, a', h2, h3⟩ := hgv (ibVarTy_pair hx)
      rw [ha] at h2; cases h2
      exact ⟨h1, h3⟩
    have := evalData_typed (P := R.program) hO hTW (stepGt_sub hO hTW e) tyAgree_nil (D := givenCtx R (fvE e))
      (fun x T a hx ha => by
        have hm := ht _ (ibVarTy_pair hx)
        obtain ⟨-, h3⟩ := hΔ x T a hx ha
        exact tcv_of_open hO hTW hm (openAns_true hTW.toAnswered (by simp [Question.IsExt]) (h3 [])))
      (fun x hx => ⟨fun h => by
          obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
          obtain ⟨-, a, ha, -⟩ := hgv (ibVarTy_pair hT)
          exact ⟨a, ha⟩, fun _ => hb x (fvE_sound _ hx)⟩)
      (fun x T a hx ha E => by
        obtain ⟨h1, a', h2, h3⟩ := hgv (Inox.Lowered.mem_of_lookup hx)
        rw [ha] at h2; cases h2
        exact hTW.true_detC _ (by simp [Question.IsExt]) (h3 E)) hd hev'
    rw [tcE_erased' hT]
    exact fun E => hTW.detC _ _ (this E)

/-- The calls that lift lambdas hold function values of the types of `liftLamRefs`, whose applications
have values where it says so. -/
theorem liftLamRefs_hold [TypedLams] [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hit : R.InterpsTyped O)
    (hDt : ByResults.on → partFns R.program = false → TypesDetR O R.program)
    (hTl : O.TypesLams R.program TypedLams.lams)
    {r : TermSteps} {L0 L : Link} (hcl0 : L0.CloSorts R (L0.cloSorts R)) {G : Graph} [G.Reads]
    [G.Unfolds] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r)) (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] :
    FnRefsOk (dataOf r) O R.program (L0.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L0) M (liftLamRefs R r L0) := by
  intro p hp
  unfold liftLamRefs at hp
  split at hp
  · cases hp
  obtain ⟨u, -, hp⟩ := List.mem_filterMap.mp hp
  split at hp
  swap
  · cases hp
  next f h q h1 h2 =>
  split at hp
  swap
  · cases hp
  next hq =>
  subst hq
  cases hp
  -- the link of the graph reads the call as `L0` does
  obtain ⟨hB, hct, hcs, hdT, hdet⟩ : liftRefB R L (contractVals R (callTys L0)) (contractTys R (callTys L0)) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u = some (f, h) ∧
      linkCT O (linkCd O R.program) R L0 = linkCT O (linkCd O R.program) R L ∧
      (L0.sig R).cmap = (L.sig R).cmap ∧ L0.dTy R h = L.dTy R h ∧
      liftDetB R L0 (contractVals R (callTys L0)) (contractTys R (callTys L0)) f =
        liftDetB R L (contractVals R (callTys L0)) (contractTys R (callTys L0)) f := by
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact ⟨by rw [liftRefB_inBs]; exact h1, rfl, rfl, rfl, by
        rw [liftDetB_inBs]; exact congrFun (congrFun (congrFun (liftDetB_refs R L0 _ _).symm _) _) _⟩
    · exact ⟨by rw [liftRefB_inBs]; exact h2, rfl, rfl, rfl, by
        rw [liftDetB_inBs]; exact congrFun (congrFun (congrFun (liftDetB_refs R L0 _ _).symm _) _) _⟩
  rw [hct, hcs, hdT, hdet]
  obtain ⟨s, hs, hB⟩ := List.exists_of_findSome?_eq_some hB
  split at hB
  swap
  · cases hB
  next hc =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hsp, hu⟩, hr⟩, hla⟩, hlu⟩, hnd⟩, hargs⟩ := hc
  split at hB
  swap
  · cases hB
  next ps b h' hlk =>
  split at hB
  swap
  · cases hB
  next hcl =>
  cases hB
  obtain ⟨ws, v', htold, hcap, hvT, hve, hh, hvk, -⟩ := liftTerm_specQ hO hL hty hS hP hcalls hs hsp hu hlk hla
    hlu hnd (Q := fun a w => ∀ U, termTy R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      ((L.sig R).lamKind s.name a.2.1.1) a.2.2.2 a.1 = some U → ∀ E, O.has_type R.program (.Env [] E) w (erase U) = true)
    fun a ha => by
      cases hU : termTy R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        ((L.sig R).lamKind s.name a.2.1.1) a.2.2.2 a.1 with
      | some U =>
        obtain ⟨v, w, h1, h2, h3, h4, h5⟩ := termTy_spec hO hRsp hTW hL hty hS hD hP hbs hEnv hw hcalls hV hU
        exact ⟨v, w, h1, h2, h3, h4, fun _ h => Option.some.inj h ▸ h5⟩
      | none =>
        obtain ⟨v, w, h1, h2, h3, h4⟩ := capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV
          (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) (hargs a ha)
        exact ⟨v, w, h1, h2, h3, h4, fun _ h => by cases h⟩
  rw [tyBeq_eq _ _ hr] at hvT
  cases hh with
  | code hcd =>
  obtain ⟨T, hT, hpl, -⟩ := id hcd
  have hclL : L.CloSorts R (L.cloSorts R) := by obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact hcl0
  refine ⟨rfl, rfl, _, v', ⟨hve, hvT, ⟨?_, vk_all hvk⟩, hvk⟩, fun T hd => ?_⟩
  · rw [Link.dTy, hT]
    rcases Bool.or_eq_true _ _ ▸ hcl with hcl | hcl
    · exact codeTyped_ok hR hcl hcd hT []
    · simp only [liftValuedB, Bool.and_eq_true, List.all_eq_true] at hcl
      obtain ⟨hfree, hcl⟩ := hcl
      split at hcl
      swap
      · cases hcl
      next Ts U hTe =>
      rw [hT, Option.map_some, Option.some.injEq] at hTe
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hcl
      obtain ⟨hin, hds⟩ := hcl
      have htcv := hpl.2
      rw [Option.getD_some, hTe]
      rw [hTe] at htcv
      have hclo : letsFn O R.program ((L.sig R).lamDefs s.name) ps b ws =
          .ClosureV ps (letsE ((L.sig R).lamDefs s.name) b)
            (capture (.Env [] ws) (.Lambda ps (letsE ((L.sig R).lamDefs s.name) b))) →
          O.has_type R.program (.Env [] []) (letsFn O R.program ((L.sig R).lamDefs s.name) ps b ws)
            (.FunctionType Ts U) = true := fun he => by
        rw [he] at htcv ⊢
        simp only [capture] at htcv ⊢
        have hcap' : ∀ p ∈ (L.sig R).lamArgs s.name, ∃ w, lookup_var _ p.1 = .Ok w ∧
            Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind s.name p.1) w := fun p hp =>
          let ⟨w, h1, h2⟩ := hcap p hp
          ⟨w, (Canon.lookup_sort_trim (hfree p hp) ws).trans h1, h2⟩
        rcases hin with hin | hin
        · exact lamValued_typed hO hRsp hTW hR hclL (contractVals_ok hO hRsp hTW hit headV_arrow _) hDt
            (contractTys_ok hO hRsp hTW hit _) hcap' hin htcv []
        · exact lamTold_typed hO hTW hTl hR hclL hcap' (fun p hp U h => by
            obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨w, hw, ht⟩ := htold a (List.mem_of_find?_eq_some ha)
            have he : a.2.1.1 = p.1 := by simpa using List.find?_some ha
            exact ⟨w, (Canon.lookup_sort_trim (hfree p hp) ws).trans (he ▸ hw), ht U h⟩) hin htcv []
      rcases hds with hds | hds
      · exact hclo (by rw [hds, letsFn_nil hO]; rfl)
      by_cases hx : ∃ v n, eval O R.program true n (.Env [] ws)
          (letsE ((L.sig R).lamDefs s.name) (.Lambda ps b)) = .Ok v
      · obtain ⟨v, n, hv⟩ := hx
        rw [letsFn_eq hO hv] at htcv ⊢
        exact letsTyped_ok hO hRsp hTW hR hclL (contractVals_ok hO hRsp hTW hit headV_arrow _) hDt (contractTys_ok hO hRsp hTW hit _)
          hcap hds hv htcv []
      · exact hclo (letsFn_none hx)
  · unfold liftDetB at hd
    rw [hlk] at hd
    simp only at hd
    split at hd
    swap
    · cases hd
    next he hT =>
    cases he
    simp only [Bool.and_eq_true, List.all_eq_true] at hd
    obtain ⟨⟨hds, hfree⟩, hk⟩ := hd
    rw [hT]
    intro E xs ho
    obtain ⟨n, r, hr⟩ := lamDet_ok (vs := ws) hO hRsp hTW hR hclL (contractVals_ok hO hRsp hTW hit headV_arrow _)
      (contractTys_ok hO hRsp hTW hit _) hDt hcap (erase_all_erase_params _) hk E xs ho
    exact ⟨n, r, apply_letsFn hO (decides hO hRsp hTW R.program) hds hr⟩

/-- The typings of `inLamRefs` hold. -/
theorem inLamRefs_hold [Inox.Bridge.FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) :
    ∀ t ∈ inLamRefs R r L0, t.tenv = [] ∧ t.ctx = [] ∧ ∃ f f',
      HoldsAt (dataOf r) O R.program (L0.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) M (.Env [] []) t.z t.k t.T t.A f f' := by
  intro t ht
  unfold inLamRefs at ht
  split at ht
  · cases ht
  obtain ⟨⟨c, ps, b, h⟩, -, ht⟩ := List.mem_filterMap.mp ht
  dsimp only at ht
  split at ht
  rotate_left
  · cases ht
  next T hΓ _ =>
  split at ht
  rotate_left
  · cases ht
  next hc =>
  cases ht
  obtain ⟨v, v', hv, hT, hvk⟩ := hL.inLams bs hbs c h T (Bool.and_eq_true _ _ ▸ hc).2
  have hj : ∃ j, v' = .IntV j := by cases hvk; exact ⟨_, rfl⟩
  obtain ⟨j, rfl⟩ := hj
  exact ⟨rfl, rfl, v, _, hV c _ hΓ _ hv, by simp [HasV], ⟨hT, vk_all hvk⟩, hvk⟩

/-- The typings of `caseRefs` hold. -/
theorem caseRefs_hold [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r)) (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs))
    {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs) M) :
    ∀ t ∈ caseRefs R r L0, t.tenv = [] ∧ t.ctx = [] ∧ ∃ f f',
      HoldsAt (dataOf r) O R.program (L0.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) M (.Env [] []) t.z t.k t.T t.A f f' := by
  intro t ht
  unfold caseRefs at ht
  split at ht
  · cases ht
  obtain ⟨d, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  obtain ⟨a, -, ht⟩ := List.mem_flatMap.mp ht
  dsimp only at ht
  split at ht
  · cases ht
  obtain ⟨s, -, ht⟩ := List.mem_filterMap.mp ht
  split at ht
  swap
  · cases ht
  next U V h1 h2 =>
  split at ht
  swap
  · cases ht
  next hUV =>
  obtain rfl := tyBeq_eq _ _ hUV
  cases ht
  obtain ⟨hB, hct, hcs⟩ : termTy R L (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.data s) (.ADTType a.name []) _ = some U ∧
      linkCT O (linkCd O R.program) R L0 = linkCT O (linkCd O R.program) R L ∧
      (L0.sig R).cmap = (L.sig R).cmap := by
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact ⟨by rw [termTy_inBs]; exact h1, rfl, rfl⟩
    · exact ⟨by rw [termTy_inBs]; exact h2, rfl, rfl⟩
  rw [hct, hcs]
  obtain ⟨v, w, h1, h2, -, h4, h5⟩ := termTy_spec hO hRsp hTW hL hty hS hD hP hbs hEnv hw hcalls hV hB
  exact ⟨rfl, rfl, w, v, h2, h1, ⟨h5 [], vk_all h4⟩, h4⟩

/-- The variables of the query that name lambdas, and the calls that lift lambdas, hold function
values of the types of `lamRefs`,
whose applications have values where `lamRefsD` says so. -/
theorem lamRefsD_hold [TypedLams] [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hit : R.InterpsTyped O)
    (hDt : ByResults.on → partFns R.program = false → TypesDetR O R.program)
    (hTl : O.TypesLams R.program TypedLams.lams) {L0 L : Link}
    (hcl0 : L0.CloSorts R (L0.cloSorts R)) {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value}
    (hL : LamsLinked O R r L0 L G vs) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] :
    FnRefsOk (dataOf r) O R.program (L0.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L0) M (lamRefsD R r L0) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · exact clLamRefs_hold hO hRsp hTW hR hit hDt hcl0 hL hbs hEnv hV p hp
    · exact liftLamRefs_hold hO hRsp hTW hR hit hDt hTl hcl0 hL hty hS hD hP hbs hEnv hw hcalls hV p hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp ht with ht | ht
    swap
    · obtain ⟨h1, h2, f, f', hf⟩ := (List.mem_append.mp ht).elim (inLamRefs_hold hL hbs hV t)
        (caseRefs_hold hO hRsp hTW hL hty hS hD hP hbs hEnv hw hcalls hV t)
      exact ⟨h1, h2, f, f', hf, fun _ h => by cases h⟩
    obtain ⟨h1, h2⟩ := valLamRefs_closed t ht
    obtain ⟨bs', hc, f, f', hf⟩ :=
      valLamRefs_hold hO hRsp hTW hR hit hDt hcl0 (env := .Env [] bs) hTl (lamVarsG_of_linked hL hbs) hV t ht
    rw [h2] at hc
    cases bs' with
    | nil => exact ⟨h1, h2, f, f', h1 ▸ hf, fun _ h => by cases h⟩
    | cons _ _ => exact hc.elim

/-! ## The arguments where function values aren't of their types -/

/-- No assumption of the query and no function or variable of it mentions the constants of `w`, and
the constants of the steps of `r` are apart from those of `w`. -/
def witApart (r : TermSteps) (names : Std.HashSet native_String) (w : ArgWit) : Bool :=
  (w.consts (dataOf r)).all (fun p => !names.contains p.1 &&
    ((sigsR r).all fun g => !decide (nm g.name = p.1 ∧ (g.toDef (dataOf r)).ty = p.2)) &&
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).all fun q =>
      !decide (nm q.1 = p.1 ∧ trT (dataOf r) q.2 = p.2)) &&
  r.fresh.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, T) => w.free (dataOf r) s T
    | none => true

/-- Those of `ws` that a model can take the arguments of, one after the other: each is of constants
that nothing else reads. -/
def takeWits (R : InputRead) (r : TermSteps) (L : Link) (names : Std.HashSet native_String) :
    List ArgWit → List ArgWit
  | [] => []
  | w :: ws =>
    let ws' := takeWits R r L names ws
    if w.ok (dataOf r) (L.lowTy R (dataOf r)) && witApart r names w &&
        ws'.all fun w' => (w.consts (dataOf r)).all fun p => w'.free (dataOf r) p.1 p.2
    then w :: ws' else ws'

section
variable {R : InputRead} {r : TermSteps} {L : Link} {names : Std.HashSet native_String}

theorem takeWits_spec : ∀ {ws : List ArgWit},
    (∀ w ∈ takeWits R r L names ws, w ∈ ws ∧
      w.ok (dataOf r) (L.lowTy R (dataOf r)) = true ∧ witApart r names w = true) ∧
    (takeWits R r L names ws).Pairwise (fun w w' =>
      (w.consts (dataOf r)).all (fun p => w'.free (dataOf r) p.1 p.2) = true)
  | [] => ⟨fun _ h => absurd h List.not_mem_nil, .nil⟩
  | w :: ws => by
    obtain ⟨h1, h2⟩ := takeWits_spec (ws := ws)
    simp only [takeWits]
    split
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true (p := fun w' : ArgWit => _)] at hc
      refine ⟨fun w' hw' => ?_, List.pairwise_cons.mpr ⟨hc.2, h2⟩⟩
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact ⟨List.mem_cons_self, hc.1⟩
      · exact ⟨List.mem_cons_of_mem _ (h1 w' hw').1, (h1 w' hw').2⟩
    · exact ⟨fun w' hw' => ⟨List.mem_cons_of_mem _ (h1 w' hw').1, (h1 w' hw').2⟩, h2⟩

end

/-- `t`, where the selections of its applications of constructors are their arguments. -/
def selArgs : SmtTerm → SmtTerm
  | .Apply (.DtSel s dd i j) z => fieldT s dd i (selArgs z) j
  | .Apply f a => .Apply (selArgs f) (selArgs a)
  | t => t

/-- The Boolean constants of the instances of `r` that `t` occurs in, up to `selArgs`, other than
those that a step defines and those of `names`: such as one that says that a function value isn't of a
type. Those in one clause with `t` are taken alone, where there are any: the instance of a type that
holds types of function values in several places has the constants of all of these. -/
def choiceConsts (r : TermSteps) (names : Std.HashSet native_String) (t : SmtTerm) :
    List native_String :=
  let steps := addClauseNames {} (r.fresh.map (·.const))
  let has (us : List SmtTerm) : Bool :=
    us.contains t || us.any fun u => (u matches .Apply _ _) && selArgs u = t
  let consts (us : List SmtTerm) : List native_String := us.filterMap fun
    | .UConst n .Bool => if names.contains n || steps.contains n then none else some n
    | _ => none
  let insts : List (List (List SmtTerm)) := r.instances.filterMap fun (ds, cs) =>
    let ts := (ds ++ cs).map fun c => subtermsSmt (__eo_to_smt c)
    if ts.any has then some ts else none
  match (insts.flatMap fun ts => (ts.filter has).flatMap consts).eraseDups with
  | [] => (insts.flatMap fun ts => ts.flatMap consts).eraseDups
  | ns => ns

/-- The constants of the arguments `us` of an application, of the kinds `ks` and of the types `As`
that its function reads. -/
def argConsts : List SmtTerm → List LK → List Ty → Option (List ArgConst)
  | [], [], [] => some []
  | .UConst n _ :: us, k :: ks, A :: As => (argConsts us ks As).map ((n, k, A) :: ·)
  | _, _, _ => none

/-- The types of function values in the type `T`, `n` deep: `T`, those of the parameters and of the
results of a type of function values, those of the components of tuples, of the elements of sets and
maps, and those of the fields of datatypes. -/
def fnTysIn (R : InputRead) : Nat → Ty → List Ty
  | 0, _ => []
  | n + 1, T =>
    let all (Ts : List Ty) : List Ty := Ts.flatMap (fnTysIn R n)
    match T with
    | .RefinementType _ U _ | .SetType U => fnTysIn R n U
    | .FunctionType Ts U => T :: all (Ts ++ [U])
    | .PiType ps U => T :: all (param_types ps ++ [U])
    | .TupleType Ts => all Ts
    | .SigmaType ps U => all (param_types ps ++ [U])
    | .MapType K V => all [K, V]
    | .ADTType s args => all (args ++ R.ctors.flatMap fun
        | .Constructor c s' _ => if s' == s then
            (fieldsAt R.ctors R.sorts s args c).filter fun
              | .ADTType s' _ => s' != s
              | _ => true
          else [])
    | _ => []

/-- The types of the parameters of the functions of the input whose results are of refined types, at the
type arguments of their calls, that mention no variables: a call is of the type of its result where its
arguments are of these. -/
def contractArgTys (R : InputRead) (L : Link) : List Ty :=
  R.contracts.flatMap fun (d : Contract) => (L.callInsts d.f).flatMap fun o =>
    ((param_types d.ps).map (Inox.Joined.tyAt (d.tparams.zip (o.getD [])))).filter fun T =>
      sameClosed [] T T

/-- The types that the steps of `r` may say that a function value isn't of: those of the typing symbols
and of the parameters of functions (`contractArgTys`),
and those in the types of the terms `ts` and in these, such as the types of the parameters of a
function value that the query applies; each with the context of its variables, if it has some. -/
def witTys (R : InputRead) (L : Link) (ts : List TRef) : List (List CVar × Ty) :=
  let all := ((L.tys.map (·.2.2) ++ contractArgTys R L).map fun T => ([], T)) ++
    (ts.filter fun t => t.tenv.isEmpty).map fun t => (t.ctx, t.T)
  let tys := (all.flatMap fun (ctx, T) => (fnTysIn R 8 T).map fun T =>
      (if sameClosed [] T T then [] else ctx, T)).filter
    fun (_, T) => (fnParts T).isSome && !tyBeq T (erase T)
  tys.foldl (fun Ts (ctx, T) =>
    if Ts.any (fun (ctx', T') => decide (ctx.map CVar.t = ctx'.map CVar.t) && tyBeq T T') then Ts
    else Ts ++ [(ctx, T)]) []

/-- The contexts of `witTys` are empty or those of terms of `ts`. -/
theorem witTys_ctx {R : InputRead} {L : Link} {ts : List TRef} : ∀ p ∈ witTys R L ts,
    p.1 = [] ∨ ∃ t ∈ ts, t.tenv = [] ∧ p.1 = t.ctx := by
  have hfold : ∀ (l Ts : List (List CVar × Ty)), ∀ p ∈ l.foldl (fun Ts (ctx, T) =>
      if Ts.any (fun (ctx', T') => decide (ctx.map CVar.t = ctx'.map CVar.t) && tyBeq T T') then Ts
      else Ts ++ [(ctx, T)]) Ts, p ∈ Ts ∨ p ∈ l := by
    intro l
    induction l with
    | nil => intro Ts p hp; exact .inl hp
    | cons q l ih =>
      intro Ts p hp
      rcases ih _ p hp with hp | hp
      · simp only at hp
        split at hp
        · exact .inl hp
        · rcases List.mem_append.mp hp with hp | hp
          · exact .inl hp
          · exact .inr (List.mem_singleton.mp hp ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ hp)
  intro p hp
  rcases hfold _ _ p hp with hp | hp
  · cases hp
  obtain ⟨⟨ctx, T⟩, hq, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨T', -, rfl⟩ := List.mem_map.mp hp
  simp only
  split
  · exact .inl rfl
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨q, -, he⟩ := List.mem_map.mp hq
    cases he
    exact .inl rfl
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp hq
    cases he
    obtain ⟨ht, hte⟩ := List.mem_filter.mp ht
    exact .inr ⟨t, ht, List.isEmpty_iff.mp hte, rfl⟩

/-- The terms that `f` leads to from `zs` in `n` steps. -/
def reachTerms (f : SmtTerm → List SmtTerm) : Nat → List SmtTerm → List SmtTerm
  | 0, zs => zs
  | n + 1, zs =>
    let ws := ((zs.flatMap f).filter fun w => !zs.contains w).uniqT
    if ws.isEmpty then zs else reachTerms f n (zs ++ ws)

/-- The terms that the equations `es` say equal to `z`, through the fields of the constructor
applications among them. -/
def equalTerms (es : List (SmtTerm × SmtTerm)) : Nat → SmtTerm → List SmtTerm
  | 0, z => [z]
  | n + 1, z => reachTerms (fun z =>
      (es.filterMap fun (a, b) => if a = z then some b else if b = z then some a else none) ++
        match z with
        | .Apply (.DtSel _ _ _ j) x => (equalTerms es n x).filterMap fun y =>
            (spineC y).bind fun (_, as) => as[j]?
        | _ => []) 8 [z]

/-- The equations with constants among the terms of the script. -/
def scriptEqs (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  (scriptTerms r).filterMap fun
    | .eq (.UConst n T) b => some (.UConst n T, b)
    | .eq a (.UConst n T) => some (a, .UConst n T)
    | _ => none

/-- What `t` says where the premises of its implications hold. -/
def conclusions : SmtTerm → List SmtTerm
  | .imp _ b => conclusions b
  | .and a b => conclusions a ++ conclusions b
  | t => [t]

/-- The equations with constants that the script says, some of them where a guard holds: those among its
terms that it only tests, such as those of whether a call applies a lambda, are not of them. -/
def saidEqs (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  ((extend r.base r.fresh ++ r.facts).flatMap fun t => conclusions (__eo_to_smt t)).filterMap fun
    | .eq (.UConst n T) b => some (.UConst n T, b)
    | .eq a (.UConst n T) => some (a, .UConst n T)
    | _ => none

/-- The terms that the equations `es` lead to from those of `gs` in `n` steps, each with the conditions
where one of these equations may not hold. -/
def eqChains (es : List (SmtTerm × SmtTerm)) :
    Nat → List (List SmtTerm × SmtTerm) → List (List SmtTerm × SmtTerm)
  | 0, gs => gs
  | n + 1, gs =>
    let new := gs.flatMap fun (G, t) => es.filterMap fun (a, b) =>
      (if a = t then some b else if b = t then some a else none).bind fun u =>
        if gs.any (decide <| ·.2 = u) then none else (notSame t u).map fun G' => (G' ++ G, u)
    if new.isEmpty then gs else eqChains es n (gs ++ new)

/-- The terms of `eqChains` have the value of `t` where those that it reads do. -/
theorem eqChains_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {es : List (SmtTerm × SmtTerm)}
    {v : SmtValue} : ∀ (n : Nat) (gs : List (List SmtTerm × SmtTerm)),
      (∀ g ∈ gs, (∃ x ∈ g.1, __smtx_model_eval M x = .Boolean true) ∨ v = __smtx_model_eval M g.2) →
      ∀ g ∈ eqChains es n gs,
        (∃ x ∈ g.1, __smtx_model_eval M x = .Boolean true) ∨ v = __smtx_model_eval M g.2
  | 0, _, h => h
  | n + 1, gs, h => by
    unfold eqChains
    simp only
    split
    · exact h
    refine eqChains_ok hty hw n _ fun g hg => ?_
    rcases List.mem_append.mp hg with hg | hg
    · exact h g hg
    obtain ⟨⟨G, t⟩, ht, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨⟨a, b⟩, -, hg⟩ := List.mem_filterMap.mp hg
    obtain ⟨u, -, hg⟩ := Option.bind_eq_some_iff.mp hg
    split at hg
    · cases hg
    obtain ⟨G', hG', rfl⟩ := Option.map_eq_some_iff.mp hg
    rcases h _ ht with ⟨x, hx, hxt⟩ | hv
    · exact .inl ⟨x, List.mem_append_right _ hx, hxt⟩
    rcases notSame_ok hty hw hG' with ⟨x, hx, hxt⟩ | he
    · exact .inl ⟨x, List.mem_append_left _ hx, hxt⟩
    · exact .inr (hv.trans he)

/-- The fields that the script selects of applications of constructors, and of the terms that it says
equal to these: the arguments of these, and the terms that it says equal to these (`eqChains`), as where
an argument is a name of a lambda. -/
def selClauses (r : TermSteps) : List SmtTerm :=
  let es := scriptEqs r
  let qs := (saidEqs r).uniqP
  ((scriptTerms r).flatMap fun
    | .Apply (.DtSel s d i j) x => ((x, selR x) :: es).flatMap fun (a, b) =>
        let b := if a = x then b else a
        match notSame x b, selArg s d i j b with
        | some G, some t => (eqChains qs 4 [(G, t)]).map fun (G, u) =>
            Inox.TypedTerms.orAll G (.eq (.Apply (.DtSel s d i j) x) u)
        | _, _ => []
    | _ => []).filter fun c => decide (__smtx_typeof c = .Bool)

/-- They hold in every model. -/
theorem selClauses_hold (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hw : model_wf M) :
    ∀ c ∈ selClauses r, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨hc, hb⟩ := List.mem_filter.mp hc
  rw [decide_eq_true_eq] at hb
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next s d i j x =>
  obtain ⟨⟨a, b⟩, -, hc⟩ := List.mem_flatMap.mp hc
  simp only at hc
  split at hc
  swap
  · cases hc
  next G u hG hu =>
  obtain ⟨⟨G', u'⟩, hu', rfl⟩ := List.mem_map.mp hc
  refine Inox.TypedTerms.orAll_true hty hw hb ((eqChains_ok hty hw
    (v := __smtx_model_eval M (.Apply (.DtSel s d i j) x)) 4 _ (fun g hg => ?_) _ hu').imp_right
    fun he => ?_)
  · rw [List.mem_singleton] at hg
    subst hg
    refine (notSame_ok hty hw hG).imp_right fun he => ?_
    have h1 := Inox.eval_selArg hty hw hu
    simp only [__smtx_model_eval] at h1 ⊢
    rw [he, h1]
  · show __smtx_model_eval_eq _ _ = _
    rw [he]
    exact Inox.Fresh.eval_eq_self _

/-- The arguments that the steps of `r` name where a function value of one of the terms `ts` isn't of
a type of `witTys`: those of the applications of the term, with the constants that may say
that it isn't of the type, where the equations `es` say which terms are the term. A term of the type
itself has no such arguments (`ArgWit.typ`). -/
def witCandsBy (es : List (SmtTerm × SmtTerm)) (R : InputRead) (r : TermSteps) (L : Link)
    (names : Std.HashSet native_String) (ts : List (TRef × (Ty → Bool))) : List ArgWit :=
  let D := dataOf r
  let tys := witTys R L (ts.map Prod.fst)
  if tys.isEmpty then [] else
  let A := (appTermsOf D (sigsR r) (callsI r) ++ codeFailTerms r L (linkVals R r L (callsI r))
    (ts.map (·.1.z))).map fun a =>
    (a, equalTerms es 3 a.z)
  ts.flatMap fun (t, det) => tys.flatMap fun (ctx, T) =>
    let cands (t : TRef) (det typ : Bool) : List ArgWit := A.flatMap fun (a, zs) =>
      if zs.contains t.z then
        match (appHead D a.s a.us.length t.k).bind (L.sig R).apps with
        | some (ks, _) => match argConsts a.us ks ((a.s.params.map Prod.snd).drop 1) with
          | some xs => (choiceConsts r names a.c).map fun c => ⟨c, t, ctx, T, xs, det, typ⟩
          | none => []
        | none => []
      else []
    if t.tenv.isEmpty && sameClosed t.tenv t.T (erase T) then cands t (det T) false
    else if t.tenv.isEmpty && sameClosed [] t.T T then
      ((eraseRef R t).map fun t' => cands t' false true).getD []
    else []

theorem witCandsBy_mem {es : List (SmtTerm × SmtTerm)} {R : InputRead} {r : TermSteps} {L : Link} {names : Std.HashSet native_String}
    {ts : List (TRef × (Ty → Bool))} :
    ∀ w ∈ witCandsBy es R r L names ts, ∃ p ∈ ts, ((w.t = p.1 ∧ w.det = p.2 w.T ∧ w.typ = false) ∨
        (eraseRef R p.1 = some w.t ∧ w.det = false ∧ p.1.tenv = [] ∧ sameClosed [] p.1.T w.T = true)) ∧
      (w.ctx = [] ∨ ∃ t ∈ ts.map Prod.fst, t.tenv = [] ∧ w.ctx = t.ctx) := by
  intro w hw
  unfold witCandsBy at hw
  simp only at hw
  split at hw
  · cases hw
  obtain ⟨⟨t, det⟩, ht, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨⟨ctx, T⟩, hT, hw⟩ := List.mem_flatMap.mp hw
  simp only at hw
  have key : ∀ {A : List (AppTerm × List SmtTerm)} {t : TRef} {det typ : Bool},
      w ∈ (A.flatMap fun (a, zs) =>
        if zs.contains t.z then
          match (appHead (dataOf r) a.s a.us.length t.k).bind (L.sig R).apps with
          | some (ks, _) => match argConsts a.us ks ((a.s.params.map Prod.snd).drop 1) with
            | some xs => (choiceConsts r names a.c).map fun c => (⟨c, t, ctx, T, xs, det, typ⟩ : ArgWit)
            | none => []
          | none => []
        else []) → w.t = t ∧ w.ctx = ctx ∧ w.T = T ∧ w.det = det ∧ w.typ = typ := by
    intro A t det typ hw
    obtain ⟨⟨a, zs⟩, -, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    split at hw
    swap
    · cases hw
    split at hw
    swap
    · cases hw
    split at hw
    swap
    · cases hw
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  split at hw
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key hw
    exact ⟨_, ht, .inl ⟨h1, by rw [h4, h3], h5⟩, h2 ▸ witTys_ctx _ hT⟩
  split at hw
  swap
  · cases hw
  next hc =>
  rw [Bool.and_eq_true, List.isEmpty_iff] at hc
  cases he : eraseRef R t with
  | none => simp [he] at hw
  | some t' =>
    simp only [he, Option.map_some, Option.getD_some] at hw
    obtain ⟨h1, h2, h3, h4, -⟩ := key hw
    exact ⟨_, ht, .inr ⟨by rw [h1]; exact he, h4, hc.1, by rw [h3]; exact hc.2⟩, h2 ▸ witTys_ctx _ hT⟩

/-- The arguments of `witCandsBy` by the equations that the script says, after those by all of its
equations, and before those of the terms that the applied ones are by the selections from constructions
alone: `takeWits` prefers the last ones, so that arguments for one of two lambdas in a tuple or in a
list are not taken for the other one, where the script only tests whether a component is that lambda. -/
def witCands (R : InputRead) (r : TermSteps) (L : Link) (names : Std.HashSet native_String)
    (ts : List (TRef × (Ty → Bool))) : List ArgWit :=
  witCandsBy (scriptEqs r) R r L names ts ++ (witCandsBy (saidEqs r).uniqP R r L names ts ++
    witCandsBy [] R r L names ts)

theorem witCands_mem {R : InputRead} {r : TermSteps} {L : Link} {names : Std.HashSet native_String}
    {ts : List (TRef × (Ty → Bool))} :
    ∀ w ∈ witCands R r L names ts, ∃ p ∈ ts, ((w.t = p.1 ∧ w.det = p.2 w.T ∧ w.typ = false) ∨
        (eraseRef R p.1 = some w.t ∧ w.det = false ∧ p.1.tenv = [] ∧ sameClosed [] p.1.T w.T = true)) ∧
      (w.ctx = [] ∨ ∃ t ∈ ts.map Prod.fst, t.tenv = [] ∧ w.ctx = t.ctx) := fun w hw =>
  (List.mem_append.mp hw).elim (witCandsBy_mem w) fun hw =>
    (List.mem_append.mp hw).elim (witCandsBy_mem w) (witCandsBy_mem w)

/-- The names that the constants of the arguments of `witsOf` don't have: those of the query, and those
of the symbols whose values its model chooses by themselves (`silents`). -/
def witNames (r : TermSteps) : Std.HashSet native_String :=
  (silents (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r).foldl
    (fun names q => names.insert q.1.1) (addClauseNames {} r.base)

theorem mem_witNames {r : TermSteps} {n : native_String} :
    (witNames r).contains n = true ↔ (addClauseNames {} r.base).contains n = true ∨
      ∃ q ∈ silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r, q.1.1 = n := by
  unfold witNames
  generalize silents _ _ _ _ = Q
  generalize addClauseNames {} r.base = names
  induction Q generalizing names with
  | nil => simp
  | cons q Q ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, exists_eq_or_imp]
    tauto

/-- The typed terms of the query whose arguments `witsOf` names: the variables of the input and the
lambdas, with the types of parameters at which the applications of these have values. -/
def witTerms [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List (TRef × (Ty → Bool)) :=
  (typedRefs R r L).map (·, fun _ => false) ++ lamRefsD R r L

theorem witTerms_refs [TypedLams] {R : InputRead} {r : TermSteps} {L : Link} :
    (witTerms R r L).map Prod.fst = typedRefs R r L ++ lamRefs R r L := by
  simp only [witTerms, lamRefs, List.map_append, List.map_map, Function.comp_def, List.map_id']

/-- The arguments that the model of the query takes, where function values of its typed terms aren't
of their types. -/
def witsOf [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List ArgWit :=
  let names := witNames r
  takeWits R r L names (witCands R r L names (witTerms R r L))

/-- What a model that takes the arguments of `ws` says of them. -/
def WitsOk [Inox.Bridge.FunTyping] (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (ws : List ArgWit) (M : SmtModel) : Prop :=
  ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
    (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w

/-- The constants of the steps keep the arguments that a model takes. -/
theorem witsOk_keeps [Inox.Bridge.FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {names : Std.HashSet native_String} {ws : List ArgWit} :
    ∀ st ∈ r.fresh, KeepsConst (WitsOk O R r L (takeWits R r L names ws)) st.const := by
  intro st hst s T hc M v h w hw
  have ha := (takeWits_spec.1 w hw).2.2
  simp only [witApart, Bool.and_eq_true] at ha
  have := List.all_eq_true.mp ha.2 st hst
  simp only [hc, asConst] at this
  exact WitOk.keeps this M v (h w hw)

/-- **A model of the query takes the arguments** where the function values of the terms `ts` aren't
of their types: from a model that agrees with the graph of the link and satisfies the query and
reads the symbols of `silents` as `Silent` says, one that does too and takes them. -/
theorem wits_model [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} (hTW : O.TypingWF R.program) {L : Link} (hD : DataOk (dataOf r))
    (hT : LinkTyped O R r L) {env : Env} {P : Program} {ws : List ArgWit} {Kp : SmtModel → Prop}
    (hts : ∀ w ∈ ws, ∀ M, Agrees G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M → model_wf M → Kp M →
      w.ok (dataOf r) (L.lowTy R (dataOf r)) = true →
      WitRef (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M w)
    {M : SmtModel} (hM : Agrees G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Satisfies M r.base)
    (hKp : ∀ s T, (∀ s' ∈ sigsR r, ¬(nm s'.name = s ∧ (s'.toDef (dataOf r)).ty = T)) → Keeps Kp s T) (hKM : Kp M)
    (hQ : Silent (silents (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M) :
    ∃ M', Agrees G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M' ∧ Kp M' ∧
      WitsOk O R r L (takeWits R r L (witNames r) ws) M' ∧ Satisfies M' r.base ∧
      Silent (silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M' := by
  obtain ⟨h1, h2⟩ := takeWits_spec (R := R) (r := r) (L := L) (names := witNames r)
    (ws := ws)
  obtain ⟨M', ⟨h3, h4, h7, h8⟩, h5, h6⟩ := choose_witnesses hO hTW hD hT.low
    (Good := fun M => Agrees G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M ∧
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) ∧
      Silent (silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M ∧ Kp M)
    (fun w hw => (h1 w hw).2.1) h2
    (fun w hw p hp M v ⟨hA, hb, hq, hkm⟩ => by
      obtain ⟨-, hok, ha⟩ := h1 w hw
      simp only [witApart, Bool.and_eq_true] at ha
      have hp' := List.all_eq_true.mp ha.1 p hp
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp'
      have hu : Unreserved p.1 := by
        simp only [ArgWit.ok, Bool.and_eq_true, List.all_eq_true (l := w.consts _),
          decide_eq_true_eq (p := Unreserved _)] at hok
        exact (hok.1.2 p hp).1
      have hno : ¬ (witNames r).contains p.1 = true := by rw [hp'.1.1]; decide
      rw [mem_witNames, not_or] at hno
      refine ⟨agrees_keeps hp'.1.2 hp'.2 M v hA, fun a haB => ?_, hq.set silents_ok hu
        (fun o ho => hno.2 ⟨((p.1, p.2), o), mem_silents ho, rfl⟩) hp'.2 v, hKp _ _ hp'.1.2 M v hkm⟩
      rw [eval_setConst hu M v _ (by
        cases hm : mentions p.1 p.2 (__eo_to_smt a) with
        | false => rfl
        | true =>
          have := namesCover_base r.base a haB _ _ hm
          exact absurd this hno.1)]
      exact hb a haB)
    (fun w hw M hg hwf => hts w (h1 w hw).1 M hg.1 hwf hg.2.2.2 (h1 w hw).2.1) hsat.1 ⟨hM, hsat.2, hQ, hKM⟩
  exact ⟨M', h3, h8, h6, ⟨h5, h4⟩, h7⟩

theorem inLamRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    inLamRefs { R with interps := is } r L = inLamRefs R r L := by
  have h1 : inLamTy { R with interps := is } = inLamTy R := by
    funext l
    rfl
  have h2 : ∀ L', sideLow { R with interps := is } r L' = sideLow R r L' := fun L' => by
    funext h k e y
    exact congrFun (congrFun (congrFun (congrFun (sideLowE_interps R is r L') h) k) e) (.Variable y)
  have h3 : ∀ L', inLamAt { R with interps := is } r L' = inLamAt R r L' := fun L' => by
    funext c h T
    unfold inLamAt
    rw [h1, h2]
    rfl
  have h4 : inLamOk { R with interps := is } r L = inLamOk R r L := by
    funext c h T
    simp only [inLamOk, withRefs_interps, h3]
  unfold inLamRefs
  rw [h4]
  rfl

theorem lamRefsD_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamRefsD { R with interps := is } r L = lamRefsD R r L := by
  have h1 : ∀ L', lamRefB { R with interps := is } L' = lamRefB R L' := fun L' => by
    funext c
    have h : L'.capData { R with interps := is } = L'.capData R := funext fun T =>
      capData_congr (L := L') (L' := L') (R := R) (R' := { R with interps := is }) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) T
    simp only [lamRefB, Link.capOk, h]
    rfl
  have h2 : ∀ L', liftRefB { R with interps := is } L' = liftRefB R L' := fun L' => by
    funext W V D S Γ u
    simp only [liftRefB, liftValuedB, sig_interps, capTermB_interps, lamValued_interps, lamTold_interps, letsTyped_interps,
      argTellTys_interps]
    rfl
  have h3 : ∀ L', lamDet { R with interps := is } L' = lamDet R L' := fun L' => by
    funext W V c kd as qs b Ts
    simp only [lamDet, lamRuns_interps]
    rfl
  have h4 : ∀ L', lamDetB { R with interps := is } L' = lamDetB R L' := fun L' => by
    funext W V c T
    simp only [lamDetB, h3]
    rfl
  have h5 : ∀ L', liftDetB { R with interps := is } L' = liftDetB R L' := fun L' => by
    funext W V f T
    simp only [liftDetB, h3]
    rfl
  simp only [lamRefsD, clLamRefs, liftLamRefs, caseRefs, termTy_interps, h1, h4, h5, h2, contractVals_interps, contractTys_interps, withRefs_interps, valLamRefs_interps, inLamRefs_interps]
  rfl

theorem liftCalls_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    liftCalls { R with interps := is } r L = liftCalls R r L := by
  simp only [liftCalls, liftCallB, withRefs_interps, sig_interps, capTermB_interps]
  rfl

theorem lamRefs_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamRefs { R with interps := is } r L = lamRefs R r L := by
  simp only [lamRefs, lamRefsD_interps]

theorem witsOf_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witsOf { R with interps := is } r L = witsOf R r L := by
  have h : ∀ names ws, takeWits { R with interps := is } r L names ws = takeWits R r L names ws := by
    intro names ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp only [takeWits, ih]; rfl
  simp only [witsOf, witTerms, lamRefsD_interps, h]
  rfl

end Inox.Certify
