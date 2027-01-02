/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Lean.Elab.Command
public import Lean.Meta.AppBuilder
public import Inox.Source
public import Inox.Joined.LamSteps
public import Inox.Joined.Names
public import Inox.Joined.Foralls
public import Inox.Joined.TotalPred
public import Inox.Rules.ModelCheck

@[expose] public section

/-!
# What functions read from a certificate, read once

The functions that link the input with the query, and that check the link, read the datatypes, the
signatures and the variables of the certificate where they need them (`dataOf`, `sigsR`,
`freeSigs`, `varsAt`), and what it says of the names of its symbols (`readLowering`, `appNames`,
`readWitnesses`, `declarations`). These go through all the terms of the certificate, or have Logos
parse its declarations, and the functions ask them
again for each type, name and expression that they look at, which on large certificates takes most
of the time of the verdict.

`Reads`, `NameReads`, `DeclReads`, `InputReads` (of the input) and `LinkReads` (of a link with the input) are
what they read, each computed where it is first needed. The command `read_once f g …`
declares, for each function that `f`, `g`, … run and that reads the certificate, the same function
given what it reads (`f.read`) and that which reads it once (`f.once`), but for those that recurse, shows that the latter is the
function, and has the compiler run it in its place in the modules that import this
(`@[csimp]`). The statements are about the functions as they are.
-/

namespace Inox.Joined

open Eo SmtEval Smtm Inox.Bridge Inox.Fresh

/-- The variables of the query of `r`. -/
def varsAt (r : TermSteps) : List (Inox.Semantics.Id × Inox.Semantics.Ty) :=
  varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query

/-- The signatures of the functions that the equations of `r` define. -/
def eqSigs (r : TermSteps) : List Inox.Bridge.Sig := sigsOf r.equations

/-- The functions that the equations of `r` define. -/
def eqFuns (r : TermSteps) : List Inox.Semantics.FunDef := r.equations.map funOf

/-- `programWithR`, with the functions `F` of the equations. -/
def programWithFuns (F : List Inox.Semantics.FunDef) (D : List Inox.Bridge.Data) (R : List Refinement)
    (extra : List Inox.Semantics.FunDef) (fe : Inox.Semantics.FunctionEquality) : Inox.Semantics.Program :=
  .Program (F ++ extra) (D.flatMap (ctorsOfDataR R))
    (D.map fun d => .Sort d.name [] none none) [] fe .PartialFunctions

/-- What the functions of the link read from a certificate, each computed where it is first needed. -/
structure Reads where
  eqs : Thunk (List Inox.Bridge.Sig)
  funs : Thunk (List Inox.Semantics.FunDef)
  ids : Thunk BackHints
  steps : Thunk StepsOnce
  free : Thunk (List Inox.Bridge.Sig)
  sigs : Thunk (List Inox.Bridge.Sig)
  data : Thunk (List Inox.Bridge.Data)
  vars : Thunk (List (Inox.Semantics.Id × Inox.Semantics.Ty))
  paths : Thunk Paths
  evs : Thunk Paths

/-- What the functions of the link read from `r`. -/
def readsOf (r : TermSteps) : Reads :=
  let free := Thunk.mk fun _ => freeSigs r
  let eqs := Thunk.mk fun _ => sigsOf r.equations
  let sigs := Thunk.mk fun _ => eqs.get ++ free.get
  let data := Thunk.mk fun _ => dataOf r
  { eqs, free, sigs, data
    funs := Thunk.mk fun _ => r.equations.map funOf
    ids := Thunk.mk fun _ =>
      { apps := r.fns.apps.map fun p => idOf p.1
        vars := (fnVars r.tuples r.fns).map fun p => (idOf p.1, p.2)
        calls := (sigs.get.filter fun s => s.params.isEmpty).map fun s => nm s.name
        props := (eqs.get.filter (·.prop)).map (·.name) }
    steps := Thunk.mk fun _ =>
      { dataT := data, freeT := free, sigsT := sigs, foT := .mk fun _ => foDatas data.get }
    vars := Thunk.mk fun _ => varsOf r.tuples (fnVars r.tuples r.fns) sigs.get r.query
    paths := Thunk.mk fun _ => Inox.Rules.pathsI r
    evs := Thunk.mk fun _ => pathsEv r }

/-- `freeSigs`, of what is read once. -/
def freeSigsR (r : TermSteps) : List Inox.Bridge.Sig := (readsOf r).free.get
/-- `sigsR`, of what is read once. -/
def sigsRR (r : TermSteps) : List Inox.Bridge.Sig := (readsOf r).sigs.get
/-- `dataOf`, of what is read once. -/
def dataOfR (r : TermSteps) : List Inox.Bridge.Data := (readsOf r).data.get
/-- `varsAt`, of what is read once. -/
def varsAtR (r : TermSteps) : List (Inox.Semantics.Id × Inox.Semantics.Ty) := (readsOf r).vars.get
/-- `eqSigs`, of what is read once. -/
def eqSigsR (r : TermSteps) : List Inox.Bridge.Sig := (readsOf r).eqs.get
/-- `eqFuns`, of what is read once. -/
def eqFunsR (r : TermSteps) : List Inox.Semantics.FunDef := (readsOf r).funs.get
/-- `appIds`, of what is read once. -/
def appIdsR (r : TermSteps) : BackHints := (readsOf r).ids.get
/-- `stepsOnce`, of what is read once. -/
def stepsOnceR (r : TermSteps) : StepsOnce := (readsOf r).steps.get
/-- `pathsI`, of what is read once. -/
def pathsIR (r : TermSteps) : Paths := (readsOf r).paths.get
/-- `pathsEv`, of what is read once. -/
def pathsEvR (r : TermSteps) : Paths := (readsOf r).evs.get

theorem eqSigs_eq_R : @eqSigs = @eqSigsR := rfl
theorem eqFuns_eq_R : @eqFuns = @eqFunsR := rfl
theorem appIds_eq_R : @appIds = @appIdsR := rfl
theorem stepsOnce_eq_R : @stepsOnce = @stepsOnceR := rfl
theorem freeSigs_eq_R : @freeSigs = @freeSigsR := rfl
theorem sigsR_eq_R : @sigsR = @sigsRR := rfl
theorem dataOf_eq_R : @dataOf = @dataOfR := rfl
theorem varsAt_eq_R : @varsAt = @varsAtR := rfl
theorem pathsI_eq_R : @Inox.Rules.pathsI = @pathsIR := rfl
theorem pathsEv_eq_R : @pathsEv = @pathsEvR := rfl

/-- What the functions of the link read of the names of a certificate, each computed where it is
first needed. -/
structure NameReads where
  lowering : Thunk (Option Names)
  apps : Thunk (List (String × Inox.Semantics.Id))
  witnesses : Thunk (List (Inox.Semantics.Id × Inox.Semantics.Id))

/-- What the functions of the link read of the names of `certificate`. -/
def nameReadsOf (certificate : Logos.Sexp) (checked : Checked) : NameReads :=
  { lowering := Thunk.mk fun _ => readLowering certificate checked
    apps := Thunk.mk fun _ => appNames certificate checked
    witnesses := Thunk.mk fun _ => readWitnesses certificate checked }

/-- `readLowering`, of what is read once. -/
def readLoweringR (certificate : Logos.Sexp) (checked : Checked) : Option Names :=
  (nameReadsOf certificate checked).lowering.get
/-- `appNames`, of what is read once. -/
def appNamesR (certificate : Logos.Sexp) (checked : Checked) : List (String × Inox.Semantics.Id) :=
  (nameReadsOf certificate checked).apps.get
/-- `readWitnesses`, of what is read once. -/
def readWitnessesR (certificate : Logos.Sexp) (checked : Checked) :
    List (Inox.Semantics.Id × Inox.Semantics.Id) :=
  (nameReadsOf certificate checked).witnesses.get

theorem readLowering_eq_R : @readLowering = @readLoweringR := rfl
theorem appNames_eq_R : @appNames = @appNamesR := rfl
theorem readWitnesses_eq_R : @readWitnesses = @readWitnessesR := rfl

/-- The declarations of a certificate, each computed where they are first needed. -/
structure DeclReads where
  decls : Thunk (List Logos.Sexp)
  all : Thunk (List Logos.Sexp)

/-- The declarations of the certificate `checked`. -/
def declReadsOf (checked : Checked) : DeclReads :=
  { decls := Thunk.mk fun _ => declarations checked
    all := Thunk.mk fun _ => allDeclarations checked }

/-- `declarations`, of what is read once. -/
def declarationsR (checked : Checked) : List Logos.Sexp := (declReadsOf checked).decls.get
/-- `allDeclarations`, of what is read once. -/
def allDeclarationsR (checked : Checked) : List Logos.Sexp := (declReadsOf checked).all.get

theorem declarations_eq_R : @declarations = @declarationsR := rfl
theorem allDeclarations_eq_R : @allDeclarations = @allDeclarationsR := rfl

/-- What the functions of the link compute of the constraints of the input, each where it is first
needed: these after the steps of their simplifications, which are all checked for it, their
quantifiers, what each of the steps is of, and the functions whose recursion ends (`recValues`). -/
structure InputReads where
  final : Thunk (List Inox.Semantics.Expr)
  exs : Thunk (List Inox.Semantics.Expr)
  trails : Thunk (List (Inox.Semantics.Expr × Thunk (List (Inox.Semantics.Expr × Inox.Simplified.Step))))
  insts : Thunk (List (Inox.Joined.Callee × List Inox.Semantics.Ty × List Inox.Semantics.Ty × Inox.Semantics.Ty))
  recs : Thunk (List (Inox.Joined.Callee × List Inox.Semantics.Ty × List Inox.Semantics.Ty))

/-- What the functions of the link compute of the constraints of `R`. -/
def inputReadsOf (R : InputRead) : InputReads :=
  let final := Thunk.mk fun _ => R.final
  { final
    exs := Thunk.mk fun _ => Link.exsOf R.funs final.get
    trails := Thunk.mk fun _ => simpTrails R
    insts := Thunk.mk fun _ => recInsts R
    recs := Thunk.mk fun _ => recValues R }

/-- `InputRead.final`, of what is read once. -/
def finalR (R : InputRead) : List Inox.Semantics.Expr := (inputReadsOf R).final.get
/-- `Link.exs`, of what is read once. -/
def exsR (R : InputRead) : List Inox.Semantics.Expr := (inputReadsOf R).exs.get

/-- `simpTrails`, of what is read once. -/
def simpTrailsR (R : InputRead) : List (Inox.Semantics.Expr × Thunk (List (Inox.Semantics.Expr × Inox.Simplified.Step))) :=
  (inputReadsOf R).trails.get

/-- `recInsts`, of what is read once. -/
def recInstsR (R : InputRead) :
    List (Inox.Joined.Callee × List Inox.Semantics.Ty × List Inox.Semantics.Ty × Inox.Semantics.Ty) :=
  (inputReadsOf R).insts.get
/-- `recValues`, of what is read once. -/
def recValuesR (R : InputRead) : List (Inox.Joined.Callee × List Inox.Semantics.Ty × List Inox.Semantics.Ty) :=
  (inputReadsOf R).recs.get

theorem final_eq_R : @InputRead.final = @finalR := rfl
theorem exs_eq_R : @Link.exs = @exsR := rfl
theorem simpTrails_eq_R : @simpTrails = @simpTrailsR := rfl
theorem recInsts_eq_R : @recInsts = @recInstsR := rfl
theorem recValues_eq_R : @recValues = @recValuesR := rfl

/-- `Link.ins`, which asks once whether the equality of each instance of the link is typed. -/
def Link.insMemo (L : Link) (R : InputRead) : Insts :=
  let A := L.ins R
  let tab := (L.instIds R).map fun i => (i, Thunk.mk fun _ => A.eqTyped i)
  { A with eqTyped := fun i => match tab.lookup i with
      | some t => t.get
      | none => A.eqTyped i }

/-- The instances of `Link.dataKind`, given what `Link.ins` says of the instances of the link. -/
def Link.dataSetIn (L : Link) (R : InputRead) (A : Insts) : List Inox.Semantics.Id :=
  let l := L.insts
  let S := L.dataSortsIn R l A
  if S.all (plainSort R.ctors R.sorts S A) && S.all (L.ctorsIn R l) then S else []

/-- The instances of `Link.dataKind`. -/
def Link.dataSet (L : Link) (R : InputRead) : List Inox.Semantics.Id := L.dataSetIn R (L.ins R)

/-- `Link.dataKind`, which asks whether the instance is one of `Link.dataSet`. -/
def Link.dataKindIn (L : Link) (R : InputRead) (i : Inox.Semantics.Id) : Bool := (L.dataSet R).contains i

@[csimp] theorem Link.dataKind_eq_in : @Link.dataKind = @Link.dataKindIn := by
  funext L R i
  change Link.dataKindOnce L R i = _
  unfold Link.dataKindOnce Link.dataKindIn Link.dataSet Link.dataSetIn
  dsimp only
  cases h : (List.all _ _ && List.all _ (L.ctorsIn R L.insts))
  · rw [Bool.and_assoc, h]; simp
  · rw [Bool.and_assoc, h]; simp

/-- What the functions of the link compute of the link itself, each where it is first needed: the instances of the
sorts, those whose values are lowered and compared as plain ones, those whose equality the lowering keeps, whether
the datatypes that are lowered along their types pass their checks. -/
structure LinkReads where
  ins : Thunk Insts
  data : Thunk (List Inox.Semantics.Id)
  eqs : Thunk (List Inox.Semantics.Id)
  cls : Thunk (List Inox.Semantics.Id)
  kd : Thunk Bool
  kf : Thunk Bool
  fns : Thunk (List Inox.Semantics.Id)
  typed : Thunk (List Inox.Semantics.Id)

/-- What the functions of the link compute of `L` with the input `R`. -/
def linkReadsOf (L : Link) (R : InputRead) : LinkReads :=
  let ins := Thunk.mk fun _ => L.insMemo R
  { ins
    data := Thunk.mk fun _ => L.dataSetIn R ins.get
    eqs := Thunk.mk fun _ => L.eqList R
    cls := Thunk.mk fun _ => L.clList R
    kd := Thunk.mk fun _ => L.kdOk R
    kf := Thunk.mk fun _ => L.kfOk R
    fns := Thunk.mk fun _ => L.fnSorts R
    typed := Thunk.mk fun _ => L.typedGs R }

theorem Link.insMemo_eq {L : Link} {R : InputRead} : L.insMemo R = L.ins R := by
  have h : ∀ (l : List Inox.Semantics.Id) (f : Inox.Semantics.Id → Bool) (i : Inox.Semantics.Id),
      (match (l.map fun i => (i, Thunk.mk fun _ => f i)).lookup i with
        | some t => t.get
        | none => f i) = f i := by
    intro l f i
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.map_cons, List.lookup_cons]
      cases e : i == j
      · exact ih
      · cases beq_iff_eq.mp e; rfl
  unfold Link.insMemo
  dsimp only
  simp only [h]

/-- `Link.ins`, of what is read once. -/
def linkInsR (L : Link) (R : InputRead) : Insts := (linkReadsOf L R).ins.get
/-- `Link.dataSet`, of what is read once. -/
def linkDataR (L : Link) (R : InputRead) : List Inox.Semantics.Id := (linkReadsOf L R).data.get
/-- `Link.eqList`, of what is read once. -/
def linkEqsR (L : Link) (R : InputRead) : List Inox.Semantics.Id := (linkReadsOf L R).eqs.get
/-- `Link.clList`, of what is read once. -/
def linkClsR (L : Link) (R : InputRead) : List Inox.Semantics.Id := (linkReadsOf L R).cls.get
/-- `Link.kdOk`, of what is read once. -/
def linkKdR (L : Link) (R : InputRead) : Bool := (linkReadsOf L R).kd.get
/-- `Link.kfOk`, of what is read once. -/
def linkKfR (L : Link) (R : InputRead) : Bool := (linkReadsOf L R).kf.get
/-- `Link.fnSorts`, of what is read once. -/
def linkFnsR (L : Link) (R : InputRead) : List Inox.Semantics.Id := (linkReadsOf L R).fns.get
/-- `Link.typedGs`, of what is read once. -/
def linkTypedR (L : Link) (R : InputRead) : List Inox.Semantics.Id := (linkReadsOf L R).typed.get
theorem linkIns_eq_R : @Link.ins = @linkInsR := by funext L R; exact Link.insMemo_eq.symm
theorem linkData_eq_R : @Link.dataSet = @linkDataR := by
  funext L R
  change _ = L.dataSetIn R (L.insMemo R)
  rw [Link.insMemo_eq]
  rfl
theorem linkEqs_eq_R : @Link.eqList = @linkEqsR := rfl
theorem linkCls_eq_R : @Link.clList = @linkClsR := rfl
theorem linkKd_eq_R : @Link.kdOk = @linkKdR := rfl
theorem linkKf_eq_R : @Link.kfOk = @linkKfR := rfl
theorem linkFns_eq_R : @Link.fnSorts = @linkFnsR := rfl
theorem linkTyped_eq_R : @Link.typedGs = @linkTypedR := rfl

namespace ReadOnce

open Lean Meta Elab Command

/-- A record of what is read of arguments of the types `args`: the function `reads` gives it, and
`readers` are the functions that it has the results of, with the fields that have them, and with the
functions that read these fields and the theorems that these are the same. -/
structure Source where
  reads : Name
  type : Name
  args : List Name
  readers : List (Name × Name × Name × Name)

meta def sources : List Source :=
  [{ reads := ``readsOf, type := ``Reads, args := [``TermSteps]
     readers := [(``freeSigs, ``Reads.free, ``freeSigsR, ``freeSigs_eq_R),
       (``sigsR, ``Reads.sigs, ``sigsRR, ``sigsR_eq_R),
       (``dataOf, ``Reads.data, ``dataOfR, ``dataOf_eq_R),
       (``varsAt, ``Reads.vars, ``varsAtR, ``varsAt_eq_R),
       (``eqSigs, ``Reads.eqs, ``eqSigsR, ``eqSigs_eq_R),
       (``eqFuns, ``Reads.funs, ``eqFunsR, ``eqFuns_eq_R),
       (``appIds, ``Reads.ids, ``appIdsR, ``appIds_eq_R),
       (``stepsOnce, ``Reads.steps, ``stepsOnceR, ``stepsOnce_eq_R),
       (``Inox.Rules.pathsI, ``Reads.paths, ``pathsIR, ``pathsI_eq_R),
       (``pathsEv, ``Reads.evs, ``pathsEvR, ``pathsEv_eq_R)] },
   { reads := ``declReadsOf, type := ``DeclReads, args := [``Checked]
     readers := [(``declarations, ``DeclReads.decls, ``declarationsR, ``declarations_eq_R),
       (``allDeclarations, ``DeclReads.all, ``allDeclarationsR, ``allDeclarations_eq_R)] },
   { reads := ``inputReadsOf, type := ``InputReads, args := [``InputRead]
     readers := [(``InputRead.final, ``InputReads.final, ``finalR, ``final_eq_R),
       (``Link.exs, ``InputReads.exs, ``exsR, ``exs_eq_R),
       (``simpTrails, ``InputReads.trails, ``simpTrailsR, ``simpTrails_eq_R),
       (``recInsts, ``InputReads.insts, ``recInstsR, ``recInsts_eq_R),
       (``recValues, ``InputReads.recs, ``recValuesR, ``recValues_eq_R)] },
   { reads := ``nameReadsOf, type := ``NameReads, args := [``Logos.Sexp, ``Checked]
     readers := [(``readLowering, ``NameReads.lowering, ``readLoweringR, ``readLowering_eq_R),
       (``appNames, ``NameReads.apps, ``appNamesR, ``appNames_eq_R),
       (``readWitnesses, ``NameReads.witnesses, ``readWitnessesR, ``readWitnesses_eq_R)] },
   { reads := ``linkReadsOf, type := ``LinkReads, args := [``Link, ``InputRead]
     readers := [(``Link.ins, ``LinkReads.ins, ``linkInsR, ``linkIns_eq_R),
       (``Link.dataSet, ``LinkReads.data, ``linkDataR, ``linkData_eq_R),
       (``Link.eqList, ``LinkReads.eqs, ``linkEqsR, ``linkEqs_eq_R),
       (``Link.clList, ``LinkReads.cls, ``linkClsR, ``linkCls_eq_R),
       (``Link.kdOk, ``LinkReads.kd, ``linkKdR, ``linkKd_eq_R),
       (``Link.kfOk, ``LinkReads.kf, ``linkKfR, ``linkKf_eq_R),
       (``Link.fnSorts, ``LinkReads.fns, ``linkFnsR, ``linkFns_eq_R),
       (``Link.typedGs, ``LinkReads.typed, ``linkTypedR, ``linkTyped_eq_R)] }]

/-- The record of the signature of the names that a link matches and of the kinds of the variables of the
input, which are computed of those of `linkReadsOf`: the commands that come after `sigReadsOf` use it. -/
meta def sigSource : Source :=
  { reads := `Inox.Certify.sigReadsOf, type := `Inox.Certify.SigReads, args := [``Link, ``InputRead]
    readers := [(``Link.sig, `Inox.Certify.SigReads.sig, `Inox.Certify.linkSigR, `Inox.Certify.linkSig_eq_R),
      (``Link.ctxTab, `Inox.Certify.SigReads.ctx, `Inox.Certify.linkCtxR, `Inox.Certify.linkCtx_eq_R)] }

/-- The records that a command uses. -/
meta class Sources where
  all : List Source

meta section
variable [Sources]

/-- The function `c` as one that a record has the results of. -/
meta def reader? (c : Name) : Option (Source × Name × Name × Name) :=
  Sources.all.findSome? fun S => (S.readers.find? (·.1 == c)).map fun p => (S, p.2)

/-- A function that has a version that reads once: `read`, which is given what it reads of its
arguments, those of the records `sources` at the places that these come with, and `once`, with the
theorem that it is the function. -/
structure Entry where
  sources : List (Source × List Nat)
  read : Name
  once : Name
  thm : Name

/-- What is read of some arguments: the record, these, and the variable that has it. -/
structure Known where
  source : Source
  args : List Expr
  val : Expr

/-- The functions looked at: those that read the certificate, and `none` for the others. -/
meta abbrev State := Std.HashMap Name (Option Entry)

/-- The places of the first variables of `xs` of the types that the record `S` reads. -/
meta def placesOf (S : Source) (xs : Array Expr) : MetaM (Option (List Nat)) := do
  let is ← S.args.mapM fun T => xs.findIdxM? fun x => return (← inferType x).isConstOf T
  return is.mapM id

/-- The records that a function of the variables `xs` can be given, with the places of what they
read. -/
meta def sourcesOf (xs : Array Expr) : MetaM (List (Source × List Nat)) :=
  Sources.all.filterMapM fun S => return (← placesOf S xs).map (S, ·)

/-- What the record `S` has of the arguments `as`: the variable of `rds` that has it, or this read
again. -/
meta def valueOf (rds : List Known) (S : Source) (as : List Expr) : Expr :=
  match rds.find? fun k => k.source.reads == S.reads && k.args == as with
  | some k => k.val
  | none => mkAppN (mkConst S.reads) as.toArray

/-- `e` with the calls of `varsOf` with what `varsAt` gives it as calls of `varsAt`. -/
meta def foldVars (e : Expr) : MetaM Expr := do
  let some v := (← getConstInfo ``varsAt).value? | return e
  let .lam _ _ body _ := v | return e
  if !e.getUsedConstants.contains ``varsOf then return e
  Core.transform e (pre := fun e => do
    if e.isAppOfArity ``varsOf 4 then
      let q := e.appArg!
      if q.isAppOfArity ``TermSteps.query 1 && e == body.instantiate1 q.appArg! then
        return .done (mkApp (mkConst ``varsAt) q.appArg!)
    return .continue)

/-- `e` with what it computes of the equations of a certificate as calls of `eqSigs` and `eqFuns`. -/
meta def foldEqs (e : Expr) : MetaM Expr := do
  let cs := e.getUsedConstants
  if !cs.contains ``TermSteps.equations || !(cs.contains ``sigsOf || cs.contains ``funOf ||
    cs.contains ``programWithR) then return e
  let of? (q : Expr) : Option Expr :=
    if q.isAppOfArity ``TermSteps.equations 1 then some q.appArg! else none
  Core.transform e (pre := fun e => do
    if e.isAppOfArity ``sigsOf 1 then
      if let some r := of? e.appArg! then return .visit (mkApp (mkConst ``eqSigs) r)
    if e.isAppOfArity ``List.map 4 && (e.getArg! 2).eta.isConstOf ``funOf then
      if let some r := of? e.appArg! then return .visit (mkApp (mkConst ``eqFuns) r)
    if e.isAppOfArity ``programWithR 5 then
      if let some r := of? (e.getArg! 2) then
        return .visit (mkAppN (mkConst ``programWithFuns)
          #[mkApp (mkConst ``eqFuns) r, e.getArg! 0, e.getArg! 1, e.getArg! 3, e.getArg! 4])
    return .continue)

/-- `e` where the readers and the functions of `st` take what they read of the variables `rds` from
the variables that these are given with. -/
meta partial def rewrite (st : State) (rds : List Known) (e : Expr) : MetaM Expr := do
  match e with
  | .mdata d b => return .mdata d (← rewrite st rds b)
  | .proj n i b => return .proj n i (← rewrite st rds b)
  | .lam .. => lams [] #[] e
  | .forallE n t b bi =>
    let t' ← rewrite st rds t
    withLocalDecl n bi t' fun x => do mkForallFVars #[x] (← rewrite st rds (b.instantiate1 x))
  | .letE n t v b nd =>
    let t' ← rewrite st rds t
    let v' ← rewrite st rds v
    withLetDecl n t' v' (nondep := nd) fun x => do
      mkLetFVars (usedLetOnly := false) (generalizeNondepLet := false) #[x] (← under x t (b.instantiate1 x))
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args ← e.getAppArgs.mapM (rewrite st rds)
    let .const c us := f | return mkAppN (← rewrite st rds f) args
    if let some (S, fld, fR, _) := reader? c then
      if args.size != S.args.length then return mkAppN (mkConst fR) args
      return ← mkAppM ``Thunk.get #[mkApp (mkConst fld) (valueOf rds S args.toList)]
    if let some (some k) := st[c]? then
      if k.sources.all fun (_, is) => is.all (· < args.size) then
        let vals := k.sources.map fun (S, is) => valueOf rds S (is.map (args[·]!))
        return mkAppN (mkAppN (.const k.read us) vals.toArray) args
      return mkAppN (.const k.once us) args
    return mkAppN f args
  | _ => return e
where
  /-- `e` under the binders `xs`. What is read of these comes after the last of the binders that follow
  each other: the compiler takes the case of a match for a function where it comes between them. -/
  lams (known : List (Expr × Expr)) (xs : Array Expr) (e : Expr) : MetaM Expr := do
    match e with
    | .lam n t b bi =>
      withLocalDecl n bi (← rewrite st rds t) fun x => lams (known ++ [(x, t)]) (xs.push x) (b.instantiate1 x)
    | _ => mkLambdaFVars xs (← unders rds known e)
  /-- The body `b` under binders with their types, with what is read of each of them. -/
  unders (rds : List Known) (known : List (Expr × Expr)) (b : Expr) : MetaM Expr := do
    match known with
    | [] => rewrite st rds b
    | (x, t) :: known =>
      match Sources.all.find? fun S => S.args.length == 1 && S.args.all t.isConstOf with
      | some S => withLetDecl `reads (mkConst S.type) (mkApp (mkConst S.reads) x) fun rd => do
          mkLetFVars #[rd] (← unders (⟨S, [x], rd⟩ :: rds) known b)
      | none => unders rds known b
  /-- The body `b` under the binder `x` of the type `t`: with what is read of it, where a record reads
  this type alone. -/
  under (x t b : Expr) : MetaM Expr := do
    match Sources.all.find? fun S => S.args.length == 1 && S.args.all t.isConstOf with
    | some S => withLetDecl `reads (mkConst S.type) (mkApp (mkConst S.reads) x) fun rd => do
        mkLetFVars #[rd] (← rewrite st (⟨S, [x], rd⟩ :: rds) b)
    | none => rewrite st rds b

/-- The constant that the compiler takes for `c` (`@[csimp]`), with the theorem that it is the same. -/
meta def compiled (c : Name) : CoreM (Name × Option Name) := do
  match (Compiler.CSimp.ext.getState (← getEnv)).map.find? c with
  | some e => return (e.toDeclName, some e.thmName)
  | none => return (c, none)

/-- `e` with its constants that `m` maps replaced by the variables that it maps them to. -/
meta def abstractConsts (m : List (Expr × Expr)) (e : Expr) : Expr :=
  e.replace fun e => if e.isConst then (m.find? (·.1 == e)).map (·.2) else none

/-- The proof that `v`, with its constants replaced by others that are equal to them, is `once`. -/
meta def proveOnce (f : Name) (us : List Level) (v once : Expr) (eqs : List (Expr × Name)) :
    MetaM Expr := do
  let consts := eqs.map fun (c, thm) => (c, mkConst thm c.constLevels!)
  let decls ← consts.toArray.mapM fun (c, _) => return (`c, fun _ => inferType c)
  let W ← withLocalDeclsD decls fun xs => do
    mkLambdaFVars xs (abstractConsts ((consts.map (·.1)).zip xs.toList) v)
  let mut pf ← mkEqRefl W
  for (_, h) in consts do pf ← mkCongr pf h
  let some (_, _, rhs) := (← inferType pf).eq? | throwError "not an equation"
  let lhs := mkConst f us
  let vL := mkAppN W (consts.map (·.1)).toArray
  let h1 ← mkExpectedTypeHint (← mkEqRefl lhs) (← Meta.mkEq lhs vL)
  let h2 ← mkExpectedTypeHint (← mkEqRefl once) (← Meta.mkEq rhs once)
  mkEqTrans h1 (← mkEqTrans pf h2)

/-- Whether `e` recurses, by the recursor of its type or by a well-founded relation. -/
meta def recurses (env : Environment) (e : Expr) : Bool :=
  (e.find? fun
    | .const c _ => isBRecOnRecursor env c || isRecCore env c || c == ``WellFounded.fix ||
        c == ``WellFounded.Nat.fix
    | _ => false).isSome

/-- Whether `T` is a structure with proofs among its fields: these are about the function itself. -/
meta def holdsProofs (T : Expr) : MetaM Bool := do
  let env ← getEnv
  let some S := T.getAppFn.constName? | return false
  let some info := getStructureInfo? env S | return false
  info.fieldInfo.anyM fun f => do
    forallTelescope (← getConstInfo f.projFn).type fun _ t => isProp t

/-- Declares the versions of `f` that read once, and those of the functions that it runs. -/
meta partial def visit (f : Name) : StateRefT State MetaM Unit := do
  if (← get).contains f || (reader? f).isSome then return
  modify (·.insert f none)
  let base := privateToUserName f
  if !(`Inox).isPrefixOf base then return
  -- the versions of a function that an earlier command declared, with the records that it had then
  if (← getEnv).contains (base ++ `eq_once) then
    let used := (← getConstInfo (base ++ `read)).type.getUsedConstants
    let sources ← forallTelescope (← getConstInfo f).type fun xs _ => sourcesOf xs
    let sources := sources.filter fun (S, _) => used.contains S.type
    modify (·.insert f (some
      { sources, read := base ++ `read, once := base ++ `once, thm := base ++ `eq_once }))
    return
  let (g, thm?) ← compiled f
  let env ← getEnv
  let some (.defnInfo info) := env.find? g | return
  if (← isProp info.type) then return
  -- a definition that takes most of what `f` has from `f` itself reads what `f` reads
  let own := match env.find? f with
    | some (.defnInfo d) => if g == f || recurses env d.value then none else some d
    | _ => none
  let value := match own with
    | some d => info.value.replace fun
      | .const c us => if c == f then some (d.value.instantiateLevelParams d.levelParams us) else none
      | _ => none
    | none => info.value
  let value ← if own.isSome then Core.betaReduce value else pure value
  let v ← foldEqs (← foldVars value)
  let mut eqs := []
  let mut reads := false
  for c in v.getUsedConstants do
    if c == g || c == f then continue
    if (reader? c).isSome then reads := true else
      visit c
      if let some (some _) := (← get)[c]? then reads := true
  if !reads then return
  if recurses env v then return
  let st ← get
  -- the constants that the version replaces, with the theorems that say that the others are the same
  let mut seen : Std.HashSet Expr := {}
  for c in (constsOf v) do
    if seen.contains c then continue
    seen := seen.insert c
    let .const n _ := c | continue
    if let some (_, _, _, thm) := reader? n then eqs := (c, thm) :: eqs
    else if let some (some k) := st[n]? then eqs := (c, k.thm) :: eqs
  let saved ← getEnv
  try
    let us := info.levelParams.map mkLevelParam
    let done ← forallTelescope info.type fun xs body => do
      if (← whnf body).isSort || (← holdsProofs body) then return none
      let sources ← sourcesOf xs
      if sources.isEmpty then return none
      let (read, once, thm) := (base ++ `read, base ++ `once, base ++ `eq_once)
      let decls := sources.toArray.map fun (S, _) => (`reads, fun _ => pure (mkConst S.type))
      let readV ← withLocalDeclsD decls fun rds => do
        let known := sources.zipWith (fun (S, is) rd => ⟨S, is.map (xs[·]!), rd⟩) rds.toList
        mkLambdaFVars (rds ++ xs) (← rewrite st known (v.beta xs))
      let vals := sources.map fun (S, is) => valueOf [] S (is.map (xs[·]!))
      let onceV ← mkLambdaFVars xs (mkAppN (mkAppN (.const read us) vals.toArray) xs)
      let readV ← instantiateMVars readV
      return some ({ sources, read, once, thm : Entry }, ← inferType readV, readV, onceV)
    let some (entry, readT, readV, onceV) := done | return
    let mkDef (n : Name) (t v : Expr) : MetaM Declaration := do
      return .defnDecl { name := n, levelParams := info.levelParams, type := t, value := v
                         hints := .regular (getMaxHeight (← getEnv) v + 1), safety := .safe }
    addDecl (← mkDef entry.read readT readV)
    -- what a function that the compiler puts in the place of its name gives a partial application of it to
    -- is computed once, and not at each of the calls of that
    if Compiler.hasMacroInlineAttribute env g then
      setEnv (← ofExcept (Compiler.inlineAttrs.setValue (← getEnv) entry.read .macroInline))
    compileDecl (← mkDef entry.read readT readV)
    let onceD ← mkDef entry.once info.type onceV
    addDecl onceD (forceExpose := true)
    compileDecl onceD
    let pf ← proveOnce g us v (.const entry.once us) eqs
    let pf ← match thm? with
      | some t => mkEqTrans (.const t us) pf
      | none => pure pf
    addDecl <| .thmDecl
      { name := entry.thm, levelParams := info.levelParams, value := pf
        type := ← Meta.mkEq (.const f us) (.const entry.once us) }
    Compiler.CSimp.add entry.thm .global
    modify (·.insert f (some entry))
  catch ex =>
    setEnv saved
    logInfo m!"{f} is left as it is: {ex.toMessageData}"
where
  constsOf (e : Expr) : Array Expr := Id.run do
    let mut out := #[]
    let mut seen : Std.HashSet Expr := {}
    let mut todo := #[e]
    while !todo.isEmpty do
      let e := todo.back!
      todo := todo.pop
      if seen.contains e then continue
      seen := seen.insert e
      match e with
      | .const .. => out := out.push e
      | .app f a => todo := todo.push f |>.push a
      | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
      | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
      | .mdata _ b | .proj _ _ b => todo := todo.push b
      | _ => pure ()
    return out

end

/-- Has the compiler run the functions, and those that they run, with what they read from the
certificate read once. -/
elab "read_once" fs:ident+ : command => liftTermElabM do
  let names ← fs.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let hasSig := (← getEnv).contains sigSource.reads
  letI : Sources := ⟨if hasSig then sources ++ [sigSource] else sources⟩
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
    discard <| (names.forM visit).run {}

end ReadOnce

end Inox.Joined
