/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Lean.Elab.Command
public import Lean.Meta.AppBuilder
public import Inox.Source
public import Inox.Joined.Names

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

`Reads`, `NameReads` and `DeclReads` are what they read, each computed where it is first needed. The command `read_once f g …`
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

/-- What the functions of the link read from a certificate, each computed where it is first needed. -/
structure Reads where
  free : Thunk (List Inox.Bridge.Sig)
  sigs : Thunk (List Inox.Bridge.Sig)
  data : Thunk (List Inox.Bridge.Data)
  vars : Thunk (List (Inox.Semantics.Id × Inox.Semantics.Ty))

/-- What the functions of the link read from `r`. -/
def readsOf (r : TermSteps) : Reads :=
  let free := Thunk.mk fun _ => freeSigs r
  let sigs := Thunk.mk fun _ => sigsOf r.equations ++ free.get
  { free, sigs, data := Thunk.mk fun _ => dataOf r
    vars := Thunk.mk fun _ => varsOf r.tuples (fnVars r.tuples r.fns) sigs.get r.query }

/-- `freeSigs`, of what is read once. -/
def freeSigsR (r : TermSteps) : List Inox.Bridge.Sig := (readsOf r).free.get
/-- `sigsR`, of what is read once. -/
def sigsRR (r : TermSteps) : List Inox.Bridge.Sig := (readsOf r).sigs.get
/-- `dataOf`, of what is read once. -/
def dataOfR (r : TermSteps) : List Inox.Bridge.Data := (readsOf r).data.get
/-- `varsAt`, of what is read once. -/
def varsAtR (r : TermSteps) : List (Inox.Semantics.Id × Inox.Semantics.Ty) := (readsOf r).vars.get

theorem freeSigs_eq_R : @freeSigs = @freeSigsR := rfl
theorem sigsR_eq_R : @sigsR = @sigsRR := rfl
theorem dataOf_eq_R : @dataOf = @dataOfR := rfl
theorem varsAt_eq_R : @varsAt = @varsAtR := rfl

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
       (``varsAt, ``Reads.vars, ``varsAtR, ``varsAt_eq_R)] },
   { reads := ``declReadsOf, type := ``DeclReads, args := [``Checked]
     readers := [(``declarations, ``DeclReads.decls, ``declarationsR, ``declarations_eq_R),
       (``allDeclarations, ``DeclReads.all, ``allDeclarationsR, ``allDeclarations_eq_R)] },
   { reads := ``nameReadsOf, type := ``NameReads, args := [``Logos.Sexp, ``Checked]
     readers := [(``readLowering, ``NameReads.lowering, ``readLoweringR, ``readLowering_eq_R),
       (``appNames, ``NameReads.apps, ``appNamesR, ``appNames_eq_R),
       (``readWitnesses, ``NameReads.witnesses, ``readWitnessesR, ``readWitnesses_eq_R)] }]

/-- The function `c` as one that a record has the results of. -/
meta def reader? (c : Name) : Option (Source × Name × Name × Name) :=
  sources.findSome? fun S => (S.readers.find? (·.1 == c)).map fun p => (S, p.2)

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
  sources.filterMapM fun S => return (← placesOf S xs).map (S, ·)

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

/-- `e` where the readers and the functions of `st` take what they read of the variables `rds` from
the variables that these are given with. -/
meta partial def rewrite (st : State) (rds : List Known) (e : Expr) : MetaM Expr := do
  match e with
  | .mdata d b => return .mdata d (← rewrite st rds b)
  | .proj n i b => return .proj n i (← rewrite st rds b)
  | .lam n t b bi =>
    let t' ← rewrite st rds t
    withLocalDecl n bi t' fun x => do
      mkLambdaFVars #[x] (← under x t (b.instantiate1 x))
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
  /-- The body `b` under the binder `x` of the type `t`: with what is read of it, where a record reads
  this type alone. -/
  under (x t b : Expr) : MetaM Expr := do
    match sources.find? fun S => S.args.length == 1 && S.args.all t.isConstOf with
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

/-- Declares the versions of `f` that read once, and those of the functions that it runs. -/
meta partial def visit (f : Name) : StateRefT State MetaM Unit := do
  if (← get).contains f || (reader? f).isSome then return
  modify (·.insert f none)
  let base := privateToUserName f
  if !(`Inox).isPrefixOf base then return
  -- the versions of a function that an earlier command declared
  if (← getEnv).contains (base ++ `eq_once) then
    let sources ← forallTelescope (← getConstInfo f).type fun xs _ => sourcesOf xs
    modify (·.insert f (some
      { sources, read := base ++ `read, once := base ++ `once, thm := base ++ `eq_once }))
    return
  let (g, thm?) ← compiled f
  let env ← getEnv
  let some (.defnInfo info) := env.find? g | return
  if (← isProp info.type) then return
  let v ← foldVars info.value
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
      if (← whnf body).isSort then return none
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
    addAndCompile (← mkDef entry.read readT readV)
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

/-- Has the compiler run the functions, and those that they run, with what they read from the
certificate read once. -/
elab "read_once" fs:ident+ : command => liftTermElabM do
  let names ← fs.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
    discard <| (names.forM visit).run {}

end ReadOnce

end Inox.Joined
