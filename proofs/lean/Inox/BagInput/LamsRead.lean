/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.VarFns
public import Inox.BagInput.UnintTypes
public import Inox.Joined.LamInstances
public import Inox.Joined.ProgLamsCheck
public import Inox.Lams
public import Inox.Joined.ExactInhab
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The certificate of the lambdas of an input with bags

`lamsCertOf` computes what `lamsEncCheck` checks: the lambdas of the input and of the encoded input with the
types of the variables in scope (`certLams`), for each lambda of the input the lambda of the encoded input
that encodes it, and the instances of functions under which their bodies type check. `funInsts` computes the
instances of the functions of the encoded input that `progFitCheck` takes. Nothing is proved here: the
checks decide whether the result is right.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The type of a bound expression where the variables have the types of `ctx`. -/
def boundTy (R : InputRead) (ctx : List Param) (e : Expr) : Option Ty :=
  tcE R.ctors R.sorts [] [] (ctx.map fun | .Param x t => (x, t)) e

/-- The variables of a scope with their types without refinements. -/
def eraseCtx (ctx : List Param) : List Param := ctx.map fun | .Param x t => .Param x (erase t)

/-- The lambdas of the functions, sorts, variables and constraints of the input, with the variables
in scope and their types without refinements: the types of `CtxTyped`, and those that the encoder keeps up to
the names of the datatype of bags. -/
def inputLams (R : InputRead) : List LambdaEntry :=
  let vars := R.vars.map fun p => Param.Param p.1 p.2
  (R.funs.flatMap (Inox.Lams.funLams (boundTy R)) ++ R.ctors.flatMap (Inox.Lams.ctorLams (boundTy R)) ++
    Inox.Lams.tysLams (boundTy R) [] (R.vars.map Prod.snd) ++
    Inox.Lams.exprsLams (boundTy R) vars R.query ++ Inox.Lams.exprsLams (boundTy R) vars R.final).map
      fun (ps, b, ctx) => .LambdaEntry ps b (eraseCtx ctx)

/-- The lambdas of the input `R`, with the variables that they may capture. -/
def lamEntries (R : InputRead) : List LamEntry := (inputLams R).map fun | .LambdaEntry ps b ctx => (ps, b, ctx)

/-- The calls in the bodies of the lambdas `Ls`. -/
def lamCalls (R : InputRead) (Ls : List LambdaEntry) : List (Id × List Ty) :=
  Ls.flatMap fun | .LambdaEntry _ b _ => tcCallsE R.ctors R.sorts [] b

/-- The functions of the input at their own type parameters. -/
def funCalls (R0 : InputRead) : List (Id × List Ty) :=
  R0.funs.map fun | .FunDef g tparams _ _ _ _ => (g, tparams.map .TypeParameter)

/-- An instance of each function of `R0` without type parameters in `Re`, and those that the bodies of
these call. -/
def funInsts (R0 Re : InputRead) : List Inst := instsOf Re ((funCalls R0).filter (·.2.isEmpty))

/-- The kinds of the variables of `ctx` that the lambda of `ps` and `b` reads. -/
def capturedKinds (C : Coverage) (ps : List Param) (b : Expr) (ctx : List Param) : List (Id × Kind) :=
  ctx.filterMap fun
    | .Param x t =>
      if occurs_free x (.Lambda ps b) then (pkind C [] (erase t)).map (x, ·) else none

/-- The encoding of the lambda `ps`, `b` of the input among the lambdas `Le` of the encoded input. -/
def lamCertOf (C : Coverage) (R0 : InputRead) (Gi : List Inst) (Le : List LambdaEntry) (ps : List Param)
    (b : Expr) (ctx : List Param) : Option LamCert :=
  let ks := capturedKinds C ps b ctx
  Le.findSome? fun
    | .LambdaEntry ps' b' ctx' =>
      if !(paramsEq ps' (encParams C.names ps) && paramsEq ctx' (encParams C.names ctx)) then none else
      [(false, false), (true, false), (false, true), (true, true)].findSome? fun (cl, u) =>
        let c : LamCert := ⟨[], ps', b', ks, cl, u⟩
        if lamCheckC C C.sig (closedElems C) (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0.program Gi Le ps b
          ctx c then some c else none

mutual
/-- The type parameters of a type, outside of the predicates of refinements. -/
def tpsOf : Ty → List Id
  | .TypeParameter a => [a]
  | .TupleType ts | .ADTType _ ts => tpsOfL ts
  | .SetType t | .BagType t | .RefinementType _ t _ => tpsOf t
  | .MapType k v => tpsOf k ++ tpsOf v
  | .FunctionType ts t => tpsOfL ts ++ tpsOf t
  | .PiType ps t | .SigmaType ps t => tpsOfP ps ++ tpsOf t
  | _ => []
def tpsOfL : List Ty → List Id
  | [] => []
  | t :: ts => tpsOf t ++ tpsOfL ts
def tpsOfP : List Param → List Id
  | [] => []
  | .Param _ t :: ps => tpsOf t ++ tpsOfP ps
end

/-- The type parameters of the entry `ps`, `b`, `ctx` of the input: those of the types of its parameters, of
its context and of its body. -/
def entryTps (R0 : InputRead) (Gi : List Inst) (ps : List Param) (b : Expr) (ctx : List Param) : List Id :=
  (tpsOfP ps ++ tpsOfP ctx ++ ((type_of R0.program Gi [] (lamBodyCtx [] ps ctx) b).map tpsOf).getD []).eraseDups

/-- The lambdas of the functions of `R`, which the oracle of the semantics lists. -/
def funLamsC (R : InputRead) : List LambdaEntry := (progLamsC R).map lamEntry

/-- The lambdas of `R` that are of none of its functions, where quantifiers range over functions or functions take
functions: no oracle lists them, but its lambdas are typed. -/
def moreLams (C : Coverage) (R : InputRead) : List LambdaEntry :=
  if (exactFns C).isEmpty then [] else
    (inputLams R).filter fun | .LambdaEntry ps b ctx => !entryIn ps b ctx (funLamsC R)

/-- The lambdas of `R` that its certificate lists. -/
def certLams (C : Coverage) (R : InputRead) : List LambdaEntry := funLamsC R ++ moreLams C R

/-- The certificate of the lambdas of the input. A lambda without an encoding gets one that no check
accepts. -/
def lamsCertOf (C : Coverage) (R0 Re : InputRead) : LamsCert :=
  let L0 := funLamsC R0
  let Le := funLamsC Re
  let M0 := moreLams C R0
  let Me := Le ++ moreLams C Re
  -- with the functions with type parameters, whose instances `instsFitCheck` types (`genCopyCheck`)
  let Gi := instsOf R0 (lamCalls R0 (L0 ++ M0) ++ (funCalls R0).filter (!·.2.isEmpty))
  let Gs := Gi ++ sigInsts (inSigs C R0)
  let cert Le ps b ctx := (lamCertOf C R0 Gs Le ps b ctx).getD ⟨[], ps, b, [], false, false⟩
  { entries := Le
    certs := (L0.filter fun | .LambdaEntry ps b ctx => entryClosed ps b ctx).map fun
      | .LambdaEntry ps b ctx => (.LambdaEntry ps b ctx, cert Le ps b ctx)
    poly := (L0.filter fun | .LambdaEntry ps b ctx => !entryClosed ps b ctx).map fun
      | .LambdaEntry ps b ctx => (.LambdaEntry ps b ctx, entryTps R0 Gs ps b ctx, cert Le ps b ctx)
    more := M0.map fun | .LambdaEntry ps b ctx => (.LambdaEntry ps b ctx, cert Me ps b ctx)
    inst := Gi
    instE := instsOf Re (lamCalls Re Me) }

/-- The certificates of the constant lambdas of the quantifier steps of the input (`Inox.Joined.constLamsOf`), each
with the encoding of its lambda among those of the encoded input. -/
def constCerts (C : Coverage) (R0 Re : InputRead) (LC : LamsCert) : List (LambdaEntry × LamCert) :=
  let Le := LC.entries ++ Inox.Joined.constLamsOf (Re.simps.map Prod.fst)
  (Inox.Joined.constLamsOf (R0.simps.map Prod.fst)).map fun
    | .LambdaEntry ps b ctx => (.LambdaEntry ps b ctx,
        (lamCertOf C R0 (LC.inst ++ sigInsts (inSigs C R0)) Le ps b ctx).getD ⟨[], ps, b, [], false, false⟩)

theorem constCerts_fst (C : Coverage) (R0 Re : InputRead) (LC : LamsCert) :
    (constCerts C R0 Re LC).map Prod.fst = Inox.Joined.constLamsOf (R0.simps.map Prod.fst) := by
  simp only [constCerts, List.map_map]
  conv => rhs; rw [← List.map_id (Inox.Joined.constLamsOf _)]
  congr 1

/-- Each entry of the input of a certificate with its encoding, those with type parameters too: an entry
with type parameters is encoded at the substitution `[]`, where its type parameters stay, so that its
closures that capture values of these type parameters (`GenericV`) encode as those of an entry without. The other
lambdas of the input are among them. -/
def LamsCert.allCerts (LC : LamsCert) : List (LambdaEntry × LamCert) :=
  LC.certs ++ LC.poly.map (fun p => (p.1, p.2.2)) ++ LC.more

/-- The lambdas of the encoded input `Re` whose closures the oracle of the encoding admits, where it admits only
encodings (`exactFns`): those that encode a lambda of the input. The simplifier may make others of these, as it
runs after the encoder, which the values of the encoded input need not have. Nothing here reads the
interpretations of the inputs (`admEntries_interps`). -/
def admEntries (C : Coverage) (R0 Re : InputRead) : List LamEntry :=
  if (exactFns C).isEmpty then lamEntries Re else
    let Cc := (lamsCertOf C { R0 with interps := [] } { Re with interps := [] }).allCerts
    (lamEntries Re).filter fun e => Cc.any fun c => paramsBeq c.2.ps' e.1 && exprBeq c.2.body' e.2.1

theorem admEntries_interps (C : Coverage) (R0 Re : InputRead) (is js : List Interpretation) :
    admEntries C { R0 with interps := is } { Re with interps := js } = admEntries C R0 Re := rfl

/-- The encoded input `Re` that says of the uninterpreted functions whose interpretations check the refinements
of their results (`guardCheck`) that their results are refined at all arguments (`InputRead.refined`), and which
closures the oracle of the encoding admits, where it doesn't admit all of them (`exactFns`). -/
def refinedIn (C : Coverage) (R0 Re : InputRead) : InputRead :=
  { Re with
    refined := (Re.unintTys.map (·.1)).filter (guardCheck C R0 Re),
    exact := !(exactFns C).isEmpty || Re.exact, admLams := admEntries C R0 Re }

/-- `refinedIn`, where the oracle of the encoding admits all closures. -/
theorem refinedIn_of_nil {C : Coverage} (h : exactFns C = []) (R0 Re : InputRead) :
    refinedIn C R0 Re = { Re with refined := (refinedIn C R0 Re).refined, admLams := (refinedIn C R0 Re).admLams } := by
  simp [refinedIn, h]

end Inox.BagInput
