/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached
import Inox.Input
import Inox.Joined
import Inox.LamInput
import Inox.Trusted
import Inox.Justified
import Inox.SetRefs

/-!
# The census of `inox-solution`: what the end-to-end check doesn't cover

A diagnostic that `SolutionMain.lean` prints, which nothing relies on.
-/

open Inox Inox.Bridge

/-! ## The census: what the end-to-end check doesn't cover

For a certificate where `no_input_solution` doesn't apply, which check fails, and where the
constraints aren't lowered to the query, the subterms where the lowering stops: the deepest
pair of a subterm of a constraint and of the query, at the same position, that `lowersCheck`
refuses, by the constructors of their heads. These say which construct of Inox, or which rule of
the lowering, is missing. It is a diagnostic, which nothing relies on. -/

section Census
open Inox.Semantics Inox.Joined Inox.Lowered

/-- The name of the constructor of `e`. -/
def headName : Inox.Semantics.Expr → String
  | .Assume .. => "Assume"
  | .Variable .. => "Variable"
  | .Let .. => "Let"
  | .Application .. => "Application"
  | .Lambda .. => "Lambda"
  | .Forall .. => "Forall"
  | .BoolForall .. => "BoolForall"
  | .PropAnd .. => "PropAnd"
  | .PropOr .. => "PropOr"
  | .PropImplies .. => "PropImplies"
  | .PropNot .. => "PropNot"
  | .PropEquals .. => "PropEquals"
  | .PropIf .. => "PropIf"
  | .PropAssume .. => "PropAssume"
  | .ExtEquals .. => "ExtEquals"
  | .UninterpretedCall .. => "UninterpretedCall"
  | .Error .. => "Error"
  | .FunctionInvocation .. => "FunctionInvocation"
  | .IfExpr .. => "IfExpr"
  | .CharLiteral .. => "CharLiteral"
  | .BVLiteral .. => "BVLiteral"
  | .IntegerLiteral .. => "IntegerLiteral"
  | .FractionLiteral .. => "FractionLiteral"
  | .FPLiteral .. => "FPLiteral"
  | .BooleanLiteral .. => "BooleanLiteral"
  | .StringLiteral .. => "StringLiteral"
  | .UnitLiteral .. => "UnitLiteral"
  | .RoundNearestTiesToEven .. => "RoundNearestTiesToEven"
  | .RoundNearestTiesToAway .. => "RoundNearestTiesToAway"
  | .RoundTowardPositive .. => "RoundTowardPositive"
  | .RoundTowardNegative .. => "RoundTowardNegative"
  | .RoundTowardZero .. => "RoundTowardZero"
  | .ADT .. => "ADT"
  | .IsConstructor .. => "IsConstructor"
  | .ADTSelector .. => "ADTSelector"
  | .Equals .. => "Equals"
  | .And .. => "And"
  | .Or .. => "Or"
  | .Implies .. => "Implies"
  | .Not .. => "Not"
  | .StringConcat .. => "StringConcat"
  | .SubString .. => "SubString"
  | .StringLength .. => "StringLength"
  | .Plus .. => "Plus"
  | .Minus .. => "Minus"
  | .UMinus .. => "UMinus"
  | .Times .. => "Times"
  | .Division .. => "Division"
  | .Remainder .. => "Remainder"
  | .Modulo .. => "Modulo"
  | .LessThan .. => "LessThan"
  | .GreaterThan .. => "GreaterThan"
  | .LessEquals .. => "LessEquals"
  | .GreaterEquals .. => "GreaterEquals"
  | .BVNot .. => "BVNot"
  | .BVAnd .. => "BVAnd"
  | .BVOr .. => "BVOr"
  | .BVXor .. => "BVXor"
  | .BVShiftLeft .. => "BVShiftLeft"
  | .BVAShiftRight .. => "BVAShiftRight"
  | .BVLShiftRight .. => "BVLShiftRight"
  | .BVNarrowingCast .. => "BVNarrowingCast"
  | .BVWideningCast .. => "BVWideningCast"
  | .BVUnsignedToSigned .. => "BVUnsignedToSigned"
  | .BVSignedToUnsigned .. => "BVSignedToUnsigned"
  | .BVToInt .. => "BVToInt"
  | .IntToBV .. => "IntToBV"
  | .FPEquals .. => "FPEquals"
  | .FPAdd .. => "FPAdd"
  | .FPSub .. => "FPSub"
  | .FPUMinus .. => "FPUMinus"
  | .FPFMA .. => "FPFMA"
  | .FPMul .. => "FPMul"
  | .FPDiv .. => "FPDiv"
  | .FPAbs .. => "FPAbs"
  | .FPMax .. => "FPMax"
  | .FPMin .. => "FPMin"
  | .FPRound .. => "FPRound"
  | .Sqrt .. => "Sqrt"
  | .FPCast .. => "FPCast"
  | .FPFromBinary .. => "FPFromBinary"
  | .FPToBV .. => "FPToBV"
  | .FPToReal .. => "FPToReal"
  | .FPLessThan .. => "FPLessThan"
  | .FPGreaterThan .. => "FPGreaterThan"
  | .FPLessEquals .. => "FPLessEquals"
  | .FPGreaterEquals .. => "FPGreaterEquals"
  | .FPIsZero .. => "FPIsZero"
  | .FPIsInfinite .. => "FPIsInfinite"
  | .FPIsNaN .. => "FPIsNaN"
  | .FPIsNegative .. => "FPIsNegative"
  | .FPIsPositive .. => "FPIsPositive"
  | .FPIsNormal .. => "FPIsNormal"
  | .FPIsSubnormal .. => "FPIsSubnormal"
  | .Tuple .. => "Tuple"
  | .TupleSelect .. => "TupleSelect"
  | .FiniteSet .. => "FiniteSet"
  | .SetAdd .. => "SetAdd"
  | .ElementOfSet .. => "ElementOfSet"
  | .SubsetOf .. => "SubsetOf"
  | .SetIntersection .. => "SetIntersection"
  | .SetUnion .. => "SetUnion"
  | .SetDifference .. => "SetDifference"
  | .FiniteBag .. => "FiniteBag"
  | .BagAdd .. => "BagAdd"
  | .MultiplicityInBag .. => "MultiplicityInBag"
  | .BagIntersection .. => "BagIntersection"
  | .BagUnion .. => "BagUnion"
  | .BagDifference .. => "BagDifference"
  | .FiniteMap .. => "FiniteMap"
  | .MapApply .. => "MapApply"
  | .MapUpdated .. => "MapUpdated"
  | .MapMerge .. => "MapMerge"

/-- The deepest pair of subterms of `e` and `e'`, at the same position, that `lowersCheck`
refuses where the heads of the others match, `n` deep: the subterm where the lowering of `e` to
`e'` stops. It looks through the assumption that a constraint holds, the instance of a
quantifier at a skolem and the inlined body of a call, as `holdsCheck` and `trueCheck` do. -/
def blame (S : LSig) (Γ : Id → Option (Expr × LK)) : Nat → Expr → Expr → Option (Expr × Expr)
  | 0, e, e' => some (e, e')
  | n + 1, e, e' =>
    if lowersCheck S 1000 Γ e e' .any || lowersCheck S 1000 Γ e e' .prim ||
        lowersCheck S 1000 Γ e e' .int then none
    else
      let inner := match e, e' with
        | q, .Assume p (.BooleanLiteral true) => blame S Γ n q p
        | .BoolForall [_] b, .Implies (.BooleanLiteral true) b' => blame S Γ n b b'
        | .FunctionInvocation f [] es, b' =>
          if (match b' with | .FunctionInvocation .. => false | _ => true) then
            (S.inl f).bind fun (ps, body) => blame S (inlineCtx Γ ps es) n body b'
          else none
        | _, _ => none
      let inner := inner.orElse fun _ => match kids e, kids e' with
        | some (i, es), some (j, es') =>
          if i == j && es.length == es'.length then
            (es.zip es').findSome? fun (a, a') => blame S Γ n a a'
          else none
        | _, _ => match e, e' with
          | .FunctionInvocation _ _ es, .FunctionInvocation _ _ es'
          | .ADT _ _ es, .ADT _ _ es' =>
            if es.length == es'.length then (es.zip es').findSome? fun (a, a') => blame S Γ n a a'
            else none
          | .TupleSelect a _, .TupleSelect a' _ | .ADTSelector a _, .ADTSelector a' _ =>
            blame S Γ n a a'
          | .BoolForall _ b, .BoolForall _ b' | .Let _ _ b, b' => blame S Γ n b b'
          | _, _ => none
      some (inner.getD (e, e'))

/-- The names of the heads of `e` and `e'`, and of their operands. -/
def shape (e : Expr) : String :=
  match kids e with
  | some (_, es) => s!"{headName e}({", ".intercalate (es.map headName)})"
  | none => headName e

def ppT : Nat → Inox.Semantics.Ty → String
  | 0, _ => "…"
  | n + 1, t => match t with
    | .IntegerType => "Int" | .BooleanType => "Bool" | .UnitType => "Unit"
    | .TypeParameter a => a
    | .TupleType ts => s!"(Tuple{String.join (ts.map fun a => " " ++ ppT n a)})"
    | .SetType a => s!"(Set {ppT n a})"
    | .MapType a b => s!"(Map {ppT n a} {ppT n b})"
    | .FunctionType ts r => s!"(->{String.join (ts.map fun a => " " ++ ppT n a)} {ppT n r})"
    | .ADTType s ts => s!"({s}{String.join (ts.map fun a => " " ++ ppT n a)})"
    | .RefinementType x b _ => s!"(! {x}: {ppT n b} | …)"
    | .PiType ps r => s!"(Pi {ps.length} {ppT n r})"
    | .SigmaType ps r => s!"(Sigma {ps.length} {ppT n r})"
    | _ => "T"

/-- A short rendering of `e`, `n` deep, for the census. -/
def ppE : Nat → Inox.Semantics.Expr → String
  | 0, _ => "…"
  | n + 1, e => match e with
    | .Variable x => x
    | .IntegerLiteral v => s!"{v}"
    | .BooleanLiteral b => s!"{b}"
    | .FunctionInvocation f _ es => s!"({f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .UninterpretedCall f _ es => s!"(u:{f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .Application f es => s!"(@ {ppE n f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .ADT c _ es => s!"({c}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .ADTSelector a f => s!"{ppE n a}.{f}"
    | .IsConstructor a c => s!"(is {ppE n a} {c})"
    | .Let x a b => s!"(let {x} {ppE n a} {ppE n b})"
    | .Lambda ps b => s!"(lambda ({" ".intercalate (ps.map fun | .Param x T => s!"{x}:{ppT 4 T}")}) {ppE n b})"
    | .BoolForall ps b => s!"(forall ({" ".intercalate (ps.map fun | .Param x T => s!"{x}:{ppT 4 T}")}) {ppE n b})"
    | .Assume p b => s!"(assume {ppE n p} {ppE n b})"
    | e => match kids e with
      | some (_, es) => s!"({headName e}{String.join (es.map fun a => " " ++ ppE n a)})"
      | none => headName e

def lkStr : Inox.Lowered.LK → String
  | .int => "int" | .prim => "prim" | .any => "any" | .bool => "bool"
  | .tuple _ => "tuple" | .data s => s!"data {s}" | .code g => s!"code {g}"
  | .wrap c => s!"wrap {c}" | .set _ => "set" | .map _ _ => "map" | .mset _ => "mset"
  | .bv s w => s!"bv {s} {w}" | .char => "char" | .unit => "unit" | .sbv w => s!"sbv {w}"

def funNote (S : LSig) (Γ : Id → Option (Expr × LK)) (a' : Expr) : Expr → String
  | .FunctionInvocation h tps es =>
    let g : String := match S.funs h, a' with
      | some (g, ks, k), .FunctionInvocation _ _ es' =>
        s!"{g} at [{", ".intercalate (ks.map lkStr)}] : {lkStr k}, finst {finstOk S h tps}, args " ++
          s!"{((es.zip es').zip ks).map fun ((x, x'), k) => lowersCheck S 1000 Γ x x' k}"
      | _, _ => "none"
    s!" (funs {h} ↦ {g}, inl {(S.inl h).isSome})"
  | _ => ""

/-- The checks of `linkCheck`, by name, as `linkCheck` makes them. -/
def linkParts (R : InputRead) (r : TermSteps) (L : Link) : List (String × Bool) :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  [("the datatypes of Logos are those of the input", dataLinkCheck R L (linkProgram R r L) M),
   ("the free functions of the query have bodies of their kinds",
    ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => (S.apps s.name).isSome ||
      L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.2.1 == s.name || m.2.2 == s.name) ||
        L.cs.any (·.1 == s.name) ||
        (kind D s.ret).isSome && infer D (sigsR r) s.params b == kind D s.ret)),
   ("the variables of the input are primitive, of datatypes, of functions or of tuples",
    R.vars.all (fun p => isPrimTy p.2 || isDataTy p.2 || isFunTy p.2 ||
      (smKind L.τ (L.elemData R) p.2).isSome || isTupTy p.2)),
   ("each expression of the query is what a constraint is lowered to",
    Qt.all (fun q' => litOk L W Γt Qt q' ||
      R.final.any fun q => holdsCheck S R.sorted M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 q q')),
   ("the functions of the input are lowered to those of Logos", L.φ.all (fun (f, _) =>
      match S.funs f with
      | some (g, ks, k) => funCheck S R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true)),
   ("the constructors of the input are those of Logos", L.κ.all (fun (c, _) =>
      match S.ctors c with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) c c'
      | none => true)),
   ("the types of datatypes are matched", dataMapOk R.ctors R.sorts S.ctors (dataOf r) L.μ),
   ("the variables of function values are linked to their dispatchers",
    L.ψ.all (fun (x, g) => appCheck R r L x g)),
   ("the uninterpreted functions are linked to their codes", unintsCheck R r L),
   ("the wrappers of type parameters are those of Logos", wrapLinkCheck L (linkProgram R r L)),
   ("the variables of the query are typed as those of the input", Γt.all (fun (y, T) =>
      match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => primEq T' T || fieldTyOk L.μ T' T ||
            (isFunTy T' && T matches .IntegerType) ||
            (match wrapTy L.τ T', T with
              | some c, .ADTType s [] => wrapOk D c s
              | _, _ => false) ||
            smTyOk D L.τ L.τs (L.elemData R) L.μ T' T || tupTyOk D L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T
        | none => T matches .BooleanType)),
   ("the variables of the input are those of the query", L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γt.any (·.1 == y)
        | none => true
      | _ => true)),
   ("the constructors and fields are linked one to one",
    L.κ.all (fun (c, _) => L.κ.all fun (d, _) => !(S.ctors c == S.ctors d) || c == d) &&
    L.σ.all (fun (f, _) => L.σ.all fun (g, _) => !(S.fields f == S.fields g) || f == g)),
   ("the fields of constructors are of their kinds", L.κ.all (fun (c, _) =>
      match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ s fs) => (L.instFields R s fs).all (fieldKindOk S.fieldKinds (L.fieldKind R) s)
      | _ => true)),
   ("the witnesses of quantifiers are fresh variables of the query",
    decide (W.map Prod.fst).Nodup && W.all (fun (y, _) => L.pre y == none && Γt.any (·.1 == y))),
   ("the functions that merge maps are those of the encoder", L.mg.all (mergeCheck R r L)),
   ("the functions of the constant arrays are free functions to maps", L.cs.all (constCheck R r L)),
   ("all of linkCheck", linkCheck R r L)]

/-- Where the input of `certificate` isn't lowered to its query `r`: the first check of
`linkCheck` that fails, and for the expressions of the query that no constraint is lowered to,
where the lowering of the constraint at their position stops. -/
def census (certificate : Logos.Sexp) (checked : Checked) (R : InputRead) (r : TermSteps) : List String :=
  let L := Link.choose certificate checked R r
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let W := L.wkeys R
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  let failed := (linkParts R r L).filter (!·.2) |>.map (·.1)
  let Qc := if Qt.length == R.final.length then Qt else Qt.filter (!litShape ·)
  let stops := (R.final.zip Qc).filterMap fun (q, q') =>
    if litOk L W Γt Qt q' || holdsCheck S R.sorted M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 q q' then none
    else (blame S Γ 1000 q q').map fun (a, a') =>
      let ctx := match a with
        | .Variable x => match Γ x with
          | some (y, k) => s!" [Γ {x} = {ppE 4 y} : {lkStr k}]"
          | none => s!" [Γ {x} = none]"
        | .Application (.Variable x) _ => (match Γ x with
          | some (y, k) => s!" [Γ {x} = {ppE 4 y} : {lkStr k}]"
          | none => s!" [Γ {x} = none]") ++ (match a' with
          | .FunctionInvocation g _ _ => s!" [apps {g}: {(S.apps g).isSome}]"
          | _ => "")
        | _ => ""
      s!"stops at {shape a} lowered to {shape a'}: {ppE 6 a} ~> {ppE 6 a'}{ctx}\n    in {ppE 12 q}\n    ~> {ppE 12 q'}"
  let unmatched := if Qt.length == R.final.length then [] else
    [s!"{R.final.length} constraints for {Qt.length} expressions of the query"]
  -- the functions of the input whose bodies aren't lowered to those of Logos, with where
  let P := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)
  let funStops := L.φ.filterMap fun (f, _) => match S.funs f with
    | some (g, ks, k) =>
      if funCheck S R.funs P f g ks k then none
      else match lookup_fun R.funs f, lookup_fun P g with
        | .Ok (.FunDef _ tp ps b), .Ok (.FunDef _ _ ps' b') =>
          some (match blame (S.scope f tp) (paramsCtx ps ps' ks) 1000 b b' with
            | some (a, a') => s!"the body of {f} stops at {shape a} lowered to {shape a'}: {ppE 6 a} ~> {ppE 6 a'} {funNote (S.scope f tp) (paramsCtx ps ps' ks) a' a}"
            | none => s!"the body of {f} is lowered, but not at its kind or its parameters")
        | _, _ => some s!"{f} or {g} has no body"
    | none => none
  let others := [("the refinements of the fields of Logos are those of the input",
      Inox.Joined.typedCheck R r L), ("the types of function variables are read", R.funTysOk),
    ("the query has no hints for function variables", r.fns.vars.isEmpty),
    ("the query has no hints for applications", r.fns.apps.isEmpty)].filter (!·.2) |>.map (·.1)
  failed.map (s!"fails: {·}") ++ others.map (s!"fails: {·}") ++ stops ++ funStops ++ unmatched

end Census
