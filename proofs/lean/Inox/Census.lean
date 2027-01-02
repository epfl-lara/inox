/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.OwnVars
public import Inox.Joined
public import Inox.Joined.QuotLink
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The census of `inox-solution`: what the end-to-end check doesn't cover

A diagnostic that `SolutionMain.lean` prints, which nothing relies on.
-/

open Inox Inox.Bridge

/-! ## The census: what the end-to-end check doesn't cover

For a certificate where `no_input_solution_rules` doesn't apply, which check fails, and where the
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
  | .PropAnd .. => "PropAnd"
  | .PropOr .. => "PropOr"
  | .PropImplies .. => "PropImplies"
  | .PropNot .. => "PropNot"
  | .PropEquals .. => "PropEquals"
  | .PropIf .. => "PropIf"
  | .PropAssume .. => "PropAssume"
  | .ExtEquals .. => "ExtEquals"
  | .ExtElementOfSet .. => "ExtElementOfSet"
  | .ExtSubsetOf .. => "ExtSubsetOf"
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
        | .Forall [_] b, .Implies (.BooleanLiteral true) b' => blame S Γ n b b'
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
          | .PropAssume p b, .PropAssume p' b' =>
            (blame S Γ n b b').orElse fun _ => if exprEq 1000 p p' then none else some (p, p')
          | .Let x v b, .Let x' v' b' => match (blame S Γ n v v'), kindOf S Γ v with
            | some q, _ => some q
            | none, some k => blame S (bindCtx Γ x (some (.Variable x', k))) n b b'
            | none, none => none
          | .Forall _ b, .Forall _ b' | .Let _ _ b, b' => blame S Γ n b b'
          | _, _ => none
      some (inner.getD (e, e'))

/-- The deepest propositions of `e` and `e'` at which the lowering `K` of propositions by their truth stops,
`n` deep, and whether it is asked where `e` holds: as `blame`, through what `PolLow.low` looks through. -/
def blameP {C : Type} (K : Inox.Joined.PolLow C) : Nat → C → Bool → Expr → Expr → Option (Bool × Expr × Expr)
  | 0, _, b, e, e' => some (b, e, e')
  | n + 1, γ, b, e, e' =>
    if K.blow 1000 γ b e e' || K.low 1000 γ b e e' then none else
      let inner := match e, e' with
        | .PropNot a, .PropNot a' => blameP K n γ (!b) a a'
        | .PropAnd ps, .PropAnd ps' | .PropOr ps, .PropOr ps' =>
          if ps.length == ps'.length then (ps.zip ps').findSome? fun (a, a') => blameP K n γ b a a' else none
        | .PropAssume p c, .PropAnd [p', c'] => (blameP K n γ true p p').orElse fun _ => blameP K n γ b c c'
        | .PropAssume p c, .PropAssume p' c' =>
          if b && Inox.Joined.trueLitP c' then blameP K n γ true e p'
          else (blameP K n γ true p p').orElse fun _ => blameP K n γ b c c'
        | .Let x v c, e' =>
          if Inox.Joined.aliasBody x c then blameP K n γ b v e'
          else if occurs_free x c then none else blameP K n γ b c e'
        | e, e' => (K.U γ e).bind fun q => blameP K n q.1 b q.2 e'
      some (inner.getD (b, e, e'))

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
    | .FractionLiteral n d => s!"{n}/{d}"
    | .BooleanLiteral b => s!"{b}"
    | .FunctionInvocation f _ es => s!"({f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .UninterpretedCall f _ es => s!"(u:{f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .Application f es => s!"(@ {ppE n f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .ADT c _ es => s!"({c}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .ADTSelector a f => s!"{ppE n a}.{f}"
    | .IsConstructor a c => s!"(is {ppE n a} {c})"
    | .Let x a b => s!"(let {x} {ppE n a} {ppE n b})"
    | .Lambda ps b => s!"(lambda ({" ".intercalate (ps.map fun | .Param x T => s!"{x}:{ppT 4 T}")}) {ppE n b})"
    | .Forall ps b => s!"(forall ({" ".intercalate (ps.map fun | .Param x T => s!"{x}:{ppT 4 T}")}) {ppE n b})"
    | .Assume p b => s!"(assume {ppE n p} {ppE n b})"
    | .PropAssume p b => s!"(passume {ppE n p} {ppE n b})"
    | .PropEquals a b => s!"(p= {ppE n a} {ppE n b})"
    | .PropImplies a b => s!"(p=> {ppE n a} {ppE n b})"
    | .PropNot a => s!"(pnot {ppE n a})"
    | .PropAnd es => s!"(pand{String.join (es.map fun a => " " ++ ppE n a)})"
    | .PropOr es => s!"(por{String.join (es.map fun a => " " ++ ppE n a)})"
    | .PropIf c a b => s!"(pif {ppE n c} {ppE n a} {ppE n b})"
    | .ElementOfSet a t => s!"(in {ppE n a} {ppE n t})"
    | .SetAdd t a => s!"(setadd {ppE n t} {ppE n a})"
    | .FiniteSet es T => s!"(set:{ppT 3 T}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .SetUnion a b => s!"(union {ppE n a} {ppE n b})"
    | .SubsetOf a b => s!"(subset {ppE n a} {ppE n b})"
    | e => match kids e with
      | some (_, es) => s!"({headName e}{String.join (es.map fun a => " " ++ ppE n a)})"
      | none => headName e

def lkStr : Inox.Lowered.LK → String
  | .int => "int" | .prim => "prim" | .any => "any" | .bool => "bool"
  | .tuple _ => "tuple" | .data s => s!"data {s}" | .code g => s!"code {g}"
  | .wrap w => s!"wrap {w.2}" | .mset _ e => s!"mset ({lkStr e})"
  | .mmap _ _ k w => s!"mmap ({lkStr k}) ({lkStr w})"
  | .bv s w => s!"bv {s} {w}" | .char => "char" | .unit => "unit" | .sbv w => s!"sbv {w}"
  | .fn h n => s!"fn {h} {n}" | .real => "real" | .fp e s => s!"fp {e} {s}" | .rm => "rm" | .str => "str"
  | .tupd c _ => s!"tupd {c}" | .truth => "truth"

/-- What the equality of `a` and `b`, lowered to `a'`, is compared at, and whether each is lowered there. -/
def eqNote (S : LSig) (Γ : Id → Option (Expr × LK)) (a b : Expr) : Expr → String
  | .Equals a' b' => match eqKindOf S Γ a b with
    | some k => s!" [compared at {lkStr k}, allowed: {S.eqOk k}, operands lowered there: {
        lowersCheck S 1000 Γ a a' k}, {lowersCheck S 1000 Γ b b' k}]"
    | none => " [no kind to compare at]"
  | _ => ""

def funNote (S : LSig) (Γ : Id → Option (Expr × LK)) (a' : Expr) : Expr → String
  | .FunctionInvocation h tps es =>
    let g : String := match S.funAt h tps, a' with
      | some (g, ks, k), .FunctionInvocation _ _ es' =>
        s!"{g} at [{", ".intercalate (ks.map lkStr)}] : {lkStr k}, args " ++
          s!"{((es.zip es').zip ks).map fun ((x, x'), k) => lowersCheck S 1000 Γ x x' k}"
      | _, _ => "none"
    s!" (funs {h} ↦ {g}, inl {(S.inl h).isSome})"
  | .Equals (.ADTSelector a f) b => eqNote S Γ (.ADTSelector a f) b a' ++
    let fk := ", ".intercalate ((S.instsOf Γ a f).map fun i =>
      s!"{i} {(S.fieldKinds i f).map lkStr} {S.fields i f}")
    let ak := match a with
      | .Variable x => match Γ x with
        | some (_, k) => lkStr k
        | none => "unbound"
      | _ => "?"
    s!" [fieldKinds {f} = {fk}, fields {S.fields1 f}, var kind {ak}]"
  | .Equals a b => eqNote S Γ a b a'
  | .Application (.Variable x) es =>
    match Γ x with
    | some (_, k) =>
      let h := match k with
        | .fn h _ | .code h => some h
        | _ => none
      s!" [{x} : {lkStr k}, {es.length} args, apps {h.map fun h => (S.apps h).map fun (ks, k0) => (ks.map lkStr, lkStr k0)}]"
    | none => s!" [{x} unbound]"
  | _ => ""

/-- The check of `linkCheckAt` that the variable `y` of the query, of type `T`, is typed as the
variable of the input it is linked with. -/
def varTyOk (R : InputRead) (r : TermSteps) (L : Link) : Id × Ty → Bool :=
  let Γ := L.ctx R
  let D := dataOf r
  let W := L.wkeys R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  fun (y, T) =>
      match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => match L.td.lookup y with
            | some (c, _) => L.tdOk R D c T' T
            | none => primEq T' T || fieldTyOk L.μ T' T ||
              (isFunArrow T' && (T matches .IntegerType &&
                (L.ψ.lookup x).all (fun g => (L.fnT.lookup g).isNone) || L.typedVar R r x T)) ||
              (match wrapTy L.τ T', T with
                | some w, .ADTType s [] => wrapOk D w.2 s
                | _, _ => false) ||
              smTyOk D L.τ L.τs (L.ds R) L.μ T' T || tupTyOk D L.μ T' T ||
              convEq D L.μ T' T || fnTyOk D L.τ L.τs (L.fk R) L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyOk D R L y T' T
        | none => if L.swPart y then L.swVarOk D W Γt y T else
          if (L.lm.lookup y).isSome then L.lamVar R r y T else (match Γt.lookup y with
          | some .IntegerType => (T matches .IntegerType)
          | some (.SetType .IntegerType) => L.sd.any (·.2.2 == y) && (T matches .SetType .IntegerType)
          | _ => (T matches .BooleanType))

/-- How many variables of the query aren't typed as those that they are linked with. -/
def varsLeft [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Nat :=
  ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).filter (!varTyOk R r L ·)).length

/-- The checks of `linkCheck`, by name, as `linkCheck` makes them. -/
def linkParts [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : List (String × Bool) :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  [("the datatypes of Logos are those of the input", dataLinkCheck R L (linkProgram R r L) M),
   ("the free functions of the query have bodies of their kinds",
    ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => if s.fail then failSigOk r L s else
      if s.app then appSigOk r L s else
      (S.apps s.name).isSome ||
      L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.h == s.name || m.c == s.name) ||
        L.cs.any (·.1 == s.name) || L.fps.any (·.1 == s.name) ||
        (kind D s.ret).isSome && infer D (sigsR r) s.params (splitRefs b).2 == kind D s.ret)),
   ("the variables of the input are primitive, of datatypes, of functions or of tuples",
    R.vars.all (fun p => isPrimTy p.2 || isDataTy p.2 || isFunArrow p.2 ||
      (smKind L.τ (L.ds R) p.2).isSome || isTupTy p.2 || isConvTy p.2 || (L.fk R p.2).isSome)),
   ("each expression of the query is what a constraint is lowered to", Qt.all (fun q' => Inox.Joined.qArms R r L q' || Inox.Joined.letDefOk R r L q')),
   ("the functions of the input are lowered to those of Logos", L.φ.all (fun (f, _) =>
      match S.funs (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S R
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) (L.fn f)
          (L.θs.lookup f) g ks k
      | none => true)),
   ("the constructors of the input are those of Logos", L.κ.all (fun ((c, i), c') =>
      ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) i c c')),
   ("the types of datatypes are matched", dataMapOk R.ctors R.sorts S.ctors (dataOf r) L.μ),
   ("the variables of function values are linked to their dispatchers",
    L.ψ.all (fun (x, g) => appCheckL R r L x g)),
   ("the uninterpreted functions are linked to their codes", unintsCheck R r L),
   ("the wrappers of type parameters are those of Logos", wrapLinkCheck L (linkProgram R r L)),
   ("the variables of the query are typed as those of the input", Γt.all (varTyOk R r L)),
   ("the variables of the input are those of the query", L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γt.any (·.1 == y)
        | none => true
      | _ => true)),
   ("the constructors and fields are linked one to one",
    L.κ.all (fun (p, _) => L.κ.all fun (q, _) =>
      (!(L.κ.lookup p == L.κ.lookup q) || p.1 == q.1) &&
        (p.1 != q.1 || ctorsApart (dataOf r) (L.κ.lookup p) (L.κ.lookup q))) &&
    L.σ.all (fun ((i, f), _) => L.σ.all fun ((j, g), _) =>
      !(i == j && S.fields i f == S.fields i g) || f == g)),
   ("the fields of constructors are of their kinds", L.κ.all (fun ((c, i), _) =>
      match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ _ fs) =>
        (L.instFields R i fs).all (fieldKindOk (S.fieldKinds i) (L.fieldKind R i))
      | _ => true)),
   ("the witnesses of quantifiers are fresh variables of the query",
    decide (W.map Prod.fst).Nodup && W.all (fun (y, _) => L.pre y == none && Γt.any (·.1 == y))),
   ("the functions that merge maps are those of the encoder", L.mg.all (mergeCheck R r L)),
   ("the functions of the constant arrays are free functions to maps", L.cs.all (constCheck R r L)),
   ("the reversed applications are linked", L.ψr.all (fun (x, g) => rappCheck R r L x g)),
   ("the floating-point functions are linked", L.fps.all (fpCheck R r L)),
   ("the variables of lambdas are fresh", L.lm.all (fun p => lamFree R r L p.1)),
   ("the graphs of the types of function values are checked", L.gt.all (gtCheck R r L)),
   ("the functions that apply function values are linked", L.wa.all (waCheck R r L)),
   ("the functions of the input are lowered without the refinements of results of calls",
    L.φ.all (fun (f, _) => match S.rfuns (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S.base R
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) (L.fn f)
          (L.θs.lookup f) g ks k
      | none => true)),
   ("the types of datatypes with function values are matched",
    richMapOk R.ctors R.sorts S.ctors (dataOf r) L.τ L.τs L.μ L.kd &&
      richMapOk R.ctors R.sorts S.ctors (dataOf r) L.τ L.τs L.μ L.kf),
   ("the free functions of the query that applications are read through are safe",
    ((freeSigs r).zip (freeBodies R r L)).all fun (s, b) => !s.safe || safeFree r L s b L.absFn),
   ("the lambdas named by function values are checked", L.lm.all (lamCheck R L)),
   ("the lambdas named by codes are checked", L.lc.all (lcCheck R r L)),
   ("the renamed lambdas are checked", L.lr.all (lrCheck R L)),
   ("the typed function variables are checked", fnTCheck R r L),
   ("the typing functions are those of the types of parameters",
    typFnOk R L (linkProgram R r L) M L.typFns &&
      L.typFns.all fun (_, g, _) => r.equations.any fun e => (sigOf e).name == g),
   ("the typing symbols are free functions of the query", L.tysAll.all (tysCheck R r L)),
   ("the functions of uninterpreted bodies are free functions of the query",
    decide (L.gf.map Prod.snd).Nodup && L.gf.all (gfCheck R r L)),
   ("the functions of the failures of applications are free functions of the query",
    decide (L.nf.map Prod.fst).Nodup && L.nf.all (nfCheck R r L)),
   ("the constants of uninterpreted functions without parameters are free functions of the query",
    decide (L.uk.map (·.2.2)).Nodup && L.uk.all (ukCheck R r L)),
   ("the functions that the graph answers by their calls are free functions of the query", giOk R r L),
   ("the witnesses that the query leaves out are fresh integers",
    decide ((L.wkeys R ++ L.gkeys R).map Prod.fst).Nodup &&
      (L.gkeys R).all fun (y, T) => (T matches .IntegerType) && !Γt.any (·.1 == y)),
   ("the constructors of the tuples lowered to datatypes",
    L.td.all fun (_, c, fs) => Inox.Joined.tdCtorCheck
      ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
      ((dataOf r).map fun d => .Sort d.name [] none none) c fs &&
        (L.refinements R).all (·.1 != c)),
   ("all of linkCheck", linkCheck R r L)]

/-- The parts of `fkE` of an operand of an extensional equality that fail. -/
def operandStr [ByResults] (S : Inox.Lowered.LSig) (R : InputRead) (L : Link) (Γ : Id → Option (Expr × Inox.Lowered.LK))
    (Δ : Id → Option Ty) (a a' : Expr) (k : Inox.Lowered.LK) : String :=
  let T := Inox.Joined.kindTy R L k
  let t := tcE R.ctors R.sorts (Inox.Joined.instL (Inox.Joined.lamGtU R a)) [] (Inox.Joined.opCtx R L Γ Δ a) a
  s!" [of {ppT 5 T}, equal ones {Inox.Joined.extTo R.program (erase T)}, different ones {Inox.Joined.extIn R.program (erase T)}, " ++
    s!"values {(Inox.Joined.xTy R L k).map fun U => (ppT 5 U, Inox.Joined.xOk R L false k (erase U), Inox.Joined.xOk R L true k (erase U), Inox.Joined.opTyped R L Γ Δ a U)}, checks at {t.map (ppT 5)}, variables " ++
    s!"{(Inox.Joined.opCtx R L Γ Δ a).map fun p => (p.1, ppT 4 p.2)}, lowered " ++
    s!"{Inox.Lowered.lowersCheck S 1000 Γ a (Inox.Joined.lamSubW L true a') k}: {ppE 6 (Inox.Joined.lamSubW L true a')}]"

/-- Which condition of `instHeld` a quantifier doesn't meet. -/
def instBlame (R : InputRead) (L : Link) (e e' : Expr) : String :=
  match e with
  | .Forall ps b =>
    let Γ' := Inox.Joined.wctxD (L.sig R) (L.ctx R) (L.wits R) L.ω ps
    let low := fun b' => Inox.Lowered.lowersCheck (L.sig R) 1000 Γ' b (Inox.Joined.lamSub L b') .prim
    s!" instance: known={(Inox.Joined.Link.exs R).any (Inox.Lowered.exprEq 1000 e)} total={R.total} " ++
      s!"params={ps.map fun | .Param x U => match Inox.Joined.witVar (L.wits R) L.ω x U with
          | some (y, k) => s!"{ppE 3 (.Variable y)} {lkStr k}: closed={Inox.Joined.closedIn 100 [] U} dflt={L.dfltOk R U} key={L.instKey R y U}"
          | none => "no witness"} " ++
      s!"body={low e' || match e' with | .Implies _ b' => low b' | _ => false}" ++
      (match b, e' with
      | .Application (.Variable f) _, .Implies _ (.FunctionInvocation g _ _)
      | .Application (.Variable f) _, .FunctionInvocation g _ _ =>
        s!" function={(Γ' f).map fun q => (ppE 3 q.1, lkStr q.2)} call={((L.sig R).apps g).map fun q => (q.1.map lkStr, lkStr q.2)}"
      | _, _ => "")
  | _ => ""

/-- Where `plowP` (or `plowN` when `neg`) fails on a proposition lowered to `p'`. -/
partial def plowBlame (S : Inox.Lowered.LSig) (Γ : Id → Option (Expr × Inox.Lowered.LK))
    (H HF : Expr → Expr → Bool) (Bl Gd : Expr → Bool) (Fk : Bool → Expr → Expr → Inox.Lowered.LK → Bool) (neg : Bool) (p p' : Expr)
    (say : Expr → Expr → Inox.Lowered.LK → String := fun _ _ _ => "")
    (sayI : Expr → Expr → String := fun _ _ => "") : String :=
  let ok := if neg then Inox.Joined.plowN S Inox.Joined.PCtx.plain (fun _ => H) (fun _ => HF) Bl Gd (fun _ => Fk false) (fun _ => Fk true) 1000 Γ p p'
    else Inox.Joined.plowP S Inox.Joined.PCtx.plain (fun _ => H) (fun _ => HF) Bl Gd (fun _ => Fk false) (fun _ => Fk true) 1000 Γ p p'
  if ok then "" else
  match p, p' with
  | .ExtEquals a b, .Equals a' b' =>
    let ka := Inox.Joined.fnKindOf S Γ a a'
    let kb := Inox.Joined.fnKindOf S Γ b b'
    s!"extLow {ppE 4 a} ~> {ppE 4 a'} [{ka.map lkStr}], {ppE 4 b} ~> {ppE 4 b'} [{kb.map lkStr}]" ++
      s!" fk={ka.map (Fk neg a a')}{ka.map (say a a')}/{kb.map (Fk neg b b')}{kb.map (say b b')}" ++
      (match ka with
       | some k => s!" lowA={Inox.Lowered.lowersCheck S 1000 Γ a a' k} lowB={Inox.Lowered.lowersCheck S 1000 Γ b b' k}"
       | none => "")
  | .PropNot (.PropImplies l r), .And [l', r'] =>
    let x := plowBlame S Γ H HF Bl Gd Fk neg l l' say sayI
    if x == "" then plowBlame S Γ H HF Bl Gd Fk neg (.PropNot r) r' say sayI else x
  | .PropNot a, .Not a' => plowBlame S Γ H HF Bl Gd Fk (!neg) a a' say sayI
  | .PropAnd ps, .And ps' =>
    if ps.length != ps'.length then s!"PropAnd of {ps.length} ~> And of {ps'.length}" else
    ((ps.zip ps').map fun (a, a') => plowBlame S Γ H HF Bl Gd Fk neg a a' say sayI).foldl
      (fun acc x => if acc == "" then x else acc) ""
  | .PropOr ps, .Or ps' | .PropOr ps, .Implies (.BooleanLiteral true) (.Or ps') =>
    if ps.length != ps'.length then s!"PropOr of {ps.length} ~> Or of {ps'.length}" else
    ((ps.zip ps').map fun (a, a') => plowBlame S Γ H HF Bl Gd Fk true a a' say sayI).foldl
      (fun acc x => if acc == "" then x else acc) ""
  | .PropImplies a b, .Implies (.BooleanLiteral true) (.Or [a', b']) =>
    let x := plowBlame S Γ H HF Bl Gd Fk true (.PropNot a) a' say sayI
    if x == "" then plowBlame S Γ H HF Bl Gd Fk true b b' say sayI else x
  | .PropImplies a b, .Or [a', b'] =>
    let x := plowBlame S Γ H HF Bl Gd Fk true (.PropNot a) a' say sayI
    if x == "" then plowBlame S Γ H HF Bl Gd Fk true b b' say sayI else s!"(or) " ++ x
  | .PropImplies a b, .Implies a' b' =>
    let x := plowBlame S Γ H HF Bl Gd Fk true a a' say sayI
    if x == "" then plowBlame S Γ H HF Bl Gd Fk neg b b' say sayI else x
  | e, .Assume g' b' => if Gd g' then "[guard] " ++ plowBlame S Γ H HF Bl Gd Fk neg e b' say sayI
    else s!"guard not accepted: {ppE 6 g'}"
  | e, .PropAssume g' b' => match e, b' with
    | _, .BooleanLiteral true => s!"assumption not lowered: {ppE 6 e} ~> {ppE 6 g'}"
    | .PropAssume _ b, _ => "[passume] " ++ plowBlame S Γ H HF Bl Gd Fk neg b b' say sayI
    | _, _ => if Gd (.PropAssume g' (.BooleanLiteral true)) then
        "[passume] " ++ plowBlame S Γ H HF Bl Gd Fk neg e b' say sayI
      else s!"assumption not accepted: {ppE 6 g'}"
  | e, e' => s!"{if neg then "N" else "P"} base {shape e} ~> {shape e'}: {ppE 6 e} ~> {ppE 6 e'} (prop {Inox.PropRead.isPropE e}){sayI e e'}"
    ++ (match e, e' with
      | .Forall ps body, .PropAssume (.Forall ps' b') (.BooleanLiteral true) =>
        let ω := Inox.Joined.fwits e ps'
        let Γ' := Inox.Joined.uwctx (Inox.Joined.shadow Γ (param_ids ps')) S.wraps S.instOf S.symKind ω ps
        let oks := ps.map fun p => (Inox.Joined.uwitVar S.wraps S.instOf S.symKind ω (Inox.Joined.pparam p).1 (Inox.Joined.pparam p).2).isSome
        s!" params {ps.length}/{ps'.length} wit={oks} urefs={S.urefs.length} wk={ps'.map fun p => (Inox.Joined.witKind (Inox.Joined.pparam p).2).isSome} pk={ps.map fun p => (Inox.Joined.pwitKind S.wraps S.instOf (Inox.Joined.pparam p).2).isSome} prim={Inox.Lowered.lowersCheck S 1000 Γ' body b' .prim} tys={ps.map fun p => ppT 3 (Inox.Joined.pparam p).2}/{ps'.map fun p => ppT 3 (Inox.Joined.pparam p).2} body: " ++ (match blame S Γ' 1000 body b' with
          | some (a, a') => s!"{ppE 6 a} ~> {ppE 6 a'}"
          | none => "lowers")
      | _, _ => "")

/-- Where `falseQ` fails. -/
partial def falseBlame [ByResults] (S : Inox.Lowered.LSig) (R : InputRead) (r : TermSteps) (L : Link) (D : List Data)
    (Sq : List Sig) (Γt : List (Id × Ty)) (ω : List (Id × Id)) (Γ : Id → Option (Expr × Inox.Lowered.LK))
    (Δ : Id → Option Ty) (e b' : Expr) : String :=
  if Inox.Joined.falseQ S R L D Sq Γt (Inox.Joined.typGuards R r L) (L.wits R) ω 1000 Γ Δ e b' then "" else
  match e, b' with
  | .Forall ps body, .Implies τ b'' =>
    let Γ' := Inox.Joined.wctx Γ (L.wits R) ω ps
    let τok := Inox.Joined.typGuards R r L
    if Inox.Joined.typedGuardsOk τok Γ' ps τ then
      "I " ++ falseBlame S R r L D Sq Γt ω Γ' (Inox.Joined.declTy R.program (Inox.Joined.declParams ps) Δ) body b''
    else s!"guards {((Inox.Joined.guardConjs τ).filter fun g => !ps.any fun | .Param x T => τok Γ' x T g).map (ppE 6)} of {
      ps.map fun p => (ppT 4 (Inox.Joined.pparam p).2, (Γ' (Inox.Joined.pparam p).1).map fun (y, k) => (ppE 4 y, lkStr k))}"
  | _, .Or (b'' :: ms) =>
    let h := Inox.Joined.falseQ S R L D Sq Γt (Inox.Joined.typGuards R r L) (L.wits R) ω 1000 Γ Δ e b''
    if !h then "O " ++ falseBlame S R r L D Sq Γt ω Γ Δ e b'' else
    let low := fun q => (Inox.Joined.heldAssumes S Γ e).any fun (Γ', p) =>
      Inox.Lowered.lowersCheck S 1000 Γ' p (Inox.Joined.lamSubW L true q) .prim
    s!"the failures {(Inox.Bridge.hasFnEq D Sq Γt b'', Inox.Joined.evalShape false b'')} {
      (ms.flatMap fun | .Or ms => ms | m => [m]).filterMap fun m =>
        if Inox.Joined.noFailQ Sq low S.nf b'' 1000 (Inox.Joined.falseKnown b'') m then none else some (ppE 8 m)}"
  | .Forall ps body, _ => s!"Q[{ps.length}] " ++
    falseBlame S R r L D Sq Γt ω (Inox.Joined.wctx Γ (L.wits R) ω ps)
      (Inox.Joined.declTy R.program (Inox.Joined.declParams ps) Δ) body b'
  | _, .Implies (.BooleanLiteral true) b'' => "T " ++ falseBlame S R r L D Sq Γt ω Γ Δ e b''
  | _, _ => plowBlame S Γ (fun e e' => Inox.Lowered.lowersCheck S 1000 Γ e (Inox.Joined.lamSubW L true e') .prim)
      (Inox.Joined.falseB S L Γ) (fun _ => false) (fun _ => false) (fun neg => Inox.Joined.fkR S R L true neg D Sq Γt Γ Δ) true e b' (operandStr S R L Γ Δ) ++
      s!" [lowB {Inox.Lowered.lowersCheck S 1000 Γ e (Inox.Joined.lamSubW L true b') .prim}: {ppE 6 (Inox.Joined.lamSubW L true b')}]"

/-- `falseBlame` of a negated quantifier. -/
partial def falseBlameTop [ByResults] (S : Inox.Lowered.LSig) (R : InputRead) (r : TermSteps) (L : Link) (D : List Data)
    (Sq : List Sig) (Γt : List (Id × Ty)) (ω : List (Id × Id)) (Γ : Id → Option (Expr × Inox.Lowered.LK))
    (Δ : Id → Option Ty) (q q' : Expr) : String :=
  match q, q' with
  | .PropAssume _ q, .Assume _ q' | q, .Assume _ q' => falseBlameTop S R r L D Sq Γt ω Γ Δ q q'
  | .PropAnd qs, .And qs' => "".intercalate ((qs.zip qs').map fun (q, q') => falseBlameTop S R r L D Sq Γt ω Γ Δ q q')
  | .PropNot (.Forall ps b), .Not x =>
    (if (Link.exs R).any (Inox.Lowered.exprEq 1000 (.Forall ps b)) then "" else
      s!"[not among the negated quantifiers: {(Link.exs R).map (ppE 6)}] ") ++
    falseBlame S R r L D Sq Γt ω Γ Δ (.Forall ps b) x
  | _, _ => ""


/-- The quantifiers of `q` and the assumptions of quantifiers of `q'` at the same positions. -/
def forallPairs : Nat → Expr → Expr → List (Expr × Expr)
  | 0, _, _ => []
  | _ + 1, e@(.Forall _ _), e'@(.PropAssume (.Forall _ _) _) => [(e, e')]
  | n + 1, .PropAnd es, .And es' | n + 1, .And es, .And es' =>
    (es.zip es').flatMap fun (a, a') => forallPairs n a a'
  | n + 1, q, .Assume _ b' | n + 1, q, .PropAssume _ b' => forallPairs n q b'
  | _, _, _ => []

/-- Where the input of `certificate` isn't lowered to its query `r`: the first check of
`linkCheck` that fails, and for the expressions of the query that no constraint is lowered to,
where the lowering of the constraint at their position stops. -/
def census [ByResults] (certificate : Logos.Sexp) (checked : Checked) (R : InputRead) (r : TermSteps)
    (own : List (Id × Id) := []) (lets : List (Id × Expr) := []) : List String :=
  let L := { Link.choose certificate checked R r own with lets := lets }
  -- with constants of the query for the variables that only lambdas mention, where there are some
  let consts := Inox.Certify.ownConsts R r L (((readLowering certificate checked).map (·.vars)).getD [])
  let r := if consts.isEmpty then r else Inox.Certify.withOwn r consts
  let L := if consts.isEmpty then L else
    { Link.choose certificate checked R r (own ++ Inox.Certify.ownNames consts) with lets := lets }
  -- where functions are predicates of the query, what fails with them paired for their truth
  let T := L.withTruthPreds R r
  let withoutPreds := if !T.tp.isEmpty && T.predsOk R r then
    ((linkParts R r L).filter (!·.2)).map (s!"fails without the predicates for the truth: {·.1}") else []
  let L := if !T.tp.isEmpty && T.predsOk R r then T else L
  let ps := chooseParts R r L
  let R := R.addParts ps
  let L := L.addParts ps
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let W := L.wkeys R
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  let failed := (linkParts R r L).filter (!·.2) |>.map (·.1)
  let Qc := ofConstraints R.final.length Qt
  let stops := (R.final.zip Qc).filterMap fun (q, q') =>
    if litOk L W Γt Qt q' || holdsCheck S (Inox.Joined.boolExpr R.funs) (Inox.Joined.nsQ R) R.sorted (Inox.Joined.qdOf R r L) (Inox.Joined.typGuards R r L) M Γ R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L q') ||
      Inox.PropRead.isPropE q && Inox.Joined.plowTo R r L q q' then none
    else if Inox.PropRead.isPropE q then
      some s!"proposition stops: {plowBlame S Γ (fun e e' => holdsCheck S (Inox.Joined.boolExpr R.funs) (Inox.Joined.nsQ R) R.sorted (Inox.Joined.qdOf R r L) (Inox.Joined.typGuards R r L) M Γ R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') || Inox.Joined.lowerQuant R r L (Inox.Joined.lowM R r L) e e' || Inox.Joined.truthVarOf R r L e e' || Inox.Joined.quantP R r L e e' || Inox.Joined.instHeld R r L e e') (fun e e' => Inox.Lowered.lowersCheck S 1000 Γ e (lamSub L e') .prim || (Link.exs R).any (Inox.Lowered.exprEq 1000 e) && Inox.Joined.falseQ S R L (dataOf r) (sigsR r) Γt (Inox.Joined.typGuards R r L) (L.wits R) (L.ω ++ L.ωg) 1000 Γ R.declTys e e' && (L.gkeys R).all fun (y, _) => !occurs_free y e') (Inox.Joined.boolExpr R.funs) (Inox.Joined.guardOkN R r L 4) (fun neg e e' k => R.extEq && Inox.Joined.fkR S R L false neg (dataOf r) (sigsR r) Γt Γ R.declTys e e' k) false q q' (operandStr S R L Γ R.declTys) (instBlame R L)} {falseBlameTop S R r L (dataOf r) (sigsR r) Γt (L.ω ++ L.ωg) Γ R.declTys q q'}{
        -- the same where local definitions whose values may have none are lowered
        let L := { L with looseLets := true }
        if R.total then "" else s!"\n    with loose lets: {
          falseBlameTop (L.sig R) R r L (dataOf r) (sigsR r) Γt (L.ω ++ L.ωg) (L.ctx R) R.declTys q q'}"}"
    else (blame S Γ 1000 q (lamSub L q')).map fun (a, a') =>
      let ctx := match a with
        | .Variable x => match Γ x with
          | some (y, k) => s!" [Γ {x} = {ppE 4 y} : {lkStr k}]"
          | none => s!" [Γ {x} = none]"
        | .Application (.Variable x) _ => (match Γ x with
          | some (y, k) => s!" [Γ {x} = {ppE 4 y} : {lkStr k}]"
          | none => s!" [Γ {x} = none]") ++ (match a' with
          | .FunctionInvocation g _ _ => s!" [apps {g}: {(S.apps g).isSome}]"
          | _ => "")
        | .ElementOfSet x t => match a' with
          | .ElementOfSet x' t' => match Inox.Lowered.lower S L.lamCode 100 Γ t with
            | some (_, .mset A e) => s!" [elem {lkStr e} a {Inox.Lowered.lowersCheck S 1000 Γ x x' e} set {Inox.Lowered.lowersCheck S 1000 Γ t t' (.mset A e)}]"
            | _ => s!" [elem none: {shape t}]"
          | _ => ""
        | .Lambda ps b => match a' with
          | .FunctionInvocation c _ _ => match S.lams c with
            | some (ps', b', _) =>
              s!" [lams {c}: params {paramsEq 1000 ps ps'} body {exprEq 1000 b b'} free {freeOk (.Lambda ps b) (S.lamArgs c)}]"
            | none => s!" [lams {c} none]"
          | _ => ""
        | _ => ""
      s!"stops at {shape a} lowered to {shape a'}: {ppE 6 a} ~> {ppE 6 a'}{ctx}\n    in {ppE 12 q}\n    ~> {ppE 12 q'}"
  -- the quantifiers that may fail whose parameters have no default values at their witnesses
  let noDefault := (Link.exs R).filterMap fun
    | .Forall ps b => if (R.total || (Inox.Joined.nsQ R).ok ps b) && L.instPs R ps then none else
      some s!"no default witnesses: {ps.map fun p => let (x, U) := Inox.Joined.pparam p
        (ppT 4 U, (Inox.Joined.witVar (L.wits R) L.ω x U).map fun (q : Id × Inox.Lowered.LK) =>
          (Inox.Joined.closedIn 100 [] U, L.dfltOk R U, L.instKey R q.1 U))} total {R.total} {(Inox.Joined.nsQ R).ok ps b}: {ppE 6 b}"
    | _ => none
  let unmatched := if Qt.length == R.final.length then [] else
    [s!"{R.final.length} constraints for {Qt.length} expressions of the query"] ++
    ((Qt.filter fun q' => !(Inox.Joined.truthDefOk R r L q' || Inox.Joined.letDefOk R r L q' ||
      Inox.Bridge.tautOk (dataOf r) (sigsR r) Γt q' || litOk L W Γt Qt q' ||
      (R.final.any fun q => holdsCheck S (Inox.Joined.boolExpr R.funs) (Inox.Joined.nsQ R) R.sorted (Inox.Joined.qdOf R r L) (Inox.Joined.typGuards R r L) M Γ R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L q')) ||
      R.queryProps.any fun q => Inox.PropRead.isPropE q && Inox.Joined.plowTo R r L q q')).map
      fun q' => s!"unmatched expression of the query: {ppE 8 q'}")
  -- what isn't read of the simplifications of the constraints: the constraint, or a step
  let us := R.unintTys.map (·.1)
  let unread := if certificate matches .expr _ then
      -- the uninterpreted sorts of the input are the type parameters of the types of its variables
      let rec params (n : Nat) (T : Ty) : List String := match n, T with
        | _, .TypeParameter a => [a]
        | n + 1, .FunctionType As B => (B :: As).flatMap (params n)
        | n + 1, .TupleType As | n + 1, .ADTType _ As => As.flatMap (params n)
        | n + 1, .SetType A | n + 1, .BagType A => params n A
        | n + 1, .MapType A B => params n A ++ params n B
        | _, _ => []
      let cIn : Inox.Input.Ctx := ⟨{ rows := (R.vars.flatMap fun (_, T) => params 100 T).map (·, "usort", []) },
        [], none, fun _ => none⟩
      let c := simpCtx certificate us cIn
      (Inox.Input.sectionOf certificate "simplifications").flatMap fun
        | .expr [.atom "expression", _, original, .expr (.atom "names" :: _), .expr (.atom "steps" :: ss)] =>
          let ss' := (widenSteps original ss).map fun st => unintApps us 1000 (shiftStep us original st)
          let (k, body) := untyped 100 (unintApps us 1000 original)
          (match Inox.Input.readExpr c 1000 body with
            | .ok _ => []
            | .error e => [s!"simplification of a constraint not read: {e}"]) ++
          (ss'.filter fun st => (readSteps c k [st]).isNone).map fun
            | .expr [rule, pos, sub] => s!"step {rule} at {pos} not read: {match Inox.Input.readExpr c 1000 sub with
              | .ok _ => "its position"
              | .error e => e}"
            | st => s!"step not read: {st}"
        | _ => []
    else []
  -- the deepest part of an expression that doesn't type, with the types `GT` of the instances of functions
  let rec untyped (GT : List (Callee × List Ty × List Ty × Ty)) : Nat → List (Id × Ty) → Expr → Option Expr
    | 0, _, _ => none
    | n + 1, Γ, e =>
      if (Inox.Joined.tcE R.ctors R.sorts GT [] Γ e).isSome then none else
      some ((match e with
        | .Let x v b => (untyped GT n Γ v).orElse fun _ => (Inox.Joined.tcE R.ctors R.sorts GT [] Γ v).bind fun T => untyped GT n ((x, T) :: Γ) b
        | .Lambda ps b => untyped GT n (ps.map (fun p => match p with | Inox.Semantics.Param.Param x T => (x, T)) ++ Γ) b
        | .FunctionInvocation _ _ es | .ADT _ _ es => es.findSome? (untyped GT n Γ)
        | .ADTSelector a _ => untyped GT n Γ a
        | e => (kids e).bind fun (_, es) => es.findSome? (untyped GT n Γ)).getD e)
  -- what the check of the step `s` of `e` asks that fails
  let probe (e : Expr) (s : Inox.Simplified.Step) : String :=
    let GT := R.stepGt (.Tuple [e, s.result])
    let ty := Inox.Joined.tcE R.ctors R.sorts GT []
    let holdsAt (f : List (Id × Ty) → Expr → Bool) : Bool := (Inox.Joined.stepIn R.ctors R.sorts GT []
      (fun Γ _ t => if f Γ t then some s.result else none) R.ctx [] s.pos e).isSome
    if (ty R.ctx e).isNone then
      s!" [the expression doesn't type at {((untyped GT 1000 R.ctx e).map (ppE 8)).getD ""}]"
    else if !holdsAt (fun _ _ => true) then " [the position isn't reached]"
    else if !holdsAt (fun Γ t => match ty Γ t, ty Γ s.result with
        | some T, some U => Inox.tyBeq T U
        | _, _ => false) then " [the result isn't of the type of the expression in its place]"
    else ""
  -- the first step of the simplification of each constraint that doesn't hold, after those before it
  let stepStops := R.query.filterMap fun q =>
    (R.simps.find? fun p => exprEq 1000 p.1 q).bind fun (_, ss) =>
      let rec go (n : Nat) (e : Expr) : List Inox.Simplified.Step → Option String
        | [] => none
        | s :: ss =>
          match Inox.Joined.stepXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.facts e s with
          | some e' => go (n + 1) e' ss
          | none => some s!"step {n} of {n + ss.length + 1}, {s.rule} at {s.pos}, doesn't hold: {ppE 8 s.result}{probe e s}\n    in {ppE 14 e}"
      go 0 q ss
  let preds := L.predPairs R
  -- the steps of the simplifications of the bodies of functions that don't hold, which are left out
  let bodyStops := R.funs.flatMap fun
   | .FunDef f tp ps _ _ b =>
    -- the types and the kinds of the parameters at the first instance that the link lowers
    let (Θ, ks) := (L.φ.findSome? fun (h, _) =>
      if L.fn h == f then (S.funs f (L.θs.lookup h)).map fun (_, ks, _) =>
        ((S.scope (L.θs.lookup h) tp).tenv, ks) else none).getD ([], [])
    let Fs := Inox.Joined.bodyFacts R.funs S.tab Θ ps ks
    let rec goB (n k : Nat) (e : Expr) : List Inox.Simplified.Step → List String
      | [] => []
      | s :: ss =>
        -- where the query has the function as a predicate, the steps that keep the truth of the body too
        match (Inox.Joined.bodyStepG R.funs R.ctors R.sorts R.total (!R.total) Fs s e).or
            (if preds.any (·.1 == f) then
              Inox.Joined.truthStepAt R.funs R.ctors R.sorts R.total Fs s e else none) with
        | some e' => goB (n + 1) k e' ss
        | none => s!"the body of {f}: step {n} of {k}, {s.rule} at {s.pos}, is left out: {ppE 8 s.result}{
            if n == 0 then s!"\n    in {ppE 14 e}" else ""}" :: goB (n + 1) k e ss
    match Inox.Joined.findSteps R.simps b with
    | some ss => goB 0 ss.length b ss
    | none => []
  -- the functions of the input whose bodies aren't lowered to those of Logos, with where
  let P := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)
  let funStops := L.φ.filterMap fun (h, _) =>
    let f := L.fn h
    let o := L.θs.lookup h
    match S.funs f o with
    | some (g, ks, k) =>
      if funCheck S R P f o g ks k then none
      else if preds.any (fun p => p.1 == f && p.2.1 == g &&
        Inox.Joined.predPairOk (L.pqLow0 R) (L.predSb R) R.funs P p) then none
      else match lookup_fun R.funs f, lookup_fun P g with
        | .Ok (.FunDef _ tp ps _ _ b), .Ok (.FunDef _ _ ps' _ _ b') =>
          let b0 := b
          let b := Inox.Joined.bodySimp R.funs R.ctors R.sorts R.total S.isPartial S.tab (S.scope o tp).tenv
            R.simps ps ks b
          let b := if S.isPartial then Inox.Joined.flatBody (S.scope o tp) R ps ks b else b
          some (match blame (S.scope o tp) (paramsCtx ps ps' ks) 1000 b b' with
            | some (a, a') => s!"the body of {f}, of {ks.map lkStr} to {lkStr k}, stops at {shape a} lowered to {shape a'}: {ppE 6 a} ~> {ppE 6 a'} {funNote (S.scope o tp) (paramsCtx ps ps' ks) a' a}"
            | none => s!"the body of {f} is lowered, but not at its kind or its parameters") |>.map fun e =>
            if preds.any (·.1 == f) then
              let K := L.pqLow0 R
              let low (c : Bool) (b : Expr) := K.blow 1001 (false, paramsCtx ps ps' ks) c b b'
              s!"{e}\n    as a predicate: {ppE 14 (L.predSb R ps ks b0)}\n    ~> {ppE 14 b'}\n    {
                ""}where it holds: {low true b0}, after its steps: {low true (L.predSb R ps ks b0)}; where it fails: {
                low false b0}, after its steps: {low false (L.predSb R ps ks b0)}{
                "".intercalate ([true, false].map fun c => match blameP K 100 (false, paramsCtx ps ps' ks) c b0 b' with
                  | some (c, a, a') => s!"\n    stops where it {if c then "holds" else "fails"} at {ppE 8 a} ~> {ppE 8 a'}"
                  | none => "")}" else e
        | _, _ => some s!"{f} or {g} has no body"
    | none => none
  -- the types of the quantifiers in the bodies of functions that the link doesn't pair, and why
  let quantNotes := (L.bodyQuants R).filterMap fun T =>
    if Inox.Lowered.keptTy T || (L.qe.any fun p => Inox.Lowered.tyEq 100 p.1 T) then none else
    let ky := Inox.Joined.foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R)
    let no := [("its values are not all of fields without refinements",
        (Inox.Joined.kA L.τ (L.freeKf R) L.nmE (L.cgFn R) T).isSome),
      ("its values have no kind", (L.fnK R T).isSome), ("its values are not known to be typed", (L.qk R T).isSome),
      ("some integers are the code of no function", !Inox.Joined.isFnTy T || L.ontoFn R T),
      ("Inox doesn't type its values", L.typesTcv R T), ("Logos doesn't type its values", L.sortTyped R r T),
      ("the query has other values", Inox.Joined.ontoTy L.τs (L.ontoKf R r) (L.ontoFn R) ky T),
      ("no typing symbol of the query is one of its values", L.tys.any fun t => Inox.Joined.tyAlpha t.2.2 T)]
    some s!"a quantifier in a body over {ppT 6 T} is not lowered: {(no.filter (!·.2)).map (·.1)}"
  let others := [("the refinements of the fields of Logos are those of the input",
      Inox.Joined.typedCheck R r L), ("the types of function variables are read", R.funTysOk),
    (s!"the types of the variables are those of their refined types: " ++
      s!"{(R.vars.filter fun (x, T) => match R.funTys.lookup x with
        | some T' => !tyEq 100 (varTy T') T
        | none => false).map fun (x, T) => s!"{x} : {ppT 4 T} for {(R.funTys.lookup x).map (ppT 4)}"}",
      R.vars.all fun (x, T) => match R.funTys.lookup x with
        | some T' => tyEq 100 (varTy T') T
        | none => true),
    (s!"the function types are read (isArrow): {(R.vars.filter fun (x, T) =>
        isFnTy (R.tyOf x T) && !isArrow (R.tyOf x T)).map fun (x, T) =>
          s!"{x} : {ppT 4 (R.tyOf x T)}"}",
      R.vars.all fun (x, T) => !isFnTy (R.tyOf x T) || isArrow (R.tyOf x T)),
    (s!"the other types are closed: {(R.vars.filter fun (x, T) =>
        !isFnTy (R.tyOf x T) && !Inox.Joined.varClosed T).map fun (x, T) =>
          s!"{x} : {ppT 4 T}"}",
      R.vars.all fun (x, T) => isFnTy (R.tyOf x T) || Inox.Joined.varClosed T),
    (s!"the lambdas of the query are those of the input " ++
      s!"({((freeSigs r).filter (·.fail)).length} failure functions, " ++
      s!"{((freeSigs r).filter (·.ord)).length} orders, {r.fns.fails.length} failure hints)",
      Inox.Joined.fnTCheck R r L)].filter (!·.2) |>.map (·.1)
  let varStops := (Γt.filter (!varTyOk R r L ·)).map fun (y, T) => match L.pre y with
    | some x => s!"the variable {y} : {ppT 4 T} of the query is not typed as {x} : " ++
      s!"{(R.vars.lookup x).map (ppT 4)}"
    | none => s!"the variable {y} : {ppT 4 T} of the query is linked with no variable of the input" ++
      -- the parameters of quantifiers that it witnesses, of types whose values aren't lowered
      (match L.ω.filter (·.2 == y) with
        | [] => ""
        | ws => s!", but is the witness of {ws.map (·.1)}: of the quantifiers " ++
          s!"{(Link.exs R).filterMap fun
            | .Forall ps _ => some (ps.map fun p => let (x, T) := Inox.Joined.pparam p
                (x, ppT 4 T, (Inox.Joined.witKindT T).isSome, ((L.wits R).ek T).isSome))
            | _ => none}")
  let fdiag := (R.final.zip Qc).flatMap fun (q, q') => (forallPairs 50 q (lamSub L q')).map fun (e, e') =>
    match e, e' with
    | .Forall ps body, .PropAssume (.Forall ps' b') (.BooleanLiteral true) =>
      let ω' := Inox.Joined.fwits e ps' ++ L.ω
      let tps := ps'.map Inox.Joined.pparam
      let Γ' := Inox.Joined.shadow Γ (param_ids ps')
      s!"forall: pick={ps.map (Inox.Joined.pickOk M S.wraps S.instOf S.symKind ω' tps)} " ++
        s!"true={Inox.Joined.trueCheck S (!S.total) (fun _ _ _ => false) M ω' tps (Inox.Joined.nsQ R) 1000 Γ' e b'} " ++
        s!"body={Inox.Lowered.lowersCheck S 1000 (Inox.Joined.uwctx Γ' S.wraps S.instOf S.symKind ω' ps) body b' .prim} M={M.length}"
    | _, _ => ""
  -- the typing symbols of maps over keys of a kind of tables, which guard quantifiers
  let tabDiag := ((R.final.flatMap (quantTys 20)).filter fun T => (tabElemK L.τ (L.witDs R) T).isSome).map fun T =>
    let ky := foA (L.sig R).eqSorts L.τ (L.witDs R).dom (L.witDs R).nm fun _ => none
    s!"table guard {ppT 4 T}: tabTyOk={tabTyOk (dataOf r) L.τ L.τs L.μ T} tabSort={L.tabSort R r T} " ++
      s!"sym={(L.symTy R T).isSome} right={L.tabRight R r ky T} " ++
      s!"tags={((tabElemK L.τ (L.witDs R) T).map fun k => tagsB (L.sig R) (keysCDatas (dataOf r)) k (lowTy L.τs L.μ T))} " ++
      s!"guardElem={(L.guardElem R r T).isSome} syms={(L.tys.filter fun t => tyEq 100 t.2.2 T).map fun t =>
        (t.1, t.2.1.noFn, symSortOk R r L t, (L.guardSyms R r).contains t.1)}"
  -- the parts of `lcCheck` and `lamCheck` that fail, for each lambda of the link
  let lamDiag := (L.lc ++ L.lm).filterMap fun (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    let Γl := if (L.lc.lookup c).isSome then L.laCtx R c as else as.map fun p => (p.1, .IntegerType)
    let checks : List (String × Bool) := [
      ("lc", (L.lc.lookup c).isSome && Inox.Joined.lcCheck R r L (c, ps, b, h)),
      ("lm", (L.lm.lookup c).isSome && Inox.Joined.lamCheck R L (c, ps, b, h)),
      ("closed in the captured variables",
        Inox.Joined.lamClosedIn (as.map Prod.fst) ps b),
      ("no lets", (L.ld.lookup c).isNone),
      ("varsOf c is Int", (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c matches some .IntegerType),
      ("fnT h", (L.fnT.lookup h).isNone),
      ("appTy h", (L.appTy R h).isSome),
      ("pre", (L.pre c).isNone), ("wkeys", ((L.wkeys R).lookup c).isNone),
      ("appTy c", (L.appTy R c).isNone), ("υ", L.υ.all (·.2 != c)),
      ("mg", L.mg.all (fun m => m.h != c && m.c != c)), ("cs", L.cs.all (·.1 != c)),
      ("φ", L.φ.all (·.2 != c)), ("equations", r.equations.all (fun e => (sigOf e).name != c)),
      ("freeSigs", (freeSigs r).all (·.name != c)), ("lm c", (L.lm.lookup c).isNone),
      ("fps", L.fps.all (·.1 != c)), ("laCheck", as.all (laCheck R r L c)),
      ("nodup", decide (as.map Prod.fst).Nodup)] ++
      (match L.appTy R h with
        | some (.FunctionType Ts U) =>
          [("param types", Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts)),
           ("lamWfB", Inox.Joined.lamWfB R Γl (.Lambda ps b) (.FunctionType Ts U))]
        | _ => [])
    some s!"lambda {c} -> {h}: fails {(checks.filter (!·.2)).map (·.1)}; instances {(Inox.Joined.lamGtU R b).length}; it captures {as.map fun (x, y) => s!"{x} as {y}{if laCheck R r L c (x, y) then "" else s!" (refused: of the type {ppT 4 (L.ltTy c x)} there, {(R.vars.lookup x).map (ppT 4)} in the input and {((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y).map (ppT 4)} in the query, where it names {L.pre y})"}"} and is {ppE 8 (.Lambda ps b)}"
  -- the parts of `lfCheck` that fail, for each lambda of the link that a function body creates
  let liftDiag := L.lf.map fun (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    let ds := (L.ld.lookup c).getD []
    let checks : List (String × Bool) := [
      ("lfCheck", Inox.Joined.lfCheck R r L (c, ps, b, h)),
      ("captured types", as.all fun p => (L.laTy R c p.1).isSome),
      ("lets move into the lambda", Inox.Joined.letsIn ps ds)] ++
      (match L.appTy R h with
        | some T => [
            ("lamWfB", Inox.Joined.lamWfB R (L.laCtx R c as) (Inox.Lowered.letsE ds (.Lambda ps b)) T),
            ("lamWfB inside",
              Inox.Joined.lamWfB R (L.laCtx R c as) (.Lambda ps (Inox.Lowered.letsE ds b)) T)]
        | none => [("appTy h", false)])
    s!"lifted lambda {c} -> {h} of {as}, {ds.length} lets: fails {(checks.filter (!·.2)).map (·.1)}"
  let guards := if funStops.isEmpty then [] else L.qe.filterMap fun (T, _, _, g) => g.map fun g =>
    s!"the quantifiers in bodies over {ppT 6 T} are guarded by {g}, of the typing symbols {
      (L.tys.filter fun t => Inox.Joined.tyAlpha t.2.2 T).map (·.1)}"
  withoutPreds ++ failed.map (s!"fails: {·}") ++ others.map (s!"fails: {·}") ++ stops ++ noDefault ++ varStops ++ funStops ++
    unread ++ stepStops ++ bodyStops ++ guards ++ quantNotes ++ unmatched ++ fdiag ++ tabDiag ++ lamDiag ++ liftDiag

end Census
