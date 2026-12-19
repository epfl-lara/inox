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
          | .Forall _ b, .Forall _ b' | .Let _ _ b, b' => blame S Γ n b b'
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
    | .ElementOfSet a t => s!"(in {ppE n a} {ppE n t})"
    | .SetAdd t a => s!"(setadd {ppE n t} {ppE n a})"
    | .FiniteSet es T => s!"(set:{ppT 3 T}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .SetUnion a b => s!"(union {ppE n a} {ppE n b})"
    | .SubsetOf a b => s!"(subset {ppE n a} {ppE n b})"
    | e => match kids e with
      | some (_, es) => s!"({headName e}{String.join (es.map fun a => " " ++ ppE n a)})"
      | none => headName e

def ekStr : Inox.Lowered.EK → String
  | .prim _ => "prim" | .wrap c => s!"wrap {c}" | .data s => s!"data {s}"
  | .set e => s!"set ({ekStr e})"

def lkStr : Inox.Lowered.LK → String
  | .int => "int" | .prim => "prim" | .any => "any" | .bool => "bool"
  | .tuple _ => "tuple" | .data s => s!"data {s}" | .code g => s!"code {g}"
  | .wrap c => s!"wrap {c}" | .set _ => "set" | .map _ _ => "map" | .mset _ => "mset" | .mmap _ _ => "mmap"
  | .bv s w => s!"bv {s} {w}" | .char => "char" | .unit => "unit" | .sbv w => s!"sbv {w}"
  | .fn h n => s!"fn {h} {n}" | .real => "real" | .fp e s => s!"fp {e} {s}" | .rm => "rm" | .str => "str"

def funNote (S : LSig) (Γ : Id → Option (Expr × LK)) (a' : Expr) : Expr → String
  | .FunctionInvocation h tps es =>
    let g : String := match S.funs h, a' with
      | some (g, ks, k), .FunctionInvocation _ _ es' =>
        s!"{g} at [{", ".intercalate (ks.map lkStr)}] : {lkStr k}, finst {finstOk S h tps}, args " ++
          s!"{((es.zip es').zip ks).map fun ((x, x'), k) => lowersCheck S 1000 Γ x x' k}"
      | _, _ => "none"
    s!" (funs {h} ↦ {g}, inl {(S.inl h).isSome})"
  | .Equals (.ADTSelector a f) _ =>
    let fk := match S.fieldKinds f with
      | some (s, k) => s!"{s} {lkStr k}"
      | none => "none"
    let ak := match a with
      | .Variable x => match Γ x with
        | some (_, k) => lkStr k
        | none => "unbound"
      | _ => "?"
    s!" [fieldKinds {f} = {fk}, fields {S.fields f}, var kind {ak}]"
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
          | some T' => primEq T' T || fieldTyOk L.μ T' T ||
            (isFunTy T' && (T matches .IntegerType &&
              (L.ψ.lookup x).all (fun g => (L.fnT.lookup g).isNone) || L.typedVar R r x T)) ||
            (match wrapTy L.τ T', T with
              | some c, .ADTType s [] => wrapOk D c s
              | _, _ => false) ||
            smTyOk D L.τ L.τs (L.elemData R) L.μ T' T || tupTyOk D L.μ T' T ||
            convEq D L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T ||
            witFnTyOk (L.wg R) T' T
        | none => if (L.lm.lookup y).isSome then L.lamVar R r y T else (match Γt.lookup y with
          | some .IntegerType => (T matches .IntegerType)
          | _ => (T matches .BooleanType))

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
    ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => if s.fail then failSigOk r L s else
      if s.app then appSigOk r L s else
      (S.apps s.name).isSome ||
      L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.h == s.name || m.c == s.name) ||
        L.cs.any (·.1 == s.name) || L.fps.any (·.1 == s.name) ||
        (kind D s.ret).isSome && infer D (sigsR r) s.params b == kind D s.ret)),
   ("the variables of the input are primitive, of datatypes, of functions or of tuples",
    R.vars.all (fun p => isPrimTy p.2 || isDataTy p.2 || isFunTy p.2 ||
      (smKind L.τ (L.elemData R) p.2).isSome || isTupTy p.2)),
   ("each expression of the query is what a constraint is lowered to",
    Qt.all (fun q' => litOk L W Γt Qt q' || R.extEq && Inox.Joined.witDefOk R L W Γt Qt q' ||
      (R.final.any fun q => holdsCheck S R.sorted (Inox.Joined.qdOf R r L) M Γ (typings R ++ R.final) (L.cg R) L.ω (Link.exs R) 1000 q (lamSub L q')) ||
      R.query.any fun q => Inox.PropRead.isPropE q && Inox.Joined.plowP S Γ (fun e e' => holdsCheck S R.sorted (Inox.Joined.qdOf R r L) M Γ (typings R ++ R.final) (L.cg R) L.ω (Link.exs R) 1000 e (lamSub L e')) (fun e e' => R.extEq && (Link.exs R).any (Inox.Lowered.exprEq 1000 e) && Inox.Joined.falseQ S R L (dataOf r) (sigsR r) Γt (L.wg R) (L.ω ++ L.ωg) 1000 Γ [] e e' && (L.gkeys R).all fun (y, _) => !occurs_free y e') (Inox.Joined.boolExpr R.funs) (Inox.Joined.fkX R L (dataOf r) (sigsR r) Γt) (Inox.Joined.fkX R L (dataOf r) (sigsR r) Γt) 1000 q q')),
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
   ("the reversed applications are linked", L.ψr.all (fun (x, g) => rappCheck R r L x g)),
   ("the floating-point functions are linked", L.fps.all (fpCheck R r L)),
   ("the functions of Booleans are invariant", invsBool R.funs R.sorts),
   ("the variables of lambdas are fresh", L.lm.all (fun p => lamFree R r L p.1)),
   ("the graphs of the types of function values are checked", L.gt.all (gtCheck R r L)),
   ("the lambdas named by function values are checked", L.lm.all (lamCheck R L)),
   ("the lambdas named by codes are checked", L.lc.all (lcCheck R r L)),
   ("the typed function variables are checked", fnTCheck R r L),
   ("the held refinements", heldOk R.funs R.sorts),
   ("the witnesses that the query leaves out are fresh integers",
    decide ((L.wkeys R ++ L.gkeys R).map Prod.fst).Nodup &&
      (L.gkeys R).all fun (y, T) => (T matches .IntegerType) && !Γt.any (·.1 == y)),
   ("all of linkCheck", linkCheck R r L)]

/-- Where `plowP` (or `plowN` when `neg`) fails on a proposition lowered to `p'`. -/
partial def plowBlame (S : Inox.Lowered.LSig) (Γ : Id → Option (Expr × Inox.Lowered.LK))
    (H HF : Expr → Expr → Bool) (Bl : Expr → Bool) (Fk : Expr → Expr → Inox.Lowered.LK → Bool) (neg : Bool) (p p' : Expr) :
    String :=
  let ok := if neg then Inox.Joined.plowN S Γ H HF Bl Fk Fk 1000 p p' else Inox.Joined.plowP S Γ H HF Bl Fk Fk 1000 p p'
  if ok then "" else
  match p, p' with
  | .ExtEquals a b, .Equals a' b' =>
    let ka := Inox.Joined.fnKindOf S Γ a a'
    let kb := Inox.Joined.fnKindOf S Γ b b'
    s!"extLow {ppE 4 a} ~> {ppE 4 a'} [{ka.map lkStr}], {ppE 4 b} ~> {ppE 4 b'} [{kb.map lkStr}]" ++
      s!" fk={ka.map (Fk a a')}/{kb.map (Fk b b')}" ++
      (match ka with
       | some k => s!" lowA={Inox.Lowered.lowersCheck S 1000 Γ a a' k} lowB={Inox.Lowered.lowersCheck S 1000 Γ b b' k}"
       | none => "")
  | .PropNot (.PropImplies l r), .And [l', r'] =>
    let x := plowBlame S Γ H HF Bl Fk neg l l'
    if x == "" then plowBlame S Γ H HF Bl Fk neg (.PropNot r) r' else x
  | .PropNot a, .Not a' => plowBlame S Γ H HF Bl Fk (!neg) a a'
  | .PropAnd ps, .And ps' =>
    if ps.length != ps'.length then s!"PropAnd of {ps.length} ~> And of {ps'.length}" else
    ((ps.zip ps').map fun (a, a') => plowBlame S Γ H HF Bl Fk neg a a').foldl
      (fun acc x => if acc == "" then x else acc) ""
  | .PropOr ps, .Or ps' | .PropOr ps, .Implies (.BooleanLiteral true) (.Or ps') =>
    if ps.length != ps'.length then s!"PropOr of {ps.length} ~> Or of {ps'.length}" else
    ((ps.zip ps').map fun (a, a') => plowBlame S Γ H HF Bl Fk true a a').foldl
      (fun acc x => if acc == "" then x else acc) ""
  | .PropImplies a b, .Implies (.BooleanLiteral true) (.Or [a', b']) =>
    let x := plowBlame S Γ H HF Bl Fk true (.PropNot a) a'
    if x == "" then plowBlame S Γ H HF Bl Fk true b b' else x
  | .PropImplies a b, .Or [a', b'] =>
    let x := plowBlame S Γ H HF Bl Fk true (.PropNot a) a'
    if x == "" then plowBlame S Γ H HF Bl Fk true b b' else s!"(or) " ++ x
  | .PropImplies a b, .Implies a' b' =>
    let x := plowBlame S Γ H HF Bl Fk true a a'
    if x == "" then plowBlame S Γ H HF Bl Fk neg b b' else x
  | e, e' => s!"{if neg then "N" else "P"} base {shape e} ~> {shape e'}: {ppE 6 e} ~> {ppE 6 e'} (prop {Inox.PropRead.isPropE e})"
    ++ (match e, e' with
      | .Forall ps body, .PropAssume (.Forall ps' b') (.BooleanLiteral true) =>
        let ω := Inox.Joined.fwits e ps'
        let Γ' := Inox.Joined.uwctx (Inox.Joined.shadow Γ (param_ids ps')) S.wraps ω ps
        let oks := ps.map fun p => (Inox.Joined.uwitVar S.wraps ω (Inox.Joined.pparam p).1 (Inox.Joined.pparam p).2).isSome
        s!" params {ps.length}/{ps'.length} wit={oks} urefs={S.urefs.length} wk={ps'.map fun p => (Inox.Joined.witKind (Inox.Joined.pparam p).2).isSome} pk={ps.map fun p => (Inox.Joined.pwitKind S.wraps (Inox.Joined.pparam p).2).isSome} prim={Inox.Lowered.lowersCheck S 1000 Γ' body b' .prim} tys={ps.map fun p => ppT 3 (Inox.Joined.pparam p).2}/{ps'.map fun p => ppT 3 (Inox.Joined.pparam p).2} body: " ++ (match blame S Γ' 1000 body b' with
          | some (a, a') => s!"{ppE 6 a} ~> {ppE 6 a'}"
          | none => "lowers")
      | _, _ => "")

/-- Where `falseQ` fails. -/
partial def falseBlame (S : Inox.Lowered.LSig) (R : InputRead) (L : Link) (D : List Data)
    (Sq : List Sig) (Γt : List (Id × Ty)) (ω : List (Id × Id)) (Γ : Id → Option (Expr × Inox.Lowered.LK))
    (X : List Id) (e b' : Expr) : String :=
  if Inox.Joined.falseQ S R L D Sq Γt (L.wg R) ω 1000 Γ X e b' then "" else
  match e, b' with
  | .Forall ps body, _ => s!"Q[{ps.length}] " ++
    falseBlame S R L D Sq Γt ω (Inox.Joined.wctx Γ (L.wg R) ω ps) (param_ids ps ++ X) body b'
  | _, .Implies (.BooleanLiteral true) b'' => "T " ++ falseBlame S R L D Sq Γt ω Γ X e b''
  | _, _ => plowBlame S Γ (fun e e' => Inox.Lowered.lowersCheck S 1000 Γ e (lamSub L e') .prim)
      (Inox.Joined.falseB S L Γ) (fun _ => false) (Inox.Joined.fkQ R L D Sq Γt Γ X) true e b' ++
      s!" [lowB {Inox.Lowered.lowersCheck S 1000 Γ e (lamSub L b') .prim}: {ppE 6 (lamSub L b')}]"

/-- `falseBlame` of a negated quantifier. -/
partial def falseBlameTop (S : Inox.Lowered.LSig) (R : InputRead) (L : Link) (D : List Data)
    (Sq : List Sig) (Γt : List (Id × Ty)) (ω : List (Id × Id)) (Γ : Id → Option (Expr × Inox.Lowered.LK))
    (q q' : Expr) : String :=
  match q, q' with
  | .PropNot (.Forall ps b), .Not x =>
    (if (Link.exs R).any (Inox.Lowered.exprEq 1000 (.Forall ps b)) then "" else
      s!"[not among the negated quantifiers: {(Link.exs R).map (ppE 6)}] ") ++
    falseBlame S R L D Sq Γt ω Γ [] (.Forall ps b) x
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
    if litOk L W Γt Qt q' || holdsCheck S R.sorted (Inox.Joined.qdOf R r L) M Γ (typings R ++ R.final) (L.cg R) L.ω (Link.exs R) 1000 q (lamSub L q') ||
      Inox.PropRead.isPropE q && Inox.Joined.plowP S Γ (fun e e' => holdsCheck S R.sorted (Inox.Joined.qdOf R r L) M Γ (typings R ++ R.final) (L.cg R) L.ω (Link.exs R) 1000 e (lamSub L e')) (fun e e' => R.extEq && (Link.exs R).any (Inox.Lowered.exprEq 1000 e) && Inox.Joined.falseQ S R L (dataOf r) (sigsR r) Γt (L.wg R) (L.ω ++ L.ωg) 1000 Γ [] e e' && (L.gkeys R).all fun (y, _) => !occurs_free y e') (Inox.Joined.boolExpr R.funs) (Inox.Joined.fkX R L (dataOf r) (sigsR r) Γt) (Inox.Joined.fkX R L (dataOf r) (sigsR r) Γt) 1000 q q' then none
    else if Inox.PropRead.isPropE q then
      some s!"proposition stops: {plowBlame S Γ (fun e e' => holdsCheck S R.sorted (Inox.Joined.qdOf R r L) M Γ (typings R ++ R.final) (L.cg R) L.ω (Link.exs R) 1000 e (lamSub L e')) (fun e e' => R.extEq && (Link.exs R).any (Inox.Lowered.exprEq 1000 e) && Inox.Joined.falseQ S R L (dataOf r) (sigsR r) Γt (L.wg R) (L.ω ++ L.ωg) 1000 Γ [] e e' && (L.gkeys R).all fun (y, _) => !occurs_free y e') (Inox.Joined.boolExpr R.funs) (Inox.Joined.fkX R L (dataOf r) (sigsR r) Γt) false q q'} {falseBlameTop S R L (dataOf r) (sigsR r) Γt (L.ω ++ L.ωg) Γ q q'}"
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
          | .ElementOfSet x' t' => match Inox.Lowered.elemKindOf S Γ 100 t with
            | some e => s!" [elem {ekStr e} ok {e.ok S.eqSorts} a {Inox.Lowered.lowersCheck S 1000 Γ x x' e.lk} set {Inox.Lowered.lowersCheck S 1000 Γ t t' (.set e)} mset {Inox.Lowered.lowersCheck S 1000 Γ t t' (.mset e)}]"
            | none => s!" [elem none: {shape t}]"
          | _ => ""
        | _ => ""
      s!"stops at {shape a} lowered to {shape a'}: {ppE 6 a} ~> {ppE 6 a'}{ctx}\n    in {ppE 12 q}\n    ~> {ppE 12 q'}"
  let unmatched := if Qt.length == R.final.length then [] else
    [s!"{R.final.length} constraints for {Qt.length} expressions of the query"] ++
    ((Qt.filter fun q' => !(litOk L W Γt Qt q' || R.extEq && Inox.Joined.witDefOk R L W Γt Qt q' ||
      (R.final.any fun q => holdsCheck S R.sorted (Inox.Joined.qdOf R r L) M Γ (typings R ++ R.final) (L.cg R) L.ω (Link.exs R) 1000 q (lamSub L q')) ||
      R.query.any fun q => Inox.PropRead.isPropE q && Inox.Joined.plowP S Γ (fun e e' => holdsCheck S R.sorted (Inox.Joined.qdOf R r L) M Γ (typings R ++ R.final) (L.cg R) L.ω (Link.exs R) 1000 e (lamSub L e')) (fun e e' => R.extEq && (Link.exs R).any (Inox.Lowered.exprEq 1000 e) && Inox.Joined.falseQ S R L (dataOf r) (sigsR r) Γt (L.wg R) (L.ω ++ L.ωg) 1000 Γ [] e e' && (L.gkeys R).all fun (y, _) => !occurs_free y e') (Inox.Joined.boolExpr R.funs) (Inox.Joined.fkX R L (dataOf r) (sigsR r) Γt) (Inox.Joined.fkX R L (dataOf r) (sigsR r) Γt) 1000 q q')).map
      fun q' => s!"unmatched expression of the query: {ppE 8 q'}")
  -- the functions of the input whose bodies aren't lowered to those of Logos, with where
  let P := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)
  let funStops := L.φ.filterMap fun (f, _) => match S.funs f with
    | some (g, ks, k) =>
      if funCheck S R.funs P f g ks k then none
      else match lookup_fun R.funs f, lookup_fun P g with
        | .Ok (.FunDef _ tp ps _ _ b), .Ok (.FunDef _ _ ps' _ _ b') =>
          some (match blame (S.scope f tp) (paramsCtx ps ps' ks) 1000 b b' with
            | some (a, a') => s!"the body of {f} stops at {shape a} lowered to {shape a'}: {ppE 6 a} ~> {ppE 6 a'} {funNote (S.scope f tp) (paramsCtx ps ps' ks) a' a}"
            | none => s!"the body of {f} is lowered, but not at its kind or its parameters")
        | _, _ => some s!"{f} or {g} has no body"
    | none => none
  let others := [("the refinements of the fields of Logos are those of the input",
      Inox.Joined.typedCheck R r L), ("the types of function variables are read", R.funTysOk),
    (s!"the types of the variables are those of their refined types: " ++
      s!"{(R.vars.filter fun (x, T) => match R.funTys.lookup x with
        | some T' => !tyEq 100 (plainTy T') T
        | none => false).map fun (x, T) => s!"{x} : {ppT 4 T} for {(R.funTys.lookup x).map (ppT 4)}"}",
      R.vars.all fun (x, T) => match R.funTys.lookup x with
        | some T' => tyEq 100 (plainTy T') T
        | none => true),
    (s!"the function types are read (fnTyOk): {(R.vars.filter fun (x, T) =>
        isFnTy (R.tyOf x T) && !fnTyOk R.ctors R.sorts (R.tyOf x T)).map fun (x, T) =>
          s!"{x} : {ppT 4 (R.tyOf x T)}"}",
      R.vars.all fun (x, T) => !isFnTy (R.tyOf x T) || fnTyOk R.ctors R.sorts (R.tyOf x T)),
    (s!"the other types are closed: {(R.vars.filter fun (x, T) =>
        !isFnTy (R.tyOf x T) && !closedIn 100 [] (R.tyOf x T)).map fun (x, T) =>
          s!"{x} : {ppT 4 (R.tyOf x T)}"}",
      R.vars.all fun (x, T) => isFnTy (R.tyOf x T) || closedIn 100 [] (R.tyOf x T)),
    (s!"no refinements of results where functions apply function values " ++
      s!"({(L.appRefs R r).length} of applications, {(L.resultRefs R r).length} of calls; " ++
      s!"{((freeSigs r).filter (·.fail)).length} failure functions, " ++
      s!"{((freeSigs r).filter (·.ord)).length} orders, {r.fns.fails.length} failure hints)",
      Inox.Joined.fnTCheck R r L)].filter (!·.2) |>.map (·.1)
  let varStops := (Γt.filter (!varTyOk R r L ·)).map fun (y, T) => match L.pre y with
    | some x => s!"the variable {y} : {ppT 4 T} of the query is not typed as {x} : " ++
      s!"{(R.vars.lookup x).map (ppT 4)}"
    | none => s!"the variable {y} : {ppT 4 T} of the query is linked with no variable of the input"
  let fdiag := (R.final.zip Qc).flatMap fun (q, q') => (forallPairs 50 q (lamSub L q')).map fun (e, e') =>
    match e, e' with
    | .Forall ps body, .PropAssume (.Forall ps' b') (.BooleanLiteral true) =>
      let ω' := Inox.Joined.fwits e ps' ++ L.ω
      let tps := ps'.map Inox.Joined.pparam
      let Γ' := Inox.Joined.shadow Γ (param_ids ps')
      s!"forall: pick={ps.map (Inox.Joined.pickOk M S.wraps ω' tps)} " ++
        s!"true={Inox.Joined.trueCheck S M ω' tps 1000 Γ' e b'} " ++
        s!"body={Inox.Lowered.lowersCheck S 1000 (Inox.Joined.uwctx Γ' S.wraps ω' ps) body b' .prim} M={M.length}"
    | _, _ => ""
  -- the parts of `lcCheck` and `lamCheck` that fail, for each lambda of the link
  let F := Inox.Joined.ibFuns R.program
  let lamDiag := (L.lc ++ L.lm).filterMap fun (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    let Γl := if (L.lc.lookup c).isSome then L.laCtx R as else as.map fun p => (p.1, .IntegerType)
    let parts : List (String × Bool) := [
      ("lc", (L.lc.lookup c).isSome && Inox.Joined.lcCheck R r L (c, ps, b, h)),
      ("lm", (L.lm.lookup c).isSome && Inox.Joined.lamCheck R L (c, ps, b, h)),
      ("int-bool params", (param_types ps).all intOrBool),
      ("no type parameters", R.funs.all (fun fd => match fd with | .FunDef _ tps _ _ _ _ => tps.isEmpty)),
      ("in scope", Inox.Scoped.inScope (param_ids ps ++ as.map Prod.fst) b),
      ("captures", (L.la.lookup c).isSome || (capsOf ps b).isEmpty),
      ("varsOf c is Int", (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c matches some .IntegerType),
      ("fnT h", (L.fnT.lookup h).isNone),
      ("appTy h", (L.appTy R h).isSome),
      ("pre", (L.pre c).isNone), ("wkeys", ((L.wkeys R).lookup c).isNone),
      ("appTy c", (L.appTy R c).isNone), ("υ", L.υ.all (·.2 != c)),
      ("mg", L.mg.all (fun m => m.h != c && m.c != c)), ("cs", L.cs.all (·.1 != c)),
      ("φ", L.φ.all (·.2 != c)), ("equations", r.equations.all (fun e => (sigOf e).name != c)),
      ("freeSigs", (freeSigs r).all (·.name != c)), ("lm c", (L.lm.lookup c).isNone),
      ("fps", L.fps.all (·.1 != c)), ("laCheck", as.all (laCheck R r L)),
      ("nodup", decide (as.map Prod.fst).Nodup)] ++
      (match L.appTy R h with
        | some (.FunctionType Ts U) =>
          [("param types", Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts)),
           ("extEq", !R.extEq || Ts.all intOrBool && intOrBool U),
           ("captured fns", as.all (fun p => (L.ψ.lookup p.1).isNone) ||
              fcOk (ibCtx (param_ids ps) Ts ++ L.laCtx R as) b ||
              tcOkB R.funs R.ctors R.sorts (L.laCtx R as) ps b),
           ("body (lamBodyB)", Inox.Joined.lamBodyB R Γl ps Ts b U),
           ("ibTy", match Inox.Joined.ibTy (ibCtx (param_ids ps) Ts ++ Γl) b F with
              | some T => tyEq 100 T (baseTy U) | none => false),
           ("lamTyped", Inox.Joined.lamTyped R Γl ps b U (Inox.Joined.ibGt R.program)),
           ("lamTyped with the called instances",
              Inox.Joined.lamTyped R Γl ps b U (Inox.Joined.lamGt R b))]
        | _ => [])
    some s!"lambda {c} -> {h}: fails {(parts.filter (!·.2)).map (·.1)}; callable {F.map (·.1)}; instances {(Inox.Joined.ibGt R.program).length}"
  failed.map (s!"fails: {·}") ++ others.map (s!"fails: {·}") ++ stops ++ varStops ++ funStops ++
    unmatched ++ fdiag ++ lamDiag

end Census
