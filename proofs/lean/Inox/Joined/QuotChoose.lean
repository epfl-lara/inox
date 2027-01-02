/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotInvs
public import Inox.Joined.QuotModel
public import Inox.Joined.Foralls
public import Inox.Joined.CodedLams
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
# The choice of the functions of the quotients of a link

`Link.withQuots` finds the functions of the query that the quotients of the input are lowered to: the
class function of a quotient is the free function of the query from the datatype of the quotient to
itself that is no function of the input, and a function that reads representations is lowered to the read of the field of the
datatype. The functions that no equation of the query defines and that read the representations of their
arguments are answered by their results in the input (`Quots.ans`). The invariants that the typings of the
query may state of the parts of its variables are those of `invPartsCheck` (`invsOf`). The checks of the link (`quotLinkCheck`) say whether the choice is right, so no proof relies
on it.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (readB ctorSort)
open Inox.Input (sectionOf Table)

/-- The instances of `s` whose constructors have fields of kinds whose equality is kept, by at most `n`
rounds of leaving out those that haven't. -/
def keptInsts (tab : List (Id × List Ty × Id × List LK)) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, es =>
    let es' := es.filter fun s => tab.all fun (_, _, s', ks) => s' != s || ks.all (repKind es.contains)
    if es'.length == es.length then es else keptInsts tab n es'

/-- The type has no type parameters but those of the input that no function has, `n` deep. -/
def ofInputTy (R : InputRead) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .TypeParameter a => !R.funs.any fun | .FunDef _ tps _ _ _ _ => tps.contains a
    | .ADTType _ Ts => Ts.all (ofInputTy R n)
    | T => closedTy T

/-- The expression, read `n` deep, compares one of the variables `xs` with another value. -/
def comparesIn (xs : List Id) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    let isVar := fun | Expr.Variable x => xs.contains x | _ => false
    let go (es : List Expr) : Bool := es.any (comparesIn xs n)
    match e with
    | .Equals a b => isVar a || isVar b || go [a, b]
    | .ADTSelector a _ | .IsConstructor a _ | .TupleSelect a _ => go [a]
    | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es | .ADT _ _ es => go es
    | .Let _ v b => go [v, b]
    | .Lambda _ b | .Forall _ b => go [b]
    | .Application g es => go (g :: es)
    | e => match operands e with
      | some (_, es) => go es
      | none => false

/-- The function `f`, or one that it calls, at most `n` calls away, is found at type arguments only by the
lowering: its body calls another function of the instances `θs`, or compares a parameter whose type is a type
parameter, as the encoder's lookup of an element in the tree of a bag does. -/
def callsInst (R : InputRead) (θs : List (Id × List Ty)) : Nat → Id → Bool
  | 0, _ => false
  | n + 1, f => match lookup_fun R.funs f with
    | .Ok (.FunDef _ _ xs ts _ b) =>
      let ys := (xs.zip ts).filterMap fun
        | (x, .TypeParameter _) => some x
        | _ => none
      !ys.isEmpty && comparesIn ys 10000 b ||
        (callInsts [] 10000 b).any fun (g, _) => g != f && ((θs.lookup g).isSome || callsInst R θs n g)
    | _ => false

/-- The instances `θs` of functions with type parameters with those that the bodies of these and of the
functions `fs` without type parameters call, each function at the first type arguments that are
found, by at most `n` rounds: at integers and Booleans, and also at the types of the input for the
functions that call such an instance or compare values of a type parameter (`callsInst`). -/
def calledInsts (R : InputRead) (fs : List Id) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, θs => θs
  | n + 1, θs =>
    let calls := (fs.map (·, []) ++ θs).flatMap fun (f, θ) => match lookup_fun R.funs f with
      | .Ok (.FunDef _ tps _ _ _ b) => callInsts (tps.zip θ) 10000 b
      | _ => []
    match calls.find? fun (f, θ) => !θ.isEmpty &&
        (θ.all atomTy || θ.all (ofInputTy R 100) && callsInst R θs 4 f) && (θs.lookup f).isNone with
    | some i => calledInsts R fs n (θs ++ [i])
    | none => θs

/-- The entries of `Quots.invs` for the link `L` with the quotients `Q`: the functions that the invariants of the
sorts of its instances are lowered to, of each variable of the query that is matched with one of the input. -/
def invsOf (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List (Id × Id × Id) :=
  let gs := ((quotTab R L).filterMap fun (c, θ, s, _) => match ctorSort R.program c with
    | some s0 => match lookup_sort R.sorts s0 with
      | .Ok (.Sort _ _ (some i) _) =>
        ((L.sig R).funs i (funTargs R L i θ)).map fun (g, _) => (g, quotData (dataOf r) L s)
      | _ => none
    | none => none).eraseDups
  let ys := (R.vars.filterMap fun (x, _) => match L.ctx R x with
    | some (.Variable y, _) => some y
    | _ => none).eraseDups
  (gs.flatMap fun (g, d) => ys.map fun y => (g, y, d)).filter fun i => invPartsCheck R r L { Q with invs := [i] } es

/-- The fields that `e` selects, `n` deep. -/
def selFieldsIn : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, e =>
    let go (es : List Expr) : List Id := es.flatMap (selFieldsIn n)
    match e with
    | .ADTSelector a f => f :: go [a]
    | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es | .ADT _ _ es => go es
    | .Let _ v b => go [v, b]
    | .Lambda _ b | .Forall _ b => go [b]
    | .Application g es => go (g :: es)
    | .IsConstructor a _ | .TupleSelect a _ => go [a]
    | e => match operands e with
      | some (_, es) => go es
      | none => []

/-- The link `L` with the instances of its functions with type parameters (`calledInsts`). -/
def Link.withFunInsts (R : InputRead) (L : Link) : Link :=
  -- the clauses of a quotient call its equivalence, which no expression of the input may call, and
  -- the query has the functions that it calls
  let eqvs := (quotTab R L).filterMap fun (c, θ, _) => match sort_equality R.program c with
    | some f => if θ.isEmpty || (L.θs.lookup f).isSome then none else some (f, θ)
    | none => none
  -- the typings of the variables call the invariants of the sorts, which no constraint may call either
  let invs := (quotTab R L).filterMap fun (c, θ, _) => match (ctorSort R.program c).map (lookup_sort R.sorts) with
    | some (.Ok (.Sort _ _ (some i) _)) => if θ.isEmpty || (L.θs.lookup i).isSome then none else some (i, θ)
    | _ => none
  let fs := L.φ.filterMap fun (f, _) => if (L.θs.lookup f).isSome then none else
    match lookup_fun R.funs (L.fn f) with
    | .Ok (.FunDef _ [] _ _ _ _) => some (L.fn f)
    | _ => none
  { L with θs := calledInsts R fs (R.funs.length + 1) (L.θs ++ eqvs ++ invs) }

/-- `Link.withFunInsts`, without the instances of the functions that the query doesn't have, which
`Link.withCalls` may add under names of their own. -/
def Link.withQueryInsts (R : InputRead) (L : Link) : Link :=
  let L := L.withFunInsts R
  { L with θs := L.θs.filter fun p => L.φ.any (·.1 == p.1) || (L.fi.lookup p.1).isSome ||
      !R.funs.any fun | .FunDef f _ _ _ _ _ => f == p.1 }

/-- The link `L` with the functions of the sources that the session has no instance of, and that the script
declares under the names of the sources (`Checker.missingFunctions`), such as one that only the body of an
equivalence with a quantifier calls: each is lowered to the function of the query of this name, which no
equation defines. The witness of the lowering doesn't name them. -/
def Link.withSourceFns (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (L : Link) : Link :=
  let source := sectionOf certificate "source-symbols"
  let table := Table.of source
  let session := (sectionOf certificate "solver-symbols").filterMap fun
    | .expr (.atom a :: _) => some a
    | _ => none
  let declared := checked.script.filterMap fun
    | .expr [.atom "declare-fun", .atom f, _, _] => some f
    | _ => none
  let absent := (source.filterMap fun
    | .expr (.atom a :: .atom "function" :: _) => some a
    | _ => none).filter fun a => declared.contains a && !session.contains a &&
      !L.φ.any (·.1 == table.id a)
  if absent.isEmpty then L else
  let free := (freeSigs r).map (·.name)
  let names := (logosNames checked absent).filterMap fun (a, g) =>
    if absent.contains a && free.contains g && !L.φ.any (·.2 == g) then some (table.id a, g) else none
  { L with φ := L.φ ++ names }

/-- The body of a function of `x` that may say that the value of `x` is the class that one of the functions `abs` gives,
or that this holds of its fields. -/
def ownShape (abs : List Id) (x : Id) : Expr → Bool
  | .Equals (.Variable y) (.FunctionInvocation a [] [.Variable z]) => x == y && x == z && abs.contains a
  | .IfExpr (.IsConstructor (.Variable y) _) _ e => x == y && match e with
    | .IfExpr .. => ownShape abs x e
    | e => isTrueE e
  | _ => false

/-- The functions of the query that say of the values of quotients, and of the datatypes that hold them, whether the
quotients are their own classes, with the types of the input that are lowered to these datatypes. -/
def Link.ownFnsOf (L : Link) (R : InputRead) (r : TermSteps) (abs : List Id) : List (Ty × Id × Id) :=
  let is := ((quotTab R L).map (·.2.2.1)).eraseDups
  (r.equations.map sigOf).flatMap fun s => match s.params with
    | [(_, .ADTType d [])] =>
      if (match lookup_fun (progFuns (linkProgram R r L)) s.name with
          | .Ok (.FunDef _ [] [x] _ _ b) => ownShape abs x b
          | _ => false) && !L.φ.any (·.2 == s.name) && !L.typFns.any (·.2.1 == s.name) then
        (is.filter fun i => quotData (dataOf r) L i == d).map fun i =>
          (.ADTType (L.srt i) (L.instTargs R i), s.name, d)
      else []
    | _ => []

/-- The link `L` without the functions whose calls the graph answers by their values (`giCheck`): a link with quotients
has none (`Link.firstOrder`), and lowers the bodies of these functions, where the query can say them. -/
def Link.withBodies (R : InputRead) (L : Link) : Link :=
  let (gf, gi) := L.gf.partition fun p => (gfInfo R p.1).isSome
  { L with gf, φ := L.φ ++ gi }

/-- The sorts of sets, maps and tuples among the parts of `A` (`symSort`), with itself. -/
def symParts : Ty → List Ty
  | .TupleType Ts => if symSort (.TupleType Ts) then .TupleType Ts :: Ts.attach.flatMap fun ⟨T, _⟩ => symParts T else []
  | A => if symSort A then [A] else []

/-- The typing symbols of the query over sets, maps and tuples that its quantifiers bind, each with the type of
the input whose values it holds of and their kind (`Link.typSyms`), among the types of the quantifiers and the
variables of the input and the types `Us`. -/
def Link.chooseSyms (L : Link) (R : InputRead) (r : TermSteps) (Us : List Ty) : List (Ty × LK × Id × Ty) :=
  let qs := ((queryEv r).flatMap (quantTys 20)).filter symSort
  if qs.isEmpty then [] else
  let Ts := R.final.flatMap (quantTys 20) ++ (R.funs.flatMap fun | .FunDef _ _ _ Us _ b => quantTys 20 b ++ Us) ++
    R.vars.map (·.2) ++ Us
  let Ts := (Ts.filter closedTy ++ Ts).flatMap symParts
  let syms := typingSyms r L
  ((qs.flatMap symParts).eraseDups.filterMap fun A =>
    match Ts.find? fun T => tyEq 100 (_root_.Inox.Joined.lowTy L.τs L.μ T) A,
      (freeSigs r).find? fun s => syms.contains s.name && ((s.params.map Prod.snd).any (tyEq 100 · A)) with
    | some T, some s => some (T, ((smKind L.τ (L.ds R) T).or (L.fk R T)).getD (L.ctxD R "" T).2, s.name, A)
    | _, _ => none)

/-- The link `L` with the quotients of the input `R`, and the instances whose equality it keeps, where
each quotient that the link lowers has one class function in the query. -/
def Link.withQuots (R : InputRead) (r : TermSteps) (L : Link) : Option (Link × List Id) :=
  let L := L.withBodies R
  let P := R.program
  let D := dataOf r
  let tab := quotTab R L
  let quot := tab.filter fun (c, _) => (sort_equality P c).isSome
  let L := L.withFunInsts R
  -- a query that neither compares nor builds the values of an instance has no class function of it
  let abs := quot.map fun (c, θ, _) =>
    match (L.ctorAt R c θ).bind (findCtor D) with
    | some (d, _, _) => match ((freeSigs r).filter fun s =>
        !(L.φ.any (·.2 == s.name)) && tysEqB (s.params.map Prod.snd) [.ADTType d.name []] && tysEqB [s.ret] [.ADTType d.name []]) with
      | [s] => some (some (c, θ, s.name))
      | [] => some none
      | _ => none
    | none => none
  if abs.any (·.isNone) then none else
  let sels := R.ctors.filterMap fun
    | .Constructor c _ [.Param f _] => if (sort_equality P c).isSome then some (c, f) else none
    | _ => none
  let readFns := R.funs.filterMap fun | .FunDef f _ _ _ _ _ => (readB P f).map (f, ·)
  let reads := readFns.flatMap fun (f, sel) => quot.filterMap fun (c, θ, s, ks) =>
    if sels.lookup c != some sel then none else
    match (L.ctorAt R c θ).bind (findCtor D), ks with
    | some (_, _, [(f', _)]), [k] => some (f, s, f', k)
    | _, _ => none
  -- the selections of the representations of quotients, which read them as the read functions do
  let selReads := sels.flatMap fun (c0, sel) => quot.filterMap fun (c, θ, s, ks) =>
    if c != c0 then none else
    match (L.ctorAt R c θ).bind (findCtor D), ks with
    | some (_, _, [(f', _)]), [k] => some (sel, s, f', k)
    | _, _ => none
  let es := keptInsts tab (tab.length + 1) (tab.map (·.2.2.1)).eraseDups
  let fields := sels.map (·.2)
  let abs := abs.filterMap Option.join
  -- the functions that read representations of their arguments
  let ans := (L.φ.filter fun (h, g) => !abs.any (·.2.2 == g) && 
    (r.equations.all fun e => (sigOf e).name != g || !(sigOf e).prop && e.refs.isEmpty) &&
    match lookup_fun R.funs (L.fn h) with
    | .Ok (.FunDef _ _ xs _ _ b) => !xs.isEmpty && (readB P (L.fn h)).isNone &&
      ((callInsts [] 10000 b).any (fun c => readFns.any (·.1 == c.1)) ||
        (selFieldsIn 10000 b).any fields.contains)
    | _ => false).map (·.2)
  let Us := L.tys.map (·.2.2)
  -- the class functions of the constructors whose representations are determined by their lowerings get stuck where
  -- the invariant fails, where the lowered input has to
  let part := if !(L.sig R).isPartial then [] else ((abs.map (·.1)).eraseDups.filter fun c => stuckPartCheck R L es [c])
  let Q : Quots := { abs, reads, selReads, sels := fields, readFns := readFns.map (·.1), ans, part }
  -- the typing symbols hold of every value here (`typingSyms`), so that none is of the function variables;
  -- the invariants of the sorts don't guard quantifiers here (`Link.firstOrder`), and those that the query
  -- assumes of the parts of its variables are those of `invsOf`; the other names of the lambdas are those whose
  -- codes the semantics knows (`lamsClosed`)
  let nf0 := L.nf
  let L : Link := { L with
    lr := L.lr.filter fun p => R.codes (.Lambda p.2.1 p.2.2)
    quots := some Q, typFns := L.typFns ++ L.ownFnsOf R r (abs.map (·.2.2)), typFnsK := [], tys := [], tysD := [], nf := [], qt := false, invSorts := [], looseLets := false }
  -- the datatypes whose values are lowered along the types of their fields, also those of variables
  -- (`richVarTy`): only the link with the quotients keeps the equality of these, also those with function values where
  -- the link matches one only along these types
  let ks := if L.kf.any (fun p => richIn L.μ p.1 p.2 && L.μ.all fun q => !(Inox.Lowered.tyEq 100 q.1 (.ADTType p.1 p.2)))
    then L.kd ++ L.kf else L.kd
  let kf := filterFix (fun S (p : Id × List Ty) => ({ L with kf := S } : Link).kfOkAt R p.1 p.2)
    (ks.length + 1) ks
  let L : Link := { L with kd := [], kf }
  let L : Link := { L with quots := some { Q with invs := invsOf R r L Q es } }
  -- the functions that the calls of the invariants are checked with (`invFunsCheck`)
  let L0 : Link := { L with ri := L.φ.map Prod.fst }
  let L : Link := { L0 with ri := Link.rinvOf R r (L.φ.length + 1) L0 }
  let L' : Link := { L with typSyms := L.chooseSyms R r Us }
  let L : Link := if symsCheck R r L' Q then L' else L
  -- the functions that say where the applications of its dispatchers fail
  let nf := nf0.filter fun p => nfCheck R r L p && failsCheck R r { L with nf := [p] } Q
  some ({ L with nf }, es)

/-- The refinements of the results of uninterpreted functions that the lowering may assume of their calls next to
quotients (`urefsQuotCheck`). -/
def Link.quotRefsOf (L : Link) (R : InputRead) : List (Id × List Id × Id × Expr) :=
  (L.υ.filterMap fun (f, _) => match L.unintTyOf R f with
    | some (.PiType ps (.RefinementType y _ pred)) => some (f, param_ids ps, y, pred)
    | _ => none).filter fun x => let L := { L with ur := [x] }; urefsQuotCheck R L && urefsDispCheck R L

/-- The link `L` next to quotients, where the lowering assumes the refinements of the results of uninterpreted
functions (`Link.quotRefsOf`), if there are any, and where it assumes none. -/
def Link.quotRefs (L : Link) (R : InputRead) (r : TermSteps) : List Link :=
  let ur := L.quotRefsOf R
  if ur.isEmpty then [L] else
  let L0 := { L with ur, rf := L.φ.map Prod.fst }
  [{ L0 with rf := Link.rfreeOf R r (L.φ.length + 1) L0 }, L]

end Inox.Joined
