/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Witnesses
public import Inox.Joined.Operands
public import Inox.Joined.FailQ
public import Inox.Joined.NamedAssumes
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
# Negated quantifiers over propositions

A quantifier of the input that fails, whose body is a proposition with extensional equalities of
function values, is lowered to an expression of the query that doesn't hold in the reading `QF`
(`falseQ`): its parameters are the variables of the query that witness them (as `falseCheck`),
and its body is lowered as `plowN` lowers propositions that fail. Inside the quantifier, the
lambdas that capture its parameters are named by constants of the query that are functions of
the witnesses (`Link.la`, `lamSubW`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Lowered.Evaluated (noFail)

/-- The Boolean expression `e` with its disjunction or its conjunction of more than two operands
nested to the right, under negations, `n` deep. -/
def nestB : Nat → Expr → Expr
  | n + 1, .Or (a :: b :: c :: es) => .Or [a, nestB n (.Or (b :: c :: es))]
  | n + 1, .And (a :: b :: c :: es) => .And [a, nestB n (.And (b :: c :: es))]
  | n + 1, .Not a => .Not (nestB n a)
  | _, e => e

/-- Whether `e` has a disjunction or a conjunction that `nestB` nests, under negations. -/
def nestsB : Expr → Bool
  | .Or (_ :: _ :: _ :: _) | .And (_ :: _ :: _ :: _) => true
  | .Not a => nestsB a
  | _ => false

/-- The component `i` of a pair of the components `es`, counted from one. -/
def tupleAt : List Expr → Int → Option Expr
  | [], _ => none
  | e :: es, i => if i = 1 then some e else tupleAt es (i - 1)

/-- `e` without the assumptions, and with the lets inlined, that no lambda and no quantifier contains, to
the depth `n`, where the
selections of the components of the pairs that this shows are these components. It has the value of
`e` where `e` has one (`unlet_eval`), and may have one where `e` has none, as the assumptions, the values of lets and the
components of pairs that nothing reads are left out. -/
def unlet : Nat → Expr → Expr
  | n + 1, .Assume _ b => unlet n b
  | n + 1, .Let x a b => match Inox.Simplified.substL x a 1000 b with
    | some b' => unlet n b'
    | none => .Let x a b
  | n + 1, .TupleSelect a i => match unlet n a with
    | .Tuple es => match tupleAt es i with
      | some e => e
      | none => .TupleSelect (.Tuple es) i
    | a' => .TupleSelect a' i
  | n + 1, .Tuple es => .Tuple (es.map (unlet n))
  | n + 1, .ADT c tps es => .ADT c tps (es.map (unlet n))
  | n + 1, .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map (unlet n))
  | n + 1, .Application g es => .Application (unlet n g) (es.map (unlet n))
  | n + 1, .And es => .And (es.map (unlet n))
  | n + 1, .Or es => .Or (es.map (unlet n))
  | n + 1, .Not a => .Not (unlet n a)
  | n + 1, .ADTSelector a f => .ADTSelector (unlet n a) f
  | n + 1, .IsConstructor a c => .IsConstructor (unlet n a) c
  | n + 1, .Equals a b => .Equals (unlet n a) (unlet n b)
  | n + 1, .Implies a b => .Implies (unlet n a) (unlet n b)
  | n + 1, .IfExpr c a b => .IfExpr (unlet n c) (unlet n a) (unlet n b)
  | n + 1, .LessThan a b => .LessThan (unlet n a) (unlet n b)
  | n + 1, .GreaterThan a b => .GreaterThan (unlet n a) (unlet n b)
  | n + 1, .LessEquals a b => .LessEquals (unlet n a) (unlet n b)
  | n + 1, .GreaterEquals a b => .GreaterEquals (unlet n a) (unlet n b)
  | n + 1, .Plus a b => .Plus (unlet n a) (unlet n b)
  | n + 1, .Minus a b => .Minus (unlet n a) (unlet n b)
  | n + 1, .Times a b => .Times (unlet n a) (unlet n b)
  | _, e => e

/-- The lambdas of the link that assume a condition of their argument, which applications leave to
their bodies. -/
def Link.assumeLams (S : LSig) (L : Link) : List (List Param × Expr) :=
  (L.lc ++ L.lm).filterMap fun (_, ps, b, _) => match ps, b with
    | [_], .Assume _ (.Variable _) => if S.betas (.Lambda ps b) then some (ps, b) else none
    | _, _ => none

/-- Expressions that have the value of `e` where it has one, where functions may fail: `e` with its lets
inlined and without its assumptions (`unlet`), or with those of expressions of the parameters of
quantifiers as applications of the lambdas of the link that name them (`nameAssumes`). -/
def plainForms (S : LSig) (L : Link) (e : Expr) : List Expr :=
  if S.strict then
    unlet 100 e :: if (L.assumeLams S).isEmpty then [] else
      [unlet 100 (nameAssumes (fun a => (L.ω ++ L.ωg).any fun p => occurs_free p.1 a) (L.assumeLams S) 100 e)]
  else []

/-- Whether each disjunct of `b'` is what a part of `e` that is false where `e` is (`falseParts`), or a
plain form of one (`plainForms`), is lowered to. -/
def partsB (S : LSig) (L : Link) (Γ : Id → Option (Expr × LK)) (e b' : Expr) : Bool :=
  let one := fun b => (falseParts 100 e).any fun r => lowersCheck S 1000 Γ r b .prim ||
    (plainForms S L r).any fun r1 => lowersCheck S 1000 Γ r1 b .prim
  match b' with
  | .Or bs => bs.all one
  | b => one b

/-- What the base check of `falseQ` lowers: a Boolean expression, with its operands as they are or
nested (`nestB`), or in one of its `plainForms`, as only where it is false matters, or the negation
of one, or the parts of a disjunction or an implication that the query keeps (`partsB`), to the
expression of the query with the constants of lambdas read as calls. -/
def falseB (S : LSig) (L : Link) (Γ : Id → Option (Expr × LK)) (e b' : Expr) : Bool :=
  lowersCheck S 1000 Γ e (lamSubW L true b') .prim ||
  nestsB e && lowersCheck S 1000 Γ (nestB 100 e) (lamSubW L true b') .prim ||
  (!Inox.FMono.propForm e && (plainForms S L e).any fun e1 =>
    !Inox.FMono.propForm e1 && !Inox.Lowered.exprEq 1000 e e1 &&
      lowersCheck S 1000 Γ e1 (lamSubW L true b') .prim) ||
  match e with
  | .PropNot p =>
    Inox.Simplified.boolShaped 1000 p && lowersCheck S 1000 Γ (.Not p) (lamSubW L true b') .prim
  | .Implies _ _ | .Or _ => partsB S L Γ e (lamSubW L true b')
  | _ => false

/-- The conclusions of the implications of `e`, in turn: the propositions inside it whose
quantifiers `wits` gives witnesses of. -/
def wpath : Expr → List Expr
  | .PropImplies _ r => r :: wpath r
  | .PropOr ps => ps.attach.flatMap fun ⟨p, _⟩ => p :: wpath p
  | .PropAnd ps => ps.attach.flatMap fun ⟨p, _⟩ => p :: wpath p
  | _ => []

/-- The contexts in which propositions are lowered: the lowering of the variables in scope, their
declared types, and whether no binding is passed (`top`). -/
structure LetCtx where
  Γ : Id → Option (Expr × LK)
  Δ : Id → Option Ty
  top : Bool

/-- The context under a binding of `x` to `v`: `x` is lowered to what `v` is, which the query has in
its place, and has no declared type. -/
def LetCtx.bind (S : LSig) (c : LetCtx) (x : Id) (v : Expr) : Option LetCtx :=
  match lower S (fun _ _ => none) 1000 c.Γ v with
  | some (v', k) =>
    if lowersCheck S 1000 c.Γ v v' k then
      some ⟨fun y => if y = x then some (v', k) else c.Γ y, fun y => if y = x then none else c.Δ y, false⟩
    else none
  | none => none

/-- The contexts of `plowP` that bindings extend, for a query of the datatypes `D`, the signatures
`Sq` and the variables `Γt`. -/
def letCtx (S : LSig) (D : List Data) (Sq : List Sig) (Γt : List (Id × Ty)) : PCtx LetCtx :=
  ⟨LetCtx.Γ, LetCtx.bind S, fun e => Inox.Bridge.boolTyE (tyE D Sq Γt e), hasFnEq D Sq Γt⟩

/-- Whether `e`, where it is false, is lowered to `b'`, which then doesn't hold in the reading
`QF`, where the parameters of its quantifiers are the variables of the query that witness them
(`ω`). The guard of a quantifier may be the typings of its parameters, which `τok` checks
(`typedGuardsOk`). A disjunction of what `e` is lowered to and of where its assumptions or its
applications fail doesn't hold either, as these have values where what it is lowered to has one
(`noFailQ`). The declared types of the variables in scope are `Δ`. -/
def falseQ [ByResults] (S : LSig) (R : InputRead) (L : Link) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (τok : TypGuards) (cg : Wits) (ω : List (Id × Id)) :
    Nat → (Id → Option (Expr × LK)) → (Id → Option Ty) → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, Γ, Δ, e, b' => falseB S L Γ e b' ||
    (match e with
    | .Forall ps body => falseQ S R L D Sq Γt τok cg ω n (wctx Γ cg ω ps)
        (declTy R.program (declParams ps) Δ) body b'
    | _ => false) ||
    (match b' with
    | .Implies (.BooleanLiteral true) b'' => falseQ S R L D Sq Γt τok cg ω n Γ Δ e b''
    | .Or (b'' :: ms) => falseQ S R L D Sq Γt τok cg ω n Γ Δ e b'' &&
      !hasFnEq D Sq Γt b'' && evalShape false b'' &&
      (let low := fun q => (heldAssumes S Γ e).any fun (Γ', p) =>
          lowersCheck S 1000 Γ' p (lamSubW L true q) .prim
       if hasFnEq D Sq Γt (.Or ms) then noFailQ Sq low S.nf b'' 1000 (falseKnown b'') (.Or ms)
       else noFail low S.nf b'' 1000 (falseKnown b'') (.Or ms))
    | _ => false) ||
    (match e, b' with
    | .Forall ps body, .Implies τ b'' => [wctx Γ cg ω ps, wctxD S Γ cg ω ps].any fun Γ' =>
      typedGuardsOk τok Γ' ps τ && falseQ S R L D Sq Γt τok cg ω n Γ'
        (declTy R.program (declParams ps) Δ) body b''
    | _, _ => false) ||
    plowN S (letCtx S D Sq Γt) (fun c e e' => lowersCheck S 1000 c.Γ e (lamSubW L true e') .prim)
      (fun c e' b'' => falseB S L c.Γ e' b'' ||
        c.top && (wpath e).any (exprEq 1000 e') && falseQ S R L D Sq Γt τok cg ω n Γ Δ e' b'')
      (fun _ => false) (fun _ => false)
      (fun c a a' k => R.extEq && fkR S R L true false D Sq Γt c.Γ c.Δ a a' k)
      (fun c a a' k => R.extEq && fkR S R L true true D Sq Γt c.Γ c.Δ a a' k) 1000 ⟨Γ, Δ, true⟩ e b'

end Inox.Joined
