/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Source
public import Inox.Props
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
# What the graph of a query says of the class functions of its quotients

The solver gives a value of a quotient as the class of a construction of its datatype, `g (c r)`. The
class is itself a construction, that of a member that stands for the class, so that two classes are
equal where the equivalence `f` holds of the representations of their constructions. `ClassOk` says
this of the graph and of the program of the query, which `Inox/Joined/QuotFacts.lean` proves of the
link of an input with quotients, and from which `Inox/Certify/QuotientClauses.lean` takes the clauses
of the solver.
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge

/-- A condition on the fields of a construction, which an invariant of a sort gives: Boolean and integer literals,
whether the construction is of a constructor, the selection of a field, the Boolean connectives (a conjunction
or a disjunction of several as nested ones, ending in `true` or `false`), the comparisons and the arithmetic of
integers. `Inox/Joined/InvCond.lean` reads the bodies of invariants as such conditions. -/
inductive ICond where
  | bool (b : Bool)
  | int (i : Int)
  | isC (d : Id)
  | sel (f : Id)
  | ite (c a b : ICond)
  | not (a : ICond)
  | imp (a b : ICond)
  | and (a b : ICond)
  | or (a b : ICond)
  | lt (a b : ICond)
  | gt (a b : ICond)
  | le (a b : ICond)
  | ge (a b : ICond)
  | plus (a b : ICond)
  | minus (a b : ICond)
  | times (a b : ICond)
  | neg (a : ICond)
deriving DecidableEq, Repr

/-- The field `f` of the fields `xs` named `fs`, as the semantics selects it (`select_field`). -/
def ICond.field : List Id → List Value → Id → Result Value
  | [], _, _ => .Stuck
  | _ :: _, [], _ => .Stuck
  | g :: fs, v :: xs, f => if _h : g = f then .Ok v else ICond.field fs xs f

/-- The Boolean of a result, as the semantics reads a condition (`feval_bool`). -/
def ICond.toB : Result Value → Result Bool
  | .Ok (.BoolV b) => .Ok b
  | .Ok _ => .Stuck
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- A comparison of the values of two operands, as the semantics evaluates it. -/
def ICond.cmp (a b : Result Value) (f : Value → Value → Result Bool) : Result Value :=
  match a with
  | .Ok x => match b with
    | .Ok y => match f x y with
      | .Ok r => .Ok (.BoolV r)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- An arithmetic operation on the values of two operands, as the semantics evaluates it. -/
def ICond.op (a b : Result Value) (f : Value → Value → Result Value) : Result Value :=
  match a with
  | .Ok x => match b with
    | .Ok y => f x y
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The value of the condition on the construction of `c` of the fields `xs` named `fs`, as the semantics
evaluates the expressions that the condition stands for. -/
def ICond.eval (c : Id) (fs : List Id) (xs : List Value) : ICond → Result Value
  | .bool b => .Ok (.BoolV b)
  | .int i => .Ok (.IntV i)
  | .isC d => .Ok (.BoolV (decide (d = c)))
  | .sel f => ICond.field fs xs f
  | .ite a b e => match ICond.toB (ICond.eval c fs xs a) with
    | .Ok t => if _h : t = true then ICond.eval c fs xs b else ICond.eval c fs xs e
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | .not a => match ICond.toB (ICond.eval c fs xs a) with
    | .Ok t => .Ok (.BoolV (!t))
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | .imp a b => match ICond.toB (ICond.eval c fs xs a) with
    | .Ok t => if _h : t = true then (match ICond.toB (ICond.eval c fs xs b) with
        | .Ok u => .Ok (.BoolV u)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel) else .Ok (.BoolV true)
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | .and a b => match ICond.toB (ICond.eval c fs xs a) with
    | .Ok t => if _h : t = true then ICond.eval c fs xs b else .Ok (.BoolV false)
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | .or a b => match ICond.toB (ICond.eval c fs xs a) with
    | .Ok t => if _h : t = true then .Ok (.BoolV true) else ICond.eval c fs xs b
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | .lt a b => ICond.cmp (ICond.eval c fs xs a) (ICond.eval c fs xs b) fun x y => arith_lt x y
  | .gt a b => ICond.cmp (ICond.eval c fs xs a) (ICond.eval c fs xs b) fun x y => arith_lt y x
  | .le a b => ICond.cmp (ICond.eval c fs xs a) (ICond.eval c fs xs b) fun x y => arith_le x y
  | .ge a b => ICond.cmp (ICond.eval c fs xs a) (ICond.eval c fs xs b) fun x y => arith_le y x
  | .plus a b => ICond.op (ICond.eval c fs xs a) (ICond.eval c fs xs b) arith_plus
  | .minus a b => ICond.op (ICond.eval c fs xs a) (ICond.eval c fs xs b) arith_minus
  | .times a b => ICond.op (ICond.eval c fs xs a) (ICond.eval c fs xs b) arith_times
  | .neg a => match ICond.eval c fs xs a with
    | .Ok x => arith_neg x
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

/-- The fields that the condition selects. -/
def ICond.sels : ICond → List Id
  | .bool _ | .int _ | .isC _ => []
  | .sel f => [f]
  | .ite a b e => a.sels ++ b.sels ++ e.sels
  | .not a | .neg a => a.sels
  | .imp a b | .and a b | .or a b | .lt a b | .gt a b | .le a b | .ge a b | .plus a b | .minus a b
  | .times a b => a.sels ++ b.sels

/-- The condition is a Boolean operation. -/
def ICond.isBool : ICond → Bool
  | .bool _ | .isC _ | .not _ | .imp _ _ | .lt _ _ | .gt _ _ | .le _ _ | .ge _ _ => true
  | .ite _ a b => a.isBool && b.isBool
  | .and _ b | .or _ b => b.isBool
  | _ => false

/-- The invariant of the sort of the constructor `src` of the input, as a condition on the fields `fields` of
its constructions, for the constructor `ctor` of the query that `src` is lowered to. -/
structure InvSig where
  ctor : Id
  src : Id
  fields : List Id
  cond : ICond
deriving DecidableEq, Repr

/-- A quotient of the query: its datatype `d`, the constructor `c` of `d`, the class function `g`, and
the equivalence `f` of the representations. Where `full` is false, only some of the constructions have a
class: those of representations that satisfy their invariants. Where `prop` is true, the equivalence is a
predicate, whose calls hold or fail (`ptruth`). The constructors `bad` of the query are those whose
constructions may not satisfy the invariants of their sorts, in the representations that have no class. Where
`hasF` is false, the query has no function for the equivalence, as it compares no representations. Where `fullI` is
true, the class function has a value where the conditions `invs` hold of all parts (`InvDeep`), and the classes
satisfy them. -/
structure ClassSig where
  d : Id
  c : Id
  g : Id
  f : Id
  full : Bool := true
  prop : Bool := false
  bad : List Id := []
  hasF : Bool := true
  invs : List InvSig := []
  fullI : Bool := false
deriving DecidableEq, Repr

variable [FunTyping] [FunCodes]

/-- The class function of `q` gives a value of the datatype of `q` for `v` that is the same SMT value
as `w`: the sets in both may list their elements in different orders. -/
def ClassOf (G : Graph) (O : Oracle) (P : Program) (D : List Data) (q : ClassSig) (v w : Value) : Prop :=
  ∃ n w', fcall G O P n q.g [] [] [v] = .Ok w' ∧ HasV D w' (.ADTType q.d []) ∧ trV D w' = trV D w

/-- The value `w`, of the type `U`, is the value `v` of the type `T`, or a field of it or a component of a
tuple in it, at any depth (as `Inox.Joined.PartOf`). -/
inductive PartIn (D : List Data) (v : Value) (T : Ty) : Value → Ty → Prop
  | self : PartIn D v T v T
  | field {c : Id} {us : List Value} {d : Data} {i j : Nat} {fs : List (Id × Ty)} {w : Value} {f : Id × Ty}
      (h : PartIn D v T (.ADTV c [] us) (.ADTType d.name [])) (hc : findCtor D c = some (d, i, fs))
      (hw : us[j]? = some w) (hf : fs[j]? = some f) : PartIn D v T w f.2
  | comp {us : List Value} {Ts : List Ty} {j : Nat} {w : Value} {U : Ty}
      (h : PartIn D v T (.TupleV us) (.TupleType Ts)) (hw : us[j]? = some w) (hU : Ts[j]? = some U) :
      PartIn D v T w U

/-- The conditions `is` hold of the parts of `v` of their constructors. -/
def InvDeep (D : List Data) (is : List InvSig) (v : Value) (T : Ty) : Prop :=
  ∀ i ∈ is, ∀ tps ws U, PartIn D v T (.ADTV i.ctor tps ws) U → i.cond.eval i.src i.fields ws = .Ok (.BoolV true)

/-- Each value of the datatype of `q` is a construction, whose class, which it has if `q` is `full`, is a
value of the datatype that is its own class, and the equivalence of `q` holds of two representations where the classes of their
constructions are the same SMT value, and is false of others: as the Boolean that its call gives, or, for a
predicate, as the truth of its call, where the query has a function for it. Where `q` is `fullI`, the values
whose parts satisfy the conditions `q.invs` have classes, and the classes, of the datatype, satisfy them. -/
structure ClassOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (q : ClassSig) : Prop where
  shape : ∀ v, HasV D v (.ADTType q.d []) → ∃ x, v = .ADTV q.c [] [x]
  total : q.full = true → ∀ v, HasV D v (.ADTType q.d []) → ∃ w, ClassOf G O P D q v w ∧
    HasV D w (.ADTType q.d []) ∧ ClassOf G O P D q w w
  eqv : q.hasF = true → ∀ x y v w, HasV D (.ADTV q.c [] [x]) (.ADTType q.d []) →
    HasV D (.ADTV q.c [] [y]) (.ADTType q.d []) → ClassOf G O P D q (.ADTV q.c [] [x]) v →
    ClassOf G O P D q (.ADTV q.c [] [y]) w →
    ∃ n b, (fcall G O P n q.f [] [] [x, y] = .Ok (.BoolV b) ∨
      q.prop = true ∧ ptruth G O P n q.f [] [x, y] = .Ok b) ∧ (b = true ↔ trV D v = trV D w)
  totalI : q.fullI = true → ∀ v, HasV D v (.ADTType q.d []) → InvDeep D q.invs v (.ADTType q.d []) →
    ∃ w, ClassOf G O P D q v w ∧ HasV D w (.ADTType q.d []) ∧ ClassOf G O P D q w w
  resI : ∀ v w, ClassOf G O P D q v w → HasV D w (.ADTType q.d []) → InvDeep D q.invs w (.ADTType q.d [])

end Inox.Certify
