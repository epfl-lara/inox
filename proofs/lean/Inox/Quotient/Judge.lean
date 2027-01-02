/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InterpParams
public import Inox.Canon
public import Inox.Quotient.Equal
public import Inox.Quotient.Scalar
public import Inox.Quotient.Templates
import all Inox.Semantics

@[expose] public section


/-!
# Expressions that can't tell the members of a class apart

`J` checks expressions that read the representations of quotients only where the program allows
it. A representation that is read has a type of its own, `ST.rep`, whose values are related when
the equivalence of the quotient holds of them. Only the constructor of the quotient and the
functions that take it, the members of the quotient, accept a value of this type: every other
form asks for a type whose related values are equal (`ST.sh`), or hold equal values at the same
places.

`R` relates two values at such a type. Closures and propositions are related when they are the
same code, that `J` checks, where its variables have related values, and any other variable that
they bind has the same value or related ones. Two maps are related when
they give each class of keys related values, whatever order they list them in.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The types of the check: `sh S` is of the values of a shape, which the program compares, `adt`
of the values of a sort without an equivalence at type arguments, `raw` of these values where their
own invariant may not hold, as the argument of the invariant itself, `rep f θ` of the
representations that the equivalence `f` compares, `both T U` of the values that have both types: one
variable may stand for two that closures equivalent to its own capture. -/
inductive ST : Type where
  | sh (S : Shape)
  | tup (Ts : List ST)
  | adt (s : Id) (θ : List Ty)
  | raw (s : Id) (θ : List Ty)
  | map (K : Shape) (V : ST)
  | fn (Ts : List ST) (U : ST)
  | prop
  | rep (f : Id) (θ : List Ty)
  | both (T U : ST)

/-- The values of the type `T` have the type `U`, as one of those that `T` names. -/
inductive ST.Proj : ST → ST → Prop where
  | refl {T : ST} : T.Proj T
  | left {T U V : ST} : T.Proj V → (ST.both T U).Proj V
  | right {T U V : ST} : U.Proj V → (ST.both T U).Proj V

abbrev ST.int : ST := .sh (.base .int)
abbrev ST.bool : ST := .sh (.base .bool)

/-- The types of the expressions that hold or fail. -/
def ST.Truthy (T : ST) : Prop := T = .bool ∨ T = .prop

/-- What the check knows of the program: the types of the fields of its constructors, as shapes
(`F`) and as types (`FT`), the types of the representations of an equivalence (`RepT`), the types
of the functions whose bodies are checked (`Body`) and of those that satisfy a law (`Law`), in the
type environments of their bodies, the constructors that satisfy the law of an equivalence on their
fields (`CLaw`), the constructors that the templates build values with, whose invariants are
answered (`Con`), the types of the uninterpreted functions at resolved type arguments (`Int`), those
of the parameters of quantifiers (`Bnd`), the types whose extensional
equality can be asked (`Ext`), those of the variables that closures and propositions capture
(`Cap`), and the templates that satisfy a law, with the types of their holes and of their instances
(`Exp`). Function values of which `Fn` holds, at the types of their arguments and of their results,
are related to themselves, whatever code they hold. Where `Opaque` holds, so are all, and nothing is
accepted that applies one. The check relies on equivalent code having equivalent results only where `Cls`
holds (`Rules.Coded`). -/
structure Rules where
  F : Id → List Ty → Option (List Shape)
  FT : Id → List Ty → Option (List ST)
  RepT : Id → List Ty → ST → Prop
  Body : Id → List TypeBinding → List ST → ST → Prop
  Law : Id → List TypeBinding → List ST → ST → Prop
  CLaw : Id → List Ty → Id → List ST → Prop
  Con : Id → List Ty → Prop
  Int : Id → List Ty → List ST → ST → Prop
  Bnd : List TypeBinding → List (Id × ST) → List Param → List ST → Prop
  Ext : ST → Prop
  Cap : ST → Prop
  Exp : Tm → List ST → ST → Prop
  Opaque : Prop := False
  Fn : List ST → ST → Value → Prop := fun _ _ _ => False
  Cls : Prop := True

/-- The type of `x` in a context. -/
def look : List (Id × ST) → Id → Option ST
  | [], _ => none
  | (y, T) :: Γ, x => if x = y then some T else look Γ x

/-- The functions of a program. -/
def funs : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- The type of the field `sel` among fields of types `Ts`. -/
def fieldT : List Param → List ST → Id → Option ST
  | .Param x _ :: fs, T :: Ts, sel => if x = sel then some T else fieldT fs Ts sel
  | _, _, _ => none

section
variable (D : Rules) (O : Oracle) (P : Program)

/-- The values of the sort `s` at `θ` are compared: it has no equivalence, and its constructors
have fields of shapes. -/
def CmpSort (s : Id) (θ : List Ty) : Prop := ∀ c, ctorSort P c = some s →
  sort_equality P c = none ∧ ∃ Ss, D.F c θ = some Ss ∧ D.FT c θ = some (Ss.map .sh)

/-- The sort `s` is a quotient by `g`, whose representations its constructors hold in the field
`sel`. -/
def RepSel (s sel g : Id) : Prop := ∀ c, ctorSort P c = some s → sort_equality P c = some g ∧
  ∃ k t, lookup_ctor (ctors P) c = .Ok (.Constructor k s [.Param sel t])

/-- The function `f`, called at `tps` in the type environment `tys`, takes arguments of the types
`Ts` and has results of the type `U`. -/
def SigAt (tys : List TypeBinding) (f : Id) (tps : List Ty) (Ts : List ST) (U : ST) : Prop :=
  ∃ g tparams params ptypes r body,
    lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body) ∧
      (D.Body f (bind_types tparams tps tys) Ts U ∨ D.Law f (bind_types tparams tps tys) Ts U)

/-- The invariant of the sort of `c`, if it has one, takes values of the type `T`. -/
def InvOk (tys : List TypeBinding) (c : Id) (tps : List Ty) (T : ST) : Prop :=
  ∀ k s fs n tparams inv eq, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
    lookup_sort (sorts P) s = .Ok (.Sort n tparams (some inv) eq) →
      ∃ U, SigAt D P tys inv tps [T] U ∧ U.Truthy

/-- The free variables of `e` have types in the context that closures and propositions may
capture. -/
def Captures (Γ : List (Id × ST)) (e : Expr) : Prop :=
  ∀ x, occurs_free x e = true → ∃ T U, look Γ x = some T ∧ T.Proj U ∧ D.Cap U

/-- The expression has the type, in the type environment `tys` and a context: see the
introduction. -/
inductive J (tys : List TypeBinding) : List (Id × ST) → Expr → ST → Prop where
  | var {Γ x T U} : look Γ x = some T → T.Proj U → J tys Γ (.Variable x) U
  | lit {Γ e k} : litKind e = some k → J tys Γ e (.sh (.base k))
  | err {Γ T} : J tys Γ .Error T
  | let_ {Γ x a b T U} : J tys Γ a T → J tys ((x, T) :: Γ) b U → J tys Γ (.Let x a b) U
  | ite {Γ c a b T} : J tys Γ c .bool → J tys Γ a T → J tys Γ b T → J tys Γ (.IfExpr c a b) T
  | assume {Γ p b T} : J tys Γ p .bool → J tys Γ b T → J tys Γ (.Assume p b) T
  | and {Γ es} : (∀ e ∈ es, J tys Γ e .bool) → J tys Γ (.And es) .bool
  | or {Γ es} : (∀ e ∈ es, J tys Γ e .bool) → J tys Γ (.Or es) .bool
  | implies {Γ a b} : J tys Γ a .bool → J tys Γ b .bool → J tys Γ (.Implies a b) .bool
  | op1 {Γ op f a k} : SOp1 op f → J tys Γ a (.sh (.base k)) → J tys Γ (op a) (.sh (.base (f k)))
  | op2 {Γ op f a b k l} : SOp2 op f → J tys Γ a (.sh (.base k)) → J tys Γ b (.sh (.base l)) →
      J tys Γ (op a b) (.sh (.base (f k l)))
  | op3 {Γ op a b c k l m r} : SOp3 op r → J tys Γ a (.sh (.base k)) → J tys Γ b (.sh (.base l)) →
      J tys Γ c (.sh (.base m)) → J tys Γ (op a b c) (.sh (.base (r k l m)))
  | fma {Γ r a b c i k l m} : J tys Γ r (.sh (.base i)) → J tys Γ a (.sh (.base k)) →
      J tys Γ b (.sh (.base l)) → J tys Γ c (.sh (.base m)) →
        J tys Γ (.FPFMA r a b c) (.sh (.base k))
  | eq {Γ a b S} : J tys Γ a (.sh S) → J tys Γ b (.sh S) → J tys Γ (.Equals a b) .bool
  -- tuples
  | tuple {Γ es Ts} : es.length = Ts.length → (∀ p ∈ es.zip Ts, J tys Γ p.1 p.2) →
      J tys Γ (.Tuple es) (.tup Ts)
  | proj {Γ t Ts i T} : J tys Γ t (.tup Ts) → 1 ≤ i → Ts[(i - 1).toNat]? = some T →
      J tys Γ (.TupleSelect t i) T
  | tupS {Γ e Ss} : J tys Γ e (.tup (Ss.map .sh)) → J tys Γ e (.sh (.tuple Ss))
  | tupU {Γ e Ss} : J tys Γ e (.sh (.tuple Ss)) → J tys Γ e (.tup (Ss.map .sh))
  -- values of the sorts without an equivalence
  | ctor {Γ c tps es s Ts} : ctorSort P c = some s → sort_equality P c = none →
      D.FT c (tag O tys tps) = some Ts → es.length = Ts.length →
      (∀ p ∈ es.zip Ts, J tys Γ p.1 p.2) →
      InvOk D P tys c tps (.raw s (tag O tys tps)) →
      J tys Γ (.ADT c tps es) (.adt s (tag O tys tps))
  | adtW {Γ e s θ} : J tys Γ e (.adt s θ) → J tys Γ e (.raw s θ)
  | isCtor {Γ e s θ c} : J tys Γ e (.raw s θ) → J tys Γ (.IsConstructor e c) .bool
  | field {Γ e s θ sel T} : J tys Γ e (.raw s θ) →
      (∀ c k fs Ts U, ctorSort P c = some s → lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
        D.FT c θ = some Ts → fieldT fs Ts sel = some U → U = T) → J tys Γ (.ADTSelector e sel) T
  | adtS {Γ e s θ} : J tys Γ e (.adt s θ) → CmpSort D P s θ → J tys Γ e (.sh (.adt s θ))
  | adtU {Γ e s θ} : J tys Γ e (.sh (.adt s θ)) → CmpSort D P s θ → J tys Γ e (.adt s θ)
  -- quotients
  | abs {Γ c tps e s g} : ctorSort P c = some s → sort_equality P c = some g →
      J tys Γ e (.rep g (tag O tys tps)) → InvOk D P tys c tps (.sh (.adt s (tag O tys tps))) →
      J tys Γ (.ADT c tps [e]) (.sh (.adt s (tag O tys tps)))
  | ctorR {Γ c tps es g Ts} : D.CLaw c (tag O tys tps) g Ts → es.length = Ts.length →
      (∀ p ∈ es.zip Ts, J tys Γ p.1 p.2) → InvOk D P tys c tps (.rep g (tag O tys tps)) →
      J tys Γ (.ADT c tps es) (.rep g (tag O tys tps))
  | same {Γ e g θ T} : J tys Γ e T → D.RepT g θ T → J tys Γ e (.rep g θ)
  | sel {Γ e s θ sel g} : J tys Γ e (.sh (.adt s θ)) → RepSel P s sel g →
      J tys Γ (.ADTSelector e sel) (.rep g θ)
  | read {Γ f tps e s θ sel g} : readFn P f = some sel → J tys Γ e (.sh (.adt s θ)) →
      RepSel P s sel g → J tys Γ (.FunctionInvocation f tps [e]) (.rep g θ)
  -- functions
  | lam {Γ ps b Ts U} : Captures D Γ (.Lambda ps b) → Ts.length = ps.length → J tys ((param_ids ps).zip Ts ++ Γ) b U →
      J tys Γ (.Lambda ps b) (.fn Ts U)
  | app {Γ f es Ts U} : ¬ D.Opaque → J tys Γ f (.fn Ts U) → es.length = Ts.length →
      (∀ p ∈ es.zip Ts, J tys Γ p.1 p.2) → J tys Γ (.Application f es) U
  | call {Γ f tps es Ts U} : SigAt D P tys f tps Ts U → es.length = Ts.length →
      (∀ p ∈ es.zip Ts, J tys Γ p.1 p.2) → J tys Γ (.FunctionInvocation f tps es) U
  | uninterp {Γ f tps es Ts U} : D.Int f (tag O tys tps) Ts U → es.length = Ts.length →
      (∀ p ∈ es.zip Ts, J tys Γ p.1 p.2) → J tys Γ (.UninterpretedCall f tps es) U
  -- instances of the templates that satisfy a law
  | exp {Γ t e es Ts U} : D.Exp t Ts U → t.proper = true → Inst O D.Con tys es [] t e →
      es.length = Ts.length → (∀ p ∈ es.zip Ts, J tys Γ p.1 p.2) → J tys Γ e U
  -- sets, bags and maps
  | setLit {Γ es t S} : (∀ e ∈ es, J tys Γ e (.sh S)) → (∀ u ∈ tag O tys [t], shapeT u = S) →
      J tys Γ (.FiniteSet es t) (.sh (.set S))
  | setAdd {Γ a b S} : J tys Γ a (.sh (.set S)) → J tys Γ b (.sh S) →
      J tys Γ (.SetAdd a b) (.sh (.set S))
  | setMem {Γ a b S} : J tys Γ a (.sh S) → J tys Γ b (.sh (.set S)) →
      J tys Γ (.ElementOfSet a b) .bool
  | setSub {Γ a b S} : J tys Γ a (.sh (.set S)) → J tys Γ b (.sh (.set S)) →
      J tys Γ (.SubsetOf a b) .bool
  | setInter {Γ a b S} : J tys Γ a (.sh (.set S)) → J tys Γ b (.sh (.set S)) →
      J tys Γ (.SetIntersection a b) (.sh (.set S))
  | setUnion {Γ a b S} : J tys Γ a (.sh (.set S)) → J tys Γ b (.sh (.set S)) →
      J tys Γ (.SetUnion a b) (.sh (.set S))
  | setDiff {Γ a b S} : J tys Γ a (.sh (.set S)) → J tys Γ b (.sh (.set S)) →
      J tys Γ (.SetDifference a b) (.sh (.set S))
  | bagLit {Γ es t S} : (∀ k v, ExprPair.ExprPair k v ∈ es → J tys Γ k (.sh S)) →
      (∀ k v, ExprPair.ExprPair k v ∈ es → J tys Γ v .int) →
      J tys Γ (.FiniteBag es t) (.sh (.bag S))
  | bagAdd {Γ a b S} : J tys Γ a (.sh (.bag S)) → J tys Γ b (.sh S) →
      J tys Γ (.BagAdd a b) (.sh (.bag S))
  | bagMul {Γ a b S} : J tys Γ a (.sh S) → J tys Γ b (.sh (.bag S)) →
      J tys Γ (.MultiplicityInBag a b) .int
  | bagInter {Γ a b S} : J tys Γ a (.sh (.bag S)) → J tys Γ b (.sh (.bag S)) →
      J tys Γ (.BagIntersection a b) (.sh (.bag S))
  | bagUnion {Γ a b S} : J tys Γ a (.sh (.bag S)) → J tys Γ b (.sh (.bag S)) →
      J tys Γ (.BagUnion a b) (.sh (.bag S))
  | bagDiff {Γ a b S} : J tys Γ a (.sh (.bag S)) → J tys Γ b (.sh (.bag S)) →
      J tys Γ (.BagDifference a b) (.sh (.bag S))
  | mapLit {Γ es d t u K V} : (∀ k v, ExprPair.ExprPair k v ∈ es → J tys Γ k (.sh K)) →
      (∀ k v, ExprPair.ExprPair k v ∈ es → J tys Γ v V) → J tys Γ d V → (tag O tys [t]).all (keyOkS K) = true →
      J tys Γ (.FiniteMap es d t u) (.map K V)
  | mapGet {Γ a b K V} : J tys Γ a (.map K V) → J tys Γ b (.sh K) → J tys Γ (.MapApply a b) V
  | mapPut {Γ a b c K V} : J tys Γ a (.map K V) → J tys Γ b (.sh K) → J tys Γ c V →
      J tys Γ (.MapUpdated a b c) (.map K V)
  | mapMerge {Γ a b c K V} : J tys Γ a (.sh (.set K)) → J tys Γ b (.map K V) →
      J tys Γ c (.map K V) → J tys Γ (.MapMerge a b c) (.map K V)
  | mapS {Γ e K W} : J tys Γ e (.map K (.sh W)) → J tys Γ e (.sh (.map (keyTy K) K W))
  | mapU {Γ e K W} : J tys Γ e (.sh (.map (keyTy K) K W)) → J tys Γ e (.map K (.sh W))
  -- propositions
  | all {Γ es} (T : Expr → ST) : Captures D Γ (.PropAnd es) → (∀ e ∈ es, (T e).Truthy) → (∀ e ∈ es, J tys Γ e (T e)) →
      J tys Γ (.PropAnd es) .prop
  | any {Γ es} (T : Expr → ST) : Captures D Γ (.PropOr es) → (∀ e ∈ es, (T e).Truthy) → (∀ e ∈ es, J tys Γ e (T e)) →
      J tys Γ (.PropOr es) .prop
  | pimp {Γ a b T U} : Captures D Γ (.PropImplies a b) → T.Truthy → U.Truthy → J tys Γ a T → J tys Γ b U →
      J tys Γ (.PropImplies a b) .prop
  | pnot {Γ a T} : Captures D Γ (.PropNot a) → T.Truthy → J tys Γ a T → J tys Γ (.PropNot a) .prop
  | peq {Γ a b T U} : Captures D Γ (.PropEquals a b) → T.Truthy → U.Truthy → J tys Γ a T → J tys Γ b U →
      J tys Γ (.PropEquals a b) .prop
  | pif {Γ c a b T U V} : Captures D Γ (.PropIf c a b) → T.Truthy → U.Truthy → V.Truthy → J tys Γ c T → J tys Γ a U →
      J tys Γ b V → J tys Γ (.PropIf c a b) .prop
  | ext {Γ a b T} : Captures D Γ (.ExtEquals a b) → D.Ext T → J tys Γ a T → J tys Γ b T → J tys Γ (.ExtEquals a b) .prop
  | forall_ {Γ ps b Ts U} : Captures D Γ (.Forall ps b) → D.Bnd tys Γ ps Ts → Ts.length = ps.length → U.Truthy →
      J tys ((param_ids ps).zip Ts ++ Γ) b U → J tys Γ (.Forall ps b) .prop
  | passume {Γ p b T U} : T.Truthy → J tys Γ p T → J tys Γ b U → J tys Γ (.PropAssume p b) U

variable (Rep : Id → List Ty → Value → Prop) (Te : List TypeBinding → List TypeBinding → Prop)

/-- Two representations that the equivalence `f` holds of. -/
def RepR (f : Id) (θ : List Ty) (x y : Value) : Prop :=
  Rep f θ x ∧ Rep f θ y ∧ ∃ n, call O P false n f θ [] [x, y] = .Ok (.BoolV true)

/-- Two values that an expression of the type can't tell apart. `Te` relates the type environments
of closures and propositions. -/
inductive R : ST → Value → Value → Prop where
  | sh {S a b} : Alike O P D.F Rep S a b → R (.sh S) a b
  | tup {Ts xs ys} : xs.length = Ts.length → ys.length = Ts.length →
      (∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a → ys[i]? = some b → R T a b) →
      R (.tup Ts) (.TupleV xs) (.TupleV ys)
  | adt {s c θ Ts xs ys} : ctorSort P c = some s → sort_equality P c = none → D.FT c θ = some Ts →
      xs.length = Ts.length → ys.length = Ts.length →
      (∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a → ys[i]? = some b → R T a b) →
      Valid O P c θ xs → Valid O P c θ ys → R (.adt s θ) (.ADTV c θ xs) (.ADTV c θ ys)
  | raw {s c θ Ts xs ys} : ctorSort P c = some s → sort_equality P c = none → D.FT c θ = some Ts →
      xs.length = Ts.length → ys.length = Ts.length →
      (∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a → ys[i]? = some b → R T a b) →
      R (.raw s θ) (.ADTV c θ xs) (.ADTV c θ ys)
  | map {K V t u t' u' xs ys d d'} (l r : Value → Value) :
      (∀ k v, MapEntry.MapEntry k v ∈ xs → Good O P D.F Rep K k ∧ KeyTyped P (keyTy K) k) →
      (∀ k v, MapEntry.MapEntry k v ∈ ys → Good O P D.F Rep K k ∧ KeyTyped P (keyTy K) k) →
      (∀ k v, MapEntry.MapEntry k v ∈ xs → R V v (l v)) →
      (∀ k v, MapEntry.MapEntry k v ∈ ys → R V (r v) v) →
      (¬ Cov (eqB O P) (progKeyN P (keyTy K)) xs ys → R V d d') → R V d (l d) → R V (r d') d' →
      (∀ k, KeyH O P D.F Rep (keyTy K) K k →
        R V (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k d' ys)) →
      CountIs P t (progKeyN P (keyTy K)) → CountIs P t' (progKeyN P (keyTy K)) →
      R (.map K V) (.MapV t u xs d) (.MapV t' u' ys d')
  | clo {ps b tys tys' vs vs' Ts U} (Γ : List (Id × ST)) (τ : Nat → ST) :
      Ts.length = ps.length → J D O P tys ((param_ids ps).zip Ts ++ Γ) b U → Te tys tys' →
      vs.map Canon.key = vs'.map Canon.key →
      (∀ (i : Nat) x y v w, vs[i]? = some (.Binding x v) → vs'[i]? = some (.Binding y w) →
        v ≠ w → D.Cap (τ i)) →
      (∀ (i : Nat) x y v w, vs[i]? = some (.Binding x v) → vs'[i]? = some (.Binding y w) →
        v ≠ w → R (τ i) v w) →
      (∀ x T v w, look Γ x = some T → lookup_var vs x = .Ok v → lookup_var vs' x = .Ok w →
        R T v w) →
      R (.fn Ts U) (.ClosureV ps b (.Env tys vs)) (.ClosureV ps b (.Env tys' vs'))
  | opq {Ts U v} : D.Opaque ∨ D.Fn Ts U v → R (.fn Ts U) v v
  | prop {e tys tys' vs vs'} (Γ : List (Id × ST)) (τ : Nat → ST) :
      J D O P tys Γ e .prop → Te tys tys' →
      vs.map Canon.key = vs'.map Canon.key →
      (∀ (i : Nat) x y v w, vs[i]? = some (.Binding x v) → vs'[i]? = some (.Binding y w) →
        v ≠ w → D.Cap (τ i)) →
      (∀ (i : Nat) x y v w, vs[i]? = some (.Binding x v) → vs'[i]? = some (.Binding y w) →
        v ≠ w → R (τ i) v w) →
      (∀ x T v w, look Γ x = some T → lookup_var vs x = .Ok v → lookup_var vs' x = .Ok w →
        R T v w) →
      R .prop (.PropV e (.Env tys vs)) (.PropV e (.Env tys' vs'))
  | rep {f θ x y} : RepR O P Rep f θ x y → R (.rep f θ) x y
  | both {T U a b} : R T a b → R U a b → R (.both T U) a b

/-- `R` position by position. -/
inductive RL : List ST → List Value → List Value → Prop where
  | nil : RL [] [] []
  | cons {T Ts a b as bs} : R D O P Rep Te T a b → RL Ts as bs → RL (T :: Ts) (a :: as) (b :: bs)

/-- Two lists of bindings of the same variables. -/
def BindR : List Binding → List Binding → Prop :=
  List.Forall₂ fun b b' => ∃ x v w, b = .Binding x v ∧ b' = .Binding x w

/-- The variables of `Γ` have related values in two environments that bind the same variables. -/
def EnvR (Γ : List (Id × ST)) (vs vs' : List Binding) : Prop :=
  BindR vs vs' ∧ ∀ x T v w, look Γ x = some T → lookup_var vs x = .Ok v →
    lookup_var vs' x = .Ok w → R D O P Rep Te T v w

end

end Inox.Quotient
