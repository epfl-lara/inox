/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Data
public import Inox.NoReal
public import Inox.ExprEq
public import Inox.Bits
public import Inox.Relative
public import Inox.FMono
public import Inox.BoolFacts
public import Cpc.Proofs.TypePreservation.Helpers
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

theorem fragTy_wf_arrow : ∀ {ps : List (native_String × SmtType)} {R : SmtType},
    (∀ p ∈ ps, __smtx_type_wf_component p.2 = true) → __smtx_type_wf R = true →
    __smtx_type_wf (arrow ps R) = true
  | [], _, _, hR => hR
  | p :: ps, _, h, hR => by
    simp only [arrow, __smtx_type_wf, native_and, Bool.and_eq_true]
    exact ⟨h p (.head _), fragTy_wf_arrow (fun q hq => h q (.tail _ hq)) hR⟩

/-! ## The functions of the program -/

/-- A function of the program, with the types of its parameters and of its result. -/
structure Sig where
  name : Id
  params : List (Id × Ty)
  ret : Ty
  /-- Whether the applications of the function values of a type call it: its first parameter is
  then the function value, and the others the arguments. -/
  app : Bool := false
  /-- Whether it says where the applications of the function values of a type fail: its first
  parameter is then the function value, the others the arguments, and it is true where the
  application has no value. -/
  fail : Bool := false
  /-- Whether it says where the applications of the codes of the function values of a type fail
  (`FnHints.codeFails`): a function of Booleans that the graph answers, true where the function
  that applies these codes has none. The reading `QH` reads the expressions that call it
  (`hasFnEq`), as the disjunction of an instance of a quantifier and of where it fails has no
  value where the application has none, though it holds. Nothing else depends on it. -/
  codeFail : Bool := false
  /-- Whether it orders the function values of a type, which lambdas capture: its parameter is
  then a function value, and its result an integer, a rank of the code of the value (`OrdOk`). -/
  ord : Bool := false
  /-- Whether it is a predicate: its body is a proposition, so that its calls evaluate to
  propositions, and the model has, at its arguments, whether the proposition holds. -/
  prop : Bool := false
  /-- Whether its calls to values of the types of its parameters never get stuck (`SafeSigs`): they
  give a value or run out of fuel. -/
  safe : Bool := false
  /-- The function that it says of where its calls have no value (`CallFails`), if any: it is then a
  function of Booleans of the same parameters, whose own calls have no value. -/
  noVal : Option Id := none

/-- The parameters `ps`, as the constants that stand for them. -/
def ptys (D : List Data) (ps : List (Id × Ty)) : List (native_String × SmtType) :=
  ps.map fun p => (nm p.1, trT D p.2)

/-- The function of the model that `s` is: the constant named after it, of the function sort from
the sorts of its parameters to that of its result. -/
def Sig.toDef (D : List Data) (s : Sig) : Def where
  name := nm s.name
  ty := arrow (ptys D s.params) (trT D s.ret)
  params := ptys D s.params
  ret := trT D s.ret

theorem tysBeq_eq : ∀ (a b : List Ty), tysBeq a b = true → a = b
  | [], [], _ => rfl
  | t :: ts, t' :: ts', h => by
    simp only [tysBeq, Bool.and_eq_true] at h; rw [tyBeq_eq t t' h.1, tysBeq_eq ts ts' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tysBeq] at h

/-- The applications of the function values of the type of functions from `As` to `B` call `s`:
its first parameter is the function value, and the others the arguments. -/
def IsApp (s : Sig) (As : List Ty) (B : Ty) : Prop :=
  s.app = true ∧ s.params.map Prod.snd = .FunctionType As B :: As ∧ s.ret = B

/-- The function that the applications of the function values from `As` to `B` call. -/
def findApp (S : List Sig) (As : List Ty) (B : Ty) : Option Sig :=
  S.find? fun s =>
    s.app && tysBeq (s.params.map Prod.snd) (.FunctionType As B :: As) && tyBeq s.ret B

/-- The types of functions whose values the bridge compares: those that a dispatcher of `S`
applies, whose typing says how the semantics compares them (`AppSig`). -/
def FunEq (S : List Sig) (T : Ty) : Prop :=
  ∃ As B, T = .FunctionType As B ∧ (findApp S As B).isSome

theorem findApp_spec {S : List Sig} {As : List Ty} {B : Ty} {s : Sig}
    (h : findApp S As B = some s) : s ∈ S ∧ IsApp s As B := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1.1, tysBeq_eq _ _ hp.1.2, tyBeq_eq _ _ hp.2⟩

/-- The signature of the function `f`. -/
def findSig (S : List Sig) (f : Id) : Option Sig := S.find? (·.name == f)

/-- The signatures `S` are of types of the fragment, and of functions of distinct names. -/
structure SigOk (D : List Data) (S : List Sig) : Prop where
  /-- The datatypes are as the bridge asks. -/
  data : DataOk D
  params : ∀ s ∈ S, ∀ p ∈ s.params, FragTy D p.2
  ret : ∀ s ∈ S, FragTy D s.ret
  nodup : (S.map Sig.name).Nodup
  /-- The parameters of a function have distinct names. -/
  pnodup : ∀ s ∈ S, (s.params.map Prod.fst).Nodup
  /-- No parameter is named after a function. -/
  fresh : ∀ s ∈ S, ∀ p ∈ s.params, ∀ s' ∈ S, p.1 ≠ s'.name

theorem findSig_spec {S : List Sig} {f : Id} {s : Sig} (h : findSig S f = some s) :
    s ∈ S ∧ s.name = f := by
  have hp := List.find?_some h
  simp only [beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp⟩

/-! ## The fragment and its typing -/

mutual
/-- The types that a quantifier may range over, and the fields of the datatypes that it may range
over: integers, Booleans, datatypes and tuples of these. -/
def simpleTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType _ args => args.isEmpty
  | .TupleType Ts => simpleTyL Ts
  | _ => false

/-- The types `Ts` are of `simpleTy`. -/
def simpleTyL : List Ty → Bool
  | [] => true
  | T :: Ts => simpleTy T && simpleTyL Ts
end

mutual
/-- The types of the fields of the datatypes that a quantifier may range over: integers,
Booleans, strings, reals, bit vectors of positive widths, datatypes named in `ns`, and tuples,
sets and maps of these, nested. -/
def fieldTyN (ns : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .StringType | .RealType => true
  | .BVType _ w => decide (0 < w)
  | .ADTType s args => args.isEmpty && ns.contains s
  | .TupleType Ts => fieldTyNL ns Ts
  | .SetType A => fieldTyN ns A
  | .MapType A B => fieldTyN ns A && fieldTyN ns B
  | _ => false

/-- The types `Ts` are of `fieldTyN ns`. -/
def fieldTyNL (ns : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => fieldTyN ns T && fieldTyNL ns Ts
end

theorem fieldTyNL_mem {ns : List Id} :
    ∀ {Ts : List Ty}, fieldTyNL ns Ts = true → ∀ T ∈ Ts, fieldTyN ns T = true
  | [], _, _, h => by cases h
  | U :: Us, h, T, hT => by
    simp only [fieldTyNL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hT with rfl | hT
    · exact h.1
    · exact fieldTyNL_mem h.2 T hT

/-- The fields of the datatypes of `D` named in `ns` are of the types of `fieldTyN ns`: the
datatypes of `ns` are closed under their fields, whatever the other datatypes of `D`. -/
def fieldDataN (ns : List Id) (D : List Data) : Bool :=
  D.all fun d => !ns.contains d.name || d.ctors.all fun c => c.2.all fun f => fieldTyN ns f.2

theorem fieldTyN_field {ns : List Id} {D : List Data} (h : fieldDataN ns D = true) {d : Data}
    (hd : d ∈ D) (hn : ns.contains d.name = true) {c : Id × List (Id × Ty)} (hc : c ∈ d.ctors)
    {f : Id × Ty} (hf : f ∈ c.2) : fieldTyN ns f.2 = true := by
  simp only [fieldDataN, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h d hd with h | h
  · rw [hn] at h; cases h
  · exact h c hc f hf

/-- The types of the parameters of quantifiers and of the elements of their sets, other than the
primitive types: a datatype named in `ns`, or a tuple whose components are of `fieldTyN ns`. -/
def qTopN (ns : List Id) : Ty → Bool
  | .ADTType s args => args.isEmpty && ns.contains s
  | .TupleType Ts => fieldTyNL ns Ts
  | _ => false

theorem fieldTyN_of_top {ns : List Id} {T : Ty} (h : qTopN ns T = true) : fieldTyN ns T = true := by
  cases T <;> simp_all [qTopN, fieldTyN]

/-- The datatypes of `D` that `fieldDataN` can close over: starting from all of them, those
some of whose fields are not of `fieldTyN` of the current names are dropped, as many times as
`D` has datatypes. `fieldDataN` checks the result, so it needn't be the largest such set. -/
def fieldNames (D : List Data) : List Id :=
  (List.range (D.length + 1)).foldl (fun ns _ =>
    (D.filter fun d => ns.contains d.name &&
      d.ctors.all fun c => c.2.all fun f => fieldTyN ns f.2).map Data.name) (D.map Data.name)

/-- The types of the parameters of quantifiers and of the elements of their sets: an integer, a
Boolean, a bit vector, a string, or a type of `qTopN ns` (a datatype, or a tuple of types of
`fieldTyN ns`) for names `ns` closed under the fields of their datatypes (`fieldDataN`). The other datatypes of `D` may have fields of any type. -/
def QBaseTy (D : List Data) (T : Ty) : Prop :=
  T = .IntegerType ∨ T = .BooleanType ∨ (∃ sg w, T = .BVType sg w) ∨ T = .StringType ∨
    (∃ ns, qTopN ns T = true ∧ fieldDataN ns D = true)

/-- Whether the typing of the values of `T` reads no constructor of a datatype, so that the
refinements of the fields of a program's constructors don't change it: `T` is built from the
primitive types with sets and maps. -/
def dataFree : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | .SetType A => dataFree A
  | .MapType A B => dataFree A && dataFree B
  | _ => false

/-- The integers, the Booleans and the bit-vectors, whose values the typing of a program reads off
their kind. -/
def QPrimTy (T : Ty) : Prop :=
  T = .IntegerType ∨ T = .BooleanType ∨ (∃ sg w, T = .BVType sg w) ∨ T = .StringType

theorem QPrimTy.base {D : List Data} {T : Ty} (h : QPrimTy T) : QBaseTy D T := by
  rcases h with rfl | rfl | ⟨sg, w, rfl⟩ | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨sg, w, rfl⟩))
  · exact .inr (.inr (.inr (.inl rfl)))

/-- The types of `QBaseTy` whose typing reads no constructor are of `QPrimTy`. -/
theorem QBaseTy.prim {D : List Data} {T : Ty} (hb : QBaseTy D T) (hf : dataFree T = true) :
    QPrimTy T := by
  rcases hb with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨ns, hs, -⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨sg, w, rfl⟩))
  · exact .inr (.inr (.inr rfl))
  · cases T <;> simp_all [qTopN, dataFree]

/-- The types of the parameters of quantifiers: the types of `QBaseTy`, and the sets of such
types, nested to any depth. -/
inductive QBindTy (D : List Data) : Ty → Prop
  | base {T : Ty} : QBaseTy D T → QBindTy D T
  | set {A : Ty} : QBindTy D A → QBindTy D (.SetType A)
  | map {A B : Ty} : QBindTy D A → QBindTy D B → QBindTy D (.MapType A B)
  /-- The reals: Inox's are fractions, and an SMT real needn't be one, so a quantifier over the
  reals holds only at its instances at fractions (`NoReal` where it must hold at every SMT value). -/
  | real : QBindTy D .RealType

theorem dtNoReal_lookup (s : native_String) :
    ∀ {dd : SmtDatatypeDecl}, ddNoReal dd = true → dtNoReal (__smtx_dd_lookup s dd) = true
  | .nil, _ => by simp [__smtx_dd_lookup, dtNoReal]
  | .cons s2 d dd, h => by
    simp only [ddNoReal, Bool.and_eq_true] at h
    simp only [__smtx_dd_lookup, native_ite]
    split
    · exact h.1
    · exact dtNoReal_lookup s h.2

theorem dtcNoReal_resolve {dd : SmtDatatypeDecl} (hdd : ddNoReal dd = true) :
    ∀ {c : SmtDatatypeCons}, dtcNoReal c = true → dtcNoReal (__smtx_dtc_resolve c dd) = true
  | .unit, _ => by simp [__smtx_dtc_resolve, dtcNoReal]
  | .cons T c, h => by
    simp only [dtcNoReal, Bool.and_eq_true] at h
    cases T with
    | TypeRef _ =>
      simp only [__smtx_dtc_resolve, dtcNoReal, smtNoReal, Bool.and_eq_true]
      exact ⟨hdd, dtcNoReal_resolve hdd h.2⟩
    | _ =>
      simp only [__smtx_dtc_resolve, dtcNoReal, Bool.and_eq_true]
      exact ⟨h.1, dtcNoReal_resolve hdd h.2⟩

theorem dtNoReal_resolve {dd : SmtDatatypeDecl} (hdd : ddNoReal dd = true) :
    ∀ {d : SmtDatatype}, dtNoReal d = true → dtNoReal (__smtx_dt_resolve d dd) = true
  | .null, _ => by simp [__smtx_dt_resolve, dtNoReal]
  | .sum c d, h => by
    simp only [dtNoReal, Bool.and_eq_true] at h
    simp only [__smtx_dt_resolve, dtNoReal, Bool.and_eq_true]
    exact ⟨dtcNoReal_resolve hdd h.1, dtNoReal_resolve hdd h.2⟩

theorem consFields_noReal : ∀ {c : SmtDatatypeCons}, dtcNoReal c = true →
    ∀ T ∈ consFields c, smtNoReal T = true
  | .unit, _, _, hT => by simp [consFields] at hT
  | .cons U c, h, T, hT => by
    simp only [dtcNoReal, Bool.and_eq_true] at h
    simp only [consFields, List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact h.1
    · exact consFields_noReal h.2 T hT

theorem ctorFields_noReal : ∀ {d : SmtDatatype}, dtNoReal d = true → ∀ {i : Nat} {Fs : List SmtType},
    ctorFields d i = some Fs → ∀ T ∈ Fs, smtNoReal T = true
  | .null, _, _, _, h => by simp [ctorFields] at h
  | .sum c d, hd, 0, Fs, h => by
    simp only [dtNoReal, Bool.and_eq_true] at hd
    simp only [ctorFields, Option.some.injEq] at h
    subst h
    exact consFields_noReal hd.1
  | .sum c d, hd, i + 1, Fs, h => by
    simp only [dtNoReal, Bool.and_eq_true] at hd
    simp only [ctorFields] at h
    exact ctorFields_noReal hd.2 h

/-- The sorts of the fields of the constructors of a datatype without reals, once resolved, have
none. -/
theorem fields_noReal {s : native_String} {dd : SmtDatatypeDecl}
    (h : smtNoReal (.Datatype s dd) = true) {i : Nat} {Fs : List SmtType}
    (hF : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) i = some Fs) :
    ∀ T ∈ Fs, smtNoReal T = true := by
  simp only [smtNoReal] at h
  exact ctorFields_noReal (dtNoReal_resolve h (dtNoReal_lookup s h)) hF

/-- What a quantifier asks of its parameter: of a type of `QBindTy`, not named after a function, with
a name that Logos doesn't reserve. -/
structure QBinder (D : List Data) (S : List Sig) (x : Id) (T : Ty) : Prop where
  ty : FragTy D T
  data : QBindTy D T
  fresh : ∀ s ∈ S, x ≠ s.name
  unreserved : Unreserved (nm x)

/-- The type of the values of a type of maps. -/
def _root_.Inox.Semantics.Ty.valTy : Ty → Ty
  | .MapType _ B => B
  | _ => .UnitType

/-- The type of the results of the functions of a type of functions. -/
def _root_.Inox.Semantics.Ty.res : Ty → Ty
  | .FunctionType _ B => B
  | _ => .UnitType

/-- The type of the component of index `i`, from one, of a type of tuples. -/
def _root_.Inox.Semantics.Ty.comp : Ty → Int → Ty
  | .TupleType Ts, i => (Ts[(i - 1).toNat]?).getD .UnitType
  | _, _ => .UnitType

mutual
/-- The type of the expression `e` of the fragment: the type of a tuple chooses the datatype of
its term, and that of a component the operators of the terms over it. -/
def tyE (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Ty
  | .Variable x => (Γ.lookup x).getD .UnitType
  | .IntegerLiteral _ | .BVToInt _ | .StringLength _ => .IntegerType
  | .IntToBV w s _ => .BVType s w
  | .StringLiteral _ | .StringConcat _ _ | .SubString _ _ _ => .StringType
  | .BooleanLiteral _ | .And _ | .Or _ | .Not _ | .Implies _ _ | .Equals _ _ | .LessThan _ _
  | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _ | .IsConstructor _ _
  | .ElementOfSet _ _ | .SubsetOf _ _ | .Forall _ _ => .BooleanType
  | .BVLiteral s w _ => .BVType s w
  | .FractionLiteral _ _ => .RealType
  | .IfExpr _ a _ => tyE D S Γ a
  | .Plus a _ | .Minus a _ | .Times a _ | .Division a _ | .Remainder a _ | .Modulo a _
  | .UMinus a | .BVNot a | .BVAnd a _ | .BVOr a _ | .BVXor a _ | .BVShiftLeft a _
  | .BVAShiftRight a _ | .BVLShiftRight a _ => tyE D S Γ a
  | .BVUnsignedToSigned a =>
    match tyE D S Γ a with
    | .BVType _ w => .BVType true w
    | _ => .UnitType
  | .BVSignedToUnsigned a =>
    match tyE D S Γ a with
    | .BVType _ w => .BVType false w
    | _ => .UnitType
  | .BVNarrowingCast a v | .BVWideningCast a v =>
    match tyE D S Γ a with
    | .BVType s _ => .BVType s v
    | _ => .UnitType
  | .FunctionInvocation f _ _ =>
    match findSig S f with
    | some s => s.ret
    | none => .UnitType
  | .Assume _ b | .PropAssume _ b => tyE D S Γ b
  | .Let x v b => tyE D S ((x, tyE D S Γ v) :: Γ) b
  | .ADT c _ _ =>
    match findCtor D c with
    | some (d, _, _) => .ADTType d.name []
    | none => .UnitType
  | .ADTSelector _ x =>
    match findSel D x with
    | some (_, _, _, T) => T
    | none => .UnitType
  | .FiniteSet _ A => .SetType A
  | .SetAdd s _ | .SetUnion s _ | .SetIntersection s _ | .SetDifference s _ => tyE D S Γ s
  | .MapApply m _ => (tyE D S Γ m).valTy
  | .MapUpdated m _ _ => tyE D S Γ m
  | .Tuple es => .TupleType (tyEs D S Γ es)
  | .Application f _ => (tyE D S Γ f).res
  | .TupleSelect e i => (tyE D S Γ e).comp i
  | _ => .UnitType

/-- The types of the expressions `es`. -/
def tyEs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → List Ty
  | [] => []
  | e :: es => tyE D S Γ e :: tyEs D S Γ es
end

/-- The number that a literal stands for in the comparisons of values of the type `T` with zero:
one of the integers, or the zero of the reals. -/
def litAt : Ty → Expr → Option Int
  | .IntegerType, .IntegerLiteral k => some k
  | .RealType, .FractionLiteral 0 d => if d = 0 then none else some 0
  | _, _ => none

/-- The comparison `f` of `x` and `y` with a literal would not have the value `r` if the operand
`b` that it compares were zero. -/
def cmpRefutes (T : Ty) (b : Expr) (f : Int → Int → Bool) (x y : Expr) (r : Bool) : Bool :=
  (exprBeq x b && (litAt T y).any fun k => f 0 k != r) ||
    (exprBeq y b && (litAt T x).any fun k => f k 0 != r)

/-- The expression `φ` would not have the value `r` if `b`, of type `T`, were zero. -/
def refutesZero (T : Ty) (b : Expr) : Expr → Bool → Bool
  | .Equals x y, r => cmpRefutes T b (fun i j => decide (i = j)) x y r
  | .LessThan x y, r => cmpRefutes T b (fun i j => decide (i < j)) x y r
  | .GreaterThan x y, r => cmpRefutes T b (fun i j => decide (j < i)) x y r
  | .LessEquals x y, r => cmpRefutes T b (fun i j => decide (i ≤ j)) x y r
  | .GreaterEquals x y, r => cmpRefutes T b (fun i j => decide (j ≤ i)) x y r
  | _, _ => false

/-- A literal of a number other than zero. -/
def litNonzero : Expr → Bool
  | .IntegerLiteral k => decide (k ≠ 0)
  | .FractionLiteral k _ => decide (k ≠ 0)
  | _ => false

/-- The divisor `b` of type `T` isn't zero where the facts `Φ` hold: it is a literal, or one of the
facts says so. The operations on bit vectors have results on zero. -/
def nonzero (T : Ty) (Φ : List (Expr × Bool)) (b : Expr) : Bool :=
  match T with
  | .BVType _ _ => true
  | _ => litNonzero b || Φ.any fun p => refutesZero T b p.1 p.2

/-- The facts `Φ` say that the value of `a` is not one of the constructor `c`. -/
def refutesCtor (Φ : List (Expr × Bool)) (a : Expr) (c : Id) : Bool :=
  Φ.any fun
    | (.IsConstructor a' c', b) => exprBeq a' a && b == decide (c' ≠ c)
    | _ => false

/-- The value of `a` has the field `x` where the facts `Φ` hold: they leave no other constructor
of the datatype than the one of the field. -/
def selSafe (D : List Data) (Φ : List (Expr × Bool)) (a : Expr) (x : Id) : Bool :=
  match findSel D x with
  | some (d, i, _, _) => (List.range d.ctors.length).all fun k => k == i ||
      (match d.ctors[k]? with
        | some c => refutesCtor Φ a c.1
        | none => false)
  | none => false

/-- What says of an operation of an expression that it doesn't get stuck where the facts hold and its
operands don't get stuck, given the types of the variables. -/
abbrev Risks := List (Expr × Bool) → List (Id × Ty) → Expr → Bool

mutual
/-- Whether an expression of the fragment is known not to get stuck (`noStuckP`) where the facts `Φ`
hold, which are those of the path to it: the conditions that it is under, and the operands before
it. It uses no quantifier; it divides by what isn't zero (`nonzero`), selects fields
of constructors that have them (`selSafe`), and assumes what is one of the facts; it uses equality
and the operations on sets only at the types whose values the semantics compares (`EqTy`, where
`tyE` gives the type of the operands in `Γ`), as the keys of maps are; and it calls only functions
that never get stuck (`Sig.safe`). Where it does none of these, `E` is to say that the operation
doesn't get stuck once its operands don't, as it is to of each application of a function value: `E`
is given the operation, and `(assume p true)` for an assumption `p`. A call may diverge, which is
not getting stuck. -/
def safeE (D : List Data) (S : List Sig) (E : Risks) :
    List (Expr × Bool) → List (Id × Ty) → Expr → Bool
  | _, _, .Variable _ | _, _, .IntegerLiteral _ | _, _, .BooleanLiteral _ | _, _, .BVLiteral _ _ _
  | _, _, .StringLiteral _ | _, _, .FractionLiteral _ _ => true
  | Φ, Γ, .Equals a b => safeE D S E Φ Γ a && safeE D S E Φ Γ b && eqTyCheck D (tyE D S Γ a)
  | Φ, Γ, .Plus a b | Φ, Γ, .Minus a b | Φ, Γ, .Times a b | Φ, Γ, .LessThan a b
  | Φ, Γ, .GreaterThan a b | Φ, Γ, .LessEquals a b | Φ, Γ, .GreaterEquals a b
  | Φ, Γ, .StringConcat a b | Φ, Γ, .BVAnd a b | Φ, Γ, .BVOr a b | Φ, Γ, .BVXor a b
  | Φ, Γ, .BVShiftLeft a b | Φ, Γ, .BVAShiftRight a b | Φ, Γ, .BVLShiftRight a b =>
    safeE D S E Φ Γ a && safeE D S E Φ Γ b
  | Φ, Γ, .Division a b => safeE D S E Φ Γ a && safeE D S E Φ Γ b &&
      (nonzero (tyE D S Γ a) Φ b || E Φ Γ (.Division a b))
  | Φ, Γ, .Remainder a b => safeE D S E Φ Γ a && safeE D S E Φ Γ b &&
      (nonzero (tyE D S Γ a) Φ b || E Φ Γ (.Remainder a b))
  | Φ, Γ, .Modulo a b => safeE D S E Φ Γ a && safeE D S E Φ Γ b &&
      (nonzero (tyE D S Γ a) Φ b || E Φ Γ (.Modulo a b))
  | Φ, Γ, .Application f es => safeE D S E Φ Γ f && safeAllE D S E Φ Γ es &&
      E Φ Γ (.Application f es)
  | Φ, Γ, .Implies a b => safeE D S E Φ Γ a && safeE D S E (boolFacts a true ++ Φ) Γ b
  | Φ, Γ, .IfExpr c a b =>
    safeE D S E Φ Γ c && safeE D S E (boolFacts c true ++ Φ) Γ a && safeE D S E (boolFacts c false ++ Φ) Γ b
  | Φ, Γ, .SubString c a b => safeE D S E Φ Γ c && safeE D S E Φ Γ a && safeE D S E Φ Γ b
  | Φ, Γ, .Not a | Φ, Γ, .UMinus a | Φ, Γ, .BVNot a | Φ, Γ, .StringLength a
  | Φ, Γ, .IsConstructor a _ | Φ, Γ, .TupleSelect a _ | Φ, Γ, .BVNarrowingCast a _
  | Φ, Γ, .BVWideningCast a _ | Φ, Γ, .BVUnsignedToSigned a | Φ, Γ, .BVSignedToUnsigned a
  | Φ, Γ, .BVToInt a | Φ, Γ, .IntToBV _ _ a => safeE D S E Φ Γ a
  | Φ, Γ, .ADTSelector a x => safeE D S E Φ Γ a &&
      (selSafe D Φ a x || E Φ Γ (.ADTSelector a x))
  | Φ, Γ, .Assume p b => safeE D S E Φ Γ p && safeE D S E (boolFacts p true ++ Φ) Γ b &&
      ((Φ.any fun q => exprBeq q.1 p && q.2) || E Φ Γ (.Assume p (.BooleanLiteral true)))
  | Φ, Γ, .And es => safeSeqE D S E true Φ Γ es
  | Φ, Γ, .Or es => safeSeqE D S E false Φ Γ es
  | Φ, Γ, .Tuple es | Φ, Γ, .ADT _ _ es => safeAllE D S E Φ Γ es
  | Φ, Γ, .Let x v b => safeE D S E Φ Γ v &&
      safeE D S (fun _ _ _ => false) (Φ.filter fun p => !occurs_free x p.1) ((x, tyE D S Γ v) :: Γ) b
  | Φ, Γ, .FunctionInvocation f tps es => safeAllE D S E Φ Γ es &&
      ((match findSig S f with | some s => s.safe | none => false) ||
        E Φ Γ (.FunctionInvocation f tps es))
  | Φ, Γ, .FiniteSet es _ => safeAllE D S E Φ Γ es && es.length ≤ 1
  | Φ, Γ, .ElementOfSet a s =>
    safeE D S E Φ Γ a && safeE D S E Φ Γ s && eqTyCheck D (tyE D S Γ a)
  | Φ, Γ, .SetAdd s a => safeE D S E Φ Γ s && safeE D S E Φ Γ a && eqTyCheck D (tyE D S Γ a)
  | Φ, Γ, .SubsetOf s u | Φ, Γ, .SetUnion s u | Φ, Γ, .SetIntersection s u
  | Φ, Γ, .SetDifference s u => safeE D S E Φ Γ s && safeE D S E Φ Γ u &&
      (match tyE D S Γ s with | .SetType A => eqTyCheck D A | _ => false)
  | Φ, Γ, .MapApply m k => safeE D S E Φ Γ m && safeE D S E Φ Γ k
  | Φ, Γ, .MapUpdated m k w => safeE D S E Φ Γ m && safeE D S E Φ Γ k && safeE D S E Φ Γ w
  | _, _, _ => false

/-- The operands of a conjunction (`r` is `true`) or of a disjunction (`false`), each evaluated
where those before it have the value `r`. -/
def safeSeqE (D : List Data) (S : List Sig) (E : Risks) (r : Bool) :
    List (Expr × Bool) → List (Id × Ty) → List Expr → Bool
  | _, _, [] => true
  | Φ, Γ, e :: es => safeE D S E Φ Γ e && safeSeqE D S E r (boolFacts e r ++ Φ) Γ es

/-- Each of the expressions. -/
def safeAllE (D : List Data) (S : List Sig) (E : Risks) :
    List (Expr × Bool) → List (Id × Ty) → List Expr → Bool
  | _, _, [] => true
  | Φ, Γ, e :: es => safeE D S E Φ Γ e && safeAllE D S E Φ Γ es
end

theorem safeAll_mem {D : List Data} {S : List Sig} {E : Risks} {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} :
    ∀ {es : List Expr}, safeAllE D S E Φ Γ es = true → ∀ e ∈ es, safeE D S E Φ Γ e = true
  | [], _, _, h => by cases h
  | _ :: _, hs, e, h => by
    simp only [safeAllE, Bool.and_eq_true] at hs
    rcases List.mem_cons.mp h with rfl | h
    · exact hs.1
    · exact safeAll_mem hs.2 e h

/-- `safeE` with nothing said of the operations that may get stuck. -/
def safeP (D : List Data) (S : List Sig) : List (Expr × Bool) → List (Id × Ty) → Expr → Bool :=
  safeE D S fun _ _ _ => false

/-- Whether an expression of the fragment is known not to get stuck (`noStuck`), wherever its
variables have values of their types. -/
def safeB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  safeP D S [] Γ e

/-- The variables and types of the parameters of a quantifier. -/
def paramPairs : List Param → List (Id × Ty)
  | [] => []
  | .Param x T :: ps => (x, T) :: paramPairs ps

/-- Whether the assumption `p` is a universal quantifier whose body is known not to get stuck
(`safeB`): one that is an assumption of the fragment (`HasTy.assumeAll`, `HasTy.assumeAlls`), whose
instances hold where evaluation goes through it. -/
def trackB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Forall ps q => safeB D S (paramPairs ps ++ Γ) q
  | _ => false

/-- `e` is an expression of type `T` of the fragment that the bridge covers, where the functions
have the signatures `S` and the variables the types `Γ`. -/
inductive HasTy (D : List Data) (S : List Sig) : List (Id × Ty) → Expr → Ty → Prop where
  | var {Γ : List (Id × Ty)} {x : Id} {T : Ty} : Γ.lookup x = some T → FragTy D T → HasTy D S Γ (.Variable x) T
  | int {Γ : List (Id × Ty)} (i : Int) : HasTy D S Γ (.IntegerLiteral i) .IntegerType
  | bool {Γ : List (Id × Ty)} (b : Bool) : HasTy D S Γ (.BooleanLiteral b) .BooleanType
  | ite {Γ : List (Id × Ty)} {c a b : Expr} {T : Ty} :
      HasTy D S Γ c .BooleanType → HasTy D S Γ a T → HasTy D S Γ b T →
      HasTy D S Γ (.IfExpr c a b) T
  | and {Γ : List (Id × Ty)} {es : List Expr} :
      (∀ e ∈ es, HasTy D S Γ e .BooleanType) → HasTy D S Γ (.And es) .BooleanType
  | or {Γ : List (Id × Ty)} {es : List Expr} :
      (∀ e ∈ es, HasTy D S Γ e .BooleanType) → HasTy D S Γ (.Or es) .BooleanType
  | not {Γ : List (Id × Ty)} {a : Expr} : HasTy D S Γ a .BooleanType → HasTy D S Γ (.Not a) .BooleanType
  | implies {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .BooleanType → HasTy D S Γ b .BooleanType →
      HasTy D S Γ (.Implies a b) .BooleanType
  | equals {Γ : List (Id × Ty)} {a b : Expr} {T : Ty} : HasTy D S Γ a T → HasTy D S Γ b T →
      EqTy D T ∨ FunEq S T ∨ (∃ A, T = .SetType A ∧ FunEq S A) →
      HasTy D S Γ (.Equals a b) .BooleanType
  | plus {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.Plus a b) .IntegerType
  | minus {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.Minus a b) .IntegerType
  | times {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.Times a b) .IntegerType
  | div {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.Division a b) .IntegerType
  | rem {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.Remainder a b) .IntegerType
  | mod {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.Modulo a b) .IntegerType
  | uminus {Γ : List (Id × Ty)} {a : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ (.UMinus a) .IntegerType
  | lt {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.LessThan a b) .BooleanType
  | gt {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.GreaterThan a b) .BooleanType
  | le {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.LessEquals a b) .BooleanType
  | ge {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .IntegerType → HasTy D S Γ b .IntegerType →
      HasTy D S Γ (.GreaterEquals a b) .BooleanType
  | bvLit {Γ : List (Id × Ty)} {s : Bool} {w x : Int} : 0 < w → 0 ≤ x → x < 2 ^ w.toNat →
      HasTy D S Γ (.BVLiteral s w x) (.BVType s w)
  | bvPlus {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.Plus a b) (.BVType s w)
  | bvMinus {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.Minus a b) (.BVType s w)
  | bvTimes {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.Times a b) (.BVType s w)
  | bvDiv {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType false w) → HasTy D S Γ b (.BVType false w) →
      HasTy D S Γ (.Division a b) (.BVType false w)
  | bvRem {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType false w) → HasTy D S Γ b (.BVType false w) →
      HasTy D S Γ (.Remainder a b) (.BVType false w)
  | bvNeg {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {w : Int} : HasTy D S Γ a (.BVType s w) →
      HasTy D S Γ (.UMinus a) (.BVType s w)
  | bvNot {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {w : Int} : HasTy D S Γ a (.BVType s w) →
      HasTy D S Γ (.BVNot a) (.BVType s w)
  | bvLt {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType false w) → HasTy D S Γ b (.BVType false w) →
      HasTy D S Γ (.LessThan a b) .BooleanType
  | bvGt {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType false w) → HasTy D S Γ b (.BVType false w) →
      HasTy D S Γ (.GreaterThan a b) .BooleanType
  | bvLe {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType false w) → HasTy D S Γ b (.BVType false w) →
      HasTy D S Γ (.LessEquals a b) .BooleanType
  | bvGe {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType false w) → HasTy D S Γ b (.BVType false w) →
      HasTy D S Γ (.GreaterEquals a b) .BooleanType
  | bvMod {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType false w) → HasTy D S Γ b (.BVType false w) →
      HasTy D S Γ (.Modulo a b) (.BVType false w)
  | sDiv {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType true w) → HasTy D S Γ b (.BVType true w) →
      HasTy D S Γ (.Division a b) (.BVType true w)
  | sRem {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType true w) → HasTy D S Γ b (.BVType true w) →
      HasTy D S Γ (.Remainder a b) (.BVType true w)
  | sMod {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType true w) → HasTy D S Γ b (.BVType true w) →
      HasTy D S Γ (.Modulo a b) (.BVType true w)
  | sLt {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType true w) → HasTy D S Γ b (.BVType true w) →
      HasTy D S Γ (.LessThan a b) .BooleanType
  | sGt {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType true w) → HasTy D S Γ b (.BVType true w) →
      HasTy D S Γ (.GreaterThan a b) .BooleanType
  | sLe {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType true w) → HasTy D S Γ b (.BVType true w) →
      HasTy D S Γ (.LessEquals a b) .BooleanType
  | sGe {Γ : List (Id × Ty)} {a b : Expr} {w : Int} :
      HasTy D S Γ a (.BVType true w) → HasTy D S Γ b (.BVType true w) →
      HasTy D S Γ (.GreaterEquals a b) .BooleanType
  | u2s {Γ : List (Id × Ty)} {a : Expr} {w : Int} : HasTy D S Γ a (.BVType false w) →
      HasTy D S Γ (.BVUnsignedToSigned a) (.BVType true w)
  | s2u {Γ : List (Id × Ty)} {a : Expr} {w : Int} : HasTy D S Γ a (.BVType true w) →
      HasTy D S Γ (.BVSignedToUnsigned a) (.BVType false w)
  | bvAnd {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.BVAnd a b) (.BVType s w)
  | bvOr {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.BVOr a b) (.BVType s w)
  | bvXor {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.BVXor a b) (.BVType s w)
  | bvShl {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.BVShiftLeft a b) (.BVType s w)
  | bvAShr {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.BVAShiftRight a b) (.BVType s w)
  | bvLShr {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {w : Int} :
      HasTy D S Γ a (.BVType s w) → HasTy D S Γ b (.BVType s w) →
      HasTy D S Γ (.BVLShiftRight a b) (.BVType s w)
  | narrow {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {w v : Int} : HasTy D S Γ a (.BVType s w) → 0 < v → v < w →
      HasTy D S Γ (.BVNarrowingCast a v) (.BVType s v)
  | widen {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {w v : Int} : HasTy D S Γ a (.BVType s w) → w < v →
      HasTy D S Γ (.BVWideningCast a v) (.BVType s v)
  | bv2int {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {w : Int} : HasTy D S Γ a (.BVType s w) →
      HasTy D S Γ (.BVToInt a) .IntegerType
  | int2bv {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {w : Int} : HasTy D S Γ a .IntegerType →
      0 < w → HasTy D S Γ (.IntToBV w s a) (.BVType s w)
  | strLit {Γ : List (Id × Ty)} {cs : List Int} : (∀ c ∈ cs, 0 ≤ c ∧ c < 196608) →
      HasTy D S Γ (.StringLiteral cs) .StringType
  | strConcat {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .StringType →
      HasTy D S Γ b .StringType → HasTy D S Γ (.StringConcat a b) .StringType
  | strLen {Γ : List (Id × Ty)} {a : Expr} : HasTy D S Γ a .StringType →
      HasTy D S Γ (.StringLength a) .IntegerType
  | substr {Γ : List (Id × Ty)} {a b c : Expr} : HasTy D S Γ a .StringType →
      HasTy D S Γ b .IntegerType → HasTy D S Γ c .IntegerType →
      HasTy D S Γ (.SubString a b c) .StringType
  | frac {Γ : List (Id × Ty)} {n d : Int} : d ≠ 0 → HasTy D S Γ (.FractionLiteral n d) .RealType
  | rPlus {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ b .RealType →
      HasTy D S Γ (.Plus a b) .RealType
  | rMinus {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ b .RealType →
      HasTy D S Γ (.Minus a b) .RealType
  | rTimes {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ b .RealType →
      HasTy D S Γ (.Times a b) .RealType
  | rDiv {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ b .RealType →
      HasTy D S Γ (.Division a b) .RealType
  | rNeg {Γ : List (Id × Ty)} {a : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ (.UMinus a) .RealType
  | rLt {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ b .RealType →
      HasTy D S Γ (.LessThan a b) .BooleanType
  | rGt {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ b .RealType →
      HasTy D S Γ (.GreaterThan a b) .BooleanType
  | rLe {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ b .RealType →
      HasTy D S Γ (.LessEquals a b) .BooleanType
  | rGe {Γ : List (Id × Ty)} {a b : Expr} : HasTy D S Γ a .RealType → HasTy D S Γ b .RealType →
      HasTy D S Γ (.GreaterEquals a b) .BooleanType
  | invoke {Γ : List (Id × Ty)} {s : Sig} {args : List Expr} : findSig S s.name = some s →
      args.length = s.params.length →
      (∀ p ∈ args.zip (s.params.map Prod.snd), HasTy D S Γ p.1 p.2) → s.prop = false →
      HasTy D S Γ (.FunctionInvocation s.name [] args) s.ret
  /-- An application of a function value, where `S` has the function that the applications of
  the function values of its type call. -/
  | app {Γ : List (Id × Ty)} {f : Expr} {args : List Expr} {As : List Ty} {B : Ty} {s : Sig} :
      findApp S As B = some s → HasTy D S Γ f (.FunctionType As B) →
      args.length = As.length → (∀ p ∈ args.zip As, HasTy D S Γ p.1 p.2) →
      HasTy D S Γ (.Application f args) B
  | assume {Γ : List (Id × Ty)} {p b : Expr} {T : Ty} : HasTy D S Γ p .BooleanType → HasTy D S Γ b T →
      HasTy D S Γ (.Assume p b) T
  /-- A local value, of a name that isn't that of a function and that Logos doesn't reserve. The
  term of the body is that where the term of the value replaces the constant of the name. -/
  | letIn {Γ : List (Id × Ty)} {x : Id} {v b : Expr} {T U : Ty} : (∀ s ∈ S, x ≠ s.name) →
      Unreserved (nm x) → HasTy D S Γ v T → HasTy D S ((x, T) :: Γ) b U →
      HasTy D S Γ (.Let x v b) U
  | adt {Γ : List (Id × Ty)} {c : Id} {d : Data} {i : Nat} {fs : List (Id × Ty)} {args : List Expr} :
      findCtor D c = some (d, i, fs) → args.length = fs.length →
      (∀ p ∈ args.zip (fs.map Prod.snd), HasTy D S Γ p.1 p.2) →
      HasTy D S Γ (.ADT c [] args) (.ADTType d.name [])
  | isCons {Γ : List (Id × Ty)} {a : Expr} {c : Id} {d : Data} {i : Nat} {fs : List (Id × Ty)} :
      findCtor D c = some (d, i, fs) → HasTy D S Γ a (.ADTType d.name []) →
      HasTy D S Γ (.IsConstructor a c) .BooleanType
  | sel {Γ : List (Id × Ty)} {a : Expr} {x : Id} {d : Data} {i j : Nat} {T : Ty} :
      findSel D x = some (d, i, j, T) → HasTy D S Γ a (.ADTType d.name []) →
      HasTy D S Γ (.ADTSelector a x) T
  | setEmpty {Γ : List (Id × Ty)} {A : Ty} : FragTy D (.SetType A) →
      HasTy D S Γ (.FiniteSet [] A) (.SetType A)
  | setOne {Γ : List (Id × Ty)} {a : Expr} {A : Ty} : HasTy D S Γ a A → SetEl D A →
      HasTy D S Γ (.FiniteSet [a] A) (.SetType A)
  | setAdd {Γ : List (Id × Ty)} {s a : Expr} {A : Ty} : HasTy D S Γ s (.SetType A) → HasTy D S Γ a A →
      EqTy D A ∨ FunEq S A →
      HasTy D S Γ (.SetAdd s a) (.SetType A)
  | elementOf {Γ : List (Id × Ty)} {a s : Expr} {A : Ty} : HasTy D S Γ a A → HasTy D S Γ s (.SetType A) →
      EqTy D A ∨ FunEq S A →
      HasTy D S Γ (.ElementOfSet a s) .BooleanType
  | subsetOf {Γ : List (Id × Ty)} {s u : Expr} {A : Ty} : HasTy D S Γ s (.SetType A) → HasTy D S Γ u (.SetType A) →
      EqTy D A ∨ FunEq S A →
      HasTy D S Γ (.SubsetOf s u) .BooleanType
  | setUnion {Γ : List (Id × Ty)} {s u : Expr} {A : Ty} : HasTy D S Γ s (.SetType A) → HasTy D S Γ u (.SetType A) →
      EqTy D A ∨ FunEq S A →
      HasTy D S Γ (.SetUnion s u) (.SetType A)
  | setInter {Γ : List (Id × Ty)} {s u : Expr} {A : Ty} : HasTy D S Γ s (.SetType A) → HasTy D S Γ u (.SetType A) →
      EqTy D A ∨ FunEq S A →
      HasTy D S Γ (.SetIntersection s u) (.SetType A)
  | setDiff {Γ : List (Id × Ty)} {s u : Expr} {A : Ty} : HasTy D S Γ s (.SetType A) → HasTy D S Γ u (.SetType A) →
      EqTy D A ∨ FunEq S A →
      HasTy D S Γ (.SetDifference s u) (.SetType A)
  | mapApply {Γ : List (Id × Ty)} {m k : Expr} {A B : Ty} : HasTy D S Γ m (.MapType A B) → HasTy D S Γ k A →
      HasTy D S Γ (.MapApply m k) B
  | mapUpdated {Γ : List (Id × Ty)} {m k w : Expr} {A B : Ty} : HasTy D S Γ m (.MapType A B) → HasTy D S Γ k A →
      HasTy D S Γ w B → HasTy D S Γ (.MapUpdated m k w) (.MapType A B)
  /-- A tuple, of a type of tuples of the bridge. -/
  | tuple {Γ : List (Id × Ty)} {es : List Expr} {Ts : List Ty} : FragTy D (.TupleType Ts) →
      es.length = Ts.length → (∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2) →
      HasTy D S Γ (.Tuple es) (.TupleType Ts)
  /-- The component of index `i` of a tuple, from one. -/
  | tupSel {Γ : List (Id × Ty)} {e : Expr} {Ts : List Ty} {i : Int} {T : Ty} :
      HasTy D S Γ e (.TupleType Ts) → 1 ≤ i → Ts[(i - 1).toNat]? = some T →
      HasTy D S Γ (.TupleSelect e i) T
  /-- An assumption that is a universal quantifier, of one parameter of `QBinder`, over a Boolean
  of the fragment. The term of an assumption is that of its body, so the quantifier has none. -/
  | assumeAll {Γ : List (Id × Ty)} {x : Id} {T U : Ty} {q b : Expr} : QBinder D S x T →
      HasTy D S ((x, T) :: Γ) q .BooleanType → safeB D S ((x, T) :: Γ) q = true → HasTy D S Γ b U →
      HasTy D S Γ (.PropAssume (.Forall [.Param x T] q) b) U
  /-- An assumption that is a universal quantifier of several parameters of `QBinder` of distinct
  names, over a Boolean of the fragment. The term of an assumption is that of its body. -/
  | assumeAlls {Γ : List (Id × Ty)} {ps : List (Id × Ty)} {U : Ty} {q b : Expr} : 1 < ps.length →
      (∀ p ∈ ps, QBinder D S p.1 p.2) → (ps.map Prod.fst).Nodup →
      HasTy D S (ps ++ Γ) q .BooleanType → safeB D S (ps ++ Γ) q = true → HasTy D S Γ b U →
      HasTy D S Γ (.PropAssume (.Forall (ps.map fun p => .Param p.1 p.2) q) b) U
  /-- Any other assumption, such as the negation of a quantifier, or a quantifier whose body may
  get stuck. Nothing is known of it: the term of the expression is that of its body, whose value it
  has where it has one. -/
  | assumeP {Γ : List (Id × Ty)} {p b : Expr} {U : Ty} : trackB D S Γ p = false →
      HasTy D S Γ b U → HasTy D S Γ (.PropAssume p b) U

theorem HasTy.fragTy {S : List Sig} (hS : SigOk D S) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : FragTy D T := by
  induction h with
  | var _ hT => exact hT
  | ite _ _ _ _ iha _ => exact iha
  | invoke hs _ _ _ => exact hS.ret _ (findSig_spec hs).1
  | app _ _ _ _ ihf _ => exact ihf.2
  | assume _ _ _ ihb => exact ihb
  | letIn _ _ _ _ _ ihb => exact ihb
  | assumeAll _ _ _ _ _ ihb => exact ihb
  | assumeAlls _ _ _ _ _ _ _ ihb => exact ihb
  | assumeP _ _ ihb => exact ihb
  | adt hc _ _ _ => exact fragTy_data hS.data (findCtor_spec hc).1
  | tupSel _ _ hT ih => exact (fragTy_tuple ih).1 _ (List.mem_of_getElem? hT)
  | sel hx _ _ =>
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
    exact hS.data.fields _ hd (c, fs) (List.mem_of_getElem? hi) _ (List.mem_of_getElem? hj)
  | bvLit hw _ _ => exact hw
  | bvPlus _ _ ih _ | bvMinus _ _ ih _ | bvTimes _ _ ih _ | bvDiv _ _ ih _ | bvRem _ _ ih _
    | bvNeg _ ih | bvNot _ ih | bvMod _ _ ih _ | sDiv _ _ ih _ | sRem _ _ ih _ | sMod _ _ ih _
    | u2s _ ih | s2u _ ih | bvAnd _ _ ih _ | bvOr _ _ ih _ | bvXor _ _ ih _ | bvShl _ _ ih _
    | bvAShr _ _ ih _ | bvLShr _ _ ih _ => exact ih
  | narrow _ hv _ _ => exact hv
  | widen _ hwv ih => exact Int.lt_trans ih hwv
  | setEmpty hA => exact hA
  | setOne _ hE ih => exact ⟨ih, hE⟩
  | setAdd _ _ _ ih _ | setUnion _ _ _ ih _ | setInter _ _ _ ih _ | setDiff _ _ _ ih _ => exact ih
  | mapApply _ _ ih _ => exact ih.2.1
  | mapUpdated _ _ _ ih _ _ => exact ih
  | _ => trivial

/-- The check that `p` holds, of the value of `b`: an assumption, of a proposition where `p` is
one (`Inox.FMono.propForm`), which evaluation doesn't read as a Boolean. -/
def refCheck (p b : Expr) : Expr :=
  if Inox.FMono.propForm p then .PropAssume p b else .Assume p b

/-- The body `b` of a function with the checks of the refinements `ws` of its result, innermost
first: each binds the result to its variable and assumes its predicate,
`let y = b in assume(p, y)`. A call whose result breaks a refinement is stuck. -/
def wrapRefs : List (Id × Expr) → Expr → Expr
  | [], b => b
  | (y, p) :: ws, b => wrapRefs ws (.Let y b (refCheck p (.Variable y)))

/-- The checks of the refinements of its result that a body makes (`wrapRefs`), innermost
first, and the body under them. -/
def splitRefs : Expr → List (Id × Expr) × Expr
  | .Let y a (.Assume p (.Variable y')) =>
    if y = y' ∧ Inox.FMono.propForm p = false then
      ((splitRefs a).1 ++ [(y, p)], (splitRefs a).2)
    else ([], .Let y a (.Assume p (.Variable y')))
  | .Let y a (.PropAssume p (.Variable y')) =>
    if y = y' ∧ Inox.FMono.propForm p = true then
      ((splitRefs a).1 ++ [(y, p)], (splitRefs a).2)
    else ([], .Let y a (.PropAssume p (.Variable y')))
  | e => ([], e)

theorem wrapRefs_append : ∀ (ws vs : List (Id × Expr)) (b : Expr),
    wrapRefs (ws ++ vs) b = wrapRefs vs (wrapRefs ws b)
  | [], _, _ => rfl
  | _ :: ws, vs, _ => wrapRefs_append ws vs _

/-- The split is exact: the checks wrap the body back to the whole. -/
theorem wrapRefs_splitRefs : ∀ e, wrapRefs (splitRefs e).1 (splitRefs e).2 = e := by
  intro e
  induction e using splitRefs.induct with
  | case1 y a p y' h ih =>
    obtain ⟨rfl, hp⟩ := h
    rw [splitRefs, ite_eq_left ⟨rfl, hp⟩]
    simp only [wrapRefs_append, wrapRefs, ih, refCheck, hp]
    rfl
  | case2 y a p y' h =>
    rw [splitRefs, ite_eq_right h]; rfl
  | case3 y a p y' h ih =>
    obtain ⟨rfl, hp⟩ := h
    rw [splitRefs, ite_eq_left ⟨rfl, hp⟩]
    simp only [wrapRefs_append, wrapRefs, ih, refCheck, hp]
    rfl
  | case4 y a p y' h =>
    rw [splitRefs, ite_eq_right h]; rfl
  | case5 e h1 h2 =>
    rw [splitRefs]
    · rfl
    all_goals assumption

/-- The body of `s` in `P` is `body` with the checks `ws` of its result (`wrapRefs`), and the
graph `G` doesn't answer its calls. -/
def HasBodyW (G : Graph) (P : Program) (s : Sig) (ws : List (Id × Expr)) (body : Expr) : Prop :=
  G s.name = none ∧ match P with
  | .Program fs _ _ _ _ _ =>
    lookup_fun fs s.name =
      .Ok (.FunDef s.name [] (s.params.map Prod.fst) (s.params.map Prod.snd) s.ret (wrapRefs ws body))

/-- The body of `s` in `P` is `body`, and the graph `G` doesn't answer its calls. -/
def HasBody (G : Graph) (P : Program) (s : Sig) (body : Expr) : Prop := HasBodyW G P s [] body

/-- Where a call of `s` to values of the types of its parameters has a value, the body of `s` with
the checks `ws` of its result has one too, with some fuel, which is the same SMT value: one half of
the equation of the body. -/
def BodyUnfold (G : Graph) (O : Oracle) (P : Program) (D : List Data) (s : Sig)
    (ws : List (Id × Expr)) (body : Expr) : Prop :=
  ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) → ∀ n v,
    fcall G O P n s.name [] [] vs = .Ok v → ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
      ∃ m w, feval G O P m (Env.Env (bind_types [] [] []) bs) (wrapRefs ws body) = .Ok w ∧
        trV D w = trV D v

/-- The calls of `s` are unfolded to `body` with the checks `ws` (`HasBodyW`), or, where `a` says
that the graph `G` may answer them, it does, with values that the body has (`BodyUnfold`). The
rules that only go from a call that has a value to its body hold of both; those that go from a body
that has a value to the call ask that `a` is `false` (`BodyOk.hasBodyW`). -/
def BodyOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (a : Bool) (s : Sig)
    (ws : List (Id × Expr)) (body : Expr) : Prop :=
  HasBodyW G P s ws body ∨ (a = true ∧ G s.name ≠ none ∧ BodyUnfold G O P D s ws body)

theorem BodyOk.of_hasBodyW {G : Graph} {O : Oracle} {P : Program} {D : List Data} {a : Bool}
    {s : Sig} {ws : List (Id × Expr)} {body : Expr} (h : HasBodyW G P s ws body) :
    BodyOk G O P D a s ws body :=
  .inl h

/-- A function whose calls may not be answered is unfolded. -/
theorem BodyOk.hasBodyW {G : Graph} {O : Oracle} {P : Program} {D : List Data} {s : Sig}
    {ws : List (Id × Expr)} {body : Expr} (h : BodyOk G O P D false s ws body) :
    HasBodyW G P s ws body :=
  h.elim id fun h => absurd h.1 (by decide)

/-- So is one that the graph doesn't answer. -/
theorem BodyOk.hasBodyW_of_none {G : Graph} {O : Oracle} {P : Program} {D : List Data} {a : Bool}
    {s : Sig} {ws : List (Id × Expr)} {body : Expr} (h : BodyOk G O P D a s ws body)
    (hG : G s.name = none) : HasBodyW G P s ws body :=
  h.elim id fun h => absurd hG h.2.1

/-- `BodyOk` holds where the calls may be answered once it holds at all. -/
theorem BodyOk.answerable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {a : Bool}
    {s : Sig} {ws : List (Id × Expr)} {body : Expr} (h : BodyOk G O P D a s ws body) :
    BodyOk G O P D true s ws body :=
  h.imp id fun h => ⟨rfl, h.2⟩

/-- The graph `G` answers the calls of `s` to values of the types of its parameters by values of
its type, the same SMT value for arguments with the same SMT values. -/
def GraphTy (G : Graph) (D : List Data) (s : Sig) : Prop :=
  ∃ g, G s.name = some g ∧ ∀ vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    g vs = .Ok v → HasV D v s.ret ∧ ∀ vs' v', List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) →
      vs.map (trV D) = vs'.map (trV D) → g vs' = .Ok v' → trV D v = trV D v'

/-- The applications of function values call `s`: it is no function of the program or of the
graph, the application of a function value of the type of its first parameter to values of the
types of the others is of its type, and it is the same SMT value for function values and
arguments with the same SMT values, which have a result too, with some fuel, and where the semantics compares two
function values of that type, they are equal exactly when they are the same SMT value. -/
def AppSig (G : Graph) (O : Oracle) (P : Program) (D : List Data) (s : Sig) : Prop :=
  s.app = true ∧ G s.name = none ∧
  (match P with
    | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd) ∧
  (∀ n f vs v, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    fapply G O P n f vs = .Ok v → HasV D v s.ret) ∧
  (∀ n f vs v f' vs', List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    List.Forall₂ (HasV D) (f' :: vs') (s.params.map Prod.snd) →
    (f :: vs).map (trV D) = (f' :: vs').map (trV D) →
    fapply G O P n f vs = .Ok v → ∃ m v', fapply G O P m f' vs' = .Ok v' ∧ trV D v = trV D v') ∧
  ∀ fuel T f g c, s.params.head?.map Prod.snd = some T → HasV D f T → HasV D g T →
    O.value_eq P fuel f g = .Ok c → c = decide (trV D f = trV D g)

/-- The application of the function value `f` to the arguments `vs` has no value, whatever the
fuel. -/
def Fails (G : Graph) (O : Oracle) (P : Program) (f : Value) (vs : List Value) : Prop :=
  ∀ n a, fapply G O P n f vs ≠ .Ok a

noncomputable instance (G : Graph) (O : Oracle) (P : Program) (f : Value) (vs : List Value) :
    Decidable (Fails G O P f vs) := Classical.propDecidable _

/-- `s` says where the applications of function values fail: it is true of a function value and
arguments exactly where the application has no value, whatever the fuel (`Fails`). The model
interprets it so (`CallsOk`); the graph `G` doesn't answer its calls and it is no function of the
program, as evaluation never calls it: a graph that answered them by `Fails` can't exist, as a
closure may call it (`no_failure_graph`). It is of Booleans, and the coding of the function values
makes two function values and arguments that are the same values of Logos have a value at once,
so that the model can interpret it. -/
def FailSig (G : Graph) (O : Oracle) (P : Program) (D : List Data) (s : Sig) : Prop :=
  s.ret = .BooleanType ∧ G s.name = none ∧
  (match P with
    | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd) ∧ s.app = false ∧
  ∀ f vs f' vs', List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    List.Forall₂ (HasV D) (f' :: vs') (s.params.map Prod.snd) →
    (f :: vs).map (trV D) = (f' :: vs').map (trV D) →
    ¬ Fails G O P f vs → ¬ Fails G O P f' vs'

mutual
/-- Whether the variable `y` occurs in `e` outside of any binder: conservatively, `false` for the
expressions that bind variables and those that this doesn't look into. -/
def occursFree (y : Id) : Expr → Bool
  | .Variable x => decide (x = y)
  | .Assume p b | .PropAssume p b => occursFree y p || occursFree y b
  | .Application f args => occursFree y f || occursFreeL y args
  | .UninterpretedCall _ _ args => occursFreeL y args
  | .FunctionInvocation _ _ args => occursFreeL y args
  | .IfExpr c a b => occursFree y c || occursFree y a || occursFree y b
  | .ADT _ _ args => occursFreeL y args
  | .IsConstructor a _ => occursFree y a
  | .ADTSelector a _ => occursFree y a
  | .Equals a b => occursFree y a || occursFree y b
  | .And es => occursFreeL y es
  | .Or es => occursFreeL y es
  | .Implies a b => occursFree y a || occursFree y b
  | .Not a => occursFree y a
  | .Plus a b => occursFree y a || occursFree y b
  | .Minus a b => occursFree y a || occursFree y b
  | .UMinus a => occursFree y a
  | .Times a b => occursFree y a || occursFree y b
  | .LessThan a b => occursFree y a || occursFree y b
  | .GreaterThan a b => occursFree y a || occursFree y b
  | .LessEquals a b => occursFree y a || occursFree y b
  | .GreaterEquals a b => occursFree y a || occursFree y b
  | .Tuple es => occursFreeL y es
  | .TupleSelect a _ => occursFree y a
  | .FiniteSet es _ => occursFreeL y es
  | .SetAdd a b => occursFree y a || occursFree y b
  | .ElementOfSet a b => occursFree y a || occursFree y b
  | .MapApply a b => occursFree y a || occursFree y b
  | .MapUpdated a b c => occursFree y a || occursFree y b || occursFree y c
  | _ => false
/-- `occursFree` in one of the expressions. -/
def occursFreeL (y : Id) : List Expr → Bool
  | [] => false
  | e :: es => occursFree y e || occursFreeL y es
end

/-- The values that the closure `c` captures: those of the variables of its environment that occur
free in its body (`occursFree`) and are none of its parameters. -/
def Captures (c w : Value) : Prop :=
  ∃ ps b tys vars y, c = .ClosureV ps b (.Env tys vars) ∧ y ∉ param_ids ps ∧
    occursFree y b = true ∧ lookup_var vars y = .Ok w

/-- The values that `w` holds: itself, and those that its elements, fields, entries and keys
hold. -/
inductive Within : Value → Value → Prop
  | refl (v : Value) : Within v v
  | tuple {v x : Value} {xs : List Value} : x ∈ xs → Within v x → Within v (.TupleV xs)
  | adt {v x : Value} {c : Id} {tps : List Ty} {xs : List Value} : x ∈ xs → Within v x →
      Within v (.ADTV c tps xs)
  | set {v x : Value} {t : Ty} {xs : List Value} : x ∈ xs → Within v x → Within v (.SetV t xs)
  | bag {v x : Value} {t : Ty} {es : List BagEntry} {n : Int} : BagEntry.BagEntry x n ∈ es →
      Within v x → Within v (.BagV t es)
  | mapKey {v k x : Value} {a b : Ty} {es : List MapEntry} {d : Value} : MapEntry.MapEntry k x ∈ es →
      Within v k → Within v (.MapV a b es d)
  | mapValue {v k x : Value} {a b : Ty} {es : List MapEntry} {d : Value} : MapEntry.MapEntry k x ∈ es →
      Within v x → Within v (.MapV a b es d)
  | mapDefault {v d : Value} {a b : Ty} {es : List MapEntry} : Within v d → Within v (.MapV a b es d)

/-- `rank` orders the codes of function values so that a closure comes after the function values
that the values it captures hold. Under intensional equality, ranking a code by the size of the
values it codes does: a closure holds the values it captures, and so can't be equal to one. -/
def CapRanked (rank : Int → Int) : Prop :=
  ∀ c w ps b e, Captures c w → Within (.ClosureV ps b e) w →
    rank (funCode (.ClosureV ps b e)) < rank (funCode c)

/-- The functions of `S` that order function values (`Sig.ord`) are answered by the graph `G` with
a rank of the codes of the values that decreases along captures (`CapRanked`): a condition on the
coding of function values, which Inox only relies on under intensional equality. -/
def OrdOk (G : Graph) (S : List Sig) : Prop :=
  ∃ rank : Int → Int, ∀ s ∈ S, s.ord = true → CapRanked rank ∧
    ∃ g, G s.name = some g ∧ ∀ v, g [v] = .Ok (.IntV (rank (funCode v)))

/-- `s` is a predicate with a body in `P`, which the graph doesn't answer, of Booleans: its calls
evaluate to propositions (`Inox/Props.lean`). -/
def PredSig (G : Graph) (P : Program) (s : Sig) : Prop :=
  s.app = false ∧ s.prop = true ∧ s.fail = false ∧ s.ret = .BooleanType ∧ ∃ body, HasBody G P s body

/-- The graph `G` answers the calls of `s`, and never gets stuck at values of the types of its
parameters. -/
def AnswersNS (G : Graph) (D : List Data) (s : Sig) : Prop :=
  ∃ g, G s.name = some g ∧ ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) → g vs ≠ .Stuck

/-- The functions of `S` that are marked so have bodies in `P` that can't get stuck (`safeB`), with
no checks of their results, or the graph answers them so (`AnswersNS`). -/
def SafeSigs (G : Graph) (D : List Data) (S : List Sig) (P : Program) : Prop :=
  ∀ s ∈ S, s.safe = true → (∃ body, HasBody G P s body ∧ HasTy D S s.params body s.ret ∧
    safeB D S s.params body = true) ∨ AnswersNS G D s

/-- Each function of `S` has a body of its type in `P`, with no type parameters, or the graph `G`
answers its calls with values of its type, or it is what the applications of the function values
of a type call (`AppSig`), or it says where the applications of function values fail
(`FailSig`), as those that are marked so do, and those that order function values are answered so
(`OrdOk`), and those that are marked so never get stuck (`SafeSigs`). -/
def ProgTy (G : Graph) (O : Oracle) (D : List Data) (S : List Sig) (P : Program) : Prop :=
  (∀ s ∈ S, (s.prop = false → (s.app = false ∧
      ((∃ ws body, HasBodyW G P s ws body ∧ HasTy D S s.params body s.ret) ∨ GraphTy G D s ∨
        FailSig G O P D s)) ∨
    AppSig G O P D s) ∧ (s.prop = true → PredSig G P s)) ∧ ProgData D P ∧
    (∀ s ∈ S, s.fail = true → FailSig G O P D s) ∧ OrdOk G S ∧ SafeSigs G D S P

/-- What `ProgTy` says of a function that is no predicate. -/
theorem ProgTy.np {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) (hp : s.prop = false) :
    (s.app = false ∧
      ((∃ ws body, HasBodyW G P s ws body ∧ HasTy D S s.params body s.ret) ∨ GraphTy G D s ∨
        FailSig G O P D s)) ∨ AppSig G O P D s :=
  (h.1 s hs).1 hp

/-- A function of `S` is a predicate or not. -/
theorem ProgTy.cases {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) :
    (s.prop = false ∧ ((s.app = false ∧
      ((∃ ws body, HasBodyW G P s ws body ∧ HasTy D S s.params body s.ret) ∨ GraphTy G D s ∨
        FailSig G O P D s)) ∨ AppSig G O P D s)) ∨ PredSig G P s := by
  cases hp : s.prop
  · exact .inl ⟨rfl, h.np hs hp⟩
  · exact .inr ((h.1 s hs).2 hp)

/-- What `ProgTy` says of a function that the applications of function values call. -/
theorem ProgTy.app {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) (happ : s.app = true) : AppSig G O P D s := by
  rcases h.cases hs with ⟨-, ⟨hf, -⟩ | ha⟩ | hpr
  · rw [hf] at happ; cases happ
  · exact ha
  · rw [hpr.1] at happ; cases happ

/-- A function that the graph answers is no predicate. -/
theorem ProgTy.prop_of_graph {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {g : List Value → Result Value}
    (hg : G s.name = some g) : s.prop = false := by
  rcases h.cases hs with ⟨hp, -⟩ | ⟨-, -, -, -, -, hb, -⟩
  · exact hp
  · rw [hg] at hb; cases hb

theorem ProgTy.data {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) : ProgData D P := h.2.1

theorem ProgTy.fails {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) : ∀ s ∈ S, s.fail = true → FailSig G O P D s := h.2.2.1

theorem ProgTy.ords {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) : OrdOk G S := h.2.2.2.1

theorem ProgTy.safes {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) : SafeSigs G D S P := h.2.2.2.2

section Calls
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem fcall_zero (hn : n ≤ 0) (f tps tenv vs) : fcall G O P n f tps tenv vs = .OutOfFuel := by
  rw [fcallA, dite_eq_left_of_eq_true (eq_true hn)]

theorem fcall_graph {f : Id} {g : List Value → Result Value} (h : G f = some g) (hn : ¬n ≤ 0)
    (tps tenv vs) : fcall G O P n f tps tenv vs = g vs := by
  rw [fcallA, dite_eq_right_of_eq_false (eq_false hn), h]

/-- The closure that applies the function `fl` to itself twice and has a value exactly where
that application is `true`: `(lambda ((h T)) (if (fl h h) 0 error))`. -/
def liar (fl : Id) (T : Ty) : Value :=
  .ClosureV [.Param "h" T]
    (.IfExpr (.FunctionInvocation fl [] [.Variable "h", .Variable "h"]) (.IntegerLiteral 0) .Error)
    (.Env [] [])

theorem fapply_liar [G.Unfolds] {fl : Id} {g : List Value → Result Value} (hg : G fl = some g) (T : Ty)
    {b : Bool} (hb : g [liar fl T, liar fl T] = .Ok (.BoolV b)) (m : Int) (hm : 1 < m) :
    fapply G O P m (liar fl T) [liar fl T] = if b then .Ok (.IntV 0) else .Stuck := by
  rw [liar, fapplyA_closure, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [param_ids, bind_all, append_env]
  rw [fevalA]
  simp only [feval_boolA]
  rw [fevalA]
  simp only [feval_listA, fevalA, lookup_var, env_vars, dite_true]
  rw [fcall_graph hg (by omega), ← liar, hb]
  cases b <;> simp

/-- No graph answers the calls of a function `fl` by whether the applications fail (`Fails`) in the
evaluation with that graph: the closure `liar` applied to itself has a value exactly where the
graph says that it has none. So the functions of failures are not functions of the graph that
evaluation uses, whose functions the closures may call (`FailSig`). -/
theorem no_failure_graph [G.Unfolds] (fl : Id) : ¬ ∃ g, G fl = some g ∧ ∀ f vs, ∃ b,
    g (f :: vs) = .Ok (.BoolV b) ∧ (b = true ↔ ∀ n a, fapply G O P n f vs ≠ .Ok a) := by
  rintro ⟨g, hg, h⟩
  obtain ⟨b, hb, hiff⟩ := h (liar fl .IntegerType) [liar fl .IntegerType]
  have hl := fapply_liar (O := O) (P := P) hg .IntegerType hb
  cases b with
  | true => exact hiff.mp rfl 2 _ (by rw [hl 2 (by decide)]; rfl)
  | false =>
    refine absurd (hiff.mpr fun m a ha => ?_) (by simp)
    by_cases hm : 1 < m
    · rw [hl m hm] at ha; cases ha
    · rw [liar, fapplyA_closure] at ha
      split at ha
      · cases ha
      · simp only [param_ids, bind_all, append_env] at ha
        rw [fevalA] at ha
        simp only [feval_boolA] at ha
        rw [fevalA] at ha
        simp only [feval_listA, fevalA, lookup_var, env_vars, dite_true] at ha
        rw [fcall_zero (by omega)] at ha
        cases ha

theorem fcall_bodyW {s : Sig} {ws : List (Id × Expr)} {body : Expr} (h : HasBodyW G P s ws body)
    (hn : ¬n ≤ 0) (tps tenv vs) : fcall G O P n s.name tps tenv vs =
      match bind_all (s.params.map Prod.fst) vs with
      | .Ok bs => feval G O P (n - 1) (Env.Env (bind_types [] tps tenv) bs) (wrapRefs ws body)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  obtain ⟨hG, hl⟩ := h
  cases P with
  | Program fs _ _ _ _ _ =>
  dsimp only at hl
  rw [fcallA, dite_eq_right_of_eq_false (eq_false hn), hG]
  simp only [hl]; rfl

theorem fcall_body {s : Sig} {body : Expr} (h : HasBody G P s body) (hn : ¬n ≤ 0)
    (tps tenv vs) : fcall G O P n s.name tps tenv vs =
      match bind_all (s.params.map Prod.fst) vs with
      | .Ok bs => feval G O P (n - 1) (Env.Env (bind_types [] tps tenv) bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  obtain ⟨hG, hl⟩ := h
  cases P with
  | Program fs _ _ _ _ _ =>
  dsimp only at hl
  rw [fcallA, dite_eq_right_of_eq_false (eq_false hn), hG]
  simp only [hl]; rfl

/-- Where a call of a function that satisfies `BodyOk` has a value, its body has it. -/
theorem BodyOk.unfold {D : List Data} {a : Bool} {s : Sig} {ws : List (Id × Expr)} {body : Expr}
    (h : BodyOk G O P D a s ws body) : BodyUnfold G O P D s ws body := by
  rcases h with h | ⟨-, -, h⟩
  · intro vs _ n v hc bs hbs
    by_cases hn : n ≤ 0
    · rw [fcall_zero hn] at hc; cases hc
    · rw [fcall_bodyW h hn, hbs] at hc; exact ⟨_, v, hc, rfl⟩
  · exact h

/-- What the applications of function values call is not called as a function. -/
theorem AppSig.no_call {D : List Data} {s : Sig} (h : AppSig G O P D s) (tps tenv vs)
    (v : Value) : fcall G O P n s.name tps tenv vs ≠ .Ok v := by
  obtain ⟨-, hg, hp, -⟩ := h
  intro hc
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn] at hc; cases hc
  cases P with
  | Program fs _ _ _ _ _ =>
  dsimp only at hp
  rw [fcallA, dite_eq_right_of_eq_false (eq_false hn), hg] at hc
  dsimp only at hc
  cases hl : lookup_fun fs s.name with
  | Ok fd => exact hp fd hl
  | Stuck => rw [hl] at hc; cases hc
  | OutOfFuel => rw [hl] at hc; cases hc

/-- What says where the applications of function values fail is not called as a function. -/
theorem FailSig.no_call {D : List Data} {s : Sig} (h : FailSig G O P D s) (tps tenv vs)
    (v : Value) : fcall G O P n s.name tps tenv vs ≠ .Ok v := by
  obtain ⟨-, hg, hp, -⟩ := h
  intro hc
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn] at hc; cases hc
  cases P with
  | Program fs _ _ _ _ _ =>
  dsimp only at hp
  rw [fcallA, dite_eq_right_of_eq_false (eq_false hn), hg] at hc
  dsimp only at hc
  cases hl : lookup_fun fs s.name with
  | Ok fd => exact hp fd hl
  | Stuck => rw [hl] at hc; cases hc
  | OutOfFuel => rw [hl] at hc; cases hc

end Calls

/-! ## The translation -/

/-- The application of `f` to the arguments `as`, one at a time. -/
def spine (f : SmtTerm) : List SmtTerm → SmtTerm
  | [] => f
  | a :: as => spine (.Apply f a) as

/-- The conjunction of `ts`. -/
def andT : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | t :: ts => .and t (andT ts)

/-- The disjunction of `ts`. -/
def orT : List SmtTerm → SmtTerm
  | [] => .Boolean false
  | t :: ts => .or t (orT ts)


theorem tyEs_eq (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ es : List Expr, tyEs D S Γ es = es.map (tyE D S Γ)
  | [] => rfl
  | e :: es => by rw [tyEs, tyEs_eq S Γ es]; rfl

theorem map_eq_of_zip {α β : Type} {f : α → β} : ∀ {as : List α} {bs : List β},
    as.length = bs.length → (∀ p ∈ as.zip bs, f p.1 = p.2) → as.map f = bs
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    rw [List.map_cons, h (a, b) (by simp), map_eq_of_zip (by simpa using hl) fun p hp =>
      h p (by simp only [List.zip_cons_cons]; exact .tail _ hp)]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem tyE_eq {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : tyE D S Γ e = T := by
  induction h with
  | var hx _ => simp only [tyE, hx, Option.getD_some]
  | invoke hs _ _ _ => simp only [tyE, hs]
  | app _ _ _ _ ihf _ => simp only [tyE, ihf, Ty.res]
  | adt hc _ _ _ => simp only [tyE, hc]
  | sel hx _ _ => simp only [tyE, hx]
  | tuple _ hl _ ih => simp only [tyE, tyEs_eq, map_eq_of_zip hl ih]
  | tupSel _ _ hT ih => simp only [tyE, ih, Ty.comp, hT, Option.getD_some]
  | mapApply _ _ ihm _ => simp only [tyE, ihm, Ty.valTy]
  | _ => simp only [tyE, *]

/-- The type of the expression `e` of the fragment, when it is of a type of maps: the type of
the values of `MapApply` chooses the operators of its term as that of the other expressions. -/
def mapTyE (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Ty
  | .Variable x => (Γ.lookup x).getD .UnitType
  | .IfExpr _ a _ => mapTyE D S Γ a
  | .FunctionInvocation f _ _ =>
    match findSig S f with
    | some s => s.ret
    | none => .UnitType
  | .Assume _ b | .PropAssume _ b => mapTyE D S Γ b
  | .Let x v b => mapTyE D S ((x, tyE D S Γ v) :: Γ) b
  | .ADTSelector _ x =>
    match findSel D x with
    | some (_, _, _, T) => T
    | none => .UnitType
  | .Application f _ => (tyE D S Γ f).res
  | .TupleSelect e i => (tyE D S Γ e).comp i
  | .MapApply m _ => (mapTyE D S Γ m).valTy
  | .MapUpdated m _ _ => mapTyE D S Γ m
  | _ => .UnitType

theorem mapTyE_eq {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : ∀ {A B : Ty}, T = .MapType A B → mapTyE D S Γ e = T := by
  induction h with
  | var hx _ => intro _ _ _; simp only [mapTyE, hx, Option.getD_some]
  | ite _ _ _ _ iha _ => intro _ _ h; simpa only [mapTyE] using iha h
  | invoke hs _ _ _ => intro _ _ _; simp only [mapTyE, hs]
  | app _ hf _ _ _ _ => intro _ _ _; simp only [mapTyE, tyE_eq hf, Ty.res]
  | assume _ _ _ ihb => intro _ _ h; simpa only [mapTyE] using ihb h
  | letIn _ _ hv _ _ ihb => intro _ _ h; simpa only [mapTyE, tyE_eq hv] using ihb h
  | assumeAll _ _ _ _ _ ihb => intro _ _ h; simpa only [mapTyE] using ihb h
  | assumeAlls _ _ _ _ _ _ _ ihb => intro _ _ h; simpa only [mapTyE] using ihb h
  | assumeP _ _ ihb => intro _ _ h; simpa only [mapTyE] using ihb h
  | sel hx _ _ => intro _ _ _; simp only [mapTyE, hx]
  | tupSel he _ hT _ => intro _ _ _; simp only [mapTyE, tyE_eq he, Ty.comp, hT, Option.getD_some]
  | mapApply _ _ ihm _ => intro _ _ _; simp only [mapTyE, ihm rfl, Ty.valTy]
  | mapUpdated _ _ _ ihm _ _ => intro _ _ _; simpa only [mapTyE] using ihm rfl
  | _ => intro _ _ h; cases h

/-- Whether a type is of bit-vectors. -/
def _root_.Inox.Semantics.Ty.isBv : Ty → Bool
  | .BVType _ _ => true
  | _ => false

/-- Whether the expression `e` of the fragment is of a type of bit-vectors, which chooses the
operators of its term: SMT-LIB has others for the bit-vectors than for the integers. -/
def isBv (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Variable x =>
    match Γ.lookup x with
    | some T => T.isBv
    | none => false
  | .BVLiteral _ _ _ => true
  | .IfExpr _ a _ => isBv D S Γ a
  | .Plus a _ | .Minus a _ | .Times a _ | .Division a _ | .Remainder a _ | .Modulo a _
  | .UMinus a | .BVNot a => isBv D S Γ a
  | .BVUnsignedToSigned _ | .BVSignedToUnsigned _ | .BVAnd _ _ | .BVOr _ _ | .BVXor _ _
  | .BVShiftLeft _ _ | .BVAShiftRight _ _ | .BVLShiftRight _ _ | .BVNarrowingCast _ _
  | .BVWideningCast _ _ | .IntToBV _ _ _ => true
  | .FunctionInvocation f _ _ =>
    match findSig S f with
    | some s => s.ret.isBv
    | none => false
  | .Assume _ b | .PropAssume _ b => isBv D S Γ b
  | .Let x v b => isBv D S ((x, tyE D S Γ v) :: Γ) b
  | .MapApply m _ => (mapTyE D S Γ m).valTy.isBv
  | .ADTSelector _ x =>
    match findSel D x with
    | some (_, _, _, T) => T.isBv
    | none => false
  | .Application f _ => (tyE D S Γ f).res.isBv
  | .TupleSelect e i => ((tyE D S Γ e).comp i).isBv
  | _ => false

theorem isBv_eq {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : isBv D S Γ e = T.isBv := by
  induction h with
  | var hx _ => simp only [isBv, hx]
  | ite _ _ _ _ iha _ => simpa only [isBv] using iha
  | invoke hs _ _ _ => simp only [isBv, hs]
  | app _ hf _ _ _ _ => simp only [isBv, tyE_eq hf, Ty.res]
  | assume _ _ _ ihb => simpa only [isBv] using ihb
  | letIn _ _ hv _ _ ihb => simpa only [isBv, tyE_eq hv] using ihb
  | assumeAll _ _ _ _ _ ihb => simpa only [isBv] using ihb
  | assumeAlls _ _ _ _ _ _ _ ihb => simpa only [isBv] using ihb
  | assumeP _ _ ihb => simpa only [isBv] using ihb
  | mapApply hm _ _ _ => simp only [isBv, mapTyE_eq hm rfl, Ty.valTy]
  | sel hx _ _ => simp only [isBv, hx]
  | tupSel he _ hT _ => simp only [isBv, tyE_eq he, Ty.comp, hT, Option.getD_some]
  | plus _ _ iha _ | minus _ _ iha _ | times _ _ iha _ | div _ _ iha _ | rem _ _ iha _
    | mod _ _ iha _
    | uminus _ iha | bvPlus _ _ iha _ | bvMinus _ _ iha _ | bvTimes _ _ iha _
    | bvDiv _ _ iha _ | bvRem _ _ iha _ | bvNeg _ iha | bvNot _ iha | rPlus _ _ iha _
    | rMinus _ _ iha _ | rTimes _ _ iha _ | rDiv _ _ iha _ | rNeg _ iha | bvMod _ _ iha _
    | sDiv _ _ iha _ | sRem _ _ iha _ | sMod _ _ iha _ =>
    simpa only [isBv] using iha
  | _ => rfl

/-- Whether a type is of signed bit-vectors. -/
def _root_.Inox.Semantics.Ty.isSigned : Ty → Bool
  | .BVType true _ => true
  | _ => false

/-- Whether the expression `e` of the fragment is of a type of signed bit-vectors, which chooses
the division, the remainder, the modulo and the comparisons of its term. -/
def isSigned (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Variable x =>
    match Γ.lookup x with
    | some T => T.isSigned
    | none => false
  | .BVLiteral s _ _ => s
  | .IfExpr _ a _ => isSigned D S Γ a
  | .Plus a _ | .Minus a _ | .Times a _ | .Division a _ | .Remainder a _ | .Modulo a _
  | .UMinus a | .BVNot a | .BVAnd a _ | .BVOr a _ | .BVXor a _ | .BVShiftLeft a _
  | .BVAShiftRight a _ | .BVLShiftRight a _ | .BVNarrowingCast a _ | .BVWideningCast a _ =>
    isSigned D S Γ a
  | .BVUnsignedToSigned _ => true
  | .IntToBV _ s _ => s
  | .FunctionInvocation f _ _ =>
    match findSig S f with
    | some s => s.ret.isSigned
    | none => false
  | .Assume _ b | .PropAssume _ b => isSigned D S Γ b
  | .Let x v b => isSigned D S ((x, tyE D S Γ v) :: Γ) b
  | .MapApply m _ => (mapTyE D S Γ m).valTy.isSigned
  | .ADTSelector _ x =>
    match findSel D x with
    | some (_, _, _, T) => T.isSigned
    | none => false
  | .Application f _ => (tyE D S Γ f).res.isSigned
  | .TupleSelect e i => ((tyE D S Γ e).comp i).isSigned
  | _ => false

theorem isSigned_eq {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : isSigned D S Γ e = T.isSigned := by
  induction h with
  | var hx _ => simp only [isSigned, hx]
  | ite _ _ _ _ iha _ => simpa only [isSigned] using iha
  | invoke hs _ _ _ => simp only [isSigned, hs]
  | app _ hf _ _ _ _ => simp only [isSigned, tyE_eq hf, Ty.res]
  | assume _ _ _ ihb => simpa only [isSigned] using ihb
  | letIn _ _ hv _ _ ihb => simpa only [isSigned, tyE_eq hv] using ihb
  | assumeAll _ _ _ _ _ ihb => simpa only [isSigned] using ihb
  | assumeAlls _ _ _ _ _ _ _ ihb => simpa only [isSigned] using ihb
  | assumeP _ _ ihb => simpa only [isSigned] using ihb
  | mapApply hm _ _ _ => simp only [isSigned, mapTyE_eq hm rfl, Ty.valTy]
  | sel hx _ _ => simp only [isSigned, hx]
  | tupSel he _ hT _ => simp only [isSigned, tyE_eq he, Ty.comp, hT, Option.getD_some]
  | @bvLit Γ s _ _ _ _ _ => cases s <;> rfl
  | plus _ _ iha _ | minus _ _ iha _ | times _ _ iha _ | div _ _ iha _ | rem _ _ iha _
    | mod _ _ iha _
    | uminus _ iha | bvPlus _ _ iha _ | bvMinus _ _ iha _ | bvTimes _ _ iha _
    | bvDiv _ _ iha _ | bvRem _ _ iha _ | bvNeg _ iha | bvNot _ iha | rPlus _ _ iha _
    | rMinus _ _ iha _ | rTimes _ _ iha _ | rDiv _ _ iha _ | rNeg _ iha | bvMod _ _ iha _
    | sDiv _ _ iha _ | sRem _ _ iha _ | sMod _ _ iha _ | bvAnd _ _ iha _ | bvOr _ _ iha _
    | bvXor _ _ iha _ | bvShl _ _ iha _ | bvAShr _ _ iha _ | bvLShr _ _ iha _ =>
    simpa only [isSigned] using iha
  | @narrow Γ _ s _ _ _ _ _ iha | @widen Γ _ s _ _ _ _ iha =>
    cases s <;> simpa only [isSigned, Ty.isSigned] using iha
  | @int2bv Γ _ s _ _ _ _ => cases s <;> rfl
  | _ => rfl

/-- The width of a type of bit-vectors. -/
def _root_.Inox.Semantics.Ty.width : Ty → Int
  | .BVType _ w => w
  | _ => 0

/-- The width of the expression `e` of the fragment, when it is of a type of bit-vectors, which
gives the number of bits that a widening adds. -/
def width (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Int
  | .Variable x =>
    match Γ.lookup x with
    | some T => T.width
    | none => 0
  | .BVLiteral _ w _ => w
  | .IfExpr _ a _ => width D S Γ a
  | .Plus a _ | .Minus a _ | .Times a _ | .Division a _ | .Remainder a _ | .Modulo a _
  | .UMinus a | .BVNot a | .BVAnd a _ | .BVOr a _ | .BVXor a _ | .BVShiftLeft a _
  | .BVAShiftRight a _ | .BVLShiftRight a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a =>
    width D S Γ a
  | .BVNarrowingCast _ v | .BVWideningCast _ v | .IntToBV v _ _ => v
  | .FunctionInvocation f _ _ =>
    match findSig S f with
    | some s => s.ret.width
    | none => 0
  | .Assume _ b | .PropAssume _ b => width D S Γ b
  | .Let x v b => width D S ((x, tyE D S Γ v) :: Γ) b
  | .MapApply m _ => (mapTyE D S Γ m).valTy.width
  | .ADTSelector _ x =>
    match findSel D x with
    | some (_, _, _, T) => T.width
    | none => 0
  | .Application f _ => (tyE D S Γ f).res.width
  | .TupleSelect e i => ((tyE D S Γ e).comp i).width
  | _ => 0

theorem width_eq {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : width D S Γ e = T.width := by
  induction h with
  | var hx _ => simp only [width, hx]
  | ite _ _ _ _ iha _ => simpa only [width] using iha
  | invoke hs _ _ _ => simp only [width, hs]
  | app _ hf _ _ _ _ => simp only [width, tyE_eq hf, Ty.res]
  | assume _ _ _ ihb => simpa only [width] using ihb
  | letIn _ _ hv _ _ ihb => simpa only [width, tyE_eq hv] using ihb
  | assumeAll _ _ _ _ _ ihb => simpa only [width] using ihb
  | assumeAlls _ _ _ _ _ _ _ ihb => simpa only [width] using ihb
  | assumeP _ _ ihb => simpa only [width] using ihb
  | mapApply hm _ _ _ => simp only [width, mapTyE_eq hm rfl, Ty.valTy]
  | sel hx _ _ => simp only [width, hx]
  | tupSel he _ hT _ => simp only [width, tyE_eq he, Ty.comp, hT, Option.getD_some]
  | plus _ _ iha _ | minus _ _ iha _ | times _ _ iha _ | div _ _ iha _ | rem _ _ iha _
    | mod _ _ iha _
    | uminus _ iha | bvPlus _ _ iha _ | bvMinus _ _ iha _ | bvTimes _ _ iha _
    | bvDiv _ _ iha _ | bvRem _ _ iha _ | bvNeg _ iha | bvNot _ iha | rPlus _ _ iha _
    | rMinus _ _ iha _ | rTimes _ _ iha _ | rDiv _ _ iha _ | rNeg _ iha | bvMod _ _ iha _
    | sDiv _ _ iha _ | sRem _ _ iha _ | sMod _ _ iha _ | bvAnd _ _ iha _ | bvOr _ _ iha _
    | bvXor _ _ iha _ | bvShl _ _ iha _ | bvAShr _ _ iha _ | bvLShr _ _ iha _ =>
    simpa only [width] using iha
  | u2s _ iha | s2u _ iha => simpa only [width, Ty.width] using iha
  | _ => rfl

/-- Whether a type is that of the reals. -/
def _root_.Inox.Semantics.Ty.isReal : Ty → Bool
  | .RealType => true
  | _ => false

/-- Whether the expression `e` of the fragment is a real, which chooses the division of its
term. -/
def isReal (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Variable x =>
    match Γ.lookup x with
    | some T => T.isReal
    | none => false
  | .FractionLiteral _ _ => true
  | .IfExpr _ a _ => isReal D S Γ a
  | .Plus a _ | .Minus a _ | .Times a _ | .Division a _ | .Remainder a _ | .UMinus a
  | .BVNot a => isReal D S Γ a
  | .FunctionInvocation f _ _ =>
    match findSig S f with
    | some s => s.ret.isReal
    | none => false
  | .Assume _ b | .PropAssume _ b => isReal D S Γ b
  | .Let x v b => isReal D S ((x, tyE D S Γ v) :: Γ) b
  | .MapApply m _ => (mapTyE D S Γ m).valTy.isReal
  | .ADTSelector _ x =>
    match findSel D x with
    | some (_, _, _, T) => T.isReal
    | none => false
  | .Application f _ => (tyE D S Γ f).res.isReal
  | .TupleSelect e i => ((tyE D S Γ e).comp i).isReal
  | _ => false

theorem isReal_eq {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : isReal D S Γ e = T.isReal := by
  induction h with
  | var hx _ => simp only [isReal, hx]
  | ite _ _ _ _ iha _ => simpa only [isReal] using iha
  | invoke hs _ _ _ => simp only [isReal, hs]
  | app _ hf _ _ _ _ => simp only [isReal, tyE_eq hf, Ty.res]
  | assume _ _ _ ihb => simpa only [isReal] using ihb
  | letIn _ _ hv _ _ ihb => simpa only [isReal, tyE_eq hv] using ihb
  | assumeAll _ _ _ _ _ ihb => simpa only [isReal] using ihb
  | assumeAlls _ _ _ _ _ _ _ ihb => simpa only [isReal] using ihb
  | assumeP _ _ ihb => simpa only [isReal] using ihb
  | mapApply hm _ _ _ => simp only [isReal, mapTyE_eq hm rfl, Ty.valTy]
  | sel hx _ _ => simp only [isReal, hx]
  | tupSel he _ hT _ => simp only [isReal, tyE_eq he, Ty.comp, hT, Option.getD_some]
  | plus _ _ iha _ | minus _ _ iha _ | times _ _ iha _ | div _ _ iha _ | rem _ _ iha _
    | uminus _ iha | bvPlus _ _ iha _ | bvMinus _ _ iha _ | bvTimes _ _ iha _
    | bvDiv _ _ iha _ | bvRem _ _ iha _ | bvNeg _ iha | bvNot _ iha | rPlus _ _ iha _
    | rMinus _ _ iha _ | rTimes _ _ iha _ | rDiv _ _ iha _ | rNeg _ iha | sDiv _ _ iha _
    | sRem _ _ iha _ =>
    simpa only [isReal] using iha
  | _ => rfl

/-- The term of an integer of a fraction, as Inox prints it: the opposite of a numeral when it is
negative. -/
def lit (k : Int) : SmtTerm := if 0 ≤ k then .Numeral k else .uneg (.Numeral (-k))

theorem lit_typeof (k : Int) : __smtx_typeof (lit k) = .Int := by
  unfold lit; split <;> rfl

theorem lit_eval (M : SmtModel) (k : Int) : __smtx_model_eval M (lit k) = .Numeral k := by
  unfold lit; split <;> simp [__smtx_model_eval, __smtx_model_eval_uneg, native_zneg]

/-- The term `t` under an existential quantifier of each of the variables `ks`, the first
outermost. -/
def exs : List (native_String × SmtType) → SmtTerm → SmtTerm
  | [], t => t
  | (s, T) :: ks, t => .exists s T (exs ks t)

/-- The substitution of the bound variables `ks` for the constants of the same names and sorts. -/
def boundSubst (ks : List (native_String × SmtType)) : List (native_String × SmtType × SmtTerm) :=
  ks.map fun k => (k.1, k.2, .Var k.1 k.2)

mutual
/-- The term of the expression `e` of the fragment: a variable is the constant named after it, of
the sort of its type, a call the application of the constant named after the function, and a
universal quantifier the negation of the existential quantifier of the negation of its body, whose
constants of its parameters are the bound variables. -/
def tr (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → SmtTerm
  | .Variable x =>
    match Γ.lookup x with
    | some T => .UConst (nm x) (trT D T)
    | none => .Boolean false
  | .IntegerLiteral i => .Numeral i
  | .BVToInt a => if isSigned D S Γ a then .sbv_to_int (tr D S Γ a) else .ubv_to_int (tr D S Γ a)
  | .IntToBV w _ a => .int_to_bv (.Numeral w) (tr D S Γ a)
  | .StringLiteral cs => .String (cs.map Int.toNat)
  | .StringConcat a b => .str_concat (tr D S Γ a) (tr D S Γ b)
  | .StringLength a => .str_len (tr D S Γ a)
  | .SubString a b c => .str_substr (tr D S Γ a) (tr D S Γ b) (.neg (tr D S Γ c) (tr D S Γ b))
  | .BooleanLiteral b => .Boolean b
  | .IfExpr c a b => .ite (tr D S Γ c) (tr D S Γ a) (tr D S Γ b)
  | .And es => andT (trs D S Γ es)
  | .Or es => orT (trs D S Γ es)
  | .Not a => .not (tr D S Γ a)
  | .Implies a b => .imp (tr D S Γ a) (tr D S Γ b)
  | .Equals a b => .eq (tr D S Γ a) (tr D S Γ b)
  | .BVLiteral _ w x => .Binary w x
  -- a fraction of a negative denominator, which Inox doesn't write, is a rational literal of
  -- Logos, which ends its sums and products of reals (`back`)
  | .FractionLiteral n d => if d < 0 then .Rational (native_mk_rational (-n) (-d))
    else .qdiv (lit n) (lit d)
  | .Plus a b =>
    if isBv D S Γ a then .bvadd (tr D S Γ a) (tr D S Γ b) else .plus (tr D S Γ a) (tr D S Γ b)
  | .Minus a b =>
    if isBv D S Γ a then .bvsub (tr D S Γ a) (tr D S Γ b) else .neg (tr D S Γ a) (tr D S Γ b)
  | .Times a b =>
    if isBv D S Γ a then .bvmul (tr D S Γ a) (tr D S Γ b) else .mult (tr D S Γ a) (tr D S Γ b)
  | .Division a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsdiv (tr D S Γ a) (tr D S Γ b)
      else .bvudiv (tr D S Γ a) (tr D S Γ b)
    else if isReal D S Γ a then .qdiv (tr D S Γ a) (tr D S Γ b)
    else .div (tr D S Γ a) (tr D S Γ b)
  | .Remainder a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsrem (tr D S Γ a) (tr D S Γ b)
      else .bvurem (tr D S Γ a) (tr D S Γ b)
    else .mod (tr D S Γ a) (tr D S Γ b)
  | .Modulo a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsmod (tr D S Γ a) (tr D S Γ b)
      else .bvurem (tr D S Γ a) (tr D S Γ b)
    else .mod (tr D S Γ a) (tr D S Γ b)
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a => tr D S Γ a
  | .UMinus a => if isBv D S Γ a then .bvneg (tr D S Γ a) else .uneg (tr D S Γ a)
  | .BVNot a => .bvnot (tr D S Γ a)
  | .BVAnd a b => .bvand (tr D S Γ a) (tr D S Γ b)
  | .BVOr a b => .bvor (tr D S Γ a) (tr D S Γ b)
  | .BVXor a b => .bvxor (tr D S Γ a) (tr D S Γ b)
  | .BVShiftLeft a b => .bvshl (tr D S Γ a) (tr D S Γ b)
  | .BVAShiftRight a b => .bvashr (tr D S Γ a) (tr D S Γ b)
  | .BVLShiftRight a b => .bvlshr (tr D S Γ a) (tr D S Γ b)
  | .BVNarrowingCast a v => .extract (.Numeral (v - 1)) (.Numeral 0) (tr D S Γ a)
  | .BVWideningCast a v =>
    if isSigned D S Γ a then .sign_extend (.Numeral (v - width D S Γ a)) (tr D S Γ a)
    else .zero_extend (.Numeral (v - width D S Γ a)) (tr D S Γ a)
  | .LessThan a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvslt (tr D S Γ a) (tr D S Γ b)
      else .bvult (tr D S Γ a) (tr D S Γ b)
    else .lt (tr D S Γ a) (tr D S Γ b)
  | .GreaterThan a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsgt (tr D S Γ a) (tr D S Γ b)
      else .bvugt (tr D S Γ a) (tr D S Γ b)
    else .gt (tr D S Γ a) (tr D S Γ b)
  | .LessEquals a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsle (tr D S Γ a) (tr D S Γ b)
      else .bvule (tr D S Γ a) (tr D S Γ b)
    else .leq (tr D S Γ a) (tr D S Γ b)
  | .GreaterEquals a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsge (tr D S Γ a) (tr D S Γ b)
      else .bvuge (tr D S Γ a) (tr D S Γ b)
    else .geq (tr D S Γ a) (tr D S Γ b)
  | .FunctionInvocation f _ args =>
    match findSig S f with
    | some s => spine (.UConst (nm f) (s.toDef D).ty) (trs D S Γ args)
    | none => .Boolean false
  | .Application f args =>
    match tyE D S Γ f with
    | .FunctionType As B =>
      match findApp S As B with
      | some s => spine (.UConst (nm s.name) (s.toDef D).ty) (tr D S Γ f :: trs D S Γ args)
      | none => .Boolean false
    | _ => .Boolean false
  | .Assume _ b | .PropAssume _ b => tr D S Γ b
  | .Let x v b =>
    substSmt [(nm x, trT D (tyE D S Γ v), tr D S Γ v)] (tr D S ((x, tyE D S Γ v) :: Γ) b)
  | .ADT c _ args =>
    match findCtor D c with
    | some (d, i, _) => spine (.DtCons (nm d.name) d.decl i) (trs D S Γ args)
    | none => .Boolean false
  | .IsConstructor a c =>
    match findCtor D c with
    | some (d, i, _) => .Apply (.DtTester (nm d.name) d.decl i) (tr D S Γ a)
    | none => .Boolean false
  | .ADTSelector a x =>
    match findSel D x with
    | some (d, i, j, _) => .Apply (.DtSel (nm d.name) d.decl i j) (tr D S Γ a)
    | none => .Boolean false
  | .Tuple es =>
    match trT D (.TupleType (tyEs D S Γ es)) with
    | .Datatype s dd => spine (.DtCons s dd 0) (trs D S Γ es)
    | _ => .Boolean false
  | .TupleSelect e i =>
    match trT D (tyE D S Γ e) with
    | .Datatype s dd => .Apply (.DtSel s dd 0 (i - 1).toNat) (tr D S Γ e)
    | _ => .Boolean false
  | .FiniteSet es A =>
    match trs D S Γ es with
    | [] => .set_empty (trT D A)
    | [t] => .set_singleton t
    | _ => .Boolean false
  | .SetAdd s a => .set_union (.set_singleton (tr D S Γ a)) (tr D S Γ s)
  | .ElementOfSet a s => .set_member (tr D S Γ a) (tr D S Γ s)
  | .SubsetOf s u => .set_subset (tr D S Γ s) (tr D S Γ u)
  | .SetUnion s u => .set_union (tr D S Γ s) (tr D S Γ u)
  | .SetIntersection s u => .set_inter (tr D S Γ s) (tr D S Γ u)
  | .SetDifference s u => .set_minus (tr D S Γ s) (tr D S Γ u)
  | .MapApply m k => .select (tr D S Γ m) (tr D S Γ k)
  | .MapUpdated m k w => .store (tr D S Γ m) (tr D S Γ k) (tr D S Γ w)
  | .Forall ps b =>
    .not (exs (ptys D (paramPairs ps)) (.not (substSmt (boundSubst (ptys D (paramPairs ps)))
      (tr D S (paramPairs ps ++ Γ) b))))
  | .PropAnd es => andT (trs D S Γ es)
  | .PropOr es => orT (trs D S Γ es)
  | .PropNot a => .not (tr D S Γ a)
  | .PropImplies a b => .imp (tr D S Γ a) (tr D S Γ b)
  | .PropEquals a b => .eq (tr D S Γ a) (tr D S Γ b)
  | .PropIf c a b => .ite (tr D S Γ c) (tr D S Γ a) (tr D S Γ b)
  | _ => .Boolean false

def trs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → List SmtTerm
  | [] => []
  | e :: es => tr D S Γ e :: trs D S Γ es
end

theorem trs_eq (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ es : List Expr, trs D S Γ es = es.map (tr D S Γ)
  | [] => by simp [trs]
  | e :: es => by simp [trs, trs_eq S Γ es]

/-! ## Lists of pairs -/

theorem forall₂_of_zip {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, l.length = m.length → (∀ p ∈ l.zip m, R p.1 p.2) →
      List.Forall₂ R l m
  | [], [], _, _ => .nil
  | a :: l, b :: m, hl, h =>
    .cons (h (a, b) (.head _))
      (forall₂_of_zip (by simpa using hl) (fun p hp => h p (.tail _ hp)))

theorem forall₂_of_zip_map {α β γ : Type} {R : α → γ → Prop} {Q : β → Prop}
    {g : β → γ} :
    ∀ {l : List α} {m : List β}, l.length = m.length →
      (∀ p ∈ l.zip (m.map g), R p.1 p.2) →
      (∀ b ∈ m, Q b) → List.Forall₂ (fun a b => R a (g b) ∧ Q b) l m
  | [], [], _, _, _ => .nil
  | a :: l, b :: m, hl, h, hQ =>
    .cons ⟨h (a, g b) (.head _), hQ b (.head _)⟩
      (forall₂_of_zip_map (by simpa using hl) (fun p hp => h p (.tail _ hp))
        (fun c hc => hQ c (.tail _ hc)))

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β} {j : Nat}
    {a : α} {b : β}, List.Forall₂ R l m → l[j]? = some a → m[j]? = some b → R a b
  | _ :: _, _ :: _, 0, _, _, .cons h _, ha, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha; subst hb; exact h
  | _ :: _, _ :: _, j + 1, _, _, .cons _ hs, ha, hb => by
    simp only [List.getElem?_cons_succ] at ha hb
    exact forall₂_getElem? hs ha hb

theorem forall₂_map_left {α β γ : Type} {R : γ → β → Prop} {f : α → γ} :
    ∀ {l : List α} {m : List β}, List.Forall₂ (fun a b => R (f a) b) l m →
      List.Forall₂ R (l.map f) m
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall₂_map_left hs)

/-! ## The sorts of the translation -/

theorem typeof_uconst_wf {s : native_String} {T : SmtType} (h : __smtx_type_wf T = true) :
    __smtx_typeof (.UConst s T) = T := by
  simp only [__smtx_typeof, __smtx_typeof_guard_wf, native_ite, h, ↓reduceIte]

set_option linter.internalConstructors false in
theorem typeof_apply_plain {f : SmtTerm} (h : plainHead f = true) (x : SmtTerm) :
    __smtx_typeof (SmtTerm.Apply f x) =
      __smtx_typeof_apply (__smtx_typeof f) (__smtx_typeof x) := by
  cases f <;> first | (simp [plainHead] at h; done) | simp only [__smtx_typeof]

/-- Whether a term is a numeral. -/
def isNum : SmtTerm → Bool
  | .Numeral _ => true
  | _ => false

set_option linter.internalConstructors false in
/-- Whether a term has no binder and only numerals as the indices of its operators, whose sorts
the numerals give. -/
def idxLit : SmtTerm → Bool
  | .None => true
  | .Boolean _ => true
  | .Numeral _ => true
  | .Rational _ => true
  | .String _ => true
  | .Binary _ _ => true
  | .Apply x1 x2 => idxLit x1 && idxLit x2
  | .Var _ _ => true
  | .DtCons _ _ _ => true
  | .DtSel _ _ _ _ => true
  | .DtTester _ _ _ => true
  | .UConst _ _ => true
  | .ite x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .not x1 => idxLit x1
  | .or x1 x2 => idxLit x1 && idxLit x2
  | .and x1 x2 => idxLit x1 && idxLit x2
  | .imp x1 x2 => idxLit x1 && idxLit x2
  | .xor x1 x2 => idxLit x1 && idxLit x2
  | .eq x1 x2 => idxLit x1 && idxLit x2
  | ._at_purify x1 => idxLit x1
  | .plus x1 x2 => idxLit x1 && idxLit x2
  | .neg x1 x2 => idxLit x1 && idxLit x2
  | .mult x1 x2 => idxLit x1 && idxLit x2
  | .lt x1 x2 => idxLit x1 && idxLit x2
  | .leq x1 x2 => idxLit x1 && idxLit x2
  | .gt x1 x2 => idxLit x1 && idxLit x2
  | .geq x1 x2 => idxLit x1 && idxLit x2
  | .to_real x1 => idxLit x1
  | .to_int x1 => idxLit x1
  | .is_int x1 => idxLit x1
  | .abs x1 => idxLit x1
  | .uneg x1 => idxLit x1
  | .div x1 x2 => idxLit x1 && idxLit x2
  | .mod x1 x2 => idxLit x1 && idxLit x2
  | .divisible x1 x2 => idxLit x1 && idxLit x2
  | .int_pow2 x1 => idxLit x1
  | .int_log2 x1 => idxLit x1
  | .div_total x1 x2 => idxLit x1 && idxLit x2
  | .mod_total x1 x2 => idxLit x1 && idxLit x2
  | .select x1 x2 => idxLit x1 && idxLit x2
  | .store x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .map_diff x1 x2 => idxLit x1 && idxLit x2
  | .concat x1 x2 => idxLit x1 && idxLit x2
  | .extract x1 x2 x3 => isNum x1 && isNum x2 && idxLit x3
  | .repeat x1 x2 => isNum x1 && idxLit x2
  | .bvnot x1 => idxLit x1
  | .bvand x1 x2 => idxLit x1 && idxLit x2
  | .bvor x1 x2 => idxLit x1 && idxLit x2
  | .bvnand x1 x2 => idxLit x1 && idxLit x2
  | .bvnor x1 x2 => idxLit x1 && idxLit x2
  | .bvxor x1 x2 => idxLit x1 && idxLit x2
  | .bvxnor x1 x2 => idxLit x1 && idxLit x2
  | .bvcomp x1 x2 => idxLit x1 && idxLit x2
  | .bvneg x1 => idxLit x1
  | .bvadd x1 x2 => idxLit x1 && idxLit x2
  | .bvmul x1 x2 => idxLit x1 && idxLit x2
  | .bvudiv x1 x2 => idxLit x1 && idxLit x2
  | .bvurem x1 x2 => idxLit x1 && idxLit x2
  | .bvsub x1 x2 => idxLit x1 && idxLit x2
  | .bvsdiv x1 x2 => idxLit x1 && idxLit x2
  | .bvsrem x1 x2 => idxLit x1 && idxLit x2
  | .bvsmod x1 x2 => idxLit x1 && idxLit x2
  | .bvult x1 x2 => idxLit x1 && idxLit x2
  | .bvule x1 x2 => idxLit x1 && idxLit x2
  | .bvugt x1 x2 => idxLit x1 && idxLit x2
  | .bvuge x1 x2 => idxLit x1 && idxLit x2
  | .bvslt x1 x2 => idxLit x1 && idxLit x2
  | .bvsle x1 x2 => idxLit x1 && idxLit x2
  | .bvsgt x1 x2 => idxLit x1 && idxLit x2
  | .bvsge x1 x2 => idxLit x1 && idxLit x2
  | .bvshl x1 x2 => idxLit x1 && idxLit x2
  | .bvlshr x1 x2 => idxLit x1 && idxLit x2
  | .bvashr x1 x2 => idxLit x1 && idxLit x2
  | .zero_extend x1 x2 => isNum x1 && idxLit x2
  | .sign_extend x1 x2 => isNum x1 && idxLit x2
  | .rotate_left x1 x2 => isNum x1 && idxLit x2
  | .rotate_right x1 x2 => isNum x1 && idxLit x2
  | .bvuaddo x1 x2 => idxLit x1 && idxLit x2
  | .bvnego x1 => idxLit x1
  | .bvsaddo x1 x2 => idxLit x1 && idxLit x2
  | .bvumulo x1 x2 => idxLit x1 && idxLit x2
  | .bvsmulo x1 x2 => idxLit x1 && idxLit x2
  | .bvusubo x1 x2 => idxLit x1 && idxLit x2
  | .bvssubo x1 x2 => idxLit x1 && idxLit x2
  | .bvsdivo x1 x2 => idxLit x1 && idxLit x2
  | .seq_empty _ => true
  | .str_len x1 => idxLit x1
  | .str_concat x1 x2 => idxLit x1 && idxLit x2
  | .str_substr x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .str_contains x1 x2 => idxLit x1 && idxLit x2
  | .str_replace x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .str_indexof x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .str_at x1 x2 => idxLit x1 && idxLit x2
  | .str_prefixof x1 x2 => idxLit x1 && idxLit x2
  | .str_suffixof x1 x2 => idxLit x1 && idxLit x2
  | .str_rev x1 => idxLit x1
  | .str_update x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .str_to_lower x1 => idxLit x1
  | .str_to_upper x1 => idxLit x1
  | .str_to_code x1 => idxLit x1
  | .str_from_code x1 => idxLit x1
  | .str_is_digit x1 => idxLit x1
  | .str_to_int x1 => idxLit x1
  | .str_from_int x1 => idxLit x1
  | .str_lt x1 x2 => idxLit x1 && idxLit x2
  | .str_leq x1 x2 => idxLit x1 && idxLit x2
  | .str_replace_all x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .str_replace_re x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .str_replace_re_all x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .str_indexof_re x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .re_allchar => true
  | .re_none => true
  | .re_all => true
  | .str_to_re x1 => idxLit x1
  | .re_mult x1 => idxLit x1
  | .re_plus x1 => idxLit x1
  | .re_exp x1 x2 => isNum x1 && idxLit x2
  | .re_opt x1 => idxLit x1
  | .re_comp x1 => idxLit x1
  | .re_range x1 x2 => idxLit x1 && idxLit x2
  | .re_concat x1 x2 => idxLit x1 && idxLit x2
  | .re_inter x1 x2 => idxLit x1 && idxLit x2
  | .re_union x1 x2 => idxLit x1 && idxLit x2
  | .re_diff x1 x2 => idxLit x1 && idxLit x2
  | .re_loop x1 x2 x3 => isNum x1 && isNum x2 && idxLit x3
  | .str_in_re x1 x2 => idxLit x1 && idxLit x2
  | .seq_unit x1 => idxLit x1
  | .seq_nth x1 x2 => idxLit x1 && idxLit x2
  | .str_indexof_re_split x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .seq_diff x1 x2 => idxLit x1 && idxLit x2
  | ._at_strings_occur_index x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | ._at_strings_occur_index_re x1 x2 x3 => idxLit x1 && idxLit x2 && idxLit x3
  | .choice _ _ _ => false
  | .set_empty _ => true
  | .set_singleton x1 => idxLit x1
  | .set_union x1 x2 => idxLit x1 && idxLit x2
  | .set_inter x1 x2 => idxLit x1 && idxLit x2
  | .set_minus x1 x2 => idxLit x1 && idxLit x2
  | .set_member x1 x2 => idxLit x1 && idxLit x2
  | .set_subset x1 x2 => idxLit x1 && idxLit x2
  | .qdiv x1 x2 => idxLit x1 && idxLit x2
  | .qdiv_total x1 x2 => idxLit x1 && idxLit x2
  | .«forall» _ _ _ => false
  | .«exists» _ _ _ => false
  | .bind _ _ _ _ => false
  | .int_to_bv x1 x2 => isNum x1 && idxLit x2
  | .ubv_to_int x1 => idxLit x1
  | .sbv_to_int x1 => idxLit x1

theorem substSmt_num (σ : List (native_String × SmtType × SmtTerm)) {t : SmtTerm}
    (h : isNum t = true) : substSmt σ t = t := by
  cases t <;> simp_all [isNum, substSmt]

theorem idxLit_substSmt {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, idxLit e.2.2 = true) (t : SmtTerm) (h : idxLit t = true) :
    idxLit (substSmt σ t) = true := by
  cases t
  case UConst c U =>
    simp only [substSmt, substConst]
    cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
    | none => rfl
    | some e => exact hσ e (List.mem_of_find?_eq_some he)
  all_goals
    first
    | (simp [idxLit] at h; done)
    | (simp only [idxLit, Bool.and_eq_true] at h
       simp only [substSmt, idxLit, Bool.and_eq_true, substSmt_num σ, h,
         idxLit_substSmt hσ, and_self])
termination_by structural t

theorem plainHead_substSmt {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, plainHead e.2.2 = true) {t : SmtTerm} (h : plainHead t = true) :
    plainHead (substSmt σ t) = true := by
  cases t <;> first | (simp [plainHead] at h; done) | rfl | exact plainHead_substConst hσ _ _

/-- Substituting terms of the sorts of the constants they replace, none a selector or a tester,
keeps the sort of a term. -/
theorem typeof_substSmt {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, plainHead e.2.2 = true ∧
      __smtx_typeof e.2.2 = __smtx_typeof (.UConst e.1 e.2.1)) (t : SmtTerm)
    (h : idxLit t = true) : __smtx_typeof (substSmt σ t) = __smtx_typeof t := by
  cases t
  case UConst c U =>
    simp only [substSmt, substConst]
    cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
    | none => rfl
    | some e =>
      have hp := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      simp only
      rw [(hσ e (List.mem_of_find?_eq_some he)).2, hp.1, hp.2]
  case Apply f x =>
    simp only [idxLit, Bool.and_eq_true] at h
    have ihf := typeof_substSmt hσ f h.1
    have ihx := typeof_substSmt hσ x h.2
    by_cases hf : plainHead f = true
    · simp only [substSmt]
      rw [typeof_apply_plain (plainHead_substSmt (fun e he => (hσ e he).1) hf),
        typeof_apply_plain hf, ihf, ihx]
    · cases f <;> simp [plainHead] at hf <;> simp only [substSmt, __smtx_typeof, ihx]
  all_goals
    first
    | (simp [idxLit] at h; done)
    | (simp only [idxLit, Bool.and_eq_true] at h
       simp only [substSmt, __smtx_typeof, substSmt_num σ, h, typeof_substSmt hσ])
termination_by structural t

theorem toDef_ty_wf {D : List Data} (hD : DataOk D) {s : Sig}
    (hp : ∀ p ∈ s.params, FragTy D p.2) (hr : FragTy D s.ret) :
    __smtx_type_wf (s.toDef D).ty = true := by
  apply fragTy_wf_arrow _ (trT_wf hD hr)
  intro p hp'
  simp only [ptys, List.mem_map] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  exact trT_component hD (hp q hq)

theorem typeof_spine {D : List Data} (hD : DataOk D) {R : SmtType} :
    ∀ (ps : List (Id × Ty)) (f : SmtTerm) (ts : List SmtTerm), plainHead f = true →
      __smtx_typeof f = arrow (ptys D ps) R →
      List.Forall₂ (fun t p => __smtx_typeof t = trT D p.2 ∧ FragTy D p.2) ts ps →
      __smtx_typeof (spine f ts) = R
  | [], _, [], _, hf, .nil => hf
  | p :: ps, f, t :: ts, hpl, hf, .cons ⟨ht, hp⟩ hs => by
    apply typeof_spine hD ps (.Apply f t) ts rfl _ hs
    rw [typeof_apply_plain hpl, hf, ht]
    simp only [ptys, List.map_cons, arrow, __smtx_typeof_apply, __smtx_typeof_guard, native_ite,
      native_Teq, trT_ne hD hp, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]

theorem typeof_andT : ∀ ts : List SmtTerm, (∀ t ∈ ts, __smtx_typeof t = .Bool) →
    __smtx_typeof (andT ts) = .Bool
  | [], _ => rfl
  | t :: ts, h => by
    simp only [andT, __smtx_typeof, native_ite, native_Teq, h t (.head _),
      typeof_andT ts (fun u hu => h u (.tail _ hu)), decide_true, ↓reduceIte]

theorem typeof_orT : ∀ ts : List SmtTerm, (∀ t ∈ ts, __smtx_typeof t = .Bool) →
    __smtx_typeof (orT ts) = .Bool
  | [], _ => rfl
  | t :: ts, h => by
    simp only [orT, __smtx_typeof, native_ite, native_Teq, h t (.head _),
      typeof_orT ts (fun u hu => h u (.tail _ hu)), decide_true, ↓reduceIte]

theorem typeof_spine_chain {T0 : SmtType} :
    ∀ (Us : List SmtType) (f : SmtTerm) (ts : List SmtTerm), plainHead f = true →
      __smtx_typeof f = chainT T0 Us →
      List.Forall₂ (fun t U => __smtx_typeof t = U ∧ U ≠ .None) ts Us →
      __smtx_typeof (spine f ts) = T0
  | [], _, [], _, hf, .nil => hf
  | U :: Us, f, t :: ts, hpl, hf, .cons ⟨ht, hU⟩ hs => by
    apply typeof_spine_chain Us (.Apply f t) ts rfl _ hs
    rw [typeof_apply_plain hpl, hf, ht]
    simp [chainT, __smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, hU]

/-- The sort of the constructor of index `i` of a datatype of `D`. -/
theorem typeof_dtCons {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) {c : Id}
    {i : Nat} {fs : List (Id × Ty)} (hi : d.ctors[i]? = some (c, fs)) :
    __smtx_typeof (.DtCons (nm d.name) d.decl i) =
      chainT (.Datatype (nm d.name) d.decl) (fs.map fun f => trT D f.2) := by
  simp only [__smtx_typeof, __smtx_typeof_guard_wf, native_ite, hD.wf d hd, ↓reduceIte, cons_rec,
    ctorFields_data hD hd, hi, Option.map_some, Option.getD_some]

/-- The sort of the constructor of a datatype of tuples. -/
theorem typeof_tupCons {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D)
    {Us : List SmtType} (hs : tupSorts d = some Us) :
    __smtx_typeof (.DtCons (nm d.name) d.decl 0) = chainT (.Datatype (nm d.name) d.decl) Us := by
  simp only [__smtx_typeof, __smtx_typeof_guard_wf, native_ite, hD.wf d hd, ↓reduceIte, cons_rec,
    (tupSorts_spec hs).2, Option.map_some, Option.getD_some]

theorem tyEs_of {S : List Sig} {Γ : List (Id × Ty)} {es : List Expr} {Ts : List Ty}
    (hl : es.length = Ts.length) (h : ∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2) :
    tyEs D S Γ es = Ts := by
  rw [tyEs_eq]
  exact map_eq_of_zip hl fun p hp => tyE_eq (h p hp)

theorem forall₂_left_of_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β},
    List.Forall₂ R l m → ∀ a ∈ l, ∃ b ∈ m, R a b
  | _ :: _, _ :: _, .cons h hs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, .head _, h⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_left_of_mem hs a ha
      exact ⟨b, .tail _ hb, hr⟩

/-- The translation of an expression of type `T` is a term of the sort of `T`. -/
theorem plainHead_spine (f : SmtTerm) (hf : plainHead f = true) :
    ∀ us : List SmtTerm, plainHead (spine f us) = true
  | [] => hf
  | a :: as => plainHead_spine (.Apply f a) rfl as

/-- The term of an expression of the fragment isn't a selector or a tester. -/
theorem plainHead_tr {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : plainHead (tr D S Γ e) = true := by
  induction h with
  | letIn _ _ hv _ ihv ihb =>
    simp only [tr, tyE_eq hv]
    refine plainHead_substSmt (fun e he => ?_) ihb
    simp only [List.mem_singleton] at he
    subst he; exact ihv
  | assume _ _ _ ihb => simpa only [tr] using ihb
  | assumeAll _ _ _ _ _ ihb => simpa only [tr] using ihb
  | assumeAlls _ _ _ _ _ _ _ ihb => simpa only [tr] using ihb
  | assumeP _ _ ihb => simpa only [tr] using ihb
  | and _ _ => simp only [tr]; cases trs D S _ _ <;> rfl
  | or _ _ => simp only [tr]; cases trs D S _ _ <;> rfl
  | _ =>
    simp only [tr]
    repeat' split
    all_goals first | rfl | assumption | exact plainHead_spine _ rfl _

theorem all_of_zip {α β : Type} {Q : α → Prop} : ∀ {l : List α} {m : List β},
    l.length = m.length → (∀ p ∈ l.zip m, Q p.1) → ∀ a ∈ l, Q a
  | [], _, _, _, _, ha => by cases ha
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | a :: l, b :: m, hl, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h (x, b) (.head _)
    · exact all_of_zip (by simpa using hl) (fun p hp => h p (.tail _ hp)) x hx

theorem idxLit_andT : ∀ ts : List SmtTerm, (∀ t ∈ ts, idxLit t = true) →
    idxLit (andT ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [andT, idxLit, Bool.and_eq_true]
    exact ⟨h t (.head _), idxLit_andT ts fun u hu => h u (.tail _ hu)⟩

theorem idxLit_orT : ∀ ts : List SmtTerm, (∀ t ∈ ts, idxLit t = true) →
    idxLit (orT ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [orT, idxLit, Bool.and_eq_true]
    exact ⟨h t (.head _), idxLit_orT ts fun u hu => h u (.tail _ hu)⟩

theorem idxLit_spine : ∀ (us : List SmtTerm) (f : SmtTerm), idxLit f = true →
    (∀ u ∈ us, idxLit u = true) → idxLit (spine f us) = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, h =>
    idxLit_spine as (.Apply f a) (by simp [idxLit, hf, h a (.head _)])
      fun u hu => h u (.tail _ hu)

/-- The term of an expression of the fragment has no binder and numerals as indices. -/
theorem idxLit_tr {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : idxLit (tr D S Γ e) = true := by
  induction h with
  | var hx hT => simp [tr, hx, idxLit]
  | int i => simp [tr, idxLit]
  | bool b => rfl
  | @and Γ es _ ih =>
    simp only [tr, trs_eq]
    exact idxLit_andT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @or Γ es _ ih =>
    simp only [tr, trs_eq]
    exact idxLit_orT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @invoke Γ s args hs hl _ _ ih =>
    simp only [tr, hs, trs_eq]
    refine idxLit_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => idxLit (tr D S Γ a) = true) (by simpa using hl) ih e he
  | @app Γ f args As B s hs hf hl _ ihf ih =>
    simp only [tr, tyE_eq hf, hs, trs_eq]
    refine idxLit_spine _ _ rfl fun t ht => ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ihf
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact all_of_zip (Q := fun a => idxLit (tr D S Γ a) = true) hl ih e he
  | assume _ _ _ ihb => simpa [tr] using ihb
  | letIn _ _ hv _ ihv ihb =>
    simp only [tr, tyE_eq hv]
    refine idxLit_substSmt (fun e he => ?_) _ ihb
    simp only [List.mem_singleton] at he
    subst he; exact ihv
  | @adt Γ c d i fs args hc hl _ ih =>
    simp only [tr, hc, trs_eq]
    refine idxLit_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => idxLit (tr D S Γ a) = true) (by simpa using hl) ih e he
  | @tuple Γ es Ts hT hl hes ih =>
    obtain ⟨_, d, _, _, _, hT'⟩ := fragTy_tuple hT
    simp only [tr, tyEs_of hl hes, hT', trs_eq]
    refine idxLit_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => idxLit (tr D S Γ a) = true) hl ih e he
  | tupSel _ _ _ ih => simp only [tr]; split <;> simp_all [idxLit]
  | isCons hc _ ih => simpa [tr, hc, idxLit] using ih
  | sel hx _ ih => simpa [tr, hx, idxLit] using ih
  | frac _ => simp only [tr, lit]; split <;> (try split) <;> (try split) <;> simp [idxLit]
  | setEmpty _ => simp [tr, trs, idxLit]
  | setOne _ _ ih => simpa [tr, trs, idxLit] using ih
  | _ => simp only [tr]; (try split) <;> (try split) <;> simp_all [idxLit, isNum]

theorem tr_typeof {S : List Sig} (hS : SigOk D S) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : __smtx_typeof (tr D S Γ e) = trT D T := by
  induction h with
  | var hx hT => simp only [tr, hx]; exact typeof_uconst_wf (trT_wf hS.data hT)
  | int i => rfl
  | bool b => rfl
  | ite hc ha hb ihc iha ihb =>
    simp only [tr, __smtx_typeof, ihc, iha, ihb, trT, __smtx_typeof_ite, native_ite, native_Teq,
      decide_true, ↓reduceIte]
  | and _ ih =>
    simp only [tr, trs_eq]; apply typeof_andT
    intro t ht; simp only [List.mem_map] at ht; obtain ⟨e, he, rfl⟩ := ht; exact ih e he
  | or _ ih =>
    simp only [tr, trs_eq]; apply typeof_orT
    intro t ht; simp only [List.mem_map] at ht; obtain ⟨e, he, rfl⟩ := ht; exact ih e he
  | not _ ih => simp only [tr, __smtx_typeof, ih, trT, native_ite, native_Teq, decide_true,
      ↓reduceIte]
  | implies _ _ iha ihb => simp only [tr, __smtx_typeof, iha, ihb, trT, native_ite, native_Teq,
      decide_true, ↓reduceIte]
  | equals ha _ _ iha ihb =>
    simp only [tr, __smtx_typeof, iha, ihb, __smtx_typeof_eq, __smtx_typeof_guard, native_ite,
      native_Teq, trT_ne hS.data (ha.fragTy hS), decide_false, decide_true, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  | plus ha _ iha ihb | minus ha _ iha ihb | times ha _ iha ihb | div ha _ iha ihb
    | rem ha _ iha ihb | mod ha _ iha ihb | rPlus ha _ iha ihb | rMinus ha _ iha ihb
    | rTimes ha _ iha ihb | rDiv ha _ iha ihb =>
    simp only [tr, isBv_eq ha, isReal_eq ha, Ty.isBv, Ty.isReal, Bool.false_eq_true, ↓reduceIte,
      __smtx_typeof, iha, ihb, trT]
    rfl
  | frac _ => simp only [tr]; split <;> simp only [__smtx_typeof, lit_typeof] <;> rfl
  | uminus ha ih | rNeg ha ih =>
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_typeof, ih, trT]
    rfl
  | lt ha _ iha ihb | gt ha _ iha ihb | le ha _ iha ihb | ge ha _ iha ihb | rLt ha _ iha ihb
    | rGt ha _ iha ihb | rLe ha _ iha ihb | rGe ha _ iha ihb =>
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_typeof, iha, ihb,
      trT]
    rfl
  | @bvLit Γ _ w x hw h0 hx =>
    have hm : native_zeq x (native_mod_total x (native_int_pow2 w)) = true := by
      simp [native_zeq, native_mod_total, int_pow2_eq (Int.le_of_lt hw), Int.emod_eq_of_lt h0 hx]
    simp [tr, trT, __smtx_typeof, native_ite, native_and, native_zleq, Int.le_of_lt hw, hm,
      native_int_to_nat]
  | bvPlus ha _ iha ihb | bvMinus ha _ iha ihb | bvTimes ha _ iha ihb | bvDiv ha _ iha ihb
    | bvRem ha _ iha ihb | bvMod ha _ iha ihb | sDiv ha _ iha ihb | sRem ha _ iha ihb
    | sMod ha _ iha ihb | bvAnd ha _ iha ihb | bvOr ha _ iha ihb | bvXor ha _ iha ihb
    | bvShl ha _ iha ihb | bvAShr ha _ iha ihb | bvLShr ha _ iha ihb =>
    simp [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, __smtx_typeof, iha, ihb, trT,
      __smtx_typeof_bv_op_2, native_ite, native_nateq]
  | @narrow Γ _ _ w v ha hv hvw ih =>
    simp [tr, __smtx_typeof, ih, trT, __smtx_typeof_extract, native_ite, native_zleq,
      native_zlt, native_zplus, native_zneg, native_nat_to_int, native_int_to_nat, hv]
    have h2 : v - 1 < w := by omega
    exact fun h => absurd h (Int.not_le.mpr h2)
  | @widen Γ _ s w v ha hwv ih =>
    have hw : 0 < w := ha.fragTy hS
    cases s <;>
      simp [tr, isSigned_eq ha, width_eq ha, Ty.width, Ty.isSigned, __smtx_typeof, ih, trT,
        __smtx_typeof_zero_extend, __smtx_typeof_sign_extend, native_ite, native_zleq,
        native_zplus, native_nat_to_int, native_int_to_nat, Int.le_of_lt hwv] <;>
      rw [max_eq_left (Int.le_of_lt hw), Int.sub_add_cancel]
  | u2s _ ih | s2u _ ih => simpa only [tr, trT] using ih
  | @bv2int Γ _ s w ha ih =>
    cases s <;> simp [tr, isSigned_eq ha, Ty.isSigned, __smtx_typeof, ih, trT,
      __smtx_typeof_bv_op_1_ret]
  | @int2bv Γ _ s w ha hw ih =>
    simp [tr, __smtx_typeof, ih, trT, __smtx_typeof_int_to_bv, native_ite, native_zleq,
      Int.le_of_lt hw, native_int_to_nat]
  | strLit h =>
    have hv : native_string_valid ((‹List Int›).map Int.toNat) = true := by
      simp only [native_string_valid, List.all_eq_true, List.mem_map]
      rintro _ ⟨c, hc, rfl⟩
      have := h c hc
      simp only [native_char_valid, decide_eq_true_eq]
      exact (by omega : c.toNat < 196608)
    simp [tr, __smtx_typeof, trT, hv, native_ite]
  | strConcat _ _ iha ihb =>
    simp [tr, __smtx_typeof, iha, ihb, trT, __smtx_typeof_seq_op_2, native_ite, native_Teq]
  | strLen _ ih => simp [tr, __smtx_typeof, ih, trT, __smtx_typeof_seq_op_1_ret]
  | substr _ hb _ iha ihb ihc =>
    simp only [tr, __smtx_typeof, iha, ihb, ihc, trT]
    rfl
  | bvNeg ha ih | bvNot ha ih =>
    simp [tr, isBv_eq ha, Ty.isBv, __smtx_typeof, ih, trT, __smtx_typeof_bv_op_1]
  | bvLt ha _ iha ihb | bvGt ha _ iha ihb | bvLe ha _ iha ihb | bvGe ha _ iha ihb
    | sLt ha _ iha ihb | sGt ha _ iha ihb | sLe ha _ iha ihb | sGe ha _ iha ihb =>
    simp [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, __smtx_typeof, iha, ihb, trT,
      __smtx_typeof_bv_op_2_ret, native_ite, native_nateq]
  | @invoke Γ s args hs hl _ _ ih =>
    have hmem := (findSig_spec hs).1
    simp only [tr, hs, trs_eq]
    apply typeof_spine hS.data s.params _ _ rfl
      (typeof_uconst_wf (toDef_ty_wf hS.data (hS.params s hmem) (hS.ret s hmem)))
    apply forall₂_map_left
    exact forall₂_of_zip_map (g := Prod.snd) (R := fun a T => __smtx_typeof (tr D S Γ a) = trT D T)
      (by simpa using hl) ih (hS.params s hmem)
  | @app Γ f args As B s hs hf hl _ ihf ih =>
    obtain ⟨hmem, -, hps, hret⟩ := findApp_spec hs
    simp only [tr, tyE_eq hf, hs, trs_eq]
    subst hret
    apply typeof_spine hS.data s.params _ _ rfl
      (typeof_uconst_wf (toDef_ty_wf hS.data (hS.params s hmem) (hS.ret s hmem)))
    show List.Forall₂ _ ((f :: args).map (tr D S Γ)) s.params
    apply forall₂_map_left
    refine forall₂_of_zip_map (g := Prod.snd)
      (R := fun a T => __smtx_typeof (tr D S Γ a) = trT D T)
      (by have := congrArg List.length hps; simp only [List.length_map, List.length_cons] at this ⊢
          omega) ?_
      (hS.params s hmem)
    rw [hps]
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ihf
    · exact ih p hp
  | assume _ _ _ ihb => simpa only [tr] using ihb
  | letIn _ _ hv hb ihv ihb =>
    simp only [tr, tyE_eq hv]
    rw [typeof_substSmt _ _ (idxLit_tr hb)]
    · exact ihb
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨plainHead_tr hv, by rw [ihv, typeof_uconst_wf (trT_wf hS.data (hv.fragTy hS))]⟩
  | assumeAll _ _ _ _ _ ihb => simpa only [tr] using ihb
  | assumeAlls _ _ _ _ _ _ _ ihb => simpa only [tr] using ihb
  | assumeP _ _ ihb => simpa only [tr] using ihb
  | @adt Γ c d i fs args hc hl _ ih =>
    obtain ⟨hd, hi⟩ := findCtor_spec hc
    simp only [tr, hc, trs_eq]
    rw [trT_data hS.data hd]
    apply typeof_spine_chain _ _ _ rfl (typeof_dtCons hS.data hd hi)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact (forall₂_of_zip_map (g := Prod.snd)
      (R := fun a T => __smtx_typeof (tr D S Γ a) = trT D T) hl ih
      (hS.data.fields d hd (c, fs) (List.mem_of_getElem? hi))).imp
      fun _ _ h => ⟨h.1, trT_ne hS.data h.2⟩
  | @tuple Γ es Ts hT hl hes ih =>
    obtain ⟨hTs, d, hf, hd, hs, hT'⟩ := fragTy_tuple hT
    simp only [tr, tyEs_of hl hes, hT', trs_eq]
    apply typeof_spine_chain _ _ _ rfl (typeof_tupCons hS.data hd hs)
    rw [trTs_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact forall₂_of_zip hl fun p hp =>
      ⟨ih p hp, trT_ne hS.data (hTs _ (List.of_mem_zip hp).2)⟩
  | @tupSel Γ e Ts i T he hi hT ih =>
    obtain ⟨hTs, d, hf, hd, hs, hT'⟩ := fragTy_tuple (he.fragTy hS)
    rw [hT'] at ih
    simp only [tr, tyE_eq he, hT']
    generalize (i - 1).toNat = j at hT
    have hret : __smtx_ret_typeof_sel (nm d.name) d.decl 0 j = trT D T := by
      simp [__smtx_ret_typeof_sel, ret_typeof_sel_rec, (tupSorts_spec hs).2, trTs_eq, hT]
    simp [__smtx_typeof, ih, hret, __smtx_typeof_guard_wf,
      trT_wf hS.data (hTs T (List.mem_of_getElem? hT)),
      __smtx_typeof_guard, __smtx_typeof_apply, native_ite, native_Teq]
  | @setEmpty Γ A hA =>
    have hwf := trT_wf hS.data (T := .SetType A) hA
    simp only [trT] at hwf
    simp [tr, trs, __smtx_typeof, __smtx_typeof_guard_wf, hwf, native_ite, trT]
  | @setOne Γ a A ha hE ih =>
    have hwf := trT_wf hS.data (T := .SetType A) ⟨ha.fragTy hS, hE⟩
    simp only [trT] at hwf
    simp [tr, trs, __smtx_typeof, ih, __smtx_typeof_guard_wf, hwf, native_ite, trT]
  | @setAdd Γ s a A hs ha _ ihs iha =>
    have hwf := trT_wf hS.data (T := .SetType A) (hs.fragTy hS)
    simp only [trT] at hwf ihs
    simp [tr, __smtx_typeof, ihs, iha, __smtx_typeof_guard_wf, hwf, native_ite, trT,
      __smtx_typeof_sets_op_2, native_Teq]
  | elementOf _ _ _ iha ihs =>
    simp only [trT] at ihs
    simp [tr, __smtx_typeof, ihs, iha, __smtx_typeof_set_member, native_ite, native_Teq, trT]
  | subsetOf _ _ _ ihs ihu =>
    simp only [trT] at ihs ihu
    simp [tr, __smtx_typeof, ihs, ihu, __smtx_typeof_sets_op_2_ret, native_ite, native_Teq, trT]
  | setUnion _ _ _ ihs ihu | setInter _ _ _ ihs ihu | setDiff _ _ _ ihs ihu =>
    simp only [trT] at ihs ihu
    simp [tr, __smtx_typeof, ihs, ihu, __smtx_typeof_sets_op_2, native_ite, native_Teq, trT]
  | mapApply _ _ ihm ihk =>
    simp only [trT] at ihm
    simp [tr, __smtx_typeof, ihm, ihk, __smtx_typeof_select, native_ite, native_Teq]
  | mapUpdated _ _ _ ihm ihk ihw =>
    simp only [trT] at ihm
    simp [tr, __smtx_typeof, ihm, ihk, ihw, __smtx_typeof_store, native_ite, native_Teq, trT]
  | @isCons Γ a c d i fs hc _ ih =>
    obtain ⟨hd, hi⟩ := findCtor_spec hc
    rw [trT_data hS.data hd] at ih
    have hne : chainT (.Datatype (nm d.name) d.decl) (fs.map fun f => trT D f.2) ≠ .None :=
      chainT_ne (by simp) _
    show _ = SmtType.Bool
    simp [tr, hc, __smtx_typeof, ih, cons_rec, ctorFields_data hS.data hd, hi,
      __smtx_typeof_guard, __smtx_typeof_apply, native_ite, native_Teq, hne]
  | @sel Γ a x d i j T hx ha ih =>
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
    have hT : FragTy D T :=
      hS.data.fields _ hd (c, fs) (List.mem_of_getElem? hi) _ (List.mem_of_getElem? hj)
    rw [trT_data hS.data hd] at ih
    have hret : __smtx_ret_typeof_sel (nm d.name) d.decl i j = trT D T := by
      simp [__smtx_ret_typeof_sel, ret_typeof_sel_rec, ctorFields_data hS.data hd, hi, hj]
    simp [tr, hx, __smtx_typeof, ih, hret, __smtx_typeof_guard_wf, trT_wf hS.data hT,
      __smtx_typeof_guard, __smtx_typeof_apply, native_ite, native_Teq]

/-! ## Evaluation, inverted -/

/-- Close the branches of a match on a result in `h` where `h` says it is a value but the branch
gives no value. -/
macro "ok_split " h:ident : tactic =>
  `(tactic| (split at $h:ident <;> try contradiction))

/-! ## Strings -/

theorem unpack_pack (T : SmtType) : ∀ l : List SmtValue, native_unpack_seq (native_pack_seq T l) = l
  | [] => rfl
  | v :: l => by simp [native_pack_seq, native_unpack_seq, unpack_pack T l]

theorem elem_pack (T : SmtType) :
    ∀ l : List SmtValue, __smtx_elem_typeof_seq_value (native_pack_seq T l) = T
  | [] => rfl
  | v :: l => by simp [native_pack_seq, __smtx_elem_typeof_seq_value, elem_pack T l]

theorem append_chars_eq : ∀ a b : List Int, append_chars a b = a ++ b
  | [], b => by unfold append_chars; rfl
  | x :: a, b => by unfold append_chars; simp [append_chars_eq a b]

theorem length_eq : ∀ a : List Int, Semantics.length a = a.length
  | [] => by unfold Semantics.length; rfl
  | x :: a => by unfold Semantics.length; rw [length_eq a]; simp; omega

theorem take_eq : ∀ (n : Int) (xs : List Int), Semantics.take n xs = xs.take n.toNat
  | n, [] => by unfold Semantics.take; split <;> simp
  | n, x :: xs => by
    unfold Semantics.take
    split
    · have : n.toNat = 0 := by omega
      simp [this]
    · have : n.toNat = (n - 1).toNat + 1 := by omega
      rw [this]
      simp [take_eq (n - 1) xs]

theorem drop_eq : ∀ (n : Int) (xs : List Int), Semantics.drop n xs = xs.drop n.toNat
  | n, [] => by unfold Semantics.drop; split <;> simp
  | n, x :: xs => by
    unfold Semantics.drop
    split
    · have : n.toNat = 0 := by omega
      simp [this]
    · have : n.toNat = (n - 1).toNat + 1 := by omega
      rw [this]
      simp [drop_eq (n - 1) xs]

/-- The string of Logos of the characters `cs`. -/
def strL (cs : List Int) : List SmtValue := (cs.map Int.toNat).map SmtValue.Char

/-- The extraction of Logos is the substring of the semantics. -/
theorem str_extract_eq (cs : List Int) (b n : Int) :
    native_seq_extract (strL cs) b n =
      if b < 0 ∨ n ≤ 0 then [] else strL ((cs.drop b.toNat).take n.toNat) := by
  unfold native_seq_extract strL
  simp only [List.length_map, Int.ofNat_eq_natCast]
  by_cases h1 : b < 0 ∨ n ≤ 0
  · rw [ite_eq_left h1]
    rcases h1 with h1 | h1 <;> simp [h1]
  · rw [ite_eq_right h1]
    split
    · rename_i h2
      have : cs.length ≤ b.toNat := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
        rcases h2 with h2 | h2
        · exact absurd h2 h1
        · have h3 : (cs.length : Int) ≤ b := h2
          omega
      simp [List.drop_eq_nil_of_le this]
    · rename_i h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
      have h3 : b < (cs.length : Int) := Int.not_le.mp h2.2
      simp only [List.map_drop, List.map_take]
      rw [List.take_eq_take_iff]
      simp only [List.length_drop, List.length_map]
      omega

section Eval
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem eval_bool_ok {env : Env} {e : Expr} {b : Bool} (h : feval_bool G O P n env e = .Ok b) :
    feval G O P n env e = .Ok (.BoolV b) := by
  rw [Semantics.feval_boolA] at h
  ok_split h
  rename_i v hv
  split at h
  · cases h; exact hv
  · contradiction

theorem eval_set_ok {env : Env} {e : Expr} {v : Value} (h : feval_set G O P n env e = .Ok v) :
    feval G O P n env e = .Ok v := by
  rw [Semantics.feval_setA] at h
  ok_split h
  rename_i w hw
  split at h
  · cases h; exact hw
  · contradiction

theorem eval_string_ok {env : Env} {e : Expr} {cs : List Int}
    (h : feval_string G O P n env e = .Ok cs) : feval G O P n env e = .Ok (.StringV cs) := by
  rw [Semantics.feval_stringA] at h
  ok_split h
  rename_i v hv
  split at h
  · cases h; exact hv
  · contradiction

theorem eval_int_ok {env : Env} {e : Expr} {i : Int} (h : feval_int G O P n env e = .Ok i) :
    feval G O P n env e = .Ok (.IntV i) := by
  rw [Semantics.feval_intA] at h
  ok_split h
  rename_i v hv
  split at h
  · cases h; exact hv
  · contradiction

theorem lookup_var_det {bs : List Binding} {x : Id} {v v' : Value}
    (h : lookup_var bs x = .Ok v) (h' : lookup_var bs x = .Ok v') : v = v' := by
  rw [h] at h'; cases h'; rfl

/-- What binding the parameters `ps` to typed values gives. -/
theorem bind_lookup : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs → List.Forall₂ (HasV D) vs (ps.map Prod.snd) →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ HasV D v T
  | [], _, _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, v :: vs, bs, h, .cons hv hvs, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup_cons_self, Option.some.injEq] at hx
      subst hx
      exact ⟨v, by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], hv⟩
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      obtain ⟨w, hw, hwT⟩ := bind_lookup ps vs bs' hbs' hvs x T hx'
      exact ⟨w, by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw, hwT⟩

end Eval

/-! ## Agreement -/

/-- The application of the value `fv` to the values `vs`, one at a time. -/
noncomputable def applyAll (M : SmtModel) : SmtValue → List SmtValue → SmtValue
  | fv, [] => fv
  | fv, v :: vs => applyAll M (__smtx_model_eval_apply M fv v) vs

theorem eval_spine (M : SmtModel) : ∀ (f : SmtTerm) (ts : List SmtTerm), plainHead f = true →
    __smtx_model_eval M (spine f ts) =
      applyAll M (__smtx_model_eval M f) (ts.map (__smtx_model_eval M))
  | _, [], _ => rfl
  | f, t :: ts, h => by
    simp only [spine, List.map_cons, applyAll]
    rw [eval_spine M (.Apply f t) ts rfl, eval_apply_plain M h t]

section Agree
variable (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)

/-- The variables of `Γ` have values of their types in `env`. -/
def EnvTy (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ x T, Γ.lookup x = some T → ∀ v, lookup_var (env_vars env) x = .Ok v → HasV D v T

/-- The constants of the variables of `Γ` have their values in `env`. -/
def VarsOk (Γ : List (Id × Ty)) (env : Env) (M : SmtModel) : Prop :=
  ∀ x T, Γ.lookup x = some T → ∀ v, lookup_var (env_vars env) x = .Ok v →
    __smtx_model_eval M (.UConst (nm x) (trT D T)) = trV D v

/-- The calls with `n` fuel of the functions of `S` to arguments of their types give values of
their types, and those of the functions that are marked so don't get stuck. -/
def CallTy (n : Int) : Prop :=
  (∀ s ∈ S, s.prop = false → ∀ tenv vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n s.name [] tenv vs = .Ok v → HasV D v s.ret) ∧
  (∀ s ∈ S, s.app = true → ∀ f vs v, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    fapply G O P n f vs = .Ok v → HasV D v s.ret) ∧
  (∀ s ∈ S, s.app = true → ∀ fuel T f g c, s.params.head?.map Prod.snd = some T → HasV D f T →
    HasV D g T → O.value_eq P fuel f g = .Ok c → c = decide (trV D f = trV D g)) ∧
  ∀ s ∈ S, s.safe = true → ∀ tenv vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n s.name [] tenv vs ≠ .Stuck

/-- The calls of `s` have no value at the arguments `vs`, nor at others with the same SMT values. -/
def NoCall (s : Sig) (vs : List Value) : Prop :=
  ∀ ws n tenv v, List.Forall₂ (HasV D) ws (s.params.map Prod.snd) → vs.map (trV D) = ws.map (trV D) →
    fcall G O P n s.name [] tenv ws ≠ .Ok v

noncomputable instance (s : Sig) (vs : List Value) : Decidable (NoCall G O P D s vs) :=
  Classical.propDecidable _

/-- The function `s`, whose calls have no value, is to say where those of `s'` have none
(`Sig.noVal`). -/
def CallFails (s s' : Sig) : Prop :=
  s.noVal = some s'.name ∧ s.ret = .BooleanType ∧ s.params.map Prod.snd = s'.params.map Prod.snd ∧
    s.app = false ∧ s.fail = false ∧ s.prop = false ∧
      ∀ n tenv vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) → fcall G O P n s.name [] tenv vs ≠ .Ok v

/-- The calls with `n` fuel of the functions of `S` agree with the constants of the functions in
`M`, and those that say where the applications of function values fail, or where the calls of a
function have no value, say so in `M`. -/
def CallsOk (n : Int) (M : SmtModel) : Prop :=
  (∀ s ∈ S, s.prop = false → ∀ tenv vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n s.name [] tenv vs = .Ok v →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) =
      trV D v) ∧
  (∀ s ∈ S, s.app = true → ∀ f vs v, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    fapply G O P n f vs = .Ok v →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty))
      ((f :: vs).map (trV D)) = trV D v) ∧
  (∀ s ∈ S, s.fail = true → ∀ f vs, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty))
      ((f :: vs).map (trV D)) = .Boolean (decide (Fails G O P f vs))) ∧
  ∀ s ∈ S, ∀ s' ∈ S, CallFails G O P D s s' → ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) =
      .Boolean (decide (NoCall G O P D s' vs))

/-- What the agreement says of `e`: its values are of type `T`, and are those of its term in the
models where the calls and the variables agree. -/
def Ev (n : Int) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Prop :=
  ∀ env v, EnvTy D Γ env → feval G O P n env e = .Ok v →
    HasV D v T ∧ ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
      __smtx_model_eval M (tr D S Γ e) = trV D v

variable {G O P D S}

/-- The calls agree with the functions of a model whose functions are those of a model that they
agree with. -/
theorem CallsOk.of_same {n : Int} {M M' : SmtModel}
    (h : ∀ s ∈ S, ∀ ws,
      applyAll M' (__smtx_model_eval M' (.UConst (nm s.name) (s.toDef D).ty)) ws =
        applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) ws)
    (hc : CallsOk G O P D S n M) : CallsOk G O P D S n M' :=
  ⟨fun s hs hp tenv vs v hvs hcall => (h s hs _).trans (hc.1 s hs hp tenv vs v hvs hcall),
    fun s hs happ f vs v hvs hcall => (h s hs _).trans (hc.2.1 s hs happ f vs v hvs hcall),
    fun s hs hfl f vs hvs => (h s hs _).trans (hc.2.2.1 s hs hfl f vs hvs),
    fun s hs s' hs' hf vs hvs => (h s hs _).trans (hc.2.2.2 s hs s' hs' hf vs hvs)⟩

theorem ev_list {n : Int} {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) :
    ∀ (args : List Expr) (Ts : List Ty) (vs : List Value), args.length = Ts.length →
      (∀ p ∈ args.zip Ts, Ev G O P D S n Γ p.1 p.2) → feval_list G O P n env args = .Ok vs →
      List.Forall₂ (HasV D) vs Ts ∧ ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
        (args.map (tr D S Γ)).map (__smtx_model_eval M) = vs.map (trV D)
  | [], [], vs, _, _, h => by
    rw [feval_listA] at h; cases h; exact ⟨.nil, fun _ _ _ _ => rfl⟩
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | a :: args, T :: Ts, vs, hl, hev, h => by
    rw [feval_listA] at h
    ok_split h
    rename_i v hv
    ok_split h
    rename_i ws hws
    cases h
    obtain ⟨hvT, hvM⟩ := hev (a, T) (.head _) env v hE hv
    obtain ⟨hwT, hwM⟩ := ev_list hE args Ts ws (by simpa using hl)
      (fun p hp => hev p (.tail _ hp)) hws
    exact ⟨.cons hvT hwT, fun M hw hc hV => by
      simp only [List.map_cons, hvM M hw hc hV, hwM M hw hc hV]⟩

theorem ev_and (hty : LogosTyping) {n : Int} {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) :
    ∀ (es : List Expr) (v : Value), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, Ev G O P D S n Γ e .BooleanType) → (hS : SigOk D S) →
      feval_and G O P n env es = .Ok v →
      HasV D v .BooleanType ∧ ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
        __smtx_model_eval M (andT (es.map (tr D S Γ))) = trV D v
  | [], v, _, _, _, h => by rw [feval_andA] at h; cases h; exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | e :: es, v, hty', hev, hS, h => by
    rw [feval_andA] at h
    ok_split h
    rename_i b hb
    obtain ⟨_, heM⟩ := hev e (.head _) env _ hE (eval_bool_ok hb)
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h
      cases h
      refine ⟨trivial, fun M hw hc hV => ?_⟩
      have hrest : __smtx_typeof (andT (es.map (tr D S Γ))) = .Bool := by
        apply typeof_andT
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨e', he', rfl⟩ := ht
        exact tr_typeof hS (hty' e' (.tail _ he'))
      obtain ⟨b', hb'⟩ := Inox.Extend.eval_bool hty hw hrest
      simp only [List.map_cons, andT, __smtx_model_eval, heM M hw hc hV, hb', trV]
      rfl
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
      obtain ⟨hv, hvM⟩ := ev_and hty hE es v (fun e' he' => hty' e' (.tail _ he'))
        (fun e' he' => hev e' (.tail _ he')) hS h
      refine ⟨hv, fun M hw hc hV => ?_⟩
      obtain ⟨b', rfl⟩ := hasV_bool hv
      simp only [List.map_cons, andT, __smtx_model_eval, heM M hw hc hV, hvM M hw hc hV, trV]
      rfl

theorem ev_or (hty : LogosTyping) {n : Int} {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) :
    ∀ (es : List Expr) (v : Value), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, Ev G O P D S n Γ e .BooleanType) → (hS : SigOk D S) →
      feval_or G O P n env es = .Ok v →
      HasV D v .BooleanType ∧ ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
        __smtx_model_eval M (orT (es.map (tr D S Γ))) = trV D v
  | [], v, _, _, _, h => by rw [feval_orA] at h; cases h; exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | e :: es, v, hty', hev, hS, h => by
    rw [feval_orA] at h
    ok_split h
    rename_i b hb
    obtain ⟨_, heM⟩ := hev e (.head _) env _ hE (eval_bool_ok hb)
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h
      obtain ⟨hv, hvM⟩ := ev_or hty hE es v (fun e' he' => hty' e' (.tail _ he'))
        (fun e' he' => hev e' (.tail _ he')) hS h
      refine ⟨hv, fun M hw hc hV => ?_⟩
      obtain ⟨b', rfl⟩ := hasV_bool hv
      simp only [List.map_cons, orT, __smtx_model_eval, heM M hw hc hV, hvM M hw hc hV, trV]
      rfl
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
      cases h
      refine ⟨trivial, fun M hw hc hV => ?_⟩
      have hrest : __smtx_typeof (orT (es.map (tr D S Γ))) = .Bool := by
        apply typeof_orT
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨e', he', rfl⟩ := ht
        exact tr_typeof hS (hty' e' (.tail _ he'))
      obtain ⟨b', hb'⟩ := Inox.Extend.eval_bool hty hw hrest
      simp only [List.map_cons, orT, __smtx_model_eval, heM M hw hc hV, hb', trV]
      rfl

/-- A value is not a regular language, so the equality of the models on it is that of the
values. -/
theorem eval_eq_veq {a : SmtValue} (h : __smtx_typeof_value a ≠ .RegLan) (b : SmtValue) :
    __smtx_model_eval_eq a b = .Boolean (native_veq a b) := by
  cases a <;> first | (simp [__smtx_typeof_value] at h; done) | simp [__smtx_model_eval_eq]

/-- The SMT value of a value of a type is not a regular language. -/
theorem trV_ne_regLan {D : List Data} (hD : DataOk D) {x : Value} {T : Ty} (hx : HasV D x T) :
    __smtx_typeof_value (trV D x) ≠ .RegLan := by
  rw [(agrees_trV hD default x T hx).1]
  rcases fragTy_cases (hasV_fragTy hx) with
    rfl | rfl | rfl | ⟨sg, w, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, _, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
      ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
  · simp [trT]
  · simp [trT]
  · simp [trT]
  · simp [trT]
  · simp [trT]
  · rw [trT_data hD hd]; simp
  · simp [trT]
  · simp [trT]
  · simp [trT]
  · obtain ⟨_, d, _, _, _, hT⟩ := fragTy_tuple (hasV_fragTy hx)
    rw [hT]; simp

open Classical in
/-- The equality of the models on the values of a type is that of their SMT values. -/
theorem eval_eq_trV {D : List Data} (hD : DataOk D) {x y : Value} {T : Ty} (hx : HasV D x T) :
    __smtx_model_eval_eq (trV D x) (trV D y) = trV D (.BoolV (decide (trV D x = trV D y))) := by
  have hne := trV_ne_regLan hD hx
  rw [eval_eq_veq hne]
  simp only [native_veq, trV]

/-! The operations of the sets, on the lists of their elements. -/

section Sets
variable {G : Graph} {O : Oracle}

mutual
/-- A type of the bridge has no type parameter to resolve. -/
theorem resolve_frag {D : List Data} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ T, FragTy D T → O.resolve tenv T = T
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _ => by
    rw [hO.resolve]
  | .SetType A, h => by rw [hO.resolve]; dsimp only; rw [resolve_frag hO tenv A h.1]
  | .MapType A B, h => by
    rw [hO.resolve]; dsimp only; rw [resolve_frag hO tenv A h.1, resolve_frag hO tenv B h.2.1]
  | .FunctionType As B, h => by
    rw [hO.resolve]; dsimp only; rw [resolve_frags hO tenv As h.1, resolve_frag hO tenv B h.2]
  | .TupleType Ts, h => by rw [hO.resolve]; dsimp only; rw [resolve_frags hO tenv Ts h.1]
  | .ADTType s [], _ => by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h
  | .RefinementType _ _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => absurd h id
theorem resolve_frags {D : List Data} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ Ts, FragTys D Ts → O.resolve_all tenv Ts = Ts
  | [], _ => by rw [hO.resolve_all]
  | T :: Ts, h => by
    rw [hO.resolve_all]; dsimp only; rw [resolve_frag hO tenv T h.1, resolve_frags hO tenv Ts h.2]
end

/-- The semantics compares the values of the type `A` as their SMT values, where it compares
them: always at a type without functions, and where the comparison has a result at a type of
functions that a dispatcher applies. -/
def CmpV (O : Oracle) (P : Program) (D : List Data) (A : Ty) : Prop :=
  ∀ fuel x y c, HasV D x A → HasV D y A → O.value_eq P fuel x y = .Ok c →
    c = decide (trV D x = trV D y)

theorem cmpV_of_eqTy {D : List Data} (hD : DataOk D) (hO : O.Sound) (P : Program)
    (hPD : ProgData D P) {A : Ty} (hE : EqTy D A) : CmpV O P D A := fun _ x y c hx hy h => by
  rw [value_eq_hasV hD hO P hPD hE hx hy] at h
  cases h
  rfl

open Classical in
theorem set_contains_cmp {D : List Data} (hO : O.Sound) (P : Program)
    {xs : List Value} {v : Value} {A : Ty} {b : Bool} (hC : CmpV O P D A)
    (hxs : ∀ x ∈ xs, HasV D x A) (hv : HasV D v A) (h : O.set_contains P fuel xs v = .Ok b) :
    b = decide (trV D v ∈ xs.map (trV D)) :=
  set_contains_ok hO P v xs b (fun x hx c hc => hC _ x v c (hxs x hx) hv hc) h

open Classical in
theorem subset_cmp {D : List Data} (hO : O.Sound) (P : Program)
    {xs ys : List Value} {A : Ty} {b : Bool} (hC : CmpV O P D A)
    (hxs : ∀ x ∈ xs, HasV D x A) (hys : ∀ y ∈ ys, HasV D y A) (h : O.subset P fuel xs ys = .Ok b) :
    b = decide (∀ w ∈ xs.map (trV D), w ∈ ys.map (trV D)) :=
  subset_ok hO P ys xs b (fun x hx y hy c hc => hC _ y x c (hys y hy) (hxs x hx) hc) h

open Classical in
theorem set_insert_hasV {D : List Data} (hO : O.Sound) (P : Program)
    {xs ys : List Value} {v : Value} {A : Ty} (hC : CmpV O P D A) (hxs : ∀ x ∈ xs, HasV D x A)
    (hv : HasV D v A) (h : set_insert O P fuel xs v = .Ok ys) :
    (∀ y ∈ ys, HasV D y A) ∧
      ∀ w, w ∈ ys.map (trV D) ↔ w = trV D v ∨ w ∈ xs.map (trV D) := by
  rw [set_insert] at h
  split at h
  · cases h
    refine ⟨fun y hy => ?_, fun w => by simp⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hv
    · exact hxs y hy'
  ok_split h
  rename_i b hb
  have hb' := set_contains_cmp hO P hC (fun x hx => hxs x (mem_without_functions.mp hx).1) hv hb
  subst hb'
  by_cases hin : trV D v ∈ (without_functions xs).map (trV D)
  · rw [dite_eq_left_of_eq_true (by simp only [decide_eq_true hin])] at h
    cases h
    replace hin : trV D v ∈ xs.map (trV D) := by
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hin
      exact List.mem_map.mpr ⟨x, (mem_without_functions.mp hx).1, he⟩
    exact ⟨hxs, fun w => ⟨.inr, fun h => h.elim (fun e => e ▸ hin) id⟩⟩
  · rw [dite_eq_right_of_eq_false (by simp only [decide_eq_false hin]; simp)] at h
    cases h
    refine ⟨fun y hy => ?_, fun w => by simp⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hv
    · exact hxs y hy'

theorem set_insert_all_hasV {D : List Data} (hO : O.Sound) (P : Program)
    {A : Ty} (hC : CmpV O P D A) : ∀ (vs xs zs : List Value), (∀ x ∈ xs, HasV D x A) →
      (∀ v ∈ vs, HasV D v A) → set_insert_all O P fuel xs vs = .Ok zs →
      (∀ z ∈ zs, HasV D z A) ∧
        ∀ w, w ∈ zs.map (trV D) ↔ w ∈ xs.map (trV D) ∨ w ∈ vs.map (trV D)
  | [], xs, zs, hxs, _, h => by
    rw [set_insert_all] at h
    cases h
    exact ⟨hxs, fun w => by simp⟩
  | v :: vs, xs, zs, hxs, hvs, h => by
    rw [set_insert_all] at h
    ok_split h
    rename_i ys hys
    obtain ⟨hy, hym⟩ := set_insert_hasV hO P hC hxs (hvs v (.head _)) hys
    obtain ⟨hz, hzm⟩ := set_insert_all_hasV hO P hC vs ys zs hy
      (fun a ha => hvs a (.tail _ ha)) h
    refine ⟨hz, fun w => ?_⟩
    rw [hzm, hym]
    simp only [List.map_cons, List.mem_cons]
    tauto

open Classical in
theorem set_filter_hasV {D : List Data} (hO : O.Sound) (P : Program)
    {A : Ty} (hC : CmpV O P D A)
    (ys : List Value) (keep : Bool) (hys : ∀ y ∈ ys, HasV D y A) :
    ∀ xs zs : List Value, (∀ x ∈ xs, HasV D x A) → set_filter O P fuel xs ys keep = .Ok zs →
      zs = xs.filter fun x => decide (trV D x ∈ ys.map (trV D)) == keep
  | [], zs, _, h => by
    rw [set_filter] at h
    cases h
    rfl
  | x :: xs, zs, hxs, h => by
    rw [set_filter] at h
    ok_split h
    rename_i b hb
    have hb' := set_contains_cmp hO P hC hys (hxs x (.head _)) hb
    subst hb'
    ok_split h
    rename_i ws hws
    have ih := set_filter_hasV hO P hC ys keep hys xs ws (fun a ha => hxs a (.tail _ ha)) hws
    subst ih
    by_cases hk : decide (trV D x ∈ ys.map (trV D)) = keep
    · rw [dite_eq_left_of_eq_true (eq_true hk)] at h
      cases h
      rw [List.filter_cons, ite_eq_left (beq_iff_eq.mpr hk)]
    · rw [dite_eq_right_of_eq_false (eq_false hk)] at h
      cases h
      rw [List.filter_cons, ite_eq_right fun e => hk (beq_iff_eq.mp e)]

/-- The set of one value is made without a comparison. -/
theorem set_insert_all_one (hO : O.Sound) (P : Program) (x : Value) :
    set_insert_all O P fuel [] [x] = .Ok [x] := by
  rw [set_insert_all, set_insert]
  by_cases hc : contains_function x = true
  · rw [dite_eq_left hc]
    rfl
  · rw [dite_eq_right hc, hO.set_contains]
    rfl

end Sets

/-- A constructor, or one applied to values. -/
def ctorLike : SmtValue → Prop
  | .DtCons _ _ _ => True
  | .Apply _ _ => True
  | _ => False

theorem applyAll_ctor (M : SmtModel) : ∀ (as : List SmtValue) (f : SmtValue), ctorLike f →
    (∀ a ∈ as, a ≠ .NotValue) → applyAll M f as = applyVs f as
  | [], _, _, _ => rfl
  | a :: as, f, hf, h => by
    have ha := h a (.head _)
    have : __smtx_model_eval_apply M f a = .Apply f a := by
      cases f <;> first | exact absurd hf id | (cases a <;> first | rfl | exact absurd rfl ha)
    simp only [applyAll, this]
    rw [applyAll_ctor M as (.Apply f a) trivial (fun b hb => h b (.tail _ hb))]
    simp [applyVs]

/-! The operators of the bit-vectors, on the values. -/

theorem bvadd_eq {s : Bool} {w : Int} (hw : 0 < w) (i j : Int) :
    __smtx_model_eval_bvadd (.Binary w i) (.Binary w j) = trV D (bv s w (i + j)) := by
  rw [trV_bvmk hw]
  simp [__smtx_model_eval_bvadd, native_mod_total, native_zplus, int_pow2_eq (Int.le_of_lt hw)]

theorem bvmul_eq {s : Bool} {w : Int} (hw : 0 < w) (i j : Int) :
    __smtx_model_eval_bvmul (.Binary w i) (.Binary w j) = trV D (bv s w (i * j)) := by
  rw [trV_bvmk hw]
  simp [__smtx_model_eval_bvmul, native_mod_total, native_zmult, int_pow2_eq (Int.le_of_lt hw)]

theorem bvneg_eq {s : Bool} {w : Int} (hw : 0 < w) (i : Int) :
    __smtx_model_eval_bvneg (.Binary w i) = trV D (bv s w (0 - i)) := by
  rw [trV_bvmk hw]
  simp [__smtx_model_eval_bvneg, native_mod_total, native_zneg, int_pow2_eq (Int.le_of_lt hw)]

theorem bvsub_eq {s : Bool} {w : Int} (hw : 0 < w) (i j : Int) :
    __smtx_model_eval_bvsub (.Binary w i) (.Binary w j) = trV D (bv s w (i - j)) := by
  rw [trV_bvmk hw]
  simp only [__smtx_model_eval_bvsub, __smtx_model_eval_bvneg, __smtx_model_eval_bvadd,
    native_mod_total, native_zplus, native_zneg, int_pow2_eq (Int.le_of_lt hw)]
  rw [Int.add_emod_emod, Int.sub_eq_add_neg]

theorem bvudiv_eq {w : Int} (hw : 0 < w) {i : Int} (hi : 0 ≤ i) (j : Int) :
    __smtx_model_eval_bvudiv (.Binary w i) (.Binary w j) =
      trV D (if j = 0 then bv false w (pow2 w - 1) else bv false w (tdiv i j)) := by
  by_cases hj : j = 0
  · rw [ite_eq_left hj, trV_bvmk hw, pow2_eq (Int.le_of_lt hw)]
    simp [__smtx_model_eval_bvudiv, native_mod_total, native_ite, native_zeq, hj,
      native_binary_max, native_zplus, native_zneg, int_pow2_eq (Int.le_of_lt hw),
      Int.sub_eq_add_neg]
  · rw [ite_eq_right hj, trV_bvmk hw]
    simp [__smtx_model_eval_bvudiv, native_mod_total, native_ite, native_zeq, hj,
      native_div_total, int_pow2_eq (Int.le_of_lt hw), tdiv, hi]

theorem bvurem_eq {w : Int} (hw : 0 < w) {i : Int} (hi0 : 0 ≤ i) (hi : i < 2 ^ w.toNat)
    (j : Int) :
    __smtx_model_eval_bvurem (.Binary w i) (.Binary w j) =
      trV D (if j = 0 then .BVV false w i else bv false w (trem i j)) := by
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    simp [__smtx_model_eval_bvurem, native_mod_total, native_ite, native_zeq, hj, trV,
      int_pow2_eq (Int.le_of_lt hw), Int.emod_eq_of_lt hi0 hi]
  · rw [ite_eq_right hj, trV_bvmk hw]
    simp [__smtx_model_eval_bvurem, native_mod_total, native_ite, native_zeq, hj,
      int_pow2_eq (Int.le_of_lt hw), trem, tdiv, hi0, Int.emod_def]

theorem bvnot_eq {s : Bool} {w : Int} (hw : 0 < w) {i : Int} (hi0 : 0 ≤ i)
    (hi : i < 2 ^ w.toNat) :
    __smtx_model_eval_bvnot (.Binary w i) = trV D (.BVV s w (pow2 w - 1 - i)) := by
  rw [pow2_eq (Int.le_of_lt hw)]
  have h : (2 ^ w.toNat + -(i + 1)) % 2 ^ w.toNat = 2 ^ w.toNat - 1 - i := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [__smtx_model_eval_bvnot, native_mod_total, native_binary_not, native_zplus,
    native_zneg, int_pow2_eq (Int.le_of_lt hw), trV, h]

/-! The operators of the reals, on the fractions. -/

theorem den_ne (q : ℚ) : ((q.den : Int) : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero

theorem ratOf_add (p q : ℚ) : ratOf (p.num * q.den + q.num * p.den) (p.den * q.den) = p + q := by
  have hp := den_ne p
  have hq := den_ne q
  conv_rhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
  simp only [ratOf]; push_cast at hp hq ⊢; field_simp

theorem ratOf_sub (p q : ℚ) : ratOf (p.num * q.den - q.num * p.den) (p.den * q.den) = p - q := by
  have hp := den_ne p
  have hq := den_ne q
  conv_rhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
  simp only [ratOf]; push_cast at hp hq ⊢; field_simp

theorem ratOf_mul (p q : ℚ) : ratOf (p.num * q.num) (p.den * q.den) = p * q := by
  have hp := den_ne p
  have hq := den_ne q
  conv_rhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
  simp only [ratOf]; push_cast at hp hq ⊢; field_simp

theorem ratOf_div (p : ℚ) {q : ℚ} (h : q.num ≠ 0) :
    ratOf (p.num * q.den) (p.den * q.num) = p / q := by
  have hp := den_ne p
  have hq := den_ne q
  have hn : (q.num : ℚ) ≠ 0 := by exact_mod_cast h
  conv_rhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
  simp only [ratOf]; push_cast at hp hq ⊢; field_simp

theorem ratOf_neg (p : ℚ) : ratOf (-p.num) p.den = -p := by
  conv_rhs => rw [← Rat.num_div_den p]
  simp only [ratOf]; push_cast; ring

theorem den_mul_ne (p q : ℚ) : (p.den : Int) * q.den ≠ 0 :=
  Int.mul_ne_zero (by exact_mod_cast p.den_ne_zero) (by exact_mod_cast q.den_ne_zero)

/-- The semantics compares the values of a type whose values the typing compares as their SMT
values: those of a type of functions, by what the dispatcher of the type says (`CallTy`). -/
theorem cmpV_of (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {n : Int}
    (hct : CallTy G O P D S n) {A : Ty} (h : EqTy D A ∨ FunEq S A) : CmpV O P D A := by
  rcases h with hE | ⟨As, B, rfl, hfa⟩
  · exact cmpV_of_eqTy hS.data hO P hPD hE
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hfa
    obtain ⟨hsS, happ, hps, -⟩ := findApp_spec hs
    exact fun fuel x y c hx hy hc => hct.2.2.1 s hsS happ fuel _ x y c (by
      cases hp : s.params with
      | nil => simp [hp] at hps
      | cons q qs =>
        rw [hp] at hps
        simp only [List.map_cons, List.cons.injEq] at hps
        simp [hps.1]) hx hy hc

end Agree

end Inox.Bridge
