/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Data
import Inox.Bits
import Inox.Relative
import Inox.FMono
import Cpc.Proofs.TypePreservation.Helpers

/-!
# From the generated semantics to the intended model, on a first-order fragment

The semantics of Inox is `eval` and `call` of `proofs/semantics/Inox/Semantics.lean`, generated
from `semantics.md`. This module ties it to the models that the certificate checker is about, for
the first-order expressions over integers, Booleans, reals, bit-vectors, datatypes and sets
(`HasTy`). It is about `feval G` (`Inox/FEval.lean`), where a graph `G` answers the calls of the
functions that it gives, and which is `eval` without a graph (`feval_none`). A function of `S` has
a body of its type, or a graph of its type that gives the same value of Logos to arguments with
the same values of Logos (`ProgTy`, `GraphTy`):

- `tr D S Γ e` is the term of Logos of an expression, and `trV` the value of a value;
- `ev`, the agreement theorem: where `feval` gives a value, the term evaluates to it in each model
  whose function constants agree with `fcall` (`CallsOk`) and whose variable constants agree with
  the environment (`VarsOk`);
- the intended model is `Model.star` with the calls as the interpretation of the functions
  (`interpOf`, well defined by fuel monotonicity, `Inox/FMono.lean`, and because the calls to
  values that are the same values of Logos give the same value of Logos, `call_congr`). It
  agrees with `fcall` at every fuel (`callsOk_star`), and satisfies the defining equations on the
  arguments where the calls give values (`goodOn_star`, for the equations that are the
  translations of the bodies, `EqFor`);
- `no_star_model`: an accepted certificate whose equations are those of the program excludes the
  intended model, by `no_good_model_of_unfold_on` (`Inox/Relative.lean`), whose hypothesis on the
  facts stays. `guardOk_total` discharges its guard obligation for the programs whose calls all
  give values.

That a solution of the query gives an intended model that satisfies the base clauses, and the
facts other than unfoldings, are not proved here.
-/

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
  /-- Whether it orders the function values of a type, which lambdas capture: its parameter is
  then a function value, and its result an integer, a rank of the code of the value (`OrdOk`). -/
  ord : Bool := false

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

mutual
/-- An equality of the types of the bridge. -/
def tyBeq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .RealType, .RealType => true
  | .BVType s w, .BVType s' w' => s == s' && w == w'
  | .SetType a, .SetType b => tyBeq a b
  | .MapType a b, .MapType a' b' => tyBeq a a' && tyBeq b b'
  | .ADTType s [], .ADTType s' [] => s == s'
  | .FunctionType ts t, .FunctionType ts' t' => tysBeq ts ts' && tyBeq t t'
  | .TupleType ts, .TupleType ts' => tysBeq ts ts'
  | _, _ => false
/-- `tyBeq` of each type. -/
def tysBeq : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => tyBeq t t' && tysBeq ts ts'
  | _, _ => false
end

theorem tyBeq_eq_k : ∀ (k : Nat) (a b : Ty), sizeOf a < k → tyBeq a b = true → a = b := by
  intro k
  induction k with
  | zero => intro a b h; omega
  | succ k ih =>
    intro a b hk h
    have hl : ∀ (as bs : List Ty), sizeOf as ≤ k → tysBeq as bs = true → as = bs := by
      intro as
      induction as with
      | nil => intro bs _ h; cases bs <;> simp [tysBeq] at h; rfl
      | cons x as ihl =>
        intro bs hs h
        cases bs with
        | nil => simp [tysBeq] at h
        | cons y bs =>
          simp only [tysBeq, Bool.and_eq_true] at h
          simp only [List.cons.sizeOf_spec] at hs
          rw [ih x y (by omega) h.1, ihl bs (by omega) h.2]
    cases a <;> cases b <;> try (simp [tyBeq] at h; done)
    case IntegerType.IntegerType | BooleanType.BooleanType | RealType.RealType => rfl
    case BVType.BVType s w s' w' =>
      simp only [tyBeq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
    case SetType.SetType a b =>
      simp only [tyBeq] at h; simp only [Ty.SetType.sizeOf_spec] at hk
      rw [ih a b (by omega) h]
    case MapType.MapType a b a' b' =>
      simp only [tyBeq, Bool.and_eq_true] at h; simp only [Ty.MapType.sizeOf_spec] at hk
      rw [ih a a' (by omega) h.1, ih b b' (by omega) h.2]
    case ADTType.ADTType s as s' bs =>
      cases as <;> cases bs <;> simp [tyBeq] at h
      rw [h]
    case FunctionType.FunctionType ts t ts' t' =>
      simp only [tyBeq, Bool.and_eq_true] at h; simp only [Ty.FunctionType.sizeOf_spec] at hk
      rw [hl ts ts' (by omega) h.1, ih t t' (by omega) h.2]
    case TupleType.TupleType ts ts' =>
      simp only [tyBeq] at h; simp only [Ty.TupleType.sizeOf_spec] at hk
      rw [hl ts ts' (by omega) h]

theorem tyBeq_eq (a b : Ty) (h : tyBeq a b = true) : a = b :=
  tyBeq_eq_k _ a b (Nat.lt_succ_self _) h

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

/-- The types that a quantifier may range over, and the fields of the datatypes that it may range
over: integers, Booleans and datatypes. -/
def simpleTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType _ args => args.isEmpty
  | _ => false

/-- The fields of the datatypes `D` are of the types of `simpleTy`. -/
def simpleData (D : List Data) : Bool :=
  D.all fun d => d.ctors.all fun c => c.2.all fun f => simpleTy f.2

theorem simpleTy_field {D : List Data} (h : simpleData D = true) {d : Data} (hd : d ∈ D)
    {c : Id × List (Id × Ty)} (hc : c ∈ d.ctors) {f : Id × Ty} (hf : f ∈ c.2) :
    simpleTy f.2 = true := by
  simp only [simpleData, List.all_eq_true] at h
  exact h d hd c hc f hf

/-- What a quantifier asks of its parameter: an integer, a Boolean or a datatype whose fields, as
those of the datatypes they mention, are such values (`simpleTy`), not named after a function,
with a name that Logos doesn't reserve. -/
structure QBinder (D : List Data) (S : List Sig) (x : Id) (T : Ty) : Prop where
  ty : simpleTy T = true ∧ FragTy D T
  data : T = .IntegerType ∨ T = .BooleanType ∨ simpleData D = true
  fresh : ∀ s ∈ S, x ≠ s.name
  unreserved : Unreserved (nm x)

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
      (∀ p ∈ args.zip (s.params.map Prod.snd), HasTy D S Γ p.1 p.2) →
      HasTy D S Γ (.FunctionInvocation s.name [] args) s.ret
  /-- An application of a function value, where `S` has the function that the applications of
  the function values of its type call. -/
  | app {Γ : List (Id × Ty)} {f : Expr} {args : List Expr} {As : List Ty} {B : Ty} {s : Sig} :
      findApp S As B = some s → HasTy D S Γ f (.FunctionType As B) →
      args.length = As.length → (∀ p ∈ args.zip As, HasTy D S Γ p.1 p.2) →
      HasTy D S Γ (.Application f args) B
  | assume {Γ : List (Id × Ty)} {p b : Expr} {T : Ty} : HasTy D S Γ p .BooleanType → HasTy D S Γ b T →
      HasTy D S Γ (.Assume p b) T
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
      HasTy D S ((x, T) :: Γ) q .BooleanType → HasTy D S Γ b U →
      HasTy D S Γ (.Assume (.Forall [.Param x T] q) b) U

theorem HasTy.fragTy {S : List Sig} (hS : SigOk D S) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : FragTy D T := by
  induction h with
  | var _ hT => exact hT
  | ite _ _ _ _ iha _ => exact iha
  | invoke hs _ _ _ => exact hS.ret _ (findSig_spec hs).1
  | app _ _ _ _ ihf _ => exact ihf.2
  | assume _ _ _ ihb => exact ihb
  | assumeAll _ _ _ _ ihb => exact ihb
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

/-- The body of `s` in `P` is `body`, and the graph `G` doesn't answer its calls. -/
def HasBody (G : Graph) (P : Program) (s : Sig) (body : Expr) : Prop :=
  G s.name = none ∧ match P with
  | .Program fs _ _ _ _ _ =>
    lookup_fun fs s.name = .Ok (.FunDef s.name [] (s.params.map Prod.fst) body)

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
  ∀ T f g c, s.params.head?.map Prod.snd = some T → HasV D f T → HasV D g T →
    O.value_eq P f g = .Ok c → c = decide (trV D f = trV D g)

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
  | .Assume p b => occursFree y p || occursFree y b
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

/-- Each function of `S` has a body of its type in `P`, with no type parameters, or the graph `G`
answers its calls with values of its type, or it is what the applications of the function values
of a type call (`AppSig`), or it says where the applications of function values fail
(`FailSig`), as those that are marked so do, and those that order function values are answered so
(`OrdOk`). -/
def ProgTy (G : Graph) (O : Oracle) (D : List Data) (S : List Sig) (P : Program) : Prop :=
  (∀ s ∈ S, (s.app = false ∧
      ((∃ body, HasBody G P s body ∧ HasTy D S s.params body s.ret) ∨ GraphTy G D s ∨
        FailSig G O P D s)) ∨
    AppSig G O P D s) ∧ ProgData D P ∧ (∀ s ∈ S, s.fail = true → FailSig G O P D s) ∧ OrdOk G S

theorem ProgTy.data {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) : ProgData D P := h.2.1

theorem ProgTy.fails {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) : ∀ s ∈ S, s.fail = true → FailSig G O P D s := h.2.2.1

theorem ProgTy.ords {G : Graph} {O : Oracle} {D : List Data} {S : List Sig} {P : Program}
    (h : ProgTy G O D S P) : OrdOk G S := h.2.2.2

section Calls
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem fcall_zero (hn : n ≤ 0) (f tps tenv vs) : fcall G O P n f tps tenv vs = .OutOfFuel := by
  rw [fcall, dite_eq_left_of_eq_true (eq_true hn)]

theorem fcall_graph {f : Id} {g : List Value → Result Value} (h : G f = some g) (hn : ¬n ≤ 0)
    (tps tenv vs) : fcall G O P n f tps tenv vs = g vs := by
  rw [fcall, dite_eq_right_of_eq_false (eq_false hn), h]

/-- The closure that applies the function `fl` to itself twice and has a value exactly where
that application is `true`: `(lambda ((h T)) (if (fl h h) 0 error))`. -/
def liar (fl : Id) (T : Ty) : Value :=
  .ClosureV [.Param "h" T]
    (.IfExpr (.FunctionInvocation fl [] [.Variable "h", .Variable "h"]) (.IntegerLiteral 0) .Error)
    (.Env [] [])

theorem fapply_liar {fl : Id} {g : List Value → Result Value} (hg : G fl = some g) (T : Ty)
    {b : Bool} (hb : g [liar fl T, liar fl T] = .Ok (.BoolV b)) (m : Int) (hm : 1 < m) :
    fapply G O P m (liar fl T) [liar fl T] = if b then .Ok (.IntV 0) else .Stuck := by
  rw [liar, fapply, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [param_ids, bind_all, append_env]
  rw [feval]
  simp only [feval_bool]
  rw [feval]
  simp only [feval_list, feval, lookup_var, env_vars, ite_true, dite_true]
  rw [fcall_graph hg (by omega), ← liar, hb]
  cases b <;> simp [feval]

/-- No graph answers the calls of a function `fl` by whether the applications fail (`Fails`) in the
evaluation with that graph: the closure `liar` applied to itself has a value exactly where the
graph says that it has none. So the functions of failures are not functions of the graph that
evaluation uses, whose functions the closures may call (`FailSig`). -/
theorem no_failure_graph (fl : Id) : ¬ ∃ g, G fl = some g ∧ ∀ f vs, ∃ b,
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
    · rw [liar, fapply] at ha
      split at ha
      · cases ha
      · simp only [param_ids, bind_all, append_env] at ha
        rw [feval] at ha
        simp only [feval_bool] at ha
        rw [feval] at ha
        simp only [feval_list, feval, lookup_var, env_vars, ite_true, dite_true] at ha
        rw [fcall_zero (by omega)] at ha
        cases ha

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
  rw [fcall, dite_eq_right_of_eq_false (eq_false hn), hG]
  simp only [hl]; rfl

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
  rw [fcall, dite_eq_right_of_eq_false (eq_false hn), hg] at hc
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
  rw [fcall, dite_eq_right_of_eq_false (eq_false hn), hg] at hc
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
  | .IntegerLiteral _ | .BVToInt _ => .IntegerType
  | .IntToBV w s _ => .BVType s w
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
  | .Assume _ b => tyE D S Γ b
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
  | .Assume _ b => mapTyE D S Γ b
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
  | assumeAll _ _ _ _ ihb => intro _ _ h; simpa only [mapTyE] using ihb h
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
  | .Assume _ b => isBv D S Γ b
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
  | assumeAll _ _ _ _ ihb => simpa only [isBv] using ihb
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
  | .Assume _ b => isSigned D S Γ b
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
  | assumeAll _ _ _ _ ihb => simpa only [isSigned] using ihb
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
  | .Assume _ b => width D S Γ b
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
  | assumeAll _ _ _ _ ihb => simpa only [width] using ihb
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
  | .Assume _ b => isReal D S Γ b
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
  | assumeAll _ _ _ _ ihb => simpa only [isReal] using ihb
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

/-- The variables and types of the parameters of a quantifier. -/
def paramPairs : List Param → List (Id × Ty)
  | [] => []
  | .Param x T :: ps => (x, T) :: paramPairs ps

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
  | .BooleanLiteral b => .Boolean b
  | .IfExpr c a b => .ite (tr D S Γ c) (tr D S Γ a) (tr D S Γ b)
  | .And es => andT (trs D S Γ es)
  | .Or es => orT (trs D S Γ es)
  | .Not a => .not (tr D S Γ a)
  | .Implies a b => .imp (tr D S Γ a) (tr D S Γ b)
  | .Equals a b => .eq (tr D S Γ a) (tr D S Γ b)
  | .BVLiteral _ w x => .Binary w x
  | .FractionLiteral n d => .qdiv (lit n) (lit d)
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
  | .Assume _ b => tr D S Γ b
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

theorem forall₂_imp {α β : Type} {R Q : α → β → Prop} (hRQ : ∀ a b, R a b → Q a b) :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ Q l m
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (hRQ _ _ h) (forall₂_imp hRQ hs)

/-! ## The sorts of the translation -/

theorem typeof_uconst_wf {s : native_String} {T : SmtType} (h : __smtx_type_wf T = true) :
    __smtx_typeof (.UConst s T) = T := by
  simp only [__smtx_typeof, __smtx_typeof_guard_wf, native_ite, h, ↓reduceIte]

theorem toDef_ty_wf {D : List Data} (hD : DataOk D) {s : Sig}
    (hp : ∀ p ∈ s.params, FragTy D p.2) (hr : FragTy D s.ret) :
    __smtx_type_wf (s.toDef D).ty = true := by
  apply fragTy_wf_arrow _ (trT_wf hD hr)
  intro p hp'
  simp only [ptys, List.mem_map] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  exact trT_component hD (hp q hq)

set_option linter.internalConstructors false in
theorem typeof_apply_plain {f : SmtTerm} (h : plainHead f = true) (x : SmtTerm) :
    __smtx_typeof (SmtTerm.Apply f x) =
      __smtx_typeof_apply (__smtx_typeof f) (__smtx_typeof x) := by
  cases f <;> first | (simp [plainHead] at h; done) | simp only [__smtx_typeof]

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
  | frac _ => simp only [tr, __smtx_typeof, lit_typeof]; rfl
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
  | bvNeg ha ih | bvNot ha ih =>
    simp [tr, isBv_eq ha, Ty.isBv, __smtx_typeof, ih, trT, __smtx_typeof_bv_op_1]
  | bvLt ha _ iha ihb | bvGt ha _ iha ihb | bvLe ha _ iha ihb | bvGe ha _ iha ihb
    | sLt ha _ iha ihb | sGt ha _ iha ihb | sLe ha _ iha ihb | sGe ha _ iha ihb =>
    simp [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, __smtx_typeof, iha, ihb, trT,
      __smtx_typeof_bv_op_2_ret, native_ite, native_nateq]
  | @invoke Γ s args hs hl _ ih =>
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
  | assumeAll _ _ _ _ ihb => simpa only [tr] using ihb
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

section Eval
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem eval_bool_ok {env : Env} {e : Expr} {b : Bool} (h : feval_bool G O P n env e = .Ok b) :
    feval G O P n env e = .Ok (.BoolV b) := by
  rw [Semantics.feval_bool] at h
  ok_split h
  rename_i v hv
  split at h
  · cases h; exact hv
  · contradiction

theorem eval_set_ok {env : Env} {e : Expr} {v : Value} (h : feval_set G O P n env e = .Ok v) :
    feval G O P n env e = .Ok v := by
  rw [Semantics.feval_set] at h
  ok_split h
  rename_i w hw
  split at h
  · cases h; exact hw
  · contradiction

theorem eval_int_ok {env : Env} {e : Expr} {i : Int} (h : feval_int G O P n env e = .Ok i) :
    feval G O P n env e = .Ok (.IntV i) := by
  rw [Semantics.feval_int] at h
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
their types. -/
def CallTy (n : Int) : Prop :=
  (∀ s ∈ S, ∀ tenv vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n s.name [] tenv vs = .Ok v → HasV D v s.ret) ∧
  (∀ s ∈ S, s.app = true → ∀ f vs v, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    fapply G O P n f vs = .Ok v → HasV D v s.ret) ∧
  ∀ s ∈ S, s.app = true → ∀ T f g c, s.params.head?.map Prod.snd = some T → HasV D f T →
    HasV D g T → O.value_eq P f g = .Ok c → c = decide (trV D f = trV D g)

/-- The calls with `n` fuel of the functions of `S` agree with the constants of the functions in
`M`, and those that say where the applications of function values fail say so in `M`. -/
def CallsOk (n : Int) (M : SmtModel) : Prop :=
  (∀ s ∈ S, ∀ tenv vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n s.name [] tenv vs = .Ok v →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) =
      trV D v) ∧
  (∀ s ∈ S, s.app = true → ∀ f vs v, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    fapply G O P n f vs = .Ok v →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty))
      ((f :: vs).map (trV D)) = trV D v) ∧
  ∀ s ∈ S, s.fail = true → ∀ f vs, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty))
      ((f :: vs).map (trV D)) = .Boolean (decide (Fails G O P f vs))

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
  ⟨fun s hs tenv vs v hvs hcall => (h s hs _).trans (hc.1 s hs tenv vs v hvs hcall),
    fun s hs happ f vs v hvs hcall => (h s hs _).trans (hc.2.1 s hs happ f vs v hvs hcall),
    fun s hs hfl f vs hvs => (h s hs _).trans (hc.2.2 s hs hfl f vs hvs)⟩

theorem ev_list {n : Int} {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) :
    ∀ (args : List Expr) (Ts : List Ty) (vs : List Value), args.length = Ts.length →
      (∀ p ∈ args.zip Ts, Ev G O P D S n Γ p.1 p.2) → feval_list G O P n env args = .Ok vs →
      List.Forall₂ (HasV D) vs Ts ∧ ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
        (args.map (tr D S Γ)).map (__smtx_model_eval M) = vs.map (trV D)
  | [], [], vs, _, _, h => by
    rw [feval_list] at h; cases h; exact ⟨.nil, fun _ _ _ _ => rfl⟩
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | a :: args, T :: Ts, vs, hl, hev, h => by
    rw [feval_list] at h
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
  | [], v, _, _, _, h => by rw [feval_and] at h; cases h; exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | e :: es, v, hty', hev, hS, h => by
    rw [feval_and] at h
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
  | [], v, _, _, _, h => by rw [feval_or] at h; cases h; exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | e :: es, v, hty', hev, hS, h => by
    rw [feval_or] at h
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
    rfl | rfl | rfl | ⟨sg, w, _, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨A, _, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
      ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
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

theorem resolve_all_of (hO : O.Sound) (tenv : List TypeBinding) : ∀ Ts : List Ty,
    (∀ T ∈ Ts, O.resolve tenv T = T) → O.resolve_all tenv Ts = Ts
  | [], _ => by rw [hO.resolve_all]
  | T :: Ts, h => by
    rw [hO.resolve_all]
    dsimp only
    rw [h T (.head _), resolve_all_of hO tenv Ts fun U hU => h U (.tail _ hU)]

mutual
/-- A type of the bridge has no type parameter to resolve. -/
theorem resolve_frag {D : List Data} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ T, FragTy D T → O.resolve tenv T = T
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ => by rw [hO.resolve]
  | .SetType A, h => by rw [hO.resolve]; dsimp only; rw [resolve_frag hO tenv A h.1]
  | .MapType A B, h => by
    rw [hO.resolve]; dsimp only; rw [resolve_frag hO tenv A h.1, resolve_frag hO tenv B h.2.1]
  | .FunctionType As B, h => by
    rw [hO.resolve]; dsimp only; rw [resolve_frags hO tenv As h.1, resolve_frag hO tenv B h.2]
  | .TupleType Ts, h => by rw [hO.resolve]; dsimp only; rw [resolve_frags hO tenv Ts h.1]
  | .ADTType s [], _ => by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .StringType, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h
  | .RefinementType _ _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => absurd h id
theorem resolve_frags {D : List Data} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ Ts, FragTys D Ts → O.resolve_all tenv Ts = Ts
  | [], _ => by rw [hO.resolve_all]
  | T :: Ts, h => by
    rw [hO.resolve_all]; dsimp only; rw [resolve_frag hO tenv T h.1, resolve_frags hO tenv Ts h.2]
end

theorem resolve_fragTy {D : List Data} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ T, FragTy D T → Fo T → O.resolve tenv T = T :=
  fragTy_induct (motive := fun T => Fo T → O.resolve tenv T = T)
    (fun _ => by rw [hO.resolve]) (fun _ => by rw [hO.resolve]) (fun _ => by rw [hO.resolve])
    (fun _ _ _ _ => by rw [hO.resolve])
    (fun d _ _ => by rw [hO.resolve]; dsimp only; rw [hO.resolve_all])
    (fun A _ ih h => by rw [hO.resolve]; dsimp only; rw [ih h])
    (fun A B _ _ _ ihA ihB h => by rw [hO.resolve]; dsimp only; rw [ihA h.1, ihB h.2])
    (fun _ _ _ h => absurd h id)
    (fun Ts _ ih h => by
      rw [hO.resolve]
      dsimp only
      have h1 : ∀ T ∈ Ts, Fo T := fos_iff.mp (by simpa only [Fo] using h)
      rw [resolve_all_of hO tenv Ts fun T hT => ih T hT (h1 T hT)])

/-- The semantics compares the values of the type `A` as their SMT values, where it compares
them: always at a type without functions, and where the comparison has a result at a type of
functions that a dispatcher applies. -/
def CmpV (O : Oracle) (P : Program) (D : List Data) (A : Ty) : Prop :=
  ∀ x y c, HasV D x A → HasV D y A → O.value_eq P x y = .Ok c →
    c = decide (trV D x = trV D y)

theorem cmpV_of_eqTy {D : List Data} (hD : DataOk D) (hO : O.Sound) (P : Program)
    (hPD : ProgData D P) {A : Ty} (hE : EqTy D A) : CmpV O P D A := fun x y c hx hy h => by
  rw [value_eq_hasV hD hO P hPD hE hx hy] at h
  cases h
  rfl

open Classical in
theorem set_contains_cmp {D : List Data} (hO : O.Sound) (P : Program)
    {xs : List Value} {v : Value} {A : Ty} {b : Bool} (hC : CmpV O P D A)
    (hxs : ∀ x ∈ xs, HasV D x A) (hv : HasV D v A) (h : O.set_contains P xs v = .Ok b) :
    b = decide (trV D v ∈ xs.map (trV D)) :=
  set_contains_ok hO P v xs b (fun x hx c hc => hC x v c (hxs x hx) hv hc) h

open Classical in
theorem subset_cmp {D : List Data} (hO : O.Sound) (P : Program)
    {xs ys : List Value} {A : Ty} {b : Bool} (hC : CmpV O P D A)
    (hxs : ∀ x ∈ xs, HasV D x A) (hys : ∀ y ∈ ys, HasV D y A) (h : O.subset P xs ys = .Ok b) :
    b = decide (∀ w ∈ xs.map (trV D), w ∈ ys.map (trV D)) :=
  subset_ok hO P ys xs b (fun x hx y hy c hc => hC y x c (hys y hy) (hxs x hx) hc) h

open Classical in
theorem set_insert_hasV {D : List Data} (hO : O.Sound) (P : Program)
    {xs ys : List Value} {v : Value} {A : Ty} (hC : CmpV O P D A) (hxs : ∀ x ∈ xs, HasV D x A)
    (hv : HasV D v A) (h : set_insert O P xs v = .Ok ys) :
    (∀ y ∈ ys, HasV D y A) ∧
      ∀ w, w ∈ ys.map (trV D) ↔ w = trV D v ∨ w ∈ xs.map (trV D) := by
  rw [set_insert] at h
  ok_split h
  rename_i b hb
  have hb' := set_contains_cmp hO P hC hxs hv hb
  subst hb'
  by_cases hin : trV D v ∈ xs.map (trV D)
  · rw [dite_eq_left_of_eq_true (by simp only [decide_eq_true hin])] at h
    cases h
    exact ⟨hxs, fun w => ⟨.inr, fun h => h.elim (fun e => e ▸ hin) id⟩⟩
  · rw [dite_eq_right_of_eq_false (by simp only [decide_eq_false hin]; simp)] at h
    cases h
    refine ⟨fun y hy => ?_, fun w => by simp⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hv
    · exact hxs y hy'

theorem set_insert_all_hasV {D : List Data} (hO : O.Sound) (P : Program)
    {A : Ty} (hC : CmpV O P D A) : ∀ (vs xs zs : List Value), (∀ x ∈ xs, HasV D x A) →
      (∀ v ∈ vs, HasV D v A) → set_insert_all O P xs vs = .Ok zs →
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
    ∀ xs zs : List Value, (∀ x ∈ xs, HasV D x A) → set_filter O P xs ys keep = .Ok zs →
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
      rw [List.filter_cons, if_pos (beq_iff_eq.mpr hk)]
    · rw [dite_eq_right_of_eq_false (eq_false hk)] at h
      cases h
      rw [List.filter_cons, if_neg fun e => hk (beq_iff_eq.mp e)]

/-- The set of one value is made without a comparison. -/
theorem set_insert_all_one (hO : O.Sound) (P : Program) (x : Value) :
    set_insert_all O P [] [x] = .Ok [x] := by
  rw [set_insert_all, set_insert, hO.set_contains]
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
  · rw [if_pos hj, trV_bvmk hw, pow2_eq (Int.le_of_lt hw)]
    simp [__smtx_model_eval_bvudiv, native_mod_total, native_ite, native_zeq, hj,
      native_binary_max, native_zplus, native_zneg, int_pow2_eq (Int.le_of_lt hw),
      Int.sub_eq_add_neg]
  · rw [if_neg hj, trV_bvmk hw]
    simp [__smtx_model_eval_bvudiv, native_mod_total, native_ite, native_zeq, hj,
      native_div_total, int_pow2_eq (Int.le_of_lt hw), tdiv, hi]

theorem bvurem_eq {w : Int} (hw : 0 < w) {i : Int} (hi0 : 0 ≤ i) (hi : i < 2 ^ w.toNat)
    (j : Int) :
    __smtx_model_eval_bvurem (.Binary w i) (.Binary w j) =
      trV D (if j = 0 then .BVV false w i else bv false w (trem i j)) := by
  by_cases hj : j = 0
  · rw [if_pos hj]
    simp [__smtx_model_eval_bvurem, native_mod_total, native_ite, native_zeq, hj, trV,
      int_pow2_eq (Int.le_of_lt hw), Int.emod_eq_of_lt hi0 hi]
  · rw [if_neg hj, trV_bvmk hw]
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
    exact fun x y c hx hy hc => hct.2.2 s hsS happ _ x y c (by
      cases hp : s.params with
      | nil => simp [hp] at hps
      | cons q qs =>
        rw [hp] at hps
        simp only [List.map_cons, List.cons.injEq] at hps
        simp [hps.1]) hx hy hc

set_option maxHeartbeats 1600000 in
/-- The agreement: on the fragment, a value of an expression is of its type, and is the value of
its term in every well-formed model where the calls and the variables agree. -/
theorem ev (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P) {n : Int}
    (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) : Ev G O P D S n Γ e T := by
  induction h with
  | var hx hT =>
    intro env v hE he
    rw [feval] at he
    exact ⟨hE _ _ hx v he, fun M _ _ hV => by simp only [tr, hx]; exact hV _ _ hx v he⟩
  | int i => intro env v hE he; rw [feval] at he; cases he; exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | bool b => intro env v hE he; rw [feval] at he; cases he; exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | ite _ _ _ ihc iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i b hb
    obtain ⟨_, hcM⟩ := ihc env _ hE (eval_bool_ok hb)
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      obtain ⟨hv, hbM⟩ := ihb env v hE he
      exact ⟨hv, fun M hw hc hV => by
        simp only [tr, __smtx_model_eval, hcM M hw hc hV, hbM M hw hc hV, trV]; rfl⟩
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      obtain ⟨hv, haM⟩ := iha env v hE he
      exact ⟨hv, fun M hw hc hV => by
        simp only [tr, __smtx_model_eval, hcM M hw hc hV, haM M hw hc hV, trV]; rfl⟩
  | @and Γ es hes ih =>
    intro env v hE he
    rw [feval] at he
    obtain ⟨hv, hM⟩ := ev_and hty hE es v hes ih hS he
    exact ⟨hv, fun M hw hc hV => by simp only [tr, trs_eq]; exact hM M hw hc hV⟩
  | @or Γ es hes ih =>
    intro env v hE he
    rw [feval] at he
    obtain ⟨hv, hM⟩ := ev_or hty hE es v hes ih hS he
    exact ⟨hv, fun M hw hc hV => by simp only [tr, trs_eq]; exact hM M hw hc hV⟩
  | not _ ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i b hb
    cases he
    obtain ⟨_, hM⟩ := ih env _ hE (eval_bool_ok hb)
    exact ⟨trivial, fun M hw hc hV => by
      simp only [tr, __smtx_model_eval, hM M hw hc hV, trV]; rfl⟩
  | @implies Γ a b _ htb iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨_, haM⟩ := iha env _ hE (eval_bool_ok hx)
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
      refine ⟨trivial, fun M hw hc hV => ?_⟩
      obtain ⟨y, hy⟩ := Inox.Extend.eval_bool hty hw (tr_typeof hS htb)
      simp only [tr, __smtx_model_eval, haM M hw hc hV, hy, trV]; rfl
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      ok_split he
      rename_i y hy
      cases he
      obtain ⟨_, hbM⟩ := ihb env _ hE (eval_bool_ok hy)
      exact ⟨trivial, fun M hw hc hV => by
        simp only [tr, __smtx_model_eval, haM M hw hc hV, hbM M hw hc hV, trV]; rfl⟩
  | @equals Γ a b T _ _ hEq iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    ok_split he
    rename_i same hsame
    cases he
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, haM M hw hc hV, hbM M hw hc hV]
    have hsame' : same = decide (trV D x = trV D y) := by
      rcases hEq with hEq | ⟨As, B, rfl, hfa⟩ | ⟨A, rfl, hA⟩
      · rw [value_eq_hasV hS.data hO P hPD hEq hxT hyT] at hsame
        cases hsame
        rfl
      swap
      · -- two sets of function values: each is a subset of the other, as their elements compare
        obtain ⟨xs, rfl, _, hxs⟩ := hasV_set hxT
        obtain ⟨ys, rfl, _, hys⟩ := hasV_set hyT
        have hC := cmpV_of hO hS hPD hct (.inr hA)
        have hiff := trV_set_eq hS.data hxs hys
        rw [hO.value_eq] at hsame
        dsimp only at hsame
        ok_split hsame
        rename_i sub hsub
        have h1 := subset_cmp hO P hC hxs hys hsub
        cases sub
        · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hsame
          cases hsame
          symm
          apply decide_eq_false
          rw [hiff]
          intro h
          have := (decide_eq_false_iff_not.mp h1.symm)
          exact this fun w hw => (h w).mp hw
        · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hsame
          rw [subset_cmp hO P hC hys hxs hsame]
          apply decide_eq_decide.mpr
          rw [hiff]
          have h1' := of_decide_eq_true h1.symm
          exact ⟨fun h2 w => ⟨h1' w, h2 w⟩, fun h w hw => (h w).mpr hw⟩
      · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hfa
        obtain ⟨hsS, happ, hps, -⟩ := findApp_spec hs
        exact hct.2.2 s hsS happ _ x y same (by
          cases hp : s.params with
          | nil => simp [hp] at hps
          | cons q qs =>
            rw [hp] at hps
            simp only [List.map_cons, List.cons.injEq] at hps
            simp [hps.1]) hxT hyT hsame
    subst hsame'
    exact eval_eq_trV hS.data hxT
  | plus ha _ iha ihb | minus ha _ iha ihb | times ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl⟩ := hasV_int hxT
    obtain ⟨j, rfl⟩ := hasV_int hyT
    simp only [arith_plus, arith_minus, arith_times] at he
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hw hc hV, hbM M hw hc hV, trV,
      __smtx_model_eval_plus, __smtx_model_eval__, __smtx_model_eval_mult, native_zplus,
      native_zneg, native_zmult, Int.sub_eq_add_neg]
  | div ha _ iha ihb | rem ha _ iha ihb | mod ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl⟩ := hasV_int hxT
    obtain ⟨j, rfl⟩ := hasV_int hyT
    simp only [arith_div, arith_rem, arith_mod] at he
    split at he
    · cases he
    rename_i hj
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp [tr, isBv_eq ha, isReal_eq ha, Ty.isBv, Ty.isReal, __smtx_model_eval, haM M hw hc hV,
      hbM M hw hc hV, trV, __smtx_model_eval_eq, native_veq, hj, __smtx_model_eval_ite,
      __smtx_model_eval_div_total,
      __smtx_model_eval_mod_total, native_div_total, native_mod_total]
  | uminus ha ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨i, rfl⟩ := hasV_int hxT
    simp only [arith_neg] at he
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hw hc hV, trV, __smtx_model_eval_uneg, native_zneg, Int.zero_sub]
  | lt ha _ iha ihb | gt ha _ iha ihb | le ha _ iha ihb | ge ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl⟩ := hasV_int hxT
    obtain ⟨j, rfl⟩ := hasV_int hyT
    simp only [arith_lt, arith_le] at he
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hw hc hV, hbM M hw hc hV, trV, __smtx_model_eval_lt, __smtx_model_eval_leq,
          __smtx_model_eval_gt, __smtx_model_eval_geq,
      native_zlt, native_zleq]
    all_goals (congr 1; rw [← decide_not]; exact decide_eq_decide.mpr Int.not_lt.symm)
  | bvLit hw h0 hx =>
    intro env v hE he; rw [feval] at he; cases he
    exact ⟨hasV_bv_of hw h0 hx, fun _ _ _ _ => rfl⟩
  | bvPlus ha _ iha ihb | bvMinus ha _ iha ihb | bvTimes ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [arith_plus, arith_minus, arith_times, same_bv, decide_true, Bool.and_self,
      ↓reduceDIte, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV]
    first | exact bvadd_eq hw i j | exact bvsub_eq hw i j | exact bvmul_eq hw i j
  | bvDiv ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    by_cases hz : j = 0
    · simp only [arith_div, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
        Bool.false_eq_true, Result.Ok.injEq] at he
      subst he
      refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
      simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
        hbM M hwf hc hV, trV]
      rw [bvudiv_eq hw hi0, ite_cond_eq_true _ _ (eq_true hz)]
    · simp only [arith_div, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
        Bool.false_eq_true, Result.Ok.injEq] at he
      subst he
      refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
      simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
        hbM M hwf hc hV, trV]
      rw [bvudiv_eq hw hi0, ite_cond_eq_false _ _ (eq_false hz)]
  | bvRem ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    by_cases hz : j = 0
    · simp only [arith_rem, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
        Bool.false_eq_true, Result.Ok.injEq] at he
      subst he
      refine ⟨hxT, fun M hwf hc hV => ?_⟩
      simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
        hbM M hwf hc hV, trV]
      rw [bvurem_eq (D := D) hw hi0 hi, ite_cond_eq_true _ _ (eq_true hz)]
      rfl
    · simp only [arith_rem, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
        Bool.false_eq_true, Result.Ok.injEq] at he
      subst he
      refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
      simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
        hbM M hwf hc hV, trV]
      rw [bvurem_eq hw hi0 hi, ite_cond_eq_false _ _ (eq_false hz)]
  | bvNeg ha ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    simp only [arith_neg, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, trV]
    exact bvneg_eq hw i
  | bvNot ha ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    simp only [Result.Ok.injEq] at he
    subst he
    have hp := pow2_eq (Int.le_of_lt hw)
    refine ⟨hasV_bv_of hw (by omega) (by omega), fun M hwf hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, haM M hwf hc hV, trV]
    exact bvnot_eq (D := D) (s := false) hw hi0 hi
  | bvLt ha _ iha ihb | bvGt ha _ iha ihb | bvLe ha _ iha ihb | bvGe ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [arith_lt, arith_le, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte,
      Bool.false_eq_true] at he
    cases he
    refine ⟨trivial, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV]
    simp [__smtx_model_eval_bvult, __smtx_model_eval_bvule, __smtx_model_eval_bvugt,
      __smtx_model_eval_bvuge, __smtx_model_eval_or, __smtx_model_eval_eq, native_veq, native_or,
      native_zlt]
    all_goals
      simp only [← Bool.decide_or, ← decide_not]
      exact decide_eq_decide.mpr
        ⟨fun h => h.elim (fun h => Int.not_lt.mpr (Int.le_of_lt h))
            (fun h => by rw [h]; exact Int.lt_irrefl _),
          fun h => (Int.lt_or_eq_of_le (Int.not_lt.mp h)).imp id Eq.symm⟩
  | bvMod ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    by_cases hz : j = 0
    · simp only [arith_mod, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
        Bool.false_eq_true, Result.Ok.injEq] at he
      subst he
      refine ⟨hxT, fun M hwf hc hV => ?_⟩
      simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
      rw [bvurem_eq (D := D) hw hi0 hi, ite_cond_eq_true _ _ (eq_true hz)]
      rfl
    · have hneg : ¬(j < 0 ∧ ¬i % j = 0) := fun h => by omega
      simp only [arith_mod, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
        Bool.false_eq_true, hneg, Result.Ok.injEq] at he
      subst he
      refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
      simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
      rw [bvurem_eq (D := D) hw hi0 hi, ite_cond_eq_false _ _ (eq_false hz)]
      simp [trem, tdiv, hi0, Int.emod_def]
  | sDiv ha _ iha ihb | sRem ha _ iha ihb | sMod ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    first
      | (obtain ⟨hv, hm⟩ := bvsdiv_eq (D := D) hw hi0 hi hj0 hj he
         refine ⟨hv, fun M hwf hc hV => ?_⟩
         simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
           ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
      | (obtain ⟨hv, hm⟩ := bvsrem_eq (D := D) hw hi0 hi hj0 hj he
         refine ⟨hv, fun M hwf hc hV => ?_⟩
         simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
           ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
      | (obtain ⟨hv, hm⟩ := bvsmod_eq (D := D) hw hi0 hi hj0 hj he
         refine ⟨hv, fun M hwf hc hV => ?_⟩
         simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
           ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
  | sLt ha _ iha ihb | sGt ha _ iha ihb | sLe ha _ iha ihb | sGe ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [arith_lt, arith_le, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte]
      at he
    cases he
    refine ⟨trivial, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, ↓reduceIte,
      __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV, __smtx_model_eval_bvslt,
      __smtx_model_eval_bvsle, bvsgt_eq hw hi0 hi hj0 hj, bvsgt_eq hw hj0 hj hi0 hi,
      bvsge_eq hw hi0 hi hj0 hj, bvsge_eq hw hj0 hj hi0 hi]
  | @bv2int Γ _ s _ ha ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    simp only [Result.Ok.injEq] at he
    subst he
    refine ⟨trivial, fun M hwf hc hV => ?_⟩
    cases s
    · simp only [tr, isSigned_eq ha, Ty.isSigned, Bool.false_eq_true, ↓reduceIte,
        __smtx_model_eval, haM M hwf hc hV, trV, __smtx_model_eval_ubv_to_int, bv_int,
        ↓reduceDIte]
    · simp only [tr, isSigned_eq ha, Ty.isSigned, ↓reduceIte, __smtx_model_eval,
        haM M hwf hc hV, trV, __smtx_model_eval_sbv_to_int, bv_int, ↓reduceDIte,
        uts_eq hw hi0 hi]
  | @int2bv Γ _ s w ha hw ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i i hi
    obtain ⟨-, haM⟩ := ih env _ hE (eval_int_ok hi)
    simp only [Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
    simp [tr, __smtx_model_eval, haM M hwf hc hV, trV, __smtx_model_eval_int_to_bv,
      native_mod_total, bv, pow2_eq (Int.le_of_lt hw), int_pow2_eq (Int.le_of_lt hw)]
  | u2s _ ih | s2u _ ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    simp only [Result.Ok.injEq] at he
    subst he
    exact ⟨hasV_bv_of hw hi0 hi, fun M hwf hc hV => by simpa only [tr, trV] using haM M hwf hc hV⟩
  | bvAnd ha _ iha ihb | bvOr ha _ iha ihb | bvXor ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [bv_binary, same_bv, decide_true, Bool.and_self, ↓reduceDIte, Result.Ok.injEq,
      bit_op] at he
    subst he
    first
      | (obtain ⟨h0, h1, hm⟩ := bvand_eq hw hi0 hi hj0 hj
         refine ⟨hasV_bv_of hw h0 h1, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
      | (obtain ⟨h0, h1, hm⟩ := bvor_eq hw hi0 hi hj0 hj
         refine ⟨hasV_bv_of hw h0 h1, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
      | (obtain ⟨h0, h1, hm⟩ := bvxor_eq hw hi0 hi hj0 hj
         refine ⟨hasV_bv_of hw h0 h1, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
  | @bvShl Γ _ _ _ w ha _ iha ihb | @bvAShr Γ _ _ _ w ha _ iha ihb
    | @bvLShr Γ _ _ _ w ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [bv_binary, same_bv, decide_true, Bool.and_self, ↓reduceDIte, Result.Ok.injEq,
      bit_op] at he
    subst he
    first
      | (refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         first | exact bvshl_eq hw hj0 | exact bvashr_eq hw hi0 hi hj0)
      | (have hr := lshr_range hi0 hi (pow2_pos (shift_amount w j))
         refine ⟨hasV_bv_of hw hr.1 hr.2, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact bvlshr_eq hw hi0 hi hj0)
  | narrow _ hv hvw ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    simp only [bv_cast, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hv _, fun M hwf hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, haM M hwf hc hV, trV]
    exact extract_eq hv (Int.le_of_lt hvw)
  | @widen Γ _ s _ _ ha hwv ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    simp only [bv_cast, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk (by omega) _, fun M hwf hc hV => ?_⟩
    cases s
    · simp only [tr, isSigned_eq ha, width_eq ha, Ty.isSigned, Ty.width, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, trV]
      exact zero_extend_eq hw hi0 hi (Int.le_of_lt hwv)
    · simp only [tr, isSigned_eq ha, width_eq ha, Ty.isSigned, Ty.width, ↓reduceIte,
        __smtx_model_eval, haM M hwf hc hV, trV]
      exact sign_extend_eq hw hi0 hi (Int.le_of_lt hwv)
  | @frac Γ k d hd =>
    intro env v hE he
    rw [feval, real_eq hd] at he
    cases he
    refine ⟨hasV_real_of _, fun M _ _ _ => ?_⟩
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    simp [tr, __smtx_model_eval, lit_eval, trV, ratOf_num_den, __smtx_to_real_coerce,
      __smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, __smtx_model_eval_qdiv_total,
      native_rdiv_total, native_rat_to_real, native_mk_real, native_int_to_real, hd', hd]
    simp [ratOf]
  | rPlus ha _ iha ihb | rMinus ha _ iha ihb | rTimes ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨p, rfl⟩ := hasV_real hxT
    obtain ⟨q, rfl⟩ := hasV_real hyT
    simp only [arith_plus, arith_minus, arith_times] at he
    rw [real_eq (den_mul_ne p q)] at he
    cases he
    refine ⟨hasV_real_of _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hwf hc hV, hbM M hwf hc hV, trV, ratOf_num_den, __smtx_model_eval_plus,
      __smtx_model_eval__, __smtx_model_eval_mult, native_rplus, native_rneg, native_rmult,
      native_rat_to_real, ratOf_add, ratOf_sub, ratOf_mul]
    congr 1
    push_cast
    ring
  | rDiv ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨p, rfl⟩ := hasV_real hxT
    obtain ⟨q, rfl⟩ := hasV_real hyT
    by_cases hz : q.num = 0
    · simp [arith_div, hz] at he
    simp only [arith_div, hz, ↓reduceDIte] at he
    have hd : (p.den : Int) * q.num ≠ 0 :=
      Int.mul_ne_zero (by exact_mod_cast p.den_ne_zero) hz
    rw [real_eq hd] at he
    cases he
    refine ⟨hasV_real_of _, fun M hwf hc hV => ?_⟩
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Rat.num_ne_zero.mp hz)
    simp [tr, isBv_eq ha, isReal_eq ha, Ty.isBv, Ty.isReal, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV, ratOf_num_den, __smtx_to_real_coerce, ratOf_div p hz,
      __smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, __smtx_model_eval_qdiv_total,
      native_rdiv_total, native_rat_to_real, native_mk_real, hq]
  | rNeg ha ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨p, rfl⟩ := hasV_real hxT
    simp only [arith_neg] at he
    cases he
    have hv : Value.RealV (0 - p.num) p.den = .RealV (-p).num (-p).den := by simp
    rw [hv]
    refine ⟨hasV_real_of _, fun M hwf hc hV => ?_⟩
    simp [tr, isBv_eq ha, Ty.isBv, __smtx_model_eval, haM M hwf hc hV, trV, ratOf_num_den,
      __smtx_model_eval_uneg, native_rneg, native_rat_to_real, ratOf_neg]
  | rLt ha _ iha ihb | rGt ha _ iha ihb | rLe ha _ iha ihb | rGe ha _ iha ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨p, rfl⟩ := hasV_real hxT
    obtain ⟨q, rfl⟩ := hasV_real hyT
    simp only [arith_lt, arith_le] at he
    cases he
    refine ⟨trivial, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hwf hc hV, hbM M hwf hc hV, trV, ratOf_num_den, __smtx_model_eval_lt,
      __smtx_model_eval_leq, __smtx_model_eval_gt, __smtx_model_eval_geq, native_rlt, native_rleq,
      native_rat_to_real, Rat.cast_lt, Rat.cast_le]
    all_goals
      congr 1
      first
        | exact decide_eq_decide.mpr (Rat.lt_iff _ _)
        | (rw [← decide_not]
           exact decide_eq_decide.mpr (not_lt.symm.trans (not_congr (Rat.lt_iff _ _))))
  | @invoke Γ s args hs hl hargs ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i vs hvs
    have hmem := (findSig_spec hs).1
    obtain ⟨hvsT, hvsM⟩ := ev_list hE args (s.params.map Prod.snd) vs (by simpa using hl) ih hvs
    refine ⟨hct.1 s hmem _ vs v hvsT he, fun M hw hc hV => ?_⟩
    simp only [tr, hs, trs_eq]
    rw [eval_spine M _ _ rfl, hvsM M hw hc hV]
    exact hc.1 s hmem _ vs v hvsT he
  | @app Γ f args As B s hs hf hl hargs ihf ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i c hcv
    ok_split he
    rename_i vs hvs
    obtain ⟨hmem, happ, hps, hret⟩ := findApp_spec hs
    obtain ⟨hcT, hcM⟩ := ihf env c hE hcv
    obtain ⟨hvsT, hvsM⟩ := ev_list hE args As vs hl ih hvs
    have hall : List.Forall₂ (HasV D) (c :: vs) (s.params.map Prod.snd) := by
      rw [hps]; exact .cons hcT hvsT
    refine ⟨hret ▸ hct.2.1 s hmem happ c vs v hall he, fun M hw hc hV => ?_⟩
    simp only [tr, tyE_eq hf, hs, trs_eq]
    rw [eval_spine M _ _ rfl]
    simp only [List.map_cons, hcM M hw hc hV, hvsM M hw hc hV]
    exact hc.2.1 s hmem happ c vs v hall he
  | assume _ _ ihp ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i b hb
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      obtain ⟨hv, hM⟩ := ihb env v hE he
      exact ⟨hv, fun M hw hc hV => by simp only [tr]; exact hM M hw hc hV⟩
  | assumeAll _ _ _ _ ihb =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i b hb
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      obtain ⟨hv, hM⟩ := ihb env v hE he
      exact ⟨hv, fun M hw hc hV => by simp only [tr]; exact hM M hw hc hV⟩
  | @adt Γ c d i fs args hc hl hargs ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i vs hvs
    obtain ⟨hvsT, hvsM⟩ := ev_list hE args (fs.map Prod.snd) vs (by simpa using hl) ih hvs
    have hv : v = .ADTV c [] vs := by
      cases P with
      | Program fns cs ss is eq _ =>
      obtain ⟨⟨ps, hlc, _⟩, hls⟩ := hPD.1 c d i fs hc
      rw [fconstruct] at he
      simp only [hlc, hls, hO.resolve_all] at he
      cases he; rfl
    subst hv
    refine ⟨hasV_adt hc hvsT, fun M hw hcl hV => ?_⟩
    simp only [tr, hc, trs_eq, trV, trVs_eq]
    rw [eval_spine M _ _ rfl, hvsM M hw hcl hV]
    apply applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike])
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    clear hvsM hvs he
    generalize fs.map Prod.snd = Ts at hvsT
    induction hvsT with
    | nil => cases hu
    | cons h _ ihh =>
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact trV_ne hS.data h
      · exact ihh hu'
  | @tuple Γ es Ts hT hl hes ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i vs hvs
    cases he
    obtain ⟨hvsT, hvsM⟩ := ev_list hE es Ts vs hl ih hvs
    obtain ⟨hTs, d, hf, hd, hs, hT'⟩ := fragTy_tuple hT
    refine ⟨hasV_tuple_of hT hvsT, fun M hw hcl hV => ?_⟩
    simp only [tr, tyEs_of hl hes, hT', trs_eq, trV_tuple hS.data hf hvsT]
    rw [eval_spine M _ _ rfl, hvsM M hw hcl hV]
    apply applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike])
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨T, _, hT⟩ := forall₂_left_of_mem hvsT u hu
    exact trV_ne hS.data hT
  | @tupSel Γ e Ts i T he hi hT ih =>
    intro env v hE hev
    rw [feval] at hev
    ok_split hev
    rename_i w hw
    obtain ⟨hwT, hM⟩ := ih env _ hE hw
    obtain ⟨vs, rfl, hvs⟩ := hasV_tuple hwT
    dsimp only at hev
    have hvj := (nth_spec vs i v hev).2
    have hv : HasV D v T := forall₂_getElem? hvs hvj hT
    obtain ⟨hTs, d, hf, hd, hs, hT'⟩ := fragTy_tuple (he.fragTy hS)
    refine ⟨hv, fun M hwf hcl hV => ?_⟩
    have hlen : vs.length = Ts.length := hvs.length_eq
    simp only [tr, tyE_eq he, hT', __smtx_model_eval, hM M hwf hcl hV, __smtx_model_eval_dt_sel,
      trV_tuple hS.data hf hvs, head_applyVs, __smtx_apply_head_value, native_veq, native_ite,
      decide_true, ↓reduceIte]
    rw [dt_num_sels d.decl, (tupSorts_spec hs).2]
    simp only [Option.map_some, trTs_eq, List.length_map, Option.getD_some, ← hlen]
    generalize (i - 1).toNat = j at hvj ⊢
    have := arg_nth_applyVs (.DtCons (nm d.name) d.decl 0) (vs.map (trV D)) j
      (trV D v) (by simp [hvj])
    simpa using this
  | @isCons Γ a c d i fs hc _ ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i w hw
    obtain ⟨hwT, hM⟩ := ih env _ hE hw
    obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data hwT
    dsimp only at he
    cases he
    refine ⟨by simp [HasV], fun M hwf hcl hV => ?_⟩
    obtain ⟨hd, hi⟩ := findCtor_spec hc
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hname
    subst hdd
    simp only [tr, hc, __smtx_model_eval, hM M hwf hcl hV, __smtx_model_eval_dt_tester, trV, hc',
      trVs_eq, head_applyVs, __smtx_apply_head_value, native_veq]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · intro h
      injection h with _ _ hii
      subst hii
      rw [hi] at hi'
      cases hi'; rfl
    · rintro rfl
      rw [hc] at hc'
      cases hc'; rfl
  | @sel Γ a x d i j T hx _ ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i w hw
    obtain ⟨hwT, hM⟩ := ih env _ hE hw
    obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data hwT
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
    have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hname
    subst hdd
    have hsel : select_field (fs'.map fun f => Param.Param f.1 f.2) vs x = .Ok v := by
      cases P with
      | Program fns cs ss is eq _ =>
      obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c' d' i' fs' hc'
      simp only [hlc] at he
      rw [← select_field_params hps]
      exact he
    obtain ⟨j', T', hj', hvj⟩ := select_field_spec fs' vs hsel
    have hfs := findSel_of hS.data hd' hi' hj'
    rw [hx] at hfs
    cases hfs
    have hv : HasV D v T := forall₂_getElem? hvs hvj (by simp [hj'])
    refine ⟨hv, fun M hwf hcl hV => ?_⟩
    have hlen : vs.length = fs'.length := by simpa using hvs.length_eq
    simp only [tr, hx, __smtx_model_eval, hM M hwf hcl hV, __smtx_model_eval_dt_sel, trV, hc',
      trVs_eq, head_applyVs, __smtx_apply_head_value, native_veq, native_ite, decide_true,
      ↓reduceIte]
    rw [dt_num_sels d'.decl, ctorFields_data hS.data hd', hi']
    simp only [Option.map_some, List.length_map, Option.getD_some, ← hlen]
    have := arg_nth_applyVs (.DtCons (nm d'.name) d'.decl i) (vs.map (trV D)) j (trV D v)
      (by simp [hvj])
    simpa using this

  | @setEmpty Γ A hA =>
    intro env v hE he
    rw [feval, feval_list] at he
    dsimp only [set_insert_all] at he
    cases he
    rw [resolve_frag hO _ A hA.1]
    exact ⟨hasV_set_of hA.1 hA.2 (fun _ h => nomatch h), fun M _ _ _ => by
      simp only [tr, trs, __smtx_model_eval, trV, trVl, setOf]⟩
  | @setOne Γ a A ha hEA ih =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i vs hvs
    ok_split he
    rename_i zs hzs
    cases he
    obtain ⟨hvT, hvM⟩ := ev_list hE [a] [A] vs rfl (fun p hp => by
      simp at hp
      subst hp
      exact ih) hvs
    obtain ⟨x, rfl, hxT⟩ : ∃ x, vs = [x] ∧ HasV D x A := by
      cases hvT with
      | cons h hs => cases hs; exact ⟨_, rfl, h⟩
    have hA := hasV_fragTy hxT
    have hx1 : ∀ y ∈ [x], HasV D y A := fun y hy => by
      rw [List.mem_singleton.mp hy]; exact hxT
    rw [set_insert_all_one hO P x] at hzs
    cases hzs
    rw [resolve_frag hO _ A hA]
    refine ⟨hasV_set_of hA hEA hx1, fun M hw hc hV => ?_⟩
    have haM := hvM M hw hc hV
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at haM
    simp only [tr, trs, __smtx_model_eval, haM]
    rw [trV_singleton hS.data hxT]
  | @setAdd Γ s a A _ _ hCA ihs iha =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i x hx
    ok_split he
    rename_i zs hzs
    cases he
    obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
    obtain ⟨hxT, hxM⟩ := iha env _ hE hx
    obtain ⟨xs, rfl, hA, hxs⟩ := hasV_set hsT
    have hEA : SetEl D A := (hasV_fragTy hsT).2
    simp only [set_elems] at hzs
    obtain ⟨hzT, hzm⟩ := set_insert_hasV hO P (cmpV_of hO hS hPD hct hCA) hxs hxT hzs
    have hx1 : ∀ y ∈ [x], HasV D y A := fun y hy => by
      rw [List.mem_singleton.mp hy]; exact hxT
    refine ⟨hasV_set_of hA hEA hzT, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, hsM M hw hc hV, hxM M hw hc hV, set_with]
    rw [trV_singleton hS.data hxT]
    exact trV_union hS.data hx1 hxs hzT fun w => by rw [hzm]; simp
  | @elementOf Γ a s A _ _ hCA iha ihs =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i b hb
    cases he
    obtain ⟨hxT, hxM⟩ := iha env _ hE hx
    obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
    obtain ⟨xs, rfl, hA, hxs⟩ := hasV_set hsT
    simp only [set_elems] at hb
    have hb' := set_contains_cmp hO P (cmpV_of hO hS hPD hct hCA) hxs hxT hb
    subst hb'
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, hsM M hw hc hV, hxM M hw hc hV]
    rw [trV_member hS.data x hxs]
    simp only [trV]
  | @subsetOf Γ s u A _ _ hCA ihs ihu =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i uv hu'
    ok_split he
    rename_i b hb
    cases he
    obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
    obtain ⟨huT, huM⟩ := ihu env _ hE (eval_set_ok hu')
    obtain ⟨xs, rfl, hA, hxs⟩ := hasV_set hsT
    obtain ⟨ys, rfl, _, hys⟩ := hasV_set huT
    simp only [set_elems] at hb
    have hb' := subset_cmp hO P (cmpV_of hO hS hPD hct hCA) hxs hys hb
    subst hb'
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, hsM M hw hc hV, huM M hw hc hV]
    rw [trV_subset hS.data hxs hys]
    simp only [trV]
  | @setUnion Γ s u A _ _ hCA ihs ihu =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i uv hu'
    ok_split he
    rename_i zs hzs
    cases he
    obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
    obtain ⟨huT, huM⟩ := ihu env _ hE (eval_set_ok hu')
    obtain ⟨xs, rfl, hA, hxs⟩ := hasV_set hsT
    have hEA : SetEl D A := (hasV_fragTy hsT).2
    obtain ⟨ys, rfl, _, hys⟩ := hasV_set huT
    simp only [set_elems] at hzs
    obtain ⟨hzT, hzm⟩ := set_insert_all_hasV hO P (cmpV_of hO hS hPD hct hCA) ys xs zs hxs hys hzs
    refine ⟨hasV_set_of hA hEA hzT, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, hsM M hw hc hV, huM M hw hc hV, set_with]
    exact trV_union hS.data hxs hys hzT hzm
  | @setInter Γ s u A _ _ hCA ihs ihu =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i uv hu'
    ok_split he
    rename_i zs hzs
    cases he
    obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
    obtain ⟨huT, huM⟩ := ihu env _ hE (eval_set_ok hu')
    obtain ⟨xs, rfl, hA, hxs⟩ := hasV_set hsT
    have hEA : SetEl D A := (hasV_fragTy hsT).2
    obtain ⟨ys, rfl, _, hys⟩ := hasV_set huT
    simp only [set_elems] at hzs
    have hz := set_filter_hasV hO P (cmpV_of hO hS hPD hct hCA) ys true hys xs zs hxs hzs
    subst hz
    refine ⟨hasV_set_of hA hEA fun z hz => hxs z (List.mem_filter.mp hz).1, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, hsM M hw hc hV, huM M hw hc hV, set_with]
    exact trV_inter hS.data hxs hys
  | @setDiff Γ s u A _ _ hCA ihs ihu =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i sv hs'
    ok_split he
    rename_i uv hu'
    ok_split he
    rename_i zs hzs
    cases he
    obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
    obtain ⟨huT, huM⟩ := ihu env _ hE (eval_set_ok hu')
    obtain ⟨xs, rfl, hA, hxs⟩ := hasV_set hsT
    have hEA : SetEl D A := (hasV_fragTy hsT).2
    obtain ⟨ys, rfl, _, hys⟩ := hasV_set huT
    simp only [set_elems] at hzs
    have hz := set_filter_hasV hO P (cmpV_of hO hS hPD hct hCA) ys false hys xs zs hxs hzs
    subst hz
    refine ⟨hasV_set_of hA hEA fun z hz => hxs z (List.mem_filter.mp hz).1, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, hsM M hw hc hV, huM M hw hc hV, set_with]
    exact trV_minus hS.data hxs hys
  | @mapApply Γ m k A B _ _ ihm ihk =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i mv hm
    ok_split he
    rename_i x hx
    obtain ⟨hmT, hmM⟩ := ihm env _ hE hm
    obtain ⟨hxT, hxM⟩ := ihk env _ hE hx
    obtain ⟨xs, d, rfl, _, _, hkA, hd, hxs⟩ := hasV_map hmT
    have hEM := (hasV_fragTy hmT).2.2.2
    dsimp only at he
    obtain ⟨hget, hvT⟩ := map_get_hasV hS.data hO P hPD hEM.1 hxs hd hxT
    rw [hget] at he
    cases he
    refine ⟨hvT, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, hmM M hw hc hV, hxM M hw hc hV]
    exact trV_select hS.data hkA hd hxs x
  | @mapUpdated Γ m k w A B _ _ _ ihm ihk ihw =>
    intro env v hE he
    rw [feval] at he
    ok_split he
    rename_i mv hm
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hmT, hmM⟩ := ihm env _ hE hm
    obtain ⟨hxT, hxM⟩ := ihk env _ hE hx
    obtain ⟨hyT, hyM⟩ := ihw env _ hE hy
    obtain ⟨xs, d, rfl, hA, hB, hkA, hd, hxs⟩ := hasV_map hmT
    have hEM := (hasV_fragTy hmT).2.2.2
    dsimp only at he
    ok_split he
    rename_i ys hys
    cases he
    obtain ⟨hysT, hl⟩ := map_put_hasV hS.data hO P hPD hEM.1 hxs hxT hyT hys
    refine ⟨hasV_map_of hA hB hkA hEM.1 hEM.2 hd hysT, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, hmM M hw hc hV, hxM M hw hc hV, hyM M hw hc hV]
    exact trV_store hS.data hkA hd hxs hysT hxT hyT hl

/-- The bodies of the functions of `S` are typed, so their calls give values of their types, with
any fuel. -/
theorem call_ty (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) :
    ∀ (k : Nat) (n : Int), n.toNat = k → CallTy G O P D S n
  | 0, n, hn => by
    refine ⟨?_, fun s hs happ f vs v hvs hc => ?_, fun s hs happ T f g c hT hf hg he => by
      rcases hP.1 s hs with ⟨hf', -⟩ | ha
      · rw [hf'] at happ; cases happ
      · exact ha.2.2.2.2.2 T f g c hT hf hg he⟩
    · intro s _ tenv vs v _ hc
      rw [fcall_zero (by omega)] at hc
      cases hc
    · rcases hP.1 s hs with ⟨hf, -⟩ | ha
      · rw [hf] at happ; cases happ
      · exact ha.2.2.2.1 n f vs v hvs hc
  | k + 1, n, hn => by
    have ih := call_ty hO hty hS hP k (n - 1) (by omega)
    refine ⟨?_, fun s hs happ f vs v hvs hc => ?_, fun s hs happ T f g c hT hf hg he => by
      rcases hP.1 s hs with ⟨hf', -⟩ | ha
      · rw [hf'] at happ; cases happ
      · exact ha.2.2.2.2.2 T f g c hT hf hg he⟩
    rotate_left
    · rcases hP.1 s hs with ⟨hf, -⟩ | ha
      · rw [hf] at happ; cases happ
      · exact ha.2.2.2.1 n f vs v hvs hc
    intro s hs tenv vs v hvs hc
    have hn : ¬n ≤ 0 := by omega
    rcases hP.1 s hs with ⟨-, ⟨body, hbody, hbty⟩ | ⟨g, hg, hgT⟩ | hfl⟩ | ha
    rotate_left 2
    · exact absurd hc (hfl.no_call _ _ _ _)
    · exact absurd hc (ha.no_call _ _ _ _)
    · rw [fcall_body hbody hn] at hc
      ok_split hc
      rename_i bs hbs
      have hE : EnvTy D s.params (Env.Env (bind_types [] [] tenv) bs) := by
        intro x T hx w hw
        obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
        rw [lookup_var_det hw hu]; exact huT
      exact (ev hO hty hS hP.data ih hbty _ _ hE hc).1
    · rw [fcall_graph hg hn] at hc
      exact (hgT vs v hvs hc).1

theorem call_ty' (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (n : Int) :
    CallTy G O P D S n :=
  call_ty hO hty hS hP _ n rfl

end Agree

/-! ## The intended model, with the calls as the functions

The model `star (defs D S) (interpOf G O P D S) M0 cd N` of `Inox/Model.lean`, where a function of
`S` applied to values is the value of its call, when a call with some fuel gives one. -/

section Star

theorem take_drop_cons {α : Type} : ∀ {l : List α} {k : Nat} {p : α} {rest : List α},
    l.drop k = p :: rest → l.take (k + 1) = l.take k ++ [p] ∧ l.drop (k + 1) = rest
  | [], k, _, _, h => by cases k <;> simp at h
  | a :: l, 0, _, _, h => by simp only [List.drop_zero, List.cons.injEq] at h; simp [h.1, h.2]
  | a :: l, k + 1, _, _, h => by
    simp only [List.drop_succ_cons] at h
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.cons.injEq,
      true_and]
    exact take_drop_cons h

theorem drop_cons_of_lt {α : Type} {l : List α} {k : Nat} (h : k < l.length) :
    ∃ p rest, l.drop k = p :: rest := by
  cases hd : l.drop k with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons p rest => exact ⟨p, rest, rfl⟩

theorem funVal_eq (cd : Codes) {d : Def} {vs : List SmtValue} {p : native_String × SmtType}
    {rest : List (native_String × SmtType)} (h : d.params.drop vs.length = p :: rest) :
    funVal cd d vs = .Fun (cd.code d.name d.ty vs) p.2 (arrow rest d.ret) := by
  unfold funVal; rw [h]

theorem eval_apply_fun (M : SmtModel) {v : SmtValue} (hv : v ≠ .NotValue) (e : ModelId)
    (A B : SmtType) :
    __smtx_model_eval_apply M (.Fun e A B) v = native_eval_fun_apply M e A B v := by
  cases v <;> first | rfl | exact absurd rfl hv

theorem sig_eq_of_name :
    ∀ {S : List Sig}, (S.map Sig.name).Nodup → ∀ {s s' : Sig}, s ∈ S →
    s' ∈ S → s.name = s'.name → s = s'
  | [], _, _, _, h, _, _ => by simp at h
  | a :: S, hnd, s, s', h1, h2, hn => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨s', h2', hn.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨s, h1', hn⟩) hnd.1
    · exact sig_eq_of_name hnd.2 h1' h2' hn

/-- The functions of `S`, as functions of the model. -/
def defs (D : List Data) (S : List Sig) : List Def := S.map (Sig.toDef D)

theorem lookup_toDef : ∀ {S : List Sig}, (S.map Sig.name).Nodup → ∀ {s : Sig}, s ∈ S →
    lookup (defs D S) (s.toDef D).name (s.toDef D).ty = some (s.toDef D)
  | [], _, _, h => by simp at h
  | a :: S, hnd, s, hs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [lookup, defs]
    · have hne : (a.toDef D).name ≠ (s.toDef D).name := fun h =>
        hnd.1 (List.mem_map.mpr ⟨s, hs, (nm_inj h).symm⟩)
      have ih := lookup_toDef (D := D) hnd.2 hs
      simp only [lookup, defs] at ih
      simp [lookup, defs, hne, ih]

theorem toDef_params_ne {S : List Sig} (hS : SigOk D S) {s : Sig} (hs : s ∈ S) :
    ∀ q ∈ (s.toDef D).params, q.2 ≠ .None := by
  intro q hq
  simp only [Sig.toDef, ptys, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact trT_ne hS.data (hS.params s hs p hp)

/-- A result of the function `s` on the values `vs` with `n` fuel: that of its call, or that of
the application of the first value to the others, where the applications of function values call
`s`. -/
def SRes (G : Graph) (O : Oracle) (P : Program) (n : Int) (s : Sig) (vs : List Value)
    (v : Value) : Prop :=
  fcall G O P n s.name [] [] vs = .Ok v ∨
    (s.app = true ∧ ∃ f xs, vs = f :: xs ∧ fapply G O P n f xs = .Ok v)

theorem SRes.mono {G : Graph} {O : Oracle} {P : Program} {n m : Int} {s : Sig}
    {vs : List Value} {v : Value} (h : SRes G O P n s vs v) (hnm : n ≤ m) :
    SRes G O P m s vs v := by
  rcases h with h | ⟨ha, f, xs, rfl, h⟩
  · exact .inl ((fcall_mono_all hnm _ _ _ _).ok h)
  · exact .inr ⟨ha, f, xs, rfl, (fapply_mono_all hnm _ _).ok h⟩

/-- A result of a function is that of its call, or that of an application where the
applications of function values call it. -/
theorem sres_cases {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value} {v : Value}
    (h : SRes G O P n s vs v) :
    (s.app = false ∧ fcall G O P n s.name [] [] vs = .Ok v) ∨
      (AppSig G O P D s ∧ ∃ f xs, vs = f :: xs ∧ fapply G O P n f xs = .Ok v) := by
  rcases hP.1 s hs with ⟨hf, -⟩ | ha
  · rcases h with h | ⟨happ, -⟩
    · exact .inl ⟨hf, h⟩
    · rw [hf] at happ; cases happ
  · rcases h with h | ⟨-, h⟩
    · exact absurd h (ha.no_call _ _ _ _)
    · exact .inr ⟨ha, h⟩

/-- A result of a function that is no dispatcher is that of its call. -/
theorem SRes.call_of {G : Graph} {O : Oracle} {P : Program} {n : Int} {s : Sig}
    {vs : List Value} {v : Value} (h : SRes G O P n s vs v) (hf : s.app = false) :
    fcall G O P n s.name [] [] vs = .Ok v := by
  rcases h with h | ⟨happ, -⟩
  · exact h
  · rw [hf] at happ; cases happ

/-- A result of a function that has a body is that of its call. -/
theorem SRes.call {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {n : Int} {s : Sig} {vs : List Value} {v : Value} (h : SRes G O P n s vs v)
    (hP : ProgTy G O D S P) (hs : s ∈ S) {body : Expr} (hb : HasBody G P s body) :
    fcall G O P n s.name [] [] vs = .Ok v := by
  rcases sres_cases hP hs h with ⟨-, h⟩ | ⟨ha, -⟩
  · exact h
  · obtain ⟨-, -, hp, -⟩ := ha
    cases P with
    | Program fs _ _ _ _ _ => exact absurd hb.2 (hp _)

/-- No function of `S` is a dispatcher. -/
def NoApp (S : List Sig) : Prop := ∀ s ∈ S, s.app = false

/-- The functions of a model that agrees with the calls give the results of the functions. -/
theorem CallsOk.sres {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {n : Int} {M : SmtModel} (hc : CallsOk G O P D S n M) {s : Sig} (hs : s ∈ S)
    {vs : List Value} {v : Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (h : SRes G O P n s vs v) :
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) =
      trV D v := by
  rcases h with h | ⟨ha, f, xs, rfl, h⟩
  · exact hc.1 s hs [] vs v hvs h
  · exact hc.2.1 s hs ha f xs v hvs h

/-- A function that says where the applications of function values fail has no result. -/
theorem SRes.not_fail {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value} {v : Value}
    (h : SRes G O P n s vs v) : s.fail = false := by
  cases hf : s.fail
  · rfl
  have hF := hP.fails s hs hf
  rcases h with h | ⟨happ, -⟩
  · exact absurd h (hF.no_call _ _ _ _)
  · rw [hF.2.2.2.1] at happ; cases happ

open Classical in
/-- The interpretation of the functions of `S` that say where the applications of function values
fail: whether the application of a function value to arguments whose SMT values are `ws` has no
value (`Fails`). The coding makes it the same for the function values and arguments of the same
SMT values (`FailSig`). Otherwise, `I`. -/
noncomputable def failInterp (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) (I : SmtValue) : SmtValue :=
  if ∃ s ∈ S, s.fail = true ∧ s.toDef D = d then
    .Boolean (decide ¬ ∃ s ∈ S, ∃ f vs, s.toDef D = d ∧
      List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) ∧ ws = (f :: vs).map (trV D) ∧
      ¬ Fails G O P f vs)
  else I

theorem failInterp_fail {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) (hfl : s.fail = true) (hF : FailSig G O P D s) {f : Value}
    {vs : List Value} (hvs : List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd))
    (I : SmtValue) :
    failInterp G O P D S (s.toDef D) ((f :: vs).map (trV D)) I =
      .Boolean (decide (Fails G O P f vs)) := by
  have h1 : ∃ s' ∈ S, s'.fail = true ∧ s'.toDef D = s.toDef D := ⟨s, hs, hfl, rfl⟩
  rw [failInterp, if_pos h1, Smtm.SmtValue.Boolean.injEq]
  refine decide_eq_decide.mpr ⟨fun hn => Classical.byContradiction fun hnf => hn
    ⟨s, hs, f, vs, rfl, hvs, rfl, hnf⟩, fun hfa ⟨s', hs', f', vs', hd, hvs', hm, hnf⟩ => ?_⟩
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  exact hF.2.2.2.2 f' vs' f vs hvs' hvs hm.symm hnf hfa

theorem failInterp_other {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) (hfl : s.fail = false) (ws : List SmtValue) (I : SmtValue) :
    failInterp G O P D S (s.toDef D) ws I = I := by
  have h1 : ¬ ∃ s' ∈ S, s'.fail = true ∧ s'.toDef D = s.toDef D := by
    rintro ⟨s', hs', hf', hd⟩
    have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
    subst this
    rw [hfl] at hf'; cases hf'
  simp only [failInterp, h1, ↓reduceIte]

open Classical in
/-- The interpretation of the functions of `S` by their calls: the value of a call with some fuel
to values of Inox whose SMT values are `ws`, if one gives a value, and otherwise no value. Two
lists of values of Inox are the same SMT values when they differ by the order of the elements of
their sets only, and the calls to them give the same SMT value (`call_congr`). The functions that
say where the applications fail are interpreted by `failInterp`. -/
noncomputable def interpOf (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) : SmtValue :=
  failInterp G O P D S d ws <|
  if h : ∃ v, ∃ s ∈ S, ∃ n vs, (s.toDef D) = d ∧
      List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ws = vs.map (trV D) ∧
      SRes G O P n s vs v then
    trV D h.choose else .NotValue

open Classical in
/-- The interpretation of the functions of `S` by their calls with `n` fuel. -/
noncomputable def interpAt (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (n : Int) (d : Def) (ws : List SmtValue) : SmtValue :=
  failInterp G O P D S d ws <|
  if h : ∃ v, ∃ s ∈ S, ∃ vs, (s.toDef D) = d ∧
      List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ws = vs.map (trV D) ∧
      SRes G O P n s vs v then
    trV D h.choose else .NotValue

/-- The calls with `n` fuel to values that are the same SMT values give the same SMT value. -/
def CallCongr (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int) :
    Prop :=
  ∀ s ∈ S, ∀ vs vs' v v', List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) → vs.map (trV D) = vs'.map (trV D) →
    SRes G O P n s vs v → SRes G O P n s vs' v' →
    trV D v = trV D v'

theorem interpAt_eq {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S) {n : Int}
    (hP : ProgTy G O D S P)
    (hcg : CallCongr G O P D S n) {s : Sig} (hs : s ∈ S) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : SRes G O P n s vs v) :
    interpAt G O P D S n (s.toDef D) (vs.map (trV D)) = trV D v := by
  rw [interpAt, failInterp_other hS hs (hc.not_fail hP hs)]
  have h : ∃ v, ∃ s' ∈ S, ∃ vs', (s'.toDef D) = (s.toDef D) ∧
      List.Forall₂ (HasV D) vs' (s'.params.map Prod.snd) ∧ vs.map (trV D) = vs'.map (trV D) ∧
      SRes G O P n s' vs' v :=
    ⟨v, s, hs, vs, rfl, hvs, rfl, hc⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨s', hs', vs', hd, hvs', hm, hc'⟩ := h.choose_spec
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  exact (hcg s' hs' vs vs' v _ hvs hvs' hm hc hc').symm

theorem interpOf_eq {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    (hP : ProgTy G O D S P)
    (hcg : ∀ n, CallCongr G O P D S n) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value}
    {v : Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : SRes G O P n s vs v) :
    interpOf G O P D S (s.toDef D) (vs.map (trV D)) = trV D v := by
  rw [interpOf, failInterp_other hS hs (hc.not_fail hP hs)]
  have h : ∃ v, ∃ s' ∈ S, ∃ n vs', (s'.toDef D) = (s.toDef D) ∧
      List.Forall₂ (HasV D) vs' (s'.params.map Prod.snd) ∧ vs.map (trV D) = vs'.map (trV D) ∧
      SRes G O P n s' vs' v :=
    ⟨v, s, hs, n, vs, rfl, hvs, rfl, hc⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨s', hs', n', vs', hd, hvs', hm, hc'⟩ := h.choose_spec
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  rcases Int.le_total n n' with hnn | hnn
  · exact (hcg n' s' hs' vs vs' v _ hvs hvs' hm (hc.mono hnn) hc').symm
  · exact (hcg n s' hs' vs vs' v _ hvs hvs' hm hc (hc'.mono hnn)).symm

theorem typed_map {D : List Data} (hD : DataOk D) (M : SmtModel) :
    ∀ {ps : List (Id × Ty)} {vs : List Value}, List.Forall₂ (HasV D) vs (ps.map Prod.snd) →
      List.Forall₂ (Typed M) (ptys D ps) (vs.map (trV D))
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (typed_trV hD M _ h) (typed_map hD M hs)

/-- The values of the sorts of the types of the bridge are those of the values of the types, when
no real is among them: a real of a model need not be a fraction. -/
theorem typed_inv {D : List Data} (hD : DataOk D) (hR : RealFree D) {M : SmtModel}
    {ps : List (Id × Ty)} (hf : ∀ p ∈ ps, FragTy D p.2) (hne : ∀ p ∈ ps, NoReal p.2) :
    ∀ {ws : List SmtValue}, List.Forall₂ (Typed M) (ptys D ps) ws →
      ∃ vs, List.Forall₂ (HasV D) vs (ps.map Prod.snd) ∧ ws = vs.map (trV D) := by
  induction ps with
  | nil => intro ws h; simp only [ptys, List.map_nil] at h; cases h; exact ⟨[], .nil, rfl⟩
  | cons p ps ih =>
    intro ws h
    simp only [ptys, List.map_cons] at h
    cases h with
    | cons hw hws =>
      obtain ⟨vs, hvs, rfl⟩ := ih (fun q hq => hf q (.tail _ hq)) (fun q hq => hne q (.tail _ hq))
        hws
      obtain ⟨v, hv, rfl⟩ := typed_inv1 hD hR (hf p (.head _)) (hne p (.head _)) hw.1 hw.2
      exact ⟨v :: vs, .cons hv hvs, rfl⟩

theorem applyAll_setConsts (M : SmtModel) (σ : List (native_String × SmtType × SmtValue)) :
    ∀ fv ws, applyAll (setConsts M σ) fv ws = applyAll M fv ws
  | _, [] => rfl
  | fv, w :: ws => by
    simp only [applyAll]
    rw [model_eval_apply_setConsts]
    exact applyAll_setConsts M σ _ ws

/-- Applying the function value of `d` applied to `ws` to the remaining values `rest` applies `d`
to all of them, when that gives a value of its sort. -/
theorem applyAll_funVal {Q : List Def} {I : Def → List SmtValue → SmtValue} {M0 N : SmtModel}
    {cd : Codes} {d : Def} (hd : lookup Q d.name d.ty = some d)
    (hp : ∀ q ∈ d.params, q.2 ≠ .None) :
    ∀ (rest ws : List SmtValue), ws.length < d.params.length →
      ws.length + rest.length = d.params.length →
      List.Forall₂ (Typed M0) (d.params.drop ws.length) rest →
      Typed M0 (d.name, d.ret) (I d (ws ++ rest)) →
      applyAll (Model.star Q I M0 cd N) (funVal cd d ws) rest = I d (ws ++ rest)
  | [], ws, hlt, hlen, _, _ => by simp at hlen; omega
  | x :: rest, ws, hlt, hlen, hty, hI => by
    obtain ⟨p, r, hdrop⟩ := drop_cons_of_lt hlt
    rw [hdrop] at hty
    cases hty with
    | cons hx hty =>
    have hxne : x ≠ .NotValue := by
      intro h; subst h
      exact hp p (List.mem_of_mem_drop (by rw [hdrop]; exact .head _)) (by rw [← hx.1]; rfl)
    obtain ⟨_, hdrop1⟩ := take_drop_cons hdrop
    simp only [applyAll]
    rw [funVal_eq cd hdrop, eval_apply_fun _ hxne]
    simp only [native_eval_fun_apply, native_default_fun_id, cd.ne, ↓reduceIte, model_fun_lookup,
      Model.star, fns, cd.decode_code, hd]
    by_cases hlen' : ws.length + 1 < d.params.length
    · have hap : applied I cd d ws x = funVal cd d (ws ++ [x]) := by
        simp only [applied, hlen', ↓reduceIte]
      obtain ⟨p', r', hdrop'⟩ :=
        drop_cons_of_lt (l := d.params) (k := (ws ++ [x]).length) (by simp; omega)
      have hfv := funVal_eq cd hdrop'
      have hr : r = p' :: r' := by
        rw [← hdrop1, ← hdrop']; simp
      rw [hap, typedOr_of M0 (by rw [hfv, hr]; exact ⟨rfl, rfl⟩)]
      have := applyAll_funVal (N := N) (cd := cd) hd hp rest (ws ++ [x]) (by simp; omega)
        (by simp at hlen ⊢; omega)
        (by rw [show (ws ++ [x]).length = ws.length + 1 by simp, hdrop1]; exact hty)
        (by simpa using hI)
      rw [List.append_assoc, List.singleton_append] at this
      exact this
    · have hlast : ws.length + 1 = d.params.length := by omega
      have hrest : rest = [] := by
        have : rest.length = 0 := by simp at hlen; omega
        exact List.eq_nil_of_length_eq_zero this
      subst hrest
      have hr : r = [] := by rw [← hdrop1, hlast]; simp
      have hap : applied I cd d ws x = I d (ws ++ [x]) := by
        simp only [applied, hlen', ↓reduceIte]
      rw [hap, typedOr_of M0 (by rw [hr]; exact hI)]
      rfl

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem call_tenv (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) (n : Int)
    (tenv : List TypeBinding) (vs : List Value) :
    fcall G O P n s.name [] tenv vs = fcall G O P n s.name [] [] vs := by
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn, fcall_zero hn]
  rcases hP.1 s hs with ⟨-, ⟨body, hbody, _⟩ | ⟨g, hg, _⟩ | ⟨-, hg, hp, -⟩⟩ | ⟨-, hg, hp, -⟩
  · rw [fcall_body hbody hn, fcall_body hbody hn]; simp only [bind_types]
  · rw [fcall_graph hg hn, fcall_graph hg hn]
  all_goals
    cases P with
    | Program fs _ _ _ _ _ =>
    dsimp only at hp
    rw [fcall, fcall, dite_eq_right_of_eq_false (eq_false hn),
      dite_eq_right_of_eq_false (eq_false hn), hg]
    dsimp only
    cases hl : lookup_fun fs s.name with
    | Ok fd => exact absurd hl (hp fd)
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The calls with `n` fuel agree with the functions of a model that interprets them by an
interpretation that agrees with these calls. -/
theorem star_apply (hS : SigOk D S) (I : Def → List SmtValue → SmtValue) (M0 N : SmtModel)
    (cd : Codes) {s : Sig} (hs : s ∈ S) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) (hv : HasV D v s.ret)
    (hI : I (s.toDef D) (vs.map (trV D)) = trV D v) :
    applyAll (Model.star (defs D S) I M0 cd N)
      (__smtx_model_eval (Model.star (defs D S) I M0 cd N)
        (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) = trV D v := by
  have hlook := lookup_toDef (D := D) hS.nodup hs
  have hlen : vs.length = s.params.length := by simpa using hvs.length_eq
  simp only [__smtx_model_eval, native_model_lookup]
  by_cases hnil : s.params = []
  · have hdp : (s.toDef D).params = [] := by simp [Sig.toDef, ptys, hnil]
    have hvs0 : vs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hnil]; rfl)
    subst hvs0
    have hdv : defVal I cd (s.toDef D) = trV D v := by
      simp only [defVal, hdp, ↓reduceIte]; exact hI
    rw [star_def (defs D S) I M0 cd N (k := model_key (nm s.name) (s.toDef D).ty)
        rfl
      hlook (by
        rw [hdv]
        simp only [model_key, Sig.toDef, ptys, hnil, List.map_nil, arrow]
        exact typed_trV hS.data M0 (nm s.name) hv)]
    rw [hdv]; rfl
  · have hpos : 0 < (s.toDef D).params.length := by
      simp only [Sig.toDef, ptys, List.length_map]
      exact List.length_pos_iff.mpr hnil
    have hdp : (s.toDef D).params ≠ [] := List.ne_nil_of_length_pos hpos
    obtain ⟨p, rest, hdrop0⟩ := drop_cons_of_lt (k := 0) hpos
    have hfv := funVal_eq cd (vs := []) hdrop0
    have hpar : (s.toDef D).params = p :: rest := by simpa using hdrop0
    have hdv : defVal I cd (s.toDef D) = funVal cd (s.toDef D) [] := by
      simp only [defVal, hdp, ↓reduceIte]
    rw [star_def (defs D S) I M0 cd N (k := model_key (nm s.name) (s.toDef D).ty)
        rfl
      hlook (by
        rw [hdv, hfv]
        show __smtx_typeof_value _ = arrow (s.toDef D).params (s.toDef D).ret ∧ _
        rw [hpar]; exact ⟨rfl, rfl⟩)]
    rw [hdv]
    have := applyAll_funVal (Q := defs D S) (I := I) (M0 := M0) (N := N) (cd := cd)
      hlook (toDef_params_ne hS hs) (vs.map (trV D)) [] (by simpa using hpos)
      (by simp only [List.length_nil, List.length_map, Nat.zero_add, hlen]
          simp [Sig.toDef, ptys])
      (by rw [List.length_nil, List.drop_zero]; exact typed_map hS.data M0 hvs)
      (by rw [List.nil_append, hI]; exact typed_trV hS.data M0 _ hv)
    rw [this, List.nil_append]; exact hI

/-- The calls and the applications with `n` fuel agree with the functions of a model that
interprets them by an interpretation that agrees with their results. -/
theorem callsOk_of (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (I : Def → List SmtValue → SmtValue) (M0 N : SmtModel) (cd : Codes) (n : Int)
    (hIn : ∀ s ∈ S, ∀ vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      SRes G O P n s vs v → I (s.toDef D) (vs.map (trV D)) = trV D v)
    (hIf : ∀ s ∈ S, s.fail = true → ∀ f vs, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
      I (s.toDef D) ((f :: vs).map (trV D)) = .Boolean (decide (Fails G O P f vs))) :
    CallsOk G O P D S n (Model.star (defs D S) I M0 cd N) := by
  refine ⟨fun s hs tenv vs v hvs hc => ?_, fun s hs happ f vs v hvs hc => ?_,
    fun s hs hfl f vs hvs => ?_⟩
  rotate_left 2
  · have hv : HasV D (.BoolV (decide (Fails G O P f vs))) s.ret := by
      rw [(hP.fails s hs hfl).1]; trivial
    exact star_apply hS I M0 N cd hs hvs hv (hIf s hs hfl f vs hvs)
  · rw [call_tenv hP hs] at hc
    exact star_apply hS I M0 N cd hs hvs ((call_ty' hO hty hS hP n).1 s hs [] vs v hvs hc)
      (hIn s hs vs v hvs (.inl hc))
  · exact star_apply hS I M0 N cd hs hvs ((call_ty' hO hty hS hP n).2.1 s hs happ f vs v hvs hc)
      (hIn s hs _ v hvs (.inr ⟨happ, f, vs, rfl, hc⟩))

end Star

/-! ## The defining equations hold in the intended model -/

section Equations

theorem eval_eq_term (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (.eq x y) =
      __smtx_model_eval_eq (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval]

theorem eval_eq_bool (a b : SmtValue) : ∃ c, __smtx_model_eval_eq a b = .Boolean c := by
  unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩

theorem eval_eq_self {D : List Data} (hD : DataOk D) {v : Value} {T : Ty} (h : HasV D v T) :
    __smtx_model_eval_eq (trV D v) (trV D v) = .Boolean true := by
  rw [eval_eq_trV hD h]; simp [trV]

theorem typed_bindValues {M : SmtModel} : ∀ {qs : List (native_String × SmtType)}
    {ws : List SmtValue}, List.Forall₂ (Typed M) qs ws → ∀ e ∈ bindValues qs ws,
      __smtx_typeof_value e.2.2 = e.2.1 ∧ __smtx_value_canonical M.usortDom e.2.2 = true
  | [], [], .nil, e, h => by simp [bindValues] at h
  | _ :: _, _ :: _, .cons hw hws, e, h => by
    simp only [bindValues, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hw
    · exact typed_bindValues hws e h

theorem mem_bindValues : ∀ {qs : List (native_String × SmtType)} {ws : List SmtValue}
    {e : native_String × SmtType × SmtValue}, e ∈ bindValues qs ws → (e.1, e.2.1) ∈ qs
  | [], _, _, h => by simp [bindValues] at h
  | _ :: _, [], _, h => by simp [bindValues] at h
  | _ :: _, _ :: _, e, h => by
    simp only [bindValues, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (mem_bindValues h)

theorem wf_setConsts {M : SmtModel} {σ : List (native_String × SmtType × SmtValue)}
    (hw : model_wf M)
    (hσ : ∀ e ∈ σ, __smtx_typeof_value e.2.2 = e.2.1 ∧
      __smtx_value_canonical M.usortDom e.2.2 = true) :
    model_wf (setConsts M σ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨?_, ?_, h3, h4⟩
  · intro isVar s T hT
    simp only [setConsts]
    split
    · exact h1 _ _ _ hT
    · split
      · rename_i e he
        unfold bindingOf at he
        have hp := List.find?_some he
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        rw [← hp.2]; exact (hσ e (List.mem_of_find?_eq_some he)).1
      · exact h1 _ _ _ hT
  · intro isVar s T hT
    simp only [setConsts]
    split
    · exact h2 _ _ _ hT
    · split
      · rename_i e he
        unfold bindingOf at he
        exact (hσ e (List.mem_of_find?_eq_some he)).2
      · exact h2 _ _ _ hT

/-- The constants of distinct names `qs`, bound to `ws` after bindings of other names, have the
values `ws`. -/
theorem eval_consts (M : SmtModel) : ∀ (qs : List (native_String × SmtType)) (ws : List SmtValue)
    (pre : List (native_String × SmtType × SmtValue)),
    (qs.map Prod.fst).Nodup → ws.length = qs.length →
    (∀ e ∈ pre, e.1 ∉ qs.map Prod.fst) →
    (qs.map fun q => SmtTerm.UConst q.1 q.2).map
      (__smtx_model_eval (setConsts M (pre ++ bindValues qs ws))) = ws
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | q :: qs, w :: ws, pre, hnd, hlen, hpre => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.cons.injEq]
    constructor
    · have hnone : pre.find? (fun e => e.1 == q.1 && e.2.1 == q.2) = none := by
        apply List.find?_eq_none.mpr
        intro e he h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact hpre e he (by rw [h.1]; simp)
      have hb : bindingOf (pre ++ bindValues (q :: qs) (w :: ws)) q.1 q.2 = some (q.1, q.2, w) := by
        unfold bindingOf; rw [List.find?_append, hnone]; simp [bindValues]
      show native_model_lookup _ q.1 q.2 = w
      rw [lookup_setConsts, hb]
    · have := eval_consts M qs ws (pre ++ [(q.1, q.2, w)]) hnd.2 (by simpa using hlen) (by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact fun h => hpre e he (by simp [h])
        · simp only [List.mem_singleton] at he; subst he; exact hnd.1)
      rw [List.append_assoc, List.singleton_append] at this
      exact this

/-- The constant of a variable bound by a call is bound to its value. -/
theorem bindingOf_var : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs → ∀ x T, ps.lookup x = some T → ∀ w,
      lookup_var bs x = .Ok w →
      bindingOf (bindValues (ptys D ps) (vs.map (trV D))) (nm x) (trT D T) = some (nm x, trT D T,
          trV D w)
  | [], _, _, _, x, T, hx, _, _ => by simp at hx
  | _ :: _, [], _, h, _, _, _, _, _ => by simp [bind_all] at h
  | (y, U) :: ps, v :: vs, bs, h, x, T, hx, w, hw => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup_cons_self, Option.some.injEq] at hx
      subst hx
      rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)] at hw
      cases hw
      simp [bindingOf, bindValues, ptys]
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)] at hw
      have ih := bindingOf_var (D := D) ps vs bs' hbs' x T hx' w hw
      have hne : nm y ≠ nm x := fun h => hxy (nm_inj h).symm
      simp only [bindingOf, bindValues, ptys] at ih ⊢
      simp only [List.zipWith_map] at ih
      simp [hne, ih]

/-- `e` is the defining equation of the function `s` of `P`: its parameters are the constants of
those of `s`, and its term equates the constant of `s` applied to them with the translation of
the body of `s`. -/
def EqFor (G : Graph) (P : Program) (D : List Data) (S : List Sig) (s : Sig) (e : Equation) :
    Prop :=
  ∃ body, HasBody G P s body ∧ HasTy D S s.params body s.ret ∧ e.params = ptys D s.params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm s.name) (s.toDef D).ty) ((ptys D s.params).map fun q => .UConst q.1 q.2))
      (tr D S s.params body)

/-- The arguments `ws` of a defining equation are accepted when the calls of its function to them
give a value with some fuel. -/
def okCall (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : Equation)
    (ws : List SmtValue) : Prop :=
  ∀ s ∈ S, EqFor G P D S s e → ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    ws = vs.map (trV D) → ∃ n v, fcall G O P n s.name [] [] vs = .Ok v

/-- The arguments `ws` of a defining equation are accepted when they are values of Inox to which
the call of its function gives a value with some fuel. Unlike `okCall`, it refuses the arguments
that are not values of Inox: the reals that are not fractions. -/
def okCallV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : Equation)
    (ws : List SmtValue) : Prop :=
  ∀ s ∈ S, EqFor G P D S s e → ∃ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧
    ws = vs.map (trV D) ∧ ∃ n v, fcall G O P n s.name [] [] vs = .Ok v

/-- No real is among the parameters of the functions and the fields of the datatypes: then every
value of a model at their sorts is a value of Inox. -/
structure Discrete (D : List Data) (S : List Sig) : Prop where
  data : RealFree D
  params : ∀ s ∈ S, ∀ p ∈ s.params, NoReal p.2

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A model where the calls agree, with the constants of the parameters of a function set to
values of their types: it is well-formed, the calls agree in it, and the variables of the function
have the values. -/
theorem bound_model' (hS : SigOk D S) {s : Sig} (hfr : ∀ p ∈ s.params, ∀ s' ∈ S, p.1 ≠ s'.name)
    {M : SmtModel} (hw : model_wf M)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) :
    model_wf (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) ∧
      (∀ m, CallsOk G O P D S m M →
        CallsOk G O P D S m (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))) ∧
      ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
        VarsOk D s.params (Env.Env (bind_types [] [] []) bs)
          (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) := by
  have hσ : ∀ s' ∈ S, bindingOf (bindValues (ptys D s.params) (vs.map (trV D))) (nm s'.name)
      (s'.toDef D).ty = none := by
    intro s' hs'
    unfold bindingOf
    apply List.find?_eq_none.mpr
    intro e he h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hm := mem_bindValues he
    simp only [ptys, List.mem_map] at hm
    obtain ⟨p, hp, hpe⟩ := hm
    have h1 : nm p.1 = e.1 := congrArg Prod.fst hpe
    exact hfr p hp s' hs' (nm_inj (h1.trans h.1))
  refine ⟨wf_setConsts hw (typed_bindValues (typed_map hS.data _ hvs)), ?_, ?_⟩
  · intro m hcalls
    refine ⟨fun s' hs' tenv us u hus hu => ?_, fun s' hs' happ f us u hus hu => ?_,
      fun s' hs' hfl f us hus => ?_⟩
    · have := hcalls.1 s' hs' tenv us u hus hu
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
    · have := hcalls.2.1 s' hs' happ f us u hus hu
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
    · have := hcalls.2.2 s' hs' hfl f us hus
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
  · intro bs hbs x T hx w hw
    show native_model_lookup _ (nm x) (trT D T) = trV D w
    rw [lookup_setConsts, bindingOf_var s.params vs bs hbs x T hx w hw]


theorem bound_model (hS : SigOk D S) {s : Sig} (hs : s ∈ S) {M : SmtModel} (hw : model_wf M)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) :
    model_wf (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) ∧
      (∀ m, CallsOk G O P D S m M →
        CallsOk G O P D S m (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))) ∧
      ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
        VarsOk D s.params (Env.Env (bind_types [] [] []) bs)
          (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) :=
  bound_model' hS (hS.fresh s hs) hw hvs

/-- The type of the function of the model of a signature is that of its types. -/
theorem toDef_ty_eq {s s' : Sig} (hp : s.params.map Prod.snd = s'.params.map Prod.snd)
    (hr : s.ret = s'.ret) : (s.toDef D).ty = (s'.toDef D).ty := by
  simp only [Sig.toDef, hr]
  generalize s.params = ps at hp
  generalize s'.params = qs at hp
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => rfl
    | cons _ _ => simp at hp
  | cons p ps ih => cases qs with
    | nil => simp at hp
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at hp
      simp only [ptys, List.map_cons, arrow, hp.1]
      exact congrArg _ (ih qs hp.2)

/-- The value of a call is that of the term of the body of the function, in a well-formed model
where the calls with less fuel agree and where the constants of the parameters are set to the
arguments. -/
theorem call_eval (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} (hs : s ∈ S) {body : Expr} (hbody : HasBody G P s body)
    (hbty : HasTy D S s.params body s.ret) {M : SmtModel} (hw : model_wf M) {n : Int}
    (hcalls0 : CallsOk G O P D S (n - 1) M) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : fcall G O P n s.name [] [] vs = .Ok v) :
    HasV D v s.ret ∧
      __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
        (tr D S s.params body) = trV D v := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hcalls := hcallsT (n - 1) hcalls0
  generalize setConsts M (bindValues (ptys D s.params) (vs.map (trV D))) = M' at hwf' hcalls hVgen
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn] at hc; cases hc
  rw [fcall_body hbody hn] at hc
  ok_split hc
  rename_i bs hbs
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    rw [lookup_var_det hw hu]; exact huT
  have hV := hVgen bs hbs
  obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP (n - 1)) hbty _ _ hE hc
  exact ⟨hvT, hvM _ hwf' hcalls hV⟩

/-- The calls to values that are the same SMT values give the same SMT value: the value of a
call is that of a term in a model that depends on the SMT values of the arguments only. -/
theorem call_congr (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) : ∀ (k : Nat) (n : Int), n.toNat = k → CallCongr G O P D S n
  | 0, n, hn => fun s hs vs vs' v v' hvs hvs' hm hc hc' => by
    rcases sres_cases hP hs hc with ⟨-, hc⟩ | ⟨ha, f, xs, rfl, hca⟩
    · rw [fcall_zero (by omega)] at hc
      cases hc
    · rcases sres_cases hP hs hc' with ⟨hf, -⟩ | ⟨-, f', xs', rfl, hca'⟩
      · rw [ha.1] at hf; cases hf
      · obtain ⟨m, w, hw, he⟩ := ha.2.2.2.2.1 n f xs v f' xs' hvs hvs' hm hca
        rw [Inox.FMono.fapply_ok_unique hca' hw]
        exact he
  | k + 1, n, hn => by
    have ih := call_congr hO hty hS hP cd hM0 hN hu k (n - 1) (by omega)
    intro s hs vs vs' v v' hvs hvs' hm hc hc'
    rcases sres_cases hP hs hc with ⟨hf, hc⟩ | ⟨ha, f, xs, rfl, hca⟩
    rotate_left
    · rcases sres_cases hP hs hc' with ⟨hf, -⟩ | ⟨-, f', xs', rfl, hca'⟩
      · rw [ha.1] at hf; cases hf
      · obtain ⟨m, w, hw, he⟩ := ha.2.2.2.2.1 n f xs v f' xs' hvs hvs' hm hca
        rw [Inox.FMono.fapply_ok_unique hca' hw]
        exact he
    rcases sres_cases hP hs hc' with ⟨-, hc'⟩ | ⟨ha, -⟩
    rotate_left
    · rw [ha.1] at hf; cases hf
    have hw : model_wf (Model.star (defs D S) (interpAt G O P D S (n - 1)) M0 cd N) :=
      wf_star (defs D S) _ M0 cd hM0 hN hu
    have hcalls : CallsOk G O P D S (n - 1)
        (Model.star (defs D S) (interpAt G O P D S (n - 1)) M0 cd N) :=
      callsOk_of hO hty hS hP _ M0 N cd (n - 1) (fun s hs vs v hvs hc => interpAt_eq hS hP ih hs hvs hc)
        fun s hs hfl f vs hvs => failInterp_fail hS hs hfl (hP.fails s hs hfl) hvs _
    rcases hP.1 s hs with ⟨-, ⟨body, hlook, hbty⟩ | ⟨g, hg, hgT⟩ | hfl⟩ | ha
    rotate_left 2
    · exact absurd hc (hfl.no_call _ _ _ _)
    · rw [ha.1] at hf; cases hf
    · have h1 := (call_eval hO hty hS hP hs (body := body) hlook hbty hw hcalls hvs hc).2
      have h2 := (call_eval hO hty hS hP hs (body := body) hlook hbty hw hcalls hvs' hc').2
      rw [hm] at h1
      exact h1.symm.trans h2
    · rw [fcall_graph hg (by omega)] at hc hc'
      exact (hgT vs v hvs hc).2 vs' v' hvs' hm hc'

/-- The calls agree with the functions of the intended model. -/
theorem callsOk_star (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) (n : Int) :
    CallsOk G O P D S n (Model.star (defs D S) (interpOf G O P D S) M0 cd N) :=
  callsOk_of hO hty hS hP _ M0 N cd n (fun _ hs _ _ hvs hc =>
    interpOf_eq hS hP (fun m => call_congr hO hty hS hP cd hM0 hN hu _ m rfl) hs hvs hc)
    fun s hs hfl f vs hvs => failInterp_fail hS hs hfl (hP.fails s hs hfl) hvs _

/-- A well-formed model where the calls agree satisfies the defining equations of the program on
the values of Inox where the calls give values. -/
theorem goodOn_callsV (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e) {M : SmtModel}
    (hw : model_wf M) (hcalls0 : ∀ m, CallsOk G O P D S m M) :
    GoodOn (okCallV G O P D S) eqs M := by
  intro e he ws hws
  obtain ⟨s, hs, hfor⟩ := hE e he
  obtain ⟨body, hbody, hbty, hpe, hterm⟩ := hfor
  rw [hterm, eval_eq_term]
  refine ⟨eval_eq_bool _ _, fun hok => ?_⟩
  rw [hpe] at hws ⊢
  obtain ⟨vs, hvs, rfl, n, v, hc⟩ := hok s hs ⟨body, hbody, hbty, hpe, hterm⟩
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hnd : ((ptys D s.params).map Prod.fst).Nodup := by
    have : (ptys D s.params).map Prod.fst = (s.params.map Prod.fst).map nm := by
      simp [ptys, List.map_map, Function.comp_def]
    rw [this]
    exact (hS.pnodup s hs).map (fun _ _ h => nm_inj h)
  have hlen : (vs.map (trV D)).length = (ptys D s.params).length := by
    simpa [ptys] using hvs.length_eq
  have hl := eval_consts M (ptys D s.params) (vs.map (trV D)) [] hnd hlen (by simp)
  rw [List.nil_append] at hl
  rw [eval_spine _ _ _ rfl, hl, (hcallsT n (hcalls0 n)).1 s hs [] vs v hvs hc]
  obtain ⟨hvT, hvM⟩ := call_eval hO hty hS hP hs hbody hbty hw (hcalls0 (n - 1)) hvs hc
  rw [hvM]
  exact eval_eq_self hS.data hvT

/-- A well-formed model where the calls agree satisfies the defining equations of the program on
the arguments where the calls give values, when no real is among the parameters. -/
theorem goodOn_calls (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hdis : Discrete D S)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e) {M : SmtModel}
    (hw : model_wf M) (hcalls0 : ∀ m, CallsOk G O P D S m M) : GoodOn (okCall G O P D S) eqs M := by
  intro e he ws hws
  have hg := goodOn_callsV hO hty hS hP hE hw hcalls0 e he ws hws
  refine ⟨hg.1, fun hok => hg.2 fun s hs hfor => ?_⟩
  have hfor' := hfor
  obtain ⟨_, _, _, hpe, _⟩ := hfor'
  rw [hpe] at hws
  obtain ⟨vs, hvs, rfl⟩ := typed_inv hS.data hdis.data (hS.params s hs) (hdis.params s hs) hws
  exact ⟨vs, hvs, rfl, hok s hs hfor vs hvs rfl⟩

/-- The intended model satisfies the defining equations of the program on the arguments where
the calls give values. -/
theorem goodOn_star (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hdis : Discrete D S) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) :
    GoodOn (okCall G O P D S) eqs (Model.star (defs D S) (interpOf G O P D S) M0 cd N) :=
  goodOn_calls hO hty hS hP hdis hE (wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu)
    fun m => callsOk_star hO hty hS hP cd hM0 hN hu m

/-- When the calls of the functions of `S` to values of their types give values, every guard is
fine: `GuardOk` holds for every clause. -/
theorem guardOk_total
    (htot : ∀ s ∈ S, ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      ∃ n v, fcall G O P n s.name [] [] vs = .Ok v)
    (eqs : List Equation) (assums : List Term) (c : Term) :
    GuardOk (okCall G O P D S) eqs assums c :=
  fun _ _ _ _ _ _ _ _ _ _ _ s hs _ vs hvs _ => htot s hs vs hvs

/-- What an accepted certificate says of the intended model: if the checker accepts a certificate
whose defining equations are those of the functions of `S` in `P`, then the intended model, whose
functions are the calls of `P`, does not satisfy the base clauses of the query, given that the
facts hold in the models where the equations hold on the arguments where the calls give values
(except the unfoldings whose guards imply that the calls give values). The hypothesis on the
facts stays: only the guarded unfoldings are discharged. -/
theorem no_star_model (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hdis : Discrete D S)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G P D S s e)
    (hfacts : FactsHoldBy (GoodOn (okCall G O P D S) r.equations)
      (GuardedUnfold (okCall G O P D S) r.equations) (extend r.base r.fresh) r.facts)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) :
    ¬ Satisfies (Model.star (defs D S) (interpOf G O P D S) M0 cd N) r.base := by
  have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu
  exact no_good_model_of_unfold_on sound hty (okCall G O P D S) hAccept hr hcheck htrust hkeeps hfacts _
    (goodOn_star hO hty hS hP hdis hE cd hM0 hN hu)

end Equations

end Inox.Bridge
