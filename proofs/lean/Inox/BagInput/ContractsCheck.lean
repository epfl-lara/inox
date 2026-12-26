/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.Check
public import Inox.TypeCheck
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
# The checks of the contracts of the encoded input

The encoded input keeps the contracts of its functions that encode those of the input (`keepContract`):
of functions without type parameters, whose parameters encode those of the function of the input,
with results of the same pure types, or, where evaluation keeps closures admissible in the encoded program,
of the bases of a check `rb` (in `unintInterpsCheck`: types with bags or functions).
`Inox.BagInput.contractsHold_of_keep` proves that they hold where those of the input do.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- Whether the function `f` of the program `Q` has no type parameters, the parameters `ps` and the
body `b`. -/
def funBodyIs (Q : Program) (f : Id) (ps : List Id) (b : Expr) : Bool :=
  match Q with
  | .Program fs _ _ _ _ _ =>
    match lookup_fun fs f with
    | .Ok (.FunDef g tps ps' _ _ b') => g == f && tps.isEmpty && ps' == ps && exprEq b' b
    | _ => false

/-- Whether a type is a refinement. -/
def isRefTy : Ty → Bool
  | .RefinementType _ _ _ => true
  | _ => false

/-- Whether the type `U` of the input and the type `U'` of the encoded program have refinements that
encode, at the context `Γ` and with their value of the kind `k`, around bases of `bc`. -/
def refsEncCheck (C : Coverage) (bc : Ty → Ty → Kind → Bool) (Γ : List (Id × Kind)) (k : Kind) :
    Ty → Ty → Bool
  | .RefinementType y T q, .RefinementType y' T' q' => (y == y' && refsEncCheck C bc Γ k T T' &&
      encodesCheck C.names C.sig [] (Inox.Input.kindOf C.kinds C.sig { types := [] }) true ((y, k) :: Γ)
        q q' .bool false) || bc (.RefinementType y T q) (.RefinementType y' T' q') k
  | T, T' => bc T T' k

/-- The bases of the types of parameters: types of compared arguments without refinements, of the
elements of the coverage, and their encodings. -/
def argBaseCheck (C : Coverage) (T T' : Ty) (k : Kind) : Bool :=
  argTyCheck C.names C.sig C.elems T k && tyEq (erase T) T && tyEq T' (encTy C.names T)

/-- The bases of the types of results: pure types other than refinements, the same in both programs. -/
def pureBaseCheck (C : Coverage) (T T' : Ty) (k : Kind) : Bool :=
  pureCheck C.sig [] T && kindEq k (pureKind C.sig.paramKind T) && tyEq T' T && !isRefTy T

/-- The bases of the types of results of `argBaseCheck` of which the coverage says that the values are typed. -/
def bagBaseCheck (C : Coverage) (T T' : Ty) (k : Kind) : Bool :=
  argBaseCheck C T T' k && partsCheck C.elems C.own C.pairs T

/-- Whether the encoded function of the contract `c'` of `Re`, of the contract `c` of the input at the
kinds `ks` of its parameters, keeps closures admissible: its parameters have the encodings of those of
`c` once without refinements, these are of types of compared arguments, the types of those that the body of `c'` reads are declared, and this body is pure and
of the type of its result without refinements. -/
def keepsCheck (C : Coverage) (Re : InputRead) (c c' : Contract) (ks : List Kind) : Bool :=
  let ts := erase_all (param_types c'.ps)
  let t0 := Ty.TupleType (erase_all (param_types c.ps))
  tyEq (.TupleType (erase_all (param_types (encParams C.names c.ps)))) (.TupleType ts) &&
  tyEq (encTy C.names t0) (.TupleType ts) && argTyCheck C.names C.sig C.elems t0 (.tuple ks) &&
  pure_expr (program_sorts Re.program) c'.body &&
  reads_declared (program_sorts Re.program) (encParams C.names c.ps) c'.body &&
  (match type_of Re.program [] [] (zip_params (param_ids c.ps) ts) c'.body with
    | some u => tyEq u (erase c'.U)
    | none => false)

/-- `refsEncCheck` of the parameters `ps` of the input and `ps'` of the encoded program at the kinds
`ks`, with bases of `argBaseCheck`, each in the context of the ones before it. -/
def paramsEncCheck (C : Coverage) : List (Id × Kind) → List Param → List Param → List Kind → Bool
  | _, [], [], [] => true
  | Γ, .Param x t :: ps, .Param x' t' :: ps', k :: ks => x == x' &&
      refsEncCheck C (argBaseCheck C) Γ k t t' && paramsEncCheck C ((x, k) :: Γ) ps ps' ks
  | _, _, _, _ => false

/-- Whether the encoded input `Re` keeps its contract `c'`: the functions of the coverage are total and
have no assumptions, and are total in `R0` where they are in `Re`; `c'` is of a function without type
parameters of the coverage, of a contract of the input `R0` of the same function, which `R0` assumes
at no type arguments; the parameters of `c` have no bags of the encoder's datatype, and are of types
of compared arguments, which those of `c'` encode (`paramsEncCheck`); the result of `c` is of a pure
type, the same as that of `c'`, or, where evaluation keeps closures admissible in the encoded program
(`rb`), of a base of `rb` where the encoded function keeps closures admissible (`keepsCheck`); and
the refinements of the types of `c` encode to those of `c'`. -/
def keepContract (C : Coverage) (R0 Re : InputRead) (rb : Option (Ty → Ty → Kind → Bool)) (c' : Contract) :
    Bool :=
  C.sig.totalFns && !C.sig.asms && (!Re.total || R0.total) && c'.tparams.isEmpty && R0.contractArgs [] &&
  R0.contracts.any (fun c => c.f == c'.f && c.tparams.isEmpty && param_ids c'.ps == param_ids c.ps &&
    funBodyIs R0.program c.f (param_ids c.ps) (postBody c.U c.body) &&
    funBodyIs Re.program c'.f (param_ids c.ps) (postBody c'.U c'.body) && noBagPs C.names c.ps &&
    (match C.sig.sig.funs c'.f [] with
      | some (ks, k) => C.sig.sig.total c'.f [] && !C.sig.sig.cmpArgs ks &&
          paramsEncCheck C [] c.ps c'.ps ks &&
          (refsEncCheck C (pureBaseCheck C) ((param_ids c.ps).zip ks) k c.U c'.U ||
            match rb with
            | some b => refsEncCheck C (fun T T' k => pureBaseCheck C T T' k || b T T' k)
                ((param_ids c.ps).zip ks) k c.U c'.U && keepsCheck C Re c c' ks
            | none => false)
      | none => false))

/-- The contracts of the encoded input `Re` that it keeps at the coverage of the certificate
(`keepContract`). -/
def keptContracts (certificate : Logos.Sexp) (R0 Re : InputRead) : List Contract :=
  match coverageOf certificate R0 Re with
  | some (_, C) => Re.contracts.filter (keepContract C R0 Re none)
  | none => []

/-- Whether the encoded input `Re` keeps all its contracts at the coverage of the certificate. -/
def contractsCheck (certificate : Logos.Sexp) (R0 Re : InputRead) : Bool :=
  match coverageOf certificate R0 Re with
  | some (_, C) => Re.contracts.all (keepContract C R0 Re none)
  | none => false

end Inox.BagInput
