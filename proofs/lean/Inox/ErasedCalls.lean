/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefMono
import all Inox.Semantics

@[expose] public section

/-!
# Calls at erased type arguments

A function whose body builds no lambda and no quantifier, and literal sets, bags and maps only of closed types
(`tyFree` with `closedTy`), gives the same results at type arguments that are the same without their refinements
(`Rule.plain`): its body reads its type arguments only through the calls that it makes, the constructors that it
applies, whose invariants it checks at the erasure of their type arguments, and the uninterpreted functions that
it calls, whose interpretations are looked up at the erasure of theirs. So a call of such a function evaluates
alike at its type arguments and at their erasure (`call_erase`, `eval_call_erase`).

A literal set, bag or map of a type that mentions a type parameter keeps that type, refinements included, in its
value, so it isn't taken.
-/

namespace Inox.TypeFree

open Inox.Semantics Inox.Local

variable {O : Oracle} {Q : Program}

/-- Functions whose bodies are of `tyFree` with `closedTy` give the same results at type arguments whose
resolutions are the same without their refinements. -/
theorem calls_erased (hO : O.Sound) {qa : Question → Bool} {F C : Id → Bool} (hC : InvsOf F C Q)
    (hB : BodiesFree Inox.Encoded.closedTy F C Q) {f : Id} (hf : F f = true) (n : Int)
    {ts1 ts2 : List Ty} {e1 e2 : List TypeBinding}
    (h : erase_all (O.resolve_all e1 ts1) = erase_all (O.resolve_all e2 ts2)) (vs : List Value) :
    call_with O qa Q true n f ts1 e1 vs = call_with O qa Q true n f ts2 e2 vs :=
  calls_alike (Rule.plain hO) hO hC hB n.toNat n (by omega) f hf ts1 ts2 e1 e2 h vs

/-- A call of a function whose body is of `tyFree` with `closedTy` gives the same results at the erasure of its
type arguments. -/
theorem call_erase (hO : O.Sound) {qa : Question → Bool} {F C : Id → Bool} (hC : InvsOf F C Q)
    (hB : BodiesFree Inox.Encoded.closedTy F C Q) {f : Id} (hf : F f = true) (n : Int) (ts : List Ty)
    (e : List TypeBinding) (vs : List Value) :
    call_with O qa Q true n f ts e vs = call_with O qa Q true n f (erase_all ts) e vs :=
  calls_erased hO hC hB hf n (Inox.Encoded.erase_resolve_erase_all hO e ts).symm vs

/-- An invocation of a function whose body is of `tyFree` with `closedTy` evaluates alike at the erasure of its
type arguments, whatever its arguments are. -/
theorem eval_call_erase (hO : O.Sound) {qa : Question → Bool} {F C : Id → Bool} (hC : InvsOf F C Q)
    (hB : BodiesFree Inox.Encoded.closedTy F C Q) {f : Id} (hf : F f = true) (n : Int) (env : Env)
    (ts : List Ty) (es : List Expr) :
    eval_with O qa Q true n env (.FunctionInvocation f ts es) =
      eval_with O qa Q true n env (.FunctionInvocation f (erase_all ts) es) := by
  simp only [eval_with]
  split <;> try rfl
  exact call_erase hO hC hB hf _ ts _ _

/-- The functions of `freeFuns` with `closedTy` give the same results at the erasure of their type arguments. -/
theorem freeFuns_call_erase (hO : O.Sound) {qa : Question → Bool} {g : Id} (m : Nat) (L : List Id)
    (hg : (freeFuns Inox.Encoded.closedTy Q m L).contains g = true) (n : Int) (ts : List Ty)
    (e : List TypeBinding) (vs : List Value) :
    call_with O qa Q true n g ts e vs = call_with O qa Q true n g (erase_all ts) e vs := by
  have hF := freeFuns_free (Q := Q) Inox.Encoded.closedTy m L
  cases Q
  exact call_erase hO hF.1 hF.2 hg n ts e vs

end Inox.TypeFree
