/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Reads
public import Inox.Certify.QuotCheck

@[expose] public section

/-!
# The checks of an input with quotients, reading the certificate once

What the arm of an input with quotients (`quotLinkedWhy`) asks of each reading of the script reads the
datatypes, the signatures and the variables of the certificate once (`Inox/ReadOnce.lean`).
-/

namespace Inox.Certify

open Inox.Bridge Inox.Joined

/-- `flatInsts`, given the datatypes `D` of the certificate. -/
def flatInstsD (D : List Data) (R : InputRead) (L : Link) : Nat → List Semantics.Id → List Semantics.Id
  | 0, _ => []
  | n + 1, es =>
    let tab := quotTab R L
    let S := L.sig R
    let es' := es.filter fun s =>
      tab.all (fun (c, _, s', ks) => s' != s || (Semantics.sort_equality R.program c).isNone &&
        ks.all (Inox.Lowered.repKind es.contains) && (Inox.Quotient.ctorSort R.program c).all (noInvB R.program) &&
        ctorSimple R.program c) &&
      (D.all fun d => d.name != quotData D L s || d.ctors.all fun k =>
        tab.any fun (c, θ, s', _) => s' == s && Inox.Lowered.tysEqB θ (L.instTargs R s) && L.ctorAt R c θ == some k.1) && S.clSorts s
    if es'.length == es.length then es else flatInstsD D R L n es'

/-- `flatInsts`, which reads the datatypes of the certificate once. -/
def flatInstsOnce (R : InputRead) (r : TermSteps) (L : Link) (n : Nat) (es : List Semantics.Id) :
    List Semantics.Id := flatInstsD (dataOf r) R L n es

@[csimp] theorem flatInsts_eq_once : @flatInsts = @flatInstsOnce := by
  funext R r L n es
  induction n generalizing es with
  | zero => rfl
  | succ n ih =>
    simp only [flatInsts, ih]
    rfl

/-- `Link.rinvOf`, which reads the lists of `StepsOnce` from `O` and has the functions `es` of the
equations, and reads the bodies of the others once for all functions of `ri`. -/
def rinvOfO (O : StepsOnce) (R : InputRead) (es : List Semantics.FunDef) : Nat → Link → List Semantics.Id
  | 0, L => L.ri
  | n + 1, L =>
    let S := L.sig R
    let ds := Thunk.mk fun _ => es ++ freeDefs O.free (freeBodiesO O R L)
    let ri := L.ri.filter fun h => match S.invFuns (L.fn h) (L.θs.lookup h) with
      | some (g, ks, k) => funCheck S.invB R ds.get (L.fn h) (L.θs.lookup h) g ks k &&
          !L.quots.any (·.ans.contains g)
      | none => false
    if ri.length == L.ri.length then ri else rinvOfO O R es n { L with ri }

/-- `Link.rinvOf`, which reads the lists of `StepsOnce` once. -/
def rinvOfOnce (R : InputRead) (r : TermSteps) (n : Nat) (L : Link) : List Semantics.Id :=
  rinvOfO (stepsOnce r) R (r.equations.map funOf) n L

@[csimp] theorem rinvOf_eq_once : @Link.rinvOf = @rinvOfOnce := by
  funext R r n L
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [Link.rinvOf, ih]
    rfl

/-- Whether the steps `r` of an input `R` with the quotients `Q`, linked by `L`, show that it has no
solution, where the classes and the clauses are those that the link finds (`quotCheck`), and `K` accepts its lambdas. -/
def quotArm [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (Q : Inox.Lowered.Quots)
    (es : List Semantics.Id) (K : Option LamCheck) : Bool :=
  let qs := quotClasses R r L Q es
  let ns := nestClasses R r L Q es
  let Bs := quotBuilts R r L Q es
  let Rs := repFns R r L Q es K.isSome
  quotCheck R r L Q es (linkX R r L qs ns Bs Rs (bagSigs R r L Q es) (partVars R L es)) (linkVs R r L qs ns Bs Rs) K

/-- The checks of `quotCheck` of the link `L` alone, which don't read the rules: those that the steps `r` fail
before they are arranged, they fail after too. -/
def quotLinked [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (Q : Inox.Lowered.Quots)
    (es : List Semantics.Id) : Bool :=
  sourceCheck r && predsCheck (linkQuants R r L) r && quotLinkCheck R r L Q es &&
    firstOrderCheck R r L (fun k => quotXq R.program es.contains L.srt k || fnXq R L k) (quotPairs R r L es) &&
    invPartsCheck R r L Q es && R.funTysOk && quotTypesCheck R L es && typFnsQuotCheck R r L es

set_option Elab.async false in
read_once Link.withQuots nestClasses quotLinked quotArm

end Inox.Certify
