/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SideTyping
public import Inox.Joined.InBs
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The types of the lambdas of the constraints

A lambda of the constraints of the input has a value in each solution, whose variables have the values of the
solution. What the constraints say of these, such as that the lambda divides by a positive integer, can be why its body always
has a value, so that the semantics types the lambda (`inLamTy`). A variable of the query that names the lambda
(`Link.lc`) is the code of this value then (`inLamAt`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Logos

variable [ByResults]

/-- The type of the values of the lambda `l` of the input for the semantics, by what the constraints say, where functions are
total. -/
def inLamTy (R : InputRead) (l : Expr) : Option Ty :=
  if R.total && !(sideTys R l).isEmpty then
    let K := sideKnownL R noCond l
    K.lams K.trues (sideTys R l) l
  else none

/-- The value of a lambda of `inLamTy` is of the type. -/
theorem inLamTy_ok {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hRsp : O.Respects) (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {l : Expr} {T : Ty} (hl : inLamTy R l = some T) :
    ∃ v m, feval noGraph O R.program m (.Env [] bs) l = .Ok v ∧ O.has_type R.program (.Env [] []) v T = true := by
  unfold inLamTy at hl
  split at hl
  rotate_left
  · cases hl
  next hc =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  have hK := sideKnownL_ok hO hRsp hTW hR h hbs noCond_holds l
  obtain ⟨v, m, hv, ht⟩ := hK.lams _ _ l T bs [] hl (fun he => by rw [he] at hc; simp at hc)
    (sideTys_ok hO hTW hc.1 h hbs l) (.inl rfl) hK.trues
  exact ⟨v, m, Inox.Complete.feval_of_eval hO hRsp hTW hv, ht⟩

/-- The variable `c` of the query is the code for the dispatcher `h` of the value of a lambda of the input, of the type `T` of this
dispatcher, by what the constraints say. -/
def inLamAt (R : InputRead) (r : TermSteps) (L : Link) (c h : Id) (T : Ty) : Bool :=
  match L.lc.lookup c with
  | some (ps, b, h') => h' == h && (L.appTy R h).any (fun U => ebeq (erase U) T) &&
      (inLamTy R (.Lambda ps b)).any (ebeq T) && sideLow R r L h (.code h) (.Lambda ps b) c
  | none => false

/-- `inLamAt` at the link without and with the refinements of the results of calls. -/
def inLamOk (R : InputRead) (r : TermSteps) (L : Link) (c h : Id) (T : Ty) : Bool :=
  inLamAt R r { L with ur := [] } c h T && inLamAt R r (L.withRefs R r) c h T

theorem inLamAt_inBs (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    inLamAt R r (L.withInBs bs) = inLamAt R r L := by
  have h (h : Id) (l : Expr) (c : Id) : sideLow R r (L.withInBs bs) h (.code h) l c = sideLow R r L h (.code h) l c := by
    simpa only [sideLowE] using congrFun (congrFun (sideLowE_inBs (R := R) (r := r) (L := L) (bs := bs) h (.code h)) l) (.Variable c)
  funext c g T
  unfold inLamAt
  simp only [h]
  rfl

end Inox.Joined
