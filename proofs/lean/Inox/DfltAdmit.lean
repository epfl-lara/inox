/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.DfltRel
public import Inox.FnVars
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
# Default functions encode functions that the input admits

`dflt_admitted`: the function of the encoded program whose body is a default expression of an encoded type
is the encoding of a function that the input admits, where the oracle admits the closures that check in the
input. This is what the encoded program takes to admit it (`EncodesFn`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Joined

/-- A closure that checks at a type of functions is admitted there, by an oracle that admits the closures
that check. -/
theorem admitted_of_value_checks {O : Oracle} {P : Program} (hCh : ∀ T v, admissible O P (O.lambdas P) T v = true →
      O.admits P (erase T) v = true) {gt : List Inst}
    (hgt : instances_ok P gt gt = true) {T : Ty} (hT : erase T = T) {ps : List Param} {b : Expr} {e : Env}
    (h : value_checks O P gt (O.lambdas P) T (.ClosureV ps b e) = true) :
    admitted O P T (.ClosureV ps b e) = true := by
  have ha : admissible O P (O.lambdas P) T (.ClosureV ps b e) = true := by
    simp only [admissible, decide_eq_true_eq]
    exact ⟨.ClosureV ps b e, gt, by simp only [Inox.Equivalent.eqv_refl, hgt, hT, h, Bool.and_self]⟩
  unfold admitted
  simp only [ha, hCh _ _ ha, Bool.or_true, Bool.and_self]

/-- **The default functions of the encoded program are encodings of functions that the input admits**
(`rel_dflt`), where Inox gives the functions that the input admits their type. -/
theorem dflt_admitted {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {K : EncCfg}
    {cs cs' : List Constructor} {ss ss' : List ADTSort} {D : List (Id × Id)} {gt gt' : List Inst}
    (hD : DfltBack N cs cs' ss ss' gt gt' D)
    {L : List Id} {fs fs' : List FunDef} {is is' : List Interpretation} {eqs eqs' : FunctionEquality}
    {ft ft' : FunctionTypes} (hCh : ∀ T v,
      admissible O (Pin fs cs ss is eqs ft) (O.lambdas (Pin fs cs ss is eqs ft)) T v = true →
      O.admits (Pin fs cs ss is eqs ft) (erase T) v = true)
    (hgt : instances_ok (Pin fs cs ss is eqs ft) gt gt = true) {n : Nat} {Ts : List Ty} {U A' : Ty}
    {b' : Expr} {ctx' : List Param} {seen : List Ty} (hT : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (hdU : declared_type ss U = true)
    (h' : dfltE cs' ss' D L n (encTys N seen) (encTy N U) = some b')
    (ht : type_of (.Program fs' cs' ss' is' eqs' ft') gt' [] ctx' b' = some A')
    {vs' : List Binding} (hv : ∀ a, L.contains a = true → occurs_free (dfltN a) b' = true →
      ∃ m, lookup_var vs' (dfltN a) = .Ok (.GenericV a m))
    (htp : ∀ a n, Rel O P N R E T0 S (K.tparam a) (.GenericV a n) (.GenericV a n))
    (hpure : ∀ ps b vars, value_checks O (Pin fs cs ss is eqs ft) gt (O.lambdas (Pin fs cs ss is eqs ft))
        (.FunctionType Ts U) (.ClosureV ps b (.Env [] vars)) = true →
      PureEnc O N S T0 K cs ss (Pin fs cs ss is eqs ft) gt (O.lambdas (Pin fs cs ss is eqs ft)) U ps b [] vars)
    (hty : ∀ f, admitted O (Pin fs cs ss is eqs ft) (.FunctionType Ts U) f = true →
      O.has_type (Pin fs cs ss is eqs ft) (.Env [] []) f (.FunctionType Ts U) = true) :
    ∃ f, admitted O (Pin fs cs ss is eqs ft) (.FunctionType Ts U) f = true ∧
      FnFits O (Pin fs cs ss is eqs ft) S (.FunctionType Ts U) f ∧
      RelE O P N R E T0 S (kindOf K (.FunctionType Ts U)) f
        (.ClosureV ((encTys N Ts).map (.Param "$x")) b' (.Env [] vs')) := by
  have hE := hT
  simp only [erase, Ty.FunctionType.injEq] at hE
  obtain ⟨f, hf, hr⟩ := rel_dflt hD hE.1 hE.2 hdU h' ht hv htp hpure
  have ha : admitted O (Pin fs cs ss is eqs ft) (.FunctionType Ts U) f = true := by
    cases f with
    | ClosureV ps b e => exact admitted_of_value_checks hCh hgt hT hf
    | _ => simp [value_checks] at hf
  exact ⟨f, ha, .of_typed hT (hty f ha), hr.toE⟩

end Inox.Encoded
