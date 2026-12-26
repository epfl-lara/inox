/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Total
public import Inox.Reached.ReflCheck
import all Inox.Semantics
import all Inox.Reached.Total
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
# The functions of several parameters whose calls give values

`totalFns` accepts functions of one parameter. The equality of the encoder of bags calls functions
of several parameters (`get`, `sameOn`), each recursive on its first parameter, whose other
parameters the recursive calls pass on as they are. `totalStrata` accepts such functions, in an
order where a function calls the ones before it at any arguments it accepts, and itself at the
fields of its first parameter: their calls give values at every value of the types of their
parameters (`strata_call`), by induction on the order, and then on the size of the first
argument.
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

section Strata

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem andA_true (hO : O.Sound) {Gs : Graph → Prop} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ n, ∀ G, Gs G → feval G O P n env e = .Ok (.BoolV true)) →
      ∃ n, ∀ G, Gs G → feval_andA (asmC G O P) G O P n env es = .Ok (.BoolV true)
  | [], _ => ⟨0, fun _ _ => by rw [feval_andA]⟩
  | e :: es, h => by
    obtain ⟨n0, he⟩ := h e (List.Mem.head _)
    obtain ⟨n1, hr⟩ := andA_true hO (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max n0 n1, fun G hG => ?_⟩
    rw [feval_andA]
    simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) (he G hG), dite_true]
    exact andA_eval.andA_mono hO (le_max_right n0 n1) (hr G hG)

end Strata

end Inox.Bridge
