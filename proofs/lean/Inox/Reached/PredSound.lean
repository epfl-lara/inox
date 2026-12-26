/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Sound
public import Inox.Reached.PredCheck
public import Inox.QuantSubst
public import Inox.SubstVar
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
# The unfoldings of predicates hold

Where a solution makes an expression of the query hold, each of its conjuncts holds, and so does a
call of a predicate among them. Its arguments then have values, at which the call holds, so that
the term of the call is true in the models where the calls of the predicates agree with their
truth (`pev`), and so is the term of the body of the predicate with its parameters set to these
values (`pcall_eval`). Substituting the terms of the arguments for the parameters of the body,
which has no binders but quantifiers, gives the same value (`eval_substQ`), so the instance of the
equation at these arguments holds (`predEq_sound`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem ftruth_all_mem {A : Asm} {n : Int} {env : Env} :
    ∀ {es : List Expr}, ftruth_allA A G O P n env es = .Ok true →
      ∀ e ∈ es, ftruthA A G O P n env e = .Ok true
  | [], _, _, he => by cases he
  | e :: es, h, e', he' => by
    rw [ftruth_allA] at h
    split at h
    · rename_i b hb
      cases b
      · cases h
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hb
        · exact ftruth_all_mem h e' he'
    · cases h
    · cases h

end

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem smtHead_uconst_spine (s : native_String) (T : SmtType) (us : List SmtTerm) :
    smtHead (spine (.UConst s T) us) = .UConst s T := by
  rw [smtHead_spine]; rfl

theorem smtArgs_uconst_spine (s : native_String) (T : SmtType) (us : List SmtTerm) :
    smtArgs (spine (.UConst s T) us) = us := by
  rw [smtArgs_spine]; rfl

end Sound

end Inox.Bridge
