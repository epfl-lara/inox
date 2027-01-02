/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge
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


/-!
# The calls that evaluation goes through have values

`Total` of `Inox/NoSolution.lean` asks that every call of a function of the program give a value.
A solution only needs the calls that its evaluation goes through, and those give values: a call
that is stuck or that runs out of fuel makes the expression around it so. This module proves it
for the terms of the fragment, as a check on terms decides it.

`reaches K c t` decides that evaluating the expression of the term `t` goes through the call `c`,
in the models where the literals `K` have their values: `c` is `t`, or it is reached in an operand
that is evaluated. The operands of `ite`, `and`, `or` and `=>` after the first are only evaluated
when the first has the value that selects them, which `red K` has to give. It is `reachesW` with
the terms as they are: `reachesW w` sees the terms through `w`, a substitution of the arguments of
a call for the parameters of its function, so that the body of the function is compared with the
terms of the certificate, without the calls of the arguments.

`called_of_reaches` is the theorem: where an expression has a value, each call that its term
reaches is a call of a function of the program to values of its parameters' types that gives a
value with some fuel (`Called`), in the models that agree with the calls and the variables.
`called_of_call` is the same of the body of a function whose call gives a value. With them, the
guard of an unfolding, which holds only where a blocker of a path to its call does, implies that
the call gives a value: `Inox/Reached.lean` checks that the blockers are those of such paths.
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
-- the simp sets that read `reachesW` carry the lemmas of its rule for operands, which only some cases use
set_option linter.unusedSimpArgs false

variable [FunTyping] [FunCodes]

/-- Whether `f`, applied to some arguments or to none, is a constant: the function of a call,
and not a constructor, a tester or a selector. -/
def isCall : SmtTerm → Bool
  | .Apply f _ => isCall f
  | .UConst _ _ => true
  | _ => false

/-- Whether `reachesW` has a rule of its own for `t`: applications, where the call is, and `ite`, `and`, `or`
and `=>`, which only evaluate an operand after the first where the first has the value that selects it. Of
every other term, it enters each operand (`argsOf`, which has none for a binder). -/
def ownRule : SmtTerm → Bool
  | .Apply _ _ | .ite _ _ _ | .and _ _ | .or _ _ | .imp _ _ => true
  | _ => false

/-- Evaluating the expression of the term `t` goes through the call `c`, in the models where the
literals `K` have their values, with the terms seen through `w`: `c` is `w t`, if `t` is not the
function of an application (`top`), or it is reached in an operand of `t` that is evaluated. An
operand of `ite`, `and`, `or` or `=>` after the first is evaluated when the first, through `w`,
reduces under `K` to the value that selects it, and one of the two branches of an `ite` is in
any case, so that `c` is reached if it is in both. Every other operator evaluates each of its
operands (`argsOf`), so one rule enters them all, whatever the operator; a binder has none. A call
of a function without parameters is a constant, as a variable is, and is not counted. With a
substitution for `w`, `t` is the body of a function and the terms are those of a call: the calls
reached in the arguments are not counted, since evaluating the body doesn't go through them. -/
def reachesW (w : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    Bool → SmtTerm → Bool
  | top, .Apply f a =>
    (top && isCall f && decide (w (SmtTerm.Apply f a) = c)) || reachesW w K c false f ||
      reachesW w K c true a
  | _, .ite x a b =>
    reachesW w K c true x || (decide (red K (w x) = .Boolean true) && reachesW w K c true a) ||
      (decide (red K (w x) = .Boolean false) && reachesW w K c true b) ||
      (reachesW w K c true a && reachesW w K c true b)
  | _, .and x y =>
    reachesW w K c true x || (decide (red K (w x) = .Boolean true) && reachesW w K c true y)
  | _, .or x y =>
    reachesW w K c true x || (decide (red K (w x) = .Boolean false) && reachesW w K c true y)
  | _, .imp x y =>
    reachesW w K c true x || (decide (red K (w x) = .Boolean true) && reachesW w K c true y)
  | _, t => (argsOf t).attach.any fun x => reachesW w K c true x.1
termination_by _ t => sizeOf t
decreasing_by
  all_goals first
    | exact argsOf_lt x.2
    | (simp only [SmtTerm.Apply.sizeOf_spec, SmtTerm.ite.sizeOf_spec, SmtTerm.and.sizeOf_spec,
        SmtTerm.or.sizeOf_spec, SmtTerm.imp.sizeOf_spec]; omega)

/-- `reachesW`, which reduces a condition only where an operand that it selects reaches the call. -/
def reachesWF (w : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    Bool → SmtTerm → Bool
  | top, .Apply f a =>
    (top && isCall f && decide (w (SmtTerm.Apply f a) = c)) || reachesWF w K c false f ||
      reachesWF w K c true a
  | _, .ite x a b =>
    reachesWF w K c true x || match reachesWF w K c true a, reachesWF w K c true b with
      | true, true => true
      | true, false => decide (red K (w x) = .Boolean true)
      | false, true => decide (red K (w x) = .Boolean false)
      | false, false => false
  | _, .and x y =>
    reachesWF w K c true x || (reachesWF w K c true y && decide (red K (w x) = .Boolean true))
  | _, .or x y =>
    reachesWF w K c true x || (reachesWF w K c true y && decide (red K (w x) = .Boolean false))
  | _, .imp x y =>
    reachesWF w K c true x || (reachesWF w K c true y && decide (red K (w x) = .Boolean true))
  | _, t => (argsOf t).attach.any fun x => reachesWF w K c true x.1
termination_by _ t => sizeOf t
decreasing_by
  all_goals first
    | exact argsOf_lt x.2
    | (simp only [SmtTerm.Apply.sizeOf_spec, SmtTerm.ite.sizeOf_spec, SmtTerm.and.sizeOf_spec,
        SmtTerm.or.sizeOf_spec, SmtTerm.imp.sizeOf_spec]; omega)

omit [FunTyping] [FunCodes] in
theorem any_attach_val {α : Type} (l : List α) (p : α → Bool) :
    (l.attach.any fun x => p x.1) = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.attach_cons, List.any_map]

omit [FunTyping] [FunCodes] in
/-- Of a term without a rule of its own, `reachesW` enters each operand. -/
theorem reachesW_args {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {c : SmtTerm} {top : Bool}
    {t : SmtTerm} (h : ownRule t = false) :
    reachesW w K c top t = (argsOf t).any (reachesW w K c true) := by
  rw [reachesW, any_attach_val] <;> intros <;> subst_vars <;> simp [ownRule] at h

omit [FunTyping] [FunCodes] in
theorem reachesW_eq (w : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) (c : SmtTerm) (top : Bool)
    (t : SmtTerm) : reachesW w K c top t = reachesWF w K c top t := by
  fun_induction reachesW w K c top t
  · simp only [reachesWF, *]
  · simp only [reachesWF, *]; split <;> simp_all
  all_goals try (simp only [reachesWF, *]; rw [Bool.and_comm])
  rename_i t h1 h2 h3 h4 h5 ih
  rw [reachesWF]
  · congr 1; funext x; exact ih x
  all_goals assumption

omit [FunTyping] [FunCodes] in
@[csimp] theorem reachesW_eq_F : @reachesW = @reachesWF := by
  funext w K c top t
  exact reachesW_eq w K c top t

/-- `reachesW` with the terms as they are. -/
def reaches (K : List (SmtTerm × Bool)) (c : SmtTerm) (top : Bool) (t : SmtTerm) : Bool :=
  reachesW id K c top t

/-- A call reached in an application is the application, or is reached in its function or in one
of its arguments. -/
theorem reaches_spine {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {c : SmtTerm}
    {top : Bool} :
    ∀ (us : List SmtTerm) (f : SmtTerm), reachesW w K c top (spine f us) = true →
      (isCall f = true ∧ w (spine f us) = c) ∨
        reachesW w K c (if us = [] then top else false) f = true ∨
        ∃ u ∈ us, reachesW w K c true u = true
  | [], _, h => Or.inr (Or.inl h)
  | a :: as, f, h => by
    rcases reaches_spine as (.Apply f a) h with h | h | ⟨u, hu, h⟩
    · exact Or.inl ⟨by simpa [isCall] using h.1, h.2⟩
    · simp only [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (⟨⟨htop, hcall⟩, heq⟩ | h) | h
      · by_cases has : as = []
        · subst has; exact Or.inl ⟨hcall, heq⟩
        · simp [has] at htop
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inr (Or.inr ⟨a, .head _, h⟩)
    · exact Or.inr (Or.inr ⟨u, .tail _ hu, h⟩)

/-- A term whose substitution is a call is one: substitution keeps the head of an application that
is not a constant. -/
theorem isCall_substSmt {σ : List (native_String × SmtType × SmtTerm)} (f : SmtTerm)
    (h : isCall (substSmt σ f) = true) : isCall f = true := by
  cases f
  case Apply g b => simp only [substSmt, isCall] at h ⊢; exact isCall_substSmt g h
  case UConst => rfl
  all_goals simp [substSmt, isCall] at h
termination_by structural f

/-- A call reached in a term that is not the function of an application is reached in it. -/
theorem reachesW_top {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {c : SmtTerm}
    {top : Bool} (t : SmtTerm) (h : reachesW w K c top t = true) : reachesW w K c true t = true := by
  cases t
  case Apply f a =>
    simp only [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with (⟨⟨_, hc⟩, he⟩ | h) | h
    · exact Or.inl (Or.inl ⟨⟨trivial, hc⟩, he⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  all_goals simpa only [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] using h

omit [FunTyping] [FunCodes] in
/-- Substitution keeps the operands of a term that is not a constant, substituted. -/
theorem argsOf_substSmt (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm)
    (hu : ∀ s T, t ≠ .UConst s T) : argsOf (substSmt σ t) = (argsOf t).map (substSmt σ) := by
  cases t <;> simp [substSmt, argsOf] at hu ⊢

omit [FunTyping] [FunCodes] in
/-- Substitution keeps whether `reachesW` has a rule of its own for a term that is not a constant. -/
theorem ownRule_substSmt (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm)
    (hu : ∀ s T, t ≠ .UConst s T) : ownRule (substSmt σ t) = ownRule t := by
  cases t <;> simp [substSmt, ownRule] at hu ⊢

/-- The case of `reachesW_substSmt` of the terms whose operands `reachesW` enters. -/
theorem reachesW_substSmt_args {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {c : SmtTerm}
    {σ : List (native_String × SmtType × SmtTerm)}
    (_hσ : ∀ e ∈ σ, reachesW w K c true e.2.2 = false) {t : SmtTerm} {top : Bool}
    (ho : ownRule t = false) (hu : ∀ s T, t ≠ .UConst s T)
    (ih : ∀ a ∈ argsOf t, ∀ top, reachesW w K c top (substSmt σ a) = true →
      reachesW (fun u => w (substSmt σ u)) K c top a = true)
    (h : reachesW w K c top (substSmt σ t) = true) :
    reachesW (fun u => w (substSmt σ u)) K c top t = true := by
  rw [reachesW_args (by rw [ownRule_substSmt σ t hu]; exact ho), argsOf_substSmt σ t hu,
    List.any_map] at h
  rw [reachesW_args ho]
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨a, ha, ih a ha true h⟩

/-- A call reached in a substituted term, where none is reached in the terms that are
substituted, is reached in the term, seen through the substitution. -/
theorem reachesW_substSmt {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {c : SmtTerm}
    {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, reachesW w K c true e.2.2 = false) (t : SmtTerm) :
    ∀ top, reachesW w K c top (substSmt σ t) = true →
      reachesW (fun u => w (substSmt σ u)) K c top t = true := by
  cases t
  case UConst s T =>
    intro top h
    simp only [substSmt, substConst] at h
    split at h
    · rename_i e he
      have := hσ e (List.mem_of_find?_eq_some he)
      rw [reachesW_top _ h] at this
      cases this
    · simp [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at h
  case Apply f a =>
    intro top h
    simp only [substSmt, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with (⟨⟨ht, hc⟩, he⟩ | h) | h
    · exact Or.inl (Or.inl ⟨⟨ht, isCall_substSmt f hc⟩, decide_eq_true he⟩)
    · exact Or.inl (Or.inr (reachesW_substSmt hσ f _ h))
    · exact Or.inr (reachesW_substSmt hσ a _ h)
  case ite x a b =>
    intro top h
    simp only [substSmt, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp (Or.imp (Or.imp (reachesW_substSmt hσ x _) (And.imp id (reachesW_substSmt hσ a _))) (And.imp id (reachesW_substSmt hσ b _))) (And.imp (reachesW_substSmt hσ a _) (reachesW_substSmt hσ b _))
  case and x y =>
    intro top h
    simp only [substSmt, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp (reachesW_substSmt hσ x _) (And.imp id (reachesW_substSmt hσ y _))
  case or x y =>
    intro top h
    simp only [substSmt, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp (reachesW_substSmt hσ x _) (And.imp id (reachesW_substSmt hσ y _))
  case imp x y =>
    intro top h
    simp only [substSmt, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp (reachesW_substSmt hσ x _) (And.imp id (reachesW_substSmt hσ y _))
  case not x =>
    intro top h
    simp only [substSmt, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at h ⊢
    exact (reachesW_substSmt hσ x _) h
  case uneg x =>
    intro top h
    simp only [substSmt, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at h ⊢
    exact (reachesW_substSmt hσ x _) h
  all_goals
    intro top h
    refine reachesW_substSmt_args hσ ?_ ?_ (fun a ha top h => reachesW_substSmt hσ a top h) h
    · rfl
    · intro _ _ h; cases h
termination_by sizeOf t
decreasing_by
  all_goals first
    | exact argsOf_lt ‹_›
    | (simp; done)
    | (simp; omega)

/-- `spine` commutes with substitution. -/
private theorem substSmt_spine' (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ (us : List SmtTerm) (f : SmtTerm),
      substSmt σ (spine f us) = spine (substSmt σ f) (us.map (substSmt σ))
  | [], _ => rfl
  | a :: as, f => by
    simp only [spine, List.map_cons]
    rw [substSmt_spine' σ as]
    rfl

/-- `w` keeps the terms without binders without binders. -/
def BinderFree (w : SmtTerm → SmtTerm) : Prop := ∀ t, noBinder t = true → noBinder (w t) = true

mutual
/-- Evaluating `e` goes through an expression that `m` accepts, in the models where the literals `K` have
their values: one of those that only have a value where a condition holds, that is an assumption, a
division, or the selection of a field of a constructor, in an operand that is evaluated, as for `reachesW`.
A `let` is one too, which `m` may look into under its variable (`assumesCall`), and its value is evaluated. -/
def goesW (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (m : Expr → Bool) : Expr → Bool
  | .Assume p b =>
    m (.Assume p b) || goesW D S Γ w K m p || goesW D S Γ w K m b
  | .PropAssume p b =>
    m (.PropAssume p b) || goesW D S Γ w K m b
  | .IfExpr c a b =>
    goesW D S Γ w K m c ||
      (decide (red K (w (tr D S Γ c)) = .Boolean true) && goesW D S Γ w K m a) ||
      (decide (red K (w (tr D S Γ c)) = .Boolean false) && goesW D S Γ w K m b) ||
      (goesW D S Γ w K m a && goesW D S Γ w K m b)
  | .And es => goesAnd D S Γ w K m es
  | .Or es => goesOr D S Γ w K m es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a
  | .StringLength a =>
    goesW D S Γ w K m a
  | .Implies a b =>
    goesW D S Γ w K m a ||
      (decide (red K (w (tr D S Γ a)) = .Boolean true) && goesW D S Γ w K m b)
  | .Equals a b | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b | .SetIntersection a b
  | .SetDifference a b | .MapApply a b | .StringConcat a b =>
    goesW D S Γ w K m a || goesW D S Γ w K m b
  | .MapUpdated a b c | .SubString a b c =>
    goesW D S Γ w K m a || goesW D S Γ w K m b || goesW D S Γ w K m c
  | .FiniteSet es _ => goesAny D S Γ w K m es
  | .Division a b => m (.Division a b) || goesW D S Γ w K m a || goesW D S Γ w K m b
  | .Remainder a b => m (.Remainder a b) || goesW D S Γ w K m a || goesW D S Γ w K m b
  | .Modulo a b => m (.Modulo a b) || goesW D S Γ w K m a || goesW D S Γ w K m b
  | .FunctionInvocation _ _ args | .ADT _ _ args | .Tuple args => goesAny D S Γ w K m args
  | .Application f args => goesW D S Γ w K m f || goesAny D S Γ w K m args
  | .ADTSelector a x => m (.ADTSelector a x) || goesW D S Γ w K m a
  | .IsConstructor a _ | .TupleSelect a _ => goesW D S Γ w K m a
  | .Let x v b => m (.Let x v b) || goesW D S Γ w K m v
  | _ => false

def goesAnd (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (m : Expr → Bool) : List Expr → Bool
  | [] => false
  | e :: es =>
    goesW D S Γ w K m e ||
      (decide (red K (w (tr D S Γ e)) = .Boolean true) && goesAnd D S Γ w K m es)

def goesOr (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (m : Expr → Bool) : List Expr → Bool
  | [] => false
  | e :: es =>
    goesW D S Γ w K m e ||
      (decide (red K (w (tr D S Γ e)) = .Boolean false) && goesOr D S Γ w K m es)

def goesAny (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (m : Expr → Bool) : List Expr → Bool
  | [] => false
  | e :: es => goesW D S Γ w K m e || goesAny D S Γ w K m es
end

mutual
/-- `goesW`, which looks at what a condition is only where a branch has such an expression. -/
def goesWF (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (m : Expr → Bool) : Expr → Bool
  | .Assume p b =>
    m (.Assume p b) || goesWF D S Γ w K m p || goesWF D S Γ w K m b
  | .PropAssume p b =>
    m (.PropAssume p b) || goesWF D S Γ w K m b
  | .IfExpr c a b =>
    goesWF D S Γ w K m c ||
      let ga := goesWF D S Γ w K m a
      let gb := goesWF D S Γ w K m b
      if ga then gb || decide (red K (w (tr D S Γ c)) = .Boolean true)
      else gb && decide (red K (w (tr D S Γ c)) = .Boolean false)
  | .And es => goesAndF D S Γ w K m es
  | .Or es => goesOrF D S Γ w K m es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a
  | .StringLength a =>
    goesWF D S Γ w K m a
  | .Implies a b =>
    goesWF D S Γ w K m a ||
      (goesWF D S Γ w K m b && decide (red K (w (tr D S Γ a)) = .Boolean true))
  | .Equals a b | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b | .SetIntersection a b
  | .SetDifference a b | .MapApply a b | .StringConcat a b =>
    goesWF D S Γ w K m a || goesWF D S Γ w K m b
  | .MapUpdated a b c | .SubString a b c =>
    goesWF D S Γ w K m a || goesWF D S Γ w K m b || goesWF D S Γ w K m c
  | .FiniteSet es _ => goesAnyF D S Γ w K m es
  | .Division a b => m (.Division a b) || goesWF D S Γ w K m a || goesWF D S Γ w K m b
  | .Remainder a b => m (.Remainder a b) || goesWF D S Γ w K m a || goesWF D S Γ w K m b
  | .Modulo a b => m (.Modulo a b) || goesWF D S Γ w K m a || goesWF D S Γ w K m b
  | .FunctionInvocation _ _ args | .ADT _ _ args | .Tuple args => goesAnyF D S Γ w K m args
  | .Application f args => goesWF D S Γ w K m f || goesAnyF D S Γ w K m args
  | .ADTSelector a x => m (.ADTSelector a x) || goesWF D S Γ w K m a
  | .IsConstructor a _ | .TupleSelect a _ => goesWF D S Γ w K m a
  | .Let x v b => m (.Let x v b) || goesWF D S Γ w K m v
  | _ => false

def goesAndF (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (m : Expr → Bool) : List Expr → Bool
  | [] => false
  | e :: es =>
    goesWF D S Γ w K m e ||
      (goesAndF D S Γ w K m es && decide (red K (w (tr D S Γ e)) = .Boolean true))

def goesOrF (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (m : Expr → Bool) : List Expr → Bool
  | [] => false
  | e :: es =>
    goesWF D S Γ w K m e ||
      (goesOrF D S Γ w K m es && decide (red K (w (tr D S Γ e)) = .Boolean false))

def goesAnyF (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (m : Expr → Bool) : List Expr → Bool
  | [] => false
  | e :: es => goesWF D S Γ w K m e || goesAnyF D S Γ w K m es
end

section
variable (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
  (K : List (SmtTerm × Bool)) (m : Expr → Bool)

omit [FunTyping] [FunCodes] in
private theorem goes_eq_fast : ∀ n : Nat,
    (∀ e, sizeOf e < n → goesW D S Γ w K m e = goesWF D S Γ w K m e) ∧
      ∀ es, sizeOf es < n → goesAnd D S Γ w K m es = goesAndF D S Γ w K m es ∧
        goesOr D S Γ w K m es = goesOrF D S Γ w K m es ∧ goesAny D S Γ w K m es = goesAnyF D S Γ w K m es
  | 0 => ⟨fun _ h => by omega, fun _ h => by omega⟩
  | n + 1 => by
    obtain ⟨ih, ihs⟩ := goes_eq_fast n
    refine ⟨fun e hn => ?_, fun es hn => ?_⟩
    · cases e
      case IfExpr c a b =>
        simp at hn
        simp only [goesW, goesWF]
        rw [ih c (by omega), ih a (by omega), ih b (by omega)]
        cases goesWF D S Γ w K m c <;> cases goesWF D S Γ w K m a <;> cases goesWF D S Γ w K m b <;> simp
      case Implies a b =>
        simp at hn
        simp only [goesW, goesWF]
        rw [ih a (by omega), ih b (by omega), Bool.and_comm (decide _)]
      all_goals first
        | (simp only [goesW, goesWF]; done)
        | (simp at hn
           simp (disch := omega) only [goesW, goesWF, ih, ihs])
    · cases es with
      | nil => simp [goesAnd, goesOr, goesAny, goesAndF, goesOrF, goesAnyF]
      | cons e es =>
        simp only [List.cons.sizeOf_spec] at hn
        have h1 := ih e (by omega)
        have h2 := ihs es (by omega)
        simp only [goesAnd, goesOr, goesAny, goesAndF, goesOrF, goesAnyF, h1, h2, Bool.and_comm, and_self]
end

omit [FunTyping] [FunCodes] in
@[csimp] theorem goesW_eq_fast : @goesW = @goesWF := by
  funext D S Γ w K m e
  exact (goes_eq_fast D S Γ w K m (sizeOf e + 1)).1 e (by omega)

/-- The operation `e` is only defined where `φ` holds: an `Assume` whose term, through `w`, is `φ`, or the
assumption of a quantifier of that term whose body can't get stuck (`trackB`), or a
division whose divisor `d`, through `w`, makes `φ` be `(not (= d 0))`, or a selection of a field of
a constructor whose operand `a`, through `w`, makes `φ` be the test of the constructor of `a`. -/
def needsW (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm) (φ : SmtTerm) :
    Expr → Bool
  | .Assume p _ => decide (w (tr D S Γ p) = φ)
  | .PropAssume p _ => trackB D S Γ p && decide (w (tr D S Γ p) = φ)
  | .Division a b | .Remainder a b | .Modulo a b =>
    (!isBv D S Γ a && !isReal D S Γ a &&
        decide (SmtTerm.not (.eq (w (tr D S Γ b)) (.Numeral 0)) = φ)) ||
      (isReal D S Γ a &&
        decide (SmtTerm.not (.eq (w (tr D S Γ b)) (.qdiv (.Numeral 0) (.Numeral 1))) = φ))
  | .ADTSelector a x => match findSel D x with
    | some (d, i, _, _) => decide (SmtTerm.Apply (.DtTester (nm d.name) d.decl i) (w (tr D S Γ a)) = φ)
    | none => false
  | _ => false

/-- Evaluating `e` goes through an operation that is only defined where `φ` holds (`needsW`), in the models
where the literals `K` have their values. -/
def assumesW (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (φ : SmtTerm) (e : Expr) : Bool :=
  goesW D S Γ w K (needsW D S Γ w φ) e

/-- `assumesCall`, into `n` nested `let` bodies, where `τ` puts the values of the variables of the `let`s
around `e` in place (`e` is in the body of those `let`s, under their variables `Γ`): evaluating `e` goes
through an assumption whose condition, with these values in place, reaches `c`, or through a `let` whose value
does, which is evaluated, or whose body does, with its value in place too. The conditions are seen through `w`
once `τ` puts the values in place. -/
def assumesCallN (D : List Data) (S : List Sig) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    Nat → List (Id × Ty) → (SmtTerm → SmtTerm) → (SmtTerm → SmtTerm) → Expr → Bool
  | 0, Γ, w, τ, e => goesW D S Γ (fun t => w (τ t)) K (fun
    | .Assume p _ => reachesW w K c true (τ (tr D S Γ p))
    | .Let _ v _ => reachesW w K c true (τ (tr D S Γ v))
    | _ => false) e
  | n + 1, Γ, w, τ, e => goesW D S Γ (fun t => w (τ t)) K (fun
    | .Assume p _ => reachesW w K c true (τ (tr D S Γ p))
    | .Let x v b => reachesW w K c true (τ (tr D S Γ v)) ||
        assumesCallN D S K c n ((x, tyE D S Γ v) :: Γ) w
          (fun t => τ (substSmt [(nm x, trT D (tyE D S Γ v), tr D S Γ v)] t)) b
    | _ => false) e

/-- Evaluating `e` goes through an assumption whose condition reaches the call `c` (`reachesW`), which the
term of `e` leaves out, in the models where the literals `K` have their values, also in the bodies of `let`s
(`assumesCallN`). -/
def assumesCall (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (K : List (SmtTerm × Bool)) (c : SmtTerm) (e : Expr) : Bool :=
  assumesCallN D S K c 1000 Γ w (fun t => t) e

section Reach
variable (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)

/-- The term `c` is a call of a function of `S` to terms whose values in `M` are those of values
of the types of its parameters, on which the call gives a value, with some fuel. -/
def Called (M : SmtModel) (c : SmtTerm) : Prop :=
  ∃ s ∈ S, ∃ us vs, c = spine (.UConst (nm s.name) (s.toDef D).ty) us ∧
    us.map (__smtx_model_eval M) = vs.map (trV D) ∧
    List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ∃ n v, SRes G O P n s vs v

/-- `Called`, of a call and its arguments seen through `w`. -/
def CalledW (M : SmtModel) (w : SmtTerm → SmtTerm) (c : SmtTerm) : Prop :=
  ∃ s ∈ S, ∃ us vs, c = w (spine (.UConst (nm s.name) (s.toDef D).ty) us) ∧
    us.map (fun u => __smtx_model_eval M (w u)) = vs.map (trV D) ∧
    List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ∃ n v, SRes G O P n s vs v

/-- The terms of the expressions of `Γ` have through `w`, in `N`, the values that they have in
`M`. -/
def Through (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm) (N M : SmtModel) : Prop :=
  ∀ e T, HasTy D S Γ e T →
    __smtx_model_eval N (w (tr D S Γ e)) = __smtx_model_eval M (tr D S Γ e)

/-- What `called_of_reachesW` says of `e`: where it has a value, the calls that its term reaches
give values. -/
def Reach (n : Int) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ env v, EnvTy D Γ env → feval G O P n env e = .Ok v →
    ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
      ∀ N w, model_wf N → Through D S Γ w N M → ∀ K, KSound N K →
        ∀ c, reachesW w K c true (tr D S Γ e) = true → CalledW G O P D S N w c

variable {G O P D S}

/-- A term that has the value of a Boolean reduces to no other. -/
theorem red_agrees (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : SmtTerm} {b b' : Bool}
    (ht : __smtx_model_eval M t = trV D (.BoolV b)) (hr : red K t = .Boolean b') : b = b' := by
  have h := eval_red hty hw hK t
  rw [hr, ht] at h
  simp only [__smtx_model_eval, trV, SmtValue.Boolean.injEq] at h
  exact h.symm

/-- The terms of typed arguments have through `w` the values that they have in `M`. -/
theorem through_list {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {N M : SmtModel}
    (hT : Through D S Γ w N M) :
    ∀ (args : List Expr) (Ts : List Ty), args.length = Ts.length →
      (∀ p ∈ args.zip Ts, HasTy D S Γ p.1 p.2) →
      (args.map (tr D S Γ)).map (fun u => __smtx_model_eval N (w u)) =
        (args.map (tr D S Γ)).map (__smtx_model_eval M)
  | [], _, _, _ => rfl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: args, T :: Ts, hl, h => by
    simp only [List.map_cons]
    rw [hT a T (h (a, T) (.head _)), through_list hT args Ts (by simpa using hl)
      (fun p hp => h p (.tail _ hp))]

section Lists
variable {n : Int} {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
  (hw : model_wf M) (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M) {N : SmtModel}
  {w : SmtTerm → SmtTerm} (hN : model_wf N) (hT : Through D S Γ w N M)
  {K : List (SmtTerm × Bool)} (hK : KSound N K) {c : SmtTerm}
include hE hw hc hV hN hT hK

theorem reach_list :
    ∀ (args : List Expr) (Ts : List Ty) (vs : List Value),
      (∀ p ∈ args.zip Ts, Reach G O P D S n Γ p.1) → args.length = Ts.length →
      feval_list G O P n env args = .Ok vs →
      (∃ u ∈ args.map (tr D S Γ), reachesW w K c true u = true) → CalledW G O P D S N w c
  | [], _, _, _, _, _, ⟨_, hu, _⟩ => by simp at hu
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | a :: args, T :: Ts, vs, ih, hl, h, ⟨u, hu, hr⟩ => by
    rw [feval_listA] at h
    ok_split h
    rename_i v hv
    ok_split h
    rename_i ws hws
    simp only [List.map_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ih (a, T) (.head _) env v hE hv M hw hc hV N w hN hT K hK c hr
    · exact reach_list args Ts ws (fun p hp => ih p (.tail _ hp)) (by simpa using hl) hws
        ⟨u, hu, hr⟩

theorem reach_and [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) :
    ∀ (es : List Expr) (v : Value), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, Reach G O P D S n Γ e) → feval_and G O P n env es = .Ok v →
      reachesW w K c true (andT (es.map (tr D S Γ))) = true → CalledW G O P D S N w c
  | [], _, _, _, _, hr => by simp [andT, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | e :: es, v, hes, ih, h, hr => by
    rw [feval_andA] at h
    ok_split h
    rename_i b hb
    simp only [List.map_cons, andT, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hr
    rcases hr with hr | ⟨hred, hr⟩
    · exact ih e (.head _) env _ hE (eval_bool_ok hb) M hw hc hV N w hN hT K hK c hr
    · have hb' := red_agrees hty hN hK ((hT e _ (hes e (.head _))).trans
        ((ev hO hty hS hPD hct (hes e (.head _)) env _ hE (eval_bool_ok hb)).2 M hw hc hV)) hred
      subst hb'
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
      exact reach_and hO hty hS hPD hct es v (fun e' he' => hes e' (.tail _ he'))
        (fun e' he' => ih e' (.tail _ he')) h hr

theorem reach_or [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) :
    ∀ (es : List Expr) (v : Value), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, Reach G O P D S n Γ e) → feval_or G O P n env es = .Ok v →
      reachesW w K c true (orT (es.map (tr D S Γ))) = true → CalledW G O P D S N w c
  | [], _, _, _, _, hr => by simp [orT, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | e :: es, v, hes, ih, h, hr => by
    rw [feval_orA] at h
    ok_split h
    rename_i b hb
    simp only [List.map_cons, orT, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hr
    rcases hr with hr | ⟨hred, hr⟩
    · exact ih e (.head _) env _ hE (eval_bool_ok hb) M hw hc hV N w hN hT K hK c hr
    · have hb' := red_agrees hty hN hK ((hT e _ (hes e (.head _))).trans
        ((ev hO hty hS hPD hct (hes e (.head _)) env _ hE (eval_bool_ok hb)).2 M hw hc hV)) hred
      subst hb'
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h
      exact reach_or hO hty hS hPD hct es v (fun e' he' => hes e' (.tail _ he'))
        (fun e' he' => ih e' (.tail _ he')) h hr

end Lists

/-- The case of `.Plus a b` of `called_of_reachesW`. -/
private theorem reach_plus {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Plus a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Minus a b` of `called_of_reachesW`. -/
private theorem reach_minus {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Minus a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Times a b` of `called_of_reachesW`. -/
private theorem reach_times {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Times a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Division a b` of `called_of_reachesW`. -/
private theorem reach_div {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Division a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isReal_eq ha, Ty.isBv, Ty.isReal, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Remainder a b` of `called_of_reachesW`. -/
private theorem reach_rem {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Remainder a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Modulo a b` of `called_of_reachesW`. -/
private theorem reach_mod {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Modulo a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.LessThan a b` of `called_of_reachesW`. -/
private theorem reach_lt {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.LessThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.GreaterThan a b` of `called_of_reachesW`. -/
private theorem reach_gt {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.GreaterThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.LessEquals a b` of `called_of_reachesW`. -/
private theorem reach_le {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.LessEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.GreaterEquals a b` of `called_of_reachesW`. -/
private theorem reach_ge {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .IntegerType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.GreaterEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Plus a b` of `called_of_reachesW`. -/
private theorem reach_bvPlus {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {m : Int}
    (ha : HasTy D S Γ a (.BVType s m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Plus a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Minus a b` of `called_of_reachesW`. -/
private theorem reach_bvMinus {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {m : Int}
    (ha : HasTy D S Γ a (.BVType s m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Minus a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Times a b` of `called_of_reachesW`. -/
private theorem reach_bvTimes {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {s : Bool} {m : Int}
    (ha : HasTy D S Γ a (.BVType s m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Times a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Division a b` of `called_of_reachesW`. -/
private theorem reach_bvDiv {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType false m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Division a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Remainder a b` of `called_of_reachesW`. -/
private theorem reach_bvRem {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType false m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Remainder a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Modulo a b` of `called_of_reachesW`. -/
private theorem reach_bvMod {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType false m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Modulo a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.LessThan a b` of `called_of_reachesW`. -/
private theorem reach_bvLt {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType false m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.LessThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.GreaterThan a b` of `called_of_reachesW`. -/
private theorem reach_bvGt {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType false m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.GreaterThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.LessEquals a b` of `called_of_reachesW`. -/
private theorem reach_bvLe {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType false m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.LessEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.GreaterEquals a b` of `called_of_reachesW`. -/
private theorem reach_bvGe {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType false m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.GreaterEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Division a b` of `called_of_reachesW`. -/
private theorem reach_sDiv {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType true m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Division a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Remainder a b` of `called_of_reachesW`. -/
private theorem reach_sRem {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType true m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Remainder a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Modulo a b` of `called_of_reachesW`. -/
private theorem reach_sMod {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType true m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Modulo a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.LessThan a b` of `called_of_reachesW`. -/
private theorem reach_sLt {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType true m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.LessThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.GreaterThan a b` of `called_of_reachesW`. -/
private theorem reach_sGt {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType true m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.GreaterThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.LessEquals a b` of `called_of_reachesW`. -/
private theorem reach_sLe {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType true m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.LessEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.GreaterEquals a b` of `called_of_reachesW`. -/
private theorem reach_sGe {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {m : Int}
    (ha : HasTy D S Γ a (.BVType true m))
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.GreaterEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,
    ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.BVAnd a b` of `called_of_reachesW`. -/
private theorem reach_bvAnd {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.BVAnd a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, 
    reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.BVOr a b` of `called_of_reachesW`. -/
private theorem reach_bvOr {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.BVOr a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, 
    reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.BVXor a b` of `called_of_reachesW`. -/
private theorem reach_bvXor {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.BVXor a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, 
    reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.BVShiftLeft a b` of `called_of_reachesW`. -/
private theorem reach_bvShl {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.BVShiftLeft a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, 
    reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.BVAShiftRight a b` of `called_of_reachesW`. -/
private theorem reach_bvAShr {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.BVAShiftRight a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, 
    reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.BVLShiftRight a b` of `called_of_reachesW`. -/
private theorem reach_bvLShr {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.BVLShiftRight a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, 
    reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Plus a b` of `called_of_reachesW`. -/
private theorem reach_rPlus {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .RealType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Plus a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Minus a b` of `called_of_reachesW`. -/
private theorem reach_rMinus {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .RealType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Minus a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Times a b` of `called_of_reachesW`. -/
private theorem reach_rTimes {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .RealType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Times a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.Division a b` of `called_of_reachesW`. -/
private theorem reach_rDiv {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .RealType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Division a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, isReal_eq ha, Ty.isBv, Ty.isReal, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.LessThan a b` of `called_of_reachesW`. -/
private theorem reach_rLt {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .RealType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.LessThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.GreaterThan a b` of `called_of_reachesW`. -/
private theorem reach_rGt {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .RealType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.GreaterThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.LessEquals a b` of `called_of_reachesW`. -/
private theorem reach_rLe {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .RealType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.LessEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `.GreaterEquals a b` of `called_of_reachesW`. -/
private theorem reach_rGe {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : HasTy D S Γ a .RealType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.GreaterEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, isBv_eq ha, Ty.isBv, 
    Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `if` of `called_of_reachesW`. -/
private theorem reach_ite [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {ec et ee : Expr}
    (htc : HasTy D S Γ ec .BooleanType) (ihc : Reach G O P D S n Γ ec)
    (iha : Reach G O P D S n Γ et) (ihb : Reach G O P D S n Γ ee) :
    Reach G O P D S n Γ (.IfExpr ec et ee) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i b hb
  have hcM := (hT _ _ htc).trans
    ((ev hO hty hS hPD hct htc env _ hE (eval_bool_ok hb)).2 M hw hc hV)
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ((hr | ⟨hred, hr⟩) | ⟨hred, hr⟩) | ⟨hra, hrb⟩
  · exact ihc env _ hE (eval_bool_ok hb) M hw hc hV N w hN hT K hK c hr
  · have hb' := red_agrees hty hN hK hcM hred
    subst hb'
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    exact iha env v hE he M hw hc hV N w hN hT K hK c hr
  · have hb' := red_agrees hty hN hK hcM hred
    subst hb'
    rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
    exact ihb env v hE he M hw hc hV N w hN hT K hK c hr
  · cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      exact ihb env v hE he M hw hc hV N w hN hT K hK c hrb
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact iha env v hE he M hw hc hV N w hN hT K hK c hra

/-- The case of `And` of `called_of_reachesW`. -/
private theorem reach_conj [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {es : List Expr} (hes : ∀ e ∈ es, HasTy D S Γ e .BooleanType)
    (ih : ∀ e ∈ es, Reach G O P D S n Γ e) : Reach G O P D S n Γ (.And es) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  simp only [tr, trs_eq] at hr
  exact reach_and hE hw hc hV hN hT hK hO hty hS hPD hct es v hes ih he hr

/-- The case of `Or` of `called_of_reachesW`. -/
private theorem reach_disj [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {es : List Expr} (hes : ∀ e ∈ es, HasTy D S Γ e .BooleanType)
    (ih : ∀ e ∈ es, Reach G O P D S n Γ e) : Reach G O P D S n Γ (.Or es) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  simp only [tr, trs_eq] at hr
  exact reach_or hE hw hc hV hN hT hK hO hty hS hPD hct es v hes ih he hr

/-- The case of `Not` of `called_of_reachesW`. -/
private theorem reach_not {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.Not a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i b hb
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  exact ih env _ hE (eval_bool_ok hb) M hw hc hV N w hN hT K hK c hr

/-- The case of `Implies` of `called_of_reachesW`. -/
private theorem reach_implies [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {a b : Expr}
    (hta : HasTy D S Γ a .BooleanType)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Implies a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  have haM := (hT _ _ hta).trans
    ((ev hO hty hS hPD hct hta env _ hE (eval_bool_ok hx)).2 M hw hc hV)
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with hr | ⟨hred, hr⟩
  · exact iha env _ hE (eval_bool_ok hx) M hw hc hV N w hN hT K hK c hr
  · have hb' := red_agrees hty hN hK haM hred
    subst hb'
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    ok_split he
    rename_i y hy
    exact ihb env _ hE (eval_bool_ok hy) M hw hc hV N w hN hT K hK c hr

/-- The case of `Equals` of `called_of_reachesW`. -/
private theorem reach_equals {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n Γ b) :
    Reach G O P D S n Γ (.Equals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of `UMinus` of integers of `called_of_reachesW`. -/
private theorem reach_uminus {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ha : HasTy D S Γ a .IntegerType) (ih : Reach G O P D S n Γ a) :
    Reach G O P D S n Γ (.UMinus a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `UMinus` of bit-vectors of `called_of_reachesW`. -/
private theorem reach_bvNeg {n : Int} {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {m : Int}
    (ha : HasTy D S Γ a (.BVType s m)) (ih : Reach G O P D S n Γ a) :
    Reach G O P D S n Γ (.UMinus a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr, isBv_eq ha, Ty.isBv, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `BVNot` of `called_of_reachesW`. -/
private theorem reach_bvNot {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Reach G O P D S n Γ a) :
    Reach G O P D S n Γ (.BVNot a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `UMinus` of reals of `called_of_reachesW`. -/
private theorem reach_rNeg {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ha : HasTy D S Γ a .RealType) (ih : Reach G O P D S n Γ a) :
    Reach G O P D S n Γ (.UMinus a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `BVUnsignedToSigned` of `called_of_reachesW`. -/
private theorem reach_u2s {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.BVUnsignedToSigned a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `BVSignedToUnsigned` of `called_of_reachesW`. -/
private theorem reach_s2u {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.BVSignedToUnsigned a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `BVNarrowingCast` of `called_of_reachesW`. -/
private theorem reach_narrow {n : Int} {Γ : List (Id × Ty)} {a : Expr} {k : Int}
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.BVNarrowingCast a k) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr] at hr
  simp only [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `BVWideningCast` of `called_of_reachesW`. -/
private theorem reach_widen {n : Int} {Γ : List (Id × Ty)} {a : Expr} {k : Int}
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.BVWideningCast a k) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr] at hr
  split at hr <;>
    simp only [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_or] at hr <;>
    exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `BVToInt` of `called_of_reachesW`. -/
private theorem reach_bv2int {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.BVToInt a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [tr] at hr
  split at hr <;>
    (simp only [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
     exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr)

/-- The case of `IntToBV` of `called_of_reachesW`. -/
private theorem reach_int2bv {n : Int} {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {k : Int}
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.IntToBV k s a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i i hi
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  exact ih env _ hE (eval_int_ok hi) M hw hc hV N w hN hT K hK c hr

/-- The case of a singleton set of `called_of_reachesW`. -/
private theorem reach_setOne {n : Int} {Γ : List (Id × Ty)} {a : Expr} {A : Ty}
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.FiniteSet [a] A) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  rw [feval_listA] at hvs
  ok_split hvs
  rename_i x hx
  simp only [tr, trs, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `SetAdd` of `called_of_reachesW`. -/
private theorem reach_setAdd {n : Int} {Γ : List (Id × Ty)} {s a : Expr}
    (ihs : Reach G O P D S n Γ s) (iha : Reach G O P D S n Γ a) :
    Reach G O P D S n Γ (.SetAdd s a) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i x hx
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK c hr

/-- The case of `ElementOfSet` of `called_of_reachesW`. -/
private theorem reach_elementOf {n : Int} {Γ : List (Id × Ty)} {a s : Expr}
    (iha : Reach G O P D S n Γ a) (ihs : Reach G O P D S n Γ s) :
    Reach G O P D S n Γ (.ElementOfSet a s) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i sv hs'
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK c hr

/-- The case of `SubsetOf` of `called_of_reachesW`. -/
private theorem reach_subsetOf {n : Int} {Γ : List (Id × Ty)} {s u : Expr}
    (ihs : Reach G O P D S n Γ s) (ihu : Reach G O P D S n Γ u) :
    Reach G O P D S n Γ (.SubsetOf s u) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK c hr
  · exact ihu env _ hE (eval_set_ok hu') M hw hc hV N w hN hT K hK c hr

/-- The case of `SetUnion` of `called_of_reachesW`. -/
private theorem reach_setUnion {n : Int} {Γ : List (Id × Ty)} {s u : Expr}
    (ihs : Reach G O P D S n Γ s) (ihu : Reach G O P D S n Γ u) :
    Reach G O P D S n Γ (.SetUnion s u) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK c hr
  · exact ihu env _ hE (eval_set_ok hu') M hw hc hV N w hN hT K hK c hr

/-- The case of `SetIntersection` of `called_of_reachesW`. -/
private theorem reach_setInter {n : Int} {Γ : List (Id × Ty)} {s u : Expr}
    (ihs : Reach G O P D S n Γ s) (ihu : Reach G O P D S n Γ u) :
    Reach G O P D S n Γ (.SetIntersection s u) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK c hr
  · exact ihu env _ hE (eval_set_ok hu') M hw hc hV N w hN hT K hK c hr

/-- The case of `SetDifference` of `called_of_reachesW`. -/
private theorem reach_setDiff {n : Int} {Γ : List (Id × Ty)} {s u : Expr}
    (ihs : Reach G O P D S n Γ s) (ihu : Reach G O P D S n Γ u) :
    Reach G O P D S n Γ (.SetDifference s u) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK c hr
  · exact ihu env _ hE (eval_set_ok hu') M hw hc hV N w hN hT K hK c hr

/-- The case of `MapApply` of `called_of_reachesW`. -/
private theorem reach_mapApply {n : Int} {Γ : List (Id × Ty)} {m k : Expr}
    (ihm : Reach G O P D S n Γ m) (ihk : Reach G O P D S n Γ k) :
    Reach G O P D S n Γ (.MapApply m k) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i mv hm
  ok_split he
  rename_i x hx
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihm env _ hE hm M hw hc hV N w hN hT K hK c hr
  · exact ihk env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of `MapUpdated` of `called_of_reachesW`. -/
private theorem reach_mapUpdated {n : Int} {Γ : List (Id × Ty)} {m k u : Expr}
    (ihm : Reach G O P D S n Γ m) (ihk : Reach G O P D S n Γ k) (ihw : Reach G O P D S n Γ u) :
    Reach G O P D S n Γ (.MapUpdated m k u) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i mv hm
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
  rcases hr with hr | hr | hr
  · exact ihm env _ hE hm M hw hc hV N w hN hT K hK c hr
  · exact ihk env _ hE hx M hw hc hV N w hN hT K hK c hr
  · exact ihw env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of the call of a function of `called_of_reachesW`. -/
private theorem reach_invoke [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {s : Sig} {args : List Expr} (hs : findSig S s.name = some s)
    (hl : args.length = s.params.length)
    (hargs : ∀ p ∈ args.zip (s.params.map Prod.snd), HasTy D S Γ p.1 p.2) (hp : s.prop = false)
    (ih : ∀ p ∈ args.zip (s.params.map Prod.snd), Reach G O P D S n Γ p.1) :
    Reach G O P D S n Γ (.FunctionInvocation s.name [] args) := by
  have hPD := hP.data
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  have hmem := (findSig_spec hs).1
  have hlen : args.length = (s.params.map Prod.snd).length := by simpa using hl
  simp only [tr, hs, trs_eq] at hr
  rcases reaches_spine _ _ hr with hr | hr | hr
  · obtain ⟨hvsT, hvsM⟩ := ev_list hE args (s.params.map Prod.snd) vs hlen
      (fun p hp => ev hO hty hS hPD hct (hargs p hp)) hvs
    rw [call_tenv hP hmem] at he
    exact ⟨s, hmem, _, vs, hr.2.symm,
      (through_list hT args _ hlen hargs).trans (hvsM M hw hc hV), hvsT, n, v, .inl ⟨hp, he⟩⟩
  · split at hr <;> simp [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  · exact reach_list hE hw hc hV hN hT hK args _ vs ih hlen hvs hr

/-- The case of the application of a function value of `called_of_reachesW`. -/
private theorem reach_app [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {f : Expr} {args : List Expr} {As : List Ty} {B : Ty} {s : Sig}
    (hs : findApp S As B = some s) (hf : HasTy D S Γ f (.FunctionType As B))
    (hl : args.length = As.length) (hargs : ∀ p ∈ args.zip As, HasTy D S Γ p.1 p.2)
    (ihf : Reach G O P D S n Γ f) (ih : ∀ p ∈ args.zip As, Reach G O P D S n Γ p.1) :
    Reach G O P D S n Γ (.Application f args) := by
  have hPD := hP.data
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i cv hcv
  ok_split he
  rename_i vs hvs
  obtain ⟨hmem, happ, hps, hret⟩ := findApp_spec hs
  have hall : ∀ p ∈ (f :: args).zip (.FunctionType As B :: As), HasTy D S Γ p.1 p.2 := by
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hf
    · exact hargs p hp
  have hih : ∀ p ∈ (f :: args).zip (.FunctionType As B :: As), Reach G O P D S n Γ p.1 := by
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ihf
    · exact ih p hp
  have hlen : (f :: args).length = (Ty.FunctionType As B :: As).length := by simp [hl]
  have hfl : feval_list G O P n env (f :: args) = .Ok (cv :: vs) := by
    rw [feval_listA, hcv]; dsimp only; rw [hvs]
  simp only [tr, tyE_eq hf, hs, trs_eq] at hr
  rcases reaches_spine _ _ hr with hr | hr | hr
  · obtain ⟨hvsT, hvsM⟩ := ev_list hE (f :: args) (.FunctionType As B :: As) (cv :: vs) hlen
      (fun p hp => ev hO hty hS hPD hct (hall p hp)) hfl
    exact ⟨s, hmem, _, cv :: vs, hr.2.symm,
      (through_list hT (f :: args) _ hlen hall).trans (hvsM M hw hc hV),
      by rw [hps]; exact hvsT, n, v, .inr ⟨happ, cv, vs, rfl, he⟩⟩
  · split at hr <;> simp [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  · exact reach_list hE hw hc hV hN hT hK (f :: args) _ (cv :: vs) hih hlen hfl hr

/-- The case of `Assume` of `called_of_reachesW`. -/
private theorem reach_assume {n : Int} {Γ : List (Id × Ty)} {p b : Expr}
    (ihb : Reach G O P D S n Γ b) : Reach G O P D S n Γ (.Assume p b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  cases x
  · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
    cases he
  · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    simp only [tr] at hr
    exact ihb env v hE he M hw hc hV N w hN hT K hK c hr

/-- The case of the assumption of a proposition of `called_of_reachesW`. -/
private theorem reach_propAssume {n : Int} {Γ : List (Id × Ty)} {p b : Expr}
    (ihb : Reach G O P D S n Γ b) : Reach G O P D S n Γ (.PropAssume p b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  replace he := Inox.FMono.feval_propAssume_body he
  simp only [tr] at hr
  exact ihb env v hE he M hw hc hV N w hN hT K hK c hr

/-- The case of a constructor of `called_of_reachesW`. -/
private theorem reach_adt {n : Int} {Γ : List (Id × Ty)} {k : Id} {d : Data} {i : Nat}
    {fs : List (Id × Ty)} {args : List Expr} (hk : findCtor D k = some (d, i, fs))
    (hl : args.length = fs.length)
    (ih : ∀ p ∈ args.zip (fs.map Prod.snd), Reach G O P D S n Γ p.1) :
    Reach G O P D S n Γ (.ADT k [] args) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  have hlen : args.length = (fs.map Prod.snd).length := by simpa using hl
  simp only [tr, hk, trs_eq] at hr
  rcases reaches_spine _ _ hr with hr | hr | hr
  · simp [isCall] at hr
  · split at hr <;> simp [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  · exact reach_list hE hw hc hV hN hT hK args _ vs ih hlen hvs hr

/-- The case of a tuple of `called_of_reachesW`. -/
private theorem reach_tuple {n : Int} {Γ : List (Id × Ty)} {es : List Expr} {Ts : List Ty}
    (hTT : FragTy D (.TupleType Ts)) (hl : es.length = Ts.length)
    (hes : ∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2)
    (ih : ∀ p ∈ es.zip Ts, Reach G O P D S n Γ p.1) :
    Reach G O P D S n Γ (.Tuple es) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  obtain ⟨_, d, _, _, _, hT'⟩ := fragTy_tuple hTT
  simp only [tr, tyEs_of hl hes, hT', trs_eq] at hr
  rcases reaches_spine _ _ hr with hr | hr | hr
  · simp [isCall] at hr
  · split at hr <;> simp [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  · exact reach_list hE hw hc hV hN hT hK es _ vs ih hl hvs hr

/-- The case of a tuple component of `called_of_reachesW`. -/
private theorem reach_tupSel (hS : SigOk D S) {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    {Ts : List Ty} {i : Int} (hta : HasTy D S Γ a (.TupleType Ts))
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.TupleSelect a i) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i y hy
  obtain ⟨_, d, _, _, _, hT'⟩ := fragTy_tuple (hta.fragTy hS)
  simp [tr, tyE_eq hta, hT', reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, isCall] at hr
  exact ih env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of a tester of `called_of_reachesW`. -/
private theorem reach_isCons {n : Int} {Γ : List (Id × Ty)} {a : Expr} {k : Id} {d : Data}
    {i : Nat} {fs : List (Id × Ty)} (hk : findCtor D k = some (d, i, fs))
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.IsConstructor a k) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp [tr, hk, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, isCall] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK c hr

/-- The case of a selector of `called_of_reachesW`. -/
private theorem reach_sel {n : Int} {Γ : List (Id × Ty)} {a : Expr} {x : Id} {d : Data}
    {i j : Nat} {T : Ty} (hx : findSel D x = some (d, i, j, T))
    (ih : Reach G O P D S n Γ a) : Reach G O P D S n Γ (.ADTSelector a x) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i y hy
  simp [tr, hx, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, isCall] at hr
  exact ih env _ hE hy M hw hc hV N w hN hT K hK c hr

/-- The case of a `let` of `called_of_reachesW`: a call reached in the value is reached by it,
and one reached in the body is reached by it through the substitution of the value. -/
private theorem reach_let [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {x : Id} {a b : Expr} {T U : Ty}
    (hx : ∀ s ∈ S, x ≠ s.name) (hu : Unreserved (nm x)) (ha : HasTy D S Γ a T)
    (_ : HasTy D S ((x, T) :: Γ) b U)
    (iha : Reach G O P D S n Γ a) (ihb : Reach G O P D S n ((x, T) :: Γ) b) :
    Reach G O P D S n Γ (.Let x a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK c hr
  rw [fevalA] at he
  ok_split he
  rename_i u hu'
  by_cases hra : reachesW w K c true (tr D S Γ a) = true
  · exact iha env u hE hu' M hw hc hV N w hN hT K hK c hra
  obtain ⟨huT, huM⟩ := ev hO hty hS hPD hct ha env u hE hu'
  obtain ⟨hw', hc', hV'⟩ := letIn_model hS hx huT hw hc hV (huM M hw hc hV)
  have hT' : Through D S ((x, T) :: Γ) (fun t => w (substSmt [(nm x, trT D T, tr D S Γ a)] t)) N
      (setConsts M (bindingValues M [(nm x, trT D T, tr D S Γ a)])) := by
    intro e U' he'
    have h1 := hT _ _ (HasTy.letIn hx hu ha he')
    rw [eval_tr_let hu ha he'] at h1
    simp only [tr, tyE_eq ha] at h1
    exact h1
  simp only [tr, tyE_eq ha] at hr
  have hr' := reachesW_substSmt (fun e he => by
    simp only [List.mem_singleton] at he; subst he; simpa using hra) _ true hr
  obtain ⟨s, hs, us, vs, hcs, hus, hvs, hres⟩ :=
    ihb (env_bind env x u) v (envTy_bind hE huT) he _ hw' hc' hV' N _ hN hT' K hK _ hr'
  refine ⟨s, hs, us.map (substSmt [(nm x, trT D T, tr D S Γ a)]), vs, ?_, ?_, hvs, hres⟩
  · rw [hcs]
    show w (substSmt _ _) = _
    rw [substSmt_spine']
    have hne : (nm x == nm s.name) = false := beq_false_of_ne (fun h => hx s hs (nm_inj h))
    simp [substSmt, substConst, hne]
  · rw [List.map_map]; exact hus

/-- The calls that evaluation goes through have values: where an expression of the fragment has a
value in the models where the calls and the variables agree, each call that its term reaches,
through `w` and under literals that have their values in a model where the terms have through `w`
the values of the first, is a call of a function of the program that gives a value. -/
theorem called_of_reachesW [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : Reach G O P D S n Γ e := by
  have hPD := hP.data
  induction h with
  | var hx hT =>
    intro env v hE he M hw hc hV N w hN hT K hK c hr
    simp [tr, hx, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | int i => intro env v hE he M hw hc hV N w hN hT K hK c hr; simp [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | bool b => intro env v hE he M hw hc hV N w hN hT K hK c hr; simp [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | ite htc _ _ ihc iha ihb => exact reach_ite hO hty hS hPD hct htc ihc iha ihb
  | and hes ih => exact reach_conj hO hty hS hPD hct hes ih
  | or hes ih => exact reach_disj hO hty hS hPD hct hes ih
  | not _ ih => exact reach_not ih
  | implies hta _ iha ihb => exact reach_implies hO hty hS hPD hct hta iha ihb
  | equals _ _ _ iha ihb => exact reach_equals iha ihb
  | plus ha _ iha ihb => exact reach_plus ha iha ihb
  | minus ha _ iha ihb => exact reach_minus ha iha ihb
  | times ha _ iha ihb => exact reach_times ha iha ihb
  | div ha _ iha ihb => exact reach_div ha iha ihb
  | rem ha _ iha ihb => exact reach_rem ha iha ihb
  | mod ha _ iha ihb => exact reach_mod ha iha ihb
  | lt ha _ iha ihb => exact reach_lt ha iha ihb
  | gt ha _ iha ihb => exact reach_gt ha iha ihb
  | le ha _ iha ihb => exact reach_le ha iha ihb
  | ge ha _ iha ihb => exact reach_ge ha iha ihb
  | bvPlus ha _ iha ihb => exact reach_bvPlus ha iha ihb
  | bvMinus ha _ iha ihb => exact reach_bvMinus ha iha ihb
  | bvTimes ha _ iha ihb => exact reach_bvTimes ha iha ihb
  | bvDiv ha _ iha ihb => exact reach_bvDiv ha iha ihb
  | bvRem ha _ iha ihb => exact reach_bvRem ha iha ihb
  | bvMod ha _ iha ihb => exact reach_bvMod ha iha ihb
  | bvLt ha _ iha ihb => exact reach_bvLt ha iha ihb
  | bvGt ha _ iha ihb => exact reach_bvGt ha iha ihb
  | bvLe ha _ iha ihb => exact reach_bvLe ha iha ihb
  | bvGe ha _ iha ihb => exact reach_bvGe ha iha ihb
  | sDiv ha _ iha ihb => exact reach_sDiv ha iha ihb
  | sRem ha _ iha ihb => exact reach_sRem ha iha ihb
  | sMod ha _ iha ihb => exact reach_sMod ha iha ihb
  | sLt ha _ iha ihb => exact reach_sLt ha iha ihb
  | sGt ha _ iha ihb => exact reach_sGt ha iha ihb
  | sLe ha _ iha ihb => exact reach_sLe ha iha ihb
  | sGe ha _ iha ihb => exact reach_sGe ha iha ihb
  | bvAnd _ _ iha ihb => exact reach_bvAnd iha ihb
  | bvOr _ _ iha ihb => exact reach_bvOr iha ihb
  | bvXor _ _ iha ihb => exact reach_bvXor iha ihb
  | bvShl _ _ iha ihb => exact reach_bvShl iha ihb
  | bvAShr _ _ iha ihb => exact reach_bvAShr iha ihb
  | bvLShr _ _ iha ihb => exact reach_bvLShr iha ihb
  | rPlus ha _ iha ihb => exact reach_rPlus ha iha ihb
  | rMinus ha _ iha ihb => exact reach_rMinus ha iha ihb
  | rTimes ha _ iha ihb => exact reach_rTimes ha iha ihb
  | rDiv ha _ iha ihb => exact reach_rDiv ha iha ihb
  | rLt ha _ iha ihb => exact reach_rLt ha iha ihb
  | rGt ha _ iha ihb => exact reach_rGt ha iha ihb
  | rLe ha _ iha ihb => exact reach_rLe ha iha ihb
  | rGe ha _ iha ihb => exact reach_rGe ha iha ihb
  | bvLit _ _ _ => intro env v hE he M hw hc hV N w hN hT K hK c hr; simp [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | frac _ =>
    intro env v hE he M hw hc hV N w hN hT K hK c hr
    simp only [tr, lit] at hr
    split at hr <;> (try split at hr) <;> (try split at hr) <;> simp [reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | u2s _ ih => exact reach_u2s ih
  | s2u _ ih => exact reach_s2u ih
  | narrow _ _ _ ih => exact reach_narrow ih
  | widen _ _ ih => exact reach_widen ih
  | strLit _ => intro env v hE he M hw hc hV N w hN hT K hK c hr; simp [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | strConcat _ _ iha ihb =>
    intro env v hE he M hw hc hV N w hN hT K hK c hr
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · exact iha env _ hE (eval_string_ok hx) M hw hc hV N w hN hT K hK c hr
    · exact ihb env _ hE (eval_string_ok hy) M hw hc hV N w hN hT K hK c hr
  | strLen _ ih =>
    intro env v hE he M hw hc hV N w hN hT K hK c hr
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
    exact ih env _ hE (eval_string_ok hx) M hw hc hV N w hN hT K hK c hr
  | substr _ _ _ iha ihb ihc =>
    intro env v hE he M hw hc hV N w hN hT K hK c hr
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i i hi
    ok_split he
    rename_i j hj
    simp only [tr, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hr
    rcases hr with hr | hr | hr | hr
    · exact iha env _ hE (eval_string_ok hx) M hw hc hV N w hN hT K hK c hr
    · exact ihb env _ hE (eval_int_ok hi) M hw hc hV N w hN hT K hK c hr
    · exact ihc env _ hE (eval_int_ok hj) M hw hc hV N w hN hT K hK c hr
    · exact ihb env _ hE (eval_int_ok hi) M hw hc hV N w hN hT K hK c hr
  | bv2int _ ih => exact reach_bv2int ih
  | int2bv _ _ ih => exact reach_int2bv ih
  | uminus ha ih => exact reach_uminus ha ih
  | bvNeg ha ih => exact reach_bvNeg ha ih
  | bvNot _ ih => exact reach_bvNot ih
  | rNeg ha ih => exact reach_rNeg ha ih
  | setEmpty _ =>
    intro env v hE he M hw hc hV N w hN hT K hK c hr
    simp [tr, trs, reachesW, any_attach_val, argsOf, List.any_cons, List.any_nil, Bool.or_false] at hr
  | setOne _ _ ih => exact reach_setOne ih
  | setAdd _ _ _ ihs iha => exact reach_setAdd ihs iha
  | elementOf _ _ _ iha ihs => exact reach_elementOf iha ihs
  | subsetOf _ _ _ ihs ihu => exact reach_subsetOf ihs ihu
  | setUnion _ _ _ ihs ihu => exact reach_setUnion ihs ihu
  | setInter _ _ _ ihs ihu => exact reach_setInter ihs ihu
  | setDiff _ _ _ ihs ihu => exact reach_setDiff ihs ihu
  | mapApply _ _ ihm ihk => exact reach_mapApply ihm ihk
  | mapUpdated _ _ _ ihm ihk ihw => exact reach_mapUpdated ihm ihk ihw
  | invoke hs hl hargs hp ih => exact reach_invoke hO hty hS hP hct hs hl hargs hp ih
  | app hs hf hl hargs ihf ih => exact reach_app hO hty hS hP hct hs hf hl hargs ihf ih
  | assume _ _ _ ihb => exact reach_assume ihb
  | assumeAll _ _ _ _ _ ihb | assumeAlls _ _ _ _ _ _ _ ihb | assumeP _ _ ihb =>
    exact reach_propAssume ihb
  | letIn hx hu ha hb iha ihb => exact reach_let hO hty hS hPD hct hx hu ha hb iha ihb
  | adt hk hl _ ih => exact reach_adt hk hl ih
  | tuple hTT hl hes ih => exact reach_tuple hTT hl hes ih
  | tupSel hta _ _ ih => exact reach_tupSel hS hta ih
  | isCons hk _ ih => exact reach_isCons hk ih
  | sel hx _ ih => exact reach_sel hx ih

/-- `called_of_reachesW` with the terms as they are: where an expression of the fragment has a
value, each call that its term reaches, under literals that have their values in a well-formed
model where the calls and the variables agree, is a call of a function of the program that gives
a value. -/
theorem called_of_reaches [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) {env : Env} {v : Value} (hE : EnvTy D Γ env)
    (he : feval G O P n env e = .Ok v) {M : SmtModel} (hw : model_wf M) (hc : CallsOk G O P D S n M)
    (hV : VarsOk D Γ env M) {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (hr : reaches K c true (tr D S Γ e) = true) : Called G O P D S M c :=
  called_of_reachesW hO hty hS hP hct h env v hE he M hw hc hV M id hw (fun _ _ _ => rfl) K hK c
    hr

/-- The calls that a call goes through have values: where a call of a function of `S` gives a
value, each call that the term of its body reaches, through `w`, is a call that gives a value.
The body is evaluated in a model `M` where the calls agree and the constants of the parameters
have the values of the arguments, and the literals have their values in a model where the terms
have through `w` the values that they have in `M`. -/
theorem called_of_call [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} {a : Bool} {ws : List (Id × Expr)} {body : Expr} (hbody : BodyOk G O P D a s ws body)
    (hbty : HasTy D S s.params body s.ret)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {n : Int} {v : Value}
    (hcall : fcall G O P n s.name [] [] vs = .Ok v) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M)
    (hV : ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
      VarsOk D s.params (Env.Env (bind_types [] [] []) bs) M)
    {N : SmtModel} {w : SmtTerm → SmtTerm} (hN : model_wf N) (hT : Through D S s.params w N M)
    {K : List (SmtTerm × Bool)} (hK : KSound N K) {c : SmtTerm}
    (hr : reachesW w K c true (tr D S s.params body) = true) : CalledW G O P D S N w c := by
  obtain ⟨bs, m, _w, hbs, hE, hcall, -⟩ := hbody.run hvs hcall
  exact called_of_reachesW hO hty hS hP (call_ty' hO hty hS hP m) hbty _ _ hE hcall M hw
    (hc m) (hV bs hbs) N w hN hT K hK c hr

end Reach

/-! ## The assumptions that evaluation goes through hold -/

section Assumed
variable (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)

/-- What an assumption that evaluation goes through, of term `φ` through `w`, says: `φ` is true
in `N`, or the assumption is a universal quantifier (`HasTy.assumeAll`, `HasTy.assumeAlls`),
which is true for Inox in `env`. The term of a quantifier has a binder, so `Through` says nothing of it: only its
instances are facts (`Inox/Reached.lean`). -/
def AHolds (_n : Int) (Γ : List (Id × Ty)) (env : Env) (w : SmtTerm → SmtTerm) (N : SmtModel)
    (φ : SmtTerm) : Prop :=
  ((BinderFree w → noBinder φ = true) ∧ __smtx_model_eval N φ = SmtValue.Boolean true) ∨
    (∃ x T q, QBinder D S x T ∧ HasTy D S ((x, T) :: Γ) q .BooleanType ∧
      safeB D S ((x, T) :: Γ) q = true ∧ w (tr D S Γ (.Forall [.Param x T] q)) = φ ∧
      asmC G O P env [.Param x T] q = some true) ∨
    ∃ ps q, 1 < ps.length ∧ (∀ p ∈ ps, QBinder D S p.1 p.2) ∧ (ps.map Prod.fst).Nodup ∧
      HasTy D S (ps ++ Γ) q .BooleanType ∧ safeB D S (ps ++ Γ) q = true ∧
      w (tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q)) = φ ∧
      asmC G O P env (ps.map fun p => .Param p.1 p.2) q = some true

/-- What `holds_of_assumesW` says of `e`: where it has a value, the assumptions that its
evaluation goes through hold. -/
def Assumed (n : Int) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ env v, EnvTy D Γ env → feval G O P n env e = .Ok v →
    ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
      ∀ N w, model_wf N → Through D S Γ w N M → ∀ K, KSound N K →
        ∀ φ, assumesW D S Γ w K φ e = true → AHolds G O P D S n Γ env w N φ

/-- Evaluation goes through an expression that `m` accepts: one with a value in `env`. -/
def Passed (n : Int) (Γ : List (Id × Ty)) (env : Env) (m : Expr → Bool) : Prop :=
  ∃ e T v, HasTy D S Γ e T ∧ feval G O P n env e = .Ok v ∧ m e = true

/-- What `passed_of_goesW` says of `e`: where it has a value, so have the expressions that its evaluation
goes through (`goesW`). -/
def Goes (n : Int) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ env v, EnvTy D Γ env → feval G O P n env e = .Ok v →
    ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
      ∀ N w, model_wf N → Through D S Γ w N M → ∀ K, KSound N K →
        ∀ m, goesW D S Γ w K m e = true → Passed G O P D S n Γ env m

variable {G O P D S}

section Lists
variable {n : Int} {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
  (hw : model_wf M) (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M) {N : SmtModel}
  {w : SmtTerm → SmtTerm} (hN : model_wf N) (hT : Through D S Γ w N M)
  {K : List (SmtTerm × Bool)} (hK : KSound N K) {m : Expr → Bool}
include hE hw hc hV hN hT hK

theorem goes_list :
    ∀ (args : List Expr) (Ts : List Ty) (vs : List Value),
      (∀ p ∈ args.zip Ts, Goes G O P D S n Γ p.1) → args.length = Ts.length →
      feval_list G O P n env args = .Ok vs → goesAny D S Γ w K m args = true →
      Passed G O P D S n Γ env m
  | [], _, _, _, _, _, hr => by simp [goesAny] at hr
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | a :: args, T :: Ts, vs, ih, hl, h, hr => by
    rw [feval_listA] at h
    ok_split h
    rename_i v hv
    ok_split h
    rename_i ws hws
    simp only [goesAny, Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · exact ih (a, T) (.head _) env v hE hv M hw hc hV N w hN hT K hK m hr
    · exact goes_list args Ts ws (fun p hp => ih p (.tail _ hp)) (by simpa using hl) hws hr

theorem goes_and [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) :
    ∀ (es : List Expr) (v : Value), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, Goes G O P D S n Γ e) → feval_and G O P n env es = .Ok v →
      goesAnd D S Γ w K m es = true → Passed G O P D S n Γ env m
  | [], _, _, _, _, hr => by simp [goesAnd] at hr
  | e :: es, v, hes, ih, h, hr => by
    rw [feval_andA] at h
    ok_split h
    rename_i b hb
    simp only [goesAnd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | ⟨hred, hr⟩
    · exact ih e (.head _) env _ hE (eval_bool_ok hb) M hw hc hV N w hN hT K hK m hr
    · have hb' := red_agrees hty hN hK ((hT e _ (hes e (.head _))).trans
        ((ev hO hty hS hPD hct (hes e (.head _)) env _ hE (eval_bool_ok hb)).2 M hw hc hV)) hred
      subst hb'
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
      exact goes_and hO hty hS hPD hct es v (fun e' he' => hes e' (.tail _ he'))
        (fun e' he' => ih e' (.tail _ he')) h hr

theorem goes_or [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) :
    ∀ (es : List Expr) (v : Value), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, Goes G O P D S n Γ e) → feval_or G O P n env es = .Ok v →
      goesOr D S Γ w K m es = true → Passed G O P D S n Γ env m
  | [], _, _, _, _, hr => by simp [goesOr] at hr
  | e :: es, v, hes, ih, h, hr => by
    rw [feval_orA] at h
    ok_split h
    rename_i b hb
    simp only [goesOr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | ⟨hred, hr⟩
    · exact ih e (.head _) env _ hE (eval_bool_ok hb) M hw hc hV N w hN hT K hK m hr
    · have hb' := red_agrees hty hN hK ((hT e _ (hes e (.head _))).trans
        ((ev hO hty hS hPD hct (hes e (.head _)) env _ hE (eval_bool_ok hb)).2 M hw hc hV)) hred
      subst hb'
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h
      exact goes_or hO hty hS hPD hct es v (fun e' he' => hes e' (.tail _ he'))
        (fun e' he' => ih e' (.tail _ he')) h hr

end Lists

/-- The case of `Plus` of `passed_of_goesW`. -/
private theorem goes_plus {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Plus a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `Minus` of `passed_of_goesW`. -/
private theorem goes_minus {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Minus a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `Times` of `passed_of_goesW`. -/
private theorem goes_times {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Times a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `LessThan` of `passed_of_goesW`. -/
private theorem goes_lt {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.LessThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `GreaterThan` of `passed_of_goesW`. -/
private theorem goes_gt {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.GreaterThan a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `LessEquals` of `passed_of_goesW`. -/
private theorem goes_le {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.LessEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `GreaterEquals` of `passed_of_goesW`. -/
private theorem goes_ge {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.GreaterEquals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `BVAnd` of `passed_of_goesW`. -/
private theorem goes_bvAnd {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.BVAnd a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `BVOr` of `passed_of_goesW`. -/
private theorem goes_bvOr {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.BVOr a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `BVXor` of `passed_of_goesW`. -/
private theorem goes_bvXor {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.BVXor a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `BVShiftLeft` of `passed_of_goesW`. -/
private theorem goes_bvShl {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.BVShiftLeft a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `BVAShiftRight` of `passed_of_goesW`. -/
private theorem goes_bvAShr {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.BVAShiftRight a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `BVLShiftRight` of `passed_of_goesW`. -/
private theorem goes_bvLShr {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.BVLShiftRight a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `UMinus` of `passed_of_goesW`. -/
private theorem goes_uminus {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.UMinus a) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `BVNot` of `passed_of_goesW`. -/
private theorem goes_bvNot {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.BVNot a) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `BVUnsignedToSigned` of `passed_of_goesW`. -/
private theorem goes_u2s {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.BVUnsignedToSigned a) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `BVSignedToUnsigned` of `passed_of_goesW`. -/
private theorem goes_s2u {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.BVSignedToUnsigned a) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `BVToInt` of `passed_of_goesW`. -/
private theorem goes_bv2int {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.BVToInt a) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `BVNarrowingCast` of `passed_of_goesW`. -/
private theorem goes_narrow {n : Int} {Γ : List (Id × Ty)} {a : Expr} {k : Int}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.BVNarrowingCast a k) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `BVWideningCast` of `passed_of_goesW`. -/
private theorem goes_widen {n : Int} {Γ : List (Id × Ty)} {a : Expr} {k : Int}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.BVWideningCast a k) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `IsConstructor` of `passed_of_goesW`. -/
private theorem goes_isCons {n : Int} {Γ : List (Id × Ty)} {a : Expr} {k : Id}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.IsConstructor a k) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `ADTSelector` of `passed_of_goesW`. -/
private theorem goes_sel {n : Int} {Γ : List (Id × Ty)} {a : Expr} {k : Id} {T : Ty}
    (h : HasTy D S Γ (.ADTSelector a k) T) (ih : Goes G O P D S n Γ a) :
    Goes G O P D S n Γ (.ADTSelector a k) := by
  intro env v hE he0 M hw hc hV N w hN hT K hK m hr
  have he := he0
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ⟨_, _, _, h, he0, hr⟩
  · exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `TupleSelect` of `passed_of_goesW`. -/
private theorem goes_tupSel {n : Int} {Γ : List (Id × Ty)} {a : Expr} {k : Int}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.TupleSelect a k) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  simp only [goesW] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `SubsetOf` of `passed_of_goesW`. -/
private theorem goes_subsetOf {n : Int} {Γ : List (Id × Ty)} {s u : Expr}
    (ihs : Goes G O P D S n Γ s) (ihu : Goes G O P D S n Γ u) :
    Goes G O P D S n Γ (.SubsetOf s u) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK m hr
  · exact ihu env _ hE (eval_set_ok hu') M hw hc hV N w hN hT K hK m hr

/-- The case of `SetUnion` of `passed_of_goesW`. -/
private theorem goes_setUnion {n : Int} {Γ : List (Id × Ty)} {s u : Expr}
    (ihs : Goes G O P D S n Γ s) (ihu : Goes G O P D S n Γ u) :
    Goes G O P D S n Γ (.SetUnion s u) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK m hr
  · exact ihu env _ hE (eval_set_ok hu') M hw hc hV N w hN hT K hK m hr

/-- The case of `SetIntersection` of `passed_of_goesW`. -/
private theorem goes_setInter {n : Int} {Γ : List (Id × Ty)} {s u : Expr}
    (ihs : Goes G O P D S n Γ s) (ihu : Goes G O P D S n Γ u) :
    Goes G O P D S n Γ (.SetIntersection s u) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK m hr
  · exact ihu env _ hE (eval_set_ok hu') M hw hc hV N w hN hT K hK m hr

/-- The case of `SetDifference` of `passed_of_goesW`. -/
private theorem goes_setDiff {n : Int} {Γ : List (Id × Ty)} {s u : Expr}
    (ihs : Goes G O P D S n Γ s) (ihu : Goes G O P D S n Γ u) :
    Goes G O P D S n Γ (.SetDifference s u) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK m hr
  · exact ihu env _ hE (eval_set_ok hu') M hw hc hV N w hN hT K hK m hr

/-- The case of `if` of `passed_of_goesW`. -/
private theorem goes_ite [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {ec et ee : Expr} (htc : HasTy D S Γ ec .BooleanType) (ihc : Goes G O P D S n Γ ec)
    (iha : Goes G O P D S n Γ et) (ihb : Goes G O P D S n Γ ee) :
    Goes G O P D S n Γ (.IfExpr ec et ee) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i b hb
  have hcM := (hT _ _ htc).trans
    ((ev hO hty hS hPD hct htc env _ hE (eval_bool_ok hb)).2 M hw hc hV)
  simp only [goesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with ((hr | ⟨hred, hr⟩) | ⟨hred, hr⟩) | ⟨hra, hrb⟩
  · exact ihc env _ hE (eval_bool_ok hb) M hw hc hV N w hN hT K hK m hr
  · have hb' := red_agrees hty hN hK hcM hred
    subst hb'
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    exact iha env v hE he M hw hc hV N w hN hT K hK m hr
  · have hb' := red_agrees hty hN hK hcM hred
    subst hb'
    rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
    exact ihb env v hE he M hw hc hV N w hN hT K hK m hr
  · cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      exact ihb env v hE he M hw hc hV N w hN hT K hK m hrb
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact iha env v hE he M hw hc hV N w hN hT K hK m hra

/-- The case of `And` of `passed_of_goesW`. -/
private theorem goes_conj [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {es : List Expr} (hes : ∀ e ∈ es, HasTy D S Γ e .BooleanType)
    (ih : ∀ e ∈ es, Goes G O P D S n Γ e) : Goes G O P D S n Γ (.And es) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  simp only [goesW] at hr
  exact goes_and hE hw hc hV hN hT hK hO hty hS hPD hct es v hes ih he hr

/-- The case of `Or` of `passed_of_goesW`. -/
private theorem goes_disj [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {es : List Expr} (hes : ∀ e ∈ es, HasTy D S Γ e .BooleanType)
    (ih : ∀ e ∈ es, Goes G O P D S n Γ e) : Goes G O P D S n Γ (.Or es) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  simp only [goesW] at hr
  exact goes_or hE hw hc hV hN hT hK hO hty hS hPD hct es v hes ih he hr

/-- The case of `Not` of `passed_of_goesW`. -/
private theorem goes_not {n : Int} {Γ : List (Id × Ty)} {a : Expr}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.Not a) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i b hb
  simp only [goesW] at hr
  exact ih env _ hE (eval_bool_ok hb) M hw hc hV N w hN hT K hK m hr

/-- The case of `Implies` of `passed_of_goesW`. -/
private theorem goes_implies [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {a b : Expr} (hta : HasTy D S Γ a .BooleanType)
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Implies a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  have haM := (hT _ _ hta).trans
    ((ev hO hty hS hPD hct hta env _ hE (eval_bool_ok hx)).2 M hw hc hV)
  simp only [goesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  rcases hr with hr | ⟨hred, hr⟩
  · exact iha env _ hE (eval_bool_ok hx) M hw hc hV N w hN hT K hK m hr
  · have hb' := red_agrees hty hN hK haM hred
    subst hb'
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    ok_split he
    rename_i y hy
    exact ihb env _ hE (eval_bool_ok hy) M hw hc hV N w hN hT K hK m hr

/-- The case of `Equals` of `passed_of_goesW`. -/
private theorem goes_equals {n : Int} {Γ : List (Id × Ty)} {a b : Expr}
    (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Equals a b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `Division` of `passed_of_goesW`. -/
private theorem goes_div {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {T : Ty}
    (h : HasTy D S Γ (.Division a b) T) (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Division a b) := by
  intro env v hE he0 M hw hc hV N w hN hT K hK m hr
  have he := he0
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with (hr | hr) | hr
  · exact ⟨_, _, _, h, he0, hr⟩
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `Remainder` of `passed_of_goesW`. -/
private theorem goes_rem {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {T : Ty}
    (h : HasTy D S Γ (.Remainder a b) T) (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Remainder a b) := by
  intro env v hE he0 M hw hc hV N w hN hT K hK m hr
  have he := he0
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with (hr | hr) | hr
  · exact ⟨_, _, _, h, he0, hr⟩
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `Modulo` of `passed_of_goesW`. -/
private theorem goes_mod {n : Int} {Γ : List (Id × Ty)} {a b : Expr} {T : Ty}
    (h : HasTy D S Γ (.Modulo a b) T) (iha : Goes G O P D S n Γ a) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Modulo a b) := by
  intro env v hE he0 M hw hc hV N w hN hT K hK m hr
  have he := he0
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with (hr | hr) | hr
  · exact ⟨_, _, _, h, he0, hr⟩
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihb env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of `IntToBV` of `passed_of_goesW`. -/
private theorem goes_int2bv {n : Int} {Γ : List (Id × Ty)} {a : Expr} {s : Bool} {k : Int}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.IntToBV k s a) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i i hi
  simp only [goesW] at hr
  exact ih env _ hE (eval_int_ok hi) M hw hc hV N w hN hT K hK m hr

/-- The case of a singleton set of `passed_of_goesW`. -/
private theorem goes_setOne {n : Int} {Γ : List (Id × Ty)} {a : Expr} {A : Ty}
    (ih : Goes G O P D S n Γ a) : Goes G O P D S n Γ (.FiniteSet [a] A) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  rw [feval_listA] at hvs
  ok_split hvs
  rename_i x hx
  simp only [goesW, goesAny, Bool.or_false] at hr
  exact ih env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `SetAdd` of `passed_of_goesW`. -/
private theorem goes_setAdd {n : Int} {Γ : List (Id × Ty)} {s a : Expr}
    (ihs : Goes G O P D S n Γ s) (iha : Goes G O P D S n Γ a) :
    Goes G O P D S n Γ (.SetAdd s a) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i x hx
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK m hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `ElementOfSet` of `passed_of_goesW`. -/
private theorem goes_elementOf {n : Int} {Γ : List (Id × Ty)} {a s : Expr}
    (iha : Goes G O P D S n Γ a) (ihs : Goes G O P D S n Γ s) :
    Goes G O P D S n Γ (.ElementOfSet a s) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i sv hs'
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact iha env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihs env _ hE (eval_set_ok hs') M hw hc hV N w hN hT K hK m hr

/-- The case of `MapApply` of `passed_of_goesW`. -/
private theorem goes_mapApply {n : Int} {Γ : List (Id × Ty)} {m k : Expr}
    (ihm : Goes G O P D S n Γ m) (ihk : Goes G O P D S n Γ k) :
    Goes G O P D S n Γ (.MapApply m k) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i mv hm
  ok_split he
  rename_i x hx
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihm env _ hE hm M hw hc hV N w hN hT K hK m hr
  · exact ihk env _ hE hx M hw hc hV N w hN hT K hK m hr

/-- The case of `MapUpdated` of `passed_of_goesW`. -/
private theorem goes_mapUpdated {n : Int} {Γ : List (Id × Ty)} {m k u : Expr}
    (ihm : Goes G O P D S n Γ m) (ihk : Goes G O P D S n Γ k)
    (ihw : Goes G O P D S n Γ u) : Goes G O P D S n Γ (.MapUpdated m k u) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i mv hm
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with (hr | hr) | hr
  · exact ihm env _ hE hm M hw hc hV N w hN hT K hK m hr
  · exact ihk env _ hE hx M hw hc hV N w hN hT K hK m hr
  · exact ihw env _ hE hy M hw hc hV N w hN hT K hK m hr

/-- The case of the call of a function of `passed_of_goesW`. -/
private theorem goes_invoke {n : Int} {Γ : List (Id × Ty)} {s : Sig} {args : List Expr}
    (hl : args.length = s.params.length)
    (ih : ∀ p ∈ args.zip (s.params.map Prod.snd), Goes G O P D S n Γ p.1) :
    Goes G O P D S n Γ (.FunctionInvocation s.name [] args) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  have hlen : args.length = (s.params.map Prod.snd).length := by simpa using hl
  simp only [goesW] at hr
  exact goes_list hE hw hc hV hN hT hK args _ vs ih hlen hvs hr

/-- The case of the application of a function value of `passed_of_goesW`. -/
private theorem goes_app {n : Int} {Γ : List (Id × Ty)} {f : Expr} {args : List Expr}
    {As : List Ty} (hl : args.length = As.length) (ihf : Goes G O P D S n Γ f)
    (ih : ∀ p ∈ args.zip As, Goes G O P D S n Γ p.1) :
    Goes G O P D S n Γ (.Application f args) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i cv hcv
  ok_split he
  rename_i vs hvs
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ihf env cv hE hcv M hw hc hV N w hN hT K hK m hr
  · exact goes_list hE hw hc hV hN hT hK args _ vs ih hl hvs hr

/-- The case of `Assume` of `passed_of_goesW`. -/
private theorem goes_assume {n : Int} {Γ : List (Id × Ty)} {p b : Expr} {T : Ty}
    (h : HasTy D S Γ (.Assume p b) T)
    (ihp : Goes G O P D S n Γ p) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.Assume p b) := by
  intro env v hE he0 M hw hc hV N w hN hT K hK m hr
  have he := he0
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  cases x
  · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
    cases he
  · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    simp only [goesW, Bool.or_eq_true] at hr
    rcases hr with (hr | hr) | hr
    · exact ⟨_, _, _, h, he0, hr⟩
    · exact ihp env _ hE (eval_bool_ok hx) M hw hc hV N w hN hT K hK m hr
    · exact ihb env v hE he M hw hc hV N w hN hT K hK m hr

/-- The case of a propositional assumption of `passed_of_goesW`. -/
private theorem goes_propAssume {n : Int} {Γ : List (Id × Ty)} {p b : Expr} {T : Ty}
    (h : HasTy D S Γ (.PropAssume p b) T) (ihb : Goes G O P D S n Γ b) :
    Goes G O P D S n Γ (.PropAssume p b) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  simp only [goesW, Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · exact ⟨_, _, _, h, he, hr⟩
  · exact ihb env v hE (Inox.FMono.feval_propAssume_body he) M hw hc hV N w hN hT K hK m hr

/-- The case of a constructor of `passed_of_goesW`. -/
private theorem goes_adt {n : Int} {Γ : List (Id × Ty)} {k : Id} {fs : List (Id × Ty)}
    {args : List Expr} (hl : args.length = fs.length)
    (ih : ∀ p ∈ args.zip (fs.map Prod.snd), Goes G O P D S n Γ p.1) :
    Goes G O P D S n Γ (.ADT k [] args) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  have hlen : args.length = (fs.map Prod.snd).length := by simpa using hl
  simp only [goesW] at hr
  exact goes_list hE hw hc hV hN hT hK args _ vs ih hlen hvs hr

/-- The case of a tuple of `passed_of_goesW`. -/
private theorem goes_tuple {n : Int} {Γ : List (Id × Ty)} {es : List Expr} {Ts : List Ty}
    (hl : es.length = Ts.length) (ih : ∀ p ∈ es.zip Ts, Goes G O P D S n Γ p.1) :
    Goes G O P D S n Γ (.Tuple es) := by
  intro env v hE he M hw hc hV N w hN hT K hK m hr
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  simp only [goesW] at hr
  exact goes_list hE hw hc hV hN hT hK es _ vs ih hl hvs hr

/-- Where an expression of the fragment has a value in the models where the calls and the variables agree, so
have the assumptions, the divisions and the selections that its evaluation goes through, under literals that
have their values in a model where the terms have through `w` the values of the first. -/
theorem passed_of_goesW [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int}
    (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Goes G O P D S n Γ e := by
  induction h with
  | var hx hT =>
    intro env v hE he M hw hc hV N w hN hT K hK m hr
    simp [goesW] at hr
  | int i => intro env v hE he M hw hc hV N w hN hT K hK m hr; simp [goesW] at hr
  | bool b => intro env v hE he M hw hc hV N w hN hT K hK m hr; simp [goesW] at hr
  | ite htc _ _ ihc iha ihb => exact goes_ite hO hty hS hPD hct htc ihc iha ihb
  | and hes ih => exact goes_conj hO hty hS hPD hct hes ih
  | or hes ih => exact goes_disj hO hty hS hPD hct hes ih
  | not _ ih => exact goes_not ih
  | implies hta _ iha ihb => exact goes_implies hO hty hS hPD hct hta iha ihb
  | equals _ _ _ iha ihb => exact goes_equals iha ihb
  | plus _ _ iha ihb | bvPlus _ _ iha ihb | rPlus _ _ iha ihb => exact goes_plus iha ihb
  | minus _ _ iha ihb | bvMinus _ _ iha ihb | rMinus _ _ iha ihb => exact goes_minus iha ihb
  | times _ _ iha ihb | bvTimes _ _ iha ihb | rTimes _ _ iha ihb => exact goes_times iha ihb
  | lt _ _ iha ihb | bvLt _ _ iha ihb | rLt _ _ iha ihb | sLt _ _ iha ihb =>
    exact goes_lt iha ihb
  | gt _ _ iha ihb | bvGt _ _ iha ihb | rGt _ _ iha ihb | sGt _ _ iha ihb =>
    exact goes_gt iha ihb
  | le _ _ iha ihb | bvLe _ _ iha ihb | rLe _ _ iha ihb | sLe _ _ iha ihb =>
    exact goes_le iha ihb
  | ge _ _ iha ihb | bvGe _ _ iha ihb | rGe _ _ iha ihb | sGe _ _ iha ihb =>
    exact goes_ge iha ihb
  | bvAnd _ _ iha ihb => exact goes_bvAnd iha ihb
  | bvOr _ _ iha ihb => exact goes_bvOr iha ihb
  | bvXor _ _ iha ihb => exact goes_bvXor iha ihb
  | bvShl _ _ iha ihb => exact goes_bvShl iha ihb
  | bvAShr _ _ iha ihb => exact goes_bvAShr iha ihb
  | bvLShr _ _ iha ihb => exact goes_bvLShr iha ihb
  | bvDiv ha hb iha ihb => exact goes_div (.bvDiv ha hb) iha ihb
  | sDiv ha hb iha ihb => exact goes_div (.sDiv ha hb) iha ihb
  | bvRem ha hb iha ihb => exact goes_rem (.bvRem ha hb) iha ihb
  | sRem ha hb iha ihb => exact goes_rem (.sRem ha hb) iha ihb
  | bvMod ha hb iha ihb => exact goes_mod (.bvMod ha hb) iha ihb
  | sMod ha hb iha ihb => exact goes_mod (.sMod ha hb) iha ihb
  | div hta htb iha ihb => exact goes_div (.div hta htb) iha ihb
  | rem hta htb iha ihb => exact goes_rem (.rem hta htb) iha ihb
  | mod hta htb iha ihb => exact goes_mod (.mod hta htb) iha ihb
  | rDiv hta htb iha ihb => exact goes_div (.rDiv hta htb) iha ihb
  | bvLit _ _ _ => intro env v hE he M hw hc hV N w hN hT K hK m hr; simp [goesW] at hr
  | frac _ => intro env v hE he M hw hc hV N w hN hT K hK m hr; simp [goesW] at hr
  | uminus _ ih | bvNeg _ ih | rNeg _ ih => exact goes_uminus ih
  | bvNot _ ih => exact goes_bvNot ih
  | u2s _ ih => exact goes_u2s ih
  | s2u _ ih => exact goes_s2u ih
  | narrow _ _ _ ih => exact goes_narrow ih
  | widen _ _ ih => exact goes_widen ih
  | bv2int _ ih => exact goes_bv2int ih
  | strLit _ => intro env v hE he M hw hc hV N w hN hT K hK m hr; simp [goesW] at hr
  | strConcat _ _ iha ihb =>
    intro env v hE he M hw hc hV N w hN hT K hK m hr
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    simp only [goesW, Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · exact iha env _ hE (eval_string_ok hx) M hw hc hV N w hN hT K hK m hr
    · exact ihb env _ hE (eval_string_ok hy) M hw hc hV N w hN hT K hK m hr
  | strLen _ ih =>
    intro env v hE he M hw hc hV N w hN hT K hK m hr
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    simp only [goesW] at hr
    exact ih env _ hE (eval_string_ok hx) M hw hc hV N w hN hT K hK m hr
  | substr _ _ _ iha ihb ihc =>
    intro env v hE he M hw hc hV N w hN hT K hK m hr
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i i hi
    ok_split he
    rename_i j hj
    simp only [goesW, Bool.or_eq_true] at hr
    rcases hr with (hr | hr) | hr
    · exact iha env _ hE (eval_string_ok hx) M hw hc hV N w hN hT K hK m hr
    · exact ihb env _ hE (eval_int_ok hi) M hw hc hV N w hN hT K hK m hr
    · exact ihc env _ hE (eval_int_ok hj) M hw hc hV N w hN hT K hK m hr
  | int2bv _ _ ih => exact goes_int2bv ih
  | setEmpty _ =>
    intro env v hE he M hw hc hV N w hN hT K hK m hr
    simp [goesW, goesAny] at hr
  | setOne _ _ ih => exact goes_setOne ih
  | setAdd _ _ _ ihs iha => exact goes_setAdd ihs iha
  | elementOf _ _ _ iha ihs => exact goes_elementOf iha ihs
  | subsetOf _ _ _ ihs ihu => exact goes_subsetOf ihs ihu
  | setUnion _ _ _ ihs ihu => exact goes_setUnion ihs ihu
  | setInter _ _ _ ihs ihu => exact goes_setInter ihs ihu
  | setDiff _ _ _ ihs ihu => exact goes_setDiff ihs ihu
  | mapApply _ _ ihm ihk => exact goes_mapApply ihm ihk
  | mapUpdated _ _ _ ihm ihk ihw => exact goes_mapUpdated ihm ihk ihw
  | invoke _ hl _ _ ih => exact goes_invoke hl ih
  | app _ _ hl _ ihf ih => exact goes_app hl ihf ih
  | assume htp hb ihp ihb => exact goes_assume (.assume htp hb) ihp ihb
  | assumeAll hB hq hsq h1 _ ihb => exact goes_propAssume (.assumeAll hB hq hsq h1) ihb
  | assumeAlls hne hB hn hq hsq h1 _ ihb => exact goes_propAssume (.assumeAlls hne hB hn hq hsq h1) ihb
  | assumeP hp hb ihb => exact goes_propAssume (.assumeP hp hb) ihb
  | letIn hx hu ha hb iha _ =>
    intro env v hE he M hw hc hV N w hN hT K hK m hr
    have he0 := he
    rw [fevalA] at he
    ok_split he
    rename_i u hu'
    simp only [goesW, Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · exact ⟨_, _, _, .letIn hx hu ha hb, he0, hr⟩
    · exact iha env u hE hu' M hw hc hV N w hN hT K hK m hr
  | adt _ hl _ ih => exact goes_adt hl ih
  | tuple _ hl _ ih => exact goes_tuple hl ih
  | isCons _ _ ih => exact goes_isCons ih
  | sel hk hta ih => exact goes_sel (.sel hk hta) ih
  | tupSel _ _ _ ih => exact goes_tupSel ih

/-- What an operation of `e` that is only defined where `φ` holds says, where `e` has a value: `φ` holds. -/
theorem holds_of_needsW [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) {env : Env} {v : Value} (hE : EnvTy D Γ env)
    (he : feval G O P n env e = .Ok v) {M : SmtModel} (hw : model_wf M) (hc : CallsOk G O P D S n M)
    (hV : VarsOk D Γ env M) {N : SmtModel} {w : SmtTerm → SmtTerm} (hT : Through D S Γ w N M)
    {φ : SmtTerm} (hr : needsW D S Γ w φ e = true) : AHolds G O P D S n Γ env w N φ := by
  cases h
  case div hta htb | rem hta htb | mod hta htb =>
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    simp only [needsW, isBv_eq hta, isReal_eq hta, Ty.isBv, Ty.isReal, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.or_false, decide_eq_true_eq] at hr
    obtain ⟨hyT, hbM⟩ := ev hO hty hS hPD hct htb env _ hE hy
    obtain ⟨j, rfl⟩ := hasV_int hyT
    have hj : j ≠ 0 := by
      rintro rfl
      cases x <;> simp [arith_div, arith_rem, arith_mod] at he
    refine .inl ⟨fun hW => by rw [← hr]; simp [noBinder, hW _ (noBinder_tr htb)], ?_⟩
    rw [← hr]
    simp [__smtx_model_eval, (hT _ _ htb).trans (hbM M hw hc hV), trV, __smtx_model_eval_eq,
      native_veq, hj, __smtx_model_eval_not, native_not]
  case rDiv hta htb =>
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    simp only [needsW, isBv_eq hta, isReal_eq hta, Ty.isBv, Ty.isReal, Bool.not_false,
      Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_or, decide_eq_true_eq] at hr
    obtain ⟨hyT, hbM⟩ := ev hO hty hS hPD hct htb env _ hE hy
    obtain ⟨q, rfl⟩ := hasV_real hyT
    obtain ⟨p, rfl⟩ := hasV_real (ev hO hty hS hPD hct hta env _ hE hx).1
    have hq : q.num ≠ 0 := by
      intro h0
      simp [arith_div, h0] at he
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mp hq
    refine .inl ⟨fun hW => by rw [← hr]; simp [noBinder, hW _ (noBinder_tr htb)], ?_⟩
    rw [← hr]
    simp [__smtx_model_eval, (hT _ _ htb).trans (hbM M hw hc hV), trV, ratOf_num_den,
      __smtx_model_eval_eq, native_veq, __smtx_model_eval_not, native_not,
      __smtx_to_real_coerce, __smtx_model_eval_ite, __smtx_model_eval_qdiv_total,
      native_mk_real, native_rdiv_total, native_rat_to_real, native_int_to_real, hq']
  case bvDiv ha _ | sDiv ha _ | bvRem ha _ | sRem ha _ | bvMod ha _ | sMod ha _ =>
    simp [needsW, isBv_eq ha, isReal_eq ha, Ty.isBv, Ty.isReal] at hr
  case sel k d _ _ hta hk =>
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    simp only [needsW, hk, decide_eq_true_eq] at hr
    obtain ⟨hxT, hxM⟩ := ev hO hty hS hPD hct hta env _ hE hx
    obtain ⟨c', vs, d', i', fs', rfl, hc', hname, _⟩ := hasV_data hxT
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain ⟨hd, _, _, _, _⟩ := findSel_spec hk
    have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hname
    subst hdd
    have hsel : select_field (fs'.map fun f => Param.Param f.1 f.2) vs k = .Ok v := by
      cases P with
      | Program fns cs ss is eq _ =>
      obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c' d' i' fs' hc'
      simp only [hlc, Graph.Reads.sel] at he
      rw [← select_field_params hps]
      exact he
    obtain ⟨j', T', hj', _⟩ := select_field_spec fs' vs hsel
    have hfs := findSel_of hS.data hd' hi' hj'
    rw [hk] at hfs
    cases hfs
    refine .inl ⟨fun hW => by rw [← hr]; simp [noBinder, hW _ (noBinder_tr hta)], ?_⟩
    rw [← hr]
    simp only [__smtx_model_eval, (hT _ _ hta).trans (hxM M hw hc hV), __smtx_model_eval_dt_tester,
      trV, hc', trVs_eq, head_applyVs, __smtx_apply_head_value, native_veq, decide_true]
  case assume htp _ =>
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    · simp only [needsW, decide_eq_true_eq] at hr
      rw [← hr]
      exact .inl <| .intro (fun hW => hW _ (noBinder_tr htp)) <| (hT _ _ htp).trans
        ((ev hO hty hS hPD hct htp env _ hE (eval_bool_ok hx)).2 M hw hc hV)
  case assumeAll hB hq hsq _ =>
    simp only [needsW, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact .inr (.inl ⟨_, _, _, hB, hq, hsq, hr.2, (Inox.FMono.feval_assume_inv hO he).1⟩)
  case assumeAlls hne hB hn hq hsq _ =>
    simp only [needsW, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact .inr (.inr ⟨_, _, hne, hB, hn, hq, hsq, hr.2, (Inox.FMono.feval_assume_inv hO he).1⟩)
  case assumeP hp _ =>
    simp [needsW, hp] at hr
  all_goals cases hr

/-- The assumptions that evaluation goes through hold: where an expression of the fragment has a
value in the models where the calls and the variables agree, the term of each assumption that its
evaluation goes through, through `w` and under literals that have their values in a model where
the terms have through `w` the values of the first, is true there. An assumption that fails makes
the expression stuck. -/
theorem holds_of_assumesW [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int}
    (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Assumed G O P D S n Γ e := by
  intro env v hE he M hw hc hV N w hN hT K hK φ hr
  obtain ⟨e', T', v', h', he', hr'⟩ :=
    passed_of_goesW hO hty hS hPD hct h env v hE he M hw hc hV N w hN hT K hK _ hr
  exact holds_of_needsW hO hty hS hPD hct h' hE he' hw hc hV hT hr'

/-- The calls that the conditions of the assumptions of an expression reach give values, where the
expression has a value, also in the bodies of its `let`s, `k` deep: `e`, under the variables `Γ` and in `env`
and `M`, is in the body of `let`s around it (`ctx`) whose values `τ` puts in place, and which has a value in
`env₀` and `M₀` under `Γ₀`. -/
theorem called_of_assumesCallN [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {n : Int} (hct : CallTy G O P D S n) {Γ₀ : List (Id × Ty)} {env₀ : Env}
    {M₀ : SmtModel} {N : SmtModel} {w₀ : SmtTerm → SmtTerm} (hE₀ : EnvTy D Γ₀ env₀) (hw₀ : model_wf M₀)
    (hc₀ : CallsOk G O P D S n M₀) (hV₀ : VarsOk D Γ₀ env₀ M₀) (hN : model_wf N)
    (hT₀ : Through D S Γ₀ w₀ N M₀) {K : List (SmtTerm × Bool)} (hK : KSound N K) {c : SmtTerm} :
    ∀ (k : Nat) {Γ : List (Id × Ty)} {τ : SmtTerm → SmtTerm} {ctx : Expr → Expr} {e : Expr} {T : Ty}
      {env : Env} {v : Value} {M : SmtModel}, HasTy D S Γ e T → EnvTy D Γ env → feval G O P n env e = .Ok v →
      model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M → Through D S Γ (fun t => w₀ (τ t)) N M →
      (∀ q, τ (tr D S Γ q) = tr D S Γ₀ (ctx q)) → (∀ q U, HasTy D S Γ q U → HasTy D S Γ₀ (ctx q) U) →
      (∀ q u, feval G O P n env q = .Ok u → feval G O P n env₀ (ctx q) = .Ok u) →
      assumesCallN D S K c k Γ w₀ τ e = true → CalledW G O P D S N w₀ c := by
  intro k
  induction k with
  | zero =>
    intro Γ τ ctx e T env v M h hE he hw hc hV hT hτ hcT hcE hr
    simp only [assumesCallN] at hr
    obtain ⟨e', T', v', h', he', hr'⟩ :=
      passed_of_goesW hO hty hS hP.data hct h env v hE he M hw hc hV N _ hN hT K hK _ hr
    dsimp only at hr'
    split at hr'
    · next p b =>
      cases h' with
      | assume htp _ =>
        rw [fevalA] at he'
        ok_split he'
        rename_i x hx
        rw [hτ p] at hr'
        exact called_of_reachesW hO hty hS hP hct (hcT p _ htp) _ _ hE₀ (hcE p _ (eval_bool_ok hx)) M₀ hw₀ hc₀
          hV₀ N w₀ hN hT₀ K hK c hr'
    · next x a b =>
      cases h' with
      | letIn _ _ ha _ =>
        rw [fevalA] at he'
        ok_split he'
        rename_i u hu'
        rw [hτ a] at hr'
        exact called_of_reachesW hO hty hS hP hct (hcT a _ ha) _ _ hE₀ (hcE a _ hu') M₀ hw₀ hc₀
          hV₀ N w₀ hN hT₀ K hK c hr'
    · cases hr'
  | succ k ih =>
    intro Γ τ ctx e T env v M h hE he hw hc hV hT hτ hcT hcE hr
    simp only [assumesCallN] at hr
    obtain ⟨e', T', v', h', he', hr'⟩ :=
      passed_of_goesW hO hty hS hP.data hct h env v hE he M hw hc hV N _ hN hT K hK _ hr
    dsimp only at hr'
    split at hr'
    · next p b =>
      cases h' with
      | assume htp _ =>
        rw [fevalA] at he'
        ok_split he'
        rename_i x hx
        rw [hτ p] at hr'
        exact called_of_reachesW hO hty hS hP hct (hcT p _ htp) _ _ hE₀ (hcE p _ (eval_bool_ok hx)) M₀ hw₀ hc₀
          hV₀ N w₀ hN hT₀ K hK c hr'
    · next x a b =>
      cases h' with
      | @letIn _ _ _ _ T0 _ hx hu ha hb =>
        have hlet := he'
        rw [fevalA] at he'
        ok_split he'
        rename_i u hu'
        rw [Bool.or_eq_true] at hr'
        rcases hr' with hr' | hr'
        · rw [hτ a] at hr'
          exact called_of_reachesW hO hty hS hP hct (hcT a _ ha) _ _ hE₀ (hcE a _ hu') M₀ hw₀ hc₀
            hV₀ N w₀ hN hT₀ K hK c hr'
        · obtain ⟨huT, huM⟩ := ev hO hty hS hP.data hct ha env u hE hu'
          obtain ⟨hw', hc', hV'⟩ := letIn_model hS hx huT hw hc hV (huM M hw hc hV)
          have hsub : ∀ q, substSmt [(nm x, trT D T0, tr D S Γ a)] (tr D S ((x, T0) :: Γ) q) =
              tr D S Γ (.Let x a q) := fun q => by simp only [tr, tyE_eq ha]
          have hT' : Through D S ((x, T0) :: Γ) (fun t => w₀ (τ (substSmt [(nm x, trT D T0, tr D S Γ a)] t))) N
              (setConsts M (bindingValues M [(nm x, trT D T0, tr D S Γ a)])) := by
            intro e U' he''
            have h1 := hT _ _ (HasTy.letIn hx hu ha he'')
            rw [eval_tr_let hu ha he''] at h1
            simp only [hsub]
            exact h1
          rw [tyE_eq ha] at hr'
          refine ih (ctx := fun q => ctx (.Let x a q)) hb (envTy_bind hE huT) he' hw' hc' hV' hT' ?_ ?_ ?_ hr'
          · intro q; simp only [hsub]; exact hτ _
          · intro q U hq; exact hcT _ _ (HasTy.letIn hx hu ha hq)
          · intro q u' hq
            refine hcE _ _ ?_
            rw [fevalA, hu']
            exact hq
    · cases hr'

/-- The calls that the conditions of the assumptions of an expression reach give values, where the
expression has a value. -/
theorem called_of_assumesCall [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {n : Int}
    (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) {env : Env}
    {v : Value} (hE : EnvTy D Γ env) (he : feval G O P n env e = .Ok v) {M : SmtModel} (hw : model_wf M)
    (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M) {N : SmtModel} {w : SmtTerm → SmtTerm}
    (hN : model_wf N) (hT : Through D S Γ w N M) {K : List (SmtTerm × Bool)} (hK : KSound N K) {c : SmtTerm}
    (hr : assumesCall D S Γ w K c e = true) : CalledW G O P D S N w c :=
  called_of_assumesCallN hO hty hS hP hct hE hw hc hV hN hT hK 1000 (ctx := fun q => q) h hE he hw hc hV hT
    (fun _ => rfl) (fun _ _ h => h) (fun _ _ h => h) hr

/-- The assumptions that a call goes through hold: where a call of a function of `S` gives a
value, the term of each assumption that the evaluation of its body goes through, through `w`, is
true, with the models of `called_of_call`. -/
theorem assumed_of_call [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} {a : Bool} {ws : List (Id × Expr)} {body : Expr} (hbody : BodyOk G O P D a s ws body)
    (hbty : HasTy D S s.params body s.ret)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {n : Int} {v : Value}
    (hcall : fcall G O P n s.name [] [] vs = .Ok v) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M)
    (hV : ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
      VarsOk D s.params (Env.Env (bind_types [] [] []) bs) M)
    {N : SmtModel} {w : SmtTerm → SmtTerm} (hN : model_wf N) (hT : Through D S s.params w N M)
    {K : List (SmtTerm × Bool)} (hK : KSound N K) {φ : SmtTerm}
    (hr : assumesW D S s.params w K φ body = true) :
    ∃ bs m, bind_all (s.params.map Prod.fst) vs = .Ok bs ∧
      AHolds G O P D S m s.params (Env.Env (bind_types [] [] []) bs) w N φ := by
  obtain ⟨bs, m, _w, hbs, hE, hcall, -⟩ := hbody.run hvs hcall
  exact ⟨bs, m, hbs, holds_of_assumesW hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hE
    hcall M hw (hc m) (hV bs hbs) N w hN hT K hK φ hr⟩

/-- The calls in the conditions of the assumptions that a call goes through give values, with the
models of `called_of_call`. -/
theorem condCalled_of_call [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} {a : Bool} {ws : List (Id × Expr)} {body : Expr} (hbody : BodyOk G O P D a s ws body)
    (hbty : HasTy D S s.params body s.ret)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {n : Int} {v : Value}
    (hcall : fcall G O P n s.name [] [] vs = .Ok v) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M)
    (hV : ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
      VarsOk D s.params (Env.Env (bind_types [] [] []) bs) M)
    {N : SmtModel} {w : SmtTerm → SmtTerm} (hN : model_wf N) (hT : Through D S s.params w N M)
    {K : List (SmtTerm × Bool)} (hK : KSound N K) {c : SmtTerm}
    (hr : assumesCall D S s.params w K c body = true) :
    CalledW G O P D S N w c := by
  obtain ⟨bs, m, _w, hbs, hE, hcall, -⟩ := hbody.run hvs hcall
  exact called_of_assumesCall hO hty hS hP (call_ty' hO hty hS hP m) hbty hE hcall hw
    (hc m) (hV bs hbs) hN hT hK hr

end Assumed

end Inox.Bridge
