/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ProgramLams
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
# The lambdas whose closures an oracle admits

`Oracle.AdmitsLams` says that an oracle admits the closures of given lambdas of a program that the proofs of
certificates build: those whose captured values have the types of their variables (`CtxTyped`), and whose
bodies type check (`BodyTyped`). An oracle that admits every closure does
(`Oracle.TypingWF.admitsLams`); an oracle that admits fewer closures, as that of an encoded program, needs it
of the lambdas of the input.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The variables that the lambda `Lambda ps b` captures have values in `vs` of the erasures of their
types in `ctx`, in the program `P`, whatever the variables. -/
def CtxTyped (O : Oracle) (P : Program) (ctx : List Param) (ps : List Param) (b : Expr)
    (vs : List Binding) : Prop :=
  ∀ x, occurs_free x (.Lambda ps b) = true → ∃ T w, ctx_type ctx x = some T ∧
    lookup_var vs x = .Ok w ∧ ∀ E, O.has_type P (.Env [] E) w (erase T) = true

/-- The body `b` of the lambda `Lambda ps b` has the erasure of the type `U` in the context `ctx` of the lambda,
where functions are called at some instances whose bodies type check. -/
def BodyTyped (P : Program) (ctx : List Param) (ps : List Param) (b : Expr) (U : Ty) : Prop :=
  ∃ GT, GTOk P GT ∧ tcE (pCs P) (pSs P) GT [] (lamCtx ps (ctxL ctx)) b = some (erase U)

/-- The type check gives an expression one type, whatever instances that `semantics.md` accepts it reads. -/
theorem tcE_unique_gt {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)} (h : GTOk P GT)
    (h' : GTOk P GT') {σ Γ : List (Id × Ty)} {e : Expr} {T T' : Ty}
    (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hT' : tcE (pCs P) (pSs P) GT' σ Γ e = some T') :
    T = T' := by
  have h1 := tcE_mono (instAgree_append GT GT') e Γ T hT
  rw [tcE_mono (instAgree_shadow_gt h h') e Γ T' hT'] at h1
  exact (Option.some.inj h1).symm

/-- A body has one type. -/
theorem BodyTyped.unique {P : Program} {ctx ps : List Param} {b : Expr} {U V : Ty}
    (h : BodyTyped P ctx ps b U) (h' : BodyTyped P ctx ps b V) : erase U = erase V :=
  let ⟨_, g, h⟩ := h
  let ⟨_, g', h'⟩ := h'
  tcE_unique_gt g g' h h'

/-- The oracle admits in `P` the closures of the lambdas `lams`, entries `(ps, b, ctx)` of a
lambda `Lambda ps b` with the types of the variables of its scope (`Inox.Lams.Entry`), that the
proofs build: those whose captured values have the types that `ctx` gives their variables
(`CtxTyped`), wherever such a closure is admissible at a type of function values `Ts → U` with the types of its
parameters and the type of its body (`BodyTyped`), Inox types its applications (`function_has_type`,
`function_terminates`) in every environment without types, and it gives the same values to equal arguments
(`congruent`). -/
def _root_.Inox.Semantics.Oracle.AdmitsLams (O : Oracle) (P : Program)
    (lams : List (List Param × Expr × List Param)) : Prop :=
  ∀ ps b ctx, (ps, b, ctx) ∈ lams → ∀ (vs : List Binding) (Ts : List Ty) (U : Ty),
    CtxTyped O P ctx ps b vs → erase_all (param_types ps) = erase_all Ts → BodyTyped P ctx ps b U →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true →
    (∀ E, O.function_has_type P (.Env [] E) (.ClosureV ps b (.Env [] vs)) (erase_all Ts)
      (erase U) = true) →
    (∀ E, O.function_terminates P (.Env [] E) (.ClosureV ps b (.Env [] vs)) (erase_all Ts) = true) →
    O.congruent P (.ClosureV ps b (.Env [] vs)) = true →
    admitted O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true

/-- An oracle that admits every closure admits those of any lambdas. -/
theorem _root_.Inox.Semantics.Oracle.TypingWF.admitsLams {O : Oracle} {P : Program} (hT : O.TypingWF P)
    (hA : O.AdmitsAll P)
    (lams : List (List Param × Expr × List Param)) : O.AdmitsLams P lams :=
  fun _ _ _ _ _ _ _ _ _ _ h _ _ _ => by rw [hT.admitted hA.noOpaque _ _ _ _ (.inl (.inl hA))]; exact h

theorem _root_.Inox.Semantics.Oracle.AdmitsLams.mono {O : Oracle} {P : Program}
    {lams lams' : List (List Param × Expr × List Param)} (h : O.AdmitsLams P lams')
    (hs : ∀ l ∈ lams, l ∈ lams') : O.AdmitsLams P lams :=
  fun ps b ctx hm => h ps b ctx (hs _ hm)

/-- The variables that the lambda `Lambda ps b` captures have values in `vs` that the oracle
admits at the erasures of their types in `ctx`. -/
def CtxAdm (O : Oracle) (P : Program) (ctx : List Param) (ps : List Param) (b : Expr)
    (vs : List Binding) : Prop :=
  ∀ x, occurs_free x (.Lambda ps b) = true → ∃ T w, ctx_type ctx x = some T ∧
    lookup_var vs x = .Ok w ∧ admissible O P (O.lambdas P) (erase T) w = true

/-- The closures of the lambdas `lams` of `P` whose captured values have the types of their variables, and
are admissible there, are admitted at the types of their parameters and bodies. It holds of the lambdas of an input where its evaluation
keeps closures admissible. -/
def _root_.Inox.Semantics.Oracle.AdmitsTyped (O : Oracle) (P : Program)
    (lams : List (List Param × Expr × List Param)) : Prop :=
  ∀ ps b ctx, (ps, b, ctx) ∈ lams → ∀ (vs : List Binding) (U : Ty), CtxTyped O P ctx ps b vs →
    CtxAdm O P ctx ps b vs → BodyTyped P ctx ps b U →
    admitted O P (.FunctionType (param_types ps) U) (.ClosureV ps b (.Env [] vs)) = true

end Inox.Joined
