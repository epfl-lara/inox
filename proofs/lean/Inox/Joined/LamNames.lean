/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ApplyAdmitted
public import Inox.Joined.ClassClo
public import Inox.Joined.FreeVars
public import Inox.Joined.Names
public import Inox.Joined.SimpSame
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
# The lambdas of the input that the query names by one constant

The query of the encoder has the terms of the input once simplified, so one constant of it may name
several lambdas of the input: those that are the same up to the names of the variables that they bind,
and those whose bodies the simplifications of the input make the same (`lamAlike`), as `x + 0` and `x`.
The closures of two such lambdas in one environment are of one class at the type of the dispatcher of
the constant (`lamAlike_csame`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The type that the body of the lambda `c` of the link gives a variable `x` that it captures: the
integers, or the type that `Link.lt` gives it, or, for a function value, which `Link.capG`
reads at a graph, the function type of its graph, whatever its parameters and result are. Without quotients,
`Link.lt` gives types of arguments of function values only (`Link.argN`). -/
def Link.laTy (L : Link) (R : InputRead) (c x : Id) : Option Ty :=
  match L.capG R c x with
  | none => match L.lt.lookup (c, x) with
    | some T => if L.capTy R T && (L.quots.isSome || L.argN R T) then some T else none
    | none => some .IntegerType
  | some g => match L.appTy R g with
    | some (.FunctionType Ts U) => some (.FunctionType Ts U)
    | _ => none

/-- The types that the body of the lambda `c` gives the variables `as` that it captures. -/
def Link.laCtx (L : Link) (R : InputRead) (c : Id) (as : List (Id × Id)) : List (Id × Ty) :=
  as.map fun p => (p.1, (L.laTy R c p.1).getD .IntegerType)

/-- The types of the variables of the body of the lambda `ps ↦ b`, whose parameters are of the types `Ts`,
in the context `Γ`: those of its parameters, and those of the variables that it captures. -/
def freeTys (Γ : List (Id × Ty)) (Ts : List Ty) (ps : List Param) (b : Expr) : List (Id × Ty) :=
  (param_ids ps).zip Ts ++ Γ.filter fun p => occurs_free p.1 (.Lambda ps b)

/-- The bodies that the simplifications of the input make of that of the lambda `ps ↦ b`, whose parameters
are of the types `Ts`, in the context `Γ`: those whose variables the lambda has. -/
def lamForms (R : InputRead) (Γ : List (Id × Ty)) (Ts : List Ty) (ps : List Param) (b : Expr) : List Expr :=
  (sameBodies R (freeTys Γ Ts ps b) (ctorFacts R.ctors (freeTys Γ Ts ps b)) ps b).filter fun c =>
    (fvE (.Lambda ps c)).all fun x => occurs_free x (.Lambda ps b)

/-- The bodies of the lambdas `p` and `q`, of parameters of the types `Ts`, in the context `Γ`, are the same once
simplified, up to the names of the variables that they bind. -/
def simpAlike (R : InputRead) (Γ : List (Id × Ty)) (Ts : List Ty) (p q : List Param × Expr) : Bool :=
  (lamForms R Γ Ts p.1 p.2).any fun c =>
    (lamForms R Γ Ts q.1 q.2).any fun d => Inox.Alpha.lamAlpha p.1 c q.1 d

/-- The lambdas `p` and `q` are the same up to the names of the variables that they bind, or once
simplified, where the results are of a type that `resOkB` takes. -/
def LamAlike [ByResults] (R : InputRead) (Γ : List (Id × Ty)) (Ts : List Ty) (U : Ty) (p q : List Param × Expr) : Prop :=
  Inox.Alpha.lamAlpha p.1 p.2 q.1 q.2 = true ∨ simpAlike R Γ Ts p q = true ∧ resOkB R U = true

/-- A lambda of `Link.lr` is that of its constant up to the names of the variables that they bind, or once
simplified, and captures the variables of `Link.la`, as that of the constant does. -/
def lrNamed (R : InputRead) (L : Link) : Id × List Param × Expr → Bool
  | (c, ps, b) => match L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c) with
    | some (ps0, b0, h) => (Inox.Alpha.lamAlpha ps b ps0 b0 || match L.appTy R h with
        | some (.FunctionType Ts _) =>
          simpAlike R (L.laCtx R c ((L.la.lookup c).getD [])) Ts (ps, b) (ps0, b0)
        | _ => false) &&
      ((L.la.lookup c).getD []).all fun p => occurs_free p.1 (.Lambda ps0 b0)
    | none => false

/-! The names of the lambdas don't depend on the interpretations of the uninterpreted functions. -/

theorem sameBodies_interps (R : InputRead) (is : List Interpretation) (Γ : List (Id × Ty))
    (Fs : List Inox.Simplified.Fact) (ps : List Param) (b : Expr) :
    sameBodies { R with interps := is } Γ Fs ps b = sameBodies R Γ Fs ps b := by
  have h : bothStep { R with interps := is } Γ Fs = bothStep R Γ Fs := rfl
  have h' : asmsInvsFixed ({ R with interps := is } : InputRead).program = asmsInvsFixed R.program := rfl
  simp only [sameBodies, simpBodies, lamBodySteps_interps, h, h']

theorem simpAlike_interps (R : InputRead) (is : List Interpretation) :
    simpAlike { R with interps := is } = simpAlike R := by
  funext Γ Ts p q
  simp only [simpAlike, lamForms, sameBodies_interps]

section
variable [ByResults] {O : Oracle} {P : Program}

omit [ByResults] in
theorem tcvl_forall₂ : ∀ {Ts : List Ty} {xs : List Value},
    TCVL O P (erase_all Ts) xs → List.Forall₂ (fun v T => TCV O P (erase T) v) xs Ts
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by cases h with | cons h hs => exact .cons h (tcvl_forall₂ hs)

omit [ByResults] in
/-- The variables that values are bound to have the types of these. -/
theorem bind_tys {R : Value → Ty → Prop} {x : Id} : ∀ {is : List Id} {Ts : List Ty} {xs : List Value}
    {bx : List Binding}, List.Forall₂ R xs Ts → bind_all is xs = .Ok bx →
    ∀ vars, (∃ T v, ibVarTy (is.zip Ts) x = some T ∧ lookup_var (append_env bx vars) x = .Ok v ∧
      R v T) ∨ ibVarTy (is.zip Ts) x = none ∧ x ∉ is := by
  intro is
  induction is with
  | nil => intros; exact .inr ⟨rfl, by simp⟩
  | cons i is ih =>
    intro Ts xs bx hf hb vars
    cases hf with
    | nil => simp [bind_all] at hb
    | @cons v T xs Ts h hf =>
      simp only [bind_all] at hb
      split at hb <;> cases hb
      next bs hbs =>
      by_cases hxi : x = i
      · subst hxi
        exact .inl ⟨T, v, by simp [ibVarTy], by simp [append_env, lookup_var], h⟩
      · rcases ih hf hbs vars with ⟨T', v', h1, h2, h3⟩ | ⟨h1, h2⟩
        · refine .inl ⟨T', v', by simp [ibVarTy, hxi, h1], ?_, h3⟩
          simp [append_env, lookup_var, hxi, h2]
        · exact .inr ⟨by simp [ibVarTy, hxi, h1], by simp [hxi, h2]⟩

omit [ByResults] in
/-- The variables of the body of a lambda have values of their types, over an environment of values of
the types of the context. -/
theorem freeTys_ctxH {Γ : List (Id × Ty)} {Ts : List Ty} {ps : List Param} {b : Expr} {vs : List Binding}
    (hΓ : ∀ x T, ibVarTy Γ x = some T → ∃ v, lookup_var vs x = .Ok v ∧ TCW O P (erase T) v)
    {xs : List Value} (hxs : TCVL O P (erase_all Ts) xs) {bx : List Binding}
    (hb : bind_all (param_ids ps) xs = .Ok bx) :
    CtxH O P (freeTys Γ Ts ps b) (.Env []
      (append_env bx (sort_bindings (trim_vars (.Lambda ps b) [] vs)))) := by
  refine ⟨_, rfl, fun x T hx => ?_⟩
  rw [freeTys, ibVarTy_append] at hx
  rcases bind_tys (tcvl_forall₂ hxs) hb (sort_bindings (trim_vars (.Lambda ps b) [] vs)) with
    ⟨T', v, h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h1] at hx
    cases hx
    exact ⟨v, h2, h3.weak⟩
  · rw [h1, Option.none_or] at hx
    rw [ibVarTy_filter_free] at hx
    split at hx
    swap
    · cases hx
    next hf =>
    obtain ⟨v, hv, hT⟩ := hΓ x T hx
    refine ⟨v, ?_, hT⟩
    rw [lookup_bind_not _ hb h2, Inox.Canon.lookup_sort_trim hf]
    exact hv

variable [Inox.Bridge.FunTyping]

/-- **The closures of two lambdas that one constant of the query names are of one class**, in an
environment of values of the types of the context. -/
theorem lamAlike_csame (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hG : ∀ e, GTSub R.program (R.stepGt e))
    {Γ : List (Id × Ty)} {Ts : List Ty} {U : Ty} {ps ps0 : List Param} {b b0 : Expr}
    (h : LamAlike R Γ Ts U (ps, b) (ps0, b0)) {vs : List Binding}
    (hΓ : ∀ x T, ibVarTy Γ x = some T → ∃ v, lookup_var vs x = .Ok v ∧ TCW O R.program (erase T) v)
    (h1 : SelfT O R.program (erase (.FunctionType Ts U)) (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))))
    (h0 : SelfT O R.program (erase (.FunctionType Ts U))
      (.ClosureV ps0 b0 (capture (.Env [] vs) (.Lambda ps0 b0)))) :
    CSame O R.program (erase (.FunctionType Ts U))
      (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b)))
      (.ClosureV ps0 b0 (capture (.Env [] vs) (.Lambda ps0 b0))) := by
  rcases h with h | h
  · exact .step ⟨h1, h0, .inr (Inox.Alpha.lamAlpha_ev h fun x h1 h0 =>
      (Inox.Canon.lookup_sort_trim h1 vs).trans (Inox.Canon.lookup_sort_trim h0 vs).symm)⟩
  · obtain ⟨h, hU⟩ := h
    simp only [simpAlike, List.any_eq_true] at h
    obtain ⟨c, hc, d, hd, ha⟩ := h
    simp only [lamForms, List.mem_filter, List.all_eq_true] at hc hd
    refine csame_of_bodies hO hTW hG (resOkB_spec hU) hc.1 hd.1 h1 h0
      (fun xs hx bx hb => freeTys_ctxH hΓ hx hb) (fun xs hx bx hb => freeTys_ctxH hΓ hx hb)
      (fun xs hx bx hb As m => ctorFacts_hold m (freeTys_ctxH hΓ hx hb))
      (fun xs hx bx hb As m => ctorFacts_hold m (freeTys_ctxH hΓ hx hb))
      (Inox.Alpha.lamAlpha_ev ha fun x h1 h0 =>
        (Inox.Canon.lookup_sort_trim (hc.2 x (fvE_sound _ h1)) vs).trans
          (Inox.Canon.lookup_sort_trim (hd.2 x (fvE_sound _ h0)) vs).symm)

omit [Inox.Bridge.FunTyping] in
/-- The variables of a context have values of their types where those of one class do. -/
theorem envSame_vals {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a) (h : EnvSame O P Γ vs1 vs2) :
    ∀ x T, ibVarTy Γ x = some T → ∃ v, lookup_var vs1 x = .Ok v ∧ TCW O P (erase T) v := by
  intro x T hx
  rcases h x T hx with ⟨a, a', h1, -, h3⟩ | ⟨h1, -⟩
  · exact ⟨a, h1, (csame_self h3).1.1.weak⟩
  · obtain ⟨v, hv⟩ := hb _ (ibVarTy_pair hx)
    rw [h1] at hv
    cases hv

end

end Inox.Joined
