/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamHasType
public import Inox.Joined.TcvOfOpen
public import Inox.Joined.KnownTy
public import Inox.Joined.NoAsmTyped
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
# The types of closures for the semantics, by the results of their applications
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The value `v` is of the type `T` as Inox types it, in every environment of variables. -/
def TypedV (O : Oracle) (P : Program) (T : Ty) (v : Value) : Prop :=
  ∀ E : List Binding, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true

/-- A closure that type checks is of the type of its values as Inox types it, where its applications to
values of the types of the parameters, as Inox may type them, have values of the type of the result: also under total
functions, where Inox asks for these. The parameters and the results are of types whose values
evaluation tells apart (`congTy`). -/
theorem typed_lam_res {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) (hN : O.NoOpaque P ∨ AdmitsTypedAt O P Ts U (.ClosureV ps b e))
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts)
    (hE2 : erase U = U) (hc1 : congTys (pCs P) (pSs P) Ts = true)
    (hc2 : congTy (pCs P) (pSs P) U = true)
    (hval : ∀ qa, O.ConsistentC qa → ∀ E vs, TCVL O P Ts vs → (∀ x ∈ vs, O.AdmitNeed P x) →
      openAns O (.have_types P (.Env [] E) vs Ts) = true →
      ∃ (n : Int) (r : Value), apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r ∧ TypedV O P U r) :
    TypedV O P (.FunctionType Ts U) (.ClosureV ps b e) := by
  intro E
  have hV : ∀ E vs, openAns O (.have_types P (.Env [] E) vs Ts) = true → TCVL O P Ts vs :=
    fun _ _ hv => hE1 ▸ tcvl_of_open hO hTW (hE1.symm ▸ hTs) hv
  have hV' : ∀ E vs, openAns O (.have_types P (.Env [] E) vs Ts) = true → ∀ x ∈ vs, O.AdmitNeed P x :=
    fun _ _ hv => admitNeed_of_types hO hTW (fun T hT => by
      rw [erased_mem hE1 hT]; exact tcvTys_all.mp hTs T hT) hv
  refine typed_of_tcv_res hO hTW hTs hE1 hE2 E h hN (fun qa hqa E vs hvs hvN ho n r hr => ?_) (fun E => ?_)
    (congruent_of_congTy hO hTW h hTs hE1 hc1 hc2)
  · obtain ⟨m, r', hr', ht⟩ := hval qa hqa E vs hvs hvN ho
    have h1 := (Inox.BridgeWith.apply_mono_all hO (le_max_left n m) _ _).ok hr
    have h2 := (Inox.BridgeWith.apply_mono_all hO (le_max_right n m) _ _).ok hr'
    rw [h1] at h2
    cases h2
    exact ht E
  refine hTW.step fun qa hqa => ?_
  have key : ∀ vs, qa (.have_types P (.Env [] E) vs Ts) = false ∨
      ∃ (fuel : Int) (r : Value), apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r := fun vs => by
    cases hv : qa (.have_types P (.Env [] E) vs Ts)
    · exact .inl rfl
    · obtain ⟨m, r, hr, -⟩ := hval qa hqa E vs (hV E vs (openAns_of hqa hv))
        (hV' E vs (openAns_of hqa hv)) (openAns_of hqa hv)
      exact .inr ⟨m, r, hr⟩
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  cases ft with
  | PartialFunctions => simp only [Oracle.rhsWith]
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    exact key

end Inox.Joined
