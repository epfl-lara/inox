/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.ClosedChecks
public import Inox.BagInput.GuardedObligations
public import Inox.BagInput.GuardedSoundNA
public import Inox.BagInput.AdmittedOfCollsNA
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
# What the semantics admits, `Ask.collsNA` asks

Where the lambdas that the oracle lists have pure bodies, the closures that the semantics admits have pure bodies
(`admissible_pure`), which come to no assumption. So what `Ask.admitted` of a program asks, `Ask.collsNA` of any
program that compares values alike asks (`collsNA_of_admitted`), and the semantics admits closures as `Ask.collsNA`
asks (`admitsCaptured_collsNA`, `admitsBags_collsNA`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Joined Inox.QEquiv

open Classical in
/-- **An admissible closure at a type of functions has a pure body**, where the bodies of the lambdas `L` are pure:
it is equivalent to a closure that checks, whose body is pure or one of `L`, and matching keeps purity
(`pure_pair`). -/
theorem admissible_pure {O : Oracle} (hO : O.SoundRest) {P : Program} {L : List LambdaEntry}
    (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → pure_expr (program_sorts P) b = true)
    {T : Ty} {ts : List Ty} {u : Ty} (hT : erase T = .FunctionType ts u) {ps : List Param} {b : Expr} {env : Env}
    (h : admissible O P L T (.ClosureV ps b env) = true) : pure_expr (program_sorts P) b = true := by
  obtain ⟨tys, vars⟩ := env
  unfold admissible at h
  replace h := of_decide_eq_true h
  obtain ⟨w, gt, h⟩ := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hE, -, hc⟩ := h
  rw [hT] at hc
  cases w with
  | ClosureV qs c env =>
    obtain ⟨tys2, vars2⟩ := env
    unfold equiv_value at hE
    dsimp only at hE
    split at hE
    · next pairs hp =>
      obtain ⟨-, ys, h2⟩ := join_some hp
      simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨-, hc⟩ := hc
      rcases hc with ⟨⟨⟨hpu, -⟩, hn⟩, -⟩ | ⟨ctx, hc⟩
      · cases tys2 with
        | cons _ _ => simp [no_type_bindings] at hn
        | nil => exact pure_pair (declPair_env hO rfl) _ b (Nat.lt_succ_self _) _ _ _ h2 hpu
      · exact pure_pair (declPair_env hO hc.1.1.2) _ b (Nat.lt_succ_self _) _ _ _ h2 (hL _ _ _ hc.1.1.1.1)
    · cases hE
  | _ => unfold equiv_value at hE; cases hE

section
variable {O : Oracle} {P P0 : Program}

/-- **What `Ask.admitted` asks, `Ask.collsNA` asks**, of a program with the constructors, the sorts and the
equality of values of `P`, where the lambdas that the oracle lists for `P` have pure bodies. -/
theorem collsNA_of_admitted (hO : O.SoundRest)
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true → pure_expr (program_sorts P) b = true)
    (hEq : EqAlike O P P0) (hc : pCs P = pCs P0) (hs : pSs P = pSs P0) :
    ∀ T v, Ask.admitted O P T v → Ask.collsNA O P0 T v := by
  have hpure : ∀ {ts u ps b env}, admissible O P (O.lambdas P) (.FunctionType ts u) (.ClosureV ps b env) = true →
      CloNA (.ClosureV ps b env) := fun {ts u ps b env} h => by
    have hT : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := rfl
    exact asmsOk_of_pure _ b (Nat.lt_succ_self _) (admissible_pure hO hL hT h)
  intro T v h
  cases T
  case FunctionType ts u =>
    cases v
    case ClosureV ps b env => exact hpure (admissible_of_admitted h)
    all_goals trivial
  case «PiType» qs u =>
    intro Ts e
    subst e
    cases v
    case ClosureV ps b env => exact hpure ((opaqueAsk_opaqueTy.1 h).1)
    all_goals trivial
  case SetType T => exact Ask.colls_of_admitted_alike hO hEq hc hs (T := .SetType T) h
  case BagType T => exact Ask.colls_of_admitted_alike hO hEq hc hs (T := .BagType T) h
  case MapType K V => exact Ask.colls_of_admitted_alike hO hEq hc hs (T := .MapType K V) h
  all_goals trivial

/-- **The semantics admits closures as `Ask.collsNA` asks**: what it admits is of `Ask.admitted`, which asks less
(`collsNA_of_admitted`). -/
theorem admitsCaptured_collsNA [AdmitsCaptured (.admitted O P) O P] (hO : O.SoundRest)
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true → pure_expr (program_sorts P) b = true)
    (hEq : EqAlike O P P0) (hc : pCs P = pCs P0) (hs : pSs P = pSs P0) :
    AdmitsCaptured (Ask.collsNA O P0) O P :=
  ⟨fun hO' _ _ h => tcva_mono (collsNA_of_admitted hO hL hEq hc hs) (AdmitsCaptured.tcv hO' h),
    fun hT h => collsNA_of_admitted hO hL hEq hc hs _ _ (AdmitsCaptured.ask hT h)⟩

/-- The bags that `Ask.admitted` asks for, `Ask.collsNA` asks for. -/
theorem admitsBags_collsNA (hO : O.SoundRest)
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true → pure_expr (program_sorts P) b = true)
    (hEq : EqAlike O P P0) (hc : pCs P = pCs P0) (hs : pSs P = pSs P0) :
    AdmitsBags (Ask.collsNA O P0) O P :=
  ⟨fun h1 h2 h3 => collsNA_of_admitted hO hL hEq hc hs _ _ (AdmitsBags.bag (A := .admitted O P) h1 h2 h3)⟩

end

/-! ## The programs of inputs -/

section
variable {O : Oracle}

/-- `collsNA_of_admitted` for the program of an input and the program of the stand-ins of an input with its
constructors and sorts, where no sort has an equality of its own. -/
theorem collsNA_of_admitted_input (hO : O.SoundRest) {R R' : InputRead} (hc : R.ctors = R'.ctors)
    (hs : R.sorts = R'.sorts) (hL : O.LamsPure R) (hsne : sortsNoEq R = true) :
    ∀ T v, Ask.admitted O R.program T v → Ask.collsNA O (standInProgram R') T v :=
  collsNA_of_admitted hO hL
    (eqAlike_inputs hO hsne (pCs_program _) (pSs_program _) ((pCs_standInProgram _).trans hc.symm)
      ((pSs_standInProgram _).trans hs.symm))
    ((pCs_program _).trans (hc.trans (pCs_standInProgram _).symm))
    ((pSs_program _).trans (hs.trans (pSs_standInProgram _).symm))

/-- **The semantics admits, in the program of an input, closures as `Ask.collsNA` of the program of the stand-ins
asks**, where the lambdas that the oracle lists are pure and no sort has an equality of its own. -/
theorem admitsCaptured_collsNA_input (hO : O.SoundRest) {R R' : InputRead} [AdmitsCaptured (.admitted O R.program) O R.program]
    (hc : R.ctors = R'.ctors) (hs : R.sorts = R'.sorts) (hL : O.LamsPure R) (hsne : sortsNoEq R = true) :
    AdmitsCaptured (Ask.collsNA O (standInProgram R')) O R.program :=
  ⟨fun hO' _ _ h => tcva_mono (collsNA_of_admitted_input hO hc hs hL hsne) (AdmitsCaptured.tcv hO' h),
    fun hT h => collsNA_of_admitted_input hO hc hs hL hsne _ _ (AdmitsCaptured.ask hT h)⟩

/-- `admitsBags_collsNA` for the program of an input. -/
theorem admitsBags_collsNA_input (hO : O.SoundRest) {R R' : InputRead} (hc : R.ctors = R'.ctors)
    (hs : R.sorts = R'.sorts) (hL : O.LamsPure R) (hsne : sortsNoEq R = true) :
    AdmitsBags (Ask.collsNA O (standInProgram R')) O R.program :=
  ⟨fun h1 h2 h3 => collsNA_of_admitted_input hO hc hs hL hsne _ _ (AdmitsBags.bag (A := .admitted O R.program) h1 h2 h3)⟩

/-- **The arguments of a guarded function, as `Ask.collsNA` of the program of the stand-ins asks in the program of
the input, are admitted** (`tcvl_guarded_admitted`). This is `guardTransfer_parts`'s `hAg` at `Ask.collsNA`. -/
theorem tcvl_guarded_admitted_input (hO : O.SoundRest) {C : Input.Coverage} {R0 Re : InputRead}
    {is : List Interpretation} {f : Id} {T : Ty} (hT : unintTyOf R0 f = some T) (hk : guardCheck C R0 Re f = true)
    {xs : List Value}
    (h : TCVLA (Ask.collsNA O (standInProgram { R0 with interps := is })) ({ R0 with interps := is } : InputRead).program
      (erase_all (paramTys T)) xs) :
    TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program) ({ R0 with interps := is } : InputRead).program
      (erase_all (paramTys T)) xs := by
  rw [← paramTysOf_eq] at h ⊢
  exact tcvl_guarded_admitted hO hk hT (tcvla_prog (sameData_standIn _) h)

end

end Inox.BagInput
