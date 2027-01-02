/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.ClosedChecks
public import Inox.BagInput.GuardedObligations
public import Inox.BagInput.GuardedSoundNA
public import Inox.BagInput.AdmittedOfCollsNA
public import Inox.Joined.NoAsmAlike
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

Where the bodies of the lambdas that the oracle lists come to no assumption, so do those of the closures that the
semantics admits (`admissible_na`): an admissible closure matches one that checks, whose body is pure or listed, and
matching keeps what comes to no assumption (`asmsOk_pair`). So what `Ask.admitted` of a program asks, `Ask.collsNA` of any
program that compares values alike asks (`collsNA_of_admitted`), and the semantics admits closures as `Ask.collsNA`
asks (`admitsCaptured_collsNA`, `admitsBags_collsNA`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Joined Inox.QEquiv

/-! ## Bodies that come to no assumption -/

/-- An expression that comes to no assumption comes to none. -/
theorem asmsOk_of_not_assumed : ∀ s, ∀ e : Expr, sizeOf e < s → (∀ p, ¬Assumed p e) → AsmsOk (fun _ => False) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs hn
    cases e
    case PropAssume p b => exact absurd .here (hn p)
    case Let x v b =>
      unfold AsmsOk
      simp at hs
      exact ⟨ih v (by omega) fun p h => hn p (.letA h), ih b (by omega) fun p h => hn p (.letB h)⟩
    case Lambda ps b =>
      unfold AsmsOk
      simp at hs
      exact ih b (by omega) fun p h => hn p (.lam h)
    all_goals
      unfold AsmsOk
      intro a ha
      exact ih a (by have := sizeOf_valKid ha; omega) fun p h => hn p (.kid ha h)

theorem forall₂_mem_rel_left {R : Expr → Expr → Prop} {a : Expr} :
    ∀ {es fs : List Expr}, List.Forall₂ R es fs → a ∈ es → ∃ b ∈ fs, R a b
  | _, _, .nil, h => by cases h
  | _, _, .cons hr t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, r⟩ := forall₂_mem_rel_left t h
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

/-- What the first of two matching expressions assumes, the second assumes something of (`assumed_pair`, the other
way). -/
theorem assumed_pair_left {ta tb : List TypeBinding} {p e : Expr} (h : Assumed p e) :
    ∀ {rho ps : List IdPair} {f : Expr}, pair_expr ta tb rho e f = some ps → ∃ q, Assumed q f := by
  induction h with
  | here =>
    intro rho ps f h
    cases f <;> unfold pair_expr at h <;> try exact (by cases h)
    exact ⟨_, .here⟩
  | kid ha _ ih =>
    intro rho ps f h
    obtain ⟨b, hb, qs, hq, -⟩ := forall₂_mem_rel_left (pair_valKids h) ha
    obtain ⟨q, h1⟩ := ih hq
    exact ⟨q, .kid hb h1⟩
  | letA _ ih =>
    intro rho ps f h
    obtain ⟨y', a', c', xs, ys, rfl, h1, -, -⟩ := pair_let_inv h
    obtain ⟨q, h1⟩ := ih h1
    exact ⟨q, .letA h1⟩
  | letB _ ih =>
    intro rho ps f h
    obtain ⟨y', a', c', xs, ys, rfl, -, h2, -⟩ := pair_let_inv h
    obtain ⟨q, h2⟩ := ih h2
    exact ⟨q, .letB h2⟩
  | lam _ ih =>
    intro rho ps f h
    cases f <;> unfold pair_expr at h <;> try exact (by cases h)
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 h
    obtain ⟨q, h2⟩ := ih h2
    exact ⟨q, .lam h2⟩

/-- An expression that matches one that comes to no assumption comes to none. -/
theorem asmsOk_pair {ta tb : List TypeBinding} {rho ps : List IdPair} {e f : Expr}
    (h : pair_expr ta tb rho e f = some ps) (hf : AsmsOk (fun _ => False) f) : AsmsOk (fun _ => False) e :=
  asmsOk_of_not_assumed _ e (Nat.lt_succ_self _) fun _ hp =>
    let ⟨_, hq⟩ := assumed_pair_left hp h
    not_assumed_of_asmsOk hq hf

open Classical in
/-- **An admissible closure at a type of functions has a body that comes to no assumption**, where the bodies of the
lambdas `L` come to none: it is equivalent to a closure that checks, whose body is pure or one of `L`, and matching
keeps this (`asmsOk_pair`). -/
theorem admissible_na {O : Oracle} {P : Program} {L : List LambdaEntry}
    (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → AsmsOk (fun _ => False) b)
    {T : Ty} {ts : List Ty} {u : Ty} (hT : erase T = .FunctionType ts u) {ps : List Param} {b : Expr} {env : Env}
    (h : admissible O P L T (.ClosureV ps b env) = true) : AsmsOk (fun _ => False) b := by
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
      rcases hc with ⟨⟨⟨hpu, -⟩, -⟩, -⟩ | ⟨ctx, hc⟩
      · exact asmsOk_pair h2 (asmsOk_of_pure _ c (Nat.lt_succ_self _) hpu)
      · exact asmsOk_pair h2 (hL _ _ _ hc.1.1.1.1)
    · cases hE
  | _ => unfold equiv_value at hE; cases hE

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
equality of values of `P`, where the bodies of the lambdas that the oracle lists for `P` come to no assumption. -/
theorem collsNA_of_admitted (hO : O.SoundRest)
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true → AsmsOk (fun _ => False) b)
    (hEq : EqAlike O P P0) (hc : pCs P = pCs P0) (hs : pSs P = pSs P0) :
    ∀ T v, Ask.admitted O P T v → Ask.collsNA O P0 T v := by
  have hpure : ∀ {ts u ps b env}, admissible O P (O.lambdas P) (.FunctionType ts u) (.ClosureV ps b env) = true →
      CloNA (.ClosureV ps b env) := fun {ts u ps b env} h => by
    have hT : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := rfl
    exact admissible_na hL hT h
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
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true → AsmsOk (fun _ => False) b)
    (hEq : EqAlike O P P0) (hc : pCs P = pCs P0) (hs : pSs P = pSs P0) :
    AdmitsCaptured (Ask.collsNA O P0) O P :=
  ⟨fun hO' _ _ h => tcva_mono (collsNA_of_admitted hO hL hEq hc hs) (AdmitsCaptured.tcv hO' h),
    fun hT h => collsNA_of_admitted hO hL hEq hc hs _ _ (AdmitsCaptured.ask hT h)⟩

/-- The bags that `Ask.admitted` asks for, `Ask.collsNA` asks for. -/
theorem admitsBags_collsNA (hO : O.SoundRest)
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas P) = true → AsmsOk (fun _ => False) b)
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
    (hs : R.sorts = R'.sorts) (hL : O.LamsNA R) (hsne : sortsNoEq R = true) :
    ∀ T v, Ask.admitted O R.program T v → Ask.collsNA O (standInProgram R') T v :=
  collsNA_of_admitted hO hL
    (eqAlike_inputs hO hsne (pCs_program _) (pSs_program _) ((pCs_standInProgram _).trans hc.symm)
      ((pSs_standInProgram _).trans hs.symm))
    ((pCs_program _).trans (hc.trans (pCs_standInProgram _).symm))
    ((pSs_program _).trans (hs.trans (pSs_standInProgram _).symm))

/-- **The semantics admits, in the program of an input, closures as `Ask.collsNA` of the program of the stand-ins
asks**, where the bodies of the lambdas that the oracle lists come to no assumption and no sort has an equality of its own. -/
theorem admitsCaptured_collsNA_input (hO : O.SoundRest) {R R' : InputRead} [AdmitsCaptured (.admitted O R.program) O R.program]
    (hc : R.ctors = R'.ctors) (hs : R.sorts = R'.sorts) (hL : O.LamsNA R) (hsne : sortsNoEq R = true) :
    AdmitsCaptured (Ask.collsNA O (standInProgram R')) O R.program :=
  ⟨fun hO' _ _ h => tcva_mono (collsNA_of_admitted_input hO hc hs hL hsne) (AdmitsCaptured.tcv hO' h),
    fun hT h => collsNA_of_admitted_input hO hc hs hL hsne _ _ (AdmitsCaptured.ask hT h)⟩

/-- `admitsBags_collsNA` for the program of an input. -/
theorem admitsBags_collsNA_input (hO : O.SoundRest) {R R' : InputRead} (hc : R.ctors = R'.ctors)
    (hs : R.sorts = R'.sorts) (hL : O.LamsNA R) (hsne : sortsNoEq R = true) :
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
