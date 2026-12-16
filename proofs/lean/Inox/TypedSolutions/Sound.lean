/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedSolutions.Check
import Inox.SetTypings.Nested

/-!
# Solutions of the query whose values have the types of the input

The script theorems (`no_solution_of_reached` and its variants) are about every value of the
sorts of the query's variables: the typings of the variables, which the source expressions
assume (`((as typing!k T) "free" x)`), are read as `true` (`typingsTrue`). The facts that Inox
asserts of these typings (the clauses tagged `typing holds`, and the unrollings of the types that
they reach) then don't hold of every solution, and the check can't cover them: in a query
`x ∈ s ∧ x ≤ 0` over a set `s` of positive integers, the script reads `s` as a set of integers.

The theorem here (`no_typed_solution_tr`) is about the solutions whose values have the types that
the certificate's input declares (`Typed`), through the refinements of its link with the query:
those of the fields of the constructors, of the results of the functions that no equation
defines, of the applications of the variables of function values, and of the members of the sets
of refined integers. The facts that
follow from the types are then covered by the recognizers of these refinements, as in the
theorem on the input (`Inox.Joined.no_input_solution`), but without the check that the input is
lowered to the query (`linkCheck`). The refinements are a hint: the theorem holds of any, and
says the most of those of the input.
-/

namespace Inox.TypedSolutions
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- The values `vs` of the variables of the query of `r` have the types that the input `R` gives
them through the link `L`: their types in the program with the refinements of the fields of the
input, the refined results of the applications of the variables of function values
(`appRefsOf`, `RaOk`), and members of the predicates of the sets of refined integers
(`setQs`, `SetBsOk`). -/
def Typed (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (extra : List FunDef) (fe : FunctionEquality) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => O.has_type (progT R r L extra fe) (Env.Env [] []) v T = true) vs
      ((varsR r).map Prod.snd) ∧
    ∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
      RaOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L) ∧
      SetBsOk bs (setQs R (varsR r) L)

/-- At the link `L`, the values of the query that have the types of the input (`Typed`) have sets
of refined integers whose members satisfy their predicates (`Inox.SetTypings.SetOk`), in the
environment of `RaOk`. -/
theorem setOk_of_typed {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {extra : List FunDef} {fe : FunctionEquality} {vs : List Value} {bs : List Binding}
    (hT : Typed G O R r L extra fe vs) (hbs : bind_all ((varsR r).map Prod.fst) vs = .Ok bs) :
    Inox.SetTypings.SetOk (Env.Env [] bs) (setQs R (varsR r) L) :=
  (hT.2 bs hbs).2

/-- `Typed`, requiring oracle typing only on variables of non-function types
(`∀ As B, T ≠ .FunctionType As B`). -/
def TypedNF (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (extra : List FunDef) (fe : FunctionEquality) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
      O.has_type (progT R r L extra fe) (Env.Env [] []) v T = true) vs
      ((varsR r).map Prod.snd) ∧
    ∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
      RaOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L) ∧
      SetBsOk bs (setQs R (varsR r) L)

/-- Every `Typed` solution is `TypedNF`. -/
theorem typedNF_of_typed {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {extra : List FunDef} {fe : FunctionEquality} {vs : List Value}
    (hT : Typed G O R r L extra fe vs) : TypedNF G O R r L extra fe vs :=
  ⟨hT.1.imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h, hT.2⟩

/-- At the link `L`, the values of a `TypedNF` solution have sets of refined integers whose
members satisfy their predicates (`Inox.SetTypings.SetOk`). -/
theorem setOk_of_typedNF {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {extra : List FunDef} {fe : FunctionEquality} {vs : List Value} {bs : List Binding}
    (hT : TypedNF G O R r L extra fe vs) (hbs : bind_all ((varsR r).map Prod.fst) vs = .Ok bs) :
    Inox.SetTypings.SetOk (Env.Env [] bs) (setQs R (varsR r) L) :=
  (hT.2 bs hbs).2

/-- `no_typed_solution_tr`, requiring oracle typing only on non-function query variables (`TypedNF`). -/
theorem no_typedNF_solution_tr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) r
      (typedCovered R r L Lc wit)) :
    ∀ vs, TypedNF G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hT hLv hWv => Inox.SetTypings.no_solution_of_reachedTrAtLS_nf sound hO hTW hty hAccept hr hcheck
    htrust hsrc hapart hRf (qs := setQs R (varsR r) L) (fun _ _ _ h => by obtain ⟨_, -, -, h⟩ := setQs_spec h; exact h)
    hG hU (Ls := []) hRr (fun _ => sigsR_app (by rw [Inox.termSteps_fns hr])) hX
    (by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      simp only [lamsCheck, Bool.and_eq_true] at hLc
      exact codesFresh_of_check (foData_of_check hsrc'.1.1.1.1) hLc.2)
    vs (fun _ => hT.1.imp fun _ _ h hnf => hTW.det hO (q := .has_type _ _ _ _) (h hnf))
    (fun bs hbs => (hT.2 bs hbs).1) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun bs hbs q hq => by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      simp only [lamsCheck, Bool.and_eq_true] at hLc
      exact ⟨lamCore_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        (List.all_eq_true.mp hLc.1 _ (ctx_mem_of_env hq)) (hLv bs hbs q hq)
        (lamEnvs_vals hbs (codesFresh_of_check (foData_of_check hsrc'.1.1.1.1) hLc.2).nodup q hq),
        lamCap_of (hLv bs hbs q hq)⟩)
    hWv (fun _ hbs => setOk_of_typedNF hT hbs) fun bs _ => htrustF bs

/-- The query of an accepted certificate in the fragment, read without the hints for function
values, has no solution whose values have the types that the certificate's input `R` gives them
through a link `L` (`Typed`), in the program with the refinements of the fields of the input,
whatever the functions that no equation defines, of their types and with the refined results of
the input (`RrOk`), given that the facts that the check doesn't cover hold (`TrustedFacts`, which
holds where it covers every fact, `trustedFacts_of_all`). As in `no_solution_of_reachedLTr`, the
variables of the lambdas `Lc` are their closures, and the witnesses of `wit` are ones. Nothing is
assumed of `L`: it only selects the refinements. -/
theorem no_typed_solution_tr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) r
      (typedCovered R r L Lc wit)) :
    ∀ vs, Typed G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hT hLv hWv =>
    no_typedNF_solution_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf hG hU hTW hRr
      hLc hX htrustF vs (typedNF_of_typed hT) hLv hWv

/-- `no_typed_solution_tr` where the check covers every fact. -/
theorem no_typed_solution {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    (hall : r.facts.all (typedCovered R r L Lc wit) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, Typed G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  no_typed_solution_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf hG hU hTW hRr hLc hX
    (trustedFacts_of_all hall)

/-- `no_typedNF_solution_tr` where the check covers every fact. -/
theorem no_typedNF_solution {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    (hall : r.facts.all (typedCovered R r L Lc wit) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, TypedNF G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  no_typedNF_solution_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf hG hU hTW hRr hLc hX
    (trustedFacts_of_all hall)

/-- What the check covers where the solutions are typed (`Typed`, whose values also satisfy
`Inox.AdtTypings.adtOk_of_typed`) and have nested sets `qs` of refined integers whose members
satisfy their predicates (`Inox.SetTypings.SetOkN`): the facts that the recognizers of the
refinements of the input cover (`reachedCoveredT`), and those that follow from the predicates of
the members of these nested sets (`Inox.SetTypings.setJustCoveredN`). -/
def typedNestedCovered (R : InputRead) (r : TermSteps) (L : Link) (Lc : List Equation)
    (wit : Bool) (qs : List (Id × Nat × Id × Expr)) : Eo.Term → Bool :=
  Inox.SetTypings.setJustCoveredN r (Inox.SetTypings.nestZsOf qs)
    (Inox.Rules.coveredMix r
      (reachedCoveredT r (L.refinements R) (resultRefsOf R r L) true (appRefsOf R r L) [] Lc wit))

/-- `no_typed_solution_nested_tr`, requiring oracle typing only on non-function query variables
(`TypedNF`). -/
theorem no_typedNF_solution_nested_tr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    {qs : List (Id × Nat × Id × Expr)}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    (hqs : ∀ q k y e, (q, k, y, e) ∈ qs → (varsR r).lookup q = some (Inox.SetTypings.setTyN k))
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) r
      (typedNestedCovered R r L Lc wit qs)) :
    ∀ vs, TypedNF G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        Inox.SetTypings.SetOkN (Env.Env [] bs) qs) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hT hS hLv hWv => Inox.SetTypings.no_solution_of_reachedTrAtLN_nf sound hO hTW hty hAccept hr hcheck
    htrust hsrc hapart hRf hqs
    hG hU (Ls := []) hRr (fun _ => sigsR_app (by rw [Inox.termSteps_fns hr])) hX
    (by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      simp only [lamsCheck, Bool.and_eq_true] at hLc
      exact codesFresh_of_check (foData_of_check hsrc'.1.1.1.1) hLc.2)
    vs (fun _ => hT.1.imp fun _ _ h hnf => hTW.det hO (q := .has_type _ _ _ _) (h hnf))
    (fun bs hbs => (hT.2 bs hbs).1)
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun bs hbs q hq => by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      simp only [lamsCheck, Bool.and_eq_true] at hLc
      exact ⟨lamCore_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        (List.all_eq_true.mp hLc.1 _ (ctx_mem_of_env hq)) (hLv bs hbs q hq)
        (lamEnvs_vals hbs (codesFresh_of_check (foData_of_check hsrc'.1.1.1.1) hLc.2).nodup q hq),
        lamCap_of (hLv bs hbs q hq)⟩)
    hWv hS fun bs _ => htrustF bs

/-- `no_typed_solution_tr` with nested sets `qs` of refined integers at any depth (`setTyN k`)
whose members satisfy their predicates (`Inox.SetTypings.SetOkN`, e.g. from `Inox.SetTypings.RefsOk`
via `Inox.SetTypings.setOkN_of_refsOk`), wiring `Inox.SetTypings.no_solution_of_reachedTrAtLN`. -/
theorem no_typed_solution_nested_tr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    {qs : List (Id × Nat × Id × Expr)}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    (hqs : ∀ q k y e, (q, k, y, e) ∈ qs → (varsR r).lookup q = some (Inox.SetTypings.setTyN k))
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) r
      (typedNestedCovered R r L Lc wit qs)) :
    ∀ vs, Typed G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        Inox.SetTypings.SetOkN (Env.Env [] bs) qs) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hT hS hLv hWv =>
    no_typedNF_solution_nested_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf hqs
      hG hU hTW hRr hLc hX htrustF vs (typedNF_of_typed hT) hS hLv hWv

/-- `no_typed_solution_nested_tr` where the check and nested set predicates cover every fact. -/
theorem no_typed_solution_nested {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    {qs : List (Id × Nat × Id × Expr)}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    (hqs : ∀ q k y e, (q, k, y, e) ∈ qs → (varsR r).lookup q = some (Inox.SetTypings.setTyN k))
    (hall : r.facts.all (typedNestedCovered R r L Lc wit qs) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, Typed G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        Inox.SetTypings.SetOkN (Env.Env [] bs) qs) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  no_typed_solution_nested_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf hqs
    hG hU hTW hRr hLc hX (trustedFacts_of_all hall)

/-- `no_typed_solution_nested_tr` specialized to the nested sets typed by the certificate
(`Inox.SetTypings.srcNestQs`). -/
theorem no_typed_solution_nested_src_tr {G : Graph} {O : Oracle} (sound : LogosSound)
    (hO : O.Sound) (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) r
      (typedNestedCovered R r L Lc wit (Inox.SetTypings.srcNestQs checked (varsR r)))) :
    ∀ vs, Typed G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        Inox.SetTypings.SetOkN (Env.Env [] bs) (Inox.SetTypings.srcNestQs checked (varsR r))) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  no_typed_solution_nested_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf
    (fun _ _ _ _ h => Inox.SetTypings.srcNestQs_spec h) hG hU hTW hRr hLc hX htrustF

/-- `no_typed_solution_nested_src_tr` where every fact is covered. -/
theorem no_typed_solution_nested_src {G : Graph} {O : Oracle} (sound : LogosSound)
    (hO : O.Sound) (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    (hall : r.facts.all (typedNestedCovered R r L Lc wit
      (Inox.SetTypings.srcNestQs checked (varsR r))) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, Typed G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        Inox.SetTypings.SetOkN (Env.Env [] bs) (Inox.SetTypings.srcNestQs checked (varsR r))) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  no_typed_solution_nested_src_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf
    hG hU hTW hRr hLc hX (trustedFacts_of_all hall)

/-- `no_typedNF_solution_nested_tr` where the check and nested set predicates cover every fact. -/
theorem no_typedNF_solution_nested {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    {qs : List (Id × Nat × Id × Expr)}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    (hqs : ∀ q k y e, (q, k, y, e) ∈ qs → (varsR r).lookup q = some (Inox.SetTypings.setTyN k))
    (hall : r.facts.all (typedNestedCovered R r L Lc wit qs) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, TypedNF G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        Inox.SetTypings.SetOkN (Env.Env [] bs) qs) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  no_typedNF_solution_nested_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf hqs
    hG hU hTW hRr hLc hX (trustedFacts_of_all hall)

/-- `no_typedNF_solution_nested_tr` specialized to the nested sets typed by the certificate
(`Inox.SetTypings.srcNestQs`). -/
theorem no_typedNF_solution_nested_src_tr {G : Graph} {O : Oracle} (sound : LogosSound)
    (hO : O.Sound) (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) r
      (typedNestedCovered R r L Lc wit (Inox.SetTypings.srcNestQs checked (varsR r)))) :
    ∀ vs, TypedNF G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        Inox.SetTypings.SetOkN (Env.Env [] bs) (Inox.SetTypings.srcNestQs checked (varsR r))) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  no_typedNF_solution_nested_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf
    (fun _ _ _ _ h => Inox.SetTypings.srcNestQs_spec h) hG hU hTW hRr hLc hX htrustF

/-- `no_typedNF_solution_nested_src_tr` where every fact is covered. -/
theorem no_typedNF_solution_nested_src {G : Graph} {O : Oracle} (sound : LogosSound)
    (hO : O.Sound) (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} {R : InputRead} (L : Link) {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsR r) r = true)
    (hRf : propsOk r (L.refinements R) = true)
    (hall : r.facts.all (typedNestedCovered R r L Lc wit
      (Inox.SetTypings.srcNestQs checked (varsR r))) = true)
    {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (freeSigs r))
    (hTW : O.TypingWF (progT R r L extra fe))
    (hRr : RrOk G O (progT R r L extra fe) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsR r) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsR r) Lc wit (r.facts.map __eo_to_smt) ≠ [] →
        AppExts G O (progT R r L extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, TypedNF G O R r L extra fe vs →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        Inox.SetTypings.SetOkN (Env.Env [] bs) (Inox.SetTypings.srcNestQs checked (varsR r))) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsR r) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsR r).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (progT R r L extra fe) (dataOf r) (sigsR r) (varsR r) (Env.Env [] bs) r) →
      ¬ Solution G O (progT R r L extra fe) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) vs :=
  no_typedNF_solution_nested_src_tr sound hO hty L hAccept hr hcheck htrust hsrc hapart hRf
    hG hU hTW hRr hLc hX (trustedFacts_of_all hall)

end Inox.TypedSolutions
