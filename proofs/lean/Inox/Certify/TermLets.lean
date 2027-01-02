/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.OpReadings
public import Inox.Joined.GenericCheck
public import Inox.Joined.NamedLets
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Lets for the terms that lambdas capture

The solver has a constant for a conditional with lambdas that a lambda captures. `hoistSteps` takes such a term out of
the lambda as a let, where a step gives this, and the let is then a variable of the input (`Inox.Joined.InputRead.nameLet`). A step
reads the constraint alone, so it doesn't know that the term has a value where this takes the applications of the function values that
the variables of the input are. `termLets` adds the lets to the input instead, given the types of its
variables: every solution of the input is one of the input with the lets (`termLets_solution`).
-/

namespace Inox.Certify

open Inox.Semantics Inox.Joined Inox.Simplified Inox.Lowered

/-- The terms that the lambdas of the constraint `q`, the one at `i`, capture and that `hoistTerms` takes out of them, after its
simplifications, each with a variable that is fresh for the constraint and for the input, where the term has a value. -/
def introTerms (R : InputRead) (i : Nat) (q : Expr) : List (Id × Expr) :=
  let e := R.steppedOf q
  let ts := ((hoistTerms 1000 [] [] [] e).map Prod.snd).foldl (fun l t => if l.any (exprEq 1000 t) then l else l ++ [t]) []
  (ts.zipIdx.map fun (t, j) => ("term$" ++ toString i ++ "$" ++ toString j, t)).filter fun (h, t) =>
    (letTy R t).any (valuedAt R t) && !(R.vars.map Prod.fst).contains h && !occurs_free h e

/-- The steps that put the variables of the lets `ts` in the places of their values in `inLets ts e`, the largest first,
where they hold by `step`. -/
def introSteps (step : Expr → Step → Option Expr) (ts : List (Id × Expr)) (e : Expr) : List Step :=
  let base := ts.map fun _ => 2
  ((ts.mergeSort fun a b => sizeE b.2 ≤ sizeE a.2).foldl (init := (([] : List Step), inLets ts e)) fun (ss, e) (h, t) =>
    match termAt 1000 base e with
    | some a =>
      let ss' : List Step := (termsAt t 1000 base a).map fun q => ⟨"expand", q, .Variable h⟩
      match runSteps step ss' e with
      | some e' => (ss ++ ss', e')
      | none => (ss, e)
    | none => (ss, e)).1
where
  /-- The number of the variables, the constants and the lambdas of an expression, which its subterms have fewer of. -/
  sizeE (e : Expr) : Nat := (subsOf 1000 e).length
  /-- The subterms of `e`, `n` deep. -/
  subsOf : Nat → Expr → List Unit
    | 0, _ => [()]
    | n + 1, e => () :: (kidsAt e).1.flatMap fun (_, a) => subsOf n a

/-- `R` with lets for the terms that the lambdas of its constraints capture (`introTerms`), if there are any. -/
def termLets (R : InputRead) : Option InputRead :=
  let qs := R.query.zipIdx.map fun (q, i) => (introTerms R i q, q)
  if qs.all (·.1.isEmpty) || !genericB R then none else
  let step := stepXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.facts
  some { R with
    query := qs.map fun (ts, q) => if ts.isEmpty then q else inLets ts (R.steppedOf q)
    simps := (qs.filterMap fun (ts, q) => if ts.isEmpty then none else
      some (inLets ts (R.steppedOf q), introSteps step ts (R.steppedOf q))) ++ R.simps }

/-- The readings `Rs`, and those of them with `termLets`. -/
def withTermLets (Rs : List InputRead) : List InputRead := Rs ++ Rs.filterMap termLets

/-- `termLets` changes the constraints and their simplifications only. -/
theorem termLets_eq {R R' : InputRead} (h : termLets R = some R') :
    R' = { R with query := R'.query, simps := R'.simps } ∧ genericB R = true := by
  unfold termLets at h
  dsimp only at h
  split at h
  · cases h
  next hc =>
  cases h
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
  exact ⟨rfl, hc.2⟩

theorem introTerms_interps (R : InputRead) (is : List Interpretation) :
    introTerms { R with interps := is } = introTerms R := by
  funext i q
  unfold introTerms
  rw [valuedAt_interps]
  generalize valuedAt R = V
  rfl

theorem termLets_interps (R : InputRead) (is : List Interpretation) :
    termLets { R with interps := is } = (termLets R).map fun R' => { R' with interps := is } := by
  have h := introTerms_interps R is
  unfold termLets
  rw [h]
  dsimp only
  generalize (R.query.zipIdx.map fun (q, i) => (introTerms R i q, q)) = qs
  have hg : genericB { R with interps := is } = genericB R := rfl
  rw [hg]
  split <;> rfl

/-- **The solutions of `R` are solutions of it with the lets of `termLets`.** -/
theorem termLets_solution {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R R' : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingFull R.program) (hR : termLets R = some R')
    {vs : List Value} (h : InputSolution O R vs) : InputSolution O R' vs := by
  have h0 := h
  obtain ⟨hvs, bs, hbs, hq⟩ := h0
  have hq' : ∀ q' ∈ R'.query, ∃ n, ftruth noGraph O R.program n (.Env [] bs) q' = .Ok true := by
    intro q' hq'
    unfold termLets at hR
    dsimp only at hR
    split at hR
    · cases hR
    cases hR
    obtain ⟨⟨ts, q⟩, hm, rfl⟩ := List.mem_map.mp hq'
    obtain ⟨⟨q0, i⟩, hm', he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    clear hm hq'
    have hqR : q0 ∈ R.query := by
      have := List.mem_zipIdx hm'
      rw [this.2.2]; exact List.getElem_mem _
    dsimp only
    split
    · exact hq q0 hqR
    obtain ⟨n, hn⟩ := stepped_hold hO hEC hRsp hTW h hbs hqR
    have hts : ∀ p ∈ introTerms R i q0, (∃ T, valuedAt R p.2 T = true) ∧ p.1 ∉ R.vars.map Prod.fst ∧
        occurs_free p.1 (R.steppedOf q0) = false := fun p hp => by
      have := (List.mem_filter.mp hp).2
      simp only [Bool.and_eq_true, Option.any_eq_true, Bool.not_eq_true'] at this
      exact ⟨this.1.1.imp fun _ h => h.2, by simpa using this.1.2, this.2⟩
    generalize introTerms R i q0 = ts at hts
    -- in any environment with the values of the variables of the input and of the constraint
    suffices ∀ (vars : List Binding), (∀ z ∈ R.vars.map Prod.fst, lookup_var vars z = lookup_var bs z) →
        (∀ z, occurs_free z (R.steppedOf q0) = true → lookup_var vars z = lookup_var bs z) →
        ∃ n, ftruth noGraph O R.program n (.Env [] vars) (inLets ts (R.steppedOf q0)) = .Ok true from
      this bs (fun _ _ => rfl) fun _ _ => rfl
    induction ts with
    | nil =>
      intro vars _ hv
      refine ⟨n, ?_⟩
      rw [← hn]
      exact (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) _ [] _ _ hv
    | cons p ts ih =>
      intro vars hV hv
      obtain ⟨⟨T, hT⟩, hx, hfr⟩ := hts p (.head _)
      obtain ⟨hfv, v, m, hvv, -⟩ := valuedAt_ok hO hEC hRsp hTW h hbs hT
      have hval : ∀ k, m ≤ k → feval noGraph O R.program k (.Env [] vars) p.2 = .Ok v := fun k hk => by
        rw [Inox.FLocal.feval_local (v2 := bs) (fun z hz => hV z (hfv z hz)) k]
        exact Inox.Bridge.val_le hO hk hvv
      refine (Alike.let_body hO hval).truthOf _ (ih (fun q hq => hts q (.tail _ hq)) _ (fun z hz => ?_) fun z hz => ?_)
      · have : z ≠ p.1 := fun e => hx (e ▸ hz)
        simp only [lookup_var, this, dite_false]
        exact hV z hz
      · have : z ≠ p.1 := fun e => by rw [e, hfr] at hz; cases hz
        simp only [lookup_var, this, dite_false]
        exact hv z hz
  obtain ⟨he, -⟩ := termLets_eq hR
  rw [he]
  exact ⟨hvs, bs, hbs, hq'⟩

end Inox.Certify
