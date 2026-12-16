/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetTypings.Nested

/-!
# The sets of refined integers in dependent tuples that the source types

The source types a variable of the query with a dependent tuple whose components are integers
and sets of refined integers, the predicates of the sets of the names of the integers before
them: `(Tuple (! Int :var n) (Set (! Int :var y :restrict (> y n))))` says that the members of
the second component of the value of `x` are greater than its first component. Inox reads the
variable as one of the tuple of the base types of the components, `(Tuple Int (Set Int))`.

`srcDepQs` reads these typings, as `(x, i, ctx, y, e)`: the set is the component `i` of `x`,
and `ctx` are the names of the components of integers before it, with their indices. `depRefsOf`
makes of them the sets of the clauses (`NRef`) whose terms are the selections of these
components, `(_i x)`, those of `ctx` the selections of the integers. `DepOk` says that the
members of these components satisfy their predicates, where the names have the values of the
integers, as the values that Inox gives the dependent tuples do; `nHold_of_dep` that the sets of
`depRefsOf` are then of their depths in the models that agree with these values.
-/

namespace Inox.SetTypings

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
open Inox.SetRefs Logos

/-- A component of the type of a typing: an integer, possibly named, a set of refined integers
with the variable and the predicate of its members, or another type. -/
inductive DepComp where
  | int (n : Option String)
  | set (y : String) (p : Sexp)
  | other

/-- The component of a dependent tuple that the sexp `c` writes. -/
def depComp : Sexp → DepComp
  | .atom "Int" => .int none
  | .expr [.atom "!", .atom "Int", .atom ":var", .atom n] => .int (some n)
  | .expr [.atom "Set", .expr [.atom "!", .atom "Int", .atom ":var", .atom y, .atom ":restrict",
      p]] => .set y p
  | _ => .other

/-- The sets of the components `cs`, from the index `i` (from one), with the names of the
integers before them (`ctx`) and their indices. -/
def depSets : List Sexp → Nat → List (String × Nat) → List (Nat × List (String × Nat) × String × Sexp)
  | [], _, _ => []
  | c :: cs, i, ctx => match depComp c with
    | .int (some n) => depSets cs (i + 1) ((n, i) :: ctx)
    | .int none | .other => depSets cs (i + 1) ctx
    | .set y p => (i, ctx, y, p) :: depSets cs (i + 1) ctx

/-- The typings `((as typing!k (Tuple c …)) "free" x …)` in `e` of dependent tuples whose
components are sets of refined integers, as `(x, i, ctx, y, p)`. -/
def depTypings : Sexp → List (String × Nat × List (String × Nat) × String × Sexp)
  | .expr es =>
    let here := match es with
      | .expr [.atom "as", .atom a, .expr (.atom "Tuple" :: cs)] :: .atom "\"free\"" :: .atom x :: _ =>
        if a.startsWith "typing!" then (depSets cs 1 []).map
          fun ((i, ctx, y, p) : Nat × List (String × Nat) × String × Sexp) => (x, i, ctx, y, p)
        else []
      | _ => []
    if here.isEmpty then es.attach.flatMap fun ⟨e, _⟩ => depTypings e else here
  | _ => []

/-- `o` is the type of the integers (`int`) or of the sets of integers. -/
def isIntOrSet (int : Bool) : Option Ty → Bool
  | some .IntegerType => int
  | some (.SetType .IntegerType) => !int
  | _ => false

/-- The component `i` (from one) of the tuple type `o` is of the integers (`int`) or of the sets
of integers. -/
def compIs (o : Option Ty) (i : Nat) (int : Bool) : Bool :=
  match o with
  | some (.TupleType Ts) => decide (i ≥ 1) && isIntOrSet int Ts[i - 1]?
  | _ => false

/-- The query's variables `q` of `Γ` of tuple types that the clauses of the certificate type as
dependent tuples with sets of refined integers, as `(q, i, ctx, y, e)`: the component `i` of `q`
is a set of integers whose members satisfy `e` at `y`, where the names of `ctx` are those of the
components of integers of `q` at their indices. The predicate is of `pShape` and of `y` and the
names of `ctx` only, and these names are distinct and not `y`. -/
def srcDepQs (checked : Checked) (Γ : List (Id × Ty)) :
    List (Id × Nat × List (Id × Nat) × Id × Expr) :=
  let terms := checked.lowered.toList.flatMap fun
    | .function call body ms => call :: body :: ms.flatMap fun (l, r) => [l, r]
    | .definition call ns ms => call :: (ns ++ ms).flatMap fun (l, r) => [l, r]
    | .expression t ms => t :: ms.flatMap fun (l, r) => [l, r]
  let found := (terms.flatMap depTypings).eraseDups
  let names := logosNames checked (found.map (·.1)).eraseDups
  found.filterMap fun (x0, i, ctx, y, p) =>
    match names.lookup x0, readP p with
    | some x, some e =>
      let ns := ctx.map (·.1)
      if pShape e && (pVars e).all (fun v => v == y || ns.contains v) && !ns.contains y &&
          ns.Nodup && compIs (Γ.lookup x) i false &&
          ctx.all (fun (_, j) => compIs (Γ.lookup x) j true) then
        some (x, i, ctx, y, e)
      else none
    | _, _ => none

/-- The term of the component `i` (from one) of the variable `x` of `Γ`. -/
def selTerm (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (x : Id) (i : Nat) : SmtTerm :=
  tr D S Γ (.TupleSelect (.Variable x) i)

/-- The sets of the clauses of the components of `qs`. -/
def depRefsOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List (Id × Nat × List (Id × Nat) × Id × Expr)) : List NRef :=
  qs.map fun (x, i, ctx, y, e) =>
    ⟨selTerm D S Γ x i, 0, ctx.map (fun (n, j) => (n, selTerm D S Γ x j)), y, e⟩

/-! ## Soundness -/

theorem compIs_tuple {o : Option Ty} {i : Nat} {int : Bool} (h : compIs o i int = true) :
    ∃ Ts, o = some (.TupleType Ts) := by
  unfold compIs at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- The variables of `srcDepQs` are of tuple types in `Γ`. -/
theorem srcDepQs_tuple {checked : Checked} {Γ : List (Id × Ty)} {x : Id} {i : Nat}
    {ctx : List (Id × Nat)} {y : Id} {e : Expr} (h : (x, i, ctx, y, e) ∈ srcDepQs checked Γ) :
    ∃ Ts, Γ.lookup x = some (.TupleType Ts) := by
  unfold srcDepQs at h
  obtain ⟨⟨x0, i0, ctx0, y0, p0⟩, -, hq⟩ := List.mem_filterMap.mp h
  dsimp only at hq
  split at hq
  · split at hq
    · cases hq
      rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact compIs_tuple hc.1.2
    · cases hq
  · cases hq

/-- The integers of the components `ctx` (of their indices, from one) of the tuple `vs` are the
values `ρ` of their names. -/
def CtxVals (vs : List Value) (ctx : List (Id × Nat)) (ρ : List (Id × Value)) : Prop :=
  List.Forall₂ (fun (p : Id × Nat) (q : Id × Value) =>
    p.1 = q.1 ∧ vs[p.2 - 1]? = some q.2 ∧ ∃ n, q.2 = .IntV n) ctx ρ

/-- The value `v` is a tuple whose component `i` is a set of integers that satisfy `e` at `y`,
where the names of `ctx` have the values of the integers of their components. -/
def DepV (i : Nat) (ctx : List (Id × Nat)) (y : Id) (e : Expr) (v : Value) : Prop :=
  ∃ vs, v = .TupleV vs ∧ ∃ ρ w, CtxVals vs ctx ρ ∧ vs[i - 1]? = some w ∧ NestV 0 ρ y e w

/-- The values of the variables of `qs` in `env`, of their types in `Γ`, have components that are
sets whose members satisfy their predicates (`DepV`), as the values of the dependent tuples that
the source types have. -/
def DepOk (D : List Data) (Γ : List (Id × Ty)) (env : Env)
    (qs : List (Id × Nat × List (Id × Nat) × Id × Expr)) : Prop :=
  ∀ x i ctx y e, (x, i, ctx, y, e) ∈ qs → ∃ v, lookup_var (env_vars env) x = .Ok v ∧
    (∀ T, Γ.lookup x = some T → HasV D v T) ∧ DepV i ctx y e v

/-- The term of the component `i` of a variable of a tuple type has the value of that component
of the value of the variable. -/
theorem eval_selTerm {D : List Data} (hD : DataOk D) {S : List Sig} {Γ : List (Id × Ty)} {x : Id}
    {Ts : List Ty} {vs : List Value} {M : SmtModel} (hx : Γ.lookup x = some (.TupleType Ts))
    (hv : HasV D (.TupleV vs) (.TupleType Ts))
    (hM : __smtx_model_eval M (.UConst (nm x) (trT D (.TupleType Ts))) = trV D (.TupleV vs))
    {i : Nat} {w : Value} (hw : vs[i - 1]? = some w) :
    __smtx_model_eval M (selTerm D S Γ x i) = trV D w := by
  obtain ⟨vs', hvs', hvs⟩ := hasV_tuple hv
  cases hvs'
  have hF : FragTy D (.TupleType Ts) := by simp only [HasV] at hv; exact hv.1
  obtain ⟨-, d, hf, -, hs, hT'⟩ := fragTy_tuple hF
  have hlen : vs.length = Ts.length := hvs.length_eq
  rw [hT'] at hM
  simp only [__smtx_model_eval] at hM
  simp only [selTerm, tr, tyE, hx, Option.getD_some, hT', __smtx_model_eval, hM,
    __smtx_model_eval_dt_sel, trV_tuple hD hf hvs, head_applyVs, __smtx_apply_head_value,
    native_veq, native_ite, decide_true, ↓reduceIte]
  rw [dt_num_sels d.decl, (tupSorts_spec hs).2]
  simp only [Option.map_some, trTs_eq, List.length_map, Option.getD_some, ← hlen]
  have hj : ((i : Int) - 1).toNat = i - 1 := by omega
  rw [hj]
  have := arg_nth_applyVs (.DtCons (nm d.name) d.decl 0) (vs.map (trV D)) (i - 1)
    (trV D w) (by simp [hw])
  simpa using this

/-- In a model that agrees with values of the variables of `qs` whose components satisfy their
predicates (`DepOk`), the sets of `depRefsOf` are of their depths. -/
theorem nHold_of_dep {D : List Data} (hD : DataOk D) {S : List Sig} {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel} {qs : List (Id × Nat × List (Id × Nat) × Id × Expr)}
    (hΓ : ∀ x i ctx y e, (x, i, ctx, y, e) ∈ qs → ∃ Ts, Γ.lookup x = some (.TupleType Ts))
    (hV : VarsOk D Γ env M) (hdep : DepOk D Γ env qs) : NHold M (depRefsOf D S Γ qs) := by
  intro r hr
  obtain ⟨⟨x, i, ctx, y, e⟩, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨Ts, hx⟩ := hΓ x i ctx y e hm
  obtain ⟨v, hl, hvT, vs, rfl, ρ, w, hρ, hw, hn⟩ := hdep x i ctx y e hm
  have hv := hvT _ hx
  have hM := hV x _ hx _ hl
  refine ⟨ρ, ?_, ?_⟩
  · show List.Forall₂ _ (ctx.map _) ρ
    rw [List.forall₂_map_left_iff]
    refine hρ.imp fun p q ⟨h1, h2, n, h3⟩ => ⟨h1, ?_⟩
    rw [eval_selTerm hD hx hv hM h2, h3]
    simp [trV]
  · show NestOk (0 + 1) ρ y e (__smtx_model_eval M (selTerm D S Γ x i))
    rw [eval_selTerm hD hx hv hM hw]
    exact (nestOk_of_nestV D M.usortDom 0 w hn).2

theorem nHold_append {M : SmtModel} {a b : List NRef} (ha : NHold M a) (hb : NHold M b) :
    NHold M (a ++ b) := fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

/-! ## The theorem -/

set_option linter.unusedSectionVars false

variable {fe : FunctionEquality}

/-- `no_solution_of_reachedNTr`, of the solutions whose dependent tuples of sets of refined integers
that the source types (`srcDepQs`) have components whose members satisfy their predicates
(`DepOk`), as do the sets of `srcNestQs` (`SetOkN`): the facts that follow from these predicates
(`setJustCoveredN`) are not trusted. The facts that neither the check nor these predicates cover
are trusted (`TrustedFacts`). -/
theorem no_solution_of_reachedDTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (setJustCoveredN r (nestZsOf (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) ++
        depRefsOf (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (srcDepQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
        (Inox.Rules.coveredMix r (reachedCoveredT r Rf [] false [] [] Lc wit)))) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        SetOkN (Env.Env [] bs) (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        DepOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (srcDepQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hS hDep => no_solution_of_reachedZTr sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
    hLc hX htrustF vs fun bs hbs _ hA _ => by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      exact nHold_append (nHold_of_qs hA.2.1 (fun _ _ _ _ h => srcNestQs_spec h) (hS bs hbs))
        (nHold_of_dep (dataOk_of_check hsrc'.1.1.1.1) (fun _ _ _ _ _ h => srcDepQs_tuple h) hA.2.1
          (hDep bs hbs))


/-- `no_solution_of_reachedDTr` where the check and the predicates of the sets cover every fact. -/
theorem no_solution_of_reachedD {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    (hall : r.facts.all (setJustCoveredN r (nestZsOf (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) ++
        depRefsOf (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (srcDepQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
        (Inox.Rules.coveredMix r (reachedCoveredT r Rf [] false [] [] Lc wit))) = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        SetOkN (Env.Env [] bs) (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        DepOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (srcDepQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_reachedDTr sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hLc hX
    (trustedFacts_of_all hall)

end Inox.SetTypings
