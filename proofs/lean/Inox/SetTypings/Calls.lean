/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetTypings.Dependent

/-!
# The sets of refined integers that functions return

The source gives a function a result type of sets of refined integers, at any depth:
`(define-fun-rec elems ((n Int)) (Set (! Int :var y :restrict (> y 0))) …)` says that the
members of the results of `elems` are positive. Inox reads the result as one of the base type,
`(Set Int)`, and assumes the typing of a result where it unfolds the call (its contract).

`srcCallQs` reads these result types from the certificate's source definitions, and the calls of
these functions in the facts whose arguments are integers of the query's variables, as source
expressions `c` (`srcCall`) whose terms are the calls (`tr`). `callRefsOf` makes of them the sets
of the clauses (`NRef`) whose terms are these calls. `CallOk` says that the calls give values
whose members satisfy the predicates of the result types, as the functions' contracts say;
`nHold_of_calls` that the sets of `callRefsOf` are then of their depths in the models that agree
with the values of the variables and with the calls, and `no_solution_of_reachedCTr` takes
`CallOk` of the solutions as a hypothesis, as `no_solution_of_reachedDTr` takes `DepOk`.
-/

namespace Inox.SetTypings

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
open Inox.SetRefs Logos

/-! ## The calls -/

/-- The integer term `t` of the fragment, of the integer variables of `Γ`, the numerals, the sums
and the differences, as a source expression. -/
def srcIntE (Γ : List (Id × Ty)) : SmtTerm → Option Expr
  | .UConst s _ =>
    (Γ.find? fun p => decide (nm p.1 = s) && match p.2 with | .IntegerType => true | _ => false).map
      fun p => .Variable p.1
  | .Numeral i => some (.IntegerLiteral i)
  | .plus a b => match srcIntE Γ a, srcIntE Γ b with
    | some a', some b' => some (.Plus a' b')
    | _, _ => none
  | .neg a b => match srcIntE Γ a, srcIntE Γ b with
    | some a', some b' => some (.Minus a' b')
    | _, _ => none
  | _ => none

/-- The head and the arguments of an application. -/
def unspine : SmtTerm → SmtTerm × List SmtTerm
  | .Apply f a => let (h, as) := unspine f; (h, as ++ [a])
  | t => (t, [])

/-- The call `t` of a function of `S` to integer terms of the fragment, as a source expression. -/
def srcCall (S : List Sig) (Γ : List (Id × Ty)) (t : SmtTerm) : Option Expr :=
  match unspine t with
  | (.UConst f _, as@(_ :: _)) =>
    match S.find? (fun s => decide (nm s.name = f)), as.mapM (srcIntE Γ) with
    | some s, some args => some (.FunctionInvocation s.name [] args)
    | _, _ => none
  | _ => none

/-- The applications in `t`, through the connectives and the sets. -/
def appsIn : SmtTerm → List SmtTerm
  | .Apply f a => .Apply f a :: (appsIn f ++ appsIn a)
  | .set_member a b => appsIn a ++ appsIn b
  | .set_union a b => appsIn a ++ appsIn b
  | .set_inter a b => appsIn a ++ appsIn b
  | .set_minus a b => appsIn a ++ appsIn b
  | .set_singleton a => appsIn a
  | .ite a b c => appsIn a ++ appsIn b ++ appsIn c
  | .not a => appsIn a
  | .or a b => appsIn a ++ appsIn b
  | .and a b => appsIn a ++ appsIn b
  | .imp a b => appsIn a ++ appsIn b
  | .eq a b => appsIn a ++ appsIn b
  | _ => []

/-- An integer expression of the fragment of `srcIntE`. -/
def intTyB (Γ : List (Id × Ty)) : Expr → Bool
  | .Variable x => match Γ.lookup x with | some .IntegerType => true | _ => false
  | .IntegerLiteral _ => true
  | .Plus a b => intTyB Γ a && intTyB Γ b
  | .Minus a b => intTyB Γ a && intTyB Γ b
  | _ => false

/-- A call of a function of `S` of integer parameters to integer expressions of `intTyB`, with the
function. -/
def callSig (S : List Sig) (Γ : List (Id × Ty)) : Expr → Option Sig
  | .FunctionInvocation f [] args =>
    match findSig S f with
    | some s =>
      if !s.prop && args.length == s.params.length &&
          (args.zip s.params).all (fun (a, p) => intTyB Γ a && match p.2 with
            | .IntegerType => true | _ => false) then some s else none
    | none => none
  | _ => none

/-- The result types of the source definitions of the certificate of sets of refined integers
(`nestBody`), as `(f, k, y, p)`. -/
def srcResults (certificate : Sexp) : List (String × Nat × String × Sexp) :=
  (Inox.Input.sectionOf certificate "source-definitions").filterMap fun
    | .expr [.atom "define-fun-rec", .atom f, _, T, _] | .expr [.atom "define-fun", .atom f, _, T, _] =>
      (nestBody T).map fun ((k, y, p) : Nat × String × Sexp) => (f, k, y, p)
    | _ => none

/-- The calls in the facts of `r` of the functions whose result types are sets of refined integers
of depth `k` (`res`, of `srcResults`), with the variable and the predicate of these integers, where the
predicate is of `pShape` and of its variable only. -/
def srcCallQs (res : List (String × Nat × String × Sexp)) (r : TermSteps) (Γ : List (Id × Ty)) :
    List (Expr × Nat × Id × Expr) :=
  if res.isEmpty then [] else
  let S := sigsR r
  let calls := ((r.facts.map __eo_to_smt).flatMap appsIn).eraseDups.filterMap (srcCall S Γ)
  (calls.flatMap fun c => match c with
    | .FunctionInvocation f _ _ =>
      (res.filter (·.1 == f)).filterMap fun (_, k, y, p) =>
        match readP p, callSig S Γ c with
        | some e, some _ =>
          if pShape e && (pVars e).all (· == y) then some (c, k, y, e) else none
        | _, _ => none
    | _ => [])

/-- The sets of the clauses of the calls `cs`. -/
def callRefsOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (cs : List (Expr × Nat × Id × Expr)) : List NRef :=
  cs.map fun (c, k, y, e) => ⟨tr D S Γ c, k, [], y, e⟩

/-! ## The values of the calls -/

/-- The integer expressions of `intTyB` are of the integers. -/
theorem hasTy_of_intTyB {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} :
    ∀ {a : Expr}, intTyB Γ a = true → HasTy D S Γ a .IntegerType
  | .Variable x, h => by
    simp only [intTyB] at h
    split at h
    · next hx => exact .var hx trivial
    · cases h
  | .IntegerLiteral i, _ => .int i
  | .Plus a b, h => by
    simp only [intTyB, Bool.and_eq_true] at h
    exact .plus (hasTy_of_intTyB h.1) (hasTy_of_intTyB h.2)
  | .Minus a b, h => by
    simp only [intTyB, Bool.and_eq_true] at h
    exact .minus (hasTy_of_intTyB h.1) (hasTy_of_intTyB h.2)

/-- An integer expression of `intTyB` that gives a value gives an integer, the value of its term
in the models that agree with the values of the variables. -/
theorem eval_intE {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} {n : Int} (hE : EnvTy D Γ env)
    (hV : VarsOk D Γ env M) :
    ∀ {a : Expr} {w : Value}, intTyB Γ a = true → feval G O P n env a = .Ok w →
      (∃ i, w = .IntV i) ∧ __smtx_model_eval M (tr D S Γ a) = trV D w
  | .Variable x, w, h, he => by
    simp only [intTyB] at h
    split at h
    · next hx =>
      rw [fevalA] at he
      exact ⟨hasV_int (hE _ _ hx w he), by simp only [tr, hx]; exact hV _ _ hx w he⟩
    · cases h
  | .IntegerLiteral i, w, _, he => by
    rw [fevalA] at he; cases he; exact ⟨⟨i, rfl⟩, rfl⟩
  | .Plus a b, w, h, he => by
    have ha := hasTy_of_intTyB (D := D) (S := S) h
    simp only [intTyB, Bool.and_eq_true] at h
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨⟨i, rfl⟩, haM⟩ := eval_intE (S := S) hE hV h.1 hx
    obtain ⟨⟨j, rfl⟩, hbM⟩ := eval_intE (S := S) hE hV h.2 hy
    simp only [arith_plus] at he
    cases he
    refine ⟨⟨_, rfl⟩, ?_⟩
    have ha' : HasTy D S Γ a .IntegerType := by cases ha; assumption
    simp only [tr, isBv_eq ha', Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM, hbM, trV, __smtx_model_eval_plus, native_zplus]
  | .Minus a b, w, h, he => by
    have ha := hasTy_of_intTyB (D := D) (S := S) h
    simp only [intTyB, Bool.and_eq_true] at h
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨⟨i, rfl⟩, haM⟩ := eval_intE (S := S) hE hV h.1 hx
    obtain ⟨⟨j, rfl⟩, hbM⟩ := eval_intE (S := S) hE hV h.2 hy
    simp only [arith_minus] at he
    cases he
    refine ⟨⟨_, rfl⟩, ?_⟩
    have ha' : HasTy D S Γ a .IntegerType := by cases ha; assumption
    simp only [tr, isBv_eq ha', Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM, hbM, trV, __smtx_model_eval__, native_zplus, native_zneg, Int.sub_eq_add_neg]

/-- The arguments of `intTyB` that give values give integers, the values of their terms. -/
theorem eval_intEs {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} {n : Int} (hE : EnvTy D Γ env)
    (hV : VarsOk D Γ env M) :
    ∀ {args : List Expr} {ws : List Value}, (∀ a ∈ args, intTyB Γ a = true) →
      feval_list G O P n env args = .Ok ws →
      (∀ w ∈ ws, ∃ i, w = .IntV i) ∧ args.map (fun a => __smtx_model_eval M (tr D S Γ a)) = ws.map (trV D)
  | [], ws, _, h => by
    rw [feval_listA] at h; cases h; exact ⟨(fun _ h => by cases h), rfl⟩
  | a :: args, ws, hall, h => by
    rw [feval_listA] at h
    ok_split h
    rename_i v hv
    ok_split h
    rename_i vs hvs
    cases h
    obtain ⟨hi, hM⟩ := eval_intE (S := S) hE hV (hall a (.head _)) hv
    obtain ⟨his, hMs⟩ := eval_intEs (S := S) hE hV (fun b hb => hall b (.tail _ hb)) hvs
    refine ⟨fun w hw => ?_, by simp only [List.map_cons, hM, hMs]⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hi
    · exact his w hw

/-- The values of the integers of the types `Ts` of integers. -/
theorem hasV_ints {D : List Data} : ∀ {ws : List Value} {Ts : List Ty}, ws.length = Ts.length →
    (∀ w ∈ ws, ∃ i, w = .IntV i) → (∀ T ∈ Ts, T = .IntegerType) → List.Forall₂ (HasV D) ws Ts
  | [], [], _, _, _ => .nil
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | w :: ws, T :: Ts, h, hw, hT => by
    obtain ⟨i, rfl⟩ := hw w (.head _)
    rw [hT T (.head _)]
    exact .cons trivial (hasV_ints (by simpa using h) (fun w h => hw w (.tail _ h))
      (fun T h => hT T (.tail _ h)))

/-- A call of `callSig` that gives a value has that value as the value of its term in the
models whose functions agree with the calls and whose constants agree with the variables. -/
theorem eval_callTerm {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} {n : Int} {c : Expr} {s : Sig} {v : Value}
    (hs : callSig S Γ c = some s) (hE : EnvTy D Γ env) (hc : CallsOk G O P D S n M)
    (hV : VarsOk D Γ env M) (he : feval G O P n env c = .Ok v) :
    __smtx_model_eval M (tr D S Γ c) = trV D v := by
  match c, hs with
  | .FunctionInvocation f [] args, hs =>
    cases hf : findSig S f with
    | none => simp [callSig, hf] at hs
    | some s' =>
      simp only [callSig, hf] at hs
      split at hs
      · rename_i hcond
        cases hs
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hcond
        obtain ⟨⟨hp, hl⟩, hall⟩ := hcond
        obtain ⟨hmem, rfl⟩ := findSig_spec hf
        have hargs : ∀ a ∈ args, intTyB Γ a = true := by
          intro a ha
          have : a ∈ (args.zip s.params).map Prod.fst := by
            rw [List.map_fst_zip (by omega)]; exact ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
          exact (hall x hx).1
        rw [fevalA] at he
        ok_split he
        rename_i ws hws
        obtain ⟨hi, hM⟩ := eval_intEs (S := S) hE hV hargs hws
        have hwl : ws.length = args.length := by
          have := congrArg List.length hM; simpa using this.symm
        have hT : List.Forall₂ (HasV D) ws (s.params.map Prod.snd) := by
          refine hasV_ints (by simp [hwl, hl]) hi ?_
          intro T hT
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
          have : q ∈ (args.zip s.params).map Prod.snd := by
            rw [List.map_snd_zip (by omega)]; exact hq
          obtain ⟨⟨a, q'⟩, hx, rfl⟩ := List.mem_map.mp this
          have h2 := (hall _ hx).2
          rcases q' with ⟨_, T'⟩
          revert h2; cases T' <;> simp
        simp only [tr, hf, trs_eq]
        rw [eval_spine M _ _ rfl, List.map_map]
        simp only [Function.comp_def, hM]
        exact hc.1 s hmem hp _ ws v hT he
      · cases hs


/-! ## The sets of the calls -/

/-- The calls `cs` give values (with some fuel), whose members are of their depths, of integers
that satisfy their predicates: the results of the functions satisfy their result types, as
their contracts say, and the calls terminate. -/
def CallOk (G : Graph) (O : Oracle) (P : Program) (env : Env)
    (cs : List (Expr × Nat × Id × Expr)) : Prop :=
  ∀ c k y e, (c, k, y, e) ∈ cs → ∃ n v, feval G O P n env c = .Ok v ∧ NestV k [] y e v

/-- The calls of `srcCallQs` are those of `callSig`. -/
theorem srcCallQs_spec {res : List (String × Nat × String × Sexp)} {r : TermSteps}
    {Γ : List (Id × Ty)} {c : Expr} {k : Nat} {y : Id} {e : Expr}
    (h : (c, k, y, e) ∈ srcCallQs res r Γ) : ∃ s, callSig (sigsR r) Γ c = some s := by
  unfold srcCallQs at h
  split at h
  · cases h
  · obtain ⟨c0, -, hc0⟩ := List.mem_flatMap.mp h
    split at hc0
    · obtain ⟨⟨_, k0, y0, p0⟩, -, hq⟩ := List.mem_filterMap.mp hc0
      dsimp only at hq
      split at hq
      · split at hq
        · cases hq; exact ⟨_, by assumption⟩
        · cases hq
      · cases hq
    · cases hc0

/-- In a model whose functions agree with the calls and whose constants agree with the values of
the variables, the sets of `callRefsOf` of the calls that give values whose members satisfy their
predicates (`CallOk`) are of their depths. -/
theorem nHold_of_calls {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} {cs : List (Expr × Nat × Id × Expr)}
    (hcs : ∀ c k y e, (c, k, y, e) ∈ cs → ∃ s, callSig S Γ c = some s) (hE : EnvTy D Γ env)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) (hok : CallOk G O P env cs) :
    NHold M (callRefsOf D S Γ cs) := by
  intro r hr
  obtain ⟨⟨c, k, y, e⟩, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨s, hs⟩ := hcs c k y e hm
  obtain ⟨n, v, he, hn⟩ := hok c k y e hm
  refine ⟨[], .nil, ?_⟩
  show NestOk (k + 1) [] y e (__smtx_model_eval M (tr D S Γ c))
  rw [eval_callTerm hs hE (hc n) hV he]
  exact (nestOk_of_nestV D M.usortDom k v hn).2

/-! ## The theorem -/

set_option linter.unusedSectionVars false

variable {fe : FunctionEquality}

/-- `no_solution_of_reachedDTr`, of the solutions whose calls in the facts of the functions of
results of sets of refined integers (`srcCallQs`) give values whose members satisfy the
predicates of the result types (`CallOk`), as the contracts of these functions say: the facts that
follow from these predicates (`setJustCoveredN`) are not trusted. The facts that neither the check
nor these predicates cover are trusted (`TrustedFacts`). -/
theorem no_solution_of_reachedCTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    {res : List (String × Nat × String × Sexp)}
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
        depRefsOf (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (srcDepQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) ++
        callRefsOf (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (srcCallQs res r (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
        (Inox.Rules.coveredMix r (reachedCoveredT r Rf [] false [] [] Lc wit)))) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        SetOkN (Env.Env [] bs) (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        DepOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (srcDepQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        CallOk G O (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] bs) (srcCallQs res r (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hS hDep hC hLv hWv hSol => no_solution_of_reachedZTr sound hO hTW hty hAccept hr hcheck htrust
    hsrc hapart hRf hG hU hLc hX htrustF vs (fun bs hbs _ hA _ => by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      have hE : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
        intro x T hx w hw'
        obtain ⟨u, hu, huT⟩ := Inox.Bridge.bind_lookup _ vs bs hbs hSol.1 x T hx
        rw [lookup_var_det hw' hu]; exact huT
      exact nHold_append (nHold_append (nHold_of_qs hA.2.1 (fun _ _ _ _ h => srcNestQs_spec h) (hS bs hbs))
        (nHold_of_dep (dataOk_of_check hsrc'.1.1.1.1) (fun _ _ _ _ _ h => srcDepQs_tuple h) hA.2.1
          (hDep bs hbs)))
        (nHold_of_calls (fun _ _ _ _ h => srcCallQs_spec h) hE hA.1 hA.2.1 (hC bs hbs)))
    hLv hWv hSol

/-- `no_solution_of_reachedCTr` where the check and the predicates of the sets cover every fact. -/
theorem no_solution_of_reachedC {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    {res : List (String × Nat × String × Sexp)}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    (hall : r.facts.all (setJustCoveredN r (nestZsOf (srcNestQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) ++
        depRefsOf (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (srcDepQs checked (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) ++
        callRefsOf (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (srcCallQs res r (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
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
        CallOk G O (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] bs) (srcCallQs res r (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_reachedCTr sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hLc hX
    (trustedFacts_of_all hall)

end Inox.SetTypings
