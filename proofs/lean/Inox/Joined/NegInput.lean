/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffInput
public import Inox.Joined.DropGuards
public import Inox.Joined.QuotModel
public import Inox.Joined.QuotTypes
public import Inox.Joined.Applications.Refined
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Inputs whose constraints negate quantifiers

A constraint that says that a quantifier doesn't hold is one on values of the variables that the
quantifier binds: `(not (forall ((x T)) b))` holds where `b` fails for some `x`. `InputRead.negated` is the
input that has these variables among its own, and the constraints on them. Its solutions extend
those of the input (`inputSolution_negated`), so that an input has no solution if this one has none.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasQuotients NoFn cmpSorts detB detBs inList allCtors fieldTysB ctorSort)

/-- What says that `b` fails: a Boolean where `bo` and `b` is one. -/
def notE (bo : Bool) (b : Expr) : Expr := if bo && onlyBool b then .Not b else .PropNot b

/-- What says that all of `qs` hold: a Boolean where `bo` and they are. -/
def allE (bo : Bool) (qs : List Expr) : Expr := if bo && qs.all onlyBool then .And qs else .PropAnd qs

/-- The constraint `q` with what says that the body of the quantifier `t` fails, for its conjuncts that say
that `t` does, `n` deep: as Booleans where they are and `bo`, and else as propositions. -/
def openNeg (bo : Bool) (t : Expr) : Nat → Expr → Expr
  | 0, q => q
  | n + 1, .PropAnd qs => allE bo (qs.map (openNeg bo t n))
  | _ + 1, .PropNot (.Forall ps b) => if exprEq 1000 (.Forall ps b) t then notE bo b else .PropNot (.Forall ps b)
  | _ + 1, q => q

/-- The values of the type `T` hold no function: the instances of sorts that it reaches have fields of
types without functions. -/
def fnFreeB (P : Program) (T : Ty) : Bool :=
  let W := adtReach (pCs P) (pSs P) ((pSs P).length * 8 + 16) [] (adtsOf T)
  W.all (fun p => allCtors P p.1 fun c => match fieldTysB P c p.2 with
    | some ts => detBs (inList W) ts
    | none => true) && detB (inList W) T

/-- The variables of the parameters `ps` can be ones of the input `R`: they are none of its variables, nor in
its constraints and in the types of its variables, and their types are ones that don't mention others, of values
without functions where `nf`. -/
def negOk [ByResults] (nf : Bool) (R : InputRead) (ps : List Param) : Bool :=
  !ps.isEmpty && (param_types ps).all (fun T => inTy R.program T && (!nf || fnFreeB R.program T)) &&
    (param_ids ps).all fun w => !(R.vars.map Prod.fst).contains w && (R.funTys.lookup w).isNone &&
      R.query.all (fun q => !occurs_free w q) && R.vars.all fun p => !occurs_free_type w (R.tyOf p.1 p.2)

/-- The input `R` with the variables of the first quantifier that its constraints negate, of values without functions
where `nf`. -/
def InputRead.openFirst [ByResults] (nf : Bool) (R : InputRead) : Option InputRead :=
  (R.query.flatMap (conjNegs 100)).findSome? fun t => match t with
    | .Forall ps b => if negOk nf R ps then
        some { R.addVars (param_ids ps) (param_types ps) with
          query := R.query.map (openNeg nf (.Forall ps b) 100) } else none
    | _ => none

/-- `InputRead.openFirst`, at most `n` times. -/
def InputRead.openAll [ByResults] (nf : Bool) : Nat → InputRead → InputRead
  | 0, R => R
  | n + 1, R => match R.openFirst nf with
    | some R' => R'.openAll nf n
    | none => R

/-- The input `R` after its simplifications, with the variables of the quantifiers that its constraints
negate among its own. -/
def InputRead.negated [ByResults] (R : InputRead) : InputRead :=
  InputRead.openAll true 100 { R with query := R.final, simps := [] }

/-- The input `R` has constraints that negate quantifiers whose variables can be its own, and the input that has
these has no other function values. The types of its variables are ones whose constraints are lowered after
their simplifications (`final_of_solution`). -/
def negCheck [ByResults] (R : InputRead) : Bool :=
  R.negated.vars.length != R.vars.length && R.funTysOk && (!R.negated.hasFns || R.hasFns) &&
    (!R.negated.cmpVars (cmpSorts R.program) || R.cmpVars (cmpSorts R.program)) &&
    R.vars.all (fun p => isFoTy p.2 || isFunArrow p.2 && !R.loose p.2) && cmpSortsB R.program &&
    (Inox.Quotient.ctors R.program).any fun k => (sort_equality R.program (Inox.Quotient.ctorId k)).isSome

/-! ## The values of the variables -/

theorem fnFreeB_ok {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {T : Ty}
    (h : fnFreeB P T = true) (he : erase T = T) {E : List Binding} {v : Value}
    (hv : O.has_type P (.Env [] E) v T = true) : NoFn v := by
  unfold fnFreeB at h
  generalize adtReach _ _ _ [] (adtsOf T) = W at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hv' := Inox.Quotient.hasE_of_type hT hO _ v (Nat.lt_succ_self _) _ (.Env [] E) _ (Nat.lt_succ_self _) hv
  simp only [env_types, Inox.QEquiv.resolveT_nil, he] at hv'
  refine Inox.Quotient.noFn_hasE (W := inList W) (fun s θ c k fs hs hk ts hf => ?_) hv' h.2
  have hc : ctorSort P c = some s := by
    cases P; simp only [Inox.Quotient.ctors] at hk; simp only [ctorSort, hk]
  have := Inox.Quotient.allCtors_ok (h.1 _ (Inox.Quotient.inList_mem hs)) hc
  simpa [Inox.Quotient.fieldTysB_eq, hf] using this

/-- A value without functions holds none. -/
theorem noFn_holds {v f : Value} (h : Inox.Quotient.Holds v f) : NoFn v → False := by
  induction h with
  | fn => intro h; cases h with | scalar h => cases h
  | tuple hm _ ih => intro h; cases h with | scalar h => cases h | tup h => exact ih (h _ hm)
  | adt hm _ ih => intro h; cases h with | scalar h => cases h | adt h => exact ih (h _ hm)
  | entry hm _ ih => intro h; cases h with | scalar h => cases h | map _ h _ => exact ih (h _ _ hm)
  | default _ ih => intro h; cases h with | scalar h => cases h | map _ _ h => exact ih h

/-- Values of the types of parameters whose types mention no variables are of these types in the environment
without variables. -/
theorem params_closed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {ps : List Param} {vs : List Value} {E : List Binding}, (∀ T ∈ param_types ps, erase T = T) →
      O.params_have_types P (.Env [] E) vs ps = true → O.have_types P (.Env [] []) vs (param_types ps) = true
  | [], [], _, _, _ => (Inox.Lowered.have_types_iff hO hTW).2 .nil
  | [], _ :: _, _, _, h | .Param _ _ :: _, [], _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param x T :: ps, v :: vs, E, he, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true, env_bind] at h
    refine (Inox.Lowered.have_types_iff hO hTW).2 (.cons ?_ ((Inox.Lowered.have_types_iff hO hTW).1
      (params_closed hO hTW (fun U hU => he U (.tail _ hU)) h.2)))
    have := hTW.respecting _ _ (sq_erased (P := P) (he T (.head _)) [] E v)
    simp only [Oracle.answer] at this
    rw [this]; exact h.1

/-! ## The constraints -/

section
variable {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {bo : Bool}

theorem notE_true {b : Expr} (h : ftruth G O P m env b = .Ok false) :
    ftruth G O P m env (notE bo b) = .Ok true := by
  unfold notE
  split
  · next hb =>
    rw [Bool.and_eq_true] at hb
    have := Inox.FMono.ftruth_bool h fun v hv => onlyBool_ok hb.2 hv
    refine Inox.FMono.ftruth_of_bool ?_
    rw [fevalA]; simp [feval_boolA, this]
  · rw [ftruthA, h]; rfl

theorem allE_true {qs : List Expr} (h : ∀ q ∈ qs, ftruth G O P m env q = .Ok true) :
    ftruth G O P m env (allE bo qs) = .Ok true := by
  unfold allE
  split
  · next hb =>
    rw [Bool.and_eq_true] at hb
    refine Inox.FMono.ftruth_of_bool ?_
    rw [fevalA]
    exact feval_and_all fun q hq => Inox.FMono.ftruth_bool (h q hq) fun v hv =>
      onlyBool_ok (List.all_eq_true.mp hb.2 q hq) hv
  · rw [ftruthA]
    clear * - h
    induction qs with
    | nil => rw [ftruth_allA]
    | cons q qs ih =>
      rw [ftruth_allA, h q (.head _)]
      simpa using ih fun q hq => h q (.tail _ hq)

theorem openNeg_true {ps : List Param} {b : Expr} (hb : ftruth G O P m env b = .Ok false) :
    ∀ {n : Nat} {q : Expr}, ftruth G O P m env q = .Ok true →
      ftruth G O P m env (openNeg bo (.Forall ps b) n q) = .Ok true
  | 0, _, h => h
  | n + 1, q, h => by
    unfold openNeg
    split
    · exact h
    · next hn =>
      cases hn
      rw [ftruthA] at h
      refine allE_true fun q hq => ?_
      obtain ⟨q0, h0, rfl⟩ := List.mem_map.mp hq
      exact openNeg_true hb (ftruth_all_mem h q0 h0)
    · split
      · next he =>
        cases exprEq_eq _ _ _ he
        exact notE_true hb
      · exact h
    · exact h

end

/-! ## The solutions -/

/-- A solution of the input extends to one of the input with the variables of a quantifier that its
constraints negate, whose values hold no function where `nf`. -/
theorem inputSolution_openFirst [ByResults] {O : Oracle} (hO : O.Sound) {nf : Bool} {R R' : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    (h : R.openFirst nf = some R') {vs : List Value} (hsol : InputSolution O R vs) :
    R'.program = R.program ∧ ∃ xs, InputSolution O R' (vs ++ xs) ∧ (nf = true → ∀ x ∈ xs, NoFn x) := by
  unfold InputRead.openFirst at h
  obtain ⟨t, ht, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  next ps b =>
  split at h
  swap
  · cases h
  next hok =>
  cases h
  refine ⟨rfl, ?_⟩
  simp only [negOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨-, hTs⟩, hfr⟩ := hok
  have hfr : FreshFor R (param_ids ps) := fun w hw =>
    ⟨by simpa using (hfr w hw).1.1.1, (hfr w hw).1.1.2, (hfr w hw).1.2, (hfr w hw).2⟩
  obtain ⟨q0, hq0, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨-, bs, hbs, hq⟩ := id hsol
  obtain ⟨m0, hm0⟩ := hq q0 hq0
  obtain ⟨_, _, he, hf⟩ := conjNegs_false hm0 ht
  cases he
  obtain ⟨xs, hxs, m1, hm1⟩ := forall_false hO hf
  obtain ⟨hm1, _, _, cs, he, hcs, hext⟩ := finst_ok hm1
  cases he
  rw [hext] at hm1
  have hc : capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)) =
      .Env [] (env_vars (capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  rw [hc] at hxs
  have hxs := params_closed hO hTW (fun T hT => inTy_erase (hTs T hT).1) hxs
  have hlen : (param_ids ps).length = (param_types ps).length := by
    clear * -
    induction ps with
    | nil => rfl
    | cons p ps ih => cases p; simp [param_ids, param_types, ih]
  have hxl : (param_ids ps).length = xs.length :=
    hlen.trans ((Inox.Lowered.have_types_iff hO hTW).1 hxs).length_eq.symm
  rw [bind_all_zip hxl] at hcs
  cases hcs
  obtain ⟨⟨h1, bs', hbs', hq'⟩, hb'⟩ :=
    inputSolution_addVars hO hTW hR hsol (fun T hT => (hTs T hT).1) hlen hxs hfr hbs
  cases hbs'.symm.trans hb'
  -- the body fails at the values
  have hbf : ftruth noGraph O R.program m1 (.Env [] (bs ++ zipBinds (param_ids ps) xs)) b = .Ok false := by
    rw [← hm1]
    refine ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 b (Nat.lt_succ_self _) m1 [] _ _ fun z _ => ?_).symm
    rw [append_env_eq]
    by_cases hz : z ∈ param_ids ps
    · obtain ⟨v, hv⟩ := lookup_bind_all_mem (bind_all_zip hxl) z hz
      have hn : z ∉ R.vars.map Prod.fst := (hfr z hz).1
      rw [lookup_append_of_ok hv, lookup_append_of_ne (keys_bind_all hbs z hn), hv]
    · rw [lookup_append_fresh hbs (lookup_zipBinds_not hz), lookup_append_of_ne (keys_bind_all (bind_all_zip hxl) z hz)]
  refine ⟨xs, ⟨h1, _, hb', fun q hqm => ?_⟩, ?_⟩
  · obtain ⟨q1, h1, rfl⟩ := List.mem_map.mp hqm
    obtain ⟨n, hn⟩ := hq' q1 h1
    refine ⟨max n m1, openNeg_true ?_ ?_⟩
    · exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_right n m1) _ _).ok hbf
    · exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n m1) _ _).ok hn
  · intro hnf x hx
    have := (Inox.Lowered.have_types_iff hO hTW).1 hxs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < (param_types ps).length := this.length_eq ▸ hi
    have hT := hTs _ (List.getElem_mem hi')
    exact fnFreeB_ok hTW hO (by simpa [hnf] using hT.2) (inTy_erase hT.1) (List.forall₂_iff_get.mp this |>.2 i hi hi')

/-- The variables of a quantifier that a constraint negates change only the variables and the constraints. -/
theorem openFirst_shape [ByResults] {nf : Bool} {R R' : InputRead} (h : R.openFirst nf = some R') :
    ∃ qs vars, R' = { R with query := qs, vars := vars } := by
  unfold InputRead.openFirst at h
  obtain ⟨t, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h
  · cases h

theorem inputSolution_openAll [ByResults] {O : Oracle} (hO : O.Sound) {nf : Bool} : ∀ {n : Nat} {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R], O.TypingWF R.program → (ByResults.on → ResTold O R.program) →
    ∀ {vs : List Value}, InputSolution O R vs →
    (R.openAll nf n).program = R.program ∧ ∃ xs, InputSolution O (R.openAll nf n) (vs ++ xs) ∧ (nf = true → ∀ x ∈ xs, NoFn x)
  | 0, _, _, _, _, _, _, h => ⟨rfl, [], by simpa [InputRead.openAll] using h, by simp⟩
  | n + 1, R, hK, hI, hTW, hR, vs, h => by
    unfold InputRead.openAll
    split
    · next R' hR' =>
      obtain ⟨hP, xs, hx, hn⟩ := inputSolution_openFirst hO hTW hR hR' h
      have : KeepsAdmitted O R'.program := hP ▸ hK
      have : InterpsOk O R' := by
        obtain ⟨qs, vars, rfl⟩ := openFirst_shape hR'
        exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
      obtain ⟨hP', ys, hy, hm⟩ := inputSolution_openAll hO (n := n) (hP ▸ hTW) (hP ▸ hR) hx
      refine ⟨hP'.trans hP, xs ++ ys, by rwa [← List.append_assoc], fun hnf x h => ?_⟩
      exact (List.mem_append.mp h).elim (hn hnf x) (hm hnf x)
    · exact ⟨rfl, [], by simpa using h, by simp⟩

/-- The variables of quantifiers that the constraints negate change only the variables and the constraints. -/
theorem openAll_shape [ByResults] {nf : Bool} : ∀ (n : Nat) (R : InputRead),
    ∃ qs vars, R.openAll nf n = { R with query := qs, vars := vars }
  | 0, R => ⟨R.query, R.vars, rfl⟩
  | n + 1, R => by
    unfold InputRead.openAll
    split
    · next R' hR' =>
      obtain ⟨qs, vars, rfl⟩ := openFirst_shape hR'
      obtain ⟨qs', vars', h⟩ := openAll_shape n { R with query := qs, vars := vars }
      exact ⟨qs', vars', h⟩
    · exact ⟨R.query, R.vars, rfl⟩

/-- A solution of the input whose function values are congruent gives one of the input that has the
variables of the quantifiers that its constraints negate. -/
theorem inputSolution_negated [ByResults] {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    (h : negCheck R = true) {C : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop}
    {pc : Bool} (hA : HasQuotients R.program → R.QuotientsOk O C pc) {vs : List Value}
    (hC : HasQuotients R.program → ∀ v ∈ vs, R.Congruent O v) (hsol : InputSolution O R vs) :
    R.negated.program = R.program ∧ ∃ vs', InputSolution O R.negated vs' ∧ ∀ v ∈ vs', R.negated.Congruent O v := by
  simp only [negCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hft⟩, hfn⟩, hcv⟩, hvT⟩, hcmp⟩, hq⟩ := h
  have hHQ : HasQuotients R.program := by
    obtain ⟨k, -, h⟩ := List.any_eq_true.mp hq
    obtain ⟨f, h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, f, h⟩
  have hS := sortsCmp_cmpSorts hcmp
  obtain ⟨bs, hbs, hfin⟩ := final_of_solution hO hEC hRsp hTW (stepGt_sub hO hTW) hft (fun p hp => (hvT p hp).imp_right (·.1))
    (selfs_refl hO hTW hS (fun x hx T hT => by
      obtain ⟨T', hT', h, -⟩ := R.selfs_spec hx
      cases hT.symm.trans hT'
      exact h) (hA hHQ).quots.choose_spec.2) hsol
  have : KeepsAdmitted O ({ R with query := R.final, simps := [] } : InputRead).program := ‹KeepsAdmitted O R.program›
  have : InterpsOk O { R with query := R.final, simps := [] } :=
    ⟨InterpsOk.typed (O := O) (R := R), InterpsOk.fit O (R := R), InterpsOk.noOpaque (R := R),
      InterpsOk.lams (R := R), fun _ _ _ _ h => nomatch h⟩
  obtain ⟨hP, xs, hx, hn⟩ := inputSolution_openAll hO (nf := true) (n := 100)
    (R := { R with query := R.final, simps := [] }) hTW hR ⟨hsol.1, bs, hbs, hfin⟩
  refine ⟨hP, _, hx, fun v hv f hf hF => ?_⟩
  have hP : R.negated.program = R.program := hP
  rw [hP]
  rcases List.mem_append.mp hv with hv | hv
  · have h := hC hHQ v hv f hf (hfn.resolve_left
      (by rw [show R.negated.hasFns = true from hF]; decide))
    exact ⟨h.1, fun hc => h.2 (hcv.resolve_left (by rw [hc]; decide))⟩
  · exact (noFn_holds hf (hn rfl v hv)).elim

/-! ## The kinds of the functions and the interpretations

`InputRead.negated` reads neither the kinds of the functions of the input nor the interpretations of its
uninterpreted functions. -/

section
variable [ByResults]

theorem openAll_comm {nf : Bool} {f : InputRead → InputRead} (hq : ∀ R, (f R).query = R.query)
    (hn : ∀ R ps, negOk nf (f R) ps = negOk nf R ps) (hs : ∀ R ws Ts qs,
      ({ (f R).addVars ws Ts with query := qs } : InputRead) = f { R.addVars ws Ts with query := qs }) :
    ∀ (n : Nat) (R : InputRead), (f R).openAll nf n = f (R.openAll nf n)
  | 0, _ => rfl
  | n + 1, R => by
    have h : (f R).openFirst nf = (R.openFirst nf).map f := by
      unfold InputRead.openFirst
      rw [hq]
      induction R.query.flatMap (conjNegs 100) with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.findSome?_cons]
        cases t with
        | Forall ps b =>
          have h := hn R ps
          cases hc : negOk nf R ps with
          | false =>
            rw [hc] at h
            simp only [h, hc, Bool.false_eq_true, ite_false]
            exact ih
          | true =>
            rw [hc] at h
            simp only [h, hc, ite_true, hs, Option.map_some]
        | _ => exact ih
    simp only [InputRead.openAll, h]
    cases R.openFirst nf with
    | none => rfl
    | some R' => exact openAll_comm hq hn hs n R'

theorem negated_interps (R : InputRead) (is : List Interpretation) :
    ({ R with interps := is } : InputRead).negated = { R.negated with interps := is } :=
  openAll_comm (f := fun R => { R with interps := is }) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) 100
    { R with query := R.final, simps := [] }

theorem negated_kinds (R : InputRead) (sigs : List (Id × List LK × LK)) (rd : Bool × Bool) :
    ({ R with sigs := sigs, reading := rd } : InputRead).negated =
      { R.negated with sigs := sigs, reading := rd } :=
  openAll_comm (f := fun R => { R with sigs := sigs, reading := rd }) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) 100 { R with query := R.final, simps := [] }

omit [ByResults] in
mutual
theorem compOk_kinds (R : InputRead) (sigs : List (Id × List LK × LK)) (rd : Bool × Bool) :
    ∀ T : Ty, InputRead.compOk { R with sigs := sigs, reading := rd } T = R.compOk T
  | .RefinementType _ T _ => by simp only [InputRead.compOk, compOk_kinds R sigs rd T]
  | .SigmaType ps U => by simp only [InputRead.compOk, compsOk_kinds R sigs rd ps, compOk_kinds R sigs rd U]
  | .TupleType Ts => by simp only [InputRead.compOk, compOkAll_kinds R sigs rd Ts]
  | .FunctionType _ _ | .PiType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _
  | .BagType _ | .MapType _ _ | .ADTType _ _ | .PropType => by simp only [InputRead.compOk]; rfl
theorem compsOk_kinds (R : InputRead) (sigs : List (Id × List LK × LK)) (rd : Bool × Bool) :
    ∀ ps : List Param, InputRead.compsOk { R with sigs := sigs, reading := rd } ps = R.compsOk ps
  | [] => rfl
  | .Param _ T :: ps => by
    simp only [InputRead.compsOk, compOk_kinds R sigs rd T, compsOk_kinds R sigs rd ps]
theorem compOkAll_kinds (R : InputRead) (sigs : List (Id × List LK × LK)) (rd : Bool × Bool) :
    ∀ Ts : List Ty, InputRead.compOkAll { R with sigs := sigs, reading := rd } Ts = R.compOkAll Ts
  | [] => rfl
  | T :: Ts => by simp only [InputRead.compOkAll, compOk_kinds R sigs rd T, compOkAll_kinds R sigs rd Ts]
end

theorem negCheck_kinds (R : InputRead) (sigs : List (Id × List LK × LK)) (rd : Bool × Bool) :
    negCheck { R with sigs := sigs, reading := rd } = negCheck R := by
  unfold negCheck InputRead.funTysOk
  simp only [negated_kinds, compOk_kinds]
  rfl

theorem negated_refined (R : InputRead) (l : List Id) (a : List (List Param × Expr × List Param)) :
    ({ R with refined := l, admLams := a } : InputRead).negated = { R.negated with refined := l, admLams := a } :=
  openAll_comm (f := fun R => { R with refined := l, admLams := a }) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) 100 { R with query := R.final, simps := [] }

omit [ByResults] in
mutual
theorem compOk_refined (R : InputRead) (l : List Id) (a : List (List Param × Expr × List Param)) :
    ∀ T : Ty, InputRead.compOk { R with refined := l, admLams := a } T = R.compOk T
  | .RefinementType _ T _ => by simp only [InputRead.compOk, compOk_refined R l a T]
  | .SigmaType ps U => by simp only [InputRead.compOk, compsOk_refined R l a ps, compOk_refined R l a U]
  | .TupleType Ts => by simp only [InputRead.compOk, compOkAll_refined R l a Ts]
  | .FunctionType _ _ | .PiType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _
  | .BagType _ | .MapType _ _ | .ADTType _ _ | .PropType => by simp only [InputRead.compOk]; rfl
theorem compsOk_refined (R : InputRead) (l : List Id) (a : List (List Param × Expr × List Param)) :
    ∀ ps : List Param, InputRead.compsOk { R with refined := l, admLams := a } ps = R.compsOk ps
  | [] => rfl
  | .Param _ T :: ps => by
    simp only [InputRead.compsOk, compOk_refined R l a T, compsOk_refined R l a ps]
theorem compOkAll_refined (R : InputRead) (l : List Id) (a : List (List Param × Expr × List Param)) :
    ∀ Ts : List Ty, InputRead.compOkAll { R with refined := l, admLams := a } Ts = R.compOkAll Ts
  | [] => rfl
  | T :: Ts => by simp only [InputRead.compOkAll, compOk_refined R l a T, compOkAll_refined R l a Ts]
end

theorem negCheck_refined (R : InputRead) (l : List Id) (a : List (List Param × Expr × List Param)) :
    negCheck { R with refined := l, admLams := a } = negCheck R := by
  unfold negCheck InputRead.funTysOk
  simp only [negated_refined, compOk_refined]
  rfl

end

end Inox.Joined
