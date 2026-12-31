/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CapTypes
public import Inox.Certify.Lambdas
public import Inox.Joined.EvalAdmitted
public import Inox.Joined.SimpSame
public import Inox.Rules.FailOk
public import Inox.TypedTerms.PairTypes
import all Inox.FEval
import all Inox.Rules.LamCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Lambdas that are equal where the terms they capture are

`lamPairs` gives, of two lambdas of the query or of the bodies of functions, the pairs of terms whose
equality makes them equal: the bodies of the lambdas of the input are the same once simplified, up to
the names of the variables (`Inox.Joined.sameBodies`), and the pairs are the terms of the variables
that this match pairs. The codes of the lambdas are then the same (`lamPairs_eq`), as the graph of the
link gives a lambda the code of its closure in any values of the input that are lowered to those that
the query passes for the captured variables (`LamSrc.At`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- A lambda of the input that the query names: whether its value is a closure that applies its code
(`clo`), its parameters and body, the function that its applications call, the kinds of the variables
that it captures, these variables, with those of the query and their terms, and which of them are
variables of the query itself (`qry`). -/
structure LamSrc where
  clo : Bool
  ps : List Param
  b : Expr
  h : Id
  kd : Id → LK
  caps : List LiftCap
  qry : Id → Bool

/-- What names a lambda of the input in the query: a variable of the query, or the call of a function
that lifts a lambda of the body of a function, at the terms of `caps`, whose constants `defs` defines, and which have values
where evaluation goes through `calls`. -/
inductive LamRef where
  | var (c : Id)
  | call (s : Sig) (caps : List LiftCap) (defs : List (SmtTerm × SmtTerm)) (calls : List SmtTerm)

/-- The calls that evaluation has to go through for the values that the lambda captures. -/
def LamRef.calls : LamRef → List SmtTerm
  | .var _ => []
  | .call _ _ _ W => W

/-- The lambda of the input that `n` names, if the link lifts no let with it. -/
def lamSrc? (R : InputRead) (L : Link) (D : List Data) (Γ : List (Id × Ty)) : LamRef → Option LamSrc
  | .var c => match lamInfo L c with
    | some (clo, ps, b, h) =>
      if (lamCaps L c).all fun p => (Γ.lookup p.2).isSome then
        some ⟨clo, ps, b, h, (L.sig R).lamKind c, (lamCaps L c).map fun p =>
          let T := (Γ.lookup p.2).getD .IntegerType
          ⟨p.1, p.2, T, .UConst (nm p.2) (trT D T)⟩, fun _ => true⟩
      else none
    | none => none
  | .call s caps _ _ => match (L.sig R).lams s.name with
    | some (ps, b, .code h) => if ((L.sig R).lamDefs s.name).isEmpty then
        some ⟨false, ps, b, h, (L.sig R).lamKind s.name, caps, fun _ => false⟩
      else none
    | _ => none

/-- The variables that the lambda that `n` names captures have values of the input in the query. -/
def srcOkB (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : LamRef → Bool
  | .var c => match lamInfo L c with
    | some (_, ps, b, _) => (lamCaps L c).all fun p =>
        occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) && L.capOk R c p
    | none => false
  | .call s caps defs W =>
    dataCheck D && decide (((lamCaps L s.name).map Prod.fst) = caps.map LiftCap.src) &&
    decide (caps.map LiftCap.src).Nodup &&
    caps.all (fun p => capTermB R L D S Γ defs W 1000 ((L.sig R).lamKind s.name p.src) p.ty p.tm) &&
    S.any fun s' => decide (s'.name = s.name) && decide ((s'.toDef D).ty = (s.toDef D).ty) &&
      !s'.prop && tysBeq (s'.params.map Prod.snd) (caps.map LiftCap.ty)

theorem srcOkB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    srcOkB R (L.withInBs bs) = srcOkB R L := by
  funext D S Γ n
  have h : (L.withInBs bs).capData R = L.capData R := funext fun T =>
    capData_congr (L := L) (L' := L.withInBs bs) (R := R) (R' := R)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) T
  cases n
  · simp only [srcOkB, Link.capOk, h]
    rfl
  · simp only [srcOkB, sig_inBs, capTermB_inBs]
    rfl

theorem srcOkB_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    srcOkB { R with interps := is } L = srcOkB R L := by
  funext D S Γ n
  have h : L.capData { R with interps := is } = L.capData R := funext fun T =>
    capData_congr (L := L) (L' := L) (R := R) (R' := { R with interps := is }) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) T
  cases n
  · simp only [srcOkB, Link.capOk, h]
    rfl
  · simp only [srcOkB, sig_interps, capTermB_interps]

/-- `srcOkB`, whether the link lowers the refinements of the results of uninterpreted functions or
not. -/
def srcOkC (R : InputRead) (r : TermSteps) (L0 : Link) (n : LamRef) : Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  srcOkB R { L0 with ur := [] } (dataOf r) (sigsR r) Γ n &&
    srcOkB R (L0.withRefs R r) (dataOf r) (sigsR r) Γ n

/-- `srcOkC`, of a lambda whose captures have values wherever the query names it. -/
def srcOk2 (R : InputRead) (r : TermSteps) (L0 : Link) (n : LamRef) : Bool :=
  n.calls.isEmpty && srcOkC R r L0 n

theorem srcOk2_ok {R : InputRead} {r : TermSteps} {L0 : Link} {n : LamRef} (h : srcOk2 R r L0 n = true) :
    srcOkC R r L0 n = true ∧ ∀ {P : SmtTerm → Prop}, ∀ c ∈ n.calls, P c := by
  simp only [srcOk2, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.2, fun c hc => by rw [h.1] at hc; cases hc⟩

theorem srcOkC_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    srcOkC { R with interps := is } r L = srcOkC R r L := by
  funext n
  simp only [srcOkC, srcOkB_interps, withRefs_interps]

theorem srcOk2_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    srcOk2 { R with interps := is } r L = srcOk2 R r L := by
  funext n
  simp only [srcOk2, srcOkC_interps]

/-- The clause that the start `q.1` of an instance of the call `q.2` makes known, of the defining
equation `e` of the function of the call: where the start holds, the call gives a value, so the
failure term of the body of the function at the arguments of the call (`failO`, with the terms `call`
for the calls of the body) is false. -/
def callNoFail (call : Id → List SmtTerm → SmtTerm) (D : List Data) (S : List Sig)
    (q : SmtTerm × SmtTerm) (e : Equation) :
    Option SmtTerm :=
  let s := sigOf e
  let us := smtArgs q.2
  let φ := failO D S call s.params (Inox.Bridge.bodyOf e)
  if (!s.app && decide (spine (.UConst (nm s.name) (s.toDef D).ty) us = q.2) && noBinder φ &&
      paramsB (ptys D s.params) us) = true then
    let φ' := substSmt (bindParams (ptys D s.params) us) φ
    if __smtx_typeof φ' = .Bool then some (.imp q.1 (.not φ')) else none
  else none

/-- The clauses of `callNoFail` of the starts of the instances of calls that are targets of
`Enables` steps, whose meaning in the intended model is that the calls give values, with `false` for the
calls of the bodies. -/
def callNoFailClauses (r : TermSteps) : List SmtTerm :=
  (Inox.Rules.callsI r).flatMap fun q =>
    if __smtx_typeof q.1 = .Bool then
      (funEqs r).filterMap (callNoFail (fun _ _ => .Boolean false) (dataOf r) (sigsR r) q)
    else []

/-- The calls of functions that lift lambdas (`lift`) in what the starts of calls say of the bodies of their
functions (`callNoFailClauses`): the query can define one constant for several of these calls that are
equal. -/
def bodyLams (r : TermSteps) (lift : Id → Bool) : List SmtTerm :=
  let fs := (sigsR r).filterMap fun s =>
    if lift s.name && !s.params.isEmpty then some (nm s.name, s.params.length) else none
  if fs.isEmpty then [] else (subtermsOf (callNoFailClauses r)).filter fun t => match smtHead t with
    | .UConst f _ => fs.any fun p => p.1 == f && p.2 == (smtArgs t).length
    | _ => false

/-- The condition that the definition `d` holds and `g` too. A test that holds is one with the value `true`. -/
def defGuard (d : SmtTerm × SmtTerm) (g : SmtTerm) : SmtTerm :=
  if d.2 = .Boolean true then .and d.1 g else .and (.eq d.1 d.2) g

theorem defGuards {M : SmtModel} {g : SmtTerm} : ∀ {ds : List (SmtTerm × SmtTerm)},
    __smtx_model_eval M (ds.foldr defGuard g) = SmtValue.Boolean true →
      ∀ d ∈ ds, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true
  | [], _ => fun _ hd => (List.not_mem_nil hd).elim
  | (a, b) :: ds, h => by
    simp only [List.foldr_cons, defGuard] at h
    refine List.forall_mem_cons.mpr ?_
    split at h
    · next hb =>
      subst hb
      obtain ⟨h1, h2⟩ := (eval_and_true_iff M _ _).mp h
      exact ⟨by simp [__smtx_model_eval, __smtx_model_eval_eq, native_veq, h1], defGuards h2⟩
    · obtain ⟨h1, h2⟩ := (eval_and_true_iff M _ _).mp h
      exact ⟨h1, defGuards h2⟩

/-- The tests of the constructors that the selections in `ts` need, of the datatypes `D` with others. -/
def selTests (D : List Data) (ts : List SmtTerm) : List SmtTerm :=
  ((ts.flatMap subterms).filterMap fun
    | .Apply (.DtSel s dd i _) a =>
      if D.any fun d => decide (nm d.name = s) && decide (1 < d.ctors.length) then
        some (.Apply (.DtTester s dd i) a) else none
    | _ => none).dedup

/-- The lambda of the input that the term `t` names: a call of a function that lifts one, whose captures
steps of the certificate, `ds`, define, where `tups` are the constructors of tuples. For the captures whose types don't tell
that they have values, `m` says what else the name is for: nothing where it is 0, that the tests hold of the selections in
the captures where it is 1, and that evaluation goes through the calls in them too where it is 2. -/
def callName (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (ds : List (SmtTerm × SmtTerm))
    (tups : List native_String) (m : Nat) (t : SmtTerm) : Option (LamName LamRef) :=
  match smtHead t with
  | .UConst f _ => (S.find? fun s => decide (nm s.name = f)).bind fun s =>
    if ((L.sig R).lams s.name).isSome && decide ((smtArgs t).length = s.params.length) then
      let caps := ((lamCaps L s.name).zip (s.params.zip (smtArgs t))).map
        fun (p, q, u) => (⟨p.1, q.1, q.2, u⟩ : LiftCap)
      let defs := ((smtArgs t).flatMap (defsIn tups ds 1000)).dedup
      let us := if m = 0 then [] else (caps.filter fun p => !(kind D p.ty).isSome || !invTyB D p.ty ||
        ((L.sig R).lamKind s.name p.src matches .code _)).flatMap fun p =>
          [p.tm] ++ (defsIn tups ds 1000 p.tm).map Prod.snd
      let ts := selTests D us
      let W := if m = 2 then ((us.flatMap subterms).dedup.filter fun u =>
        (callParts R L D S u).any (·.1.isSome) && (cutKind R L D S [] u).isNone) else []
      if (m = 1 && ts.isEmpty) || (m = 2 && W.isEmpty) then none else
        let defs := defs ++ ts.map (·, .Boolean true)
        some ⟨defs.foldr defGuard (.Boolean true),
          spine (.UConst (nm s.name) (s.toDef D).ty) (caps.map LiftCap.tm), .call s caps defs W⟩
    else none
  | _ => none

/-- The terms of the type and the kind of each capture of `n`, with the definitions of their constants. -/
def LamRef.capTerms (L : Link) (D : List Data) (Γ : List (Id × Ty)) (n : LamRef) :
    List (Ty × SmtTerm × List (SmtTerm × SmtTerm)) :=
  match n with
  | .var c => (lamCaps L c).filterMap fun p => (Γ.lookup p.2).map fun T => (T, .UConst (nm p.2) (trT D T), [])
  | .call _ caps defs _ => caps.map fun p => (p.ty, p.tm, defs)

/-- The lambda that `n` names where the captures of it that may have no value are equal to ones of `us` that have: this
is all that its code reads of them, so that it is one of the values of these. -/
def equalNames (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (us : List (Ty × SmtTerm × List (SmtTerm × SmtTerm))) (n : LamName LamRef) : List (LamName LamRef) :=
  match n.ref with
  | .call s caps defs _ =>
    let ok (Δ : List (SmtTerm × SmtTerm)) (p : LiftCap) (u : SmtTerm) :=
      capTermB R L D S Γ Δ [] 1000 ((L.sig R).lamKind s.name p.src) p.ty u
    let bad := caps.filter fun p => !ok defs p p.tm
    if bad.isEmpty || decide (2 < bad.length) then [] else
      ((bad.foldl (fun l p =>
        let vs := us.filter fun u => tyBeq u.1 p.ty && !decide (u.2.1 = p.tm) && valueSortB u.2.1 && ok u.2.2 p u.2.1
        l.flatMap fun Δ => vs.map fun u => Δ ++ (p.tm, u.2.1) :: u.2.2) [[]]).map fun Δ => (defs ++ Δ).dedup).map fun Δ =>
          ⟨Δ.foldr defGuard (.Boolean true), spine (.UConst (nm s.name) (s.toDef D).ty) (caps.map LiftCap.tm),
            .call s caps Δ []⟩
  | _ => []

/-- The lambdas that the term `t` names (`callName`), also where its captures are equal to the terms `us`, if they may
have no value. -/
def callNames (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ds : List (SmtTerm × SmtTerm))
    (tups : List native_String) (us : List (Ty × SmtTerm × List (SmtTerm × SmtTerm))) (t : SmtTerm) :
    List (LamName LamRef) :=
  match callName R L D S ds tups 0 t with
  | none => []
  | some n => n :: if srcOkB R L D S Γ n.ref then [] else
      [1, 2].filterMap (fun m => callName R L D S ds tups m t) ++ equalNames R L D S Γ us n

/-- The definitions of the steps of `r`. -/
def freshDefs (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  r.fresh.filterMap fun
    | .define k rhs => some (__eo_to_smt k, __eo_to_smt rhs)
    | _ => none

/-- The constructors of the tuples of `D`. -/
def tupCtors (D : List Data) : List native_String := (D.filter (·.tuple)).map fun d => nm d.name

/-- The names of the lambdas of the input in the query: the variables that the link matches with lambdas,
the calls that steps of the certificate define constants as, those of the bodies of the functions of calls
that start (`bodyLams`), and the functions of no parameters that lift closed lambdas, which
the bodies of other lambdas call. -/
def lamNames (R : InputRead) (r : TermSteps) (L : Link) : List (LamName LamRef) :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let ds := freshDefs r
  let tups := tupCtors D
  let vars : List (LamName LamRef) := ((L.lc ++ L.lm).map Prod.fst).eraseDups.filterMap fun c => (Γ.lookup c).map fun C =>
    ⟨.Boolean true, .UConst (nm c) (trT D C), .var c⟩
  let bs := (bodyLams r fun f => ((L.sig R).lams f).isSome).filter fun t => !ds.any fun d => decide (d.2 = t)
  let ts := (ds ++ bs.map fun t => (t, t)).map Prod.snd
  let us := (vars ++ ts.filterMap (callName R L D S ds tups 0)).flatMap fun n => n.ref.capTerms L D Γ
  vars ++ ((S.filter fun s => s.params.isEmpty && ((L.sig R).lams s.name).isSome).map fun s =>
    ⟨.Boolean true, .UConst (nm s.name) (s.toDef D).ty, .call s [] [] []⟩) ++
  ts.flatMap (callNames R L D S Γ ds tups us)

/-- The lambdas that calls in the clauses `C` lift, as in the instances of a quantifier that the query
assumes, other than those of `lamNames`. -/
def lamNamesIn (R : InputRead) (r : TermSteps) (L : Link) (C : List SmtTerm) : List (LamName LamRef) :=
  let D := dataOf r
  let ns := lamNames R r L
  let cs := ns.map (·.code)
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  ((C.flatMap appTerms).uniqT.filter (!cs.contains ·)).flatMap
    (callNames R L D (sigsR r) Γ (freshDefs r) (tupCtors D) (ns.flatMap fun n => n.ref.capTerms L D Γ))

theorem callNames_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    callNames { R with interps := is } L = callNames R L := by
  have h : callName { R with interps := is } L = callName R L := by
    funext D S ds tups m t
    simp only [callName, sig_interps, callParts_interps, cutKind_interps]
  funext D S Γ ds tups us t
  simp only [callNames, equalNames, h, srcOkB_interps, capTermB_interps, sig_interps]

theorem lamNames_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamNames { R with interps := is } r L = lamNames R r L := by
  have h : callName { R with interps := is } L = callName R L := by
    funext D S ds tups m t
    simp only [callName, sig_interps, callParts_interps, cutKind_interps]
  simp only [lamNames, callNames_interps, h, sig_interps]

theorem lamNamesIn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamNamesIn { R with interps := is } r L = lamNamesIn R r L := by
  funext C
  simp only [lamNamesIn, callNames_interps, lamNames_interps]

/-- The lambdas of `lamNames` and those of `lamNamesIn`. -/
def lamNamesOf (R : InputRead) (r : TermSteps) (L : Link) (C : List SmtTerm) : List (LamName LamRef) :=
  lamNames R r L ++ lamNamesIn R r L C

theorem callName_eq {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {ds : List (SmtTerm × SmtTerm)} {tups : List native_String} {us : List (Ty × SmtTerm × List (SmtTerm × SmtTerm))}
    {t : SmtTerm} {n : LamName LamRef} (h : n ∈ callNames R L D S Γ ds tups us t) :
    ∃ s caps defs W, n = ⟨defs.foldr defGuard (.Boolean true),
      spine (.UConst (nm s.name) (s.toDef D).ty) (caps.map LiftCap.tm), .call s caps defs W⟩ := by
  have key : ∀ {m n}, callName R L D S ds tups m t = some n → ∃ s caps defs W, n = ⟨defs.foldr defGuard (.Boolean true),
      spine (.UConst (nm s.name) (s.toDef D).ty) (caps.map LiftCap.tm), .call s caps defs W⟩ := by
    intro m n h
    unfold callName at h
    split at h
    swap
    · cases h
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    rw [Option.ite_none_left_eq_some] at h
    cases h.2
    exact ⟨s, _, _, _, rfl⟩
  unfold callNames at h
  split at h
  · cases h
  next n0 h0 =>
  rcases List.mem_cons.mp h with rfl | h
  · exact key h0
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨m, -, h⟩ := List.mem_filterMap.mp h
    exact key h
  unfold equalNames at h
  split at h
  swap
  · cases h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨Δ, -, rfl⟩ := List.mem_map.mp h
  exact ⟨_, _, _, _, rfl⟩

theorem lamNames_mem {R : InputRead} {r : TermSteps} {L : Link} {C : List SmtTerm} {n : LamName LamRef}
    (h : n ∈ lamNamesOf R r L C) :
    (∃ c C, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C ∧
      n = ⟨.Boolean true, .UConst (nm c) (trT (dataOf r) C), .var c⟩) ∨
    ∃ s caps defs W, n = ⟨defs.foldr defGuard (.Boolean true),
      spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (caps.map LiftCap.tm), .call s caps defs W⟩ := by
  rcases List.mem_append.mp h with h | h
  swap
  · obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
    exact .inr (callName_eq h)
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨c, -, h⟩ := List.mem_filterMap.mp h
      obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inl ⟨c, C, hC, rfl⟩
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨s, [], [], [], rfl⟩
  · obtain ⟨d, -, h⟩ := List.mem_flatMap.mp h
    exact .inr (callName_eq h)

/-- The types of the variables of the body of the lambda `s`, whose parameters are of the types `Ts`:
those of the parameters, and those that the kinds of the captured variables tell. -/
def LamSrc.tys (s : LamSrc) (R : InputRead) (L : Link) (Ts : List Ty) : List (Id × Ty) :=
  (param_ids s.ps).zip Ts ++ s.caps.filterMap fun p => (capDTy R L (s.kd p.src)).map (p.src, ·)

/-- The kinds whose values need no table of the constructors: those of primitive values and of codes. -/
def plainKind (k : LK) : Bool := primParam k || (k matches .code _)

theorem has_plain {T T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {k : LK} {v : Value}
    (hk : plainKind k = true) (h : Has T Cd k v) : Has T' Cd k v := by
  cases h <;> first
    | (simp [plainKind, primParam] at hk; done)
    | (constructor; done)
    | (constructor; assumption)

/-- The table without constructors and function values. -/
def plainTab : Inox.Simplified.KindTab := ⟨fun _ _ => none, fun _ => [], fun _ => none, fun _ => none⟩

/-- The kind of the values of the type `T`, of the integers and the Booleans. -/
def primTyKind (T : Ty) : Option LK :=
  match erase T with
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | _ => none

/-- The variables of the body of the lambda `s` that surely have values, with their kinds: those of the types `Γ`, and the
captured ones. -/
def LamSrc.plains (s : LamSrc) (Γ : List (Id × Ty)) : List (Id × LK) :=
  (Γ.map Prod.fst).filterMap (fun x => ((ibVarTy Γ x).bind primTyKind).map (x, ·)) ++ s.caps.filterMap fun p =>
    if p.src ∈ param_ids s.ps then none else if plainKind (s.kd p.src) then some (p.src, s.kd p.src) else none

/-- What holds of the variables of the body of the lambda `s`, whose parameters are of the types `Ts`:
those whose values are of a datatype with one constructor are of this constructor, by their types or by
the kinds of the captured variables, and the others have values of their kinds (`LamSrc.plains`). -/
def LamSrc.facts (s : LamSrc) (R : InputRead) (L : Link) (Ts : List Ty) : List Inox.Simplified.Fact :=
  .kinded plainTab (s.plains (s.tys R L Ts)) :: (ctorFacts R.ctors (s.tys R L Ts) ++ s.caps.filterMap fun p =>
    if p.src ∈ param_ids s.ps then none else
    match kindClass R L 1 (s.kd p.src) with
    | .data c _ => some (.holds (.IsConstructor (.Variable p.src) c))
    | _ => none)

/-- The names of the parameters of `s` are distinct, and so are those of the captured variables, which
are free in the lambda. -/
def LamSrc.okB (s : LamSrc) : Bool :=
  decide (param_ids s.ps).Nodup && decide (s.caps.map LiftCap.src).Nodup &&
    s.caps.all fun p => occurs_free p.src (.Lambda s.ps s.b)

/-- The pairs of free variables of the match of `e` with `f` (`pair_expr`), if they match: no type
parameter is bound, so that each is the same as itself alone. -/
def lamPairsOf (e f : Expr) : Option (List IdPair) :=
  (Inox.TypedTerms.pairEx (exprDepth e + 1) [] [] [] e f).join

theorem lamPairsOf_eq {e f : Expr} {xs : List IdPair} (h : lamPairsOf e f = some xs) :
    pair_expr [] [] [] e f = some xs :=
  Inox.TypedTerms.pairEx_eq (Option.join_eq_some_iff.mp h)

/-- A type that the semantics compares (`EqTy`) and that holds no map over Booleans or bit-vectors
(`finFreeD`): its values of one SMT value have one normal form `canonD`. -/
def EqTyF (D : List Data) (T : Ty) : Prop := EqTy D T ∧ finFreeD D T = true

/-- The terms of the captured variables `x` of `s1` and `y` of `s2`, if they are of one kind and one
type, of values that the equality of Logos tells apart, or are one variable of the query. -/
def capPair (D : List Data) (s1 s2 : LamSrc) : IdPair → Option (SmtTerm × SmtTerm)
  | .IdPair x y => match s1.caps.find? (·.src == x), s2.caps.find? (·.src == y) with
    | some p1, some p2 =>
      if (s1.kd x).eqB (s2.kd y) && tyBeq p1.ty p2.ty &&
          (eqTyCheck D p1.ty && finFreeD D p1.ty || s1.qry p1.src && s2.qry p2.src && p1.id == p2.id) then some (p1.tm, p2.tm)
      else none
    | _, _ => none

/-- The variables of `xs` that are paired with one variable are the same. -/
def pairsFn (xs : List IdPair) : Bool :=
  xs.all fun | .IdPair x y => xs.all fun | .IdPair x' y' => y != y' || x == x'

/-- The bodies that the steps of the input make of that of `s`, whose arguments are of the types `Ts`. -/
def LamSrc.bodies (R : InputRead) (L : Link) (s : LamSrc) (Ts : List Ty) : List Expr :=
  sameBodies R (s.tys R L Ts) (s.facts R L Ts) s.ps s.b

/-- The lists of pairs of terms whose equalities make the lambdas `s1` and `s2` equal, one for each two
of the bodies `B s1` and `B s2` that match; where the results are of a type that `resOkB` refuses, of the
bodies of the lambdas themselves, whose closures are then equivalent. -/
def srcPairs (R : InputRead) (L : Link) (D : List Data) (B : LamSrc → List Ty → List Expr) (s1 s2 : LamSrc) :
    List (List (SmtTerm × SmtTerm)) :=
  match L.appTy R s1.h with
  | some (.FunctionType Ts U) =>
    if s1.clo == s2.clo && s1.h == s2.h && decide (s1.ps.length = s2.ps.length) &&
        !L.jfTy (erase (L.dTy R s1.h)) && s1.okB && s2.okB then
      let fo := resOkB R U
      let c2s := if fo then B s2 Ts else [s2.b]
      (if fo then B s1 Ts else [s1.b]).flatMap fun c1 => c2s.filterMap fun c2 =>
        match lamPairsOf (.Lambda s1.ps c1) (.Lambda s2.ps c2) with
        | some xs => if pairsFn xs && xs.all fun p => (capPair D s1 s2 p).isSome then
            some (xs.filterMap (capPair D s1 s2)) else none
        | none => none
    else []
  | _ => []

section
variable [inst : Inox.Bridge.FunTyping]

/-- The environment of the closures of `s` where the captured variables have the values `w`. -/
def LamSrc.vars (s : LamSrc) (w : LiftCap → Value) : List Binding :=
  Inox.Classes.zipBind (s.caps.map LiftCap.src) (s.caps.map w)

/-- The closure of `s` where the captured variables have the values `w`. -/
def LamSrc.closure (s : LamSrc) (w : LiftCap → Value) : Value :=
  .ClosureV s.ps s.b (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))

/-- The term `u` has in `M` the value of the code `j` of the lambda `s`: the terms of the captured
variables have the values `v` of values of the query, to which the values `w` of the input are lowered,
and `j` is the code of the closure in any values of the input that are lowered to these, or to
values that the equality of Logos finds the same. -/
def LamSrc.At (s : LamSrc) (R : InputRead) (L : Link) (O : Oracle) (D : List Data) (bs : List Binding)
    (M : SmtModel) (u : SmtTerm) : Prop :=
  ∃ (w v : LiftCap → Value) (j : Int),
    (∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
      HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p) ∧
      (s.qry p.src = true → lookup_var bs p.id = .Ok (v p))) ∧
    __smtx_model_eval M u =
      trV D ((if s.clo then mkClo s.h (Inox.Lowered.fnParams s.ps.length) else .IntV) j) ∧
    ∀ w' v' : LiftCap → Value,
      (∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) s.kd p.src (w' p) (v' p) ∧
        (v' p = v p ∨ EqTyF D p.ty ∧ HasV D (v' p) p.ty ∧ trV D (v' p) = trV D (v p))) →
      ∃ B, codesAt (linkCT O (linkCd O R.program) R L) s.h
          (codesT O R.program (linkCd O R.program)) j = some B ∧
        B (s.closure w') ∧ CodeTy O R L s.h (s.closure w')

/-- `LamSrc.At`, of the code of the class of the closures: the closures of `s` in any values of the input that
are lowered to those of the captured variables have the code that `u` names at the type of `s`. -/
def LamSrc.Coded (s : LamSrc) (R : InputRead) (L : Link) (O : Oracle) (D : List Data) (bs : List Binding)
    (M : SmtModel) (u : SmtTerm) : Prop :=
  ∃ (w v : LiftCap → Value) (j : Int),
    (∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
      HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p) ∧
      (s.qry p.src = true → lookup_var bs p.id = .Ok (v p))) ∧
    __smtx_model_eval M u =
      trV D ((if s.clo then mkClo s.h (Inox.Lowered.fnParams s.ps.length) else .IntV) j) ∧
    ∀ w' v' : LiftCap → Value,
      (∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) s.kd p.src (w' p) (v' p) ∧
        (v' p = v p ∨ EqTyF D p.ty ∧ HasV D (v' p) p.ty ∧ trV D (v' p) = trV D (v p))) →
      SelfT O R.program (erase (L.dTy R s.h)) (s.closure w') ∧
        chainCodeT O R.program (erase (L.dTy R s.h)) (s.closure w') = j

/-- The class of a function value of the code `j` of the dispatcher `h`. -/
theorem code_of_codesAt {R : InputRead} {L : Link} {O : Oracle} {h : Id} {j : Int} {B : Value → Prop} {c : Value}
    (hj : codesAt (linkCT O (linkCd O R.program) R L) h (codesT O R.program (linkCd O R.program)) j = some B)
    (hb : B c) (hc : CodeTy O R L h c) (hq : L.jfTy (erase (L.dTy R h)) = false) :
    SelfT O R.program (erase (L.dTy R h)) c ∧ chainCodeT O R.program (erase (L.dTy R h)) c = j := by
  refine ⟨(codeTy_val hc).selfT, ?_⟩
  rcases standsFor_codesAt hj hb with ⟨T', hT', hcd⟩ | ⟨h, -⟩
  · rw [← hcd, linkCd, hT']
  · rw [hq] at h
    cases h

theorem LamSrc.At.coded {s : LamSrc} {R : InputRead} {L : Link} {O : Oracle} {D : List Data}
    {bs : List Binding} {M : SmtModel} {u : SmtTerm} (h : s.At R L O D bs M u)
    (hq : L.jfTy (erase (L.dTy R s.h)) = false) : s.Coded R L O D bs M u := by
  obtain ⟨w, v, j, hv, he, hB⟩ := h
  refine ⟨w, v, j, hv, he, fun w' v' hw => ?_⟩
  obtain ⟨B, hj, hb, hc⟩ := hB w' v' hw
  exact code_of_codesAt hj hb hc hq

theorem LamSrc.lookup_vars {s : LamSrc} (hs : s.okB = true) (w : LiftCap → Value) :
    ∀ p ∈ s.caps, lookup_var (s.vars w) p.src = .Ok (w p) := by
  intro p hp
  simp only [LamSrc.okB, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨_, h1, rfl⟩ := exists_of_forall₂ (lookups_zipBind LiftCap.src hs.1.2
    (Inox.Joined.forall₂_of_map (P := fun a v => v = w a) w s.caps fun _ _ => rfl)) p hp
  exact h1

theorem LamSrc.lookup_captured {s : LamSrc} (hs : s.okB = true) (w : LiftCap → Value) :
    ∀ p ∈ s.caps, lookup_var (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))) p.src =
      .Ok (w p) := by
  intro p hp
  have hf := hs
  simp only [LamSrc.okB, Bool.and_eq_true, List.all_eq_true] at hf
  simp only [capture, env_vars]
  rw [Inox.Canon.lookup_sort_trim (hf.2 p hp)]
  exact LamSrc.lookup_vars hs w p hp

/-- The variables of the body of `s` have values of their types. -/
theorem LamSrc.ctxH {s : LamSrc} {O : Oracle} {R : InputRead} {L : Link} [CloOk R L] (hs : s.okB = true) {Ts : List Ty}
    {w : LiftCap → Value} (hw : ∀ p ∈ s.caps, Has (L.sig R).kinds (CodeTy O R L) (s.kd p.src) (w p))
    {xs : List Value} (hxs : TCVL O R.program (erase_all Ts) xs) {bx : List Binding}
    (hb : bind_all (param_ids s.ps) xs = .Ok bx) :
    CtxH O R.program (s.tys R L Ts) (.Env []
      (append_env bx (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))))) := by
  refine ⟨_, rfl, fun x T hx => ?_⟩
  rw [LamSrc.tys, ibVarTy_append] at hx
  rcases bind_tys (tcvl_forall₂ hxs) hb (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))) with
    ⟨T', v, h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h1] at hx
    cases hx
    exact ⟨v, h2, h3.weak⟩
  · rw [h1, Option.none_or] at hx
    have hT := ibVarTy_pair hx
    obtain ⟨c', hc', he'⟩ := List.mem_filterMap.mp hT
    obtain ⟨V', hV', he'⟩ := Option.map_eq_some_iff.mp he'
    cases he'
    refine ⟨w c', ?_, ((tcv_of_cap (hw c' hc')).1 _ hV').weak⟩
    rw [lookup_bind_not _ hb h2]
    exact LamSrc.lookup_captured hs w c' hc'

/-- The facts of the variables of the body of `s` hold. -/
theorem has_int {A : Ask} {P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {v : Value}
    (h : TCVA A P .IntegerType v) : Has T Cd .int v := by
  cases h with
  | base h => cases v <;> simp [baseV] at h; constructor

theorem has_bool {A : Ask} {P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {v : Value}
    (h : TCVA A P .BooleanType v) : Has T Cd .bool v := by
  cases h with
  | base h => cases v <;> simp [baseV] at h; constructor

theorem LamSrc.factsH {s : LamSrc} {O : Oracle} {R : InputRead} {L : Link} [CloOk R L] (hs : s.okB = true) {Ts : List Ty}
    {w : LiftCap → Value} (hw : ∀ p ∈ s.caps, Has (L.sig R).kinds (CodeTy O R L) (s.kd p.src) (w p))
    {xs : List Value} (hxs : TCVL O R.program (erase_all Ts) xs) {bx : List Binding}
    (hb : bind_all (param_ids s.ps) xs = .Ok bx) (As : Asm) (m : Int) :
    ∀ f ∈ s.facts R L Ts, f.Holds (A := As) O R.program m (.Env []
      (append_env bx (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))))) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · refine ⟨CodeTy O R L, fun q hq => ?_, ⟨fun _ _ _ _ h => by simp [plainTab] at h, fun _ _ _ _ h => by simp [plainTab] at h⟩,
      fun _ _ _ _ h => by simp [plainTab] at h⟩
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨x, -, hq⟩ := List.mem_filterMap.mp hq
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨T, hT, hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨vars, he, hv⟩ := LamSrc.ctxH hs hw hxs hb
      cases he
      obtain ⟨v, hx, ht⟩ := hv x T hT
      refine ⟨v, hx, ?_⟩
      unfold primTyKind at hk
      split at hk
      · next h => cases hk; rw [h] at ht; exact has_int ht
      · next h => cases hk; rw [h] at ht; exact has_bool ht
      · cases hk
    · obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp hq
      split at hq
      · cases hq
      next hnp =>
      split at hq
      swap
      · cases hq
      next hk =>
      cases hq
      exact ⟨w p, by rw [env_vars, lookup_bind_not _ hb hnp]; exact LamSrc.lookup_captured hs w p hp, has_plain hk (hw p hp)⟩
  rcases List.mem_append.mp hf with hf | hf
  · exact ctorFacts_hold m (LamSrc.ctxH hs hw hxs hb) f hf
  · obtain ⟨p, hp, hf⟩ := List.mem_filterMap.mp hf
    split at hf
    · cases hf
    next hnp =>
    split at hf
    swap
    · cases hf
    next c ks hk =>
    cases hf
    have hi := kindClass_is (n := 1) (hw p hp)
    rw [hk] at hi
    obtain ⟨tps, vs, hv, -⟩ := hi
    have hl := LamSrc.lookup_captured hs w p hp
    rw [hv] at hl
    generalize env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b)) = E at hl
    simp [Inox.Simplified.Fact.Holds, fevalA, env_vars, lookup_bind_not _ hb hnp, hl]

theorem find_src {l : List LiftCap} (hn : (l.map LiftCap.src).Nodup) {p : LiftCap} (hp : p ∈ l) :
    l.find? (·.src == p.src) = some p := by
  cases h : l.find? (·.src == p.src) with
  | none => exact absurd (List.find?_eq_none.mp h p hp) (by simp)
  | some p' =>
    have h1 := List.find?_some h
    exact congrArg _ (List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some h) hp (by simpa using h1))

theorem srcPairs_ok {R : InputRead} {L : Link} {D : List Data} {s1 s2 : LamSrc}
    {ts : List (SmtTerm × SmtTerm)} {B : LamSrc → List Ty → List Expr}
    (h : ts ∈ srcPairs R L D B s1 s2) : s1.okB = true ∧ s2.okB = true := by
  unfold srcPairs at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.1.2, hc.2⟩

/-- **Lambdas whose terms of `srcPairs` are equal have one code.** -/
theorem srcPairs_eq {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {L : Link} [CloOk R L]
    {D : List Data} (hD : DataOk D) {bs : List Binding} {M : SmtModel} {s1 s2 : LamSrc} {u1 u2 : SmtTerm}
    (h1 : s1.Coded R L O D bs M u1) (h2 : s2.Coded R L O D bs M u2)
    {B : LamSrc → List Ty → List Expr} (hB : ∀ s Ts, ∀ c ∈ B s Ts, c ∈ s.bodies R L Ts)
    {ts : List (SmtTerm × SmtTerm)} (hts : ts ∈ srcPairs R L D B s1 s2)
    (ht : ∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) :
    __smtx_model_eval M u1 = __smtx_model_eval M u2 := by
  unfold srcPairs at hts
  split at hts
  swap
  · cases hts
  next Ts U hT =>
  split at hts
  swap
  · cases hts
  next hc =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hclo, hh⟩, hlen⟩, hqf⟩, ok1⟩, ok2⟩ := hc
  obtain ⟨c1, hc1, hts⟩ := List.mem_flatMap.mp hts
  obtain ⟨c2, hc2, hts⟩ := List.mem_filterMap.mp hts
  split at hts
  swap
  · cases hts
  next xs hxs =>
  split at hts
  swap
  · cases hts
  next hp =>
  cases hts
  rw [Bool.and_eq_true] at hp
  obtain ⟨hfn, hp⟩ := hp
  obtain ⟨w1, v1, j1, hv1, he1, hB1⟩ := h1
  obtain ⟨w2, v2, j2, hv2, he2, hB2⟩ := h2
  have hn2 := ok2
  simp only [LamSrc.okB, Bool.and_eq_true, decide_eq_true_eq] at hn2
  have pair : ∀ x y, IdPair.IdPair x y ∈ xs → ∃ p1 ∈ s1.caps, ∃ p2 ∈ s2.caps, p1.src = x ∧ p2.src = y ∧
      s1.kd x = s2.kd y ∧ p1.ty = p2.ty ∧ trV D (v1 p1) = trV D (v2 p2) ∧
      (EqTyF D p1.ty ∨ v1 p1 = v2 p2) := by
    intro x y hm
    have h := List.all_eq_true.mp hp _ hm
    obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h
    have htt := ht t (List.mem_filterMap.mpr ⟨_, hm, h⟩)
    simp only [capPair] at h
    split at h
    swap
    · cases h
    next p1 p2 hf1 hf2 =>
    split at h
    swap
    · cases h
    next hc =>
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hk, hty⟩, hc⟩ := hc
    have m1 := List.mem_of_find?_eq_some hf1
    have m2 := List.mem_of_find?_eq_some hf2
    obtain ⟨-, -, e1, l1⟩ := hv1 p1 m1
    obtain ⟨-, -, e2, l2⟩ := hv2 p2 m2
    refine ⟨p1, m1, p2, m2, by simpa using List.find?_some hf1, by simpa using List.find?_some hf2,
      LK.eqB_eq _ _ hk, tyBeq_eq _ _ hty, ?_, ?_⟩
    · rw [← e1, ← e2]
      exact htt fun r => by rw [e2]; exact trV_ne_regLanV D _ r
    · rcases hc with hc | ⟨⟨q1, q2⟩, hid⟩
      · exact .inl ⟨eqTy_of_check hD hc.1, hc.2⟩
      · have := l1 q1
        rw [hid, l2 q2] at this
        exact .inr (Result.Ok.inj this).symm
  -- the values of the captured variables of `s2`: those of `s1` for the variables that are paired
  have hw : ∀ p2 ∈ s2.caps, ∃ w v, (CapVal (L.sig R) (codesT O R.program (linkCd O R.program))
        (CodeTy O R L) (linkCT O (linkCd O R.program) R L) s2.kd p2.src w v ∧
      (v = v2 p2 ∨ EqTyF D p2.ty ∧ HasV D v p2.ty ∧ trV D v = trV D (v2 p2))) ∧
      ∀ x, IdPair.IdPair x p2.src ∈ xs → ∃ p1 ∈ s1.caps, p1.src = x ∧ w = w1 p1 := by
    intro p2 m2
    by_cases hx : ∃ x, IdPair.IdPair x p2.src ∈ xs
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨p1, m1, p2', m2', rfl, hs, hk, hty, htr, hor⟩ := pair x _ hx
      obtain rfl := List.inj_on_of_nodup_map hn2.1.2 m2' m2 hs
      refine ⟨w1 p1, v1 p1, ⟨?_, ?_⟩, fun x' hx' => ⟨p1, m1, ?_, rfl⟩⟩
      · have := (hv1 p1 m1).1
        simpa only [CapVal, hk] using this
      · rcases hor with h | h
        · exact .inr ⟨hty ▸ h, hty ▸ (hv1 p1 m1).2.1, htr⟩
        · exact .inl h
      · have := List.all_eq_true.mp (List.all_eq_true.mp hfn _ hx) _ hx'
        simpa using this
    · exact ⟨w2 p2, v2 p2, ⟨(hv2 p2 m2).1, .inl rfl⟩, fun x h => absurd ⟨x, h⟩ hx⟩
  have : Nonempty Value := ⟨.UnitV⟩
  choose! w' v' hwv hwx using hw
  obtain ⟨hs1, hj1⟩ := hB1 w1 v1 fun p hp => ⟨(hv1 p hp).1, .inl rfl⟩
  obtain ⟨hs2, hj2⟩ := hB2 w' v' hwv
  have hdT : erase (L.dTy R s1.h) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  have hcs : CSame O R.program (.FunctionType (erase_all Ts) (erase U)) (s1.closure w1)
      (s2.closure w') := by
    have hev := clo_ev_pairs (vs := env_vars (capture (.Env [] (s1.vars w1)) (.Lambda s1.ps s1.b)))
      (vs' := env_vars (capture (.Env [] (s2.vars w')) (.Lambda s2.ps s2.b))) (lamPairsOf_eq hxs) fun x y hm => ?_
    · cases hU : resOkB R U with
      | true =>
        rw [hU, ite_eq_left rfl] at hc1 hc2
        exact csame_of_bodies hO hTW (fun e => stepGt_ext (instsOf_ok hO hTW) e) (resOkB_spec hU) (hB _ _ _ hc1) (hB _ _ _ hc2) (hdT ▸ hs1) (hdT ▸ hh ▸ hs2)
          (fun ys hys bx hbx => LamSrc.ctxH ok1 (fun p hp => (hv1 p hp).1.1) hys hbx)
          (fun ys hys bx hbx => LamSrc.ctxH ok2 (fun p hp => (hwv p hp).1.1) hys hbx)
          (fun ys hys bx hbx => LamSrc.factsH ok1 (fun p hp => (hv1 p hp).1.1) hys hbx)
          (fun ys hys bx hbx => LamSrc.factsH ok2 (fun p hp => (hwv p hp).1.1) hys hbx) hev
      | false =>
        simp only [hU, Bool.false_eq_true, ite_false, List.mem_singleton] at hc1 hc2
        subst hc1 hc2
        exact .step ⟨hdT ▸ hs1, hdT ▸ hh ▸ hs2, .inr hev⟩
    obtain ⟨p1, m1, p2, m2, rfl, rfl, -⟩ := pair x y hm
    obtain ⟨p1', m1', hs, he⟩ := hwx p2 m2 _ hm
    have l1 := LamSrc.lookup_captured ok1 w1 p1' m1'
    have l2 := LamSrc.lookup_captured ok2 w' p2 m2
    rw [← hs, l1, l2, he]
    exact Inox.Equivalent.eqv_refl _
  have hj : j1 = j2 := by
    rw [← hh, hdT] at hj2
    rw [hdT] at hj1
    rw [← hj1, ← hj2, chainCodeT_eq hcs]
  rw [he1, he2, hclo, hh, hlen, hj]

/-- The code of a lambda of the query is that of its closures (`LamSrc.At`). -/
theorem queryLam_at {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) (hDo : DataOk (dataOf r)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {c : Id} {C : Ty}
    (hc : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C)
    (hf : srcOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.var c) = true) {s : LamSrc}
    (hs : lamSrc? R L (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.var c) = some s)
    (hok : s.okB = true) :
    s.At R L O (dataOf r) bs M (.UConst (nm c) (trT (dataOf r) C)) := by
  generalize hΓ : varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query = Γ at *
  simp only [lamSrc?] at hs
  simp only [srcOkB] at hf
  split at hs
  swap
  · cases hs
  next clo ps b h hi =>
  simp only [hi] at hf
  split at hs
  swap
  · cases hs
  next hsome =>
  cases hs
  obtain ⟨⟨vs0, ws, B, hcv, -, -, -, hcap⟩, hall⟩ := lamVarAll_of_info hL (hΓ.symm ▸ hbs) hi hf
  let val (l : List Binding) (x : Id) : Value := match lookup_var l x with
    | .Ok v => v
    | _ => .UnitV
  have hval : ∀ {l : List Binding} {x : Id} {v : Value}, lookup_var l x = .Ok v → val l x = v :=
    fun h => by simp only [val, h]
  have hp : ∀ p ∈ lamCaps L c, lookup_var vs0 p.1 = .Ok (val vs0 p.1) ∧
      lookup_var bs p.2 = .Ok (val bs p.2) ∧ CapVal (L.sig R) (codesT O R.program (linkCd O R.program))
        (CodeTy O R L) (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c) p.1 (val vs0 p.1)
        (val bs p.2) := by
    intro p hp
    obtain ⟨v, w, h1, h2, h3⟩ := exists_of_forall₂ hcap p hp
    rw [hval h1, hval h2]
    exact ⟨h1, h2, h3⟩
  have hty : ∀ p ∈ lamCaps L c, Γ.lookup p.2 = some ((Γ.lookup p.2).getD .IntegerType) := by
    intro p hp
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hsome p hp)
    rw [hT]
    rfl
  have hws : ws = (lamCaps L c).map fun p => val bs p.2 := by
    clear * - hcap hval
    generalize lamCaps L c = as at hcap ⊢
    induction hcap with
    | nil => rfl
    | cons h _ ih => obtain ⟨w, -, h2, -⟩ := h; rw [List.map_cons, hval h2, ← ih]
  have hnat : ∀ p ∈ lamCaps L c, HasV (dataOf r) (val bs p.2) ((Γ.lookup p.2).getD .IntegerType) :=
    fun p hm => hEnv _ _ (hty p hm) _ (hp p hm).2.1
  refine ⟨fun p => val vs0 p.src, fun p => val bs p.id, _, fun p hm => ?_, hV c C hc _ hcv,
    fun w' v' hw => ?_⟩
  · obtain ⟨p', hm', rfl⟩ := List.mem_map.mp hm
    exact ⟨(hp p' hm').2.2, hnat p' hm', hV _ _ (hty p' hm') _ (hp p' hm').2.1,
      fun _ => (hp p' hm').2.1⟩
  · have hl := LamSrc.lookup_vars hok w'
    refine hall _ ws ((lamCaps L c).map fun p =>
      v' ⟨p.1, p.2, (Γ.lookup p.2).getD .IntegerType, .UConst (nm p.2)
        (trT (dataOf r) ((Γ.lookup p.2).getD .IntegerType))⟩) (hcap.imp fun _ _ ⟨_, _, h, _⟩ => h)
      (Inox.Joined.forall₂_of_map _ _ fun p hm =>
        ⟨_, hl _ (List.mem_map_of_mem hm), (hw _ (List.mem_map_of_mem hm)).1⟩) ?_
    rw [hws, List.map_map, List.map_map]
    refine List.map_congr_left fun p hm => ?_
    rcases (hw _ (List.mem_map_of_mem hm)).2 with h | ⟨hE, h1, h2⟩
    · exact congrArg canonD h
    · exact (trV_canonD_eq hDo hE.1 h1 (hnat p hm) (noFin_hasV hE.2 h1)
        (noFin_hasV hE.2 (hnat p hm))).mp h2

/-- The value of the call that names a lambda of the body of a function is the code of the function value
of the lambda (`letsFn`) in any values of the input that are lowered to those that the call passes, where the
definitions of the constants of what it captures hold. -/
theorem liftedLam_val {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] {sg : Sig} {caps : List LiftCap} {defs : List (SmtTerm × SmtTerm)} {W : List SmtTerm}
    (h : srcOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.call sg caps defs W) = true)
    {ps : List Param} {b : Expr} {hd : Id} (hlk : (L.sig R).lams sg.name = some (ps, b, .code hd))
    (hg : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    (hW : ∀ c ∈ W, CallsBack O R L G (linkProgram R r L0) ∧ Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M c) :
    ∃ (w v : LiftCap → Value) (j : Int),
      (∀ p ∈ caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind sg.name) p.src (w p) (v p) ∧
        HasV (dataOf r) (v p) p.ty ∧ __smtx_model_eval M p.tm = trV (dataOf r) (v p)) ∧
      __smtx_model_eval M (spine (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) (caps.map LiftCap.tm)) =
        .Numeral j ∧
      ∀ w' v' : LiftCap → Value,
        (∀ p ∈ caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
            (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind sg.name) p.src (w' p) (v' p) ∧
          (v' p = v p ∨ EqTyF (dataOf r) p.ty ∧ HasV (dataOf r) (v' p) p.ty ∧
            trV (dataOf r) (v' p) = trV (dataOf r) (v p))) →
        ∃ B, codesAt (linkCT O (linkCd O R.program) R L) hd
            (codesT O R.program (linkCd O R.program)) j = some B ∧
          B (letsFn O R.program ((L.sig R).lamDefs sg.name) ps b
            (Inox.Classes.zipBind (caps.map LiftCap.src) (caps.map w'))) ∧
          CodeTy O R L hd (letsFn O R.program ((L.sig R).lamDefs sg.name) ps b
            (Inox.Classes.zipBind (caps.map LiftCap.src) (caps.map w'))) := by
  simp only [srcOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hD, hla⟩, hns⟩, hcaps⟩, s0, hs0, ⟨⟨hsn, hsd⟩, hsp⟩, hst⟩ := h
  have hst := tysBeq_eq _ _ hst
  have : Nonempty Value := ⟨.UnitV⟩
  have hval : ∀ p ∈ caps, ∃ v w, HasV (dataOf r) v p.ty ∧
      __smtx_model_eval M p.tm = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind sg.name p.src) w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ((L.sig R).lamKind sg.name p.src) w v
        (linkCT O (linkCd O R.program) R L) := fun p hp =>
    capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hg hW (hcaps p hp)
  choose! f wf hfv hfe hwf hwfk using hval
  -- the code in any values of the captured variables
  have key : ∀ w' v' : LiftCap → Value, (∀ p ∈ caps, HasV (dataOf r) (v' p) p.ty) →
      (∀ p ∈ caps, __smtx_model_eval M p.tm = trV (dataOf r) (v' p)) →
      (∀ p ∈ caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind sg.name) p.src (w' p) (v' p)) →
      ∃ j B, __smtx_model_eval M (spine (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) (caps.map LiftCap.tm)) = .Numeral j ∧
        codesAt (linkCT O (linkCd O R.program) R L) hd (codesT O R.program (linkCd O R.program)) j = some B ∧
        B (letsFn O R.program ((L.sig R).lamDefs sg.name) ps b
          (Inox.Classes.zipBind (caps.map LiftCap.src) (caps.map w'))) ∧
        CodeTy O R L hd (letsFn O R.program ((L.sig R).lamDefs sg.name) ps b
          (Inox.Classes.zipBind (caps.map LiftCap.src) (caps.map w'))) := by
    intro w' v' h1 h2 h3
    obtain ⟨-, -, hhas, v', hvk, -, hcode, -⟩ := liftCall_spec hO hL hty hS hP hcalls hs0
      (by simpa using hsp) (hsn ▸ hlk) (hsn ▸ hla) hst hns h1 h2
      (hsn ▸ fun p hp => (h3 p hp).1) (hsn ▸ fun p hp => (h3 p hp).2)
    rw [hsn] at hhas hvk hcode
    have hcd : CodeTy O R L hd (letsFn O R.program ((L.sig R).lamDefs sg.name) ps b
        (Inox.Classes.zipBind (caps.map LiftCap.src) (caps.map w'))) := by
      cases hhas; assumption
    obtain ⟨_, _, _, hclo⟩ := Inox.Joined.clo_of_code hcd
    obtain ⟨_, _, _, j, B, hcv, rfl, hj, hBj⟩ := vk_code_clo hvk
    rw [← hcv] at hBj
    refine ⟨j, B, ?_, hj, hBj, hcd⟩
    rw [hsd] at hcode
    exact hcode
  obtain ⟨j, -, hj, -⟩ := key wf f hfv hfe fun p hp => ⟨hwf p hp, hwfk p hp⟩
  refine ⟨wf, f, j, fun p hp => ⟨⟨hwf p hp, hwfk p hp⟩, hfv p hp, hfe p hp⟩, hj, fun w' v' hw' => ?_⟩
  obtain ⟨j', B, hj', hB⟩ := key w' v'
    (fun p hp => (hw' p hp).2.elim (fun h => h ▸ hfv p hp) fun h => h.2.1)
    (fun p hp => (hfe p hp).trans ((hw' p hp).2.elim (fun h => by rw [h]) fun h => h.2.2.symm))
    fun p hp => (hw' p hp).1
  rw [hj] at hj'
  cases hj'
  exact ⟨B, hB⟩

/-- The value of the call that names a lambda of the body of a function is the code of its closures
(`LamSrc.At`), where the definitions of the constants of what it captures hold. -/
theorem liftedLam_at {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] {sg : Sig} {caps : List LiftCap} {defs : List (SmtTerm × SmtTerm)} {W : List SmtTerm}
    (h : srcOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.call sg caps defs W) = true) {s : LamSrc}
    (hs : lamSrc? R L (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.call sg caps defs W) = some s)
    (hg : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    (hW : ∀ c ∈ W, CallsBack O R L G (linkProgram R r L0) ∧ Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M c) :
    s.At R L O (dataOf r) bs M
      (spine (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) (caps.map LiftCap.tm)) := by
  simp only [lamSrc?] at hs
  split at hs
  swap
  · cases hs
  next ps b hd hlk =>
  split at hs
  swap
  · cases hs
  next hds =>
  have hds : (L.sig R).lamDefs sg.name = [] := by simpa using hds
  cases hs
  obtain ⟨w, v, j, hv, hj, hB⟩ := liftedLam_val hO hL hty hS hP hbs hEnv hw hcalls hV h hlk hg hW
  simp only [hds, letsFn_nil hO] at hB
  exact ⟨w, v, j, fun p hp => ⟨(hv p hp).1, (hv p hp).2.1, (hv p hp).2.2, fun h => by cases h⟩, hj, hB⟩

end

end Inox.Certify
