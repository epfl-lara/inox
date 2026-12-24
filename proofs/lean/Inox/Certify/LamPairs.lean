/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Lambdas
public import Inox.Joined.SimpSame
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
that it captures, these variables, with those of the query and their terms, and whether the variables
are of the query itself (`qry`). -/
structure LamSrc where
  clo : Bool
  ps : List Param
  b : Expr
  h : Id
  kd : Id → LK
  caps : List LiftCap
  qry : Bool

/-- What names a lambda of the input in the query: a variable of the query, or the call of a function
that lifts a lambda of the body of a function, at the terms of `caps`, whose constants `defs` defines. -/
inductive LamRef where
  | var (c : Id)
  | call (s : Sig) (caps : List LiftCap) (defs : List (SmtTerm × SmtTerm))

/-- The lambda of the input that `n` names, if the link lifts no let with it. -/
def lamSrc? (R : InputRead) (L : Link) (D : List Data) (Γ : List (Id × Ty)) : LamRef → Option LamSrc
  | .var c => match lamInfo L c with
    | some (clo, ps, b, h) =>
      if (lamCaps L c).all fun p => (Γ.lookup p.2).isSome then
        some ⟨clo, ps, b, h, (L.sig R).lamKind c, (lamCaps L c).map fun p =>
          let T := (Γ.lookup p.2).getD .IntegerType
          ⟨p.1, p.2, T, .UConst (nm p.2) (trT D T)⟩, true⟩
      else none
    | none => none
  | .call s caps _ => match (L.sig R).lams s.name with
    | some (ps, b, .code h) => if ((L.sig R).lamDefs s.name).isEmpty then
        some ⟨false, ps, b, h, (L.sig R).lamKind s.name, caps, false⟩
      else none
    | _ => none

/-- The variables that the lambda that `n` names captures have values of the input in the query. -/
def srcOkB (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : LamRef → Bool
  | .var c => match lamInfo L c with
    | some (_, ps, b, _) => (lamCaps L c).all fun p =>
        occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) && L.capOk R c p
    | none => false
  | .call s caps defs =>
    dataCheck D && decide (((lamCaps L s.name).map Prod.fst) = caps.map LiftCap.src) &&
    decide (caps.map LiftCap.src).Nodup &&
    caps.all (fun p => capTermB R L D S Γ defs 1000 ((L.sig R).lamKind s.name p.src) p.ty p.tm) &&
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
def srcOk2 (R : InputRead) (r : TermSteps) (L0 : Link) (n : LamRef) : Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  srcOkB R { L0 with ur := [] } (dataOf r) (sigsR r) Γ n &&
    srcOkB R (L0.withRefs R r) (dataOf r) (sigsR r) Γ n

/-- The names of the lambdas of the input in the query: the variables that the link matches with lambdas,
and the calls that steps of the certificate define constants as. -/
def lamNames (R : InputRead) (r : TermSteps) (L : Link) : List (LamName LamRef) :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let ds := r.fresh.filterMap fun
    | .define k rhs => some (__eo_to_smt k, __eo_to_smt rhs)
    | _ => none
  let tups := (D.filter (·.tuple)).map fun d => nm d.name
  (((L.lc ++ L.lm).map Prod.fst).eraseDups.filterMap fun c => (Γ.lookup c).map fun C =>
    ⟨.Boolean true, .UConst (nm c) (trT D C), .var c⟩) ++
  ds.filterMap fun d => match smtHead d.2 with
    | .UConst f _ => (S.find? fun s => decide (nm s.name = f)).bind fun s =>
      if ((L.sig R).lams s.name).isSome then
        let caps := ((lamCaps L s.name).zip (s.params.zip (smtArgs d.2))).map
          fun (p, q, u) => (⟨p.1, q.1, q.2, u⟩ : LiftCap)
        let defs := ((smtArgs d.2).flatMap (defsIn tups ds 1000)).dedup
        some ⟨defs.foldr (fun d g => .and (.eq d.1 d.2) g) (.Boolean true),
          spine (.UConst (nm s.name) (s.toDef D).ty) (caps.map LiftCap.tm), .call s caps defs⟩
      else none
    | _ => none

theorem lamNames_mem {R : InputRead} {r : TermSteps} {L : Link} {n : LamName LamRef}
    (h : n ∈ lamNames R r L) :
    (∃ c C, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C ∧
      n = ⟨.Boolean true, .UConst (nm c) (trT (dataOf r) C), .var c⟩) ∨
    ∃ s caps defs, n = ⟨defs.foldr (fun d g => .and (.eq d.1 d.2) g) (.Boolean true),
      spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (caps.map LiftCap.tm), .call s caps defs⟩ := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨c, -, h⟩ := List.mem_filterMap.mp h
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨c, C, hC, rfl⟩
  · obtain ⟨d, -, h⟩ := List.mem_filterMap.mp h
    split at h
    swap
    · cases h
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
    exact .inr ⟨s, _, _, rfl⟩

/-- The types of the variables of the body of the lambda `s`, whose parameters are of the types `Ts`:
those of the parameters, and those that the kinds of the captured variables tell. -/
def LamSrc.tys (s : LamSrc) (R : InputRead) (L : Link) (Ts : List Ty) : List (Id × Ty) :=
  (param_ids s.ps).zip Ts ++ s.caps.filterMap fun p => (kindVTy R L (s.kd p.src)).map (p.src, ·)

/-- What holds of the variables of the body of the lambda `s`, whose parameters are of the types `Ts`:
those whose values are of a datatype with one constructor are of this constructor, by their types or by
the kinds of the captured variables. -/
def LamSrc.facts (s : LamSrc) (R : InputRead) (L : Link) (Ts : List Ty) : List Inox.Simplified.Fact :=
  ctorFacts R.ctors (s.tys R L Ts) ++ s.caps.filterMap fun p => if p.src ∈ param_ids s.ps then none else
    match kindClass R L 1 (s.kd p.src) with
    | .data c _ => some (.holds (.IsConstructor (.Variable p.src) c))
    | _ => none

/-- The names of the parameters of `s` are distinct, and so are those of the captured variables, which
are free in the lambda. -/
def LamSrc.okB (s : LamSrc) : Bool :=
  decide (param_ids s.ps).Nodup && decide (s.caps.map LiftCap.src).Nodup &&
    s.caps.all fun p => occurs_free p.src (.Lambda s.ps s.b)

/-- The pairs of free variables of the match of `e` with `f` (`pair_expr`), if they match. -/
def pairsOf (e f : Expr) : Option (List IdPair) := (pairExprFuel (exprDepth e + 1) [] e f).join

theorem pairsOf_eq {tys tys' : List TypeBinding} {e f : Expr} {xs : List IdPair}
    (h : pairsOf e f = some xs) : pair_expr tys tys' [] e f = some xs :=
  (pairFuel_eq (exprDepth e + 1)).2 [] e f _ (Option.join_eq_some_iff.mp h)

/-- The terms of the captured variables `x` of `s1` and `y` of `s2`, if they are of one kind and one
type, of values that the equality of Logos tells apart, or are one variable of the query. -/
def capPair (D : List Data) (s1 s2 : LamSrc) : IdPair → Option (SmtTerm × SmtTerm)
  | .IdPair x y => match s1.caps.find? (·.src == x), s2.caps.find? (·.src == y) with
    | some p1, some p2 =>
      if (s1.kd x).eqB (s2.kd y) && tyBeq p1.ty p2.ty &&
          (eqTyCheck D p1.ty || s1.qry && s2.qry && p1.id == p2.id) then some (p1.tm, p2.tm)
      else none
    | _, _ => none

/-- The variables of `xs` that are paired with one variable are the same. -/
def pairsFn (xs : List IdPair) : Bool :=
  xs.all fun | .IdPair x y => xs.all fun | .IdPair x' y' => y != y' || x == x'

/-- The lists of pairs of terms whose equalities make the lambdas `s1` and `s2` equal, one for each two
of the bodies that the steps of the input make of theirs that match. -/
def srcPairs (R : InputRead) (L : Link) (D : List Data) (s1 s2 : LamSrc) :
    List (List (SmtTerm × SmtTerm)) :=
  match L.appTy R s1.h with
  | some (.FunctionType Ts U) =>
    if s1.clo == s2.clo && s1.h == s2.h && decide (s1.ps.length = s2.ps.length) &&
        !L.jfTy (erase (L.dTy R s1.h)) &&
        foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) (erase U) &&
        s1.okB && s2.okB then
      let c2s := sameBodies R (s2.facts R L Ts) s2.ps s2.b
      (sameBodies R (s1.facts R L Ts) s1.ps s1.b).flatMap fun c1 => c2s.filterMap fun c2 =>
        match pairsOf (.Lambda s1.ps c1) (.Lambda s2.ps c2) with
        | some xs => if pairsFn xs && xs.all fun p => (capPair D s1 s2 p).isSome then
            some (xs.filterMap (capPair D s1 s2)) else none
        | none => none
    else []
  | _ => []

/-- `srcPairs` of the lambdas that `n1` and `n2` name. -/
def lamPairs (R : InputRead) (L : Link) (D : List Data) (Γ : List (Id × Ty)) (n1 n2 : LamRef) :
    List (List (SmtTerm × SmtTerm)) :=
  match lamSrc? R L D Γ n1, lamSrc? R L D Γ n2 with
  | some s1, some s2 => srcPairs R L D s1 s2
  | _, _ => []

theorem sameBodies_interps (R : InputRead) (is : List Interpretation)
    (Fs : List Inox.Simplified.Fact) (ps : List Param) (b : Expr) :
    sameBodies { R with interps := is } Fs ps b = sameBodies R Fs ps b := by
  have h : eqStep { R with interps := is } Fs = eqStep R Fs := rfl
  simp only [sameBodies, simpBodies, lamBodySteps_interps, h]

theorem lamPairs_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data)
    (Γ : List (Id × Ty)) :
    lamPairs { R with interps := is } L D Γ = lamPairs R L D Γ := by
  have h1 : lamSrc? { R with interps := is } L D Γ = lamSrc? R L D Γ := by
    funext n
    cases n <;> rfl
  have h2 : srcPairs { R with interps := is } L D = srcPairs R L D := by
    have h : ∀ s : LamSrc, s.facts { R with interps := is } L = s.facts R L := fun s => by
      funext Ts
      simp only [LamSrc.facts, kindClass_congr (R := R) (R' := { R with interps := is }) (L := L)
        (L' := L) rfl rfl rfl]
      rfl
    funext s1 s2
    simp only [srcPairs, sameBodies_interps, h]
    rfl
  funext n1 n2
  simp only [lamPairs, h1, h2]

theorem lamPairs_congr {R : InputRead} {L L' : Link} (h1 : (L'.sig R).kinds = (L.sig R).kinds)
    (hk : (L'.sig R).lamKind = (L.sig R).lamKind) (hl : (L'.sig R).lams = (L.sig R).lams)
    (hd : (L'.sig R).lamDefs = (L.sig R).lamDefs) (h2 : L'.κ = L.κ)
    (h3 : L'.instTargs R = L.instTargs R) (h4 : kindVTy R L' = kindVTy R L) (h5 : L'.appTy R = L.appTy R)
    (h6 : L'.jfTy = L.jfTy) (h7 : L'.dTy R = L.dTy R) (h8 : lamInfo L' = lamInfo L)
    (h9 : lamCaps L' = lamCaps L) (D : List Data) : lamPairs R L' D = lamPairs R L D := by
  have hs : lamSrc? R L' D = lamSrc? R L D := by
    funext Γ n
    cases n <;> simp only [lamSrc?, hk, hl, hd, h8, h9]
  have hf : ∀ s : LamSrc, s.facts R L' = s.facts R L := fun s => by
    funext Ts
    simp only [LamSrc.facts, LamSrc.tys, h4, kindClass_congr h1 h2 h3]
  funext Γ n1 n2
  simp only [lamPairs, srcPairs, hs, hf, h5, h6, h7]

/-- The lists of pairs of terms whose equalities make the lambdas that `n1` and `n2` name equal, where
the link accepts these (`srcOk2`). -/
def refPairs (R : InputRead) (r : TermSteps) (L : Link) (n1 n2 : LamRef) :
    List (List (SmtTerm × SmtTerm)) :=
  if srcOk2 R r L n1 && srcOk2 R r L n2 then
    lamPairs R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n1 n2 else []

theorem refPairs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    refPairs { R with interps := is } r L = refPairs R r L := by
  funext n1 n2
  simp only [refPairs, srcOk2, srcOkB_interps, withRefs_interps, lamPairs_interps]
  rfl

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
      (s.qry = true → lookup_var bs p.id = .Ok (v p))) ∧
    __smtx_model_eval M u =
      trV D ((if s.clo then mkClo s.h (Inox.Lowered.fnParams s.ps.length) else .IntV) j) ∧
    ∀ w' v' : LiftCap → Value,
      (∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) s.kd p.src (w' p) (v' p) ∧
        (v' p = v p ∨ EqTy D p.ty ∧ HasV D (v' p) p.ty ∧ trV D (v' p) = trV D (v p))) →
      ∃ B, codesAt (linkCT O (linkCd O R.program) R L) s.h
          (codesT O R.program (linkCd O R.program)) j = some B ∧
        B (s.closure w') ∧ CodeTy O R L s.h (s.closure w')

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

theorem tcvl_forall₂ {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {xs : List Value},
    TCVL O P (erase_all Ts) xs → List.Forall₂ (fun v T => TCV O P (erase T) v) xs Ts
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by cases h with | cons h hs => exact .cons h (tcvl_forall₂ hs)

/-- The variables of the body of `s` have values of their types. -/
theorem LamSrc.ctxH {s : LamSrc} {O : Oracle} {R : InputRead} {L : Link} (hs : s.okB = true) {Ts : List Ty}
    {w : LiftCap → Value} (hw : ∀ p ∈ s.caps, Has (L.sig R).kinds (CodeTy O R L) (s.kd p.src) (w p))
    {xs : List Value} (hxs : TCVL O R.program (erase_all Ts) xs) {bx : List Binding}
    (hb : bind_all (param_ids s.ps) xs = .Ok bx) :
    CtxH O R.program (s.tys R L Ts) (.Env []
      (append_env bx (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))))) := by
  refine ⟨_, rfl, fun x T hx => ?_⟩
  have hx1 := tcvl_forall₂ hxs
  have key : ∀ {is : List Id} {Ts : List Ty} {xs : List Value} {bx : List Binding},
      List.Forall₂ (fun v T => TCV O R.program (erase T) v) xs Ts → bind_all is xs = .Ok bx →
      ∀ vars, (∃ T v, ibVarTy (is.zip Ts) x = some T ∧ lookup_var (append_env bx vars) x = .Ok v ∧
        TCV O R.program (erase T) v) ∨ ibVarTy (is.zip Ts) x = none ∧ x ∉ is := by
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
  rw [LamSrc.tys, ibVarTy_append] at hx
  rcases key hx1 hb (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))) with
    ⟨T', v, h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h1] at hx
    cases hx
    exact ⟨v, h2, h3⟩
  · rw [h1, Option.none_or] at hx
    have hT := ibVarTy_pair hx
    obtain ⟨c', hc', he'⟩ := List.mem_filterMap.mp hT
    obtain ⟨V', hV', he'⟩ := Option.map_eq_some_iff.mp he'
    cases he'
    refine ⟨w c', ?_, (tcv_of_has (plainSorts_ok L R) (hw c' hc')).1 _ hV'⟩
    rw [lookup_bind_not _ hb h2]
    exact LamSrc.lookup_captured hs w c' hc'

/-- The facts of the variables of the body of `s` hold. -/
theorem LamSrc.factsH {s : LamSrc} {O : Oracle} {R : InputRead} {L : Link} (hs : s.okB = true) {Ts : List Ty}
    {w : LiftCap → Value} (hw : ∀ p ∈ s.caps, Has (L.sig R).kinds (CodeTy O R L) (s.kd p.src) (w p))
    {xs : List Value} (hxs : TCVL O R.program (erase_all Ts) xs) {bx : List Binding}
    (hb : bind_all (param_ids s.ps) xs = .Ok bx) (As : Asm) (m : Int) :
    ∀ f ∈ s.facts R L Ts, f.Holds (A := As) O R.program m (.Env []
      (append_env bx (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b))))) := by
  intro f hf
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
    {ts : List (SmtTerm × SmtTerm)} (h : ts ∈ srcPairs R L D s1 s2) : s1.okB = true ∧ s2.okB = true := by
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
theorem srcPairs_eq {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link}
    {D : List Data} (hD : DataOk D) {bs : List Binding} {M : SmtModel} {s1 s2 : LamSrc} {u1 u2 : SmtTerm}
    (h1 : s1.At R L O D bs M u1) (h2 : s2.At R L O D bs M u2)
    {ts : List (SmtTerm × SmtTerm)} (hts : ts ∈ srcPairs R L D s1 s2)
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
  obtain ⟨⟨⟨⟨⟨⟨hclo, hh⟩, hlen⟩, hqf⟩, hU⟩, ok1⟩, ok2⟩ := hc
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
      (EqTy D p1.ty ∨ v1 p1 = v2 p2) := by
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
      · exact .inl (eqTy_of_check hD hc)
      · have := l1 q1
        rw [hid, l2 q2] at this
        exact .inr (Result.Ok.inj this).symm
  -- the values of the captured variables of `s2`: those of `s1` for the variables that are paired
  have hw : ∀ p2 ∈ s2.caps, ∃ w v, (CapVal (L.sig R) (codesT O R.program (linkCd O R.program))
        (CodeTy O R L) (linkCT O (linkCd O R.program) R L) s2.kd p2.src w v ∧
      (v = v2 p2 ∨ EqTy D p2.ty ∧ HasV D v p2.ty ∧ trV D v = trV D (v2 p2))) ∧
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
  obtain ⟨B1, hj1, hb1, hc1'⟩ := hB1 w1 v1 fun p hp => ⟨(hv1 p hp).1, .inl rfl⟩
  obtain ⟨B2, hj2, hb2, hc2'⟩ := hB2 w' v' hwv
  have hdT : erase (L.dTy R s1.h) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  have hcs : CSame O R.program (.FunctionType (erase_all Ts) (erase U)) (s1.closure w1)
      (s2.closure w') := by
    refine csame_of_bodies hO hTW hU hc1 hc2 (hdT ▸ (codeTy_val hc1').selfT)
      (hdT ▸ (hh ▸ codeTy_val hc2').selfT)
      (fun ys hys bx hbx => LamSrc.factsH ok1 (fun p hp => (hv1 p hp).1.1) hys hbx)
      (fun ys hys bx hbx => LamSrc.factsH ok2 (fun p hp => (hwv p hp).1.1) hys hbx)
      (clo_ev_pairs (pairsOf_eq hxs) fun x y hm => ?_)
    obtain ⟨p1, m1, p2, m2, rfl, rfl, -⟩ := pair x y hm
    obtain ⟨p1', m1', hs, he⟩ := hwx p2 m2 _ hm
    have l1 := LamSrc.lookup_captured ok1 w1 p1' m1'
    have l2 := LamSrc.lookup_captured ok2 w' p2 m2
    simp only [capture, env_vars] at l1 l2
    rw [← hs, l1, l2, he]
    exact Inox.Equivalent.eqv_refl _
  have code : ∀ {j : Int} {B : Value → Prop} {f : Value}, codesAt (linkCT O (linkCd O R.program) R L) s1.h
      (codesT O R.program (linkCd O R.program)) j = some B → B f →
      chainCodeT O R.program (.FunctionType (erase_all Ts) (erase U)) f = j := by
    intro j B f hj hb
    rcases standsFor_codesAt hj hb with ⟨T', hT', hcd⟩ | ⟨h, -⟩
    · rw [← hcd, linkCd, hT', hdT]
    · rw [hqf] at h
      cases h
  have hj : j1 = j2 := by
    rw [← hh] at hj2
    rw [← code hj1 hb1, ← code hj2 hb2, chainCodeT_eq hcs]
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
    · exact (trV_canonD_eq hDo hE h1 (hnat p hm)).mp h2

/-- The value of the call that names a lambda of the body of a function is the code of its closures
(`LamSrc.At`), where the definitions of the constants of what it captures hold. -/
theorem liftedLam_at {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {sg : Sig} {caps : List LiftCap} {defs : List (SmtTerm × SmtTerm)}
    (h : srcOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.call sg caps defs) = true) {s : LamSrc}
    (hs : lamSrc? R L (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.call sg caps defs) = some s)
    (hg : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true) :
    s.At R L O (dataOf r) bs M
      (spine (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) (caps.map LiftCap.tm)) := by
  simp only [srcOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hD, hla⟩, hns⟩, hcaps⟩, s0, hs0, ⟨⟨hsn, hsd⟩, hsp⟩, hst⟩ := h
  have hst := tysBeq_eq _ _ hst
  simp only [lamSrc?] at hs
  split at hs
  swap
  · cases hs
  next ps b h hlk =>
  split at hs
  swap
  · cases hs
  next hds =>
  have hds : (L.sig R).lamDefs sg.name = [] := by simpa using hds
  cases hs
  have : Nonempty Value := ⟨.UnitV⟩
  have hval : ∀ p ∈ caps, ∃ v w, HasV (dataOf r) v p.ty ∧
      __smtx_model_eval M p.tm = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind sg.name p.src) w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ((L.sig R).lamKind sg.name p.src) w v
        (linkCT O (linkCd O R.program) R L) := fun p hp =>
    capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hg (hcaps p hp)
  choose! f wf hfv hfe hwf hwfk using hval
  -- the code in any values of the captured variables
  have key : ∀ w' v' : LiftCap → Value, (∀ p ∈ caps, HasV (dataOf r) (v' p) p.ty) →
      (∀ p ∈ caps, __smtx_model_eval M p.tm = trV (dataOf r) (v' p)) →
      (∀ p ∈ caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind sg.name) p.src (w' p) (v' p)) →
      ∃ j B, __smtx_model_eval M (spine (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) (caps.map LiftCap.tm)) = .Numeral j ∧
        codesAt (linkCT O (linkCd O R.program) R L) h (codesT O R.program (linkCd O R.program)) j = some B ∧
        B (.ClosureV ps b (capture (.Env [] (Inox.Classes.zipBind (caps.map LiftCap.src)
          (caps.map w'))) (.Lambda ps b))) ∧
        CodeTy O R L h (.ClosureV ps b (capture (.Env [] (Inox.Classes.zipBind (caps.map LiftCap.src)
          (caps.map w'))) (.Lambda ps b))) := by
    intro w' v' h1 h2 h3
    obtain ⟨-, -, hhas, v', hvk, -, hcode, -⟩ := liftCall_spec hO hL hty hS hP hcalls hs0
      (by simpa using hsp) (hsn ▸ hlk) (hsn ▸ hla) hst hns h1 h2
      (hsn ▸ fun p hp => (h3 p hp).1) (hsn ▸ fun p hp => (h3 p hp).2)
    rw [hsn] at hhas hvk hcode
    rw [hds, letsFn_nil hO] at hhas hvk
    obtain ⟨_, _, _, j, B, hcv, rfl, hj, hBj⟩ := vk_code_clo hvk
    rw [← hcv] at hBj
    refine ⟨j, B, ?_, hj, hBj, by cases hhas; assumption⟩
    rw [hsd] at hcode
    exact hcode
  obtain ⟨j, -, hj, -⟩ := key wf f hfv hfe fun p hp => ⟨hwf p hp, hwfk p hp⟩
  refine ⟨wf, f, j, fun p hp => ⟨⟨hwf p hp, hwfk p hp⟩, hfv p hp, hfe p hp, fun h => by cases h⟩, hj,
    fun w' v' hw' => ?_⟩
  obtain ⟨j', B, hj', hB⟩ := key w' v'
    (fun p hp => (hw' p hp).2.elim (fun h => h ▸ hfv p hp) fun h => h.2.1)
    (fun p hp => (hfe p hp).trans ((hw' p hp).2.elim (fun h => by rw [h]) fun h => h.2.2.symm))
    fun p hp => (hw' p hp).1
  rw [hj] at hj'
  cases hj'
  exact ⟨B, hB⟩

end

end Inox.Certify
