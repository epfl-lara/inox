/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FreeCalls
public import Inox.Joined.Structural
public import Inox.Rules.StepCalls
public import Inox.Reached.CondAlls
public import Inox.Joined.BodyRuns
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
# The calls that have values without a step that says so, and their equations

A call of a function of the query has a value where the calls of its body have some and its
assumptions hold (`defCalls`). Where the functions of the input are total, the applications of
function values at arguments of the types of their parameters also have values (`totalApps`), and
with them the calls of the functions of the query that only forward to an uninterpreted function.
The intended model answers the calls of the typing symbols, and the codes of the uninterpreted
functions are its constants (`modelCalls`). A function that recurses on a part of an argument, such as
one that reads a list to its end, has values at all arguments (`structCalls`), whether an equation
defines it or not (`callDefs`). The functions that no equation defines have the bodies that the link
gives them (`freeCalls`). `totalK` starts with these and alternates the others,
for the calls that the script and the bodies of the functions name, their assumptions included
(`totalCands`), and `defClauses` has the equations of the calls of functions that it finds, under
their guards.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms
open Inox.Rules (FnDef DefOk eqDef defOk_eqDef guardOf guardOf_sound defConds called_of_defConds clauseCalls)

/-- `defEq`, among the equations `es`, where `D` are the datatypes of the query: read once for all
calls. -/
def defEqIn (es : List Equation) (D : List Data) (c : SmtTerm) : Option Equation :=
  es.find? fun e =>
    decide (smtHead c = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) &&
      decide ((smtArgs c).length = (sigOf e).params.length)

/-- The equation of the function that `c` calls, to all its arguments. -/
def defEq (r : TermSteps) (c : SmtTerm) : Option Equation := defEqIn (funEqs r) (dataOf r) c

/-- The body of the function that `c` calls, at the arguments of `c`. -/
def defBody (r : TermSteps) (c : SmtTerm) : Option SmtTerm :=
  (defEq r c).bind fun e => match __eo_to_smt e.term with
    | .eq _ rhs => some (substSmt (bindParams e.params (smtArgs c)) rhs)
    | _ => none

/-- What `defEqIn` compares with a call, of the equations `es`: the function of each and the number of
its parameters, with the equation. -/
def defTab (es : List Equation) (D : List Data) : List (SmtTerm × Nat × Equation) :=
  es.map fun e => let s := sigOf e; (.UConst (nm s.name) (s.toDef D).ty, s.params.length, e)

/-- `defEqIn`, from the table `T` of the equations (`defTab`). -/
def defEqT (T : List (SmtTerm × Nat × Equation)) (c : SmtTerm) : Option Equation :=
  let h := smtHead c
  let n := (smtArgs c).length
  (T.find? fun q => decide (h = q.1) && decide (n = q.2.1)).map (·.2.2)

theorem defEqT_eq (es : List Equation) (D : List Data) : defEqT (defTab es D) = defEqIn es D := by
  funext c
  simp only [defEqT, defTab, defEqIn, List.find?_map, Option.map_map, Function.comp_def, Option.map_id']

/-- The calls among the terms `C` of functions of equations, each with a guard where the calls of the
function's body have values, given that those of `J` have some where their guards hold, where the
arguments have values of Inox, which `V` tells, and where the assumptions of the body and the checks of
the refinements of its result hold (`defConds`). -/
def defCalls (r : TermSteps) (V : ValSig) (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  C.filterMap fun c => match defEqIn es D c with
    | some e =>
      if decide (spine (smtHead c) (smtArgs c) = c) && paramsB e.params (smtArgs c) then
        (valArgs V.vals ((sigOf e).params.map Prod.snd) (smtArgs c)).bind fun A =>
          let G := A ++ defConds D S J e (smtArgs c)
          if G.contains (.Boolean true) then none else some (guardOf G, c)
      else none
    | none => none

/-- `defCalls`, which reads the signatures of the equations once for all calls. -/
def defCallsOnce (r : TermSteps) (V : ValSig) (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  let T := defTab (funEqs r) D
  C.filterMap fun c => match defEqT T c with
    | some e =>
      if decide (spine (smtHead c) (smtArgs c) = c) && paramsB e.params (smtArgs c) then
        (valArgs V.vals ((sigOf e).params.map Prod.snd) (smtArgs c)).bind fun A =>
          let G := A ++ defConds D S J e (smtArgs c)
          if G.contains (.Boolean true) then none else some (guardOf G, c)
      else none
    | none => none

@[csimp] theorem defCalls_eq_once : @defCalls = @defCallsOnce := by
  funext r V J C
  simp only [defCalls, defCallsOnce, defEqT_eq]

/-- The applications in the body of the function of the equations `es` that `c` calls, with its
assumptions, at the arguments of `c`, where `D` are the datatypes of the query. -/
def srcCalls (es : List Equation) (D : List Data) (c : SmtTerm) : List SmtTerm :=
  match defEqIn es D c with
  | none => []
  | some e => match __eo_to_smt (e.source.getD e.term) with
    | .eq _ rhs => (appTerms rhs).map (substSmt (bindParams e.params (smtArgs c)))
    | _ => []

/-- `srcCalls`, from the table `T` of the equations (`defTab`), with the parameters and the applications
in the body of each equation in the place of the equation. -/
def srcCallsT (T : List (SmtTerm × Nat × List (native_String × SmtType) × List SmtTerm)) (c : SmtTerm) :
    List SmtTerm :=
  let h := smtHead c
  let as := smtArgs c
  match T.find? fun q => decide (h = q.1) && decide (as.length = q.2.1) with
  | none => []
  | some (_, _, ps, ts) => ts.map (substSmt (bindParams ps as))

/-- The table that `srcCallsT` reads. -/
def srcTab (es : List Equation) (D : List Data) :
    List (SmtTerm × Nat × List (native_String × SmtType) × List SmtTerm) :=
  (defTab es D).map fun (h, n, e) => (h, n, e.params,
    match __eo_to_smt (e.source.getD e.term) with
    | .eq _ rhs => appTerms rhs
    | _ => [])

theorem srcCallsT_eq (es : List Equation) (D : List Data) : srcCallsT (srcTab es D) = srcCalls es D := by
  funext c
  simp only [srcCallsT, srcTab, srcCalls, ← defEqT_eq, defEqT, List.find?_map, Function.comp_def]
  cases (defTab es D).find? fun q => decide (smtHead c = q.1) && decide ((smtArgs c).length = q.2.1) with
  | none => rfl
  | some q =>
    simp only [Option.map_some]
    cases __eo_to_smt (q.2.2.source.getD q.2.2.term) <;> rfl

/-- The typing symbol of the link that the call `c` is one of, where the datatypes and the signatures of
the query are `D` and `S`. -/
def symOf (D : List Data) (S : List Sig) (L : Link) (c : SmtTerm) : Option Sig :=
  S.find? fun s => !s.prop &&
    (L.tys.find? (·.1 == s.name)).isSome && decide (s.params.length = 1) &&
      decide (c = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c))

/-- The constants of the query that are the codes of the uninterpreted functions, as calls of functions
of no parameters. -/
def codeCalls (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  L.υ.filterMap fun (f, c) =>
    match R.unintTys.find? (·.1 == L.fn f), L.ψ.lookup f,
      (sigsR r).find? fun s => decide (s.name = c) && s.params.isEmpty && !s.prop with
    | some _, some _, some s => some (.UConst (nm s.name) (s.toDef (dataOf r)).ty)
    | _, _, _ => none

/-- The calls of functions of the query that the intended model answers at any values of Inox, which
`V` tells the arguments to have: those of the typing symbols among `C`, and the codes of the
uninterpreted functions. -/
def modelCalls (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (C : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  (codeCalls R r L).map (.Boolean true, ·) ++ C.filterMap fun c => (symOf D S L c).bind fun s =>
    (valArgs V.vals (s.params.map Prod.snd) (smtArgs c)).map fun A => (guardOf A, c)

/-- The terms `C`, and the calls that `keep` accepts of the bodies of the functions that they call,
`n` times over, where `src` gives the calls of the body of the function that a term calls. -/
def bodyCands (src : SmtTerm → List SmtTerm) (keep : SmtTerm → Bool) :
    Nat → List SmtTerm → List SmtTerm
  | 0, C => C
  | n + 1, C => bodyCands src keep n
    (C ++ C.flatMap fun c => (src c).filter keep).eraseDups

/-- The terms of `ks` of the sorts of the parameters `ps`, or some constants of `cs` where `ks` has
none, as for a parameter that the quantifier doesn't use. -/
def instTuples (ks : List SmtTerm) (cs : Unit → List SmtTerm) (D : List Data) : List (Id × Ty) → List (List SmtTerm)
  | [] => [[]]
  | p :: ps =>
    let of (l : List SmtTerm) := l.filter fun u => paramsB (ptys D [p]) [u]
    let us := of ks
    let us := if us.isEmpty then (of (cs ())).eraseDups.take 4 else us
    (us.flatMap fun u => (instTuples ks cs D ps).map (u :: ·)).take 256

/-- The calls that `keep` accepts of the instances of the quantifiers that the query assumes
(`condAlls`), at the arguments of the calls `C`, and at those of the calls that the constants among these
are defined as, such as the captures of a lambda. -/
def instCalls (r : TermSteps) (keep : SmtTerm → Bool) (C : List SmtTerm) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let as := C.flatMap smtArgs
  let ks := (as ++ r.fresh.flatMap fun
    | .define c t => if as.contains (__eo_to_smt c) then smtArgs (__eo_to_smt t) else []
    | _ => []).eraseDups
  ((queryEv r).flatMap condAlls).flatMap fun a =>
    let ts := (appTerms (tr D S (a.ps ++ Γ) a.body)).eraseDups
    (instTuples ks (fun _ => []) D a.ps).flatMap fun us =>
      (ts.map (substSmt (bindParams (ptys D a.ps) us))).filter keep

/-- The calls whose values `totalK` looks for: those of the clauses of the steps and of the facts,
those of the instances of the quantifiers at their arguments,
and of the bodies of the functions that they call. -/
def totalCands (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  let fs := freeFns R r L
  let keep := fun c => appCallIn R L D S c || (defEqIn es D c).isSome || (symOf D S L c).isSome ||
    (freeOf fs D c).isSome
  let C := ((clauseCalls r keep).map Prod.snd).eraseDups
  bodyCands (fun c => srcCalls es D c ++ freeSrc fs D S c) keep 2 (C ++ instCalls r keep C).eraseDups

/-- `totalCands`, which reads the equations of the query once for all calls. -/
def totalCandsOnce (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  let T := defTab es D
  let T' := srcTab es D
  let fs := freeFns R r L
  let keep := fun c => appCallIn R L D S c || (defEqT T c).isSome || (symOf D S L c).isSome ||
    (freeOf fs D c).isSome
  let C := ((clauseCalls r keep).map Prod.snd).eraseDups
  bodyCands (fun c => srcCallsT T' c ++ freeSrc fs D S c) keep 2 (C ++ instCalls r keep C).eraseDups

@[csimp] theorem totalCands_eq_once : @totalCands = @totalCandsOnce := by
  funext R r L
  simp only [totalCands, totalCandsOnce, defEqT_eq, srcCallsT_eq]

/-- The calls among `C` that have values, given that those of `J` and `K` have
some, after `K`: the applications of function values under total functions, the calls of the
functions `T`, which recurse on a part of an argument, and those of the
functions whose bodies have values with them, also of those of `fs`, which no equation defines, `n`
times over. -/
def totalIter [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (fs : List (Sig × Expr)) (T : List Id)
    (Ca Cd Cf : List SmtTerm) (ls : List TRef)
    (J : List (SmtTerm × SmtTerm)) :
    Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, K => K
  | n + 1, K =>
    let K1 := K ++ (totalApps R r L ls Ca (J ++ K)).filter fun q => !(J ++ K).contains q
    let V := linkVals R r L (J ++ K1)
    let B := (structCalls (dataOf r) (sigsR r) T V (Cd ++ Cf) ++ defCalls r V (J ++ K1) Cd ++ freeCalls fs (dataOf r) (sigsR r) V (J ++ K1) Cf).filter
      fun q => !(J ++ K1).contains q
    if B.isEmpty then K1 else totalIter R r L fs T Ca Cd Cf ls J n (K1 ++ B)

/-- The functions of the query with their bodies: those of its equations, and those of `fs`, which no
equation defines, with the checks of the refinements of their results apart (`splitRefs`), where the
bodies under these are of the types of the results. -/
def callDefs (r : TermSteps) (fs : List (Sig × Expr)) : List FnDef :=
  (funEqs r).map eqDef ++ fs.filterMap fun (s, b) =>
    match infer (dataOf r) (sigsR r) s.params (splitRefs b).2 with
    | some k => if tyBeq k.ty s.ret then some ⟨s, (splitRefs b).1, (splitRefs b).2⟩ else none
    | none => none

/-- The functions that `callDefs` gives, called at constructions of datatype values: whether `builtRuns`
follows the call `c`. -/
def defCallIn (ds : List FnDef) (D : List Data) (c : SmtTerm) : Bool :=
  ds.any fun e => decide (smtHead c = .UConst (nm e.sig.name) (e.sig.toDef D).ty) &&
    decide ((smtArgs c).length = e.sig.params.length)

/-- The calls that have values where their guards hold, other than those of `J`: `totalApps` adds
applications of function values only under total functions, and those that the calls at constructions
of datatype values go through are followed to the end (`builtRuns`), also those of the typings `ls`. -/
def totalK [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (ls : List TRef) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let C := totalCands R r L
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  let fs := freeFns R r L
  let ds := callDefs r fs
  let K := totalIter R r L fs (structFns D S ds (ds.length + 1) []) (C.filter (appCallIn R L D S))
    (C.filter fun c => (defEqIn es D c).isSome) (C.filter fun c => (freeOf fs D c).isSome) ls J 3
    (modelCalls R r L (linkVals R r L J) C)
  K ++ (builtRuns D S ds (defCallIn ds D) 16 (J ++ K)).filter fun q => !(J ++ K).contains q

/-- `totalK`, which reads the equations of the query once for all calls. -/
def totalKOnce [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (ls : List TRef) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let C := totalCands R r L
  let D := dataOf r
  let S := sigsR r
  let T := defTab (funEqs r) D
  let fs := freeFns R r L
  let ds := callDefs r fs
  let K := totalIter R r L fs (structFns D S ds (ds.length + 1) []) (C.filter (appCallIn R L D S))
    (C.filter fun c => (defEqT T c).isSome) (C.filter fun c => (freeOf fs D c).isSome) ls J 3
    (modelCalls R r L (linkVals R r L J) C)
  K ++ (builtRuns D S ds (defCallIn ds D) 16 (J ++ K)).filter fun q => !(J ++ K).contains q

@[csimp] theorem totalK_eq_once : @totalK = @totalKOnce := by
  funext _ R r L ls J
  simp only [totalK, totalKOnce, defEqT_eq]

/-- The equations of the calls of functions of `J`, which have values where their guards hold, under
these guards. -/
def defClauses (r : TermSteps) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  let qs := (Inox.Rules.pathsI r).eqs
  J.eraseDups.filterMap fun (g, c) => (defBody r c).bind fun b =>
    if guardedEq0 qs J g c b then some (.imp g (.eq c b)) else none

/-- `defClauses`, which reads the datatypes and the equations of the query once for all calls. -/
def defClausesOnce (r : TermSteps) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  let qs := (Inox.Rules.pathsI r).eqs
  let T := defTab (funEqs r) (dataOf r)
  J.eraseDups.filterMap fun (g, c) =>
    ((defEqT T c).bind fun e => match __eo_to_smt e.term with
      | .eq _ rhs => some (substSmt (bindParams e.params (smtArgs c)) rhs)
      | _ => none).bind fun b =>
      if guardedEq0 qs J g c b then some (.imp g (.eq c b)) else none

@[csimp] theorem defClauses_eq_once : @defClauses = @defClausesOnce := by
  funext r J
  simp only [defClauses, defClausesOnce, defEqT_eq, defBody, defEq]

/-- The clauses `C` that conclude an equation, `g ⇒ x = y`, for the other side of an equation of `B` of
`y`, `z = y` or `y = z`: the name that the steps give to the body of a call. -/
def viaClauses (B C : List SmtTerm) : List SmtTerm :=
  C.flatMap fun
    | .imp g (.eq x y) =>
      if __smtx_typeof x ≠ .RegLan ∧ __smtx_typeof x ≠ .None then B.filterMap fun
        | .eq z w =>
          if __smtx_typeof z ≠ .RegLan ∧ __smtx_typeof z ≠ .None then
            if w = y then some (.imp g (.eq x z)) else if z = y then some (.imp g (.eq x w)) else none
          else none
        | _ => none
      else []
    | _ => []

/-- The clauses of `viaClauses` hold where those that it reads do. -/
theorem viaClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {B C : List SmtTerm}
    (hB : ∀ c ∈ B, __smtx_model_eval M c = .Boolean true)
    (hC : ∀ c ∈ C, __smtx_model_eval M c = .Boolean true) :
    ∀ c ∈ viaClauses B C, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next g x y =>
  split at hc
  swap
  · cases hc
  next hx =>
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next z w =>
  split at hc
  swap
  · cases hc
  next hz =>
  have hzw := eval_eq_of_def hty hw hz.1 hz.2 (hB _ he)
  have himp := hC _ hk
  have key : ∀ u, __smtx_model_eval M u = __smtx_model_eval M y →
      __smtx_model_eval M (.imp g (.eq x u)) = .Boolean true := by
    intro u hu
    simp only [__smtx_model_eval, hu] at himp ⊢
    exact himp
  split at hc
  · next h => cases hc; exact key z (h ▸ hzw)
  · split at hc
    · next h => cases hc; exact key w (h ▸ hzw.symm)
    · cases hc

theorem totalIter_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (fs : List (Sig × Expr)) (T : List Id) (Ca Cd Cf : List SmtTerm) (ls : List TRef) (J : List (SmtTerm × SmtTerm)) :
    ∀ (n : Nat) (K : _),
    totalIter { R with interps := is } r L fs T Ca Cd Cf ls J n K = totalIter R r L fs T Ca Cd Cf ls J n K
  | 0, _ => rfl
  | n + 1, K => by
    simp only [totalIter, totalApps_interps, linkVals_interps,
      totalIter_interps R is r L fs T Ca Cd Cf ls J n]

theorem totalK_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (ls : List TRef) (J : List (SmtTerm × SmtTerm)) :
    totalK { R with interps := is } r L ls J = totalK R r L ls J := by
  simp only [totalK, totalIter_interps, totalCands]
  rfl

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {P : Program}

/-- The calls of `defCalls` have values where their guards hold. -/
theorem inv_defCalls (hO : O.Sound) (hty : LogosTyping) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M) {V : ValSig}
    (hvals : ValsOk (dataOf r) M V.vals) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J) (C : List SmtTerm) :
    Inv G O P (dataOf r) (sigsR r) M (defCalls r V J C) := by
  rintro ⟨g, c⟩ hq hg
  unfold defCalls at hq
  dsimp only at hq
  obtain ⟨c', -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next e he =>
  split at hq
  swap
  · cases hq
  next hc =>
  obtain ⟨A, hA, hq⟩ := Option.bind_eq_some_iff.mp hq
  split at hq
  · cases hq
  cases hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hsp, hpar⟩ := hc
  have hh := List.find?_some he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have heb := hE e (List.mem_of_find?_eq_some he)
  rcases valArgs_ok hvals hA with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
  · exact absurd h (guardOf_sound hg x (List.mem_append_left _ hx))
  rcases called_of_defConds hO hty hF hS hP hw hC hJ heb hpar hvs hus with ⟨x, hx, h⟩ | h
  · exact absurd h (guardOf_sound hg x (List.mem_append_right _ hx))
  · rwa [← hh.1, hsp] at h

/-- The calls of `modelCalls` have values. -/
theorem inv_modelCalls [ByResults] {M : SmtModel} {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G) (C : List SmtTerm) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (modelCalls R r L V C) := by
  rintro ⟨g, c⟩ hq hg0
  rcases List.mem_append.mp hq with hc | hc
  · obtain ⟨c', hc, he⟩ := List.mem_map.mp hc
    cases he
    obtain ⟨⟨f, c0⟩, hm, h⟩ := List.mem_filterMap.mp hc
    simp only at h
    split at h
    swap
    · cases h
    next ft g s hfd hg hs =>
    obtain ⟨f', tps, T⟩ := ft
    cases h
    have hsm := List.mem_of_find?_eq_some hs
    have hsc := List.find?_some hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at hsc
    obtain ⟨⟨rfl, hsp⟩, hpr⟩ := hsc
    obtain ⟨gc, j, hgc, hj, -⟩ := (hL.codes f _ g hm hg).2 f' tps T hfd
    exact ⟨s, hsm, [], [], rfl, rfl, by rw [hsp]; exact .nil, 1, .IntV j,
      .inl ⟨hpr, by rw [fcall_graph hgc (by decide)]; exact hj⟩⟩
  · obtain ⟨c', -, h⟩ := List.mem_filterMap.mp hc
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨A, hA, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hsm := List.mem_of_find?_eq_some hs
    have h := List.find?_some hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨hpr, ht⟩, hl⟩, hsp⟩ := h
    obtain ⟨⟨g0, k, T⟩, ht⟩ := Option.isSome_iff_exists.mp ht
    rcases valArgs_ok hvals hA with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
    · exact absurd h (guardOf_sound hg0 x hx)
    obtain ⟨w, rfl⟩ : ∃ w, vs = [w] := by
      have := hvs.length_eq
      rw [List.length_map, hl] at this
      exact List.length_eq_one_iff.mp this
    exact ⟨s, hsm, _, _, hsp, hus, hvs, 1, _,
      .inl ⟨hpr, by rw [fcall_graph (hG s.name g0 k T ht) (by decide)]; rfl⟩⟩

/-- The equations of `defClauses` hold. -/
theorem defClauses_hold (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hC : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    ∀ c ∈ defClauses r J, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨⟨g, c'⟩, -, h⟩ := List.mem_filterMap.mp hc
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next hg => cases h; exact guardedEq0_sound hO hty hS hP hC hJ hg
  · cases h

omit [FunTyping] in
/-- The functions of `callDefs` have their bodies in the program of the link. -/
theorem defOk_callDefs {P : Program} (hF : FoData (dataOf r)) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) (hB : FreeOk G P (freeFns R r L)) :
    ∀ e ∈ callDefs r (freeFns R r L), DefOk G P (dataOf r) (sigsR r) e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact defOk_eqDef (hE e' he')
  obtain ⟨⟨s, b⟩, hm, he⟩ := List.mem_filterMap.mp he
  simp only at he
  split at he
  swap
  · cases he
  next k hk =>
  split at he
  swap
  · cases he
  next hb =>
  cases he
  have hs := (List.of_mem_zip (List.mem_filter.mp hm).1).1
  refine ⟨List.mem_append_right _ hs, ?_, tyBeq_eq _ _ hb ▸ infer_sound hS.data hF _ _ _ _ hk,
    freeSigs_prop r s hs⟩
  have h := hB _ hm
  simp only [HasBody, HasBodyW, wrapRefs] at h ⊢
  rw [wrapRefs_splitRefs]
  exact h

/-- The calls of `totalK` have values where their guards hold. -/
theorem inv_totalK [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hKi : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hE : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hFr : FreeOk G (linkProgram R r L) (freeFns R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query (R.CallsTyped O L.outer)
        (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    (hit : R.InterpsTyped O) (hVals : ValsHold G O R r L M)
    {ls : List TRef}
    (hls : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M ls)
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ totalK R r L ls J) := by
  have hFo := foData_of_source hsrc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hS := sigOk_of_check (dataOk_of_check hsrc'.1.1.1.1) hFo hsrc'.1.1.1.2
  have hf : ∀ {K : List (SmtTerm × SmtTerm)} (p : _ → Bool),
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M K →
        Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (K.filter p) :=
    fun p h q hq => h q (List.mem_filter.mp hq).1
  have hT := structFns_ok hO hty hFo hS hP hsat.1 hM.1 (defOk_callDefs hFo hS hE hFr)
    ((callDefs r (freeFns R r L)).length + 1) (T := [])
    fun _ _ h => absurd h List.not_mem_nil
  have hiter : ∀ (Ca Cd Cf : List SmtTerm) (n : Nat) (K : List (SmtTerm × SmtTerm)),
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ K) →
        Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ totalIter R r L (freeFns R r L)
          (structFns (dataOf r) (sigsR r) (callDefs r (freeFns R r L))
            ((callDefs r (freeFns R r L)).length + 1) []) Ca Cd Cf ls J n K) := by
    intro Ca Cd Cf n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro K hK
      simp only [totalIter]
      have hA := inv_append hK
        (hf (fun q => !(J ++ K).contains q)
          (inv_totalApps hO hRsp hTW hty hsrc hKi hP hG hL hV hM hsat hit hVals hK hls Ca))
      rw [List.append_assoc] at hA
      split
      · exact hA
      refine ih _ ?_
      rw [← List.append_assoc]
      exact inv_append hA (hf _ (inv_append
        (inv_append (inv_structCalls hT (hVals _ hA) (Cd ++ Cf))
          (inv_defCalls hO hty hFo hS hP hE hsat.1 hM.1 (hVals _ hA) hA Cd))
        (inv_freeCalls hO hty hFo hS hP hFr hsat.1 hM.1 (hVals _ hA) hA Cf)))
  have hK := hiter ((totalCands R r L).filter (appCallIn R L (dataOf r) (sigsR r)))
    ((totalCands R r L).filter fun c => (defEqIn (funEqs r) (dataOf r) c).isSome)
    ((totalCands R r L).filter fun c => (freeOf (freeFns R r L) (dataOf r) c).isSome) 3 _
    (inv_append hJ (inv_modelCalls (hVals _ hJ) hG hL (totalCands R r L)))
  simp only [totalK]
  rw [← List.append_assoc]
  exact inv_append hK (hf _ (inv_builtRuns hO hty hS hP (defOk_callDefs hFo hS hE hFr) hsat.1 hM.1 _ _
    hK))

end Sound

end Inox.Joined
