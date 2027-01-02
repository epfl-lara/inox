/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BagEqual
public import Inox.Certify.QuotientRules
public import Inox.Joined.Structural
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Classes that are equal by one unfolding at a fresh point

The classes of two representations `a` and `b` of a quotient are the same where a function `g` of the query gives the
same results at all own points `x` of its first parameter (`ExtOk`). `extX` (`Inox/Certify/BagEqual.lean`) reads
`∀ x, g x a = g x b` off a clause of the steps. Here it is proved, for a fresh variable `x`: the calls of
`g x a` and `g x b`, and the calls at `x` that their bodies make, of functions that have values at all arguments, are
unfolded once or a few times (`unfoldCalls`, with the equations and the refinements of `callFacts`), and these
equations, with hypotheses `H` about the ground subterms of `a` and `b`, entail `g x a = g x b` (`unfoldEqB`). The
clause is then `(=> H (= c d))` for the classes `c` and `d` whose representations are `a` and `b`, found as `extX`
finds them (`classDefItems`).

The rule holds of any quotient and any function `g` that `ExtOk` is about: nothing in it is about bags. The pairs
that it tries (`unfoldCands`) are the constructions of the representations among the terms of the steps, each with
one of its fields of the same sort, where the other fields of that sort are a nullary constructor: the union of a tree
with an empty one has the classes of the tree. Only the pairs whose two sides are representations of items are
unfolded (`unfoldKeep`), since the clauses of the others are empty.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Joined (TotalSig sigCall callFacts)
open Inox.Rules (FnDef DefOk)

section Check
variable (D : List Data) (S : List Sig)

/-- The name of the fresh point. Variables are bound by quantifiers only, and the clauses that the check reads
have none (`noVarB`), so that any name is fresh. -/
def unfoldName : native_String := nm "inox.unfold.x"

/-- The call `c` is one of a function of `T`, at arguments of the types of its parameters, types whose SMT values are
those of values (`valTyB`), so that it has a value in every model. -/
def totalCallB (T : List Id) (c : SmtTerm) : Bool :=
  match sigCall D S c with
  | some s => T.contains s.name && (smtArgs c).length == s.params.length &&
      ((smtArgs c).zip (s.params.map Prod.snd)).all fun (u, A) =>
        decide (__smtx_typeof u = trT D A) && valTyB D A
  | none => false

/-- The calls `C`, with the calls of the functions `T` at the fresh point that the equations of the bodies of these
(`callFacts`) make, `n` times over. -/
def unfoldCalls (es : List FnDef) (T : List Id) : Nat → List SmtTerm → List SmtTerm
  | 0, C => C
  | n + 1, C =>
    let F := C.flatMap fun c => callFacts D S es true (.Boolean true, c)
    let N := ((F.flatMap appTerms).filter fun c =>
      !noVarB c && totalCallB D S T c && !C.contains c).eraseDups
    if N.isEmpty then C else unfoldCalls es T n (C ++ N)

/-- The equations and the refinements of the calls of `unfoldCalls` that have values in every model, with the fields
in place of the selections of constructions (`selAll`). -/
def unfoldFacts (es : List FnDef) (T : List Id) (C : List SmtTerm) : List SmtTerm :=
  let F := ((unfoldCalls D S es T 3 C).filter (totalCallB D S T)).flatMap fun c =>
    callFacts D S es true (.Boolean true, c)
  F ++ F.map selAll

/-! ### The unfolded equations, simplified

`callFacts` gives the equations of the calls with the bodies as they are: a tester of a construction, or of a term that
a hypothesis says is a nullary constructor, isn't decided, and `+ 0` stays. `factsH` adds the equations with their
right-hand sides reduced (`red`) under the testers that the hypotheses make known (`testLit`), without the zeros of
sums (`zT`), and then with the calls that these give a number or a constructor (`repOf`) replaced by it (`replT`),
twice. -/

/-- `t` without the operands `0` of its sums of integers, inside conditionals, equalities and implications. -/
def zT : SmtTerm → SmtTerm
  | .plus a b =>
    if decide (zT b = .Numeral 0) && decide (__smtx_typeof (zT a) = .Int) then zT a
    else if decide (zT a = .Numeral 0) && decide (__smtx_typeof (zT b) = .Int) then zT b
    else .plus (zT a) (zT b)
  | .ite c a b => .ite (zT c) (zT a) (zT b)
  | .eq a b => .eq (zT a) (zT b)
  | .imp a b => .imp (zT a) (zT b)
  | t => t

/-- The term and the number or the nullary constructor that an equality says it is. -/
def repOf1 : SmtTerm → Option (SmtTerm × SmtTerm)
  | .eq l (.Numeral n) => some (l, .Numeral n)
  | .eq l (.DtCons s d i) => some (l, .DtCons s d i)
  | _ => none

/-- `repOf1`, also under a premise `true`. -/
def repOf : SmtTerm → Option (SmtTerm × SmtTerm)
  | .imp (.Boolean true) t => repOf1 t
  | t => repOf1 t

/-- The tester that an equality of a term with a nullary constructor makes true. -/
def testLit : SmtTerm → Option (SmtTerm × Bool)
  | .eq l (.DtCons s d i) => some (.Apply (.DtTester s d i) l, true)
  | _ => none

/-- `r` with the terms of `ρ` replaced, reduced under `K`, without the zeros of its sums. -/
def simpR (K : List (SmtTerm × Bool)) (ρ : List (SmtTerm × SmtTerm)) (r : SmtTerm) : SmtTerm :=
  zT (red K (replT ρ r))

/-- An equation, maybe under a premise, with its premise reduced and its right-hand side simplified (`simpR`). -/
def simpF (K : List (SmtTerm × Bool)) (ρ : List (SmtTerm × SmtTerm)) : SmtTerm → SmtTerm
  | .imp c (.eq l r) => .imp (red K c) (.eq l (simpR K ρ r))
  | .eq l r => .eq l (simpR K ρ r)
  | f => f

/-- The equations `F`, and their simplifications under the hypotheses `H` (`simpF`), as the module says. -/
def factsH (F H : List SmtTerm) : List SmtTerm :=
  let K := H.filterMap testLit
  let F1 := F.map (simpF K [])
  let ρ1 := F1.filterMap repOf
  let F2 := F.map (simpF K ρ1)
  let ρ2 := ρ1 ++ F2.filterMap repOf
  F ++ F1 ++ F2 ++ F.map (simpF K ρ2)

/-- The call of the function of `s` at the fresh point, of the type `U`, and `a`. -/
def unfoldAt (s : Sig) (U : Ty) (a : SmtTerm) : SmtTerm :=
  .Apply (.Apply (ClassShape.head D s) (.Var unfoldName (trT D U))) a

/-- The hypotheses `H`, which are about ground terms, and the equations of the calls of the function `s` at the fresh
point and `a`, and at it and `b`, unfolded (`unfoldFacts`), entail that these calls are equal. -/
def unfoldEqB (es : List FnDef) (T : List Id) (s : Sig) (U : Ty) (H : List SmtTerm) (a b : SmtTerm) : Bool :=
  let ta := unfoldAt D s U a
  let tb := unfoldAt D s U b
  noVarB a && noVarB b && H.all (fun h => noVarB h && decide (__smtx_typeof h = .Bool)) &&
    entailedBy [] (H ++ factsH (unfoldFacts D S es T [ta, tb]) H) [] (.eq ta tb)

/-- The pairs that `unfoldEqB` tries, of terms among `ts` of the sort `A`: a construction and one of its fields of
the sort `A`, where the other fields of that sort are one of the nullary constructors among `ts`. -/
def unfoldCands (A : SmtType) (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  let nul := (ts.filter fun t => (t matches .DtCons ..) && decide (__smtx_typeof t = A)).eraseDups
  List.eraseDups <| ts.eraseDups.flatMap fun t =>
    if (smtHead t matches .DtCons ..) && decide (__smtx_typeof t = A) && noVarB t then
      let as := smtArgs t
      let is := (List.range as.length).filter fun i => decide (__smtx_typeof (as.getD i .None) = A)
      is.flatMap fun i =>
        let os := is.filter (· != i)
        if os.isEmpty then [] else
        nul.map fun c => (os.map fun j => .eq (as.getD j .None) c, t, as.getD i .None)
    else []

/-- The pairs of `unfoldCands`, of the terms `ts`, that `keep` keeps and `unfoldEqB` proves equal with the function
of the entry `e`. `keep` spares the unfolding of the pairs whose classes the clauses would not be about. -/
def unfoldPairs (es : List FnDef) (T : List Id) (ts : List SmtTerm) (keep : SmtTerm → SmtTerm → Bool) (e : ExtSig) :
    List (List SmtTerm × SmtTerm × SmtTerm) :=
  match classShape D S e.q, S.find? (·.name == e.g) with
  | some k, some s =>
    if !s.prop && tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [e.U, k.T]) then
      ((unfoldCands (trT D k.T) ts).filter fun (_, a, b) => keep a b).filter fun (H, a, b) =>
        unfoldEqB D S es T s e.U H a b
    else []
  | _, _ => []

variable (qs : List ClassSig)

/-- Whether the head of `c` is a symbol of one of the functions `Rs`. -/
def headIn (Rs : List Id) (c : SmtTerm) : Bool :=
  match smtHead c with
  | .UConst f _ => Rs.any fun g => decide (nm g = f)
  | _ => false

/-- The calls `J` with Boolean guards, by the normal forms `norm`: where `resItems` looks for calls. -/
def resTab (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  (J.filter fun p => decide (__smtx_typeof p.1 = .Bool)).map fun p => (p.1, norm p.2)

/-- The items of the quotient `q` of the fields `k.sel c` among `ts` of calls `c` of the functions `Rs`, whose results are
their own classes, that the calls `N` (`resTab`) give values, by the normal forms `norm`, under their guards. -/
def resItems (Rs : List Id) (norm : SmtTerm → SmtTerm) (N : List (SmtTerm × SmtTerm)) (k : ClassShape)
    (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.flatMap fun t => match t with
    | .Apply _ c =>
      if decide (k.sel c = t) && headIn Rs c then
        match N.find? fun p => decide (p.2 = norm c) with
        | some p => [(guardTests p.1, c, t)]
        | none => []
      else []
    | _ => []

/-- Whether the terms `a` and `b` are representations of items of the quotient of the entry `e` (`classDefItems`), so that
its clauses for the pair are not empty. -/
def unfoldKeep (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id)
    (Rs : List Id) (N : List (SmtTerm × SmtTerm)) (e : ExtSig) (a b : SmtTerm) : Bool :=
  match classShape D S e.q with
  | some k =>
    let I := classDefItems D S qs Γ F V ns norm J cs ps e.q k [a, b] ++ resItems Rs norm N k [a, b]
    I.any (fun i => decide (i.2.2 = a)) && I.any (fun i => decide (i.2.2 = b))
  | none => false

/-- The clauses of the entry `e` for the pairs `prs` that `unfoldEqB` proves equal (`unfoldPairs`): the equality of
the classes whose representations they are, found as `extClausesOf` finds them, under the hypotheses of the pair. -/
def unfoldClausesOf (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id)
    (Rs : List Id) (N : List (SmtTerm × SmtTerm)) (e : ExtSig) (prs : List (List SmtTerm × SmtTerm × SmtTerm)) : List SmtTerm :=
  match classShape D S e.q with
  | some k =>
    if qs.contains e.q then
      prs.flatMap fun (H, a, b) =>
        let I := classDefItems D S qs Γ F V ns norm J cs ps e.q k [a, b] ++ resItems Rs norm N k [a, b]
        (I.filter fun i => decide (i.2.2 = a)).flatMap fun i =>
          (I.filter fun j => decide (j.2.2 = b)).filterMap fun j =>
            let t := SmtTerm.eq i.2.1 j.2.1
            if decide (__smtx_typeof t = .Bool) then some (impsOf (H ++ (i.1 ++ j.1)) t) else none
    else []
  | none => []

end Check

/-- The values of `e` are results of calls of the function `g` on one argument, without type arguments. -/
def classLeavesB (g : Id) : Expr → Bool
  | .FunctionInvocation f [] [_] => decide (f = g)
  | .IfExpr _ a b => classLeavesB g a && classLeavesB g b
  | .Let _ _ b => classLeavesB g b
  | .Assume _ b => classLeavesB g b
  | _ => false

/-- The functions of the equations of `r` whose results are of the quotient `q` of `ns`, and whose bodies give results
of calls of its class function: these are own classes. -/
def resFns (r : TermSteps) (ns : List ClassSig) (q : ClassSig) : List Id :=
  if q ∈ ns then
    (((funEqs r).map Inox.Rules.eqDef).filter fun e => !e.sig.app && tyBeq e.sig.ret (.ADTType q.d []) &&
      classLeavesB q.g e.body).map (·.sig.name)
  else []

/-- The clauses of the entries `xs` for the pairs of the terms of the steps of `r` that one unfolding proves equal,
with the functions of the equations of `r`, of which those of `T` have values at all arguments. The pairs are proved
once, for all calls `J`. -/
def unfoldX (r : TermSteps) (ps : List Id) (qs ns : List ClassSig) (xs : List ExtSig) (T : List Id) :
    OfCalls SmtTerm :=
  if xs.isEmpty || T.isEmpty then fun _ => [] else
    let D := dataOf r
    let S := sigsR r
    let V := (ns.flatMap (·.bad)).eraseDups
    let F := freeFineData D qs V
    if decide (qs.map (·.c)).Nodup && freeClosed D qs F && fineData D V F &&
        ns.all (fun q => q.bad.all V.contains) then
      let ts := (stepSubterms r).filter noVarB
      let es := (funEqs r).map Inox.Rules.eqDef
      let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
      let norm := normCall (Inox.Rules.pathsI r)
      let cs := defCases r
      fun J =>
        let J' := leastGuards J
        let N := resTab norm J'
        (xs.map fun e =>
          (e, unfoldPairs D S es T ts (unfoldKeep D S qs Γ F V ns norm J' cs ps (resFns r ns e.q) N e) e)).flatMap fun (e, prs) =>
          unfoldClausesOf D S qs Γ F V ns norm J' cs ps (resFns r ns e.q) N e prs
    else fun _ => []

section Sound
variable [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {qs : List ClassSig}

/-- Terms of the types `As`, whose SMT values are those of values, have the values of values of these types. -/
theorem vals_of_typedArgs (hty : LogosTyping) (hD : dataCheck D = true) {N : SmtModel} (hw : model_wf N) :
    ∀ (us : List SmtTerm) (As : List Ty), us.length = As.length →
      (∀ p ∈ us.zip As, __smtx_typeof p.1 = trT D p.2 ∧ valTyB D p.2 = true) →
      ∃ vs, List.Forall₂ (HasV D) vs As ∧ us.map (__smtx_model_eval N) = vs.map (trV D)
  | [], [], _, _ => ⟨[], .nil, rfl⟩
  | u :: us, A :: As, hl, h => by
    obtain ⟨hu, hA⟩ := h (u, A) List.mem_cons_self
    obtain ⟨v, hv, he⟩ := val_of_typed hty hD hA hw hu
    obtain ⟨vs, hvs, hes⟩ := vals_of_typedArgs hty hD hw us As (by simpa using hl)
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact ⟨v :: vs, .cons hv hvs, by simp [he, hes]⟩
  | [], _ :: _, hl, _ => by cases hl
  | _ :: _, [], hl, _ => by cases hl

/-- A call of `totalCallB` has a value. -/
theorem called_of_totalCallB (hty : LogosTyping) (hD : dataCheck D = true) {T : List Id}
    (hT : ∀ s ∈ S, s.name ∈ T → TotalSig G O P D s) {N : SmtModel} (hw : model_wf N) {c : SmtTerm}
    (h : totalCallB D S T c = true) : Called G O P D S N c := by
  unfold totalCallB at h
  split at h
  swap
  · cases h
  next s hsc =>
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hl⟩, ha⟩ := h
  obtain ⟨hs, hc⟩ := Inox.Joined.sigCall_ok hsc
  obtain ⟨vs, hvs, hus⟩ := vals_of_typedArgs hty hD hw (smtArgs c) (s.params.map Prod.snd) (by simpa using hl) ha
  exact Inox.Joined.called_of_vals hs hc hus (hT s hs hn vs hvs)

omit [FunTyping] in
omit [FunTyping] in
/-- Dropping the zeros of sums keeps the value of a term. -/
theorem eval_zT (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (t : SmtTerm) :
    __smtx_model_eval M (zT t) = __smtx_model_eval M t := by
  fun_induction zT t with
  | case1 a b h iha ihb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨n, hn⟩ := eval_int hty hw h.2
    simp only [__smtx_model_eval]
    rw [← iha, ← ihb, h.1, hn]
    simp [__smtx_model_eval, __smtx_model_eval_plus, native_zplus]
  | case2 a b _ h iha ihb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨n, hn⟩ := eval_int hty hw h.2
    simp only [__smtx_model_eval]
    rw [← iha, ← ihb, h.1, hn]
    simp [__smtx_model_eval, __smtx_model_eval_plus, native_zplus]
  | case3 => simp only [__smtx_model_eval, *]
  | case4 => simp only [__smtx_model_eval, *]
  | case5 => simp only [__smtx_model_eval, *]
  | case6 => simp only [__smtx_model_eval, *]
  | case7 => rfl

omit [FunTyping] in
theorem repOf1_sound {M : SmtModel} {t : SmtTerm} {p : SmtTerm × SmtTerm}
    (ht : __smtx_model_eval M t = .Boolean true) (h : repOf1 t = some p) :
    __smtx_model_eval M p.2 = __smtx_model_eval M p.1 := by
  unfold repOf1 at h
  split at h <;> cases h
  · exact (eval_eq_true_eq ht (fun r hr => by simp [__smtx_model_eval] at hr)).symm
  · exact (eval_eq_true_eq ht (fun r hr => by simp [__smtx_model_eval] at hr)).symm

omit [FunTyping] in
/-- What `repOf` reads off a true equation holds. -/
theorem repOf_sound {M : SmtModel} {t : SmtTerm} {p : SmtTerm × SmtTerm}
    (ht : __smtx_model_eval M t = .Boolean true) (h : repOf t = some p) :
    __smtx_model_eval M p.2 = __smtx_model_eval M p.1 := by
  unfold repOf at h
  split at h
  · next u =>
    refine repOf1_sound ?_ h
    simp only [__smtx_model_eval, __smtx_model_eval_imp, __smtx_model_eval_not, native_not] at ht
    revert ht
    cases __smtx_model_eval M u <;> simp [__smtx_model_eval_or, native_or]
  · exact repOf1_sound ht h

omit [FunTyping] in
/-- What `testLit` reads off a true equation holds. -/
theorem testLit_sound {M : SmtModel} {t : SmtTerm} {p : SmtTerm × Bool}
    (ht : __smtx_model_eval M t = .Boolean true) (h : testLit t = some p) :
    __smtx_model_eval M p.1 = .Boolean p.2 := by
  unfold testLit at h
  split at h
  · next l s d i =>
    cases h
    have he := eval_eq_true_eq ht (fun r hr => by simp [__smtx_model_eval] at hr)
    simp only [__smtx_model_eval] at he ⊢
    simp [__smtx_model_eval_dt_tester, he, __smtx_apply_head_value, native_veq]
  · cases h

omit [FunTyping] in
theorem eval_simpR (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {ρ : List (SmtTerm × SmtTerm)} (hρ : ∀ p ∈ ρ, __smtx_model_eval M p.2 = __smtx_model_eval M p.1)
    (r : SmtTerm) : __smtx_model_eval M (simpR K ρ r) = __smtx_model_eval M r := by
  simp only [simpR]
  rw [eval_zT hty hw, eval_red hty hw hK, eval_replT hρ]

omit [FunTyping] in
theorem eval_simpF (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {ρ : List (SmtTerm × SmtTerm)} (hρ : ∀ p ∈ ρ, __smtx_model_eval M p.2 = __smtx_model_eval M p.1)
    (f : SmtTerm) : __smtx_model_eval M (simpF K ρ f) = __smtx_model_eval M f := by
  unfold simpF
  split
  · simp only [__smtx_model_eval, eval_red hty hw hK, eval_simpR hty hw hK hρ]
  · simp only [__smtx_model_eval, eval_simpR hty hw hK hρ]
  · rfl

omit [FunTyping] in
/-- **The simplified equations hold** where the equations and the hypotheses do. -/
theorem factsH_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {F H : List SmtTerm}
    (hF : ∀ f ∈ F, __smtx_model_eval M f = .Boolean true) (hH : ∀ h ∈ H, __smtx_model_eval M h = .Boolean true) :
    ∀ f ∈ factsH F H, __smtx_model_eval M f = .Boolean true := by
  have hK : KSound M (H.filterMap testLit) := fun p hp => by
    obtain ⟨h, hh, e⟩ := List.mem_filterMap.mp hp
    exact testLit_sound (hH h hh) e
  have hρ : ∀ {G : List SmtTerm}, (∀ g ∈ G, __smtx_model_eval M g = .Boolean true) →
      ∀ p ∈ G.filterMap repOf, __smtx_model_eval M p.2 = __smtx_model_eval M p.1 := fun hG p hp => by
    obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hp
    exact repOf_sound (hG g hg) e
  have hS : ∀ {ρ : List (SmtTerm × SmtTerm)}, (∀ p ∈ ρ, __smtx_model_eval M p.2 = __smtx_model_eval M p.1) →
      ∀ f ∈ F.map (simpF (H.filterMap testLit) ρ), __smtx_model_eval M f = .Boolean true := fun hr f hf => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    rw [eval_simpF hty hw hK hr]
    exact hF g hg
  have h1 := hS (ρ := []) (fun _ h => absurd h List.not_mem_nil)
  have h2 := hS (hρ h1)
  have h3 := hS (ρ := ((F.map (simpF (H.filterMap testLit) [])).filterMap repOf ++
    (F.map (simpF (H.filterMap testLit) ((F.map (simpF (H.filterMap testLit) [])).filterMap repOf))).filterMap repOf))
    (fun p hp => (List.mem_append.mp hp).elim (hρ h1 p) (hρ h2 p))
  intro f hf
  simp only [factsH, List.mem_append] at hf
  rcases hf with ((hf | hf) | hf) | hf
  · exact hF f hf
  · exact h1 f hf
  · exact h2 f hf
  · exact h3 f hf

/-- The value of the call of `unfoldAt` in the model where the fresh point is `x`. -/
theorem eval_unfoldAt {s : Sig} (hs : s ∈ S) (hsp : s.prop = false) {U T' : Ty}
    (hps : s.params.map Prod.snd = [U, T']) {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M)
    {x c : Value} (hx : HasV D x U) (hc : HasV D c T') {tc : SmtTerm} (hn : noVarB tc = true)
    (he : __smtx_model_eval M tc = trV D c) {k : Int} {w : Value}
    (hw : fcall G O P k s.name [] [] [x, c] = .Ok w) :
    __smtx_model_eval (native_model_push M unfoldName (trT D U) (trV D x)) (unfoldAt D s U tc) = trV D w := by
  have hC' := fun m => callsOk_push (hC m) unfoldName (trT D U) (trV D x)
  have h := (hC' k).1 s hs hsp [] [x, c] w (by rw [hps]; exact .cons hx (.cons hc .nil)) hw
  have := eval_spine (native_model_push M unfoldName (trT D U) (trV D x)) (ClassShape.head D s)
    [.Var unfoldName (trT D U), tc] rfl
  simp only [spine, List.map_cons, List.map_nil] at this h
  simp only [unfoldAt]
  rw [this, eval_push_noVar unfoldName (trT D U) _ M tc hn, he]
  rw [show __smtx_model_eval (native_model_push M unfoldName (trT D U) (trV D x)) (.Var unfoldName (trT D U)) =
      trV D x from by simp only [__smtx_model_eval, var_push]]
  exact h

/-- **One unfolding at a fresh point proves the results equal**: where `unfoldEqB` accepts the terms `a` and `b`
and the hypotheses `H` hold, the function `s` gives the same results at every point `x` and the values of `a` and
of `b`. -/
theorem unfoldEqB_holds [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hD : dataCheck D = true) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {es : List FnDef} (hE : ∀ e ∈ es, DefOk G O P D S e) {T : List Id}
    (hT : ∀ s ∈ S, s.name ∈ T → TotalSig G O P D s) {s : Sig} (hs : s ∈ S) (hsp : s.prop = false) {U T' : Ty}
    (hps : s.params.map Prod.snd = [U, T']) {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {H : List SmtTerm} {ta tb : SmtTerm} (h : unfoldEqB D S es T s U H ta tb = true)
    (hH : ∀ g ∈ H, __smtx_model_eval M g = .Boolean true) {a b : Value} (ha : HasV D a T') (hb : HasV D b T')
    (hea : __smtx_model_eval M ta = trV D a) (heb : __smtx_model_eval M tb = trV D b) {x : Value}
    (hx : HasV D x U) {n m : Int} {u v : Value}
    (hu : fcall G O P n s.name [] [] [x, a] = .Ok u) (hv : fcall G O P m s.name [] [] [x, b] = .Ok v) :
    trV D u = trV D v := by
  simp only [unfoldEqB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨na, nb⟩, hHv⟩, hent⟩ := h
  have hDo := dataOk_of_check hD
  obtain ⟨t1, t2⟩ := agrees_trV hDo M.usortDom x U hx
  let N := native_model_push M unfoldName (trT D U) (trV D x)
  have hwN : model_wf N := wf_push hw unfoldName t1 t2
  have hCN : ∀ k, CallsOk G O P D S k N := fun k => callsOk_push (hC k) unfoldName (trT D U) (trV D x)
  have hHN : ∀ g ∈ H, __smtx_model_eval N g = .Boolean true := fun g hg => by
    rw [eval_push_noVar unfoldName (trT D U) _ M g (hHv g hg).1]
    exact hH g hg
  have hJ : Inv G O P D S N
      (((unfoldCalls D S es T 3 [unfoldAt D s U ta, unfoldAt D s U tb]).filter (totalCallB D S T)).map
        (SmtTerm.Boolean true, ·)) := by
    intro q hq _
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    exact called_of_totalCallB hty hD hT hwN (List.mem_filter.mp hc).2
  have hF := Inox.Joined.callFacts_hold hO hty (foData_of_check hD) hS hP hwN hCN hE hJ true
  have hF' : ∀ c ∈ unfoldFacts D S es T [unfoldAt D s U ta, unfoldAt D s U tb],
      __smtx_model_eval N c = .Boolean true := by
    intro c hc
    simp only [unfoldFacts] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hF c (by simpa [List.flatMap_map] using hc)
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      rw [eval_selAll hty hwN]
      exact hF c' (by simpa [List.flatMap_map] using hc')
  have he := entailedBy_sound hty (eqs := []) (M := N) (fun _ he => absurd he List.not_mem_nil) hwN
    (Inox.Joined.holds_append hHN (factsH_hold hty hwN hF' hHN)) (fun _ h => absurd h List.not_mem_nil) hent
  rw [evalEq, eval_unfoldAt hs hsp hps hC hx ha na hea hu, eval_unfoldAt hs hsp hps hC hx hb nb heb hv,
    eval_eq_trV'] at he
  simpa using he

variable (G O P D) in
/-- The calls of `s` to arguments of its types give values of the quotient `q` that are their own classes. -/
def ResOk (q : ClassSig) (s : Sig) : Prop :=
  s.app = false ∧ ∀ n vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n s.name [] [] vs = .Ok v →
      ∃ w, HasV D w (.ADTType q.d []) ∧ ClassOf G O P D q w w ∧ trV D w = trV D v

omit [FunTyping] in
/-- A value of a body that `classLeavesB` accepts is one of a call of the function. -/
theorem classLeaves_ok {g : Id} (e : Expr) : classLeavesB g e = true → ∀ {n : Int} {env : Env} {w : Value},
    feval G O P n env e = .Ok w → ∃ u, fcall G O P n g [] [] [u] = .Ok w := by
  fun_induction classLeavesB g e with
  | case1 f a =>
    intro hc n env w he
    simp only [decide_eq_true_eq] at hc
    subst hc
    rw [fevalA] at he
    ok_split he
    rename_i vs hvs
    rw [feval_listA] at hvs
    ok_split hvs
    rename_i u hu
    rw [feval_listA] at hvs
    cases hvs
    exact ⟨u, by rw [Inox.Lowered.fcall_nil_tenv] at he; exact he⟩
  | case2 c a b iha ihb =>
    intro hc n env w he
    simp only [Bool.and_eq_true] at hc
    rw [fevalA] at he
    ok_split he
    split at he
    · exact iha hc.1 he
    · exact ihb hc.2 he
  | case3 y a b ih =>
    intro hc n env w he
    rw [fevalA] at he
    ok_split he
    exact ih hc he
  | case4 p b ih =>
    intro hc n env w he
    rw [fevalA] at he
    ok_split he
    split at he
    · exact ih hc he
    · cases he
  | case5 => intro hc; cases hc

/-- **The items of `resItems` are items** where the calls of the functions `Rs` give own classes. -/
theorem resItems_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {norm : SmtTerm → SmtTerm} (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {q : ClassSig} (hq : ClassOk G O P D q)
    {k : ClassShape} (hk : classShape D S q = some k) {Rs : List Id}
    (hR : ∀ s ∈ S, s.name ∈ Rs → ResOk G O P D q s) {ts : List SmtTerm} :
    ∀ it ∈ resItems Rs norm (resTab norm J) k ts, TestedOk G O P D q M it := by
  obtain ⟨fx, hc, -, -, -, -, -, -, -, -, hD, -, -⟩ := classShape_spec hk
  intro it hit
  unfold resItems at hit
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hit
  split at ht
  swap
  · cases ht
  next h c =>
  split at ht
  swap
  · cases ht
  next hcond =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hsel, hhead⟩ := hcond
  split at ht
  swap
  · cases ht
  next p hp =>
  have hn := List.find?_some hp
  obtain ⟨p, hpJ, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
  obtain ⟨hpJ, hb⟩ := List.mem_filter.mp hpJ
  simp only [decide_eq_true_eq] at hb hn
  obtain rfl := List.mem_singleton.mp ht
  refine ⟨fun g hg => ?_, fun htest => ?_⟩
  · simp only [guardTests] at hg
    split at hg
    · cases hg
    · obtain rfl := List.mem_singleton.mp hg
      exact eval_bool hty hw hb
  have hcall : Called G O P D S M c :=
    (hnorm _).mp (hn ▸ (hnorm _).mpr (hJ p hpJ (by
      by_cases h1 : p.1 = .Boolean true
      · rw [h1]; simp only [__smtx_model_eval]
      · exact htest _ (by simp [guardTests, h1]))))
  obtain ⟨s, hs, us, vs, rfl, hus, hvs, n, v, hr⟩ := hcall
  have hsR : s.name ∈ Rs := by
    simp only [headIn, smtHead_spine, smtHead] at hhead
    obtain ⟨g, hg, he⟩ := List.any_eq_true.mp hhead
    rw [← nm_inj (of_decide_eq_true he)]
    exact hg
  obtain ⟨happ, hres⟩ := hR s hs hsR
  rcases hr with ⟨hp, hf⟩ | ⟨h, -⟩
  swap
  · rw [happ] at h; cases h
  obtain ⟨w, hwT, hcl, htr⟩ := hres n vs v hvs hf
  have hM : __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef D).ty) us) = trV D w := by
    rw [eval_spine M _ _ rfl, hus, htr]
    exact (hC n).1 s hs hp [] vs v hvs hf
  obtain ⟨x, rfl⟩ := hq.shape w hwT
  rw [← hsel]
  exact ⟨x, _, hwT, hcl, hwT, hcl, hM, eval_sel1 (dataOk_of_check hD) hc hM⟩

/-- **The functions of `resFns` give own classes**: their bodies, which give their values, give results of calls of the
class function, which are own classes. -/
theorem resFns_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) {r : TermSteps} {ns qs : List ClassSig}
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hCT : ∀ n, CallTy G O P (dataOf r) (sigsR r) n)
    (hEB : ∀ e ∈ (funEqs r).map Inox.Rules.eqDef, DefOk G O P (dataOf r) (sigsR r) e)
    (hPO : ∀ q ∈ ns, PartsOwn G O P (dataOf r) qs q) :
    ∀ q, ∀ s ∈ sigsR r, s.name ∈ resFns r ns q → ResOk G O P (dataOf r) q s := by
  intro q s hs hin
  unfold resFns at hin
  split at hin
  swap
  · cases hin
  next hq =>
  obtain ⟨e, he, hname⟩ := List.mem_map.mp hin
  obtain ⟨he, hc⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨happ, hret⟩, hleaf⟩ := hc
  have hret := tyBeq_eq _ _ hret
  obtain ⟨hmem, hbody, hbty, -⟩ := hEB e he
  obtain rfl : e.sig = s := List.inj_on_of_nodup_map hS.nodup hmem hs hname
  refine ⟨happ, fun n vs v hvs hc => ?_⟩
  obtain ⟨bs, m, w, -, hE, hb, htr⟩ := hbody.run hvs hc
  have hwT := (ev hO hty hS hP.2.1 (hCT m) hbty _ _ hE hb).1
  rw [hret] at hwT
  obtain ⟨u, hu⟩ := classLeaves_ok _ hleaf hb
  exact ⟨w, hwT, ((hPO q hq) m u w hu hwT).1, htr⟩

/-- **The classes that one unfolding at a fresh point proves equal are equal** in the intended models, where equal
results at all own points make the classes of two representations the same (`ExtOk`), the functions of the equations
are those of the program (`DefOk`), and those of `T` have values at all arguments. -/
theorem unfoldX_holds [G.Reads] (hO : O.Sound) (hty : LogosTyping) {r : TermSteps} {qs ns : List ClassSig}
    {xs : List ExtSig} {ps T : List Id}
    (hE : ∀ e ∈ xs, ExtOk G O P (dataOf r) qs e)
    (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q) (hns : ∀ q ∈ ns, q ∈ qs ∧ NestOk G O P (dataOf r) qs q) {env : Env}
    (hvars : ∀ q ∈ qs, ∀ x, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧ ClassOf G O P (dataOf r) q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hS : SigOk (dataOf r) (sigsR r)) (hCT : ∀ n, CallTy G O P (dataOf r) (sigsR r) n)
    (hnorm : ∀ c, Called G O P (dataOf r) (sigsR r) M (normCall (Inox.Rules.pathsI r) c) ↔
      Called G O P (dataOf r) (sigsR r) M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M (leastGuards J))
    (hPO : ∀ q ∈ ns, PartsOwn G O P (dataOf r) qs q)
    (hΓ : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hparts : ∀ q ∈ qs, ∀ y ∈ ps, ∀ T v w, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some T →
      lookup_var (env_vars env) y = .Ok v → Inox.Joined.PartOf (dataOf r) v T w (.ADTType q.d []) →
        ClassOf G O P (dataOf r) q w w)
    (hsat : Satisfies M (extend r.base r.fresh)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hEB : ∀ e ∈ (funEqs r).map Inox.Rules.eqDef, DefOk G O P (dataOf r) (sigsR r) e)
    (hT : ∀ s ∈ sigsR r, s.name ∈ T → TotalSig G O P (dataOf r) s) :
    ∀ c ∈ unfoldX r ps qs ns xs T J, __smtx_model_eval M c = .Boolean true := by
  have hR := resFns_ok hO hty hS hP hCT hEB hPO (ns := ns)
  intro c hc
  unfold unfoldX at hc
  split at hc
  · simp at hc
  dsimp only at hc
  split at hc
  swap
  · simp at hc
  next hF =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := ns), List.all_eq_true (l := ClassSig.bad _),
    List.contains_iff_mem] at hF
  obtain ⟨⟨⟨hnd, hF⟩, hFV⟩, hVs⟩ := hF
  obtain ⟨⟨e, prs⟩, hep, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hep
  cases heq
  unfold unfoldClausesOf at hc
  split at hc
  swap
  · cases hc
  next k hk =>
  split at hc
  swap
  · cases hc
  next hqe =>
  have hqe := List.contains_iff_mem.mp hqe
  obtain ⟨⟨H, ta, tb⟩, hpr, hc⟩ := List.mem_flatMap.mp hc
  unfold unfoldPairs at hpr
  rw [hk] at hpr
  split at hpr
  swap
  · cases hpr
  next k' s hkk hs =>
  cases hkk
  split at hpr
  swap
  · cases hpr
  next hcond =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
  obtain ⟨hsp, hps⟩ := hcond
  have hps := Ty.TupleType.inj (tyBeq_eq _ _ hps)
  have hsm := List.mem_of_find?_eq_some hs
  have hsn : s.name = e.g := by simpa using List.find?_some hs
  have hunf := (List.mem_filter.mp hpr).2
  have hHv : ∀ g ∈ H, __smtx_typeof g = .Bool := by
    have h := hunf
    simp only [unfoldEqB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact fun g hg => (h.1.2 g hg).2
  dsimp only at hc
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, hj, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next het =>
  cases hc
  have hbase : ∀ ts, ∀ it ∈ classRepItems (dataOf r) (sigsR r) qs
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (freeFineData (dataOf r) qs
        (ns.flatMap (·.bad)).eraseDups) (ns.flatMap (·.bad)).eraseDups ns (normCall (Inox.Rules.pathsI r))
        (leastGuards J) (defCases r) ps e.q k ts, TestedOk G O P (dataOf r) e.q M it := by
    intro ts it h
    rcases List.mem_append.mp h with h | h
    · split at h
      swap
      · cases h
      next hq =>
      have hq := List.contains_iff_mem.mp hq
      exact (List.mem_append.mp h).elim
        (nestItems_ok hty (fun _ hq _ hq' e => List.inj_on_of_nodup_map hnd hq' hq e) hF hFV hVs hok hns hvars hw hC hV
          (defCases_ok hsat) hq hk _)
        (calledItems_ok hok hw hC hty hS hCT hnorm hJ hqe (hPO _ hq) hk _)
    · exact testedItems_ok hty (hok _ hqe) hΓ (fun x hx v hv => by
        obtain ⟨v', h1, -, h2⟩ := hvars _ hqe x hx
        cases hv.symm.trans h1
        exact h2) (fun y hy T v w a b c => hparts _ hqe y hy T v w a b c) hw hC hV hk _ h
  have hit : ∀ {t it}, it ∈ (classDefItems (dataOf r) (sigsR r) qs _ _ _ ns _ _ _ ps e.q k [ta, tb] ++
      resItems (resFns r ns e.q) (normCall (Inox.Rules.pathsI r))
        (resTab (normCall (Inox.Rules.pathsI r)) (leastGuards J)) k [ta, tb]).filter
      (fun i => decide (i.2.2 = t)) → TestedOk G O P (dataOf r) e.q M it ∧ it.2.2 = t := fun h => by
    obtain ⟨h, ht⟩ := List.mem_filter.mp h
    refine ⟨?_, of_decide_eq_true ht⟩
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hbase _ _ h
      · exact defItems_ok hty hw hk (defCases_ok hsat) hbase _ _ h
    · exact resItems_ok hty hw hC hnorm hJ (hok _ hqe) hk (hR e.q) _ h
  obtain ⟨⟨hib, hio⟩, rfl⟩ := hit hi
  obtain ⟨⟨hjb, hjo⟩, rfl⟩ := hit hj
  obtain ⟨fx, hf, -, -, -, -, -, -, -, -, hD, -, -⟩ := classShape_spec hk
  have het := of_decide_eq_true het
  refine (impsOf_holds (eval_bool hty hw het) (fun g hg => (List.mem_append.mp hg).elim
    (fun hg => eval_bool hty hw (hHv g hg))
    fun hg => (List.mem_append.mp hg).elim (hib g) (hjb g))).2 fun hgs => ?_
  have hH : ∀ g ∈ H, __smtx_model_eval M g = .Boolean true := fun g hg => hgs g (List.mem_append_left _ hg)
  obtain ⟨a, wa, hca, hwa, -, -, hia, hea⟩ :=
    hio fun g hg => hgs g (List.mem_append_right _ (List.mem_append_left _ hg))
  obtain ⟨b, wb, hcb, hwb, -, -, hib', heb⟩ :=
    hjo fun g hg => hgs g (List.mem_append_right _ (List.mem_append_right _ hg))
  have hrep : ∀ {x}, HasV (dataOf r) (.ADTV e.q.c [] [x]) (.ADTType e.q.d []) → HasV (dataOf r) x k.T := fun h => by
    obtain ⟨c1, us, d, i, fs, e, hc, hd, hus⟩ := hasV_data h
    cases e
    rw [hc] at hf
    cases hf
    cases hus with | cons h _ => exact h
  have hcw := hE e he a b wa wb hwa hwb fun x hx _ n m u v hu hv =>
    unfoldEqB_holds hO hty hD hS hP hEB hT hsm hsp hps hw hC hunf hH (hrep hca) (hrep hcb) hea heb hx
      (by rw [hsn]; exact hu) (by rw [hsn]; exact hv)
  rw [evalEq, hia, hib', eval_eq_trV', hcw]
  simp

end Sound

end Inox.Certify
