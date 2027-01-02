/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Fine
public import Inox.Certify.AllCalls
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
# The clauses of quotients whose representations hold quotients

The class function of a quotient whose representation holds values of other quotients only has a class
for the constructions whose parts are their own classes and satisfy the invariants of their sorts (`NestOk`).
`ownTm` finds the terms whose values are such by how they are built: of the classes of the quotients, of the
variables of the query, of constructors of other datatypes whose values all satisfy their invariants, of
terms of types without quotient part and invariant, and of the constants that the steps define so. `nestX` states of the
classes of constructions of such terms what `quotX` does of those of quotients that are `full`, and
`nestCalls` are the calls of the class functions and of the equivalences on such terms, which have values.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Joined (PartOf)

set_option linter.unusedSectionVars false

/-- A construction of the quotient `q` of a representation whose quotient parts are their own classes, and
which has no part of the constructors `q.bad` otherwise, has a class, which is its own. -/
def NestOk [FunTyping] [FunCodes] (G : Graph) (O : Oracle) (P : Program) (D : List Data) (qs : List ClassSig)
    (q : ClassSig) : Prop :=
  ∀ x, HasV D (.ADTV q.c [] [x]) (.ADTType q.d []) → Own G O P D qs x → Fine qs q.bad x →
    ∃ w, ClassOf G O P D q (.ADTV q.c [] [x]) w ∧ HasV D w (.ADTType q.d []) ∧ ClassOf G O P D q w w

/-- The classes that the class function of `q` gives, and their fields, are their own classes. -/
def PartsOwn [FunTyping] [FunCodes] (G : Graph) (O : Oracle) (P : Program) (D : List Data) (qs : List ClassSig)
    (q : ClassSig) : Prop :=
  ∀ n v w, fcall G O P n q.g [] [] [v] = .Ok w → HasV D w (.ADTType q.d []) → ClassOf G O P D q w w ∧
    ∀ q' ∈ qs, ∀ w', PartOf D w (.ADTType q.d []) w' (.ADTType q'.d []) → ClassOf G O P D q' w' w'

section Check
variable (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (F V : List Id) (qs ns : List ClassSig)

/-- The field of `a`, where it is a construction of the datatype of `k`. -/
def ClassShape.field? (k : ClassShape) : SmtTerm → Option SmtTerm
  | .Apply (.DtCons s dd j) x =>
    if decide (s = nm k.d.name) && decide (dd = k.d.decl) && decide (j = k.i) then some x else none
  | _ => none

/-- The function and the argument of an application. -/
def appOf : SmtTerm → Option (SmtTerm × SmtTerm)
  | .Apply h a => some (h, a)
  | _ => none

/-- The term `t` has an own value of the type `T`, without a part of the constructors `V`: `T` has no quotient
part and none of `V`, as it is of the datatypes `F`, or `t` is a variable of a quotient, a class of one that is
`full` or whose representation is own, a construction of another datatype of own fields, or a constant that
`defs` defines as such a term. The first argument after `defs` bounds the depth of `t`. -/
def ownTm (defs : List (SmtTerm × SmtTerm)) : Nat → Ty → SmtTerm → Bool
  | 0, _, _ => false
  | n + 1, T, t => tyIn F T && valTyB D T && decide (__smtx_typeof t = trT D T) ||
    qs.any (fun q => tyBeq T (.ADTType q.d []) && match classShape D S q with
      | some k => (varItems D q k Γ).any (fun i => decide (i.1 = t)) || (appOf t).any fun p =>
          decide (p.1 = ClassShape.head D k.sg) &&
            (q.full && decide (__smtx_typeof p.2 = trT D (.ADTType q.d [])) ||
              ns.contains q && (k.field? p.2).any (ownTm defs n k.T))
      | none => false) ||
    match smtHead t with
    | .DtCons s dd i => D.any fun d => decide (s = nm d.name) && decide (dd = d.decl) &&
        tyBeq T (.ADTType d.name []) && match d.ctors[i]? with
          | some (c, fs) => qs.all (fun q => q.c != c) && !V.contains c && (smtArgs t).length == fs.length &&
              ((smtArgs t).zip (fs.map Prod.snd)).all fun p => ownTm defs n p.2 p.1
          | none => false
    | .UConst _ _ => defs.any fun p => decide (p.1 = t) && ownTm defs n T p.2
    | _ => false

/-- The tests of the case of the guard `g` (`defCases`). -/
def guardTests (g : SmtTerm) : List SmtTerm := if g = .Boolean true then [] else [g]

/-- The classes of the terms `ts` of constructions of `k` whose representations are own, with these, under the
guard of the case of `cs` whose definitions show it. -/
def nestItems (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (k : ClassShape) (ts : List SmtTerm) :
    List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.flatMap fun t =>
    match t with
    | .Apply h a =>
      if decide (h = ClassShape.head D k.sg) then match k.field? a with
        | some x => match cs.find? fun p => ownTm D S Γ F V qs ns p.2 20 k.T x with
          | some p => [(t, x), (t, k.sel a), (t, k.sel t)].map (guardTests p.1, ·)
          | none => []
        | none => []
      else []
    | _ => []

/-- The classes of the terms `ts` that the calls `J` give values, by the normal forms `norm`, under their
guards: a class function that gives a value was given a construction that has a class, whatever the steps
show of its representation. -/
def calledItems (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm)) (q : ClassSig) (k : ClassShape)
    (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  let N := (J.filter fun p => decide (smtHead p.2 = ClassShape.head D k.sg) && decide (__smtx_typeof p.1 = .Bool)).map
    fun p => (p.1, norm p.2)
  if N.isEmpty || k.sg.app || !tyBeq k.sg.ret (.ADTType q.d []) then [] else ts.flatMap fun t =>
    match t with
    | .Apply h a =>
      if decide (h = ClassShape.head D k.sg) then match N.find? fun p => decide (p.2 = norm t) with
        | some p => [(t, k.rep D a), (t, k.sel a), (t, k.sel t)].map (guardTests p.1, ·)
        | none => []
      else []
    | _ => []

/-- The classes of `nestItems`, and those of `calledItems` of the other terms. -/
def allItems (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))
    (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (q : ClassSig) (k : ClassShape) (ts : List SmtTerm) :
    List (List SmtTerm × SmtTerm × SmtTerm) :=
  let I := nestItems D S Γ F V qs ns cs k ts
  I ++ calledItems D norm J q k (ts.filter fun t => !I.any fun i => decide (i.2.1 = t))

variable (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))

/-- The classes of `allItems` for the quotients `ns`, and the symbols that `defs` gives them and the variables
`ps`, with their types. -/
def nestRoots (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id) (defs : List (SmtTerm × SmtTerm))
    (ts : List SmtTerm) : List (SmtTerm × Ty) :=
  (defs.filterMap fun p => (varTy D Γ ps p.2).map (p.1, ·)) ++ ns.flatMap fun q => match classShape D S q with
    | none => []
    | some k => ((allItems D S Γ F V qs ns norm J cs q k ts).filterMap fun i => if i.1.isEmpty then some i.2 else none).flatMap fun i =>
      (i.1 :: defs.filterMap fun p => if p.2 = i.1 then some p.1 else none).map (·, .ADTType q.d [])

/-- The clauses of the classes of the quotients `ns` among the terms `ts`, and of their fields that are of the
quotients `qs`, with each other and with the other terms that are their own classes: `defs` gives symbols
of the classes, and the parts of the variables `ps` are their own classes. -/
def nestClausesWith (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id) (defs : List (SmtTerm × SmtTerm))
    (ts : List SmtTerm) : List SmtTerm :=
  if decide (qs.map (·.c)).Nodup && freeClosed D qs F && fineData D V F && ns.all (fun q => q.bad.all V.contains) then
    let rs := nestRoots D S Γ F V qs ns norm J cs ps defs ts
    let B := fun t => (rs.find? fun p => decide (p.1 = t)).map Prod.snd
    qs.flatMap fun q => match classShape D S q with
      | none => []
      | some k =>
        let cs := if ns.contains q then allItems D S Γ F V qs ns norm J cs q k ts else []
        let es := fieldItems D q k B ts ++ cs
        itemClauses D k es (es ++ testedItems D q k Γ ps ts) ++
          cs.map (fun a => impsOf a.1 (.eq (k.cls D a.2.1) a.2.1))
  else []

/-- The call `c` is one of the class function or of the equivalence of a quotient of `ns`, at own
representations. -/
def nestCallOk (defs : List (SmtTerm × SmtTerm)) (c : SmtTerm) : Bool :=
  ns.any fun q => match classShape D S q with
    | none => false
    | some k => match smtArgs c with
      | [a] => decide (c = k.cls D a) && (k.field? a).any (ownTm D S Γ F V qs ns defs 20 k.T)
      | [a, b] => k.hasF && !k.sf.prop && decide (c = k.eqv D a b) && ownTm D S Γ F V qs ns defs 20 k.T a &&
          ownTm D S Γ F V qs ns defs 20 k.T b
      | _ => false

/-- The calls of `C` that `nestCallOk` holds of, under the guards of the cases of `cs` whose definitions show it. -/
def nestCallsWith (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  if decide (qs.map (·.c)).Nodup && freeClosed D qs F && fineData D V F && ns.all (fun q => q.bad.all V.contains) then
    C.filterMap fun c => (cs.find? fun p => nestCallOk D S Γ F V qs ns p.2 c).map (·.1, c)
  else []

end Check

/-- The clauses of the quotients `ns` of the steps of `r`, for classes of own representations and their fields,
and those of the calls that have values. -/
def nestX (r : TermSteps) (ps : List Id) (qs ns : List ClassSig)
    (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  if ns.isEmpty then [] else
    let V := (ns.flatMap (·.bad)).eraseDups
    nestClausesWith (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (freeFineData (dataOf r) qs V) V qs ns (normCall (Inox.Rules.pathsI r)) (leastGuards J) (defCases r) ps (stepDefs r) (stepSubterms r)

/-- The calls of the class functions and of the equivalences of the quotients `ns` at own representations, in
the steps of `r` and in the bodies of the functions that these call. -/
def nestCalls (r : TermSteps) (qs ns : List ClassSig) : List (SmtTerm × SmtTerm) :=
  if ns.isEmpty then [] else
    let D := dataOf r
    let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
    let V := (ns.flatMap (·.bad)).eraseDups
    let F := freeFineData D qs V
    let es := funEqs r
    let cs := defCases r
    -- the signatures of the equations, computed once (`defEqT_eq`, `srcCallsT_eq`)
    let T := Inox.Joined.defTab es D
    let keep := fun c => (Inox.Joined.defEqT T c).isSome || cs.any fun p => nestCallOk D (sigsR r) Γ F V qs ns p.2 c
    nestCallsWith D (sigsR r) Γ F V qs ns cs (Inox.Joined.bodyCands (Inox.Joined.srcCallsT (Inox.Joined.srcTab es D)) keep 2
      ((Inox.Rules.clauseCalls r keep).map Prod.snd).eraseDups)

/-- `nestCallOk`, where `ks` has the shapes of the classes of the quotients `ns` (`classShape`). -/
def nestCallOkT (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (F V : List Id) (qs ns : List ClassSig)
    (ks : List ClassShape) (defs : List (SmtTerm × SmtTerm)) (c : SmtTerm) : Bool :=
  ks.any fun k => match smtArgs c with
    | [a] => decide (c = k.cls D a) && (k.field? a).any (ownTm D S Γ F V qs ns defs 20 k.T)
    | [a, b] => k.hasF && !k.sf.prop && decide (c = k.eqv D a b) && ownTm D S Γ F V qs ns defs 20 k.T a &&
        ownTm D S Γ F V qs ns defs 20 k.T b
    | _ => false

theorem nestCallOkT_eq (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (F V : List Id) (qs ns : List ClassSig) :
    nestCallOkT D S Γ F V qs ns (ns.filterMap (classShape D S)) = nestCallOk D S Γ F V qs ns := by
  funext defs c
  simp only [nestCallOkT, nestCallOk, List.any_filterMap]
  congr 1
  funext q
  cases classShape D S q <;> rfl

/-- `nestCalls`, which reads the shapes of the classes once for all calls. -/
def nestCallsOnce (r : TermSteps) (qs ns : List ClassSig) : List (SmtTerm × SmtTerm) :=
  if ns.isEmpty then [] else
    let D := dataOf r
    let S := sigsR r
    let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
    let V := (ns.flatMap (·.bad)).eraseDups
    let F := freeFineData D qs V
    let es := funEqs r
    let cs := defCases r
    let T := Inox.Joined.defTab es D
    let ks := ns.filterMap (classShape D S)
    let keep := fun c => (Inox.Joined.defEqT T c).isSome || cs.any fun p => nestCallOkT D S Γ F V qs ns ks p.2 c
    let C := Inox.Joined.bodyCands (Inox.Joined.srcCallsT (Inox.Joined.srcTab es D)) keep 2
      ((Inox.Rules.clauseCalls r keep).map Prod.snd).eraseDups
    if decide (qs.map (·.c)).Nodup && freeClosed D qs F && fineData D V F && ns.all (fun q => q.bad.all V.contains) then
      C.filterMap fun c => (cs.find? fun p => nestCallOkT D S Γ F V qs ns ks p.2 c).map (·.1, c)
    else []

@[csimp] theorem nestCalls_eq_once : @nestCalls = @nestCallsOnce := by
  funext r qs ns
  simp only [nestCalls, nestCallsOnce, nestCallsWith, nestCallOkT_eq]

/-! ## The clauses hold -/

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {F V : List Id} {qs ns : List ClassSig}

theorem ClassShape.field?_some {k : ClassShape} {a x : SmtTerm} (h : k.field? a = some x) :
    a = .Apply (.DtCons (nm k.d.name) k.d.decl k.i) x := by
  unfold ClassShape.field? at h
  split at h
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      cases h
      rfl
    · cases h
  · cases h

/-- The value of a construction of the constructor of `k`. -/
theorem eval_cons1 (hD : DataOk D) {q : ClassSig} {k : ClassShape} {y : Id}
    (hc : findCtor D q.c = some (k.d, k.i, [(y, k.T)])) {M : SmtModel} {x : SmtTerm} {v : Value}
    (hv : HasV D v k.T) (hx : __smtx_model_eval M x = trV D v) :
    __smtx_model_eval M (.Apply (.DtCons (nm k.d.name) k.d.decl k.i) x) = trV D (.ADTV q.c [] [v]) := by
  rw [trV_cons1 hc, eval_apply_plain M rfl, hx]
  have := applyAll_ctor M [trV D v] (.DtCons (nm k.d.name) k.d.decl k.i) trivial
    (by simpa using trV_ne hD hv)
  simpa [applyAll, applyVs, __smtx_model_eval] using this

/-- The value of a construction whose arguments have values. -/
theorem eval_ctorSpine (hD : DataOk D) {M : SmtModel} {z : SmtTerm} {s : native_String} {dd : SmtDatatypeDecl} {i : Nat}
    (hz : smtHead z = .DtCons s dd i) {vs : List Value} {Ts : List Ty} (hvs : List.Forall₂ (HasV D) vs Ts)
    (he : (smtArgs z).map (__smtx_model_eval M) = vs.map (trV D)) :
    __smtx_model_eval M z = applyVs (.DtCons s dd i) (vs.map (trV D)) := by
  conv => lhs; rw [← Inox.Rules.spine_smtHead_smtArgs z, hz]
  rw [eval_spine M _ _ rfl, he]
  refine applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike]) fun a ha => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨T, -, hT⟩ := forall₂_left_of_mem hvs u hu
  exact trV_ne hD hT

variable (hty : LogosTyping) (hcoh : ∀ q ∈ qs, ∀ q' ∈ qs, q'.c = q.c → q' = q) (hF : freeClosed D qs F = true)
  (hFV : fineData D V F = true) (hVs : ∀ q ∈ ns, ∀ c ∈ q.bad, c ∈ V)
  (hok : ∀ q ∈ qs, ClassOk G O P D q) (hns : ∀ q ∈ ns, q ∈ qs ∧ NestOk G O P D qs q) {env : Env}
  (hvars : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) →
    ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v (.ADTType q.d []) ∧ ClassOf G O P D q v v)
  {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
include hty hcoh hF hFV hVs hok hns hvars hw hC hV

/-- **The terms of `ownTm` have own values.** -/
theorem ownTm_ok (hD : dataCheck D = true) {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true) :
    ∀ (n : Nat) (T : Ty) (t : SmtTerm), ownTm D S Γ F V qs ns defs n T t = true →
    ∃ v, HasV D v T ∧ __smtx_model_eval M t = trV D v ∧ Own G O P D qs v ∧ Fine qs V v
  | 0, _, _, h => by simp [ownTm] at h
  | n + 1, T, t, h => by
    unfold ownTm at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨v, hv, he⟩ := val_of_typed hty hD h.1.2 hw h.2
        exact ⟨v, hv, he, own_of_tyIn hF _ v T (Nat.lt_succ_self _) hv h.1.1,
          fine_of_tyIn hF hFV _ v T (Nat.lt_succ_self _) hv h.1.1⟩
      · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true] at h
        obtain ⟨hT, hs⟩ := h
        obtain rfl := tyBeq_eq _ _ hT
        split at hs
        swap
        · cases hs
        next k hk =>
        obtain ⟨fx, hc, hd, hg, hgn, hgp, hgs, -, -, -, -, hvd, -⟩ := classShape_spec hk
        have hfi : ∀ {w}, HasV D w (.ADTType q.d []) → Fine qs V w := fun hw => by
          obtain ⟨_, rfl⟩ := (hok q hq).shape _ hw
          exact .quot hq
        rcases Bool.or_eq_true_iff.mp hs with h | h
        · obtain ⟨i, hi, h⟩ := List.any_eq_true.mp h
          obtain rfl : i.1 = t := by simpa using h
          obtain ⟨_, w, -, -, hwT, hww, he, -⟩ := varItems_ok hk (hok q hq) (hvars q hq) hV i hi
          exact ⟨w, hwT, he, own_of_classOf hq (hcoh q hq) (hok q hq) hwT hww, hfi hwT⟩
        · obtain ⟨⟨h', a⟩, ht, ha⟩ := (Option.any_eq_true _ _).mp h
          obtain rfl : t = .Apply h' a := by
            unfold appOf at ht
            split at ht <;> cases ht
            rfl
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha
          obtain ⟨rfl, ⟨hfull, ha⟩ | ⟨hqn, ha⟩⟩ := ha
          · obtain ⟨va, hva, hea⟩ := val_of_typed hty hD hvd hw ha
            obtain ⟨w, hcl, hwT, hww⟩ := (hok q hq).total hfull _ hva
            exact ⟨w, hwT, eval_cls hg hgn hgp hgs hC hva hcl hea,
              own_of_classOf hq (hcoh q hq) (hok q hq) hwT hww, hfi hwT⟩
          · obtain ⟨x, hx, ha⟩ := (Option.any_eq_true _ _).mp ha
            obtain ⟨v, hv, he, hown, hfn⟩ := ownTm_ok hD hdefs n _ _ ha
            obtain rfl := ClassShape.field?_some hx
            have hva : HasV D (.ADTV q.c [] [v]) (.ADTType q.d []) := hd ▸ hasV_adt hc (.cons hv .nil)
            obtain ⟨w, hcl, hwT, hww⟩ := (hns q (List.contains_iff_mem.mp hqn)).2 v hva hown
              (hfn.mono (hVs q (List.contains_iff_mem.mp hqn)))
            exact ⟨w, hwT, eval_cls hg hgn hgp hgs hC hva hcl (eval_cons1 (dataOk_of_check hD) hc hv he),
              own_of_classOf hq (hcoh q hq) (hok q hq) hwT hww, hfi hwT⟩
    · split at h
      rotate_left
      · obtain ⟨⟨c, u⟩, hp, h⟩ := List.any_eq_true.mp h
        have h1 : c = t := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
        have h2 := (Bool.and_eq_true_iff.mp h).2
        subst h1
        obtain ⟨v, hv, he, h⟩ := ownTm_ok hD hdefs n _ _ h2
        exact ⟨v, hv, (eval_eq_true_eq (hdefs _ hp) fun r hr => trV_ne_regLanV D _ _ (he.symm.trans hr)).trans he, h⟩
      · cases h
      next s dd i hz =>
      obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hT⟩, hfs⟩ := h
      obtain rfl := tyBeq_eq _ _ hT
      split at hfs
      swap
      · cases hfs
      next c fs hi =>
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq] at hfs
      obtain ⟨⟨⟨hqc, hcV⟩, hl⟩, hargs⟩ := hfs
      have hargs : ∃ vs, List.Forall₂ (HasV D) vs (fs.map Prod.snd) ∧
          (smtArgs t).map (__smtx_model_eval M) = vs.map (trV D) ∧ ∀ v ∈ vs, Own G O P D qs v ∧ Fine qs V v := by
        have hl : (smtArgs t).length = (fs.map Prod.snd).length := by simpa using hl
        generalize smtArgs t = us at hargs hl
        generalize fs.map Prod.snd = Ts at hargs hl
        induction us generalizing Ts with
        | nil =>
          cases Ts with
          | nil => exact ⟨[], .nil, rfl, by simp⟩
          | cons => simp at hl
        | cons u us ih =>
          cases Ts with
          | nil => simp at hl
          | cons T Ts =>
          obtain ⟨v, h1, h2, h3⟩ := ownTm_ok hD hdefs n _ _ (hargs (u, T) (by simp))
          obtain ⟨vs, g1, g2, g3⟩ := ih Ts (fun p hp => hargs p (by simp [hp])) (by simpa using hl)
          exact ⟨v :: vs, .cons h1 g1, by simp [h2, g2], by simpa using ⟨h3, g3⟩⟩
      obtain ⟨vs, hvs, he, hown⟩ := hargs
      have hfc := findCtor_of (dataOk_of_check hD) hd hi
      exact ⟨.ADTV c [] vs, hasV_adt hfc hvs, by
        rw [eval_ctorSpine (dataOk_of_check hD) hz hvs he]; simp only [trV, hfc, trVs_eq],
        .adt (fun q hq e => absurd e (hqc q hq)) fun _ v hv => (hown v hv).1,
        .adt (fun _ h => by simp [h] at hcV) fun _ v hv => (hown v hv).2⟩

/-- The items of `nestItems` hold. -/
theorem nestItems_ok {cs : List (SmtTerm × List (SmtTerm × SmtTerm))} (hcs : ∀ p ∈ cs, CaseOk M p)
    {q : ClassSig} (hq : q ∈ ns) {k : ClassShape} (hk : classShape D S q = some k)
    {ts : List SmtTerm} : ∀ it ∈ nestItems D S Γ F V qs ns cs k ts, TestedOk G O P D q M it := by
  obtain ⟨fx, hc, hd, hg, hgn, hgp, hgs, -, -, -, hD, -, -⟩ := classShape_spec hk
  intro it hit
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hit
  split at ht
  swap
  · cases ht
  next h a =>
  split at ht
  swap
  · cases ht
  next hh =>
  obtain rfl := of_decide_eq_true hh
  split at ht
  swap
  · cases ht
  next x hx =>
  split at ht
  swap
  · cases ht
  next p hp =>
  have hown := List.find?_some hp
  obtain ⟨⟨b, hb⟩, hdefs⟩ := hcs p (List.mem_of_find?_eq_some hp)
  obtain ⟨it, hin, rfl⟩ := List.mem_map.mp ht
  refine ⟨fun g hg => ?_, fun htest => ?_⟩
  · simp only [guardTests] at hg
    split at hg
    · cases hg
    · obtain rfl := List.mem_singleton.mp hg
      exact ⟨b, hb⟩
  replace hdefs := hdefs (by
    by_cases h1 : p.1 = .Boolean true
    · rw [h1]; simp only [__smtx_model_eval]
    · exact htest _ (by simp [guardTests, h1]))
  obtain rfl := ClassShape.field?_some hx
  obtain ⟨v, hv, he, hown, hfn⟩ := ownTm_ok hty hcoh hF hFV hVs hok hns hvars hw hC hV hD hdefs _ _ _ hown
  have hva : HasV D (.ADTV q.c [] [v]) (.ADTType q.d []) := hd ▸ hasV_adt hc (.cons hv .nil)
  obtain ⟨w, hcl, hwT, hww⟩ := (hns q hq).2 v hva hown (hfn.mono (hVs q hq))
  have hea := eval_cons1 (dataOk_of_check hD) hc hv he
  have h1 := eval_cls hg hgn hgp hgs hC hva hcl hea
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with rfl | rfl | rfl
  · exact ⟨v, w, hva, hcl, hwT, hww, h1, he⟩
  · exact ⟨v, w, hva, hcl, hwT, hww, h1, eval_sel1 (dataOk_of_check hD) hc hea⟩
  · obtain ⟨y, rfl⟩ := (hok q (hns q hq).1).shape w hwT
    exact ⟨y, _, hwT, hww, hwT, hww, h1, eval_sel1 (dataOk_of_check hD) hc h1⟩

omit hty hcoh hF hFV hVs hns hvars hV in
/-- The classes of `calledItems` are ones, where the calls of `J` have values and the class function gives own classes. -/
theorem calledItems_own (hty : LogosTyping) (hS : SigOk D S) (hCT : ∀ n, CallTy G O P D S n)
    {norm : SmtTerm → SmtTerm} (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {q : ClassSig} (hq : q ∈ qs)
    (hown : ∀ n v w, fcall G O P n q.g [] [] [v] = .Ok w → HasV D w (.ADTType q.d []) → ClassOf G O P D q w w)
    {k : ClassShape} (hk : classShape D S q = some k) {ts : List SmtTerm} :
    ∀ it ∈ calledItems D norm J q k ts, TestedOk G O P D q M it := by
  obtain ⟨fx, hc, -, hg, hgn, hgp, hgs, -, -, -, hD, hvd, hvT⟩ := classShape_spec hk
  intro it hit
  unfold calledItems at hit
  dsimp only at hit
  split at hit
  · cases hit
  next hret =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hret
  obtain ⟨⟨-, happ⟩, hret⟩ := hret
  have hret := tyBeq_eq _ _ hret
  obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hit
  split at ht
  swap
  · cases ht
  next h a =>
  split at ht
  swap
  · cases ht
  next hh =>
  obtain rfl := of_decide_eq_true hh
  split at ht
  swap
  · cases ht
  next p hp =>
  have hn := List.find?_some hp
  obtain ⟨p, hpJ, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
  obtain ⟨hpJ, hb⟩ := List.mem_filter.mp hpJ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb hn
  obtain ⟨it, hin, rfl⟩ := List.mem_map.mp ht
  refine ⟨fun g hg => ?_, fun htest => ?_⟩
  · simp only [guardTests] at hg
    split at hg
    · cases hg
    · obtain rfl := List.mem_singleton.mp hg
      exact eval_bool hty hw hb.2
  have hcall : Called G O P D S M (.Apply (ClassShape.head D k.sg) a) :=
    (hnorm _).mp (hn ▸ (hnorm _).mpr (hJ p hpJ (by
      by_cases h1 : p.1 = .Boolean true
      · rw [h1]; simp only [__smtx_model_eval]
      · exact htest _ (by simp [guardTests, h1]))))
  obtain ⟨s, hs, us, vs, he, hus, hvs, n, w, hr⟩ := hcall
  have hhd := congrArg smtHead he
  have hargs := congrArg smtArgs he
  simp only [smtHead_spine, smtHead, ClassShape.head] at hhd
  obtain rfl : s = k.sg := sig_eq_of_name hS.nodup hs hg (nm_inj (uconst_inj hhd.symm))
  simp only [smtArgs_spine, smtArgs, ClassShape.head, List.nil_append] at hargs
  subst hargs
  rw [hgs] at hvs
  obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := by
    cases hvs with | cons _ h => cases h; exact ⟨_, rfl⟩
  have hv : HasV D v (.ADTType q.d []) := (List.forall₂_cons.mp hvs).1
  have hea : __smtx_model_eval M a = trV D v := by simpa using hus
  rcases hr with ⟨-, hf⟩ | ⟨h, -⟩
  swap
  · exact absurd h happ
  have hwT : HasV D w (.ADTType q.d []) := hret ▸ (hCT n).1 _ hg hgp [] _ _ (by rw [hgs]; exact hvs) hf
  rw [hgn] at hf
  have hww := hown n v w hf hwT
  obtain ⟨x, rfl⟩ := (hok q hq).shape v hv
  have hcl : ClassOf G O P D q (.ADTV q.c [] [x]) w := ⟨n, w, hf, hwT, rfl⟩
  have h1 := eval_cls hg hgn hgp hgs hC hv hcl hea
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with rfl | rfl | rfl
  · exact ⟨x, w, hv, hcl, hwT, hww, h1, eval_rep hty hD hc hvT hw hea⟩
  · exact ⟨x, w, hv, hcl, hwT, hww, h1, eval_sel1 (dataOk_of_check hD) hc hea⟩
  · obtain ⟨y, rfl⟩ := (hok q hq).shape w hwT
    exact ⟨y, _, hwT, hww, hwT, hww, h1, eval_sel1 (dataOk_of_check hD) hc h1⟩

omit hty hcoh hF hFV hVs hns hvars hV in
/-- `calledItems_own`, where the parts of the classes are own as well. -/
theorem calledItems_ok (hty : LogosTyping) (hS : SigOk D S) (hCT : ∀ n, CallTy G O P D S n)
    {norm : SmtTerm → SmtTerm} (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {q : ClassSig} (hq : q ∈ qs) (hPO : PartsOwn G O P D qs q)
    {k : ClassShape} (hk : classShape D S q = some k) {ts : List SmtTerm} :
    ∀ it ∈ calledItems D norm J q k ts, TestedOk G O P D q M it :=
  calledItems_own hok hw hC hty hS hCT hnorm hJ hq (fun n v w h h' => (hPO n v w h h').1) hk

end Sound

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {F V : List Id} {qs ns : List ClassSig}

variable (hty : LogosTyping)
  (hok : ∀ q ∈ qs, ClassOk G O P D q) (hns : ∀ q ∈ ns, q ∈ qs ∧ NestOk G O P D qs q) {env : Env}
  (hvars : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) →
    ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v (.ADTType q.d []) ∧ ClassOf G O P D q v v)
  {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
include hty hok hns hvars hw hC hV

/-- **The clauses of the classes of own representations hold.** -/
theorem nestClausesWith_hold (hS : SigOk D S) (hCT : ∀ n, CallTy G O P D S n)
    {norm : SmtTerm → SmtTerm} (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) (hPO : ∀ q ∈ ns, PartsOwn G O P D qs q) (hPC : ∀ m, PCallsOk G O P D S m M)
    (hΓ : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    {ps : List Id} (hparts : ∀ q ∈ qs, ∀ y ∈ ps, ∀ T v w, Γ.lookup y = some T → lookup_var (env_vars env) y = .Ok v →
      PartOf D v T w (.ADTType q.d []) → ClassOf G O P D q w w)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {cs : List (SmtTerm × List (SmtTerm × SmtTerm))} (hcase : ∀ p ∈ cs, CaseOk M p)
    {ts : List SmtTerm} : ∀ c ∈ nestClausesWith D S Γ F V qs ns norm J cs ps defs ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold nestClausesWith at hc
  split at hc
  swap
  · cases hc
  next hF =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := ns), List.all_eq_true (l := ClassSig.bad _),
    List.contains_iff_mem] at hF
  obtain ⟨⟨hF, hFV⟩, hVs⟩ := hF
  have hcs := fun {q : ClassSig} (hq : q ∈ ns) {k : ClassShape} (hk : classShape D S q = some k) =>
    fun it (hit : it ∈ allItems D S Γ F V qs ns norm J cs q k ts) => (List.mem_append.mp hit).elim
      (nestItems_ok hty (fun _ hq _ hq' e => List.inj_on_of_nodup_map hF.1 hq' hq e) hF.2 hFV hVs hok hns hvars hw hC hV
        hcase hq hk it)
      (calledItems_ok hok hw hC hty hS hCT hnorm hJ (hns q hq).1 (hPO q hq) hk it)
  -- the classes, and their symbols, have values whose fields are their own classes
  have hB : ∀ t T, (((nestRoots D S Γ F V qs ns norm J cs ps defs ts).find? fun p => decide (p.1 = t)).map Prod.snd) = some T →
      ∃ v, HasV D v T ∧ (∀ q ∈ qs, ∀ w, PartOf D v T w (.ADTType q.d []) → ClassOf G O P D q w w) ∧
        __smtx_model_eval M t = trV D v := by
    intro t T h
    obtain ⟨⟨t', T'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain rfl : t' = t := by simpa using List.find?_some hf
    -- a symbol that a definition gives a term has its value
    have hsym : ∀ p ∈ defs, ∀ v, __smtx_model_eval M p.2 = trV D v → __smtx_model_eval M p.1 = trV D v :=
      fun p hp v he => (eval_eq_true_eq (hdefs p hp) fun r hr => trV_ne_regLanV D _ _ (he.symm.trans hr)).trans he
    rcases List.mem_append.mp (List.mem_of_find?_eq_some hf) with h | h
    · obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp h
      obtain ⟨T, hT, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      obtain ⟨v, h1, ⟨y, hy, h2, h3⟩, h4⟩ := varTy_sound hΓ hV _ _ hT
      exact ⟨v, h1, fun q hq w hw => hparts q hq y hy _ v w h2 h3 hw, hsym p hp v h4⟩
    obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp h
    split at h
    · cases h
    next k hk =>
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    cases he
    obtain ⟨⟨gs, i'⟩, hi', h0⟩ := List.mem_filterMap.mp hi
    split at h0
    swap
    · cases h0
    next hgs =>
    obtain rfl : gs = [] := by simpa using hgs
    cases h0
    obtain ⟨x, w, -, ⟨n, w', hn, hwT, htr⟩, -, -, he, -⟩ := (hcs hq hk _ hi').2 (fun _ h => by cases h)
    refine ⟨w', hwT, (hPO q hq n _ w' hn hwT).2, ?_⟩
    rw [htr]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact he
    · obtain ⟨p, hp, ht⟩ := List.mem_filterMap.mp ht
      split at ht
      · next e =>
        cases ht
        exact hsym p hp w (e ▸ he)
      · cases ht
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  next k hk =>
  obtain ⟨fx, hct, -, -, -, -, -, -, -, -, hD, -, -⟩ := classShape_spec hk
  have hcs' : ∀ i ∈ (if ns.contains q then allItems D S Γ F V qs ns norm J cs q k ts else []), TestedOk G O P D q M i := by
    intro i hi
    split at hi
    · next h => exact hcs (List.contains_iff_mem.mp h) hk i hi
    · cases hi
  have hes : ∀ p ∈ fieldItems D q k (fun t => ((nestRoots D S Γ F V qs ns norm J cs ps defs ts).find? fun p => decide (p.1 = t)).map Prod.snd) ts ++
      (if ns.contains q then allItems D S Γ F V qs ns norm J cs q k ts else []), TestedOk G O P D q M p :=
    fun p hp => (List.mem_append.mp hp).elim
    (fieldItems_ok (ts := ts) (dataOk_of_check hD) hct (hok q hq) hB (fun v T w h hw => h q hq w hw) p)
    (hcs' p)
  rcases List.mem_append.mp hc with hc | hc
  · exact itemClauses_hold (hok q hq) hk hC hPC hes (fun p hp => (List.mem_append.mp hp).elim (hes p)
      (testedItems_ok hty (hok q hq) hΓ (fun x hx v hv => by
        obtain ⟨v', hv', -, h⟩ := hvars q hq x hx
        cases hv.symm.trans hv'
        exact h) (hparts q hq) hw hC hV hk p)) c hc
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact (impsOf_holds (by simp only [__smtx_model_eval]; exact eval_eq_bool _ _) (hcs' a ha).1).2 fun h =>
      (cls_holds hk hC ((hcs' a ha).2 h)).1

/-- **The calls of `nestCallsWith` have values.** -/
theorem inv_nestCallsWith {cs : List (SmtTerm × List (SmtTerm × SmtTerm))} (hcase : ∀ p ∈ cs, CaseOk M p)
    (C : List SmtTerm) : Inv G O P D S M (nestCallsWith D S Γ F V qs ns cs C) := by
  rintro ⟨g, c⟩ hc hgt
  unfold nestCallsWith at hc
  split at hc
  swap
  · cases hc
  next hF =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := ns), List.all_eq_true (l := ClassSig.bad _),
    List.contains_iff_mem] at hF
  obtain ⟨⟨hF, hFV⟩, hVs⟩ := hF
  obtain ⟨c', -, hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hc
  cases he
  have hdefs := (hcase p (List.mem_of_find?_eq_some hp)).2 hgt
  have hc := List.find?_some hp
  obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp hc
  split at hc
  · cases hc
  next k hk =>
  obtain ⟨fx, hf, hd, hg, hgn, hgp, hgs, hsf, hfn, hfs, hD, -, -⟩ := classShape_spec hk
  have hown := ownTm_ok hty (fun _ hq _ hq' e => List.inj_on_of_nodup_map hF.1 hq' hq e) hF.2 hFV hVs hok hns hvars hw hC hV hD hdefs
  have hcx : ∀ {x}, HasV D x k.T → HasV D (.ADTV q.c [] [x]) (.ADTType q.d []) :=
    fun h => hd ▸ hasV_adt hf (.cons h .nil)
  split at hc
  · next a _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hc, ha⟩ := hc
    obtain ⟨x, hx, ha⟩ := (Option.any_eq_true _ _).mp ha
    obtain ⟨v, hv, he, ho, hfi⟩ := hown _ _ _ ha
    obtain rfl := ClassShape.field?_some hx
    obtain ⟨w, ⟨n, w', hn, -⟩, -, -⟩ := (hns q hq).2 v (hcx hv) ho (hfi.mono (hVs q hq))
    exact ⟨k.sg, hg, [_], [.ADTV q.c [] [v]], hc, by simp [eval_cons1 (dataOk_of_check hD) hf hv he],
      by rw [hgs]; exact .cons (hcx hv) .nil, n, w', .inl ⟨hgp, by rw [hgn]; exact hn⟩⟩
  · next a b _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hkf, hfp⟩, hc⟩, ha⟩, hb⟩ := hc
    obtain ⟨x, hx, hea, hox, hfx⟩ := hown _ _ _ ha
    obtain ⟨y, hy, heb, hoy, hfy⟩ := hown _ _ _ hb
    obtain ⟨v, hv, -, -⟩ := (hns q hq).2 x (hcx hx) hox (hfx.mono (hVs q hq))
    obtain ⟨w, hw', -, -⟩ := (hns q hq).2 y (hcx hy) hoy (hfy.mono (hVs q hq))
    obtain ⟨n, β, hn, -⟩ := (hok q (hns q hq).1).eqv (classShape_hasF hk ▸ hkf) x y v w (hcx hx) (hcx hy) hv hw'
    replace hn := hn.resolve_right fun h => by
      rw [classShape_prop hk hkf h.1] at hfp; cases hfp
    exact ⟨k.sf, hsf hkf, [a, b], [x, y], hc, by simp [hea, heb],
      by rw [hfs hkf]; exact .cons hx (.cons hy .nil), n, _, .inl ⟨hfp, by rw [hfn hkf]; exact hn⟩⟩
  · cases hc

end Sound

end Inox.Certify
