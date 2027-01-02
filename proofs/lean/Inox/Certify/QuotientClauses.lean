/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.TermSet
public import Inox.Certify.ClassOk
public import Inox.Rules.Model
public import Inox.Joined.ParamTyping
public import Inox.Joined.TotalRules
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

@[expose] public section


/-!
# The clauses that the solver states of quotients

The unrolling of a query with quotients states, of the classes that its terms take, that two classes
are equal where the equivalence holds of the representations of their constructions, and that the
class of a class is itself. `quotX r qs` gives these clauses, for the terms of the steps of `r`, of
each quotient of `qs`:

- for terms `g a` and `g b` of the class function `g` of a quotient, with `rep a` the representation
  `x` where `a` is the construction `c x`, and the selection of the field of `a` otherwise:
  `(= (= (g a) (g b)) (f (rep a) (rep b)))`, with `f` the equivalence of the quotient;
- the same of the variables `p` of the query of the datatype of the quotient, with `p` for `g a` and
  the selection of the field of `p` for `rep a`, and `(= p (g p))`;
- the same of `g a` as the class of itself, with the selection of the field of `g a` for `rep a`;
- `(= (g (g a)) (g a))`.

`quotX_holds` proves that each holds in every intended model of a solution of the query, where the
graph and the program say of each quotient what `ClassOk` says, and the values of the variables of
the query of the datatype of a quotient are their own classes. These are the clauses `X` of
`no_solutionQ_rules` (`Inox/Certify/QuotientRules.lean`).

A clause is only stated of a quotient whose datatype, class function and equivalence have the
shapes that the proof asks for (`classShape`), and of terms of the sort of the datatype, so that the
clauses hold of any reading of the certificate.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

set_option linter.unusedSectionVars false

/-- How a quotient of the query is stated in the script: the datatype `d` of the quotient, with the
constructor at index `i` and the type `T` of its one field, and the signatures of the class
function `sg` and of the equivalence `sf`, which is one of the query where `hasF` is true. -/
structure ClassShape where
  d : Data
  i : Nat
  T : Ty
  sg : Sig
  sf : Sig
  hasF : Bool := true

/-- The types whose SMT values are those of values (`typed_invB`): ones that reach no reals. -/
def valTyB (D : List Data) (T : Ty) : Bool :=
  (kind D T).isSome && invTyB D T

/-- The shape of the quotient `q` in the datatypes `D` and the signatures `S`, where it has the one
that the clauses need: its datatype has the constructor `q.c` of one field, the class function is a
function of the datatype, and the equivalence, where the query has it, a function of two values of the field. -/
def classShape (D : List Data) (S : List Sig) (q : ClassSig) : Option ClassShape :=
  match findCtor D q.c with
  | some (d, i, [(_, T)]) =>
    match S.find? (·.name == q.g), (if q.hasF then S.find? (·.name == q.f) else S.find? (·.name == q.g)) with
    | some sg, some sf =>
      if decide (d.name = q.d) && !sg.prop &&
          tyBeq (.TupleType (sg.params.map Prod.snd)) (.TupleType [.ADTType q.d []]) &&
          (!q.hasF || tyBeq (.TupleType (sf.params.map Prod.snd)) (.TupleType [T, T])) && dataCheck D &&
          valTyB D (.ADTType q.d []) && valTyB D T && (!q.hasF || !q.prop || sf.prop) then
        some ⟨d, i, T, sg, sf, q.hasF⟩
      else none
    | _, _ => none
  | _ => none

/-- The function symbol of a signature. -/
def ClassShape.head (D : List Data) (s : Sig) : SmtTerm := .UConst (nm s.name) (s.toDef D).ty

/-- The class of `a`. -/
def ClassShape.cls (D : List Data) (k : ClassShape) (a : SmtTerm) : SmtTerm :=
  .Apply (ClassShape.head D k.sg) a

/-- The selection of the field of `a`. -/
def ClassShape.sel (k : ClassShape) (a : SmtTerm) : SmtTerm :=
  .Apply (.DtSel (nm k.d.name) k.d.decl k.i 0) a

/-- The representation of the construction `a`: its field where it is a construction, of a term of
the type of the field, and its selection otherwise. -/
def ClassShape.rep (D : List Data) (k : ClassShape) (a : SmtTerm) : SmtTerm :=
  match a with
  | .Apply (.DtCons s dd j) x =>
    if decide (s = nm k.d.name) && decide (dd = k.d.decl) && decide (j = k.i) &&
        decide (__smtx_typeof x = trT D k.T) then x
    else k.sel a
  | _ => k.sel a

/-- The equivalence of `a` and `b`. -/
def ClassShape.eqv (D : List Data) (k : ClassShape) (a b : SmtTerm) : SmtTerm :=
  spine (ClassShape.head D k.sf) [a, b]

/-- The items `l`, where the query has a function for the equivalence, to compare them with others. -/
def ClassShape.paired {α : Type} (k : ClassShape) (l : List α) : List α := if k.hasF then l else []

theorem ClassShape.mem_paired {α : Type} {k : ClassShape} {l : List α} {a : α} (h : a ∈ k.paired l) :
    k.hasF = true ∧ a ∈ l := by
  unfold ClassShape.paired at h
  split at h
  · next hf => exact ⟨hf, h⟩
  · cases h

/-- Collects the subterms of `t` under the Boolean connectives and applications. -/
def quotSubterms : SmtTerm → List SmtTerm
  | .Apply f a => .Apply f a :: (quotSubterms f ++ quotSubterms a)
  | .not u => quotSubterms u
  | .and a b => quotSubterms a ++ quotSubterms b
  | .or a b => quotSubterms a ++ quotSubterms b
  | .imp a b => quotSubterms a ++ quotSubterms b
  | .eq a b => .eq a b :: (quotSubterms a ++ quotSubterms b)
  | .ite c a b => .ite c a b :: (quotSubterms c ++ quotSubterms a ++ quotSubterms b)
  | t => [t]

/-- The classes of the terms `ts` that are classes of `k`, of terms of its datatype, with the
representations of their constructions: the field of a construction, the selection of the field,
which the clauses of the solver have of the symbols that stand for constructions, and the field of the
class, which is its own. None are of a quotient that isn't `full`, as only some constructions have a class. -/
def classItems (D : List Data) (q : ClassSig) (k : ClassShape) (ts : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  ts.flatMap fun t =>
    match t with
    | .Apply h a =>
      if q.full && decide (h = ClassShape.head D k.sg) && decide (__smtx_typeof a = trT D (.ADTType q.d []))
      then (if k.rep D a = k.sel a then [(t, k.sel a)] else [(t, k.rep D a), (t, k.sel a)]) ++
        [(t, k.sel t)]
      else []
    | _ => []

/-- The constants of the variables of `Γ` of the datatype of `q`, with the selections of their
fields. -/
def varItems (D : List Data) (q : ClassSig) (k : ClassShape) (Γ : List (Id × Ty)) :
    List (SmtTerm × SmtTerm) :=
  Γ.filterMap fun p =>
    match Γ.lookup p.1 with
    | some T =>
      if tyBeq T (.ADTType q.d []) then
        some (.UConst (nm p.1) (trT D T), k.sel (.UConst (nm p.1) (trT D T)))
      else none
    | none => none

/-- The clauses of the quotient `q` of the terms `ts` and the variables `Γ`. -/
def quotClausesOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ts : List SmtTerm)
    (q : ClassSig) : List SmtTerm :=
  match classShape D S q with
  | none => []
  | some k =>
    let cs := classItems D q k ts
    let vs := varItems D q k Γ
    let items := cs ++ vs
    (k.paired items).flatMap (fun a => items.map fun b => .eq (.eq a.1 b.1) (k.eqv D a.2 b.2)) ++
      vs.map (fun p => .eq p.1 (k.cls D p.1)) ++
      cs.map (fun a => .eq (k.cls D a.1) a.1)

/-- The clauses of the quotients `qs` of the terms `ts` and the variables `Γ`. -/
def quotClausesWith (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ts : List SmtTerm)
    (qs : List ClassSig) : List SmtTerm :=
  qs.flatMap (quotClausesOf D S Γ (distinctTerms (ts.flatMap quotSubterms)))

/-- The terms of the steps of `r`: of its base clauses, of the clauses of its steps, of its facts,
and of the definitions and the clauses of its instances. -/
def stepTerms (r : TermSteps) : List SmtTerm :=
  (r.base ++ r.fresh.flatMap Step.clauses ++ r.facts ++
    r.instances.flatMap (fun p => p.1 ++ p.2)).map __eo_to_smt

/-- The subterms of the steps of `r` that clauses are about (`quotSubterms`), each once. -/
def stepSubterms (r : TermSteps) : List SmtTerm := distinctTerms ((stepTerms r).flatMap quotSubterms)

/-- The clauses that the unrolling states of the quotients `qs`, for the terms of the steps of
`r`. -/
def quotX (r : TermSteps) (qs : List ClassSig) : List SmtTerm :=
  quotClausesWith (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (stepTerms r) qs

/-- The call `c` is one of the class function or of the equivalence of a quotient of `ks`, at terms of
the types of its parameters, which are those of variables of `Γ` where the quotient isn't `full`. -/
def quotCallOk (D : List Data) (Γ : List (Id × Ty)) (ks : List (ClassSig × ClassShape)) (c : SmtTerm) : Bool :=
  ks.any fun (q, k) => if !q.full then
    let vs := varItems D q k Γ
    vs.any (fun a => decide (c = k.cls D a.1)) ||
      k.hasF && !k.sf.prop && vs.any fun a => vs.any fun b => decide (c = k.eqv D a.2 b.2)
  else match smtArgs c with
    | [a] => decide (c = k.cls D a) && decide (__smtx_typeof a = trT D (.ADTType q.d []))
    | [a, b] => k.hasF && !k.sf.prop && decide (c = k.eqv D a b) && decide (__smtx_typeof a = trT D k.T) &&
        decide (__smtx_typeof b = trT D k.T)
    | _ => false

/-- The calls of the class functions and of the equivalences of the quotients `qs` among the terms `C`. -/
def quotCallsOf (r : TermSteps) (qs : List ClassSig) : List SmtTerm → List (SmtTerm × SmtTerm) :=
  let ks := qs.filterMap fun q => (classShape (dataOf r) (sigsR r) q).map (q, ·)
  let ok := quotCallOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ks
  fun C => (C.filter ok).map (.Boolean true, ·)

/-- The calls of the equivalences of the quotients `ks` between two constructions whose classes are among the terms
`ts`: the clauses of the quotients (`quotClausesOf`) compare these classes by them, also where the steps don't. -/
def builtEqvs (D : List Data) (ks : List (ClassSig × ClassShape)) (ts : List SmtTerm) : List SmtTerm :=
  ks.flatMap fun (_, k) => if !k.hasF then [] else
    let as := (ts.filterMap fun t => match t with
      | .Apply h a => if decide (h = ClassShape.head D k.sg) then
          let b := k.rep D a
          if decide (b = k.sel a) then none else some b
        else none
      | _ => none).eraseDups
    as.flatMap fun a => as.filterMap fun b => if decide (a = b) then none else some (k.eqv D a b)

/-- The calls of the class functions and of the equivalences of the quotients `qs` in the steps of
`r`, those between its constructions (`builtEqvs`), and those in the bodies of the functions that these call. -/
def quotCalls (r : TermSteps) (qs : List ClassSig) : List (SmtTerm × SmtTerm) :=
  let ks := qs.filterMap fun q => (classShape (dataOf r) (sigsR r) q).map (q, ·)
  let ok := quotCallOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ks
  let D := dataOf r
  let es := funEqs r
  -- the signatures of the equations, computed once (`defEqT_eq`, `srcCallsT_eq`)
  let T := Inox.Joined.defTab es D
  let keep := fun c => (Inox.Joined.defEqT T c).isSome || ok c
  quotCallsOf r qs (Inox.Joined.bodyCands (Inox.Joined.srcCallsT (Inox.Joined.srcTab es D)) keep 2
    ((Inox.Rules.clauseCalls r keep).map Prod.snd ++ builtEqvs D ks (stepSubterms r)).eraseDups)

/-! ## The clauses hold -/

section Sound

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem classShape_spec {q : ClassSig} {k : ClassShape} (h : classShape D S q = some k) :
    ∃ x, findCtor D q.c = some (k.d, k.i, [(x, k.T)]) ∧ k.d.name = q.d ∧
      k.sg ∈ S ∧ k.sg.name = q.g ∧ k.sg.prop = false ∧
      k.sg.params.map Prod.snd = [.ADTType q.d []] ∧
      (k.hasF = true → k.sf ∈ S) ∧ (k.hasF = true → k.sf.name = q.f) ∧
      (k.hasF = true → k.sf.params.map Prod.snd = [k.T, k.T]) ∧
      dataCheck D = true ∧ valTyB D (.ADTType q.d []) = true ∧
      valTyB D k.T = true := by
  unfold classShape at h
  split at h
  · next d i x T hc =>
    split at h
    · next sg sf hg hf =>
      split at h
      · next hcond =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨⟨⟨⟨⟨hd, hgp⟩, hgs⟩, hfs⟩, hD⟩, hv1⟩, hv2⟩, -⟩ := hcond
        have hgs := tyBeq_eq _ _ hgs
        injection hgs with hgs
        have hg' := List.find?_some hg
        simp only [beq_iff_eq] at hg'
        refine ⟨x, hc, hd, List.mem_of_find?_eq_some hg, hg', hgp, hgs,
          fun h => ?_, fun h => ?_, fun h => ?_, hD, hv1, hv2⟩
        · have h : q.hasF = true := h
          rw [h] at hf
          exact List.mem_of_find?_eq_some hf
        · have h : q.hasF = true := h
          rw [h] at hf
          simpa using List.find?_some hf
        · have h : q.hasF = true := h
          rw [h] at hfs
          have hfs := tyBeq_eq _ _ (((Bool.or_eq_true _ _).mp hfs).resolve_left (by simp))
          injection hfs
      · cases h
    · cases h
  · cases h

/-- The shape has the function of the equivalence where the quotient has it. -/
theorem classShape_hasF {q : ClassSig} {k : ClassShape} (h : classShape D S q = some k) : k.hasF = q.hasF := by
  unfold classShape at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases h

/-- A value of the type `T` of `valTyB`, in the sort of its SMT term, is that of a value. -/
theorem val_of_typed (hty : LogosTyping) (hD : dataCheck D = true)
    {T : Ty} (hT : valTyB D T = true) {M : SmtModel} (hw : model_wf M) {u : SmtTerm}
    (hu : __smtx_typeof u = trT D T) : ∃ v, HasV D v T ∧ __smtx_model_eval M u = trV D v := by
  simp only [valTyB, Bool.and_eq_true] at hT
  have hF := fragTy_of_kind (foData_of_check hD) hT.1
  have hne : __smtx_typeof u ≠ SmtType.None := hu ▸ trT_ne (dataOk_of_check hD) hF
  obtain ⟨h1, h2⟩ := hty.1 M u hw hne
  obtain ⟨v, hv, he⟩ := typed_invB (dataOk_of_check hD) hF hT.2
    (h1.trans hu) h2
  exact ⟨v, hv, he⟩

/-- The SMT value of a construction of the constructor of `k`. -/
theorem trV_cons1 {q : ClassSig} {k : ClassShape} {x : Id}
    (hc : findCtor D q.c = some (k.d, k.i, [(x, k.T)])) (v : Value) :
    trV D (.ADTV q.c [] [v]) = .Apply (.DtCons (nm k.d.name) k.d.decl k.i) (trV D v) := by
  simp [trV, hc, trVs]

/-- The field of a construction of the constructor of `k`, of the type of the field. -/
theorem hasV_field {q : ClassSig} {k : ClassShape} {x : Id}
    (hc : findCtor D q.c = some (k.d, k.i, [(x, k.T)])) {v : Value}
    (h : HasV D (.ADTV q.c [] [v]) (.ADTType q.d [])) : HasV D v k.T := by
  obtain ⟨c', vs, d', i', fs', he, hc', -, hvs⟩ := hasV_data h
  cases he
  rw [hc] at hc'
  cases hc'
  cases hvs with
  | cons h _ => exact h

/-- The selection of the field of a construction is its field. -/
theorem eval_sel1 (hD : DataOk D) {q : ClassSig} {k : ClassShape} {x : Id}
    (hc : findCtor D q.c = some (k.d, k.i, [(x, k.T)])) {M : SmtModel} {a : SmtTerm} {v : Value}
    (ha : __smtx_model_eval M a = trV D (.ADTV q.c [] [v])) :
    __smtx_model_eval M (k.sel a) = trV D v := by
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  simp only [ClassShape.sel, __smtx_model_eval, ha, __smtx_model_eval_dt_sel, trV, hc,
    trVs_eq, head_applyVs, __smtx_apply_head_value, native_veq, native_ite, decide_true,
    ↓reduceIte]
  rw [dt_num_sels k.d.decl, ctorFields_data hD hd, hi]
  simp only [Option.map_some, Option.getD_some, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil]
  have := arg_nth_applyVs (.DtCons (nm k.d.name) k.d.decl k.i) [trV D v] 0 (trV D v) rfl
  simpa using this

/-- The representation of a construction of the constructor of `k` is its field. -/
theorem eval_rep (hty : LogosTyping) (hD : dataCheck D = true)
    {q : ClassSig} {k : ClassShape} {x : Id} (hc : findCtor D q.c = some (k.d, k.i, [(x, k.T)]))
    (hT : valTyB D k.T = true) {M : SmtModel} (hw : model_wf M) {a : SmtTerm} {v : Value}
    (ha : __smtx_model_eval M a = trV D (.ADTV q.c [] [v])) :
    __smtx_model_eval M (k.rep D a) = trV D v := by
  unfold ClassShape.rep
  split
  · next s dd j y =>
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hy⟩ := hcond
      obtain ⟨u, hu, hyu⟩ := val_of_typed hty hD hT hw hy
      have hne : trV D u ≠ .NotValue := trV_ne (dataOk_of_check hD) hu
      have h1 : __smtx_model_eval M (.Apply (.DtCons (nm k.d.name) k.d.decl k.i) y) =
          .Apply (.DtCons (nm k.d.name) k.d.decl k.i) (trV D u) := by
        rw [eval_apply_plain M rfl, hyu]
        have := applyAll_ctor M [trV D u] (.DtCons (nm k.d.name) k.d.decl k.i) trivial
          (by simpa using hne)
        simpa [applyAll, applyVs, __smtx_model_eval] using this
      rw [h1, trV_cons1 hc] at ha
      injection ha with _ h2
      rw [hyu, h2]
    · exact eval_sel1 (dataOk_of_check hD) hc ha
  · exact eval_sel1 (dataOk_of_check hD) hc ha

/-- The class of a term is the value that the class function gives for its value. -/
theorem eval_cls {q : ClassSig} {k : ClassShape} (hg : k.sg ∈ S) (hgn : k.sg.name = q.g)
    (hgp : k.sg.prop = false) (hgs : k.sg.params.map Prod.snd = [.ADTType q.d []])
    {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M) {a : SmtTerm} {v w : Value}
    (hv : HasV D v (.ADTType q.d [])) (hcl : ClassOf G O P D q v w)
    (ha : __smtx_model_eval M a = trV D v) : __smtx_model_eval M (k.cls D a) = trV D w := by
  obtain ⟨n, w', hn, -, e⟩ := hcl
  have h := (hC n).1 k.sg hg hgp [] [v] w' (by rw [hgs]; exact .cons hv .nil) (by rw [hgn]; exact hn)
  simp only [List.map_cons, List.map_nil, applyAll] at h
  simp only [ClassShape.cls, ClassShape.head]
  rw [eval_apply_plain M rfl, ha, h, e]

/-- The equivalence of a quotient whose equivalence is a predicate is one of the signatures. -/
theorem classShape_prop {q : ClassSig} {k : ClassShape} (h : classShape D S q = some k)
    (he : k.hasF = true) (hp : q.prop = true) : k.sf.prop = true := by
  rw [classShape_hasF h] at he
  unfold classShape at h
  split at h
  · split at h
    · split at h
      · next hcond =>
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond.2 with (h | h) | h
        · rw [he] at h; cases h
        · rw [hp] at h; cases h
        · exact h
      · cases h
    · cases h
  · cases h

/-- The equivalence of two terms is the value that the equivalence gives for their values: that of
its call where it is a function, and the truth of its call where it is a predicate, such as an
equivalence whose body is a quantifier, whose call that gives a Boolean holds or fails as the
Boolean says (`leafT`). -/
theorem eval_eqv {q : ClassSig} {k : ClassShape} (hf : k.sf ∈ S) (hfn : k.sf.name = q.f)
    (hfs : k.sf.params.map Prod.snd = [k.T, k.T])
    {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M) (hPC : ∀ m, PCallsOk G O P D S m M)
    {a b : SmtTerm} {x y : Value} {n : Int}
    {β : Bool} (hx : HasV D x k.T) (hy : HasV D y k.T)
    (hcall : fcall G O P n q.f [] [] [x, y] = .Ok (.BoolV β) ∨
      k.sf.prop = true ∧ ptruth G O P n q.f [] [x, y] = .Ok β)
    (ha : __smtx_model_eval M a = trV D x) (hb : __smtx_model_eval M b = trV D y) :
    __smtx_model_eval M (k.eqv D a b) = .Boolean β := by
  have hvs : List.Forall₂ (HasV D) [x, y] (k.sf.params.map Prod.snd) := by
    rw [hfs]; exact .cons hx (.cons hy .nil)
  have h : applyAll M (__smtx_model_eval M (.UConst (nm k.sf.name) (k.sf.toDef D).ty))
      ([x, y].map (trV D)) = .Boolean β := by
    rcases hcall with hcall | ⟨hp, ht⟩
    · cases hfp : k.sf.prop
      · exact (hC n).1 k.sf hf hfp [] [x, y] (.BoolV β) hvs (by rw [hfn]; exact hcall)
      · exact hPC n k.sf hf hfp [] [x, y] β hvs (by simp only [ptruth, hfn, hcall, Inox.FMono.leafT])
    · exact hPC n k.sf hf hp [] [x, y] β hvs (by rw [hfn]; exact ht)
  simp only [List.map_cons, List.map_nil] at h
  simp only [ClassShape.eqv, ClassShape.head]
  rw [eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, ha, hb]
  rw [h]

variable (G O P D) in
/-- What the clauses know of a term and the representation of its construction in `M`: the term is
the class of a construction of the quotient `q`, of which the representation is the field. -/
def ItemOk (q : ClassSig) (M : SmtModel) (it : SmtTerm × SmtTerm) : Prop :=
  ∃ x w, HasV D (.ADTV q.c [] [x]) (.ADTType q.d []) ∧ ClassOf G O P D q (.ADTV q.c [] [x]) w ∧
    HasV D w (.ADTType q.d []) ∧ ClassOf G O P D q w w ∧
    __smtx_model_eval M it.1 = trV D w ∧ __smtx_model_eval M it.2 = trV D x

theorem classItems_ok (hty : LogosTyping) {q : ClassSig} {k : ClassShape}
    (hk : classShape D S q = some k) (hq : ClassOk G O P D q) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {ts : List SmtTerm} :
    ∀ it ∈ classItems D q k ts, ItemOk G O P D q M it := by
  obtain ⟨fx, hc, -, hg, hgn, hgp, hgs, -, -, -, hD, hvd, hvT⟩ := classShape_spec hk
  intro it hit
  simp only [classItems, List.mem_flatMap] at hit
  obtain ⟨t, -, ht⟩ := hit
  split at ht
  · next h a =>
    split at ht
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hfull, rfl⟩, ha⟩ := hcond
      obtain ⟨va, hva, hea⟩ := val_of_typed hty hD hvd hw ha
      obtain ⟨x, rfl⟩ := hq.shape va hva
      obtain ⟨w, hcl, hwT, hww⟩ := hq.total hfull _ hva
      have h1 := eval_cls hg hgn hgp hgs hC hva hcl hea
      have h2 := eval_rep hty hD hc hvT hw hea
      have h3 := eval_sel1 (dataOk_of_check hD) hc hea
      have hit : it = (.Apply (ClassShape.head D k.sg) a, k.rep D a) ∨
          it = (.Apply (ClassShape.head D k.sg) a, k.sel a) ∨
          it = (.Apply (ClassShape.head D k.sg) a, k.sel (.Apply (ClassShape.head D k.sg) a)) := by
        rcases List.mem_append.mp ht with ht | ht
        · split at ht
          · simp only [List.mem_singleton] at ht
            exact .inr (.inl ht)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            exact ht.imp_right .inl
        · exact .inr (.inr (List.mem_singleton.mp ht))
      rcases hit with rfl | rfl | rfl
      · exact ⟨x, w, hva, hcl, hwT, hww, h1, h2⟩
      · exact ⟨x, w, hva, hcl, hwT, hww, h1, h3⟩
      · obtain ⟨y, rfl⟩ := hq.shape w hwT
        exact ⟨y, _, hwT, hww, hwT, hww, h1, eval_sel1 (dataOk_of_check hD) hc h1⟩
    · simp at ht
  · simp at ht

theorem varItems_ok {q : ClassSig} {k : ClassShape} (hk : classShape D S q = some k)
    (hq : ClassOk G O P D q) {Γ : List (Id × Ty)} {env : Env}
    (hvars : ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∃ v, lookup_var (env_vars env) x = .Ok v ∧
      HasV D v (.ADTType q.d []) ∧ ClassOf G O P D q v v)
    {M : SmtModel} (hV : VarsOk D Γ env M) :
    ∀ it ∈ varItems D q k Γ, ItemOk G O P D q M it := by
  obtain ⟨fx, hc, -, -, -, -, -, -, -, -, hD, -, -⟩ := classShape_spec hk
  intro it hit
  simp only [varItems, List.mem_filterMap] at hit
  obtain ⟨p, -, ht⟩ := hit
  split at ht
  · next T hl =>
    split at ht
    · next hT =>
      cases ht
      have hT := tyBeq_eq _ _ hT
      subst hT
      obtain ⟨v, hlv, hv, hvv⟩ := hvars p.1 hl
      have hev := hV p.1 _ hl v hlv
      obtain ⟨x, rfl⟩ := hq.shape v hv
      exact ⟨x, _, hv, hvv, hv, hvv, hev, eval_sel1 (dataOk_of_check hD) hc hev⟩
    · cases ht
  · cases ht

/-- The clause of two items holds. -/
theorem pair_holds {q : ClassSig} {k : ClassShape} (hk : classShape D S q = some k)
    (hq : ClassOk G O P D q) (hkf : k.hasF = true) {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M)
    (hPC : ∀ m, PCallsOk G O P D S m M)
    {a b : SmtTerm × SmtTerm} (ha : ItemOk G O P D q M a) (hb : ItemOk G O P D q M b) :
    __smtx_model_eval M (.eq (.eq a.1 b.1) (k.eqv D a.2 b.2)) = .Boolean true := by
  obtain ⟨fx, hc, -, -, -, -, -, hf, hfn, hfs, -, -, -⟩ := classShape_spec hk
  obtain ⟨xa, wa, hxa, hca, hwa, -, hea, hra⟩ := ha
  obtain ⟨xb, wb, hxb, hcb, hwb, -, heb, hrb⟩ := hb
  obtain ⟨n, β, hn, hβ⟩ := hq.eqv (classShape_hasF hk ▸ hkf) xa xb wa wb hxa hxb hca hcb
  have he := eval_eqv (hf hkf) (hfn hkf) (hfs hkf) hC hPC (hasV_field hc hxa) (hasV_field hc hxb)
    (hn.imp_right fun h => ⟨classShape_prop hk hkf h.1, h.2⟩) hra hrb
  have hiff : trV D wa = trV D wb ↔ β = true := hβ.symm
  simp only [__smtx_model_eval, hea, heb, he, eval_eq_trV']
  cases β <;> simp_all [__smtx_model_eval_eq, native_veq]

/-- The class of an item is itself. -/
theorem cls_holds {q : ClassSig} {k : ClassShape} (hk : classShape D S q = some k)
    {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M) {a : SmtTerm × SmtTerm}
    (ha : ItemOk G O P D q M a) :
    __smtx_model_eval M (.eq (k.cls D a.1) a.1) = .Boolean true ∧
      __smtx_model_eval M (.eq a.1 (k.cls D a.1)) = .Boolean true := by
  obtain ⟨fx, -, -, hg, hgn, hgp, hgs, -⟩ := classShape_spec hk
  obtain ⟨_, w, -, -, hw, hww, he, -⟩ := ha
  have h := eval_cls hg hgn hgp hgs hC hw hww he
  simp only [__smtx_model_eval, he, h, eval_eq_trV']
  simp

/-- The clauses of the quotients hold in a model where the calls and the variables agree with a
solution whose variables of the datatypes of the quotients are their own classes, where the graph
and the program say of the quotients what `ClassOk` says. -/
theorem quotClausesWith_hold (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {qs : List ClassSig} {ts : List SmtTerm} (hok : ∀ q ∈ qs, ClassOk G O P D q)
    (hvars : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v (.ADTType q.d []) ∧ ClassOf G O P D q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hPC : ∀ m, PCallsOk G O P D S m M) (hV : VarsOk D Γ env M) :
    ∀ c ∈ quotClausesWith D S Γ ts qs, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  simp only [quotClausesWith, List.mem_flatMap] at hc
  obtain ⟨q, hq, hc⟩ := hc
  unfold quotClausesOf at hc
  split at hc
  · cases hc
  · next k hk =>
    have hcs := classItems_ok hty hk (hok q hq) hw hC (ts := (distinctTerms (ts.flatMap quotSubterms)))
    have hvs := varItems_ok hk (hok q hq) (hvars q hq) hV
    have hall : ∀ it ∈ classItems D q k (distinctTerms (ts.flatMap quotSubterms)) ++ varItems D q k Γ,
        ItemOk G O P D q M it := fun it h => (List.mem_append.mp h).elim (hcs it) (hvs it)
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with (⟨a, ha, b, hb, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨a, ha, rfl⟩
    · obtain ⟨hkf, ha⟩ := ClassShape.mem_paired ha
      exact pair_holds hk (hok q hq) hkf hC hPC (hall a ha)
        (hall b (List.mem_append.mpr hb))
    · exact (cls_holds hk hC (hvs p hp)).2
    · exact (cls_holds hk hC (hcs a ha)).1

/-- The clauses `quotX r qs` hold in the intended models of a solution `env` of the query of `r`,
where the graph and the program say of each quotient of `qs` what `ClassOk` says, and the
variables of the query of the datatype of a quotient have values that are their own classes: the
hypothesis `hX` of `no_solutionQ_rules`. -/
theorem quotX_holds (hty : LogosTyping) {r : TermSteps} {qs : List ClassSig}
    {env : Env} (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q)
    (hvars : ∀ q ∈ qs, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
        some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧
        ClassOf G O P (dataOf r) q v v) :
    ∀ M, Inox.Rules.Intended G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ quotX r qs, __smtx_model_eval M c = SmtValue.Boolean true :=
  fun _ hM hsat => quotClausesWith_hold hty hok hvars hsat.1 hM.1.1 hM.1.2.2 hM.1.2.1

/-- The calls of `quotCallsOf` have values. -/
theorem inv_quotCallsOf (hty : LogosTyping) {r : TermSteps} {qs : List ClassSig}
    {env : Env} (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q)
    (hvars : ∀ q ∈ qs, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
        some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧
        ClassOf G O P (dataOf r) q v v) {M : SmtModel} (hw : model_wf M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (C : List SmtTerm) : Inv G O P (dataOf r) (sigsR r) M (quotCallsOf r qs C) := by
  rintro ⟨g, c⟩ hq -
  obtain ⟨c', hc, he⟩ := List.mem_map.mp hq
  cases he
  obtain ⟨-, hc⟩ := List.mem_filter.mp hc
  obtain ⟨⟨q, k⟩, hqk, hc⟩ := List.any_eq_true.mp hc
  obtain ⟨q', hq', hk⟩ := List.mem_filterMap.mp hqk
  obtain ⟨k', hk, he⟩ := Option.map_eq_some_iff.mp hk
  cases he
  obtain ⟨fx, hf, hd, hg, hgn, hgp, hgs, hsf, hfn, hfs, hD, hvd, hvT⟩ :=
    classShape_spec hk
  have hq := hok q hq'
  simp only at hc
  split at hc
  · next hfull =>
    have hvs := varItems_ok hk hq (hvars q hq') hV
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨a, ha, rfl⟩ | ⟨⟨hkf, hfp⟩, a, ha, b, hb, rfl⟩
    · obtain ⟨x, w, -, -, hv, ⟨n, w', hn, -⟩, hea, -⟩ := hvs a ha
      exact ⟨k.sg, hg, [a.1], [w], rfl, by simp [hea], by rw [hgs]; exact .cons hv .nil, n, w',
        .inl ⟨hgp, by rw [hgn]; exact hn⟩⟩
    · obtain ⟨x, v, hx, hv, -, -, -, hea⟩ := hvs a ha
      obtain ⟨y, w, hy, hw, -, -, -, heb⟩ := hvs b hb
      obtain ⟨n, β, hn, -⟩ := (hok q hq').eqv (classShape_hasF hk ▸ hkf) x y v w hx hy hv hw
      replace hn := hn.resolve_right fun h => by simp [classShape_prop hk hkf h.1] at hfp
      exact ⟨k.sf, hsf hkf, [a.2, b.2], [x, y], rfl, by simp [hea, heb],
        by rw [hfs hkf]; exact .cons (hasV_field hf hx) (.cons (hasV_field hf hy) .nil), n, _,
        .inl ⟨hfp, by rw [hfn hkf]; exact hn⟩⟩
  next hfull =>
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hfull
  split at hc
  · next a _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hc, ha⟩ := hc
    obtain ⟨v, hv, hea⟩ := val_of_typed hty hD hvd hw ha
    obtain ⟨-, ⟨n, w, hn, -⟩, -, -⟩ := hq.total hfull v hv
    exact ⟨k.sg, hg, [a], [v], hc, by simp [hea], by rw [hgs]; exact .cons hv .nil, n, w,
      .inl ⟨hgp, by rw [hgn]; exact hn⟩⟩
  · next a b _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hkf, hfp⟩, hc⟩, ha⟩, hb⟩ := hc
    obtain ⟨x, hx, hea⟩ := val_of_typed hty hD hvT hw ha
    obtain ⟨y, hy, heb⟩ := val_of_typed hty hD hvT hw hb
    have hcx : ∀ {x}, HasV (dataOf r) x k.T →
        HasV (dataOf r) (.ADTV q.c [] [x]) (.ADTType q.d []) :=
      fun h => hd ▸ hasV_adt hf (.cons h .nil)
    obtain ⟨v, hv, -, -⟩ := hq.total hfull _ (hcx hx)
    obtain ⟨w, hw, -, -⟩ := hq.total hfull _ (hcx hy)
    obtain ⟨n, β, hn, -⟩ := hq.eqv (classShape_hasF hk ▸ hkf) x y v w (hcx hx) (hcx hy) hv hw
    replace hn := hn.resolve_right fun h => by simp [classShape_prop hk hkf h.1] at hfp
    exact ⟨k.sf, hsf hkf, [a, b], [x, y], hc, by simp [hea, heb],
      by rw [hfs hkf]; exact .cons hx (.cons hy .nil), n, _, .inl ⟨hfp, by rw [hfn hkf]; exact hn⟩⟩
  · cases hc

/-- The calls of `quotCalls` have values. -/
theorem inv_quotCalls (hty : LogosTyping) {r : TermSteps} {qs : List ClassSig}
    {env : Env} (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q)
    (hvars : ∀ q ∈ qs, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
        some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧
        ClassOf G O P (dataOf r) q v v) {M : SmtModel} (hw : model_wf M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) :
    Inv G O P (dataOf r) (sigsR r) M (quotCalls r qs) :=
  inv_quotCallsOf hty hok hvars hw hV _

end Sound

end Inox.Certify
