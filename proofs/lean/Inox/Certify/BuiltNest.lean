/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltCalls
public import Inox.Certify.NestClauses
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
# Calls on constructions that a call of the class function gives a value

`builtX` states the equation of a call whose argument is the class of a construction for the representation
of this construction, where every construction has a class. That of a type with an invariant has one where
its representation satisfies it, which a call of the class function that gives a value shows
(`calledItems`): `nestBuiltX` states the equations for these.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

section Check
variable (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ns : List ClassSig)
  (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm)) (ts : List SmtTerm)

/-- The classes of `q` of the constructions among `ts` that the calls `J` give values, with the fields of
these. -/
def consItems (q : ClassSig) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  if ns.contains q then match classShape D S q with
    | none => []
    | some k => (calledItems D norm J q k ts).filter fun i => (appOf i.2.1).any fun p =>
        (k.field? p.2).any fun x => decide (i.2.2 = x)
  else []

/-- The classes that the body of the function of `b` reads: at least one of `consItems`, and those of `itemsOf`
for the other reads. -/
def nestReads (b : BuiltSig) : List (List (List SmtTerm × SmtTerm × SmtTerm)) :=
  let new := b.reads.flatMap fun rd => consItems D S ns norm J ts rd.2
  if new.isEmpty then [] else
    (choices (b.reads.map fun rd => (itemsOf D S Γ ts rd.2).eraseDups.map ([], ·) ++
      consItems D S ns norm J ts rd.2)).filter fun l => l.any new.contains

/-- The equations of the calls of `J` of the functions `Bs`, for the classes that their bodies read
(`nestReads`). -/
def nestBuiltWith (Bs : List BuiltSig) : List SmtTerm :=
  Bs.flatMap fun b => match S.find? (·.name == b.f) with
    | none => []
    | some s =>
      let its := nestReads D S Γ ns norm J ts b
      if !its.isEmpty && builtShape D S b s then
        (J.filter fun q => decide (smtHead q.2 = ClassShape.head D s)).flatMap fun (g, c) =>
          its.filterMap fun l => (builtClause D S b s g c (l.map Prod.snd)).map (impsOf (l.flatMap Prod.fst))
      else []

/-- The calls in the bodies of the functions `Bs` at the calls of `J`, for the classes that these bodies read
(`nestReads`), where `U` shows what their equations ask. -/
def nestBodyCalls (Bs : List BuiltSig) (U : List SmtTerm) : List SmtTerm :=
  Bs.flatMap fun b => match S.find? (·.name == b.f) with
    | none => []
    | some s =>
      let its := (nestReads D S Γ ns norm J ts b).filter fun l => (l.flatMap Prod.fst).all (heldBy U)
      if !its.isEmpty && builtShape D S b s then
        (J.filter fun q => decide (smtHead q.2 = ClassShape.head D s) && heldBy U q.1).flatMap fun q =>
          its.flatMap fun l => bodyCalls D S b s U q.2 (l.map Prod.snd)
      else []

end Check

/-- `t` with its conclusion in normal form. -/
def normConcl (norm : SmtTerm → SmtTerm) : SmtTerm → SmtTerm
  | .imp a b => .imp a (normConcl norm b)
  | t => norm t

/-- The definitions `ds` whose normal forms by `sel` select fields of constructions, which those by `norm`
don't, with these normal forms. -/
def selDefs (norm sel : SmtTerm → SmtTerm) (ds : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  ds.filterMap fun p => let n := sel p.2; if n = norm p.2 then none else some (.eq p.1 n)

/-- The equations of `nestBuiltWith` for the terms of the steps of `r`, also with their results in normal form,
and the definitions of the steps that select fields of constructions, in normal form. -/
def nestBuiltX (r : TermSteps) (ns : List ClassSig) (Bs : List BuiltSig) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  if ns.isEmpty || Bs.isEmpty then [] else
    let p := Inox.Rules.pathsI r
    let X := nestBuiltWith (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ns
      (normCall p) (leastGuards J) (stepSubterms r) Bs
    if X.isEmpty then [] else X ++ (X.map (normConcl p.normSel) ++ selDefs p.norm p.normSel (stepDefs r))

/-- The calls of the steps of `r` that are ones in the bodies of the functions `Bs` for the classes of
`nestReads`, up to normal forms, given the calls `J`. -/
def nestVals (r : TermSteps) (ns : List ClassSig) (Bs : List BuiltSig) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  if ns.isEmpty || Bs.isEmpty then [] else
    let X := nestBuiltX r ns Bs J
    if X.isEmpty then [] else
      stepCallsLike r (nestBodyCalls (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ns (normCall (Inox.Rules.pathsI r)) (leastGuards J)
        (stepSubterms r) Bs (unitsOf (builtX r Bs (leastGuards J) ++ X) 4)).eraseDups

/-- The equations that the clauses `X` give, with the classes of the quotients `ns` in the steps of `r` for those
with the same normal forms. -/
def nestDefUnits (r : TermSteps) (ns : List ClassSig) (X : List SmtTerm) : List SmtTerm :=
  let norm := (Inox.Rules.pathsI r).normSel
  let heads := ns.filterMap fun q => (classShape (dataOf r) (sigsR r) q).map fun k => ClassShape.head (dataOf r) k.sg
  let C := ((stepSubterms r).filter fun t => (appOf t).any fun p => heads.contains p.1).eraseDups
  defUnits norm (C.map fun t => (t, norm t)) (unitsOf X 4)

theorem eval_normConcl {M : SmtModel} {norm : SmtTerm → SmtTerm}
    (h : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t) (t : SmtTerm) :
    __smtx_model_eval M (normConcl norm t) = __smtx_model_eval M t := by
  fun_induction normConcl norm t with
  | case1 a b ih => simp only [__smtx_model_eval, ih]
  | case2 t _ => exact h t

/-- The clauses of `builtClause` are Booleans. -/
theorem builtClause_bool (hty : LogosTyping) {D : List Data} {S : List Sig} {b : BuiltSig} {s : Sig} {g c : SmtTerm}
    {its : List (SmtTerm × SmtTerm)} {t : SmtTerm} (h : builtClause D S b s g c its = some t) {M : SmtModel}
    (hw : model_wf M) : ∃ β, __smtx_model_eval M t = .Boolean β := by
  unfold builtClause at h
  dsimp only at h
  split at h
  swap
  · cases h
  next hchk =>
  cases h
  simp only [Bool.and_eq_true, List.all_cons, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨-, het, hgt, hht⟩ := hchk
  refine (impsOf_holds (eval_bool hty hw het) fun h hh => ?_).1
  rcases List.mem_cons.mp hh with rfl | hh
  · exact eval_bool hty hw hgt
  · exact eval_bool hty hw (hht h hh)

section Sound
variable [FunTyping] [FunCodes] {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
  {S : List Sig} (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
  {Γ : List (Id × Ty)} {env : Env} {ts : List SmtTerm} {Bs : List BuiltSig} {ns : List ClassSig}
  (hB : ∀ b ∈ Bs, BuiltOk G O P D S b) {qs : List ClassSig}
  (hBq : ∀ b ∈ Bs, ∀ rd ∈ b.reads, rd.2 ∈ qs) (hok : ∀ q ∈ qs, ClassOk G O P D q)
  (hPO : ∀ q ∈ ns, PartsOwn G O P D qs q)
  (hvars : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) →
    ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v (.ADTType q.d []) ∧ ClassOf G O P D q v v)
  {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
  {norm : SmtTerm → SmtTerm} (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c)
  {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
include hO hty hS hP hBq hok hPO hvars hw hC hV hnorm hJ

/-- What the calls that have values say of the classes of `nestReads`. -/
theorem nestReads_ok {b : BuiltSig} (hb : b ∈ Bs) : ∀ its ∈ nestReads D S Γ ns norm J ts b,
    List.Forall₂ (fun (rd : ReadPos × ClassSig) it => TestedOk G O P D rd.2 M it) b.reads its := by
  intro its hits
  unfold nestReads at hits
  dsimp only at hits
  split at hits
  · cases hits
  have hits := mem_choices (List.mem_filter.mp hits).1
  rw [List.forall₂_map_left_iff] at hits
  exact Inox.Bridge.forall₂_imp_mem hits fun rd hrd it h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ =>
        itemsOf_ok hty (hok _ (hBq b hb rd hrd)) (hvars _ (hBq b hb rd hrd)) hw hC hV i (List.mem_eraseDups.mp hi)⟩
    · unfold consItems at h
      split at h
      swap
      · cases h
      next hn =>
      split at h
      · cases h
      next k hk =>
      exact calledItems_ok hok hw hC hty hS (call_ty' hO hty hS hP) hnorm hJ (hBq b hb rd hrd)
        (hPO _ (List.contains_iff_mem.mp hn)) hk it (List.mem_filter.mp h).1

include hB

/-- **The equations of the calls on constructions that have classes hold** in a model of a solution of the
query, where the calls of `J` have values. -/
theorem nestBuiltWith_hold : ∀ c ∈ nestBuiltWith D S Γ ns norm J ts Bs, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  next s hs =>
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next hsh =>
  have hsh := (Bool.and_eq_true_iff.mp hsh).2
  obtain ⟨⟨g, c'⟩, hq, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hq, hh⟩ := List.mem_filter.mp hq
  obtain ⟨its, hits, hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hc
  have hits := nestReads_ok hO hty hS hP hBq hok hPO hvars hw hC hV hnorm hJ hb its hits
  refine (impsOf_holds (builtClause_bool hty ht hw) fun g hg => ?_).2 fun htest => ?_
  · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨rd, -, h⟩ := Inox.Bridge.forall₂_left_of_mem hits.flip i hi
    exact h.1 g hg
  · refine builtClause_holds hO hty hS hP hs hsh (hB b hb) hw hC (of_decide_eq_true hh) (hJ _ hq) ?_ ht
    rw [List.forall₂_map_right_iff]
    exact Inox.Bridge.forall₂_imp_mem2 hits fun rd _ it hi h =>
      h.2 fun g hg => htest g (List.mem_flatMap.mpr ⟨it, hi, hg⟩)

/-- **The calls in the bodies at such constructions have values**, where `U` holds. -/
theorem nestBodyCalls_called {U : List SmtTerm} (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true) :
    ∀ c ∈ nestBodyCalls D S Γ ns norm J ts Bs U, Called G O P D S M c := by
  intro c hc
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  next s hs =>
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next hsh =>
  have hsh := (Bool.and_eq_true_iff.mp hsh).2
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hq, hh⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨its, hits, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hits, htest⟩ := List.mem_filter.mp hits
  have hits := nestReads_ok hO hty hS hP hBq hok hPO hvars hw hC hV hnorm hJ hb its hits
  refine bodyCalls_called hO hty hS hP hs hsh (hB b hb) hw hC hU hh.1 (hJ _ hq (heldBy_true hU hh.2)) ?_ c hc
  rw [List.forall₂_map_right_iff]
  exact Inox.Bridge.forall₂_imp_mem2 hits fun rd _ it hi h =>
    h.2 fun g hg => heldBy_true hU (List.all_eq_true.mp htest g (List.mem_flatMap.mpr ⟨it, hi, hg⟩))

end Sound

end Inox.Certify
