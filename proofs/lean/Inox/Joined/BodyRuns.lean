/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Joined.BodyVal
public import Inox.Rules.StepCalls
public import Inox.SelFold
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
# The calls that the calls at constructions go through

Where a call has a value, so do those that the evaluation of the body of its function goes through
(`called_of_defReaches`). The script unfolds some of these; the calls at a construction of a datatype
value, such as a list given by its elements, are followed here to the end (`builtRuns`), as long as
their arguments get smaller (`shrinks`). Each comes with a guard, that of the call that it comes from with
the conditions of the path to it, and also with the fields of the construction in place of their
selections (`selAll`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.Rules (FnDef DefOk and_true)

/-- The call `c'` is one of the function `e`, whose body, at the arguments of `c'`, reaches the call `c`
under the literals `K`. -/
def defReaches (D : List Data) (S : List Sig) (e : FnDef) (K : List (SmtTerm × Bool))
    (c c' : SmtTerm) : Bool :=
  decide (smtHead c' = .UConst (nm e.sig.name) (e.sig.toDef D).ty) &&
    paramsB (ptys D e.sig.params) (smtArgs c') &&
    reachesW (substSmt (bindParams (ptys D e.sig.params) (smtArgs c'))) K c true
      (tr D S e.sig.params e.body)

/-- The applications of the term with the conditions, after `K`, of the paths to them: the operands of a
connective are evaluated one after the other, and those of other terms as they are. Nothing relies
on the paths being right (`defReaches`). -/
def pathApps (K : List SmtTerm) : SmtTerm → List (List SmtTerm × SmtTerm)
  | .and a b => pathApps K a ++ pathApps (K ++ [a]) b
  | .or a b => pathApps K a ++ pathApps (K ++ [.not a]) b
  | .imp a b => pathApps K a ++ pathApps (K ++ [a]) b
  | .ite c a b => pathApps K c ++ (pathApps (K ++ [c]) a ++ pathApps (K ++ [.not c]) b)
  | .not a => pathApps K a
  | t => (appTerms t).map (K, ·)

/-- The call `c` with the fields of the constructions of its arguments in place of their
selections. -/
def selArgs (c : SmtTerm) : SmtTerm := spine (smtHead c) ((smtArgs c).map selAll)

/-- The calls that `keep` accepts and that the call `q.2`, which has a value where its guard `q.1`
holds, goes through, where `ds` are the functions of the query with bodies. -/
def runsOf (D : List Data) (S : List Sig) (ds : List FnDef) (keep : SmtTerm → Bool)
    (q : SmtTerm × SmtTerm) : List (SmtTerm × SmtTerm) :=
  ds.flatMap fun e =>
    if smtHead q.2 = .UConst (nm e.sig.name) (e.sig.toDef D).ty then
      let w := substSmt (bindParams (ptys D e.sig.params) (smtArgs q.2))
      (pathApps [] (tr D S e.sig.params e.body)).flatMap fun (K, c0) =>
        let c := w c0
        let g := K.foldl (fun g a => .and g (w a)) q.1
        if keep c && defReaches D S e (lits g true) c q.2 then [(g, c), (g, selArgs c)] else []
    else []

/-- `t` is a construction of a datatype value. -/
def isBuilt (t : SmtTerm) : Bool :=
  match smtHead t with | .DtCons _ _ _ => true | _ => false

/-- `a` is one of the arguments of the applications that `t` consists of, such as a field of a
construction, or one of a field of it. -/
def isPartOf (a : SmtTerm) : SmtTerm → Bool
  | .Apply f x => decide (a = x) || isPartOf a x || isPartOf a f
  | _ => false

/-- The call `c'`, which the call `c` goes through, has a construction that is a part of an argument
of `c`, or an argument of `c` where it calls another function. Other calls, such as those of a
function that calls itself at a construction around its argument, could be followed forever. -/
def shrinks (c c' : SmtTerm) : Bool :=
  let as := (smtArgs c).map selAll
  let other := !decide (smtHead c = smtHead c')
  (smtArgs c').any fun a => isBuilt a && as.any fun b => isPartOf a b || (other && decide (a = b))

/-- The calls that those of `J` at constructions of datatype values go through, and those that these
go through in turn while the constructions get smaller (`shrinks`), at most `n` deep. -/
def builtRuns (D : List Data) (S : List Sig) (ds : List FnDef) (keep : SmtTerm → Bool) :
    Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, _ => []
  | n + 1, J =>
    let N := (J.filter fun q => (smtArgs q.2).any isBuilt).map fun q => (q.2, runsOf D S ds keep q)
    let next := (N.flatMap fun (c, ps) => ps.filter fun p => shrinks c p.2).uniqP
    (N.flatMap (·.2)).uniqP ++ if next.isEmpty then [] else builtRuns D S ds keep n next

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A call that the body of a call that gives a value reaches gives a value. -/
theorem called_of_defReaches [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {e : FnDef} (he : DefOk G O P D S e)
    {M : SmtModel} (hw : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {c c' : SmtTerm}
    (hpar : Called G O P D S M c') (h : defReaches D S e K c c' = true) : Called G O P D S M c := by
  obtain ⟨hs, hbody, hbty, -⟩ := he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [defReaches, Bool.and_eq_true, decide_eq_true_eq, smtHead_spine, smtArgs_spine, smtHead,
    smtArgs, List.nil_append] at h
  obtain ⟨⟨hhead, hparams⟩, hr⟩ := h
  obtain rfl := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead)).symm
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams (ptys D e.sig.params) us)) =
      setConsts M (bindValues (ptys D e.sig.params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hus]
  have hT : Through D S e.sig.params (substSmt (bindParams (ptys D e.sig.params) us)) M
      (setConsts M (bindValues (ptys D e.sig.params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0, hcall0⟩ :=
    called_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
  refine ⟨s2, hs2, us0.map (substSmt (bindParams (ptys D e.sig.params) us)), vs0, ?_, ?_, hvs0,
    hcall0⟩
  · rw [substSmt_spine]
    congr 1
    simp only [substSmt, substConst]
    rw [List.find?_eq_none.mpr]
    intro b hb hbe
    simp only [Bool.and_eq_true, beq_iff_eq] at hbe
    have hm := mem_bindParams hb
    simp only [ptys, List.mem_map] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    have h1 : nm q.1 = b.1 := congrArg Prod.fst hqe
    exact hS.fresh e.sig hs q hq s2 hs2 (nm_inj (h1.trans hbe.1))
  · rw [List.map_map]
    exact hus0

/-- A call has a value with the fields of its arguments in place of their selections too. -/
theorem called_selArgs (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {c : SmtTerm}
    (h : Called G O P D S M c) : Called G O P D S M (selArgs c) := by
  obtain ⟨s, hs, us, vs, rfl, hus, h⟩ := h
  refine ⟨s, hs, us.map selAll, vs, ?_, ?_, h⟩
  · simp only [selArgs, smtHead_uconst_spine, smtArgs_uconst_spine]
  · rw [← hus, List.map_map]
    exact List.map_congr_left fun u _ => eval_selAll hty hw u

/-- The calls of `runsOf` have values where their guards hold. -/
theorem inv_runsOf [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {ds : List FnDef} (hE : ∀ e ∈ ds, DefOk G O P D S e) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P D S n M) (keep : SmtTerm → Bool) {q : SmtTerm × SmtTerm}
    (hq : __smtx_model_eval M q.1 = .Boolean true → Called G O P D S M q.2) :
    Inv G O P D S M (runsOf D S ds keep q) := by
  intro p hp hg
  obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
  split at hp
  swap
  · cases hp
  obtain ⟨⟨K, c0⟩, -, hp⟩ := List.mem_flatMap.mp hp
  simp only at hp
  split at hp
  swap
  · cases hp
  next h =>
  simp only [Bool.and_eq_true] at h
  have hpg : p.1 = K.foldl (fun g a => .and g (substSmt (bindParams (ptys D e.sig.params)
      (smtArgs q.2)) a)) q.1 := by
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · rw [List.mem_singleton.mp hp]
  have hbase : ∀ (K : List SmtTerm) (g : SmtTerm), __smtx_model_eval M (K.foldl (fun g a =>
      .and g (substSmt (bindParams (ptys D e.sig.params) (smtArgs q.2)) a)) g) = .Boolean true →
        __smtx_model_eval M g = .Boolean true := by
    intro K
    induction K with
    | nil => exact fun _ h => h
    | cons a K ih => exact fun g h => (and_true (ih _ h)).1
  rw [hpg] at hg
  have hc := called_of_defReaches hO hty hS hP (hE e he) hw hC (lits_sound _ true hg)
    (hq (hbase _ _ hg)) h.2
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hc
  · rw [List.mem_singleton.mp hp]
    exact called_selArgs hty hw hc

/-- The calls of `builtRuns` have values where their guards hold. -/
theorem inv_builtRuns [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {ds : List FnDef} (hE : ∀ e ∈ ds, DefOk G O P D S e) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P D S n M) (keep : SmtTerm → Bool) : ∀ (n : Nat)
      {J : List (SmtTerm × SmtTerm)}, Inv G O P D S M J →
        Inv G O P D S M (builtRuns D S ds keep n J)
  | 0, _, _ => fun _ h => absurd h List.not_mem_nil
  | n + 1, J, hJ => by
    have hr : ∀ x ∈ (J.filter fun q => (smtArgs q.2).any isBuilt).map
        (fun q => (q.2, runsOf D S ds keep q)), Inv G O P D S M x.2 := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact inv_runsOf hO hty hS hP hE hw hC keep (hJ q (List.mem_filter.mp hq).1)
    simp only [builtRuns]
    refine inv_append (fun p hp => ?_) ?_
    · obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
      exact hr x hx p hp
    · split
      · exact fun _ h => absurd h List.not_mem_nil
      · refine inv_builtRuns hO hty hS hP hE hw hC keep n fun p hp => ?_
        obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hp)
        exact hr x hx p (List.mem_filter.mp hp).1

end Sound

end Inox.Joined
