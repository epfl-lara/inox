/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamNest
public import Inox.Certify.CodeFails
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
# The lambdas that the rules know of a query

`lamTab` collects the lambdas of the query and those of the bodies of functions, and the codes of these
have the meaning that the rules about lambdas need (`lamTab_means`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The lambdas that the rules know of the query. -/
def lamTab (R : InputRead) (r : TermSteps) (L : Link) : LamTab :=
  ⟨lamCodesOf R r L ++ liftCodesOf R r L, lamFailsOf true R r L,
    fun q1 q2 => lamPairB L q1 q2 || liftPairB q1 q2⟩

/-- `lamTab`, which reads the link with the refinements of results, and what the certificate declares,
once for all lambdas. -/
def lamTabOnce (R : InputRead) (r : TermSteps) (L : Link) : LamTab :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let L1 := { L with ur := [] }
  let L2 := L.withRefs R r
  let cs := (lamEqs r).flatMap fun e =>
    (lamGuardsW R r L L1 L2 D S Γ e).filterMap fun u => lamCode? D Γ u e
  let ls := (liftLams r S L).flatMap (liftPick (liftOk2W R L1 L2 D S Γ) (fun l t =>
    !(liftCond R L1 D S { l with place := [t] }
      (((L.sig R).lams l.sig.name).elim [] (·.1))).isEmpty) D)
  ⟨cs ++ ls.map (·.code D Γ), cs.filter fun q =>
      lamFailOkB true R r L1 q.guard q.eq && lamFailOkB true R r L2 q.guard q.eq,
    fun q1 q2 => lamPairB L q1 q2 || liftPairB q1 q2⟩

omit [ByResults] in
@[csimp] theorem lamTab_eq_once : @lamTab = @lamTabOnce := rfl

unseal Inox.Joined.Link.rtypSym in
theorem lamTab_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamTab { R with interps := is } r L = lamTab R r L := by
  have h2 : ∀ L', lamFailOkB true { R with interps := is } r L' = lamFailOkB true R r L' := fun L' => by
    funext u e
    simp only [lamFailOkB, lamCond_interps, sig_interps, simpBodiesRev_interps, reflB_interps]
    rfl
  simp only [lamTab, lamCodesOf_interps, liftCodesOf, liftsOf_interps, lamFailsOf, h2, withRefs_interps]

/-- The equalities of the lambdas that the query names, applied or not, that the equalities of the terms
of what they capture imply (`namePairs`), each once. -/
def lamEqX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  (lamEqClauses (lamNames R r L) (namePairs R r L)).eraseDups

/-- The bodies of the lambda `s` that `srcPairs` compares with those of others. -/
def LamSrc.compared (R : InputRead) (L : Link) (s : LamSrc) : List Expr :=
  match L.appTy R s.h with
  | some (.FunctionType Ts U) => if resOkB R U then s.bodies R L Ts else [s.b]
  | _ => []

/-- A lambda of the query, with what the comparisons with others read of it, each computed once: whether the link
accepts it, the bodies that they compare (`LamSrc.compared`), and the lambdas that capture the values of terms of these
(`LamSrc.lifts`, `LamSrc.nestLifts`). -/
structure ReadSrc where
  src : LamSrc
  ok : Bool
  bodies : Thunk (List Expr)
  lifts : Thunk (List (List HoleKind × LamSrc))
  nests : Thunk (List (List HoleKind × LamSrc))

/-- What the comparisons of the lambda `s` with others read of it. -/
def LamSrc.read (R : InputRead) (L : Link) (s : LamSrc) : ReadSrc :=
  ⟨s, s.okB && !L.jfTy (erase (L.dTy R s.h)), .mk fun _ => s.compared R L, .mk fun _ => s.lifts R L,
    .mk fun _ => s.nestLifts R L⟩

/-- `srcPairs` of the lambdas `s1` and `s2`, where `b1` and `b2` are the bodies to compare. -/
def srcPairsB (R : InputRead) (L : Link) (D : List Data) (s1 s2 : LamSrc) (b1 b2 : Thunk (List Expr)) :
    List (List (SmtTerm × SmtTerm)) :=
  match L.appTy R s1.h with
  | some (.FunctionType _ _) =>
    if s1.clo == s2.clo && s1.h == s2.h && decide (s1.ps.length = s2.ps.length) &&
        !L.jfTy (erase (L.dTy R s1.h)) && s1.okB && s2.okB then
      let c2s := b2.get
      b1.get.flatMap fun c1 => c2s.filterMap fun c2 =>
        match lamPairsOf (.Lambda s1.ps c1) (.Lambda s2.ps c2) with
        | some xs => if pairsFn xs && xs.all fun p => (capPair D s1 s2 p).isSome then
            some (xs.filterMap (capPair D s1 s2)) else none
        | none => none
    else []
  | _ => []

theorem srcPairsB_eq (R : InputRead) (L : Link) (D : List Data) (s1 s2 : LamSrc) :
    srcPairsB R L D s1 s2 (s1.read R L).bodies (s2.read R L).bodies = srcPairs R L D (LamSrc.bodies R L) s1 s2 := by
  unfold srcPairsB srcPairs
  cases h : L.appTy R s1.h with
  | none => rfl
  | some T =>
    cases T <;> try rfl
    dsimp only
    split
    · next hc =>
      have hh : s2.h = s1.h := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.1.1.1.2.symm
      simp only [LamSrc.read, Thunk.get, LamSrc.compared, hh, h]
      rfl
    · rfl

/-- `innerPairs` of the lambdas `s1` and `s2`, where `b1` and `b2` are the bodies to compare. -/
def innerPairsB (R : InputRead) (L : Link) (D : List Data) (Ns : List NamedSrc) (s1 s2 : LamSrc)
    (b1 b2 : Thunk (List Expr)) : List (List (SmtTerm × SmtTerm)) :=
  match L.appTy R s1.h with
  | some (.FunctionType Ts U) =>
    if s1.clo == s2.clo && s1.h == s2.h && decide (s1.ps.length = s2.ps.length) &&
        !L.jfTy (erase (L.dTy R s1.h)) &&
        resOkB R U &&
        s1.okB && s2.okB && !(topLams 1000 s1.b).isEmpty && !(topLams 1000 s2.b).isEmpty then
      let c2s := b2.get
      b1.get.flatMap fun c1 => c2s.filterMap fun c2 =>
        let ls := ((topLams 1000 c1).zip (topLams 1000 c2)).foldl (fun acc (l1, l2) =>
          if acc.any fun q => exprEq 1000 q.1 l1 && exprEq 1000 q.2 l2 then acc else acc ++ [(l1, l2)]) []
        let ls := ls.filter fun (l1, l2) => match lamPairsOf l1 l2 with
          | some xs => !xs.all fun p => (capPair D s1 s2 p).isSome
          | none => true
        if ls.isEmpty then none else
          (findInner R L D Ns s1 s2 ls).bind (innerTerms R L D s1 s2 Ts U c1 c2)
    else []
  | _ => []

theorem innerPairsB_eq (R : InputRead) (L : Link) (D : List Data) (Ns : List NamedSrc) (s1 s2 : LamSrc) :
    innerPairsB R L D Ns s1 s2 (s1.read R L).bodies (s2.read R L).bodies = innerPairs R L D Ns s1 s2 := by
  unfold innerPairsB innerPairs
  cases h : L.appTy R s1.h with
  | none => rfl
  | some T =>
    cases T <;> try rfl
    next Ts U =>
    dsimp only
    split
    · next hc =>
      have hh : s2.h = s1.h ∧ resOkB R U = true := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨hc.1.1.1.1.1.1.1.2.symm, hc.1.1.1.1.2⟩
      simp only [LamSrc.read, Thunk.get, LamSrc.compared, hh.1, h, hh.2, ite_true]
      rfl
    · rfl

/-- The pairs of terms of the lambdas `l1` and `l2` that capture the values of terms of two others, without those of one
term, where `p` holds of what these are. -/
def liftedPairs (R : InputRead) (L : Link) (D : List Data) (p : List HoleKind → List HoleKind → Bool)
    (l1 l2 : List (List HoleKind × LamSrc)) : List (List (SmtTerm × SmtTerm)) :=
  l1.flatMap fun (k1, t1) => l2.flatMap fun (k2, t2) =>
    if p k1 k2 then
      (srcPairs R L D (fun s _ => [s.b]) t1 t2).map fun ts => (ts.filter fun t => t.1 != t.2).eraseDups
    else []

/-- `lamPairs` of the lambdas `o1` and `o2`. -/
def lamPairsS (R : InputRead) (L : Link) (D : List Data) (o1 o2 : Option ReadSrc) :
    List (List (SmtTerm × SmtTerm)) :=
  match o1, o2 with
  | some s1, some s2 =>
    if s1.ok && s2.ok then
      srcPairsB R L D s1.src s2.src s1.bodies s2.bodies ++
        liftedPairs R L D (fun k1 k2 => k1 != k2 || k1.contains .term) s1.lifts.get s2.lifts.get
    else []
  | _, _ => []

/-- `nestRefs` of the lambdas `o1` and `o2`. -/
def nestRefsS (R : InputRead) (L : Link) (D : List Data) (o1 o2 : Option ReadSrc) :
    List (List (SmtTerm × SmtTerm)) :=
  match o1, o2 with
  | some s1, some s2 =>
    if s1.ok && s2.ok then liftedPairs R L D (fun _ _ => true) s1.nests.get s2.nests.get else []
  | _, _ => []

/-- What the rules read of a lambda that the query names: whether the link accepts it (`srcOk2`), whether it
has no lets around it (`lamSrc?`), and the lambda with these (`letSrc?`). -/
structure ReadName where
  ok : Bool
  plain : Bool
  lets : Option ReadSrc

/-- What the rules read of the lambda `n`. -/
def readName (R : InputRead) (r : TermSteps) (L : Link) (n : LamRef) : ReadName :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  ⟨srcOk2 R r L n, (lamSrc? R L (dataOf r) Γ n).isSome, (letSrc? R L (dataOf r) Γ n).map (·.read R L)⟩

/-- `innerPairs` of the lambdas `a1` and `a2` without lets around them. -/
def innerPairsS (R : InputRead) (L : Link) (D : List Data) (Ns : List NamedSrc) (a1 a2 : ReadName) :
    List (List (SmtTerm × SmtTerm)) :=
  if a1.plain && a2.plain then match a1.lets, a2.lets with
    | some s1, some s2 => innerPairsB R L D Ns s1.src s2.src s1.bodies s2.bodies
    | _, _ => []
  else []

/-- `namePairsWith` of lambdas that are read once. -/
def namePairsS (R : InputRead) (L : Link) (D : List Data) (Ns : List NamedSrc)
    (a1 a2 : ReadName) : List (List (SmtTerm × SmtTerm)) :=
  let ps := if a1.ok && a2.ok then lamPairsS R L D a1.lets a2.lets else []
  if !ps.any (·.all fun t => t.1 == t.2) && a1.ok && a2.ok then
    ps ++ (innerPairsS R L D Ns a1 a2 ++ nestRefsS R L D a1.lets a2.lets)
  else ps

theorem innerPairsS_eq (R : InputRead) (L : Link) (D : List Data) (Ns : List NamedSrc) {o1 o2 l1 l2 : Option LamSrc}
    (b1 b2 : Bool) (h1 : ∀ s, o1 = some s → l1 = some s) (h2 : ∀ s, o2 = some s → l2 = some s) :
    innerPairsS R L D Ns ⟨b1, o1.isSome, l1.map (·.read R L)⟩ ⟨b2, o2.isSome, l2.map (·.read R L)⟩ =
      match (generalizing := false) o1, o2 with
      | some s1, some s2 => innerPairs R L D Ns s1 s2
      | _, _ => [] := by
  cases o1 with
  | none => rfl
  | some s1 =>
    cases o2 with
    | none => rfl
    | some s2 =>
      rw [h1 s1 rfl, h2 s2 rfl]
      exact innerPairsB_eq R L D Ns s1 s2

omit [ByResults] in
theorem letSrc_of_lamSrc {R : InputRead} {L : Link} {D : List Data} {Γ : List (Id × Ty)} {n : LamRef} {s : LamSrc}
    (h : lamSrc? R L D Γ n = some s) : letSrc? R L D Γ n = some s := by
  unfold letSrc?
  rw [h]

theorem namePairsS_eq (R : InputRead) (r : TermSteps) (L : Link) (Ns : List NamedSrc) (n1 n2 : LamRef) :
    namePairsS R L (dataOf r) Ns (readName R r L n1) (readName R r L n2) = namePairsWith R r L Ns n1 n2 := by
  have h1 : lamPairsS R L (dataOf r) (readName R r L n1).lets (readName R r L n2).lets =
      lamPairs R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n1 n2 := by
    unfold lamPairs lamPairsS readName
    dsimp only
    cases letSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n1 <;>
      cases letSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n2 <;> try rfl
    next s1 s2 =>
    exact congrArg (fun l => if s1.okB && !L.jfTy (erase (L.dTy R s1.h)) && (s2.okB && !L.jfTy (erase (L.dTy R s2.h))) then
      l ++ liftPairs R L (dataOf r) s1 s2 else []) (srcPairsB_eq R L (dataOf r) s1 s2)
  have h2 : nestRefsS R L (dataOf r) (readName R r L n1).lets (readName R r L n2).lets =
      nestRefs R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n1 n2 := by
    unfold nestRefs nestRefsS readName
    dsimp only
    cases letSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n1 <;>
      cases letSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n2 <;> rfl
  have h3 : innerPairsS R L (dataOf r) Ns (readName R r L n1) (readName R r L n2) = _ :=
    innerPairsS_eq R L (dataOf r) Ns (srcOk2 R r L n1) (srcOk2 R r L n2) (fun _ => letSrc_of_lamSrc) fun _ => letSrc_of_lamSrc
  unfold namePairsS namePairsWith refPairs
  rw [h1, h2, h3]
  rfl

/-- The lambdas `ns` that the query names and the link accepts, of those read once. -/
def readSrcs (ns : List (LamName LamRef × ReadName)) : List NamedSrc :=
  ns.filterMap fun n => if n.2.ok && n.2.plain then
    (((n.2.lets.map (·.src)).filter (·.okB)).map (⟨n.1, ·⟩)) else none

theorem readSrcs_eq (R : InputRead) (r : TermSteps) (L : Link) :
    readSrcs ((lamNames R r L).map fun n => (n, readName R r L n.ref)) = namedSrcs R r L := by
  unfold readSrcs namedSrcs
  rw [List.filterMap_map]
  refine congrArg (List.filterMap · _) (funext fun n => ?_)
  have h : ∀ (b : Bool) {o l : Option LamSrc}, (∀ s, o = some s → l = some s) →
      (if b && o.isSome then (((l.map (·.read R L)).map (·.src)).filter (·.okB)).map (fun s => NamedSrc.mk n s) else none) =
        if b then (o.filter (·.okB)).map (fun s => NamedSrc.mk n s) else none := fun b o l h => by
    cases b with
    | false => rfl
    | true =>
      cases o with
      | none => rfl
      | some s => rw [h s rfl]; rfl
  exact h (srcOk2 R r L n.ref) fun _ => letSrc_of_lamSrc

/-- `lamEqX`, which reads each lambda that the query names once. -/
def lamEqXOnce (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let ns := lamNames R r L
  if ns.isEmpty then [] else
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let L1 := { L with ur := [] }
  let L2 := L.withRefs R r
  let ns : List (LamName LamRef × ReadName) := ns.map fun n =>
    (n, ⟨n.ref.calls.isEmpty && (srcOkB R L1 D S Γ n.ref && srcOkB R L2 D S Γ n.ref), (lamSrc? R L D Γ n.ref).isSome,
      (letSrc? R L D Γ n.ref).map (·.read R L)⟩)
  let Ns := readSrcs ns
  (ns.flatMap fun n1 => ns.flatMap fun n2 => if n1.1.code = n2.1.code then [] else
    ((namePairsS R L D Ns n1.2 n2.2).map (Inox.Rules.lamEqClause n1.1 n2.1)).filter
      fun c => decide (__smtx_typeof c = .Bool)).eraseDups

omit [ByResults] in
@[csimp] theorem lamEqX_eq_once : @lamEqX = @lamEqXOnce := by
  funext _ R r L
  have h : lamEqXOnce R r L = if (lamNames R r L).isEmpty then [] else
      let ns := (lamNames R r L).map fun n => (n, readName R r L n.ref)
      (ns.flatMap fun n1 => ns.flatMap fun n2 => if n1.1.code = n2.1.code then [] else
        ((namePairsS R L (dataOf r) (readSrcs ns) n1.2 n2.2).map (Inox.Rules.lamEqClause n1.1 n2.1)).filter
          fun c => decide (__smtx_typeof c = .Bool)).eraseDups := rfl
  rw [h]
  unfold lamEqX Inox.Rules.lamEqClauses
  dsimp only
  split
  · next h => rw [List.isEmpty_iff.mp h]; rfl
  · simp only [List.flatMap_map, readSrcs_eq, namePairsS_eq]
    rfl

/-- The equalities of the lambdas that calls in the clauses `C` lift with those that the query names, as
`lamEqX` has them. -/
def lamEqOf (R : InputRead) (r : TermSteps) (L : Link) (C : List SmtTerm) : List SmtTerm :=
  let ns := lamNames R r L
  let Ns := namedSrcs R r L
  (lamNamesIn R r L C).flatMap fun n1 => ns.flatMap fun n2 =>
    lamEqClauses [n1, n2] (namePairsWith R r L Ns)

theorem lamEqOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamEqOf { R with interps := is } r L = lamEqOf R r L := by
  have h := namePairs_interps R is r L
  unfold namePairs at h
  funext C
  simp only [lamEqOf, h, lamNames_interps, lamNamesIn_interps]

theorem lamEqX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamEqX { R with interps := is } r L = lamEqX R r L := by
  simp only [lamEqX, namePairs_interps R is r L, lamNames_interps]

/-- **The codes of the lambdas of the query have their meaning** in the models that agree with the
graph of the link. -/
theorem lamTab_means [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hR : O.Respects)
    {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value}
    (hG : G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs) {Hs : List Ty → Ty → Id → Prop} (hinst : inst = mkTyping Hs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hF : Defines G (linkProgram R r L0) (qryFun R r L0))
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] :
    (lamTab R r L0).Means G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  unfold lamTab
  have hD : Decides O R.program := decides hO hR hTW _
  have hF0 : Defines G (linkProgram R r L0) (qryFun R r L) := by
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · rw [qryFun_inBs, qryFun_ur]; exact hF
    · rw [qryFun_inBs, qryFun_withRefs]; exact hF
  -- the lambdas of the table are ones of the link of the graph
  have hok : ∀ q ∈ lamCodesOf R r L0, ∃ u e, lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = true ∧
      lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = some q :=
    fun q hq => lamCodesOf_ok hL hq
  have hpair : lamPairB L0 = lamPairB L := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> rfl
  have hlift : ∀ q ∈ liftCodesOf R r L0, ∃ l, liftOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) l = true ∧
      l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = q := by
    intro q hq
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    exact ⟨l, liftsOf_ok hL hl, rfl⟩
  -- no variable of the query is the code of a lambda of the body of a function
  have hinfo : ∀ q ∈ liftCodesOf R r L0, lamInfo L (LamCode.codeVar q) = none := by
    intro q hq
    obtain ⟨l, hl, rfl⟩ := hlift q hq
    unfold liftOkB at hl
    split at hl
    · simp only [Bool.and_eq_true] at hl
      exact Option.isNone_iff_eq_none.mp hl.2
    · cases hl
  refine ⟨fun q hq => ?_, fun q hq => ?_, ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨u, e, he, hqe⟩ := hok q hq
      exact lamCode_runs hO hR hD hTW hG hL hinst hty hS hP hbs hEnv hw hcalls hV he hqe
    · obtain ⟨l, hl, rfl⟩ := hlift q hq
      exact liftLam_runs (hinst ▸ mkTyping_params Hs) hO hR hD hTW hG hL hty hS hP hbs hEnv hw hcalls hV hl
  · exact (lamFailsOf_ok hO hR hTW hL hinst hty hS hP hF0 hbs hEnv hw hcalls hV q hq).mono
      fun _ _ => .inl rfl
  · intro q1 hq1 q2 hq2 hE hg1 hg2 xs hT hC
    rcases Bool.or_eq_true_iff.mp hE with hE | hE
    · rw [hpair] at hE
      have hq : ∀ q, q ∈ lamCodesOf R r L0 ++ liftCodesOf R r L0 →
          lamInfo L (LamCode.codeVar q) ≠ none → q ∈ lamCodesOf R r L0 := fun q hq hne =>
        (List.mem_append.mp hq).resolve_right fun h => hne (hinfo q h)
      have hne : lamInfo L (LamCode.codeVar q1) ≠ none ∧ lamInfo L (LamCode.codeVar q2) ≠ none := by
        simp only [lamPairB, Bool.and_eq_true] at hE
        revert hE
        cases lamInfo L (LamCode.codeVar q1) <;> cases lamInfo L (LamCode.codeVar q2) <;> simp
      exact lamCodes_same hL hbs hV hok q1 (hq q1 hq1 hne.1) q2 (hq q2 hq2 hne.2) hE hg1 hg2 xs hT hC
    · exact liftPair_same hE hT hC

/-- The codes of the lambdas that the query names are those of their closures (`LamSrc.At`). -/
theorem lamNames_at [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] (C : List SmtTerm) :
    ∀ n ∈ lamNamesOf R r L0 C, __smtx_model_eval M n.guard = .Boolean true →
      srcOkC R r L0 n.ref = true → (∀ c ∈ n.ref.calls, CallsBack O R L G (linkProgram R r L0) ∧
        Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M c) →
      ∀ s, lamSrc? R L (dataOf r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n.ref = some s → s.okB = true →
      s.At R L O (dataOf r) bs M n.code := by
  have hok2 : ∀ n, srcOkC R r L0 n = true → srcOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n = true := by
    intro n h
    simp only [srcOkC, Bool.and_eq_true] at h
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · rw [← h.1]
      exact congrFun (congrFun (congrFun (congrFun (srcOkB_inBs R _ _) _) _) _) n
    · rw [← h.2]
      exact congrFun (congrFun (congrFun (congrFun (srcOkB_inBs R _ _) _) _) _) n
  intro n hn hg h hW s hs hok'
  rcases lamNames_mem hn with ⟨c, C, hc, rfl⟩ | ⟨sg, caps, defs, W, rfl⟩
  · exact queryLam_at hL hS.data hbs hEnv hV hc (hok2 _ h) hs hok'
  · exact liftedLam_at hO hL hty hS hP hbs hEnv hw hcalls hV (hok2 _ h) hs (defGuards hg) hW

/-- `CloOk` of the link whose values the graph has. -/
theorem cloOk_linked {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph} [G.Reads] {vs : List Value}
    (hL : LamsLinked O R r L0 L G vs) (h : CloOk R L0) : CloOk R L := by
  obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact ⟨h.clo⟩

/-- `lamNames_at`, of the classes of the closures, for the lambdas with the lets around them too (`letSrc?`). -/
theorem lamNames_coded [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L0 L : Link} [CloOk R L]
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] (C : List SmtTerm) :
    ∀ n ∈ lamNamesOf R r L0 C, __smtx_model_eval M n.guard = .Boolean true →
      srcOkC R r L0 n.ref = true → (∀ c ∈ n.ref.calls, CallsBack O R L G (linkProgram R r L0) ∧
        Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M c) → ∀ s, letSrc? R L (dataOf r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n.ref = some s → s.okB = true →
      L.jfTy (erase (L.dTy R s.h)) = false → s.Coded R L O (dataOf r) bs M n.code := by
  have hok2 : ∀ n, srcOkC R r L0 n = true → srcOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n = true := by
    intro n h
    simp only [srcOkC, Bool.and_eq_true] at h
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · rw [← h.1]
      exact congrFun (congrFun (congrFun (congrFun (srcOkB_inBs R _ _) _) _) _) n
    · rw [← h.2]
      exact congrFun (congrFun (congrFun (congrFun (srcOkB_inBs R _ _) _) _) _) n
  have hcall : ∀ n ∈ lamNamesOf R r L0 C, __smtx_model_eval M n.guard = .Boolean true →
      ∀ sg caps defs W, n.ref = .call sg caps defs W →
      n.code = spine (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) (caps.map LiftCap.tm) ∧
      ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true := by
    intro n hn hg sg caps defs W he
    rcases lamNames_mem hn with ⟨c, C, hc, rfl⟩ | ⟨sg, caps, defs, W, rfl⟩
    · cases he
    · cases he
      exact ⟨rfl, defGuards hg⟩
  intro n hn hg h hW s hs ok q
  exact letSrc_coded hO hRsp hTW hL hty hS hP hbs hEnv hw hcalls hV
      (hok2 _ h) hs q (fun hs => lamNames_at hO hL hty hS hP hbs hEnv hw hcalls hV C n hn hg h hW s hs ok)
      (fun sg caps defs W he => ⟨(hcall n hn hg sg caps defs W he).1, (hcall n hn hg sg caps defs W he).2, by rw [he] at hW; exact hW⟩)

/-- **The lambdas that the query names are equal where the terms that they capture are**, in the models
that agree with the graph of the link. -/
theorem lamNames_eq [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    {r : TermSteps} {L0 L : Link} [CloOk R L]
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] (C : List SmtTerm) : LamsEq (lamNamesOf R r L0 C) (namePairs R r L0) M := by
  intro n1 hn1 n2 hn2 hg1 hg2 ts hts ht
  have hsrc : ∀ Γ, lamPairs R L0 (dataOf r) Γ = lamPairs R L (dataOf r) Γ := by
    intro Γ
    obtain ⟨_, rfl | rfl⟩ := hL.link <;>
      refine (congrFun (lamPairs_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _) Γ).symm <;> rfl
  have hat := fun n hn hg h => lamNames_at hO hL hty hS hP hbs hEnv hw hcalls hV C n hn hg (srcOk2_ok h).1 (srcOk2_ok h).2
  have hsrcs : ∀ Γ, lamSrc? R L0 (dataOf r) Γ = lamSrc? R L (dataOf r) Γ := by
    intro Γ
    funext n
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> cases n <;> rfl
  have hcoded := fun n hn hg h => lamNames_coded hO hRsp hTW hL hty hS hP hbs hEnv hw hcalls hV C n hn hg
    (srcOk2_ok h).1 (srcOk2_ok h).2
  have href : ∀ ts ∈ refPairs R r L0 n1.ref n2.ref, (∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) →
      __smtx_model_eval M n1.code = __smtx_model_eval M n2.code := by
    intro ts hts ht
    unfold refPairs at hts
    split at hts
    swap
    · cases hts
    next h2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h2
    rw [hsrc] at hts
    unfold lamPairs at hts
    split at hts
    swap
    · cases hts
    next s1 s2 hs1 hs2 =>
    split at hts
    swap
    · cases hts
    next hq =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    obtain ⟨⟨ok1, q1⟩, ok2, q2⟩ := hq
    have c1 := hcoded n1 hn1 hg1 h1 s1 hs1 ok1 q1
    have c2 := hcoded n2 hn2 hg2 h2 s2 hs2 ok2 q2
    rcases List.mem_append.mp hts with hts | hts
    · exact srcPairs_eq hO hTW hS.data c1 c2 (fun _ _ _ h => h) hts ht
    · exact liftPairs_eq hO hTW hS.data hty hw c1 c2 hts ht
  unfold namePairs namePairsWith at hts
  dsimp only at hts
  split at hts
  swap
  · exact href ts hts ht
  next h2 =>
  simp only [Bool.and_eq_true] at h2
  obtain ⟨⟨-, h1⟩, h2⟩ := h2
  rcases List.mem_append.mp hts with hts | hts
  · exact href ts hts ht
  rcases List.mem_append.mp hts with hts | hts
  swap
  · have hn : nestRefs R L0 (dataOf r) = nestRefs R L (dataOf r) := by
      obtain ⟨_, rfl | rfl⟩ := hL.link <;>
        refine (nestRefs_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _).symm <;> rfl
    rw [hn] at hts
    unfold nestRefs at hts
    split at hts
    swap
    · cases hts
    next s1 s2 hs1 hs2 =>
    split at hts
    swap
    · cases hts
    next hq =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    obtain ⟨⟨ok1, q1⟩, ok2, q2⟩ := hq
    exact nestPairs_eq hO hTW hR hS.data hty hw (hcoded n1 hn1 hg1 h1 s1 hs1 ok1 q1)
      (hcoded n2 hn2 hg2 h2 s2 hs2 ok2 q2) hts ht
  rw [hsrcs] at hts
  split at hts
  swap
  · cases hts
  next s1 s2 hs1 hs2 =>
  have hh : innerPairs R L0 (dataOf r) = innerPairs R L (dataOf r) := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;>
      refine (innerPairs_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ _).symm <;> rfl
  rw [hh] at hts
  refine innerPairs_eq hO hTW hR hS.data (hat n1 hn1 hg1 h1 s1 hs1) (hat n2 hn2 hg2 h2 s2 hs2)
    (fun n hn => ?_) hts ht
  obtain ⟨n, hm, hn⟩ := List.mem_filterMap.mp hn
  rw [Option.ite_none_right_eq_some] at hn
  obtain ⟨hk, hn⟩ := hn
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨hs, hok⟩ := Option.filter_eq_some_iff.mp hs
  rw [hsrcs] at hs
  exact ⟨hok, fun hg => hat n (List.mem_append_left _ hm) hg hk s hs hok⟩

/-- The clauses of `lamEqOf` hold where the lambdas are equal that have equal captures. -/
theorem lamEqOf_hold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link} {M : SmtModel}
    (hw : model_wf M) {C : List SmtTerm} (h : LamsEq (lamNamesOf R r L C) (namePairs R r L) M) :
    ∀ c ∈ lamEqOf R r L C, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨n1, h1, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨n2, h2, hc⟩ := List.mem_flatMap.mp hc
  have hm : ∀ n ∈ [n1, n2], n ∈ lamNamesOf R r L C := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact List.mem_append_right _ h1
    · exact List.mem_append_left _ h2
  exact lamEqClauses_hold hty hw (fun q1 hq1 q2 hq2 => h q1 (hm q1 hq1) q2 (hm q2 hq2)) c hc

/-- The names in the query of the functions that lift the closed lambdas of the input. -/
def liftNames (L : Link) : List native_String :=
  L.lf.filterMap fun q => if ((L.la.lookup q.1).getD []).isEmpty then some (nm q.1) else none

/-- Whether `aliases` replaces the constant `a` of the type `A` by `b`. -/
def aliasOk (ns : List native_String) (a : native_String) (A : SmtType) (b : native_String) : Bool :=
  ns.contains a && !ns.contains b && decide (Unreserved a) &&
    decide (__smtx_typeof (.UConst a A) ≠ .RegLan) && decide (__smtx_typeof (.UConst a A) ≠ .None)

/-- The constants of `X`'s equations between a constant of `ns` and another constant that is not of
`ns`, each with the other. -/
def aliases (ns : List native_String) (X : List SmtTerm) :
    List (native_String × SmtType × SmtTerm) :=
  X.filterMap fun
    | .eq (.UConst a A) (.UConst b B) =>
      if aliasOk ns a A b then some (a, A, .UConst b B)
      else if aliasOk ns b B a then some (b, B, .UConst a A) else none
    | _ => none

/-- The clauses `X`, also with the constants of `ns` replaced by those that they equal by `X`. -/
def withAlias (ns : List native_String) (X : List SmtTerm) : List SmtTerm :=
  let σ := aliases ns X
  if σ.isEmpty then X else
    X ++ X.filterMap fun c =>
      if noBinder c then let c' := substSmt σ c; if c' = c then none else some c' else none

theorem eq_of_eval_eq_right {v w : SmtValue}
    (h : __smtx_model_eval_eq v w = SmtValue.Boolean true) (hw : __smtx_typeof_value w ≠ .RegLan) :
    v = w := by
  revert h hw
  cases w with
  | RegLan r => intro _ hw; exact absurd rfl hw
  | _ => intro h _; cases v <;> simp_all [__smtx_model_eval_eq, native_veq]

theorem withAlias_hold (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {ns : List native_String} {X : List SmtTerm}
    (h : ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ c ∈ withAlias ns X, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  simp only [withAlias] at hc
  split at hc
  · exact h c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc
  obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  case isFalse => cases hc
  rename_i hb
  split at hc
  · cases hc
  cases hc
  have hσ : ∀ e ∈ aliases ns X, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro e he
    obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp he
    split at he
    case h_2 => cases he
    rename_i a A b B
    have hv := h _ hq
    simp only [__smtx_model_eval] at hv
    split at he
    · rename_i ok
      cases he
      simp only [aliasOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine ⟨⟨ok.1.1.2, rfl⟩, ?_⟩
      have := Inox.TypedTerms.eval_eq_of_def hty hwf (c := .UConst a A) (d := .UConst b B)
        ok.1.2 ok.2 (by simpa only [__smtx_model_eval] using hv)
      simp only [__smtx_model_eval] at this ⊢
      exact this
    split at he
    · rename_i ok
      cases he
      simp only [aliasOk, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine ⟨⟨ok.1.1.2, rfl⟩, ?_⟩
      have ht := (hty.1 M (.UConst b B) hwf ok.2).1
      have hr := ok.1.2
      rw [← ht] at hr
      simp only [__smtx_model_eval] at hr ⊢
      exact (eq_of_eval_eq_right hv hr).symm
    · cases he
  have hs := eval_subst (fun e he => (hσ e he).1) M u hb
  rw [setConsts_self] at hs
  · exact hs.trans (h u hu)
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact (hσ e' he').2

end Inox.Certify
