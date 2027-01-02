/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltClauses
public import Inox.Joined.BuiltFacts
public import Inox.Joined.QuotBuilt
public import Inox.Joined.QuotClasses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The functions of a link that are called on quotients built in place

`quotBuilts` gives the functions of the query that the graph of a link answers by the results of their
calls in the input (`Quots.ans`), each with the lowering of its body, where the reads of the
representations of its parameters are variables. `quotBuilts_ok` proves that where such a call has a
value, this body has the same one with any representations of the classes of the arguments
(`BuiltOk`), under what the solver assumes of the quotients (`InputRead.QuotientsOk.builts`).
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Joined
open Inox.Quotient (HasE Built BuiltWith ReadAs TypedArgs Within Veq cmpT readB readFn readRep inList simpleA
  ctorSort detB isRepB RepR)

/-! ## The bodies with variables for their reads -/

/-- The variable of which the expression is, or is a field, with the selections that give this field. -/
def fieldPath : Expr → Option (Id × List Id)
  | .Variable x => some (x, [])
  | .ADTSelector a s => (fieldPath a).map fun p => (p.1, p.2 ++ [s])
  | _ => none

/-- The calls of the functions `gs` and the selections of the fields `ss` that are no part of a function
value, on variables of `xs`, on their fields, or on other expressions without such reads: the function or the
field, its type arguments and the expression of each. -/
def paramReads (gs ss xs : List Id) : Nat → Expr → List (Id × List Ty × Expr)
  | 0, _ => []
  | n + 1, e =>
    let go (es : List Expr) := es.flatMap (paramReads gs ss xs n)
    let over (a : Expr) : Bool := match fieldPath a with
      | some x => xs.contains x.1
      | none => (paramReads gs ss xs n a).isEmpty
    match e with
    | .FunctionInvocation g tps [a] => if gs.contains g && over a then [(g, tps, a)] else go [a]
    | .ADTSelector a f => if ss.contains f && over a then [(f, [], a)] else go [a]
    | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => go es
    | .Let _ v b => go [v, b]
    | .Application f es => go (f :: es)
    | .IsConstructor a _ | .TupleSelect a _ => go [a]
    | e => match Inox.Joined.operands e with
      | some (_, es) => go es
      | none => []

/-- The body of a function of the parameters `xs`, with the parameters for the variables that a pattern matching
gives their values, where it reads no representations of the parameters without that. -/
def readBody (gs ss xs : List Id) (body : Expr) : Expr :=
  if (paramReads gs ss xs 1000 body).isEmpty then SameBody.norm 1000 xs body else body

/-- The expression with the variables of `rs` for the reads that they stand for, but in function values
and in operations that it doesn't know, which `readNamed` checks. -/
def nameReads (rs : NamedReads) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let go := nameReads rs n
    let named (a : Expr) (g : Id) (tps : List Ty) : Option Expr :=
      (rs.find? fun r => exprBeq r.1.2.1 a && r.1.2.2 == g && tysEqB r.2 tps).map fun r => .Variable r.1.1
    match e with
    | .FunctionInvocation g tps [a] => (named a g tps).getD (.FunctionInvocation g tps [go a])
    | .ADTSelector a f => (named a f []).getD (.ADTSelector (go a) f)
    | .FunctionInvocation g tps es => .FunctionInvocation g tps (es.map go)
    | .UninterpretedCall g tps es => .UninterpretedCall g tps (es.map go)
    | .ADT c tps es => .ADT c tps (es.map go)
    | .Let x v b => .Let x (go v) (go b)
    | .Application f es => .Application (go f) (es.map go)
    | .IsConstructor a c => .IsConstructor (go a) c
    | .TupleSelect a i => .TupleSelect (go a) i
    | .Tuple es => .Tuple (es.map go)
    | .IfExpr c a b => .IfExpr (go c) (go a) (go b)
    | .Assume p b => .Assume (go p) (go b)
    | .And es => .And (es.map go)
    | .Or es => .Or (es.map go)
    | .Not a => .Not (go a)
    | .Implies a b => .Implies (go a) (go b)
    | .Equals a b => .Equals (go a) (go b)
    | .Plus a b => .Plus (go a) (go b)
    | .Minus a b => .Minus (go a) (go b)
    | .Times a b => .Times (go a) (go b)
    | .Division a b => .Division (go a) (go b)
    | .Remainder a b => .Remainder (go a) (go b)
    | .Modulo a b => .Modulo (go a) (go b)
    | .UMinus a => .UMinus (go a)
    | .LessThan a b => .LessThan (go a) (go b)
    | .GreaterThan a b => .GreaterThan (go a) (go b)
    | .LessEquals a b => .LessEquals (go a) (go b)
    | .GreaterEquals a b => .GreaterEquals (go a) (go b)
    | .FiniteSet es T => .FiniteSet (es.map go) T
    | .SetAdd a b => .SetAdd (go a) (go b)
    | .ElementOfSet a b => .ElementOfSet (go a) (go b)
    | .SubsetOf a b => .SubsetOf (go a) (go b)
    | .SetUnion a b => .SetUnion (go a) (go b)
    | .SetIntersection a b => .SetIntersection (go a) (go b)
    | .SetDifference a b => .SetDifference (go a) (go b)
    | .MapApply a b => .MapApply (go a) (go b)
    | .FiniteMap [] d K V => .FiniteMap [] (go d) K V
    | .MapUpdated m a b => .MapUpdated (go m) (go a) (go b)
    | .MapMerge s a b => .MapMerge (go s) (go a) (go b)
    | e => e

/-! ## The functions -/

section
variable (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id)

/-- The quotient that a function `g` reads the representation of, of the kind `k`, on a value of the
datatype `sd` of the link. -/
def readClass (g sd : Id) : Option (ClassSig × LK) :=
  match Inox.Quotient.readSelB R.program g with
  | some sel => Q.abs.findSome? fun e =>
    match classAt R r L Q es W e, L.ctorKinds R e.1 e.2.1, lookup_ctor R.ctors e.1 with
    | some q, some (s, [k]), .Ok (.Constructor _ _ [.Param sel' _]) =>
      if s == sd && sel' == sel && !q.prop then some (q, k) else none
    | _, _, _ => none
  | none => none

/-- The instance of the field of a value of the instance `s` of a datatype that the selections of the list give,
with the constructors and the positions of these in the query. -/
def lowPath (R : InputRead) (L : Link) (s : Id) : List Id → Option (Id × List (Id × Nat))
  | [] => some (s, [])
  | f :: fs => (quotTab R L).findSome? fun (c, θ, s', ks) =>
    if s' == s && (sort_equality R.program c).isNone then
      match lookup_ctor R.ctors c, L.ctorAt R c θ with
      | .Ok (.Constructor _ _ ps), some c' =>
        let j := (param_ids ps).idxOf f
        match ps[j]?, ks[j]? with
        | some _, some (.data s1) => (lowPath R L s1 fs).map fun q => (q.1, (c', j) :: q.2)
        | _, _ => none
      | _, _ => none
    else none

/-- A read of the representation of the value of the expression `arg`: the variable `z` that stands for it, the
read function `g` at `tps`, and the quotient `q` with the kind `k` of its representations, of the instance `sd`
of a datatype in the query. Where `low` is none, `arg` is the parameter `x.1`, at the position `i`, or the field
of it that the selections `x.2` give, which is at `path` in the query; and `low` is the lowering of `arg`
otherwise. -/
structure BuiltRead where
  z : Id
  g : Id
  tps : List Ty
  arg : Expr
  x : Id × List Id
  i : Nat
  path : List (Id × Nat)
  low : Option Expr
  sd : Id
  q : ClassSig
  k : LK

/-- The reads `calls` of the body `body` of a function of the parameters `xs` of the kinds `ks`, which `Γ`
lowers, at `S'`: of these parameters and their fields, and of expressions that the body evaluates wherever it
is evaluated and the link lowers to values of datatypes. -/
def builtReads (S' : LSig) (Γ : Id → Option (Expr × LK)) (body : Expr) (xs : List Id) (ks : List LK)
    (calls : List (Id × List Ty × Expr)) : List BuiltRead :=
  calls.zipIdx.filterMap fun ((g, tps, a), j) => match fieldPath a with
    | some x => match ks[xs.idxOf x.1]? with
      | some (.data s) => (lowPath R L s x.2).bind fun (sd, path) =>
        (readClass R r L Q es W g sd).map fun (q, k) =>
          { z := "read$" ++ toString j, g, tps, arg := pathExpr x, x, i := xs.idxOf x.1, path, low := none, sd,
            q, k }
      | _ => none
    | none => match lower S' (fun _ _ => none) 1000 Γ a with
      | some (a', .data sd) =>
        if lowersCheck S' 1000 Γ a a' (.data sd) && strictAt a 1000 body then
          (readClass R r L Q es W g sd).map fun (q, k) =>
            { z := "read$" ++ toString j, g, tps, arg := a, x := ("", []), i := 0, path := [],
              low := some a', sd, q, k }
        else none
      | _ => none

/-- No two of the expressions are the same. -/
def exprsApart : List Expr → Bool
  | [] => true
  | e :: es => es.all (fun e' => !exprBeq e e') && exprsApart es

/-- The function `g` of the query, which the link lowers one function of the input to, with the lowering
of the body of this function with variables for the reads of its parameters and of their fields. -/
def builtAt (g : Id) : Option BuiltSig :=
  let P := R.program
  let D := dataOf r
  let nm := quotData D L
  let ty := Inox.Lowered.kindTy L.srt (L.instTargs R)
  match L.φ.filter (·.2 == g), (sigsR r).find? (·.name == g) with
  | [(h, _)], some s =>
    let f := L.fn h
    let o := L.θs.lookup h
    match lookup_fun R.funs f, (L.sig R).funs f o with
    | .Ok (.FunDef f' tparams xs pts ret body), some (_, ks, k) =>
      let θ := o.getD []
      let Θ := tparams.zip θ
      let reads := paramReads Q.readFns Q.sels xs 1000
      let body1 := readBody Q.readFns Q.sels xs body
      let calls := (reads body1).foldl (fun acc c =>
        if acc.any fun d => d.1 == c.1 && exprBeq d.2.2 c.2.2 && tysEqB d.2.1 c.2.1 then acc else acc ++ [c]) []
      let ps := s.params.map Prod.fst
      let rds := builtReads R r L Q es W ((L.sig R).at Θ) (argsCtx xs ps ks) body xs ks calls
      let rs : NamedReads := rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps)
      let named := nameReads rs 1000 body1
      let zs := rds.map (·.z)
      let kzs := rds.map (·.k)
      let Γ := argsCtx (zs ++ xs) (zs ++ ps) (kzs ++ ks)
      match lower ((L.sig R).at Θ) (fun _ _ => none) 1000 Γ named with
      | some (e', _) =>
        let zts := rds.map fun rd => (rd.z, kindLowTy nm rd.k)
        let Ts := ks.map ty
        if f' == f && R.reached.contains f && (readB P f).isNone && !s.prop &&
            tparams.length == θ.length &&
            xs.length == ks.length && s.params.length == ks.length && decide (zs ++ ps).Nodup && decide xs.Nodup &&
            (ks.all (repKind (typedInsts R L es).contains) && ks.all (setTags L.srt (L.instTargs R))) &&
            (repKind (comparedSorts es.contains (L.sig R).clSorts) k && keysIn (L.sig R).eqSorts k || k.eqB .prim) &&
            tysEqB (pts.map (Inox.Lowered.tyAt Θ)) Ts && pts.all (Inox.Lowered.boundTy Θ) && simpleA Ts &&
            Ts.all (fun U => detB (inList (quotInsts R L)) U && flatTyB (pSs P) U) &&
            Inox.Lowered.boundTy Θ ret && cmpT (cmpSorts P) false (Inox.Lowered.tyAt Θ ret) &&
            (readNamed P rs named).any (fun b => SameBody.sameBody xs body b &&
              (exprBeq b body || exprBeq b (SameBody.norm 1000 xs body))) && readsApart rs &&
            exprsApart (rds.map (·.arg)) &&
            rds.all (fun rd => (callIds rd.arg).all fun g' => (readB P g').isNone && !isRepB P g') &&
            (callIds named).all (fun g' => (readB P g').isNone && !isRepB P g') &&
            lowersCheck ((L.sig R).at Θ) 1000 Γ named e' k &&
            dataCheck D && qArgF D (foDatas D) s.ret &&
            (infer D (sigsR r) (zts ++ s.params) e').any (fun K => tysEqB [K.ty] [s.ret]) &&
            R.instsReached.any (fun q => q.1 == f && tysBeq q.2 θ) then
          some { f := g, zs := zts, reads := rds.map fun rd => (⟨rd.i, rd.path, rd.low⟩, rd.q), body := e' }
        else none
      | none => none
    | _, _ => none
  | _, _ => none

end

/-- The functions of the query that the graph of the link answers by the results in the input
(`Quots.ans`), with their bodies. -/
def quotBuilts (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List BuiltSig :=
  let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
  let qs := Q.abs.filterMap (classAt R r L Q es W)
  if W.all (fun s => (typedInsts R L es).contains s && flatInstB R r L W s) &&
      qs.all fun q => qs.all fun q' => q.d != q'.d || q.g == q'.g then
    Q.ans.filterMap (builtAt R r L Q es W)
  else []

/-! ## Their bodies have the values of their calls -/

theorem readRep_ctor {P : Program} {sel k s c f : Id} {T : Ty} {θ : List Ty} {x : Value}
    (h1 : sort_equality P c = some f)
    (h2 : lookup_ctor (Inox.Quotient.ctors P) c = .Ok (.Constructor k s [.Param sel T])) :
    readRep P sel (.ADTV c θ [x]) = .Ok x := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [Inox.Quotient.ctors] at h2
  simp only [readRep, h1, h2, select_field, dite_true]

/-- What `readClass` gives. -/
theorem readClass_spec {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es W : List Id} {g sd : Id}
    {q : ClassSig} {k : LK} (h : readClass R r L Q es W g sd = some (q, k)) :
    ∃ sel e, Inox.Quotient.ReadSel R.program g sel ∧ e ∈ Q.abs ∧ classAt R r L Q es W e = some q ∧
      L.ctorKinds R e.1 e.2.1 = some (sd, [k]) ∧
      ∃ k' s' T, lookup_ctor R.ctors e.1 = .Ok (.Constructor k' s' [.Param sel T]) := by
  unfold readClass at h
  split at h
  · next sel hs =>
    rw [Inox.Quotient.readSelB_iff] at hs
    obtain ⟨e, he, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · next q' s k' _ _ sel' _ h1 h2 h3 =>
      split at h
      · next h4 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h4
        cases h
        obtain ⟨⟨rfl, rfl⟩, -⟩ := h4
        exact ⟨_, e, hs, he, h1, h2, _, _, _, h3⟩
      · cases h
    · cases h
  · cases h

/-- The quotients that a function reads the representations of have equivalences that give Booleans. -/
theorem readClass_bool {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es W : List Id} {g sd : Id}
    {q : ClassSig} {k : LK} (h : readClass R r L Q es W g sd = some (q, k)) : q.prop = false := by
  unfold readClass at h
  split at h
  · obtain ⟨e, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · split at h
      · next h4 =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
        cases h
        exact h4.2
      · cases h
    · cases h
  · cases h

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- The values of the kind of a quotient of the query are constructions of the quotient of the input. -/
theorem class_value (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    {W : List Id} {e : Id × List Ty × Id} {q : ClassSig} (he : classAt R r L Q es W e = some q)
    {s : Id} {k : LK} (hk : L.ctorKinds R e.1 e.2.1 = some (s, [k])) {v : Value}
    (hv : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s) v) :
    ∃ x, v = .ADTV e.1 e.2.1 [x] := by
  obtain ⟨c, θ, s1, k1, f, kr, rfl, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -⟩ := classAt_spec he
  obtain ⟨rfl, rfl⟩ : s1 = s ∧ k1 = k := by rw [hk] at h1; cases h1; exact ⟨rfl, rfl⟩
  have h1' : (L.sig R).cmap.kinds c θ = some (s1, [k1]) := h1
  cases hv with
  | @data _ c1 θ1 ks us hc1 hus hd =>
  have hB := H.hyps.kinds.eqOk
  obtain ⟨c2, hc2⟩ := H.hyps.ctors _ _ _ _ hc1 h7
  have hcc : c1 = c := by
    obtain ⟨-, ⟨d, i, fs, g1, g2, -⟩, -⟩ := H.hyps.data _ _ _ _ _ hc1 h7 hc2
    obtain ⟨hm, p, hp, e⟩ := findCtor_mem g1
    have := h13 d hm (g2.trans h5.symm) p hp
    refine H.lowers.ctors.ctorInj c1 θ1 c θ q.c ?_ h2
    exact hc2.trans (by rw [← e, this])
  subst hcc
  obtain rfl : θ1 = θ := (hB _ _ _ _ hc1 h7).2.symm.trans (hB _ _ _ _ h1' h7).2
  cases h1'.symm.trans hc1
  match us, hus with
  | [u], _ => exact ⟨u, rfl⟩

/-- A member of the class that an argument is lowered to is the lowering of a representation of the
class of the argument. -/
theorem read_up (hO : O.Sound) (H : QuotBase (cmpSorts R.program) O R r L Q es F) {W : List Id} {e : Id × List Ty × Id}
    {q : ClassSig} (he : classAt R r L Q es W e = some q) (hp : q.prop = false) {s : Id} {k : LK}
    (hk : L.ctorKinds R e.1 e.2.1 = some (s, [k])) {x a m' : Value}
    (hx : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s) (.ADTV e.1 e.2.1 [x]))
    (hxa : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s)
      (.ADTV e.1 e.2.1 [x]) a (linkCT O (linkCd O R.program) R L))
    (haT : HasV (dataOf r) a (.ADTType q.d []))
    (hm : HasV (dataOf r) (.ADTV q.c [] [m']) (.ADTType q.d []))
    (ha : ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q
      (.ADTV q.c [] [m']) a) :
    HasV (dataOf r) m' (kindLowTy (quotData (dataOf r) L) k) ∧ ∃ f y m,
      sort_equality R.program e.1 = some f ∧
      linkCh (cmpSorts R.program) O R F (.ADTV e.1 e.2.1 [x]) = .ADTV e.1 e.2.1 [y] ∧
      RepR O R.program (LinkRep (cmpSorts R.program) O R.program) f e.2.1 x m ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k m ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k m m'
        (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨c, θ, s1, k1, f, kr, rfl, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -⟩ := classAt_spec he
  obtain ⟨rfl, rfl⟩ : s1 = s ∧ k1 = k := by rw [hk] at h1; cases h1; exact ⟨rfl, rfl⟩
  have h1' : (L.sig R).cmap.kinds c θ = some (s1, [k1]) := h1
  have hm' : HasV (dataOf r) m' (kindLowTy (quotData (dataOf r) L) k1) := by
    obtain ⟨-, ⟨d, i, fs, g1, g2, g3⟩, -⟩ := H.hyps.data _ _ _ _ _ h1' h7 h2
    simp only [HasV] at hm
    obtain ⟨-, d1, i1, fs1, a1, a2, a3⟩ := hm
    rw [g1] at a1; cases a1
    rw [g3] at a3
    exact a3.1
  refine ⟨hm', ?_⟩
  obtain ⟨n, a1', hn, ha1, hea⟩ := ha
  have habs : absBy ((L.sig R).partInv c) (L.sig R).cmap (quotVals (cmpSorts R.program) O R L es F)
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (linkLows r L) c θ s1 k1 [.ADTV q.c [] [m']] = .Ok a1' := by
    by_cases h0 : n ≤ 0
    · rw [fcallA, dite_eq_left h0] at hn; cases hn
    · rwa [fcall_graph (linkGraph_abs H.base h6 h1) h0] at hn
  obtain ⟨-, _, _, m, _, he, -, a2, hd, a3, -⟩ := absBy_some habs
  cases he
  obtain ⟨y, e1, -⟩ := chosen_spec hO H.hyps.kinds H.hyps.reps H.hyps.laws (H.hyps.kinds.quot h3 h1') h3 hx
  rw [← linkCh_agrees.1 _ _ _ (Inox.Quotient.hasX_of_hasS_quot
    (H.hyps.reps.shape (H.hyps.kinds.quot h3 h1') hx) h3)] at e1
  exact ⟨f, y, m, h3, e1, rep_alike H.hyps h3 h1' h2 hx hxa a2 hd a3 habs
    (by rw [h5] at h8; exact h8) (by rw [h5] at haT; exact haT) (by rw [h5] at ha1; exact ha1) hea.symm
    fun y z hy hz => H.bools _ _ _ y z h3 (classAt_noProp he hp h3) hy hz,
    a2, a3⟩

omit [FunTyping] [ByResults] in
/-- The selection of a field gives the value at its position. -/
theorem select_param {f : Id} : ∀ {ps : List Param} {vs : List Value} {p : Param} {w : Value},
    ps[(param_ids ps).idxOf f]? = some p → vs[(param_ids ps).idxOf f]? = some w → select_field ps vs f = .Ok w
  | [], _, _, _, hp, _ => by simp at hp
  | .Param _ _ :: _, [], _, _, _, h => by simp at h
  | .Param g T :: ps, v :: vs, p, w, hp, h => by
    rw [param_ids] at h hp
    rw [select_field]
    by_cases e : g = f
    · subst e
      simpa using h
    · have e' : (g == f) = false := by simpa using e
      rw [List.idxOf_cons, e'] at h hp
      have := select_param (ps := ps) hp h
      simpa [e, Ne.symm e] using this

/-- What a link lowers the field of a value of a datatype to. -/
theorem path_up (H : QuotBase (cmpSorts R.program) O R r L Q es F) : ∀ {fs : List Id} {s sd : Id}
    {p : List (Id × Nat)} {v a w' : Value}, lowPath R L s fs = some (sd, p) →
    Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s) v →
    VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s) v a
      (linkCT O (linkCd O R.program) R L) → AtPath p a w' →
    ∃ w, Inox.Quotient.fieldAt R.program fs v = some w ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data sd) w ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data sd) w w'
        (linkCT O (linkCd O R.program) R L)
  | [], _, _, _, v, _, _, h, hv, hva, ha => by
    cases h
    cases ha
    exact ⟨v, rfl, hv, hva⟩
  | f :: fs, s, sd, p, v, a, w', h, hv, hva, ha => by
    unfold lowPath at h
    have h1 := List.exists_of_findSome?_eq_some h
    clear h
    obtain ⟨⟨c, θ, s', ks⟩, hm, h⟩ := h1
    dsimp only at h
    split at h
    swap
    · cases h
    next hs =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hs
    obtain ⟨rfl, hnq⟩ := hs
    split at h
    swap
    · cases h
    next c0 s0 ps c' hc hc' =>
    split at h
    swap
    · cases h
    next p0 s1 hp0 hk1 =>
    obtain ⟨⟨sd', p'⟩, h1, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have hks := quotTab_kinds hm
    obtain ⟨vs', u', rfl, hj, ha⟩ := ha
    cases hv with
    | @data _ c1 θ1 ks1 us hc1 hus hd =>
    obtain ⟨c2, tps', tps0, ks2, vs2, e, hK, hk2, hvs⟩ := vk_adt_iff.mp hva
    cases e
    obtain rfl : c1 = c := H.hyps.inj _ _ _ _ _ hK hc'
    have same : ∀ {θ θ' : List Ty} {ks ks' : List LK}, L.ctorKinds R c1 θ = some (s', ks) →
        L.ctorKinds R c1 θ' = some (s', ks') → ks = ks' := by
      intro θ θ' ks ks' h1 h2
      simp only [Link.ctorKinds, hc] at h1 h2
      split at h1
      swap
      · cases h1
      split at h2
      swap
      · cases h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨a1, rfl⟩ := h1
      obtain ⟨a2, rfl⟩ := h2
      rw [a1, a2]
    cases same hks hc1
    cases same hks hk2
    rw [H.hyps.ok.own hnq _ us] at hvs
    obtain ⟨u, u1, e1, e2, e3, e4⟩ := vks_get hus hvs _ _ hk1
    cases e2.symm.trans hj
    obtain ⟨w, g1, g2, g3⟩ := path_up H h1 e3 e4 ha
    refine ⟨w, ?_, g2, g3⟩
    have hsel : selectField R.program (.ADTV c1 θ1 us) f = .Ok u := by
      have : lookup_ctor (Inox.Quotient.ctors R.program) c1 = _ := hc
      cases hP : R.program with
      | Program fs cs ss is eqm ft =>
      rw [hP] at this
      simp only [Inox.Quotient.ctors] at this
      simp only [selectField, this]
      exact select_param hp0 e1
    simp only [Inox.Quotient.fieldAt, hsel, g1]

omit [FunTyping] [ByResults] in
/-- What `builtReads` gives. -/
theorem builtReads_spec {W : List Id} {S' : LSig} {Γ : Id → Option (Expr × LK)} {body : Expr} {xs : List Id}
    {ks : List LK} {calls : List (Id × List Ty × Expr)}
    (hl : xs.length = ks.length) {rd : BuiltRead} (h : rd ∈ builtReads R r L Q es W S' Γ body xs ks calls) :
    readClass R r L Q es W rd.g rd.sd = some (rd.q, rd.k) ∧
      ((rd.low = none ∧ rd.arg = pathExpr rd.x ∧ xs[rd.i]? = some rd.x.1 ∧ ∃ s, ks[rd.i]? = some (.data s) ∧
        lowPath R L s rd.x.2 = some (rd.sd, rd.path)) ∨
      ∃ a', rd.low = some a' ∧ lowersCheck S' 1000 Γ rd.arg a' (.data rd.sd) = true ∧
        strictAt rd.arg 1000 body = true) := by
  obtain ⟨⟨⟨g, tps, a⟩, j⟩, -, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · next x hx =>
    split at h
    · next s hk =>
      obtain ⟨⟨sd, path⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨q, k⟩, hq, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      have hi : xs.idxOf x.1 < xs.length := hl ▸ (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨hq, .inl ⟨rfl, rfl, ?_, s, hk, hp⟩⟩
      simp only [List.getElem?_eq_getElem hi, List.getElem_idxOf]
    · cases h
  · split at h
    · next a' sd hlw =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨q, k⟩, hq, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        exact ⟨hq, .inr ⟨a', rfl, hc.1, hc.2⟩⟩
      · cases h
    · cases h

omit [FunTyping] [ByResults] in
/-- The selections of a field are among the calls of the expression of it. -/
theorem mem_callIds_pathExpr : ∀ {ss : List Id} {e : Expr} {s : Id}, s ∈ ss → s ∈ callIds (ss.foldl .ADTSelector e)
  | [], _, _, h => by cases h
  | t :: ss, e, s, h => by
    show s ∈ callIds (ss.foldl .ADTSelector (.ADTSelector e t))
    rcases List.mem_cons.mp h with rfl | h
    · exact callIds_foldl_sel ss (.ADTSelector e s) s (by simp [callIds])
    · exact mem_callIds_pathExpr h
where
  callIds_foldl_sel : ∀ (ss : List Id) (e : Expr) (s : Id), s ∈ callIds e → s ∈ callIds (ss.foldl .ADTSelector e)
    | [], _, _, h => h
    | t :: ss, e, s, h => callIds_foldl_sel ss (.ADTSelector e t) s (by simp [callIds, h])

omit [FunTyping] [ByResults] in
/-- No two of the expressions of `exprsApart` are the same. -/
theorem exprsApart_nodup : ∀ {es : List Expr}, exprsApart es = true → es.Nodup
  | [], _ => .nil
  | e :: es, h => by
    simp only [exprsApart, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, exprsApart_nodup h.2⟩
    have := h.1 e hm
    rw [exprBeq_refl] at this
    cases this

omit [FunTyping] [ByResults] in
theorem lookup_bind_get : ∀ {xs : List Id} {vs : List Value} {bs : List Binding}, xs.Nodup →
    bind_all xs vs = .Ok bs → ∀ (i : Nat) x v, xs[i]? = some x → vs[i]? = some v →
      lookup_var bs x = .Ok v
  | [], _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _, _, _ => by simp [bind_all] at h
  | y :: ys, w :: ws, bs, hn, hb, i, x, v, hx, hv => by
    rw [bind_all] at hb
    split at hb <;> cases hb
    next bs1 h1 =>
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
    cases i with
    | zero => cases hx; cases hv; simp [lookup_var]
    | succ i =>
      rw [List.getElem?_cons_succ] at hx hv
      rw [lookup_var, dite_eq_right (fun e : x = y => hy (e ▸ List.mem_of_getElem? hx))]
      exact lookup_bind_get hn h1 i x v hx hv

omit [FunTyping] [ByResults] in
/-- The type arguments of a call of a function without type parameters don't matter. -/
theorem fcall_noTparams {A : Asm} {G : Graph} {P : Program} {f g : Id} {xs : List Id} {pts : List Ty}
    {ret : Ty} {body : Expr} (h : lookup_fun (Inox.Quotient.funs P) f = .Ok (.FunDef g [] xs pts ret body))
    (n : Int) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    fcallA A G O P n f tps tenv vs = fcallA A G O P n f [] tenv vs := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [Inox.Quotient.funs] at h
  rw [fcallA, fcallA]
  simp only [h, bind_types]

/-- The representations of a call on classes, for the reads `rds` of the arguments `vs`, where the
expressions of those that are no fields of the parameters have values whose lowerings `bsp` gives. -/
theorem reads_up (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) {W : List Id}
    (hW : ∀ s ∈ W, (typedInsts R L es).contains s = true ∧ flatInstB R r L W s = true) {xs : List Id} {ks : List LK}
    {vs vs' : List Value} {bs : List Binding} (hn : xs.Nodup) (hbs : bind_all xs vs = .Ok bs)
    (hv : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ks) (.TupleV vs))
    (hvs : VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) ks vs vs'
      (linkCT O (linkCd O R.program) R L)) {tys : List TypeBinding} {sps : List (Id × Ty)} {bsp : List Binding}
    (hbsp : bind_all (sps.map Prod.fst) vs' = .Ok bsp) : ∀ {rds : List BuiltRead} {ms' : List Value},
    (∀ rd ∈ rds, readClass R r L Q es W rd.g rd.sd = some (rd.q, rd.k) ∧
      ((rd.low = none ∧ rd.arg = pathExpr rd.x ∧ xs[rd.i]? = some rd.x.1 ∧ ∃ s, ks[rd.i]? = some (.data s) ∧
        lowPath R L s rd.x.2 = some (rd.sd, rd.path) ∧ ∀ s ∈ rd.x.2, (linkSrc (cmpSorts R.program) O R F).sel s = none) ∨
      ∃ a', rd.low = some a' ∧ ∃ n0 va va' B',
        feval (linkSrc (cmpSorts R.program) O R F) O R.program n0 (.Env tys bs) rd.arg = .Ok va ∧
        Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data rd.sd) va ∧
        VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data rd.sd) va va'
          (linkCT O (linkCd O R.program) R L) ∧
        ∀ m, B' ≤ m → feval (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) m
          (.Env [] bsp) a' = .Ok va')) →
    List.Forall₂ (fun (rd : BuiltRead) m => ∃ a,
      ReadVal (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) sps vs' ⟨rd.i, rd.path, rd.low⟩ a ∧
      HasV (dataOf r) a (.ADTType rd.q.d []) ∧
      HasV (dataOf r) (.ADTV rd.q.c [] [m]) (.ADTType rd.q.d []) ∧
      ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) rd.q
        (.ADTV rd.q.c [] [m]) a) rds ms' →
    ∃ ms : List (Value × Value),
      List.Forall₂ (fun (rd : BuiltRead) p => ReadAs O R.program (LinkRep (cmpSorts R.program) O R.program)
        (linkCh (cmpSorts R.program) O R F) (linkSrc (cmpSorts R.program) O R F) tys bs
        (rd.z, rd.arg, rd.g) p.1 p.2) rds ms ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple (rds.map (·.k)))
        (.TupleV (ms.map (·.2))) ∧
      VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (rds.map (·.k))
        (ms.map (·.2)) ms' (linkCT O (linkCd O R.program) R L) ∧
      List.Forall₂ (HasV (dataOf r)) ms'
        (rds.map fun rd => kindLowTy (quotData (dataOf r) L) rd.k)
  | [], _, _, h => by cases h; exact ⟨[], .nil, .tupleNil, by simp [VKs], .nil⟩
  | rd :: rds, _, hrd, h => by
    cases h with
    | @cons _ m' _ ms' h1 h2 =>
    obtain ⟨ms, a1, a2, a3, a4⟩ := reads_up hO hTW hty H hW hn hbs hv hvs hbsp
      (fun rd h => hrd rd (.tail _ h)) h2
    obtain ⟨hq, hrd⟩ := hrd rd (.head _)
    obtain ⟨a, ha, haT, hm, hcl⟩ := h1
    obtain ⟨sel, e, b1, -, b2, b3, k', s', T, b4⟩ := readClass_spec hq
    have hfin : ∀ (n0 : Int) (x : Value), feval (linkSrc (cmpSorts R.program) O R F) O R.program n0 (.Env tys bs)
        rd.arg = .Ok (.ADTV e.1 e.2.1 [x]) →
        Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data rd.sd) (.ADTV e.1 e.2.1 [x]) →
        VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data rd.sd)
          (.ADTV e.1 e.2.1 [x]) a (linkCT O (linkCd O R.program) R L) →
        ∃ ms : List (Value × Value),
          List.Forall₂ (fun (rd : BuiltRead) p => ReadAs O R.program (LinkRep (cmpSorts R.program) O R.program)
            (linkCh (cmpSorts R.program) O R F) (linkSrc (cmpSorts R.program) O R F) tys bs
            (rd.z, rd.arg, rd.g) p.1 p.2) (rd :: rds) ms ∧
          Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ((rd :: rds).map (·.k)))
            (.TupleV (ms.map (·.2))) ∧
          VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) ((rd :: rds).map (·.k))
            (ms.map (·.2)) (m' :: ms') (linkCT O (linkCd O R.program) R L) ∧
          List.Forall₂ (HasV (dataOf r)) (m' :: ms')
            ((rd :: rds).map fun rd => kindLowTy (quotData (dataOf r) L) rd.k) := by
      intro n0 x hx c3 c4
      obtain ⟨d0, f, y, m, d1, d2, d3, d4, d5⟩ := read_up hO H b2 (readClass_bool hq) b3 c3 c4 haT hm hcl
      refine ⟨(y, m) :: ms, .cons ⟨n0, e.1, e.2.1, x, f, sel, hx, d1, b1, ?_, d3⟩ a1,
        .tupleCons d4 a2, ?_, .cons d0 a4⟩
      · rw [d2]; exact readRep_ctor d1 b4
      · simp only [List.map_cons, VKs]; exact ⟨d5, a3⟩
    rcases hrd with ⟨hlow, harg, hx, s, hk, hp, hsel⟩ | ⟨a', hlow, n0, va, va', B', f1, f2, f3, f4⟩
    · simp only [ReadVal, hlow] at ha
      obtain ⟨a0, ha, hpa⟩ := ha
      obtain ⟨v0, a'', c1, c2, c3, c4⟩ := vks_get hv hvs _ _ hk
      cases c2.symm.trans ha
      obtain ⟨v, c5, c3, c4⟩ := path_up H hp c3 c4 hpa
      obtain ⟨x, rfl⟩ := class_value H b2 b3 c3
      refine hfin 0 x ?_ c3 c4
      rw [harg]
      exact eval_pathExpr hsel (by rw [fevalA]; exact lookup_bind_get hn hbs _ _ _ hx c1) c5
    · simp only [ReadVal, hlow] at ha
      obtain ⟨bsp', n', hbsp', hfa⟩ := ha
      cases hbsp'.symm.trans hbsp
      obtain rfl : a = va' := by
        have e1 := (Inox.FMono.feval_mono_all hO (le_max_left n' B') _ _).ok hfa
        have e2 := f4 (max n' B') (le_max_right _ _)
        rw [e1] at e2
        cases e2
        rfl
      obtain ⟨x, rfl⟩ := class_value H b2 b3 f2
      exact hfin n0 x f1 f2 f3

/-- The function of a call that the link lowers to `g` is the one that `builtAt` finds. -/
theorem funs_unique {g h f : Id} {o : Option (List Ty)} {x : Id × List LK × LK}
    (hφ : L.φ.filter (·.2 == g) = [(h, g)]) (hf : (L.sig R).funs f o = some x) (hx : x.1 = g) :
    f = L.fn h ∧ o = L.θs.lookup h := by
  obtain ⟨g', ks, k⟩ := x
  cases hx
  obtain ⟨n, h1, h2⟩ := funs_name hf
  have h3 : (n, g') ∈ L.φ.filter (·.2 == g') := List.mem_filter.mpr ⟨h2, by simp⟩
  rw [hφ] at h3
  cases List.mem_singleton.mp h3
  obtain ⟨h4, h5⟩ := nameAt_spec h1
  exact ⟨h4.symm, h5.symm⟩

omit [FunTyping] [ByResults] in
/-- Scalars that compare as equal are the same. -/
theorem veq_prim (hO : O.Sound) {P : Program} {v w : Value} (hv : Inox.Encoded.IsPrim v = true)
    (hw : Inox.Encoded.IsPrim w = true) (h : Inox.Quotient.Veq O P v w true) : v = w := by
  obtain ⟨M, hM⟩ := h
  have h : O.value_eq P M v w = .Ok true := hM M (Int.le_refl _)
  rw [hO.value_eq] at h
  cases v <;> simp only [Inox.Encoded.IsPrim, Bool.false_eq_true] at hv <;>
    cases w <;> simp_all [Inox.Encoded.IsPrim]

/-- **The solver may unfold a call on values that are built in place with their representations.** -/
theorem builtAt_ok (hO : O.Sound) (hL : Inox.Extend.LogosTyping) (hTW : O.TypingWF R.program)
    (hty : quotTypesCheck R L es = true) {C : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop}
    {pc : Bool} (hA : R.QuotientsOk O C pc)
    (H : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O)) {W : List Id}
    (hW : ∀ s ∈ W, (typedInsts R L es).contains s = true ∧ flatInstB R r L W s = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (dataOf r) (sigsR r)
      (linkProgram R r L)) {g : Id} (hg : Q.ans.contains g = true) {b : BuiltSig}
    (h : builtAt R r L Q es W g = some b) :
    BuiltOk (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) (dataOf r)
      (sigsR r) b := by
  unfold builtAt at h
  dsimp only at h
  split at h
  swap
  · cases h
  next h0 g0 s0 hφ hs0 =>
  split at h
  swap
  · cases h
  next f' tparams xs pts ret body g1 ks k hlk hfk =>
  split at h
  swap
  · cases h
  next e' k' _ =>
  generalize hrds : builtReads R r L Q es W _ _ body xs ks _ = rds at h
  generalize hnm : nameReads (rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps)) 1000 _ = named at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10, c10'⟩, c11⟩, c12⟩, c13⟩,
    c14⟩, c15⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩, c21'⟩, c22⟩, c23⟩, c24⟩, c25⟩, c26⟩, c27⟩ := hc
  subst c1
  intro s hs hsn vs' n v hvs hcall
  have hsm := List.mem_of_find?_eq_some hs0
  have hs0n : s0.name = g := by simpa using List.find?_some hs0
  obtain rfl : s = s0 := sig_eq_of_name hS.nodup hs hsm (hsn.trans hs0n.symm)
  have : (L.sig R).Applies (Inox.Quotient.classGraph O R.program
      (linkCh (cmpSorts R.program) O R (R.Answers O)) (fun _ => none) (R.Answers O)) := H.applies
  have : (L.sig R).Selects (Inox.Quotient.classGraph O R.program
      (linkCh (cmpSorts R.program) O R (R.Answers O)) (fun _ => none) (R.Answers O)) := H.selects
  obtain rfl : g0 = g := by
    have : (h0, g0) ∈ L.φ.filter (·.2 == g) := by rw [hφ]; exact .head _
    simpa using (List.mem_filter.mp this).2
  -- the call in the input
  obtain ⟨gg, hgg, hans⟩ := ansGraph_ok (Gs := linkSrc (cmpSorts R.program) O R (R.Answers O))
    (G := baseGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) (O := O) (Ps := R.program)
    (P := linkProgram R r L) (S := L.sig R)
    (C := linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
    (Cd := quotVals (cmpSorts R.program) O R L es (R.Answers O))
    (CT := linkCT O (linkCd O R.program) R L) hg
  have hgv : gg vs' = .Ok v := by
    by_cases h0 : n ≤ 0
    · rw [fcallA, dite_eq_left h0] at hcall; cases hcall
    · rwa [hsn, fcall_graph hgg h0] at hcall
  obtain ⟨⟨f0, o0, ks0, k0, Θ0, tps, tenv, vs, n0, v0, hf0, hT0, hθ0, hv, hvk, hc0⟩, -⟩ := hans _ _ hgv
  obtain ⟨rfl, rfl⟩ := funs_unique hφ hf0 rfl
  rw [hfk] at hf0
  cases hf0
  have hrf : readFn R.program (L.fn h0) = none := by
    rw [← Inox.Quotient.readB_eq]; exact Option.isNone_iff_eq_none.mp c3
  have hGf : linkSrc (cmpSorts R.program) O R (R.Answers O) (L.fn h0) = none := by
    simp [linkSrc, Inox.Quotient.classGraph, Inox.Quotient.readGraph,
      Inox.Quotient.resultGraph, hrf]
  obtain ⟨hv0, hvv⟩ : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) k v0 ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k v0 v
        (linkCT O (linkCd O R.program) R L) := by
    rcases H.lowers.none _ _ _ _ _ hfk hGf with h | ⟨gg', h1, h2⟩
    · rw [hgg] at h; cases h
    · cases hgg.symm.trans h1
      obtain ⟨h3, v1, h4, h5⟩ := (h2 _ _ _ _ _ hT0 hθ0 hv hvk n0).1 v0 hc0
      cases hgv.symm.trans h5
      exact ⟨h3, h4⟩
  -- its type arguments
  have hlk' : lookup_fun (Inox.Quotient.funs R.program) (L.fn h0) =
      .Ok (.FunDef (L.fn h0) tparams xs pts ret body) := hlk
  obtain ⟨tps1, hc1, hl1, hr1⟩ : ∃ tps1,
      fcall (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program n0 (L.fn h0) tps1 tenv vs = .Ok v0 ∧
        tparams.length = tps1.length ∧ O.resolve_all tenv tps1 = (L.θs.lookup h0).getD [] := by
    cases ho : L.θs.lookup h0 with
    | none =>
      rw [ho] at c5
      obtain rfl : tparams = [] := by simpa using c5
      exact ⟨[], (fcall_noTparams hlk' _ _ _ _).symm.trans hc0, rfl, by rw [hO.resolve_all]; rfl⟩
    | some θ =>
      have h1 := hθ0 θ ho
      have h2 := h1.1
      rw [ho] at c5
      refine ⟨tps, hc0, ?_, tysAt_resolve hO hT0 h1⟩
      simpa [← h2] using c5
  generalize hΘ : tparams.zip ((L.θs.lookup h0).getD []) = Θ at *
  have hTy : ∀ bs, TyOk O Θ (.Env (bind_types tparams tps1 tenv) bs) := fun bs => hΘ ▸ tyOk_bind hO hr1
  have hlv := vks_length hvk
  obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok (ids := xs) (vs := vs) (c6.trans hlv.2)
  -- the representations that are read
  have hrs := fun rd (h : rd ∈ rds) =>
    builtReads_spec c6 (hrds ▸ h : rd ∈ builtReads R r L Q es W _ _ body xs ks _)
  -- the parameters in the query
  obtain ⟨bsp, hbsp, hEp⟩ := envOk_args (G := linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O))
    (O := O) (Q := linkProgram R r L) (tys := bind_types tparams tps1 tenv) (List.nodup_append.mp c8).2.1
    c6 (by simpa using c7) hv hvk hbs
  -- the body in the input
  have hf : Inox.Encoded.FunIn (L.fn h0) tparams xs body R.program := by
    revert hlk'
    cases R.program
    exact fun h => ⟨_, _, h⟩
  obtain ⟨-, bs1, hbs1, hbody⟩ := fcall_inv hGf hf hc1
  cases hbs1.symm.trans hbs
  have : (L.sig R).Applies (linkSrc (cmpSorts R.program) O R (R.Answers O)) := H.applies
  have : (L.sig R).Selects (linkSrc (cmpSorts R.program) O R (R.Answers O)) := H.selects
  -- what the body reads
  have hterm : ∀ rd ∈ rds, readClass R r L Q es W rd.g rd.sd = some (rd.q, rd.k) ∧
      ((rd.low = none ∧ rd.arg = pathExpr rd.x ∧ xs[rd.i]? = some rd.x.1 ∧ ∃ s, ks[rd.i]? = some (.data s) ∧
        lowPath R L s rd.x.2 = some (rd.sd, rd.path) ∧
        ∀ s ∈ rd.x.2, (linkSrc (cmpSorts R.program) O R (R.Answers O)).sel s = none) ∨
      ∃ a', rd.low = some a' ∧ ∃ n0 va va' B',
        feval (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program n0
          (.Env (bind_types tparams tps1 tenv) bs) rd.arg = .Ok va ∧
        Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (.data rd.sd) va ∧
        VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data rd.sd) va va'
          (linkCT O (linkCd O R.program) R L) ∧
        ∀ m, B' ≤ m → feval (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) m
          (.Env [] bsp) a' = .Ok va') := by
    intro rd hrd
    obtain ⟨hq, hpt⟩ := hrs rd hrd
    refine ⟨hq, ?_⟩
    rcases hpt with ⟨hlow, harg, hx, s1, hk, hp⟩ | ⟨a', hlow, hlc, hst⟩
    · refine .inl ⟨hlow, harg, hx, s1, hk, hp, fun s2 hs2 => Inox.Quotient.sel_classGraph_none fun h => ?_⟩
      have := List.all_eq_true.mp (List.all_eq_true.mp c21' rd hrd) s2 (harg ▸ mem_callIds_pathExpr hs2)
      rw [Inox.Quotient.isRepB_iff.mpr h] at this
      simp at this
    · obtain ⟨va, hva⟩ := strictAt_ok 1000 hst hbody
      obtain ⟨f2, va', B', f3, f4⟩ := LinkLowers.expr H.lowers hO hTW H.source H.apps
        ((lowers_sound _ _).1 _ _ _ _ hlc) hEp (hTy bs) hva
      exact .inr ⟨a', hlow, _, va, va', B', hva, f2, f3, f4⟩
  refine ⟨fun rd hrd hsome => ?_, fun ms' hms' bs' hbs' => ?_⟩
  · simp only [List.mem_map] at hrd
    obtain ⟨rd, hrd, rfl⟩ := hrd
    rcases (hterm rd hrd).2 with ⟨hlow, -⟩ | ⟨a', hlow, n0, va, va', B', -, -, -, f4⟩
    · simp [hlow] at hsome
    · exact ⟨va', by simp only [ReadVal, hlow]; exact ⟨bsp, B', hbsp, f4 B' (Int.le_refl _)⟩⟩
  dsimp only at hms' hbs'
  rw [List.forall₂_map_left_iff] at hms'
  obtain ⟨ms, m1, m2, m3, m4⟩ := reads_up hO hTW hty H hW c9 hbs hv hvk hbsp hterm hms'
  have hTs := tysEqB_eq c12
  have hW1 := hty
  simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hW1
  have hres : pts.map (O.resolve (bind_types tparams tps1 tenv)) =
      ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R)) := by
    rw [← hTs]
    exact List.map_congr_left fun t ht => resolve_tyAt hO (hTy bs) (List.all_eq_true.mp c13 t ht)
  have hvE := hasE_of_hass H.typedKinds H.typedTys (fun _ h => h) c10 c10' hv
  have hargs : TypedArgs O R.program (L.fn h0) tps1 tenv vs :=
    typedArgs_of_has hW1.1.1.1.1.1.1.1.1 hO hTW hlk' hres
      (fun U hU => by simpa [InstTy] using List.all_eq_true.mp c15 U hU) c14 hbs
      (by simpa using hlv.2.symm) hvE
      (stored_of_hass (E := (typedInsts R L es).contains) (fun _ h => h) c10 c10' hv)
  -- the body with variables for the reads
  let B : Built := { fn := L.fn h0, targs := tps1, tenv, reads := rds.map fun rd => (rd.z, rd.arg, rd.g), body := named }
  obtain ⟨body1, hnamed, hsame, hbody1⟩ :
      ∃ b, readNamed R.program (rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps)) named = some b ∧
        SameBody.sameBody xs body b = true ∧ (b = body ∨ b = SameBody.norm 1000 xs body) := by
    obtain ⟨b, h1, h2⟩ := (by simpa only [Option.any_eq_true] using c19)
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h2
    exact ⟨b, h1, h2.1, h2.2.imp (exprBeq_eq _ _) (exprBeq_eq _ _)⟩
  have hap : ∀ r1 ∈ rds.map (fun rd => ((rd.z, rd.arg, rd.g), rd.tps)),
      ∀ r2 ∈ rds.map (fun rd => ((rd.z, rd.arg, rd.g), rd.tps)), occurs_free r1.1.1 r2.1.2.1 = false := by
    simp only [readsApart, List.all_eq_true, Bool.not_eq_true'] at c20
    exact c20
  have hpl : ∀ r ∈ rds.map (fun rd => ((rd.z, rd.arg, rd.g), rd.tps)), ∀ g ∈ callIds r.1.2.1,
      readFn R.program g = none ∧ ¬ Inox.Quotient.IsRep R.program g := by
    intro r1 hr1 g' hg'
    obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hr1
    have := List.all_eq_true.mp (List.all_eq_true.mp c21' rd hrd) g' hg'
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Inox.Quotient.readB_eq, Bool.not_eq_true'] at this
    exact ⟨this.1, fun h => by rw [Inox.Quotient.isRepB_iff.mpr h] at this; cases this.2⟩
  have hB := hA.builts B ⟨List.contains_iff_mem.mp c2, hrf, tparams, xs, pts, ret, body, body1, body1,
    rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps), hlk', hl1, by
      have e : O.resolve (bind_types tparams tps1 tenv) ret = _ := resolve_tyAt hO (hTy bs) c17
      show cmpT _ _ (O.resolve (bind_types tparams tps1 tenv) ret) = true
      rw [e]; exact c18,
    by simp [B], hnamed, hsame, c20, by simpa [Function.comp_def] using exprsApart_nodup c21, hpl, fun g' hg' => by
      have := List.all_eq_true.mp c22 g' hg'
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Inox.Quotient.readB_eq, Bool.not_eq_true'] at this
      exact ⟨this.1, fun h => by rw [Inox.Quotient.isRepB_iff.mpr h] at this; cases this.2⟩, hbody1, .inl rfl, by
      obtain ⟨q, hq, e⟩ := List.any_eq_true.mp c27
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨e1, e2⟩ := e
      have e2 := tysBeq_eq _ _ e2
      show (L.fn h0, O.resolve_all tenv tps1) ∈ R.instsReached
      rw [hr1, ← e1, ← e2]
      exact hq⟩
  have hmsl := m1.length_eq
  obtain ⟨bl, hbl⟩ := Inox.Bridge.bind_all_ok (ids := B.reads.map (·.1) ++ xs) (vs := ms.map (·.1) ++ vs)
    (by simp [B, hmsl, c6, hlv.2])
  obtain ⟨bm, hbm⟩ := Inox.Bridge.bind_all_ok (ids := B.reads.map (·.1) ++ xs) (vs := ms.map (·.2) ++ vs)
    (by simp [B, hmsl, c6, hlv.2])
  have hzs : B.reads.map (·.1) = rds.map (·.z) := by simp [B]
  obtain ⟨bs2, hbs2, hE⟩ := envOk_args (G := linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O))
    (O := O) (Q := linkProgram R r L) (tys := bind_types tparams tps1 tenv) c8 (by simp [c6]) (by simp [c7])
    (has_append m2 hv) (vks_append m3 hvk) (hzs ▸ hbm)
  have hbs2' : bs2 = bs' := by
    have : bind_all (rds.map (·.z) ++ s.params.map Prod.fst) (ms' ++ vs') = .Ok bs' := by
      rw [← hbs']; simp [Function.comp_def]
    rw [hbs2] at this; cases this; rfl
  subst hbs2'
  obtain ⟨w, w', m, h1, h2, h3, h4⟩ := built_lowered hO hTW H.lowers H.source H.apps hB (List.mem_singleton.mpr rfl)
    (rs := rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps)) (by simp [B]) hlk' hnamed hsame hap
    hGf hargs
    (fun u hu f hf => (no_holds H.typedKinds.eqOk hv (repKind_tuple.trans c10) f (.tuple hu hf)).elim) hbs
    (fun r1 hr1 m0 u sel hu hsel => by
      obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hr1
      obtain ⟨hq, hpt⟩ := hterm rd hrd
      obtain ⟨sel', e, b1, -, b2, b3, k', s', T, b4⟩ := readClass_spec hq
      cases Inox.Quotient.readSel_unique b1 hsel
      obtain ⟨_, _, _, _, f, _, he, -, -, h3, -⟩ := classAt_spec b2
      have key : ∀ n1 w, feval (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program n1
          (.Env (bind_types tparams tps1 tenv) bs) rd.arg = .Ok w →
          Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (.data rd.sd) w →
          ∃ l, readRep R.program sel u = .Ok l := by
        intro n1 w hw hW
        obtain ⟨x, rfl⟩ := class_value H b2 b3 hW
        have e1 := (Inox.FMono.feval_mono_all hO (le_max_left n1 m0) _ _).ok hw
        have e2 := (Inox.FMono.feval_mono_all hO (le_max_right n1 m0) _ _).ok hu
        have e3 : (Result.Ok (Value.ADTV e.1 e.2.1 [x]) : Result Value) = .Ok u := e1.symm.trans e2
        cases e3
        exact ⟨x, readRep_ctor (by rw [he]; exact h3) b4⟩
      rcases hpt with ⟨hlow, harg, hx, s1, hk, hp, hsl⟩ | ⟨a', hlow, n0, va, va', B', f1, f2, -, -⟩
      · obtain ⟨_, _, a, ha, -⟩ := Inox.Bridge.forall₂_left_of_mem hms' rd hrd
        obtain ⟨a0, ha0, hpa⟩ : ∃ a0, vs'[rd.i]? = some a0 ∧ AtPath rd.path a0 a := by
          unfold ReadVal at ha
          rw [hlow] at ha
          exact ha
        obtain ⟨u1, _, d1, d2, d3, d4⟩ := vks_get hv hvk _ _ hk
        cases d2.symm.trans ha0
        obtain ⟨u2, d5, d6, -⟩ := path_up H hp d3 d4 hpa
        refine key 0 u2 ?_ d6
        rw [harg]
        exact eval_pathExpr hsl (by rw [fevalA]; exact lookup_bind_get c9 hbs _ _ _ hx d1) d5
      · exact key n0 va f1 f2)
    (List.forall₂_map_left_iff.mpr m1) hbl hbm ((lowers_sound _ _).1 _ _ _ _ c23) hE (hTy bm) hc1
  refine ⟨m, w', h4 m (Int.le_refl _), ?_⟩
  -- both are values of the result type
  have hDO := dataOk_of_check c24
  have hv1 : HasV (dataOf r) v s.ret := (call_ty' hO hL hS hP n).1 s hs c4 [] vs' v hvs hcall
  have hw1 : HasV (dataOf r) w' s.ret := by
    obtain ⟨K, hK, hKr⟩ := (by simpa only [Option.any_eq_true] using c26)
    have hKr := tysEqB_eq hKr
    simp only [List.cons.injEq, and_true] at hKr
    rw [← hKr]
    refine ((ev hO hL hS hP.2.1 (call_ty' hO hL hS hP m)
      (infer_sound hDO (foData_of_check c24) _ _ _ _ hK)) (.Env [] bs2) w' ?_ (h4 m (Int.le_refl _))).1
    intro x T hx u hu
    obtain ⟨u1, hu1, huT⟩ := bind_lookup _ _ bs2 hbs' (by
      simp only [List.map_append]
      exact List.rel_append (by simpa [Function.comp_def] using m4) hvs) x T hx
    rw [lookup_var_det hu hu1]; exact huT
  rcases Bool.or_eq_true_iff.mp c11 with hk | hk
  · simp only [Bool.and_eq_true] at hk
    exact ((H.hyps.veq_iff hk.2 hk.1 hv0 h2 hvv h3 (qArgF_spec c25).1 (qArgF_spec c25).2 hv1 hw1).1 h1).symm
  · cases LK.eqB_eq _ _ hk
    obtain ⟨hp, rfl⟩ := hvv
    obtain ⟨hq, rfl⟩ := h3
    rw [veq_prim hO hp hq h1]

/-- The functions of `quotBuilts` have `BuiltOk`. -/
theorem quotBuilts_ok (hO : O.Sound) (hL : Inox.Extend.LogosTyping) (hTW : O.TypingWF R.program)
    (hty : quotTypesCheck R L es = true) {C : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop}
    {pc : Bool} (hA : R.QuotientsOk O C pc)
    (H : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O))
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (dataOf r) (sigsR r)
      (linkProgram R r L)) : ∀ b ∈ quotBuilts R r L Q es,
    BuiltOk (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) (dataOf r)
      (sigsR r) b := by
  intro b hb
  unfold quotBuilts at hb
  dsimp only at hb
  split at hb
  · next hW =>
    obtain ⟨g, hg, h⟩ := List.mem_filterMap.mp hb
    have hW := (Bool.and_eq_true_iff.mp hW).1
    exact builtAt_ok hO hL hTW hty hA H (fun s hs => by simpa using List.all_eq_true.mp hW s hs) hS hP
      (List.contains_iff_mem.mpr hg) h
  · cases hb

omit [FunTyping] [ByResults] in
/-- The functions of `quotBuilts` read quotients of `quotClasses`. -/
theorem quotBuilts_reads : ∀ b ∈ quotBuilts R r L Q es, ∀ rd ∈ b.reads, rd.2 ∈ quotClasses R r L Q es := by
  intro b hb rd hrd
  unfold quotBuilts at hb
  unfold quotClasses
  dsimp only at hb ⊢
  split at hb
  swap
  · cases hb
  next hW =>
  rw [ite_eq_left hW]
  obtain ⟨g, -, h⟩ := List.mem_filterMap.mp hb
  unfold builtAt at h
  dsimp only at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨rd', h1, rfl⟩ := List.mem_map.mp hrd
  obtain ⟨hq, -⟩ := builtReads_spec (by
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, c6⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
      -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
    exact c6) h1
  obtain ⟨sel, e, -, he, h2, -⟩ := readClass_spec hq
  exact List.mem_filterMap.mpr ⟨e, he, h2⟩

end

end Inox.Certify
