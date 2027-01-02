/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientConsts
public import Inox.Joined.LamFirstOrder
public import Inox.Joined.QuotSyms
public import Inox.Joined.RepLow
public import Inox.Joined.HeldRep
public import Inox.Joined.LinkModel
public import Inox.Joined.SetUnfold
public import Inox.Joined.RefParts
public import Inox.Joined.RefHolds
public import Inox.Joined.TypedCalls
public import Inox.Joined.QuantTypings
public import Inox.Joined.ElemRep
public import Inox.Joined.OwnSorts
public import Inox.Quotient.CapDeep
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The link of inputs without lambdas, with any representatives

`firstOrderCheck` accepts a link of an input whose variables are scalars, datatypes, sets, maps and
functions, and that lowers no function value but by applying the variables: each constraint of the
query is one that a constraint of the input is lowered to. A solution of the input then gives one of
the query (`firstOrder_model`), whatever graph `Gs` the constraints of the input are read with,
whatever representatives `C.rep` the values of its variables are lowered with, and whatever graph `G`
answers the functions of the query, as long as the reading of the input is right (`InputOn`), `G`
answers the dispatchers as the input applies its function values (`AppsOk`), and it answers with
values of their types the functions that no body defines. The inputs with quotients are such ones
(`QuotModel`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Extend
open Inox.Simplified (OfTy OfTys substParams)
open Inox.Encoded (FunIn)

/-- The link lowers no function values but the variables of the input and the closures of the lambdas
that it names by codes (`Link.lc`, `Link.lf`), which the dispatchers of the variables or those that the certificate
states (`Link.wa`) apply, or the dispatchers of the results of the applications of curried variables
(`Link.ψr`), no merges of maps, no operations on floating-point numbers, no
typing symbols. Its typing functions (`Link.typFns`) are those that `typFnsQuotCheck` accepts. It may lower constant maps (`Link.cs`),
and name the functions that say where applications fail (`Link.nf`). -/
def Link.firstOrder (L : Link) : Bool :=
  L.invSorts.isEmpty && L.gt.isEmpty && L.gf.isEmpty &&
  L.lm.isEmpty && L.tys.isEmpty &&
  L.fps.isEmpty && L.qf.isEmpty &&
  L.fnT.isEmpty && L.tysD.isEmpty && (!L.qt && (L.jf.isEmpty && !L.looseLets))

theorem Link.utypOf_nil {L : Link} (h : L.tys = []) (R : InputRead) (f : Id) : L.utypOf R f = none := by
  simp only [Link.utypOf, h, List.findSome?_nil]
  split
  · split <;> rfl
  · rfl

theorem Link.restypOf_nil {L : Link} (h : L.tys = []) (R : InputRead) (f t : Id) : L.restypOf R f t = false := by
  simp only [Link.restypOf, Link.restypOfAux, h, List.find?_nil]
  split
  · next h => cases h
  · rfl

theorem Link.sig_firstOrder {L : Link} (h : L.firstOrder = true) (R : InputRead)
    (hq : (L.sig R).hasQuots = true) :
    ApplyLams (L.sig R) := by
  simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hinvS, -⟩, hgf⟩, -⟩, htys⟩,
    hfps⟩, hqf⟩, -⟩, htyD⟩, -, -, hll⟩ := h
  exact {
    tenv := rfl
    utyp := fun f θ => by simp [Link.sig, Link.utypOf_nil htys]
    restyp := fun f θ t => by simp [Link.sig, Link.restypOf_nil htys]
    gfuns := fun f => by simp [Link.sig, hgf]
    valKinds := fun t => by
      simp [Link.sig, Link.valKindsOf, htys]
    apptyp := fun g t => by
      simp [Link.sig, Link.apptypOf, htys]
    fps := fun g => by simp [Link.sig, hfps]
    tysI := fun t => by simp [Link.sig, htys, tysKept]
    typs := fun t => by simp [Link.sig, Link.tysAll, htys, htyD]
    qfn := fun T => by simp [Link.sig, Link.qfn, Link.qfTy, hqf]
    invSorts := by simp [Link.sig, hinvS]
    noLoose := by simpa [Link.sig] using hll
    quots := hq }

/-- What `PerLink` asks of a link whose function values the classes tell apart where they are different,
which quantifies over no function values. -/
theorem Link.perLink_firstOrder [ByResults] (off : ¬ByResults.on) (hful : ByResults.fulls = []) {O : Oracle} {R : InputRead} {L : Link}
    (h : L.firstOrder = true) : PerLink O R L := by
  simp only [Link.firstOrder, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact {
    res := fun h => absurd h off
    app := fun h => absurd h off
    looses := fun h => absurd h off
    cap := fun h => absurd h off
    var := fun h => absurd h off
    tot := fun h => absurd h off
    quant := fun hq => by rw [h.2.1] at hq; cases hq
    mono := fun h => absurd h off
    qtOn := fun h => absurd h off
    full := fun T _ hT => by simp [ByResults.full, hful] at hT
    junk := fun T hT => by
      have hqf := h.1.1.1.2
      simp only [List.isEmpty_iff] at hqf
      simp [Link.qfTy, hqf] at hT
    jq := fun T hT => by
      have hj := h.2.2.1
      simp only [List.isEmpty_iff] at hj
      simp [Link.jfTy, hj] at hT }

/-- The dispatchers of such a link are those of the variables of the input, those of the results of the
applications of its curried variables (`Link.ψr`), whose function values are of the type of the results of
the type of the variable, and those that the certificate states (`Link.wa`). -/
theorem Link.apps_firstOrder {L : Link} (h : L.firstOrder = true) {R : InputRead} {g : Id}
    {p : List LK × LK} (hg : (L.sig R).apps g = some p) :
    (∃ x, (x, g) ∈ L.ψ) ∨ (∃ x T0 T, L.ψ.find? (·.2 == g) = none ∧ L.ψr.find? (·.2 == g) = some (x, g) ∧
      L.xTy R x = some T0 ∧ resTyOf T0 = some T ∧ L.appTy R g = some T) ∨ ∃ T, (g, T) ∈ L.wa := by
  simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hgt⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨-, hg⟩ := sig_apps_inv hg
  obtain ⟨T, hT, -⟩ := Option.bind_eq_some_iff.mp hg
  rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨hψ, x, T0, hf, hx, hr⟩ | ⟨-, -, hgl⟩ | ⟨-, -, -, hwl⟩
  · have h1 := List.mem_of_find?_eq_some hf
    exact .inl ⟨x, h1⟩
  · exact .inr (.inl ⟨x, T0, T, hψ, hf, hx, hr, hT⟩)
  · rw [hgt] at hgl; cases hgl
  · exact .inr (.inr ⟨T, Inox.Lowered.mem_of_lookup hwl⟩)

/-- The dispatchers of the link: those of the variables of the input, those of the results of the
applications of its curried variables, and those that the certificate states. -/
def Link.disps (L : Link) : List Id := L.ψ.map Prod.snd ++ L.ψr.map Prod.snd ++ L.wa.map Prod.fst

theorem Link.mem_disps {L : Link} {g : Id} (h : g ∈ L.ψ.map Prod.snd ++ L.wa.map Prod.fst) : g ∈ L.disps := by
  simp only [Link.disps, List.mem_append] at h ⊢
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inr h

/-- The dispatchers of such a link, as a list. -/
theorem Link.apps_disp {L : Link} (h : L.firstOrder = true) {R : InputRead} {g : Id}
    {p : List LK × LK} (hg : (L.sig R).apps g = some p) : g ∈ L.disps := by
  simp only [Link.disps, List.mem_append, List.mem_map]
  rcases L.apps_firstOrder h hg with ⟨x, hx⟩ | ⟨x, -, -, -, hf, -⟩ | ⟨T, hx⟩
  · exact .inl (.inl ⟨_, hx, rfl⟩)
  · exact .inl (.inr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩)
  · exact .inr ⟨_, hx, rfl⟩

/-- The expressions of `boolQ` are of the type of the Booleans. -/
theorem boolQ_tyE {D : List Data} {Sq : List Sig} {Γ : List (Id × Ty)} :
    ∀ {e : Expr}, Inox.Bridge.boolQ e = true → tyE D Sq Γ e = .BooleanType
  | e, h => by
    cases e with
    | IfExpr _ a _ => simp only [Inox.Bridge.boolQ] at h; simp only [tyE]; exact boolQ_tyE h
    | Assume _ b => simp only [Inox.Bridge.boolQ] at h; simp only [tyE]; exact boolQ_tyE h
    | PropAssume _ b => simp only [Inox.Bridge.boolQ] at h; simp only [tyE]; exact boolQ_tyE h
    | _ => simp_all [Inox.Bridge.boolQ, tyE]

/-- The functions that no equation defines are marked to never get stuck where `r` names them. -/
theorem freeSigs_safe {r : TermSteps} {s : Sig} (hs : s ∈ freeSigs r) (h : s.safe = true) : s.name ∈ r.safe := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hs
    simpa [markSig] using h
  · obtain ⟨g, -, hg⟩ := noValSigs_spec hs
    rw [hg] at h; cases h

/-- Whether `g` is a class function of the quotients of the link, which the graph of the query answers and
which never gets stuck (`Inox.Lowered.absBy_ns`) unless it is one of `Link.partFn`. -/
def Link.absFn (L : Link) (g : Id) : Bool :=
  match L.quots with
  | some Q => Q.abs.any (·.2.2 == g)
  | none => false

/-- Whether `g` is a class function that gets stuck where the invariant of the sort fails (`Quots.part`). -/
def Link.partFn (L : Link) (g : Id) : Bool :=
  match L.quots with
  | some Q => Q.abs.any fun e => e.2.2 == g && Q.part.contains e.1
  | none => false

/-- The variables of the query. -/
abbrev queryVars (r : TermSteps) : List (Id × Ty) :=
  varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query

/-- The variables of `e`, within `n` levels. -/
def varsIn : Nat → Expr → List Id
  | 0, _ => []
  | _ + 1, .Variable y => [y]
  | n + 1, .FunctionInvocation _ _ es => es.flatMap (varsIn n)
  | n + 1, e => ((Inox.Halts.subs e).getD []).flatMap (varsIn n)

/-- The unfolded typings of sets anywhere in `e`, within `n` levels, that only name the variables of the
element and of the rest, `(ite (= q ∅) true b)`, as those that are premises. The types of the variables say
which is which. -/
def premSets (D : List Data) (Γ : List (Id × Ty)) : Nat → Expr → List (Expr × Id × Id)
  | 0, _ => []
  | n + 1, e => (match e with
    | .IfExpr (.Equals q (.FiniteSet [] _)) (.BooleanLiteral true) b => match varPart D Γ [] q with
      | some (.SetType A) =>
        let ofTy (T : Ty) := (varsIn 100 b).find? fun y => (Γ.lookup y).any fun U => tysEqB [U] [T]
        match ofTy A, ofTy (.SetType A) with
        | some x, some rest => [(q, x, rest)]
        | _, _ => []
      | _ => []
    | _ => []) ++ ((Inox.Halts.subs e).getD []).flatMap (premSets D Γ n)

/-- The parts of the sets whose typings the query unfolds. -/
def setPartsR (r : TermSteps) : List (Expr × Id × Id) :=
  let qs := queryOf r.tuples (appIds r) r.query
  let ts := setPartsOf qs
  (qs.flatMap (premSets (dataOf r) (queryVars r) 100)).foldl (fun ts t =>
    if ts.any fun t' => t'.2.1 == t.2.1 || t'.2.2 == t.2.2 then ts else ts ++ [t]) ts

/-- The variables of the query but those of the elements and of the rests of sets whose typings it
unfolds. -/
def coreVars (r : TermSteps) : List (Id × Ty) :=
  (queryVars r).filter fun p => !(setPartsR r).any fun t => p.1 == t.2.1 || p.1 == t.2.2

/-- The function `g` states an invariant of the parts of the type `T` of the variable `y` of the query. -/
def quotInv (L : Link) (g y : Id) (T : Ty) : Bool :=
  L.quots.any fun Q => Q.invs.any fun (g', y', d) => g' == g && y' == y && tysEqB [T] [.ADTType d []]

/-- The variable `y` of the query is one that the link matches with a variable of the input. -/
def matchedVar (R : InputRead) (L : Link) (y : Id) : Bool :=
  R.vars.any fun (x, _) => match L.ctx R x with
    | some (.Variable y', _) => y' == y
    | _ => false

/-- The datatype of the query that the constructors of the instance `s` are lowered to. -/
def quotData (D : List Data) (L : Link) (s : Id) : Id :=
  match L.κ.find? (·.1.2 == s) with
  | some (_, c') => match findCtor D c' with
    | some (d, _) => d.name
    | none => s
  | none => match findCtor D s with
    | some (d, _) => d.name
    | none => s

/-- The variables of the query that are ones of the input of a quotient, whose kind `xq` accepts, with the class
function of the quotient: what a value of the quotient is lowered to is its own class. -/
def quotOwn (R : InputRead) (r : TermSteps) (L : Link) (xq : LK → Bool) : List (Id × Id) :=
  match L.quots with
  | none => []
  | some Q => Q.abs.flatMap fun (c, θ, g) => match L.ctorKinds R c θ, L.ctorAt R c θ, sort_equality R.program c with
    | some (s, [_]), some c', some _ =>
      let d := quotData (dataOf r) L s
      if Q.absAt c θ == some g && xq (.data s) && qArg (foDatas (dataOf r)) (.ADTType d []) &&
          eqTyCheck (dataOf r) (.ADTType d []) &&
          (dataOf r).all (fun d' => d'.name != d || d'.ctors.all (·.1 == c')) then
        R.vars.filterMap fun (x, _) => match L.ctx R x with
          | some (.Variable y, .data s') =>
            if s' == s && ((queryVars r).lookup y).any (fun T => tysEqB [T] [.ADTType d []]) then some (y, g) else none
          | _ => none
      else []
    | _, _, _ => []

/-- The expression `e`, of the kind `k` and the type `T`, or where it is a tuple, its components, with those of these
`n` deep, each with its kind and its type. -/
def tupParts : Nat → Expr → LK → Ty → List (Expr × LK × Ty)
  | n + 1, e, .tuple ks, .TupleType Ts => (ks.zip Ts).zipIdx.flatMap fun ((k, T), i) =>
    tupParts n (.TupleSelect e (i + 1)) k T
  | _, e, k, T => [(e, k, T)]

/-- The variables of `quotOwn` and the components of the tuples that variables of the input are, of a kind of a
quotient that `xq` accepts, with the class function of the quotient: what a value of the quotient is lowered to is its own class. -/
def quotOwnParts (R : InputRead) (r : TermSteps) (L : Link) (xq : LK → Bool) : List (Expr × Id) :=
  match L.quots with
  | none => []
  | some Q => Q.abs.flatMap fun (c, θ, g) => match L.ctorKinds R c θ, L.ctorAt R c θ, sort_equality R.program c with
    | some (s, [_]), some c', some _ =>
      let d := quotData (dataOf r) L s
      if Q.absAt c θ == some g && xq (.data s) && qArg (foDatas (dataOf r)) (.ADTType d []) &&
          eqTyCheck (dataOf r) (.ADTType d []) &&
          (dataOf r).all (fun d' => d'.name != d || d'.ctors.all (·.1 == c')) then
        R.vars.flatMap fun (x, _) => match L.ctx R x with
          | some (.Variable y, k) => match (queryVars r).lookup y with
            | some T => (tupParts 10 (.Variable y) k T).filterMap fun (a, k', T') => match k' with
              | .data s' => if s' == s && tysEqB [T'] [.ADTType d []] then some (a, g) else none
              | _ => none
            | none => []
          | _ => []
      else []
    | _, _, _ => []

/-- The Boolean variables of the query that nothing gives a value and that its model makes true: they are
matched with no variable of the input, and the query doesn't have their negations (`negated`). The query has
such a variable for whether a type parameter has a value. -/
def trueVars (r : TermSteps) (L : Link) : List Id :=
  ((coreVars r).map Prod.fst).filter fun y => L.pre y == none &&
    ((queryVars r).lookup y matches some .BooleanType) &&
    !negated (queryOf r.tuples (appIds r) r.query) y

/-- The variable of the input, with its type, that the link matches with the variable `y` of the query. -/
def refVar (R : InputRead) (L : Link) (y : Id) : Option (Id × Ty) :=
  R.vars.find? fun (x, _) => match L.ctx R x with
    | some (.Variable y', _) => y' == y
    | _ => false

/-- The type of the variable of the input that the link matches with the variable `y` of the query. -/
def refTyOf (R : InputRead) (L : Link) (y : Id) : Option Ty :=
  (refVar R L y).map fun (x, Tx) => R.tyOf x Tx

/-- The predicates that the constraints of the input state of the part `a` of the variable of the input that
the link matches with the variable `y` of the query (`consPreds`). -/
def quotCons (R : InputRead) (L : Link) (y : Id) (a : Expr) : List (Id × Expr) :=
  match refVar R L y with
  | some (x, _) => consPreds R.query x a
  | none => []

/-- The element that `find?` gives of a list of pairs, by a predicate of their first components, is the
one that `lookup` gives its first component. -/
theorem lookup_of_find? {β : Type} {P : Id × β → Bool} (hP : ∀ a b b', P (a, b) = P (a, b')) :
    ∀ {l : List (Id × β)} {a : Id} {b : β}, l.find? P = some (a, b) → l.lookup a = some b
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    have ht := List.find?_some h
    rw [List.find?_cons] at h
    split at h
    · cases h
      simp
    · next hn =>
      by_cases ha : a = a'
      · subst ha
        rw [hP a b b'] at ht
        exact absurd ht (by simpa using hn)
      · have hb : (a == a') = false := by simpa using ha
        rw [List.lookup_cons, hb]
        exact lookup_of_find? hP h

/-- The datatypes of the input that the link lowers along `μ`, whose fields `quotRef` reads the refinements of. -/
def refOk (L : Link) (T : Ty) : Bool := L.μ.any fun p => Inox.Lowered.tyEq 100 (unRich p.1) T

/-- The variables of the query that the link matches with variables of the input, where the query unfolds
the typings of these, or of their parts, that are sets. -/
def coreSets (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  ((coreVars r).map Prod.fst).filter fun y => (setPartsR r).any (partRoot ·.1 == some y) &&
    R.vars.any fun (x, _) => match L.ctx R x with
      | some (.Variable y', _) => y' == y
      | _ => false

/-- The type `A` of the query is one of values whose equality is that of their SMT values, without
refinements, and that has one. -/
def setElTy (R : InputRead) (r : TermSteps) (L : Link) (A : Ty) : Bool :=
  let S := plainDatas (dataOf r)
  plainQField S A && foInB S A && qTyB (dataOf r) A && plainFields (dataOf r) (L.refinements R) S &&
    inhabited false (pCs (linkProgram R r L)) (pSs (linkProgram R r L)) 20 A

/-- Whether the constraint `q'` of the query is a Boolean variable of the solver, the negation of one, or a
variable equal to itself, by which the query names a variable that its constraints don't mention, or
`true ∨ …`, by which the solver marks the lambdas it makes: these the values of the variables make true whatever
the input (`litOk`). -/
def solverLit (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  (match q' with
    | .Variable y | .Not (.Variable y) => (coreVars r).any (·.1 == y)
    | .Equals (.Variable _) (.Variable _) => (inferQ (dataOf r) (sigsR r) (queryVars r) q').isSome
    | .Or (.BooleanLiteral true :: _) => true
    | _ => false) &&
  litOk L [] (queryVars r) (queryOf r.tuples (appIds r) r.query) q'

/-- The kinds of `xq` but those of closures and of sets: the kinds at which an extensional
equality of the input may be lowered to an equality of the query (`fkQ`). -/
def xqOk (xq : LK → Bool) (k : LK) : Bool :=
  xq k && !(k matches .fn _ _) && !(k matches .mset _ _)

/-- The operand `a` of an extensional equality is lowered to `a'` at the kind `k`, one of `xqOk`. -/
def fkQ (S : LSig) (xq : LK → Bool) (Γ : Id → Option (Expr × LK)) (a a' : Expr) (k : LK) : Bool :=
  xqOk xq k && lowersCheck S 1000 Γ a a' k

/-- The datatypes of the query that `M` matches with sorts of the input: those of the quantifiers that
`holdsQ` lowers. -/
def matched (M : List (Id × List Ty × Id)) (s : Id) : Bool := M.any (·.2.2 == s)

/-- The datatypes that quantifiers of the query may be over: those of `M`, and those that the values of the
type parameters of the input are wrapped in, whose typing is well-founded. -/
def quantData (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id)) (s : Id) : Bool :=
  matched M s || (L.τs.any (·.2 == s) || L.typFns.any (·.2.2 == s)) && qdOf R r L s

/-- Whether `M` matches each datatype of the query with one sort of the input, and the typing of its
values is well-founded. -/
def matchOk (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id)) : Bool :=
  M.all fun m => qdOf R r L m.2.2 && M.all fun m' =>
    m.2.2 != m'.2.2 || m.1 == m'.1 && tysEqB m.2.1 m'.2.1

/-- Whether the Boolean expression `e` of the input is lowered to `e'`, which holds where `e` does
(`holdsCheck`, without typings, witnesses or guards of quantifiers), with quantifiers over the sorts of `M`
and over type parameters as ones over their datatypes (`quantData`), and values of comparable types
equal to themselves where no equality is a proposition (`noPropEqs`). -/
def holdsQ (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id)) (Γ : Id → Option (Expr × LK)) (e e' : Expr) : Bool :=
  holdsCheck (L.sig R) (fun _ => false) (selfNx (noPropEqs R)) R.sorted (quantData R r L M) (fun _ _ _ _ => false) M Γ [] {} [] []
    1000 e e'

/-- The parts of a constraint of the input that hold where it does: itself and, of a conjunction, its
conjuncts. -/
def finalParts : Expr → List Expr
  | .And es => .And es :: es
  | q => [q]

/-- The atom `c` of a typing of the query is one that a part of a constraint of the input (`finalParts`) holds
as (`holdsQ`), such as a refinement of a variable of the input that the input reads as a constraint. -/
def holdsAtom (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id)) (c : Expr) : Bool :=
  R.final.any fun q => (finalParts q).any fun e => holdsQ R r L M (L.ctx R) e c

/-- The atom `c` of a typing of the query, where `K` holds, is what the refinement of the type of the input at
a part of a variable that the link matches with one of the query is lowered to where it holds (`holdsQ`): the
predicate at the part of the input, where the parts selected from are of the constructors of the selections,
as the atom where those of the query are, which `K` says. -/
def refHold (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id)) (K : List (Expr × Id))
    (c : Expr) : Bool :=
  match firstPart c with
  | some a => match partRoot a with
    | some y => match refVar R L y with
      | some (x, Tx) =>
        match inPartOf (fun y => (refVar R L y).map Prod.fst) L.κ R.ctors (L.sig R).quotf (dataOf r) a with
        | some (ai, gs) => match inTyAt R.ctors R.sorts L.κ (refOk L) (plainOk R) (dataOf r) (R.tyOf x Tx) a with
          | some (.RefinementType z _ p) => pureIn [z] p && truthOk (L.sig R) p && refBool p &&
              (gs.all fun g => K.any fun q => Inox.Lowered.exprEq 1000 q.1 g.2.2.1 && q.2 == g.2.2.2) &&
              holdsQ R r L M (L.ctx R) (guardIn gs (.Let z ai p)) (guardQ gs c)
          | _ => false
        | none => false
      | none => false
    | none => false
  | none => false

/-- The atom `c` of a typing of the query, within the unfoldings `ns` of sets, is the refinement of the elements of
a set variable of the input, at the variable of the element of one of the unfoldings: the set of the unfoldings
of its rest is the variable of the query that the link matches with it, and the predicate of the refinement holds
as `c` where its variable is lowered to the element (`holdsQ`). -/
def refSetHold (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id))
    (ns : List (Expr × Id × Id)) (c : Expr) : Bool :=
  ns.any fun t => match setRootOf ns 100 t.1 with
    | .Variable y => match refVar R L y with
      | some (x, Tx) => match R.tyOf x Tx, L.ctx R x with
        | .SetType (.RefinementType z _ p), some (.Variable y', .mset _ ke) =>
          y' == y && pureIn [z] p && truthOk (L.sig R) p && refBool p &&
            holdsQ R r L M (fun w => if w = z then some (.Variable t.2.1, ke) else L.ctx R w) p c
        | _, _ => false
      | none => false
    | _ => false

/-- The atoms of the typings of the query that are the refinements of the types of the input at parts of
the variables that the link matches with variables of the input (`refAtom`, `refHold`) or at the elements of
their sets (`refSetHold`), or that constraints of the input hold as (`holdsAtom`). -/
def quotRef (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id)) :
    List (Expr × Id) → List (Expr × Id × Id) → Expr → Bool := fun K ns c =>
  refAtom R.ctors R.sorts L.κ (refOk L) (plainOk R) (dataOf r) (quotCons R L) (queryVars r) (refTyOf R L) K c ||
    holdsAtom R r L M c || refHold R r L M K c || refSetHold R r L M ns c

/-- The type and the kind of the values of the input that are lowered to `e`, a variable of the query that the link
matches with one of the input, or a component of a tuple in one. -/
def symPart (R : InputRead) (L : Link) : Expr → Option (Ty × LK)
  | .Variable y => R.vars.findSome? fun (x, _) => match L.ctx R x, R.vars.lookup x with
    | some (.Variable y', k), some T => if y' == y then some (R.tyOf x T, k) else none
    | _, _ => none
  | .TupleSelect a i => match symPart R L a with
    | some (.TupleType Ts, .tuple ks) => if 1 ≤ i then match Ts[(i - 1).toNat]?, ks[(i - 1).toNat]? with
        | some T, some k => some (T, k)
        | _, _ => none
      else none
    | _ => none
  | _ => none

/-- `e` is the call of a typing symbol of the link (`Link.typSyms`) at what a value of its type is lowered to, so that
it holds. -/
def heldSym (R : InputRead) (L : Link) : Expr → Bool
  | .FunctionInvocation g [] [a] => (symPart R L a).any fun (T, k) => closedIn 100 [] T &&
      L.typSyms.any fun (T', k', g', _) => g' == g && tyEq 100 T' T && k'.eqB k
  | _ => false

/-- `e` without the assumption `true` that it has. -/
def assumeTrue : Expr → Expr
  | .Assume (.BooleanLiteral true) b => b
  | e => e

theorem assumeTrue_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} (e : Expr) :
    fevalA A G O P m env (assumeTrue e) = fevalA A G O P m env e := by
  unfold assumeTrue
  split
  · simp [fevalA, feval_boolA]
  · rfl

/-- `e` with `true` for the typings of `heldSym` in it, outside of binders, `n` deep, and without the assumptions
that are such. -/
def trueSyms (R : InputRead) (L : Link) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => if heldSym R L e then .BooleanLiteral true else assumeTrue (mapParts (trueSyms R L n) e)

/-- `trueSyms` keeps the value of an expression where the calls of `heldSym` hold. -/
theorem trueSyms_eval {R : InputRead} {L : Link} {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    (h : ∀ e, heldSym R L e = true → fevalA A G O P m env e = .Ok (.BoolV true)) :
    ∀ (n : Nat) (e : Expr), fevalA A G O P m env (trueSyms R L n e) = fevalA A G O P m env e
  | 0, _ => rfl
  | n + 1, e => by
    unfold trueSyms
    split
    · next he => rw [h e he, fevalA]
    · exact (assumeTrue_eval _).trans (mapParts_eval (trueSyms_eval h n) e)

/-- `c` may say that a value is what a function gives for it, as that a value of a quotient is its own class. -/
def ownEq : Expr → Bool
  | .Equals _ (.FunctionInvocation _ [] [_]) => true
  | _ => false

/-- The implication of `b` by each of the premises `cs` in turn. -/
def impAll (cs : List Expr) (b : Expr) : Expr := cs.foldr .Implies b

/-- `e` with each conjunct as a premise of its own in the premises that have one of `ownEq`, `n` deep, outside of
binders: the typing of a variable of a quotient whose sort has an invariant says both that its value is its own class and
that the invariant holds of it. -/
def splitPrems : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .Implies (.And cs) b =>
    if !cs.isEmpty && cs.any ownEq then impAll cs (splitPrems n b) else .Implies (.And cs) (splitPrems n b)
  | n + 1, e => mapParts (splitPrems n) e

theorem impAll_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ (cs : List Expr) (b : Expr), cs ≠ [] →
      fevalA A G O P m env (impAll cs b) = fevalA A G O P m env (.Implies (.And cs) b)
  | [], _, h => absurd rfl h
  | [c], b, _ => by
    simp only [impAll, List.foldr, fevalA, feval_boolA, feval_andA]
    cases fevalA A G O P m env c with
    | Ok v =>
      cases v
      case BoolV x => cases x <;> rfl
      all_goals rfl
    | Stuck => rfl
    | OutOfFuel => rfl
  | c :: c' :: cs, b, _ => by
    have ih := impAll_eval (A := A) (G := G) (O := O) (P := P) (m := m) (env := env) (c' :: cs) b (by simp)
    have hand : feval_andA A G O P m env (c :: c' :: cs) = match feval_boolA A G O P m env c with
        | .Ok x => if x = true then feval_andA A G O P m env (c' :: cs) else .Ok (.BoolV false)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel := by
      rw [feval_andA]; simp only [dite_eq_ite]; rfl
    rw [show impAll (c :: c' :: cs) b = .Implies c (impAll (c' :: cs) b) from rfl]
    simp only [fevalA, feval_boolA] at ih hand ⊢
    rw [ih, hand]
    cases fevalA A G O P m env c with
    | Ok v =>
      cases v
      case BoolV x =>
        cases x
        · rfl
        · simp only [ite_true, dite_true]
          cases feval_andA A G O P m env (c' :: cs) with
          | Ok w =>
            cases w
            case BoolV y =>
              cases y
              · rfl
              · simp only [dite_true]
                cases fevalA A G O P m env b with
                | Ok u => cases u <;> rfl
                | Stuck => rfl
                | OutOfFuel => rfl
            all_goals rfl
          | Stuck => rfl
          | OutOfFuel => rfl
      all_goals rfl
    | Stuck => rfl
    | OutOfFuel => rfl

/-- `splitPrems` keeps the value of an expression. -/
theorem splitPrems_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ (n : Nat) (e : Expr), fevalA A G O P m env (splitPrems n e) = fevalA A G O P m env e
  | 0, _ => rfl
  | n + 1, e => by
    unfold splitPrems
    split
    · cases ‹_ = 0›
    · next k cs b hk =>
      cases hk
      have hb : fevalA A G O P m env (.Implies (.And cs) (splitPrems n b)) = fevalA A G O P m env (.Implies (.And cs) b) := by
        simp only [fevalA, feval_boolA, splitPrems_eval n b]
      split
      · next hc =>
        rw [impAll_eval cs _ (by rintro rfl; simp at hc)]
        exact hb
      · exact hb
    · next k' _ hk =>
      cases (Nat.succ.inj ‹n + 1 = _›)
      exact mapParts_eval (splitPrems_eval n) _

/-- The constraint `q'` of the query without the typings that it assumes, of its variables and of the
applications in it, also in the bodies of its quantifiers (`dropLead`) and as premises (`dropPrems`), without the premises that such a variable of `trueVars` is, and without the premises that variables of quotients are their own classes. -/
def dropTyp (R : InputRead) (r : TermSteps) (L : Link) (xq : LK → Bool) (M : List (Id × List Ty × Id)) (q' : Expr) :
    Expr :=
  dropCalls (dataOf r) (queryVars r) (typingSyms r L) (quotOwnParts R r L xq) (trueVars r L) 100
    (dropPrems (dataOf r) (queryVars r) (typingSyms r L) (quotInv L) (setPartsR r)
      (dropTypings (dataOf r) (queryVars r) (typingSyms r L) (quotInv L) (quotRef R r L M) (setPartsR r)
        (dropLead (typingSyms r L) 100 ((queryVars r).map Prod.fst) (trueSyms R L 100 (splitPrems 100 q')))))

/-- Whether the proposition `q` of the input is lowered to `q'` (`plowP`): its Boolean expressions as
`holdsQ` says where they hold and as `lowersCheck` says where they don't, and its extensional
equalities of values of the kinds of `xq` as equalities of the lowered values (`fkQ`). -/
def quotPlow (R : InputRead) (r : TermSteps) (L : Link) (xq : LK → Bool) (M : List (Id × List Ty × Id)) (q q' : Expr) : Bool :=
  plowP (L.sig R) PCtx.plain (holdsQ R r L M) (fun Γ e e' => lowersCheck (L.sig R) 1000 Γ e e' .prim)
    (fun _ => false) (fun _ => false) (fkQ (L.sig R) xq) (fkQ (L.sig R) xq) 1000 (L.ctx R) q q'

/-- Whether the constraint `q'` of the query is one that a constraint of the input is lowered to, but
for the typings that it assumes, or an assumption of a Boolean variable of the solver. A proposition
of the input may be lowered to it (`quotPlow`), where it has no equality of function values and its
value follows from those of its parts (`evalShape`). -/
def firstOrderArm (R : InputRead) (r : TermSteps) (L : Link) (xq : LK → Bool) (M : List (Id × List Ty × Id))
    (q' : Expr) : Bool :=
  solverLit r L q' || (R.final.any fun q => holdsQ R r L M (L.ctx R) q
    (lamSub L (dropTyp R r L xq M q'))) ||
  !hasFnEq (dataOf r) (sigsR r) (queryVars r) (dropTyp R r L xq M q') && evalShape true (dropTyp R r L xq M q') &&
    R.final.any fun q => quotPlow R r L xq M q (dropTyp R r L xq M q')

/-- The constructors have no fields of function types. -/
def noFnFields (cs : List Constructor) : Bool :=
  cs.all fun | .Constructor _ _ fs => fs.all fun | .Param _ T => !isArrow T

/-- No value of a parameter of a quantifier that fails is one of a variable of the query. -/
def noAdtWits (R : InputRead) (L : Link) : Bool :=
  R.final.all fun q => (conjNegs 1000 q).all fun
    | .Forall ps _ => (keysOf (L.wits R) L.ω ps ++ moreKeys (L.wits R) L.ω ps).isEmpty
    | _ => true

mutual
/-- The type is a scalar one, one of datatypes, or one of tuples of such types. -/
def plainTupTy : Ty → Bool
  | .TupleType Ts => plainTupTys Ts
  | T => isPrimTy T || isDataTy T
/-- `plainTupTy` of each type. -/
def plainTupTys : List Ty → Bool
  | [] => true
  | T :: Ts => plainTupTy T && plainTupTys Ts
end

/-- The type is one of tuples, at any nesting, of scalars and datatypes. -/
def isPlainTup : Ty → Bool
  | .TupleType Ts => plainTupTys Ts
  | _ => false

mutual
/-- The type is one of `plainTupTy`, one of sets or maps, or one of tuples of such types. -/
def collTupTy : Ty → Bool
  | .TupleType Ts => collTupTys Ts
  | T => isPrimTy T || isDataTy T || isSetMapTy T
/-- `collTupTy` of each type. -/
def collTupTys : List Ty → Bool
  | [] => true
  | T :: Ts => collTupTy T && collTupTys Ts
end

/-- The type is one of tuples, at any nesting, of scalars, datatypes, sets and maps. -/
def isCollTup : Ty → Bool
  | .TupleType Ts => collTupTys Ts
  | _ => false

/-- The type is one of scalars, a datatype, one of sets or maps, one of tuples of these, or one whose values the
query reads as others (`isConvTy`). -/
def isFoTy (T : Ty) : Bool := isPrimTy T || isDataTy T || isSetMapTy T || isCollTup T || isConvTy T

mutual
theorem collTupTy_of_plain : ∀ {T : Ty}, plainTupTy T = true → collTupTy T = true
  | .TupleType _, h => by simp only [plainTupTy] at h; simp only [collTupTy]; exact collTupTys_of_plain h
  | .FunctionType _ _, h | .PiType _ _, h | .SetType _, h | .MapType _ _, h | .BagType _, h
  | .RefinementType _ _ _, h | .SigmaType _ _, h | .PropType, h | .UnitType, h | .CharType, h | .FPType _ _, h
  | .RoundingModeType, h | .IntegerType, h | .BooleanType, h | .RealType, h | .BVType _ _, h | .StringType, h
  | .ADTType _ _, h | .TypeParameter _, h => by
    simp only [plainTupTy] at h
    simp only [collTupTy, h, Bool.true_or]
theorem collTupTys_of_plain : ∀ {Ts : List Ty}, plainTupTys Ts = true → collTupTys Ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [plainTupTys, Bool.and_eq_true] at h
    simp only [collTupTys, collTupTy_of_plain h.1, collTupTys_of_plain h.2, Bool.and_self]
end

/-- The values of the components of a tuple are lowered to values of the types of the query where each value is. -/
theorem lowAs_of_low {rep : Id → List Ty → List Value → List Value} {cs : List Constructor} {ss : List ADTSort}
    {D : List Data} {cd : Ty → Value → Int} {Kc : Id → List Ty → Option Id} {τ τs : List (Id × Id)} {M : List (Ty × Id)}
    {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id} {TI TQ : Value → Ty → Prop}
    (h : ∀ {u v : Value} {T : Ty} {k : LK}, TI u T → RepV rep u v → OfTy cs ss T v → kA τ dom nm cg T = some k →
      ekTyOk D τ τs M T = true → TQ (lowA cs ss cd Kc τ τs M T v) (lowTy τs M T)) :
    ∀ {us vs : List Value} {Ts : List Ty} {ks : List LK}, List.Forall₂ TI us Ts → RepVs rep us vs →
      List.Forall₂ (OfTy cs ss) Ts vs → kAs τ dom nm cg Ts = some ks → ekTysOk D τ τs M Ts = true →
      List.Forall₂ TQ (lowAs cs ss cd Kc τ τs M Ts vs) (lowTys τs M Ts)
  | _, _, [], _, .nil, .nil, .nil, _, _ => by simp only [lowAs, lowTys]; exact .nil
  | _, _, _ :: _, _, .cons ht hts, .cons hr hrs, .cons ho hos, hk, hok => by
    simp only [kAs] at hk
    split at hk <;> cases hk
    next hk1 hk2 =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [lowAs, lowTys]
    exact .cons (h ht hr ho hk1 hok.1) (lowAs_of_low h hts hrs hos hk2 hok.2)

theorem isCollTup_of_plain {T : Ty} (h : isPlainTup T = true) : isCollTup T = true := by
  cases T <;> simp only [isPlainTup, Bool.false_eq_true] at h
  exact collTupTys_of_plain h

mutual
/-- A value of a type of `collTupTy` that is typed but for function values (`HasNA`) is typed. -/
theorem hasNA_coll {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {P : Program} : ∀ {T : Ty} {v : Value},
    collTupTy T = true → HasNA O P T v → O.has_type P (.Env [] []) v T = true
  | .TupleType Ts, .TupleV vs, hT, h => by
    simp only [HasNA] at h
    exact (has_type_tuple hO hTW).mpr ⟨vs, rfl, hasNAs_coll hO hTW (by simpa only [collTupTy] using hT) h⟩
  | T, v, hT, h => by
    by_cases ht : ∃ Ts, T = .TupleType Ts
    · obtain ⟨Ts, rfl⟩ := ht
      cases v <;> simp only [HasNA, isArrow, Bool.false_eq_true, false_or] at h
      case TupleV vs => exact (has_type_tuple hO hTW).mpr ⟨vs, rfl, hasNAs_coll hO hTW (by simpa only [collTupTy] using hT) h⟩
      all_goals exact h
    · exact hasNA_has (fun Ts h => ht ⟨Ts, h⟩)
        (by revert hT; cases T <;> simp [collTupTy, isPrimTy, isDataTy, isSetMapTy, isArrow]) h
theorem hasNAs_coll {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {P : Program} : ∀ {Ts : List Ty} {vs : List Value},
    collTupTys Ts = true → HasNAs O P Ts vs → List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) vs Ts
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hT, h => by
    simp only [collTupTys, Bool.and_eq_true] at hT
    simp only [HasNAs] at h
    exact .cons (hasNA_coll hO hTW hT.1 h.1) (hasNAs_coll hO hTW hT.2 h.2)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp only [HasNAs] at h
end

/-- The type `T` of a variable of the input is one of scalars, a datatype, or one of sets or maps whose
elements have kinds, without function values. -/
def foVarTy (R : InputRead) (L : Link) (T : Ty) : Bool :=
  (isPrimTy T || isDataTy T || isSetMapTy T || isPlainTup T || isConvTy T) && (L.fk R T).isNone &&
    (if isSetMapTy T then (smKind L.τ (L.ds R) T).isSome && richFree (L.ds R) T
      else (smKind L.τ (L.ds R) T).isNone)

theorem foVarTy_spec {R : InputRead} {L : Link} {T : Ty} (h : foVarTy R L T = true) :
    isFoTy T = true ∧ L.fk R T = none ∧
      (((isPrimTy T || isDataTy T || isPlainTup T || isConvTy T) = true ∧ smKind L.τ (L.ds R) T = none) ∨
        (isSetMapTy T = true ∧ (smKind L.τ (L.ds R) T).isSome = true ∧ richFree (L.ds R) T = true)) := by
  simp only [foVarTy, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h2, ?_⟩
  · simp only [Bool.or_eq_true] at h1
    simp only [isFoTy, Bool.or_eq_true]
    exact h1.imp_left (Or.imp_right isCollTup_of_plain)
  split at h3
  · next hc => exact .inr ⟨hc, Bool.and_eq_true_iff.mp h3⟩
  · next hc =>
    refine .inl ⟨?_, Option.isNone_iff_eq_none.mp h3⟩
    simpa [hc] using h1

/-- The component `T` of a tuple is one of a datatype with function values: of `Link.fnSorts`, or one whose values are
lowered along the types of their fields. -/
def Link.heldComp (L : Link) (R : InputRead) (T : Ty) : Bool :=
  !L.noFnVarTy R T || isDataTy T && (L.fnK R T).any fun k => !elK (L.sig R).eqSorts k

/-- The component `T` of a tuple, other than a datatype with function values, has a kind without these. -/
def Link.heldEl (L : Link) (R : InputRead) (T : Ty) : Bool := L.heldComp R T || (L.fnK R T).any (elK (L.sig R).eqSorts)

/-- The type `T` of a variable of the input is one of a datatype whose values are lowered along the types
of their fields, which may be tuples (`Link.fk`), or one of sets or maps of such values, or of tuples of these, without function
values inside but those of datatypes that are components of tuples (`Link.heldEl`), where the link lowers each of these
datatypes. -/
def richVarTy (R : InputRead) (L : Link) (T : Ty) : Bool :=
  (isDataTy T || isSetMapTy T || isCollTup T) && (smKind L.τ (L.ds R) T).isNone &&
    (L.fk R T).any (fun k => elK (L.sig R).eqSorts k || plainTupTy T && compsAll (L.heldEl R) T) &&
    L.kf.all fun (s, tps) => L.μ.any fun p => Inox.Lowered.tyEq 100 (unRich p.1) (.ADTType s tps)

theorem richVarTy_spec {R : InputRead} {L : Link} {T : Ty} (h : richVarTy R L T = true) :
    (isDataTy T || isSetMapTy T || isCollTup T) = true ∧ smKind L.τ (L.ds R) T = none ∧
      (∃ k, L.fk R T = some k ∧ (elK (L.sig R).eqSorts k = true ∨ plainTupTy T = true ∧ compsAll (L.heldEl R) T = true)) ∧
      ∀ s tps, L.kfdom s tps = true → ∃ s', (Ty.ADTType s tps, s') ∈ L.μ.map fun p => (unRich p.1, p.2) := by
  simp only [richVarTy, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.any_eq_true, Bool.or_eq_true (elK _ _),
    List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun s tps hd => ?_⟩
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp (h4 _ (kfdom_mem hd))
  exact ⟨p.2, List.mem_map.mpr ⟨p, hp, by rw [Inox.Lowered.tyEq_eq _ _ _ he]⟩⟩

/-- The type `T` of a variable of the input is one of values without function values that the link
lowers: one of `foVarTy` or of `richVarTy`. -/
def dataVarTy (R : InputRead) (L : Link) (T : Ty) : Bool := foVarTy R L T || richVarTy R L T

theorem dataVarTy_spec {R : InputRead} {L : Link} {T : Ty} (h : dataVarTy R L T = true) :
    isFoTy T = true ∧ (foVarTy R L T = true ∨ richVarTy R L T = true) := by
  have h := Bool.or_eq_true_iff.mp h
  refine ⟨h.elim (fun h => (foVarTy_spec h).1) fun h => ?_, h⟩
  have h := (richVarTy_spec h).1
  simp only [isFoTy, Bool.or_eq_true] at h ⊢
  exact .inl (h.imp_left (Or.imp_left .inr))

/-- The variable `p` of the input is of a type of functions, and the query applies its values by a
dispatcher, or doesn't mention it. -/
def fnVarQ (R : InputRead) (L : Link) (p : Id × Ty) : Bool :=
  isFunArrow p.2 && (L.fk R p.2).isNone &&
    ((L.ψ.lookup p.1).isSome || (fnTyGraph (L.cg R) p.2).isNone)

/-- The type is one of functions whose type-checked closures have results of the erased type of the result on all
values of the erased types of the parameters: the values of its parameters are of type-checked closures as Inox types
them (`tcvTy`, or types whose data types have the typing of their equalities), and its results are of `typedTy` where
functions are partial, or of `totalTy`. Where functions are partial, its results may also hold function values, which are
type-checked closures then. Where functions are total, the query reads function values of such a type as
functions of the erased types even if the semantics needn't give them results outside the refinements of their
parameters (`InputRead.loose`). -/
def resFnTy (R : InputRead) (T : Ty) : Bool := match erase T with
  | .FunctionType ts u => (!R.total && (typedTy R.ctors R.sorts u ||
        !(Inox.Quotient.fnFreeT u && Inox.Quotient.adtsCmpT R.program u)) || totalTy R.ctors R.sorts u) && ts.all fun t =>
      tcvTy R.sorts (tcvSorts R.ctors R.sorts) t ||
        hasTyFieldsB R.program && (HasTyOk R.sorts t && eqCovB R.program t)
  | _ => false

theorem resFnTy_erase {R : InputRead} {T U : Ty} (h : erase T = erase U) : resFnTy R T = resFnTy R U := by
  simp only [resFnTy, h]

/-- The function values of the type of the code `g` are of a type of `resFnTy`: Inox admits the closures of
type-checked lambdas of that type, whether or not it gives them their type. Next to quotients it does only where they
are congruent, which the assumption of quotients says of the lambdas of the input (`InputRead.QuotientsOk.lams`). -/
def Link.lcTyped (L : Link) (R : InputRead) (g : Id) : Bool := (L.appTy R g).any (resFnTy R)

mutual
/-- What the query passes for a value of a `capPlain` type: the value, but signed bit-vectors as their
unsigned bits. -/
def capLow : Value → Value
  | .BVV true w x => .BVV false w x
  | .TupleV vs => .TupleV (capLows vs)
  | v => v
/-- `capLow` of each value. -/
def capLows : List Value → List Value
  | [] => []
  | v :: vs => capLow v :: capLows vs
end

mutual
/-- The values that a lambda of the link may capture next to quotients: primitive values, and tuples of
these. -/
def primTup : Value → Bool
  | .TupleV vs => primTups vs
  | v => Inox.Encoded.IsPrim v
/-- `primTup` of each value. -/
def primTups : List Value → Bool
  | [] => true
  | v :: vs => primTup v && primTups vs
end

theorem primTup_of_prim {v : Value} (h : Inox.Encoded.IsPrim v = true) : primTup v = true := by
  cases v <;> simp_all [primTup, Inox.Encoded.IsPrim]

/-- The scalar types of the variables that a lambda of the link may capture next to quotients: those that no
quotient and no function value is part of, which their lowerings are, but for signed bit-vectors, which
are lowered to their unsigned bits (`capLow`). -/
def capScalar : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | _ => false

theorem capScalar_cases {T : Ty} (h : capScalar T = true) :
    T = .IntegerType ∨ T = .BooleanType ∨ T = .RealType ∨ T = .StringType ∨ ∃ s w, T = .BVType s w := by
  cases T <;> simp_all [capScalar]

theorem capScalar_erase {T : Ty} (h : capScalar T = true) : erase T = T := by
  rcases capScalar_cases h with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> rfl

/-- The values of the kind of a `capScalar` type are values of that type that are their own normal forms,
as what the query passes for them is, whatever the function values `Cd`. -/
theorem has_scalar {T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {τ : List (Id × Id)} {ds : Insts}
    {cg : List (Ty × Id)} {T : Ty} (hp : capScalar T = true) {w : Value} (h : Has T' Cd (argK τ ds cg T) w) :
    baseV T w = true ∧ Inox.Encoded.IsPrim w = true ∧ canonD (capLow w) = capLow w ∧
      ∀ Cd' : Vals, Has T' Cd' (argK τ ds cg T) w := by
  rcases capScalar_cases hp with rfl | rfl | rfl | rfl | ⟨sg, wd, rfl⟩
  · simp only [argK, valK] at h; cases h; exact ⟨rfl, rfl, rfl, fun _ => .int _⟩
  · simp only [argK, valK] at h; cases h; exact ⟨rfl, rfl, rfl, fun _ => .bool _⟩
  · simp only [argK, valK] at h; cases h
    next n d hr => exact ⟨by simpa [baseV, value_in_range] using hr, rfl, rfl, fun _ => .real hr⟩
  · simp only [argK, valK] at h; cases h
    next xs hs => exact ⟨by simpa [baseV, value_in_range] using (valid_chars_iff xs).mpr hs, rfl, rfl,
      fun _ => .str hs⟩
  · have hb : ∀ x, 0 < wd ∧ 0 ≤ x ∧ x < 2 ^ wd.toNat → baseV (.BVType sg wd) (.BVV sg wd x) = true := by
      intro x hb
      simp only [baseV, value_in_range, beq_self_eq_true, Bool.true_and, decide_eq_true_eq,
        Bool.and_eq_true]
      rw [Inox.Bridge.pow2_eq (by omega)]
      simpa using hb
    cases sg <;> simp only [argK, valK, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> cases h
    · next x hx => exact ⟨hb x hx, rfl, rfl, fun _ => .bv hx⟩
    · next x hx => exact ⟨hb x hx, rfl, rfl, fun _ => .sbv hx⟩

/-- The values of a `capScalar` type are of its kind. -/
theorem has_of_scalar {T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {τ : List (Id × Id)} {ds : Insts}
    {cg : List (Ty × Id)} {cs : List Constructor} {ss : List ADTSort} {T : Ty} (hp : capScalar T = true) {v : Value}
    (h : OfTy cs ss T v) : Has T' Cd (argK τ ds cg T) v := by
  rcases capScalar_cases hp with rfl | rfl | rfl | rfl | ⟨sg, wd, rfl⟩
  · cases h; exact .int _
  · cases h; exact .bool _
  · cases h
    next n d hq =>
    obtain ⟨q, rfl, rfl⟩ := hq
    refine .real ⟨by exact_mod_cast q.den_pos, ?_⟩
    have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    rw [ha, Inox.Bridge.gcd_nat]; exact_mod_cast q.reduced
  · cases h
    next xs hs => exact .str hs
  · cases h
    next x hb => cases sg <;> simp only [argK, valK, Bool.false_eq_true, ite_false, ite_true]
                 · exact .bv hb
                 · exact .sbv hb

/-- A value of the kind of a `capScalar` type is lowered to what `capLow` gives. -/
theorem vk_scalar {T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {T : Ty} (hp : capScalar T = true) {w : Value}
    (h : Has T' Cd (argK τ ds cg T) w) : VK K C (argK τ ds cg T) w (capLow w) CT := by
  rcases capScalar_cases hp with rfl | rfl | rfl | rfl | ⟨sg, wd, rfl⟩
  · have h' := h; simp only [argK, valK] at h'; cases h'; exact vk_primLike rfl h
  · have h' := h; simp only [argK, valK] at h'; cases h'; exact vk_primLike rfl h
  · have h' := h; simp only [argK, valK] at h'; cases h'; exact vk_primLike rfl h
  · have h' := h; simp only [argK, valK] at h'; cases h'; exact vk_primLike rfl h
  · cases sg <;> simp only [argK, valK, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> cases h
    · next x hx => exact vk_primLike (T := T') (Cd := Cd) rfl (.bv hx)
    · next x hx => exact ⟨x, rfl, rfl, hx⟩

/-- What a value of the kind of a `capScalar` type is lowered to is what `capLow` gives. -/
theorem vk_scalar_eq {K : CMap} {C : Codes} {CT : DCodes}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {T : Ty} (hp : capScalar T = true) {w v : Value}
    (h : VK K C (argK τ ds cg T) w v CT) : v = capLow w := by
  rcases capScalar_cases hp with rfl | rfl | rfl | rfl | ⟨sg, wd, rfl⟩
  · simp only [argK, valK] at h; obtain ⟨⟨i, rfl⟩, rfl⟩ := h; rfl
  · simp only [argK, valK] at h; obtain ⟨⟨b, rfl⟩, rfl⟩ := h; rfl
  · simp only [argK, valK] at h; obtain ⟨⟨n, d, rfl, -⟩, rfl⟩ := h; rfl
  · simp only [argK, valK] at h; obtain ⟨⟨xs, rfl, -⟩, rfl⟩ := h; rfl
  · cases sg <;> simp only [argK, valK, Bool.false_eq_true, ite_false, ite_true] at h
    · obtain ⟨⟨x, rfl, -⟩, rfl⟩ := h; rfl
    · obtain ⟨x, rfl, rfl, -⟩ := h; rfl

/-- `capLow` tells apart the values of the kind of a `capScalar` type. -/
theorem capLow_inj_s {T' : Id → List Ty → Option (Id × List LK)} {Cd Cd' : Vals}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {T : Ty} (hp : capScalar T = true) {w w' : Value}
    (h : Has T' Cd (argK τ ds cg T) w) (h' : Has T' Cd' (argK τ ds cg T) w') (he : capLow w = capLow w') :
    w = w' := by
  rcases capScalar_cases hp with rfl | rfl | rfl | rfl | ⟨sg, wd, rfl⟩
  · cases h; cases h'; exact he
  · cases h; cases h'; exact he
  · cases h; cases h'; exact he
  · simp only [argK, valK] at h h'; cases h; cases h'; exact he
  · cases sg <;> simp only [argK, valK, Bool.false_eq_true, ite_false, ite_true] at h h' <;> cases h <;>
      cases h' <;> simp_all [capLow]

mutual
/-- The types of the variables that a lambda of the link may capture next to quotients: those of
`capScalar`, and tuples of these. -/
def capPlain : Ty → Bool
  | .TupleType Ts => capPlains Ts
  | T => capScalar T
/-- `capPlain` of each type. -/
def capPlains : List Ty → Bool
  | [] => true
  | T :: Ts => capPlain T && capPlains Ts
end

theorem capPlain_cases {T : Ty} (h : capPlain T = true) :
    capScalar T = true ∨ ∃ Ts, T = .TupleType Ts ∧ capPlains Ts = true := by
  cases T <;> simp_all [capPlain]

theorem capPlain_of_scalar {T : Ty} (h : capScalar T = true) : capPlain T = true := by
  cases T <;> simp_all [capPlain, capScalar]

theorem capPlains_cons {T : Ty} {Ts : List Ty} (h : capPlains (T :: Ts) = true) :
    capPlain T = true ∧ capPlains Ts = true := by
  simpa [capPlains] using h

mutual
theorem capPlain_erase : ∀ {T : Ty}, capPlain T = true → erase T = T
  | T, h => by
    rcases capPlain_cases h with hs | ⟨Ts, rfl, hTs⟩
    · exact capScalar_erase hs
    · simp only [erase, capPlains_erase hTs]
termination_by T => sizeOf T
theorem capPlains_erase : ∀ {Ts : List Ty}, capPlains Ts = true → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    obtain ⟨h1, h2⟩ := capPlains_cons h
    simp only [erase_all, capPlain_erase h1, capPlains_erase h2]
termination_by Ts => sizeOf Ts
end

mutual
/-- The values of the kind of a `capPlain` type are values of that type of `primTup` that are their own
normal forms, as what the query passes for them is, whatever the function values `Cd`. -/
theorem has_plain {T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {τ : List (Id × Id)} {ds : Insts}
    {cg : List (Ty × Id)} : ∀ {T : Ty}, capPlain T = true → ∀ {w : Value}, Has T' Cd (argK τ ds cg T) w →
    (∀ O P, TCV O P T w) ∧ primTup w = true ∧ canonD (capLow w) = capLow w ∧
      ∀ Cd' : Vals, Has T' Cd' (argK τ ds cg T) w
  | T, hp, w, h => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · obtain ⟨h1, h2, h3, h4⟩ := has_scalar hs h
      exact ⟨fun _ _ => .base h1, primTup_of_prim h2, h3, h4⟩
    · simp only [argK] at h ⊢
      cases h0 : w with
      | TupleV ws =>
        subst h0
        obtain ⟨h1, h2, h3, h4⟩ := has_plains hTs h
        exact ⟨fun O P => .tuple (h1 O P), by simpa [primTup] using h2,
          by simp only [capLow, canonD, h3], h4⟩
      | _ => subst h0; cases Ts <;> simp only [argKs] at h <;> cases h
termination_by T => sizeOf T
theorem has_plains {T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {τ : List (Id × Id)} {ds : Insts}
    {cg : List (Ty × Id)} : ∀ {Ts : List Ty}, capPlains Ts = true → ∀ {ws : List Value},
    Has T' Cd (.tuple (argKs τ ds cg Ts)) (.TupleV ws) →
    (∀ O P, TCVL O P Ts ws) ∧ primTups ws = true ∧ canonDs (capLows ws) = capLows ws ∧
      ∀ Cd' : Vals, Has T' Cd' (.tuple (argKs τ ds cg Ts)) (.TupleV ws)
  | [], _, ws, h => by
    simp only [argKs] at h; cases h
    exact ⟨fun _ _ => .nil, rfl, rfl, fun _ => .tupleNil⟩
  | T :: Ts, hp, ws, h => by
    obtain ⟨hp1, hp2⟩ := capPlains_cons hp
    simp only [argKs] at h ⊢
    cases h with
    | tupleCons h1 hr =>
      obtain ⟨a1, a2, a3, a4⟩ := has_plain hp1 h1
      obtain ⟨b1, b2, b3, b4⟩ := has_plains hp2 hr
      exact ⟨fun O P => .cons (a1 O P) (b1 O P), by simp [primTups, a2, b2],
        by simp only [capLows, canonDs, a3, b3], fun Cd' => .tupleCons (a4 Cd') (b4 Cd')⟩
termination_by Ts => sizeOf Ts
end

mutual
/-- A value of the kind of a `capPlain` type is lowered to what `capLow` gives. -/
theorem vk_plain {T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} : ∀ {T : Ty}, capPlain T = true → ∀ {w : Value},
    Has T' Cd (argK τ ds cg T) w → VK K C (argK τ ds cg T) w (capLow w) CT
  | T, hp, w, h => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · exact vk_scalar hs h
    · simp only [argK] at h ⊢
      cases h0 : w with
      | TupleV ws => subst h0; simp only [capLow, VK]; exact vk_plains hTs h
      | _ => subst h0; cases Ts <;> simp only [argKs] at h <;> cases h
termination_by T => sizeOf T
theorem vk_plains {T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} : ∀ {Ts : List Ty}, capPlains Ts = true →
    ∀ {ws : List Value}, Has T' Cd (.tuple (argKs τ ds cg Ts)) (.TupleV ws) →
    VKs K C (argKs τ ds cg Ts) ws (capLows ws) CT
  | [], _, ws, h => by simp only [argKs] at h; cases h; simp only [argKs, capLows, VKs]
  | T :: Ts, hp, ws, h => by
    obtain ⟨hp1, hp2⟩ := capPlains_cons hp
    simp only [argKs] at h ⊢
    cases h with
    | tupleCons h1 hr => exact ⟨vk_plain hp1 h1, vk_plains hp2 hr⟩
termination_by Ts => sizeOf Ts
end

mutual
/-- What a value of the kind of a `capPlain` type is lowered to is what `capLow` gives. -/
theorem vk_plain_eq {K : CMap} {C : Codes} {CT : DCodes} {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} :
    ∀ {T : Ty}, capPlain T = true → ∀ {w v : Value}, VK K C (argK τ ds cg T) w v CT → v = capLow w
  | T, hp, w, v, h => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · exact vk_scalar_eq hs h
    · simp only [argK] at h
      cases w <;> cases v <;> simp only [VK] at h
      simp only [capLow, vk_plains_eq hTs h]
termination_by T => sizeOf T
theorem vk_plains_eq {K : CMap} {C : Codes} {CT : DCodes} {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} :
    ∀ {Ts : List Ty}, capPlains Ts = true → ∀ {ws vs : List Value}, VKs K C (argKs τ ds cg Ts) ws vs CT →
      vs = capLows ws
  | [], _, ws, vs, h => by
    cases ws <;> cases vs <;> simp only [argKs, VKs] at h; rfl
  | T :: Ts, hp, ws, vs, h => by
    obtain ⟨hp1, hp2⟩ := capPlains_cons hp
    cases ws <;> cases vs <;> simp only [argKs, VKs] at h
    simp only [capLows, vk_plain_eq hp1 h.1, vk_plains_eq hp2 h.2]
termination_by Ts => sizeOf Ts
end

theorem capPlain_arrow {T : Ty} (h : capPlain T = true) : isFunArrow T = false ∧ isArrow T = false := by
  rcases capPlain_cases h with hs | ⟨Ts, rfl, -⟩
  · rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> simp [isFunArrow, isArrow]
  · simp [isFunArrow, isArrow]

mutual
/-- The values of a `capPlain` type are primitive values or tuples of these, of the kind of the type, and
lowered to what `capLow` gives where the type has no signed bit-vectors in tuples (`alongTy`). -/
theorem ofTy_plain {cs : List Constructor} {ss : List ADTSort} {T' : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {M : List (Ty × Id)} :
    ∀ {T : Ty}, capPlain T = true → ∀ {v : Value}, OfTy cs ss T v →
      primTup v = true ∧ Has T' Cd (argK τ ds cg T) v ∧
        (alongTy M T = false → ∀ cd K, lowerT cs ss cd K T v = capLow v)
  | T, hp, v, h => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · refine ⟨?_, has_of_scalar hs h, fun _ cd K => ?_⟩
      · rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> cases h <;> rfl
      · rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> cases h <;>
          (try cases s) <;> simp [lowerT, lowerV, capLow]
    · cases h with
      | tuple h =>
        obtain ⟨h1, h2, h3⟩ := ofTys_plain (T' := T') (Cd := Cd) (τ := τ) (ds := ds) (cg := cg) (M := M) hTs
          (forall_of_ofTys h)
        refine ⟨by simpa only [primTup] using h1, by simpa only [argK] using h2, fun ha cd K => ?_⟩
        simp only [lowerT, capLow]
        rw [h3 (by simpa only [alongTy] using ha) cd K]
termination_by T => sizeOf T
/-- `ofTy_plain` position by position. -/
theorem ofTys_plain {cs : List Constructor} {ss : List ADTSort} {T' : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {M : List (Ty × Id)} :
    ∀ {Ts : List Ty}, capPlains Ts = true → ∀ {vs : List Value}, List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts →
      primTups vs = true ∧ Has T' Cd (.tuple (argKs τ ds cg Ts)) (.TupleV vs) ∧
        (alongTys M Ts = false → ∀ cd K, lowerTs cs ss cd K Ts vs = capLows vs)
  | [], _, _, .nil => ⟨rfl, by simp only [argKs]; exact .tupleNil, fun _ _ _ => by simp [lowerTs, lowerVs, capLows]⟩
  | T :: Ts, hp, _ :: _, .cons h t => by
    obtain ⟨hp1, hp2⟩ := capPlains_cons hp
    obtain ⟨a1, a2, a3⟩ := ofTy_plain (T' := T') (Cd := Cd) (τ := τ) (ds := ds) (cg := cg) (M := M) hp1 h
    obtain ⟨b1, b2, b3⟩ := ofTys_plain (T' := T') (Cd := Cd) (τ := τ) (ds := ds) (cg := cg) (M := M) hp2 t
    refine ⟨by simp [primTups, a1, b1], by simp only [argKs]; exact .tupleCons a2 b2, fun ha cd K => ?_⟩
    simp only [alongTys, Bool.or_eq_false_iff] at ha
    simp only [lowerTs, capLows, a3 ha.1.1 cd K, b3 ha.2 cd K]
termination_by Ts => sizeOf Ts
end

/-- A value of a `capPlain` type without signed bit-vectors in tuples is lowered as a value of the query to
what `capLow` gives. -/
theorem lowerQ_plain {L : Link} {R : InputRead} {cs : List Constructor} {ss : List ADTSort}
    {cd : Ty → Value → Int} {K : Id → List Ty → Option Id} {τs : List (Id × Id)} {M : List (Ty × Id)} {T : Ty}
    (hp : capPlain T = true) (ha : alongTy L.μ T = false) {v : Value} (h : OfTy cs ss T v) :
    lowerQ cs ss cd K L.τ τs M (L.ds R) (L.fk R) T v = capLow v := by
  have hsm : smKind L.τ (L.ds R) T = none ∧ wrapTy L.τ T = none := by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, -⟩
    · rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hf : L.fk R T = none := by simp [Link.fk, ha]
  rw [lowerQ_none cs ss cd K L.τ τs M hsm.1 hf]
  simp only [lowerIn, hsm.2]
  exact (ofTy_plain (T' := fun _ _ => none) (Cd := { code := fun _ _ => True }) (τ := L.τ) (ds := L.ds R)
    (cg := []) (M := L.μ) hp h).2.2 ha cd K

mutual
/-- Primitive values and tuples of these are their own representatives. -/
theorem repV_primTup {rep : Id → List Ty → List Value → List Value} : ∀ {v : Value}, primTup v = true →
    RepV rep v v
  | v, h => by
    cases v with
    | TupleV vs => exact .tuple (repVs_primTups (by simpa only [primTup] using h))
    | _ => first | exact .leaf rfl | simp [primTup, Inox.Encoded.IsPrim] at h
termination_by v => sizeOf v
/-- `repV_primTup` position by position. -/
theorem repVs_primTups {rep : Id → List Ty → List Value → List Value} : ∀ {vs : List Value}, primTups vs = true →
    RepVs rep vs vs
  | [], _ => .nil
  | v :: vs, h => by
    simp only [primTups, Bool.and_eq_true] at h
    exact .cons (repV_primTup h.1) (repVs_primTups h.2)
termination_by vs => sizeOf vs
end

mutual
/-- `capLow` tells apart the values of the kind of a `capPlain` type. -/
theorem capLow_inj {T' : Id → List Ty → Option (Id × List LK)} {Cd Cd' : Vals}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} : ∀ {T : Ty}, capPlain T = true → ∀ {w w' : Value},
    Has T' Cd (argK τ ds cg T) w → Has T' Cd' (argK τ ds cg T) w' → capLow w = capLow w' → w = w'
  | T, hp, w, w', h, h', he => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · exact capLow_inj_s hs h h' he
    · simp only [argK] at h h'
      cases h0 : w with
      | TupleV ws =>
        cases h1 : w' with
        | TupleV ws' =>
          subst h0 h1
          simp only [capLow, Value.TupleV.injEq] at he
          rw [capLows_inj hTs h h' he]
        | _ => subst h0 h1; cases Ts <;> simp only [argKs] at h' <;> cases h'
      | _ => subst h0; cases Ts <;> simp only [argKs] at h <;> cases h
termination_by T => sizeOf T
theorem capLows_inj {T' : Id → List Ty → Option (Id × List LK)} {Cd Cd' : Vals}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} : ∀ {Ts : List Ty}, capPlains Ts = true →
    ∀ {ws ws' : List Value}, Has T' Cd (.tuple (argKs τ ds cg Ts)) (.TupleV ws) →
      Has T' Cd' (.tuple (argKs τ ds cg Ts)) (.TupleV ws') → capLows ws = capLows ws' → ws = ws'
  | [], _, ws, ws', h, h', _ => by simp only [argKs] at h h'; cases h; cases h'; rfl
  | T :: Ts, hp, ws, ws', h, h', he => by
    obtain ⟨hp1, hp2⟩ := capPlains_cons hp
    simp only [argKs] at h h'
    cases h with
    | tupleCons a as =>
      cases h' with
      | tupleCons b bs =>
        simp only [capLows, List.cons.injEq] at he
        rw [capLow_inj hp1 a b he.1, capLows_inj hp2 as bs he.2]
termination_by Ts => sizeOf Ts
end

mutual
/-- The `capPlain` types are first-order. -/
theorem foTy_plain {ss : List ADTSort} {E : List Id} : ∀ {T : Ty}, capPlain T = true → foTy ss E T = true
  | T, hp => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> rfl
    · simp only [foTy]; exact foTys_plain hTs
termination_by T => sizeOf T
theorem foTys_plain {ss : List ADTSort} {E : List Id} : ∀ {Ts : List Ty}, capPlains Ts = true → foTys ss E Ts = true
  | [], _ => rfl
  | T :: Ts, hp => by
    obtain ⟨hp1, hp2⟩ := capPlains_cons hp
    simp only [foTys, foTy_plain hp1, foTys_plain hp2, Bool.and_self]
termination_by Ts => sizeOf Ts
end

mutual
/-- The `capPlain` types hold no maps, so their keys pass every check of keys. -/
theorem keyCTy_plain {L : List (Id × Bool)} {tp : Bool} : ∀ {T : Ty}, capPlain T = true → keyCTy L tp T = true
  | T, hp => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> rfl
    · simp only [keyCTy]; exact keyCTys_plain hTs
termination_by T => sizeOf T
theorem keyCTys_plain {L : List (Id × Bool)} {tp : Bool} : ∀ {Ts : List Ty}, capPlains Ts = true → keyCTys L tp Ts = true
  | [], _ => rfl
  | T :: Ts, hp => by
    obtain ⟨hp1, hp2⟩ := capPlains_cons hp
    simp only [keyCTys, keyCTy_plain hp1, keyCTys_plain hp2, Bool.and_self]
termination_by Ts => sizeOf Ts
end

/-- The `capPlain` types pass the check of keys. -/
theorem foKeys_plain {cs : List Constructor} {ss : List ADTSort} {T : Ty} (hp : capPlain T = true) :
    foKeys cs ss T = true :=
  keyCTy_plain hp

/-- The values of the type `T` hold no value of a quotient: their sorts, at their instances, and those of
the fields of their constructors, have no equality of their own (`ownSort`, for a type). -/
def ownTy (P : Program) (T : Ty) : Bool :=
  let W := closeInsts P ((Inox.Quotient.sorts P).length + 1) (instsIn T)
  ownTyB W T && W.all (ownInst P W)

mutual
/-- The types of the variables that a lambda may capture next to quotients whose values are not lowered
to themselves: those of `capScalar`, sets of these, maps of these to such types, tuples of such types,
and datatypes of the sorts `S` of their instances in `A` at the type arguments of these. -/
def capColl (S : List Id) (A : Insts) : Ty → Bool
  | .TupleType Ts => capColls S A Ts
  | .SetType E => capScalar E
  | .MapType B U => capScalar B && capColl S A U
  | .ADTType s Us => S.contains (A.name s Us) && A.sort (A.name s Us) == s && tysEqB Us (A.targs (A.name s Us))
  | T => capScalar T
/-- `capColl` of each type. -/
def capColls (S : List Id) (A : Insts) : List Ty → Bool
  | [] => true
  | T :: Ts => capColl S A T && capColls S A Ts
end

/-- A type of `capColl`, at the plain sorts of the link (`Link.plainSorts`), whose values the query passes as values of their kinds (`Link.argP`), without
values of quotients (`ownTy`), of a type that is compared and whose values Inox types as values of
type-checked closures (`totalTy`). -/
def Link.capCollQ (L : Link) (R : InputRead) (T : Ty) : Bool :=
  L.argP R T && capColl (L.plainSorts R) (L.ins R) T && ownTy R.program (erase T) &&
    Inox.Quotient.cmpT (Inox.Quotient.cmpSorts R.program) false (erase T) &&
    totalTy (pCs R.program) (pSs R.program) (erase T)

/-- Closures capture the values of the type by members of the classes of the values that they hold
(`Inox.Quotient.isCap`): sets of values that are no scalars, bags, values of quotients, and tuples and constructions
of these. -/
def capClsTy (P : Program) (T : Ty) : Bool := Inox.Quotient.capFlagT P T

/-- A variable that the lambda `c` of the link may capture next to quotients: one of a `capPlain` type or
of `Link.capCollQ`, not of function values (`Link.capG`), or one of function values whose dispatcher
takes their codes. -/
def Link.capQ (L : Link) (R : InputRead) (c x : Id) : Bool :=
  match L.capG R c x with
  | none => capPlain (L.ltTy c x) || L.capCollQ R (L.ltTy c x) || capClsTy R.program (erase (L.ltTy c x))
  | some g => (L.fnT.lookup g).isNone

theorem capQ_spec {L : Link} {R : InputRead} {c x : Id} (h : L.capQ R c x = true) :
    L.capG R c x = none ∧ (capPlain (L.ltTy c x) = true ∨ L.capCollQ R (L.ltTy c x) = true ∨
        capClsTy R.program (erase (L.ltTy c x)) = true) ∨
      ∃ g, L.capG R c x = some g ∧ L.fnT.lookup g = none := by
  unfold Link.capQ at h
  split at h
  · next hg => exact .inl ⟨hg, by simpa only [Bool.or_eq_true, or_assoc] using h⟩
  · next g hg => exact .inr ⟨g, hg, Option.isNone_iff_eq_none.mp h⟩

/-- The variables that the lambda `c` of the link captures are of `Link.capQ`. -/
def Link.capsQ (L : Link) (R : InputRead) (c : Id) : Bool :=
  ((L.la.lookup c).getD []).all fun q => L.capQ R c q.1

/-- The kinds of the elements of sets and the keys of maps that a lambda may capture next to quotients:
those of the scalar types of `capScalar`, whose values are primitive and that the semantics compares as
values. -/
def scK : LK → Bool
  | .int | .bool | .real | .str | .sbv _ => true
  | .bv s _ => !s
  | _ => false

/-- The type of the values of a kind of `scK`. -/
def scTy : LK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .str => .StringType
  | .sbv w => .BVType true w
  | .bv _ w => .BVType false w
  | _ => .UnitType

theorem scTy_spec {k : LK} (h : scK k = true) (τ : List (Id × Id)) (ds : Insts) (cg : List (Ty × Id)) :
    capScalar (scTy k) = true ∧ elemTy (scTy k) = true ∧ argK τ ds cg (scTy k) = k := by
  cases k <;> simp_all [scK, scTy, capScalar, elemTy, argK, valK]

/-- Values of a kind of `scK` that are distinct where they are primitive are distinct for the
semantics, in any program. -/
theorem dist_scK {O : Oracle} (hO : O.Sound) (τ : List (Id × Id)) (ds : Insts) (cg : List (Ty × Id))
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {e : LK} (he : scK e = true) {xs : List Value}
    (hx : ∀ x ∈ xs, Has T Cd e x) (hn : prims_distinct xs = true) (Q : Program) : Dist O Q xs := by
  obtain ⟨hs, hel, hk⟩ := scTy_spec he τ ds cg
  have hb : ∀ x ∈ xs, baseV (scTy e) x = true := fun x hm => by
    have h := hx x hm
    rw [← hk] at h
    exact (has_scalar hs h).1
  have ht : TCVEA (.none O) Q (scTy e) xs := by
    clear hn hx
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (.base (hb x List.mem_cons_self)) (ih fun y hy => hb y (List.mem_cons_of_mem _ hy))
  exact ⟨0, distinct_of_prims hO hel Q 0 ht hn⟩

/-- The types of the elements, keys and values of the sets and maps that a lambda of the query may
capture next to quotients: scalars that the query takes as they are, and that the equality of the
semantics compares as values. -/
def capElTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType => true
  | .BVType s w => !s && decide (0 < w)
  | _ => false

/-- Sets and maps of `capElTy`, these with a type of keys that has no count. -/
def capSetMap : Ty → Bool
  | .SetType E => capElTy E
  | .MapType A B => (capElTy A && capElTy B) && countless A
  | _ => false

section
variable {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
  {K' : Id → List Ty → Option Id} {τ τs : List (Id × Id)} {M : List (Ty × Id)} {ds : Insts}
  {T' : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}

theorem capEl_val {E : Ty} (h : capElTy E = true) :
    ∃ e, ekOf τ ds E = some e ∧ scK e = true ∧ erase E = E ∧ ∀ {x : Value}, OfTy cs ss E x →
      Has T' Cd e x ∧ (∀ y, VK K C e x y CT ↔ y = x) ∧ (∀ y, Own.VK K C e x y CT ↔ y = x) ∧
      Inox.Encoded.IsPrim x = true ∧ Inox.Simplified.eqPrim x = true := by
  unfold capElTy at h
  split at h <;> try cases h
  · refine ⟨.int, rfl, rfl, rfl, fun hx => ?_⟩
    cases hx
    exact ⟨.int _, fun y => by simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl⟩, h⟩⟩,
      fun y => by simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl⟩, h⟩⟩, rfl, rfl⟩
  · refine ⟨.bool, rfl, rfl, rfl, fun hx => ?_⟩
    cases hx
    exact ⟨.bool _, fun y => by simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl⟩, h⟩⟩,
      fun y => by simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl⟩, h⟩⟩, rfl, rfl⟩
  · refine ⟨.real, rfl, rfl, rfl, fun hx => ?_⟩
    cases hx with | real h =>
    obtain ⟨q, rfl, rfl⟩ := h
    exact ⟨.real (rat_canon q), fun y => by
      simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, _, rfl, rat_canon q⟩, h⟩⟩, fun y => by
      simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, _, rfl, rat_canon q⟩, h⟩⟩, rfl, rfl⟩
  · refine ⟨.str, rfl, rfl, rfl, fun hx => ?_⟩
    cases hx with | str h =>
    exact ⟨.str h, fun y => by simp only [VK]; exact ⟨(·.2), fun h' => ⟨⟨_, rfl, h⟩, h'⟩⟩,
      fun y => by simp only [Own.VK]; exact ⟨(·.2), fun h' => ⟨⟨_, rfl, h⟩, h'⟩⟩, rfl, rfl⟩
  · next s w =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨rfl, hw⟩ := h
    refine ⟨.bv false w, by simp [ekOf, hw], rfl, rfl, fun hx => ?_⟩
    cases hx with | bv hb =>
    exact ⟨.bv hb, fun y => by
      simp only [VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl, hb⟩, h⟩⟩, fun y => by
      simp only [Own.VK]; exact ⟨(·.2), fun h => ⟨⟨_, rfl, hb⟩, h⟩⟩, rfl, rfl⟩

theorem capEl_lowC {E : Ty} (h : capElTy E = true) {x : Value} (hx : OfTy cs ss E x) :
    lowC cs ss cd K' τ τs M E x = x := by
  unfold capElTy at h
  split at h <;> try cases h
  all_goals cases hx
  all_goals try simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  all_goals try obtain ⟨rfl, -⟩ := h
  all_goals rw [lowC.eq_def]; simp only [lowerIn, wrapTy, lowerT, lowerV]

theorem map_lowC_id {E : Ty} (h : capElTy E = true) : ∀ {xs : List Value}, (∀ x ∈ xs, OfTy cs ss E x) →
    xs.map (lowC cs ss cd K' τ τs M E) = xs
  | [], _ => rfl
  | x :: xs, hx => by
    rw [List.map_cons, capEl_lowC h (hx x (.head _)), map_lowC_id h fun y hy => hx y (.tail _ hy)]

theorem repVs_prims {rep : Id → List Ty → List Value → List Value}
    {xs : List Value} (h : ∀ x ∈ xs, Inox.Encoded.IsPrim x = true) : RepVs rep xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.leaf (isLeaf_prim (h x (.head _)))) (ih fun y hy => h y (.tail _ hy))

/-- A set or a map of `capSetMap` is of the kind of its type, of which the query's lowering (`lowC`) is
what it is lowered to; it is its own representative. -/
theorem capSetMap_val {O : Oracle} {P : Program} (hO : O.Sound) (hcoll : Cd.DistColl O P) {cg : List (Ty × Id)}
    {rep : Id → List Ty → List Value → List Value} {T : Ty} (h : capSetMap T = true) {v : Value}
    (hv : OfTy cs ss T v) :
    smKind τ ds T = some (argK τ ds cg T) ∧ Has T' Cd (argK τ ds cg T) v ∧
      VK K C (argK τ ds cg T) v (lowC cs ss cd K' τ τs M T v) CT ∧ RepV rep v v := by
  unfold capSetMap at h
  split at h <;> try cases h
  · next E =>
    obtain ⟨e, hek, hsc, hEE, hel⟩ := capEl_val (τ := τ) (ds := ds) (T' := T') (Cd := Cd) (K := K) (C := C)
      (CT := CT) (cs := cs) (ss := ss) h
    have hk : argK τ ds cg (.SetType E) = .mset (some E) e := by simp [argK, ekOf, hek, hEE]
    cases hv with
    | set hx he hn =>
    next A' xs =>
    have hnd : xs.Nodup := hn fun x hm => (hel (hx x hm)).2.2.2.2
    have hH : ∀ x ∈ xs, Has T' Cd e x := fun x hm => (hel (hx x hm)).1
    refine ⟨by simp [smKind, ekOf, hek, hEE, hk], ?_, ?_, ?_⟩
    · rw [hk]
      exact .mset hH (fun _ h => by cases h; rw [he, hEE]) (prims_distinct_of_nodup hnd)
        (hcoll _ (dist_scK hO τ ds cg hsc hH (prims_distinct_of_nodup hnd) P))
    · rw [hk]
      simp only [lowC, map_lowC_id h hx, VK]
      exact ⟨fun x hm => ⟨x, hm, ((hel (hx x hm)).2.1 x).mpr rfl⟩,
        fun x hm => ⟨x, hm, ((hel (hx x hm)).2.1 x).mpr rfl⟩⟩
    · exact .set (repVs_prims fun x hm => (hel (hx x hm)).2.2.2.1)
  · next A B =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hcA⟩ := h
    obtain ⟨ka, hka, hsa, hAA, hela⟩ := capEl_val (τ := τ) (ds := ds) (T' := T') (Cd := Cd) (K := K) (C := C)
      (CT := CT) (cs := cs) (ss := ss) ha
    obtain ⟨kb, hkb, -, hBB, helb⟩ := capEl_val (τ := τ) (ds := ds) (T' := T') (Cd := Cd) (K := K) (C := C)
      (CT := CT) (cs := cs) (ss := ss) hb
    have hk : argK τ ds cg (.MapType A B) = .mmap (some A) (some B) ka kb := by
      simp [argK, ekOf, hka, hkb, hAA, hBB, hcA]
    cases hv with
    | map hk' hw' hd' hek hew hn =>
    next A' B' es d =>
    have hnd : (entryKeys es).Nodup := hn fun x hm => by
      obtain ⟨w, hw⟩ := entryKeys_mem hm
      exact (hela (hk' x w hw)).2.2.2.2
    have hKH : ∀ x ∈ entryKeys es, Has T' Cd ka x := fun x hm => by
      obtain ⟨w, hw⟩ := entryKeys_mem hm
      exact (hela (hk' x w hw)).1
    have hg : ∀ a, OfTy cs ss B (mget es d a) := fun a => by
      rcases mget_mem es d a with h | ⟨b, hm, -⟩
      · rw [h]; exact hd'
      · exact hw' _ _ hm
    have hes : (es.map fun e => MapEntry.MapEntry (lowC cs ss cd K' τ τs M A (entryKey e))
        (lowC cs ss cd K' τ τs M B (entryVal e))) = es := by
      clear hn hnd hKH hg
      induction es with
      | nil => rfl
      | cons e es ih =>
        obtain ⟨a, b⟩ := e
        rw [List.map_cons, ih (fun x y hm => hk' x y (.tail _ hm)) (fun x y hm => hw' x y (.tail _ hm))]
        simp only [entryKey, entryVal]
        rw [capEl_lowC ha (hk' a b (.head _)), capEl_lowC hb (hw' a b (.head _))]
    have hrep : ∀ {rep : Id → List Ty → List Value → List Value},
        RepV rep (.MapV A' B' es d) (.MapV A' B' es d) := by
      intro rep
      refine .map ?_ (.leaf (isLeaf_prim (helb hd').2.2.2.1))
      have : ∀ ys : List MapEntry, (∀ e ∈ ys, e ∈ es) → RepVE rep ys ys := by
        intro ys hys
        induction ys with
        | nil => exact .nil
        | cons e ys ih =>
          obtain ⟨a, b⟩ := e
          have hm := hys _ (.head _)
          exact .cons (.leaf (isLeaf_prim (hela (hk' a b hm)).2.2.2.1))
            (.leaf (isLeaf_prim (helb (hw' a b hm)).2.2.2.1)) (ih fun e he => hys e (.tail _ he))
      exact this es fun _ h => h
    refine ⟨by simp [smKind, ekOf, hka, hkb, hAA, hBB, hk, hcA], ?_, ?_, hrep⟩
    · rw [hk]
      exact .mmap (fun a b hm => (hela (hk' a b hm)).1) (fun a b hm => (helb (hw' a b hm)).1) (helb hd').1
        (fun _ h => by cases h; rw [hek, hAA]) (fun _ h => by cases h; rw [hew, hBB])
        (prims_distinct_of_nodup hnd)
        (hcoll _ (dist_scK hO τ ds cg hsa hKH (prims_distinct_of_nodup hnd) P))
    · rw [hk]
      simp only [lowC, hes, capEl_lowC hb hd', VK]
      refine ⟨_, hrep, ?_⟩
      simp only [Own.VK]
      have hcl : countless (erase (lowTy τs M A)) = true := by
        clear * - ha hcA
        unfold capElTy at ha
        split at ha <;> first | exact absurd hcA (by decide) | rfl | cases hcA | cases ha
      have hAt : Lowered.tabAt (some A) ka = none := Lowered.tabAt_countless (by simpa using hcA) _
      refine ⟨K.keyTag_countless _ hcl, (mapLooks_none hAt).mpr ⟨((helb hd').2.2.1 d).mpr rfl,
        fun a ha' _ => ⟨a, ?_, ((helb (hg a)).2.2.1 _).mpr rfl⟩,
        fun a ha' => ?_, fun a b hm => ⟨b, ((helb (hw' a b hm)).2.2.1 b).mpr rfl⟩⟩⟩
      · obtain ⟨b, hm⟩ := entryKeys_mem ha'
        exact ((hela (hk' a b hm)).2.2.1 a).mpr rfl
      · obtain ⟨b, hm⟩ := entryKeys_mem ha'
        exact ⟨a, .prim (hela (hk' a b hm)).2.2.2.1, ((hela (hk' a b hm)).2.2.1 a).mpr rfl,
          ((helb (hg a)).2.2.1 _).mpr rfl⟩
theorem capSetMap_arrow {T : Ty} (h : capSetMap T = true) : isFunArrow T = false ∧ isArrow T = false ∧
    ∀ Ts, T ≠ .TupleType Ts := by
  unfold capSetMap at h
  split at h <;> first | cases h | simp [isFunArrow, isArrow]
end

/-- The variables that the lambda `c` of the link captures are of `Link.capQ`, variables of the input
which the query passes as the variables of the query that stand for them (`Link.pre`), and function
values only where these are variables of function values of the input (`Link.ψ`). -/
def Link.capsPlain (L : Link) (R : InputRead) (r : TermSteps) (c : Id) : Bool :=
  ((L.la.lookup c).getD []).all fun q => L.capQ R c q.1 &&
    ((L.capG R c q.1).isNone && capPlain (L.ltTy c q.1) && !alongTy L.μ (L.ltTy c q.1) &&
        (L.ltd.lookup q.1).isNone && (capScalar (L.ltTy c q.1) || (L.td.lookup q.2).isNone) ||
      (L.capG R c q.1).isNone && capSetMap (L.ltTy c q.1) && (L.ltd.lookup q.1).isNone ||
      (L.capG R c q.1).isNone && (match L.ctx R q.1 with
        | some (.Variable y, k) => y == q.2 && ((L.sig R).lamKind c q.1).eqB k
        | _ => false) ||
      (L.ψ.lookup q.1).isSome) &&
    L.pre q.2 == some q.1 && (coreVars r).any (·.1 == q.2)

theorem capsPlain_spec {L : Link} {R : InputRead} {r : TermSteps} {c : Id} (h : L.capsPlain R r c = true) :
    ∀ q ∈ (L.la.lookup c).getD [], (L.capG R c q.1 = none ∧ capPlain (L.ltTy c q.1) = true ∧
        alongTy L.μ (L.ltTy c q.1) = false ∧ L.ltd.lookup q.1 = none ∧
        (capScalar (L.ltTy c q.1) = true ∨ L.td.lookup q.2 = none) ∨
      L.capG R c q.1 = none ∧ capSetMap (L.ltTy c q.1) = true ∧ L.ltd.lookup q.1 = none ∨
      L.capG R c q.1 = none ∧ L.ctx R q.1 = some (.Variable q.2, (L.sig R).lamKind c q.1) ∨
      ∃ g, L.ψ.lookup q.1 = some g ∧ L.capG R c q.1 = some g ∧ L.fnT.lookup g = none) ∧
      L.pre q.2 = some q.1 ∧ q.2 ∈ (coreVars r).map Prod.fst := by
  intro q hq
  have h := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, y, hy, he⟩ := h
  refine ⟨?_, h3, List.mem_map.mpr ⟨y, hy, he⟩⟩
  rcases capQ_spec h1 with h1 | ⟨g, hg, hn⟩
  · simp only [h1.1, Option.isNone_none, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at h2
    rcases h2 with ((h2 | h2) | h2) | h2
    · exact .inl ⟨h1.1, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    · exact .inr (.inl ⟨h1.1, h2.1, h2.2⟩)
    · refine .inr (.inr (.inl ⟨h1.1, ?_⟩))
      split at h2
      · next y k hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨rfl, hk⟩ := h2
        rw [hc, LK.eqB_eq _ _ hk]
      · cases h2
    · obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp h2
      rw [Link.capG_some hg'] at h1; cases h1.1
  · simp only [hg, Option.isNone_some, Bool.false_and, Bool.false_or, Option.isSome_iff_exists] at h2
    obtain ⟨g', hg'⟩ := h2
    obtain rfl : g' = g := by rw [Link.capG_some hg'] at hg; exact Option.some.inj hg
    exact .inr (.inr (.inr ⟨g', hg', hg, hn⟩))

theorem capsQ_of_capsPlain {L : Link} {R : InputRead} {r : TermSteps} {c : Id}
    (h : L.capsPlain R r c = true) : L.capsQ R c = true :=
  List.all_eq_true.mpr fun q hq => by
    have h := List.all_eq_true.mp h q hq
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1

theorem capsQ_spec {L : Link} {R : InputRead} {c : Id} (h : L.capsQ R c = true) :
    ∀ q ∈ (L.la.lookup c).getD [], L.capQ R c q.1 = true :=
  fun q hq => List.all_eq_true.mp h q hq

/-- The kind that the signature gives a variable of a `capPlain` type that a lambda captures is one of
values that are lowered to themselves. -/
theorem lamKind_plain {L : Link} {R : InputRead} {c x : Id} (hg : L.capG R c x = none) :
    (L.sig R).lamKind c x = tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)) := by
  simp only [Link.sig, hg]

/-- The code that the link gives a function value at a dispatcher is its code at the type of the
dispatcher, where the link has no default codes. -/
theorem vk_code_link [ByResults] {O : Oracle} {R : InputRead} {L : Link} {K : CMap} {C : Codes} {g : Id}
    {v : Value} {j : Int} (hjf : L.jf = [])
    (hv : VK K C (.code g) v (.IntV j) (linkCT O (linkCd O R.program) R L)) :
    j = linkCd O R.program (L.dTy R g) v := by
  obtain ⟨ps, b, env, j', B, rfl, hj, hc, hb⟩ := vk_code_clo hv
  cases hj
  simp only [codesAt] at hc
  obtain ⟨B0, -, rfl⟩ := Option.map_eq_some_iff.mp hc
  have h2 := hb.2
  simp only [linkCT, decide_eq_true_eq] at h2
  rcases h2 with ⟨T, hT, hj⟩ | ⟨hq, -⟩
  · subst hj
    simp only [linkCd, hT]
  · simp [Link.jfTy, hjf] at hq

/-- The values of the variables of `capPlain` types that the lambda `c` captures are decoded from what
the query passes for them (`capLow`). -/
theorem dec_plain [ByResults] {O : Oracle} {cd : Ty → Value → Int} {L : Link} {R : InputRead} {c x : Id}
    (hg : L.capG R c x = none) (hp : capPlain (L.ltTy c x) = true) {Cd : Vals} {K : CMap} {C : Codes}
    {CT : DCodes} {w v : Value} (hw : Has (L.sig R).kinds Cd ((L.sig R).lamKind c x) w)
    (hv : VK K C ((L.sig R).lamKind c x) w v CT) :
    L.dec O cd R c x v = w := by
  rw [lamKind_plain hg] at hw hv
  simp only [Link.dec, hg]
  unfold decodeK
  have hw0 := has_tdK.mp hw
  have hw' := (has_plain hp hw0).2.2.2 (CodeTy O R L)
  have hex : ∃ u v', Has (L.sig R).cmap.kinds (CodeTy O R L)
      (tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x))) u ∧
      VK (L.sig R).cmap (codesT O R.program cd) (tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)))
        u v' (linkCT O cd R L) ∧ canonD v' = canonD v :=
    ⟨w, v, has_tdK.mpr hw', vk_tdK_mono (fun v h => by rw [vk_plain_eq hp h]; exact vk_plain hp hw0) hv, rfl⟩
  rw [dite_eq_left hex]
  obtain ⟨v', hH, hV, hc⟩ := hex.choose_spec
  have hc' := canon_untdK hv hV hc
  have hH0 := has_tdK.mp hH
  have h1 := vk_plain_eq hp (vk_tdK hV)
  have h2 := vk_plain_eq hp (vk_tdK hv)
  refine capLow_inj hp hH0 hw0 ?_
  rw [← (has_plain hp hH0).2.2.1, ← h1, hc', h2]
  exact (has_plain hp hw0).2.2.1

/-- The kinds of the values of the variables of scalar types that the lambda of the constant `c` captures
(`valKOf`). -/
def Link.capKd (L : Link) (R : InputRead) (c x : Id) : Option ValK :=
  if ((L.la.lookup c).getD []).any (·.1 == x) && (L.capG R c x).isNone && capScalar (L.ltTy c x) then
    some (valKOf (L.ltTy c x))
  else none

/-- The lets of `ds` compute primitive values from those of the variables of the kinds `kd`, each of a
kind (`pkind`) other than `.other`, which the following lets read. -/
def letsPk : (Id → Option ValK) → List (Id × Expr) → Bool
  | _, [] => true
  | kd, (x, e) :: ds => match pkind kd e with
    | some κ => decide (κ ≠ .other) && letsPk (fun y => if y = x then some κ else kd y) ds
    | none => false

/-- The kinds of the values of the variables under the lets `ds`, where those of the variables around them
are of the kinds `kd`. -/
def letKd : (Id → Option ValK) → List (Id × Expr) → Id → Option ValK
  | kd, [] => kd
  | kd, (x, e) :: ds => letKd (fun y => if y = x then pkind kd e else kd y) ds

/-- The type of all the values of a kind, of integers and of Booleans. -/
def valKTy : ValK → Option Ty
  | .int => some .IntegerType
  | .bool => some .BooleanType
  | _ => none

/-- The types of the variables that the lets `ds` bind, of integers and Booleans. -/
def letTys (kd : Id → Option ValK) (ds : List (Id × Expr)) : List (Id × Ty) :=
  (ds.map Prod.fst).filterMap fun x => ((letKd kd ds x).bind valKTy).map (x, ·)

section CodeEq
variable {K : CMap} {C C' : Codes} {CT : DCodes} {R R' : LK → Value → Value → Prop}

mutual
/-- `Own.AnyR` reads the codes only, not the representatives. -/
theorem anyR_codeEq (hC : C.code = C'.code) (h : ∀ k v v', R k v v' → R' k v v') :
    ∀ {v v' : Value}, Own.AnyR K C R v v' → Own.AnyR K C' R' v v'
  | _, _, .prim h' => .prim h'
  | _, _, .adt h' hs => .adt h' (anyRs_codeEq hC h hs)
  | _, _, .tuple hs => .tuple (anyRs_codeEq hC h hs)
  | _, _, .code h' hb => .code (show C'.code _ = _ by rw [← hC]; exact h') hb
  | _, _, .prop p p' e e' => .prop p p' e e'
  | _, _, .kind hk htf h' => .kind hk htf (h _ _ _ h')
theorem anyRs_codeEq (hC : C.code = C'.code) (h : ∀ k v v', R k v v' → R' k v v') :
    ∀ {vs vs' : List Value}, Own.AnyRs K C R vs vs' → Own.AnyRs K C' R' vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h' hs => .cons (anyR_codeEq hC h h') (anyRs_codeEq hC h hs)
end

theorem codesAt_codeEq (hC : C.code = C'.code) (h : Id) : (codesAt CT h C).code = (codesAt CT h C').code := by
  simp only [codesAt, hC]

theorem codeR_codeEq {D D' : Codes} (hC : D.code = D'.code) {v v' : Value} :
    Own.CodeR D v v' → Own.CodeR D' v v'
  | .mk hj hb => .mk (show D'.code _ = _ by rw [← hC]; exact hj) hb

theorem vkF_codeEq (hC : C.code = C'.code) (h : ∀ k v v', R k v v' → R' k v v') {k : LK} {v v' : Value}
    (hv : Own.VKF K C CT R k v v') : Own.VKF K C' CT R' k v v' := by
  cases k
  case any => exact anyR_codeEq hC h hv
  case data => exact Own.dataR_mono h hv
  case tuple => cases v <;> cases v' <;> first | exact hv.elim | exact Own.rels_mono h hv
  case tupd => cases v <;> cases v' <;> first | exact hv.elim | exact ⟨hv.1, Own.rels_mono h hv.2⟩
  case mset => cases v <;> cases v' <;> first | exact hv.elim | exact pm_mono (h _) hv
  case mmap => cases v <;> cases v' <;> first | exact hv.elim | exact ⟨hv.1, mapLooks_mono (h _) (h _) hv.2⟩
  case code g => exact codeR_codeEq (codesAt_codeEq hC g) hv
  case fn g n =>
    obtain ⟨j, ps, h1, h2⟩ := hv
    exact ⟨j, ps, codeR_codeEq (codesAt_codeEq hC g) h1, h2⟩
  all_goals exact hv

theorem vkn_codeEq (hC : C.code = C'.code) :
    ∀ (n : Nat) {k : LK} {v v' : Value}, Own.VKn K C CT n k v v' → Own.VKn K C' CT n k v v'
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => vkF_codeEq hC (fun _ _ _ => vkn_codeEq hC n) h

/-- **What values are lowered to without their representatives reads the codes only.** -/
theorem ownVK_codeEq (hC : C.code = C'.code) {k : LK} {v v' : Value} (h : Own.VK K C k v v' CT) :
    Own.VK K C' k v v' CT := by
  obtain ⟨n, h⟩ := Own.vk_iff_vkw.mp h
  exact Own.vk_iff_vkw.mpr ⟨n, vkn_codeEq hC n h⟩

end CodeEq

/-- The values of an `ownTy` type are their own representatives. -/
theorem repV_ownTy {rep : Id → List Ty → List Value → List Value} {O : Oracle} {P : Program}
    (hrep : ∀ c tps vs, sort_equality P c = none → rep c tps vs = vs) {T : Ty} (hT : ownTy P T = true)
    {v : Value} (h : Inox.Quotient.HasE O P T v) : RepV rep v v := by
  simp only [ownTy, Bool.and_eq_true, List.all_eq_true] at hT
  exact repV_of_hasE hrep hT.2 h hT.1

/-- **A value of an `ownTy` type is lowered as it is with the codes of `codesT`**, whatever the
representatives of `C`, where these are those of the values of sorts without an equality. -/
theorem vk_codesT_of_own [ByResults] {O : Oracle} {P : Program} {cd : Ty → Value → Int} {K : CMap} {C : Codes}
    {CT : DCodes} (hrep : ∀ c tps vs, sort_equality P c = none → C.rep c tps vs = vs)
    (hC : C.code = (codesT O P cd).code) {T : Ty} (hT : ownTy P T = true) {w : Value} (hE : Inox.Quotient.HasE O P T w)
    {k : LK} {v : Value} (h : VK K C k w v CT) : VK K (codesT O P cd) k w v CT := by
  obtain ⟨w', hr, ho⟩ := vk_rep.mp h
  obtain rfl := repV_det hr (repV_ownTy hrep hT hE)
  exact (vk_own codesT_plain).mpr (ownVK_codeEq hC ho)

/-- The lambdas that the link names by codes are variables of the query (`Link.lc`), or functions of
the query that the certificate lifts them to (`Link.lf`), those of `Link.lc` without lets around them,
those of `Link.lf` with lets of scalars computed from the scalars that they capture (`letsPk`). Those of `Link.lc`
capture variables of `capPlain` types and function values of the input only (`Link.capsPlain`), those of
`Link.lf` variables of `Link.capQ`. Both are lambdas of the input that the query may name by codes
(`InputRead.codes`), with dispatchers of the variables or that the certificate states, whose function
values have their types. Their other names (`Link.lr`) are such lambdas up to the names of the
variables that they bind, or once simplified (`lrCheck`). The link names no lambdas by closures. -/
def lamsClosed [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  L.lc.all (fun p => lcCheck R r L p && L.capsPlain R r p.1 &&
    (coreVars r).any (·.1 == p.1) && R.codes (.Lambda p.2.1 p.2.2.1) &&
    (L.clTyped R p.2.2.2 || L.lcTyped R p.2.2.2) &&
    (L.ψ.map Prod.snd ++ L.wa.map Prod.fst).contains p.2.2.2) &&
  L.lf.all (fun p => lfCheck R r L p && letsPk (L.capKd R p.1) ((L.ld.lookup p.1).getD []) &&
    L.capsQ R p.1 &&
    R.codes (.Lambda p.2.1 p.2.2.1) && (L.clTyped R p.2.2.2 || L.lcTyped R p.2.2.2) &&
    (L.ψ.map Prod.snd ++ L.wa.map Prod.fst).contains p.2.2.2) &&
  L.lr.all (fun p => lrCheck R L p && R.codes (.Lambda p.2.1 p.2.2) && (L.lc.lookup p.1).isSome) &&
  L.lm.isEmpty

theorem lamsClosed_spec [ByResults] {R : InputRead} {r : TermSteps} {L : Link} (h : lamsClosed R r L = true) :
    (∀ p ∈ L.lc, lcCheck R r L p = true ∧ L.capsPlain R r p.1 = true ∧
      p.1 ∈ (coreVars r).map Prod.fst ∧ R.codes (.Lambda p.2.1 p.2.2.1) = true ∧
      (L.clTyped R p.2.2.2 = true ∨ L.lcTyped R p.2.2.2 = true) ∧
      p.2.2.2 ∈ L.ψ.map Prod.snd ++ L.wa.map Prod.fst) ∧
    (∀ p ∈ L.lf, lfCheck R r L p = true ∧ letsPk (L.capKd R p.1) ((L.ld.lookup p.1).getD []) = true ∧
      L.capsQ R p.1 = true ∧
      R.codes (.Lambda p.2.1 p.2.2.1) = true ∧
      (L.clTyped R p.2.2.2 = true ∨ L.lcTyped R p.2.2.2 = true) ∧
      p.2.2.2 ∈ L.ψ.map Prod.snd ++ L.wa.map Prod.fst) ∧
    (∀ p ∈ L.lr, lrCheck R L p = true ∧ R.codes (.Lambda p.2.1 p.2.2) = true ∧
      (L.lc.lookup p.1).isSome = true) ∧ L.lm = [] := by
  simp only [lamsClosed, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, h.2⟩
  · obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h.1.1.1 p hp
    obtain ⟨q, hq, he⟩ := List.any_eq_true.mp h3
    exact ⟨h1, h2, List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp he⟩, h4, Bool.or_eq_true_iff.mp h5,
      List.contains_iff_mem.mp h6⟩
  · obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h.1.1.2 p hp
    exact ⟨h1, h2, h3, h4, Bool.or_eq_true_iff.mp h5, List.contains_iff_mem.mp h6⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h.1.2 p hp
    exact ⟨h1, h2, h3⟩

/-- **What `lamsClosed` says of a lambda that the link names by a code**, of `Link.lc` or of `Link.lf`. -/
theorem lamsClosed_lam [ByResults] {R : InputRead} {r : TermSteps} {L : Link} (h : lamsClosed R r L = true)
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) :
    LamTOk R L c ps b g ∧ letsPk (L.capKd R c) ((L.ld.lookup c).getD []) = true ∧
      (L.lc.lookup c ≠ none → L.ld.lookup c = none) ∧ L.capsQ R c = true ∧ R.codes (.Lambda ps b) = true ∧
      (L.clTyped R g = true ∨ L.lcTyped R g = true) ∧ g ∈ L.ψ.map Prod.snd ++ L.wa.map Prod.fst := by
  obtain ⟨hlc, hlf, -, -⟩ := lamsClosed_spec h
  cases hc : L.lc.lookup c with
  | some q =>
    rw [hc] at hg
    cases hg
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hlc _ (Inox.Lowered.mem_of_lookup hc)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := lcCheck_spec h1
    exact ⟨lamTOk_of_lc h1, by rw [hld]; rfl, fun _ => hld, capsQ_of_capsPlain h2, h4, h5, h6⟩
  | none =>
    rw [hc] at hg
    replace hg : L.lf.lookup c = some (ps, b, g) := hg
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hlf _ (Inox.Lowered.mem_of_lookup hg)
    exact ⟨lamTOk_of_lf h1, h2, fun h => absurd rfl h, h3, h4, h5, h6⟩

/-- Whether the dispatcher `g` never gets stuck: functions are total, and Inox types the function values that
it applies, so that their applications to values of the types of their parameters have results. -/
def Link.totalDisp (L : Link) (R : InputRead) (g : Id) : Bool :=
  R.total && ((L.sig R).apps g).isSome && L.clTyped R g

/-- Whether the graph of the query answers `g` and never gets stuck: a class function (`Link.absFn`) that isn't to get
stuck (`Link.partFn`), a dispatcher of `Link.totalDisp`, or a function that says where applications fail (`Link.nf`). -/
def Link.neverStuck (L : Link) (R : InputRead) (g : Id) : Bool :=
  L.absFn g && !L.partFn g || L.totalDisp R g || L.nf.any (·.1 == g)

/-- The type of the values of the instance `i`. -/
def Link.clsTyD (L : Link) (R : InputRead) (i : Id) : Ty := .ADTType (L.srt i) (L.instTargs R i)

/-- The constructors of the input of the sort of the instance `i`, with the kinds of their fields. -/
def Link.ctorFields (L : Link) (R : InputRead) (i : Id) : List (Id × List LK) :=
  R.ctors.filterMap fun
    | .Constructor c s fs => if s == L.srt i then some (c, (L.instFields R i fs).map (L.fieldKind R i)) else none

/-- The instances of datatypes with fields of function values (`Link.fnSorts`) whose values the query
doesn't compare, whose sorts have no equality of their own, and whose fields hold integers, Booleans, function values
and values of such datatypes: those whose values dispatchers of classes may take and give (`clsDataB`). -/
def Link.clsSortL (L : Link) (R : InputRead) : List Id :=
  let S := (L.fnSorts R).filter fun i =>
    !Inox.Quotient.cmpT (Inox.Quotient.cmpSorts R.program) false (L.clsTyD R i) && !sortEq (pSs R.program) (L.srt i)
  filterFix (fun S i => (L.ctorFields R i).all fun p => p.2.all fun
    | .int | .bool | .code _ => true
    | .data s => S.contains s
    | _ => false) (S.length + 1) S

/-- Membership in `Link.clsSortL`. -/
def Link.clsSorts (L : Link) (R : InputRead) (i : Id) : Bool := (L.clsSortL R).contains i

/-- The dispatchers of the codes in the fields of the values of the instances of `Link.clsSorts`. -/
def Link.clsCodes (L : Link) (R : InputRead) : List Id :=
  (L.clsSortL R).flatMap fun i => (L.ctorFields R i).flatMap fun p => codesIns [] p.2

/-- The instances `Is`, with those of the fields of their values that may hold function values, up to `n` times over. -/
def Link.heldIds (L : Link) (R : InputRead) : Nat → List Id → List Id
  | 0, Is => Is
  | n + 1, Is =>
    let Is' := (Is ++ Is.flatMap fun i => (L.ctorFields R i).flatMap fun p => heldDatas (L.dataKind R) p.2).eraseDups
    if Is'.length == Is.length then Is else L.heldIds R n Is'

/-- The values of the datatype `s` at the type arguments `Us`, of no invariant, hold function values and values of quotients,
in fields of types of `heldTyOk` and of kinds of `heldK`, and the query applies these function values by dispatchers whose
function values have results of their types. -/
def Link.heldMix (L : Link) (R : InputRead) (s : Id) (Us : List Ty) : Bool :=
  let i := L.nm s (erase_all Us)
  let S := heldTyList R.ctors R.sorts 100 [.ADTType s Us]
  let Ds := L.heldIds R 100 [i]
  let dc := (Ds.flatMap fun i => (L.ctorFields R i).flatMap fun p => codesIns [] p.2).eraseDups
  (!L.noFnVarTy R (.ADTType s Us) || R.clTy (.ADTType s Us) && L.innerTy R (.ADTType s Us) (.ADTType s Us) &&
      (L.fnK R (.ADTType s Us)).isSome) &&
    R.takesFns && (!R.total || R.looseArgs || tysEqB (erase_all Us) Us) && Us.all (closedIn 99 []) &&
    S.all (heldTyOk R.ctors R.sorts (L.μ.map fun p => unRich p.1) S) && Ds.contains i &&
    (Ds.all fun i => R.ctors.all fun (.Constructor _ s fs) => s != L.srt i ||
      heldKs Ds dc (L.dataKind R) ((L.instFields R i fs).map (L.fieldKind R i))) &&
    dc.all fun g => L.disps.contains g && L.lcTyped R g

/-- The variables of the input of the type `T` hold function values next to scalars (`Link.clsSorts`), which the query
applies by dispatchers whose function values have results of their types (`Link.lcTyped`), or next to values of quotients
too (`Link.heldMix`). -/
def Link.heldVar (L : Link) (R : InputRead) : Ty → Bool
  | .ADTType s Us => !L.noFnVarTy R (.ADTType s Us) && L.clsSorts R (L.nm s (erase_all Us)) && R.takesFns &&
      (!R.total || R.looseArgs || tysEqB (erase_all Us) Us) &&
      ((L.clsCodes R).all fun g => L.disps.contains g && L.lcTyped R g) || L.heldMix R s Us
  | _ => false

/-- `linkCheckWith` for a link that lowers no function value but variables, of an input whose variables
are scalars, datatypes, sets, maps and functions, and which the query reads by no witness. The values are
typed whatever the invariants of their sorts. Of the functions that no equation defines, only the class
functions of quotients and the dispatchers of total functions (`Link.neverStuck`), and those that the link lowers from the input by their bodies
(`safeFree`) may be marked to never get stuck. Its
extensional equalities of values of the kinds of `xq` are lowered to equalities (`quotPlow`). Where the
lowering has to keep what gets stuck under partial functions (`InputRead.keepStuck`), the graph of the query
answers the calls that get stuck too (`Inox.Lowered.ansGraph`). -/
def firstOrderCheck [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (xq : LK → Bool := fun _ => false)
    (M : List (Id × List Ty × Id) := []) : Bool :=
  linkCheckOn (coreVars r) (firstOrderArm R r L xq M) R r L (L.neverStuck R) &&
  setPartsOk (dataOf r) (queryVars r) (setElTy R r L) (coreSets R r L) [] (setPartsR r) && L.firstOrder && (L.wkeys R).isEmpty &&
  R.vars.all (fun p => dataVarTy R L p.2 || fnVarQ R L p && (!R.loose p.2 || resFnTy R p.2)) &&
  R.vars.all (fun p => compsAll (fun T => !L.heldComp R T || L.heldVar R T) p.2) &&
  (typedCheckW (ownInvFn R r L) (fun _ => none) R r L &&
    L.quots.all fun Q => Q.invs.all fun (_, y, _) => matchedVar R L y) &&
  (noAdtWits R L && (r.safe.all (fun g => L.neverStuck R g || !L.answers g && !L.absFn g) && matchOk R r L M)) &&
  ((freeSigs r).all (fun s => !s.app && !s.fail && !s.ord) && lamsClosed R r L)

/-- An environment that is lowered as the one with the representatives of its values. -/
theorem envOk_reps {G : Graph} {O : Oracle} {P P0 : Program} {K : CMap} {C : Codes}
    {T : Id → List Ty → Option (Id × List LK)} {Cd Cd0 : Vals} {B : Int}
    {Γ : Id → Option (Expr × LK)} {bs bsR : List Binding} {env0 env' : Env} {CT : DCodes} {G0 : Graph}
    (hRs : RepsSmaller C.rep) (hE0 : EnvOk G0 O P0 K C.flat T Cd0 B Γ (.Env [] bs) env0 CT)
    (hER : EnvOk G O P K C.flat T Cd0 B Γ (.Env [] bsR) env' CT)
    (hbs : ∀ x v, lookup_var bs x = .Ok v → lookup_var bsR x = .Ok (repOf C.rep v))
    (hH : ∀ x y k v, Γ x = some (y, k) → lookup_var bs x = .Ok v → Has T Cd0 k v → Has T Cd k v) :
    EnvOk G O P K C T Cd B Γ (.Env [] bs) env' CT := by
  intro x y k hx
  obtain ⟨v, hv, hh, -⟩ := hE0 x y k hx
  obtain ⟨w, hw, -, v', hvk, he⟩ := hER x y k hx
  have := (hbs x v hv).symm.trans hw
  cases this
  exact ⟨v, hv, hH x y k v hx hv hh, v', vk_flat.mpr ⟨_, repOf_spec hRs v, hvk⟩, he⟩

/-- The types of scalars, datatypes, sets and maps aren't types of functions. -/
theorem not_funArrow_of_data {T : Ty} (h : isFoTy T = true) :
    isFunArrow T = false := by
  cases T <;> simp_all [isFoTy, isCollTup, isPrimTy, isDataTy, isConvTy, isSetMapTy, isFunArrow]

theorem bind_repOf {rep : Id → List Ty → List Value → List Value} : ∀ {xs : List Id} {vs : List Value}
    {bs : List Binding}, bind_all xs vs = .Ok bs → ∃ bsR, bind_all xs (vs.map (repOf rep)) = .Ok bsR ∧
      ∀ x v, lookup_var bs x = .Ok v → lookup_var bsR x = .Ok (repOf rep v)
  | [], [], _, h => by
    simp only [bind_all, Result.Ok.injEq] at h
    subst h
    exact ⟨[], by simp [bind_all], fun x v h => by simp [lookup_var] at h⟩
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | y :: xs, a :: vs, bs, h => by
    rw [bind_all] at h
    split at h
    · next bs0 h0 =>
      simp only [Result.Ok.injEq] at h
      subst h
      obtain ⟨bsR, h1, h2⟩ := bind_repOf (rep := rep) h0
      refine ⟨.Binding y (repOf rep a) :: bsR, by simp [bind_all, h1], fun x v hx => ?_⟩
      simp only [lookup_var] at hx ⊢
      split at hx
      · next he => cases hx; simp [he]
      · next he => simp only [he, dite_false]; exact h2 x v hx
    all_goals cases h

theorem noFn_fields {O : Oracle} {R : InputRead} {cs : List Constructor} {ss : List ADTSort}
    {σ σ' : List (Id × Ty)} {tps Us : List Ty} : ∀ {fs : List Param} {vs : List Value},
    (fs.all fun | .Param _ T => !isArrow T) = true → OfTys cs ss (substParams σ fs) vs →
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => isArrow T0 = true → fnFieldOk R σ' T0 = true →
          (R.total = true → tps = Us) →
          FunPlain O R (fnFieldTy (arrowAt σ' T0)) w ∧
            ∀ E, O.has_type R.program (.Env [] E) w (erase (fnFieldTy (arrowAt σ' T0))) = true) fs vs
  | [], _, _, h => by cases h; exact .nil
  | .Param _ T :: fs, _, hf, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hf
    cases h with
    | cons _ hr =>
      exact .cons (fun ha => by rw [hf.1] at ha; cases ha) (noFn_fields hf.2 hr)

mutual
/-- Tuples of scalars, datatypes, sets and maps have no function values as components. -/
theorem compFn_none {O : Oracle} {R : InputRead} : ∀ {T : Ty}, collTupTy T = true → ∀ v, CompFn O R T v
  | .TupleType _, h, v => by
    cases v <;> simp only [CompFn]
    exact compFns_none (by simpa only [collTupTy] using h) _
  | .FunctionType _ _, h, _ | .PiType _ _, h, _ => by simp [collTupTy, isPrimTy, isDataTy, isSetMapTy] at h
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .BVType _ _, _, _ | .StringType, _, _
  | .ADTType _ _, _, _ | .TypeParameter _, _, _ | .SetType _, _, _ | .MapType _ _, _, _ => by simp only [CompFn]
theorem compFns_none {O : Oracle} {R : InputRead} : ∀ {Ts : List Ty}, collTupTys Ts = true →
    ∀ vs, CompFns O R Ts vs
  | [], _, _ => by simp only [CompFns]
  | _ :: _, h, [] => by simp only [CompFns]
  | _ :: _, h, _ :: _ => by
    simp only [collTupTys, Bool.and_eq_true] at h
    simp only [CompFns]
    exact ⟨compFn_none h.1 _, compFns_none h.2 _⟩
end

/-- `compsAll` of a component that is no tuple. -/
theorem compsAll_at {f : Ty → Bool} {T U : Ty} {v u : Value} (h : CompAt T v U u) (hU : ∀ Us, U ≠ .TupleType Us)
    (hT : compsAll f T = true) : f U = true := by
  induction h with
  | @self T v => cases T <;> first | exact absurd rfl (hU _) | simpa only [compsAll] using hT
  | head _ ih =>
    simp only [compsAll, compsAlls, Bool.and_eq_true] at hT
    exact ih hU hT.1
  | tail _ ih =>
    simp only [compsAll, compsAlls, Bool.and_eq_true] at hT
    exact ih hU (by simpa only [compsAll] using hT.2)

/-- A component of a datatype that `Link.compArg` takes but `Link.dataArg` doesn't is of an instance with function values. -/
theorem compArg_held {R : InputRead} {L : Link} {s i : Id} {Us : List Ty} (h : L.compArg R s Us = some i)
    (hk : L.dataKind R i = false) : (L.dataArg R s Us).isNone = true ∧ L.heldComp R (.ADTType s Us) = true := by
  obtain ⟨rfl, hi, hd | ⟨-, hfs, -⟩⟩ := compArg_spec h
  · rw [hd] at hk; cases hk
  refine ⟨by simp [Link.dataArg, hk], ?_⟩
  cases hn : L.noFnVarTy R (.ADTType s Us) with
  | false => simp [Link.heldComp, hn]
  | true => rw [noFnVarTy_fnSort hn hi hk] at hfs; cases hfs

/-- What is said of the components with function values, of datatypes, of the value `v` of the type `T`, which Inox
types. -/
def HeldComps (O : Oracle) (L : Link) (R : InputRead) (T : Ty) (v : Value) (Q : Id → List Ty → Value → Prop) : Prop :=
  ∀ s Us u, CompAt T v (.ADTType s Us) u → L.heldComp R (.ADTType s Us) = true →
    (∃ n, ∀ U ∈ Us, closedIn n [] U = true) → (∃ E, O.has_type R.program (.Env [] E) u (.ADTType s Us) = true) → Q s Us u

mutual
/-- The representative of a value of a type of tuples has the typed components with function values that the value has,
where their representatives are typed. -/
theorem heldAt_rep {O : Oracle} {R : InputRead} {L : Link} {rep : Id → List Ty → List Value → List Value} :
    ∀ {T : Ty} {k : LK} {v w : Value}, compKind (L.compArg R) (L.compFn R) T = some k → collTupTy T = true →
      HeldAt O R (fun s Us => (L.dataArg R s Us).isNone) T v → RepV rep v w →
      HeldComps O L R T v (fun s Us u => ∀ w, RepV rep u w → ∃ E, O.has_type R.program (.Env [] E) w (.ADTType s Us) = true) →
      HeldAt O R (fun s Us => (L.dataArg R s Us).isNone) T w
  | .TupleType Ts, _, v, _, hk, hT, hH, hr, hQ => by
    simp only [compKind, Option.map_eq_some_iff] at hk
    obtain ⟨ks, hks, -⟩ := hk
    simp only [collTupTy] at hT
    cases hr with
    | tuple hr =>
      simp only [HeldAt] at hH ⊢
      exact heldsAt_rep hks hT hH hr hQ
    | leaf _ => exact hH
    | _ => simp only [HeldAt]
  | .ADTType s Us, _, v, _, hk, _, hH, hr, hQ => by
    simp only [compKind, Option.map_eq_some_iff] at hk
    obtain ⟨i, hi, -⟩ := hk
    simp only [HeldAt] at hH ⊢
    intro hF
    obtain ⟨hcl, ht⟩ := hH hF
    have hnk : L.dataKind R i = false := by
      cases hd : L.dataKind R i with
      | false => rfl
      | true =>
        obtain ⟨rfl, hi, -⟩ := compArg_spec hi
        simp [Link.dataArg, hd, hi] at hF
    exact ⟨hcl, hQ s Us v .self (compArg_held hi hnk).2 hcl ht _ hr⟩
  | .RefinementType _ _ _, _, _, _, _, hT, _, _, _ => by simp [collTupTy, isPrimTy, isDataTy, isSetMapTy] at hT
  | .IntegerType, _, _, _, _, _, _, _, _ | .BooleanType, _, _, _, _, _, _, _, _ | .UnitType, _, _, _, _, _, _, _, _
  | .CharType, _, _, _, _, _, _, _, _ | .RealType, _, _, _, _, _, _, _, _ | .StringType, _, _, _, _, _, _, _, _
  | .BVType .., _, _, _, _, _, _, _, _ | .FPType .., _, _, _, _, _, _, _, _ | .RoundingModeType, _, _, _, _, _, _, _, _
  | .PropType, _, _, _, _, _, _, _, _ | .TypeParameter _, _, _, _, _, _, _, _, _ | .SetType _, _, _, _, _, _, _, _, _
  | .BagType _, _, _, _, _, _, _, _, _ | .MapType .., _, _, _, _, _, _, _, _ | .FunctionType .., _, _, _, _, _, _, _, _
  | .PiType .., _, _, _, _, _, _, _, _ | .SigmaType .., _, _, _, _, _, _, _, _ => by simp [HeldAt]
/-- `heldAt_rep` of each component. -/
theorem heldsAt_rep {O : Oracle} {R : InputRead} {L : Link} {rep : Id → List Ty → List Value → List Value} :
    ∀ {Ts : List Ty} {ks : List LK} {vs ws : List Value}, compKinds (L.compArg R) (L.compFn R) Ts = some ks →
      collTupTys Ts = true → HeldsAt O R (fun s Us => (L.dataArg R s Us).isNone) Ts vs → RepVs rep vs ws →
      HeldComps O L R (.TupleType Ts) (.TupleV vs) (fun s Us u => ∀ w, RepV rep u w → ∃ E, O.has_type R.program (.Env [] E) w (.ADTType s Us) = true) →
      HeldsAt O R (fun s Us => (L.dataArg R s Us).isNone) Ts ws
  | [], _, _, _, _, _, _, _, _ => by simp [HeldsAt]
  | _ :: _, _, _, _, _, _, _, .nil, _ => by simp [HeldsAt]
  | T :: Ts, _, _, _, hk, hT, hH, .cons h hs, hQ => by
    simp only [compKinds] at hk
    split at hk
    · next k ks h1 h2 =>
      simp only [collTupTys, Bool.and_eq_true] at hT
      simp only [HeldsAt] at hH ⊢
      exact ⟨heldAt_rep h1 hT.1 hH.1 h fun s Us u hu => hQ s Us u (.head hu),
        heldsAt_rep h2 hT.2 hH.2 hs fun s Us u hu => hQ s Us u (.tail hu)⟩
    · cases hk
end

mutual
/-- A value of a type of tuples is of the kinds of its components for the function values of `Cd`, where its components
with function values are, and the typed values without function values. -/
theorem comp_has_cd {O : Oracle} {R : InputRead} {L : Link} {Cd0 Cd : Vals}
    (hHas : ∀ k v T E, O.has_type R.program E v T = true → contains_function v = false →
      Has (L.sig R).kinds Cd0 k v → Has (L.sig R).kinds Cd k v) :
    ∀ {T : Ty} {k : LK} {v : Value}, compKind (L.compArg R) (L.compFn R) T = some k → plainTupTy T = true →
      HeldAt O R (fun _ _ => true) T v → HeldComps O L R T v (fun s Us u => Has (L.sig R).kinds Cd (.data (L.nm s (erase_all Us))) u) →
      Has (L.sig R).kinds Cd0 k v → Has (L.sig R).kinds Cd k v
  | .IntegerType, _, _, hk, _, _, _, h => by cases hk; cases h; exact .int _
  | .BooleanType, _, _, hk, _, _, _, h => by cases hk; cases h; exact .bool _
  | .RealType, _, _, hk, _, _, _, h => by cases hk; cases h with | real h => exact .real h
  | .StringType, _, _, hk, _, _, _, h => by cases hk; cases h with | str h => exact .str h
  | .BVType s w, _, _, hk, _, _, _, h => by
    cases s <;> cases hk
    cases h with | bv h => exact .bv h
  | .ADTType s Us, _, v, hk, _, hH, hQ, h => by
    simp only [compKind, Option.map_eq_some_iff] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    simp only [HeldAt] at hH
    obtain ⟨hcl, E, ht⟩ := hH trivial
    cases hd : L.dataKind R i with
    | true =>
      have : ByResults := ⟨false, [], []⟩
      exact hHas _ _ _ _ ht (dataKind_noClo hd h) h
    | false => exact (compArg_spec hi).1 ▸ hQ s Us v .self (compArg_held hi hd).2 hcl ⟨E, ht⟩
  | .TupleType Ts, _, _, hk, hT, hH, hQ, h => by
    simp only [compKind, Option.map_eq_some_iff] at hk
    obtain ⟨ks, hks, rfl⟩ := hk
    exact comps_has_cd hHas hks (by simpa only [plainTupTy] using hT) hH hQ h
  | .FunctionType _ _, _, _, _, hT, _, _, _ | .PiType _ _, _, _, _, hT, _, _, _ => by
    simp [plainTupTy, isPrimTy, isDataTy] at hT
/-- `comp_has_cd` of each component. -/
theorem comps_has_cd {O : Oracle} {R : InputRead} {L : Link} {Cd0 Cd : Vals}
    (hHas : ∀ k v T E, O.has_type R.program E v T = true → contains_function v = false →
      Has (L.sig R).kinds Cd0 k v → Has (L.sig R).kinds Cd k v) :
    ∀ {Ts : List Ty} {ks : List LK} {v : Value}, compKinds (L.compArg R) (L.compFn R) Ts = some ks →
      plainTupTys Ts = true → HeldAt O R (fun _ _ => true) (.TupleType Ts) v →
      HeldComps O L R (.TupleType Ts) v (fun s Us u => Has (L.sig R).kinds Cd (.data (L.nm s (erase_all Us))) u) →
      Has (L.sig R).kinds Cd0 (.tuple ks) v → Has (L.sig R).kinds Cd (.tuple ks) v
  | [], _, _, hk, _, _, _, h => by cases hk; cases h; exact .tupleNil
  | T :: Ts, _, _, hk, hT, hH, hQ, h => by
    simp only [compKinds] at hk
    split at hk
    · next k ks h1 h2 =>
      cases hk
      simp only [plainTupTys, Bool.and_eq_true] at hT
      cases h with
      | tupleCons hv hr =>
        simp only [HeldAt, HeldsAt] at hH
        exact .tupleCons (comp_has_cd hHas h1 hT.1 hH.1 (fun s Us u hu => hQ s Us u (.head hu)) hv)
          (comps_has_cd hHas h2 hT.2 (by simpa only [HeldAt] using hH.2) (fun s Us u hu => hQ s Us u (.tail hu)) hr)
    · cases hk
end

/-- The type arguments of a datatype of `Link.heldVar` are erased where functions are total and the semantics admits no
others. -/
theorem heldVar_loose {L : Link} {R : InputRead} {s : Id} {Us : List Ty} (h : L.heldVar R (.ADTType s Us) = true) :
    (!R.total || R.looseArgs || tysEqB (erase_all Us) Us) = true := by
  simp only [Link.heldVar] at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Bool.and_eq_true] at h
    exact h.1.2
  · simp only [Link.heldMix, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.2

/-- The typed values of a datatype with function values of `Link.heldVar` are of its kind for the function values that Inox
types. -/
theorem held_codeTy [ByResults] (off : ¬ByResults.on) {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} [PerLink O R L] (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    {s : Id} {Us : List Ty} {u : Value} {n : Nat} {E : List Binding}
    (h : L.heldVar R (.ADTType s Us) = true) (hcl : ∀ U ∈ Us, closedIn n [] U = true)
    (ht : O.has_type R.program (.Env [] E) u (.ADTType s Us) = true) :
    Has (L.sig R).kinds { CodeTy O R L with coll := fun _ => True } (.data (L.nm s (erase_all Us))) u := by
  have hlo := heldVar_loose h
  cases hnf : L.noFnVarTy R (.ADTType s Us) with
  | false =>
    obtain ⟨_, _, ⟨⟩, hi, hfs⟩ := fnSort_of_var hnf
    have h := (fnSort_of_has_type hO hTW hψ hfs hi hcl
      (fun ht ha => Inox.Lowered.tysEqB_eq (by simpa [ht, ha] using hlo)) ht).1
    exact has_cd_mono (Cd2 := { CodeTy O R L with coll := fun _ => True }) CodeTyE.codeTy (fun _ h => h) (fun _ _ => trivial) h
  | true =>
    simp only [Link.heldVar, hnf, Bool.not_true, Bool.false_and, Bool.false_or, Link.heldMix, Bool.and_eq_true,
      Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hct, hin⟩, k, hk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    have hkA := (fnK_spec hk).2.1
    simp only [kA] at hkA
    split at hkA <;> cases hkA
    exact has_cd_mono (Cd1 := CodeTy O R L) (Cd2 := { CodeTy O R L with coll := fun _ => True }) (fun _ _ h => h) (fun _ h => h)
      (fun _ _ => trivial)
      (innerTy_has hO hTW hk hin rfl ⟨tcv_of_clTy hO hTW hct ht, fun h => absurd h off⟩ ht)

/-- A component of the representative of a tuple is the representative of a component of the tuple. -/
theorem compAt_rep {rep : Id → List Ty → List Value → List Value} {T U : Ty} {w u' : Value} (h : CompAt T w U u') :
    ∀ {v : Value}, RepV rep v w → ∃ u, CompAt T v U u ∧ RepV rep u u' := by
  induction h with
  | self => exact fun hr => ⟨_, .self, hr⟩
  | head _ ih =>
    intro v hr
    cases hr with
    | leaf h => simp [isLeaf] at h
    | tuple hr =>
      cases hr with
      | cons h _ => obtain ⟨u, h1, h2⟩ := ih h; exact ⟨u, .head h1, h2⟩
  | tail _ ih =>
    intro v hr
    cases hr with
    | leaf h => simp [isLeaf] at h
    | tuple hr =>
      cases hr with
      | cons _ hs => obtain ⟨u, h1, h2⟩ := ih (.tuple hs); exact ⟨u, .tail h1, h2⟩

/-- The components of datatypes of a value of `HeldAt` are typed. -/
theorem heldAt_comp {O : Oracle} {R : InputRead} {T U : Ty} {v u : Value} (h : CompAt T v U u)
    (hH : HeldAt O R (fun _ _ => true) T v) : HeldAt O R (fun _ _ => true) U u := by
  induction h with
  | self => exact hH
  | head _ ih => simp only [HeldAt, HeldsAt] at hH; exact ih hH.1
  | tail _ ih => simp only [HeldAt, HeldsAt] at hH; exact ih (by simpa only [HeldAt] using hH.2)

mutual
/-- A value of a type of tuples of scalars and datatypes is of the kind of this type where its components of datatypes are. -/
theorem kA_has_comp {cs : List Constructor} {ss : List ADTSort} {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id} :
    ∀ {T : Ty} {k : LK} {v : Value}, plainTupTy T = true → OfTy cs ss T v → kA τ dom nm cg T = some k →
      (∀ s Us u, CompAt T v (.ADTType s Us) u → OfTy cs ss (.ADTType s Us) u → Has K Cd (.data (nm s Us)) u) → Has K Cd k v
  | .TupleType Ts, _, _, hT, hv, hk, hQ => by
    simp only [kA, Option.map_eq_some_iff] at hk
    obtain ⟨ks, hks, rfl⟩ := hk
    obtain ⟨vs, rfl, hvs⟩ := ofTy_tuple hv
    exact kAs_has_comps (by simpa only [plainTupTy] using hT) hvs hks hQ
  | .ADTType s Us, _, v, _, hv, hk, hQ => by
    simp only [kA] at hk
    split at hk <;> cases hk
    exact hQ s Us v .self hv
  | .IntegerType, _, _, _, hv, hk, _ => by cases hk; cases hv; exact .int _
  | .BooleanType, _, _, _, hv, hk, _ => by cases hk; cases hv; exact .bool _
  | .RealType, _, _, _, hv, hk, _ => by
    cases hk
    cases hv with
    | real hr => obtain ⟨q, rfl, rfl⟩ := hr; exact .real (rat_canon q)
  | .StringType, _, _, _, hv, hk, _ => by cases hk; cases hv with | str h => exact .str h
  | .BVType s w, _, _, _, hv, hk, _ => by
    simp only [kA] at hk
    split at hk <;> cases hk
    cases s <;> cases hv with | bv h => first | exact .bv h | exact .sbv h
  | .TypeParameter a, _, _, _, hv, hk, _ => by
    simp only [kA, Option.map_eq_some_iff] at hk
    obtain ⟨c, -, rfl⟩ := hk
    cases hv
    exact .wrap _
/-- `kA_has_comp` of each component. -/
theorem kAs_has_comps {cs : List Constructor} {ss : List ADTSort} {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id} :
    ∀ {Ts : List Ty} {ks : List LK} {vs : List Value}, plainTupTys Ts = true →
      List.Forall₂ (OfTy cs ss) Ts vs → kAs τ dom nm cg Ts = some ks →
      (∀ s Us u, CompAt (.TupleType Ts) (.TupleV vs) (.ADTType s Us) u → OfTy cs ss (.ADTType s Us) u →
        Has K Cd (.data (nm s Us)) u) → Has K Cd (.tuple ks) (.TupleV vs)
  | [], _, _, _, hv, hk, _ => by cases hk; cases hv; exact .tupleNil
  | T :: Ts, _, _, hT, hv, hk, hQ => by
    simp only [kAs] at hk
    split at hk
    · next k ks h1 h2 =>
      cases hk
      simp only [plainTupTys, Bool.and_eq_true] at hT
      cases hv with
      | cons hv hs =>
        exact .tupleCons (kA_has_comp hT.1 hv h1 fun s Us u hu => hQ s Us u (.head hu))
          (kAs_has_comps hT.2 hs h2 fun s Us u hu => hQ s Us u (.tail hu))
    · cases hk
end

/-- Values of datatypes of no instance of `Link.fnSorts` have no function values (`FieldFns`). -/
theorem fieldFns_none {O : Oracle} {R : InputRead} {L : Link} {T : Ty} (h : L.noFnVarTy R T = true)
    (hT : isFoTy T = true) {v : Value} (hv : OfTy R.ctors R.sorts T v) :
    FieldFns O R T v ∨ ((∀ Ts, T ≠ .TupleType Ts) ∧ L.noFnVarTy R T = true) := by
  cases hv with
  | tuple _ => refine .inl ?_; simp only [FieldFns]; exact compFns_none (by simpa [isFoTy, isCollTup, isPrimTy, isDataTy, isConvTy, isSetMapTy] using hT) _
  | adt => exact .inr ⟨fun _ h => (by cases h), h⟩
  | _ => first | (simp [isFoTy, isCollTup, isPrimTy, isDataTy, isConvTy, isSetMapTy] at hT; done) | (refine .inl ?_; simp only [FieldFns])

theorem forall₂_and_mem {α β : Type} {P Q : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → List.Forall₂ Q xs ys →
      List.Forall₂ (fun x y => P x y ∧ Q x y ∧ x ∈ xs ∧ y ∈ ys) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, .cons h' hs' => .cons ⟨h, h', .head _, .head _⟩
      ((forall₂_and_mem hs hs').imp fun _ _ h => ⟨h.1, h.2.1, .tail _ h.2.2.1, .tail _ h.2.2.2⟩)

theorem forall₂_and_all {α β : Type} {P : α → β → Prop} {Q : β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → (∀ y ∈ ys, Q y) →
      List.Forall₂ (fun x y => P x y ∧ Q y) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hq => .cons ⟨h, hq _ List.mem_cons_self⟩
      (forall₂_and_all hs fun y hy => hq y (List.mem_cons_of_mem _ hy))

section
variable {R : InputRead} {L : Link}


end

section
variable [FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] in
/-- A value without function values is of its kind whatever function values the kinds of function values
have. -/
theorem has_noClo_code {T : Id → List Ty → Option (Id × List LK)} {Cd0 Cd : Vals}
    (hc : ∀ g v, Cd0.code g v → contains_function v = true) (hd : ∀ v, Cd0.data v → Cd.data v)
    (hcl : ∀ xs, Cd0.coll xs → Cd.coll xs)
    {k : LK} {v : Value} (h : Has T Cd0 k v) : contains_function v = false → Has T Cd k v := by
  have mem : ∀ {xs : List Value}, any_contains_function xs = false → ∀ x ∈ xs,
      contains_function x = false := fun {xs} h x hx => by
    induction xs with
    | nil => cases hx
    | cons y ys ih =>
      simp only [any_contains_function, Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact ih h.2 hx
  have memE : ∀ {xs : List MapEntry}, any_contains_function_map xs = false →
      ∀ a b, MapEntry.MapEntry a b ∈ xs → contains_function a = false ∧ contains_function b = false :=
    fun {xs} h a b hx => by
    induction xs with
    | nil => cases hx
    | cons y ys ih =>
      cases y
      simp only [any_contains_function_map, Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp hx with hx | hx
      · cases hx
        simpa [and_assoc] using h.1
      · exact ih h.2 hx
  induction h with
  | int n => exact fun _ => .int n
  | prim h => exact fun _ => .prim h
  | any v => exact fun _ => .any v
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro h
    simp only [contains_function, any_contains_function, Bool.or_eq_false_iff] at h ihr
    exact .tupleCons (ih h.1) (ihr h.2)
  | data hk _ hv ih =>
    intro h
    simp only [contains_function] at h ih
    exact .data hk (ih h) (hd _ hv)
  | code h => exact fun h' => by rw [hc _ _ h] at h'; cases h'
  | wrap i => exact fun _ => .wrap i
  | bool b => exact fun _ => .bool b
  | truth p env => exact fun _ => .truth p env
  | mset _ hA hn hc' ih =>
    intro h
    simp only [contains_function] at h
    exact .mset (fun x hx => ih x hx (mem h x hx)) hA hn (hcl _ hc')
  | mmap _ _ _ hA hB hn hc' ih1 ih2 ih3 =>
    intro h
    simp only [contains_function, Bool.or_eq_false_iff] at h
    exact .mmap (fun a b hm => ih1 a b hm (memE h.1 a b hm).1)
      (fun a b hm => ih2 a b hm (memE h.1 a b hm).2) (ih3 h.2) hA hB hn (hcl _ hc')
  | bv h => exact fun _ => .bv h
  | char h => exact fun _ => .char h
  | unit => exact fun _ => .unit
  | real h => exact fun _ => .real h
  | sbv h => exact fun _ => .sbv h
  | fn h => exact fun h' => by rw [hc _ _ h] at h'; cases h'
  | fp h hc => exact fun _ => .fp h hc
  | rm m => exact fun _ => .rm m
  | str h => exact fun _ => .str h
  | tupd _ ih =>
    intro h
    exact .tupd (ih h)

omit [FunTyping] in
/-- The values of a type that `Link.fnK` gives a kind without function values are of this kind,
whatever function values it has the types of. -/
theorem has_of_fnK {Cd : Vals} (hd : ∀ v, Cd.data v) (hcl : ∀ xs, Cd.coll xs) {T : Ty} {k : LK} (h : L.fnK R T = some k)
    (he : elK (L.sig R).eqSorts k = true) {v : Value} (hv : OfTy R.ctors R.sorts T v) :
    Has (L.sig R).kinds Cd k v := by
  obtain ⟨hkf, hkA, -⟩ := fnK_spec h
  have hA := kindsF_link hkf
  have h1 : Has (L.sig R).kinds ⟨fun _ v => contains_function v = true, fun _ => True, fun _ => True⟩ k v :=
    kA_has hA (fun _ _ _ _ _ _ => by simp [contains_function]) (fun _ _ _ _ _ _ => trivial) (fun _ x _ => (hasColls_true x).collOf) _ v T
      (Nat.lt_succ_self _) hv hkA
  have hf := foV_noClo (has_foV (ElCtors.fo (link_elKinds L R)) h1 (elK_foK he))
  exact has_noClo_code (Cd0 := ⟨fun _ v => contains_function v = true, fun _ => True, fun _ => True⟩)
    (fun _ _ h => h) (fun _ _ => hd _) (fun _ _ => hcl _) h1 hf

omit [FunTyping] in
/-- `RepsTyped` of the datatypes that `M` matches, also of those whose values are lowered along the types
of their fields, gives that of `M`. -/
theorem repsTyped_unRich (hO : O.Sound) {P : Program} {M : List (Ty × Id)}
    {rep : Id → List Ty → List Value → List Value}
    (h : RepsTyped O P (M.map fun p => (unRich p.1, p.2)) rep) : RepsTyped O P M rep := by
  intro c tps vs s args E s' hm ht
  rw [hO.resolve] at hm
  exact h c tps vs s args E s' (by rw [hO.resolve]; exact List.mem_map.mpr ⟨_, hm, rfl⟩) ht

/-- The values of the variables of a solution, where the types of these are scalars, datatypes, sets
and maps, of `Q`, or functions. -/
theorem values_of_firstOrder [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) (hft : R.funTysOk = true)
    {Q : Ty → Prop} (hvT : ∀ p ∈ R.vars, (isFoTy p.2 = true ∧ Q p.2) ∨ isFunArrow p.2 = true)
    {vs : List Value}
    (hvsT : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
        O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
      (R.vars.map fun p => R.tyOf p.1 p.2)) :
    List.Forall₂ (fun v T => (isFoTy T = true ∧ Q T ∧
      OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧ isFnTy T = false) ∨
      (isFunArrow T = true ∧ FunPlain O R T v ∧
        (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) vs
      (R.vars.map Prod.snd) := by
  have hvsE := erased_vars (E0 := fun _ => R.bindsOf vs) hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI := typed_vars_erased (typed_vars hO hTW hft (fun T hc => by simp [tyEnv, hc]) R.vars vs
    (fun _ h => h) (funTyped_vars hO hTW hft R.vars vs (fun _ h => h) (closed_vars hO hTW _ vs hvsT)))
    hvsE
  have key : ∀ {ps : List (Id × Ty)} {us : List Value}, (∀ p ∈ ps, p ∈ R.vars) →
      List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧
        isFnTy T = false) ∨ (FunPlain O R T v ∧ (R.loose T = false →
          ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) us (ps.map Prod.snd) →
      List.Forall₂ (fun v T => (isFoTy T = true ∧ Q T ∧
        OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧ isFnTy T = false) ∨
        (isFunArrow T = true ∧ FunPlain O R T v ∧
          (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) us
        (ps.map Prod.snd) := by
    intro ps
    induction ps with
    | nil => intro us _ h; cases h; exact .nil
    | cons p ps ih =>
      intro us hm h
      cases h with
      | cons h hs =>
        refine .cons ?_ (ih (fun q hq => hm q (.tail _ hq)) hs)
        rcases hvT p (hm p (.head _)) with ⟨hT, hQ⟩ | hT
        · refine .inl ⟨hT, hQ, h.resolve_right fun h => ?_⟩
          have := h.1.1
          revert hT this
          cases p.2 <;> simp [isFoTy, isCollTup, isPrimTy, isDataTy, isConvTy, isSetMapTy, isArrow]
        · refine .inr ⟨hT, h.resolve_left fun h => ?_⟩
          have := h.2.2
          revert hT this
          cases p.2 <;> simp [isFunArrow, isFnTy]
  exact key (fun _ h => h) hvsI

/-- What the lowering of a link of an input without function values but those of its variables and its
lambdas says of the functions, the constructors and the lambdas of the input and the query, on the graphs
`Gs` and `G`, with the codes `C` of the values. -/
structure LinkLowers (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop where
  first : ApplyLams S
  lam : LamOk CT S C Cd Gs G O Ps
  unint : UnintLow CT S C Cd Gs G O Ps
  /-- The functions that constant maps are lowered to calls of are answered with the constant maps. -/
  consts : ∀ g, S.consts g = true → ∃ K V, (∀ K', S.constKey g = some K' → K = K') ∧
    G g = some (Inox.Lowered.constG K V)
  /-- The functions that merges of maps are lowered to calls of evaluate to the merges. -/
  merges : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk
  funs : Funs Gs O Ps P S
  ctors : Ctors Ps P S
  none : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k
  inl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
    ∀ ts, S.inlT f = some ts → ts = tparams
  /-- The refinements of the results of uninterpreted functions hold, the functions that their predicates call are
  lowered without assuming any, and these are lowered as the other functions are. -/
  urefs : UrefsOk S Cd Gs O Ps
  baseFuns : S.urefs ≠ [] → Funs Gs O Ps P S.base
  rfuns : ∀ f o x, S.rfuns f o = some x → S.funs f o = some x
  /-- The functions of the failures of applications don't hold where these have values. -/
  fails : ∀ f g, S.nf f = some g → Inox.Lowered.Evaluated.FailsOf G f g

omit [FunTyping] in
/-- The functions that constant maps are lowered to calls of evaluate to these maps. -/
theorem LinkLowers.constOk {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {CT : DCodes} (H : LinkLowers Gs G O Ps P S C Cd CT) :
    ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g) := fun g h =>
  Inox.Lowered.constOk_of_constG (H.consts g h)

omit [FunTyping] in
/-- What the lowering assumes of the results of uninterpreted functions holds. -/
theorem LinkLowers.refs [ByResults] {Gs G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig}
    [S.Applies Gs] [S.Selects Gs] {C : Codes} {Cd : Vals} {CT : DCodes} (H : LinkLowers Gs G O Ps P S C Cd CT)
    (hO : O.Sound) (hTW : O.TypingWF Ps) (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT) :
    RefsLow CT S C Cd Gs G O Ps P :=
  ⟨H.urefs, fun h => baseSound_applyLams hO hTW H.first H.lam H.unint hAp (H.baseFuns h) H.ctors H.rfuns H.none hsrc H.inl⟩

omit [FunTyping] in
/-- The functions that constant maps are lowered to are those that `constCheck` accepts. -/
theorem firstOrder_consts [ByResults] {xq : LK → Bool} {M : List (Id × List Ty × Id)} (hchk : firstOrderCheck R r L xq M = true) : ∀ c ∈ L.cs, constCheck R r L c = true := by
  simp only [firstOrderCheck, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlink, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
  unfold linkCheckOn at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcsc⟩, -⟩,
    -⟩, -⟩, -⟩, ⟨-, -⟩⟩, ⟨-, -⟩, -⟩ := hlink
  exact hcsc

omit [FunTyping] in
/-- The functions that merges of maps are lowered to are those that `mergeCheck` accepts. -/
theorem firstOrder_merges [ByResults] {xq : LK → Bool} {M : List (Id × List Ty × Id)} (hchk : firstOrderCheck R r L xq M = true) : ∀ m ∈ L.mg, mergeCheck R r L m = true := by
  simp only [firstOrderCheck, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlink, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
  unfold linkCheckOn at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hmgc⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, ⟨-, -⟩⟩, ⟨-, -⟩, -⟩ := hlink
  exact hmgc

omit [FunTyping] in
/-- A link that `firstOrderCheck` accepts has no typing symbols. -/
theorem firstOrder_tys [ByResults] {xq : LK → Bool} {M : List (Id × List Ty × Id)} (hchk : firstOrderCheck R r L xq M = true) : L.tys = [] := by
  simp only [firstOrderCheck, Bool.and_eq_true] at hchk
  have h := hchk.1.1.1.1.1.1.2
  simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, htys⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact htys

/-- What a link that `firstOrderCheck` accepts says of the functions and the constructors. -/
theorem firstOrder_lowers [ByResults] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {xq : LK → Bool} {M : List (Id × List Ty × Id)} (hchk : firstOrderCheck R r L xq M = true) {Gs G : Graph}
    [(L.sig R).Selects Gs] (hquotF : ∀ c fs, CtorIn c fs R.program → (L.sig R).quots c = true →
      ∀ f ∈ fieldNames fs, (L.sig R).quotf f = true)
    (hQ : (L.sig R).hasQuots = true)
    (hGc : ∀ f, selFn R.funs f = false → Gs.call f = none)
    (hGn : ∀ f o g ks k, (L.sig R).funs f o = some (g, ks, k) → Gs f = none → G g = none)
    (hLam : LamOk (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs G O R.program)
    (hUn : UnintLow (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs G O R.program)
    (hUr : UrefsOk (L.sig R) Cd Gs O R.program)
    (hK : ∀ g, (L.sig R).consts g = true → ∃ K V, (∀ K', (L.sig R).constKey g = some K' → K = K') ∧
      G g = some (Inox.Lowered.constG K V))
    (hM : ∀ g kk, (L.sig R).merges g kk = true → MergeOk G O (linkProgram R r L) g kk)
    (hNf : ∀ f g, (L.sig R).nf f = some g → Inox.Lowered.Evaluated.FailsOf G f g) :
    LinkLowers Gs G O R.program (linkProgram R r L) (L.sig R) C Cd
      (linkCT O (linkCd O R.program) R L) := by
  simp only [firstOrderCheck, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlink, -⟩, hFO⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
  unfold linkCheckOn at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hfuns⟩, -⟩, -⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hwl⟩, hrfuns⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, htdc⟩ := hlink
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b R.program ∧
      ∀ ts, (L.sig R).inlT f = some ts → ts = tparams := by
    intro f ps b h
    simp only [Link.sig] at h
    split at h
    · cases h
    split at h
    · next f0 tps ps0 _ _ b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, ⟨_, _, hl⟩, fun ts ht => by simpa [Link.sig, hl] using ht.symm⟩
      · cases h
    · cases h
  exact {
    first := L.sig_firstOrder hFO R hQ
    lam := hLam
    unint := hUn
    consts := hK
    merges := hM
    funs := by
      intro f o g ks k hf
      obtain ⟨h, hn, hm⟩ := funs_name hf
      obtain ⟨hfn, hθ⟩ := nameAt_spec hn
      have hc := hfuns (h, g) hm
      simp only [hfn, hθ, hf] at hc
      exact fun _ => funCheck_sound hO hRsp hTW hc (fun h => by rw [hQ] at h; cases h) hGc
    ctors := ctors_link hquotF rfl hctors (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq)) hσ hfk
      (fun t ht => (htdc t ht).1) (wrapLinkCheck.keys hwl)
    none := fun f o g ks k h h' => .inl (hGn f o g ks k h h')
    inl := hInl
    urefs := hUr
    baseFuns := fun _ f o g ks k hf => by
      obtain ⟨-, h, g0, hn, hm⟩ := rfuns_funs (L := L) (R := R) hf
      obtain ⟨hfn, hθ⟩ := nameAt_spec hn
      have hc := hrfuns (h, g0) hm
      simp only [hfn, hθ, show (L.sig R).rfuns f o = some (g, ks, k) from hf] at hc
      exact fun _ => funCheck_sound hO hRsp hTW hc (fun h => by
        rw [show (L.sig R).base.hasQuots = (L.sig R).hasQuots from rfl, hQ] at h; cases h) hGc
    rfuns := fun f o x h => (rfuns_funs h).1
    fails := hNf }

omit [FunTyping] in
theorem zip_map_mem {α β : Type} {f : α → β} : ∀ {l : List α} {a : α}, a ∈ l → (a, f a) ∈ l.zip (l.map f)
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (zip_map_mem h)

omit [FunTyping] in
/-- The typing symbols of the query hold of every value, where the graph doesn't answer them. -/
theorem typingSyms_true (hsrc : sourceCheck r = true) {G : Graph} {g : Id}
    (hg : g ∈ typingSyms r L) (hG : G g = none) {m : Int} (hm : 1 ≤ m) (v : Value)
    {tys : List TypeBinding} : fcall G O (linkProgram R r L) m g [] tys [v] = .Ok (.BoolV true) := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hs, h⟩ := List.mem_filter.mp hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hnv⟩, hmf⟩, ha⟩, hf⟩, hl⟩, hr⟩, hφ⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hnv : s.noVal.isSome = false := by rw [Option.isSome_eq_false_iff]; exact hnv
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hnd := (sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) (foData_of_check hsrc.1.1.1.1) hsrc.1.1.1.2).nodup
  simp only [sigsR, List.map_append] at hnd
  obtain ⟨-, hnd2, hdis⟩ := List.nodup_append.mp hnd
  have hb : freeBody R L s = none := by
    unfold freeBody
    have : L.φ.find? (·.2 == s.name) = none := by
      rw [List.find?_eq_none]; intro p hp; simpa using hφ p hp
    simp only [this]
  have hd : dfltBody (dataLiterals (dataOf r)) s = .BooleanLiteral true := by
    have hrb : s.ret = .BooleanType := by
      revert hr
      cases s.ret <;> simp
    simp [dfltBody, hrb, literalOf]
  have hp := zip_map_mem (f := fun s => if s.noVal.isSome then selfCall s else (freeBody R L s).getD
    (if mergeFails r L s then .BooleanLiteral false else dfltBody (dataLiterals (dataOf r)) s)) hs
  have hlk : lookup_fun (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) s.name =
      .Ok (.FunDef s.name [] (s.params.map Prod.fst) (s.params.map Prod.snd) s.ret
        (.BooleanLiteral true)) := by
    rw [lookup_fun_append_right _ (fun fd hfd heq => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfd
      exact hdis _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _
        (List.mem_map_of_mem hs) heq)]
    have := lookup_freeDefs hnd2 _ hp (by simp [ha, hf])
    simp only [hnv, hb, Option.getD_none, hmf, Bool.false_eq_true, ite_false, hd] at this
    exact this
  obtain ⟨p, hp1⟩ : ∃ p, s.params = [p] := by
    match h : s.params, hl with
    | [p], _ => exact ⟨p, rfl⟩
  rw [fcallA]
  simp only [show ¬ m ≤ 0 by omega, dite_false, hG, linkProgram, programWithR, hlk, hp1, List.map_cons,
    List.map_nil, bind_all]
  rw [fevalA]

/-- The integer that the function `g` answers `ws` with, or `0`. -/
def answerInt : Option (List Value → Result Value) → List Value → Value
  | some g, ws => match g ws with
    | .Ok (.IntV j) => .IntV j
    | _ => .IntV 0
  | none, _ => .IntV 0

omit [FunTyping] in
theorem answerInt_int (g : Option (List Value → Result Value)) (ws : List Value) : ∃ j, answerInt g ws = .IntV j := by
  unfold answerInt
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- What `firstOrder_model` gives of the value `v` of a variable of the query of the type `T`: the program
types it, and `Own` holds of it, or of its elements where it is a set of values of a type of `ok`. -/
def GoodV (O : Oracle) (P : Program) (D : List Data) (ok : Ty → Bool) (Own : Value → Ty → Prop)
    (v : Value) (T : Ty) : Prop :=
  O.has_type P (.Env [] []) v T = true ∧ HasV D v T ∧ match T with
    | .SetType A => ok A = true → ∀ B xs, v = .SetV B xs → ∀ x ∈ xs, Own x A
    | T => Own v T

/-- The query unfolds the typing of the set `p` of values of `A`, a part of the variable `y`, and `p` has the
value `w` where `y` has the value `v`, of its type `T`. -/
structure SetPart (r : TermSteps) (y : Id) (v : Value) (T : Ty) (p : Expr) (w : Value) (A : Ty) : Prop where
  mem : p ∈ (setPartsR r).map Prod.fst
  root : partRoot p = some y
  ty : varPart (dataOf r) (queryVars r) [] p = some (.SetType A)
  var : (queryVars r).lookup y = some T
  typed : HasV (dataOf r) v T
  val : partV (dataOf r) (fun _ => .Ok v) p = .Ok w
  setTyped : HasV (dataOf r) w (.SetType A)
  part : PartOf (dataOf r) v T w (.SetType A)

omit [FunTyping] in
theorem distinct_tail {P : Program} {n : Int} {x : Value} {xs : List Value}
    (h : distinct_values O P n (x :: xs) = .Ok true) : distinct_values O P n xs = .Ok true := by
  rw [distinct_values] at h
  repeat' split at h
  all_goals first | exact h | cases h

omit [FunTyping] in
/-- What `lowersCheck` accepts evaluates to the lowering of the value of the expression of the input, where
the graph of the query answers the dispatchers of the function values as the input applies these, the
constants of lambdas with the lowerings of their closures and the constant maps (`holds_applyLams`). -/
theorem lowers_applyLams [ByResults] {Gs G : Graph} [G.Reads] [G.Unfolds] {Ps P : Program} {S : LSig}
    [S.Applies Gs] [S.Selects Gs] {C : Codes} {Cd : Vals} {CT : DCodes} {cd : Ty → Value → Int}
    (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps) (hUn : UnintLow CT S C Cd Gs G O Ps)
    (hRf : RefsLow CT S C Cd Gs G O Ps P)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g)) (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk)
    (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hIn : InputOn Gs G O Ps P S C Cd CT cd)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hty : env_types env = []) (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    {e e' : Expr} {k : LK} (h : lowersCheck S 1000 Γ e e' k = true) {fuel : Int} {v : Value}
    (hv : feval Gs O Ps fuel env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' e' = .Ok v' := by
  obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hG hIn.src hAp.ok
    (hUn.uns hS)
    hUn.unsT
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨hLam, fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun g t h => (by rw [hS.apptyp] at h; cases h),
      fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
    hInl
    (hRf.refsOk hS)
    ⟨hM, hK, fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    hRf.2
    (hUn.partialOk hS hAp)
    (hS.tyOk0 hO) fuel.toNat ((lowers_sound _ 1000).1 _ _ _ _ h) B env env' hE hty fuel (Int.self_le_toNat fuel) v hv
  exact ⟨h1, v', h2, max fuel B', h3⟩

/-- **The functions that invariants are lowered to hold of the lowerings of the values of the sorts of
`ownInvFn`**, which are their own representatives, in the program of the query, where the graph `G`
answers no function of its equations. -/
theorem ownInv_low [ByResults] {Gs G : Graph} [G.Reads] [G.Unfolds] [(L.sig R).Applies Gs]
    [(L.sig R).Selects Gs] {C : Codes} {Cd : Vals} {CT : DCodes} {cd : Ty → Value → Int}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hsrc : sourceCheck r = true)
    (hIH : InvsOn Gs O R.program)
    (hL : LinkLowers Gs G O R.program (linkProgram R r L) (L.sig R) C Cd CT)
    (hSrc : Source Gs G O R.program (linkProgram R r L) (L.sig R) C Cd CT)
    (hAp : AppsOk Gs G O R.program (L.sig R) C Cd CT)
    (hGe : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    {I : Id → Option Id}
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hflat : C.flat = codesT O R.program cd)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hHas : ∀ k v T E, O.has_type R.program E v T = true → contains_function v = false →
      Has (L.sig R).kinds { CodeTy O R L with coll := fun _ => True } k v → Has (L.sig R).kinds Cd k v) :
    InvLowR C.rep cd O R.program (linkProgram R r L) (L.sig R).ctors (ownInvFn R r L) ∧
      InvLow cd O R.program (linkProgram R r L) (L.sig R).ctors (ownInvFn R r L) := by
  have key : ∀ s g, ownInvFn R r L s = some g → ∀ (T : Ty) (E : Env) (w : Value),
      O.has_type R.program E w T = true → O.resolve (env_types E) T = .ADTType s [] →
      RepV C.rep w w ∧ ∀ w', LowOf cd (L.sig R).ctors w w' → ∀ E1 y, ∃ fuel, ∀ qa, O.ConsistentC qa →
        eval_with O qa (linkProgram R r L) true fuel (env_bind E1 y w')
          (.FunctionInvocation g [] [.Variable y]) = .Ok (.BoolV true) := by
    intro s g hg T E w hw hres
    obtain ⟨hd, hs, hg⟩ := ownInvFn_spec hg
    have hr := repV_ownSort hTW hO hrep hs hw hres
    refine ⟨hr, fun w' hw' E1 y => ?_⟩
    obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
    have hsrc2 := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc2
    obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
    have hFo := foData_of_check hD'
    have hDo := dataOk_of_check hD'
    have hlow := fun B (hB : fieldTyOk L.μ (.ADTType s []) B = true) =>
      lower_vhL (K := (L.sig R).cmap) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm hRC
        (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) _ w
        (Nat.lt_succ_self _) _ T B E (Nat.lt_succ_self _) hw (by rw [hres]; exact hB) w' (lowOf_all hw')
    obtain ⟨B0, hB0⟩ : ∃ B, fieldTyOk L.μ (.ADTType s []) B = true := by
      obtain ⟨B, -, h⟩ := invLowFnW_ok hg
      exact ⟨B, h⟩
    have hN := dsorts_noCloT (tps := []) hO hTW hd rfl hw2
    have hH := dsorts_has (Cd := { CodeTy O R L with coll := fun _ => True }) (tps := []) hO hTW
      (fun _ _ _ _ _ _ _ => trivial) hd rfl hw2
    have hk : invKind R L s = .data ((L.sig R).instOf s []) := by unfold invKind; rw [hd]; rfl
    have hvk : VK (L.sig R).cmap C (invKind R L s) w w' CT := by
      rw [hk]
      refine vk_flat.mpr ⟨w, hr, ?_⟩
      rw [hflat]
      exact vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R) (fun _ _ h => codeTy_clo h)
        (dsorts_notRich (tps := []) hd) (hlow B0 hB0).1 (dsorts_has (tps := []) hO hTW
          (fun _ _ _ _ _ _ _ => trivial) hd rfl hw2) (.noClo hN)
    exact invLowW_sound hO hTW (invsBool_sound hO) hIH hL.funs hL.ctors hL.none hSrc hAp.ok
      (hL.unint.uns hL.first)
      hL.unint.unsT
      (fun f _ _ _ h => by rw [hL.first.gfuns] at h; cases h)
      ⟨hL.lam, fun t k h => (by rw [hL.first.valKinds] at h; cases h),
        fun g t h => (by rw [hL.first.apptyp] at h; cases h),
        fun t h => (by rw [hL.first.typs] at h; cases h), hL.first.pred⟩
      hL.inl ((hL.refs hO hTW hSrc hAp).refsOk hL.first)
      ⟨hL.merges, hL.constOk, fun g _ h => (by rw [hL.first.fps] at h; cases h)⟩
      (hL.refs hO hTW hSrc hAp).2
      (hL.unint.partialOk hL.first hAp)
      (L.sig_tyOk0 R hO) (sigOk_of_check hDo hFo hS')
      (fun e he => by
        obtain ⟨he, hp⟩ := List.mem_filter.mp he
        simp only [Bool.not_eq_true'] at hp
        exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
          (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (.inl (hGe e he)))
      s g hg E2 w w' hw2 (by rw [hk]; exact hHas _ _ _ _ hw2 hN hH) hvk (fun B hB => (hlow B hB).2) E1 y
  refine ⟨fun s g hg T E w hw hres u hu w' hw' => ?_, fun s g hg T E w hw hres w' hw' => (key s g hg T E w hw hres).2 w' hw'⟩
  obtain ⟨h1, h2⟩ := key s g hg T E w hw hres
  cases repV_det hu h1
  exact h2 w' hw'

omit [FunTyping] in
theorem xqOk_xq {xq : LK → Bool} {k : LK} (h : xqOk xq k = true) : xq k = true := by
  simp only [xqOk, Bool.and_eq_true] at h; exact h.1.1

omit [FunTyping] in
theorem xqOk_compat {xq : LK → Bool} {k k' : LK} (h : xqOk xq k = true) (hc : extCompat k k' = true) :
    k = k' := by
  simp only [xqOk, Bool.and_eq_true] at h
  cases k <;> first | (simp at h; done) | exact LK.eqB_eq _ _ hc

/-- The values of the kinds of `xq` are lowered to values that the query finds equal exactly where the
input finds them extensionally equal, whatever the fuel, where the oracle determines that equality or
it is well-founded. -/
def QuotExt (O : Oracle) (Ps Pq : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (xq : LK → Bool) : Prop :=
  ∀ k v w v' w' m, xq k = true → Has S.kinds Cd k v → Has S.kinds Cd k w → VK S.cmap C k v v' CT →
    VK S.cmap C k w w' CT →
    (O.Det (.ext_equal Ps v w) (O.ext_equal Ps v w) ∨ O.WFC (.ext_equal Ps v w)) →
    O.value_eq Pq m v' w' = .Ok (O.ext_equal Ps v w)

omit [FunTyping] in
/-- Where no kind is of `xq`, nothing is needed. -/
theorem quotExt_none {O : Oracle} {Ps Pq : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes} :
    QuotExt O Ps Pq S C Cd CT (fun _ => false) := fun _ _ _ _ _ _ h => by cases h

set_option maxHeartbeats 400000 in
/-- A solution of the input gives one of the query of a link that `firstOrderCheck` accepts, where
the constraints of the input are read with the graph `Gs`, the values of its variables are lowered
with the representatives `C.rep`, and `G` answers the functions of the query that no body defines,
the dispatchers as the input applies its function values. The function values of the variables are of
the kinds of their dispatchers (`hHasF`).

The variables of the elements and of the rests of the sets whose typings the query unfolds have those of
the values of these sets. `Own` holds of them at their types where it does of the elements of the
lowerings of sets (`hOwnS`), and of some value of each of these types (`hdflt`). The functions of
`quotInv` hold of the parts of the lowerings of the variables (`hInvS`), those are their own classes where
they are of quotients (`hOwnV`), and the invariants of sorts without quotients of the lowerings of
their values (`hIL`). -/
theorem firstOrder_model [ByResults] {xq : LK → Bool} {M : List (Id × List Ty × Id)} (off : ¬ByResults.on) (hful : ByResults.fulls = []) [KeepsAdmitted O R.program] (hO : O.Sound) (_hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L)) (hsrc : sourceCheck r = true)
    (hchk : firstOrderCheck R r L xq M = true) (hft : R.funTysOk = true)
    (hSE : noPropEqs R = true → SelfEqs O R.program)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L)) {Gs G : Graph} [G.Reads] [(L.sig R).Applies Gs] [(L.sig R).Selects Gs] [G.Unfolds] {C : Codes} {Cd : Vals}
    {GT : Ty → Prop} (hflat : C.flat = codesT O R.program (linkCd O R.program))
    (hCl : Cd.DistColl O R.program) (hRs : RepsSmaller C.rep)
    (hRT : RepsTyped O R.program (L.μ.map fun p => (unRich p.1, p.2)) C.rep)
    (hGT : ClosedUnder R.ctors R.sorts GT) (hRO : RepsOfTy R.ctors R.sorts GT C.rep)
    (hvG : ∀ p ∈ R.vars, isFunArrow p.2 = false → GT (erase p.2))
    (hL : LinkLowers Gs G O R.program (linkProgram R r L) (L.sig R) C Cd
      (linkCT O (linkCd O R.program) R L))
    (hIn : InputOn Gs G O R.program (linkProgram R r L) (L.sig R) C Cd
      (linkCT O (linkCd O R.program) R L) (linkCd O R.program))
    (hGt : ∀ g ∈ typingSyms r L, G g = none)
    (hGf : ∀ s ∈ freeSigs r, G s.name = none ∨ GraphTy G (dataOf r) s)
    (hGlf : ∀ q ∈ L.lf, G q.1 ≠ none) (hGυ : ∀ q ∈ L.υ, G q.2 ≠ none)
    (hNS : ∀ s ∈ freeSigs r, s.safe = true → AnswersNS G (dataOf r) s ∨
      G s.name = none ∧ L.neverStuck R s.name = false ∧ L.answers s.name = false)
    {Own : Value → Ty → Prop}
    (hOwnS : ∀ x y k v v' T0 p w A, x ∈ R.vars.map Prod.fst → L.ctx R x = some (.Variable y, k) →
      SetPart r y v' T0 p w A → Has (L.sig R).kinds Cd k v →
      VK (L.sig R).cmap C k v v' (linkCT O (linkCd O R.program) R L) →
      ∀ B xs, w = .SetV B xs → ∀ u ∈ xs, Own u A)
    (hdflt : ∀ A, FragTy (dataOf r) A → setElTy R r L A = true → ∃ v,
      O.has_type (linkProgram R r L) (.Env [] []) v A = true ∧ HasV (dataOf r) v A ∧ Own v A)
    (hInvS : ∀ g x y k v v' T0 w T, quotInv L g y T = true → x ∈ R.vars.map Prod.fst →
      L.ctx R x = some (.Variable y, k) → Has (L.sig R).kinds Cd k v →
      VK (L.sig R).cmap C k v v' (linkCT O (linkCd O R.program) R L) → HasV (dataOf r) v' T0 →
      PartOf (dataOf r) v' T0 w T → ∃ M : Int, ∀ m, M ≤ m →
        fcall G O (linkProgram R r L) m g [] [] [w] = .Ok (.BoolV true))
    (hOwnV : ∀ a g, (a, g) ∈ quotOwnParts R r L xq → ∃ x y k T, x ∈ R.vars.map Prod.fst ∧
      L.ctx R x = some (.Variable y, k) ∧ (queryVars r).lookup y = some T ∧
      ∀ v v', Has (L.sig R).kinds Cd k v →
        VK (L.sig R).cmap C k v v' (linkCT O (linkCd O R.program) R L) → HasV (dataOf r) v' T →
        ∀ env, lookup_var (env_vars env) y = .Ok v' → ∃ U w w', EqTy (dataOf r) U ∧
          (∀ m, feval G O (linkProgram R r L) m env a = .Ok w) ∧ HasV (dataOf r) w U ∧ HasV (dataOf r) w' U ∧
          trV (dataOf r) w' = trV (dataOf r) w ∧
          ∀ m, 1 ≤ m → ∀ tys, fcall G O (linkProgram R r L) m g [] tys [w] = .Ok w')
    {vs : List Value} {bs : List Binding}
    (hvsT : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
        O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
      (R.vars.map fun p => R.tyOf p.1 p.2))
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hRefS : ∀ x Tx y k v v' a z B p w, R.vars.lookup x = some Tx → L.ctx R x = some (.Variable y, k) →
      lookup_var bs x = .Ok v → Has (L.sig R).kinds Cd k v →
      VK (L.sig R).cmap C k v v' (linkCT O (linkCd O R.program) R L) →
      inTyAt R.ctors R.sorts L.κ (refOk L) (plainOk R) (dataOf r) (R.tyOf x Tx) a =
        some (.RefinementType z B p) → refBase B = true → pureB z p = true →
      partRoot a = some y → partVc (dataOf r) (fun _ => .Ok v') a = .Ok w →
      ∃ M : Int, ∀ m, M ≤ m → eval O R.program true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true))
    (hConsS : ∀ x Tx y k v v' a U z p w, R.vars.lookup x = some Tx → L.ctx R x = some (.Variable y, k) →
      lookup_var bs x = .Ok v → Has (L.sig R).kinds Cd k v →
      VK (L.sig R).cmap C k v v' (linkCT O (linkCd O R.program) R L) →
      inTyAt R.ctors R.sorts L.κ (refOk L) (plainOk R) (dataOf r) (R.tyOf x Tx) a = some U →
      refBase (unRef U) = true → (z, p) ∈ consPreds R.query x a → pureB z p = true →
      partRoot a = some y → partVc (dataOf r) (fun _ => .Ok v') a = .Ok w →
      ∃ M : Int, ∀ m, M ≤ m → eval O R.program true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true))
    (hHas : ∀ k v T E, O.has_type R.program E v T = true → contains_function v = false →
      Has (L.sig R).kinds { CodeTy O R L with coll := fun _ => True } k v →
        Has (L.sig R).kinds Cd k v)
    (hHasF : ∀ x T g v, R.vars.lookup x = some T → isFunArrow T = true → L.ψ.lookup x = some g →
      lookup_var bs x = .Ok v → FunPlain O R (L.dTy R g) v →
      (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase (L.dTy R g)) = true) →
      (R.loose T = true → resFnTy R (L.dTy R g) = true) → CodeTy O R L g v → Cd g v)
    (hVh : ∀ v ∈ vs, ∀ T ∈ R.vars.map Prod.snd, HeldComps O L R T v fun s Us u =>
      (∀ w, RepV C.rep u w → ∃ E, O.has_type R.program (.Env [] E) w (.ADTType s Us) = true) ∧
      Has (L.sig R).kinds Cd (.data (L.nm s (erase_all Us))) u)
    (hAp : AppsOk Gs G O R.program (L.sig R) C Cd (linkCT O (linkCd O R.program) R L))
    (hGa : ∀ g p, (L.sig R).apps g = some p → G g ≠ none)
    (hGm : ∀ m ∈ L.mg, G m.h ≠ none ∧ G m.c ≠ none)
    (hGc : ∀ c ps b h, L.lc.lookup c = some (ps, b, h) → ∃ gc, G c = some gc ∧ ∀ ws vs,
      List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w') ((L.la.lookup c).getD []) ws →
      ∃ j, gc ws = .Ok (.IntV j))
    (hsol : ∀ q ∈ R.final, ∃ n, ftruth Gs O R.program n (.Env [] bs) q = .Ok true)
    (hUp : ∃ up, UpPairs O R.program (linkProgram R r L) (L.sig R) C Cd
      (linkCT O (linkCd O R.program) R L) up M ∧
      TypFnsUp G O R.program (linkProgram R r L) (L.sig R) C Cd (linkCT O (linkCd O R.program) R L) up)
    (hIL : InvLowR C.rep (linkCd O R.program) O R.program (linkProgram R r L) (L.sig R).ctors (ownInvFn R r L) ∧
      InvLow (linkCd O R.program) O R.program (linkProgram R r L) (L.sig R).ctors (ownInvFn R r L))
    (hSy : SymsOk G O R.program (L.sig R) C Cd (linkCT O (linkCd O R.program) R L) (qdOf R r L))
    (hXK : QuotExt O R.program (linkProgram R r L) (L.sig R) C Cd (linkCT O (linkCd O R.program) R L) xq := by
      exact quotExt_none) :
    ∃ vs', FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r) ∧
      List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      SolutionQ G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' ∧
      ∃ bs', bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' =
          .Ok bs' ∧ EnvOk G O (linkProgram R r L) (L.sig R).cmap C (L.sig R).kinds Cd 0 (L.ctx R)
            (.Env [] bs) (.Env [] bs') (linkCT O (linkCd O R.program) R L) ∧
          (∀ p ∈ queryVars r, p ∉ coreVars r → ∀ v, lookup_var bs' p.1 = .Ok v →
            GoodV O (linkProgram R r L) (dataOf r) (setElTy R r L) Own v p.2) ∧
          -- what the parts of the constraints of the input hold as, such as the refinements of the variables
          (∀ c, holdsAtom R r L [] c = true → ∃ B : Int, ∀ f, B ≤ f →
            feval G O (linkProgram R r L) f (.Env [] bs') c = .Ok (.BoolV true)) ∧
          ∀ c ps b h, L.lc.lookup c = some (ps, b, h) → ∃ gc ws v, G c = some gc ∧
            List.Forall₂ (fun p w' => lookup_var bs' p.2 = .Ok w') ((L.la.lookup c).getD []) ws ∧
            List.Forall₂ (fun p w' => ∃ w, lookup_var bs p.1 = .Ok w ∧
              LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w')
                ((L.la.lookup c).getD []) ws ∧ gc ws = .Ok v ∧ lookup_var bs' c = .Ok v := by
  let cd : Ty → Value → Int := linkCd O R.program
  have : PerLink O R L := Link.perLink_firstOrder off hful (by
    simp only [firstOrderCheck, Bool.and_eq_true] at hchk; exact hchk.1.1.1.1.1.1.2)
  have hRTμ := repsTyped_unRich hO hRT
  simp only [firstOrderCheck, noAdtWits, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff,
    Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlinkL, hparts⟩, hFO⟩, hwk⟩, hvT⟩, hnf0⟩, htyped, hinvq⟩, hnaw, -, hmt⟩, hfs, hlc⟩ := hchk
  have hKo := hL.constOk
  have hKs := hL.consts
  have hMo := hL.merges
  have hNf := hL.fails
  have hRf := hL.refs hO hTW hIn.src hAp
  obtain ⟨hS, hLam, hUn, -, -, hF, hC, hGn, hInl, -⟩ := hL
  have hFO' := hFO
  simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at hFO'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hgte⟩, hgfe⟩, hlme⟩, htyse⟩,
    hfpse⟩, hqfe⟩, hfnTe⟩, htyDe⟩, -⟩ := hFO'
  have hlink := hlinkL
  unfold linkCheckOn at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfree⟩, hprim⟩, hq⟩, hfuns⟩, hvars⟩, hρ⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, hdm⟩, hrm⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk'⟩, hwl⟩, hrfuns⟩, hmgc⟩, hcsc⟩, hfpc⟩,
    hlmc⟩, hgtc⟩, hwac⟩, ⟨hheld, htyp⟩⟩, ⟨hgnd, hgk⟩, htdc⟩ := hlink
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hFd := foData_of_check hsrc'.1.1.1.1
  have hDo := dataOk_of_check hsrc'.1.1.1.1
  have hBI : InvsBool O R.program := invsBool_sound hO
  -- the quantifiers over the sorts of `M`
  obtain ⟨up, hUp, hTF, hTS⟩ : ∃ up, UpPairs O R.program (linkProgram R r L) (L.sig R) C Cd
      (linkCT O (linkCd O R.program) R L) up M ∧
      TypFnsUp G O R.program (linkProgram R r L) (L.sig R) C Cd (linkCT O (linkCd O R.program) R L) up ∧
      TypSymsUp G O R.program (linkProgram R r L) (L.sig R) C Cd (linkCT O (linkCd O R.program) R L) up :=
    let ⟨_, h1, h2⟩ := hUp
    typSymsUp_of hO hTQ (fun s hs => qdOf_wf hO hDo rfl s hs) hSy h1 h2
  have hQW : ∀ s, quantData R r L M s = true → ∀ env v, O.WF (.has_type (linkProgram R r L) env v (.ADTType s [])) := by
    intro s hs
    rcases Bool.or_eq_true_iff.mp hs with hs | hs
    swap
    · exact qdOf_wf hO hDo rfl _ (Bool.and_eq_true_iff.mp hs).2
    obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hs
    cases beq_iff_eq.mp he
    simp only [matchOk, List.all_eq_true, Bool.and_eq_true] at hmt
    exact qdOf_wf hO hDo rfl _ (hmt m hm).1
  -- the values of the variables of the input, and those with their representatives
  have hvC : ∀ x T, R.vars.lookup x = some T → dataVarTy R L T = true ∨ fnVarQ R L (x, T) = true :=
    fun x T hx => (Bool.or_eq_true_iff.mp (hvT _ (Inox.Lowered.mem_of_lookup hx))).imp_right fun h =>
      (Bool.and_eq_true_iff.mp h).1
  have hvs := values_of_firstOrder (Q := fun T => GT (erase T)) hO hTW hft (fun p hp =>
    (Bool.or_eq_true_iff.mp (hvT p hp)).imp (fun h =>
      ⟨(dataVarTy_spec h).1, hvG p hp (not_funArrow_of_data (dataVarTy_spec h).1)⟩)
      fun h => by
        simp only [fnVarQ, Bool.and_eq_true] at h; exact h.1.1.1) hvsT
  obtain ⟨bsR, hbsR, hlR⟩ := bind_repOf (rep := C.rep) hbs
  have hclo : ∀ {T v}, FunPlain O R T v → repOf C.rep v = v := fun h => by
    obtain ⟨ps, b, e, rfl⟩ := funPlain_closure h
    have h := repOf_spec hRs (.ClosureV ps b e)
    generalize repOf C.rep (.ClosureV ps b e) = w at h ⊢
    cases h with
    | leaf => rfl
  have hof : ∀ {T v}, GT (erase T) → OfTy R.ctors R.sorts T v →
      OfTy R.ctors R.sorts T (repOf C.rep v) := fun hG hv =>
    ofTy_repV hGT hRO (repOf_spec hRs _) hG hv
  let g0 : Id → Value := queryVal O cd R r L bs [] [] (fun _ => none)
  let gq : Id → Value := queryVal O cd R r L bsR [] [] (fun _ => none)
  -- the variables that stand for the codes of lambdas have the answers of the graph, not the codes of decoded closures
  let g : Id → Value := fun y => if (L.lc.lookup y).isSome then
    answerInt (G.call y) (((L.la.lookup y).getD []).map fun p => laVal cd R r L bsR [] p) else gq y
  have hgP : ∀ {y x}, L.pre y = some x → g y = gq y := fun {y x} hy => by
    refine ite_eq_right fun h => ?_
    obtain ⟨⟨ps, b, h⟩, hlk⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hcq, -⟩ := (lamsClosed_spec hlc).1 _ (Inox.Lowered.mem_of_lookup hlk)
    have h1 := (lcCheck_spec hcq).2.1
    rw [show L.pre y = none from h1] at hy
    cases hy
  have hgI : ∀ {y}, (L.lc.lookup y).isSome = true → ∃ j, g y = .IntV j := fun {y} h => by
    simp only [g, h, ite_true]
    exact answerInt_int _ _
  let Γt := coreVars r
  obtain ⟨bs0, -, hl0⟩ := bind_map g0 (Γt.map Prod.fst)
  obtain ⟨bsC, hbsC, hlC⟩ := bind_map g (Γt.map Prod.fst)
  have hDH : DataHas cd { CodeTy O R L with coll := fun _ => True } (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R) := dataHas_link hC.ctorInj hdm
  have hvD : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false → dataVarTy R L T = true :=
    fun x T hx hf => (hvC x T hx).resolve_right fun h => by simp [fnVarQ, hf] at h
  have hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none →
      L.fk R T = none → (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := fun x T hx hf hk hfk => by
    have hc := (dataVarTy_spec (hvD x T hx hf)).2.resolve_right fun h => by
      obtain ⟨-, -, ⟨k, h, -⟩, -⟩ := richVarTy_spec h
      rw [hfk] at h; cases h
    rcases (foVarTy_spec hc).2.2 with h | h
    · have h := h.1
      revert h; cases T <;> simp [isPlainTup, isPrimTy, isDataTy, isTupTy, isConvTy]
    · rw [show smKind L.τ (L.ds R) T = none from hk] at h; cases h.2.1
  have hfkR : ∀ x T k, R.vars.lookup x = some T → L.fk R T = some k → richVarTy R L T = true :=
    fun x T k hx hk => by
    rcases hvC x T hx with h | h
    · refine (dataVarTy_spec h).2.resolve_left fun h => ?_
      rw [(foVarTy_spec h).2.1] at hk; cases hk
    · simp only [fnVarQ, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      rw [h.1.2] at hk; cases hk
  have hfkC : ∀ x T k v, R.vars.lookup x = some T → L.fk R T = some k → OfTy R.ctors R.sorts T v →
      (∀ s Us u, CompAt T v (.ADTType s Us) u → L.heldComp R (.ADTType s Us) = true →
        (∃ n, ∀ U ∈ Us, closedIn n [] U = true) ∧ ∃ E, O.has_type R.program (.Env [] E) u (.ADTType s Us) = true) →
      Has (L.sig R).kinds { CodeTy O R L with coll := fun _ => True } k v := fun x T k v hx hk hv hty => by
    obtain ⟨-, -, ⟨k', hk', he⟩, -⟩ := richVarTy_spec (hfkR x T k hx hk)
    cases hk'.symm.trans hk
    have hfn := (fk_spec hk).2.2.2
    rcases he with he | ⟨hp, he⟩
    · exact has_of_fnK (fun _ => trivial) (fun _ => trivial) hfn he hv
    obtain ⟨hkf, hkA, -⟩ := fnK_spec hfn
    refine kA_has_comp hp hv hkA fun s Us u hu hou => ?_
    cases hn : L.heldComp R (.ADTType s Us) with
    | false =>
      have h := compsAll_at hu (fun _ h => by cases h) he
      simp only [Link.heldEl, hn, Bool.false_or, Option.any_eq_true] at h
      obtain ⟨k1, hk1, he1⟩ := h
      have hkA1 := (fnK_spec hk1).2.1
      simp only [kA] at hkA1
      split at hkA1 <;> cases hkA1
      exact has_of_fnK (fun _ => trivial) (fun _ => trivial) hk1 he1 hou
    | true =>
      obtain ⟨⟨n, hcl⟩, E, ht⟩ := hty s Us u hu hn
      have hh := compsAll_at hu (fun _ h => by cases h) (hnf0 _ (Inox.Lowered.mem_of_lookup hx))
      exact held_codeTy off hO hTW hψ (by simpa only [hn, Bool.not_true, Bool.false_or] using hh) hcl ht
  -- the components of datatypes with function values of the value of a variable, and those of its representative, are typed
  have hcmp : ∀ x T v, R.vars.lookup x = some T → lookup_var bs x = .Ok v →
      ∀ s Us u, CompAt T v (.ADTType s Us) u → L.heldComp R (.ADTType s Us) = true →
        (∃ n, ∀ U ∈ Us, closedIn n [] U = true) ∧ ∃ E, O.has_type R.program (.Env [] E) u (.ADTType s Us) = true := by
    intro x T v hx hv s Us u hu _
    obtain ⟨v', hv', hH⟩ := bind_lookup_typed R.vars vs bs hbs
      (heldAt_vars (F := fun _ _ => true) hO hTW hft R.vars vs (fun _ h => h) hvsT) x _ hx
    cases hv'.symm.trans hv
    have h := heldAt_comp hu hH
    simp only [HeldAt] at h
    exact h trivial
  have hcmpR : ∀ x T v, R.vars.lookup x = some T → lookup_var bs x = .Ok v →
      ∀ s Us u, CompAt T (repOf C.rep v) (.ADTType s Us) u → L.heldComp R (.ADTType s Us) = true →
        (∃ n, ∀ U ∈ Us, closedIn n [] U = true) ∧ ∃ E, O.has_type R.program (.Env [] E) u (.ADTType s Us) = true := by
    intro x T v hx hv s Us u' hu hn
    obtain ⟨u, hu, hr⟩ := compAt_rep hu (repOf_spec hRs v)
    obtain ⟨hcl, ht⟩ := hcmp x T v hx hv s Us u hu hn
    obtain ⟨v', hv', -, hvm, hTm⟩ := bind_lookup_typed R.vars vs bs hbs ((forall₂_and_mem hvs hvs).imp fun _ _ h => h.2) x _ hx
    cases hv'.symm.trans hv
    exact ⟨hcl, (hVh _ hvm _ hTm s Us u hu hn hcl ht).1 _ hr⟩
  have hff : ∀ {T v}, isFunArrow T = true → FunPlain O R T v → FieldFns O R T v := fun {T _} h h' => by
    obtain ⟨ps, b, e, rfl⟩ := funPlain_closure h'
    cases T <;> simp [isFunArrow] at h
    simp only [FieldFns]
  have hff0 := fieldFns_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hE0 := noInput_env (G := G) (P0 := linkProgram R r L) (L0 := L) (g := g0) (fun _ _ => trivial) linkCT_takes hC hlinkL rfl rfl hbs
    (hff0.imp fun _ _ => .inl)
    ((heldAt_vars hO hTW hft R.vars vs (fun _ h => h) hvsT).imp fun _ _ h _ _ _ => h)
    (fun x T y hx hy => by
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
      exact ⟨v, hv1, hv2.imp (fun h => ⟨h.2.2.1, h.2.2.2.2⟩) fun h => ⟨h.2.1, h.2.2⟩,
        by simp only [g0, queryVal, hy, hx, hv1]⟩)
    hl0 hDH hpd hO hTW (fun x T k v hx hk hv => by
      obtain ⟨v', hv1, h⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
      cases hv1.symm.trans hv
      refine hfkC x T k _ hx hk (h.elim (fun h => h.2.2.1) fun h => absurd h.1 (by
        rw [(alongTy_cases (fk_spec hk).1).2.1]; simp)) (hcmp x T _ hx hv1)) fun _ _ v _ _ => hasColls_true v
  have hgR : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧ lookup_var bsR x = .Ok (repOf C.rep v) ∧
        ((isFunArrow T = false ∧ OfTy R.ctors R.sorts T v ∧ OfTy R.ctors R.sorts T (repOf C.rep v) ∧
          HasNA O R.program T v ∧ isFnTy T = false) ∨
        (isFunArrow T = true ∧ repOf C.rep v = v ∧ FunPlain O R T v ∧
          (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) (repOf C.rep v))
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ
            (L.ds R) (L.fk R) T (repOf C.rep v)) := by
    intro x T y hx hy
    obtain ⟨v, hv1, h⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
    exact ⟨v, hv1, hlR x v hv1, h.imp (fun ⟨hT, hG, ho, hn, hf⟩ => ⟨not_funArrow_of_data hT, ho, hof hG ho, hn, hf⟩)
      fun ⟨hT, hp, ht⟩ => ⟨hT, hclo hp, hp, ht⟩, by rw [hgP hy]; simp only [gq, queryVal, hy, hx, hlR x v hv1]⟩
  have hgN : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bsR x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ
            (L.ds R) (L.fk R) T v) := fun x T y hx hy =>
    let ⟨_, _, h1, h, he⟩ := hgR x T y hx hy
    ⟨_, h1, h.imp (fun h => ⟨h.2.2.1, h.2.2.2.2⟩) fun h => by rw [h.2.1]; exact ⟨h.2.2.1, h.2.2.2⟩, he⟩
  have hER := fun (bs' : List Binding) (hl' : ∀ y ∈ Γt.map Prod.fst, lookup_var bs' y = .Ok (g y)) =>
    noInput_env (G := G) (P0 := linkProgram R r L) (L0 := L) (g := g) (fun _ _ => trivial) linkCT_takes hC hlinkL rfl rfl
    hbsR (List.forall₂_map_left_iff.mpr
      ((forall₂_and_mem hvs hff0).imp fun v T ⟨h, hF, hv, hT⟩ => h.elim (fun h' => by
        cases hn : L.noFnVarTy R T with
        | true => exact (fieldFns_none (O := O) hn h'.1 (hof h'.2.1 h'.2.2.1)).imp_right fun h => ⟨h.1, rfl⟩
        | false =>
          obtain ⟨s, Us, rfl, -, -⟩ := fnSort_of_var hn
          obtain ⟨hcl, hty⟩ := fieldFns_adt hF
          have hw := (hVh v hv _ hT s Us v .self (by simp [Link.heldComp, hn]) ⟨_, hcl⟩ hty).1 _ (repOf_spec hRs v)
          generalize repOf C.rep v = w at hw
          exact .inl (by cases w <;> exact ⟨hcl, hw⟩))
        fun h' => by rw [hclo h'.2.1]; exact .inl (hff h'.1 h'.2.1)))
    (List.forall₂_map_left_iff.mpr ((forall₂_and_mem hvs
      (heldAt_vars (F := fun s Us => (L.dataArg R s Us).isNone) hO hTW hft R.vars vs (fun _ h => h) hvsT)).imp
      fun v T ⟨h, hH, hv, hT⟩ Ts he hks => by
        subst he
        obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp hks
        have hfo := h.elim (·.1) fun h => by cases h.1
        exact heldAt_rep (k := .tuple ks) (by simp only [compKind, hks]; rfl)
          (by simpa [isFoTy, isCollTup, isPrimTy, isDataTy, isConvTy, isSetMapTy, collTupTy] using hfo) hH (repOf_spec hRs v)
          fun s Us u hu hn hcl ht => (hVh v hv _ hT s Us u hu hn hcl ht).1)) hgN hl' hDH hpd hO hTW
    (fun x T k v hx hk hv => by
      obtain ⟨v', hv1, h⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
      cases (hlR x v' hv1).symm.trans hv
      refine hfkC x T k _ hx hk (h.elim (fun h => hof h.2.1 h.2.2.1) fun h => absurd h.1 (by
        rw [(alongTy_cases (fk_spec hk).1).2.1]; simp)) (hcmpR x T v' hx hv1)) fun _ _ v _ _ => hasColls_true v
  have hdE : ∀ s Us e, ekOf L.τ (L.ds R) (.ADTType s Us) = some e → elK (L.sig R).eqSorts e = true := by
    intro s Us e he
    simp only [ekOf] at he
    split at he
    · next hr => cases he; exact (richAt_spec hr).2.2.2
    · split at he
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        cases he; exact (elemData_spec hc.2).2.1
      · cases he
  have hEnv : ∀ bs', (∀ y ∈ Γt.map Prod.fst, lookup_var bs' y = .Ok (g y)) →
      EnvOk G O (linkProgram R r L) (L.sig R).cmap C (L.sig R).kinds Cd 0 (L.ctx R)
      (.Env [] bs) (.Env [] bs') (linkCT O cd R L) := by
    intro bs' hl'
    have hER := hER bs' hl'
    rw [← hflat] at hE0 hER
    refine envOk_reps hRs hE0 hER hlR fun x y k v hx hv hh => ?_
    have hxT : ∃ T, R.vars.lookup x = some T := by
      cases hT : R.vars.lookup x with
      | none => simp [Link.ctx, hT] at hx
      | some T => exact ⟨T, rfl⟩
    obtain ⟨T, hxT⟩ := hxT
    obtain ⟨v', hv', hvT'⟩ := bind_lookup_typedF R.tyOf R.vars vs bs hbs hvsT x T hxT
    cases hv'.symm.trans hv
    have hN : contains_function v = false → Has (L.sig R).kinds Cd k v := fun hN => by
      rcases hvT' with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact hHas k v _ _ h hN hh
    obtain ⟨v', hv', hvO⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hxT
    cases hv'.symm.trans hv
    have hx' := hx
    unfold Link.ctx at hx'
    split at hx'
    swap
    · cases hx'
    next y0 T' h1 h2 =>
    cases h2.symm.trans hxT
    rcases hvC x T hxT with hc | hc
    swap
    · -- a function value
      simp only [fnVarQ, Bool.and_eq_true] at hc
      obtain ⟨⟨hf, -⟩, hc⟩ := hc
      simp only [hf, ite_true] at hx'
      split at hx'
      · next gn hgn =>
        simp only [hfnTe, List.lookup_nil, Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨-, rfl⟩ := hx'
        cases hh with
        | code h =>
          have hO' := hvO.resolve_left fun h => by have := not_funArrow_of_data h.1; rw [hf] at this; cases this
          have hlo : R.loose T = true → resFnTy R T = true := fun hl => by
            have h0 := (Bool.or_eq_true_iff.mp (hvT _ (Inox.Lowered.mem_of_lookup hxT))).resolve_left
              fun h => by have := not_funArrow_of_data (dataVarTy_spec h).1; rw [hf] at this; cases this
            simpa [hl] using (Bool.and_eq_true_iff.mp h0).2
          obtain ⟨Ts, U, hxT', hgT, -⟩ := appCheckL_spec (hψ (x, gn) (Inox.Lowered.mem_of_lookup hgn))
          rw [xTy_fv (fvTy_var h2)] at hxT'
          cases hxT'
          have hdT : L.dTy R gn = .FunctionType Ts U := by simp only [Link.dTy, hgT, Option.getD_some]
          exact .code (hHasF x _ gn v hxT hf hgn hv (hdT ▸ hO'.2.1)
            (by simpa only [hdT] using hO'.2.2) (by rw [hdT]; exact hlo) h)
      · next hgn =>
        simp only [hgn, Option.isSome_none, Bool.false_or, Option.isNone_iff_eq_none] at hc
        simp [hc] at hx'
    have hTup : ∀ {Ts ks}, compKinds (L.compArg R) (L.compFn R) Ts = some ks → plainTupTys Ts = true →
        R.vars.lookup x = some (.TupleType Ts) → Has (L.sig R).kinds { CodeTy O R L with coll := fun _ => True } (.tuple ks) v →
        Has (L.sig R).kinds Cd (.tuple ks) v := fun hks hp hx h => by
      have hH := heldAt_vars (F := fun _ _ => true) hO hTW hft R.vars vs (fun _ h => h) hvsT
      obtain ⟨v', hv', hH, hvm, hTm⟩ := bind_lookup_typed R.vars vs bs hbs ((forall₂_and_mem hH hH).imp fun _ _ h => h.2) x _ hx
      cases hv'.symm.trans hv
      exact comps_has_cd hHas hks hp hH (fun s Us u hu hn hcl ht => (hVh _ hvm _ hTm s Us u hu hn hcl ht).2) h
    have hfa := not_funArrow_of_data (dataVarTy_spec hc).1
    rcases (dataVarTy_spec hc).2 with hc | hc
    swap
    · obtain ⟨-, hsk, ⟨k0, hk0, he⟩, -⟩ := richVarTy_spec hc
      rcases he with he | ⟨hp, he⟩
      · have hfo := elK_foK he
        simp only [hfa, Bool.false_eq_true, ite_false, hsk, hk0, Link.ctxF, Option.some.injEq] at hx'
        split at hx' <;> cases hx'
        · cases hh with
          | tupd hh => exact hN (foV_noClo (has_foV hC.eqKinds.fo hh hfo))
        · exact hN (foV_noClo (has_foV hC.eqKinds.fo hh hfo))
      have hk : Has (L.sig R).kinds Cd k0 v := by
        have hH := heldAt_vars (F := fun _ _ => true) hO hTW hft R.vars vs (fun _ h => h) hvsT
        obtain ⟨v', hv', hH, hvm, hTm⟩ := bind_lookup_typed R.vars vs bs hbs ((forall₂_and_mem hH hH).imp fun _ _ h => h.2) x _ hxT
        cases hv'.symm.trans hv
        refine kA_has_comp hp (hvO.resolve_right fun h => by rw [h.1] at hfa; cases hfa).2.2.1 (fnK_spec (fk_spec hk0).2.2.2).2.1
          fun s Us u hu hou => ?_
        have hc := heldAt_comp hu hH
        simp only [HeldAt] at hc
        obtain ⟨hcl, E, ht⟩ := hc trivial
        cases hn : L.heldComp R (.ADTType s Us) with
        | false =>
          have h := compsAll_at hu (fun _ h => by cases h) he
          simp only [Link.heldEl, hn, Bool.false_or, Option.any_eq_true] at h
          obtain ⟨k1, hk1, he1⟩ := h
          have hkA1 := (fnK_spec hk1).2.1
          simp only [kA] at hkA1
          split at hkA1 <;> cases hkA1
          have h1 := has_of_fnK (Cd := { CodeTy O R L with coll := fun _ => True }) (fun _ => trivial) (fun _ => trivial) hk1 he1 hou
          exact hHas _ _ _ _ ht (foV_noClo (has_foV hC.eqKinds.fo h1 (elK_foK he1))) h1
        | true => exact (hVh _ hvm _ hTm s Us u hu hn hcl ⟨E, ht⟩).2
      simp only [hfa, Bool.false_eq_true, ite_false, hsk, hk0, Link.ctxF, Option.some.injEq] at hx'
      split at hx' <;> cases hx'
      · cases hh with
        | tupd _ => exact .tupd hk
      · exact hk
    obtain ⟨hp, hfk, hs⟩ := foVarTy_spec hc
    have hO' := hvO.resolve_right fun h => by rw [h.1] at hfa; cases hfa
    simp only [hfa, Bool.false_eq_true, ite_false] at hx'
    split at hx'
    · next k0 hk0 =>
      cases hx'
      exact hN (foV_noClo (has_foV_fov hC.eqKinds.fo hh
        (smKind_fovK (fun s Us e h => elK_foK (hdE s Us e h)) hk0)))
    · next hk0 =>
      have hpT := (hs.resolve_right fun h => by rw [hk0] at h; cases h.2.1).1
      simp only [hfk] at hx'
      split at hx'
      · cases hx'
        cases hh with
        | wrap i => exact .wrap i
      · rcases ctxD_cases L R y0 T with he | ⟨i, s, Us, rfl, hdk, hi, he⟩ | ⟨Ts, _, rfl, hks0, -, he⟩ |
          ⟨_, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, hks0, -, he⟩
        · rw [he] at hx'
          have hk : k = varKindOfTy T := by
            unfold ctxOf at hx'
            split at hx' <;> cases hx' <;> rfl
          rw [hk]
          cases hpt : isPlainTup T with
          | true =>
            -- a tuple with components that have no kind is of the kind of every value
            cases T <;> simp only [isPlainTup, Bool.false_eq_true] at hpt
            exact .any _
          | false =>
          rw [hpt, Bool.or_false] at hpT
          exact has_var_of_typed hO'.2.2.1 hO'.2.2.2.2
            (by revert hpT; cases T <;> simp [isPrimTy, isDataTy, isConvTy, bagPropFree])
        · rw [he] at hx'
          cases hx'
          cases hdk0 : L.dataKind R i with
          | true => exact hN (dataKind_noClo hdk0 hh)
          | false =>
          have hfs := (Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp hdk).resolve_left (by simp [hdk0]))).1
          have hn : L.heldComp R (.ADTType s Us) = true := by
            cases h : L.noFnVarTy R (.ADTType s Us) with
            | false => simp [Link.heldComp, h]
            | true => rw [noFnVarTy_fnSort h hi hdk0] at hfs; cases hfs
          obtain ⟨v', hv', hF, hvm, hTm⟩ := bind_lookup_typed R.vars vs bs hbs
            ((forall₂_and_mem hff0 hff0).imp fun _ _ h => h.2) x _ hxT
          cases hv'.symm.trans hv
          obtain ⟨hcl, hty⟩ := fieldFns_adt hF
          exact (instIs_spec hi).1 ▸ (hVh _ hvm _ hTm s Us _ .self hn ⟨_, hcl⟩ hty).2
        · rw [he] at hx'
          cases hx'
          exact hTup hks0 (by simpa [isPlainTup, isPrimTy, isDataTy, isConvTy] using hpT) hxT hh
        · simp [isPlainTup, isPrimTy, isDataTy, isConvTy] at hpT
        · rw [he] at hx'
          cases hx'
          cases hh with
          | tupd hh => exact .tupd (hTup hks0 (by simpa [isPlainTup, isPrimTy, isDataTy, isConvTy] using hpT) hxT hh)
  -- the query
  have ht := htyped
  simp only [typedCheckW, Bool.and_eq_true, List.all_eq_true] at ht
  have hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (ownInvFn R r L) L.μ := refCtors_of (K := (L.sig R).cmap) ht.1.1
  have hnd' : ((L.wkeys R).map Prod.fst).Nodup := by rw [hwk]; exact .nil
  have hAWadt : ∀ y, witOk R L y = true → ∃ v, (y, v) ∈ ([] : List (Id × Value)) := by
    intro y hy
    exfalso
    simp only [witOk, hwk, List.any_nil, Bool.or_false, adtWitOk, List.any_eq_true] at hy
    obtain ⟨q, hq, e, he, hy⟩ := hy
    have := hnaw q hq e he
    split at hy
    · simp only [List.isEmpty_iff] at this
      rw [this] at hy
      simp at hy
    · cases hy
  have hHV := noInput_hasV (L0 := L) (AW := []) (AWg := []) (bs := bsR) hO hTW hsrc
    hlinkL hinst rfl rfl rfl rfl rfl rfl rfl
    (fun y ps b h hl => by rw [hlme] at hl; cases hl) (fun x T y hx hy => hgP hy ▸ hgN x T y hx hy) hpd hRCw hnd'
    (fun _ h => by cases h) hAWadt
  -- the values of the variables of sets and maps, with the representatives of their elements
  have hSm : ∀ {T T0 : Ty} {u v : Value}, isSetMapTy T = true → richFree (L.ds R) T = true →
      RepV C.rep u v → OfTy R.ctors R.sorts T u → OfTy R.ctors R.sorts T v → HasNA O R.program T u →
      smTyOk (dataOf r) L.τ L.τs (L.ds R) L.μ T T0 = true →
        O.has_type (linkProgram R r L) (.Env [] []) (lowerQ R.ctors R.sorts cd (L.sig R).ctors
          L.τ L.τs L.μ (L.ds R) (L.fk R) T v) T0 = true := by
    intro T T0 u v hc hrf hr hu hv hna hT
    refine sm_has_typeR (K := (L.sig R).cmap) (Cd0 := { CodeTy O R L with coll := fun _ => True }) (Cd := Cd) (C := C) hO hTW hTQ hdm hRCw
      (fun a c hm => List.all_eq_true.mpr (ht.2 (a, c) hm)) (hflat ▸ hDH)
      (E := (L.sig R).eqSorts) (dataFo_link L R) hC.ctorInj ?_ (fun k v T h1 h2 h3 =>
        hHas k v T _ h1 (foV_noClo (has_foV hC.eqKinds.fo h3 (elK_foK h2))) h3)
      (fun h => hIn.src.keeps.el (elK_clK hC.eqCl h))
      (fun h _ _ h1 => ⟨foV_noClo (has_foV hC.eqKinds.fo h1.1 (elK_foK h)),
        (hIn.src.keeps.el (elK_clK hC.eqCl h)).clo h1⟩)
      hdE (fun _ _ => trivial) hT hrf hr hu hv
      (hasNA_has (fun Ts hTs => by subst hTs; cases hc)
        (by revert hc; cases T <;> simp [isSetMapTy, isArrow]) hna)
    · intro s Us e hn he hok u v hr hv htu
      simp only [ekOf, hn, Bool.false_eq_true, ite_false] at he
      split at he
      · next hc =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        obtain ⟨rfl, hs⟩ := hc
        have hs : L.elemData R s = true := hs
        have hft := (elemData_spec hs).2.2
        have hlow : lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s []) v =
            lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s []) v := by
          simp only [lowC, richIn_field hdm hft, Bool.false_eq_true, ite_false]
          rw [unCanon_self (valTy_fieldTy hdm hv hft), lowerIn_none rfl]
        rw [hlow]
        exact lower_typedR (fns := R.funs) (is := R.interps) (eqm := _) (cd := cd) (K := (L.sig R).cmap) hO hTW hTQ hdm hRCw hRs hRTμ
          hIL.1 (sizeOf u + 1) u (by omega)
          (sizeOf (env_types (Env.Env [] [])) + sizeOf (Ty.ADTType s []) + 1)
          (.ADTType s []) _ (.Env [] []) (.Env [] []) (by omega) htu
          (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]
              exact hft) _ hr _ (lowerT_low _ _ _ _ _ _)
      · cases he
  -- the values of the variables of the datatypes that are lowered along the types of their fields
  have hRi : ∀ {T T0 : Ty} {u v : Value}, richVarTy R L T = true → RepV C.rep u v →
      OfTy R.ctors R.sorts T v → HasNA O R.program T u →
      (fnTyOk (dataOf r) L.τ L.τs (L.fk R) L.μ T T0 = true →
        O.has_type (linkProgram R r L) (.Env [] []) (lowerQ R.ctors R.sorts cd (L.sig R).ctors
          L.τ L.τs L.μ (L.ds R) (L.fk R) T v) T0 = true) ∧
      ∀ Ts vs, T = .TupleType Ts → v = .TupleV vs → ekTysOk (dataOf r) L.τ L.τs L.μ Ts = true →
        ∀ E, List.Forall₂ (fun v T => O.has_type (linkProgram R r L) E v T = true)
          (lowAs R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ Ts vs) (lowTys L.τs L.μ Ts) := by
    intro T T0 u v hc hr hv hna
    obtain ⟨hda, hsk, ⟨k, hk, he⟩, hμ⟩ := richVarTy_spec hc
    obtain ⟨hkf, hkA, -⟩ := fnK_spec (fk_spec hk).2.2.2
    have hna := hasNA_coll hO hTW.toAnswered (by
      revert hda; cases T <;> simp [isDataTy, isSetMapTy, isCollTup, collTupTy]) hna
    have key : ∀ (E : Env) {u v : Value} {T : Ty} {k : LK}, O.has_type R.program (.Env [] []) u T = true →
        RepV C.rep u v → OfTy R.ctors R.sorts T v → kA L.τ L.kfdom L.nmE (L.cgFn R) T = some k →
        ekTyOk (dataOf r) L.τ L.τs L.μ T = true → O.has_type (linkProgram R r L) E
          (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v) (lowTy L.τs L.μ T) = true := by
     intro E u v T k hna hr hv hkA hok
     refine lowA_typedR (rep := C.rep) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQ hDo hFd
      (dataTyF_link hrm.2) (kFs_link hkf) (refCtorsA_of (dom := L.kfdom) ht.1.2.2 fun _ _ h => kfdom_mem h)
      (fun c s h hw i env' => by
        obtain ⟨a, ha⟩ := h
        exact wrap_has_type hO hTQ hw (List.all_eq_true.mpr (ht.2 (a, c)
          (Inox.Lowered.mem_of_lookup ha))) i env')
      (fun _ _ h => nomatch h) partsH_ofTy hRs
      (fun c tps vs s args E hd h => ?_) (sizeOf u + 1) u (Nat.lt_succ_self _) T (.Env [] []) E
      hna _
      (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]) v hr hv hv
      ⟨_, hkA⟩ (fieldEkOk_of_ek hok)
     obtain ⟨s', hm⟩ := hμ _ _ hd
     exact hRT c tps vs s args E s' (by rw [hO.resolve]; exact hm) h
    refine ⟨fun hT => ?_, fun Ts vs hTe hve hok E => ?_⟩
    · obtain ⟨k0, hk0, rfl, hok⟩ := fnTyOk_spec hT
      simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ite_false, ite_true]
      exact key _ hna hr hv hkA hok
    · subst hTe hve
      obtain ⟨us, rfl, hus⟩ := (has_type_tuple hO hTW.toAnswered).mp hna
      obtain ⟨_, hy, hvs⟩ := ofTy_tuple hv
      cases hy
      simp only [kA, Option.map_eq_some_iff] at hkA
      obtain ⟨ks, hks, -⟩ := hkA
      cases hr with
      | leaf h => cases h
      | tuple hr => exact lowAs_of_low (key E) hus hr hvs hks hok
  have hTy := noInput_typed (Hv := OfTy R.ctors R.sorts) (L0 := L) (AW := []) (AWg := []) (bs := bsR) (fun _ _ => trivial) hO hTW hTQ
    htyped hlinkL rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hRs hRTμ
    (fun x T y hx hy =>
      let ⟨v, _, hvR, h, he⟩ := hgP hy ▸ hgR x T y hx hy
      h.elim (fun ⟨ha, hv, ho, hn, hf⟩ =>
        ⟨v, _, repOf_spec hRs v, .inr ((dataVarTy_spec (hvD x T hx ha)).2.elim
          (fun h =>
            let hT := foVarTy_spec h
            hT.2.2.imp (fun h => ⟨h.2, hT.2.1⟩) fun h =>
              .inl ⟨h.2.1, fun _ => hSm h.1 h.2.2 (repOf_spec hRs v) hv ho hn⟩)
          fun h => .inr (.inr ⟨(richVarTy_spec h).2.1,
            fun _ => (hRi h (repOf_spec hRs v) ho hn).1, (hRi (T0 := T) h (repOf_spec hRs v) ho hn).2⟩)), hvR, .inl ⟨ho, hn, hf⟩, he⟩)
      fun ⟨ha, hr, hp⟩ => ⟨v, v, by have := repOf_spec hRs v; rwa [hr] at this, .inl ⟨rfl, fun h => by
        cases T <;> simp [isFunArrow] at ha
        simp [smKind] at h⟩, by rw [hvR, hr], .inr ⟨hp.1, hp.2⟩, by rw [hr] at he; exact he⟩)
    hDH hC hRCw hIL.2 hIL.1
    (fun x T k v hx hk hv => by
      obtain ⟨v', hv1, h⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
      cases (hlR x v' hv1).symm.trans hv
      have ho := h.elim (fun h => hof h.2.1 h.2.2.1) fun h => absurd h.1 (by
        rw [(alongTy_cases (fk_spec hk).1).2.1]; simp)
      exact ⟨ho, hfkC x T k _ hx hk ho (hcmpR x T v' hx hv1)⟩) hDo
    (foData_of_source hsrc) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ => partsH_ofTy)
    (fun h => absurd rfl h) hnd' (fun _ h => by cases h) hAWadt
    fun h => absurd rfl h
  -- the values of the elements and of the rests of the sets whose typings the query unfolds
  have hPD : ProgData (dataOf r) (linkProgram R r L) := progData_programWithR _ _ _ _ _
  have hcore : ∀ p ∈ queryVars r, p.1 ∈ Γt.map Prod.fst → p ∈ Γt := fun p hp hc => by
    obtain ⟨p', hp', he⟩ := List.mem_map.mp hc
    have h := (List.mem_filter.mp hp').2
    rw [he] at h
    exact List.mem_filter.mpr ⟨hp, h⟩
  have hgT : ∀ p ∈ Γt, (L.lc.lookup p.1).isSome = true → p.2 = .IntegerType := fun p hp h => by
    obtain ⟨⟨ps, b, h'⟩, hlk⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hcq, -⟩ := (lamsClosed_spec hlc).1 _ (Inox.Lowered.mem_of_lookup hlk)
    obtain ⟨h1, h2, h3, -⟩ := lcCheck_spec hcq
    have h4 := forall₂_mapP_mem gq hHV p hp
    obtain ⟨j, hj⟩ : ∃ j, gq p.1 = .IntV j := by
      simp only [gq, queryVal, show L.pre p.1 = none from h2,
        show (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.1 = some .IntegerType from h1, hlk,
        List.lookup_nil, hwk, swVal_nil]
      exact ⟨_, rfl⟩
    rw [hj] at h4
    cases hT : p.2 <;> rw [hT] at h4 <;> simp only [HasV] at h4
  have hgq : ∀ {y}, (L.lc.lookup y).isSome = false → g y = gq y := fun h => ite_eq_right (by rw [h]; simp)
  have hTg : ∀ p ∈ Γt, O.has_type (linkProgram R r L) (.Env [] []) (g p.1) p.2 = true := fun p hp => by
    cases h : (L.lc.lookup p.1).isSome with
    | false =>
      rw [hgq h]
      exact forall₂_mapP_mem gq (hTy.imp fun _ _ h => h (.inl hfnTe)) p hp
    | true =>
      obtain ⟨j, hj⟩ := hgI h
      rw [hj, hgT p hp h]
      exact hO.has_type_of_det Oracle.Det.int
  have hVg : ∀ p ∈ Γt, HasV (dataOf r) (g p.1) p.2 := fun p hp => by
    cases h : (L.lc.lookup p.1).isSome with
    | false => rw [hgq h]; exact forall₂_mapP_mem gq hHV p hp
    | true =>
      obtain ⟨j, hj⟩ := hgI h
      rw [hj, hgT p hp h]
      simp only [HasV]
  have hpS : ∀ {A}, setElTy R r L A = true → Fo A := fun h => by
    simp only [setElTy, Bool.and_eq_true] at h
    exact (foInB_spec h.1.1.1.2).1
  obtain ⟨g1, -, j0, j1, j2⟩ := setParts_exist (D := dataOf r) (Γ := queryVars r) (ok := setElTy R r L)
    (Good := GoodV O (linkProgram R r L) (dataOf r) (setElTy R r L) Own)
    (fun v A hA h => by
      obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set h.2.1
      have hE : EqTy (dataOf r) A := by
        have h := h.2.1
        simp only [HasV] at h; exact eqTy_of_setEl h.2.1.2 (hpS hA)
      exact ⟨B, xs, rfl, hE, hxs⟩)
    (fun B x xs A hA h => by
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨B', xs', he, hB, hx, n, hd⟩ := (Inox.Lowered.has_type_set hO hTQ).mp h1
      cases he
      obtain ⟨_, _, he, -, -, hxs⟩ := hasV_set h2
      cases he
      have hOx := h3 hA _ _ rfl
      refine ⟨⟨hx _ (.head _), hxs _ (.head _), ?_⟩, (Inox.Lowered.has_type_set hO hTQ).mpr
        ⟨B, xs, rfl, hB, fun y hy => hx y (.tail _ hy), n, distinct_tail hd⟩, ?_, fun _ _ _ he y hy => by
          cases he; exact hOx y (.tail _ hy)⟩
      · split
        · simp only [setElTy, plainQField, Bool.false_and, Bool.false_eq_true] at hA
        · exact hOx x (.head _)
      · simp only [HasV] at h2 ⊢
        exact ⟨h2.1, h2.2.1, h2.2.2.2⟩)
    (fun _ A hA h => by
      obtain ⟨v, h1, h2, h3⟩ := hdflt A (hasV_set h.2.1).choose_spec.choose_spec.2.2.1 hA
      refine ⟨v, h1, h2, ?_⟩
      split
      · simp only [setElTy, plainQField, Bool.false_and, Bool.false_eq_true] at hA
      · exact h3)
    (setPartsR r) [] g hparts (fun _ _ _ h => by cases h) (fun t ht y A hr hk hty hA => by
      obtain ⟨y', T, hy', hyT⟩ := varPart_root hty
      cases hr.symm.trans hy'
      have hp := Inox.Lowered.mem_of_lookup hyT
      obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
      have hpc := hcore _ hp hk1
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hk2
      obtain ⟨-, ⟨x, T'⟩, hxm, hx⟩ := hk2
      obtain ⟨w, hw, hwT, hwp⟩ := partV_spec hDo _ hty hr hyT (lk := fun y => .Ok (g y)) rfl (hVg _ hpc)
      obtain ⟨E, hwt⟩ := partOf_typed hO hTQ hwp (hTg _ hpc)
      refine ⟨w, hw, has_type_vars hTQ (closed_frag (hasV_fragTy hwT)) hwt, hwT, fun hA B xs hv => ?_⟩
      split at hx
      · next y' k hctx =>
        simp only [beq_iff_eq] at hx
        subst hx
        obtain ⟨v, -, hh, v', hvk, hf⟩ := hEnv bsC hlC x _ _ hctx
        have hf := hf 0 (le_refl _)
        rw [fevalA] at hf
        cases (hlC _ hk1).symm.trans hf
        refine hOwnS x _ k v _ _ _ w A (List.mem_map_of_mem hxm) hctx
          ⟨List.mem_map_of_mem ht, hr, hty, hyT, hVg _ hpc, ?_, hwT, hwp⟩ hh hvk B xs hv
        rw [← hw]
        exact partV_congr fun y' hy' => by cases hr.symm.trans hy'; rfl
      · cases hx)
  obtain ⟨bs', hbs', hl1⟩ := bind_map g1 ((queryVars r).map Prod.fst)
  have hl' : ∀ y ∈ Γt.map Prod.fst, lookup_var bs' y = .Ok (g y) := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hp, hn⟩ := List.mem_filter.mp hp
    rw [hl1 _ (List.mem_map_of_mem hp), j0 _ fun t ht => ?_]
    simp only [Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or] at hn
    exact hn t ht
  have hEnv := hEnv bs' hl'
  have hGood : ∀ p ∈ queryVars r, p ∉ Γt → GoodV O (linkProgram R r L) (dataOf r) (setElTy R r L) Own (g1 p.1) p.2 :=
    fun p hp hn => j1 p hp (by
      have := fun h => hn (List.mem_filter.mpr ⟨hp, h⟩)
      simp only [Bool.not_eq_true'] at this
      simpa only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] using Bool.eq_true_of_ne_false this)
  have hcg : ∀ p ∈ Γt, g1 p.1 = g p.1 := fun p hp => by
    have h1 := hl' _ (List.mem_map_of_mem hp)
    rw [hl1 _ (List.mem_map_of_mem (List.mem_filter.mp hp).1)] at h1
    exact Result.Ok.inj h1
  have hTy : List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true)
      (((queryVars r).map Prod.fst).map g1) ((queryVars r).map Prod.snd) := forall₂_mapP g1 fun p hp => by
    by_cases hc : p ∈ Γt
    · rw [hcg p hc]; exact hTg p hc
    · exact (hGood p hp hc).1
  have hHV : List.Forall₂ (HasV (dataOf r)) (((queryVars r).map Prod.fst).map g1)
      ((queryVars r).map Prod.snd) := forall₂_mapP g1 fun p hp => by
    by_cases hc : p ∈ Γt
    · rw [hcg p hc]; exact hVg p hc
    · exact (hGood p hp hc).2.1
  -- the typing symbols of `Link.typSyms` hold of what the values of the variables of the input are lowered to
  have hPart : ∀ (n : Nat) e T k, sizeOf e < n → symPart R L e = some (T, k) → ∃ v w, O.has_type R.program (.Env [] bs) v T = true ∧
      Has (L.sig R).kinds Cd k v ∧ VK (L.sig R).cmap C k v w (linkCT O (linkCd O R.program) R L) ∧
      ∀ m : Int, 0 ≤ m → feval G O (linkProgram R r L) m (.Env [] bs') e = .Ok w := by
    intro n
    induction n with
    | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
    intro e T k hs h
    unfold symPart at h
    split at h
    · next y =>
      obtain ⟨⟨x, T0⟩, hxm, h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      split at h
      · next y' k' T1 hctx hl =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨v, hv, hh, w, hvk, hf⟩ := hEnv x _ _ hctx
        obtain ⟨v1, hv1, h1⟩ := bind_lookup_typedF R.tyOf R.vars vs bs hbs hvsT x T1 hl
        cases hv1.symm.trans hv
        rw [← bindsOf_eq hbs]
        exact ⟨v, w, h1.elim (·.2.1) (·.1), hh, hvk, hf⟩
      · cases h
    · next a i =>
      split at h
      · next Ts ks ha =>
        split at h
        · next hi =>
          split at h
          · next T1 k1 hT hk =>
            cases h
            obtain ⟨v, w, h1, h2, h3, h4⟩ := ih a _ _ (by simp only [Expr.TupleSelect.sizeOf_spec] at hs; omega) ha
            obtain ⟨vs1, rfl, hvs1⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h1
            obtain ⟨v1, hv1, ht1⟩ := nth_of_forall₂ hvs1 hi hT
            obtain ⟨ws, rfl, h3⟩ : ∃ ws, w = .TupleV ws ∧ VKs (L.sig R).cmap C ks vs1 ws (linkCT O (linkCd O R.program) R L) := by
              cases w <;> simp only [VK] at h3
              exact ⟨_, rfl, h3⟩
            obtain ⟨w1, hw, hh1, hvk1⟩ := tuple_nth h2 h3 hi hk hv1
            exact ⟨v1, w1, ht1, hh1, hvk1, fun m hm => by
              have h4 := h4 m hm
              simp only [fevalA, h4, hw]⟩
          · cases h
        · cases h
      · cases h
    · cases h
  have hHeld : ∀ m : Int, 1 ≤ m → ∀ e, heldSym R L e = true →
      feval G O (linkProgram R r L) m (.Env [] bs') e = .Ok (.BoolV true) := by
    intro m hm e h
    unfold heldSym at h
    split at h
    · next g a =>
      obtain ⟨⟨T, k⟩, ha, h⟩ := (Option.any_eq_true ..).mp h
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨hc, ⟨T', k', g', A⟩, hmem, ⟨rfl, hT⟩, hk⟩ := h
      obtain rfl := Inox.Lowered.tyEq_eq _ _ _ hT
      obtain rfl := LK.eqB_eq _ _ hk
      obtain ⟨v, w, h1, h2, h3, h4⟩ := hPart _ a _ _ (Nat.lt_succ_self _) ha
      have hall : ∀ E, env_types E = [] → O.has_type R.program E v T' = true := fun E hE => by
        obtain ⟨tys, E⟩ := E
        cases (show tys = [] from hE)
        have := hTW.respecting _ _ (sq_has_type_closed (P := R.program) (v := v) (tys := []) (E := bs) (E' := E) hc)
        simp only [Oracle.answer] at this
        rw [← this]; exact h1
      simp only [fevalA, feval_listA, h4 m (by omega), env_types]
      exact symG_true (hSy.2.2 _ _ _ _ hmem) hall h2 h3 hm []
    · cases h
  -- the invariants that the typings state hold of the parts of the variables
  have hIv : InvParts G O (linkProgram R r L) (dataOf r) (queryVars r) (lookup_var bs') (quotInv L) := by
    intro g y T T0 v0 v h hl hv0 hp
    have h' := h
    simp only [quotInv, Option.any_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨Q, hQ, ⟨g', y', d⟩, hm, ⟨-, rfl⟩, -⟩ := h'
    have hy := hinvq
    simp only [hQ, Option.all_some, List.all_eq_true] at hy
    have hy := hy _ hm
    simp only [matchedVar, List.any_eq_true] at hy
    obtain ⟨⟨x, Tx⟩, hx, hy⟩ := hy
    split at hy
    · next y1 k hctx =>
      simp only [beq_iff_eq] at hy
      subst hy
      obtain ⟨u, -, hh, v', hvk, hf⟩ := hEnv x _ _ hctx
      have hf := hf 0 (le_refl _)
      rw [fevalA] at hf
      cases hv0.symm.trans hf
      obtain ⟨v1, hv1, hT1⟩ := bind_lookup_typed _ _ bs' hbs' hHV _ T0 hl
      cases hv0.symm.trans hv1
      exact hInvS g x _ k u _ T0 v T h (List.mem_map_of_mem hx) hctx hh hvk hT1 hp
    · cases hy
  have hQWn : ∀ s, quantData R r L [] s = true → ∀ env v, O.WF (.has_type (linkProgram R r L) env v (.ADTType s [])) :=
    fun s hs => hQW s (by
      simp only [quantData, matched, List.any_nil, Bool.false_or] at hs
      simp only [quantData, hs, Bool.or_true])
  -- the Boolean expressions of the input hold as their lowerings, in any environments of values that relate
  have hHoldG : ∀ M', UpPairs O R.program (linkProgram R r L) (L.sig R) C Cd
        (linkCT O (linkCd O R.program) R L) up M' →
      (∀ s, quantData R r L M' s = true → ∀ env v, O.WF (.has_type (linkProgram R r L) env v (.ADTType s []))) →
      ∀ {Γ : Id → Option (Expr × LK)} {env : Env}, env_types env = [] →
      EnvOk G O (linkProgram R r L) (L.sig R).cmap C (L.sig R).kinds Cd 0 Γ env (.Env [] bs') (linkCT O cd R L) →
      ∀ (fuel : Int) e e', holdsQ R r L M' Γ e e' = true →
      ftruth Gs O R.program fuel env e = .Ok true →
      ∃ B : Int, ∀ f, B ≤ f → feval G O (linkProgram R r L) f (.Env [] bs') e' = .Ok (.BoolV true) :=
    fun M' hUp hQW Γ env hty hE fuel e e' hc hn => holds_applyLams (Pc := R.sorted) (M := M') hO hTW hTQ hS hLam hUn hRf hKo hMo hAp hF hC hGn hIn
      hInl ⟨rfl, rfl, rfl, fun _ => gtOk_sorted_program R, link_partial L R⟩ hSE
      (fun s tps E v hd hcl ht => ⟨hHas _ v _ E ht (dsorts_noCloT hO hTW hd hcl ht)
        (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht), dsorts_noCloT hO hTW hd hcl ht⟩)
      (fun v' a c s' E' hw h => by
        simp only [Link.sig] at hw
        split at hw
        · next c0 s0 h1 h2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          have hc := List.all_eq_true.mp (wrapLinkCheck.ctors hwl) _ (Inox.Lowered.mem_of_lookup h1)
          simp only [h2] at hc
          exact wrap_typed hO hTQ hc h
        · cases hw) hBI hCl hUp hTF hTS hNf hQW hty hE hc hn
  have hHoldW : ∀ M', UpPairs O R.program (linkProgram R r L) (L.sig R) C Cd
        (linkCT O (linkCd O R.program) R L) up M' →
      (∀ s, quantData R r L M' s = true → ∀ env v, O.WF (.has_type (linkProgram R r L) env v (.ADTType s []))) →
      ∀ (fuel : Int) e e', holdsQ R r L M' (L.ctx R) e e' = true →
      ftruth Gs O R.program fuel (.Env [] bs) e = .Ok true →
      ∃ B : Int, ∀ f, B ≤ f → feval G O (linkProgram R r L) f (.Env [] bs') e' = .Ok (.BoolV true) :=
    fun M' hUp hQW => hHoldG M' hUp hQW rfl hEnv
  have hHold0 := hHoldW M hUp hQW
  have hra : RefAtoms G O (linkProgram R r L) (dataOf r) (.Env [] bs')
      (fun K _ => refAtom R.ctors R.sorts L.κ (refOk L) (plainOk R) (dataOf r) (quotCons R L) (queryVars r) (refTyOf R L) K) :=
    refAtoms_of hO hDo hPD hHV hbs' (Q := R.program) (fun a y T z B p w hy hT hp hB hpu hw => by
      simp only [refTyOf, refVar, Option.map_eq_some_iff] at hT
      obtain ⟨⟨x, Tx⟩, hfd, rfl⟩ := hT
      have hx := lookup_of_find? (fun _ _ _ => rfl) hfd
      have hc := List.find?_some hfd
      simp only at hc
      split at hc
      · next y1 k hctx =>
        simp only [beq_iff_eq] at hc
        subst hc
        obtain ⟨u, hu, hh, v', hvk, hf⟩ := hEnv x _ _ hctx
        have hf := hf 0 (le_refl _)
        rw [fevalA] at hf
        refine hRefS x Tx y1 k u v' a z B p w hx hctx hu hh hvk hp hB hpu hy ?_
        rw [← hw]
        refine partVc_congr fun y' hy' => ?_
        cases hy.symm.trans hy'
        exact hf.symm
      · cases hc)
      fun a y T U z p w hy hT hp hB hq hpu hw => by
      simp only [refTyOf, Option.map_eq_some_iff] at hT
      obtain ⟨⟨x, Tx⟩, hfd, rfl⟩ := hT
      simp only [quotCons, hfd] at hq
      simp only [refVar] at hfd
      have hx := lookup_of_find? (fun _ _ _ => rfl) hfd
      have hc := List.find?_some hfd
      simp only at hc
      split at hc
      · next y1 k hctx =>
        simp only [beq_iff_eq] at hc
        subst hc
        obtain ⟨u, hu, hh, v', hvk, hf⟩ := hEnv x _ _ hctx
        have hf := hf 0 (le_refl _)
        rw [fevalA] at hf
        refine hConsS x Tx y1 k u v' a U z p w hx hctx hu hh hvk hp hB hq hpu hy ?_
        rw [← hw]
        refine partVc_congr fun y' hy' => ?_
        cases hy.symm.trans hy'
        exact hf.symm
      · cases hc
  -- and so do those that constraints of the input hold as
  have hAtoms : ∀ M', (∀ (fuel : Int) e e', holdsQ R r L M' (L.ctx R) e e' = true →
        ftruth Gs O R.program fuel (.Env [] bs) e = .Ok true →
        ∃ B : Int, ∀ f, B ≤ f → feval G O (linkProgram R r L) f (.Env [] bs') e' = .Ok (.BoolV true)) →
      ∀ c, holdsAtom R r L M' c = true → ∃ B : Int, ∀ f, B ≤ f →
        feval G O (linkProgram R r L) f (.Env [] bs') c = .Ok (.BoolV true) := by
    intro M' hH c h
    obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
    obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
    obtain ⟨n, hn⟩ := hsol q hq
    refine hH n e c h ?_
    unfold finalParts at he
    split at he
    · next es =>
      rcases List.mem_cons.mp he with rfl | he
      · exact hn
      · exact Inox.FMono.ftruth_of_bool (ftruth_and_conjs hn e he)
    · simp only [List.mem_singleton] at he
      subst he
      exact hn
  have hrf : RefAtoms G O (linkProgram R r L) (dataOf r) (.Env [] bs') (quotRef R r L M) := by
    intro K ns c h hK hN
    rcases Bool.or_eq_true_iff.mp h with h | h
    rotate_left
    · -- the refinements of the elements of the sets of the input, at the elements of the unfoldings of their sets
      obtain ⟨⟨q, e, rest⟩, ht, h⟩ := List.any_eq_true.mp h
      simp only at h
      split at h
      · next y hroot =>
        split at h
        · next x Tx hxv =>
          split at h
          · next z B p y' A ke hT hctx =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨⟨rfl, hpu⟩, hok⟩, hb⟩, hq⟩ := h
            have hx := lookup_of_find? (fun _ _ _ => rfl) hxv
            obtain ⟨v, hv, hvT⟩ := bind_lookup_typedF R.tyOf R.vars vs bs hbs hvsT x Tx hx
            have hvT : O.has_type R.program (.Env [] (R.bindsOf vs)) v (R.tyOf x Tx) = true :=
              hvT.elim (·.2.1) (·.1)
            rw [hT] at hvT
            -- the element is the lowering of one of the set of the input
            obtain ⟨x0, B0, ys, he, hys, hx0⟩ := heads_elem hN 100 ht
            rw [hroot] at hys
            obtain ⟨u, hu, hh, v', hvk, hf⟩ := hEnv x _ _ hctx
            have hf := hf 0 (le_refl _)
            rw [fevalA] at hf
            simp only [env_vars, partV] at hys hf he
            cases hf.symm.trans hys
            simp only [env_vars] at hu
            rw [hu] at hv
            cases hv
            obtain ⟨b, us, rfl, -, hus, -⟩ := (has_type_set hO hTW.toAnswered).mp hvT
            cases hh with
            | mset hke _ _ _ =>
            simp only [VK] at hvk
            obtain ⟨u0, hu0, hvk0⟩ := hvk.2 x0 hx0
            obtain ⟨n, hn⟩ := refine_feval (Gs := Gs) (S := L.sig R) hO hTW hIn.refs rfl (hus u0 hu0) hpu hok hb bs
            have hE' : EnvOk G O (linkProgram R r L) (L.sig R).cmap C (L.sig R).kinds Cd 0
                (fun w => if w = z then some (.Variable e, ke) else L.ctx R w) (env_bind (.Env [] bs) z u0)
                (.Env [] bs') (linkCT O cd R L) := by
              intro w y1 k1 hw
              by_cases hwz : w = z
              · subst hwz
                simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hw
                obtain ⟨rfl, rfl⟩ := hw
                refine ⟨u0, by simp [env_bind, env_vars, lookup_var], hke u0 hu0, x0, hvk0, fun m _ => ?_⟩
                rw [fevalA]; exact he
              · simp only [hwz, ite_false] at hw
                obtain ⟨u1, hu1, hh1, w1, hvk1, hf1⟩ := hEnv w _ _ hw
                refine ⟨u1, ?_, hh1, w1, hvk1, hf1⟩
                simp only [env_bind, env_vars, lookup_var] at hu1 ⊢
                simp [hwz, hu1]
            obtain ⟨B1, hB1⟩ := hHoldG M hUp hQW (by simp [env_bind, env_types]) hE' n p c hq
              (Inox.FMono.ftruth_of_bool hn)
            exact ⟨B1, fun m hm => by rw [feval_boolA, hB1 m hm]⟩
          · simp at h
        · simp at h
      · simp at h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · exact hra K ns c h hK hN
        · obtain ⟨B, hB⟩ := hAtoms M hHold0 c h
          exact ⟨B, fun m hm => by rw [feval_boolA, hB m hm]⟩
      · -- the refinements of the types of the input at the parts of its variables, where they are selected
        unfold refHold at h
        split at h
        · next a _ =>
          split at h
          · next y hy =>
            split at h
            · next x Tx hxv =>
              split at h
              · next ai gs hp =>
                split at h
                · next z B p hU =>
                  simp only [Bool.and_eq_true] at h
                  obtain ⟨⟨⟨⟨hpu, hok⟩, hb⟩, hgs⟩, hq⟩ := h
                  have hx := lookup_of_find? (fun _ _ _ => rfl) hxv
                  obtain ⟨v, hv, hvT⟩ := bind_lookup_typedF R.tyOf R.vars vs bs hbs hvsT x Tx hx
                  have hvT : O.has_type R.program (.Env [] (R.bindsOf vs)) v (R.tyOf x Tx) = true :=
                    hvT.elim (·.2.1) (·.1)
                  obtain ⟨n, hn⟩ := guardIn_holds (Gs := Gs) (S := L.sig R) hO hTW hIn.refs (plainOk_plain O R)
                    (vr := fun y => (refVar R L y).map Prod.fst) (by simp [hxv]) hv rfl hvT hy hp hU hpu hok hb
                  obtain ⟨B0, hB0⟩ := hHold0 n _ _ hq hn
                  exact ⟨B0, fun m hm => by rw [feval_boolA, guardQ_true hK gs hgs (hB0 m hm)]⟩
                · simp at h
              · simp at h
            · simp at h
          · simp at h
        · simp at h
  -- the variables of quotients are their own classes
  -- the values of the Boolean variables that the solver assumed of its own
  have hlv : ∀ y, (coreVars r).any (·.1 == y) = true → L.pre y = none →
      ((queryVars r).lookup y matches some .BooleanType) = true →
      lookup_var bs' y = .Ok (.BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)) := by
    intro y hy hpre hyb
    have hyb : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y =
        some .BooleanType := by
      revert hyb
      cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
      | none => simp
      | some T => cases T <;> simp
    obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hy
    rw [hl' y (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpy⟩)]
    have hlcN : (L.lc.lookup y).isSome = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨⟨ps, b, h'⟩, hlk⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨hcq, -⟩ := (lamsClosed_spec hlc).1 _ (Inox.Lowered.mem_of_lookup hlk)
      cases (lcCheck_spec hcq).1.symm.trans hyb
    rw [hgq hlcN]
    simp only [gq, queryVal, hpre, hwk, List.lookup_nil, hyb, Option.getD_none, swVal_nil]
  have hTv : ∀ y ∈ trueVars r L, lookup_var bs' y = .Ok (.BoolV true) := fun y hy => by
    obtain ⟨hy, h⟩ := List.mem_filter.mp hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rw [hlv _ (List.any_eq_true.mpr ⟨p, hp, by simp⟩) h.1.1 h.1.2, h.2]
    rfl
  have hOv : ∀ (m : Int), 1 ≤ m → ∀ p ∈ quotOwnParts R r L xq, feval G O (linkProgram R r L) m (.Env [] bs')
      (.Equals p.1 (.FunctionInvocation p.2 [] [p.1])) = .Ok (.BoolV true) := by
    rintro m hm ⟨a, g⟩ hp
    obtain ⟨x, y, k, T, hx, hctx, hl, h⟩ := hOwnV a g hp
    obtain ⟨u, -, hh, v', hvk, hf⟩ := hEnv x _ _ hctx
    have h0 := hf 0 (le_refl _)
    rw [fevalA] at h0
    obtain ⟨v1, hv1, hT1⟩ := bind_lookup_typed _ _ bs' hbs' hHV _ _ hl
    cases h0.symm.trans hv1
    obtain ⟨U, w, w', hE, hv, hw, hw', he, hc⟩ := h u v' hh hvk hT1 (.Env [] bs') h0
    have hg : feval G O (linkProgram R r L) m (.Env [] bs') (.FunctionInvocation g [] [a]) = .Ok w' := by
      rw [fevalA]; simp only [feval_listA, hv m]; exact hc m hm _
    rw [feval_equals_ok (hv m) hg, value_eq_hasV hDo hO _ hPD hE hw hw', he]
    simp
  have hSP : SetParts (dataOf r) (lookup_var bs') (setPartsR r) := fun q e rest hm => by
    obtain ⟨⟨y, a1, hy⟩, -, a2, a3⟩ := setPartsOk_mem hparts _ hm
    rw [partV_congr (lk' := fun y => .Ok (g1 y)) fun y' hy' => by
      cases hy.symm.trans hy'; exact hl1 y a1, hl1 e a2, hl1 rest a3]
    exact j2 q e rest hm
  -- the graph answers the constants of the lambdas with their values in the query, at the values that the
  -- query passes for the captured variables, which are lowerings of theirs
  have hlcV : ∀ c ps b h, L.lc.lookup c = some (ps, b, h) → ∃ gc ws v, G c = some gc ∧
      List.Forall₂ (fun p w' => lookup_var bs' p.2 = .Ok w') ((L.la.lookup c).getD []) ws ∧
      List.Forall₂ (fun p w' => ∃ w, lookup_var bs p.1 = .Ok w ∧
        LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w') ((L.la.lookup c).getD []) ws ∧
      gc ws = .Ok v ∧ lookup_var bs' c = .Ok v := by
    intro c ps b h hlk
    obtain ⟨hcq, hcp, hcore, -⟩ := (lamsClosed_spec hlc).1 _ (Inox.Lowered.mem_of_lookup hlk)
    obtain ⟨gc, hG, hgc⟩ := hGc _ _ _ _ hlk
    obtain ⟨hv, hpre, -, -, -, -, -, -, -, -, -, -, hlaO, -⟩ := lcCheck_spec hcq
    simp only at hv hpre hcp hlaO
    -- the values that the query passes for the captured variables are lowerings of theirs
    have hjf : L.jf = [] := by
      have h := hFO
      simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at h
      exact h.2.2.1
    have hcap : ∀ p ∈ (L.la.lookup c).getD [], lookup_var bs' p.2 = .Ok (laVal cd R r L bsR [] p) ∧
        ∃ w, lookup_var bs p.1 = .Ok w ∧ LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd
          c p.1 w (laVal cd R r L bsR [] p) := by
      intro p hp
      obtain ⟨hk, hpp, hpc⟩ := capsPlain_spec hcp p hp
      rcases hk with ⟨hg, hpl, hal, htd, htq⟩ | ⟨hg, hsm, htd⟩ | ⟨hg, hctx⟩ | ⟨g', hψ, hg, hfn⟩
      · have hψ : L.ψ.lookup p.1 = none := Link.capG_none hg
        have hT : R.vars.lookup p.1 = some (L.ltTy c p.1) := by
          rcases hlaO p hp with ⟨-, -, ⟨hn, -⟩ | ⟨-, hT, -⟩⟩ | ⟨_, _, _, _, hg', -⟩ | ⟨_, _, _, hg', -⟩
          · rw [hpp] at hn; cases hn
          · exact hT
          · rw [hg] at hg'; cases hg'
          · rw [hψ] at hg'; cases hg'
        have hfa := capPlain_arrow hpl
        obtain ⟨v, hv1, hv2, hgv⟩ := hgN p.1 _ p.2 hT hpp
        have hv0 : lookup_var bs p.1 = .Ok v := by
          obtain ⟨v0, hv0, hvR, h0, -⟩ := hgR p.1 _ p.2 hT hpp
          have hr := repOf_spec hRs v0
          rw [Result.Ok.inj (hvR.symm.trans hv1)] at hr
          have h0 : OfTy R.ctors R.sorts (L.ltTy c p.1) v0 := h0.elim (·.2.1) fun h => by
            have h1 := h.1
            rw [hfa.1] at h1; cases h1
          rw [hv0, repV_det hr (repV_primTup (ofTy_plain (T' := (L.sig R).kinds) (Cd := Cd) (τ := L.τ)
            (ds := L.ds R) (cg := L.cg R) (M := L.μ) hpl h0).1)]
        have hlv : laVal cd R r L bsR [] p = g p.2 :=
          (queryVal_laVal_pre hψ hpp).symm.trans (hgP hpp).symm
        refine ⟨by rw [hlv]; exact hl' _ hpc, v, hv0, ?_⟩
        rw [hlv, hgv]
        have hof : OfTy R.ctors R.sorts (L.ltTy c p.1) v := hv2.elim (·.1) fun h => by
          have h1 := h.1.1
          rw [hfa.2] at h1; cases h1
        have hkk : (L.sig R).lamKind c p.1 = argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1) := by
          simp only [Link.sig, hg, htd, tdK_none]
        have hHv : Has (L.sig R).kinds Cd (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) v :=
          (ofTy_plain (T' := (L.sig R).kinds) (Cd := Cd) (τ := L.τ) (ds := L.ds R) (cg := L.cg R) (M := L.μ)
            hpl hof).2.1
        have hval : (if isFunArrow (L.ltTy c p.1) = true then L.fnVal p.1 (cd (L.xCodeTy R p.1) v)
            else tdWrap (List.lookup p.2 L.td) (L.ltTy c p.1) (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ
              L.τs L.μ (L.ds R) (L.fk R) (L.ltTy c p.1) v)) = capLow v := by
          simp only [hfa.1, Bool.false_eq_true, ↓reduceIte]
          rw [lowerQ_plain hpl hal hof]
          rcases htq with hs | hn
          · refine tdWrap_of_ne fun Ts he => ?_
            rw [he] at hs; simp [capScalar] at hs
          · rw [hn, tdWrap_none]
        unfold LamArgV
        rw [hkk, hval]
        exact ⟨hHv, vk_plain hpl hHv⟩
      · have hψ : L.ψ.lookup p.1 = none := Link.capG_none hg
        have hT : R.vars.lookup p.1 = some (L.ltTy c p.1) := by
          rcases hlaO p hp with ⟨-, -, ⟨hn, -⟩ | ⟨-, hT, -⟩⟩ | ⟨_, _, _, _, hg', -⟩ | ⟨_, _, _, hg', -⟩
          · rw [hpp] at hn; cases hn
          · exact hT
          · rw [hg] at hg'; cases hg'
          · rw [hψ] at hg'; cases hg'
        have hfa := capSetMap_arrow hsm
        obtain ⟨v, hv1, hv2, hgv⟩ := hgN p.1 _ p.2 hT hpp
        have hv0 : lookup_var bs p.1 = .Ok v := by
          obtain ⟨v0, hv0, hvR, h0, -⟩ := hgR p.1 _ p.2 hT hpp
          have hr := repOf_spec hRs v0
          rw [Result.Ok.inj (hvR.symm.trans hv1)] at hr
          have h0 : OfTy R.ctors R.sorts (L.ltTy c p.1) v0 := h0.elim (·.2.1) fun h => by
            have h1 := h.1
            rw [hfa.1] at h1; cases h1
          rw [hv0, repV_det hr (capSetMap_val (cs := R.ctors) (ss := R.sorts) (cd := cd) (K' := (L.sig R).ctors) (τ := L.τ) (τs := L.τs) (M := L.μ)
            (ds := L.ds R) (T' := (L.sig R).kinds) (Cd := Cd) (K := (L.sig R).cmap) (C := C)
            (CT := linkCT O (linkCd O R.program) R L) (cg := L.cg R) (rep := C.rep) hO hCl hsm h0).2.2.2]
        have hlv : laVal cd R r L bsR [] p = g p.2 :=
          (queryVal_laVal_pre hψ hpp).symm.trans (hgP hpp).symm
        refine ⟨by rw [hlv]; exact hl' _ hpc, v, hv0, ?_⟩
        rw [hlv, hgv]
        have hof : OfTy R.ctors R.sorts (L.ltTy c p.1) v := hv2.elim (·.1) fun h => by
          have h1 := h.1.1
          rw [hfa.2.1] at h1; cases h1
        have hS := capSetMap_val (cs := R.ctors) (ss := R.sorts) (cd := cd) (K' := (L.sig R).ctors) (τ := L.τ) (τs := L.τs) (M := L.μ)
            (ds := L.ds R) (T' := (L.sig R).kinds) (Cd := Cd) (K := (L.sig R).cmap) (C := C)
            (CT := linkCT O (linkCd O R.program) R L) (cg := L.cg R) (rep := C.rep) hO hCl hsm hof
        have hkk : (L.sig R).lamKind c p.1 = argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1) := by
          simp only [Link.sig, hg, htd, tdK_none]
        have hval : (if isFunArrow (L.ltTy c p.1) = true then L.fnVal p.1 (cd (L.xCodeTy R p.1) v)
            else tdWrap (List.lookup p.2 L.td) (L.ltTy c p.1) (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ
              L.τs L.μ (L.ds R) (L.fk R) (L.ltTy c p.1) v)) =
            lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ltTy c p.1) v := by
          simp only [hfa.1, Bool.false_eq_true, ↓reduceIte]
          rw [tdWrap_of_ne hfa.2.2]
          simp only [lowerQ, hS.1, Option.isSome_some, ↓reduceIte]
        unfold LamArgV
        rw [hkk, hval]
        exact ⟨hS.2.1, hS.2.2.1⟩
      · -- a variable of the link at the kind of the lambda: the environment relates the two values
        have hψ : L.ψ.lookup p.1 = none := Link.capG_none hg
        obtain ⟨w, hw, hH, v', hvk, hev⟩ := hEnv p.1 _ _ hctx
        have hv' := hev 0 (Int.le_refl 0)
        rw [fevalA] at hv'
        have hlv : laVal cd R r L bsR [] p = g p.2 :=
          (queryVal_laVal_pre hψ hpp).symm.trans (hgP hpp).symm
        have hg2 : lookup_var bs' p.2 = .Ok (g p.2) := hl' _ hpc
        refine ⟨by rw [hlv]; exact hg2, w, hw, ?_⟩
        rw [hlv, ← Result.Ok.inj (hv'.symm.trans hg2)]
        exact ⟨hH, hvk⟩
      · -- a function value of the input, which the query passes as its code
        obtain ⟨T, hT, hf⟩ : ∃ T, R.vars.lookup p.1 = some T ∧ isFunArrow T = true := by
          rcases hlaO p hp with ⟨hn, -⟩ | ⟨_, _, _, hψ', -⟩ | ⟨_, _, _, -, -, -, -, hT, -⟩
          · rw [hg] at hn; cases hn
          · rw [hψ] at hψ'; cases hψ'
          · exact hT
        obtain ⟨v, hv0, hv1, hv2, hgv⟩ := hgR p.1 T p.2 hT hpp
        have hfa : repOf C.rep v = v := hv2.elim (fun h => by rw [h.1] at hf; cases hf) (·.2.1)
        have hlv : laVal cd R r L bsR [] p = g p.2 := by
          rw [hgP hpp]
          simp only [gq, laVal, queryVal, hψ, hpp, hT, hv1, hf, Option.isSome_some, ite_true]
        obtain ⟨y, hy⟩ : ∃ y, L.ρ.lookup p.1 = some y := by
          simp only [Link.pre, Option.map_eq_some_iff] at hpp
          obtain ⟨e, he, hee⟩ := hpp
          have h := Inox.Typing.lookup_of_mem' (l := L.ρ) (c := e.1) (v := e.2)
            (List.mem_of_find?_eq_some he)
          rwa [hee] at h
        have hx : L.ctx R p.1 = some (.Variable y, .code g') := by
          simp only [Link.ctx, hy, hT, hf, ite_true, hψ, hfn]
        obtain ⟨v0, hv0', hH, v', hvk, -⟩ := hEnv p.1 _ _ hx
        simp only [env_vars] at hv0'
        cases hv0.symm.trans hv0'
        obtain ⟨-, -, -, j, -, -, rfl, -⟩ := vk_code_clo hvk
        have hj := vk_code_link hjf hvk
        have hkk : (L.sig R).lamKind c p.1 = .code g' := by simp only [Link.sig, hg, hfn]
        have hgp : g p.2 = .IntV (linkCd O R.program (L.dTy R g') v) := by
          rw [hgv]
          simp only [hf, ite_true, hfa, Link.fnVal, hψ, hfn, Link.xCodeTy, cd]
        refine ⟨by rw [hlv]; exact hl' _ hpc, v, hv0, ?_⟩
        unfold LamArgV
        rw [hlv, hgp, hkk, ← hj]
        exact ⟨hH, hvk⟩
    obtain ⟨j, hj⟩ := hgc (((L.la.lookup c).getD []).map fun p => laVal cd R r L bsR [] p) bs (by
      simp only [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun p hp => (hcap p hp).2)
    refine ⟨gc, ((L.la.lookup c).getD []).map fun p => laVal cd R r L bsR [] p, _, hG, ?_, ?_, hj, ?_⟩
    · simp only [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun p hp => (hcap p hp).1
    · simp only [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun p hp => (hcap p hp).2
    · rw [hl' _ hcore]
      simp only [g, hlk, hG, hj, Option.isSome_some, answerInt, ite_true]
  -- the functions that are marked so are answered, or are lowered from the input, with bodies that never get stuck
  have hSafe : ∀ p ∈ (freeSigs r).zip (freeBodies R r L), p.1.safe = true →
      (p.1.app = false ∧ p.1.fail = false ∧ G p.1.name = none ∧ (splitRefs p.2).1 = [] ∧
        Inox.Bridge.HasTy (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 p.1.ret ∧
        safeB (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 = true) ∨ AnswersNS G (dataOf r) p.1 := by
    intro p hp hs
    refine (hNS _ (List.of_mem_zip hp).1 hs).symm.imp_left fun ⟨hG0, hab, han⟩ => ?_
    have hto : L.total p.1.name = false := by
      simp only [Link.answers, Bool.or_eq_false_iff] at han
      replace han := han.2
      simp only [Link.total, Bool.or_eq_false_iff]
      exact ⟨han.1.1.1.1.1.2, han.1.2⟩
    have h := (hfree p hp).1
    simp only [hs, Bool.not_true, Bool.false_or, safeFree, hab, hto, han, Bool.not_false,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hA, hFl⟩, hr⟩, hk⟩, hi⟩, hsb⟩ := h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    refine ⟨hA, hFl, hG0, hr, ?_, hsb⟩
    rw [kind_spec hk]
    exact infer_sound hDo hFd _ _ _ k (hi.trans hk)
  refine ⟨_, freeOk_of_bodiesApp _ hDo hFd hsrc'.1.1.1.2 ⟨by simp [freeBodies], fun p hp hA hFl => ?_⟩
      (fun s hs h => by have := hfs s hs; simp [h] at this)
      (fun s hs h => by have := hfs s hs; simp [h] at this) (fun s hs => (hfs s hs).2) fun p hp hs => hSafe p hp hs,
    hTy, ⟨hHV, bs', hbs', fun q' hq' => ?_⟩, bs', hbs', hEnv, fun p hp hn v hv => by
      cases (hl1 _ (List.mem_map_of_mem hp)).symm.trans hv
      exact hGood p hp hn, hAtoms []
        (hHoldW [] { hUp with data := fun _ _ _ _ _ _ hm => absurd hm List.not_mem_nil } hQWn), fun c ps b h hlk =>
      let ⟨gc, ws, v, h1, h0, h2, h3, h4⟩ := hlcV c ps b h hlk
      ⟨gc, ws, v, h1, h0, h2, h3, h4⟩⟩
  · refine (hGf _ (List.of_mem_zip hp).1).imp (fun h => ⟨h, ?_⟩) id
    have hap : (L.sig R).apps p.1.name = none := by
      cases h' : (L.sig R).apps p.1.name with
      | none => rfl
      | some q => exact absurd h (hGa _ _ h')
    have hcse : L.cs.any (·.1 == p.1.name) = false := by
      cases hc : L.cs.any (·.1 == p.1.name) with
      | false => rfl
      | true =>
        obtain ⟨K, V, -, hK⟩ := hKs p.1.name hc
        rw [hK] at h
        cases h
    have hmge : L.mg.any (fun m => m.h == p.1.name || m.c == p.1.name) = false := by
      rw [Bool.eq_false_iff]
      intro hm
      obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
      simp only [Bool.or_eq_true, beq_iff_eq] at he
      rcases he with he | he
      · exact (hGm m hm).1 (he ▸ h)
      · exact (hGm m hm).2 (he ▸ h)
    have hυe : L.υ.any (·.2 == p.1.name) = false := by
      rw [Bool.eq_false_iff]
      intro hm
      obtain ⟨q, hq, he⟩ := List.any_eq_true.mp hm
      exact hGυ q hq (by rw [beq_iff_eq.mp he]; exact h)
    have hlfn : L.lf.any (·.1 == p.1.name) = false := by
      rw [Bool.eq_false_iff]
      intro hm
      obtain ⟨q, hq, he⟩ := List.any_eq_true.mp hm
      exact hGlf q hq (by rw [beq_iff_eq.mp he]; exact h)
    have h := (hfree p hp).2
    simp only [hA, hFl, Bool.false_eq_true, ↓reduceIte, hap, Option.isSome_none, hυe, hmge, hcse, hfpse,
      hlfn, List.any_nil, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
    rw [kind_spec hk]
    exact infer_sound hDo hFd _ _ _ k (h.2.trans hk)
  · have h := hq q' hq'
    simp only [firstOrderArm, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | ⟨q, hqm, hc⟩) | ⟨⟨hfe, hes⟩, q, hqm, hp⟩
    · -- a Boolean variable that the solver assumed of its own
      simp only [solverLit, Bool.and_eq_true] at h
      obtain ⟨hy, hlit⟩ := h
      split at hy
      · next y =>
        simp only [litOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hlit
        obtain ⟨⟨⟨⟨⟨hpre, -⟩, -⟩, -⟩, hn⟩, hyb⟩ := hlit
        exact ⟨1, .inl (Inox.FMono.ftruth_of_bool (by
          simp only [fevalA, env_vars, hlv y hy hpre hyb, hn, Bool.not_false]))⟩
      · next y =>
        simp only [litOk, Bool.and_eq_true, beq_iff_eq] at hlit
        obtain ⟨⟨⟨⟨hpre, -⟩, -⟩, -⟩, hyb⟩ := hlit
        have hn : negated (queryOf r.tuples (appIds r) r.query) y = true :=
          List.any_eq_true.mpr ⟨_, hq', by simp⟩
        exact ⟨1, .inl (Inox.FMono.ftruth_of_bool (by
          simp only [fevalA, feval_boolA, env_vars, hlv y hy hpre hyb, hn, Bool.not_true,
            Bool.not_false]))⟩
      · next y y' =>
        simp only [litOk, Bool.and_eq_true, beq_iff_eq] at hlit
        obtain ⟨rfl, hyT⟩ := hlit
        split at hyT
        · cases hyT
        · cases hyT
        next T hns hm =>
        have hmm := Inox.Lowered.mem_of_lookup hm
        have hE := varEq_holds (G := G) (env := .Env [] bs') (m := 1) hO hDo hFd hPD hy hm
          (fun As B h => hns As B (h ▸ rfl)) (hl1 y (List.mem_map.mpr ⟨_, hmm, rfl⟩))
          (forall₂_mapP_mem g1 hHV _ hmm)
        refine ⟨1, ?_⟩
        cases hfe : hasFnEq (dataOf r) (sigsR r) (queryVars r) (.Equals (.Variable y) (.Variable y)) with
        | false => exact .inl (Inox.FMono.ftruth_of_bool (hE.2 hfe))
        | true => exact .inr ⟨Inox.Bridge.qhOnly_of_fnEq hfe, hy, hE.1⟩
      · -- `true ∨ …`, as the solver marks the lambdas it makes
        exact ⟨1, .inl (Inox.FMono.ftruth_of_bool (by simp [fevalA, feval_orA, feval_boolA]))⟩
      · cases hy
    · -- the graph answers the constants of the lambdas with their values in the query
      have hcs : Inox.Subst.ConstsOk G (L.lmArgsW false) bs' := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hq : q ∈ L.lc := by simpa only [hlme, List.nil_append] using (List.mem_filter.mp hq).1
        obtain ⟨⟨ps, b, h⟩, hlk⟩ := Inox.Typing.lookup_of_mem' (c := q.1) (v := q.2) hq
        obtain ⟨gc, ws, v, h1, h2, -, h3, h4⟩ := hlcV _ _ _ _ hlk
        exact ⟨gc, v, ws, h1, List.forall₂_map_left_iff.mpr h2, h3, h4⟩
      obtain ⟨n, hn⟩ := hsol q hqm
      obtain ⟨B, hB⟩ := holds_applyLams (Pc := R.sorted) (M := M) hO hTW hTQ hS hLam hUn hRf hKo hMo hAp hF hC hGn hIn
        hInl ⟨rfl, rfl, rfl, fun _ => gtOk_sorted_program R, link_partial L R⟩ hSE
        (fun s tps E v hd hcl ht => ⟨hHas _ v _ E ht (dsorts_noCloT hO hTW hd hcl ht)
          (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht), dsorts_noCloT hO hTW hd hcl ht⟩)
        (fun v' a c s' E' hw h => by
          simp only [Link.sig] at hw
          split at hw
          · next c0 s0 h1 h2 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            have hc := List.all_eq_true.mp (wrapLinkCheck.ctors hwl) _ (Inox.Lowered.mem_of_lookup h1)
            simp only [h2] at hc
            exact wrap_typed hO hTQ hc h
          · cases hw) hBI hCl hUp hTF hTS hNf hQW rfl hEnv hc hn
      have hB2 : ∀ m, max B 1 ≤ m → feval G O (linkProgram R r L) m (.Env [] bs') (dropTyp R r L xq M q') =
          .Ok (.BoolV true) := fun m h1 => by
        have h := hB m (le_trans (le_max_left _ _) h1)
        unfold lamSub lamSubW at h
        split at h
        · next hsc =>
          exact (Inox.Subst.feval_substC_eq hO (lt_of_lt_of_le Int.zero_lt_one (le_trans (le_max_right _ _) h1))
            hsc hcs).trans h
        · exact h
      have hLead := fun {m : Int} (hm : 1 ≤ m) => dropLead_eval
        (P := linkProgram R r L) hO (fun g hg v m hm => typingSyms_true (R := R) hsrc hg (hGt g hg) hm v) 100 _ _ (trueSyms R L 100 (splitPrems 100 q')) m hm
        (Inox.Closures.bind_all_bound _ _ hbs')
      obtain ⟨M0, hM0⟩ := dropPrems_sound hO hDo hFd hPD hHV hbs'
        (fun g hg v m hm => typingSyms_true hsrc hg (hGt g hg) hm v) hIv hSP (B := max B 1) fun m hm =>
          dropCalls_ok hO hDo hPD hHV hbs' (fun g hg v m hm => typingSyms_true hsrc hg (hGt g hg) hm v)
            (le_trans (le_max_right _ _) hm) (hOv m (le_trans (le_max_right _ _) hm)) hTv 100 _ _ (hB2 m hm)
      obtain ⟨M, hM⟩ := dropTypings_sound hO hDo hFd hPD hHV hbs'
        (fun g hg v m hm => typingSyms_true hsrc hg (hGt g hg) hm v) hIv hrf hSP hM0
      exact ⟨max M 1, .inl (Inox.FMono.ftruth_of_bool
        (((trueSyms_eval (hHeld _ (le_max_right _ _)) 100 _).trans (splitPrems_eval 100 q')).symm.trans
          ((hLead (le_max_right _ _)).symm.trans (hM (max M 1) (le_max_left _ _)))))⟩
    · -- a proposition of the input, lowered as `quotPlow` says
      obtain ⟨n, hn⟩ := hsol q hqm
      have hHold : ∀ (fuel : Int) e e', holdsQ R r L M (L.ctx R) e e' = true →
          ftruth Gs O R.program fuel (.Env [] bs) e = .Ok true →
          ∃ B : Int, ∀ f, B ≤ f → feval G O (linkProgram R r L) f (.Env [] bs') e' = .Ok (.BoolV true) :=
        fun fuel e e' hc hn => holds_applyLams (Pc := R.sorted) (M := M) hO hTW hTQ hS hLam hUn hRf hKo hMo hAp hF hC hGn hIn
          hInl ⟨rfl, rfl, rfl, fun _ => gtOk_sorted_program R, link_partial L R⟩ hSE
          (fun s tps E v hd hcl ht => ⟨hHas _ v _ E ht (dsorts_noCloT hO hTW hd hcl ht)
            (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht), dsorts_noCloT hO hTW hd hcl ht⟩)
          (fun v' a c s' E' hw h => by
            simp only [Link.sig] at hw
            split at hw
            · next c0 s0 h1 h2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              have hc := List.all_eq_true.mp (wrapLinkCheck.ctors hwl) _ (Inox.Lowered.mem_of_lookup h1)
              simp only [h2] at hc
              exact wrap_typed hO hTQ hc h
            · cases hw) hBI hCl hUp hTF hTS hNf hQW rfl hEnv hc hn
      have hLow : ∀ (fuel : Int) e e' k v, lowersCheck (L.sig R) 1000 (L.ctx R) e e' k = true →
          feval Gs O R.program fuel (.Env [] bs) e = .Ok v →
          Has (L.sig R).kinds Cd k v ∧ ∃ v', VK (L.sig R).cmap C k v v' (linkCT O cd R L) ∧
            ∃ B : Int, ∀ f, B ≤ f → feval G O (linkProgram R r L) f (.Env [] bs') e' = .Ok v' :=
        fun fuel e e' k v hc hv => lowers_applyLams hO hTW hS hLam hUn hRf hKo hMo hAp hF hC hGn hIn hInl rfl hEnv hc hv
      obtain ⟨N, hN⟩ := (plow_sound (Gs := Gs) (A := asmC Gs O R.program) (f := n) (G := G)
        (Pq := linkProgram R r L) (D := dataOf r) (Sq := sigsR r) (Γq := queryVars r)
        (env' := .Env [] bs') (S := L.sig R) (X := PCtx.plain)
        (Inv := fun γ E => γ = L.ctx R ∧ E = .Env [] bs)
        (H := holdsQ R r L M) (HF := fun Γ e e' => lowersCheck (L.sig R) 1000 Γ e e' .prim)
        (Bl := fun _ => false) (Gd := fun _ => false)
        (FkP := fkQ (L.sig R) xq) (FkN := fkQ (L.sig R) xq)
        (RelE := fun _ k v v' => xqOk xq k = true ∧ Has (L.sig R).kinds Cd k v ∧
          VK (L.sig R).cmap C k v v' (linkCT O cd R L))
        (fun γ E hI neg e e' k hk v hv => by
          obtain ⟨rfl, rfl⟩ := hI
          have hk : fkQ (L.sig R) xq (L.ctx R) e e' k = true := by cases neg <;> exact hk
          simp only [fkQ, Bool.and_eq_true] at hk
          obtain ⟨h1, v', h2, B, h3⟩ := hLow _ e e' k v hk.2 hv
          exact ⟨v', ⟨hk.1, h1, h2⟩, B, h3⟩)
        (fun γ E hI e e' hc hh => by
          obtain ⟨rfl, rfl⟩ := hI
          exact hHold _ e e' hc hh)
        (fun γ E hI e e' hc hh => by
          obtain ⟨rfl, rfl⟩ := hI
          obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
          exact hHold m e e' hc hm)
        (fun _ k v w v' w' a b a' b' m _ _ hv hw h ha hb => by
          have := feval_equals_ok ha hb
          rw [hXK k v w v' w' m (xqOk_xq hv.1) hv.2.1 hw.2.1 hv.2.2 hw.2.2 h.2, h.1] at this
          exact ⟨.bool this, fun _ _ => this⟩)
        (fun _ k k' v w v' w' a b a' b' m _ _ hc hv hw h ha hb => by
          obtain rfl : k = k' := xqOk_compat hv.1 hc
          have := feval_equals_ok ha hb
          rw [hXK _ v w v' w' m (xqOk_xq hv.1) hv.2.1 hw.2.1 hv.2.2 hw.2.2 h.2, h.1] at this
          exact nf_of_false this)
        (fun g v v' h => by
          obtain ⟨_, _, _, j, _, _, hj, _⟩ := vk_code_clo h.2.2
          exact ⟨j, hj⟩)
        (fun _ _ h => by cases h)
        (fun γ E hI e e' hc hh => by
          obtain ⟨rfl, rfl⟩ := hI
          obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hh
          obtain ⟨h1, v', h2, B, h3⟩ := hLow _ e e' .prim v hc hev
          obtain rfl := vt_prim_bool h1 hvt
          rw [vk_primLike_eq rfl h2] at h3
          exact ⟨B, fun m hm => nf_of_false (h3 m hm)⟩)
        hO
        (fun _ _ k a a' v v' A xs s' m _ _ hs => absurd hs.1 (by simp [xqOk]))
        (fun _ _ k a a' A xs s' B ys t' m _ h1 _ => absurd h1.1 (by simp [xqOk]))
        Inox.FLocal.asmC_local
        (fun _ h => by cases h)
        (fun _ _ _ _ _ _ _ h _ => by cases h)
        (fun _ h => boolQ_tyE h) (fun _ h => by cases h)
        1000 (L.ctx R) (.Env [] bs) ⟨rfl, rfl⟩).1 q (dropTyp R r L xq M q') hp hn
      have hLead := fun {m : Int} (hm : 1 ≤ m) => dropLead_eval
        (P := linkProgram R r L) hO (fun g hg v m hm => typingSyms_true (R := R) hsrc hg (hGt g hg) hm v) 100 _ _ (trueSyms R L 100 (splitPrems 100 q')) m hm
        (Inox.Closures.bind_all_bound _ _ hbs')
      obtain ⟨M0, hM0⟩ := dropPrems_sound hO hDo hFd hPD hHV hbs'
        (fun g hg v m hm => typingSyms_true hsrc hg (hGt g hg) hm v) hIv hSP
        (B := max N 1) fun m hm => dropCalls_ok hO hDo hPD hHV hbs'
          (fun g hg v m hm => typingSyms_true hsrc hg (hGt g hg) hm v) (le_trans (le_max_right _ _) hm)
          (hOv m (le_trans (le_max_right _ _) hm)) hTv 100 _ _
          ((hN m (le_trans (le_max_left _ _) hm)).2 hfe hes)
      obtain ⟨M, hM⟩ := dropTypings_sound hO hDo hFd hPD hHV hbs'
        (fun g hg v m hm => typingSyms_true hsrc hg (hGt g hg) hm v) hIv hrf hSP hM0
      exact ⟨max M 1, .inl (Inox.FMono.ftruth_of_bool
        (((trueSyms_eval (hHeld _ (le_max_right _ _)) 100 _).trans (splitPrems_eval 100 q')).symm.trans
          ((hLead (le_max_right _ _)).symm.trans (hM (max M 1) (le_max_left _ _)))))⟩
end

end Inox.Joined
