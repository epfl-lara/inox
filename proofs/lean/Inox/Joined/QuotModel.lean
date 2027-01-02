/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HeldFns
public import Inox.Joined.HoldArgs
public import Inox.Lowered.RepEqual
public import Inox.Joined.InputGraph
public import Inox.Joined.QuotSelf
public import Inox.Joined.LamRuns
public import Inox.Joined.QuotApps
public import Inox.Joined.QuotFacts
public import Inox.Joined.QuotExtLow
public import Inox.Joined.QuotFnExt
public import Inox.Joined.QuotInsts
public import Inox.Joined.QuotPart
public import Inox.Joined.QuotLink
public import Inox.Joined.QuotPred
public import Inox.Joined.InvsRead
public import Inox.Joined.QuotLams
public import Inox.Joined.QuotFails
public import Inox.Joined.QuotUnints
public import Inox.Joined.QuotUrefs
public import Inox.Joined.Answered
public import Inox.Joined.UnintInstances
public import Inox.Joined.QuotConsts
public import Inox.Lowered.QuotientSig
public import Inox.Lowered.InvSound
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
# The link of inputs with quotients

The solver's assumption of the quotients of a program (`QuotientAssumption`) turns a solution of an
input with quotients into one of the query (`quot_model`), for a link that `firstOrderCheck` accepts
and whose class functions and reads of representations are those of the quotients
(`quotLinkCheck`). The graph of the query answers the class functions (`quotGraph`), the dispatchers of
the function values of the variables (`appsBy`), and no other. The solver takes the applications of
these function values as their results, so that they are to be congruent (`FnVal`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy)
open Inox.Quotient (mapBind mapCaps capMem AgreesX agreesX_leastX ReadsChosen HasQuotients QuotientAssumption SortsCmp cmpT fieldShapes readFn readB classGraph
  readGraph resultGraph CongruentT GoodArg dataT Within shapeT HasE)

theorem findCtor_mem {D : List Data} {c : Id} {d : Data} {i : Nat} {fs : List (Id × Ty)}
    (h : findCtor D c = some (d, i, fs)) : d ∈ D ∧ ∃ p ∈ d.ctors, p.1 = c :=
  have h := findCtor_spec h
  ⟨h.1, _, List.mem_of_getElem? h.2, rfl⟩

/-- The functions that apply function values are named by the tables of the link. -/
theorem appTy_answers [ByResults] {R : InputRead} {L : Link} {g : Id} {T : Ty} (h : L.appTy R g = some T) :
    L.answers g = true := by
  unfold Link.appTy at h
  split at h
  · next x _ hf => exact Link.answers_of (.inl ⟨x, by
      have := List.find?_some hf; simp only [beq_iff_eq] at this
      exact this ▸ List.mem_of_find?_eq_some hf⟩)
  · split at h
    · next x _ hf => exact Link.answers_of (.inr (.inl ⟨x, by
        have := List.find?_some hf; simp only [beq_iff_eq] at this
        exact this ▸ List.mem_of_find?_eq_some hf⟩))
    · have hm : ∃ p ∈ L.gt ++ L.wa, p.1 = g := by
        split at h
        · next T' hl => exact ⟨_, List.mem_append_left _ (Inox.Lowered.mem_of_lookup hl), rfl⟩
        · exact ⟨_, List.mem_append_right _ (Inox.Lowered.mem_of_lookup h), rfl⟩
      exact Link.answers_of (.inr (.inr (.inr (.inr (.inr (.inr (.inl hm)))))))

/-- The function `s` of the query, where it is a class function of `Q`, takes the constructions
of the datatype of its quotient to values of it. -/
def absSigOk (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) (s : Sig) : Bool :=
  match Q.abs.find? (·.2.2 == s.name) with
  | none => true
  | some (c, θ, _) => match L.ctorKinds R c θ, s.params with
    | some (i, [_]), [(_, A)] => es.contains i &&
        tysEqB [s.ret, A] [kindLowTy (quotData (dataOf r) L) (.data i),
          kindLowTy (quotData (dataOf r) L) (.data i)] &&
        qArg (foDatas (dataOf r)) A
    | _, _ => false

/-- The constructor `c` of the query is that of the wrapper of a type parameter of the link. -/
def tauWrap (L : Link) (c : Id) : Bool := L.τ.any (·.2 == c)

/-- The parameters `ps` of a lambda are of no instance of the types `ts`: they are not as many, or one is
an integer or a Boolean where `ts` has a function type. -/
def lamsClash : List Ty → List Param → Bool
  | [], [] => false
  | t :: ts, .Param _ p :: ps => ((p matches .IntegerType | .BooleanType) && isArrow t) || lamsClash ts ps
  | _, _ => true

/-- The closures that are function values of the types `ts` to `u` are of lambdas whose parameters don't
clash with `ts`. -/
theorem tcv_clash {O : Oracle} {P : Program} {ts : List Ty} {u : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType ts u) (.ClosureV ps b e)) : lamsClash ts ps = false := by
  cases h with
  | base hb => simp [baseV] at hb
  | clo GT hGT σ Γ hb hbd hval hag =>
    clear hb hbd hval hag hGT
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨x, t⟩ := p
      simp only [param_types, List.map_cons, erase_all, lamsClash, ih, Bool.or_false]
      cases t <;> rfl

/-- A dispatcher of the link that no function value of the input is of: the input has no variables of
functions that the link reads (`Link.ψ`), and the parameters of the lambdas that the query may name by codes
clash with those of its type. Its graph then answers nothing. -/
def Link.deadDisp (L : Link) (R : InputRead) (g : Id) : Bool :=
  L.ψ.isEmpty && match erase (L.dTy R g) with
    | .FunctionType ts _ => (R.codedLams.all fun q => lamsClash ts q.1) &&
        (R.codedDivs.isEmpty || lamsClash ts [.Param "" .IntegerType])
    | _ => false

/-- No function value of the input that the solver answers is of the type of a `Link.deadDisp`
dispatcher. -/
theorem deadDisp_spec [ByResults] {O : Oracle} {R : InputRead} {L : Link} {F : Value → Prop}
    (hFc : ∀ v, F v → ∃ ps b e, v = .ClosureV ps b e)
    (hFn : ∀ ps b e, L.ψ = [] → R.codes (.Lambda ps b) = false → ¬ F (.ClosureV ps b e))
    {g : Id} (hd : L.deadDisp R g = true) {w : Value} (hc : CodeTy O R L g w) (hw : F w) : False := by
  simp only [Link.deadDisp, Bool.and_eq_true, List.isEmpty_iff] at hd
  obtain ⟨hψ, hd⟩ := hd
  obtain ⟨ps, b, e, rfl⟩ := hFc w hw
  have hcd : R.codes (.Lambda ps b) = true := by
    cases h : R.codes (.Lambda ps b) with
    | true => rfl
    | false => exact (hFn ps b e hψ h hw).elim
  obtain ⟨T, hT, ⟨-, htcv⟩, -⟩ := hc
  have hdT : L.dTy R g = T := by simp only [Link.dTy, hT, Option.getD_some]
  rw [hdT] at hd
  split at hd
  · next ts u he =>
    rw [he] at htcv
    obtain ⟨hd, hd'⟩ := Bool.and_eq_true_iff.mp hd
    rcases Bool.or_eq_true_iff.mp hcd with hcd | hcd
    · simp only [List.any_eq_true, Bool.and_eq_true] at hcd
      obtain ⟨q, hq, hp, -⟩ := hcd
      have := List.all_eq_true.mp hd q hq
      rw [Inox.Lowered.paramsEq_eq hp, tcv_clash htcv] at this
      cases this
    · unfold InputRead.codesDiv at hcd
      split at hcd
      · obtain ⟨-, hcd⟩ := Bool.and_eq_true_iff.mp hcd
        rcases Bool.or_eq_true_iff.mp hd' with h | h
        · rw [List.isEmpty_iff.mp h] at hcd
          cases hcd
        · have hc := tcv_clash htcv
          cases ts with
          | nil => cases hc
          | cons t ts => cases ts <;> simp_all [lamsClash]
      · cases hcd
  · cases hd

/-- A dispatcher of a variable of functions of the input, or one of a closure of a lambda that the query may
name by codes, is not a `Link.deadDisp` one. -/
theorem deadDisp_false [ByResults] {O : Oracle} {R : InputRead} {L : Link} {g : Id}
    (h : (∃ x, L.ψ.lookup x = some g) ∨ ∃ ps b e, CodeTy O R L g (.ClosureV ps b e) ∧
      R.codes (.Lambda ps b) = true) : L.deadDisp R g = false := by
  cases hd : L.deadDisp R g with
  | false => rfl
  | true =>
    rcases h with ⟨x, hx⟩ | ⟨ps, b, e, hc, hcd⟩
    · simp only [Link.deadDisp, Bool.and_eq_true, List.isEmpty_iff] at hd
      rw [hd.1] at hx; cases hx
    · exact (deadDisp_spec (F := (· = .ClosureV ps b e)) (fun v hv => ⟨ps, b, e, hv⟩)
        (fun ps' b' e' _ hf hv => by cases hv; rw [hcd] at hf; cases hf) hd hc rfl).elim

/-- The erased type of the arguments of the kind `i` of a dispatcher of the link: that of the function values
of a dispatcher, or of the kind. -/
abbrev Link.argTy (R : InputRead) (L : Link) : LK → Ty :=
  dispArgTy L.srt (L.instTargs R) fun g => erase (L.dTy R g)

/-- The type of the dispatcher `g` is that of the functions from the types of the kinds `ks` to the type of
`k`, but the parameters of a `Link.deadDisp` dispatcher may be of any types. -/
def dispTyB (R : InputRead) (L : Link) (g : Id) (ks : List LK) (k : LK) : Bool :=
  match erase (L.dTy R g) with
  | .FunctionType ts u => (L.deadDisp R g || tysEqB ts (ks.map (L.argTy R))) &&
      tysEqB [u] [Inox.Lowered.kindTy L.srt (L.instTargs R) k]
  | _ => false

theorem dispTyB_spec {R : InputRead} {L : Link} {g : Id} {ks : List LK} {k : LK} (h : dispTyB R L g ks k = true) :
    ∃ ts, erase (L.dTy R g) = .FunctionType ts (Inox.Lowered.kindTy L.srt (L.instTargs R) k) ∧
      (L.deadDisp R g = false → ts = ks.map (L.argTy R)) := by
  unfold dispTyB at h
  split at h
  · next ts u he =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hu := tysEqB_eq h2
    simp only [List.cons.injEq, and_true] at hu
    refine ⟨ts, by rw [he, hu], fun hn => ?_⟩
    rcases h1 with h1 | h1
    · rw [hn] at h1; cases h1
    · exact tysEqB_eq h1
  · cases h

/-- The erased types of the function values of the dispatchers of the link. -/
abbrev Link.fnTys (R : InputRead) (L : Link) : Id → Ty := fun g => erase (L.dTy R g)

/-- The datatype has fields of function values, and the program doesn't compare it. -/
def Link.mixS (L : Link) (R : InputRead) (s : Id) : Bool :=
  !(L.dataKind R s || cmpT (Inox.Quotient.cmpSorts R.program) false (L.clsTyD R s))

/-- The kind is one of function values, of a datatype of `Link.mixS`, or of tuples that hold such values, which may
hold values of quotients too. -/
abbrev Link.mixD (L : Link) (R : InputRead) : LK → Bool := hardK (L.mixS R)

/-- The kind is one of the results of a dispatcher with function values in them: codes, or tuples and datatypes that hold
them. -/
def Link.codeRes (L : Link) (R : InputRead) (k : LK) : Bool := codeIn (L.clsSorts R) k || L.mixD R k

/-- The results of the kind hold function values, and values of other kinds than those of classes (`clsLK`). -/
def Link.mixRes (L : Link) (R : InputRead) (k : LK) : Bool := !clsLK (L.clsSorts R) k && L.mixD R k

/-- A dispatcher whose applications agree by the classes of their arguments and results: one that has
results with codes of function values in them, or arguments of tuples with codes in them, or of datatypes
with function values in them, where all arguments are of kinds of classes. The others
agree where their arguments are lowered alike, as these are of compared kinds or are codes. So do those of arguments of
datatypes and tuples that hold values of quotients too (`Link.holdSorts`). -/
def Link.clsDisp (R : InputRead) (L : Link) (g : Id) : Bool :=
  match (L.sig R).apps g with
  | some (ks, k) => L.codeRes R k || ks.any (fun i => match i with
    | .tuple is => codeIns (L.clsSorts R) is
    | .data s => L.clsSorts R s
    | _ => false) && ks.all (clsLK (L.clsSorts R))
  | none => false

/-- The instances of datatypes that the program doesn't compare, as ones with fields of function values, that the
dispatchers of no classes (`Link.clsDisp`) take arguments of, and that the others have results of (`Link.mixRes`), with
those of the fields of their values: their values may hold values of quotients next to function values (`HoldData`). -/
def Link.holdSortL (L : Link) (R : InputRead) : List Id :=
  L.heldIds R 100 (L.disps.flatMap fun g => match (L.sig R).apps g with
    | some (ks, k) => (if L.clsDisp R g then [k].filter (L.mixRes R) else ks).flatMap (hardDatas (L.mixS R))
    | none => []).eraseDups

/-- Membership in `Link.holdSortL`. -/
def Link.holdSorts (L : Link) (R : InputRead) (i : Id) : Bool := (L.holdSortL R).contains i

/-- The kinds over the instances `es` whose values the program compares, of one lowering where they are equal. -/
def holdBaseB (R : InputRead) (L : Link) (es : List Id) (i : LK) : Bool :=
  repKind (comparedSorts (typedInsts R L es).contains (L.sig R).clSorts) i &&
    setTags L.srt (L.instTargs R) i && keysIn (L.sig R).eqSorts i

/-- The kinds of the values that the program compares in the fields of the datatypes of `Link.holdSorts`, and in the
arguments and results of the dispatchers that hold function values next to them. -/
def Link.holdAll (L : Link) (R : InputRead) : List LK :=
  ((L.holdSortL R).flatMap fun i => (L.ctorFields R i).flatMap fun p => p.2.flatMap (holdBases (L.holdSorts R))) ++
  L.disps.flatMap fun g => match (L.sig R).apps g with
    | some (ks, k) => ((if L.clsDisp R g then [k] else ks).filter (hardK (L.holdSorts R))).flatMap (holdBases (L.holdSorts R))
    | none => []

/-- The kind is one of function values, of the datatypes of `Link.holdSorts`, or of tuples of these, with values that the
program compares next to them. -/
def holdKB (R : InputRead) (L : Link) (es : List Id) (k : LK) : Bool :=
  hardK (L.holdSorts R) k && holdFieldB R.program (L.fnTys R) (L.holdSorts R) (holdBaseB R L es) k

/-- The values of the erased type are those of type-checked closures, as Inox types them. -/
def resTyB (R : InputRead) (t : Ty) : Bool :=
  tysEqB [erase t] [t] && (!R.total && typedTy R.ctors R.sorts t || totalTy R.ctors R.sorts t)

/-- The values that the program compares in those of the kinds of `holdKB` are of types of `resTyB`. -/
def Link.holdTyped (L : Link) (R : InputRead) : Bool := (L.holdAll R).all fun k =>
  resTyB R (Inox.Lowered.kindTy L.srt (L.instTargs R) k)

/-- The instances of `Link.holdSorts` are those of datatypes that the program doesn't compare, without an
equality of their own, whose fields are of kinds of `holdFieldB`, of the types of these kinds, lowered to
constructions of datatypes of fields of types that the query compares. -/
def holdDataB (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : Bool :=
  (L.holdSortL R).all fun i =>
    !cmpT (Inox.Quotient.cmpSorts R.program) false (L.clsTyD R i) && !sortEq (pSs R.program) (L.srt i) &&
    R.ctors.all fun
      | .Constructor c s fs => s != L.srt i || (
          let ks := (L.instFields R i fs).map (L.fieldKind R i)
          ks.all (holdFieldB R.program (L.fnTys R) (L.holdSorts R) (holdBaseB R L es)) &&
          (sort_equality R.program c).isNone &&
          (match ctorTys (pCs R.program) (pSs R.program) (L.srt i) (L.instTargs R i) c with
           | some Fs => tysEqB (erase_all Fs) (ks.map (L.argTy R))
           | none => false) &&
          (match Inox.Quotient.fieldTys R.program c (L.instTargs R i) with
           | some ts => tysEqB ts (ks.map (L.argTy R))
           | none => false) &&
          (match L.ctorAt R c (L.instTargs R i) with
           | some c' => (match findCtor (dataOf r) c' with
              | some (_, _, fs') => (fs'.map Prod.snd).all (qArgF (dataOf r) (foDatas (dataOf r)))
              | none => true)
           | none => true))

/-- The values of the type `T` of elements of sets hold no function values, and the program compares them over the
instances `es`. -/
def setElOk (R : InputRead) (L : Link) (es : List Id) (T : Ty) : Bool :=
  R.clTy T && L.innerTy R T T && (L.fnK R T).any fun k =>
    repKind (comparedSorts es.contains (L.sig R).clSorts) k && staticK (L.dataKind R) k

/-- The elements of sets and the keys of maps in the values of the variables of types of `Link.heldMix` are scalars or
ones of `setElOk`. -/
def heldElsB (R : InputRead) (L : Link) (es : List Id) : Bool :=
  R.vars.all fun p => compsAll (fun
    | .ADTType s Us => !L.heldComp R (.ADTType s Us) || !L.heldMix R s Us ||
      (heldTyList R.ctors R.sorts 100 [.ADTType s Us]).all fun
        | .SetType T | .MapType T _ => plainElTy T || setElOk R L es T
        | _ => true
    | _ => true) p.2

/-- The kind `i` is one that a dispatcher may take arguments of: over the instances `es` that are compared,
or the function values of a dispatcher, or of datatypes and tuples that hold such values (`holdKB`). -/
def dispArgOk (R : InputRead) (L : Link) (es : List Id) (i : LK) : Bool :=
  holdBaseB R L es i ||
    match i with
    | .code g => !dataT (erase (L.dTy R g))
    | k => holdKB R L es k

/-- The dispatchers of the uninterpreted functions whose results have refinements that the lowering assumes
(`Link.ur`) are none of classes. -/
def urefsDispCheck (R : InputRead) (L : Link) : Bool :=
  L.ur.all fun (n, _) => L.υ.all fun (f, _) => L.fn f != L.fn n ||
    (L.ψ.lookup f).all fun g => !L.clsDisp R g && !L.deadDisp R g

theorem urefsDispCheck_spec {R : InputRead} {L : Link} (h : urefsDispCheck R L = true) {n : Id} {q : List Id × Id × Expr}
    (hm : (n, q) ∈ L.ur) {f c g : Id} (hf : (f, c) ∈ L.υ) (he : L.fn f = L.fn n) (hg : L.ψ.lookup f = some g) :
    L.clsDisp R g = false ∧ L.deadDisp R g = false := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h _ hm) _ hf
  simpa [he, hg] using this

/-- The dispatchers `g` of the arguments `ks` and the results `k` whose answers at the code of a function
value the semantics finds for any function value of the code: those that don't go by the classes of the
function values, or whose results or arguments are of the classes. -/
def Link.runsB (L : Link) (R : InputRead) (g : Id) (ks : List LK) (k : LK) : Bool :=
  !L.clsDisp R g || L.codeRes R k || ks.all (clsArgB (L.fnTys R) (L.clsSorts R))

/-- The type of the dispatcher `g` is that of the functions from the types of the kinds `ks` to the type of
`k`, for a dispatcher of classes (`clsLK`). -/
def clsTyB (R : InputRead) (L : Link) (g : Id) (ks : List LK) (k : LK) : Bool :=
  match erase (L.dTy R g) with
  | .FunctionType ts u => tysEqB (u :: ts) (clsTy (L.fnTys R) (L.clsTyD R) k :: clsTys (L.fnTys R) (L.clsTyD R) ks)
  | _ => false

theorem clsTyB_spec {R : InputRead} {L : Link} {g : Id} {ks : List LK} {k : LK} (h : clsTyB R L g ks k = true) :
    erase (L.dTy R g) = .FunctionType (clsTys (L.fnTys R) (L.clsTyD R) ks) (clsTy (L.fnTys R) (L.clsTyD R) k) := by
  unfold clsTyB at h
  split at h
  · next ts u he =>
    have e := tysEqB_eq h
    simp only [List.cons.injEq] at e
    rw [he, e.1, e.2]
  · cases h

/-- An argument of a dispatcher of classes whose results have codes in them: a scalar, or a code of
function values of a function type. Such arguments are related to themselves where the function values
are congruent. -/
def clsArgOk (R : InputRead) (L : Link) : LK → Bool
  | .int | .bool => true
  | .code g => !dataT (erase (L.dTy R g))
  | _ => false

theorem clsArgOk_spec {R : InputRead} {L : Link} {i : LK} (h : clsArgOk R L i = true) :
    i = .int ∨ i = .bool ∨ ∃ g ts u, i = .code g ∧ L.fnTys R g = .FunctionType ts u := by
  cases i <;> simp only [clsArgOk, Bool.false_eq_true] at h
  · exact .inl rfl
  · rename_i g
    refine .inr (.inr ⟨g, ?_⟩)
    cases he : erase (L.dTy R g) <;> rw [he] at h <;> simp [dataT] at h
    exact ⟨_, _, rfl, he⟩
  · exact .inr (.inl rfl)

/-- The instances of `Link.clsSorts` are those of datatypes that the program doesn't compare, without an
equality of their own, whose constructors the link matches, and whose fields are of kinds of `clsLK`, of
the types of these kinds, lowered to constructions of datatypes of the types of the kinds in the query. -/
def clsDataB (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.clsSortL R).all fun i =>
    !cmpT (Inox.Quotient.cmpSorts R.program) false (L.clsTyD R i) && L.nm (L.srt i) (L.instTargs R i) == i &&
    !sortEq (pSs R.program) (L.srt i) &&
    R.ctors.all fun
      | .Constructor c s fs => s != L.srt i || (
          let ks := (L.instFields R i fs).map (L.fieldKind R i)
          ks.all (clsFieldB R.program (L.fnTys R) (L.clsSorts R)) &&
          (L.κ.lookup (c, i)).isSome && (sort_equality R.program c).isNone && clsLKs (L.clsSorts R) ks &&
          (match ctorTys (pCs R.program) (pSs R.program) (L.srt i) (L.instTargs R i) c with
           | some Fs => tysEqB (erase_all Fs) (clsTys (L.fnTys R) (L.clsTyD R) ks)
           | none => false) &&
          (match Inox.Quotient.fieldTys R.program c (L.instTargs R i) with
           | some ts => tysEqB ts (clsTys (L.fnTys R) (L.clsTyD R) ks)
           | none => false) &&
          (match L.κ.lookup (c, i) with
           | some c' => (match findCtor (dataOf r) c' with
              | some (d, _, fs') => d.name == quotData (dataOf r) L i &&
                  tysEqB (fs'.map Prod.snd) (ks.map (kindLowTy (quotData (dataOf r) L)))
              | none => false) && ks.all (wrapsOkB (dataOf r) (quotData (dataOf r) L))
           | none => false))

mutual
theorem codesIn_split {dc : List Id} {g : Id} : ∀ {k : LK}, g ∈ codesIn dc k → g ∈ codesIn [] k ∨ g ∈ dc
  | .code _, h => .inl h
  | .data _, h => .inr h
  | .tuple ks, h => codesIns_split (ks := ks) h
  | .int, h | .bool, h | .prim, h | .any, h | .wrap _, h | .mset _ _, h | .mmap _ _ _ _, h | .bv _ _, h
  | .char, h | .real, h | .unit, h | .sbv _, h | .fn _ _, h | .fp _ _, h | .rm, h | .str, h
  | .tupd _ _, h | .truth, h => by simp [codesIn] at h
theorem codesIns_split {dc : List Id} {g : Id} : ∀ {ks : List LK}, g ∈ codesIns dc ks →
    g ∈ codesIns [] ks ∨ g ∈ dc
  | [], h => by simp [codesIns] at h
  | k :: ks, h => by
    simp only [codesIns, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (codesIn_split h).imp_left .inl
    · exact (codesIns_split h).imp_left .inr
end

theorem codesIns_mem {g : Id} {dc : List Id} : ∀ {ks : List LK}, LK.code g ∈ ks → g ∈ codesIns dc ks
  | _ :: _, h => by
    simp only [codesIns, List.mem_append]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact .inl (by simp [codesIn])
    · exact .inr (codesIns_mem h)

/-- What `clsDataB` says of a constructor of an instance of `Link.clsSorts`. -/
theorem clsDataB_ctor {R : InputRead} {r : TermSteps} {L : Link} (h : clsDataB R r L = true) {i c : Id}
    {fs : List Param} (hi : L.clsSorts R i = true)
    (hc : lookup_ctor R.ctors c = .Ok (.Constructor c (L.srt i) fs)) :
    let ks := (L.instFields R i fs).map (L.fieldKind R i)
    !cmpT (Inox.Quotient.cmpSorts R.program) false (L.clsTyD R i) = true ∧ L.nm (L.srt i) (L.instTargs R i) = i ∧
    sortEq (pSs R.program) (L.srt i) = false ∧
    (L.κ.lookup (c, i)).isSome = true ∧ sort_equality R.program c = none ∧ clsLKs (L.clsSorts R) ks = true ∧
    (∃ Fs, ctorTys (pCs R.program) (pSs R.program) (L.srt i) (L.instTargs R i) c = some Fs ∧
      erase_all Fs = clsTys (L.fnTys R) (L.clsTyD R) ks) ∧
    Inox.Quotient.fieldTys R.program c (L.instTargs R i) = some (clsTys (L.fnTys R) (L.clsTyD R) ks) ∧
    ∃ c', L.κ.lookup (c, i) = some c' ∧ (∃ d j fs', findCtor (dataOf r) c' = some (d, j, fs') ∧
      d.name = quotData (dataOf r) L i ∧ fs'.map Prod.snd = ks.map (kindLowTy (quotData (dataOf r) L))) ∧
      ∀ k ∈ ks, WrapsOk (dataOf r) (quotData (dataOf r) L) k := by
  intro ks
  have h0 := List.all_eq_true.mp h i (List.contains_iff_mem.mp hi)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h0
  obtain ⟨⟨⟨hn, hnm⟩, hse⟩, hcs⟩ := h0
  have hm := (Inox.Quotient.lookup_ctor_spec hc).1
  have h1 := List.all_eq_true.mp hcs _ hm
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
  obtain ⟨⟨⟨⟨⟨⟨-, hk⟩, hse'⟩, hcl⟩, hF⟩, hft⟩, hlow⟩ := h1
  refine ⟨by simp [hn], hnm, hse, hk, hse', hcl, ?_, ?_, ?_⟩
  · split at hF
    · next Fs hFs => exact ⟨Fs, hFs, tysEqB_eq hF⟩
    · cases hF
  · split at hft
    · next ts hts => rw [hts, tysEqB_eq hft]
    · cases hft
  · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hk
    rw [hc'] at hlow
    simp only [Bool.and_eq_true] at hlow
    refine ⟨c', hc', ?_, fun k hk => wrapsOk_of (List.all_eq_true.mp hlow.2 k hk)⟩
    have h2 := hlow.1
    split at h2
    · next d j fs' hf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨d, j, fs', hf, h2.1, tysEqB_eq h2.2⟩
    · cases h2

/-- The fields of the constructors of the instances of `Link.clsSorts` are of the kinds of `clsFieldB`. -/
theorem clsDataB_fields {R : InputRead} {r : TermSteps} {L : Link} (h : clsDataB R r L = true) {i c : Id}
    {fs : List Param} (hi : L.clsSorts R i = true)
    (hc : lookup_ctor R.ctors c = .Ok (.Constructor c (L.srt i) fs)) :
    ((L.instFields R i fs).map (L.fieldKind R i)).all (clsFieldB R.program (L.fnTys R) (L.clsSorts R)) = true := by
  have h0 := List.all_eq_true.mp h i (List.contains_iff_mem.mp hi)
  simp only [Bool.and_eq_true] at h0
  have h1 := List.all_eq_true.mp h0.2 _ (Inox.Quotient.lookup_ctor_spec hc).1
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h1
  exact h1.1.1.1.1.1.1

/-- The constructors of the kinds of the link are matched. -/
theorem link_ctor_of_kinds {R : InputRead} {L : Link} {c i : Id} {tps : List Ty} {ks : List LK}
    (h : (L.sig R).kinds c tps = some (i, ks)) : ∃ c', (L.sig R).ctors c tps = some c' := by
  simp only [Link.sig, Link.ctorKinds] at h
  split at h
  · next hc =>
    split at h
    · next hi =>
      simp only [Bool.and_eq_true] at hi
      obtain ⟨c', hk⟩ := Option.isSome_iff_exists.mp hi.1.1
      exact ⟨c', by simp only [Link.sig, Link.ctorAt, hc]; exact hk⟩
    · cases h
  · cases h

/-- The kinds of the link give the constructors of the input of the instances of `Link.clsSorts`. -/
theorem clsSorts_kinds {R : InputRead} {L : Link} {c i : Id} {tps : List Ty} {ks : List LK}
    (hk : (L.sig R).kinds c tps = some (i, ks)) : ∃ fs,
      lookup_ctor R.ctors c = .Ok (.Constructor c (L.srt i) fs) ∧ tps = L.instTargs R i ∧
      ks = (L.instFields R i fs).map (L.fieldKind R i) := by
  obtain ⟨fs, hc, -, ht, hks⟩ := link_kinds_inv hk
  exact ⟨fs, hc, ht, hks⟩

/-- **The instances of `Link.clsSorts` are datatypes of the types of the kinds of `clsLK`** (`ClsTys`), lowered
to datatypes of the types of the kinds in the query (`KindLow`), where `clsDataB` holds. -/
theorem clsTys_link {R : InputRead} {r : TermSteps} {L : Link} (h : clsDataB R r L = true) :
    ClsTys R.program (L.sig R).kinds (L.clsSorts R) (L.fnTys R) (L.clsTyD R) ∧
      KindLow (dataOf r) (L.sig R).cmap (L.clsSorts R) (quotData (dataOf r) L) := by
  refine ⟨⟨fun i hi => ⟨_, _, rfl, ?_⟩, fun c tps i ks hk hi => ?_, fun i s' tps c Fs hi hδ hF => ?_,
      fun c tps i ks hk hi => ?_, fun c tps i ks hk hi => ?_, fun c tps i ks hk hi => ?_⟩,
      fun c θ i ks c' hk hi hcK => ?_⟩
  · have h0 := List.all_eq_true.mp h i (List.contains_iff_mem.mp hi)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
    exact h0.1.1.1
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    have H := clsDataB_ctor h hi hc
    obtain ⟨Fs, hF, hFs⟩ := H.2.2.2.2.2.2.1
    exact ⟨_, Fs, rfl, hF, hFs, H.2.2.2.2.2.2.2.1, H.2.2.1⟩
  · simp only [Link.clsTyD, Ty.ADTType.injEq] at hδ
    obtain ⟨rfl, rfl⟩ := hδ
    unfold ctorTys at hF
    split at hF
    · next _ _ c0 s0 fs sn tparams _ _ hc hs =>
      split at hF
      · next he =>
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨hcs, hct⟩ := Inox.Quotient.lookup_ctor_spec hc
        simp only [Inox.Quotient.ctorId] at hct
        subst hct
        rw [he.1] at hc
        have hc' : lookup_ctor R.ctors c0 = .Ok (.Constructor c0 (L.srt i) fs) := hc
        have H := clsDataB_ctor h hi hc'
        refine ⟨(L.instFields R i fs).map (L.fieldKind R i), ?_⟩
        simp only [Link.sig, Link.ctorKinds, hc', H.2.1, H.2.2.2.1, beq_self_eq_true, Lowered.tysEqB_refl,
          Bool.and_self, ite_true]
      · cases hF
    · cases hF
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    exact (clsDataB_ctor h hi hc).2.2.2.2.2.1
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    refine ⟨_, _, rfl, ?_, (clsDataB_ctor h hi hc).2.2.2.2.1⟩
    simp only [InputRead.program, Inox.Quotient.ctorSort, hc]
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    exact clsDataB_fields h hi hc
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    obtain ⟨c'', hc'', hf, hw⟩ := (clsDataB_ctor h hi hc).2.2.2.2.2.2.2.2
    have : (L.sig R).ctors c (L.instTargs R i) = L.κ.lookup (c, i) := by
      simp only [Link.sig, Link.ctorAt, hc, (clsDataB_ctor h hi hc).2.1]
    have hcK' : (L.sig R).ctors c (L.instTargs R i) = some c' := hcK
    rw [this, hc''] at hcK'
    cases hcK'
    exact ⟨hf, hw⟩

/-- **The instances of `Link.clsSorts` are datatypes of the kinds of `clsLK`** (`ClsData`), where `clsDataB`
holds and the values of datatypes without an equality of their own are their own representatives. -/
theorem clsData_link {R : InputRead} {r : TermSteps} {L : Link} {C : Codes} (h : clsDataB R r L = true)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hI : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' → (L.sig R).ctors d tps' = some c' → c = d) :
    ClsData (L.sig R).cmap C (L.clsSorts R) (L.clsCodes R) := by
  refine ⟨fun c tps i ks hk hi => ?_, fun c tps i ks hk hi g hg => ?_, fun c tps i ks hk hi vs => ?_,
    fun c tps i ks hk _ => link_ctor_of_kinds hk, fun c tps tps' i ks ks' h1 h2 _ => ?_, hI⟩
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    exact (clsDataB_ctor h hi hc).2.2.2.2.2.1
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    rcases codesIns_split hg with hg | hg
    · simp only [Link.clsCodes, List.mem_flatMap]
      refine ⟨i, List.contains_iff_mem.mp hi, (c, _), ?_, hg⟩
      simp only [Link.ctorFields, List.mem_filterMap]
      exact ⟨_, (Inox.Quotient.lookup_ctor_spec hc).1, by simp⟩
    · exact hg
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    exact hrep _ _ _ (clsDataB_ctor h hi hc).2.2.2.2.1
  · obtain ⟨_, -, -, e1, -⟩ := link_kinds_inv h1
    obtain ⟨_, -, -, e2, -⟩ := link_kinds_inv h2
    rw [e1, e2]

theorem holdAll_field {R : InputRead} {L : Link} {c i : Id} {tps : List Ty} {ks : List LK}
    (hk : (L.sig R).kinds c tps = some (i, ks)) (hi : L.holdSorts R i = true) {k b : LK} (hkm : k ∈ ks)
    (hb : b ∈ holdBases (L.holdSorts R) k) : b ∈ L.holdAll R := by
  obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.contains_iff_mem.mp hi, List.mem_flatMap.mpr
    ⟨(c, _), ?_, List.mem_flatMap.mpr ⟨k, hkm, hb⟩⟩⟩)
  simp only [Link.ctorFields, List.mem_filterMap]
  exact ⟨_, (Inox.Quotient.lookup_ctor_spec hc).1, by simp⟩

theorem holdAll_arg {R : InputRead} {L : Link} {g : Id} {ks : List LK} {k : LK} (hd : g ∈ L.disps)
    (hg : (L.sig R).apps g = some (ks, k)) (hc : L.clsDisp R g = false) {i b : LK} (hi : i ∈ ks)
    (hh : hardK (L.holdSorts R) i = true) (hb : b ∈ holdBases (L.holdSorts R) i) : b ∈ L.holdAll R := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hd, ?_⟩)
  simp only [hg, hc, Bool.false_eq_true, ite_false]
  exact List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨hi, hh⟩, hb⟩

theorem holdAll_res {R : InputRead} {L : Link} {g : Id} {ks : List LK} {k : LK} (hd : g ∈ L.disps)
    (hg : (L.sig R).apps g = some (ks, k)) (hc : L.clsDisp R g = true)
    (hh : hardK (L.holdSorts R) k = true) {b : LK} (hb : b ∈ holdBases (L.holdSorts R) k) : b ∈ L.holdAll R := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hd, ?_⟩)
  simp only [hg, hc, ite_true]
  exact List.mem_flatMap.mpr ⟨k, List.mem_filter.mpr ⟨.head _, hh⟩, hb⟩

/-- **The instances of `Link.holdSorts` are datatypes of `HoldData`**, where `holdDataB` holds and the values of datatypes
without an equality of their own are their own representatives. The fields of compared kinds are of types of `N`. -/
theorem holdData_link {R : InputRead} {r : TermSteps} {L : Link} {C : Codes} {es : List Id} (h : holdDataB R r L es = true)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hI : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' → (L.sig R).ctors d tps' = some c' → c = d)
    {B : LK → Bool} (hB : ∀ k ∈ L.holdAll R, holdBaseB R L es k = true → B k = true) :
    HoldData R.program (L.sig R).cmap C (dataOf r) (foDatas (dataOf r)) (L.fnTys R) (L.argTy R) B (L.holdSorts R) := by
  have key : ∀ {c i : Id} {fs : List Param}, L.holdSorts R i = true →
      lookup_ctor R.ctors c = .Ok (.Constructor c (L.srt i) fs) →
      cmpT (Inox.Quotient.cmpSorts R.program) false (L.clsTyD R i) = false ∧ sortEq (pSs R.program) (L.srt i) = false ∧
      ((L.instFields R i fs).map (L.fieldKind R i)).all
        (holdFieldB R.program (L.fnTys R) (L.holdSorts R) (holdBaseB R L es)) = true ∧
      sort_equality R.program c = none ∧
      (∃ Fs, ctorTys (pCs R.program) (pSs R.program) (L.srt i) (L.instTargs R i) c = some Fs ∧
        erase_all Fs = ((L.instFields R i fs).map (L.fieldKind R i)).map (L.argTy R)) ∧
      Inox.Quotient.fieldTys R.program c (L.instTargs R i) =
        some (((L.instFields R i fs).map (L.fieldKind R i)).map (L.argTy R)) ∧
      ∀ c', L.ctorAt R c (L.instTargs R i) = some c' → ∀ d j fs', findCtor (dataOf r) c' = some (d, j, fs') →
        ∀ T ∈ fs'.map Prod.snd, qArgF (dataOf r) (foDatas (dataOf r)) T = true := by
    intro c i fs hi hc
    have h0 := List.all_eq_true.mp h i (List.contains_iff_mem.mp hi)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
    obtain ⟨⟨hn, hse⟩, hcs⟩ := h0
    have h1 := List.all_eq_true.mp hcs _ (Inox.Quotient.lookup_ctor_spec hc).1
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
    obtain ⟨⟨⟨⟨hk, hse'⟩, hF⟩, hft⟩, hlow⟩ := h1
    refine ⟨hn, hse, hk, hse', ?_, ?_, fun c' hc' d j fs' hf T hT => ?_⟩
    · split at hF
      · next Fs hFs => exact ⟨Fs, hFs, tysEqB_eq hF⟩
      · cases hF
    · split at hft
      · next ts hts => rw [hts, tysEqB_eq hft]
      · cases hft
    · simp only [hc', hf] at hlow
      exact List.all_eq_true.mp hlow T hT
  refine ⟨fun c tps i ks hk hi => ?_, fun i hi => ⟨_, _, rfl, ?_⟩, fun c tps i ks hk hi => ?_, fun c tps i ks hk hi vs => ?_,
    fun c tps tps' i ks ks' h1 h2 _ => ?_, hI, fun c tps i ks c' hk hi hcK d j fs' hf T hT => ?_, fun _ => rfl,
    fun ks _ => by simp only [Link.argTy, dispArgTy, dispArgTys_map]⟩
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    obtain ⟨-, hse, -, hse', ⟨Fs, hF, hFs⟩, hft, -⟩ := key hi hc
    refine ⟨_, Fs, rfl, hF, hFs, hft, hse, ?_, hse'⟩
    simp only [InputRead.program, Inox.Quotient.ctorSort, hc]
  · have h0 := List.all_eq_true.mp h i (List.contains_iff_mem.mp hi)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
    exact h0.1.1
  · obtain ⟨fs, hc, e1, e2⟩ := clsSorts_kinds hk
    have h1 := (key hi hc).2.2.1
    rw [← e2] at h1
    refine List.all_eq_true.mpr fun k hkm => ?_
    have h2 := List.all_eq_true.mp h1 k hkm
    exact holdFieldB_bases h2 fun b hb => hB b (holdAll_field hk hi hkm hb)
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    exact hrep _ _ _ (key hi hc).2.2.2.1
  · obtain ⟨_, -, -, e1, -⟩ := link_kinds_inv h1
    obtain ⟨_, -, -, e2, -⟩ := link_kinds_inv h2
    rw [e1, e2]
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    exact (key hi hc).2.2.2.2.2.2 c' hcK d j fs' hf T hT

/-- Inox types the arguments of the kinds: scalars, and function values that the link reads as typed (`Link.clTyped`) or
that are of a type of `typedPart` where functions are partial. -/
def Link.typedArgs (L : Link) (R : InputRead) (ks : List LK) : Bool := ks.all fun
  | .int | .bool => true
  | .code g => L.clTyped R g || !R.total && typedPart R.ctors R.sorts (erase (L.dTy R g))
  | _ => false

/-- The instances of `Link.holdSorts` are the ones of their types, and their constructors are matched, and lowered to
constructions of datatypes of the types of the kinds of their fields in the query. -/
def holdLowB (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.holdSortL R).all fun i => L.nm (L.srt i) (L.instTargs R i) == i && R.ctors.all fun
    | .Constructor c s fs => s != L.srt i || match L.κ.lookup (c, i) with
      | some c' => (match findCtor (dataOf r) c' with
        | some (d, _, fs') => d.name == quotData (dataOf r) L i && tysEqB (fs'.map Prod.snd)
            (((L.instFields R i fs).map (L.fieldKind R i)).map (kindLowTy (quotData (dataOf r) L)))
        | none => false) &&
          ((L.instFields R i fs).map (L.fieldKind R i)).all (wrapsOkB (dataOf r) (quotData (dataOf r) L))
      | none => false

/-- The arguments of `Link.typedArgs` are of the types of their kinds, where the function values of their dispatchers are. -/
theorem clsArgs_typed {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P) {τc δ : Id → Ty}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {C : Id → Prop}
    (hc : ∀ g, C g → ∀ v, Cd.code g v → O.has_type P (.Env [] []) v (τc g) = true) :
    ∀ {ks : List LK} {vs : List Value}, (∀ k ∈ ks, k = .int ∨ k = .bool ∨ ∃ g, k = .code g ∧ C g) →
      Has T Cd (.tuple ks) (.TupleV vs) → vs.length = (clsTys τc δ ks).length ∧
        ∀ p ∈ vs.zip (clsTys τc δ ks), O.has_type P (.Env [] []) p.1 p.2 = true
  | [], _, _, h => by cases h; exact ⟨rfl, fun _ h => by cases h⟩
  | k :: ks, _, hk, h => by
    have hA := hTW.toAnswered
    cases h with
    | tupleCons h hr =>
    obtain ⟨h1, h2⟩ := clsArgs_typed hO hTW (δ := δ) hc (fun k hm => hk k (.tail _ hm)) hr
    refine ⟨by simpa [clsTys] using h1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases hk k (.head _) with rfl | rfl | ⟨g, rfl, hg⟩
      · cases h; rw [(hTW.so hO).has_type _ _ _ _ (by twf)]; simp [clsTy]
      · cases h; rw [(hTW.so hO).has_type _ _ _ _ (by twf)]; simp [clsTy]
      · cases h with | code h => exact hc g hg _ h
    · exact h2 p hp

/-- Inox types values of the kinds of `Link.typedArgs`, at the types of the kinds. -/
theorem typedArgs_typed [ByResults] {O : Oracle} {R : InputRead} {L : Link} [KeepsAdmitted O R.program] (hO : O.Sound)
    (hTW : O.TypingWF R.program) {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hc : ∀ g v, Cd.code g v → CodeTy O R L g v) {ks : List LK} {vs : List Value} (hk : L.typedArgs R ks = true)
    (hvs : Has T Cd (.tuple ks) (.TupleV vs)) : vs.length = (clsTys (L.fnTys R) (L.clsTyD R) ks).length ∧
      ∀ p ∈ vs.zip (clsTys (L.fnTys R) (L.clsTyD R) ks), O.has_type R.program (.Env [] []) p.1 p.2 = true := by
  refine clsArgs_typed hO hTW
    (C := fun g => L.clTyped R g = true ∨ R.total = false ∧ typedPart R.ctors R.sorts (erase (L.dTy R g)) = true)
    (fun g h1 v hv => ?_) (fun i hi => ?_) hvs
  · obtain ⟨T1, hT1, hv1, hv2, -⟩ := hc g v hv
    have e1 : L.dTy R g = T1 := by simp only [Link.dTy, hT1, Option.getD_some]
    rw [show L.fnTys R g = erase T1 from congrArg erase e1]
    rcases h1 with h1 | ⟨hPt, h1⟩
    · exact hv2 h1 []
    · exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hPt]) (e1 ▸ h1)
        (erase_erase _) [] hv1.2
  · have h := List.all_eq_true.mp hk i hi
    split at h
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact .inr (.inr ⟨_, rfl, h⟩)
    · cases h

theorem heldIds_sub {L : Link} {R : InputRead} : ∀ {n : Nat} {Is : List Id} {i : Id}, i ∈ Is → i ∈ L.heldIds R n Is
  | 0, _, _, h => h
  | n + 1, Is, i, h => by
    simp only [Link.heldIds]
    split
    · exact h
    · exact heldIds_sub (List.mem_eraseDups.mpr (List.mem_append_left _ h))

/-- The results of `Link.mixRes` of a dispatcher of classes are of a datatype of `Link.holdSorts`, or hold such values or
function values. -/
theorem mixRes_holds {R : InputRead} {L : Link} {g : Id} {ks : List LK} {k : LK} (hd : g ∈ L.disps)
    (hg : (L.sig R).apps g = some (ks, k)) (hc : L.clsDisp R g = true) (h : L.mixRes R k = true) :
    hardK (L.holdSorts R) k = true := by
  have hm := h
  simp only [Link.mixRes, Bool.and_eq_true] at hm
  refine hardK_of_datas hm.2 fun s hs =>
    List.contains_iff_mem.mpr (heldIds_sub (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨g, hd, ?_⟩)))
  simpa [hg, hc, h] using hs

/-- The dispatchers of the codes in the fields of the values of the instances of `Link.holdSorts`. -/
def Link.holdCodes (L : Link) (R : InputRead) : List Id :=
  (L.holdSortL R).flatMap fun i => (L.ctorFields R i).flatMap fun p => codesIns [] p.2

/-- The dispatchers of the codes in the results of the kind of a dispatcher of classes. -/
def Link.resCodes (L : Link) (R : InputRead) (k : LK) : List Id :=
  if L.mixRes R k then codesIn [] k ++ L.holdCodes R else codesIn (L.clsCodes R) k

theorem holdCodes_mem {R : InputRead} {L : Link} {c i g : Id} {tps : List Ty} {ks : List LK}
    (hk : (L.sig R).kinds c tps = some (i, ks)) (hi : L.holdSorts R i = true) (hg : g ∈ codesIns [] ks) : g ∈ L.holdCodes R := by
  obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
  simp only [Link.holdCodes, List.mem_flatMap]
  refine ⟨i, List.contains_iff_mem.mp hi, (c, _), ?_, hg⟩
  simp only [Link.ctorFields, List.mem_filterMap]
  exact ⟨_, (Inox.Quotient.lookup_ctor_spec hc).1, by simp⟩

/-- **The instances of `Link.holdSorts` have a kind for each constructor and are lowered to datatypes of the types of the
kinds in the query** (`KindLow`), where `holdLowB` holds. -/
theorem holdLow_link {R : InputRead} {r : TermSteps} {L : Link} (h : holdLowB R r L = true) :
    (∀ s s' tps c, L.holdSorts R s = true → L.argTy R (.data s) = .ADTType s' tps →
      Inox.Quotient.ctorSort R.program c = some s' → ∃ ks, (L.sig R).kinds c tps = some (s, ks)) ∧
      KindLow (dataOf r) (L.sig R).cmap (L.holdSorts R) (quotData (dataOf r) L) := by
  have key : ∀ {c i : Id} {fs : List Param}, L.holdSorts R i = true →
      lookup_ctor R.ctors c = .Ok (.Constructor c (L.srt i) fs) → L.nm (L.srt i) (L.instTargs R i) = i ∧
      ∃ c', L.κ.lookup (c, i) = some c' ∧ (∃ d j fs', findCtor (dataOf r) c' = some (d, j, fs') ∧
        d.name = quotData (dataOf r) L i ∧ fs'.map Prod.snd =
          ((L.instFields R i fs).map (L.fieldKind R i)).map (kindLowTy (quotData (dataOf r) L))) ∧
        ∀ k ∈ (L.instFields R i fs).map (L.fieldKind R i), WrapsOk (dataOf r) (quotData (dataOf r) L) k := by
    intro c i fs hi hc
    have h0 := List.all_eq_true.mp h i (List.contains_iff_mem.mp hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    have h1 := List.all_eq_true.mp h0.2 _ (Inox.Quotient.lookup_ctor_spec hc).1
    simp only [bne_self_eq_false, Bool.false_or] at h1
    refine ⟨h0.1, ?_⟩
    split at h1
    · next c' hc' =>
      simp only [Bool.and_eq_true] at h1
      refine ⟨c', hc', ?_, fun k hk => wrapsOk_of (List.all_eq_true.mp h1.2 k hk)⟩
      have h2 := h1.1
      split at h2
      · next d j fs' hf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        exact ⟨d, j, fs', hf, h2.1, tysEqB_eq h2.2⟩
      · cases h2
    · cases h1
  refine ⟨fun i s' tps c hi hδ hcs => ?_, fun c θ i ks c' hk hi hcK => ?_⟩
  · cases hδ
    simp only [InputRead.program, Inox.Quotient.ctorSort] at hcs
    split at hcs
    swap
    · cases hcs
    next c0 s0 fs hc =>
    cases hcs
    have hct := (Inox.Quotient.lookup_ctor_spec hc).2
    simp only [Inox.Quotient.ctorId] at hct
    subst hct
    obtain ⟨hnm, c', hc', -⟩ := key hi hc
    refine ⟨(L.instFields R i fs).map (L.fieldKind R i), ?_⟩
    simp only [Link.sig, Link.ctorKinds, hc, hnm, hc', Option.isSome_some, beq_self_eq_true, Lowered.tysEqB_refl,
      Bool.and_self, ite_true]
  · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
    obtain ⟨hnm, c'', hc'', hf, hw⟩ := key hi hc
    have : (L.sig R).ctors c (L.instTargs R i) = L.κ.lookup (c, i) := by
      simp only [Link.sig, Link.ctorAt, hc, hnm]
    have hcK' : (L.sig R).ctors c (L.instTargs R i) = some c' := hcK
    rw [this, hc''] at hcK'
    cases hcK'
    exact ⟨hf, hw⟩

/-- What `dispatchOk` checks of a dispatcher of the link of the arguments `ks` and the result `k`: a
dispatcher of classes (`Link.clsDisp`) takes and gives values of kinds of `clsLK`, of its type, or gives values of a
datatype or a tuple type that holds values of quotients too (`Link.mixRes`), which Inox types, or whose compared parts are
of types that it types (`Link.holdTyped`). The others
take arguments of the kinds of `typedInsts` and of scalars, of the types of their function values, and of
types without function values in the query, and have results of such kinds. They may take function values
of dispatchers. The arguments of a dispatcher whose graph answers nothing (`Link.deadDisp`) may be of any
kinds. The query has the types of the results of all. -/
def dispAt (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (g : Id) (ks : List LK) (k : LK) : Bool :=
  (if L.clsDisp R g then clsLKs (L.clsSorts R) ks &&
      (clsLK (L.clsSorts R) k || L.mixRes R k && ((L.clTyped R g && L.typedArgs R ks || L.holdTyped R) && holdLowB R r L && holdKB R L es k)) &&
      clsTyB R L g ks k && (!L.codeRes R k || ks.all (clsArgOk R L)) else
    (L.deadDisp R g || ks.all (dispArgOk R L es)) &&
      repKind (comparedSorts (typedInsts R L es).contains (L.sig R).clSorts) k &&
      setTags L.srt (L.instTargs R) k && dispTyB R L g ks k && keysIn (L.sig R).eqSorts k) &&
  ((kind (dataOf r) (kindLowTy (quotData (dataOf r) L) k)).isSome &&
    wrapsOkB (dataOf r) (quotData (dataOf r) L) k && (wrapsIn k).all (tauWrap L))

/-- The dispatchers of the link are none of the class functions of `Q`, and are as `dispAt` says. The free
functions of the query that are dispatchers have results of the types of the kinds of their results, and
parameters of types of `qArg`. -/
def dispatchOk (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : Bool :=
  L.disps.all (fun g => !Q.abs.any (·.2.2 == g) && match (L.sig R).apps g with
    | some (ks, k) => dispAt R r L es g ks k
    | none => true) &&
  (freeSigs r).all fun s => match (L.sig R).apps s.name with
    | some (_, k) => tysEqB [s.ret] [kindLowTy (quotData (dataOf r) L) k] &&
        s.params.all fun p => qArgF (dataOf r) (foDatas (dataOf r)) p.2
    | none => true

/-- The keys of the maps in the representations of the quotients `es` are of kinds of elements. -/
def quotKeysB (R : InputRead) (L : Link) (es : List Id) : Bool :=
  (quotTab R L).all fun (_, _, s, ks) => !es.contains s || keysIns (L.sig R).eqSorts ks

/-- The constants of the lambdas that the link names by codes, and the functions that it lifts them to,
are neither class functions of `Q` nor functions whose calls the graph answers by those of the input. -/
def lamsApart (L : Link) (Q : Quots) : Bool :=
  (L.lc ++ L.lf).all fun p => !Q.abs.any (·.2.2 == p.1) && !Q.ans.contains p.1

/-- The constants of the uninterpreted functions of the link are neither class functions of `Q`, functions
whose calls the graph answers by those of the input nor typing symbols. -/
def unintsApart (r : TermSteps) (L : Link) (Q : Quots) : Bool :=
  L.υ.all fun p => !Q.abs.any (·.2.2 == p.2) && !Q.ans.contains p.2 && !(typingSyms r L).contains p.2

/-- The functions that constant maps are lowered to are neither class functions of `Q`, functions whose
calls the graph answers by those of the input, dispatchers, constants of lambdas, typing symbols,
functions of the input nor functions of equations. -/
def constsApart (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) : Bool :=
  L.cs.all fun c => !Q.abs.any (·.2.2 == c.1) && !Q.ans.contains c.1 && ((L.sig R).apps c.1).isNone &&
    !L.lc.any (·.1 == c.1) && !(typingSyms r L).contains c.1 && L.φ.all (·.2 != c.1) &&
    r.equations.all (fun e => (sigOf e).name != c.1)

/-- The free function `g` that a function that merges maps calls is neither a class function of `Q`, a
function whose calls the graph answers by those of the input, a dispatcher, a constant of a lambda nor a
typing symbol. -/
def mergeFree (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (g : Id) : Bool :=
  !Q.abs.any (·.2.2 == g) && !Q.ans.contains g && ((L.sig R).apps g).isNone && !L.lc.any (·.1 == g) &&
    !(typingSyms r L).contains g

/-- The free functions that the functions that merge maps call are apart (`mergeFree`), and the graph
answers the functions that merge by none of the input. -/
def mergesApart (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) : Bool :=
  L.mg.all fun m => mergeFree R r L Q m.h && mergeFree R r L Q m.c && !Q.ans.contains m.g

/-- The results of the kind `k` of a function have one SMT value each: scalars, values of a kind whose equality is
kept, and function values that have one code (`Link.oneAt`). -/
def oneVal (R : InputRead) (L : Link) (es : List Id) (k : LK) : Bool :=
  repKind (comparedSorts es.contains (L.sig R).clSorts) k && keysIn (L.sig R).eqSorts k || k.eqB .prim ||
    match k with
    | .code g => L.oneAt R g
    | _ => false

/-- The graph may answer the calls of the function of the equation `e`: it is marked so, its results are of a
kind of `oneVal`, in a type that SMT compares, and it is no predicate and checks no refinements of its results. -/
def ansEqOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (e : Equation) : Bool :=
  e.answered && !(sigOf e).prop && e.refs.isEmpty &&
  eqTyCheck (dataOf r) (sigOf e).ret &&
  L.φ.all fun (h, g) => g != (sigOf e).name || match (L.sig R).funs (L.fn h) (L.θs.lookup h) with
    | some (_, _, k) => oneVal R L es k
    | none => true

/-- The functions of `Q.ans` are neither class functions, dispatchers nor typing symbols, and their
equations, if they have some, are of `ansEqOk`. -/
def ansOk (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : Bool :=
  Q.ans.all fun g => !Q.abs.any (·.2.2 == g) && ((L.sig R).apps g).isNone &&
    (r.equations.all fun e => (sigOf e).name != g || ansEqOk R r L es e) && !(typingSyms r L).contains g

/-- No table of the link names the typing symbol `g` of `Link.typSyms`, and neither the input nor an equation has a
function for it. -/
def symFree (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (g : Id) : Bool :=
  !Q.abs.any (·.2.2 == g) && !Q.ans.contains g && ((L.sig R).apps g).isNone && (L.lc ++ L.lf).all (·.1 != g) &&
    L.cs.all (·.1 != g) && L.mg.all (fun m => m.h != g && m.c != g) && L.υ.all (·.2 != g) &&
    L.φ.all (·.2 != g) && r.equations.all fun e => (sigOf e).name != g

/-- The typing symbols of the link (`Link.typSyms`) are apart from its other functions (`symFree`), each of its own
sort, which is made of datatypes whose typing is well-founded and has no maps, and is of their one parameter. -/
def symsCheck (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) : Bool :=
  let ns := mapFreeNames (dataOf r)
  L.typSyms.isEmpty || mapFreeD (dataOf r) ns && decide (L.typSyms.map (·.2.2.1)).Nodup &&
    distinctTys (L.typSyms.map (·.2.2.2)) && L.typSyms.all fun (_, _, g, A) =>
      symFree R r L Q g && symArgTy (qdOf R r L) 100 A && mapFreeIn ns A && (freeSigs r).all fun s => s.name != g ||
        tysEqB (s.params.map Prod.snd) [A] && tysEqB [s.ret] [.BooleanType]

/-- The functions that say where the applications of the link's dispatchers fail (`Link.nf`) are apart from its other
functions (`symFree`), each with a dispatcher, and the query's ones have parameters of types without maps, made of
datatypes that have none. -/
def failsCheck (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) : Bool :=
  let ns := mapFreeNames (dataOf r)
  L.nf.isEmpty || mapFreeD (dataOf r) ns && L.nf.all fun (f, g) =>
    symFree R r L Q f && ((L.sig R).apps g).isSome && L.typSyms.all (·.2.2.1 != f) && !(typingSyms r L).contains f &&
      (freeSigs r).all fun s => s.name != f || s.params.all fun p => mapFreeIn ns p.2

/-- The steps with the equations of the functions `ans` marked `answered`. -/
def _root_.Inox.TermSteps.answering (r : TermSteps) (ans : List Id) : TermSteps :=
  { r with equations := r.equations.map fun e =>
      if ans.contains (sigOf e).name then { e with answered := true } else e }

/-- The quotients of `es` that the lowered program compares (`clSorts`) have equivalences that the
reader doesn't read as predicates, and the representations of the quotients and the fields of the
other compared datatypes of `es` are of kinds over the compared datatypes of `es` (`comparedSorts`). -/
def boolRepsB (R : InputRead) (L : Link) (es : List Id) : Bool :=
  (quotTab R L).all fun (c, _, s, ks) => !es.contains s || match sort_equality R.program c with
    | some f => ks.all (repKind (comparedSorts es.contains (L.sig R).clSorts)) &&
        (!(L.sig R).clSorts s || !R.props.contains f)
    | none => !(L.sig R).clSorts s || ks.all (repKind (comparedSorts es.contains (L.sig R).clSorts))

/-- The wrappers in the kinds of the fields of the instances of `es` are those of the type parameters
of the link, whose constructors are lowered as `WrapD` says and are none that the constructors of
these instances are lowered to. -/
def wrapsLinkB (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : Bool :=
  (quotTab R L).all (fun (c, θ, s, ks) => !es.contains s ||
    ks.all (fun k => (wrapsIn k).all (tauWrap L)) && (L.ctorAt R c θ).all (fun c' => !tauWrap L c')) &&
  L.τ.all fun (_, c) => wrapDB (dataOf r) (quotData (dataOf r) L) c

/-- What `wrapsLinkB` says. -/
structure WrapsLink (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : Prop where
  tab : ∀ c θ s ks, (L.sig R).cmap.kinds c θ = some (s, ks) → es.contains s = true →
    ∀ k ∈ ks, (wrapsIn k).all (tauWrap L) = true
  apart : ∀ c θ s ks c', (L.sig R).cmap.kinds c θ = some (s, ks) → es.contains s = true →
    (L.sig R).cmap c θ = some c' → tauWrap L c' = false
  data : ∀ c, tauWrap L c = true → WrapD (dataOf r) (quotData (dataOf r) L) c

theorem wrapsLink_of {R : InputRead} {r : TermSteps} {L : Link} {es : List Id}
    (h : wrapsLinkB R r L es = true) : WrapsLink R r L es := by
  simp only [wrapsLinkB, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have ht : ∀ c θ s ks, (L.sig R).cmap.kinds c θ = some (s, ks) → es.contains s = true →
      ks.all (fun k => (wrapsIn k).all (tauWrap L)) = true ∧
        (L.ctorAt R c θ).all (fun c' => !tauWrap L c') = true := by
    intro c θ s ks hk hs
    have := List.all_eq_true.mp h1 _ (quotTab_in R L _ _ _ _ hk)
    simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    exact this
  refine ⟨fun c θ s ks hk hs k hk' => List.all_eq_true.mp (ht c θ s ks hk hs).1 k hk',
    fun c θ s ks c' hk hs hc => ?_, fun c hc => ?_⟩
  · have := (ht c θ s ks hk hs).2
    have hc' : L.ctorAt R c θ = some c' := hc
    simpa [hc'] using this
  · obtain ⟨⟨a, c0⟩, hm, e⟩ := List.any_eq_true.mp hc
    simp only [beq_iff_eq] at e
    subst e
    exact wrapD_of (List.all_eq_true.mp h2 _ hm)

theorem WrapsLink.ok {R : InputRead} {r : TermSteps} {L : Link} {es : List Id} (hw : WrapsLink R r L es)
    {k : LK} (h : (wrapsIn k).all (tauWrap L) = true) : WrapsOk (dataOf r) (quotData (dataOf r) L) k :=
  fun c hc => hw.data c (List.all_eq_true.mp h c hc)

/-- The check of a link with the functions `Q` of the quotients of its input, where the equality of
the instances `es` is kept, which are those with quotients in their values and others whose values
have none that the lowering tells apart. The quotients are among those whose constructions are typed
(`typedInsts`). -/
def quotLinkCheck (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : Bool :=
  ansOk R r L Q es && quotsCheck R.program (linkProgram R r L) (L.ctorAt R) Q (quotTab R L) &&
  quotFieldB Q R.program &&
  (quotKindsB R.program (L.ctorKinds R) es.contains (L.instTargs R) L.srt (quotTab R L) es &&
    quotKindsB R.program (L.ctorKinds R) (typedInsts R L es).contains (L.instTargs R) L.srt (quotTab R L)
      (typedInsts R L es)) &&
  boolRepsB R L es &&
  (heldSet R.funs R.ctors R.sorts).all (fun f => (readB R.program f).isNone) &&
  R.funs.all (fun | .FunDef f _ _ _ _ _ => (readB R.program f).isNone || Q.readFns.contains f) &&
  R.sorts.all (fun | .Sort _ _ i _ => i.all fun f => (readB R.program f).isNone) &&
  L.φ.all (fun (h, g) => (readB R.program (L.fn h)).isNone && !Q.abs.any (·.2.2 == g)) &&
  r.equations.all (fun e => !Q.abs.any (·.2.2 == (sigOf e).name)) &&
  (freeSigs r).all (absSigOk R r L Q es) &&
  (kindDataB (dataOf r) (L.ctorAt R) es.contains (quotData (dataOf r) L) (quotTab R L) &&
    wrapsLinkB R r L es) &&
  ((foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) &&
    (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) &&
    dataFinFree (dataOf r)) &&
  (dispatchOk R r L Q es && ((lamsApart L Q && (unintsApart r L Q && (symsCheck R r L Q && failsCheck R r L Q))) && (constsApart R r L Q && (mergesApart R r L Q &&
    (quotKeysB R L es && (invFunsCheck R r L && (clsDataB R r L && (L.lem.isEmpty && (stuckPartCheck R L es Q.part && (holdDataB R r L es && heldElsB R L es))))))))))

theorem clsDataB_of_check {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
    (h : quotLinkCheck R r L Q es = true) : clsDataB R r L = true := by
  simp only [quotLinkCheck, Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.1

mutual
/-- The kinds over the datatypes of two sets are over those of both. -/
theorem repKind_and {E1 E2 : Id → Bool} : ∀ {k : LK}, repKind E1 k = true → repKind E2 k = true →
    repKind (comparedSorts E1 E2) k = true
  | .data s, h1, h2 => by simp [repKind, comparedSorts] at h1 h2 ⊢; exact ⟨h1, h2⟩
  | .tuple ks, h1, h2 => repKinds_and (ks := ks) h1 h2
  | .mset _ e, h1, h2 => repKind_and (k := e) h1 h2
  | .mmap _ _ k w, h1, h2 => by
    simp only [repKind, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨repKind_and h1.1.1 h2.1.1, repKind_and h1.1.2 h2.1.2⟩, h1.2⟩
  | .int, _, _ | .bool, _, _ | .real, _, _ | .str, _, _ | .char, _, _ | .wrap _, _, _ => rfl
  | .bv _ _, h, _ | .sbv _, h, _ => h
  | .any, h, _ | .prim, h, _ | .code _, h, _ | .unit, h, _
  | .fn _ _, h, _ | .fp _ _, h, _ | .rm, h, _ | .tupd _ _, h, _ | .truth, h, _ => by simp [repKind] at h
theorem repKinds_and {E1 E2 : Id → Bool} : ∀ {ks : List LK}, repKinds E1 ks = true →
    repKinds E2 ks = true → repKinds (comparedSorts E1 E2) ks = true
  | [], _, _ => rfl
  | k :: ks, h1, h2 => by
    simp only [repKinds, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨repKind_and h1.1 h2.1, repKinds_and h1.2 h2.2⟩
end

/-- The functions that the checks of the calls of the invariants lower are functions of the link. -/
theorem invFuns_funs {L : Link} {R : InputRead} {f : Id} {o : Option (List Ty)}
    {x : Id × List LK × LK} (h : (L.sig R).invFuns f o = some x) : (L.sig R).funs f o = some x := by
  simp only [Link.sig] at h ⊢
  split at h
  · next n hn =>
    split at h
    · next g ks k _ h1 h2 => simp only [h1, h2]; exact h
    · cases h
  · cases h

/-- The datatypes of constructors with equalities are those of quotients, where these are those of
the constructors with equalities. -/
theorem quots_sameSort {L : Link} {R : InputRead} (hq : ∀ c, (L.sig R).quots c = (sort_equality R.program c).isSome)
    {c d : Id} {tps tps' : List Ty} {s : Id} {ks ks' : List LK}
    (hc : (L.sig R).kinds c tps = some (s, ks)) (he : sort_equality R.program c ≠ none)
    (hd : (L.sig R).kinds d tps' = some (s, ks')) : (L.sig R).quots d = true := by
  simp only [Link.sig, Link.ctorKinds] at hc hd
  split at hc
  · next c0 s0 fs h0 =>
    split at hd
    · next d0 s1 fs' h1 =>
      split at hc
      · next hi =>
        split at hd
        · next hj =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hi hj
          have e0 := (Prod.mk.inj (Option.some.inj hc)).1
          have e1 := (Prod.mk.inj (Option.some.inj hd)).1
          have h3 := hi.1.2
          have h4 := hj.1.2
          rw [e0] at h3
          rw [e1] at h4
          have e : s0 = s1 := h3.symm.trans h4
          subst e
          have := Inox.Quotient.sort_equality_same (P := R.program) (c := c) (d := d) (s := s0)
            (by simp only [InputRead.program, Inox.Quotient.ctorSort, h0])
            (by simp only [InputRead.program, Inox.Quotient.ctorSort, h1])
          rw [hq d, ← this]
          cases h : sort_equality R.program c with
          | none => exact absurd h he
          | some _ => rfl
        · cases hd
      · cases hc
    · cases hd
  · cases hc

section
variable [FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] in
/-- The constraints of an input whose variables are scalars, datatypes, sets, maps and functions hold
after their simplifications (`InputRead.final`). -/
theorem final_of_solution [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hG : ∀ e, GTSub R.program (R.stepGt e)) (hft : R.funTysOk = true)
    (hvT : ∀ p ∈ R.vars, isFoTy p.2 = true ∨ isFunArrow p.2 = true) {vs : List Value}
    (hself : ∀ x ∈ R.selfs, ∀ T v, R.vars.lookup x = some T →
      O.has_type R.program (.Env [] (R.bindsOf vs)) v (R.tyOf x T) = true →
        ∀ n s, O.value_eq R.program n v v = .Ok s → s = true)
    (hsol : InputSolution O R vs) : ∃ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ R.final, ∃ n, ftruth noGraph O R.program n (.Env [] bs) q = .Ok true := by
  obtain ⟨hvsT, bs, hbs, hq⟩ := hsol
  refine ⟨bs, hbs, fun q hq' => ?_⟩
  have hvs := values_of_firstOrder (Q := fun _ => True) hO hTW hft
    (fun p hp => (hvT p hp).imp_left fun h => ⟨h, trivial⟩) hvsT
  obtain ⟨q0, h0, rfl⟩ := List.mem_map.mp hq'
  obtain ⟨n, hn⟩ := hq q0 h0
  refine (finalOf_refines hO hEC hRsp R hTW InterpsOk.noOpaque InterpsOk.consts hG q0 _ _ _ (fun f hf => ?_)
    (ctx_hold (E := fun _ => R.bindsOf vs) hO hTW hvsT hbs) hn).elim fun _ => inlineCalls_truth hO hRsp hTW _
  rcases List.mem_append.mp hf with hf | hf
  · exact varFacts_hold (E := fun _ => R.bindsOf vs) hO hTW hvsT hbs n f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
    obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
    split at hpf
    · cases hpf
    · next hf =>
      cases hpf
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
      exact ⟨v, hv1, (hv2.resolve_right fun h => absurd h.1 (by assumption)).2.2.1⟩
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
    obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
    split at hpf
    · next hpT =>
      cases hpf
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
      have hv2 := hv2.resolve_right fun h => by
        have := h.1; cases T <;> simp [isPrimTy, isFunArrow] at hpT this
      exact ⟨v, hv1, primValue_of_typed hpT (typed_of_not_fun (O := O) (.inl ⟨hv2.2.2.1, hv2.2.2.2.2⟩)
        (by simp [hpT]))⟩
    · cases hpf
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    obtain ⟨T, hT, -⟩ := R.selfs_spec hx
    obtain ⟨v, hv, h⟩ := bind_lookup_typed (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs
      (by rw [List.map_map]; exact hbs) (by rw [List.map_map]; exact hvsT) x (R.tyOf x T)
      (by rw [lookup_map_snd, hT]; rfl)
    exact ⟨v, hv, hself x hx T v hT (h.elim (·.2.1) (·.1))⟩

omit [FunTyping] in
/-- The values of the variables of `InputRead.selfs` are equal to themselves, by the laws of the quotients
of the input. -/
theorem selfs_refl (hO : O.Sound) (hTW : O.TypingWF R.program) {E : Bool → Id → Bool}
    (hS : SortsCmp E R.program)
    (hsf : ∀ x ∈ R.selfs, ∀ T, R.vars.lookup x = some T → cmpT E false (erase (R.tyOf x T)) = true)
    {F I : Value → Prop} {A : Id → Option (List Ty)} {vars : List (Id × Ty)} {qs : List Expr}
    {ch : Value → Value}
    (hA : QuotientAssumption (LinkRep E O R.program) O R.program (fieldShapes R.program) A vars qs F I
      (fun f => R.props.contains f = true) ch) {bs : List Binding} :
    ∀ x ∈ R.selfs, ∀ T v, R.vars.lookup x = some T →
      O.has_type R.program (.Env [] bs) v (R.tyOf x T) = true →
        ∀ n s, O.value_eq R.program n v v = .Ok s → s = true := by
  intro x hx T v hT hv n s hs
  obtain ⟨-, -, -, hP⟩ := R.selfs_spec hx
  have hc := hsf x hx T hT
  have hv' := Inox.Quotient.hasE_of_type hTW hO _ v (Nat.lt_succ_self _) _ (.Env [] bs) _ (Nat.lt_succ_self _) hv
  simp only [env_types, Inox.QEquiv.resolveT_nil] at hv'
  obtain ⟨m, hm⟩ := Inox.Quotient.veq_refl hO hA.laws.bool (Inox.Quotient.hasS_of_hasE hS hO hA.laws.bool
    (fun f tps y hy => by
      obtain ⟨-, c, -, -, -, hc, -⟩ := id hy
      exact hA.boolRep hc (by rw [hP c f hc]; decide) hy) hv' hc)
  have h1 : O.value_eq R.program (max m n) v v = .Ok true := hm (max m n) (Int.le_max_left _ _)
  have h2 := (Inox.Bridge.value_eq_mono_all hO (Int.le_max_right m n) v v).ok hs
  rw [h1] at h2
  cases h2; rfl

variable [ByResults]

/-- The function value `w` is one of `F` that the dispatcher `g` takes a code for: it is congruent, with
results of its type. -/
def FnVal (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (L : Link) (F : Value → Prop) (g : Id)
    (w : Value) : Prop :=
  CodeTy O R L g w ∧ F w ∧ ∀ ts u, erase (L.dTy R g) = .FunctionType ts u →
    CongruentT O R.program (LinkRep E O R.program) ts u w ∧
      FnTyped O R.program ts u w

/-- The values of the semantics that the link `L` lowers, where those of the instances `typedInsts R L es` have the
types of their sorts, and the function values are those of `F` (`FnVal`). -/
abbrev quotVals (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (L : Link) (es : List Id)
    (F : Value → Prop) : Vals :=
  ⟨FnVal E O R L F, TypedData O R.program (L.ctorKinds R) (typedInsts R L es).contains,
    Inox.Lowered.Dist O R.program⟩

/-- The functions that a value of the type `T` can hold, also in its collections and in the fields of its
datatypes, take and return values that `E` compares. -/
def cmpFnTy (E : Bool → Id → Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  (heldTyList cs ss 20 [erase T]).all fun
    | .FunctionType ts u => Inox.Quotient.cmpA E false ts && Inox.Quotient.cmpT E false u
    | _ => true

/-- The variables of the input hold functions of compared values only (`cmpFnTy`). -/
def InputRead.cmpVars (E : Bool → Id → Bool) (R : InputRead) : Bool :=
  R.vars.all fun p => cmpFnTy E R.ctors R.sorts (R.tyOf p.1 p.2)

/-- What is known of the function values that the variables of the input hold, where it has variables
of functions: they are congruent. Where a function takes values that the program doesn't compare, such as
functions and datatypes that hold functions, this says that it gives related results on related
arguments (`CongruentArgsAt`). Where no variable holds such a function, all that the variables hold
are of compared types too. -/
def linkI (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) : Value → Prop :=
  fun f => (R.takesFns || !R.codedLams.isEmpty) = true →
    Inox.Quotient.CongruentArgsAt E O R.program (LinkRep E O R.program) f ∧
      (R.cmpVars E = true → Inox.Quotient.CongruentAt E O R.program (LinkRep E O R.program) f)

open Classical in
/-- The members of the classes that the constraints of the input are read with: the least ones of the
classes of the values of the types of their sorts (`leastRep`), where the constraints can't tell these
apart from the others (`ReadsChosen`), or else others with these least members, where the constraints
can't tell those apart. -/
noncomputable def linkCh (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (F : Value → Prop) :
    Value → Value :=
  if ReadsChosen O R.program (leastRep E O R.program) (fun _ => none)
      (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final F (linkI E O R) then leastRep E O R.program
  else if h : ∃ ch, AgreesX O R.program (fieldShapes R.program) (LinkRep E O R.program) ch ∧
      ReadsChosen O R.program ch (fun _ => none) (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final F
        (linkI E O R)
  then h.choose else leastRep E O R.program

omit [FunTyping] [ByResults] in
theorem linkCh_agrees {E : Bool → Id → Bool} {O : Oracle} {R : InputRead} {F : Value → Prop} :
    AgreesX O R.program (fieldShapes R.program) (LinkRep E O R.program) (linkCh E O R F) := by
  unfold linkCh
  split
  · exact agreesX_leastX
  · split
    · next h => exact h.choose_spec.1
    · exact agreesX_leastX

omit [FunTyping] [ByResults] in
/-- The constraints are read with the least members where they can't tell these apart from the others. -/
theorem linkCh_least {E : Bool → Id → Bool} {O : Oracle} {R : InputRead} {F : Value → Prop}
    (h : ReadsChosen O R.program (leastRep E O R.program) (fun _ => none)
      (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final F (linkI E O R)) :
    linkCh E O R F = leastRep E O R.program := by
  unfold linkCh
  split
  · rfl
  · next h' => exact absurd h h'

omit [FunTyping] [ByResults] in
theorem linkCh_reads {E : Bool → Id → Bool} {O : Oracle} {R : InputRead} {F : Value → Prop}
    {ch : Value → Value} (hch : AgreesX O R.program (fieldShapes R.program) (LinkRep E O R.program) ch)
    (h : ReadsChosen O R.program ch (fun _ => none) (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final F
      (linkI E O R)) :
    ReadsChosen O R.program (linkCh E O R F) (fun _ => none) (R.vars.map fun p => (p.1, R.tyOf p.1 p.2))
      R.final F (linkI E O R) := by
  have e : ∃ ch, AgreesX O R.program (fieldShapes R.program) (LinkRep E O R.program) ch ∧
      ReadsChosen O R.program ch (fun _ => none) (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final F
        (linkI E O R) := ⟨ch, hch, h⟩
  unfold linkCh
  split
  · next h' => exact h'
  · exact e.choose_spec.2

/-- The graph that the constraints of the input are read with: it reads the chosen members of the
classes (`linkCh`), and answers the function values `F` with their results. -/
noncomputable abbrev linkSrc (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (F : Value → Prop) :
    Graph := classGraph O R.program (linkCh E O R F) (fun _ => none) F

/-- What the closures of the constraints of the input capture in place of a value (`Graph.clo` of `linkSrc`): a
member of its class, where it holds members of quotients. -/
noncomputable abbrev linkCap (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (F : Value → Prop) :
    Value → Value := capMem R.program (linkCh E O R F)

/-- The values of the query that the graph answers with for those of a kind: the ones of the type of the
kind. -/
abbrev linkLows (r : TermSteps) (L : Link) : LK → Value → Prop :=
  LowTyped (dataOf r) (quotData (dataOf r) L)

/-- The values `ws` are of the types of the parameters of the function `c` that no equation of the query
defines. -/
def freeTyped (r : TermSteps) (c : Id) (ws : List Value) : Prop :=
  ∃ s ∈ freeSigs r, s.name = c ∧ List.Forall₂ (HasV (dataOf r)) ws (s.params.map Prod.snd)

/-- The graph that answers the typing symbols of the link (`Link.typSyms`) and the functions that say where the
applications of its dispatchers fail (`Link.nf`), and no other function. -/
noncomputable abbrev linkSyms (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (es : List Id) (F : Value → Prop) : Graph :=
  failsBy L.nf (appsBy (linkSrc E O R F) O R.program (L.sig R) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) (linkLows r L) noGraph)
    (typSymsBy O R.program (L.sig R) (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
      (linkCT O (linkCd O R.program) R L) L.typSyms noGraph)

/-- The graph of the query of a link with the functions `Q` of the quotients of its input, which answers
the class functions, the dispatchers and the typing symbols of the link. -/
noncomputable abbrev baseGraph (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps)
    (L : Link) (Q : Quots) (es : List Id) (F : Value → Prop) : Graph :=
  quotGraph (L.sig R) (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
    (linkCT O (linkCd O R.program) R L) (linkLows r L) Q
    (appsBy (linkSrc E O R F) O R.program (L.sig R) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) (linkLows r L)
      (lamsBy (freeTyped r) (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) (linkSrc E O R F) O R.program (Inox.Lowered.constsBy L.cs (mergesBy L.mg (unintsBy (linkCd O R.program) R L (linkSyms E O R r L es F))))))

/-- The graph of the query, which also answers the functions of `Q.ans` by the results of the calls of the
input. -/
noncomputable abbrev linkGraph (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps)
    (L : Link) (Q : Quots) (es : List Id) (F : Value → Prop) : Graph :=
  ansGraph (linkSrc E O R F) (baseGraph E O R r L Q es F) O R.program (linkProgram R r L) (L.sig R)
    (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
    (linkCT O (linkCd O R.program) R L) Q.ans.contains

/-- The functions that the typings of the query state of the parts of its variables hold of those of what the
values of the input are lowered to, whatever the graph of the query answers as the link lowers the input. -/
def InvsHold (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (es : List Id)
    (F : Value → Prop) : Prop :=
  ∀ {G : Graph} [G.Reads] [G.Unfolds], LinkLowers (linkSrc E O R F) G O R.program (linkProgram R r L) (L.sig R)
      (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) →
    Source (linkSrc E O R F) G O R.program (linkProgram R r L) (L.sig R)
      (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) →
    AppsOk (linkSrc E O R F) G O R.program (L.sig R) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) →
    ∀ g x y k v v' T0 w T, quotInv L g y T = true → x ∈ R.vars.map Prod.fst →
      L.ctx R x = some (.Variable y, k) → Has (L.sig R).kinds (quotVals E O R L es F) k v →
      VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) →
      HasV (dataOf r) v' T0 → PartOf (dataOf r) v' T0 w T → ∃ M : Int, ∀ m, M ≤ m →
        fcall G O (linkProgram R r L) m g [] [] [w] = .Ok (.BoolV true)

/-- The refinements of integers and Booleans of the types of the input at the parts of its variables that the
link matches with variables of the query hold of the parts of what the values `vs` of the variables are lowered
to, selected from values of the constructors of the selectors, and so do the predicates that the constraints of
the input state of such parts (`consPreds`). -/
def RefsHold (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (es : List Id)
    (F : Value → Prop) (vs : List Value) : Prop :=
  (∀ x Tx y k v v' a z B p w, R.vars.lookup x = some Tx → L.ctx R x = some (.Variable y, k) →
    lookup_var (R.bindsOf vs) x = .Ok v → Has (L.sig R).kinds (quotVals E O R L es F) k v →
    VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) →
    inTyAt R.ctors R.sorts L.κ (refOk L) (plainOk R) (dataOf r) (R.tyOf x Tx) a =
      some (.RefinementType z B p) → refBase B = true → pureB z p = true →
    partRoot a = some y → partVc (dataOf r) (fun _ => .Ok v') a = .Ok w →
    ∃ M : Int, ∀ m, M ≤ m → eval O R.program true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true)) ∧
  -- and so do the predicates that the constraints of the input state of the parts of integers or Booleans
  ∀ x Tx y k v v' a U z p w, R.vars.lookup x = some Tx → L.ctx R x = some (.Variable y, k) →
    lookup_var (R.bindsOf vs) x = .Ok v → Has (L.sig R).kinds (quotVals E O R L es F) k v →
    VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) →
    inTyAt R.ctors R.sorts L.κ (refOk L) (plainOk R) (dataOf r) (R.tyOf x Tx) a = some U →
    refBase (unRef U) = true → (z, p) ∈ consPreds R.query x a → pureB z p = true →
    partRoot a = some y → partVc (dataOf r) (fun _ => .Ok v') a = .Ok w →
    ∃ M : Int, ∀ m, M ≤ m → eval O R.program true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true)

omit [FunTyping] [ByResults] in
/-- Reading the representative of a value never runs out of fuel. -/
theorem readRep_ne_oof (P : Program) (sel : Id) (v : Value) :
    Inox.Quotient.readRep P sel v ≠ .OutOfFuel := by
  unfold Inox.Quotient.readRep
  split
  · split
    · exact select_field_ne_oof _ _ _
    · exact fun h => by cases h
  · exact fun h => by cases h

omit [FunTyping] [ByResults] in
/-- The graph of the chosen members answers the selections of the fields of quotients only. -/
theorem selects_classGraph {O : Oracle} {Ps P : Program} {S : LSig} {ch : Value → Value}
    {A : Id → Option (List Ty)} {F : Value → Prop} (hC : Ctors Ps P S)
    (hq : ∀ c, S.quots c = (sort_equality Ps c).isSome) :
    S.Selects (Inox.Quotient.classGraph O Ps ch A F) := by
  refine ⟨fun f hf => ?_, fun f g v hg => ?_⟩
  rotate_left
  · simp only [Inox.Quotient.classGraph, Inox.Quotient.readGraph] at hg
    split at hg
    · cases hg
      unfold Inox.Quotient.selChosen
      split
      · exact readRep_ne_oof _ _ _
      · exact selectField_ne_oof _ _ _
    · cases hg
  simp only [Inox.Quotient.classGraph, Inox.Quotient.readGraph]
  split
  · next hr =>
    exfalso
    cases Ps with
    | Program fs cs ss is eqm ft =>
    obtain ⟨c, k, s, T, hse, hl⟩ := hr
    obtain ⟨-, s', fs', he⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases he
    have := hC.quotF c [.Param f T] ⟨s, hl⟩ (by rw [hq]; exact hse) f (by simp [Inox.Lowered.fieldNames])
    rw [hf] at this
    cases this
  · rfl

/-- The values of the type `U` hold no function values: it is no type of functions, nor of tuples of these,
and its datatypes are ones that the program compares, or no constructor of the program has fields of
function types. -/
def resFnFree (P : Program) (U : Ty) : Bool :=
  Inox.Quotient.fnFreeT U && (Inox.Quotient.adtsCmpT P U || noFnFields (Inox.Quotient.ctors P))

/-- The body `b` of the closure of a lambda of the parameters `ps` in the environment `env` has a value on
the graph `Gs` at the arguments `us`: where the type `U` of the results holds no function values
(`resFnFree`), one that the program finds equal to `v`, and otherwise, since the program doesn't compare
function values, `v` itself. -/
def BodyReads (Gs : Graph) (O : Oracle) (P : Program) (U : Ty) (ps : List Param) (b : Expr) (env : Env)
    (us : List Value) (v : Value) : Prop :=
  ∀ bs tys vs, bind_all (param_ids ps) us = .Ok bs → env = .Env tys vs →
    ∃ m w, feval Gs O P m (.Env tys (append_env bs vs)) b = .Ok w ∧
      (resFnFree P U = true ∧ Inox.Quotient.Veq O P v w true ∨ resFnFree P U = false ∧ w = v)

/-- The type of the results of a type of function values. -/
def arrowRes : Ty → Ty
  | .FunctionType _ u => u
  | t => t

/-- The captured values of the lambda of the parameters `ps` and the body `b` in the environment `vs` are of
the types that the context `Γ` gives the variables (`CapOk`): values without function values, of compared types, or
function values that dispatchers of the link take codes for. -/
def CapturesOk (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (L : Link) (F : Value → Prop)
    (Γ : List (Id × Ty)) (ps : List Param) (b : Expr) (vs : List Binding) : Prop :=
  ∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w →
    CapOk O R L (FnVal E O R L F) Γ y w

omit [FunTyping] [ByResults] in
theorem lookup_append_ok : ∀ {bs : List Binding} {x : Id} {w : Value}, lookup_var bs x = .Ok w →
    ∀ X, lookup_var (bs ++ X) x = .Ok w
  | [], _, _, h, _ => by simp [lookup_var] at h
  | .Binding y v :: bs, x, w, h, X => by
    by_cases hx : x = y
    · subst hx
      simpa [lookup_var] using h
    · simp only [lookup_var, hx, dite_false, List.cons_append] at h ⊢
      exact lookup_append_ok h X

omit [FunTyping] [ByResults] in
/-- **The body of a lambda with the lets of `ds` moved into it reads what the body reads in the environment
of the lets** (`letsPk_run`): where the body has a value in the environment `ls ++ vs` of the values `ls` of
the lets in front of `vs`, the lets around it have it in `vs`. -/
theorem bodyReads_lets {Gs : Graph} {O : Oracle} {P : Program} {U : Ty} {ps : List Param} {b : Expr}
    {ds : List (Id × Expr)} {vs ls : List Binding} {us : List Value} {v : Value}
    (hin : letsIn ps ds = true)
    (hls : ∀ z w, Binding.Binding z w ∈ ls → z ∈ ds.map Prod.fst)
    (h5 : ∀ (bs : List Binding), (∀ z v, Binding.Binding z v ∈ bs → z ∈ param_ids ps) →
      ∀ m w, feval Gs O P m (.Env [] (ls ++ (bs ++ vs))) b = .Ok w →
        feval Gs O P m (.Env [] (bs ++ vs)) (letsE ds b) = .Ok w)
    (h : BodyReads Gs O P U ps b (capture (.Env [] (ls ++ vs)) (.Lambda ps b)) us v) :
    BodyReads Gs O P U ps (letsE ds b) (capture (.Env [] vs) (.Lambda ps (letsE ds b))) us v := by
  intro bs tys vsC hb hc
  simp only [capture, Env.Env.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨m, w, hw, hv⟩ := h bs [] _ hb rfl
  have hbn : ∀ z v, Binding.Binding z v ∈ bs → z ∈ param_ids ps := fun _ _ hz => bind_all_names hb hz
  -- the names of the lets are not parameters
  have hnp : ∀ z, z ∈ ds.map Prod.fst → z ∉ param_ids ps := by
    intro z hz hzp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz
    simp only [letsIn, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hin
    have h1 := (hin d hd).1
    rw [mem_id_iff.mpr hzp] at h1
    cases h1
  have hpar : ∀ z, z ∈ param_ids ps → ∀ X Y, lookup_var (bs ++ X) z = lookup_var (bs ++ Y) z := by
    intro z hz X Y
    obtain ⟨u, hu⟩ := bind_all_mem hb hz
    rw [lookup_append_ok hu X, lookup_append_ok hu Y]
  refine ⟨m, w, ?_, hv⟩
  rw [Inox.FLocal.append_env_eq] at hw ⊢
  have hw' : feval Gs O P m (.Env [] (ls ++ (bs ++ vs))) b = .Ok w := by
    rw [← hw]
    refine Inox.FLocal.feval_local (fun z hz => ?_) _
    by_cases hzp : z ∈ param_ids ps
    · rw [lookup_append_not_mem (bs := ls) fun u hu => hnp z (hls z u hu) hzp]
      exact hpar z hzp _ _
    · have hfz : occurs_free z (.Lambda ps b) = true := by
        simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        exact .inr ⟨by
          cases hm : mem_id z (param_ids ps)
          · rfl
          · exact absurd (mem_id_iff.mp hm) hzp, hz⟩
      rw [lookup_append_not_mem (bs := bs) fun u hu => hzp (hbn z u hu),
        Inox.Canon.lookup_sort_trim hfz]
      exact lookup_append_congr ls (lookup_append_not_mem fun u hu => hzp (hbn z u hu))
  rw [← h5 bs hbn m w hw']
  refine Inox.FLocal.feval_local (fun z hz => ?_) _
  by_cases hzp : z ∈ param_ids ps
  · exact hpar z hzp _ _
  · have hfz : occurs_free z (.Lambda ps (letsE ds b)) = true := by
      simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      exact .inr ⟨by
        cases hm : mem_id z (param_ids ps)
        · rfl
        · exact absurd (mem_id_iff.mp hm) hzp, hz⟩
    rw [lookup_append_not_mem (bs := bs) fun u hu => hzp (hbn z u hu),
      lookup_append_not_mem (bs := bs) fun u hu => hzp (hbn z u hu), Inox.Canon.lookup_sort_trim hfz]

/-- What the query of a link with the functions `Q` of the quotients of its input has of the quotients:
the lowering of the quotients (`ClassHyps`) and of the functions of the input. -/
structure QuotBase (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (Q : Quots) (es : List Id) (F : Value → Prop) : Prop where
  hyps : ClassHyps O R.program (linkProgram R r L) (quotVals E O R L es F) (L.sig R).cmap
    (linkCodes E O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) es.contains
    (L.sig R).eqSorts (L.sig R).clSorts (L.instTargs R) L.srt (quotData (dataOf r) L)
    (fieldShapes R.program) (LinkRep E O R.program) (dataOf r) (foDatas (dataOf r))
  tys : KindTys R.program (L.ctorKinds R) es.contains (L.instTargs R) L.srt
  typedKinds : QuotKinds R.program (L.ctorKinds R) (typedInsts R L es).contains (L.instTargs R) L.srt
  typedTys : KindTys R.program (L.ctorKinds R) (typedInsts R L es).contains (L.instTargs R) L.srt
  lowers : LinkLowers (linkSrc E O R F) (linkGraph E O R r L Q es F) O R.program
    (linkProgram R r L) (L.sig R) (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
    (linkCT O (linkCd O R.program) R L)
  source : Source (linkSrc E O R F) (linkGraph E O R r L Q es F) O R.program
    (linkProgram R r L) (L.sig R) (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
    (linkCT O (linkCd O R.program) R L)
  applies : (L.sig R).Applies (linkSrc E O R F)
  selects : (L.sig R).Selects (linkSrc E O R F)
  apps : AppsOk (linkSrc E O R F) (linkGraph E O R r L Q es F) O R.program (L.sig R)
    (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
    (linkCT O (linkCd O R.program) R L)
  /-- the equivalences that the reader reads as predicates and that the link lowers to predicates of
  the query that no answer defines are lowered as `PredLowers` says -/
  predLow : ∀ f o g ks, (L.sig R).funs f o = some (g, ks, .any) → Q.ans.contains g = false →
    predFormsB (L.sig R) R.funs (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f o g ks = true →
    PredLowers (linkSrc E O R F) (linkGraph E O R r L Q es F) R.program (linkProgram R r L) (L.sig R) f g o ks
  /-- the semantics decides the propositions of the equivalences that are predicates -/
  decided : ∀ c f tps x y, sort_equality R.program c = some f → R.props.contains f = true →
    LinkRep E O R.program f tps x → LinkRep E O R.program f tps y → PredDecided O R.program f tps x y
  /-- the equivalences that the reader doesn't read as predicates give Booleans -/
  bools : ∀ c f tps x y, sort_equality R.program c = some f → R.props.contains f = false →
    LinkRep E O R.program f tps x → LinkRep E O R.program f tps y → Inox.Quotient.BoolOn O R.program f tps x y
  plain : (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true
  held : HeldOn (linkSrc E O R F) R.funs R.ctors R.sorts
  /-- the invariants that read representations of quotients can't tell the members of a class apart, and are of
  sorts that `readInvsOk` accepts -/
  invs : InvsRead (linkSrc E O R F) O R.program
  readInvs : readInvsOk R.funs R.ctors R.sorts = true
  base : ∀ g, Q.ans.contains g = true → baseGraph E O R r L Q es F g = none
  typing : ∀ g ∈ typingSyms r L, linkGraph E O R r L Q es F g = none
  /-- the graph answers no function that neither the link nor its quotients answer -/
  noAnswer : ∀ g, L.absFn g = false → L.answers g = false → Q.ans.contains g = false →
    linkGraph E O R r L Q es F g = none
  /-- the graph gives the constants of the codes of the uninterpreted functions of the input values -/
  codes : ∀ p ∈ L.υ, ∃ gc v, linkGraph E O R r L Q es F p.2 = some gc ∧ gc [] = .Ok v
  srcs : ∀ f o g ks k, (L.sig R).funs f o = some (g, ks, k) → linkSrc E O R F f = none
  /-- the graph answers the dispatchers -/
  answers : ∀ g p, (L.sig R).apps g = some p → ∃ gg, linkGraph E O R r L Q es F g = some gg
  /-- the graph answers the dispatchers with the results of the applications -/
  appsBy : ∀ g ks k, (L.sig R).apps g = some (ks, k) → linkGraph E O R r L Q es F g =
    some (appBy (linkSrc E O R F) O R.program (L.sig R) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) (linkLows r L) g ks k)
  /-- the graph answers the functions of `Link.nf` by whether the applications of their dispatchers fail -/
  fails : ∀ p ∈ L.nf, NoAnswer (linkGraph E O R r L Q es F) p.1 p.2
  /-- the graph answers the typing symbols of `Link.typSyms` by whether a value of their type is lowered to the argument -/
  syms : SymsOk (linkGraph E O R r L Q es F) O R.program (L.sig R)
    (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
    (linkCT O (linkCd O R.program) R L) (qdOf R r L)
  /-- The graph answers the constant of a lambda that the query names by its code (`Link.lc`), and the function of the
  query that a lambda is lifted to (`Link.lf`), at what the values of
  the variables that the lambda captures are lowered to, with a code that the dispatcher of the lambda takes for
  its function value with the lets of the link around it at these values (`letsFn`), and with `-1` at arguments of
  its types where these variables have no such values, whatever arguments of the same canonical forms are taken. -/
  lifts : ∀ c ps b g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) → ∃ gg, linkGraph E O R r L Q es F c = some gg ∧
    ∀ ws vs, List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) c p.1 w w') ((L.la.lookup c).getD []) ws →
    CapKinds R L c vs ∧ CapturesOk E O R L F (L.capCtx R c) ps (letsE ((L.ld.lookup c).getD []) b) vs ∧
      ∃ j, gg ws = .Ok (.IntV j) ∧
      TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) g j (letsFn O R.program ((L.ld.lookup c).getD []) ps b (vs.map (mapBind (linkCap E O R F))))
  liftsDead : ∀ c ps b g, L.lf.lookup c = some (ps, b, g) → ∃ gg, linkGraph E O R r L Q es F c = some gg ∧
    ∀ ws, freeTyped r c ws →
      (¬ ∃ us vs, freeTyped r c us ∧ canonDs us = canonDs ws ∧
        List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
          LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
            (quotVals E O R L es F) c p.1 w w') ((L.la.lookup c).getD []) us) → gg ws = .Ok (.IntV (-1))
  lamsClosed : lamsClosed R r L = true
  /-- The graph answers no dispatcher at the code `-1`, which is of no function value. -/
  dead : ∀ g ks k, (L.sig R).apps g = some (ks, k) → ∀ gg, linkGraph E O R r L Q es F g = some gg →
    ∀ us' a, gg (.IntV (-1) :: us') ≠ .Ok a
  /-- Where the graph answers a dispatcher at the code of the closure of a lambda of `Link.lc` or `Link.lf`, the answer is
  what a value of the application of the closure is lowered to, on arguments that are lowered to those of the
  call, and the body of the lambda with the lets of the link moved into it has there a value that the program
  finds equal to it, reading the chosen members of the classes. -/
  lamRuns : ∀ c ps b g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) → ∀ ks k, (L.sig R).apps g = some (ks, k) →
    (L.clsDisp R g = false ∨ L.codeRes R k = true ∨ ks.all (clsArgB (L.fnTys R) (L.clsSorts R)) = true) →
    ∀ vs, CapKinds R L c vs →
    CapturesOk E O R L F (L.capCtx R c) ps (letsE ((L.ld.lookup c).getD []) b) vs → ∀ j, TakesCode (linkCT O (linkCd O R.program) R L)
      (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F) g j
        (letsFn O R.program ((L.ld.lookup c).getD []) ps b (vs.map (mapBind (linkCap E O R F)))) →
    ∀ gg, linkGraph E O R r L Q es F g = some gg → ∀ us' a, gg (.IntV j :: us') = .Ok a →
      ∃ us u, Has (L.sig R).kinds (quotVals E O R L es F) (.tuple ks) (.TupleV us) ∧
        VKs (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) ks us us'
          (linkCT O (linkCd O R.program) R L) ∧
        Has (L.sig R).kinds (quotVals E O R L es F) k u ∧
        VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k u a
          (linkCT O (linkCd O R.program) R L) ∧
        us.length = ps.length ∧
        BodyReads (linkSrc E O R F) O R.program (arrowRes (erase (L.dTy R g))) ps
          (letsE ((L.ld.lookup c).getD []) b)
          (capture (.Env [] vs) (.Lambda ps (letsE ((L.ld.lookup c).getD []) b))) us u
  /-- The closure of a lambda of `Link.lc` or `Link.lf` that captures the chosen members of the classes of values has
  the results of the one that captures these values, on related arguments. -/
  lamCaps : ∀ c ps b g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) → ∀ vs,
    CapturesOk E O R L F (L.inCtx R c) ps b vs → ∀ ts u, erase (L.dTy R g) = .FunctionType ts u →
    FnVal E O R L F g (lamClo ps b [] (vs.map (mapBind (linkCap E O R F)))) →
    ∀ us us', Inox.Quotient.ArgsRel O R.program (LinkRep E O R.program) ts us us' →
    ∀ n v, fapply noGraph O R.program n (lamClo ps b [] (vs.map (mapBind (linkCap E O R F)))) us = .Ok v →
      ∃ m w, fapply noGraph O R.program m (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) us' = .Ok w ∧
        Inox.Quotient.ResRel O R.program (LinkRep E O R.program) u v w
  /-- where the graph answers a dispatcher at the code of a function value, the answer is what a result of
  the function value is lowered to, on arguments that are lowered to those of the call -/
  codeRuns : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.runsB R g ks k = true → ∀ j w,
    TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) g j w →
    ∀ gg, linkGraph E O R r L Q es F g = some gg → ∀ us' a, gg (.IntV j :: us') = .Ok a →
      ∃ us u m, Has (L.sig R).kinds (quotVals E O R L es F) (.tuple ks) (.TupleV us) ∧
        VKs (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) ks us us'
          (linkCT O (linkCd O R.program) R L) ∧
        Has (L.sig R).kinds (quotVals E O R L es F) k u ∧
        VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k u a
          (linkCT O (linkCd O R.program) R L) ∧
        fapply noGraph O R.program m w us = .Ok u
  /-- a function value of the kind of a dispatcher has one code -/
  codeOne : ∀ g v v' w', VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) (.code g) v v'
      (linkCT O (linkCd O R.program) R L) →
    VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) (.code g) v w'
      (linkCT O (linkCd O R.program) R L) → v' = w'
  /-- the instances of `Link.clsSorts` are datatypes of the kinds of class dispatchers -/
  clsData : ClsData (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) (L.clsSorts R) (L.clsCodes R)
  /-- a result of `Link.mixRes` of a dispatcher of classes has one lowering of a type, up to its SMT value -/
  holdOne : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = true → L.mixRes R k = true →
    ∀ {v x' y' : Value} {U : Ty}, Has (L.sig R).kinds (quotVals E O R L es F) k v →
    VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v x' (linkCT O (linkCd O R.program) R L) →
    VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v y' (linkCT O (linkCd O R.program) R L) →
    HasV (dataOf r) x' U → HasV (dataOf r) y' U →
    (qArgF (dataOf r) (foDatas (dataOf r)) U = true ∨ ∃ s, k = .data s) → trV (dataOf r) x' = trV (dataOf r) y'
  /-- the wrappers of type parameters in the kinds of the instances of `es` -/
  wraps : WrapsLink R r L es
  /-- The graph answers the calls of the dispatchers of function values with what values of the input of
  kinds of `es` are lowered to: the lowerings of the results of the applications. -/
  disp : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = false → ∀ gg, linkGraph E O R r L Q es F g = some gg →
    ∀ vs v, gg vs = .Ok v → ∃ k u, repKind es.contains k = true ∧
      Has (L.sig R).kinds (quotVals E O R L es F) k u ∧
      TVK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) k u v ∧
      (wrapsIn k).all (tauWrap L) = true

/-- The graph of the query answers the class functions of the quotients. -/
theorem linkGraph_abs {E : Bool → Id → Bool} {c g s : Id} {θ : List Ty} {k : LK}
    (hA : ∀ g, Q.ans.contains g = true → baseGraph E O R r L Q es F g = none)
    (h : Q.absAt c θ = some g) (hk : L.ctorKinds R c θ = some (s, [k])) :
    linkGraph E O R r L Q es F g = some (absBy ((L.sig R).partInv c) (L.sig R).cmap (quotVals E O R L es F)
      (linkCodes E O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (linkLows r L) c θ s k) := by
  have hk' : (L.sig R).kinds c θ = some (s, [k]) := hk
  exact ansGraph_some hA (by simp only [baseGraph, quotGraph, Quots.absAt_find h, hk'])

omit [FunTyping] [ByResults] in
theorem nth_getElem? : ∀ {vs : List Value} {i : Int} {v : Value}, 1 ≤ i → nth vs i = .Ok v → vs[(i - 1).toNat]? = some v
  | [], i, v, _, h => by simp [nth] at h
  | w :: ws, i, v, hi, h => by
    unfold nth at h
    by_cases h1 : i = 1
    · subst h1; simpa using h
    · have hne : (i = 1) = False := by simp [h1]
      simp only [hne, dite_false] at h
      have := nth_getElem? (by omega) h
      rw [show (i - 1).toNat = (i - 1 - 1).toNat + 1 by omega]
      simpa using this

omit [ByResults] in
/-- The components of a tuple (`tupParts`) have values that those of a value of the input are lowered to. -/
theorem tupParts_low {D : List Data} {G : Graph} {P : Program} {T : Id → List Ty → Option (Id × List LK)} {K : CMap}
    {C : Codes} {CT : DCodes} {Cd : Vals} {env : Env} {a : Expr} {k' : LK} {T' : Ty} : ∀ {n : Nat} {e : Expr} {k : LK} {Te : Ty} {u v : Value},
      (a, k', T') ∈ tupParts n e k Te → (∀ m, feval G O P m env e = .Ok v) → Has T Cd k u → VK K C k u v CT →
      HasV D v Te → ∃ u' v', (∀ m, feval G O P m env a = .Ok v') ∧ Has T Cd k' u' ∧ VK K C k' u' v' CT ∧ HasV D v' T' := by
  intro n
  induction n with
  | zero =>
    intro e k Te u v h hv hu hk hT
    simp only [tupParts, List.mem_singleton] at h
    cases h
    exact ⟨u, v, hv, hu, hk, hT⟩
  | succ n ih =>
    intro e k Te u v h hv hu hk hT
    unfold tupParts at h
    split at h
    · rename_i n' e' ks Ts
      obtain rfl : n = n' := by omega
      obtain ⟨⟨⟨k1, T1⟩, i⟩, hi, h⟩ := List.mem_flatMap.mp h
      have hi := List.mem_zipIdx_iff_getElem?.mp hi
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
      obtain ⟨us, rfl⟩ : ∃ us, u = .TupleV us := by cases hu <;> exact ⟨_, rfl⟩
      obtain ⟨vs, rfl, hvs⟩ := hasV_tuple hT
      have e1 : ((i : Int) + 1 - 1).toNat = i := by omega
      obtain ⟨w, hw, hwT⟩ := nth_of_forall₂ hvs (i := (i : Int) + 1) (by omega) (by rw [e1]; exact h2)
      have hw' : vs[i]? = some w := by
        have := nth_getElem? (by omega) hw
        rwa [e1] at this
      obtain ⟨u1, hu1, hk1⟩ := vks_getI (by simpa only [VK] using hk) h1 hw'
      exact ih h (fun m => by simp only [fevalA, hv m, hw]) (has_tuple_getI hu h1 hu1) hk1 hwT
    · simp only [List.mem_singleton] at h
      cases h
      exact ⟨u, v, hv, hu, hk, hT⟩

/-- What a value of the instance of a quotient is lowered to is its own class: the class function gives an equal
value for it. -/
theorem own_low {E : Bool → Id → Bool} (H : QuotBase E O R r L Q es F)
    {c s f c' d0 : Id} {θ : List Ty} {k : LK}
    (h1 : L.ctorKinds R c θ = some (s, [k])) (h2 : L.ctorAt R c θ = some c')
    (h3 : sort_equality R.program c = some f) (h5 : d0 = quotData (dataOf r) L s)
    (h7 : es.contains s = true) (h8 : qArg (foDatas (dataOf r)) (.ADTType d0 []) = true)
    (h13 : ∀ d' ∈ dataOf r, d'.name = d0 → ∀ p ∈ d'.ctors, p.1 = c') {u v : Value}
    (hu : Has (L.sig R).kinds (quotVals E O R L es F) (.data s) u)
    (hv : VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program))
      (.data s) u v (linkCT O (linkCd O R.program) R L)) (hT : HasV (dataOf r) v (.ADTType d0 [])) :
    ∃ w', absBy ((L.sig R).partInv c) (L.sig R).cmap (quotVals E O R L es F) (linkCodes E O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) (linkLows r L) c θ s k [v] = .Ok w' ∧
      HasV (dataOf r) w' (.ADTType d0 []) ∧ trV (dataOf r) w' = trV (dataOf r) v := by
  have h1' : (L.sig R).cmap.kinds c θ = some (s, [k]) := h1
  have hu0 := hu
  cases hu with
  | @data _ c1 θ1 ks us hc1 hus hd =>
  -- the constructor of `u` is `c`, as the datatype has no other
  have hB := H.hyps.kinds.eqOk
  obtain ⟨c2, hc2⟩ := H.hyps.ctors _ _ _ _ hc1 h7
  have hcc : c1 = c := by
    obtain ⟨-, ⟨d, i, fs, g1, g2, -⟩, -⟩ := H.hyps.data _ _ _ _ _ hc1 h7 hc2
    obtain ⟨hm, p, hp, e⟩ := findCtor_mem g1
    have := h13 d hm (g2.trans h5.symm) p hp
    refine H.lowers.ctors.ctorInj c1 θ1 c θ c' ?_ h2
    exact hc2.trans (by rw [← e, this])
  subst hcc
  obtain rfl : θ1 = θ := (hB _ _ _ _ hc1 h7).2.symm.trans (hB _ _ _ _ h1' h7).2
  cases h1'.symm.trans hc1
  match us, hus with
  | [u], hus =>
  obtain ⟨w', a1, a2, a3⟩ := own_class H.hyps h3 h1' h2 (h5 ▸ h8) hu0 hv (h5 ▸ hT)
  exact ⟨w', a1, h5 ▸ a2, a3⟩

/-- The functions that lambdas are lifted to are no constants of lambdas. -/
theorem QuotBase.lf_some {E : Bool → Id → Bool} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {Q : Quots} {es : List Id} {F : Value → Prop} (H : QuotBase E O R r L Q es F) {c : Id} {q : List Param × Expr × Id}
    (hl : L.lf.lookup c = some q) : (L.lc.lookup c <|> L.lf.lookup c) = some q := by
  rw [(lfCheck_spec ((lamsClosed_spec H.lamsClosed).2.1 _ (Inox.Lowered.mem_of_lookup hl)).1).2.2.2.2.2.2.2.2.1]
  exact hl

/-- What a solution `vs'` of the query, which comes from one of the input, has besides (`QuotBase`): its
values are those that the ones `bs` of the variables of the input are lowered to, and `Own` holds of
those of the elements and the rests of the sets whose typings the query unfolds (`GoodV`). -/
structure QuotCtx (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (Q : Quots) (es : List Id) (F : Value → Prop) (Own : Value → Ty → Prop) (vs' : List Value) : Prop
    extends QuotBase E O R r L Q es F where
  vars : ∃ bs bs', bind_all ((queryVars r).map Prod.fst)
      vs' = .Ok bs' ∧ EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
        (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) 0 (L.ctx R)
        (.Env [] bs) (.Env [] bs') (linkCT O (linkCd O R.program) R L) ∧
      (∀ p ∈ queryVars r, p ∉ coreVars r → ∀ v, lookup_var bs' p.1 = .Ok v →
        GoodV O (linkProgram R r L) (dataOf r) (setElTy R r L) Own v p.2) ∧
      -- the variables that stand for the closures of the lambdas of `Link.lc` have codes of these
      (∀ c ps b g, L.lc.lookup c = some (ps, b, g) → R.codes (.Lambda ps b) = true ∧ L.ld.lookup c = none ∧
        CapKinds R L c bs ∧
        CapturesOk E O R L F (L.capCtx R c) ps b bs ∧ ∃ j, lookup_var bs' c = .Ok (.IntV j) ∧
          TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
            (quotVals E O R L es F) g j (lamClo ps b [] (bs.map (mapBind (linkCap E O R F)))) ∧
          -- the code that the graph answers at the values that the query passes for what the lambda captures
          ∃ ws, List.Forall₂ (fun p w' => lookup_var bs' p.2 = .Ok w') ((L.la.lookup c).getD []) ws ∧
            List.Forall₂ (fun p w' => ∃ w, lookup_var bs p.1 = .Ok w ∧
              LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
                (quotVals E O R L es F) c p.1 w w') ((L.la.lookup c).getD []) ws ∧
            ∀ gg, linkGraph E O R r L Q es F c = some gg → gg ws = .Ok (.IntV j)) ∧
      -- the values of the variables of the input are of their types
      ∀ x T v, R.vars.lookup x = some T → lookup_var bs x = .Ok v →
        O.has_type R.program (.Env [] bs) v (R.tyOf x T) = true
  /-- what the parts of the constraints of the input hold as, such as the refinements of its variables, holds -/
  atoms : ∀ bs', bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs' → ∀ c, holdsAtom R r L [] c = true →
    ∃ B : Int, ∀ f, B ≤ f → feval (linkGraph E O R r L Q es F) O (linkProgram R r L) f (.Env [] bs') c =
      .Ok (.BoolV true)

omit [FunTyping] [ByResults] in
theorem lookup_map_ty {f : Id → Ty → Ty} : ∀ {l : List (Id × Ty)} {x : Id} {T : Ty}, l.lookup x = some T →
    (l.map fun p => (p.1, f p.1 p.2)).lookup x = some (f x T)
  | [], _, _, h => by simp at h
  | (a, A) :: l, x, T, h => by
    by_cases ha : x = a
    · subst ha
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      simp
    · have hb : (x == a) = false := by simpa using ha
      simp only [List.lookup, hb] at h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_ty h

/-- **The answers of the graph satisfy the equations of the functions**: where the graph of the query answers
a call of a function of `Q.ans`, the answer is what the value `v` of a call in the input is lowered to, and
the body of the function has a value there that `v` is lowered to as well. -/
theorem QuotBase.body {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) (hO : O.Sound) (hTW : O.TypingWF R.program) {g : Id}
    (hg : Q.ans.contains g = true) {n : Int} {vs' : List Value} {w : Value}
    (hc : fcall (linkGraph E O R r L Q es F) O (linkProgram R r L) n g [] [] vs' = .Ok w) :
    ∃ f o ks k v params body bs, (L.sig R).funs f o = some (g, ks, k) ∧
      Inox.Encoded.FunIn g [] params body (linkProgram R r L) ∧ bind_all params vs' = .Ok bs ∧
      Has (L.sig R).kinds (quotVals E O R L es F) k v ∧
      VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v w
        (linkCT O (linkCd O R.program) R L) ∧
      ∃ v' m, VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v v'
          (linkCT O (linkCd O R.program) R L) ∧
        ∀ m', m ≤ m' → feval (linkGraph E O R r L Q es F) O (linkProgram R r L) m' (.Env [] bs) body = .Ok v' := by
  have := H.applies
  have := H.selects
  obtain ⟨gg, hgg, h⟩ := ansGraph_ok (Gs := linkSrc E O R F) (G := baseGraph E O R r L Q es F) (O := O)
    (Ps := R.program) (P := linkProgram R r L) (S := L.sig R)
    (C := linkCodes E O R.program (linkCd O R.program)) (Cd := quotVals E O R L es F)
    (CT := linkCT O (linkCd O R.program) R L) hg
  by_cases hn : n ≤ 0
  · rw [Inox.Bridge.fcall_zero hn] at hc; cases hc
  rw [Inox.Bridge.fcall_graph hgg hn] at hc
  obtain ⟨⟨f, o, ks, k, Θ, tps, tenv, vs, n0, v, hf, hT, hθ, hv, hvs, h0⟩, -⟩ := h vs' w hc
  have hs := H.srcs f o g ks k hf
  obtain ⟨params, body, bs, h1, h2, h3, h4⟩ := H.lowers.body hO hTW H.source H.apps hf hs hT hθ hv hvs h0
  refine ⟨f, o, ks, k, v, params, body, bs, hf, h1, h2, h3, ?_, h4⟩
  rcases H.lowers.none f o g ks k hf hs with h | ⟨gg', h, ha⟩
  · rw [hgg] at h; cases h
  · obtain rfl : gg = gg' := by rw [hgg] at h; exact Option.some.inj h
    obtain ⟨-, w', a1, a2⟩ := (ha Θ tps tenv vs vs' hT hθ hv hvs n0).1 v h0
    rw [hc] at a2; cases a2
    exact a1

omit [FunTyping] [ByResults] in
/-- The source graph answers only the calls of the functions that read a field of their one
parameter (`readFn`). -/
theorem srcGraph_call_none (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (F : Value → Prop) :
    ∀ f, selFn R.funs f = false → (linkSrc E O R F).call f = none := by
  intro f hf
  simp only [linkSrc, classGraph, readGraph, resultGraph, Option.map_none,
    Option.or_none, Option.map_eq_none_iff, readFn, InputRead.program]
  split
  · next heq => simp [selFn, heq] at hf
  · rfl

omit [FunTyping] [ByResults] in
/-- Where no equality is a proposition, none that a constructor of the program has is one. -/
theorem noPropEqs_spec {R : InputRead} (h : noPropEqs R = true) :
    ∀ c f, sort_equality R.program c = some f → R.props.contains f = false := by
  intro c f hc
  simp only [InputRead.program, sort_equality] at hc
  split at hc
  · split at hc
    · next srt _ _ _ eq hs =>
      have h1 := List.all_eq_true.mp h _ (Inox.Simplified.lookup_sort_mem hs)
      subst hc
      simpa using h1
    · cases hc
  · cases hc

omit [FunTyping] [ByResults] in
/-- Typed values of comparable types are equal to themselves (`SelfEqs`) where the equivalences of the
quotients of the program, if it has any, satisfy their laws on the representations that the link reads
(`valueEq_self_of_laws`). -/
theorem selfEqs_of_laws {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    (hS : SortsCmp (Inox.Quotient.cmpSorts P) P)
    (hL : HasQuotients P → ∃ Rep : Id → List Ty → Value → Prop, Inox.Quotient.Laws O P Rep ∧
      ∀ f tps x, LinkRep (Inox.Quotient.cmpSorts P) O P f tps x → Rep f tps x) : SelfEqs O P := by
  intro bs v T hv hc
  by_cases hq : HasQuotients P
  · obtain ⟨Rep, hLw, hR⟩ := hL hq
    exact valueEq_self_of_laws hO hTW hS hLw hR hv hc
  · exact valueEq_self_of_laws hO hTW hS (Rep := LinkRep (Inox.Quotient.cmpSorts P) O P)
      { total := fun c f _ _ _ hc _ _ => absurd ⟨c, f, hc⟩ hq
        refl := fun c f _ _ hc _ => absurd ⟨c, f, hc⟩ hq
        symm := fun c f _ _ _ _ hc _ _ _ => absurd ⟨c, f, hc⟩ hq
        trans := fun c f _ _ _ _ _ _ hc _ _ _ _ _ => absurd ⟨c, f, hc⟩ hq }
      (fun _ _ _ h => h) hv hc

omit [FunTyping] [ByResults] in
/-- Typed values of comparable types are equal to themselves by the laws of the quotients as
`Certify.QuotLawsOf` states them (`LinkLaws`), where no equality of the program is one of `props`. -/
theorem selfEqs_of_linkLaws {O : Oracle} {P : Program} {props : List Id} (hO : O.Sound)
    (hTW : O.TypingWF P) (hS : SortsCmp (Inox.Quotient.cmpSorts P) P) (hL : LinkLaws O P props)
    (hp : ∀ c f, sort_equality P c = some f → props.contains f = false) : SelfEqs O P :=
  selfEqs_of_laws hO hTW hS fun hq => hL hq hO hTW hS hp

omit [FunTyping] [ByResults] in
/-- Typed values of comparable types are equal to themselves where the quotient assumption holds and no
equality is a proposition (`noPropEqs`): its laws on the representations whose equalities give
Booleans (`GLaws.bool`, `QuotientAssumption.bools`). -/
theorem quotAssumption_selfEqs {O : Oracle} {R : InputRead} (hO : O.Sound) (hTW : O.TypingWF R.program)
    {E : Bool → Id → Bool} (hS : SortsCmp E R.program) (hEcs : E = Inox.Quotient.cmpSorts R.program)
    {Fs : Id → List Ty → Option (List Inox.Quotient.Shape)} {A : Id → Option (List Ty)} {vars : List (Id × Ty)}
    {qs : List Expr} {Ans I : Value → Prop} {ch : Value → Value}
    (hA : QuotientAssumption (LinkRep E O R.program) O R.program Fs A vars qs Ans I
      (fun f => R.props.contains f = true) ch) :
    noPropEqs R = true → SelfEqs O R.program := fun hse bs v T hv hc => by
  have hnp : ∀ c f, sort_equality R.program c = some f → ¬ (R.props.contains f = true) :=
    fun c f hc hp => by rw [noPropEqs_spec hse c f hc] at hp; cases hp
  have hL : Inox.Quotient.Laws O R.program (fun f tps x => LinkRep E O R.program f tps x ∧
      ∀ c, sort_equality R.program c = some f → ∀ y z, LinkRep E O R.program f tps y →
        LinkRep E O R.program f tps z → Inox.Quotient.BoolOn O R.program f tps y z) :=
    have hb := hA.laws.bool
    { total := fun c f tps x y hc hx hy => hb.total c f tps x y hc ⟨hx.1, hx.2 c hc⟩ ⟨hy.1, hy.2 c hc⟩
      refl := fun c f tps x hc hx => hb.refl c f tps x hc ⟨hx.1, hx.2 c hc⟩
      symm := fun c f tps x y n hc hx hy => hb.symm c f tps x y n hc ⟨hx.1, hx.2 c hc⟩ ⟨hy.1, hy.2 c hc⟩
      trans := fun c f tps x y z n n' hc hx hy hz =>
        hb.trans c f tps x y z n n' hc ⟨hx.1, hx.2 c hc⟩ ⟨hy.1, hy.2 c hc⟩ ⟨hz.1, hz.2 c hc⟩ }
  exact valueEq_self_of_laws hO hTW hS hL
    (fun f tps x hx => ⟨hx, fun c hc y z hy hz => hA.bools c f tps y z hc (hnp c f hc) hy hz⟩) hv
    (hEcs ▸ hc)

set_option maxHeartbeats 600000 in
/-- **The solver's assumption of the quotients of a program turns a solution of an input into one of
the query**: `hA` is that assumption, for the constraints of the input, and `hcon` that what the
input constructs has the types of its sorts. The types `GT`, which those of the variables are of,
have the chosen members of the classes of their values (`hRO`), and so have the types that the link
lowers in the semantics (`hRT`).

The function values of the variables are closures of `F`, which the assumption takes as answered by
their results, congruent and with results of their types (`hfv`), as do those that the values of other variables hold (`hfh`), and those that the values of the
variables hold are of `I` (`hI`). Their dispatchers take arguments of the types `N`, which are flat. -/
theorem quot_model (off : ¬ByResults.on) (hful : ByResults.fulls = []) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hty : Inox.Extend.LogosTyping) (hTW : O.TypingFull R.program)
    (hTQ : O.TypingFull (linkProgram R r L)) (hsrc : sourceCheck r = true) {Q : Quots} {es : List Id}
    (hQL : L.quots = some Q) (hq : quotLinkCheck R r L Q es = true)
    {xq : LK → Bool} {M : List (Id × List Ty × Id)} (hchk : firstOrderCheck R r L xq M = true)
    (hEC : O.ExtCoherent)
    (hxq : ∀ k, xq k = true → quotXq R.program es.contains L.srt k = true ∨ fnXq R L k = true) (hft : R.funTysOk = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L)) (hHQ : HasQuotients R.program)
    {E : Bool → Id → Bool} {F I : Value → Prop} (hS : SortsCmp E R.program)
    (hEcs : E = Inox.Quotient.cmpSorts R.program)
    (hcmp : ∀ s, es.contains s = true → cmpT E false (.ADTType (L.srt s) (L.instTargs R s)) = true)
    (hsf : ∀ x ∈ R.selfs, ∀ T, R.vars.lookup x = some T → cmpT E false (erase (R.tyOf x T)) = true)
    {GT : Ty → Prop} (hGT : ClosedUnder R.ctors R.sorts GT)
    (hvG : ∀ p ∈ R.vars, isFunArrow p.2 = false → GT (erase p.2))
    (hRO : RepsOfTy R.ctors R.sorts GT
      (chosenRep O R.program (fieldShapes R.program) (LinkRep E O R.program)))
    (hRT : RepsTyped O R.program (L.μ.map fun p => (unRich p.1, p.2))
      (chosenRep O R.program (fieldShapes R.program) (LinkRep E O R.program)))
    {ch' : Value → Value}
    (hA : QuotientAssumption (LinkRep E O R.program) O R.program (fieldShapes R.program)
      (fun _ => none) (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final F I
      (fun f => R.props.contains f = true) ch')
    (hRd : ReadsChosen O R.program (linkCh E O R F) (fun _ => none)
      (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final F I)
    (hdec : ∀ c f tps x y, sort_equality R.program c = some f → R.props.contains f = true →
      LinkRep E O R.program f tps x → LinkRep E O R.program f tps y → PredDecided O R.program f tps x y)
    (hFc : ∀ v, F v → ∃ ps b e, v = .ClosureV ps b e) (hFn : ∀ ps b e, L.ψ = [] → R.codes (.Lambda ps b) = false →
      ¬ F (.ClosureV ps b e))
    (hRI : InvsRead (linkSrc E O R F) O R.program)
    (hD : (∃ v, F v) → Decides O R.program) {N : Ty → Prop} (hN : FlatTys R.program N)
    (hNk : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.deadDisp R g = false → L.clsDisp R g = false →
      ∀ i ∈ ks, Inox.Quotient.fnFreeT (L.argTy R i) = true → Inox.Quotient.adtsCmpT R.program (L.argTy R i) = true → N (L.argTy R i))
    (hNh : ∀ k ∈ L.holdAll R,
      N (Inox.Lowered.kindTy L.srt (L.instTargs R) k) ∧
        ∀ v, HasE O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) k) v → contains_function v = false)
    (hPl : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = false →
      (∀ v, HasE O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) k) v → Plain v) ∨
        (∀ v, HasE O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) k) v → contains_function v = false) ∧
          N (Inox.Lowered.kindTy L.srt (L.instTargs R) k))
    (hCR : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = true → ∀ g' ∈ L.resCodes R k, ∀ x,
      TCV O R.program (erase (L.dTy R g')) x →
      (∀ ts u, erase (L.dTy R g') = .FunctionType ts u → CongruentT O R.program (LinkRep E O R.program) ts u x) →
      (∃ j w vs m r, TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) g j w ∧ Has (L.sig R).kinds (quotVals E O R L es F) (.tuple ks) (.TupleV vs) ∧
        fapply noGraph O R.program m w vs = .Ok r ∧ ValPart r x) →
      FnVal E O R L F g' x)
    (hcon : ConstructsTyped (linkSrc E O R F) O R.program (L.ctorKinds R)
      (typedInsts R L es).contains
      (fun c => (L.sig R).builds c = true ∨ ∃ f, sort_equality R.program c = some f))
    (hTc : ∀ g, L.totalDisp R g = true → L.clsDisp R g = false)
    (hTot : ∀ g ts u, L.totalDisp R g = true → erase (L.dTy R g) = .FunctionType ts u → ∀ w, FnVal E O R L F g w →
      ∀ us, us.length = ts.length → (∀ p ∈ us.zip ts, ArgTyped O R.program p.2 p.1) →
        ∃ n v, apply O R.program true n w us = .Ok v)
    {vs : List Value} (hSol : InputSolution O R vs) (hI : ∀ v ∈ vs, Within I v)
    (hfv : ∀ x T g v, R.vars.lookup x = some T → isFunArrow T = true → L.ψ.lookup x = some g →
      lookup_var (R.bindsOf vs) x = .Ok v → FunPlain O R (L.dTy R g) v →
      (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase (L.dTy R g)) = true) →
      (R.loose T = true → resFnTy R (L.dTy R g) = true) → CodeTy O R L g v → FnVal E O R L F g v)
    (hfh : ∀ v ∈ vs, ∀ g w, Inox.Quotient.Holds v w → R.takesFns = true → g ∈ L.disps → L.lcTyped R g = true →
      CodeTy O R L g w → FnVal E O R L F g w)
    (hloU : ∀ p ∈ L.υ, R.loose (interpTy R (L.fn p.1) (L.unintTargs p.1)) = false ∧
      (R.total = true ∨ L.θs.lookup p.1 = none))
    (hfu : ∀ f c g i, (f, c) ∈ L.υ → L.ψ.lookup f = some g →
      lookup_interpretation R.interps (L.fn f) (L.unintTargs f) = .Ok i → ∀ w,
      (∀ n vs, fapply noGraph O R.program n (interpClo i) vs = fapply noGraph O R.program n w vs) →
      erase (interpTy R (L.fn f) (L.unintTargs f)) = erase (L.dTy R g) →
      (∀ E, O.has_type R.program (.Env [] E) w (erase (L.dTy R g)) = true) → CodeTy O R L g w →
      FnVal E O R L F g w ∧ F w ∧ F (interpClo i))
    (hurc : urefsDispCheck R L = true)
    (hur : ∀ m xs y pred, (m, xs, y, pred) ∈ L.ur → ∀ n c g ts u, (n, c) ∈ L.υ → L.ψ.lookup n = some g →
      L.fn m = L.fn n → L.unintTargs m = L.unintTargs n →
      erase (interpTy R (L.fn n) (L.unintTargs n)) = erase (L.dTy R g) →
      (∀ i, lookup_interpretation R.interps (L.fn n) (L.unintTargs n) = .Ok i → F (interpClo i)) →
      erase (L.dTy R g) = .FunctionType ts u →
      L.clsDisp R g = false → L.deadDisp R g = false → ∀ us, TCVL O R.program ts us → us.length = ts.length →
      (∀ p ∈ us.zip ts, ArgTyped O R.program p.2 p.1) → ∀ k v,
        unintEvalAt (linkSrc E O R F) O R.program k (L.fn n) (L.unintTargs n) us = .Ok v →
          ∃ bs, bind_all xs us = .Ok bs ∧ Inox.Lowered.RefHolds (linkSrc E O R F) O R.program (.Env [] (.Binding y v :: bs)) pred)
    (hfl : ForLams O R L (quotVals E O R L es F) (FnVal E O R L F))
    (hqc : ClassHyps O R.program (linkProgram R r L) (quotVals E O R L es F) (L.sig R).cmap
        (linkCodes E O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) es.contains
        (L.sig R).eqSorts (L.sig R).clSorts (L.instTargs R) L.srt (quotData (dataOf r) L) (fieldShapes R.program)
        (LinkRep E O R.program) (dataOf r) (foDatas (dataOf r)) →
      CapSame (linkCap E O R F) O R L (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F))
    (hlb : ∀ c ps b g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) → ∀ vs, CapturesOk E O R L F (L.inCtx R c) ps b vs → ∀ ts u,
      erase (L.dTy R g) = .FunctionType ts u →
      FnVal E O R L F g (lamClo ps b [] (vs.map (mapBind (linkCap E O R F)))) →
      ∀ us, us.length = ts.length → (∀ (i : Nat) t a, ts[i]? = some t → us[i]? = some a →
        GoodArg O R.program (LinkRep E O R.program) t a) →
      ∀ n v, fapply noGraph O R.program n (lamClo ps b [] (vs.map (mapBind (linkCap E O R F)))) us = .Ok v →
        BodyReads (linkSrc E O R F) O R.program u ps b (capture (.Env [] vs) (.Lambda ps b)) us v)
    (hcp : ∀ c ps b g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) → ∀ vs, CapturesOk E O R L F (L.inCtx R c) ps b vs → ∀ ts u,
      erase (L.dTy R g) = .FunctionType ts u →
      FnVal E O R L F g (lamClo ps b [] (vs.map (mapBind (linkCap E O R F)))) →
      ∀ us us', Inox.Quotient.ArgsRel O R.program (LinkRep E O R.program) ts us us' →
      ∀ n v, fapply noGraph O R.program n (lamClo ps b [] (vs.map (mapBind (linkCap E O R F)))) us = .Ok v →
        ∃ m w, fapply noGraph O R.program m (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) us' = .Ok w ∧
          Inox.Quotient.ResRel O R.program (LinkRep E O R.program) u v w)
    {Own : Value → Ty → Prop}
    (hOwnS : QuotBase E O R r L Q es F → ∀ x y k v v' T0 p w A, x ∈ R.vars.map Prod.fst →
      L.ctx R x = some (.Variable y, k) → SetPart r y v' T0 p w A → Has (L.sig R).kinds (quotVals E O R L es F) k v →
      VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k v v'
        (linkCT O (linkCd O R.program) R L) →
      ∀ B xs, w = .SetV B xs → ∀ u ∈ xs, Own u A)
    (hdflt : QuotBase E O R r L Q es F → ∀ A, FragTy (dataOf r) A →
      setElTy R r L A = true → ∃ v,
      O.has_type (linkProgram R r L) (.Env [] []) v A = true ∧ HasV (dataOf r) v A ∧ Own v A)
    (hInvS : QuotBase E O R r L Q es F → InvsHold E O R r L es F)
    (hRefS : QuotBase E O R r L Q es F → RefsHold E O R r L es F vs)
    (hUp : QuotBase E O R r L Q es F → ∃ up, UpPairs O R.program (linkProgram R r L) (L.sig R)
      (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
      (linkCT O (linkCd O R.program) R L) up M ∧
      TypFnsUp (baseGraph E O R r L Q es F) O R.program (linkProgram R r L) (L.sig R)
        (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
        (linkCT O (linkCd O R.program) R L) up ∧
      TypFnsUp (linkGraph E O R r L Q es F) O R.program (linkProgram R r L) (L.sig R)
        (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F)
        (linkCT O (linkCd O R.program) R L) up) :
    ∃ vs', let G := linkGraph E O R r L Q es F
      QuotCtx E O R r L Q es F Own vs' ∧ (∀ e ∈ r.equations, AnswerTy G (dataOf r) e ∧
        (Q.ans.contains (sigOf e).name = false → G (sigOf e).name = none)) ∧
      FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r) ∧
      List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      SolutionQ G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' := by
  have hNO := hTW.noOpaque
  replace hTW := hTW.toTypingWF
  -- the equalities of the quotients are not propositions, where the signature takes the values of
  -- their sorts to be equal to themselves, which the laws of the quotient assumption then give
  have hSE := quotAssumption_selfEqs hO hTW hS hEcs hA
  have hchk0 := hchk
  simp only [firstOrderCheck, Bool.and_eq_true, List.all_eq_true] at hchk0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl0, -⟩, hFO⟩, -⟩, hvT0⟩, hnf0⟩, -⟩, -, hsafe, -⟩, -, hlc⟩ := hchk0
  -- the constants of the lambdas are no other functions of the query
  have hlcS : ∀ p ∈ L.lc ++ L.lf, (∀ q ∈ L.φ, q.2 ≠ p.1) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
      (∀ c ∈ L.cs, c.1 ≠ p.1) ∧ (∀ m ∈ L.mg, m.h ≠ p.1 ∧ m.c ≠ p.1) ∧ L.appTy R p.1 = none :=
    fun p hp => by
    obtain ⟨c, ps, b, h⟩ := p
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨-, -, -, hap, -, hmg, hcs, hφ, he, -⟩ := lcCheck_spec ((lamsClosed_spec hlc).1 _ hp).1
      exact ⟨hφ, he, fun c hc h' => hcs c hc h', hmg, hap⟩
    · obtain ⟨-, hap, -, hmg, hcs, hφ, he, -⟩ := lfCheck_spec ((lamsClosed_spec hlc).2.1 _ hp).1
      exact ⟨hφ, he, fun c hc h' => hcs c hc h', hmg, hap⟩
  -- the constants of the lambdas are no functions of the input, and the functions that lambdas are lifted
  -- to return integers
  have hlcF : ∀ p ∈ L.lc, ∀ s ∈ freeSigs r, s.name ≠ p.1 := fun p hp => by
    obtain ⟨c, ps, b, h⟩ := p
    obtain ⟨-, -, -, -, -, -, -, -, -, hfs, -⟩ := lcCheck_spec ((lamsClosed_spec hlc).1 _ hp).1
    exact hfs
  have hlfF : ∀ p ∈ L.lf, ∀ s ∈ freeSigs r, s.name = p.1 → s.ret = .IntegerType := fun p hp s hs he => by
    obtain ⟨c, ps, b, h⟩ := p
    exact ((lfCheck_spec ((lamsClosed_spec hlc).2.1 _ hp).1).1 s hs he).2.2.1
  have hlams : ∀ g, (∀ p ∈ L.lc ++ L.lf, p.1 ≠ g) → (L.sig R).lams g = none := fun g hg => by
    cases h' : (L.sig R).lams g with
    | none => rfl
    | some t =>
      obtain ⟨ps, b, k⟩ := t
      obtain ⟨g', hg', -⟩ := lams_closed hlc h'
      exact absurd rfl (hg _ (mem_lcf hg'))
  have hvT : ∀ p ∈ R.vars, isFoTy p.2 = true ∨ isFunArrow p.2 = true :=
    fun p hp => (Bool.or_eq_true_iff.mp (hvT0 p hp)).imp
    (fun h => (dataVarTy_spec h).1) fun h => by
      simp only [fnVarQ, Bool.and_eq_true] at h; exact h.1.1.1
  -- the dispatchers are those of the variables and those that the certificate states, which are
  -- neither functions of the input nor of the equations
  have hdisp : ∀ g p, (L.sig R).apps g = some p → g ∈ L.disps ∧
      (∀ q ∈ L.φ, q.2 ≠ g) ∧ ∀ e ∈ r.equations, (sigOf e).name ≠ g := by
    intro g p h
    have hl1 := hl0
    unfold linkCheckOn at hl0 hl1
    simp only [Bool.and_eq_true, List.all_eq_true] at hl0 hl1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hψ⟩, hψr⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hl0
    obtain ⟨⟨⟨-, hwac⟩, -⟩, -⟩ := hl1
    refine ⟨Link.apps_disp hFO h, ?_⟩
    rcases Link.apps_firstOrder hFO h with ⟨x, hx⟩ | ⟨x, -, -, -, hf, -⟩ | ⟨T, hx⟩
    · obtain ⟨_, _, -, -, he, hφ, -⟩ := appCheckL_spec (hψ _ hx)
      exact ⟨fun q hq => hφ q hq, he⟩
    · obtain ⟨-, -, -, -, -, -, -, he, hφ, -⟩ := rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
      exact ⟨hφ, he⟩
    · obtain ⟨_, _, -, -, -, -, -, -, -, -, hφ, he, -⟩ := waCheck_spec (hwac _ hx)
      exact ⟨hφ, he⟩
  -- the constants of the uninterpreted functions are no other functions of the query
  obtain ⟨hUck, hψck, happυ⟩ : unintsCheck R r L = true ∧ (∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) ∧
      ∀ p ∈ L.υ, L.appTy R p.2 = none := by
    have hl1 := hl0
    unfold linkCheckOn at hl0 hl1
    simp only [Bool.and_eq_true, List.all_eq_true] at hl0 hl1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hψ⟩, -⟩, hU⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hl0
    obtain ⟨⟨⟨-, hwac⟩, -⟩, -⟩ := hl1
    refine ⟨hU, hψ, fun p hp => ?_⟩
    obtain ⟨-, -, -, -, -, h1, h2, -⟩ := (unintsCheck_spec hU).2 _ _ hp
    exact appTy_none h1 h2 (wa_not_unint hwac hp)
  have hlcυ : ∀ p ∈ L.lc ++ L.lf, ∀ q ∈ L.υ, q.2 ≠ p.1 := fun p hp => by
    obtain ⟨c, ps, b, h⟩ := p
    rcases List.mem_append.mp hp with hp | hp
    · exact (lcCheck_spec ((lamsClosed_spec hlc).1 _ hp).1).2.2.2.2.1
    · exact (lfCheck_spec ((lamsClosed_spec hlc).2.1 _ hp).1).2.2.1
  obtain ⟨bs, hbs, hsol⟩ := final_of_solution hO hEC hRsp hTW (stepGt_sub hO hTW) hft hvT (selfs_refl hO hTW hS hsf hA) hSol
  have hvsT := hSol.1
  have hbe := bindsOf_eq hbs
  have hsrc0 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  let cd : Ty → Value → Int := linkCd O R.program
  let Gs := linkSrc E O R F
  let C : Codes := linkCodes E O R.program cd
  let B : Id → Bool := es.contains
  let Bt : Id → Bool := (typedInsts R L es).contains
  let Cd : Vals := quotVals E O R L es F
  let CT := linkCT O cd R L
  let G : Graph := baseGraph E O R r L Q es F
  let N0 : LK → Value → Prop := linkLows r L
  have hAps : (L.sig R).Applies Gs := applies_classGraph hFc fun ps b e h hF => by
    simp only [Link.sig, hQL, Option.isNone_some, Bool.false_or, List.isEmpty_iff, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    exact hFn ps b e h.1 h.2 hF
  have : G.Unfolds := inferInstanceAs (baseGraph E O R r L Q es F).Unfolds
  simp only [quotLinkCheck, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q0, q1⟩, q2⟩, q3, q3'⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩, ⟨q11, q11w⟩⟩, ⟨q12, q15⟩, qFF⟩, q13⟩ := hq
  obtain ⟨q13, ⟨q16, qυ, qsy, qnf⟩, q17, q18, q19, q20, q21, q22, q23, qHold, qEls⟩ := q13
  have hLem : ∀ f, (L.sig R).lemmas f = none := fun f => by
    show (if R.propAsm then (L.lem.lookup f).bind _ else none) = none
    rw [List.isEmpty_iff.mp q22]; split <;> rfl
  simp only [mergesApart, mergeFree, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at q18
  have hmgc := firstOrder_merges hchk
  simp only [lamsApart, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at q16
  simp only [unintsApart, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at qυ
  simp only [constsApart, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    bne_iff_ne, ne_eq] at q17
  -- the typing symbols of the link are apart from its other functions
  obtain ⟨hsyN, hsyA, hsyC⟩ : (L.typSyms.map (·.2.2.1)).Nodup ∧ (L.typSyms.map (·.2.2.2)).Nodup ∧
      ∀ e ∈ L.typSyms, mapFreeD (dataOf r) (mapFreeNames (dataOf r)) = true ∧
        symFree R r L Q e.2.2.1 = true ∧ symArgTy (qdOf R r L) 100 e.2.2.2 = true ∧
        mapFreeIn (mapFreeNames (dataOf r)) e.2.2.2 = true ∧ ∀ s ∈ freeSigs r, s.name = e.2.2.1 →
          s.params.map Prod.snd = [e.2.2.2] ∧ s.ret = .BooleanType := by
    simp only [symsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at qsy
    rcases qsy with h | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    · rw [h]; exact ⟨List.nodup_nil, List.nodup_nil, fun _ h => by cases h⟩
    · refine ⟨h1, distinctTys_nodup h2, fun e he => ?_⟩
      obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h3 e he
      refine ⟨h0, a1, a2, a3, fun s hs hn => ?_⟩
      obtain ⟨b1, b2⟩ := (a4 s hs).resolve_left (fun h => h hn)
      exact ⟨tysEqB_eq b1, by simpa using tysEqB_eq b2⟩
  simp only [symFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    bne_iff_ne, ne_eq] at hsyC
  -- the functions of failures are apart from the others
  have hnfnd : (L.nf.map Prod.fst).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true := by
    unfold linkCheckOn at hl0
    simp only [Bool.and_eq_true] at hl0
    obtain ⟨⟨-, -, h⟩, -⟩ := hl0
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2.2.1
  have hnfC : ∀ p ∈ L.nf, symFree R r L Q p.1 = true ∧ ((L.sig R).apps p.2).isSome = true ∧
      (∀ e ∈ L.typSyms, e.2.2.1 ≠ p.1) ∧ p.1 ∉ typingSyms r L ∧
      mapFreeD (dataOf r) (mapFreeNames (dataOf r)) = true ∧
      ∀ s ∈ freeSigs r, s.name = p.1 → ∀ T ∈ s.params.map Prod.snd, mapFreeIn (mapFreeNames (dataOf r)) T = true := by
    intro p hp
    simp only [failsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at qnf
    rcases qnf with h | ⟨h0, h⟩
    · rw [h] at hp; cases hp
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h p hp
    refine ⟨h1, h2, h3, h4, h0, fun s hs hn T hT => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hT
    exact (h5 s hs).resolve_left (fun h => h hn) x hx
  simp only [symFree, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    bne_iff_ne, ne_eq] at hnfC
  simp only [dispatchOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at q13
  obtain ⟨q13, q14⟩ := q13
  simp only [List.all_eq_true] at q5 q6 q7 q8 q9 q10
  unfold boolRepsB at q4
  simp only [List.all_eq_true] at q4
  have hRQ : ReadsQuots R.program (L.sig R) Q := by
    refine ⟨by simp [Link.sig, hQL], fun c => ?_, fun f => by simp [Link.sig, hQL],
      fun c θ => by simp [Link.sig, hQL], fun f s => by simp [Link.sig, hQL],
      fun f s => by simp [Link.sig, hQL]⟩
    simp only [Link.sig, hQL, Option.isSome_some, Bool.true_and]
    rfl
  have hC : Ctors R.program (linkProgram R r L) (L.sig R) := by
    simp only [firstOrderCheck, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
    unfold linkCheckOn at hl
    simp only [Bool.and_eq_true, List.all_eq_true] at hl
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hctors⟩, hκ⟩, hσ⟩,
      hfk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hwl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, htdc⟩ := hl
    exact ctors_link (quotF_of hRQ q2) rfl hctors
      (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq)) hσ hfk (fun t ht => (htdc t ht).1) (wrapLinkCheck.keys hwl)
  have hTab := quotTab_in R L
  have hkeys : ∀ c tps s ks, (L.sig R).kinds c tps = some (s, ks) → es.contains s = true →
      keysIns (L.sig R).eqSorts ks = true := fun c tps s ks h hs => by
    simp only [quotKeysB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at q19
    exact (q19 _ (hTab _ _ _ _ h)).resolve_left fun h' => by rw [hs] at h'; cases h'
  have hQ : QuotKinds R.program (L.ctorKinds R) B (L.instTargs R) L.srt := quotKinds_of_check hTab q3
  have hK : KindTys R.program (L.ctorKinds R) B (L.instTargs R) L.srt :=
    kindTys_of_check hTab (fun s h => List.contains_iff_mem.mp h) q3
  have hQt : QuotKinds R.program (L.ctorKinds R) Bt (L.instTargs R) L.srt := quotKinds_of_check hTab q3'
  have hKt : KindTys R.program (L.ctorKinds R) Bt (L.instTargs R) L.srt :=
    kindTys_of_check hTab (fun s h => List.contains_iff_mem.mp h) q3'
  have hBt : ∀ s, Bt s = true → B s = true := fun _ h => typedInsts_sub h
  -- the compared datatypes of `es`, whose quotients have equivalences that give Booleans
  let Eb : Id → Bool := comparedSorts B (L.sig R).clSorts
  have hEb : ∀ {s}, Eb s = true → B s = true ∧ (L.sig R).clSorts s = true := fun h => by
    simpa only [Eb, comparedSorts, Bool.and_eq_true] using h
  have hrb : ∀ {c f s : Id} {θ : List Ty} {ks : List LK}, sort_equality R.program c = some f →
      L.ctorKinds R c θ = some (s, ks) → B s = true → ks.all (repKind Eb) = true ∧
        ((L.sig R).clSorts s = true → R.props.contains f = false) := by
    intro c f s θ ks hf h hs
    have hs' : es.contains s = true := hs
    have := q4 _ (hTab _ _ _ _ h)
    simp only [hs', Bool.not_true, Bool.false_or, hf, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at this
    exact ⟨this.1, fun hc => this.2.resolve_left (by rw [hc]; decide)⟩
  have hrb2 : ∀ {c s : Id} {θ : List Ty} {ks : List LK}, sort_equality R.program c = none →
      L.ctorKinds R c θ = some (s, ks) → B s = true → (L.sig R).clSorts s = true →
        ks.all (repKind Eb) = true := by
    intro c s θ ks hf h hs hc
    have hs' : es.contains s = true := hs
    have := q4 _ (hTab _ _ _ _ h)
    simp only [hs', Bool.not_true, Bool.false_or, hf, hc] at this
    simpa using this
  have hBb : BaseOk (L.ctorKinds R) Eb (L.instTargs R) := fun c s tps ks h hs => by
    refine ⟨?_, (hQ.eqOk _ _ _ _ h (hEb hs).1).2⟩
    cases hf : sort_equality R.program c with
    | some f => exact (hrb hf h (hEb hs).1).1
    | none => exact hrb2 hf h (hEb hs).1 (hEb hs).2
  have hKb : KindTys R.program (L.ctorKinds R) Eb (L.instTargs R) L.srt :=
    ⟨fun h hs => hK.fields h (hEb hs).1, fun h hs => hK.tags h (hEb hs).1, fun hs hc => hK.all (hEb hs).1 hc⟩
  have hcmpb : ∀ s, Eb s = true → cmpT E false (.ADTType (L.srt s) (L.instTargs R s)) = true :=
    fun s hs => hcmp s (hEb hs).1
  have hrbk : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality R.program c = some f →
      L.ctorKinds R c tps = some (s, [k]) → B s = true → repKind Eb k = true := fun hf h hs => by
    simpa using (hrb hf h hs).1
  have hPr : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality R.program c = some f →
      L.ctorKinds R c tps = some (s, ks) → ((L.sig R).clSorts s = true ∨ Eb s = true) →
        ¬ R.props.contains f = true := fun {c f s tps ks} hf h hs => by
    have hc : (L.sig R).clSorts s = true := hs.elim id fun h => (hEb h).2
    intro hp
    rw [(hrb hf h (hQ.quot hf h)).2 hc] at hp
    cases hp
  have hBE : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality R.program c = some f →
      L.ctorKinds R c tps = some (s, [k]) → clK (L.sig R).eqSorts (L.sig R).clSorts k = true :=
    fun hf h => repKind_clK (fun _ h => (hEb h).2) (by simpa [keysIns] using hkeys _ _ _ _ h (hQ.quot hf h))
      (hrbk hf h (hQ.quot hf h))
  have hbr : ∀ {c f s : Id} {tps : List Ty} {ks : List LK} {x : Value}, sort_equality R.program c = some f →
      L.ctorKinds R c tps = some (s, ks) → Eb s = true → LinkRep E O R.program f tps x →
        Inox.Quotient.BoolRep O R.program (LinkRep E O R.program) f tps x :=
    fun hf hk hs hx => hA.boolRep hf (hPr hf hk (.inr hs)) hx
  have hrepK := repKinds_typed (Cd := quotVals E O R L es F) hTW hO hQt hKt hQ hK (fun _ => .rfl) (fun _ h => h) hS hcmp
    hBb hKb hcmpb hrbk hbr
  obtain ⟨hheld, hri⟩ : heldOk R.funs R.ctors R.sorts = true ∧ readInvsOk R.funs R.ctors R.sorts = true := by
    simp only [firstOrderCheck, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
    unfold linkCheckOn at hl
    simp only [Bool.and_eq_true] at hl
    simpa [hQL] using hl.1.2.1
  have hHG : HeldOn Gs R.funs R.ctors R.sorts := heldOn_classGraph' fun f hf => ⟨by
    have := q5 f (List.contains_iff_mem.mp hf)
    rw [Inox.Quotient.readB_eq, Option.isNone_iff_eq_none] at this
    exact this, rfl⟩
  have hcl : ∀ {g : Id} {v : Value}, FnVal E O R L F g v → ∃ ps b env, v = .ClosureV ps b env :=
    fun h => codeTy_clo h.1
  have hrd : ∀ f, readFn R.program f = none → Gs f = none := fun f h => by
    simp [Gs, classGraph, readGraph, resultGraph, h]
  have hno0 : ∀ g, (Q.abs.any (·.2.2 == g)) = false →
      G g = appsBy Gs O R.program (L.sig R) C Cd CT N0 (lamsBy (freeTyped r) CT (L.sig R) C Cd Gs O R.program (Inox.Lowered.constsBy L.cs (mergesBy L.mg (unintsBy (linkCd O R.program) R L (linkSyms E O R r L es F))))) g := fun g h =>
    quotGraph_none fun e he h' => by
      have := List.any_eq_false.mp h e he
      simp [h'] at this
  have hno : ∀ g, (Q.abs.any (·.2.2 == g)) = false → (L.sig R).apps g = none → (∀ p ∈ L.lc ++ L.lf, p.1 ≠ g) →
      (∀ c ∈ L.cs, c.1 ≠ g) → (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) → (∀ p ∈ L.υ, p.2 ≠ g) →
      (∀ e ∈ L.typSyms, e.2.2.1 ≠ g) → (∀ p ∈ L.nf, p.1 ≠ g) → G g = none :=
    fun g h h' h'' hc hm hu hs hf => (((hno0 g h).trans (appsBy_none h')).trans (lamsBy_none (hlams g h''))).trans
      ((Inox.Lowered.constsBy_none hc).trans ((mergesBy_none hm).trans ((unintsBy_none hu).trans ((failsBy_none hf).trans (typSymsBy_none hs)))))
  -- the graph answers the typing symbols of the link
  have hGsy : ∀ T k g A, (T, k, g, A) ∈ L.typSyms → G g = some (symG O R.program (L.sig R) C Cd CT T k) :=
    fun T k g A hm => by
      obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨a1, -⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, -⟩, -⟩, -⟩ := hsyC _ hm
      exact (((hno0 g a1).trans (appsBy_none a2)).trans (lamsBy_none (hlams g a3))).trans
        ((Inox.Lowered.constsBy_none a4).trans ((mergesBy_none a5).trans ((unintsBy_none a6).trans
          ((failsBy_none fun p hp => Ne.symm (fun h => (hnfC p hp).2.2.1 _ hm h)).trans (typSymsBy_mem hsyN hm)))))
  -- the graph answers the functions of failures
  have hGnf0 : ∀ p ∈ L.nf, ∃ ks k, (L.sig R).apps p.2 = some (ks, k) ∧
      G p.1 = some fun vs => .Ok (.BoolV
        (open Classical in decide ¬ ∃ a, appBy Gs O R.program (L.sig R) C Cd CT N0 p.2 ks k vs = .Ok a)) :=
    fun p hm => by
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, -⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, -⟩, -⟩, hg, -, -, -⟩ := hnfC p hm
      obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.mp hg
      exact ⟨ks, k, hk, (((hno0 p.1 a1).trans (appsBy_none a2)).trans (lamsBy_none (hlams p.1 a3))).trans
        ((Inox.Lowered.constsBy_none a4).trans ((mergesBy_none a5).trans ((unintsBy_none a6).trans
          (failsBy_mem hnfnd.1 hm (appsBy_app hk)))))⟩
  have hSyB : SymsOk G O R.program (L.sig R) C Cd CT (qdOf R r L) := ⟨fun e he => (hsyC e he).2.2.1, hsyA, hGsy⟩
  have hapφ : ∀ q ∈ L.φ, (L.sig R).apps q.2 = none := fun q hq => by
    cases h' : (L.sig R).apps q.2 with
    | none => rfl
    | some p => exact ((hdisp _ p h').2.1 q hq rfl).elim
  have hapE : ∀ e ∈ r.equations, (L.sig R).apps (sigOf e).name = none := fun e he => by
    cases h' : (L.sig R).apps (sigOf e).name with
    | none => rfl
    | some p => exact ((hdisp _ p h').2.2 e he rfl).elim
  have hfn : ∀ f o g ks k, (L.sig R).funs f o = some (g, ks, k) →
      Gs f = none ∧ G g = none := fun f o g ks k h => by
    obtain ⟨n, hn, hm⟩ := funs_name h
    have := q8 _ hm
    simp only [(nameAt_spec hn).1, Inox.Quotient.readB_eq, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at this
    exact ⟨hrd _ this.1, hno _ this.2 (hapφ _ hm) (fun p hp => Ne.symm ((hlcS p hp).1 _ hm))
      (fun c hc h' => (q17 c hc).1.2 _ hm h'.symm) (fun m hm' =>
        let h := (mergeCheck_spec (hmgc m hm')).2.2.2.2.2.2.2.2.1 _ hm
        ⟨Ne.symm h.1, Ne.symm h.2⟩)
      (fun p hp => Ne.symm (((unintsCheck_spec hUck).2 _ _ hp).2.2.2.2.1 _ hm))
      (fun e he h' => (hsyC e he).2.1.1.2 _ hm h'.symm) fun p hp h' => (hnfC p hp).1.1.2 _ hm h'.symm⟩
  -- the constructors whose class functions get stuck are those of `Quots.part`
  have hpart : ∀ {c g s : Id} {θ : List Ty} {k : LK}, (L.sig R).absf c θ = some (g, s, k) →
      (L.sig R).partInv c = true → Q.part.contains c = true ∧ L.ctorKinds R c θ = some (s, [k]) :=
    fun {c g s θ k} h hp => by
    refine ⟨by simpa only [Link.sig, hQL, Option.any_some] using hp, ?_⟩
    simp only [Link.sig, hQL, Quots.absf] at h
    split at h
    · next hk =>
      obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp h
      cases e; exact hk
    · cases h
  have hsig : QuotSig (O := O) Gs G R.program (linkProgram R r L) (L.sig R) C Cd CT B
      (linkCh E O R F) N0 := by
    refine quotSig_of hTab hRQ q1 (fun f sel h => ?_)
      (fun sel h => by simp [Gs, classGraph, readGraph, h]) (fun f ps b h => ?_) (fun c x _ => ?_)
      (fun f o g ks k hs h h' => ?_) (fun c θ s ks h _ => ?_) hkeys
      (fun f θ => by simp [Link.sig, hQL])
      (fun c θ g s k h hp x y x' hx hy hvx hvy => by
        obtain ⟨hp, hk⟩ := hpart h hp
        exact part_inj q23 hC.ctorInj (fun c hc tps vs => by
          simp only [linkCodes_of_eq hHQ]
          exact chosenRep_own hc tps vs) hp hk hx hy hvx hvy)
      (fun c θ g s k h hp => by
        obtain ⟨hp, hk⟩ := hpart h hp
        exact partOk_typed q23 hO hTW hheld hHG hri hRI (fun _ h => h) hp hk)
    · simp [Gs, classGraph, readGraph, h]
    · refine hrd f ?_
      simp only [Link.sig, hQL, Option.any_some] at h
      split at h
      · cases h
      next hnr =>
      split at h
      · next f0 tps ps0 _ _ b0 hl =>
        have := q6 _ (lookup_fun_mem hl)
        split at h
        · next he =>
          subst he
          simp only [Inox.Quotient.readB_eq, Bool.or_eq_true, Option.isNone_iff_eq_none] at this
          exact this.resolve_right hnr
        · cases h
      · cases h
    · intro fns cs ss is eqm ft c0 s fs s0 tps i eq hP _ hl
      refine hrd i ?_
      cases hP
      have := q7 _ (Inox.Simplified.lookup_sort_mem hl)
      simpa [Inox.Quotient.readB_eq] using this
    · rw [(hfn _ _ _ _ _ h).1] at h'
      cases h'
    · simp only [Link.sig, Link.ctorKinds] at h
      split at h
      · next hc =>
        split at h
        · next hi =>
          simp only [Bool.and_eq_true] at hi
          obtain ⟨c', hk⟩ := Option.isSome_iff_exists.mp hi.1.1
          exact ⟨c', by simp only [Link.sig, Link.ctorAt, hc]; exact hk⟩
        · cases h
      · cases h
  have hLow : LowersTo (L.sig R).cmap Cd C CT B N0 (PartsOk (dataOf r) (quotData (dataOf r) L)) :=
    lowersTo_typed (kindData_of hTab q11) (dataOk_of_check hsrc.1.1.1.1) (link_kindsFn L R) hsig.ctors
      hC.ctorInj
  have hCrep : C.rep = chosenRep O R.program (fieldShapes R.program) (LinkRep E O R.program) := by
    simp only [C, linkCodes_of_eq hHQ]; rfl
  have hReps : Inox.Lowered.RepsOk O R.program (linkProgram R r L) (L.ctorKinds R) Cd C.rep := by
    rw [hCrep]
    exact Inox.Lowered.repsOk_chosen (Cd := Cd) hO hQ hrepK hA.laws hA.equal hC.noEq hcl
  -- the checks of the calls of the invariants, apart from the quotients
  have hq20 : ∀ q ∈ L.φ, ((L.sig R).invFuns (L.fn q.1) (L.θs.lookup q.1)).isNone = true ∨
      L.invFunOk R r q.1 = true := fun q hq => by
    have := List.all_eq_true.mp q20 q hq
    simpa only [Bool.or_eq_true] using this
  have hIk : ∀ f o g ks k, (L.sig R).invFuns f o = some (g, ks, k) →
      funCheck (L.sig R).invB R (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L))
        f o g ks k = true ∧ Q.ans.contains g = false := fun f o g ks k hf => by
    obtain ⟨n, hn, hm⟩ := funs_name (invFuns_funs hf)
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    rcases hq20 _ hm with h | h
    · simp only [hfn, hθ, hf, Option.isNone_some] at h; cases h
    · simp only [Link.invFunOk, hfn, hθ, hf, hQL, Option.any_some, Bool.and_eq_true,
        Bool.not_eq_true'] at h
      exact h
  have hSel0 : (L.sig R).Selects Gs := selects_classGraph hC hRQ.quots
  have hFi : Funs Gs O R.program (linkProgram R r L) (L.sig R).invB := by
    intro f o g ks k hf
    exact fun _ => funCheck_sound hO hRsp hTW.toAnswered (hIk f o g ks k hf).1
      (fun h => absurd (hRQ.hasQuots.symm.trans h) (by simp)) (srcGraph_call_none E O R F)
  have hFO : L.firstOrder = true := by
    have h := hchk
    simp only [firstOrderCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.2
  have hIS : ∀ {G1 : Graph} [G1.Reads] [G1.Unfolds],
      (∀ g, Q.ans.contains g = false → G1 g = G g) →
      InvSound Gs G1 O R.program (linkProgram R r L) (L.sig R) C Cd CT := fun hG1 =>
    inv_sound hO hTW hFi hC hsig.inv (fun c h tps vs => by rw [hCrep]; exact chosenRep_own (hsig.quots c h) tps vs)
      hReps (quots_sameSort hRQ.quots)
      (fun f o x hf => by obtain ⟨g, ks, k⟩ := x; exact (hfn f o g ks k (invFuns_funs hf)).1)
      (fun f o g ks k hf => (hG1 g (hIk f o g ks k hf).2).trans (hfn f o g ks k (invFuns_funs hf)).2)
      (fun h => by
        simp only [partialFns, InputRead.program]
        cases ht : R.total <;> simp [Link.sig, ht] at h ⊢)
      (.inr fun _ => .rfl)
  have hIn : InputOn Gs G O R.program (linkProgram R r L) (L.sig R) C Cd CT cd :=
    inputOn_quotients linkCh_agrees hO hTW hheld rfl rfl hRQ.hasQuots (invsOn_of_read hO hTW hheld hri hHQ hHG hRI) (fun f hf => ⟨by
        have := q5 f (List.contains_iff_mem.mp hf)
        rw [Inox.Quotient.readB_eq, Option.isNone_iff_eq_none] at this
        exact this, rfl⟩)
      hHQ hC hQt hKt hQ hK hBE hPr (by simp [Link.sig, hQL]) hBb hKb hcmpb hrbk hcl hS hcmp hA
      (hcon.mono fun c hc => by
        rcases hc with hc | ⟨tps, ⟨g, s, k⟩, h⟩
        · exact .inl hc
        · exact .inr (hsig.abs c tps g s k h).1) hsig hLow
      (fun _ _ => ⟨trivial, fun _ h => by simp [wrapsIn] at h⟩)
      (hIS fun _ _ => rfl) hLem (fun _ h _ => by
        rw [show (L.sig R).holdsP _ = (L.quots.isNone && _) from rfl, hQL] at h; cases h)
      (fun _ => by simp [Link.sig, hQL]) (fun _ => rfl)
  have hflat : C.flat = codesT O R.program cd := by
    simp only [C, Codes.flat, linkCodes_of_eq hHQ]
    rfl
  have hdq : ∀ {g ks k}, (L.sig R).apps g = some (ks, k) → (Q.abs.any (·.2.2 == g)) = false ∧
      dispAt R r L es g ks k = true := fun {g ks k} hg => by
    have h := q13 _ (hdisp _ _ hg).1
    simp only [hg] at h
    exact h
  have hdp : ∀ {g ks k}, (L.sig R).apps g = some (ks, k) → PartsOk (dataOf r) (quotData (dataOf r) L) k ∧
      (wrapsIn k).all (tauWrap L) = true := fun {g ks k} hg => by
    have h := (hdq hg).2
    simp only [dispAt, Bool.and_eq_true] at h
    exact ⟨partsOk_of_frag (fragTy_of_kind (foData_of_check hsrc.1.1.1.1) h.2.1.1) (wrapsOk_of h.2.1.2), h.2.2⟩
  have hdc : ∀ {g ks k}, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = true → clsLKs (L.clsSorts R) ks = true ∧
      (clsLK (L.clsSorts R) k = true ∨ L.mixRes R k = true ∧ ((L.clTyped R g = true ∧ L.typedArgs R ks = true ∨ L.holdTyped R = true) ∧
        holdLowB R r L = true) ∧ holdKB R L es k = true) ∧ erase (L.dTy R g) = .FunctionType (clsTys (L.fnTys R) (L.clsTyD R) ks)
        (clsTy (L.fnTys R) (L.clsTyD R) k) ∧
      (L.codeRes R k = true → ∀ i ∈ ks, i = .int ∨ i = .bool ∨ ∃ g ts u, i = .code g ∧
        L.fnTys R g = .FunctionType ts u) :=
    fun {g ks k} hg hc => by
    have h := (hdq hg).2
    simp only [dispAt, hc, ite_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.1.1.1, h.1.1.1.2, clsTyB_spec h.1.1.2, fun hci i hi => ?_⟩
    rcases h.1.2 with h' | h'
    · rw [hci] at h'; cases h'
    · exact clsArgOk_spec (List.all_eq_true.mp h' i hi)
  have hdk : ∀ {g ks k}, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = false → (L.deadDisp R g = false →
      ks.all (dispArgOk R L es) = true) ∧ repKind Bt k = true ∧ setTags L.srt (L.instTargs R) k = true ∧
        (∃ ts, erase (L.dTy R g) = .FunctionType ts (Inox.Lowered.kindTy L.srt (L.instTargs R) k) ∧
          (L.deadDisp R g = false → ts = ks.map (L.argTy R))) ∧
        keysIn (L.sig R).eqSorts k = true ∧ repKind (comparedSorts Bt (L.sig R).clSorts) k = true := by
    intro g ks k hg hc
    have h := (hdq hg).2
    simp only [dispAt, hc, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hd, h3⟩, h7⟩, h5⟩, hm2⟩, -⟩ := h
    have h5 := dispTyB_spec h5
    have hle : ∀ s, comparedSorts Bt (L.sig R).clSorts s = true → Bt s = true := fun s h => by
      simp only [comparedSorts, Bool.and_eq_true] at h; exact h.1
    refine ⟨fun hn => ?_, repKind_le hle h3, h7, h5, hm2, h3⟩
    simpa only [hn, Bool.false_or] using hd
  -- the dispatchers that `Link.deadDisp` keeps take no codes
  have hdead : ∀ g j w, L.deadDisp R g = true → ¬ TakesCode CT C Cd g j w := fun g j w hd hj =>
    deadDisp_spec hFc hFn hd hj.1.1 hj.1.2.1
  -- the values of the kinds over the compared typed datatypes have shapes of Boolean equivalences
  have hBbt : BaseOk (L.ctorKinds R) (comparedSorts Bt (L.sig R).clSorts) (L.instTargs R) :=
    fun c s tps ks h hs => by
      simp only [comparedSorts, Bool.and_eq_true] at hs
      have hb : Eb s = true := by simp [Eb, comparedSorts, hBt s hs.1, hs.2]
      refine ⟨?_, (hQt.eqOk _ _ _ _ h hs.1).2⟩
      exact List.all_eq_true.mpr fun i hi => repKind_and
        (List.all_eq_true.mp (hQt.eqOk _ _ _ _ h hs.1).1 i hi)
        (repKind_le (fun s h => (hEb h).2) (List.all_eq_true.mp (hBb _ _ _ _ h hb).1 i hi))
  have hKbt : KindTys R.program (L.ctorKinds R) (comparedSorts Bt (L.sig R).clSorts) (L.instTargs R) L.srt :=
    have hle : ∀ {s}, comparedSorts Bt (L.sig R).clSorts s = true → Bt s = true := fun h => by
      simp only [comparedSorts, Bool.and_eq_true] at h; exact h.1
    ⟨fun h hs => hKt.fields h (hle hs), fun h hs => hKt.tags h (hle hs), fun hs hc => hKt.all (hle hs) hc⟩
  have hBK : Inox.Lowered.BoolKinds O R.program (L.ctorKinds R) Cd Bt (L.sig R).clSorts
      (comparedSorts Bt (L.sig R).clSorts) (L.instTargs R) L.srt (fieldShapes R.program) (LinkRep E O R.program) :=
    ⟨fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h; exact h.1,
      fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h; exact h.2, fun {k v} hk h => by
      rw [← Inox.Lowered.shapeT_kindTy hk]
      exact hasS_of_has hQt hKt hBbt hKbt (fun v h => h) hS
        (fun s hs => hcmp s (hBt s (by simp only [comparedSorts, Bool.and_eq_true] at hs; exact hs.1)))
        (fun hf hc hs hx => hbr hf hc (by
          simp only [comparedSorts, Bool.and_eq_true] at hs; simp [Eb, comparedSorts, hBt _ hs.1, hs.2]) hx) h hk⟩
  have hAt : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = false → ∀ j w, TakesCode CT C Cd g j w →
      FnAt O R.program (LinkRep E O R.program) cd F (L.dTy R g) (ks.map (L.argTy R))
        (Inox.Lowered.kindTy L.srt (L.instTargs R) k) j w := fun g ks k hg hcg j w hj => by
    obtain ⟨ts, h5, hts⟩ := (hdk hg hcg).2.2.2.1
    cases hdd : L.deadDisp R g with
    | true => exact (hdead g j w hdd hj).elim
    | false =>
    rw [hts hdd] at h5
    obtain ⟨h1, h2, h3⟩ := hj.1
    exact fnAt_link (linkCodes_code cd) hj h5 (h5 ▸ codeTy_val h1) h2 (h3 _ _ h5).1 (h3 _ _ h5).2
  have hjf : L.jf = [] := by
    have h := hFO
    simp only [Link.firstOrder, Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.2.2.1
  have hC0 : C.code = (codesT O R.program cd).code := linkCodes_code cd
  -- the function values of the dispatchers have codes, which are of their classes
  have hcodeEx : ∀ g v, Cd.code g v → ∃ j, Inox.Lowered.Own.CodeR (codesAt CT g C) v (.IntV j) := fun g v hv => by
    obtain ⟨ps, b, e, rfl⟩ := hFc _ hv.2.1
    obtain ⟨B, hB, hb⟩ := codesT_code (O := O) (P := R.program) cd (L.dTy R g) (.ClosureV ps b e)
    obtain ⟨B', hB', hb'⟩ := codesAt_mk (CT := CT) (h := g) (C := C)
      (show C.code _ = _ by rw [hC0]; exact hB) hb (linkCT_ct rfl _)
    exact ⟨_, .mk hB' hb'⟩
  have hcodeS : ∀ g a b v', Has (L.sig R).kinds Cd (.code g) a → Has (L.sig R).kinds Cd (.code g) b →
      VK (L.sig R).cmap C (.code g) a v' CT → VK (L.sig R).cmap C (.code g) b v' CT →
      CSame O R.program (erase (L.dTy R g)) a b := fun g a b v' ha hb h1 h2 => by
    cases ha with | code ha =>
    cases hb with | code hb =>
    obtain ⟨_, _, _, j, B, rfl, rfl, hj, hbB⟩ := vk_code_clo h1
    obtain ⟨_, _, _, j', B', rfl, e, hj', hbB'⟩ := vk_code_clo h2
    cases e
    exact TypedCodeOf.csame (classCd_link hO.toSoundRest).1
      ⟨codeOf_codesAt (B := B) (by simpa only [codesAt, hC0] using hj) hbB, codeTy_val ha.1⟩
      ⟨codeOf_codesAt (B := B') (by simpa only [codesAt, hC0] using hj') hbB', codeTy_val hb.1⟩
  have hcodeV : ∀ g a b v', Has (L.sig R).kinds Cd (.code g) a → Has (L.sig R).kinds Cd (.code g) b →
      CSame O R.program (erase (L.dTy R g)) a b →
      VK (L.sig R).cmap C (.code g) a v' CT → VK (L.sig R).cmap C (.code g) b v' CT :=
    fun g a b v' ha hb hs h1 => by
    cases hb with | code hb =>
    obtain ⟨ps, bd, e, j, B, rfl, rfl, hj, hbB⟩ := vk_code_clo h1
    obtain ⟨ps', bd', e', rfl⟩ := hFc _ hb.2.1
    have hct := (codesAt_inv hj hbB).2
    simp only [CT, linkCT, decide_eq_true_eq] at hct
    rcases hct with ⟨T, hT, hcd⟩ | ⟨hjf', -⟩
    · have e2 : cd T (.ClosureV ps' bd' e') = j := by
        rw [← hcd]
        show chainCodeT O R.program (erase T) _ = chainCodeT O R.program (erase T) _
        rw [hT]
        exact (chainCodeT_eq hs).symm
      obtain ⟨B2, hB2, hb2⟩ := codesT_code (O := O) (P := R.program) cd T (.ClosureV ps' bd' e')
      rw [e2] at hB2
      obtain ⟨B3, hB3, hb3⟩ := codesAt_mk (CT := CT) (h := g) (C := C)
        (show C.code _ = _ by rw [hC0]; exact hB2) hb2 (by rw [← e2]; exact linkCT_ct hT _)
      exact .mk hB3 hb3
    · simp [Link.jfTy, hjf] at hjf'
  -- a function value has one code at a dispatcher, that of its class
  have hcodeU : ∀ g v v' w', VK (L.sig R).cmap C (.code g) v v' CT → VK (L.sig R).cmap C (.code g) v w' CT →
      v' = w' := fun g v v' w' h1 h2 => by
    have hj : ∀ {j : Int} {B : Value → Prop}, codesAt CT g C j = some B → B v →
        j = cd (L.dTy R g) v := fun {j B} hj hb => by
      have hct := (codesAt_inv hj hb).2
      simp only [CT, linkCT, decide_eq_true_eq] at hct
      rcases hct with ⟨T, hT, hcd⟩ | ⟨hjf', -⟩
      · rw [← hcd]
        show chainCodeT O R.program (erase T) _ = chainCodeT O R.program (erase (L.dTy R g)) _
        rw [hT]
      · simp [Link.jfTy, hjf] at hjf'
    obtain ⟨_, _, _, j, B, rfl, rfl, hj1, hb1⟩ := vk_code_clo h1
    obtain ⟨_, _, _, j', B', e, rfl, hj2, hb2⟩ := vk_code_clo h2
    rw [hj hj1 hb1, hj hj2 (e ▸ hb2)]
  -- the datatypes of the kinds of the dispatchers of classes
  have hCD := clsData_link q21 (C := C) (fun c tps vs h => by rw [hCrep]; exact chosenRep_own h tps vs) hC.ctorInj
  obtain ⟨hTyC, hKL⟩ := clsTys_link q21
  -- a construction that the program doesn't compare is of none of the compared instances
  have hCdN : ∀ {c tps s ks vs}, (L.sig R).kinds c tps = some (s, ks) →
      cmpT E false (.ADTType (L.srt s) (L.instTargs R s)) = false → Cd.data (.ADTV c tps vs) := by
    intro c tps s ks vs hk hnc
    show TypedData O R.program (L.sig R).kinds Bt (.ADTV c tps vs)
    intro c' tps' vs' s' ks' e hk' hb
    cases e
    rw [hk] at hk'
    cases hk'
    rw [hcmp s (hBt s hb)] at hnc
    cases hnc
  have hCdD : ∀ c tps s ks vs, (L.sig R).kinds c tps = some (s, ks) → L.clsSorts R s = true →
      Cd.data (.ADTV c tps vs) := by
    intro c tps s ks vs hk hs
    obtain ⟨s'', tps'', hδ, hnc⟩ := hTyC.adt s hs
    simp only [Link.clsTyD, Ty.ADTType.injEq] at hδ
    obtain ⟨rfl, rfl⟩ := hδ
    exact hCdN hk (hEcs ▸ hnc)
  have hHyps : ClassHyps O R.program (linkProgram R r L) Cd (L.sig R).cmap C CT B (L.sig R).eqSorts
      (L.sig R).clSorts (L.instTargs R) L.srt (quotData (dataOf r) L) (fieldShapes R.program)
      (LinkRep E O R.program) (dataOf r) (foDatas (dataOf r)) := {
    sound := hO, kinds := hQ, reps := hrepK, laws := hA.laws, ctors := hsig.ctors, rep := hCrep
    kindsFn := link_kindsFn L R, inj := hC.ctorInj, keys := hkeys
    ok := by
      rw [hCrep]
      exact Inox.Lowered.repsOk_chosen (Cd := Cd) hO hQ hrepK hA.laws hA.equal hC.noEq hcl
    repb := fun c f tps s k hf hc hs => hrbk hf hc hs
    bools := fun {k v} hk h => by
      rw [← Inox.Lowered.shapeT_kindTy hk]
      exact hasS_of_has hQt hKt hBb hKb (fun v h => h) hS hcmpb (fun hf hc hs hx => hbr hf hc hs hx) h hk
    keeps := hIn.src.keeps, congr := hA.equal, data := kindData_of hTab q11
    dataOk := dataOk_of_check hsrc.1.1.1.1, fo := q12, finFree := qFF }
  -- the values of the kinds of `B0` are of the types of the kinds, and go by their equality
  let B0 : LK → Bool := fun k => holdBaseB R L es k && @decide (N (Inox.Lowered.kindTy L.srt (L.instTargs R) k) ∧
    ∀ v, HasE O R.program (Inox.Lowered.kindTy L.srt (L.instTargs R) k) v → contains_function v = false) (Classical.dec _)
  have hB0 : ∀ {k}, B0 k = true → repKind (comparedSorts Bt (L.sig R).clSorts) k = true ∧
      setTags L.srt (L.instTargs R) k = true ∧ keysIn (L.sig R).eqSorts k = true ∧
        N (Inox.Lowered.kindTy L.srt (L.instTargs R) k) := fun {k} h => by
    simp only [B0, holdBaseB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1⟩
  have hB1 : ∀ {k}, B0 k = true → repKind (comparedSorts B (L.sig R).clSorts) k = true := fun h =>
    repKind_le (fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h ⊢; exact ⟨hBt s h.1, h.2⟩) (hB0 h).1
  have hMv : ∀ k, B0 k = true → LowMove (L.sig R).cmap C Cd CT (dataOf r) (foDatas (dataOf r)) k := fun k h =>
    hHyps.lowMove (hB0 h).2.2.1 (hB1 h)
  have hBcmp : ∀ {k}, B0 k = true → cmpT (Inox.Quotient.cmpSorts R.program) false (L.argTy R k) = true := fun {k} h => by
    rw [Link.argTy, dispArgTy_rep (hB0 h).1, ← hEcs]
    exact cmpT_kindTy (fun s hs => hcmp s (hBt s hs)) _ (repKind_le hBK.sub (hB0 h).1)
  have hBself : ∀ {k v}, B0 k = true → Has (L.sig R).kinds Cd k v → TCV O R.program (L.argTy R k) v ∧
      Inox.Quotient.Good O R.program (fieldShapes R.program) (LinkRep E O R.program) (Inox.Quotient.shapeT (L.argTy R k)) v ∧
      contains_function v = false :=
    fun {k v} h hv => by
      obtain ⟨k1, k3, k2, k4⟩ := hB0 h
      have hd : Inox.Quotient.fnFreeT (L.argTy R k) = true := Inox.Quotient.fnFree_of_cmpT (hBcmp h)
      have hac := Inox.Quotient.adtCmp_of_cmpT (hBcmp h)
      obtain ⟨-, a1, a2⟩ := goodArgs (S := L.sig R) (C := C) (CT := CT) (ks := [k]) (N := N) (τc := L.fnTys R)
        (E' := (L.sig R).eqSorts) hO hTW hQt hKt (fun _ => .rfl) (fun _ => .rfl) hS hEcs
        (fun s hs => hcmp s (hBt s hs)) hBK
        (fun i hi => by rw [List.mem_singleton.mp hi]; exact .data k1 k2 k3 k4) (.tupleCons hv .tupleNil)
      obtain ⟨z1, z2⟩ := (a1 (v, _) (.head _)).1 hd hac
      exact ⟨tcv_of_hasE hO hTW hN z1 z2 (by rw [Link.argTy, dispArgTy_rep k1]; exact k4),
        (Inox.Quotient.goodArg_data hd hac).1 (a2 0 _ v rfl rfl), by
          simp only [B0, Bool.and_eq_true, decide_eq_true_eq] at h
          exact h.2.2 v (dispArgTy_rep k1 ▸ z1)⟩
  -- the datatypes that hold function values next to values that are compared
  have hBB : ∀ k ∈ L.holdAll R, holdBaseB R L es k = true → B0 k = true := fun k hk hb => by
    simp only [B0, hb, Bool.true_and, decide_eq_true_eq]
    exact hNh k hk
  have hHD := holdData_link (C := C) (B := B0) qHold
    (fun c tps vs h => by rw [hCrep]; exact chosenRep_own h tps vs) hC.ctorInj hBB
  have hKA : ∀ {g ks k i}, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = false → i ∈ ks → holdKB R L es i = true →
      holdFieldB R.program (L.fnTys R) (L.holdSorts R) B0 i = true := fun {g ks k i} hg hc hi h => by
    simp only [holdKB, Bool.and_eq_true] at h
    exact holdFieldB_bases h.2 fun b hb => hBB b (holdAll_arg (hdisp _ _ hg).1 hg hc hi h.1 hb)
  have hKR : ∀ {g ks k}, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = true → holdKB R L es k = true →
      holdFieldB R.program (L.fnTys R) (L.holdSorts R) B0 k = true := fun {g ks k} hg hc h => by
    simp only [holdKB, Bool.and_eq_true] at h
    exact holdFieldB_bases h.2 fun b hb => hBB b (holdAll_res (hdisp _ _ hg).1 hg hc h.1 hb)
  have hKT : ∀ {k}, holdFieldB R.program (L.fnTys R) (L.holdSorts R) B0 k = true →
      clsTy (L.fnTys R) (L.clsTyD R) k = L.argTy R k := fun h => clsTy_hold (fun _ h => (hB0 h).1) h
  -- the kinds of the arguments of a dispatcher are of values that are compared, or of function values, or of both
  have hAK : ∀ {g ks k}, (L.sig R).apps g = some (ks, k) → L.deadDisp R g = false → L.clsDisp R g = false →
      ∀ i ∈ ks, ArgKind O R.program (L.sig R) C Cd CT (LinkRep E O R.program) (comparedSorts Bt (L.sig R).clSorts)
        (L.sig R).eqSorts (L.instTargs R) L.srt N (L.fnTys R) i := fun {g ks k} hg hdd hcg i hi => by
    have h := List.all_eq_true.mp ((hdk hg hcg).1 hdd) i hi
    simp only [dispArgOk, holdBaseB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · refine .data h1 h3 h2 ?_
      have := hNk g ks k hg hdd hcg i hi
      rw [Link.argTy, dispArgTy_rep h1] at this
      exact this (fnFree_kindTy i) (Inox.Quotient.adtCmp_of_cmpT (hEcs ▸
        cmpT_kindTy (fun s hs => hcmp s (hBt s hs)) _ (repKind_le hBK.sub h1)))
    · split at h
      · next g' =>
        obtain ⟨ts, u, he⟩ : ∃ ts u, erase (L.dTy R g') = .FunctionType ts u := by
          cases he : erase (L.dTy R g') <;> rw [he] at h <;> first | exact ⟨_, _, rfl⟩ | simp [dataT] at h
        exact argKind_fn hNO (linkCodes_code cd) (classCd_link hO.toSoundRest).1 he fun v hv =>
          ⟨he ▸ codeTy_val hv.1, (hv.2.2 _ _ he).1⟩
      · next s _ =>
        have hh := h
        simp only [holdKB, Bool.and_eq_true] at hh
        exact argKind_hold off hHD
          (fun k v hk hv => ⟨(hBself hk hv).1, hBcmp hk, (Inox.Quotient.argRel_data
            (Inox.Quotient.fnFree_of_cmpT (hBcmp hk)) (Inox.Quotient.adtCmp_of_cmpT (hBcmp hk))).2
              ⟨(hBself hk hv).2.1, (hBself hk hv).2.1,
                Inox.Quotient.veq_refl hO hA.laws.bool (hHyps.bools (hB1 hk) hv)⟩⟩)
          (fun g v hv => ⟨(codeTy_val hv.1).1, fun ts u he => (hv.2.2 ts u he).1⟩)
          (fun k a b v' hk ha hb h1 h2 => (Inox.Quotient.argRel_data
            (Inox.Quotient.fnFree_of_cmpT (hBcmp hk)) (Inox.Quotient.adtCmp_of_cmpT (hBcmp hk))).2
              ⟨(hBself hk ha).2.1, (hBself hk hb).2.1,
                (hHyps.veq_low (hB0 hk).2.2.1 (hB1 hk) ha hb h1).2 h2⟩)
          hcodeS hh.1 (hKA hg hcg hi h)
  -- the compared values in results of one class are lowered alike
  have hBvC : ∀ k a b v', B0 k = true → Has (L.sig R).kinds Cd k a → Has (L.sig R).kinds Cd k b →
      CSame O R.program (L.argTy R k) a b → VK (L.sig R).cmap C k a v' CT → VK (L.sig R).cmap C k b v' CT := by
    intro k a b v' hk ha hb hs h1
    have ta := hBself hk ha
    have e := (value_eq_csame off hO hRsp hTW hs ta.1 ta.2.2 ta.2.2).1
      (let ⟨n, h⟩ := Inox.Quotient.veq_refl hO hA.laws.bool (hHyps.bools (hB1 hk) ha); ⟨n, h n (Int.le_refl _)⟩)
    obtain ⟨n, h⟩ := e
    exact (hHyps.veq_low (hB0 hk).2.2.1 (hB1 hk) ha hb h1).1
      ⟨n, fun m hm => (Inox.Bridge.value_eq_mono_all hO hm _ _).ok h⟩
  -- the results of the dispatchers of classes are of their kinds: they are of their types, and those of
  -- function values are congruent and are function values of the dispatchers
  have hres : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = true → ∀ j w, TakesCode CT C Cd g j w →
      ∀ vs m r, Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) → fapply noGraph O R.program m w vs = .Ok r →
        Has (L.sig R).kinds Cd k r := fun g ks k hg hc j w hj vs m r hvs hr => by
    obtain ⟨cks, ck, he, hsc⟩ := hdc hg hc
    have hTw : TCV O R.program (.FunctionType (clsTys (L.fnTys R) (L.clsTyD R) ks)
        (clsTy (L.fnTys R) (L.clsTyD R) k)) w :=
      he ▸ (codeTy_val hj.1.1).1
    have hTa := tcvs_cls (O := O) (Ps := R.program) (τc := L.fnTys R) (T := (L.sig R).kinds) (Cd := Cd) hTyC
      (fun g v hv => (codeTy_val hv.1).1) cks hvs
    have hap := Inox.Truth.fapply_sound_guarded hO hTW hr
    have hTr := apply_tcv hO hTw hTa hap
    have hW : ClsResOk O R.program (LinkRep E O R.program) (clsTy (L.fnTys R) (L.clsTyD R) k) r := by
      cases hci : L.codeRes R k with
      | false =>
        simp only [Link.codeRes, Bool.or_eq_false_iff] at hci
        have ck := ck.resolve_right fun h => by
          have := h.1
          simp only [Link.mixRes, hci.2, Bool.and_false, Bool.false_eq_true] at this
        exact .inl ⟨fnFree_clsTy ck hci.1, adtCmp_clsTy ck hci.1⟩
      | true =>
        right
        obtain ⟨m', r', h1, h2⟩ := (hj.1.2.2 _ _ he).1 vs vs
          (argsRel_scalars (δ := L.clsTyD R) hO (fun g' v hv ts u he' => (hv.2.2 ts u he').1) (hsc hci) hvs) m r hr
        cases Inox.Bridge.apply_ok_unique hO (Inox.Truth.fapply_sound_guarded hO hTW h1) hap
        exact h2
    rcases ck with ck | ⟨hmx, ⟨htyp, hlw⟩, hkB⟩
    swap
    · -- a value of a datatype or a tuple that holds values of quotients too
      have hkf := hKR hg hc hkB
      have hkt := hKT hkf
      rw [hkt] at hTr hW
      have hcodes : L.resCodes R k = codesIn [] k ++ L.holdCodes R := by simp only [Link.resCodes, hmx, ite_true]
      have hCdh : ∀ c tps i ks' vs', (L.sig R).kinds c tps = some (i, ks') → L.holdSorts R i = true →
          Cd.data (.ADTV c tps vs') := fun c tps i ks' vs' hk hi => hCdN hk (by
        obtain ⟨_, _, h1, h2⟩ := hHD.cmp i hi
        cases h1
        rw [hEcs]
        exact h2)
      have hcd : ∀ g' x, g' ∈ codesIn [] k ++ L.holdCodes R → ValPart r x → TCV O R.program (L.fnTys R g') x →
          (∀ ts u, L.fnTys R g' = .FunctionType ts u → CongruentT O R.program (LinkRep E O R.program) ts u x) → Cd.code g' x :=
        fun g' x hg' hx ht hcg => hCR g ks k hg hc g' (hcodes ▸ hg') x ht hcg ⟨j, w, vs, m, r, hj, hvs, hr, hx⟩
      have hbase : ∀ k x, B0 k = true → HasE O R.program (L.argTy R k) x ∧ Inox.Quotient.Stored O R.program (L.argTy R k) x →
          Has (L.sig R).kinds Cd k x := fun k x hk h => by
        obtain ⟨b1, b2, -, -⟩ := hB0 hk
        rw [Link.argTy, dispArgTy_rep b1] at h
        exact has_of_hasE hTW hO hQt hKt (fun _ h => h) (fun _ h => h) h.1 h.2 rfl (repKind_le hBK.sub b1) b2
      have htys : ∀ {t : Ty} {x : Value}, erase t = t → O.has_type R.program (.Env [] []) x t = true →
          HasE O R.program t x ∧ Inox.Quotient.Stored O R.program t x := fun {t x} he h => by
        have h1 := Inox.Quotient.hasE_of_type hTW hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h
        have h2 := Inox.Quotient.stored_of_type hTW hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h
        rw [show env_types (.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil, he] at h1 h2
        exact ⟨h1, h2⟩
      rcases htyp with ⟨hclg, hta⟩ | hty
      · -- Inox types the result
        have hrt : O.has_type R.program (.Env [] []) r (L.argTy R k) = true := by
          obtain ⟨Tg, hTg, -, hwt, -⟩ := hj.1.1
          have hwt := hwt hclg []
          rw [show erase Tg = erase (L.dTy R g) by simp only [Link.dTy, hTg, Option.getD_some], he] at hwt
          obtain ⟨hl, hat⟩ := typedArgs_typed (Cd := Cd) hO hTW (fun g v hv => hv.1) hta hvs
          exact hkt ▸ app_typed hO hTW hTW hwt hl hat hr
        have hE1 : erase (L.argTy R k) = L.argTy R k := by
          have h := congrArg erase he
          rw [erase_erase, he] at h
          simp only [erase, Ty.FunctionType.injEq] at h
          exact hkt ▸ h.2.symm
        exact has_of_holdN hHD (holdLow_link hlw).1 hCdh
          (Z := fun t x => HasE O R.program t x ∧ Inox.Quotient.Stored O R.program t x)
          (fun _ _ _ _ _ hf h => typedStored_fields hTW hO hf h) (fun _ _ h => typedStored_comps h)
          (fun k x hk h _ => hbase k x hk h) (fun c tps vs y h hy => .field h hy) (fun vs y h hy => .comp h hy)
          (fun c tps i ks' hk hi g' hg' => List.mem_append_right _ (holdCodes_mem hk hi hg')) hcd _ r (Nat.lt_succ_self _) hkf
          (fun g' h => List.mem_append_left _ h) .refl (htys hE1 hrt) hTr hW
      · -- Inox types the parts of the result that the program compares
        let B2 : LK → Bool := fun k => B0 k && resTyB R (Inox.Lowered.kindTy L.srt (L.instTargs R) k)
        have hB2 : ∀ k ∈ L.holdAll R, holdBaseB R L es k = true → B2 k = true := fun k hk hb => by
          simp only [B2, hBB k hk hb, List.all_eq_true.mp hty k hk, Bool.and_self]
        have hkB := hkB
        simp only [holdKB, Bool.and_eq_true] at hkB
        have hHD2 := holdData_link (C := C) (B := B2) qHold
          (fun c tps vs h => by rw [hCrep]; exact chosenRep_own h tps vs) hC.ctorInj hB2
        exact has_of_holdN hHD2 (holdLow_link hlw).1 hCdh (Z := fun _ _ => True)
          (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
          (fun k x hk _ ht => by
            simp only [B2, resTyB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hk
            obtain ⟨hk, he, hty⟩ := hk
            replace he := tysEqB_eq he
            simp only [List.cons.injEq, and_true] at he
            have hE : L.argTy R k = Inox.Lowered.kindTy L.srt (L.instTargs R) k := by
              rw [Link.argTy, dispArgTy_rep (hB0 hk).1]
            refine hbase k x hk ?_
            rw [hE] at ht ⊢
            exact htys he (hTW.detC _ _ (typed_of_tcv hO hTW _ (hty.imp (fun h =>
              ⟨by simp [InputRead.program, Inox.Typing.PartialFns, h.1], h.2⟩) id) he [] ht)))
          (fun c tps vs y h hy => .field h hy) (fun vs y h hy => .comp h hy)
          (fun c tps i ks' hk hi g' hg' => List.mem_append_right _ (holdCodes_mem hk hi hg')) hcd _ r (Nat.lt_succ_self _)
          (holdFieldB_bases hkB.2 fun b hb => hB2 b (holdAll_res (hdisp _ _ hg).1 hg hc hkB.1 hb))
          (fun g' h => List.mem_append_left _ h) .refl trivial hTr hW
    have hcodes : L.resCodes R k = codesIn (L.clsCodes R) k := by
      simp only [Link.resCodes, Link.mixRes, ck, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    exact has_of_cls (Q := ValPart r) (G := fun g' => g' ∈ codesIn (L.clsCodes R) k) hTyC hCD.codes hCdD
      (fun g' x hg' hx ht hcg => hCR g ks k hg hc g' (hcodes ▸ hg') x ht hcg ⟨j, w, vs, m, r, hj, hvs, hr, hx⟩)
      (fun vs y h hy => .comp h hy) (fun c tps vs y h hy => .field h hy) ck (fun g h => h) .refl hTr hW
  have hwc : ∀ g ks k, (L.sig R).apps g = some (ks, k) → L.clsDisp R g = true → ∀ j w, TakesCode CT C Cd g j w →
      TypedCodeOf O R.program cd (L.dTy R g) w j ∧
        erase (L.dTy R g) = .FunctionType (clsTys (L.fnTys R) (L.clsTyD R) ks) (clsTy (L.fnTys R) (L.clsTyD R) k) ∧
          F w :=
    fun g ks k hg hc j w hj => by
    obtain ⟨hj1, B, hB, hb⟩ := hj
    exact ⟨⟨codeOf_codesAt (B := B) (by simpa only [codesAt, hC0] using hB) hb, codeTy_val hj1.1⟩,
      (hdc hg hc).2.2.1, hj1.2.1⟩
  have hAgr : AppsAgree Gs O R.program (L.sig R) C Cd CT N0 :=
    appsAgree_congruent (E := Bt) (E' := (L.sig R).eqSorts) (E'' := (L.sig R).clSorts)
      (T := L.dTy R) (cd := cd) off hO hRsp hTW hQt hKt (fun _ => .rfl) (fun _ => .rfl) hS hEcs (fun s hs => hcmp s (hBt s hs)) hA.laws
      (repKinds_typed (Cd := Cd) hTW hO hQt hKt hQt hKt (fun _ => .rfl) (fun _ h => h) hS (fun s hs => hcmp s (hBt s hs))
        hBb hKb hcmpb (fun hf hc hs => hrbk hf hc (hBt _ hs)) hbr) hBK
      (link_kindsFn L R) (fun c tps s ks h hs => hsig.ctors c tps s ks h (hBt s hs)) hC.ctorInj
      (fun _ _ h1 h2 h3 => (hLow h1 (repKind_mono hBt h2) h3))
      (fun g ks k hg => (hdp hg).1) hCrep
      (by rw [hCrep]
          exact Inox.Lowered.repsOk_chosen (Cd := Cd) hO hQ hrepK hA.laws hA.equal hC.noEq hcl)
      hIn.src.keeps (Dead := fun g => L.deadDisp R g = true) hdead
      (Cls := fun g => L.clsDisp R g = true)
      (fun g ks k hg hc => let h := hdk hg (by simpa using hc); ⟨h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.1⟩) hN
      (fun g ks k hg hn hc => hAK hg (by simpa using hn) (by simpa using hc))
      (fun g ks k hg hc => hPl g ks k hg (by simpa using hc)) (classCd_link hO.toSoundRest).1
      (fun g ks k hg hc => hAt g ks k hg (by simpa using hc)) hCD hTyC
      (fun g ks k hg hc => (hdc hg hc).1)
      (fun g ks k hg hc a b v' ha hb hs hv => by
        rcases (hdc hg hc).2.1 with ck | ⟨-, -, hkB⟩
        · exact vk_of_cls hCD hTyC hcodeV ck ha hb hs hv
        · have hf := hKR hg hc hkB
          exact vk_of_hold hHD hBvC hcodeV hf ha hb (hKT hf ▸ hs) hv)
      hwc
      hcodeS hres
      (fun g ks k hg hc r hr => by
        rcases (hdc hg hc).2.1 with ck | ⟨-, ⟨-, hlw⟩, hkB⟩
        · exact tvk_cls hcodeEx hCD hKL (dataOk_of_check hsrc.1.1.1.1) ck hr (hdp hg).1
        · exact (lowersTo_hold hHD hcodeEx (fun k v hk hp hv => lowering_to hO hQ hrepK hA.laws hLow hCrep
            hHyps.ok hp (repKind_le (fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h; exact h.1) (hB1 hk)) hv) (fun _ _ _ _ h => link_ctor_of_kinds h) (holdLow_link hlw).2
            (dataOk_of_check hsrc.1.1.1.1) hr).1 (hKR hg hc hkB) (hdp hg).1)
  have hAp : AppsOk Gs G O R.program (L.sig R) C Cd CT := by
    by_cases hF : ∃ v, F v
    · exact appsOk_by hO (fun h => ⟨_, fapply_of_apply hO (hD hF) h⟩) hAgr
        (fun g ks k hg => (hno0 g (hdq hg).1).trans (appsBy_app hg)) fun _ _ h => h.2.1
    · exact {
        ok := fun _ _ _ _ w hw => (hF ⟨w, hw.2.1⟩).elim
        stuck := fun _ _ _ _ w hw => (hF ⟨w, hw.2.1⟩).elim
        sem := fun _ _ _ _ w hw => (hF ⟨w, hw.2.1⟩).elim }
  have hSig := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) (foData_of_check hsrc.1.1.1.1) hsrc.1.1.1.2
  have hqc := hqc hHyps
  -- the graph answers the constants of the lambdas with the codes of their closures
  have hCc : C.code = (codesT O R.program cd).code := by rw [← hflat]; rfl
  have hKc : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d :=
    hC.ctorInj
  have hrepc : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs := fun c tps vs h => by
    rw [hCrep]; exact Inox.Lowered.chosenRep_own h tps vs
  have hGl : ∀ c ps b k, (L.sig R).lams c = some (ps, b, k) →
      G c = some (deadFill (freeTyped r c) (lamBy CT (L.sig R) C Cd Gs O R.program c k)) := by
    intro c ps b k hl
    obtain ⟨g, hg, rfl⟩ := lams_closed hlc hl
    have hm := mem_lcf hg
    have hap : (L.sig R).apps c = none := by
      cases h' : (L.sig R).apps c with
      | none => rfl
      | some p =>
        have := (sig_apps_inv h').2
        rw [(hlcS _ hm).2.2.2.2] at this
        cases this
    exact ((hno0 c (q16 _ hm).1).trans (appsBy_none hap)).trans (lamsBy_lam hl)
  have hclo : ForLams O R L Cd fun _ v => Gs.clo v = mapCaps (linkCap E O R F) v :=
    fun c ps0 b0 g hg ps b hco tys hlf vs hc hT => ite_eq_left (hfl c ps0 b0 g hg ps b hco tys hlf vs hc hT).2.1
  have hGf : ∀ s ∈ freeSigs r, G s.name = none ∨ GraphTy G (dataOf r) s := by
    intro s hs
    have h10 := q10 s hs
    unfold absSigOk at h10
    cases hf : Q.abs.find? (·.2.2 == s.name) with
    | none =>
      have hG0 : G s.name = appsBy Gs O R.program (L.sig R) C Cd CT N0 (lamsBy (freeTyped r) CT (L.sig R) C Cd Gs O R.program (Inox.Lowered.constsBy L.cs (mergesBy L.mg (unintsBy (linkCd O R.program) R L (linkSyms E O R r L es F))))) s.name := by
        simp only [G, quotGraph, hf]
        rfl
      cases hg : (L.sig R).apps s.name with
      | none =>
        by_cases hlf : ∃ p ∈ L.lf, p.1 = s.name
        · -- a function that a lambda is lifted to
          right
          obtain ⟨⟨c, ps, b, h⟩, hp, he⟩ := hlf
          obtain ⟨⟨ps', b', h'⟩, hl⟩ := Inox.Typing.lookup_of_mem' (c := c) (v := (ps, b, h)) hp
          have hlc0 : L.lc.lookup c = none := (lfCheck_spec ((lamsClosed_spec hlc).2.1 _
            (Inox.Lowered.mem_of_lookup hl)).1).2.2.2.2.2.2.2.2.1
          have hl' : (L.lc.lookup c <|> L.lf.lookup c) = some (ps', b', h') := by rw [hlc0]; exact hl
          exact lf_graphTy off hO hTW hlc (by rw [hQL]; rfl) hjf hCc hqc hclo (dataOk_of_check hsrc.1.1.1.1) hl hs
            he.symm (fun ws hws => ⟨s, hs, he.symm, hws⟩) (hGl c ps' b' _ (lams_lc hlc hl'))
        have hG1 := (hG0.trans (appsBy_none hg)).trans
          (lamsBy_none (hlams _ fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · exact Ne.symm (hlcF p hp s hs)
            · exact fun he => hlf ⟨p, hp, he⟩))
        cases hc : L.cs.find? (·.1 == s.name) with
        | none =>
          have hG2 := hG1.trans (Inox.Lowered.constsBy_none fun c hc' he =>
            by simpa [he] using List.find?_eq_none.mp hc c hc')
          by_cases hmg : L.mg.any (fun m => m.h == s.name || m.c == s.name) = true
          · -- a free function that a function that merges maps calls
            right
            obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp hmg
            obtain ⟨-, ⟨-, -, -, -, -, -, hmk, -, sh, hsh, hshn, hshp, hshr⟩,
              ⟨sc, hsc, hscn, hscp, hscr⟩, -, -, -, -, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
            have hnd := hSig.nodup
            rw [sigsR, List.map_append] at hnd
            simp only [Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with hc | hc
            · have hss : sh = s := eq_of_nodup_map (List.nodup_append.mp hnd).2.1 hsh hs (hshn.trans hc)
              subst hss
              exact Inox.MergeFn.mergeG_ty (dataOk_of_check hsrc.1.1.1.1) hmk
                (by rw [hG2, ← hc]; exact mergesBy_h hm) hshp hshr
            · have hss : sc = s := eq_of_nodup_map (List.nodup_append.mp hnd).2.1 hsc hs (hscn.trans hc)
              subst hss
              refine ⟨_, (by rw [hG2, ← hc]; exact mergesBy_c hm hmc), fun vs v _ hv => ?_⟩
              cases hv
              rw [hscr]
              exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
          · have hG3 := hG2.trans (mergesBy_none fun m hm => by
              have := List.any_eq_false.mp (Bool.eq_false_iff.mpr hmg) m hm
              simpa only [Bool.or_eq_true, beq_iff_eq, not_or] using this)
            by_cases hu : ∃ p ∈ L.υ, p.2 = s.name
            · -- the constant of an uninterpreted function
              right
              obtain ⟨⟨f, c⟩, hp, hc⟩ := hu
              obtain ⟨-, -, -, -, -, -, -, sc, hsc, hscn, hscp, hscr⟩ := (unintsCheck_spec hUck).2 _ _ hp
              have hnd := hSig.nodup
              rw [sigsR, List.map_append] at hnd
              have hss : sc = s := eq_of_nodup_map (List.nodup_append.mp hnd).2.1 hsc hs (hscn.trans hc)
              subst hss
              refine ⟨_, (by rw [hG3, ← hc]; exact unintsBy_mem (unintsCheck_spec hUck).1 hp), fun vs v _ hv => ?_⟩
              cases hv
              rw [hscr]
              exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
            · have hG4 := hG3.trans (unintsBy_none fun p hp he => hu ⟨p, hp, he⟩)
              by_cases hnq : ∃ p ∈ L.nf, p.1 = s.name
              · -- a function that says where the applications of a dispatcher fail
                right
                obtain ⟨⟨f, g⟩, hp, hn⟩ := hnq
                obtain ⟨ks, k, -, hG⟩ := hGnf0 _ hp
                obtain ⟨-, -, hret, Ts, hps, -⟩ := (nfCheck_spec (hnfnd.2 _ hp)).2.2.1 s hs hn.symm
                obtain ⟨-, -, -, -, b1, b2⟩ := hnfC _ hp
                refine graphTy_fails (dataOk_of_check hsrc.1.1.1.1) (mapFreeD_spec b1) (by rw [← hn]; exact hG) hps hret
                  fun T hT => b2 s hs hn.symm T (by rw [hps]; exact .tail _ hT)
              have hG4 := hG4.trans (failsBy_none fun p hp he => hnq ⟨p, hp, he⟩)
              by_cases hsy : ∃ e ∈ L.typSyms, e.2.2.1 = s.name
              · -- a typing symbol of the link
                right
                obtain ⟨⟨T, k, g, A⟩, he, hn⟩ := hsy
                obtain ⟨b1, -, -, b2, b3⟩ := hsyC _ he
                obtain ⟨b3, b4⟩ := b3 s hs hn.symm
                exact graphTy_sym (dataOk_of_check hsrc.1.1.1.1) (mapFreeD_spec b1)
                  (by rw [← hn]; exact hGsy _ _ _ _ he) b3 b4 b2
              · exact .inl (hG4.trans (typSymsBy_none fun e he hn => hsy ⟨e, he, hn⟩))
        | some c =>
          -- a free function that constant maps are lowered to calls of
          right
          have hm0 := List.mem_of_find?_eq_some hc
          have he0 : c.1 = s.name := by simpa using List.find?_some hc
          obtain ⟨⟨s', hs', hsn, hsp, hsr⟩, hk, -⟩ := constCheck_spec (firstOrder_consts hchk c hm0)
          have hnd := hSig.nodup
          rw [sigsR, List.map_append] at hnd
          have hss : s' = s := eq_of_nodup_map (List.nodup_append.mp hnd).2.1 hs' hs (hsn.trans he0)
          subst hss
          exact graphTy_constG (foData_of_check hsrc.1.1.1.1) hk hsp hsr
            (hG1.trans (Inox.Lowered.constsBy_find hc))
      | some p =>
        obtain ⟨ks, k⟩ := p
        have h14 := q14 s hs
        simp only [hg, Bool.and_eq_true, List.all_eq_true] at h14
        have hr := tysEqB_eq h14.1
        simp only [List.cons.injEq, and_true] at hr
        cases hdd : L.deadDisp R s.name with
        | true => exact .inr (graphTy_dead (hdead _ · · hdd) (hG0.trans (appsBy_app hg)))
        | false =>
          cases hcs : L.clsDisp R s.name with
          | true =>
            exact .inr (graphTy_apps hHyps hCD (fun i hi => .inr (List.all_eq_true.mp
              (by simpa only [clsLKs_all] using (hdc hg hcs).1) i hi)) (hG0.trans (appsBy_app hg)) hr h14.2)
          | false =>
          exact .inr (graphTy_apps hHyps hCD (fun i hi => by
            have h := List.all_eq_true.mp ((hdk hg hcs).1 hdd) i hi
            simp only [dispArgOk, holdBaseB, Bool.or_eq_true, Bool.and_eq_true] at h
            rcases h with ⟨⟨h1, -⟩, h3⟩ | h
            · exact .inl (hHyps.lowMove h3 (repKind_le (fun s h => by
                simp only [comparedSorts, Bool.and_eq_true] at h ⊢; exact ⟨hBt s h.1, h.2⟩) h1))
            · split at h
              · exact .inr rfl
              · exact .inl (lowMove_hold hHyps.dataOk hHD hMv (hKA hg hcs hi h))) (hG0.trans (appsBy_app hg)) hr h14.2)
    | some e =>
      obtain ⟨f, hq0⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (by simpa only [quotsCheck] using q1)).1).1 e (List.mem_of_find?_eq_some hf))
      obtain ⟨c, θ, g⟩ := e
      simp only [hf] at h10
      split at h10
      · next i k x A hk hps =>
        simp only [Bool.and_eq_true] at h10
        obtain ⟨⟨hi, hty⟩, hpl⟩ := h10
        have hty := tysEqB_eq hty
        simp only [List.cons.injEq, and_true] at hty
        obtain ⟨hret, rfl⟩ := hty
        have hk' : (L.sig R).kinds c θ = some (i, [k]) := hk
        exact .inr (graphTy_abs hHyps hq0 hk' (by simp only [G, quotGraph, hf, hk']; rfl) hret hps hpl)
      · cases h10
  -- the graph answers no function that no table of the link names
  have hAnsN : ∀ g, L.absFn g = false → L.answers g = false → G g = none := by
    intro g hab h
    have hn : ∀ {P : Prop}, (P → L.answers g = true) → ¬ P := fun hP hp => by rw [hP hp] at h; cases h
    refine hno g (by simpa only [Link.absFn, hQL] using hab) ?_ (fun p hp he => ?_) (fun c hc he => ?_)
      (fun m hm => ⟨fun he => ?_, fun he => ?_⟩) (fun p hp he => ?_) (fun e he hn' => ?_)
      fun p hp he => hn (fun _ => by
        simp only [Link.answers, Link.own, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        exact .inr (.inr (.inl (.inr ⟨p, hp, he⟩)))) True.intro
    · cases hap : (L.sig R).apps g with
      | none => rfl
      | some p =>
        have hT := (sig_apps_inv hap).2
        cases hT' : L.appTy R g with
        | none => rw [hT'] at hT; cases hT
        | some T => exact (hn id (appTy_answers hT')).elim
    · exact hn (fun h => Link.answers_of (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
        ⟨p, by rw [List.append_assoc]; exact List.mem_append_right _ hp, he⟩
    · exact hn (fun h => Link.answers_of (.inr (.inr (.inr (.inr (.inl h)))))) ⟨c, hc, he⟩
    · exact hn (fun h => Link.answers_of (.inr (.inr (.inr (.inl h))))) ⟨m, hm, .inl he⟩
    · exact hn (fun h => Link.answers_of (.inr (.inr (.inr (.inl h))))) ⟨m, hm, .inr he⟩
    · exact hn (fun h => Link.answers_of (.inr (.inr (.inl h)))) ⟨p.1, he ▸ hp⟩
    · exact hn (fun h => Link.answers_of_sym he h) hn'
  -- the functions that are marked so are the class functions, which never get stuck, and those that the
  -- link lowers from the input
  have hNS : ∀ s ∈ freeSigs r, s.safe = true → AnswersNS G (dataOf r) s ∨
      G s.name = none ∧ L.neverStuck R s.name = false ∧ L.answers s.name = false := by
    intro s hs h
    cases hnq : L.nf.any (·.1 == s.name) with
    | true =>
      obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hnq
      obtain ⟨ks, k, -, hG⟩ := hGnf0 p hp
      rw [beq_iff_eq.mp he] at hG
      exact .inl ⟨_, hG, fun _ _ h => by cases h⟩
    | false =>
    have h := hsafe _ (freeSigs_safe hs h)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases hab : L.absFn s.name with
    | false =>
      cases htd : L.totalDisp R s.name with
      | false =>
        have h0 : L.neverStuck R s.name = false := by simp only [Link.neverStuck, hab, htd, hnq]; rfl
        have h : L.answers s.name = false := (h.resolve_left (by rw [h0]; decide)).1
        exact .inr ⟨hAnsN _ hab h, h0, h⟩
      | true =>
      -- a dispatcher of total functions
      have h1 := htd
      simp only [Link.totalDisp, Bool.and_eq_true, Option.isSome_iff_exists] at h1
      obtain ⟨⟨-, ⟨ks, k⟩, hg⟩, -⟩ := h1
      have hcg := hTc _ htd
      refine .inl ⟨_, (hno0 _ (hdq hg).1).trans (appsBy_app hg), fun ws _ =>
        appBy_ns hAgr hg (fun j w hw us hus => ?_) ws⟩
      have hdd : L.deadDisp R s.name = false := by
        cases h : L.deadDisp R s.name with
        | false => rfl
        | true => exact (hdead _ j _ h hw).elim
      obtain ⟨ts, h5, hts⟩ := (hdk hg hcg).2.2.2.1
      obtain ⟨hl, hz, -⟩ := goodArgs hO hTW hQt hKt (fun _ => .rfl) (fun _ => .rfl) hS hEcs
        (fun s hs => hcmp s (hBt s hs)) hBK (hAK hg hdd hcg) hus
      rw [hts hdd] at h5
      obtain ⟨n, v, hv⟩ := hTot _ _ _ htd h5 w hw.1 us hl hz
      exact ⟨1, v, (Inox.Quotient.classGraph_applied hO hw.1.2.1).2
        ⟨by decide, _, fapply_of_apply hO (hD ⟨w, hw.1.2.1⟩) hv⟩⟩
    | true =>
    left
    have hnp : L.partFn s.name = false := by
      have h := h.resolve_right fun h => by rw [hab] at h; cases h.2
      cases hpf : L.partFn s.name with
      | false => rfl
      | true =>
        -- a class function that gets stuck is no dispatcher
        have h : L.totalDisp R s.name = true := by simpa only [Link.neverStuck, hpf, hnq, Bool.not_true, Bool.and_false, Bool.false_or, Bool.or_false] using h
        simp only [Link.totalDisp, Bool.and_eq_true, Option.isSome_iff_exists] at h
        obtain ⟨⟨-, ⟨ks, k⟩, hg⟩, -⟩ := h
        have h1 := (hdq hg).1
        simp only [Link.absFn, hQL] at hab
        rw [hab] at h1; cases h1
    have h := hab
    simp only [Link.absFn, hQL] at h
    have h10 := q10 s hs
    unfold absSigOk at h10
    obtain ⟨e, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr (List.any_eq_true.mp h))
    obtain ⟨c, θ, g⟩ := e
    simp only [hf] at h10
    split at h10
    · next i k x A hk hps =>
      have hk' : (L.sig R).kinds c θ = some (i, [k]) := hk
      have hpf : (L.sig R).partInv c = false := by
        simp only [Link.partFn, hQL, List.any_eq_false, Bool.and_eq_true, not_and, beq_iff_eq] at hnp
        have := hnp _ (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)
        simpa only [Link.sig, hQL, Option.any_some, Bool.not_eq_true] using this
      exact ⟨_, by simp only [G, quotGraph, hf, hk']; rfl, fun vs _ => by rw [hpf]; exact absBy_ns vs⟩
    · cases h10
  have hTypedK : ∀ k v T E, O.has_type R.program E v T = true →
      Has (L.sig R).kinds { CodeTy O R L with coll := fun _ => True } k v →
      Has (L.sig R).kinds ⟨(CodeTy O R L).code, TypedData O R.program (L.ctorKinds R) Bt, Inox.Lowered.Dist O R.program⟩ k v := by
    intro k v T E' ht h
    -- the collections of a typed value hold each element once
    replace h := has_of_colls (Cd := { CodeTy O R L with coll := fun _ => True })
      (Cd' := { CodeTy O R L with coll := Inox.Lowered.Dist O R.program }) (fun _ _ h => h) (fun _ h => h) h (hasColls_of_has_type hO hTW ht)
    exact has_typed (Cd0 := { CodeTy O R L with coll := Inox.Lowered.Dist O R.program })
      (Cd := ⟨(CodeTy O R L).code, TypedData O R.program (L.ctorKinds R) Bt, Inox.Lowered.Dist O R.program⟩)
      (fun _ _ h => h) (fun _ h => h) (fun _ h => h) h (.inl ⟨_, Inox.Quotient.hasE_of_type hTW hO _ _ (Nat.lt_succ_self _) _ E' _
        (Nat.lt_succ_self _) ht⟩)
  have hHas : ∀ k v T E, O.has_type R.program E v T = true → contains_function v = false →
      Has (L.sig R).kinds { CodeTy O R L with coll := fun _ => True } k v → Has (L.sig R).kinds Cd k v := by
    intro k v T E' ht hc h
    have h := hTypedK k v T E' ht h
    exact has_noClo_code (Cd0 := ⟨(CodeTy O R L).code, TypedData O R.program (L.ctorKinds R) Bt,
      Inox.Lowered.Dist O R.program⟩) (Cd := Cd) (fun g v h => by
      obtain ⟨_, _, _, rfl⟩ := codeTy_clo h
      simp [contains_function]) (fun _ h => h) (fun _ h => h) h hc
  have hGsol : ∀ q ∈ R.final, ∃ n, ftruth Gs O R.program n (.Env [] bs) q = .Ok true := by
    intro q hq
    obtain ⟨n, hn⟩ := hsol q hq
    refine hRd vs bs (by simpa [Function.comp_def] using hbs) ?_ hI q hq n true hn
    rw [List.map_map]
    exact hvsT.imp fun _ _ h => by
      rw [← hbe]
      exact h.elim (fun h => h.2.1) fun h => h.1
  have hGcB : ∀ c ps b h, L.lc.lookup c = some (ps, b, h) → ∃ gc, G c = some gc ∧ ∀ ws vs,
      List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV CT (L.sig R) C Cd c p.1 w w') ((L.la.lookup c).getD []) ws →
      ∃ j, gc ws = .Ok (.IntV j) :=
    fun c ps b h hl => ⟨_, hGl c ps b _ (lams_lc hlc (by rw [hl]; rfl)), fun _ _ hws =>
      ⟨_, deadFill_ok (lamBy_link (Gs := Gs) off hO hTW hlc (by rw [hQL]; rfl) hjf hCc hqc hclo (by rw [hl]; rfl) hws)⟩⟩
  -- the graph answers the functions that constant maps are lowered to with these maps
  have hGk : ∀ g, L.cs.any (·.1 == g) = true → ∃ K V, (∀ K', (L.sig R).constKey g = some K' → K = K') ∧
      G g = some (Inox.Lowered.constG K V) := by
    intro g h
    obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
    have he : c.1 = g := by simpa using he
    subst he
    obtain ⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := q17 c hc
    have e1 := ((hno0 c.1 h1).trans (appsBy_none h3)).trans (lamsBy_none (hlams _ fun p hp h' => by
      rcases List.mem_append.mp hp with hp' | -
      · have := List.any_eq_false.mp h4 p hp'
        simp [h'] at this
      · exact (hlcS p hp).2.2.1 c hc h'.symm))
    obtain ⟨K, V, hk, e2⟩ := Inox.Lowered.constsBy_const (G := mergesBy L.mg (unintsBy (linkCd O R.program) R L (linkSyms E O R r L es F))) h
    exact ⟨K, V, fun K' h' => by
      simp only [Link.sig] at h'; rw [hk] at h'; exact Option.some.inj h', e1.trans e2⟩
  have hnoE : ∀ e ∈ r.equations, G (sigOf e).name = none :=
    fun e he => hno _ (by simpa using q9 e he) (hapE e he) (fun p hp => Ne.symm ((hlcS p hp).2.1 e he))
      (fun c hc h' => (q17 c hc).2 e he h'.symm) (fun m hm =>
        let h := (mergeCheck_spec (hmgc m hm)).2.2.2.2.2.2.2.2.2 e he
        ⟨Ne.symm h.1, Ne.symm h.2⟩)
      (fun p hp => Ne.symm (((unintsCheck_spec hUck).2 _ _ hp).2.2.2.1 e he))
      (fun t ht h' => (hsyC t ht).2.1.2 e he h'.symm) fun p hp h' => (hnfC p hp).1.2 e he h'.symm
  -- the graph answers the free functions that the functions that merge maps call with the merge and a code
  have hGmB : ∀ m ∈ L.mg, G m.g = none ∧ G m.h = some Inox.MergeFn.mergeG ∧
      G m.c = some fun _ => .Ok (.IntV 0) := by
    intro m hm
    obtain ⟨⟨e, he, hen⟩, -, -, -, -, -, -, hmc, -, -⟩ := mergeCheck_spec (hmgc m hm)
    have hq := q18 m hm
    have hcs : ∀ g, (g = m.h ∨ g = m.c) → ∀ c ∈ L.cs, c.1 ≠ g := by
      intro g hg c hc h'
      obtain ⟨g0, K, V⟩ := c
      have := (constCheck_spec (firstOrder_consts hchk _ hc)).2.2.2.2.1 m hm
      rcases hg with rfl | rfl
      · exact this.1 h'.symm
      · exact this.2 h'.symm
    have base : ∀ g, (g = m.h ∨ g = m.c) → Q.abs.any (·.2.2 == g) = false → (L.sig R).apps g = none →
        L.lc.any (·.1 == g) = false → G g = mergesBy L.mg (unintsBy (linkCd O R.program) R L (linkSyms E O R r L es F)) g := fun g hg h1 h2 h3 =>
      (((hno0 g h1).trans (appsBy_none h2)).trans (lamsBy_none (hlams _ fun p hp h' => by
        rcases List.mem_append.mp hp with hp' | -
        · have := List.any_eq_false.mp h3 p hp'
          simp [h'] at this
        · have := (hlcS p hp).2.2.2.1 m hm
          rcases hg with rfl | rfl
          · exact this.1 h'.symm
          · exact this.2 h'.symm))).trans (Inox.Lowered.constsBy_none (hcs g hg))
    refine ⟨hen ▸ hnoE e he, ?_, ?_⟩
    · rw [base _ (.inl rfl) hq.1.1.1.1.1.1 hq.1.1.1.1.2 hq.1.1.1.2]
      exact mergesBy_h hm
    · rw [base _ (.inr rfl) hq.1.2.1.1.1.1 hq.1.2.1.1.2 hq.1.2.1.2]
      exact mergesBy_c hm hmc
  -- the graph answers the constants of the uninterpreted functions with the codes of their interpretations
  have hGu : ∀ f c, (f, c) ∈ L.υ → G c = some fun _ => .Ok (.IntV (linkCd O R.program
      (interpTy R (L.fn f) (L.unintTargs f)) (interpAt R (L.fn f) (L.unintTargs f)))) := by
    intro f c hp
    have hap : (L.sig R).apps c = none := by
      cases h' : (L.sig R).apps c with
      | none => rfl
      | some p =>
        have := (sig_apps_inv h').2
        rw [happυ _ hp] at this
        cases this
    have hmgυ : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c := fun m hm => by
      obtain ⟨-, -, -, -, -, -, h1, -⟩ := mergeCheck_spec (hmgc m hm)
      exact (h1 _ hp).imp Ne.symm Ne.symm
    refine (((hno0 c (qυ _ hp).1.1).trans (appsBy_none hap)).trans (lamsBy_none (hlams _ fun p hp' =>
      Ne.symm (hlcυ p hp' _ hp)))).trans ((Inox.Lowered.constsBy_none fun c' hc' =>
        Ne.symm ((constCheck_spec (firstOrder_consts hchk _ hc')).2.2.2.1 _ hp)).trans
          ((mergesBy_none hmgυ).trans (unintsBy_mem (unintsCheck_spec hUck).1 hp)))
  have hGt : ∀ g ∈ typingSyms r L, G g = none := by
    intro g hg
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
    have hsF := (List.mem_filter.mp hs).1
    have hs := (List.mem_filter.mp hs).2
    simp only [Bool.and_eq_true, hQL, Option.all_some, List.all_eq_true, bne_iff_ne] at hs
    have hsy : ∀ e ∈ L.typSyms, e.2.2.1 ≠ s.name := hs.1.1.1.1.1.1.1.1.1.1.1
    refine (((hno0 _ (by simpa using hs.2)).trans (appsBy_none ?_)).trans
      (lamsBy_none (hlams _ fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · exact Ne.symm (hlcF p hp s hsF)
        · intro he
          have hr := hlfF p hp s hsF he.symm
          have hb := hs.1.1.1.1.1.2
          simp [hr] at hb))).trans
      ((Inox.Lowered.constsBy_none fun c hc h' => absurd (q17 c hc).1.1.2
        (by rw [h', List.contains_iff_mem.mpr hg]; decide)).trans (mergesBy_none fun m hm =>
        ⟨fun h' => absurd (q18 m hm).1.1.2 (by rw [h', List.contains_iff_mem.mpr hg]; decide),
          fun h' => absurd (q18 m hm).1.2.2 (by rw [h', List.contains_iff_mem.mpr hg]; decide)⟩) |>.trans
        ((unintsBy_none fun p hp h' => absurd (qυ p hp).2 (by rw [h', List.contains_iff_mem.mpr hg]; decide)).trans
          ((failsBy_none fun p hp h' => (hnfC p hp).2.2.2.1 (by rw [h']; exact hg)).trans
            (typSymsBy_none fun e he => hsy e he))))
    cases ha : (L.sig R).apps s.name with
    | none => rfl
    | some p =>
      simp only [Link.disps, List.mem_append, List.mem_map] at hdisp
      rcases (hdisp _ _ ha).1 with (⟨q, hq, he⟩ | ⟨q, hq, he⟩) | ⟨q, hq, he⟩
      · exact absurd he (hs.1.1.1.2 q hq)
      · exact absurd he (hs.1.1.2 q hq)
      · exact absurd he (hs.1.2 q hq)
  have : PerLink O R L := Link.perLink_firstOrder off hful hFO
  -- the refinements of the results of uninterpreted functions hold on the graph of the input
  have hUr : UrefsOk (L.sig R) Cd Gs O R.program := by
    intro f θ xs y pred hr c g ks k hu hg
    obtain ⟨m, hm, hfm, hθm⟩ := uref_ur hr
    obtain ⟨n, hn, rfl, rfl, hc, hgψ⟩ := unintAt_key hu
    have hmυ := Inox.Lowered.mem_of_lookup hc
    obtain ⟨hcg, hdd⟩ := urefsDispCheck_spec hurc hm hmυ hfm.symm hgψ
    refine ⟨by simp only [Link.sig, hn, Option.bind_some, uguardOf_nil (firstOrder_tys hchk)],
      by simp only [Link.sig, hn, Option.bind_some, rtypSym_nil (firstOrder_tys hchk)], fun fuel us v hus hv => ?_⟩
    obtain ⟨ts, h5, hts⟩ := (hdk hg hcg).2.2.2.1
    obtain ⟨hl, hz, -⟩ := goodArgs hO hTW hQt hKt (fun _ => .rfl) (fun _ => .rfl) hS hEcs
      (fun s hs => hcmp s (hBt s hs)) hBK (hAK hg hdd hcg) hus
    have hself := selfTs_args off hO hTW hN (hAK hg hdd hcg) hl hz
    rw [hts hdd] at h5
    have hI : ∀ i, lookup_interpretation R.interps (L.fn n) (L.unintTargs n) = .Ok i →
        erase (interpTy R (L.fn n) (L.unintTargs n)) = erase (L.dTy R g) ∧ F (interpClo i) := fun i hi => by
      obtain ⟨T, ps, _, _, b, rfl, -, hdT, hE, hcd⟩ :=
        interp_codeTy hO hTW InterpsOk.typed hUck hψck hmυ hgψ hi (hloU _ hmυ).1
      exact ⟨hdT, (hfu _ _ _ _ hmυ hgψ hi _ (fun m vs => fapply_interpClo m T _ _ _ _ _ _ vs) hdT hE hcd).2.2⟩
    obtain ⟨i, hi⟩ := unintEvalAt_class_ok hv
    exact hur m xs y pred hm n c g _ _ hmυ hgψ hfm hθm (hI i hi).1 (fun i hi => (hI i hi).2) h5 hcg hdd us hself.1 hl hz
      fuel v hv
  -- the functions of failures say where the dispatchers have no answer
  have hGnf : ∀ p ∈ L.nf, NoAnswer G p.1 p.2 := fun p hp => by
    obtain ⟨ks, k, hk, hG⟩ := hGnf0 p hp
    exact noAnswer_fails ((hno0 _ (hdq hk).1).trans (appsBy_app hk)) hG
  have hL0 : LinkLowers Gs G O R.program (linkProgram R r L) (L.sig R) C Cd CT :=
    firstOrder_lowers hO hRsp hTW.toAnswered hchk (quotF_of hRQ q2) (by simp [Link.sig, hQL])
      (srcGraph_call_none E O R F)
      (fun f o g ks k h _ => (hfn f o g ks k h).2) (lamOk_link off hO hTW hlc (by rw [hQL]; rfl) hCc hqc hclo hfl hGl)
      (unintLow_of hO hTW InterpsOk.typed hUck hψck hCc hloU hfu hGu) hUr
      (fun g h => hGk g (by simpa only [Link.sig] using h)) (mergeOk_link hO hTW hC.noEq hmgc (firstOrder_tys hchk)
        (fun g hg _ _ v hn => typingSyms_true hsrc0 hg (hGt g hg) hn v) hGmB)
      (fun f g h => by
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp (show (L.nf.find? (·.1 == f)).map (·.2) = some g from h)
        obtain rfl : p.1 = f := by simpa using List.find?_some hp
        exact (hGnf p (List.mem_of_find?_eq_some hp)).failsOf)
  have hans : ∀ g, Q.ans.contains g = true → G g = none ∧
      ∀ e ∈ r.equations, (sigOf e).name = g → ansEqOk R r L es e = true := by
    intro g hg
    have h := List.all_eq_true.mp q0 g (List.contains_iff_mem.mp hg)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact ⟨hno g h.1.1.1 h.1.1.2 (fun p hp h' => by
      have := (q16 p hp).2
      rw [h', hg] at this
      cases this) (fun c hc h' => by
      have := (q17 c hc).1.1.1.1.1.2
      rw [h', hg] at this
      cases this) (fun m hm => ⟨fun h' => (by
        have := (q18 m hm).1.1.1.1.1.2
        rw [h', hg] at this
        cases this), fun h' => (by
        have := (q18 m hm).1.2.1.1.1.2
        rw [h', hg] at this
        cases this)⟩) (fun p hp h' => by
      have := (qυ p hp).1.2
      rw [h', hg] at this
      cases this) (fun e he h' => by
      have := (hsyC e he).2.1.1.1.1.1.1.1.1.2
      rw [h', hg] at this
      cases this) (fun p hp h' => by
      have := (hnfC p hp).1.1.1.1.1.1.1.1.2
      rw [h', hg] at this
      cases this), fun e he h' => by
      simpa [h'] using List.all_eq_true.mp h.1.2 e he⟩
  have hansT : ∀ g ∈ typingSyms r L, Q.ans.contains g = false := by
    intro g hg
    cases h' : Q.ans.contains g with
    | false => rfl
    | true =>
      have h := List.all_eq_true.mp q0 g (List.contains_iff_mem.mp h')
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [List.contains_iff_mem.mpr hg] at h
      exact absurd h.2 (by simp)
  have hnone := fun g h => (hans g h).1
  have hGn : ∀ f o g ks k, (L.sig R).funs f o = some (g, ks, k) → Gs f = none → G g = none :=
    fun f o g ks k h _ => (hfn f o g ks k h).2
  have hGa : ∀ g p, (L.sig R).apps g = some p → ∃ gg, G g = some gg := fun g p hg => by
    obtain ⟨ks, k⟩ := p
    exact ⟨_, (hno0 g (hdq hg).1).trans (appsBy_app hg)⟩
  have hSel : (L.sig R).Selects Gs := selects_classGraph hC hRQ.quots
  have hGmL : ∀ m ∈ L.mg, linkGraph E O R r L Q es F m.g = none ∧
      linkGraph E O R r L Q es F m.h = some Inox.MergeFn.mergeG ∧
      linkGraph E O R r L Q es F m.c = some fun _ => .Ok (.IntV 0) := fun m hm =>
    ⟨(ansGraph_none (q18 m hm).2).trans (hGmB m hm).1, ansGraph_some hnone (hGmB m hm).2.1,
      ansGraph_some hnone (hGmB m hm).2.2⟩
  -- where the graph answers a dispatcher at the code of a function value, the answer is what a result of the
  -- function value is lowered to, on arguments that are lowered to those of the call
  have hRuns : ∀ g ks k, (L.sig R).apps g = some (ks, k) →
      (L.clsDisp R g = false ∨ L.codeRes R k = true ∨ ks.all (clsArgB (L.fnTys R) (L.clsSorts R)) = true) →
      ∀ j w', TakesCode CT C Cd g j w' → ∀ gg, linkGraph E O R r L Q es F g = some gg → ∀ us' a,
        gg (.IntV j :: us') = .Ok a →
        ∃ us u ts u0 m, Has (L.sig R).kinds Cd (.tuple ks) (.TupleV us) ∧
          VKs (L.sig R).cmap C ks us us' CT ∧ Has (L.sig R).kinds Cd k u ∧ VK (L.sig R).cmap C k u a CT ∧
          erase (L.dTy R g) = .FunctionType ts u0 ∧ us.length = ts.length ∧
          (∀ (i : Nat) t a, ts[i]? = some t → us[i]? = some a → GoodArg O R.program (LinkRep E O R.program) t a) ∧
          fapply noGraph O R.program m w' us = .Ok u := by
    intro g ks k hg hcg j w' hj gg hgg us' a ha
    have hA : Q.ans.contains g = false := by
      cases h' : Q.ans.contains g with
      | false => rfl
      | true =>
        obtain ⟨gg', hgg'⟩ := hGa g _ hg
        rw [(hans g h').1] at hgg'
        cases hgg'
    have e : linkGraph E O R r L Q es F g = G g := ansGraph_none hA
    have hdd : L.deadDisp R g = false := by
      cases h : L.deadDisp R g with
      | false => rfl
      | true => exact (hdead g j _ h hj).elim
    rw [e, hno0 g (hdq hg).1, appsBy_app hg] at hgg
    cases hgg
    have ha0 := ha
    obtain ⟨-, j', vs', _, hjv, ⟨w, us, n, hw, hus, hvks, hap⟩, -⟩ := appBy_some ha
    simp only [List.cons.injEq, Value.IntV.injEq] at hjv
    obtain ⟨rfl, rfl⟩ := hjv
    -- the closure runs on the arguments, which are good arguments of the type of the dispatcher
    obtain ⟨ts, u0, h5, hl, gd, m, u, hu⟩ : ∃ ts u0, erase (L.dTy R g) = .FunctionType ts u0 ∧
        us.length = ts.length ∧
        (∀ (i : Nat) t a, ts[i]? = some t → us[i]? = some a → GoodArg O R.program (LinkRep E O R.program) t a) ∧
        ∃ m u, fapply noGraph O R.program m w' us = .Ok u := by
      cases hcd : L.clsDisp R g with
      | false =>
        have hcg : L.clsDisp R g = false := hcd
        obtain ⟨gd, hl, m, u, hu⟩ := app_same_code off hO hTW
          (fun h => ⟨_, fapply_of_apply hO (hD ⟨w, hw.1.2.1⟩) h⟩) hQt hKt (fun _ => .rfl) (fun _ => .rfl) hS hEcs
          (fun s hs => hcmp s (hBt s hs)) hBK hN (hAK hg hdd hcg) (classCd_link hO.toSoundRest).1
          (hAt g ks k hg hcg j w hw) (hAt g ks k hg hcg j _ hj) hus hap
        obtain ⟨ts, h5, hts⟩ := (hdk hg hcg).2.2.2.1
        rw [hts hdd] at h5
        exact ⟨_, _, h5, hl, gd, m, u, hu⟩
      | true =>
        obtain ⟨cks, -, he, hsc⟩ := hdc hg hcd
        have hargs : ∀ i ∈ ks, (i = .int ∨ i = .bool ∨ ∃ g ts u, i = .code g ∧ L.fnTys R g = .FunctionType ts u) ∨
            ∃ s, i = .data s ∧ L.clsSorts R s = true := by
          rcases hcg.resolve_left (by simp [hcd]) with hci | hca
          · exact fun i hi => .inl (hsc hci i hi)
          · exact fun i hi => clsArgB_spec (List.all_eq_true.mp hca i hi)
        obtain ⟨hl, gd⟩ := goodArgs_cls (δ := L.clsTyD R) (O := O) (Ps := R.program) (Rep := LinkRep E O R.program)
          hO hTyC (fun g' v hv ts u he' => (hv.2.2 ts u he').1) hargs hus
        obtain ⟨hc1, -, hF1⟩ := hwc g ks k hg hcd j w hw
        obtain ⟨hc2, -, -⟩ := hwc g ks k hg hcd j _ hj
        obtain ⟨-, m0, hm⟩ := (Inox.Quotient.classGraph_applied hO hF1).1 hap
        have hcs := hc1.csame (classCd_link hO.toSoundRest).1 hc2
        rw [he] at hcs
        obtain ⟨m3, u1, h3, -⟩ := csame_apply hO hTW hcs (csames_of_cls off hCD hTyC hcodeS cks hus hus hvks hvks)
          (Inox.Truth.fapply_sound_guarded hO hTW hm)
        exact ⟨_, _, he, hl, gd, _, u1, fapply_of_apply hO (hD ⟨w, hF1⟩) h3⟩
    obtain ⟨-, B, hB, hb⟩ := id hj
    obtain ⟨hk, r', hr', gg', hg1, hg2⟩ := hAp.ok g ks k hg _ hj.1 j B hB hb us us' hus hvks 1 u
      ((Inox.Quotient.classGraph_applied hO hj.1.2.1).2 ⟨by decide, _, hu⟩)
    rw [hno0 g (hdq hg).1, appsBy_app hg] at hg1
    cases hg1
    cases ha0.symm.trans hg2
    exact ⟨us, u, ts, u0, m, hus, hvks, hk, hr', h5, hl, gd, hu⟩
  have hBase : QuotBase E O R r L Q es F := {
    hyps := hHyps
    bools := fun c f tps x y hf hp hx hy => hA.bools c f tps x y hf (fun h => by rw [hp] at h; cases h) hx hy
    predLow := fun f o g ks h hna hp => by
      have e : linkGraph E O R r L Q es F g = G g := ansGraph_none hna
      exact predLow_of_funCheck (funCheck_of_firstOrder hchk h) hp (hfn _ _ _ _ _ h).1
        (e.trans (hfn _ _ _ _ _ h).2)
    decided := hdec
    tys := hK
    typedKinds := hQt
    typedTys := hKt
    lowers := hL0.answered hO hTW hIn.src hAp hGn hnone (mergeOk_link hO hTW hC.noEq hmgc (firstOrder_tys hchk)
      (fun g hg _ _ v hn => typingSyms_true hsrc0 hg ((ansGraph_none (hansT g hg)).trans (hGt g hg)) hn v) hGmL)
    source := source_ansGraph hnone hIn.src hLem (fun _ => hIS fun _ h => ansGraph_none h)
      (qtysOk_none fun _ => by simp [Link.sig, hQL]) (fun _ => rfl)
    applies := hAps
    selects := hSel
    apps := hAp.answered hnone
    plain := q15
    held := hHG
    invs := hRI
    readInvs := hri
    base := hnone
    typing := fun g hg => (ansGraph_none (hansT g hg)).trans (hGt g hg)
    noAnswer := fun g hab ha hq => (ansGraph_none hq).trans (hAnsN g hab ha)
    codes := fun _ hp => ⟨_, _, ansGraph_some hnone (hGu _ _ hp), rfl⟩
    srcs := fun f o g ks k h => (hfn f o g ks k h).1
    answers := fun g p hg => by
      have hA : Q.ans.contains g = false := by
        cases h' : Q.ans.contains g with
        | false => rfl
        | true =>
          obtain ⟨gg', hgg'⟩ := hGa g _ hg
          rw [(hans g h').1] at hgg'
          cases hgg'
      rw [ansGraph_none hA]
      exact hGa g p hg
    appsBy := fun g ks k hg => (ansGraph_some hnone (((hno0 g (hdq hg).1).trans (appsBy_app hg))))
    fails := fun p hp => by
      obtain ⟨gg, ff, h1, h2, h3⟩ := hGnf p hp
      exact ⟨gg, ff, ansGraph_some hnone h1, ansGraph_some hnone h2, h3⟩
    syms := ⟨hSyB.1, hSyB.2.1, fun T k g A hm => ansGraph_some hnone (hGsy T k g A hm)⟩
    lifts := fun c ps b g hl' => by
      have hm : (c, ps, b, g) ∈ L.lc ++ L.lf := by
        cases h : L.lc.lookup c with
        | some q => rw [h] at hl'; cases hl'; exact List.mem_append_left _ (Inox.Lowered.mem_of_lookup h)
        | none => rw [h] at hl'; exact List.mem_append_right _ (Inox.Lowered.mem_of_lookup hl')
      refine ⟨_, (ansGraph_none (q16 _ hm).2).trans (hGl c ps b _ (lams_lc hlc hl')), fun ws vs hws => ?_⟩
      have e := lamBy_link (Gs := Gs) off hO hTW hlc (by rw [hQL]; rfl) hjf hCc hqc hclo hl' hws
      obtain ⟨-, a1, a2, j, hj, a3⟩ := lcVal_link off hO hTW hlc (by rw [hQL]; rfl) hCc hqc hclo hfl hl' hws e
      exact ⟨a1, a2, j, deadFill_ok (e.trans (congrArg _ hj)), a3⟩
    liftsDead := fun c ps b g hl => by
      have hm := Inox.Lowered.mem_of_lookup hl
      have hlc0 : L.lc.lookup c = none := (lfCheck_spec ((lamsClosed_spec hlc).2.1 _ hm).1).2.2.2.2.2.2.2.2.1
      have hl' : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) := by rw [hlc0]; exact hl
      refine ⟨_, (ansGraph_none (q16 _ (List.mem_append_right _ hm)).2).trans (hGl c ps b _ (lams_lc hlc hl')),
        fun ws hws hn => deadFill_dead hws ?_⟩
      rintro ⟨us, hus, hc, v, hv⟩
      obtain ⟨vs, hvs⟩ := lamBy_args hv
      exact hn ⟨us, vs, hus, hc, hvs⟩
    lamsClosed := hlc
    dead := fun g ks k hg gg hgg us' a ha => by
      have hA : Q.ans.contains g = false := by
        cases h' : Q.ans.contains g with
        | false => rfl
        | true =>
          obtain ⟨gg', hgg'⟩ := hGa g _ hg
          rw [(hans g h').1] at hgg'
          cases hgg'
      have e : linkGraph E O R r L Q es F g = G g := ansGraph_none hA
      rw [e, hno0 g (hdq hg).1, appsBy_app hg] at hgg
      cases hgg
      obtain ⟨-, j, vs', -, hjv, ⟨w, us, n, hw, -⟩, -⟩ := appBy_some ha
      simp only [List.cons.injEq, Value.IntV.injEq] at hjv
      obtain ⟨rfl, -⟩ := hjv
      exact not_takes_dead hful hjf hw
    lamRuns := fun c ps b g hlk ks k hg hcg vs hkd hcap j hj gg hgg us' a ha => by
      -- the lets of the link around the lambda bind values `ls` in front of `vs`
      obtain ⟨⟨-, -, hin, -⟩, hpk, -⟩ := lamsClosed_lam hlc hlk
      obtain ⟨ls, h1, h3, h4, h6, h5⟩ := letsPk_run (P := R.program) (ps := ps) (b := b) hO hqc.prim hpk hin fun z k hk => by
        obtain ⟨w, hw, h⟩ := hkd z k hk
        obtain ⟨-, -, hsc, rfl⟩ := capKd_spec hk
        refine ⟨w, hw, h, hqc.prim w (ValK.prim ?_ h)⟩
        rcases capScalar_cases hsc with e | e | e | e | ⟨sg, wd, e⟩ <;> rw [e] <;> simp [valKOf]
      rw [letsFn_eq hO (h1 0)] at hj
      have hcap1 : CapturesOk E O R L F (L.inCtx R c) ps b (ls ++ vs) := fun y w hy hw => by
        refine capOk_in hO ?_
        by_cases hm : y ∈ ((L.ld.lookup c).getD []).map Prod.fst
        · obtain ⟨w', hw', hp⟩ := h4 y hm
          rw [hw] at hw'
          cases hw'
          rw [ite_eq_left hm]
          exact hp
        · rw [ite_eq_right hm]
          rw [h3 y hm] at hw
          refine hcap y w ?_ hw
          simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at hy ⊢
          rcases hy with h1 | ⟨h1, h2⟩
          · exact .inl h1
          · exact .inr ⟨h1, free_letsE h2 hm⟩
      suffices H : ∃ us u, Has (L.sig R).kinds (quotVals E O R L es F) (.tuple ks) (.TupleV us) ∧
          VKs (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) ks us us'
            (linkCT O (linkCd O R.program) R L) ∧
          Has (L.sig R).kinds (quotVals E O R L es F) k u ∧
          VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k u a
            (linkCT O (linkCd O R.program) R L) ∧
          us.length = ps.length ∧
          BodyReads (linkSrc E O R F) O R.program (arrowRes (erase (L.dTy R g))) ps b
            (capture (.Env [] (ls ++ vs)) (.Lambda ps b)) us u by
        obtain ⟨us, u, a1, a2, a3, a4, a5, a6⟩ := H
        exact ⟨us, u, a1, a2, a3, a4, a5, bodyReads_lets hin h6 (h5 (linkSrc E O R F)) a6⟩
      clear hcap h1 h3 h4 h5 h6
      revert hj hcap1
      generalize ls ++ vs = vs
      intro hj hcap
      obtain ⟨us, u, ts, u0, m, hus, hvks, hk, hr', h5, hl, gd, hu⟩ := hRuns g ks k hg hcg j _ hj gg hgg us' a ha
      refine ⟨us, u, hus, hvks, hk, hr', ?_, ?_⟩
      · simp only [lamClo, capture] at hu
        rw [fapplyA_closure] at hu
        split at hu
        · cases hu
        split at hu
        · next hb =>
          rw [← param_ids_length]
          exact Classical.byContradiction fun h => by
            rw [Inox.Typing.bind_all_stuck_of_length _ _ h] at hb; cases hb
        · cases hu
        · cases hu
      · rw [h5]
        exact hlb c ps b g hlk vs hcap _ _ h5 hj.1 us hl gd m u hu
    lamCaps := hcp
    codeRuns := fun g ks k hg hr j w hj gg hgg us' a ha => by
      have hcg : L.clsDisp R g = false ∨ L.codeRes R k = true ∨
          ks.all (clsArgB (L.fnTys R) (L.clsSorts R)) = true := by
        simpa only [Link.runsB, Bool.or_eq_true, Bool.not_eq_true', or_assoc] using hr
      obtain ⟨us, u, -, -, m, h1, h2, h3, h4, -, -, -, h5⟩ := hRuns g ks k hg hcg j w hj gg hgg us' a ha
      exact ⟨us, u, m, h1, h2, h3, h4, h5⟩
    codeOne := hcodeU
    clsData := hCD
    holdOne := fun g ks k hg hc hmx _ _ _ _ hv hx hy t1 t2 hU => by
      have hkB := (hdc hg hc).2.1.resolve_left fun h => by
        simp only [Link.mixRes, h, Bool.not_true, Bool.false_and, Bool.false_eq_true] at hmx
      refine hold_unique hHyps.dataOk hHD hcodeU (fun k h _ _ _ _ ha hx hy t1 t2 hU =>
        (hHyps.veq_iff (hB0 h).2.2.1 (hB1 h) ha ha hx hy (qArgF_spec hU).1 (qArgF_spec hU).2 t1 t2).1
          (Inox.Quotient.veq_refl hHyps.sound hHyps.laws.bool (hHyps.bools (hB1 h) ha))) (hKR hg hc hkB.2.2) hv hx hy t1 t2
          (hU.imp id fun ⟨s, e⟩ => ⟨s, e, ?_⟩)
      subst e
      exact mixRes_holds (hdisp _ _ hg).1 hg hc hmx
    wraps := wrapsLink_of q11w
    disp := fun g ks k hg hcg gg hgg vs v hv => by
      have hA : Q.ans.contains g = false := by
        cases h' : Q.ans.contains g with
        | false => rfl
        | true =>
          obtain ⟨gg', hgg'⟩ := hGa g _ hg
          rw [(hans g h').1] at hgg'
          cases hgg'
      have e : linkGraph E O R r L Q es F g = G g := ansGraph_none hA
      rw [e, hno0 g (hdq hg).1, appsBy_app hg] at hgg
      cases hgg
      obtain ⟨-, j, vs', -, -, -, -, r0, ⟨w, us, n, hw, hus, hvks, hap⟩, hvk⟩ := appBy_some hv
      exact ⟨k, r0, repKind_mono hBt (hdk hg hcg).2.1, (hAgr hg hw hw hus hus hvks hvks hap).1, hvk, (hdp hg).2⟩ }
  have hGlf : ∀ q ∈ L.lf, G q.1 ≠ none := fun q hq => by
    obtain ⟨c, ps, b, h⟩ := q
    obtain ⟨⟨ps', b', h'⟩, hl⟩ := Inox.Typing.lookup_of_mem' (c := c) (v := (ps, b, h)) hq
    have hlc0 : L.lc.lookup c = none := (lfCheck_spec ((lamsClosed_spec hlc).2.1 _
      (Inox.Lowered.mem_of_lookup hl)).1).2.2.2.2.2.2.2.2.1
    have hl' : (L.lc.lookup c <|> L.lf.lookup c) = some (ps', b', h') := by rw [hlc0]; exact hl
    rw [hGl c ps' b' _ (lams_lc hlc hl')]
    simp
  have hGυ : ∀ q ∈ L.υ, G q.2 ≠ none := fun q hq => by rw [hGu _ _ hq]; simp
  -- the invariants of the sorts without quotients hold of the lowerings of their values
  have hIL : InvLowR C.rep (linkCd O R.program) O R.program (linkProgram R r L) (L.sig R).ctors (ownInvFn R r L) ∧
      InvLow (linkCd O R.program) O R.program (linkProgram R r L) (L.sig R).ctors (ownInvFn R r L) := by
    have h := hchk
    simp only [firstOrderCheck, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨htyped, -⟩⟩, -⟩, -⟩ := h
    have hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true := by
      unfold linkCheckOn at hl
      simp only [Bool.and_eq_true] at hl
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
        -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hl
      exact hdm
    simp only [typedCheckW, Bool.and_eq_true] at htyped
    refine ownInv_low hO hTW hsrc0 (invsOn_of_read hO hTW hheld hri hHQ hHG hRI) hL0 hIn.src hAp
      hnoE hdm (refCtors_of (K := (L.sig R).cmap) htyped.1.1) hflat (fun c tps vs h => ?_) hHas
    · rw [hCrep]
      exact chosenRep_own h tps vs
  -- the variables of quotients are their own classes, on a graph that answers the class functions
  have hOv : ∀ {G1 : Graph}, (∀ c g s θ k, Q.absAt c θ = some g → L.ctorKinds R c θ = some (s, [k]) →
      G1 g = some (absBy ((L.sig R).partInv c) (L.sig R).cmap (quotVals E O R L es F) (linkCodes E O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) (linkLows r L) c θ s k)) → ∀ a g, (a, g) ∈ quotOwnParts R r L xq →
      ∃ x y k T, x ∈ R.vars.map Prod.fst ∧ L.ctx R x = some (.Variable y, k) ∧ (queryVars r).lookup y = some T ∧
        ∀ v v', Has (L.sig R).kinds Cd k v →
          VK (L.sig R).cmap C k v v' (linkCT O (linkCd O R.program) R L) → HasV (dataOf r) v' T →
          ∀ env, lookup_var (env_vars env) y = .Ok v' → ∃ U w w', EqTy (dataOf r) U ∧
            (∀ m, feval G1 O (linkProgram R r L) m env a = .Ok w) ∧ HasV (dataOf r) w U ∧ HasV (dataOf r) w' U ∧
            trV (dataOf r) w' = trV (dataOf r) w ∧
            ∀ m, 1 ≤ m → ∀ tys, fcall G1 O (linkProgram R r L) m g [] tys [w] = .Ok w' := by
    intro G1 hGq a g h
    simp only [quotOwnParts, hQL, List.mem_flatMap] at h
    obtain ⟨⟨c, θ, g'⟩, -, h⟩ := h
    dsimp only at h
    split at h
    swap
    · cases h
    next s k c' f h1 h2 h3 =>
    split at h
    swap
    · cases h
    next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, h13⟩ := hc
    have h7 : es.contains s = true := (hxq _ h7).elim
      (fun h => by simp only [quotXq, Bool.and_eq_true] at h; exact h.1) fun h => by simp [fnXq] at h
    obtain ⟨⟨x, Tx⟩, hx, h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    swap
    · cases h
    next y k' hctx =>
    split at h
    swap
    · cases h
    next T hl =>
    obtain ⟨⟨a', k1, T1⟩, hm, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    swap
    · cases h
    next s' =>
    split at h
    swap
    · cases h
    next hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hT⟩ := hs
    have hT := tysEqB_eq hT
    simp only [List.cons.injEq, and_true] at hT
    subst hT
    refine ⟨x, _, _, _, List.mem_map_of_mem hx, hctx, hl, fun v v' hv hvk hT env henv => ?_⟩
    obtain ⟨u1, w, hw, hu1, hk1, hwT⟩ := tupParts_low (G := G1) (P := linkProgram R r L) (env := env) hm
      (fun m => by rw [fevalA]; exact henv) hv hvk hT
    obtain ⟨w', a1, a2, a3⟩ := own_low hBase h1 h2 h3 rfl h7 h8
      (fun d' hd he p hp => (h13 d' hd).resolve_left (fun h => h he) p hp) hu1 hk1 hwT
    exact ⟨_, w, w', eqTy_of_check hBase.hyps.dataOk h9, hw, hwT, a2, a3,
      fun m hm tys => by rw [fcall_graph (hGq _ _ _ _ _ h6 h1) (by omega)]; exact a1⟩
  -- the representatives of the values of the variables that hold function values have their types, and the dispatchers
  -- take codes of these function values
  have hVh : ∀ v ∈ vs, ∀ T ∈ R.vars.map Prod.snd, HeldComps O L R T v fun s Us u =>
      (∀ w, RepV C.rep u w → ∃ E, O.has_type R.program (.Env [] E) w (.ADTType s Us) = true) ∧
      Has (L.sig R).kinds Cd (.data (L.nm s (erase_all Us))) u := by
    rintro v0 hv _ hT s Us v hu hn ⟨n, hcl⟩ ⟨E', ht⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
    have hh : L.heldVar R (.ADTType s Us) = true := by
      have h := compsAll_at hu (fun _ h => by cases h) (hnf0 p hp)
      simpa only [hn, Bool.not_true, Bool.false_or] using h
    have hv0 := held_codeTy off hO hTW hψck hh hcl ht
    simp only [Link.heldVar] at hh
    rcases Bool.or_eq_true_iff.mp hh with hh | hh
    swap
    · -- the datatype holds values of quotients too, whose representatives have their types
      have hels : ∀ T, ElTyOf (heldTyList R.ctors R.sorts 100 [.ADTType s Us]) T → plainElTy T = false →
          setElOk R L es T = true := by
        have h := compsAll_at hu (fun _ h => by cases h) (List.all_eq_true.mp qEls p hp)
        simp only [hn, hh, Bool.not_true, Bool.false_or, List.all_eq_true] at h
        rintro T (hT | ⟨U, hT⟩) hp
        · simpa [hp] using h _ hT
        · simpa [hp] using h _ hT
      simp only [Link.heldMix, Bool.and_eq_true] at hh
      obtain ⟨⟨⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h5⟩, h6⟩, h7⟩, h8⟩, h4⟩ := hh
      have hcT : closedIn (99 + 1) [] (.ADTType s Us) = true := by rw [closedIn]; exact h5
      have hh := hTypedK _ _ _ _ ht hv0
      refine ⟨fun w hw => ⟨[], typed_repV (M := L.μ.map fun p => (unRich p.1, p.2)) hO hTW (hCrep ▸ hRT)
        (hCrep ▸ repsSmaller_chosen hO hA.laws fun h h' => hQ.inj h h') (fun c s' fs hc tps inv hs θ vs => ?_)
        (by rw [List.map_map]; exact h6) (fun T hT hp vs ws hr h1 h2 hd => by
          -- the representatives of distinct values of quotients are distinct
          have h := hels T hT hp
          simp only [setElOk, Bool.and_eq_true, Option.any_eq_true] at h
          obtain ⟨⟨hct, hin⟩, k, hk, hr1, hs⟩ := h
          have has : ∀ v, O.has_type R.program (.Env [] []) v T = true →
              Has (L.sig R).kinds Cd k v ∧ contains_function v = false := fun v ht => by
            have h := has_cd_mono (Cd1 := CodeTy O R L) (Cd2 := { CodeTy O R L with coll := fun _ => True })
              (fun _ _ h => h) (fun _ h => h) (fun _ _ => trivial)
              (innerTy_has hO hTW hk hin rfl ⟨tcv_of_clTy hO hTW hct ht, fun h => absurd h off⟩ ht)
            have hf := static_noClo (fun s v hs h => dataKind_noClo hs h) h hs
            exact ⟨hHas k v T _ ht hf h, hf⟩
          exact Inox.Lowered.dist_of_repVs hO hQ hrepK hA.laws hA.laws.bool hA.equal (hCrep ▸ hr)
            (repKind_le (fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h; exact h.1) hr1)
            (fun v hv => (has v (h1 v hv)).1)
            (fun v hv => ⟨hHyps.bools hr1 (has v (h1 v hv)).1, (has v (h1 v hv)).2⟩)
            (fun w hw => hHyps.bools hr1 (has w (h2 w hw)).1) hd) _ (Nat.lt_succ_self _)
        (heldTyList_sub _ _ _ _ _ List.mem_cons_self) hw (has_type_closedC hTW.toAnswered hcT ht)⟩, ?_⟩
      · rw [hCrep]
        exact chosenRep_own (by simp [sort_equality, InputRead.program, hc, hs]) θ vs
      · refine has_heldK (nc := L.dataKind R) (Cd := Cd)
          (dc := ((L.heldIds R 100 [L.nm s (erase_all Us)]).flatMap fun i => (L.ctorFields R i).flatMap fun p => codesIns [] p.2).eraseDups)
          (Cd0 := ⟨(CodeTy O R L).code, TypedData O R.program (L.ctorKinds R) Bt, Inox.Lowered.Dist O R.program⟩) (fun c tps i ks hk _ hD => ?_) (fun i u hn h => ?_) (fun g w h => codeTy_clo h)
          (fun _ h => h) (fun _ h => h) hh (Bool.or_eq_true_iff.mpr (.inr h7)) fun g w hg hc hw => ?_
        · obtain ⟨fs, hc, rfl, rfl⟩ := clsSorts_kinds hk
          have h := List.all_eq_true.mp (List.all_eq_true.mp h8 i (List.contains_iff_mem.mp hD)) _
            (Inox.Quotient.lookup_ctor_spec hc).1
          simpa using h
        · have hc := dataKind_noClo hn h
          exact has_noClo_code
            (Cd := Cd) (Cd0 := ⟨(CodeTy O R L).code, TypedData O R.program (L.ctorKinds R) Bt, Inox.Lowered.Dist O R.program⟩) (fun g v h => by
            obtain ⟨_, _, _, rfl⟩ := codeTy_clo h
            simp [contains_function]) (fun _ h => h) (fun _ h => h) h hc
        · have h := List.all_eq_true.mp h4 g hg
          simp only [Bool.and_eq_true] at h
          exact hfh v0 hv g _ (holds_compAt hu hw) h2 (List.contains_iff_mem.mp h.1) h.2 hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hh
    obtain ⟨⟨⟨⟨hnf, h1⟩, h2⟩, h3⟩, h4⟩ := hh
    obtain ⟨_, _, ⟨⟩, hi, hfn⟩ := fnSort_of_var (by simpa using hnf)
    have h := (fnSort_of_has_type hO hTW hψck hfn hi hcl
      (fun ht ha => tysEqB_eq (by simpa [ht, ha] using h3)) ht).1
    have hh := has_cd_mono (Cd2 := CodeTy O R L) CodeTyE.codeTy (fun _ h => h) (fun _ h => h) h
    have hcl : ∀ g w, CodeTy O R L g w → Inox.Lowered.isLeaf w = true := fun g w h => by
      obtain ⟨_, _, _, rfl⟩ := codeTy_clo h
      rfl
    refine ⟨fun w hw => repV_cls (Dc := L.clsSorts R) hTyC.kinds (fun c tps s ks vs hT hs => ?_) hcl hh (by simpa only [clsLK] using h1)
      hw ▸ ⟨E', ht⟩, ?_⟩
    · obtain ⟨-, -, -, -, h⟩ := hTyC.sorts c tps s ks hT hs
      rw [hCrep]
      exact chosenRep_own h tps vs
    · refine has_cls_code (Dc := L.clsSorts R) (dc := L.clsCodes R)
        (Q := fun x => ∀ f, Inox.Quotient.Holds x f → Inox.Quotient.Holds v f) hTyC.kinds hCD.codes
        (fun vs y h hy f hf => h f (.tuple hy hf)) (fun c tps vs y h hy f hf => h f (.adt hy hf)) hcl
        (fun g w hg hc hq => ?_) hCdD hh (by simpa only [clsLK] using h1) (fun g hg => by simpa only [codesIn] using hg)
        (.inl fun _ h => h)
      obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hc
      have h := h4 g hg
      exact hfh v0 hv g _ (holds_compAt hu (hq _ (.fn ps b e))) h2 (List.contains_iff_mem.mp h.1) h.2 hc
  -- the link lowers the input on the graph that answers no function of `Q.ans`, and then on the one that does
  have model := fun {G1 : Graph} [G1.Reads] [G1.Unfolds] hGq hL hIn hGt hGf hGlf hGυ hNS hAp hGa hGm hGc hUp1 hSy => firstOrder_model off hful hO hRsp hTW hTQ hsrc0 hchk
    hft hSE hinst (Gs := Gs) (G := G1) (C := C) (Cd := Cd) hflat (fun _ h => h)
    (hCrep ▸ repsSmaller_chosen hO hA.laws fun h h' => hQ.inj h h') (hCrep ▸ hRT) hGT (hCrep ▸ hRO)
    hvG hL hIn hGt hGf hGlf hGυ hNS (hOwnS hBase) (hdflt hBase) (hInvS hBase hL hIn.src hAp) (hOv hGq) hvsT hbs
    (fun x Tx y k v v' a z B p w hx hctx hv => (hRefS hBase).1 x Tx y k v v' a z B p w hx hctx (hbe ▸ hv))
    (fun x Tx y k v v' a U z p w hx hctx hv => (hRefS hBase).2 x Tx y k v v' a U z p w hx hctx (hbe ▸ hv)) hHas
    (fun x T g v hT hf hx hv => hfv x T g v hT hf hx (hbe ▸ hv)) hVh hAp hGa hGm hGc hGsol hUp1 hIL hSy
    (fun k v w v' w' m hk => (hxq k hk).elim (hBase.hyps.quotExt hTW.toAnswered k v w v' w' m)
      (fnXq_ext (Cd := Cd) off hO hEC hTW hflat (fun _ _ h => h.1) k v w v' w' m))
  obtain ⟨-, hU0, -⟩ := model (G1 := G) (fun c g s θ k h hk => by
      have hk' : (L.sig R).kinds c θ = some (s, [k]) := hk
      simp only [G, quotGraph, Quots.absAt_find h, hk']) hL0 hIn hGt hGf hGlf hGυ hNS hAp (fun g p h => by obtain ⟨_, h⟩ := hGa g p h; rw [h]; simp)
    (fun m hm => ⟨by rw [(hGmB m hm).2.1]; simp, by rw [(hGmB m hm).2.2]; simp⟩) hGcB
    (by obtain ⟨up, h1, h2, -⟩ := hUp hBase; exact ⟨up, h1, h2⟩) hSyB
  simp only [sourceCheck, Bool.and_eq_true] at hsrc0
  have hDf := foData_of_check hsrc.1.1.1.1
  have hDk := dataOk_of_check hsrc.1.1.1.1
  have hP0 : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) :=
    progTy_of_checkR (O := O) (L.refinements R) hDk hDf hsrc.1.1.1.2 hsrc.1.1.2
      (fun e he => .inl (hnoE e he)) hU0 (freeSigs_prop r)
  obtain ⟨vs', h1, h2, h3, bs', h5, h6, h7⟩ := model (G1 := linkGraph E O R r L Q es F)
    (fun _ _ _ _ _ h hk => linkGraph_abs hnone h hk) hBase.lowers
    (hIn.answered hnone (fun _ => hIS fun _ h => ansGraph_none h)
      (qtysOk_none fun _ => by simp [Link.sig, hQL]) hLem (fun _ => rfl)) hBase.typing
    (fun s hs => by
      cases h : Q.ans.contains s.name with
      | true => exact .inr (graphTy_answered hO hty (sigOk_of_check hDk hDf hsrc.1.1.1.2) hP0
          (List.mem_append_right _ hs) h (freeSigs_prop r s hs))
      | false => exact (hGf s hs).imp (fun h' => (ansGraph_none h).trans h') fun ⟨gg, h1, h2⟩ =>
          ⟨gg, (ansGraph_none h).trans h1, h2⟩)
    (fun q hq => by
      rw [ansGraph_none (q16 _ (List.mem_append_right _ hq)).2]
      exact hGlf q hq)
    (fun q hq => by
      rw [ansGraph_none (qυ _ hq).1.2]
      exact hGυ q hq)
    (fun s hs h => by
      cases hA : Q.ans.contains s.name with
      | true => exact .inl (answersNS_answered hO hty (sigOk_of_check hDk hDf hsrc.1.1.1.2) hP0
          (List.mem_append_right _ hs) hA h)
      | false =>
        rcases hNS s hs h with ⟨gg, h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨gg, ansGraph_some hnone h1, h2⟩
        · exact .inr ⟨(ansGraph_none hA).trans h1, h2⟩)
    hBase.apps
    (fun g p h => by
      obtain ⟨gg, h⟩ := hGa g p h
      rw [show linkGraph E O R r L Q es F g = some gg from ansGraph_some hnone h]; simp)
    (fun m hm => ⟨by rw [(hGmL m hm).2.1]; simp, by rw [(hGmL m hm).2.2]; simp⟩)
    (fun c ps b h hl => by
      obtain ⟨gc, h1, h2⟩ := hGcB c ps b h hl
      have hA := (q16 _ (List.mem_append_left _ (Inox.Lowered.mem_of_lookup hl))).2
      exact ⟨gc, (ansGraph_none hA).trans h1, h2⟩)
    (by obtain ⟨up, h1, -, h3⟩ := hUp hBase; exact ⟨up, h1, h3⟩)
    ⟨hSyB.1, hSyB.2.1, fun T k g A hm => ansGraph_some hnone (hGsy T k g A hm)⟩
  have h8 : ∀ c ps b g, L.lc.lookup c = some (ps, b, g) → R.codes (.Lambda ps b) = true ∧
      L.ld.lookup c = none ∧ CapKinds R L c bs ∧
      CapturesOk E O R L F (L.capCtx R c) ps b bs ∧ ∃ j, lookup_var bs' c = .Ok (.IntV j) ∧
        TakesCode CT C Cd g j (lamClo ps b [] (bs.map (mapBind (linkCap E O R F)))) ∧
        ∃ ws, List.Forall₂ (fun p w' => lookup_var bs' p.2 = .Ok w') ((L.la.lookup c).getD []) ws ∧
          List.Forall₂ (fun p w' => ∃ w, lookup_var bs p.1 = .Ok w ∧ LamArgV CT (L.sig R) C Cd c p.1 w w')
            ((L.la.lookup c).getD []) ws ∧
          ∀ gg, linkGraph E O R r L Q es F c = some gg → gg ws = .Ok (.IntV j) := fun c ps b g hl => by
    obtain ⟨gc, ws, v, e1, e0', e2, e3, e4⟩ := h7.2.2 c ps b g hl
    have e1' := e1
    have hA := (q16 _ (List.mem_append_left _ (Inox.Lowered.mem_of_lookup hl))).2
    rw [ansGraph_none hA, hGl c ps b _ (lams_lc hlc (by rw [hl]; rfl))] at e1
    cases e1
    have e0 := lamBy_link (Gs := Gs) off hO hTW hlc (by rw [hQL]; rfl) hjf hCc hqc hclo (by rw [hl]; rfl) e2
    cases (deadFill_ok e0).symm.trans e3
    obtain ⟨a1, ak, a2, j, hj0, a3⟩ :=
      lcVal_link off hO hTW hlc (by rw [hQL]; rfl) hCc hqc hclo hfl (by rw [hl]; rfl) e2 e0
    cases hj0
    obtain ⟨-, -, hlcl, -⟩ := lamsClosed_lam hlc (show (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) by
      rw [hl]; rfl)
    have hld : L.ld.lookup c = none := hlcl (by rw [hl]; simp)
    rw [hld] at a2 a3
    simp only [Option.getD_none, letsE, List.foldr_nil, letsFn_nil hO] at a2 a3
    refine ⟨a1, hld, ak, a2, _, e4, ?_, ws, e0', e2, fun gg hgg => ?_⟩
    · rw [hld]
      simp only [Option.getD_none, letsFn_nil hO]
      exact a3
    · cases e1'.symm.trans hgg
      exact e3
  have hvty : ∀ x T v, R.vars.lookup x = some T → lookup_var bs x = .Ok v →
      O.has_type R.program (.Env [] bs) v (R.tyOf x T) = true := fun x T v hx hv => by
    have hl := lookup_map_ty (f := R.tyOf) hx
    obtain ⟨v', hv', hT⟩ := bind_lookup_typed (Q := fun v T =>
        (OfTy R.ctors R.sorts (sigPlain T) v ∧ O.has_type R.program (.Env [] (R.bindsOf vs)) v T = true ∧
          isFnTy T = false) ∨ (O.has_type R.program (.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true))
      (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs
      (by simpa [Function.comp_def] using hbs) (by simpa [Function.comp_def] using hvsT) x _ hl
    rw [hv] at hv'
    cases hv'
    rw [← hbe]
    rcases hT with h | h
    · exact h.2.1
    · exact h.1
  exact ⟨vs', { toQuotBase := hBase, vars := ⟨bs, bs', h5, h6, h7.1, h8, hvty⟩, atoms := by
                  intro bs1 hb
                  rw [show queryVars r = _ from rfl, h5] at hb
                  cases hb
                  exact h7.2.1 },
    fun e he => by
      cases h : Q.ans.contains (sigOf e).name with
      | true =>
        refine ⟨.inr ?_, fun h => by cases h⟩
        have h0 := (hans _ h).2 e he rfl
        simp only [ansEqOk, Bool.and_eq_true, Bool.not_eq_true'] at h0
        obtain ⟨⟨⟨⟨a1, a2⟩, -⟩, -⟩, -⟩ := h0
        exact ⟨a1, a2, answersNS_answered hO hty (sigOk_of_check hDk hDf hsrc.1.1.1.2) hP0
          (List.mem_append_left _ (List.mem_map_of_mem he)) h, graphTy_answered hO hty (sigOk_of_check hDk hDf hsrc.1.1.1.2) hP0
          (List.mem_append_left _ (List.mem_map_of_mem he)) h a2⟩
      | false =>
        have h : linkGraph E O R r L Q es F (sigOf e).name = none := (ansGraph_none h).trans (hnoE e he)
        exact ⟨.inl h, fun _ => h⟩, h1, h2, h3⟩

end
end Inox.Joined
