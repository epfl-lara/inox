/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Dispatchers
public import Inox.Joined.Applications.Refined
public import Inox.Joined.Applications.SameResults
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.FnLink
public import Inox.Joined.KindTyped
public import Inox.Joined.FnResults
public import Inox.Joined.LowTyped
public import Inox.Joined.RichGuard
public import Inox.Joined.ArgLow
public import Inox.Joined.EraseKinds
public import Inox.Bridge.Complete
public import Inox.Joined.ChainLower
public import Inox.Joined.ClassLower
public import Inox.Joined.SameTrV
public import Inox.Joined.ClassClo
public import Inox.Joined.LamTREval
public import Inox.Joined.Read
public import Inox.Joined.DiffInput
public import Inox.Joined.Down
public import Inox.Joined.Fails
public import Inox.Joined.ForallData
public import Inox.Joined.ForallRef
public import Inox.Lowered.CapInj
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.SplitSound
public import Inox.Joined.InvLow
public import Inox.Joined.PerSelf
public import Inox.Joined.Held
public import Inox.Joined.Mk
public import Inox.Joined.LamRen
public import Inox.Joined.PathTy
public import Inox.Joined.Parts
public import Inox.Joined.InBs
public import Inox.Joined.InstTyping
public import Inox.Joined.LetVals
public import Inox.Joined.ScopedTyping
public import Inox.Joined.Admissible
public import Inox.Joined.LamInstances
public import Inox.Joined.LamHasType
public import Inox.Joined.FnArgs
public import Inox.Joined.FnTyErase
public import Inox.Joined.FnSorts
public import Inox.Joined.FnClo
public import Inox.Joined.PropCodes
public import Inox.Joined.CollParams
public import Inox.Joined.GuardElem
public import Inox.Joined.GuardFn
public import Inox.Joined.GuardLink
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.QueryGuards
public import Inox.Joined.ForallTyped
public import Inox.Joined.ForallProps
public import Inox.Joined.SetGuard
public import Inox.Joined.ElemGuard
public import Inox.Joined.TupleGuard
public import Inox.Reached.Sound
public import Inox.Rules.TypingFacts
public import Inox.TypedTerms.Linked
public import Inox.TypedTerms.Witnessed
public import Inox.TypedTerms.Compared
public import Inox.TypedTerms.PredLinked
public import Inox.TypedTerms.Build
public import Inox.TypedTerms.Values
public import Inox.TypedTerms.Witness
public import Inox.Joined.FalseSound
public import Inox.Joined.WitVals
public import Inox.Joined.TruthVals
public import Inox.Joined.PiDepSound
public import Inox.Joined.WitFns
public import Inox.Joined.TupleSel
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.ExtKinds
public import Inox.Joined.WitLink
public import Inox.Joined.KindClasses
public import Inox.Joined.LamSim
public import Inox.Joined.LinkCodes
public import Inox.Joined.ParamSyms
public import Inox.Joined.Chosen
import all Inox.FEval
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

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]
open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)
variable {fe : FunctionEquality} {cd : Ty → Value → Int} {D : List Data}
variable {H : Ty → Bool} {ds : Insts} {CT : DCodes}

/-- The graph `G` answers the typing symbols of the types that mention variables (`Link.tysD`) by the
typing of these where the variables of the input have the values `E`, which gives each one, and others,
such as those of the query that witness parameters of quantifiers, some values `W`. -/
def DepGraph (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (G : Graph)
    (E : List Binding) : Prop :=
  (∀ p ∈ R.vars, ∃ v, lookup_var E p.1 = .Ok v) ∧ ∃ W, ∀ g g0 k T δ, L.tys.find? (·.1 == g) = none → L.tysD.find? (·.1 == g) = some (g0, k, T, δ) →
    G g = some (typingGS (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program)) T)
      (.Env [] (depEnv O R (E ++ W) δ)) k T)

/-- A solution of an input gives each of its variables a value. -/
theorem inputVars_bound {O : Oracle} {R : InputRead} {vs : List Value} {bs : List Binding}
    (hsol : InputSolution O R vs) (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∀ p ∈ R.vars, ∃ v, lookup_var bs p.1 = .Ok v := by
  intro p hp
  cases h : R.vars.lookup p.1 with
  | none => exact absurd (List.lookup_eq_none_iff.mp h p hp) (by simp)
  | some T =>
    obtain ⟨v, hv, -⟩ := Inox.TypedTerms.inputVars_typed hsol hbs (p.1, R.tyOf p.1 T)
      (List.mem_filterMap.mpr ⟨p, hp, show Option.map _ (R.vars.lookup p.1) = _ by rw [h]; rfl⟩)
    exact ⟨v, hv⟩

open Eo SmtEval Smtm in
/-- The typed terms of the query of `r`, which the link `L` gives it from the input `R`: its
variables, and the terms of constructors without fields that typing symbols are called on. -/
def typedRefs (R : InputRead) (r : TermSteps) (L : Link) : List Inox.TypedTerms.TRef :=
  Inox.TypedTerms.queryRefs R.total (dataOf r) R.ctors R.sorts (L.sig R).cmap
    (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
    ((r.typingCalls.map __eo_to_smt).filterMap fun
      | .eq _ (.Apply _ t) => some t
      | _ => none).eraseDups

open Eo SmtEval Smtm in
/-- How many steps the clauses of the typings take from the terms `rs`: as many as their types are
deep, and as the script has selections and definitions to follow. They end where no step gives a
new term. -/
def typedDepth (sc : Inox.TypedTerms.Scan) (rs : List Inox.TypedTerms.TRef) : Nat :=
  (rs.map fun r => tyDepth r.T).foldr max 0 + sc.sels.length + sc.defs.length + sc.subs.length

open Eo SmtEval Smtm in
/-- The link that `linkCheckAt` holds of where `linkCheck` holds of `L`: `L`, without the
refinements of the results of calls or with them. -/
def Link.accepted (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  if (L.refsOf R).isEmpty || lemsCheck R r { L with ur := [] } && linkCheckAt R r { L with ur := [] }
  then { L with ur := [] }
  else L.withRefs R r

theorem accepted_cases (L : Link) (R : InputRead) (r : TermSteps) :
    L.accepted R r = { L with ur := [] } ∨ L.accepted R r = L.withRefs R r := by
  unfold Link.accepted; split
  · exact .inl rfl
  · exact .inr rfl

theorem linkCheckAt_accepted {R : InputRead} {r : TermSteps} {L : Link}
    (h : linkCheck R r L = true) : linkCheckAt R r (L.accepted R r) = true := by
  replace h := (Bool.and_eq_true_iff.mp h).2
  unfold Link.accepted
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  split
  · next hc =>
    rcases h with h | h
    · exact h.2
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hc | hc
      · rw [h.1] at hc; cases hc
      · exact hc.2
  · next hc =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at hc
    rcases h with h | h
    · exact absurd h hc.2
    · exact h.2.2

/-- The lemmas of the link that the check accepts are lowered to those of the query. -/
theorem lemsCheck_accepted {R : InputRead} {r : TermSteps} {L : Link}
    (h : linkCheck R r L = true) : lemsCheck R r (L.accepted R r) = true := by
  replace h := (Bool.and_eq_true_iff.mp h).2
  unfold Link.accepted
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  split
  · next hc =>
    rcases h with h | h
    · exact h.1
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hc | hc
      · rw [h.1] at hc; cases hc
      · exact hc.1
  · next hc =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at hc
    rcases h with h | h
    · exact absurd h hc.2
    · exact h.2.1

theorem lemsCheck_inBs (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    lemsCheck R r (L.withInBs bs) = lemsCheck R r L := by
  unfold lemsCheck Link.lemPairs Link.lemLow Link.predSb Link.predPairs
  simp only [sig_inBs, freeBodies_inBs]
  rfl

open Eo SmtEval Smtm in
/-- What a predicate that evaluates to true gives of the terms that its variables have: its
translation at them. The lowering is that of the link that the check accepts, which the code finds once
where it names this function rather than for each predicate: hence the inlining, before the compiler adds
the parameters of the predicates to it. -/
@[macro_inline] def linkPredEval (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.PredTr :=
  Inox.TypedTerms.predTr (Inox.TypedTerms.linkPred R r (L.accepted R r))

/-- The kind `k` is one of the values of the primitive type `T`, which are lowered to themselves. -/
def primKindTy (k : LK) : Ty → Bool
  | .RefinementType _ T _ => primKindTy k T
  | .IntegerType => (k matches .int | .prim)
  | .BooleanType => (k matches .bool | .prim)
  | .RealType => (k matches .real | .prim)
  | .StringType => (k matches .str | .prim)
  | .BVType s w => (k matches .prim) || match k with
    | .bv s' w' => s == s' && w == w' && decide (0 < w)
    | _ => false
  | _ => false

/-- The sort `s` at the type arguments `θ` is of `dsorts`, and none whose values are lowered along the
types of their fields (`Link.rich`). -/
def Link.plainInst (L : Link) (R : InputRead) (s : Id) (θ : List Ty) : Bool :=
  (L.sig R).dsorts s θ && !L.rich ((L.sig R).instOf s θ)

/-- The kind `k` is that of the instance by `inst` of a sort of `ds`, those of the datatypes without
function values, that is the type `T`, or that `T` refines. -/
def dataKindTy (ds : Id → List Ty → Bool) (inst : Id → List Ty → Id) (k : LK) : Ty → Bool
  | .RefinementType _ T _ => dataKindTy ds inst k T
  | .ADTType s Us => (match k with
      | .data i => i == inst s (erase_all Us)
      | _ => false) && ds s (erase_all Us) && closedTys Us
  | _ => false

/-- The kind that the values of the type `T` of the input are lowered at along the type: that of the types of
elements (`ekOf`), and of the types with function values inside (`Link.gk`). -/
def Link.elKind (L : Link) (R : InputRead) (T : Ty) : Option LK :=
  (ekOf L.τ (L.witDs R) T).or (L.gk R T)

/-- The values of the type `T` of the input, one of datatypes, sets, maps or tuples whose parts may have
refined types and hold function values, are lowered along the type, to values of the kind `k` and of the
type `A` of the query. -/
def Link.lowEl (L : Link) (R : InputRead) (D : List Data) (T : Ty) (k : LK) (A : Ty) : Bool :=
  (L.elKind R T).any (·.eqB k) && ekTyOk D L.τ L.τs L.μ T && tyEq 100 (Inox.Joined.lowTy L.τs L.μ T) A

/-- The values of the type `T` of the input have lowerings of the kind `k` and of the type `A` of the
query: `A` is the sort of a type of scalars or of datatypes, or of tuples of such types and of types
of function values, or `T` is a type of function values, which are lowered to codes, of the
dispatcher of `k` if it is one, or they are lowered along the type (`Link.lowEl`). -/
def Link.lowTy (L : Link) (R : InputRead) (D : List Data) (T : Ty) (k : LK) (A : Ty) : Bool :=
  L.lowEl R D T k A || (fieldTyOk L.μ T A || tupTyOk D L.μ T A) && ((k matches .any) || primKindTy k T ||
      dataKindTy (L.plainInst R) (L.sig R).instOf k T) ||
    isFnTy T && tyBeq A .IntegerType && match k with
      | .any => true
      | .code g => tyEq 100 (erase T) (erase (L.dTy R g))
      | _ => false

/-- The lowerings, at the kind `k'` of a typing symbol, of the values of the type `T` of the input have the SMT
values of lowerings at the kind `k` that are of the type `A` of the query (`Inox.TypedTerms.UpOk`). -/
def Link.upTy (L : Link) (R : InputRead) (T : Ty) (k' k : LK) (A : Ty) : Bool :=
  k'.plain && (fieldTyOk L.μ T A && ((k matches .any) || primKindTy k T ||
      dataKindTy (L.plainInst R) (L.sig R).instOf k T) ||
    isFnTy T && tyBeq A .IntegerType && (k matches .any) ||
    -- a type of the link up to the names of the variables that it binds, such as the refinement of the
    -- elements of a datatype that a typing symbol reads with other names, at the kinds of the first disjunct
    L.μ.any fun p => tyAlphaV p.1 T && fieldTyOk L.μ p.1 A && ((k matches .any) || primKindTy k p.1 ||
      dataKindTy (L.plainInst R) (L.sig R).instOf k p.1))

/-- What the link gives of the values of the types of the input whose lowerings are of the types of
the query. -/
structure LinkTyped (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) : Prop where
  /-- The values of the types of the input whose lowerings are of the datatypes of the query are
  lowered to values that the program of the query gives the types of the datatypes, up to their SMT
  values: what the refinements of the fields of a datatype ask of a value of the query is what those
  of the input ask of the value that it is the lowering of. -/
  up : ∀ Tin T v v' w CT, fieldTyOk L.μ Tin T = true →
    O.has_type R.program (.Env [] []) v Tin = true →
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (kindOfTy Tin) v v' CT → trV (dataOf r) v' = trV (dataOf r) w →
    HasV (dataOf r) w T → ∃ u, trV (dataOf r) u = trV (dataOf r) w ∧ HasV (dataOf r) u T ∧
      ∀ env, O.has_type (linkProgram R r L) env u T = true
  /-- the values of the types that `Link.lowTy` accepts have lowerings -/
  low : Inox.TypedTerms.LowOk (dataOf r) O R.program (L.sig R).cmap
    (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
    (L.lowTy R (dataOf r))
  /-- the values of the types that `Link.upTy` accepts have lowerings of the SMT values of those that
  their typing symbols hold of -/
  syms : Inox.TypedTerms.UpOk (dataOf r) O R.program (L.sig R).cmap
    (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) (L.upTy R)
  /-- the lowering keeps apart the values of the kinds that `eqKindT` accepts -/
  inj : Inox.Lowered.CapInj (L.sig R)

/-- The fields of the datatypes of `eqSorts` are of kinds of `elK`. -/
theorem link_eqKinds {L : Link} {R : InputRead} {c s : Id} {tps : List Ty} {ks : List LK}
    (hk : (L.sig R).kinds c tps = some (s, ks)) (hs : (L.sig R).eqSorts s = true) :
    elKs (L.sig R).eqSorts ks = true := by
  have e1 : (L.sig R).eqSorts = (L.eqList R).contains := rfl
  rw [e1] at hs ⊢
  rw [elKs_eq_all]
  exact kinds_all hk hs (keptList_spec (chk := elK) hs).2

/-- The types of the keys and of the values of the constant maps that calls of the function `g` of the
query are, where no other table of the graph answers `g` (`const_graph`). -/
def Link.mapConsts (L : Link) (R : InputRead) (g : Id) : Option (Ty × Ty) :=
  if (L.appTy R g).isNone && L.υ.all (·.2 != g) && L.mg.all (fun m => m.h != g && m.c != g) then
    (L.cs.find? (·.1 == g)).map (·.2)
  else none

theorem mapConsts_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} {g : Id}
    {K V : Ty} (h : L.mapConsts R g = some (K, V)) :
    appGraph cd O R L C D g = some (Inox.Lowered.constG K V) := by
  unfold Link.mapConsts at h
  split at h
  · next hc =>
    obtain ⟨c, hf, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at hc
    rw [const_graph hf hc.1.1 hc.1.2 hc.2, he]
  · cases h

/-- Where the graph `G` has a value of an application of a function value, the arguments are lowerings
of arguments of the types of the parameters (`ArgT`), up to the order of sets and maps. -/
def ArgsTruth (G : Graph) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (CT : DCodes) : Prop :=
  ∀ g Ts U, L.appTy R g = some (.FunctionType Ts U) → ∃ gg, G g = some gg ∧
    ∀ j ys q, gg (.IntV j :: ys) = .Ok q → ∃ xs xs'', canonAs Ts xs'' = canonAs Ts ys ∧
      VKs (L.sig R).cmap C (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R))) xs xs'' CT ∧
      List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts

/-- The graph of the link answers applications to such arguments only. -/
theorem argsTruth_link {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} :
    ArgsTruth (appGraph cd O R L C D) O R L C (linkCT O cd R L) := by
  intro g Ts U hT
  refine ⟨_, by simp only [appGraph, hT]; rfl, fun j ys q hq => ?_⟩
  obtain ⟨u, hu⟩ := wrapF_ok hq
  obtain ⟨-, -, xs, -, ⟨xs'', hc, hvk⟩, hxs, -⟩ := appFun_okA hu
  exact ⟨xs, xs'', hc, hvk, hxs⟩

/-- What the link `L` gives of the query of the input `R` in the graph `G`. -/
structure LinkTruth (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (G : Graph) :
    Prop where
  /-- an expression that holds in the program of the input has lowerings that hold in the program
  of the query -/
  truth : Inox.TypedTerms.LowerTruth noGraph G O R.program (linkProgram R r L)
    (codesT O R.program (linkCd O R.program)) (CodeTy O R L) ((L.accepted R r).sig R)
    (linkCT O (linkCd O R.program) R L)
  typed : LinkTyped O R r L
  /-- the applications of function values that the query has as calls are those of the input -/
  apps : AppsTruth G O R.program (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (L.sig R)
    (linkCT O (linkCd O R.program) R L)
  /-- the functions of `Link.nf` say where the applications of codes fail -/
  fails : ∀ p ∈ L.nf, nfCheck R r L p = true ∧ NoAnswer G p.1 p.2
  /-- the constants of the uninterpreted functions are the codes of their interpretations -/
  codes : CodesTruth G O R L (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
  /-- the calls of the functions that `gf` lowers calls of functions of the input to have values
  only where these do -/
  gfs : GfsTruth G O R L (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
    (linkCT O (linkCd O R.program) R L)
  /-- the contracts of the functions of the input hold, and the interpretations are of their types -/
  interps : R.InterpsTyped O
  /-- the calls of the functions of constant maps are these -/
  consts : ∀ g K V, L.mapConsts R g = some (K, V) → G g = some (Inox.Lowered.constG K V)
  /-- the applications of function values that have values are to lowerings of arguments of the types
  of the parameters -/
  argTs : ArgsTruth G O R L (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
  /-- the functions that the tables of the link name have values at arguments with the same normal forms
  as some at which they have one -/
  same : ∀ g, L.graphed R g = true → ∃ f, G g = some f ∧ SameAt f
  /-- the arguments of the applications of function values are of the types that these give their
  parameters, without their refinements -/
  args : ∀ g ks k v vs, (L.sig R).apps g = some (ks, k) → CodeTy O R L g v →
    Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ArgsOfClo O R.program v vs
  /-- every value of the sort of a type that needs no guard (`Link.freeElem`) is what a value of the type
  is lowered to -/
  free : ∀ T T' k, L.freeElem R r T = some (T', k) → ∀ E w,
    O.has_type (linkProgram R r L) E w T' = true → ∃ u, O.has_type R.program (.Env [] []) u T = true ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k u w (linkCT O (linkCd O R.program) R L)
  /-- a value of the sort of a type that a typing symbol guards (`Link.guardTy`) is what a value of the type
  is lowered to, where the symbol is true of it -/
  guarded : ∀ g T T' k, L.guardTy R r g = some (T, T', k) → ∀ E w,
    O.has_type (linkProgram R r L) E w T' = true → GuardVal G O (linkProgram R r L) (some g) w true →
      ∃ u, O.has_type R.program (.Env [] []) u T = true ∧
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k u w (linkCT O (linkCd O R.program) R L)
  /-- the input has no quotients -/
  noQuots : L.quots = none
  /-- the applications of function values that the query has as calls have values only at codes of
  function values and at arguments of the kinds of their parameters -/
  answers : AnswersTruth G O R L (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
  /-- the calls of the typing functions of the link are true at the lowerings of the values of their
  types, where the fields of these are of `simpleTy` -/
  typFns : typFnsSimple R L.typFns = true → ∀ tenv v, TrueAtV (asmC G O (linkProgram R r L)) G O R.program
    (linkProgram R r L) L.typFns L.nm (L.sig R).cmap (codesT O R.program (linkCd O R.program))
    (linkCT O (linkCd O R.program) R L) tenv v

/-- What holds in the program of an input holds in the evaluator of the proofs, under total and under
partial functions. -/
theorem holdsEval_program {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) : Inox.TypedTerms.HoldsEval noGraph O R.program := fun _ _ h =>
  ftruth_of_holds hO hRsp hTW h

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The translations of the predicates of the input hold where the predicates evaluate to true, in
the models that agree with the evaluation. -/
theorem linkPredEval_ok {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M) :
    Inox.TypedTerms.PredEvalOk noGraph (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L) := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  unfold linkPredEval
  have hR : L.refinements R = (L.accepted R r).refinements R := by
    rcases accepted_cases L R r with h | h <;> rw [h]
    · rfl
    · exact (withRefs_refinements _).symm
  have hpl := Inox.TypedTerms.linkPred_plain (R := R) (r := r) (L := L.accepted R r)
    (P := linkProgram R r L) (by rw [← hR]; rfl)
  have hc : (L.sig R).cmap = ((L.accepted R r).sig R).cmap := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  rw [hc]
  exact Inox.TypedTerms.linkPred_ok (L := L.accepted R r) hO hTW hty hS hFo hP.data
    hpl.1 hpl.2 (fun m => call_ty' hO hty hS hP m)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h) (fun _ _ _ _ _ _ _ => by rw [codesT_plain]) hL.truth
    (fun _ T _ hT hf ht => codeTy_of_typed (by
      rcases accepted_cases L R r with h | h <;> rw [h] at hT <;> exact hT) hf ht) hw hM

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The translations of the predicates of the input hold where the predicates do, in the models that
agree with the evaluation. -/
theorem linkPredEval_holds {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M) :
    Inox.TypedTerms.PredOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L) :=
  fun tenv ctx bs p hc hp => linkPredEval_ok hO hTW hty hsrc hP hL hM hw tenv ctx bs p hc
    (holdsEval_program hO hRsp hTW _ _ hp)

/-- The typing symbol `g` of a type of function values holds only of those of the type (`Link.opn`),
at the codes that the dispatcher of the kind `k` applies as such. -/
def Link.fnSym (L : Link) (R : InputRead) (g : Id) (k : LK) : Bool :=
  !L.opn R g && match L.tys.find? (·.1 == g), k with
    | some (_, .any, T), .code h => (fnTyGraph (L.cg R) T).isSome &&
      (L.appTy R h).any fun T' => tyEq 100 (erase T') (erase T)
    | _, _ => false

open Eo SmtEval Smtm in
/-- The counterexamples that the steps choose among the values of Inox (`chosenVals`), with the types of these. -/
def chosenOf (R : InputRead) (r : TermSteps) (L : Link) : List (Id × Ty) :=
  if (rationalDefs r).isEmpty then [] else
    chosenVals r (L.refinements R).isEmpty (Inox.Rules.valTys (dataOf r) (quantSorts r))

open Eo SmtEval Smtm in
/-- The constants of `chosenOf` have values of their types, where the steps hold in a model whose symbols of
`Inox.Rules.valAt` tell the values of the types of `quantSorts`. -/
theorem chosenOf_ok {O : Oracle} (hO : O.Sound) (hty : Inox.Extend.LogosTyping)
    {R : InputRead} {r : TermSteps} {L : Link} (hPD : ProgData (dataOf r) (linkProgram R r L)) {M : SmtModel}
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    (hTs : ∀ T ∈ Inox.Rules.valTys (dataOf r) (quantSorts r), FragTy (dataOf r) T →
      Inox.Rules.ValsAt O (linkProgram R r L) (dataOf r) T M) :
    ∀ x T, (x, T) ∈ chosenOf R r L →
      ∃ v, __smtx_model_eval M (.UConst (nm x) (trT (dataOf r) T)) = trV (dataOf r) v ∧ HasV (dataOf r) v T := by
  intro x T h
  unfold chosenOf at h
  split at h
  · cases h
  exact chosenVals_mem hO hty hPD hsat.1 hsat.2 (fun h => by
    simp only [List.isEmpty_iff] at h
    simp only [linkProgram, h, programWithR_nil]
    exact progPlain_programWith _ _ _) hTs x T h

open Eo SmtEval Smtm in
/-- What is known of the values of the terms of the query, where the calls `J` have values where their
guards hold (`Inox.TypedTerms.valT`): the variables have some, as do the constants of `chosenOf`. -/
def linkVals (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    Inox.TypedTerms.ValSig :=
  Inox.TypedTerms.queryVals (dataOf r) (sigsR r) (L.mapConsts R)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query ++ chosenOf R r L) J

open Eo SmtEval Smtm in
/-- The terms have the values that `linkVals` says in the model, for all calls that have values. -/
def ValsHold (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (M : SmtModel) :
    Prop :=
  ∀ J, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
    Inox.TypedTerms.ValsOk (dataOf r) M (linkVals R r L J).vals

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
theorem valsHold {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    {env : Env} {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hB : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v)
    (hc : ∀ x T, (x, T) ∈ chosenOf R r L →
      ∃ v, __smtx_model_eval M (.UConst (nm x) (trT (dataOf r) T)) = trV (dataOf r) v ∧ HasV (dataOf r) v T) :
    ValsHold G O R r L M := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  refine fun J hJ => Inox.TypedTerms.queryVals_consts hO hty
    (sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2) hFo hP hw hC (fun x T h => ?_) hJ hL.consts
  rw [List.lookup_append] at h
  cases hl : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x with
  | some U =>
    rw [hl] at h
    cases h
    exact Inox.TypedTerms.constsOk_of hEnv hV hB x _ hl
  | none =>
    rw [hl] at h
    obtain ⟨v, h1, h2⟩ := hc x T (Inox.Typing.mem_of_lookup' h)
    exact ⟨v, h2, h1⟩

open Eo SmtEval Smtm in
/-- What the conclusions of typings read (`Inox.TypedTerms.build`), given what `V` knows of the values
of the terms. -/
def linkBuild (R : InputRead) (r : TermSteps) (L : Link) (V : Inox.TypedTerms.ValSig) :
    Inox.TypedTerms.BuildSig :=
  { data := dataOf r, funs := R.funs, ctors := R.ctors, sorts := R.sorts, names := (L.sig R).cmap,
    sigs := sigsR r, tys := L.tys, fk := fkOf false R.program, pr := linkPredEval R r L,
    allC := fun T => (fnTyGraph (L.cg R) T).isNone,
    typed := L.symTy R,
    cmp := Inox.TypedTerms.cmpTy true (Inox.TypedTerms.cmpSorts true R.ctors R.sorts)
      Inox.TypedTerms.cmpDepth,
    key := {
      ok := fun tenv U k => Inox.TypedTerms.cmpTy false (Inox.TypedTerms.cmpSorts false R.ctors R.sorts)
        Inox.TypedTerms.cmpDepth tenv U && foK (L.sig R).eqSorts k
      tag := (L.sig R).keyTyB },
    consts := L.mapConsts R, up := L.upTy R, fnSym := L.fnSym R, vals := V.vals }

/-- The keys of maps that the conclusions of typings read are as `KeyOk` asks. -/
theorem linkBuild_key {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {V : Inox.TypedTerms.ValSig}
    (hTW : O.TypingWF R.program) {C : Codes} (hrp : C.Plain)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d) :
    Inox.TypedTerms.KeyOk O R.program (L.sig R).cmap C (linkBuild R r L V).key := by
  refine ⟨fun _ _ => LSig.keyTag_of_keyTyB, fun tenv U k h => ?_⟩
  simp only [linkBuild, Bool.and_eq_true] at h
  have hF := fun bs a => Inox.TypedTerms.foTy_ok hO hTW h.1 (bs := bs) (a := a)
  exact ⟨hF, fun bs a b ha hb => Inox.TypedTerms.cmpTy_ok hO hTW tenv U h.1 bs a b ha hb
    (foV_noClo (hF bs a ha)) (foV_noClo (hF bs b hb)),
    fun CT => vk_keepsD hrp hK (ElCtors.fo ⟨link_kindsFn L R, fun _ _ _ _ => link_eqKinds⟩) h.2⟩

/-- A code of a function value, for a dispatcher. -/
theorem codesAt_some {CT : DCodes} {g : Id} {C : Codes} {j : Int} {B : Value → Prop}
    (h : C j = some B) : codesAt CT g C j = some fun v => B v ∧ CT.ct g j v = true := by
  simp only [codesAt, h, Option.map_some]

/-- A closure is lowered to one of its codes, at the kind of all values. -/
theorem vk_any_clo {K : CMap} {C : Codes} {CT : DCodes} {ps : List Param} {b : Expr} {e : Env}
    {v' : Value} (h : VK K C .any (.ClosureV ps b e) v' CT) :
    ∃ j B, C j = some B ∧ B (.ClosureV ps b e) ∧ v' = .IntV j := by
  cases vk_any.mp h with
  | prim hp => simp [IsPrim] at hp
  | code hj hb => exact ⟨_, _, hj, hb, rfl⟩
  | @kind k _ _ hc _ r =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
    case data => cases vk_data.mp r
    all_goals exact r.elim

/-- The typing symbols of function values are as `FnSymOk` asks. -/
theorem linkBuild_fnSym {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {V : Inox.TypedTerms.ValSig} :
    Inox.TypedTerms.FnSymOk (linkBuild R r L V) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L)
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) (L.mng R) := by
  intro g g0 k' T k hf hs
  simp only [linkBuild] at hf hs
  simp only [Link.fnSym, hf, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨hop, hs⟩ := hs
  split at hs
  swap
  · cases hs
  next h heq =>
  cases heq
  rw [Bool.and_eq_true] at hs
  obtain ⟨hg, ha⟩ := hs
  refine ⟨hop, fun k'' v v' hk ht hv => ?_⟩
  cases k'' <;> try (simp [LK.like, LK.eqB] at hk; done)
  obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW (isFnTy_of_graph hg1) ht
  obtain ⟨T', hT', he⟩ := (Option.any_eq_true ..).mp ha
  have he := Inox.Lowered.tyEq_eq _ _ _ he
  obtain ⟨j, B, hj, hb, rfl⟩ := vk_any_clo hv
  unfold Link.fnCodes at hj
  rw [ite_eq_left hg] at hj
  cases hj
  obtain ⟨B', hB', hb'⟩ := (fnCodes_le T).le j _ _ (by
    unfold Link.fnCodes; rw [ite_eq_left hg]) hb
  refine ⟨j, rfl, vk_code_of (codesAt_some hB') ⟨hb', ?_⟩⟩
  have hc := standsFor_erase (T' := L.dTy R h) (by rw [Link.dTy, hT', Option.getD_some, he]) hb
  simpa only [linkCT, decide_eq_true_eq, Link.StandsFor] using hc

open Eo SmtEval Smtm in
/-- The conditions that a typing symbol that guards quantifiers over `T` (`Link.guardSyms`) doesn't hold
of the term `z`. -/
def guardAlts (R : InputRead) (r : TermSteps) (L : Link) (T : Ty) (z : SmtTerm) :
    List (List SmtTerm) :=
  (sigsR r).filterMap fun s => match s.params with
    | [(_, A)] => if tyEq 100 A T && !s.prop && (L.guardSyms R r).contains s.name then
        some [.not (.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) z)]
      else none
    | _ => none

open Eo SmtEval Smtm Inox.Extend in
/-- One of the conditions of `guardAlts` holds, or the program of the query gives the type `T` to a
value of the value of the term, where the symbols are guards (`GuardsOk`). -/
theorem guardAlts_hold {G : Graph} {O : Oracle} {P : Program}
    {R : InputRead} {r : TermSteps} {L : Link} {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hgd : GuardsOk G O P (dataOf r) (sigsR r) env (L.guardSyms R r))
    (hM : Agrees G O P (dataOf r) (sigsR r) Γ env M)
    {T : Ty} {z : SmtTerm} {w : Value} (hwT : HasV (dataOf r) w T)
    (hz : __smtx_model_eval M z = trV (dataOf r) w) :
    ∀ A ∈ guardAlts R r L T z, (∃ g ∈ A, __smtx_model_eval M g = SmtValue.Boolean true) ∨
      ∃ u, trV (dataOf r) u = trV (dataOf r) w ∧ HasV (dataOf r) u T ∧
        ∀ env', O.has_type P env' u T = true := by
  intro A hA
  obtain ⟨s, hs, hA⟩ := List.mem_filterMap.mp hA
  split at hA
  swap
  · cases hA
  next y A' hps =>
  split at hA
  swap
  · cases hA
  next hc =>
  cases hA
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hAT, hp⟩, hg⟩ := hc
  cases Inox.Lowered.tyEq_eq _ _ _ hAT
  have hgu := hgd s hs hg y _ hps y
  obtain ⟨n, bb, hf⟩ := hgu.total w hwT
  cases bb with
  | true => exact .inr (hgu.typed w n hwT hf)
  | false =>
    refine .inl ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    obtain ⟨tys, vars⟩ := env
    have hl : lookup_var (.Binding y w :: vars) y = .Ok w := by simp [lookup_var]
    simp only [fevalA, feval_listA, env_vars, hl] at hf
    have hap := (hM.1 n).1 s hs hp _ [w] _ (by rw [hps]; exact .cons hwT .nil) hf
    have hev : __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) z) =
        SmtValue.Boolean false := by
      rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) z)
          = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) [z] from rfl,
        eval_spine M _ _ rfl, List.map_cons, List.map_nil, hz]
      exact hap
    rw [__smtx_model_eval, hev]
    rfl

open Eo SmtEval Smtm in
/-- The conditions under which the value of the term `z` may not be one that the program of the query
gives the type `T`, in several ways, each with a condition that holds then: none where `T` reaches
no refined field (`Inox.TypedTerms.plainNames`), and those under which it is not the lowering of a value of a type of the input that is lowered to `T`
(`Inox.TypedTerms.build`). -/
def lowAlts (R : InputRead) (r : TermSteps) (L : Link) (V : Inox.TypedTerms.ValSig) (T : Ty)
    (z : SmtTerm) : List (List SmtTerm) :=
  let ns := Inox.TypedTerms.plainNames (L.refinements R) (dataOf r)
  (if fieldDataN ns (dataOf r) && fieldTyN ns T then [[]] else []) ++
  (L.μ.map (·.1)).flatMap fun Tin =>
    if fieldTyOk L.μ Tin T then Inox.TypedTerms.build (linkBuild R r L V) 12 false [] [] z
      (kindOfTy Tin) Tin T
    else []

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- One of the conditions of `lowAlts` holds, or the program of the query gives the type `T` to a
value of the value of the term. -/
theorem lowAlts_hold {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {V : Inox.TypedTerms.ValSig} (hvals : Inox.TypedTerms.ValsOk (dataOf r) M V.vals)
    {T : Ty} {z : SmtTerm} {w : Value} (hFT : FragTy (dataOf r) T)
    (hwT : HasV (dataOf r) w T) (hwn : NodupV (dataOf r) w)
    (hz : __smtx_model_eval M z = trV (dataOf r) w) :
    ∀ A ∈ lowAlts R r L V T z, (∃ g ∈ A, __smtx_model_eval M g = SmtValue.Boolean true) ∨
      ∃ u, trV (dataOf r) u = trV (dataOf r) w ∧ HasV (dataOf r) u T ∧
        ∀ env', O.has_type (linkProgram R r L) env' u T = true := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  intro A hA
  rcases List.mem_append.mp hA with hA | hA
  · split at hA
    · next hf =>
      simp only [Bool.and_eq_true] at hf
      exact .inr ⟨w, rfl, hwT, fun env' => Inox.TypedTerms.typed_plainOn hO hTW
        (dataOk_of_check hsrc'.1.1.1.1) hf.1 hP.data Inox.TypedTerms.plainOn_programWithR _ _ _ env'
        (Nat.lt_succ_self _) hf.2 hFT hwT hwn⟩
    · cases hA
  obtain ⟨Tin, -, hA⟩ := List.mem_flatMap.mp hA
  split at hA
  · next hf =>
    refine (Inox.TypedTerms.build_ok (c := linkBuild R r L V) hO hTW hty hw
      (dataOk_of_check hsrc'.1.1.1.1) codesT_plain (fkOf_ok false _) hpr (fun _ _ _ _ h => by cases h)
      (Inox.TypedTerms.cmpTy_ok hO hTW)
      (linkBuild_key hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym hO hTW) hL.consts (hM.1 1)
      (fun _ _ h => absurd h List.not_mem_nil) 12 _ [] [] [] z _ Tin T A
      trivial ⟨w, hwT, hz⟩ hA).imp_right fun ⟨v, v', he, _, hT, hr⟩ => ?_
    exact hL.typed.up Tin T v v' w _ hf hT hr (he.symm.trans hz) hwT
  · cases hA

open Eo SmtEval Smtm in
/-- The conditions of `lowAlts` or, where there are none, as for datatypes lowered along the types of
their fields, those of `guardAlts`. -/
def linkAlts (R : InputRead) (r : TermSteps) (L : Link) (V : Inox.TypedTerms.ValSig) (T : Ty)
    (z : SmtTerm) : List (List SmtTerm) :=
  match lowAlts R r L V T z with
  | [] => guardAlts R r L T z
  | As => As

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- One of the conditions of `linkAlts` holds, or the program of the query gives the type `T` to a
value of the value of the term. -/
theorem linkAlts_hold {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hgd : GuardsOk G O (linkProgram R r L) (dataOf r) (sigsR r) env (L.guardSyms R r))
    {V : Inox.TypedTerms.ValSig} (hvals : Inox.TypedTerms.ValsOk (dataOf r) M V.vals)
    {T : Ty} {z : SmtTerm} {w : Value} (hFT : FragTy (dataOf r) T)
    (hwT : HasV (dataOf r) w T) (hwn : NodupV (dataOf r) w)
    (hz : __smtx_model_eval M z = trV (dataOf r) w) :
    ∀ A ∈ linkAlts R r L V T z, (∃ g ∈ A, __smtx_model_eval M g = SmtValue.Boolean true) ∨
      ∃ u, trV (dataOf r) u = trV (dataOf r) w ∧ HasV (dataOf r) u T ∧
        ∀ env', O.has_type (linkProgram R r L) env' u T = true := by
  unfold linkAlts
  split
  · exact guardAlts_hold hgd hM hwT hz
  · exact lowAlts_hold hO hTW hty hsrc hP hG hL hM hw hvals hFT hwT hwn hz

/-- `linkCheck` accepts a tuple without functions that the query names by a datatype by `tdOk`. -/
theorem tdOk_of_not_fk {L : Link} {R : InputRead} {D : List Data} {c : Id} {T' T : Ty}
    (hk : L.fk R T' = none) (h : (L.tdOk R D c T' T || L.tdFnOk R D c T' T) = true) :
    L.tdOk R D c T' T = true := by
  simpa [Link.tdFnOk, hk] using h

end Inox.Joined
