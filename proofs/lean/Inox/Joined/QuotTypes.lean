/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Pieces
public import Inox.Joined.ExtraCalls
public import Inox.Joined.InvFlat
public import Inox.Joined.HeldIn
public import Inox.Joined.CodedCheck
public import Inox.Joined.QuotModel
public import Inox.Joined.QuotPart
public import Inox.Joined.QuotCapSame
public import Inox.Joined.QuotRefs
public import Inox.Joined.RepBags
public import Inox.Quotient.CallIds
public import Inox.Quotient.StoredTyped
public import Inox.BagInput.UnintTypes
public import Inox.Joined.CodedClosed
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
# The types of the inputs with quotients, by computed checks

What `quot_model` asks of the types of an input with quotients follows from checks of the instances
of its datatypes (`quotTypesCheck`): the values whose equality the program compares are of sorts
that hold no function (`cmpSorts`), and the instances of `quotInsts` have fields of flat
types that are instances of the list too (`flatInst`) and no invariants or simple ones (`invsFlat`), as those of the quotients are. The variables are of
types of any instances of the link (`varInst`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QEquiv
open Inox.Quotient (allCtors_ok HasE HasQuotients QuotientAssumption SortsCmp cmpT cmpA ctors sorts ctorSort
  fieldTys fieldTysB allCtors ctorId simpleT simpleA detB detBs inList fieldShapes Stored
  AnsweredArgsFn CongruentT GoodArg Within cmpRound sortNames)

/-! ## The sorts whose values are compared -/

export Inox.Quotient (cmpDecls cmpSorts)

/-- The check that `cmpSorts` are comparable. -/
def cmpSortsB (P : Program) : Bool :=
  let dc := cmpDecls P
  dc.cmpS.all (dc.cmp.contains ·) && (ctors P).all fun k => dc.ctorOk P (ctorId k)

theorem sortsCmp_cmpSorts {P : Program} (h : cmpSortsB P = true) : SortsCmp (cmpSorts P) P := by
  simp only [cmpSortsB, Bool.and_eq_true, List.all_eq_true] at h
  exact Inox.Quotient.sortsCmp_ok h.1 h.2

/-! ## Flat instances -/

/-- The type of `collPrim` is flat. -/
theorem flatTyB_elem {ss : List ADTSort} {A : Ty} (h : (collPrim A).isSome = true)
    (hA : HasTyOk ss A = true) : flatTyB ss A = true := by
  cases A <;> first
    | (simpa only [flatTyB] using hA)
    | simp [collPrim] at h

theorem flatB_collPrim {A : Ty} {p : PK} (h : collPrim A = some p) : Inox.Quotient.flatB A = true := by
  cases A <;> first | rfl | cases h

theorem ofV_collPrim {O : Oracle} {P : Program} {A : Ty} {p : PK} (h : collPrim A = some p) {v : Value}
    (hv : HasE O P A v) : p.ofV v := by
  cases hv with
  | prim hv =>
    unfold collPrim at h
    split at h
    · cases h; cases v <;> first | exact ⟨_, rfl⟩ | cases hv
    · cases h; cases v <;> first | exact ⟨_, rfl⟩ | cases hv
    · cases h
      cases v with
      | StringV cs => exact ⟨_, rfl, valid_chars_all (by simpa only [Semantics.prim_has_type] using hv)⟩
      | _ => simp [Semantics.prim_has_type] at hv
    · split at h
      · next hw =>
        cases h
        cases v with
        | BVV s w x =>
          simp only [Semantics.prim_has_type, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨rfl, rfl⟩, h0, h1⟩ := hv
          exact ⟨_, rfl, hw, h0, by rwa [pow2_eq_pow] at h1⟩
        | _ => simp [Semantics.prim_has_type] at hv
      · cases h
    · cases h
  | _ => cases h

theorem nodup_collPrim {O : Oracle} {P : Program} {A : Ty} {p : PK} (h : collPrim A = some p)
    {xs : List Value} (hx : ∀ x ∈ xs, HasE O P A x) (hd : prims_distinct xs = true) : xs.Nodup := by
  refine (prims_nodup_iff fun x hm => ?_).mp hd
  have hp := ofV_collPrim h (hx x hm)
  unfold collPrim at h
  split at h
  · cases h; obtain ⟨_, rfl⟩ := hp; rfl
  · cases h; obtain ⟨_, rfl⟩ := hp; rfl
  · cases h; obtain ⟨_, rfl, -⟩ := hp; rfl
  · split at h
    · cases h; obtain ⟨_, rfl, -⟩ := hp; rfl
    · cases h
  · cases h

/-- The constructor declares fields without refinements. -/
def ctorSimple (P : Program) (c : Id) : Bool := ctorPlainB (ctors P) c

theorem ctorSimple_ok {P : Program} {c k s : Id} {fs : List Param} (h : ctorSimple P c = true)
    (hk : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs)) : simpleA (param_types fs) = true := by
  simpa only [ctorSimple, ctorPlainB, hk] using h

/-- The lowered input of a link with quotients only constructs constructors with fields without
refinements. -/
theorem ctorSimple_builds {R : InputRead} {L : Link} {Q : Quots} (hQL : L.quots = some Q) {c : Id}
    (h : (L.sig R).builds c = true) : ctorSimple R.program c = true := by
  simpa [Link.sig, hQL, ctorSimple, InputRead.program, ctors] using h

/-- The types of the values of the instances `W`. -/
def InstTy (P : Program) (W : List (Id × List Ty)) (T : Ty) : Prop :=
  detB (inList W) T = true ∧ flatTyB (pSs P) T = true

mutual
/-- The datatypes in the type are of the instances `V`. -/
def varTyB (V : List (Id × List Ty)) : Ty → Bool
  | .TupleType ts => varTysB V ts
  | .SetType A => varTyB V A
  | .MapType A B => varTyB V A && varTyB V B
  | .ADTType s tps => inList V s tps
  | _ => true
def varTysB (V : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => varTyB V t && varTysB V ts
end

theorem varTysB_mem {V : List (Id × List Ty)} : ∀ {ts : List Ty}, varTysB V ts = true →
    ∀ t ∈ ts, varTyB V t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [varTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact varTysB_mem h.2 t ht

/-- The fields of the sort `p.1` at the type arguments `p.2` have datatypes of `V`, and it is flat, of the
instances `W`, if it is a quotient. -/
def varInst (P : Program) (V W : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  allCtors P p.1 fun c => (match fieldTysB P c p.2 with
    | some ts => varTysB V ts
    | none => true) &&
    ((sort_equality P c).isNone ||
      detB (inList W) (.ADTType p.1 p.2) && flatTyB (pSs P) (.ADTType p.1 p.2))

/-- The types of variables: those whose datatypes are of `V`. -/
theorem varTys_closed {P : Program} {V W : List (Id × List Ty)} (hV : ∀ p ∈ V, varInst P V W p = true) :
    ClosedUnder (pCs P) (pSs P) (fun T => varTyB V T = true) where
  tuple h t ht := varTysB_mem (by simpa only [varTyB] using h) t ht
  set h := by simpa only [varTyB] using h
  map h := by simpa only [varTyB, Bool.and_eq_true] using h
  adt {s c tps Fs} h hc F hF := by
    obtain ⟨hs, ⟨ts, hf⟩, ha⟩ : ctorSort P c = some s ∧ (∃ ts, fieldTys P c tps = some ts) ∧
        sortArityEq (pSs P) s tps = true := by
      cases P with
      | Program fs cs ss is fe ft =>
      simp only [ctorTys, pCs, pSs] at hc
      simp only [ctorSort, fieldTys, sortArityEq, pSs]
      split at hc
      · next hk hl =>
        split at hc
        · next he =>
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨rfl, he⟩ := he
          simp only [hk, hl]
          exact ⟨trivial, ⟨_, rfl⟩, by simpa using he⟩
        · cases hc
      · cases hc
    obtain ⟨Fs', h3, rfl⟩ := ctorTys_of_fieldTys hs hf ha
    cases hc.symm.trans h3
    have h := allCtors_ok (hV _ (Inox.Quotient.inList_mem (by simpa only [varTyB] using h))) hs
    simp only [Inox.Quotient.fieldTysB_eq, hf, Bool.and_eq_true] at h
    exact varTysB_mem h.1 F hF

/-- The quotients among the types of variables are flat. -/
theorem quotTys_var {P : Program} {V W : List (Id × List Ty)} (hV : ∀ p ∈ V, varInst P V W p = true) :
    QuotTys P (fun T => varTyB V T = true) (InstTy P W) := by
  intro c s fs tps hc he h
  have hs : ctorSort P c = some s := by
    cases P; simp only [ctorSort, pCs] at hc ⊢; rw [hc]
  have h := allCtors_ok (hV _ (Inox.Quotient.inList_mem (by simpa only [varTyB] using h))) hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  exact h.2.resolve_left he

section
variable {P : Program} {W : List (Id × List Ty)} (hW : flatAll P W = true)
include hW

/-- The fields of an instance of `W` are of flat types. -/
theorem flat_fields {s c : Id} {θ ts : List Ty} (hs : inList W s θ = true)
    (hc : ctorSort P c = some s) (hf : fieldTys P c θ = some ts) :
    ∀ t ∈ ts, InstTy P W t := by
  obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hc
  obtain ⟨hd, h⟩ := (flat_ctor hW hs hk).2 ts hf
  exact fun t ht => ⟨Inox.Quotient.detBs_mem hd t ht, flatTysB_mem h t ht⟩

/-- The types of the values of `W` are flat, and hold those of their parts. -/
theorem flatShape_inst : FlatShape P (InstTy P W) where
  tuple h t ht := by
    obtain ⟨h1, h2⟩ := h
    simp only [detB, flatTyB] at h1 h2
    exact ⟨Inox.Quotient.detBs_mem h1 t ht, flatTysB_mem h2 t ht⟩
  set {t} h := by
    obtain ⟨h1, h2⟩ := h
    simp only [flatTyB] at h2
    exact ⟨by simpa only [detB] using h1, h2⟩
  map {t u} h := by
    obtain ⟨h1, h2⟩ := h
    simp only [flatTyB, detB, Bool.and_eq_true] at h1 h2
    exact ⟨⟨h1.1, flatTyB_elem h2.1.1 h2.1.2⟩, ⟨h1.2, flatTyB_elem h2.2.1 h2.2.2⟩⟩
  adt {s c tps Fs} h hc F hF := by
    have h1 := h.1
    simp only [detB, Bool.and_eq_true] at h1
    have h2 := flatTyB_ok h.2
    simp only [HasTyOk, Bool.and_eq_true] at h2
    have hs : ctorSort P c = some s ∧ ∃ ts, fieldTys P c tps = some ts := by
      cases P with
      | Program fs cs ss is fe ft =>
      simp only [ctorTys, pCs, pSs] at hc
      simp only [ctorSort, fieldTys]
      split at hc
      · next hk hl =>
        split at hc
        · next he =>
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨rfl, -⟩ := he
          simp only [hk, hl]
          exact ⟨trivial, _, rfl⟩
        · cases hc
      · cases hc
    obtain ⟨hs, ts, hf⟩ := hs
    obtain ⟨Fs', h3, rfl⟩ := ctorTys_of_fieldTys hs hf h2.1
    cases hc.symm.trans h3
    exact flat_fields hW h1.2 hs hf F hF
  ok h := flatTyB_ok h.2
  noBag {T} h := by
    have := h.2
    cases T <;> first | rfl | simp [flatTyB] at this

/-- The values of the types of the instances of `W` whose collections are stored have them whatever is assumed. -/
theorem flat_closed {O : Oracle} {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {T : Ty} {v : Value}
    (h : HasE O P T v) (hS : Stored O P T v) (hI : InstTy P W T) :
    O.DetC Inox.QEquiv.SQ (.has_type P (.Env [] []) v T) true :=
  Inox.Quotient.hasE_closed hT hO (detFields_flat hW hO.toSoundRest)
    (invDet_flat hO.toSoundRest hT (detFields_flat hW hO.toSoundRest) (Bool.and_eq_true_iff.mp hW).2) h hI.1 hS

/-- Values of the types of the fields of an instance of `W` hold no function. -/
theorem noFn_flat {O : Oracle} (hO : O.Sound) {c s : Id} {θ ts : List Ty} {vs : List Value}
    (hi : inList W s θ = true) (hc : ctorSort P c = some s) (hf : fieldTys P c θ = some ts)
    (hn : vs.length = ts.length) (hx : ∀ p ∈ vs.zip ts, HasE O P p.2 p.1) : Inox.Quotient.NoFn (.ADTV c θ vs) := by
  refine .adt fun v hm => ?_
  obtain ⟨t, ht, hm⟩ := Inox.Quotient.mem_zip_left hn v hm
  exact Inox.Quotient.noFn_hasE (fun _ _ _ _ _ h h' => (detFields_flat hW hO.toSoundRest _ _ _ _ _ h h').2)
    (hx _ hm) (flat_fields hW hi hc hf t ht).1

/-- Values of the types of the fields of an instance of `W`, whose collections are stored, make one of its sort, if its invariant holds. -/
theorem flat_adt {O : Oracle} {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {c s : Id} {θ ts : List Ty}
    {vs : List Value} (hc : ctorSort P c = some s) (hi : inList W s θ = true) (hθ : simpleA θ = true)
    (hf : fieldTys P c θ = some ts) (hn : vs.length = ts.length)
    (hx : ∀ p ∈ vs.zip ts, HasE O P p.2 p.1) (hst : ∀ p ∈ vs.zip ts, Stored O P p.2 p.1)
    (hinv : noInvB P s = true ∨ Inox.Quotient.InvHolds O P c θ vs) (hsc : ctorSimple P c = true) :
    O.has_type P (.Env [] []) (.ADTV c θ vs) (.ADTType s θ) = true := by
  obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hc
  have hsm := ctorSimple_ok hsc hk
  have hv := flat_fields hW hi hc hf
  have hS : ∃ m ys inv eq, lookup_sort (sorts P) s = .Ok (.Sort m ys inv eq) ∧
      ts = erase_all (Intended.resolveA (bind_types ys θ []) (param_types fs)) := by
    cases P with
    | Program fns cs ss is fe ft =>
    simp only [ctors, sorts, fieldTys] at hk hf ⊢
    simp only [hk] at hf
    split at hf
    · next m ys inv eq hl =>
      cases hf
      exact ⟨_, _, _, _, hl, rfl⟩
    · cases hf
  obtain ⟨m, ys, inv, eq, hs, rfl⟩ := hS
  refine hT.detC _ _ (Inox.Quotient.adt_closed hT hO hk hs hθ ?_ fun i hinv' => ?_)
  · refine Inox.Quotient.params_closed hT hθ hsm ?_ fun p hp =>
      flat_closed hW hT hO (hx p hp) (hst p hp) (hv _ (List.of_mem_zip hp).2)
    simpa [eraseAll_length, Inox.Quotient.resolveA_length, param_types_len] using hn
  · subst hinv'
    refine Inox.Quotient.inv_closed hT hO hk hs hθ (hinv.resolve_left fun h => ?_) ?_
    · cases noInvB_none h hs
    · exact callsAlike_flat hO.toSoundRest (Bool.and_eq_true_iff.mp hW).2 hi hs (noFn_flat hW hO hi hc hf hn hx)

/-- **What the input constructs has a type of its sort**, at the instances of `W`: the constructions check the
invariants, which the graph leaves as they are or, where they read representations, that hold in the program too
(`InvsRead`). -/
theorem constructsTyped_flat {O : Oracle} {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound)
    {Gs : Graph} (hh : heldOk (Inox.Quotient.funs P) (Inox.Quotient.ctors P) (sorts P) = true)
    (hri : readInvsOk (Inox.Quotient.funs P) (Inox.Quotient.ctors P) (sorts P) = true)
    (hG : HeldOn Gs (Inox.Quotient.funs P) (Inox.Quotient.ctors P) (sorts P)) (hR : InvsRead Gs O P)
    {T : Id → List Ty → Option (Id × List LK)} {E : Id → Bool} {B : Id → Prop}
    (hE : ∀ {c s : Id} {θ : List Ty} {ks : List LK}, T c θ = some (s, ks) → E s = true → B c →
      ∃ s0, ctorSort P c = some s0 ∧ inList W s0 θ = true ∧ simpleA θ = true ∧ ctorSimple P c = true) :
    ConstructsTyped Gs O P T E B := by
  intro A fuel env c s args vs w ks ts hb hA hw hk hs hf hn hx hst
  obtain ⟨s0, hc, hi, hθ, hsc⟩ := hE hk hs hb
  have hnf := noFn_flat hW hO hi hc hf hn hx
  have hw' : w = .ADTV c (erase_all (O.resolve_all (env_types env) args)) vs ∧
      Inox.Quotient.InvHolds O P c (erase_all (O.resolve_all (env_types env) args)) vs := by
    cases P with
    | Program fns cs ss is fe ft =>
    cases env
    exact construct_read hO hh hri hG hR hA hnf hf hn hx hst hw
  obtain ⟨rfl, hv⟩ := hw'
  exact ⟨s0, .Env [] [], _, hc, flat_adt hW hT hO hc hi hθ hf hn hx hst (.inr hv) hsc⟩

end

/-! ## The check of a link -/

theorem detBs_of {W : Id → List Ty → Bool} : ∀ {ts : List Ty}, (∀ t ∈ ts, detB W t = true) →
    detBs W ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [detBs, h t (.head _), detBs_of fun u hu => h u (.tail _ hu), Bool.and_self]

/-- A value of a variable is one of those that the variables are bound to. -/
theorem lookup_mem_vals : ∀ {xs : List Id} {vs : List Value} {bs : List Binding} {x : Id} {v : Value},
    bind_all xs vs = .Ok bs → lookup_var bs x = .Ok v → v ∈ vs
  | [], [], _, _, _, h, hv => by
    simp only [bind_all, Result.Ok.injEq] at h
    subst h
    simp [lookup_var] at hv
  | [], _ :: _, _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, _, h, _ => by simp [bind_all] at h
  | y :: xs, a :: vs, bs, x, v, h, hv => by
    rw [bind_all] at h
    split at h
    · next bs0 h0 =>
      simp only [Result.Ok.injEq] at h
      subst h
      simp only [lookup_var] at hv
      split at hv
      · cases hv; exact .head _
      · exact .tail _ (lookup_mem_vals h0 hv)
    all_goals cases h

/-- The instances of `W` whose values hold no collection nor function value, by at most `n` rounds of
leaving out others. -/
def plainInsts (P : Program) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, _ => []
  | n + 1, W =>
    let W' := W.filter (plainInst P W)
    if W'.length == W.length then W else plainInsts P n W'

/-- The input has function values: variables of function types, uninterpreted functions, or lambdas that the query may name by
codes (`InputRead.codedLams`). -/
def InputRead.hasFns (R : InputRead) : Bool := R.takesFns || !R.codedLams.isEmpty

/-- `Link.lcTyped`, but for a dispatcher of total functions whose function values Inox types (`Link.totalDisp`). -/
def Link.lcOnly (L : Link) (R : InputRead) (g : Id) : Bool := L.lcTyped R g && !(R.total && L.clTyped R g)

theorem lcOnly_false {L : Link} {R : InputRead} {g : Id} (h : L.lcTyped R g = false) : L.lcOnly R g = false := by
  rw [Link.lcOnly, h]; rfl

theorem lcOnly_typed {L : Link} {R : InputRead} {g : Id} (h : L.lcOnly R g = true) : L.lcTyped R g = true := by
  rw [Link.lcOnly, Bool.and_eq_true] at h; exact h.1

theorem lcOnly_total {L : Link} {R : InputRead} {g : Id} (hP : R.total = true) (h : L.clTyped R g = true) :
    L.lcOnly R g = false := by
  rw [Link.lcOnly, hP, h]; exact Bool.and_false _

/-- A dispatcher of the codes of function values in the results of a dispatcher of classes: a dispatcher
of the link of a function type, where functions are partial, whose function values Inox types at the type of their
results (`Link.lcTyped`), and at the type of the dispatcher where the link reads them so (`Link.clTyped`), unless `ty` says
that it types the results. Unless the input has variables of
functions, the lambdas in the bodies of the functions and of the lambdas that the query may name by codes
are such lambdas too (`InputRead.codedClosedB`), and the input has no uninterpreted functions, so that the results of the applications of these hold closures of such lambdas
only. -/
def resCodeOk (R : InputRead) (L : Link) (ty : Bool) (g : Id) : Bool :=
  !R.total && ((L.sig R).apps g).isSome && (L.appTy R g).any isArrow && L.lcTyped R g &&
    (ty || !L.clTyped R g || typedPart R.ctors R.sorts (erase (L.dTy R g))) && (R.takesFns || R.codedClosedB && R.unintsFoB)

/-- Inox types the results of the function values of the dispatcher `g` of the arguments `ks`, which are function values
(`k`): the link reads the function values as typed (`Link.clTyped`), and the arguments are scalars, or function values
that Inox types. -/
def fnResTyped (R : InputRead) (L : Link) (g : Id) (ks : List LK) (k : LK) : Bool :=
  (k matches .code _) && L.clTyped R g && L.typedArgs R ks

/-- A function value has no parts but itself. -/
theorem valPart_fn {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P) {ts : List Ty} {u : Ty} {r x : Value}
    (h : O.has_type P (.Env [] []) r (.FunctionType ts u) = true) (hx : ValPart r x) : x = r := by
  have hA := hTW.toAnswered
  rw [(hTW.so hO).has_type _ _ _ _ (by twf)] at h
  cases r <;> simp only [Bool.and_eq_true, reduceCtorEq] at h
  induction hx with
  | refl => rfl
  | comp _ _ ih | field _ _ ih => cases ih

/-- The dispatchers of the link are of function types whose arguments are of flat types of the instances
`W`, or of functions, as Inox types them where functions are partial, or of datatypes whose values the program doesn't
compare, where the function values have results of their types (`Link.lcOnly`), unless their graphs answer nothing
(`Link.deadDisp`). The values that the program compares in the latter are of such flat types too (`Link.holdAll`). Their results hold no
collection, or are of flat types of these instances, but those of a dispatcher of classes (`Link.clsDisp`), whose function
values have results of their types (`Link.lcOnly`), may be or hold function values of dispatchers of `resCodeOk`
(`Link.resCodes`). -/
def dispatchTys (R : InputRead) (L : Link) (W : List (Id × List Ty)) : Bool :=
  let W0 := plainInsts R.program (W.length + 1) W
  W0.all (plainInst R.program W0) && ((L.holdAll R).all fun k =>
      let t := Inox.Lowered.kindTy L.srt (L.instTargs R) k
      detB (inList W) t && flatTyB (pSs R.program) t && eqCovB R.program t) && L.disps.all fun g => match erase (L.dTy R g) with
    | .FunctionType ts u => (L.deadDisp R g || ts.all (fun t => detB (inList W) t && Inox.Quotient.adtsCmpT R.program t &&
            (flatTyB (pSs R.program) t && eqCovB R.program t) ||
          !Inox.Quotient.fnFreeT t && (L.lcOnly R g || !R.total && typedPart R.ctors R.sorts t) ||
          L.lcOnly R g && !Inox.Quotient.adtsCmpT R.program t)) &&
        (if L.clsDisp R g then L.lcOnly R g && match (L.sig R).apps g with
            | some (ks, k) => (L.resCodes R k).all (resCodeOk R L (fnResTyped R L g ks k))
            | none => true
          else Inox.Quotient.simpleT u &&
            (plainTyB W0 u || detB (inList W) u && (flatTyB (pSs R.program) u && eqCovB R.program u)))
    | _ => false

/-- The type without refinements of the uninterpreted function `f` that the input calls at the type arguments
`θ`, where the program compares the values of its parameters and results: next to quotients, the solver
answers its calls by the results of its interpretation. -/
def InputRead.uintSig (R : InputRead) (f : Id) (θ : List Ty) : Option (List Ty × Ty) :=
  if R.unintCalls.any (fun p => p.1 == f && tysBeq p.2 θ) && closedTys θ &&
      (R.unintTparams f).length == θ.length then
    match erase (interpTy R f θ) with
    | .FunctionType ts u =>
      if cmpA (cmpSorts R.program) false ts && cmpT (cmpSorts R.program) false u then some (ts, u) else none
    | _ => none
  else none

theorem InputRead.uintSig_spec {R : InputRead} {f : Id} {θ : List Ty} {ts : List Ty} {u : Ty}
    (h : R.uintSig f θ = some (ts, u)) : R.takesFns = true ∧ (f, θ) ∈ R.unintCalls ∧ closedTys θ = true ∧
      (R.unintTparams f).length = θ.length ∧
      erase (interpTy R f θ) = .FunctionType ts u ∧ cmpA (cmpSorts R.program) false ts = true ∧
      cmpT (cmpSorts R.program) false u = true := by
  unfold InputRead.uintSig at h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨g, η⟩, hm, rfl, hθ⟩, hcl⟩, hln⟩ := hc
  cases tysBeq_eq _ _ hθ
  split at h
  swap
  · cases h
  next ts' u' he =>
  split at h
  swap
  · cases h
  next hk =>
  cases h
  simp only [Bool.and_eq_true] at hk
  refine ⟨?_, hm, hcl, hln, he, hk⟩
  simp only [InputRead.takesFns, Bool.or_eq_true, Bool.not_eq_true']
  exact .inr (List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hm))

/-- `uintSig` doesn't read the interpretations. -/
theorem InputRead.uintSig_interps (R : InputRead) (is : List Interpretation) :
    ({ R with interps := is } : InputRead).uintSig = R.uintSig := by
  have h : cmpSorts ({ R with interps := is } : InputRead).program = cmpSorts R.program := Inox.Quotient.cmpSorts_congr rfl rfl
  funext f θ
  unfold InputRead.uintSig
  rw [h]; rfl

/-- The check of the types of an input with quotients, for a link that keeps the equality of the
instances `es`: these are of sorts whose values are compared, and the types of the variables have
datatypes that the link lowers, and the sets of values of quotients that the lambdas capture as `capsClsB`
says. The quotients among these, and the instances of `typedInsts`, are of `quotInsts`, which are flat. The
variables of functions have dispatchers with arguments of flat types. The
refinements of the results of uninterpreted functions are ones that the solver may assume (`urefsQuotCheck`). -/
def quotTypesCheck (R : InputRead) (L : Link) (es : List Id) : Bool :=
  let P := R.program
  let W := quotInsts R L
  let V := allInsts R L
  flatAll P W && cmpSortsB P &&
  es.all (fun s => cmpT (cmpSorts P) false (.ADTType (L.srt s) (L.instTargs R s))) &&
  (V.all (varInst P V W) && R.vars.all (fun p => isFunArrow p.2 || varTyB V (erase p.2))) &&
  L.μ.all (fun (T, _) => match unRich T with
    | .ADTType s tps => bagRefB P s tps || allCtors P s fun c => (sort_equality P c).isNone ||
        (simpleA tps && inList W s tps)
    | _ => true) &&
  (quotTab R L).all (fun (c, θ, s, _) => !(typedInsts R L es).contains s || match ctorSort P c with
    | some s0 => inList W s0 θ && (simpleA θ && ((sort_equality P c).isNone || ctorSimple P c))
    | none => false) &&
  ((ctors P).any fun k => (sort_equality P (ctorId k)).isSome) &&
  dispatchTys R L W && ((!L.ψ.isEmpty || !R.takesFns) &&
    (L.υ.all fun (f, _) => (R.uintSig (L.fn f) (L.unintTargs f)).isSome &&
      !R.loose (interpTy R (L.fn f) (L.unintTargs f)) && (R.total || (L.θs.lookup f).isNone)) && (urefsQuotCheck R L && urefsDispCheck R L) &&
      capsClsB R L es)

/-- The solver answers the applications of the function value `v` by their results, where the input `R`
has variables of functions or `v` is a closure of a lambda that the query may name by a code, as are the
closures that it holds: `v` is equivalent to a congruent one. -/
def InputRead.Answers (O : Oracle) (R : InputRead) (v : Value) : Prop :=
  (R.takesFns = true ∨ ∃ ps b e, v = .ClosureV ps b e ∧ R.codes (.Lambda ps b) = true ∧ DeepBy R.Coded v) ∧
    AnsweredArgsFn O R.program (LinkRep (cmpSorts R.program) O R.program) v

/-- The values of kinds of `clsLK` hold closures of lambdas of `C` only, where their function values do. -/
theorem deepBy_of_has {T : Id → List Ty → Option (Id × List Inox.Lowered.LK)} {Cd : Inox.Lowered.Vals}
    {C : List Param → Expr → Prop} {Dc : Id → Bool}
    (hks : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → clsLKs Dc ks = true)
    (hc : ∀ g w, Cd.code g w → DeepBy C w) {k : Inox.Lowered.LK} {v : Value}
    (h : Inox.Lowered.Has T Cd k v) (hk : clsLK Dc k = true) : DeepBy C v := by
  induction h with
  | int => exact fun _ _ _ h => by cases h
  | bool => exact fun _ _ _ h => by cases h
  | tupleNil => exact deepBy_tuple (by simp)
  | tupleCons _ _ ih1 ih2 =>
    simp only [clsLK, clsLKs, Bool.and_eq_true] at hk
    have h2 := ih2 (by simpa only [clsLK] using hk.2)
    refine deepBy_tuple fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ih1 hk.1
    · exact h2.part (.tuple hx (.refl _))
  | code h => exact hc _ _ h
  | @data s c tps ks vs hk0 _ _ ih =>
    simp only [clsLK] at hk
    have h2 := ih (by simpa only [clsLK] using hks _ _ _ _ hk0 hk)
    intro ps b e hh
    cases hh with
    | adt hx hh' => exact (h2.part (.tuple hx (.refl _))) ps b e hh'
  | _ => simp [clsLK] at hk

/-- The input has function values where the solver answers the applications of some. -/
theorem InputRead.hasFns_of_answers {O : Oracle} {R : InputRead} {v : Value} (h : R.Answers O v) :
    R.hasFns = true := by
  rcases h.1 with h | ⟨ps, b, e, -, h, -⟩
  · simp [InputRead.hasFns, h]
  · simp only [InputRead.hasFns, Bool.or_eq_true]
    right
    cases hc : R.codedLams with
    | nil =>
      simp only [InputRead.codes, hc, List.any_nil, Bool.false_or, InputRead.codesDiv, InputRead.codedDivs,
        List.flatMap_nil, Bool.and_false] at h
      split at h <;> cases h
    | cons => rfl

/-- The function values of the values `v` of the input are congruent (`linkI`), where it has variables of
functions. -/
def InputRead.Congruent (O : Oracle) (R : InputRead) (v : Value) : Prop :=
  Within (linkI (cmpSorts R.program) O R) v

/-- The values of an input without variables of functions are any. -/
theorem InputRead.congruent_of_none {O : Oracle} {R : InputRead} (h : R.hasFns = false) (v : Value) :
    R.Congruent O v := fun _ _ h' => by cases h.symm.trans (show R.hasFns = true from h')

/-- The functions that the constraints of the input `R` call, and those that these call. -/
def InputRead.reached (R : InputRead) : List Id :=
  calledFrom R.funs R.funs.length ((R.final.flatMap (callInsts [] 10000)).map (·.1)).eraseDups

/-- The instances `S`, and those of the functions that their bodies call at them. -/
def InputRead.instsStep (R : InputRead) (S : List (Id × List Ty)) : List (Id × List Ty) :=
  (S ++ S.flatMap fun p => match lookup_fun R.funs p.1 with
    | .Ok (.FunDef _ xs _ _ _ body) => callInsts (xs.zip p.2) 10000 body
    | _ => []).foldl (fun acc p =>
      if acc.any fun q => q.1 == p.1 && tysBeq q.2 p.2 then acc else acc ++ [p]) []

/-- The instances of functions, at type arguments, that the constraints of `R` call, and those that the
bodies of these call. -/
def InputRead.instsReached (R : InputRead) : List (Id × List Ty) :=
  (R.funs.length + 1).repeat R.instsStep (R.final.flatMap (callInsts [] 10000))

/-- `B` is a function that the constraints of `R` reach, with results that are compared, whose body reads
the representations of some expressions over its parameters, such as parameters, fields of these or
applications of function parameters, each once, and has no other reads, in these expressions too: `B.body`
is its body, or its body after the steps of `SameBody.norm`, with variables for these reads, or, for `pc`, a piece of
one of these where the results are of a datatype (`PieceOf`); its type arguments resolve to an instance that the constraints reach (`InputRead.instsReached`). -/
def InputRead.BuiltForm (O : Oracle) (R : InputRead) (pc : Bool) (B : Inox.Quotient.Built) : Prop :=
  B.fn ∈ R.reached ∧ Inox.Quotient.readFn R.program B.fn = none ∧ ∃ tparams params pts ret body body0 body1 rs,
    lookup_fun (Inox.Quotient.funs R.program) B.fn = .Ok (.FunDef B.fn tparams params pts ret body) ∧
      tparams.length = B.targs.length ∧
      cmpT (cmpSorts R.program) false (O.resolve (bind_types tparams B.targs B.tenv) ret) = true ∧
      rs.map (·.1) = B.reads ∧ readNamed R.program rs B.body = some body1 ∧
      Inox.SameBody.sameBody params body body0 = true ∧ readsApart rs = true ∧
      (rs.map (·.1.2.1)).Nodup ∧ (∀ r ∈ rs, ∀ g ∈ callIds r.1.2.1,
        Inox.Quotient.readFn R.program g = none ∧ ¬ Inox.Quotient.IsRep R.program g) ∧
      (∀ g ∈ callIds B.body, Inox.Quotient.readFn R.program g = none ∧ ¬ Inox.Quotient.IsRep R.program g) ∧
      (body0 = body ∨ body0 = Inox.SameBody.norm 1000 params body) ∧ PieceOf pc ret body0 body1 ∧
      (B.fn, O.resolve_all B.tenv B.targs) ∈ R.instsReached

/-- The variables that the lambda of the parameters `ps` and the body `b` captures have in `vs` values of the
types that `Γ` gives them: values without function values, of compared types, or congruent function values
whose applications have results of their types. Those without a type in `Γ` have primitive values. -/
def InputRead.LamEnv (O : Oracle) (R : InputRead) (Γ : List (Id × Ty)) (ps : List Param) (b : Expr)
    (vs : List Binding) : Prop :=
  ∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w →
    (ibVarTy Γ y = none ∧ Inox.Encoded.IsPrim w = true) ∨ ∃ T, ibVarTy Γ y = some T ∧
      ((O.has_type R.program (.Env [] []) w (erase T) = true ∧
          cmpT (cmpSorts R.program) false (erase T) = true ∧ FoV w) ∨
        ∃ ts u, erase T = .FunctionType ts u ∧
          CongruentT O R.program (LinkRep (cmpSorts R.program) O R.program) ts u w ∧
          FnTyped O R.program ts u w ∧ R.Answers O w)

/-- What the solver assumes of the quotients of the input `R`. The closures of its lambdas are congruent where
these satisfy `C`, in the types of the variables that they capture and the types of their parameters and results. For
`pc`, also the branches of the bodies of functions can't tell the members of the classes apart (`BuiltForm`): the checker
proves this of the quotients that it encodes bags by, and nothing assumes it of those of an input. -/
structure InputRead.QuotientsOk (O : Oracle) (R : InputRead)
    (C : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop) (pc : Bool := false) : Prop where
  /-- `QuotientAssumption`, of the representations that are compared (`cmpSorts`), for the program of `R`
  and the constraints on its variables that are lowered. Where the input has variables of functions,
  these are congruent, and the solver answers their applications by the results. The equivalences that
  the reader doesn't read as predicates (`R.props`) give Booleans. The members of the classes that the
  solver reads are the least ones of the classes of the values of the types of their sorts, and any of
  the others. -/
  quots : ∃ ch, Inox.Quotient.AgreesX O R.program (fieldShapes R.program)
      (LinkRep (cmpSorts R.program) O R.program) ch ∧
    QuotientAssumption (LinkRep (cmpSorts R.program) O R.program) O R.program (fieldShapes R.program)
      (fun _ => none) (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final (R.Answers O)
      (linkI (cmpSorts R.program) O R)
      (fun f => R.props.contains f = true) ch
  /-- The semantics decides the propositions that the equivalences that the reader reads as predicates
  give on representations. -/
  decided : ∀ c f tps x y, sort_equality R.program c = some f → R.props.contains f = true →
    LinkRep (cmpSorts R.program) O R.program f tps x → LinkRep (cmpSorts R.program) O R.program f tps y →
    PredDecided O R.program f tps x y
  /-- The interpretations of the uninterpreted functions are congruent. -/
  unints : ∀ f θ ts u i, R.uintSig f θ = some (ts, u) → lookup_interpretation R.interps f θ = .Ok i →
    Inox.Quotient.CongruentFn O R.program (LinkRep (cmpSorts R.program) O R.program) (Inox.Quotient.shapeA ts)
      (Inox.Quotient.shapeT u) (interpClo i)
  /-- The closures of the lambdas of the input that the query may name by codes are congruent at the types
  that they are admitted at, in environments of values of the types of the variables that they capture
  (`InputRead.LamEnv`). Those that take functions have equal results on the same congruent functions. The
  lambdas that `C` accepts have the types of their type parameters in the place of these (`LamInst`). -/
  lams : ∀ Γ ps b ts u tys ps1 b1, R.codes (.Lambda ps b) = true → LamInst O tys ps b ps1 b1 →
    C Γ ps1 b1 ts u → ∀ vs, R.LamEnv O Γ ps b vs → ∀ T,
    erase T = .FunctionType ts u →
    admitted O R.program T (.ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))) = true →
    CongruentT O R.program (LinkRep (cmpSorts R.program) O R.program) ts u
      (.ClosureV ps b (capture (.Env tys vs) (.Lambda ps b)))
  /-- The chosen members of the classes of the values that such a closure captures (`linkCap`) stand for these
  values: the closure that captures them has results that the one that captures the values has too, up to
  `ResRel`, on related arguments. -/
  lamCaps : ∀ Γ ps b ts u, R.codes (.Lambda ps b) = true → C Γ ps b ts u → ∀ vs, R.LamEnv O Γ ps b vs → ∀ T,
    erase T = .FunctionType ts u → ∀ c, c = .ClosureV ps b (capture (.Env []
      (vs.map (Inox.Quotient.mapBind (linkCap (cmpSorts R.program) O R (R.Answers O))))) (.Lambda ps b)) →
    admitted O R.program T c = true →
    ∀ us us', Inox.Quotient.ArgsRel O R.program (LinkRep (cmpSorts R.program) O R.program) ts us us' →
    ∀ n v, fapply noGraph O R.program n c us = .Ok v →
      ∃ m w, fapply noGraph O R.program m (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) us' = .Ok w ∧
        Inox.Quotient.ResRel O R.program (LinkRep (cmpSorts R.program) O R.program) u v w
  /-- The bodies of these lambdas can't tell the members of a class apart, as the constraints can't: where
  such a closure, with the chosen members of the classes of the values that it captures (`linkCap`), has a
  result on arguments of a type that it is admitted at, where those that are functions are congruent, its body
  has an equal one where the chosen members of the classes are read, as the solver reads it, or the same one
  where the results hold function values, which the program doesn't compare. -/
  lamReads : ∀ Γ ps b ts u, R.codes (.Lambda ps b) = true → C Γ ps b ts u → ∀ vs, R.LamEnv O Γ ps b vs → ∀ T,
    erase T = .FunctionType ts u → ∀ c, c = .ClosureV ps b (capture (.Env []
      (vs.map (Inox.Quotient.mapBind (linkCap (cmpSorts R.program) O R (R.Answers O))))) (.Lambda ps b)) →
    admitted O R.program T c = true →
    ∀ us, us.length = ts.length → (∀ (i : Nat) t a, ts[i]? = some t → us[i]? = some a →
      GoodArg O R.program (LinkRep (cmpSorts R.program) O R.program) t a) →
    ∀ n v, fapply noGraph O R.program n c us = .Ok v →
      BodyReads (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program u ps b
        (capture (.Env [] vs) (.Lambda ps b)) us v
  /-- A function that is called on a value of a quotient reads any representation of its class with equal
  results: the solver reads the one that the value is built from. This is false of an input that reaches
  a function that tells the members of a class apart, as one that returns the representation does. -/
  builts : ∀ B, R.BuiltForm O pc B →
    Inox.Quotient.BuiltWith (fun v w => Inox.Quotient.Veq O R.program v w true) O R.program
      (LinkRep (cmpSorts R.program) O R.program) (linkCh (cmpSorts R.program) O R (R.Answers O))
      (fun _ => none) [B] (R.Answers O)
      (linkI (cmpSorts R.program) O R)
  /-- The invariants of the sorts that call functions on the quotients in a value can't tell the members of a class
  apart, as the constraints can't: they hold of the same values where the chosen members of the classes are read.
  This says nothing of the invariants that read no representation (`heldSet`). -/
  invs : InvsRead (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program
  /-- Neither can the predicates of the refinements of the results of uninterpreted functions that call functions on
  quotients: they hold of the results of the calls where the chosen members of the classes are read, as in the
  program. This says nothing of those that read no representation (`refHeldB`). -/
  refs : RefsRead (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R

theorem hasQuotients_of_check {R : InputRead} {L : Link} {es : List Id}
    (h : quotTypesCheck R L es = true) : HasQuotients R.program := by
  simp only [quotTypesCheck, Bool.and_eq_true] at h
  obtain ⟨k, -, h⟩ := List.any_eq_true.mp h.1.1.2
  obtain ⟨f, h⟩ := Option.isSome_iff_exists.mp h
  exact ⟨_, f, h⟩

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] [ByResults] in
theorem mem_erase_fixed : ∀ {ts : List Ty}, erase_all ts = ts → ∀ {t : Ty}, t ∈ ts → erase t = t
  | [], _, _, h => by cases h
  | t :: ts, h, t', hm => by
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mem_erase_fixed h.2 hm

omit [FunTyping] [ByResults] in
/-- What `resFnTy` checks of the type of the results, as `fnTyped_of_tcv` asks it. -/
theorem resTy_of {R : InputRead} {u : Ty} (h : R.total = false ∧ (typedTy R.ctors R.sorts u = true ∨
      (Inox.Quotient.fnFreeT u && Inox.Quotient.adtsCmpT R.program u) = false) ∨ totalTy R.ctors R.sorts u = true)
    (hf : Inox.Quotient.fnFreeT u = true) (hc : Inox.Quotient.adtsCmpT R.program u = true) :
    Inox.Typing.PartialFns R.program ∧ typedTy (pCs R.program) (pSs R.program) u = true ∨
      totalTy (pCs R.program) (pSs R.program) u = true :=
  h.imp_left fun h => ⟨by simp [InputRead.program, Inox.Typing.PartialFns, h.1],
    h.2.resolve_right (by rw [hf, hc]; decide)⟩

omit [FunTyping] [ByResults] in
/-- The closure of a type-checked lambda of parameters of `tcvTy` types, or of types whose data types have
the typing of their equalities, and a result of a `typedTy` type, where functions are partial, or of `totalTy`, has results of the type of the result on values of the erased
types of its parameters, whether or not Inox gives the closure its type. -/
theorem fnTyped_of_tcv {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingFull P)
    {ts : List Ty} {u : Ty}
    (hts : ∀ t ∈ ts, Inox.Quotient.fnFreeT t = true → Inox.Quotient.adtsCmpT P t = true → ∀ v, ArgTyped O P t v →
      O.has_type P (.Env [] []) v t = true)
    (hT : ∀ t ∈ ts, tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) t = true ∨
      HasTyFields P ∧ HasTyOk (pSs P) t = true ∧ EqCov P t) (hE1 : erase_all ts = ts)
    (hu : Inox.Quotient.fnFreeT u = true → Inox.Quotient.adtsCmpT P u = true →
      Inox.Typing.PartialFns P ∧ typedTy (pCs P) (pSs P) u = true ∨ totalTy (pCs P) (pSs P) u = true)
    (hE2 : erase u = u) {w : Value}
    (hw : TCV O P (.FunctionType ts u) w) : FnTyped O P ts u w := by
  intro hff hfc vs hl hvs n r hr
  replace hu := hu hff hfc
  have hx : TCVL O P ts vs := tcvl_of_zip hl fun p m => by
    have ht := (List.of_mem_zip (a := p.1) m).2
    cases hd : Inox.Quotient.fnFreeT p.2 with
    | false => exact (hvs p m).2 (.inl hd)
    | true =>
      cases hac : Inox.Quotient.adtsCmpT P p.2 with
      | false => exact (hvs p m).2 (.inr hac)
      | true =>
      have hE : erase p.2 = p.2 := mem_erase_fixed hE1 ht
      rcases hT _ ht with h | ⟨hF, hk, hq⟩
      · have := tcv_of_open hO hTW (T := p.2) (by rw [hE]; exact h)
          (openAns_true hTW (by simp [Question.IsExt]) (hts _ ht hd hac _ (hvs p m)))
        rwa [hE] at this
      · have := tcv_of_true hO hTW.toAnswered (hasTy_parts hF) (tys := []) (vars := []) (T := p.2)
          (by rw [Inox.QEquiv.resolveT_nil, hE]; exact ⟨hk, hq⟩) (hts _ ht hd hac _ (hvs p m))
        rwa [Inox.QEquiv.resolveT_nil, hE] at this
  have hrt : TCV O P u r := apply_tcv hO hw hx (Inox.Truth.fapply_sound_guarded hO hTW hr)
  have ht : O.has_type P (.Env [] []) r u = true :=
    hTW.detC _ _ (typed_of_tcv hO hTW u hu hE2 [] hrt)
  have h := Inox.Quotient.hasE_of_type hTW.toTypingWF hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) ht
  have hs := Inox.Quotient.stored_of_type hTW.toTypingWF hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) ht
  rw [show env_types (.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil, hE2] at h hs
  exact ⟨h, hs⟩

/-- **A solution of an input with quotients gives one of the query**, where the checks of the link
hold, under what the solver assumes of the quotients, if its function values are congruent. -/
theorem quot_model_checked (off : ¬ByResults.on) (hful : ByResults.fulls = []) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hL : Inox.Extend.LogosTyping) (hTW : O.TypingFull R.program)
    (hTQ : O.TypingFull (linkProgram R r L)) (hsrc : sourceCheck r = true) {Q : Quots} {es : List Id}
    (hQL : L.quots = some Q) (hq : quotLinkCheck R r L Q es = true)
    {xq : LK → Bool} {M : List (Id × List Ty × Id)} (hchk : firstOrderCheck R r L xq M = true)
    (hEC : O.ExtCoherent)
    (hxq : ∀ k, xq k = true → quotXq R.program es.contains L.srt k = true ∨ fnXq R L k = true) (hft : R.funTysOk = true)
    (hty : quotTypesCheck R L es = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    {C : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop}
    {pc : Bool} (hA : HasQuotients R.program → R.QuotientsOk O C pc)
    (hC : ∀ c ps0 b0 g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) → ∀ ps b,
      (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr → ∀ ts u, erase (L.dTy R g) = .FunctionType ts u →
        C (L.inCtx R c) ps b ts u)
    (hIDecl : R.unintsFoB = true → R.InterpsNoClo)
    (hR : R.hasFns = true → O.Respects) {vs : List Value} (hSol : InputSolution O R vs)
    (hI : ∀ v ∈ vs, R.Congruent O v) {Own : Value → Ty → Prop}
    (hOwnS : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O) → ∀ x y k v v' T0 p w A, x ∈ R.vars.map Prod.fst →
      L.ctx R x = some (.Variable y, k) → SetPart r y v' T0 p w A → Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) k v →
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k v v'
        (linkCT O (linkCd O R.program) R L) →
      ∀ B xs, w = .SetV B xs → ∀ u ∈ xs, Own u A)
    (hdflt : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O) → ∀ A,
      FragTy (dataOf r) A → setElTy R r L A = true → ∃ v,
      O.has_type (linkProgram R r L) (.Env [] []) v A = true ∧ HasV (dataOf r) v A ∧ Own v A)
    (hInvS : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O) →
      InvsHold (cmpSorts R.program) O R r L es (R.Answers O))
    (hUp : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O) →
      ∃ up, UpPairs O R.program (linkProgram R r L) (L.sig R)
        (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
        (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (linkCT O (linkCd O R.program) R L) up M ∧
        TypFnsUp (baseGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O R.program (linkProgram R r L) (L.sig R)
          (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
          (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (linkCT O (linkCd O R.program) R L) up ∧
        TypFnsUp (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O R.program (linkProgram R r L) (L.sig R)
          (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
          (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (linkCT O (linkCd O R.program) R L) up) :
    ∃ vs', let G := linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)
      QuotCtx (cmpSorts R.program) O R r L Q es (R.Answers O) Own vs' ∧
      (∀ e ∈ r.equations, AnswerTy G (dataOf r) e ∧
        (Q.ans.contains (sigOf e).name = false → G (sigOf e).name = none)) ∧
      FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r) ∧
      List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      SolutionQ G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' := by
  have hTF := hTW
  replace hTW := hTW.toTypingWF
  have hHQ := hasQuotients_of_check hty
  simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hty
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, tV, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, ⟨⟨t9, tU⟩, tR, tRd⟩, tC⟩ := hty
  simp only [dispatchTys, Bool.and_eq_true, List.all_eq_true] at t8
  obtain ⟨⟨t10, tH⟩, t8⟩ := t8
  have hLams := (hA hHQ).lams
  have hReads := (hA hHQ).lamReads
  have hCaps := (hA hHQ).lamCaps
  have hUn := (hA hHQ).unints
  have hdec := (hA hHQ).decided
  have hRI := (hA hHQ).invs
  have hRR := (hA hHQ).refs
  obtain ⟨ch, hch, hA⟩ := (hA hHQ).quots
  have hRd := linkCh_reads (F := R.Answers O) hch hA.reads
  have hlc : lamsClosed R r L = true := by
    simp only [firstOrderCheck, Bool.and_eq_true] at hchk
    exact hchk.2.2
  have hTab := quotTab_in R L
  have hK : QuotKinds R.program (L.ctorKinds R) es.contains (L.instTargs R) L.srt := by
    simp only [quotLinkCheck, Bool.and_eq_true] at hq
    exact quotKinds_of_check hTab hq.1.1.1.1.1.1.1.1.1.1.2.1
  have hFO : L.firstOrder = true := by
    simp only [firstOrderCheck, Bool.and_eq_true] at hchk
    exact hchk.1.1.1.1.1.1.2
  have hN := flatShape_inst t1
  obtain ⟨hheld, hri⟩ : heldOk R.funs R.ctors R.sorts = true ∧ readInvsOk R.funs R.ctors R.sorts = true := by
    simp only [firstOrderCheck, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
    unfold linkCheckOn at hl
    simp only [Bool.and_eq_true] at hl
    simpa [hQL] using hl.1.2.1
  have hHG : HeldOn (linkSrc (cmpSorts R.program) O R (R.Answers O)) R.funs R.ctors R.sorts :=
    heldOn_classGraph' fun f hf => ⟨by
      simp only [quotLinkCheck, Bool.and_eq_true] at hq
      have := List.all_eq_true.mp hq.1.1.1.1.1.1.1.1.2 f (List.contains_iff_mem.mp hf)
      rw [Inox.Quotient.readB_eq, Option.isNone_iff_eq_none] at this
      exact this, rfl⟩
  have hD := detFields_flat t1 hO.toSoundRest
  have hDi := (invDet_flat hO.toSoundRest hTW hD (Bool.and_eq_true_iff.mp t1).2 : Inox.Quotient.InvDet O _ _)
  -- Inox admits the closures of the lambdas that the link names by codes at a type of the erasure of that of
  -- their dispatcher, and their applications have results of their type
  have adm : ∀ c ps0 b0 g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) →
      ∀ ps b, R.codes (.Lambda ps b) = true → ∀ tys vs, CodeTy O R L g (lamClo ps b tys vs) →
      ∀ ts u, erase (L.dTy R g) = .FunctionType ts u → ∃ T', erase T' = .FunctionType ts u ∧
        admitted O R.program T' (lamClo ps b tys vs) = true ∧ FnTyped O R.program ts u (lamClo ps b tys vs) := by
    intro c ps0 b0 g hl ps b hcodes tys vs hcd ts u he
    obtain ⟨-, -, -, -, -, hclT, hdisp⟩ := lamsClosed_lam hlc hl
    have h8 := t8 _ (Link.mem_disps hdisp)
    have h8' := h8
    have hdd : L.deadDisp R g = false := deadDisp_false (.inr ⟨ps, b, _, hcd, hcodes⟩)
    simp only [he, hdd, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h8'
    -- the values of the types of the parameters that are no functions are typed at them
    have hdat : ∀ t ∈ ts, Inox.Quotient.fnFreeT t = true → Inox.Quotient.adtsCmpT R.program t = true →
        ∀ v, ArgTyped O R.program t v →
        O.has_type R.program (.Env [] []) v t = true := fun t ht hd hac v hv => by
      have h := h8'.1 t ht
      simp only [hd, hac, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.and_eq_true] at h
      exact argTyped_det hO hTW hD hDi h.1.1 hac hv
    have hE1 : erase_all ts = ts ∧ erase u = u := by
      have h := congrArg erase he
      rw [erase_erase, he] at h
      simp only [erase, Ty.FunctionType.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    obtain ⟨T, hT, ⟨-, htcv⟩, hty⟩ := hcd
    have hdT : L.dTy R g = T := by simp only [Link.dTy, hT, Option.getD_some]
    rw [hdT] at he
    rw [he] at htcv
    refine ⟨erase T, by rw [erase_erase, he], admitted_of_tcv hTF.noOpaque (T := erase T) (by rw [erase_erase, he]) htcv, ?_⟩
    cases hlcT : L.lcTyped R g with
    | true =>
      -- a lambda of parameters of `tcvTy` and of a result of `typedTy`, where functions are partial
      simp only [Link.lcTyped, resFnTy, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hT, Option.any_some, he] at hlcT
      obtain ⟨hu, hts⟩ := hlcT
      refine fnTyped_of_tcv hO hTF hdat
        (fun t ht => ?_) hE1.1 (resTy_of hu) hE1.2 htcv
      have h := List.all_eq_true.mp hts t ht
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      exact h.imp id fun h => ⟨hasTyFieldsB_ok h.1, h.2.1, eqCovB_ok h.2.2⟩
    | false =>
      have ht := hty.1 (hclT.resolve_right (by rw [hlcT]; exact Bool.false_ne_true)) []
      rw [he] at ht
      have hsu : Inox.Quotient.simpleT u = true := by
        have h := h8'.2
        cases hcg : L.clsDisp R g
        · simp only [hcg, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
          exact h.1
        · simp [hcg, lcOnly_false hlcT] at h
      refine fnTyped_of_type hO hTW hTW (fun t hm v hv => ?_) hsu ht
      cases hd : Inox.Quotient.fnFreeT t with
      | true =>
        have h := h8'.1 t hm
        simp only [lcOnly_false hlcT, hd, Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_eq_true] at h
        exact argTyped_det hO hTW hD hDi h.1.1 h.1.2 hv
      | false =>
        have h := h8'.1 t hm
        simp only [lcOnly_false hlcT, hd, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_and,
          Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases h with h | ⟨hP, h⟩
        · exact argTyped_det hO hTW hD hDi h.1.1 h.1.2 hv
        · exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hP]) h
            (mem_erase_fixed hE1.1 hm) [] (hv.2 (.inl hd))
  -- the captured values of these lambdas are of the types of the captured variables
  have envOk : ∀ {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {vs : List Binding},
      CapturesOk (cmpSorts R.program) O R L (R.Answers O) Γ ps b vs → R.LamEnv O Γ ps b vs := by
    intro Γ ps b vs h y w hy hw
    refine (h y w hy hw).imp id fun ⟨T, hT, h⟩ => ⟨T, hT, h.imp id ?_⟩
    rintro ⟨g', Ts, U, rfl, ha, hf⟩
    have he : erase (L.dTy R g') = .FunctionType (erase_all Ts) (erase U) := by
      simp only [Link.dTy, ha, Option.getD_some]; rfl
    exact ⟨_, _, rfl, (hf.2.2 _ _ he).1, (hf.2.2 _ _ he).2, hf.2.1⟩
  -- the function values of the type of a dispatcher of `Link.lcTyped` have results of the type of the result
  have fnT : ∀ g ts u, g ∈ L.disps → erase (L.dTy R g) = .FunctionType ts u →
      L.deadDisp R g = false → L.lcTyped R g = true → ∀ v, TCV O R.program (.FunctionType ts u) v →
      FnTyped O R.program ts u v := by
    intro g ts u hdisp he hdd hlcT v htcv
    have h8 := t8 _ hdisp
    simp only [he, hdd, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h8
    have hdat : ∀ t ∈ ts, Inox.Quotient.fnFreeT t = true → Inox.Quotient.adtsCmpT R.program t = true →
        ∀ v, ArgTyped O R.program t v →
        O.has_type R.program (.Env [] []) v t = true := fun t ht hd hac v hv => by
      have h := h8.1 t ht
      simp only [hd, hac, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.and_eq_true] at h
      exact argTyped_det hO hTW hD hDi h.1.1 hac hv
    have hE1 : erase_all ts = ts ∧ erase u = u := by
      have h := congrArg erase he
      rw [erase_erase, he] at h
      simp only [erase, Ty.FunctionType.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    obtain ⟨T, hT⟩ : ∃ T, L.appTy R g = some T := by
      cases h : L.appTy R g with
      | some T => exact ⟨T, rfl⟩
      | none => simp [Link.lcTyped, h] at hlcT
    have hdT : L.dTy R g = T := by simp only [Link.dTy, hT, Option.getD_some]
    rw [hdT] at he
    simp only [Link.lcTyped, resFnTy, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hT, Option.any_some, he] at hlcT
    obtain ⟨hu, hts⟩ := hlcT
    refine fnTyped_of_tcv hO hTF hdat
      (fun t ht => ?_) hE1.1 (resTy_of hu) hE1.2 htcv
    have h := List.all_eq_true.mp hts t ht
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.imp id fun h => ⟨hasTyFieldsB_ok h.1, h.2.1, eqCovB_ok h.2.2⟩
  have hFc0 : ∀ v, R.Answers O v → ∃ ps b e, v = .ClosureV ps b e := fun v h => h.2.2.1
  have hFn0 : ∀ ps b e, L.ψ = [] → R.codes (.Lambda ps b) = false → ¬ R.Answers O (.ClosureV ps b e) :=
    fun ps b e hψ hc hv => by
      rcases hv.1 with h | ⟨ps', b', e', he, h, -⟩
      · simp [hψ, h] at t9
      · cases he; rw [hc] at h; cases h
  have hTc : ∀ g, L.totalDisp R g = true → L.clsDisp R g = false := fun g htd => by
    simp only [Link.totalDisp, Bool.and_eq_true, Option.isSome_iff_exists] at htd
    obtain ⟨⟨hPt, p, hg⟩, hcl⟩ := htd
    have h8 := t8 _ (Link.apps_disp hFO hg)
    cases hcg : L.clsDisp R g with
    | false => rfl
    | true =>
      split at h8
      · simp [hcg, lcOnly_total hPt hcl] at h8
      · cases h8
  -- the applications of the function values of a dispatcher of total functions have results
  have hTot : ∀ g ts u, L.totalDisp R g = true → erase (L.dTy R g) = .FunctionType ts u →
      ∀ w, FnVal (cmpSorts R.program) O R L (R.Answers O) g w → ∀ us, us.length = ts.length →
        (∀ p ∈ us.zip ts, ArgTyped O R.program p.2 p.1) → ∃ n v, apply O R.program true n w us = .Ok v := by
    intro g ts u htd he w hw us hl hz
    have hcg := hTc g htd
    simp only [Link.totalDisp, Bool.and_eq_true, Option.isSome_iff_exists] at htd
    obtain ⟨⟨hPt, p, hg⟩, hcl⟩ := htd
    have h8 := t8 _ (Link.apps_disp hFO hg)
    have hdd : L.deadDisp R g = false := by
      cases h : L.deadDisp R g with
      | false => rfl
      | true => exact (deadDisp_spec hFc0 hFn0 h hw.1 hw.2.1).elim
    simp only [he, hdd, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h8
    have hlcT : L.lcOnly R g = false := lcOnly_total hPt hcl
    obtain ⟨T, hT, -, hty, -⟩ := hw.1
    have hdT : L.dTy R g = T := by simp only [Link.dTy, hT, Option.getD_some]
    have ht := hty hcl []
    rw [← hdT, he] at ht
    obtain ⟨_, _, _, -, -, -, hfr, -⟩ := (Inox.Lowered.has_type_fn hO hTW.toAnswered).mp ht
    refine terminates_apply hO hTW.toAnswered (by simp [TotalFns, InputRead.program, hPt]) hfr
      (hTW.detC _ _ (Inox.Quotient.det_types hTW hl fun p m => hTW.toAnswered.det hO ?_))
    have h := h8.1 _ (List.of_mem_zip (a := p.1) m).2
    simp only [hlcT, hPt, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.and_eq_true] at h
    exact argTyped_det hO hTW hD hDi h.1.1 h.1.2 (hz p m)
  have hRT : RepsTyped O R.program (L.μ.map fun p => (unRich p.1, p.2))
      (chosenRep O R.program (Inox.Quotient.fieldShapes R.program) (LinkRep (cmpSorts R.program) O R.program)) := by
    refine repsTyped_chosenB hO hTW hA.laws (sortsCmp_cmpSorts t2) (fun h h' => hK.inj h h') hD hDi ?_
    intro s tps s' hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    have h5 := t5 _ hp
    simp only [he.1, Bool.or_eq_true] at h5
    refine h5.imp id fun h5 c fs hc hne => ?_
    have h := allCtors_ok h5 (c := c) (by
      revert hc
      cases R.program
      simp only [pCs, ctorSort]
      intro hc
      rw [hc])
    simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, hne, false_or, Bool.and_eq_true] at h
    exact h
  have hqc := fun H => capSame_quot (es := es) (F := R.Answers O) off hTW hlc tC H (sortsCmp_cmpSorts t2)
    (fun c f tps x hc hp hx => hA.boolRep hc hp hx)
    (by
      simp only [quotLinkCheck, Bool.and_eq_true] at hq
      exact quotKinds_of_check hTab hq.1.1.1.1.1.1.1.1.1.1.2.2)
    (by
      simp only [quotLinkCheck, Bool.and_eq_true] at hq
      exact kindTys_of_check hTab (fun s h => List.contains_iff_mem.mp h) hq.1.1.1.1.1.1.1.1.1.1.2.2)
    hD hDi hN.cov (fun ts u h => by simp [InstTy, detB] at h) (fun _ h1 h2 h3 => ⟨⟨h1, h2⟩, h3⟩)
  refine quot_model off hful hO hRsp hL hTF hTQ hsrc hQL hq hchk hEC hxq hft hinst hHQ (sortsCmp_cmpSorts t2) rfl
    (fun s hs => t3 s (List.contains_iff_mem.mp hs))
    (fun x hx T hT => by
      obtain ⟨T', hT', hc, -⟩ := R.selfs_spec hx
      rw [hT] at hT'; cases hT'
      exact hc) (varTys_closed tV) (fun p hp hf => by simpa [hf] using t4 p hp)
    (repsOfTy_chosen hO hTW hA.laws (fun h h' => hK.inj h h') hN (quotTys_var tV))
    hRT hA hRd hdec
    hFc0 hFn0 hRI
    (fun ⟨_, h⟩ => decides hO (hR (InputRead.hasFns_of_answers h)) hTW _) hN.cov ?_ ?_ ?_ ?_
    (constructsTyped_flat (B := fun c => (L.sig R).builds c = true ∨ ∃ f, sort_equality R.program c = some f)
      t1 hTW hO hheld hri hHG hRI ?_) hTc hTot hSol hI ?_ ?_ ?_ ?_ tRd ?_ ?_ hqc ?_ ?_ hOwnS hdflt hInvS
    (fun H => refsHold_of_reps hO hTW (by rw [linkCodes_of_eq hHQ]; exact hRT) hSol H) hUp
  · intro g ks k hg hdd hcg i hi hdt hac
    have hx := Link.apps_disp hFO hg
    have h8 := t8 _ hx
    simp only [quotLinkCheck, dispatchOk, Bool.and_eq_true, List.all_eq_true] at hq
    have h := hq.2.1.1 _ hx
    simp only [hg, dispAt, hcg, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    obtain ⟨ts, h5, hts⟩ := dispTyB_spec h.2.1.1.2
    rw [hts hdd] at h5
    simp only [h5, hdd, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h8
    have h := h8.1 _ (List.mem_map_of_mem hi)
    simp only [hdt, hac, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.and_eq_true] at h
    exact ⟨⟨h.1.1, h.2.1⟩, eqCovB_ok h.2.2⟩
  · -- the compared values next to function values
    intro k hk
    have h := tH k hk
    exact ⟨⟨⟨h.1.1, h.1.2⟩, eqCovB_ok h.2⟩, fun v hv => contains_function_of_noFn
      (Inox.Quotient.noFn_hasE (fun _ _ _ _ _ h h' => (hD _ _ _ _ _ h h').2) hv h.1.1)⟩
  · intro g ks k hg hcg
    have hx := Link.apps_disp hFO hg
    have h8 := t8 _ hx
    simp only [quotLinkCheck, dispatchOk, Bool.and_eq_true, List.all_eq_true] at hq
    have h := hq.2.1.1 _ hx
    simp only [hg, dispAt, hcg, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
    obtain ⟨ts, h5, -⟩ := dispTyB_spec h.2.1.1.2
    simp only [h5, hcg, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true] at h8
    exact h8.2.2.imp (fun h v hv => plain_of_hasE t10 hv h) fun h =>
      ⟨fun v hv => contains_function_of_noFn
        (Inox.Quotient.noFn_hasE (fun _ _ _ _ _ h h' => (hD _ _ _ _ _ h h').2) hv h.1), ⟨h.1, h.2.1⟩, eqCovB_ok h.2.2⟩
  · -- the function values in the results of dispatchers of classes are function values of their dispatchers
    intro g ks k hg hcg g' hg' x htx hcx ⟨j, w, vs, m, r, hj, hvs, hr, hx⟩
    have hx8 := t8 _ (Link.apps_disp hFO hg)
    obtain ⟨ts0, u0, he0⟩ : ∃ ts u, erase (L.dTy R g) = .FunctionType ts u := by
      split at hx8
      · next h => exact ⟨_, _, h⟩
      · cases hx8
    simp only [he0, hcg, ite_true, hg, Bool.and_eq_true, List.all_eq_true] at hx8
    have hrc := hx8.2.2 g' hg'
    simp only [resCodeOk, Bool.and_eq_true, Option.isSome_iff_exists, Option.any_eq_true,
      Bool.or_eq_true (_ || !L.clTyped R g')] at hrc
    obtain ⟨⟨⟨⟨⟨hPt, p', hap'⟩, T, hT, harr⟩, hlc'⟩, htp⟩, hgate⟩ := hrc
    have hdT : L.dTy R g' = T := by simp only [Link.dTy, hT, Option.getD_some]
    obtain ⟨ts', u', he'⟩ : ∃ ts u, erase (L.dTy R g') = .FunctionType ts u := by
      have h := hlc'
      simp only [Link.lcTyped, resFnTy, hT, Option.any_some, ← hdT] at h
      split at h
      · next h' => exact ⟨_, _, h'⟩
      · simp at h
    obtain ⟨ps, b, e, rfl⟩ : ∃ ps b e, x = .ClosureV ps b e := by
      have h := htx
      rw [he'] at h
      exact Inox.Quotient.closure_of_admitted (admitted_of_tcv hTF.noOpaque he' h)
    have hPt : R.total = false := by simpa using hPt
    have hF : R.Answers O (.ClosureV ps b e) := by
      refine ⟨?_, hHQ, ⟨_, _, _, rfl⟩, _, .refl _, .inr ⟨ts', u', hcx ts' u' he'⟩⟩
      cases hfv : R.takesFns with
      | true => exact .inl rfl
      | false =>
      have hks : clsLKs (L.clsSorts R) ks = true ∧ erase (L.dTy R g) =
          .FunctionType (clsTys (L.fnTys R) (L.clsTyD R) ks) (clsTy (L.fnTys R) (L.clsTyD R) k) := by
        simp only [quotLinkCheck, dispatchOk, Bool.and_eq_true, List.all_eq_true] at hq
        have h := hq.2.1.1 _ (Link.apps_disp hFO hg)
        simp only [hg, dispAt, hcg, ite_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        exact ⟨h.2.1.1.1.1, clsTyB_spec h.2.1.1.2⟩
      have hTyC := (clsTys_link (clsDataB_of_check hq)).1
      have hvs' : DeepBy R.Coded (.TupleV vs) := deepBy_of_has hTyC.kinds (fun g' w' hw' => by
        rcases hw'.2.1.1 with h | ⟨_, _, _, -, -, h⟩
        · rw [hfv] at h; cases h
        · exact h) hvs (by simpa only [clsLK] using hks.1)
      have hTw : TCV O R.program (.FunctionType (clsTys (L.fnTys R) (L.clsTyD R) ks)
          (clsTy (L.fnTys R) (L.clsTyD R) k)) w :=
        hks.2 ▸ (codeTy_val hj.1.1).1
      have hTa := tcvs_cls (O := O) (Ps := R.program) (τc := L.fnTys R) (T := (L.sig R).kinds)
        (Cd := quotVals (cmpSorts R.program) O R L es (R.Answers O)) hTyC
        (fun g v hv => (codeTy_val hv.1).1) hks.1 hvs
      simp only [hfv, Bool.false_or, Bool.and_eq_true] at hgate
      have : EvalLams (.lamsBy R.Coded O R.program) R.program := evalLams_lamsBy (lamsClosedL_coded hgate.1)
      have : EvalInterps (.lamsBy R.Coded O R.program) O R.program :=
        evalInterps_lamsBy_noClo hO.toSoundRest hO.toSoundRest (callMono_withAnswers hO O.answer) (hIDecl hgate.2)
      have hdw : DeepBy R.Coded w := by
        rcases hj.1.2.1.1 with h | ⟨_, _, _, -, -, h⟩
        · rw [hfv] at h; cases h
        · exact h
      have hd := deepBy_apply hO hTw hdw hTa (fun x hx => hvs'.part (.tuple hx (.refl _)))
        (Inox.Truth.fapply_sound_guarded hO hTW hr)
      have hpart : ∀ {y}, ValPart r y → HeldIn r y := fun {y} hy => by
        induction hy with
        | refl => exact .refl _
        | comp _ hy ih => exact ih.trans (.tuple hy (.refl _))
        | field _ hy ih => exact ih.trans (.adt hy (.refl _))
      have hx' := hd.part (hpart hx)
      exact .inr ⟨ps, b, e, rfl, hx' ps b e (.refl _), hx'⟩
    have hcd : CodeTy O R L g' (.ClosureV ps b e) := ⟨T, hT, ⟨harr, hdT ▸ htx⟩, fun hcl E => by
        rcases htp with hty | htp
        · -- the function value is the result of a typed one
          simp only [hcl, Bool.not_true, Bool.or_false, fnResTyped, Bool.and_eq_true] at hty
          obtain ⟨⟨hk, hclg⟩, hksT⟩ := hty
          split at hk
          swap
          · cases hk
          next g1 =>
          obtain rfl : g' = g1 := by simpa [Link.resCodes, Link.mixRes, codesIn, clsLK] using hg'
          simp only [quotLinkCheck, dispatchOk, Bool.and_eq_true, List.all_eq_true] at hq
          have h := hq.2.1.1 _ (Link.apps_disp hFO hg)
          simp only [hg, dispAt, hcg, ite_true, Bool.and_eq_true] at h
          have hTg := clsTyB_spec h.2.1.1.2
          obtain ⟨Tg, hTg', -, hwt, -⟩ := hj.1.1
          have hwt := hwt hclg []
          rw [show erase Tg = erase (L.dTy R g) by simp only [Link.dTy, hTg', Option.getD_some], hTg] at hwt
          obtain ⟨hl, hat⟩ := typedArgs_typed
            (Cd := quotVals (cmpSorts R.program) O R L es (R.Answers O)) hO hTW (fun g v hv => hv.1) hksT hvs
          have hrt := app_typed hO hTW hTW hwt hl hat hr
          have hrT : O.has_type R.program (.Env [] []) r (erase (L.dTy R g')) = true := hrt
          obtain rfl : Value.ClosureV ps b e = r := by
            rw [he'] at hrT
            exact valPart_fn hO hTW hrT hx
          rw [← hdT]
          exact (Inox.Encoded.has_type_vars hO hTW.toAnswered (erase_erase _) _ E [] _).trans hrT
        rw [← hdT]
        exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hPt]) htp
          (erase_erase _) E htx,
      fun on => absurd on off⟩
    have hdd : L.deadDisp R g' = false := by
      cases h : L.deadDisp R g' with
      | false => rfl
      | true => exact (deadDisp_spec hFc0 hFn0 h hcd hF).elim
    refine ⟨hcd, hF, fun ts u he => ?_⟩
    rw [he'] at he
    simp only [Ty.FunctionType.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hcx _ _ he', fnT g' ts' u' (Link.apps_disp hFO hap') he' hdd hlc' _ (he' ▸ htx)⟩
  · intro c s θ ks h hs hb
    have h6 := t6 _ (hTab _ _ _ _ h)
    simp only [hs, Bool.not_true, Bool.false_or] at h6
    split at h6
    · next s0 h0 =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h6
      refine ⟨s0, h0, h6.1, h6.2.1, ?_⟩
      rcases hb with hb | ⟨f, hf⟩
      · exact ctorSimple_builds hQL hb
      · exact h6.2.2.resolve_left (by rw [hf]; simp)
    · cases h6
  · intro x T g v hx hf hg hv hfp ht hlo hcd
    have hnv : R.takesFns = true := by
      simp only [InputRead.takesFns, Bool.or_eq_true]
      exact .inl (List.any_eq_true.mpr ⟨_, Inox.Lowered.mem_of_lookup hx, by simp [hf]⟩)
    have hn : R.hasFns = true := by simp [InputRead.hasFns, hnv]
    obtain ⟨bs, hbs, -⟩ := hSol.2
    obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
    have hm : Value.ClosureV ps b e ∈ vs := lookup_mem_vals hbs (bindsOf_eq hbs ▸ hv)
    have hc := hI _ hm _ (.fn ps b e) hn
    have h8 := t8 _ (Link.mem_disps (List.mem_append_left _ (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hg))))
    have key : ∀ ts u, erase (L.dTy R g) = .FunctionType ts u →
        CongruentT O R.program (LinkRep (cmpSorts R.program) O R.program) ts u (.ClosureV ps b e) ∧
        FnTyped O R.program ts u (.ClosureV ps b e) := by
      intro ts u he
      have hdd : L.deadDisp R g = false := deadDisp_false (O := O) (.inl ⟨x, hg⟩)
      simp only [he, hdd, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h8
      -- the closure is of the erased type of the dispatcher, whether or not it needn't have results outside the
      -- refinements of its parameters
      have htcv : TCV O R.program (.FunctionType ts u) (.ClosureV ps b e) := he ▸ hfp.2
      have c2 : CongruentT O R.program (LinkRep (cmpSorts R.program) O R.program) ts u (.ClosureV ps b e) :=
        (hc.1 _ _ _ he (admitted_of_tcv hTF.noOpaque he htcv)).2.2
      have hd := Link.mem_disps (List.mem_append_left _ (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hg)))
      cases hlcT : L.lcTyped R g with
      | true => exact ⟨c2, fnT g ts u hd he hdd hlcT _ (he ▸ (codeTy_val hcd).1)⟩
      | false =>
      have hdat : ∀ t ∈ ts, Inox.Quotient.fnFreeT t = true → Inox.Quotient.adtsCmpT R.program t = true →
          ∀ v, ArgTyped O R.program t v → O.has_type R.program (.Env [] []) v t = true :=
        fun t hm hd hac v hv => by
          have h := h8.1 t hm
          simp only [hd, hac, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.and_eq_true,
            and_true] at h
          exact argTyped_det hO hTW hD hDi h.1 hac hv
      cases hl : R.loose T with
      | true =>
        -- a function value that needn't have results outside the refinements of its parameters: its closure is
        -- type-checked, and has results of the erased type of the result on all values of the erased types of the
        -- parameters
        have hlt := hlo hl
        simp only [resFnTy, he, Bool.and_eq_true, Bool.or_eq_true (_ && _), Bool.or_eq_true (typedTy _ _ _), Bool.not_eq_true',
          List.all_eq_true] at hlt
        obtain ⟨hu, hts⟩ := hlt
        have hE1 : erase_all ts = ts ∧ erase u = u := by
          have h := congrArg erase he
          rw [erase_erase, he] at h
          simp only [erase, Ty.FunctionType.injEq] at h
          exact ⟨h.1.symm, h.2.symm⟩
        refine ⟨c2, fnTyped_of_tcv hO hTF hdat (fun t ht => ?_) hE1.1
          (resTy_of hu) hE1.2 htcv⟩
        have h := hts t ht
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        exact h.imp id fun h => ⟨hasTyFieldsB_ok h.1, h.2.1, eqCovB_ok h.2.2⟩
      | false =>
      have ht := ht hl []
      rw [he] at ht
      have hE1 : erase_all ts = ts := by
        have h := congrArg erase he
        rw [erase_erase, he] at h
        simp only [erase, Ty.FunctionType.injEq] at h
        exact h.1.symm
      have hsu : Inox.Quotient.simpleT u = true := by
        have h := h8.2
        cases hcg : L.clsDisp R g
        · simp only [hcg, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
          exact h.1
        · simp [hcg, lcOnly_false hlcT] at h
      refine ⟨c2, fnTyped_of_type hO hTW hTW (fun t hm v hv => ?_) hsu ht⟩
      have h := h8.1 t hm
      cases hd : Inox.Quotient.fnFreeT t with
      | true =>
        simp only [lcOnly_false hlcT, hd, Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_eq_true] at h
        exact hdat t hm hd h.1.2 v hv
      | false =>
        simp only [lcOnly_false hlcT, hd, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_and,
          Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases h with h | ⟨hP, h⟩
        · exact argTyped_det hO hTW hD hDi h.1.1 h.1.2 hv
        · exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hP]) h
            (mem_erase_fixed hE1 hm) [] (hv.2 (.inl hd))
    obtain ⟨ts, u, he⟩ : ∃ ts u, erase (L.dTy R g) = .FunctionType ts u := by
      split at h8
      · next h => exact ⟨_, _, h⟩
      · cases h8
    exact ⟨hcd, ⟨.inl hnv, hHQ, ⟨_, _, _, rfl⟩, _, .refl _, .inr ⟨ts, u, (key ts u he).1⟩⟩, key⟩
  · -- the function values that the values of other variables hold
    intro v hv g w hq hnv hdisp hlc hcd
    have hn : R.hasFns = true := by simp [InputRead.hasFns, hnv]
    obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
    have hc := hI _ hv _ hq hn
    have h8 := t8 _ hdisp
    obtain ⟨ts, u, he⟩ : ∃ ts u, erase (L.dTy R g) = .FunctionType ts u := by
      split at h8
      · next h => exact ⟨_, _, h⟩
      · cases h8
    have hdd : L.deadDisp R g = false := by
      have h : L.ψ.isEmpty = false := by simpa [hnv] using t9
      simp only [Link.deadDisp, h, Bool.false_and]
    have htcv : TCV O R.program (.FunctionType ts u) (.ClosureV ps b e) := he ▸ (codeTy_val hcd).1
    have c2 : CongruentT O R.program (LinkRep (cmpSorts R.program) O R.program) ts u (.ClosureV ps b e) :=
      (hc.1 _ _ _ he (admitted_of_tcv hTF.noOpaque he htcv)).2.2
    refine ⟨hcd, ⟨.inl hnv, hHQ, ⟨_, _, _, rfl⟩, _, .refl _, .inr ⟨ts, u, c2⟩⟩, fun ts' u' he' => ?_⟩
    rw [he] at he'
    cases he'
    exact ⟨c2, fnT g ts u hdisp he hdd hlc _ htcv⟩
  · -- the interpretations of the uninterpreted functions
    intro p hp
    have h := tU p hp
    simp only [Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨h.1.2, h.2⟩
  · intro f c g i hm hg hi w hw hdT ht hcd
    have h := tU _ hm
    obtain ⟨⟨ts, u⟩, hs⟩ := Option.isSome_iff_exists.mp h.1.1
    obtain ⟨hnv, -, -, -, hE, c1, c3⟩ := InputRead.uintSig_spec hs
    have he : erase (L.dTy R g) = .FunctionType ts u := hdT ▸ hE
    have hcf := hUn _ _ _ _ _ hs hi
    have c0 := (Inox.Quotient.cmpArgs_of_cmpA c1).2
    have hcT : ∀ w', (∀ n vs, fapply noGraph O R.program n (interpClo i) vs = fapply noGraph O R.program n w' vs) →
        CongruentT O R.program (LinkRep (cmpSorts R.program) O R.program) ts u w' := fun w' hw' =>
      (Inox.Quotient.congruentT_iff (fun t ht => ⟨(c0 t ht).1, Inox.Quotient.adtCmp_of_cmpT (c0 t ht).2⟩)
        (Inox.Quotient.fnFree_of_cmpT c3) (Inox.Quotient.adtCmp_of_cmpT c3)).2 fun vs vs' h1 h2 h3 n v hv => by
          simp only [← hw'] at hv ⊢
          exact hcf vs vs' h1 h2 h3 n v hv
    have hx := Link.mem_disps (List.mem_append_left _ (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hg)))
    have h8 := t8 _ hx
    have hdd : L.deadDisp R g = false := deadDisp_false (O := O) (.inl ⟨f, hg⟩)
    simp only [he, hdd, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h8
    have hft : FnTyped O R.program ts u w := by
      cases hcg : L.clsDisp R g
      case true =>
        have h := h8.2
        simp only [hcg, ite_true, Bool.and_eq_true] at h
        exact fnT g ts u hx he hdd (lcOnly_typed h.1) _ (he ▸ (codeTy_val hcd).1)
      have hsu : Inox.Quotient.simpleT u = true := by
        have h := h8.2
        simp only [hcg, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
        exact h.1
      refine fnTyped_of_type hO hTW hTW (fun t hm v hv => ?_) hsu (he ▸ ht [])
      have h := h8.1 t hm
      have hac := Inox.Quotient.adtCmp_of_cmpT (c0 t hm).2
      simp only [(c0 t hm).1, show Inox.Quotient.adtsCmpT R.program t = true from hac, Bool.not_true, Bool.false_and,
        Bool.and_false, Bool.or_false, Bool.and_eq_true] at h
      exact argTyped_det hO hTW hD hDi h.1.1 hac hv
    have hAns : ∀ w', (∃ ps b e, w' = .ClosureV ps b e) → (∀ n vs, fapply noGraph O R.program n (interpClo i) vs =
        fapply noGraph O R.program n w' vs) → R.Answers O w' := fun w' hc hw' =>
      ⟨.inl hnv, hHQ, hc, _, .refl _, .inr ⟨ts, u, hcT w' hw'⟩⟩
    refine ⟨⟨hcd, hAns w (codeTy_clo hcd) hw, fun ts' u' he' => ?_⟩, hAns w (codeTy_clo hcd) hw,
      hAns _ (by obtain ⟨_, _, _, _, _, _⟩ := i; exact ⟨_, _, _, rfl⟩) fun _ _ => rfl⟩
    rw [he] at he'
    simp only [Ty.FunctionType.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨hcT w hw, hft⟩
  · -- the refinements of the results of the uninterpreted functions
    intro m xs y pred hm n c g ts u hυ hg hfm hθ hdT hF he hcg hdd us hus hl hz k v hv
    have hdTE := hdT
    refine uref_holds hO hRsp hTW InterpsOk.typed hheld hHG hRR tR hm hfm hθ (fun {ps U} hT => ?_) hF hv
    rw [interpTy_at hT, he, erase] at hdT
    simp only [Ty.FunctionType.injEq, erase_params_eq_all] at hdT
    obtain ⟨rfl, -⟩ := hdT
    refine ⟨argOfs_of_tcvl hus, fun hpar => ?_⟩
    have hpe : erase_all (param_types ps) = param_types ps := erase_all_of_each fun T hT => (hpar T hT).1
    rw [hpe] at hl hz he
    refine forall₂_of_zip hl fun p hp => ?_
    have h8 := t8 _ (Link.mem_disps (List.mem_append_left _ (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hg))))
    simp only [he, hdd, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h8
    have hp2 := (List.of_mem_zip (a := p.1) hp).2
    have h := h8.1 _ hp2
    obtain ⟨hfr, hac⟩ : Inox.Quotient.fnFreeT p.2 = true ∧ Inox.Quotient.adtsCmpT R.program p.2 = true := by
      obtain ⟨⟨ts', u'⟩, hs⟩ := Option.isSome_iff_exists.mp (tU _ hυ).1.1
      obtain ⟨-, -, -, -, hE, c1, -⟩ := InputRead.uintSig_spec hs
      rw [hdTE, he] at hE
      cases hE
      have h := (Inox.Quotient.cmpArgs_of_cmpA c1).2 _ hp2
      exact ⟨h.1, Inox.Quotient.adtCmp_of_cmpT h.2⟩
    simp only [hfr, hac, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.and_eq_true] at h
    exact argTyped_det hO hTW hD hDi h.1.1 hac (hz p hp)
  · -- the closures of the lambdas that the link names by codes, whose captured values are primitive
    -- or function values of the input
    intro c ps0 b0 g hl ps b hcodes tys ⟨ps1, b1, hn, hi⟩ vs hprim hcd
    obtain ⟨-, -, -, -, -, -, hdisp⟩ := lamsClosed_lam hlc hl
    have h8 := t8 _ (Link.mem_disps hdisp)
    obtain ⟨ts, u, he⟩ : ∃ ts u, erase (L.dTy R g) = .FunctionType ts u := by
      split at h8
      · next h => exact ⟨_, _, h⟩
      · cases h8
    have adm := adm c ps0 b0 g hl ps b hcodes tys vs hcd ts u he
    have key : ∀ ts u, erase (L.dTy R g) = .FunctionType ts u →
        CongruentT O R.program (LinkRep (cmpSorts R.program) O R.program) ts u (lamClo ps b tys vs) ∧
        FnTyped O R.program ts u (lamClo ps b tys vs) := by
      intro ts' u' he'
      rw [he] at he'
      simp only [Ty.FunctionType.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      obtain ⟨T', h1, h2, hft⟩ := adm
      exact ⟨hLams _ _ _ _ _ _ _ _ hcodes hi (hC c ps0 b0 g hl ps1 b1 hn _ _ he) vs (envOk hprim) _ h1 h2, hft⟩
    have hA : R.takesFns = true ∨ ∃ ps' b' e, lamClo ps b tys vs = .ClosureV ps' b' e ∧
        R.codes (.Lambda ps' b') = true ∧ DeepBy R.Coded (lamClo ps b tys vs) := by
      cases hfv : R.takesFns with
      | true => exact .inl rfl
      | false =>
      refine .inr ⟨ps, b, _, rfl, hcodes, deepBy_clo hcodes fun y x hy hx => ?_⟩
      rw [Inox.Canon.lookup_sort_trim hy] at hx
      rcases hprim y x hy hx with ⟨-, h⟩ | ⟨_, -, ⟨-, -, h⟩ | ⟨_, _, _, -, -, h⟩⟩
      · exact deepBy_foV (.prim h)
      · exact deepBy_foV h
      · rcases h.2.1.1 with h | ⟨_, _, _, -, -, h⟩
        · rw [hfv] at h; cases h
        · exact h
    exact ⟨hcd, ⟨hA, hHQ, ⟨_, _, _, rfl⟩, _, .refl _, .inr ⟨ts, u, (key ts u he).1⟩⟩, key⟩
  · -- the bodies of these lambdas read the chosen members
    intro c ps b g hl vs hcap ts u he hfn us hus hgd n v hv
    obtain ⟨-, -, -, -, hcodes, -⟩ := lamsClosed_lam hlc hl
    obtain ⟨T, h1, h2, -⟩ := adm c ps b g hl ps b hcodes [] _ hfn.1 ts u he
    exact hReads _ ps b ts u hcodes (hC c ps b g hl ps b (.inl rfl) _ _ he) vs (envOk hcap) T h1 _
      rfl h2 us hus hgd n v hv
  · -- the closures that capture the chosen members stand for those that capture the values
    intro c ps b g hl vs hcap ts u he hfn us us' hus n v hv
    obtain ⟨-, -, -, -, hcodes, -⟩ := lamsClosed_lam hlc hl
    obtain ⟨T, h1, h2, -⟩ := adm c ps b g hl ps b hcodes [] _ hfn.1 ts u he
    exact hCaps _ ps b ts u hcodes (hC c ps b g hl ps b (.inl rfl) _ _ he) vs (envOk hcap) T h1 _
      rfl h2 us us' hus n v hv

end

end Inox.Joined
