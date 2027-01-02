/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Preds
public import Inox.TypedTerms.PredData
public import Inox.Joined.FnTyErase
public import Inox.Joined.Link
public import Inox.Joined.Names
public import Inox.Joined.Read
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
# The predicates of an input that is linked to its query

`linkPred` is what `predTr` reads of a query that a link gives the input: the lowering of the link,
with its lambdas, and the kinds of its datatypes and of its function values:

- the values of a datatype, at the type arguments of the instance of its sort, are of the kind of
  the instance where their fields are of the kinds of the fields (`dataH`), and those of the instances of
  `linkSorts` are lowered at it as at the kind of any value;
- a function value of the type, up to its refinements, of those that a dispatcher applies is of
  the kind of the dispatcher.

`linkPred_ok` is `predTr_eval` for it.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- The values of the type of the function values of a dispatcher are of its kind, and so are those of the
types of function values that are this type up to the refinements in them, where the type parameters are
the types of `tenv`: a field `(-> Int T)` of a record at a refined type argument holds function values of refined
results. -/
def linkFnH (R : InputRead) (L : Link) (tenv : List TypeBinding) (T : Ty) (k : LK) : Bool :=
  match k with
  | .code g | .fn g _ => match L.appTy R g with
    | some (.FunctionType Ts U) => sameClosed tenv T (erase (.FunctionType Ts U)) ||
        let T' := Intended.resolveT tenv T
        (tenv.isEmpty && Inox.Lowered.tyEq 100 T' T || sameClosed tenv T T') && isFnTy T' && R.fnOk T' &&
          Inox.Lowered.tyEq 100 (erase T') (erase (.FunctionType Ts U))
    | _ => false
  | _ => false

/-- The values of a datatype type are of the kind of its instance by the link, and
those of the type of the function values of a dispatcher are of its kind. -/
def linkAtomH (R : InputRead) (L : Link) : List TypeBinding → Ty → LK → Bool :=
  dataH R.ctors R.sorts (L.sig R).kinds L.nm (linkFnH R L) 32

/-- The instances, of the sorts that have one, whose values are lowered at the kind of any value as at
their kinds. -/
def linkSorts (R : InputRead) (L : Link) : List Id :=
  relSorts R.ctors (L.sig R).kinds (L.instTargs R) (L.instIds R).length
    ((L.instIds R).filter fun i => L.oneInst (L.srt i))

/-- The lowerings of values of the kind at the kind of any value are those at it. -/
def linkAtomR (R : InputRead) (L : Link) : LK → Bool
  | .data s => (linkSorts R L).contains s
  | _ => false

/-- What `predTr` reads of a query that the link `L` gives the input `R`. -/
def linkPred (R : InputRead) (r : TermSteps) (L : Link) : PredSig where
  data := dataOf r
  sigs := sigsR r
  low := L.sig R
  lams := L.lamCode
  atomH := linkAtomH R L
  atomR := linkAtomR R L
  atomC tenv T := match Intended.resolveT tenv T with
    | .ADTType s Us => [.data (instOfTy L.nm (s, Us))]
    | _ => []
  plain := (L.refinements R).isEmpty
  plainNs := plainNames (L.refinements R) (dataOf r)
  alts e := [Inox.Joined.retypeE (Inox.Joined.lowTy L.τs L.μ) 1000 e]

/-- The program of the query, whose constructors have the refinements of the fields of the input,
has the datatypes that the quantifiers of `linkPred` range over without refinements. -/
theorem linkPred_plain {R : InputRead} {r : TermSteps} {L : Link} {eqs : List Equation}
    {extra : List FunDef} {fe : FunctionEquality} {P : Program}
    (hP : P = programWithR (dataOf r) (L.refinements R) eqs extra fe) :
    ((linkPred R r L).plain = true → ProgPlain (dataOf r) P) ∧
      PlainOn (linkPred R r L).plainNs (dataOf r) P := by
  exact ⟨fun h => progPlain_programWithR_nil hP (List.isEmpty_iff.mp h), hP ▸ plainOn_programWithR⟩

/-- The constructors that have kinds are those of the input, at the type arguments of the
instance. -/
theorem link_kinds_mem {R : InputRead} {L : Link} {c i : Id} {θ : List Ty} {ks : List LK}
    (h : (L.sig R).kinds c θ = some (i, ks)) :
    θ = L.instTargs R i ∧ ∃ s fs, Constructor.Constructor c s fs ∈ R.ctors := by
  simp only [Link.sig, Link.ctorKinds] at h
  split at h
  · next hc =>
    split at h
    · next hi =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [Bool.and_eq_true] at hi
      obtain ⟨rfl, hm⟩ := Inox.TypedTerms.lookup_ctor_mem hc
      exact ⟨(tysEqB_eq hi.2).symm, _, _, hm⟩
    · cases h
  · cases h

/-- The constructors of the instances of `linkSorts` are lowered to one constructor each. -/
theorem link_oneCtor {R : InputRead} {L : Link} : OneCtor (L.sig R).cmap (linkSorts R L) := by
  intro i hi c tps ks hk tps0
  have hone := (List.mem_filter.mp (relSorts_sub _ _ _ _ _ i hi)).2
  change (L.sig R).kinds c tps = _ at hk
  simp only [Link.sig, Link.ctorKinds] at hk
  split at hk
  · next c0 s fs hc =>
    split at hk
    · next h =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨hi', rfl⟩ := hk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [hi'] at h
      rw [h.1.2] at hone
      have hn := nm_oneInst hone
      have hs : s = i := by rw [← hi', hn]
      refine ⟨fun c' h' => ?_, fun r h' => ?_⟩
      · change L.ctorAt R c tps0 = _ at h'
        change L.ctorAt R c tps = _
        rw [ctorAt_eq hc, hn] at h' ⊢
        exact h'
      · change (L.sig R).kinds c tps0 = _ at h'
        simp only [Link.sig, Link.ctorKinds, hc, hn] at h'
        split at h'
        · cases h'; subst hs; rw [hi']
        · cases h'
    · cases hk
  · cases hk

/-- What the kinds of `linkPred` say, where the function values of the type of a dispatcher are
those that it applies. -/
theorem atomsOk_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} {C : Codes} {Cd : Vals} {CT : DCodes} (hCd : Cd.Typed O R.program)
    (hcl : Cd.DistColl O R.program)
    (hrep : ∀ c θ i ks, (L.sig R).kinds c θ = some (i, ks) → i ∈ linkSorts R L →
      ∀ vs, C.rep c θ vs = vs)
    (hC : ∀ g T v, L.appTy R g = some T → FunPlain O R T v →
      (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true) → Cd g v) :
    AtomsOk O R.program (linkPred R r L).low.cmap C (linkPred R r L).low.kinds Cd CT
      (linkPred R r L).atomH (linkPred R r L).atomR where
  has tenv T k h bs v hv := by
    refine dataH_sound (Cd := Cd) hO hTW hCd hcl (fun tenv T k h bs v hv => ?_) h bs v hv
    have hfn : ∀ g Ts U, L.appTy R g = some (.FunctionType Ts U) →
        (sameClosed tenv T (erase (.FunctionType Ts U)) ||
          (tenv.isEmpty && Inox.Lowered.tyEq 100 (Intended.resolveT tenv T) T ||
            sameClosed tenv T (Intended.resolveT tenv T)) &&
          isFnTy (Intended.resolveT tenv T) && R.fnOk (Intended.resolveT tenv T) &&
          Inox.Lowered.tyEq 100 (erase (Intended.resolveT tenv T)) (erase (.FunctionType Ts U))) = true → Cd g v := by
      intro g Ts U hg hs
      rcases Bool.or_eq_true_iff.mp hs with hs | hs
      swap
      · simp only [Bool.and_eq_true] at hs
        obtain ⟨⟨⟨hsame, hT⟩, htot⟩, he⟩ := hs
        replace hv : O.has_type R.program (.Env [] bs) v (Intended.resolveT tenv T) = true := by
          rcases Bool.or_eq_true_iff.mp hsame with h | h
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
            obtain ⟨rfl, h⟩ := h
            rw [Inox.Lowered.tyEq_eq _ _ _ h]
            exact hv
          · exact (has_type_sameClosed hTW h bs bs v).symm.trans hv
        have he := (Inox.Lowered.tyEq_eq _ _ _ he).symm
        refine hC g _ v hg (funPlain_at hO hTW (isArrow_of (fnShape_baseTy hT))
          (has_type_base hO hTW _ hv) rfl (he.trans (erase_baseTy _))) fun hlo E => ?_
        rw [he]
        exact has_type_erase_isFn hO hTW hT (fnOk_spec htot ((loose_erase he).symm.trans hlo)) hv E
      have ht : ∀ E, O.has_type R.program (.Env [] E) v (erase (.FunctionType Ts U)) = true :=
        fun E => (has_type_sameClosed hTW hs bs E v).symm.trans hv
      exact hC g _ v hg (funPlain_at hO hTW (T := erase (.FunctionType Ts U)) (by simp [erase, isArrow]) (ht []) rfl (erase_erase _).symm) fun _ => ht
    unfold linkFnH at h
    split at h
    · split at h
      · next hg =>
        exact .code (hfn _ _ _ hg h)
      · cases h
    · split at h
      · next hg =>
        exact .fn (hfn _ _ _ hg h)
      · cases h
    · cases h
  rel k h v w hv hw := by
    change linkAtomR R L k = true at h
    cases k with
    | data s =>
      exact relAny_sound (S := linkSorts R L) (K := (L.sig R).cmap) (relSorts_ok _ _ _ _ _)
        link_oneCtor (fun _ _ _ _ => link_kinds_mem) hrep hv h hw
    | _ => cases h
  coll := hcl

/-- What `predTr` gives of a predicate of a linked input that holds (as the evaluator of the proofs has it) is true, in
the models where the calls of the query agree with their evaluation. -/
theorem linkPred_ok [FunTyping] [FunCodes] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hty : LogosTyping) {r : TermSteps} {L : Link}
    {P : Program} {C : Codes} {Cd : Vals} {CT : DCodes} {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel}
    (hS : SigOk (dataOf r) (sigsR r)) (hFo : FoData (dataOf r)) (hPD : ProgData (dataOf r) P)
    (hpl : (linkPred R r L).plain = true → ProgPlain (dataOf r) P)
    (hpn : PlainOn (linkPred R r L).plainNs (dataOf r) P) (hct : ∀ m, CallTy G O P (dataOf r) (sigsR r) m)
    (hCd : Cd.Typed O R.program) (hcl : Cd.DistColl O R.program)
    (hrep : ∀ c θ i ks, (L.sig R).kinds c θ = some (i, ks) → i ∈ linkSorts R L →
      ∀ vs, C.rep c θ vs = vs) (hL : LowerTruth noGraph G O R.program P C Cd (L.sig R) CT)
    (hC : ∀ g T v, L.appTy R g = some T → FunPlain O R T v →
      (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true) → Cd g v)
    (hw : model_wf M) (hM : Agrees G O P (dataOf r) (sigsR r) Γ env M) :
    PredEvalOk noGraph (dataOf r) O R.program (L.sig R).cmap C CT M (predTr (linkPred R r L)) :=
  predTr_eval (c := linkPred R r L) hO hTW hty hS hFo hPD hpl hpn hct hL (atomsOk_link hO hTW hCd hcl hrep hC)
    hw hM.1 hM.2.2

end Inox.TypedTerms
