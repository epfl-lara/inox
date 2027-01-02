/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CodedLamCheck
public import Inox.Certify.BagLink
public import Inox.Certify.EqvUnfold
public import Inox.Certify.BuiltCalls
public import Inox.Certify.CalledClasses
public import Inox.Certify.RepFns
public import Inox.Certify.BuiltNest
public import Inox.Certify.CallLink
public import Inox.Certify.InvClauses
public import Inox.Certify.NestLink
public import Inox.Certify.PartLink
public import Inox.Certify.ProgCalls
public import Inox.Certify.QuotientRules
public import Inox.Certify.QuotFails
public import Inox.Certify.QuotLams
public import Inox.Certify.QuotLamPairs
public import Inox.Certify.LamReadsLink
public import Inox.Certify.ReadForm
public import Inox.Certify.SetClauses
public import Inox.Certify.RefinedApps
public import Inox.Certify.QuotTypFns
public import Inox.Certify.VarClauses
public import Inox.Certify.AppParts
public import Inox.Certify.ElemParts
public import Inox.Certify.SymClauses
public import Inox.Joined.QuotClasses
public import Inox.Joined.QuotInvs
public import Inox.Joined.QuotChoose
public import Inox.Joined.PredTotal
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
# The check of a certificate of an input with quotients

`no_input_solution_quotients`: an input with quotients has no solution where the checks of its link
(`quotLinkCheck`, `firstOrderCheck`, `quotTypesCheck`) and of the rules of the steps of the
certificate (`queryRulesCheck`) hold, under what the solver assumes of the quotients
(`InputRead.QuotientsOk`). The clauses `X` that the steps use of the quotients are any that hold in
the intended models of a query whose quotients have `ClassOk`.
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Extend
open Inox.Quotient (cmpRound sortNames HasQuotients Decls allCtors ctorSort fieldTysB ctors sorts)

/-- The clauses of the constructions in the bodies of the lambdas of `quotLamReads`. -/
def lamReadsX (R : InputRead) (r : TermSteps) (L : Link) (Q : Inox.Lowered.Quots) (es : List Semantics.Id) :
    OfCalls SmtTerm :=
  let Bs := quotLamReads R r L Q es
  let ts := stepSubterms r
  fun J => if Bs.isEmpty then [] else lamReadsWith (dataOf r) (sigsR r) (queryVars r) ts Bs J

/-- The checks of the input `R` with the quotients `Q`, whose equality the link `L` keeps for the
instances `es`, and of the steps `r`, whose facts are ones of the clauses `X` or follow by rules. The input
may have variables of functions. The lambdas that the query names by codes are ones that `K` accepts. -/
def quotCheck [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (Q : Inox.Lowered.Quots)
    (es : List Semantics.Id) (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm)) (K : Option LamCheck) : Bool :=
  sourceCheck r && predsCheck (linkQuants R r L) r && quotLinkCheck R r L Q es &&
    firstOrderCheck R r L (fun k => quotXq R.program es.contains L.srt k || fnXq R L k) (quotPairs R r L es) &&
    invPartsCheck R r L Q es && R.funTysOk && quotTypesCheck R L es && typFnsQuotCheck R r L es &&
    codedLamsB K R L &&
    (let Y := lamReadsX R r L Q es
     let Z := appPartsX R r L Q es
     let W := elemPartsX R r L Q es
     let U := symX R r L Q es ++ symElemsX R r L Q es
     let N0 := calledX R r L Q es
     let N := fun J => N0 J ++ failX r L J
     let N0' := calledV R r L Q es
     let N1' := failV r L
     let N' := fun J => N0' J ++ N1' J
     let A := atomX R r L ++ quotLamEqX R r L es
     queryRulesCheck R r L
      (fun J => (X J ++ (varX R r L (fun k => quotXq R.program es.contains L.srt k || fnXq R L k) ++ A)) ++
        (Y J ++ (Z J ++ (W J ++ (U ++ N J))))) (fun J => V J ++ N' J)
      (quotLamTab R r L es) (predTot R r L Q.ans) (classFns r (quotClasses R r L Q es)))

theorem lamReadsX_holds [FunTyping] {G : Graph} [G.Reads] {O : Oracle} {P : Program} (hO : O.Sound) (hty : LogosTyping)
    {R : InputRead} {r : TermSteps} {L : Link} {Q : Inox.Lowered.Quots} {es : List Semantics.Id}
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {env : Env} {M : SmtModel}
    (hB : ∀ b ∈ quotLamReads R r L Q es, b.Runs G O P (dataOf r) (sigsR r) M)
    (hok : ∀ q ∈ quotClasses R r L Q es, ClassOk G O P (dataOf r) q ∧
      ∀ x, (queryVars r).lookup x = some (.ADTType q.d []) →
        ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧ ClassOf G O P (dataOf r) q v v)
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M) (hV : VarsOk (dataOf r) (queryVars r) env M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    ∀ c ∈ lamReadsX R r L Q es J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold lamReadsX at hc
  split at hc
  · cases hc
  exact lamReadsWith_hold hO hty hS hP hB (fun b hb q hq => hok q (quotLamReads_reads hb hq)) hw hC hV hJ c hc

/-- What the clauses `X` and the calls `V` of the quotients `qs` and of the functions `Bs` need of a
query: they hold, and have values, in the intended models of the steps `r`, given calls that have
values, where the quotients have `ClassOk`, and those of `ns` have `NestOk` and `PartsOwn`, the functions have `BuiltOk`, the values of the variables
of the datatypes of quotients, those inside of the values of the variables `ps`, and the elements of the
sets of these (`ownSetVars`) are their own classes, the graph answers own values where `ownAnswersB` holds, and
nothing answers the typing symbols, nor the functions of `noAnswerB`, it answers the functions of constant
maps with these where `constAnswersB` holds, the invariants of the parts of the variables (`Link.partInvs`) hold, the bags `xs` that agree at every own
element are equivalent (`ExtOk`), and the functions of `queryResp` have values at
all values of the same SMT values. -/
def ClausesHold (R : InputRead) (r : TermSteps) (L : Link) (qs ns : List ClassSig)
    (Bs : List BuiltSig) (Rs : List RepFn) (xs : List ExtSig) (ps : List Id) (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm)) : Prop :=
  ∀ [FunTyping] {O : Oracle} {G : Graph} [G.Reads] {vs' : List Value} {bs : List Binding},
    O.Sound → O.TypingWF (linkProgram R r L) → sourceCheck r = true →
    (∀ g ∈ typingSyms r L, G g = none) →
    FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r) →
    List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) →
    List.Forall₂ (HasV (dataOf r)) vs'
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) →
    (∀ q ∈ qs, ClassOk G O (linkProgram R r L) (dataOf r) q) →
    (∀ q ∈ ns, (q ∈ qs ∧ NestOk G O (linkProgram R r L) (dataOf r) qs q) ∧
      PartsOwn G O (linkProgram R r L) (dataOf r) qs q) →
    (SigOk (dataOf r) (sigsR r) → ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      ∀ b ∈ Bs, BuiltOk G O (linkProgram R r L) (dataOf r) (sigsR r) b) →
    (SigOk (dataOf r) (sigsR r) → ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      ∀ N, ownAnswersB R r L (qs.filter fun q => q.full || ns.contains q) N = true →
      GraphOwn G O (linkProgram R r L) (dataOf r) (sigsR r) (qs.filter fun q => q.full || ns.contains q) N) →
    (∀ g, noAnswerB R L g = true → G g = none) →
    (constAnswersB R L = true → ∀ g K V, L.mapConsts R g = some (K, V) →
      G g = some (Inox.Lowered.constG K V)) →
    bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
    (∀ q ∈ qs, ∀ y v, (y, Ty.ADTType q.d []) ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query →
      lookup_var bs y = .Ok v → HasV (dataOf r) v (.ADTType q.d []) →
        ClassOf G O (linkProgram R r L) (dataOf r) q v v) →
    (∀ q ∈ qs, ∀ y ∈ ps, ∀ T v w, lookup_var bs y = .Ok v → HasV (dataOf r) v T →
      InPart (dataOf r) v T w (.ADTType q.d []) → ClassOf G O (linkProgram R r L) (dataOf r) q w w) →
    (∀ q ∈ qs, q.full = true → ∀ y ∈ ownSetVars R r L, (y, Ty.SetType (.ADTType q.d [])) ∈ queryVars r → ∀ B xs,
      lookup_var bs y = .Ok (.SetV B xs) →
      HasV (dataOf r) (.SetV B xs) (.SetType (.ADTType q.d [])) →
        ∀ x ∈ xs, ClassOf G O (linkProgram R r L) (dataOf r) q x x) →
    AppsTyped R L O G bs → InvParts G O (linkProgram R r L) (dataOf r) (L.partInvs R) bs →
    (∀ e ∈ xs, ExtOk G O (linkProgram R r L) (dataOf r) qs e) →
    (SigOk (dataOf r) (sigsR r) → ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      ∀ e ∈ Rs, RepFnOk G O (linkProgram R r L) (dataOf r) (sigsR r) e) →
    SigOk (dataOf r) (sigsR r) → ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
    ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      Ctx G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (Inox.Rules.pathsI r) M →
      Inox.Rules.RespOk G O (linkProgram R r L) (dataOf r) (sigsR r) (queryResp R r L) →
      (∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e) →
      ∀ J, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
        (∀ c ∈ X J, __smtx_model_eval M c = SmtValue.Boolean true) ∧
          Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (V J)

/-- The clauses that the solver states of the classes of the terms of the steps `r` (`quotX`), of those
inside of the variables `ps` (`partX`), and of the calls of the functions `Bs` on them (`builtX`), given
the calls that have values. -/
def quotXs (r : TermSteps) (qs : List ClassSig) (Bs : List BuiltSig) (ps : List Id) : OfCalls SmtTerm :=
  let Q := quotX r qs ++ partX r ps qs
  fun J => Q ++ builtX r Bs (leastGuards J)

/-- The functions of the query that no equation defines and that the graph doesn't answer (`noAnswerB`). -/
def undefdFns (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  ((sigsR r).map (·.name)).filter fun g =>
    !(r.equations.any fun e => (sigOf e).name == g) && noAnswerB R L g

theorem undefdFns_noAnswer {R : InputRead} {r : TermSteps} {L : Link} {g : Id}
    (h : (undefdFns R r L).contains g = true) : noAnswerB R L g = true := by
  unfold undefdFns at h
  exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.contains_iff_mem.mp h)).2).2

/-- The calls of the functions `no` in the steps of `r`, and in the bodies of the functions that they call,
whose bodies are in `P`. -/
def undefdCalls (r : TermSteps) (D : List Data) (S : List Sig) (P : Program) (no : Id → Bool) : List SmtTerm :=
  let keep := fun c => (progDef D S P no c).isSome
  (progCands D S P no 2
    (bodyCands (srcCalls (funEqs r) D) keep 2 ((Inox.Rules.clauseCalls r keep).map Prod.snd).eraseDups)).filter keep

/-- `undefdCalls`, which reads the signatures of the equations once for all calls. -/
def undefdCallsOnce (r : TermSteps) (D : List Data) (S : List Sig) (P : Program) (no : Id → Bool) : List SmtTerm :=
  let keep := fun c => (progDef D S P no c).isSome
  (progCands D S P no 2
    (bodyCands (srcCallsT (srcTab (funEqs r) D)) keep 2
      ((Inox.Rules.clauseCalls r keep).map Prod.snd).eraseDups)).filter keep

@[csimp] theorem undefdCalls_eq_once : @undefdCalls = @undefdCallsOnce := by
  funext r D S P no
  simp only [undefdCalls, undefdCallsOnce, srcCallsT_eq]

/-- The calls of the class functions and of the equivalences of the quotients `qs` (`quotCalls`), those
in the bodies of the functions `Bs` (`builtVals`), and those of the functions that no equation of the query
defines and whose bodies the program of the link has (`progIter`), given the calls that have values. -/
def quotVs (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) (Bs : List BuiltSig) :
    OfCalls (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  let Q := quotCalls r qs
  let P := linkProgram R r L
  let ns := undefdFns R r L
  let C := undefdCalls r D S P ns.contains
  fun J =>
    let J1 := Q ++ builtVals r Bs J
    J1 ++ progIter D S P (queryResp R r L) ns.contains (quotCallsOf r qs) C 3 (J ++ J1)

theorem quotVs_eq (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) (Bs : List BuiltSig)
    (J : List (SmtTerm × SmtTerm)) :
    quotVs R r L qs Bs J = (quotCalls r qs ++ builtVals r Bs J) ++
      progIter (dataOf r) (sigsR r) (linkProgram R r L) (queryResp R r L) (undefdFns R r L).contains (quotCallsOf r qs)
        (undefdCalls r (dataOf r) (sigsR r) (linkProgram R r L) (undefdFns R r L).contains) 3
        (J ++ (quotCalls r qs ++ builtVals r Bs J)) := rfl

/-- The clauses `quotXs` hold, and the calls of `quotVs` have values, where the functions `Bs` read the quotients `qs`. -/
theorem quotX_clausesHold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    {qs ns : List ClassSig} {Bs : List BuiltSig} {Rs : List RepFn} {xs : List ExtSig} {ps : List Id} (hB : ∀ b ∈ Bs, ∀ rd ∈ b.reads, rd.2 ∈ qs) :
    ClausesHold R r L qs ns Bs Rs xs ps (quotXs r qs Bs ps) (quotVs R r L qs Bs) := by
  intro _ O G _ vs' bs hO _ _ _ _ _ hvs hok _ hBs _ hno _ hbs hvars hps _ _ _ _ _ hS hP M hM hsat hctx hR hEB J hJ
  have hvars' : ∀ q ∈ qs, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
        some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars (.Env [] bs)) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧
        ClassOf G O (linkProgram R r L) (dataOf r) q v v := fun q hq x hx => by
    obtain ⟨v, hv, hT⟩ := bind_lookup_typed _ vs' bs hbs hvs x _ hx
    exact ⟨v, hv, hT, hvars q hq x v (Inox.Lowered.mem_of_lookup hx) hv hT⟩
  have hXs := fun x T hx => bind_lookup_typed _ vs' bs hbs hvs x T hx
  have hbX : ∀ c ∈ builtX r Bs (leastGuards J), __smtx_model_eval M c = SmtValue.Boolean true := by
    intro c hc
    unfold builtX at hc
    split at hc
    · cases hc
    · have hf := fun ts => builtClausesWith_hold (ts := ts) hO hty hS hP (hBs hS hP)
        (fun b hb rd h => hok _ (hB b hb rd h)) (fun b hb rd h => hvars' _ (hB b hb rd h)) hsat.1 hM.1.1
        hM.1.2.1 (J := leastGuards J) (fun q hq => hJ q (List.mem_of_mem_filter hq))
      exact addClasses_true (fun _ => hf _) (fun _ hU => defUnits_true (eval_normSel hctx hty)
        (fun p hp => by obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp; rfl) hU) 4 (hf _) c hc
  have hV1 : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (quotCalls r qs ++ builtVals r Bs J) :=
    inv_append (inv_quotCalls hty hok hvars' hsat.1 hM.1.2.1) fun q hq h => inv_builtVals hO hty hS hP
      (hBs hS hP) (fun b hb rd h => hok _ (hB b hb rd h)) (fun b hb rd h => hvars' _ (hB b hb rd h)) hctx
      hM.1.1 hM.1.2.1 hbX hJ q hq h
  rw [quotVs_eq]
  refine ⟨fun c hc => ?_, inv_append hV1 (inv_progIter hO hty hS hP hsat.1 hM.1.1 hR
    (fun g h => hno g (undefdFns_noAnswer h))
    (fun C => inv_quotCallsOf hty hok hvars' hsat.1 hM.1.2.1 C) _ 3 (inv_append hJ hV1))⟩
  have hQ : ∀ c ∈ quotX r qs ++ partX r ps qs, __smtx_model_eval M c = SmtValue.Boolean true := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact quotX_holds hty hok hvars' M hM hsat c hc
    · refine partX_holds (env := .Env [] bs) hty hok hXs (fun q hq x hx v hv => ?_)
        (fun q hq y hy T v w hl hv hw => ?_) M hM hsat (eval_normSel hctx hty) c hc
      · obtain ⟨v', hv', -, h⟩ := hvars' q hq x hx
        cases hv.symm.trans hv'
        exact h
      · obtain ⟨v', hv', hT⟩ := hXs y T hl
        cases hv.symm.trans hv'
        exact hps q hq y hy T v w hv hT (.inl hw)
  rcases List.mem_append.mp hc with hc | hc
  · exact hQ c hc
  · exact hbX c hc

/-- The clauses of the typings of sets of quotients (`setX`) hold. -/
theorem setX_clausesHold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    {qs ns : List ClassSig} {Bs : List BuiltSig} {Rs : List RepFn} {xs : List ExtSig} {ps : List Id} :
    ClausesHold R r L qs ns Bs Rs xs ps (fun _ => setX r (typingSyms r L) (ownSetVars R r L) ps (qs.filter (·.full)))
      (fun _ => []) := by
  intro _ O G _ vs' bs _ _ hsrc hG _ _ hvs hok _ _ _ _ _ hbs hvars hps hsets _ _ _ _ _ _
  refine fun M hM hsat _ _ _ _ _ => ⟨setX_holds (env := .Env [] bs) hty
    (fun q hq => hok q (List.mem_of_mem_filter hq))
    (fun q hq x hx v hv => by
      obtain ⟨v', hv', hT⟩ := bind_lookup_typed _ vs' bs hbs hvs x _ hx
      cases hv.symm.trans hv'
      exact hvars q (List.mem_of_mem_filter hq) x v (Inox.Lowered.mem_of_lookup hx) hv hT)
    (fun g hg v => ⟨1, typingSyms_true hsrc hg (hG g hg) (le_refl _) v⟩)
    (fun x T hx => bind_lookup_typed _ vs' bs hbs hvs x T hx) (fun q hq y hy hT => ?_)
    (fun q hq y hy T v w hl hv hw => ?_) M hM hsat, fun _ h => by cases h⟩
  swap
  · obtain ⟨v', hv', hT⟩ := bind_lookup_typed _ vs' bs hbs hvs y T hl
    cases hv.symm.trans hv'
    exact hps q (List.mem_of_mem_filter hq) y hy T v w hv hT hw
  obtain ⟨hq, hfull⟩ := List.mem_filter.mp hq
  obtain ⟨v, hv, hT'⟩ := bind_lookup_typed _ vs' bs hbs hvs y _ hT
  obtain ⟨B, xs, rfl, -⟩ := hasV_set hT'
  exact ⟨B, xs, hv, hT', hsets q hq hfull y hy (Inox.Lowered.mem_of_lookup hT) B xs hv hT'⟩

/-- The clauses of the calls whose results are of quotients (`callX`) hold. -/
theorem callX_clausesHold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    {qs ns : List ClassSig} {Bs : List BuiltSig} {Rs : List RepFn} {xs : List ExtSig} {ps : List Id} :
    ClausesHold R r L qs ns Bs Rs xs ps (let own := ownClasses R r L (qs.filter fun q => q.full || ns.contains q)
      callX r own.1 own.2) (fun _ => []) := by
  intro _ O G _ vs' bs hO _ _ _ _ _ hvs hok _ _ hown _ _ hbs hvars _ _ _ _ _ _ hS hP M hM hsat _ _ _ J hJ
  refine ⟨fun c hc => ?_, fun _ h => by cases h⟩
  have hq : ∀ q ∈ qs.filter fun q => q.full || ns.contains q, q ∈ qs := fun q hq => List.mem_of_mem_filter hq
  dsimp only at hc
  unfold callX at hc
  split at hc
  · cases hc
  next hne =>
  obtain ⟨e, h1, h2⟩ := ownClasses_spec fun h => hne (by rw [h]; rfl)
  rw [e] at hc
  refine callClausesWith_hold (env := .Env [] bs) hO hty hS hP h2 (hown hS hP _ h1) (ownAnswersB_coh h1)
    (fun q h => hok q (hq q h)) hsat.1 hM.1.1 hM.1.2.2
    (fun q h x hx => ?_) hM.1.2.1 hJ c hc
  obtain ⟨v, hv, hT⟩ := bind_lookup_typed _ vs' bs hbs hvs x _ hx
  exact ⟨v, hv, hT, hvars q (hq q h) x v (Inox.Lowered.mem_of_lookup hx) hv hT⟩

/-- The clauses of the classes of own representations (`nestX`) hold, and the calls on these have values. -/
theorem nestX_clausesHold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    {qs ns : List ClassSig} {Bs : List BuiltSig} {Rs : List RepFn} {xs : List ExtSig} {ps : List Id} :
    ClausesHold R r L qs ns Bs Rs xs ps (nestX r ps qs ns) (fun _ => nestCalls r qs ns) := by
  intro _ O G _ vs' bs hO _ _ _ _ _ hvs hok hns _ _ _ _ hbs hvars hps _ _ _ _ _ hS hP M hM hsat hctx _ _ J hJ
  have hvars' : ∀ q ∈ qs, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
        some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars (.Env [] bs)) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧
        ClassOf G O (linkProgram R r L) (dataOf r) q v v := fun q hq x hx => by
    obtain ⟨v, hv, hT⟩ := bind_lookup_typed _ vs' bs hbs hvs x _ hx
    exact ⟨v, hv, hT, hvars q hq x v (Inox.Lowered.mem_of_lookup hx) hv hT⟩
  constructor
  · intro c hc
    unfold nestX at hc
    split at hc
    · cases hc
    · refine nestClausesWith_hold hty hok (fun q hq => (hns q hq).1) hvars' hsat.1 hM.1.1 hM.1.2.1
        hS (call_ty' hO hty hS hP) (fun _ => Inox.Rules.called_map (eval_normSel hctx hty))
        (fun q hq => hJ q (List.mem_of_mem_filter hq)) (fun q hq => (hns q hq).2) hM.1.2.2 (fun x T hx => bind_lookup_typed _ vs' bs hbs hvs x T hx)
        (fun q hq y hy T v w hl hv hw => ?_) (stepDefs_hold hsat) (defCases_ok hsat) c hc
      obtain ⟨v', hv', hT⟩ := bind_lookup_typed _ vs' bs hbs hvs y T hl
      cases hv.symm.trans hv'
      exact hps q hq y hy T v w hv hT (.inl hw)
  · unfold nestCalls
    split
    · intro _ h; cases h
    · exact inv_nestCallsWith hty hok (fun q hq => (hns q hq).1) hvars' hsat.1 hM.1.1 hM.1.2.1 (defCases_ok hsat) _

/-- The equations of the calls on constructions that have classes (`nestBuiltX`) hold, and the calls in the bodies
at these have values, where the functions `Bs` read the quotients `qs`. -/
theorem nestBuiltX_clausesHold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    {qs ns : List ClassSig} {Bs : List BuiltSig} {Rs : List RepFn} {xs : List ExtSig} {ps : List Id} (hB : ∀ b ∈ Bs, ∀ rd ∈ b.reads, rd.2 ∈ qs) :
    ClausesHold R r L qs ns Bs Rs xs ps (nestBuiltX r ns Bs) (nestVals r ns Bs) := by
  intro _ O G _ vs' bs hO a2 a3 a4 a5 a6 hvs hok hns hBs a10 a11 a12 hbs hvars a13 a14 hAT hIP hXE hRep hS hP M hM hsat hctx hR hEB J hJ
  have hn := eval_normSel hctx hty
  have hvars' : ∀ q ∈ qs, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
        some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars (.Env [] bs)) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧
        ClassOf G O (linkProgram R r L) (dataOf r) q v v := fun q hq x hx => by
    obtain ⟨v, hv, hT⟩ := bind_lookup_typed _ vs' bs hbs hvs x _ hx
    exact ⟨v, hv, hT, hvars q hq x v (Inox.Lowered.mem_of_lookup hx) hv hT⟩
  have hJ' : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (leastGuards J) :=
    fun q hq => hJ q (List.mem_of_mem_filter hq)
  have hX : ∀ c ∈ nestBuiltX r ns Bs J, __smtx_model_eval M c = .Boolean true := by
    intro c hc
    unfold nestBuiltX at hc
    split at hc
    · cases hc
    dsimp only at hc
    split at hc
    · cases hc
    have hX := nestBuiltWith_hold (env := .Env [] bs) (ts := stepSubterms r) hO hty hS hP (hBs hS hP) hB hok
      (fun q hq => (hns q hq).2) hvars' hsat.1 hM.1.1 hM.1.2.1 (norm := normCall (Inox.Rules.pathsI r))
      (fun _ => Inox.Rules.called_map hn) hJ'
    rcases List.mem_append.mp hc with hc | hc
    · exact hX c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      exact (eval_normConcl hn u).trans (hX u hu)
    · obtain ⟨p, hp, hc⟩ := List.mem_filterMap.mp hc
      dsimp only at hc
      split at hc <;> cases hc
      have := stepDefs_hold hsat p hp
      simp only [__smtx_model_eval, hn] at this ⊢
      exact this
  refine ⟨hX, ?_⟩
  unfold nestVals
  split
  · exact fun _ h => by cases h
  dsimp only
  split
  · exact fun _ h => by cases h
  refine inv_stepCallsLike hty hctx fun a ha => nestBodyCalls_called (env := .Env [] bs) hO hty hS hP
    (hBs hS hP) hB hok (fun q hq => (hns q hq).2) hvars' hsat.1 hM.1.1 hM.1.2.1
    (fun _ => Inox.Rules.called_map hn) hJ' (unitsOf_true (fun c hc => ?_) 4) a (List.mem_eraseDups.mp ha)
  rcases List.mem_append.mp hc with hc | hc
  · exact ((quotX_clausesHold (ns := ns) (ps := []) hty hB) hO a2 a3 a4 a5 a6 hvs hok hns hBs a10 a11 a12 hbs hvars (fun _ _ _ h => by cases h)
      a14 hAT hIP hXE hRep hS hP M hM hsat hctx hR hEB J hJ).1 c (List.mem_append_right _ hc)
  · exact hX c hc

/-- The values of the selections from the constant maps of the query (`constSelects`), given the calls
that have values, where the graph of the link answers their functions so (`constAnswersB`). -/
def constX (R : InputRead) (r : TermSteps) (L : Link) : OfCalls SmtTerm :=
  let b := !L.cs.isEmpty && constAnswersB R L
  let ts := if b then r.facts.map __eo_to_smt else []
  fun J => if b then constSelects R r L (Inox.TypedTerms.queryVals (dataOf r) (sigsR r) (L.mapConsts R)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) J) ts else []

/-- The clauses of the selections from constant maps (`constX`) hold. -/
theorem constX_clausesHold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    {qs ns : List ClassSig} {Bs : List BuiltSig} {Rs : List RepFn} {xs : List ExtSig} {ps : List Id} :
    ClausesHold R r L qs ns Bs Rs xs ps (constX R r L) (fun _ => []) := by
  intro _ O G _ vs' bs hO _ hsrc _ _ _ hvs _ _ _ _ _ hcst hbs _ _ _ _ _ _ _ hS hP M hM hsat _ _ _ J hJ
  refine ⟨fun c hc => ?_, fun _ h => by cases h⟩
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) := fun x T hx v hv => by
    obtain ⟨v', hv', hT⟩ := bind_lookup_typed _ vs' bs hbs hvs x T hx
    exact Result.Ok.inj (hv'.symm.trans hv) ▸ hT
  unfold constX at hc
  split at hc
  swap
  · cases hc
  next h =>
  have hcst := hcst (Bool.and_eq_true_iff.mp h).2
  exact constSelects_hold hty hsat.1 (hM.1.1 2) hcst
    (Inox.TypedTerms.queryVals_ok hO hty hS (foData_of_source hsrc) hP hsat.1 hM.1.1
      hEnv hM.1.2.1 (fun x T hx => (bind_lookup_typed _ vs' bs hbs hvs x T hx).imp fun _ h => h.1)
      hJ hcst) _ c hc

/-- The functions of the query that the graph of the link doesn't answer, whose results are of the datatypes of
the quotients `qs`. -/
def builderSigs (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) : List Sig :=
  (sigsR r).filter fun s => !s.app && !s.prop && qs.any (fun q => tyBeq s.ret (.ADTType q.d [])) && noAnswerB R L s.name

/-- The clauses that the steps of `r` may use of the quotients `qs`, of which `ns` may hold others, and of
the functions `Bs`: those of `quotXs`, those of the classes of own representations and of the calls on these, those of the typings of
sets of quotients, those of the calls whose results are of quotients, those of the selections from
constant maps, and those of the refined results of the applications of the function values of the input. -/
def linkX (R : InputRead) (r : TermSteps) (L : Link) (qs ns : List ClassSig) (Bs : List BuiltSig)
    (Rs : List RepFn) (xs : List ExtSig) (ps : List Id) : OfCalls SmtTerm :=
  let X := quotXs r qs Bs ps
  let N := nestX r ps qs ns
  let Y := setX r (typingSyms r L) (ownSetVars R r L) ps (qs.filter (·.full))
  let own := ownClasses R r L (qs.filter fun q => q.full || ns.contains q)
  let Z := callX r own.1 own.2
  let K := constX R r L
  let B := nestBuiltX r ns Bs
  let I := invX r (L.partInvs R)
  let Us := plainBuilts (linkProgram R r L) (builderSigs R r L qs)
  let E := fun J =>
    -- with the classes that the bodies of the functions compute, which the steps needn't have
    let J := J ++ builtClassCalls r qs Bs J
    let J := J ++ reachedClasses r qs Us J
    extX r ps qs ns own Us Rs xs J ++ repPairsX r ps qs ns own Us Rs J
  let U := unfoldX r ps qs ns xs (if xs.isEmpty then [] else queryStruct R r L [])
  fun J =>
    let X := X J
    let B := B J
    X ++ N J ++ Y ++ Z J ++ K J ++ refAppX R r L J ++ I ++ E J ++ U J ++
      (if B.isEmpty then [] else B ++ nestDefUnits r ns (X ++ B))

/-- The calls of the class functions, of the equivalences and of the functions `Bs` (`quotVs`), with those of
the classes of own representations, and those in the bodies of `Bs` at these (`nestVals`). -/
def linkVs (R : InputRead) (r : TermSteps) (L : Link) (qs ns : List ClassSig) (Bs : List BuiltSig) (Rs : List RepFn) :
    OfCalls (SmtTerm × SmtTerm) :=
  let V := quotVs R r L qs Bs
  let N := nestCalls r qs ns
  fun J =>
    let J1 := V J ++ N
    let J2 := J1 ++ nestVals r ns Bs (J ++ J1)
    J2 ++ repFnCalls (dataOf r) (sigsR r) (J ++ J2) Rs

/-- The clauses `linkX` hold, and the calls of the class functions and of the equivalences have values. -/
theorem linkX_clausesHold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    {qs ns : List ClassSig} {Bs : List BuiltSig} {Rs : List RepFn} {xs : List ExtSig} {ps : List Id} (hB : ∀ b ∈ Bs, ∀ rd ∈ b.reads, rd.2 ∈ qs) :
    ClausesHold R r L qs ns Bs Rs xs ps (linkX R r L qs ns Bs Rs xs ps) (linkVs R r L qs ns Bs Rs) := by
  intro _ O G _ vs' bs a1 a2 a3 a4 a5 a6 a7 a8 an a9 a10 k a11 a12 a13 a14 a15 hAT hIP hXE hRep a16 a17 M hM hsat hctx hR hEB J hJ
  obtain ⟨b1, b2⟩ := quotX_clausesHold hty hB a1 a2 a3 a4 a5 a6 a7 a8 an a9 a10 k a11 a12 a13 a14 a15 hAT hIP hXE hRep a16 a17 M hM hsat hctx hR hEB J hJ
  obtain ⟨n1, n2⟩ := nestX_clausesHold hty a1 a2 a3 a4 a5 a6 a7 a8 an a9 a10 k a11 a12 a13 a14 a15 hAT hIP hXE hRep a16 a17 M hM hsat hctx hR hEB J hJ
  have c1 := (setX_clausesHold hty a1 a2 a3 a4 a5 a6 a7 a8 an a9 a10 k a11 a12 a13 a14 a15 hAT hIP hXE hRep a16 a17 M hM hsat hctx hR hEB J hJ).1
  have d1 := (callX_clausesHold hty a1 a2 a3 a4 a5 a6 a7 a8 an a9 a10 k a11 a12 a13 a14 a15 hAT hIP hXE hRep a16 a17 M hM hsat hctx hR hEB J hJ).1
  have e1 := (constX_clausesHold hty a1 a2 a3 a4 a5 a6 a7 a8 an a9 a10 k a11 a12 a13 a14 a15 hAT hIP hXE hRep a16 a17 M hM hsat hctx hR hEB J hJ).1
  have f1 := (nestBuiltX_clausesHold hty hB a1 a2 a3 a4 a5 a6 a7 a8 an a9 a10 k a11 a12 a13 a14 a15 hAT hIP hXE hRep a16 a17 M hM hsat hctx hR hEB J hJ).1
  have g1 := (nestBuiltX_clausesHold hty hB a1 a2 a3 a4 a5 a6 a7 a8 an a9 a10 k a11 a12 a13 a14 a15 hAT hIP hXE hRep a16 a17 M hM hsat hctx hR hEB _
    (inv_append hJ (inv_append b2 n2))).2
  have g2 := inv_append (inv_append b2 n2) g1
  refine ⟨fun c hc => ?_, inv_append g2 (inv_repFnCalls a16 hM.1.1 (inv_append hJ g2) (hRep a16 a17))⟩
  simp only [linkX, List.mem_append] at hc
  rcases hc with ((((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · exact b1 c hc
  · exact n1 c hc
  · exact c1 c hc
  · exact d1 c hc
  · exact e1 c hc
  · obtain ⟨C, Cd, CT, E, hT⟩ := hAT.typed
    exact refAppX_hold a1 (a2.toAnswered) hty hsat.1 a16 hM.1.1 hM.1.2.1 a12 a7 hT hAT.answers hJ c hc
  · simp only [sourceCheck, Bool.and_eq_true] at a3
    exact invX_holds (env := .Env [] bs) hty (dataOk_of_check a3.1.1.1.1) hIP
      (fun x T hx => bind_lookup_typed _ vs' bs a12 a7 x T hx) M hM hsat c hc
  · have hlook := fun x T hx => bind_lookup_typed _ vs' bs a12 a7 x T hx
    have hvs : ∀ q ∈ qs, ∀ x,
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some (.ADTType q.d []) →
        ∃ v, lookup_var (env_vars (.Env [] bs)) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧
          ClassOf G O (linkProgram R r L) (dataOf r) q v v := fun q hq x hx =>
      (hlook x _ hx).imp fun v h => ⟨h.1, h.2, a13 q hq x v (Inox.Lowered.mem_of_lookup hx) h.1 h.2⟩
    have hJ := inv_append hJ (inv_builtClassCalls (env := .Env [] bs) (qs := qs) a1 hty a16 a17 (a9 a16 a17) (fun b hb rd h => a8 _ (hB b hb rd h))
      (fun b hb rd h => hvs _ (hB b hb rd h)) hsat.1 hM.1.1 hM.1.2.1
      (fun c hc => b1 c (List.mem_append_right _ hc)) hJ)
    have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs) := fun x T hx v hv => by
      obtain ⟨v', hv', hT⟩ := hlook x T hx
      exact Result.Ok.inj (hv'.symm.trans hv) ▸ hT
    have hJ := inv_append hJ (inv_reachedClasses (qs := qs)
      (Us := plainBuilts (linkProgram R r L) (builderSigs R r L qs)) a1 (a2.toAnswered) hty a16 a17 hEnv hctx hJ)
    rcases hc with hc | hc
    · refine extX_holds (env := .Env [] bs) (n0 := 10000) a1 hty hXE a8 (fun q hq => (an q hq).1) (fun q hq x hx => ?_) hsat.1 hM.1.1 hM.1.2.1
        a16 a17 (fun q hq => ?_) (fun hne => ?_)
        (plainBuilts_ok a17 a16 (fun s h => List.mem_of_mem_filter h) fun s h =>
          k s.name (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).2) (call_ty' a1 hty a16 a17) (hRep a16 a17) (fun _ => called_map_eval (eval_normSel hctx hty)) (fun _ => Inox.Rules.called_map (eval_normSel hctx hty))
        (fun q hq => hJ q (List.mem_of_mem_filter hq)) (fun q hq => (an q hq).2) hlook
        (fun q hq y hy T v w hl hv hw => ?_) hsat c hc
      swap
      · rw [(ownClasses_spec (List.ne_nil_of_mem hq)).1] at hq
        exact List.mem_of_mem_filter hq
      swap
      · obtain ⟨e, h1, h2⟩ := ownClasses_spec hne
        rw [e]
        exact ⟨h2, a10 a16 a17 _ h1, ownAnswersB_coh h1⟩
      · obtain ⟨v, hv, hT⟩ := hlook x _ hx
        exact ⟨v, hv, hT, a13 q hq x v (Inox.Lowered.mem_of_lookup hx) hv hT⟩
      · obtain ⟨v', hv', hT⟩ := hlook y T hl
        cases hv.symm.trans hv'
        exact a14 q hq y hy T v w hv hT (.inl hw)
    · refine repPairsX_holds (env := .Env [] bs) (n0 := 10000) a1 hty a8 (fun q hq => (an q hq).1) (fun q hq x hx => ?_) hsat.1 hM.1.1 hM.1.2.2 hM.1.2.1
        a16 a17 (fun q hq => ?_) (fun hne => ?_)
        (plainBuilts_ok a17 a16 (fun s h => List.mem_of_mem_filter h) fun s h =>
          k s.name (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).2) (call_ty' a1 hty a16 a17) (hRep a16 a17) (fun _ => called_map_eval (eval_normSel hctx hty)) (fun _ => Inox.Rules.called_map (eval_normSel hctx hty))
        (fun q hq => hJ q (List.mem_of_mem_filter hq)) (fun q hq => (an q hq).2) hlook
        (fun q hq y hy T v w hl hv hw => ?_) hsat c hc
      swap
      · rw [(ownClasses_spec (List.ne_nil_of_mem hq)).1] at hq
        exact List.mem_of_mem_filter hq
      swap
      · obtain ⟨e, h1, h2⟩ := ownClasses_spec hne
        rw [e]
        exact ⟨h2, a10 a16 a17 _ h1, ownAnswersB_coh h1⟩
      · obtain ⟨v, hv, hT⟩ := hlook x _ hx
        exact ⟨v, hv, hT, a13 q hq x v (Inox.Lowered.mem_of_lookup hx) hv hT⟩
      · obtain ⟨v', hv', hT⟩ := hlook y T hl
        cases hv.symm.trans hv'
        exact a14 q hq y hy T v w hv hT (.inl hw)
  · have hlook := fun x T hx => bind_lookup_typed _ vs' bs a12 a7 x T hx
    have hF := foData_of_source a3
    refine unfoldX_holds (env := .Env [] bs) a1 hty hXE a8 (fun q hq => (an q hq).1) (fun q hq x hx => ?_) hsat.1
      hM.1.1 hM.1.2.1 a16 (call_ty' a1 hty a16 a17) (fun _ => Inox.Rules.called_map (eval_normSel hctx hty))
      (fun q hq => hJ q (List.mem_of_mem_filter hq)) (fun q hq => (an q hq).2) hlook
      (fun q hq y hy T v w hl hv hw => ?_) hsat a17
      (fun e he => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact Inox.Rules.defOk_eqDef (hEB e' he'))
      (fun s hs hn => ?_) c hc
    · obtain ⟨v, hv, hT⟩ := hlook x _ hx
      exact ⟨v, hv, hT, a13 q hq x v (Inox.Lowered.mem_of_lookup hx) hv hT⟩
    · obtain ⟨v', hv', hT⟩ := hlook y T hl
      cases hv.symm.trans hv'
      exact a14 q hq y hy T v w hv hT (.inl hw)
    · split at hn
      · cases hn
      · exact queryStruct_ok a1 hty hF a16 a17 hEB hsat.1 hM.1.1 hR (fun _ _ h => by cases h) s hs hn
  split at hc
  · cases hc
  rcases List.mem_append.mp hc with hc | hc
  · exact f1 c hc
  · exact defUnits_true (eval_normSel hctx hty) (fun p hp => by obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp; rfl)
      (unitsOf_true (fun u hu => (List.mem_append.mp hu).elim (b1 u) (f1 u)) 4) c hc

/-- **The answers of the dispatchers at the codes of the variables of the input are typed** in the model of
the quotients, at any depth of applications, so the clauses of the refined results of the applications hold. -/
theorem appsTyped_of_ctx [ByResults] [FunTyping] {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {R : InputRead}
    {r : TermSteps} {L : Link} {Q : Inox.Lowered.Quots} {es : List Semantics.Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value}
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F Own vs') {bs : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs) :
    AppsTyped R L O (linkGraph (cmpSorts R.program) O R r L Q es F) bs where
  answers := H.answers
  typed := by
    obtain ⟨bi, bs1, e1, hE, -, -, hty⟩ := H.vars
    rw [hbs] at e1; cases e1
    refine ⟨linkCodes (cmpSorts R.program) O R.program (linkCd O R.program), quotVals (cmpSorts R.program) O R L es F,
      linkCT O (linkCd O R.program) R L, .Env [] bi, fun x y g T j hx hT hy => ?_⟩
    obtain ⟨v, hv, hc, v', hv', h0⟩ := hE x _ _ hx
    have h0 := h0 0 (Int.le_refl _)
    rw [fevalA] at h0
    cases hy.symm.trans h0
    cases hc with
    | code hc =>
    simp only [Inox.Lowered.VK] at hv'
    cases hv' with
    | mk hj hb =>
    exact typedAt_of hO hTW (fun g ks k hg hr j w hw gg hgg us' a ha => H.codeRuns g ks k hg hr j w hw gg hgg us' a ha)
      _ g _ _ ⟨hc, _, hj, hb⟩ (hty x T _ hT hv)

/-- **An input with quotients whose certificate the checks accept has no solution whose function values
are congruent**, under what the solver assumes of the quotients, where the interpretations of the
uninterpreted functions are of their types. The oracle has to respect the
equivalence of values where the input has variables of functions. -/
theorem no_input_solution_quotients [ByResults] (off : ¬ByResults.on) (hful : ByResults.fulls = []) {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hty : LogosTyping) (hTW : ∀ P, O.TypingFull P) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) {R : InputRead} {L : Link} {Q : Inox.Lowered.Quots}
    {es : List Semantics.Id} (hQ : L.quots = some Q) {X : OfCalls SmtTerm}
    {V : OfCalls (SmtTerm × SmtTerm)} {K : Option LamCheck}
    (hX : ClausesHold R r L (quotClasses R r L Q es) (nestClasses R r L Q es) (quotBuilts R r L Q es)
      (repFns R r L Q es K.isSome) (bagSigs R r L Q es) (partVars R L es) X V) (h : quotCheck R r L Q es X V K = true)
    (hA : HasQuotients R.program → R.QuotientsOk O (LamCheck.Holds K R) K.isSome) (hD : R.unintsFoB = true → R.InterpsNoClo) (hRsp : O.Respects)
    [KeepsAdmitted O R.program] [InterpsOk O R] :
    ∀ vs, (HasQuotients R.program → ∀ v ∈ vs, R.Congruent O v) → ¬ InputSolution O R vs := by
  intro vs hI hS
  let _ : FunTyping := mkTyping (linkHs R r L)
  simp only [quotCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsrc, hplain⟩, hq⟩, hfo⟩, hinv⟩, hft⟩, hqt⟩, htfq⟩, hlams⟩, hrules⟩ := h
  have hI := hI (hasQuotients_of_check hqt)
  have hh : heldOk R.funs R.ctors R.sorts = true ∧ readInvsOk R.funs R.ctors R.sorts = true := by
    simp only [firstOrderCheck, Bool.and_eq_true] at hfo
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfo
    unfold linkCheckOn at hl
    simp only [Bool.and_eq_true] at hl
    simpa [hQ] using hl.1.2.1
  have hh := hh.1
  have hTX : ∀ P, O.TypingWF P := fun P => (hTW P).toTypingWF
  obtain ⟨vs', H, h1, h2, h3, h4⟩ := quot_model_checked off hful hO hRsp hty (hTW _) (hTW _) hsrc hQ hq hfo hEC (fun _ h => (Bool.or_eq_true _ _).mp h) hft hqt
    rfl hA (codedLamsB_ok hlams) hD (fun _ => hRsp) hS hI ownClass_part
    (ownClass_some hO (hTX _) (hTW _) hqt hh)
    (invsHold_of_check hO (hTX _) hQ hqt hh hinv)
    (quotPairs_upT hO (hTX _) (hTX _) hsrc hqt (matchOk_of_firstOrder hfo) hQ htfq)
  exact no_solutionQ_rules sound hO hty hAccept hassums htrust hsrc L hplain hrules (hTX _)
    (H.toQuotBase.answerOk hO hty (hTX _) hsrc hq h2 h1) h2 h3
    (by
      intro bs hbs hS hP M hM hsat hctx hR hEB J hJ
      have hx := hX hO (hTX _) hsrc H.typing h2 h3 h4.1 (fun q hq => quotClasses_ok hO (hTX _) hqt H.toQuotBase hh hq)
          (fun q hq => ⟨⟨nestClasses_sub hq, nestClasses_ok hO (hTX _) hqt H.toQuotBase hq⟩, nestClasses_parts H.toQuotBase hq⟩)
          (quotBuilts_ok hO hty (hTX _) hqt (hA (hasQuotients_of_check hqt)) H.toQuotBase)
          (fun hS hP _ => graphOwn_link hO hty H.toQuotBase hQ hS hP (fun q hq => List.mem_of_mem_filter hq)
            (fun q hq => quotClasses_ok hO (hTX _) hqt H.toQuotBase hh (List.mem_of_mem_filter hq))
            fun q hq => ((Bool.or_eq_true _ _).mp (List.mem_filter.mp hq).2).imp_right fun h =>
              ⟨_, nestClasses_parts H.toQuotBase (List.contains_iff_mem.mp h)⟩)
          (fun _ h => linkGraph_none hQ h) (fun h _ _ _ hc => linkGraph_const hQ h hc) hbs
          (fun q hq _ _ hy hv hT => quotClasses_vars H hq hbs hy hv hT)
          (fun q hq _ hy _ _ _ hv hT hw => quotClasses_parts H hq hbs hy hv hT hw)
          (fun q hq hfull _ hy hyT _ _ hv hT => quotClasses_sets H hq hfull hbs hy hyT hv hT)
          (appsTyped_of_ctx hO (hTW R.program).toAnswered H hbs)
          (invParts_of_ctx (invsHold_of_check hO (hTX _) hQ hqt hh hinv H.toQuotBase) H hbs)
          (fun _ h => bagSigs_ok hO (hTX _) H.toQuotBase hh h)
          (repFns_ok hO hty (hTX _) hqt (hA (hasQuotients_of_check hqt)) hQ H.toQuotBase)
            hS hP M hM hsat hctx hR hEB J hJ
      have hEnvT : EnvTy (dataOf r) (queryVars r) (.Env [] bs) := fun x T hT v hv => by
        obtain ⟨v', h, hv'⟩ := bind_lookup_typed _ vs' bs hbs h4.1 x T hT
        cases hv.symm.trans h
        exact hv'
      refine ⟨fun c hc => (List.mem_append.mp hc).elim (fun hc => (List.mem_append.mp hc).elim (hx.1 c) fun hc =>
        (List.mem_append.mp hc).elim (varX_hold hty H hQ (invsHold_of_check hO (hTX _) hQ hqt hh hinv H.toQuotBase)
          (fun s h => (Bool.or_eq_true _ _).mp h |>.elim
            (fun h => by simp only [quotXq, Bool.and_eq_true] at h; exact h.1) fun h => by simp [fnXq] at h)
          h4.1 hbs hsat.1 hM.1.1 hM.1.2.1 c) fun hc =>
          (List.mem_append.mp hc).elim (atomX_hold hO hty H hsrc hS hP h4.1 hbs hsat.1 hM.1.1 hM.1.2.1 c)
            (quotLamEqX_hold H hO (hTX _) hqt hty hsrc hS hbs hEnvT hsat.1 hM.1.1 hM.1.2.1 c)) fun hc => ?_,
        fun q hq => (List.mem_append.mp hq).elim (hx.2 q) fun hq => (List.mem_append.mp hq).elim
          (calledV_ok hO (hTX _) hty hqt hh H.toQuotBase hS hP hsat.1 hctx hEB
          (fun x T hx => bind_lookup_typed _ vs' bs hbs h4.1 x T hx)
          (fun q hq x hx v hv => quotClasses_vars H hq hbs (Inox.Lowered.mem_of_lookup hx) hv
            (by obtain ⟨v', h, hT⟩ := bind_lookup_typed _ vs' bs hbs h4.1 x _ hx; cases hv.symm.trans h; exact hT))
          hM.1.1 hM.1.2.1 hJ q)
          (failV_ok hO hty hS hP hsrc h4.1 hbs hsat.1 hM.1.1 hM.1.2.1 H.fails hJ q)⟩
      have hlook := fun x T hx => bind_lookup_typed _ vs' bs hbs h4.1 x T hx
      have hty' : ∀ x T, (queryVars r).lookup x = some T → ∀ v, lookup_var bs x = .Ok v → HasV (dataOf r) v T :=
        fun x T hx v hv => by
          obtain ⟨v', h, hT⟩ := hlook x T hx
          cases hv.symm.trans h
          exact hT
      rcases List.mem_append.mp hc with hc | hc
      swap
      · refine (List.mem_append.mp hc).elim (appPartsX_holds hO (hTX _) hty hqt hh H.toQuotBase hS hP (env := .Env [] bs) hsat
          (eval_normSel hctx hty) hlook
          (fun q hq x hx v hv => quotClasses_vars H hq hbs (Inox.Lowered.mem_of_lookup hx) hv (hty' x _ hx v hv))
          hM.1.1 hM.1.2.2 hM.1.2.1 hJ c)
          fun hc => (List.mem_append.mp hc).elim
            (elemPartsX_holds hO (hTX _) hty hqt hh H hbs hS hP hsat (eval_normSel hctx hty) hlook
              (fun q hq x hx v hv => quotClasses_vars H hq hbs (Inox.Lowered.mem_of_lookup hx) hv (hty' x _ hx v hv))
              hM.1.1 hM.1.2.2 hM.1.2.1 hJ c)
            fun hc => (List.mem_append.mp hc).elim (fun hc => (List.mem_append.mp hc).elim
              (symX_holds hO (hTX _) hty hqt hh hsrc H hbs hsat hlook hM.1.1 hM.1.2.1 c)
              (symElemsX_holds hO (hTX _) hty hqt hh hsrc H hbs hsat hlook
                (fun q hq x hx v hv => quotClasses_vars H hq hbs (Inox.Lowered.mem_of_lookup hx) hv (hty' x _ hx v hv))
                hM.1.1 hM.1.2.2 hM.1.2.1 c))
              fun hc => (List.mem_append.mp hc).elim
                (calledX_holds hO (hTX _) hty hqt hh H.toQuotBase hS hP hsat.1 hctx hEB hlook
                  (fun q hq x hx v hv => quotClasses_vars H hq hbs (Inox.Lowered.mem_of_lookup hx) hv (hty' x _ hx v hv))
                  hM.1.1 hM.1.2.2 hM.1.2.1 hJ c)
                (failX_holds hty hS hsat.1 hM.1.1 H.fails hJ c)
      refine lamReadsX_holds hO hty hS hP (env := .Env [] bs)
        (fun b hb => quotLamReads_runs H hO (hTX _) hqt hh hty hsrc hS hP hbs
          hty' hsat.1 hM.1.1 hM.1.2.1 hb)
        (fun q hq => ⟨quotClasses_ok hO (hTX _) hqt H.toQuotBase hh hq, fun x hx => ?_⟩) hsat.1 hM.1.1 hM.1.2.1 hJ c hc
      obtain ⟨v, hv, hT⟩ := hlook x _ hx
      exact ⟨v, hv, hT, quotClasses_vars H hq hbs (Inox.Lowered.mem_of_lookup hx) hv hT⟩)
    (fun hbs hS hP hEnv _ hw hA => quotLamTab_means H hO (hTX _) hqt hty hsrc hS hP hbs hEnv hw hA)
    (predTotal_link hO (hTW R.program).toAnswered hsrc fun e he h => (h1 e he).2 h)
    (fun hS => classFns_total hS fun q hq => quotClasses_ok hO (hTX _) hqt H.toQuotBase hh hq)
    (fun T g s' hm v hv => by
      obtain ⟨up, -, -, hU⟩ := quotPairs_upT hO (hTX _) (hTX _) hsrc hqt (matchOk_of_firstOrder hfo) hQ htfq
        H.toQuotBase
      obtain ⟨b, f0, h⟩ := hU.total v T g s' _ [] (List.mem_append_left _ hm) hv
      exact ⟨f0, _, h f0 (le_refl _)⟩)
    (fun e he v => ⟨1, _, (fcall_graph (H.syms.2.2 _ _ _ _ he) (by decide) _ _ _).trans rfl⟩)
    (fun hS => sameAnswers_ok H.hyps.dataOk hS H.syms.2.2 H.appsBy)
    H.codes
    (fun _ hg v _ hm => typingSyms_true hsrc hg (H.typing _ hg) hm v)
    (fun g ha hq => by
      simp only [Link.quotAnswers, hQ, Option.any_some, Bool.or_eq_false_iff] at hq
      exact H.noAnswer g (by simpa only [Link.absFn, hQ] using hq.1) ha hq.2) h4

/-! ## The interpretations of the uninterpreted functions -/

section
variable (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) (Q : Inox.Lowered.Quots)
  (es : List Semantics.Id)

theorem refinements_interps (L : Link) :
    L.refinements { R with interps := is } = L.refinements R := by
  simp only [Link.refinements, Link.instIds, Link.fieldRef]

unseal Inox.Joined.Link.rtypSym in
theorem linkProgram_interps (r : TermSteps) (L : Link) :
    linkProgram { R with interps := is } r L = linkProgram R r L := by
  unfold linkProgram
  rw [refinements_interps]
  rfl

theorem flatSub_interps : ∀ n W, flatSub ({ R with interps := is } : InputRead).program n W =
    flatSub R.program n W
  | 0, _ => rfl
  | n + 1, W => by
    have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
    have h2 : fieldTysB ({ R with interps := is } : InputRead).program = fieldTysB R.program := rfl
    have h4 : pSs ({ R with interps := is } : InputRead).program = pSs R.program := rfl
    simp only [flatSub, h1, h2, h4, flatSub_interps n]

theorem quotInsts_interps : quotInsts { R with interps := is } L = quotInsts R L :=
  flatSub_interps R is _ _

theorem typedInsts_interps : typedInsts { R with interps := is } L es = typedInsts R L es := by
  have h : L.instTargs { R with interps := is } = L.instTargs R := rfl
  simp only [typedInsts, quotInsts_interps, h]

theorem dispTyB_interps (g : Id) (ks : List Lowered.LK) (k : Lowered.LK) :
    dispTyB { R with interps := is } L g ks k = dispTyB R L g ks k := by
  have h1 : L.dTy { R with interps := is } = L.dTy R := rfl
  have h2 : L.instTargs { R with interps := is } = L.instTargs R := rfl
  have h3 : L.deadDisp { R with interps := is } = L.deadDisp R := rfl
  simp only [dispTyB, Link.argTy, h1, h2, h3]

theorem closeInsts_interps : ∀ n W,
    closeInsts ({ R with interps := is } : InputRead).program n W = closeInsts R.program n W
  | 0, _ => rfl
  | n + 1, W => by
    have h1 : Inox.Quotient.ctors ({ R with interps := is } : InputRead).program = Inox.Quotient.ctors R.program :=
      rfl
    have h2 : ctorSort ({ R with interps := is } : InputRead).program = ctorSort R.program := rfl
    have h3 : fieldTysB ({ R with interps := is } : InputRead).program = fieldTysB R.program := rfl
    simp only [closeInsts, h1, h2, h3, closeInsts_interps n]

theorem ownTy_interps (T : Ty) :
    ownTy ({ R with interps := is } : InputRead).program T = ownTy R.program T := by
  have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
  have h2 : sort_equality ({ R with interps := is } : InputRead).program = sort_equality R.program := rfl
  have h3 : fieldTysB ({ R with interps := is } : InputRead).program = fieldTysB R.program := rfl
  have h4 : Inox.Quotient.sorts ({ R with interps := is } : InputRead).program = Inox.Quotient.sorts R.program := rfl
  have h5 : ownInst ({ R with interps := is } : InputRead).program = ownInst R.program := by
    funext W p
    simp only [ownInst, h1, h2, h3]
  simp only [ownTy, h4, h5, closeInsts_interps]

theorem capCollQ_interps : L.capCollQ { R with interps := is } = L.capCollQ R := by
  funext T
  have h1 : L.argP { R with interps := is } T = L.argP R T := rfl
  have h2 : L.plainSorts { R with interps := is } = L.plainSorts R := rfl
  have h2' : L.ins { R with interps := is } = L.ins R := rfl
  have h3 : Inox.Quotient.cmpSorts ({ R with interps := is } : InputRead).program =
      Inox.Quotient.cmpSorts R.program := Inox.Quotient.cmpSorts_congr rfl rfl
  have h4 : pCs ({ R with interps := is } : InputRead).program = pCs R.program := rfl
  have h5 : pSs ({ R with interps := is } : InputRead).program = pSs R.program := rfl
  simp only [Link.capCollQ, h1, h2, h2', h3, h4, h5, ownTy_interps]

/-- What closures capture by members of classes only reads the constructors and the sorts of the program. -/
theorem capClsTy_congr {P P' : Program} (hc : ctors P = ctors P') (hs : sorts P = sorts P') :
    capClsTy P = capClsTy P' := by
  have h1 : Inox.Quotient.allCtors P = Inox.Quotient.allCtors P' := by
    cases P; cases P'
    simp only [ctors, sorts] at hc hs
    subst hc hs; rfl
  have h2 : sort_equality P = sort_equality P' := by
    cases P; cases P'
    simp only [ctors, sorts] at hc hs
    subst hc hs; rfl
  have h3 : Inox.Quotient.noInvCtor P = Inox.Quotient.noInvCtor P' := by
    funext c; simp only [Inox.Quotient.noInvCtor, hc, hs]
  have h4 : Inox.Quotient.ctorSort P = Inox.Quotient.ctorSort P' := by
    cases P; cases P'
    simp only [ctors, sorts] at hc hs
    subst hc hs; rfl
  have h5 : Inox.Quotient.fieldTysB P = Inox.Quotient.fieldTysB P' := by
    funext c θ; simp only [Inox.Quotient.fieldTysB, hc, hs]
  have h6 : ∀ n, Inox.Quotient.holdsB P n = Inox.Quotient.holdsB P' n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => funext T; cases T <;> simp only [Inox.Quotient.holdsB, hc, h2, h4, h5, ih]
  funext T
  exact Inox.Quotient.capFlagT.induct (motive_1 := fun T => Inox.Quotient.capFlagT P T = Inox.Quotient.capFlagT P' T)
    (motive_2 := fun ts => Inox.Quotient.capFlagTs P ts = Inox.Quotient.capFlagTs P' ts)
    (fun _ => by simp only [Inox.Quotient.capFlagT])
    (fun _ => by simp only [Inox.Quotient.capFlagT])
    (fun _ _ => by simp only [Inox.Quotient.capFlagT, h1, h2, h3, h6])
    (fun _ ih => by simp only [Inox.Quotient.capFlagT, ih])
    (fun T a b c d => by simp only [Inox.Quotient.capFlagT])
    (by simp only [Inox.Quotient.capFlagTs])
    (fun _ _ ih1 ih2 => by simp only [Inox.Quotient.capFlagTs, ih1, ih2]) T

theorem capQ_interps : L.capQ { R with interps := is } = L.capQ R := by
  funext c x
  have h : L.capG { R with interps := is } c x = L.capG R c x := rfl
  have h' : capClsTy ({ R with interps := is } : InputRead).program = capClsTy R.program := capClsTy_congr rfl rfl
  simp only [Link.capQ, h, h', capCollQ_interps]

mutual
theorem adtsCmpT_congr {P P' : Program} (h : Inox.Quotient.cmpSorts P = Inox.Quotient.cmpSorts P') :
    ∀ t : Ty, Inox.Quotient.adtsCmpT P t = Inox.Quotient.adtsCmpT P' t
  | .ADTType s tps => by simp only [Inox.Quotient.adtsCmpT, h]
  | .TupleType ts => by simp only [Inox.Quotient.adtsCmpT]; exact adtsCmpA_congr h ts
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _
  | .RefinementType _ _ _ | .SigmaType _ _ | .FunctionType _ _ | .PiType _ _ | .PropType => by
    simp only [Inox.Quotient.adtsCmpT]
theorem adtsCmpA_congr {P P' : Program} (h : Inox.Quotient.cmpSorts P = Inox.Quotient.cmpSorts P') :
    ∀ ts : List Ty, Inox.Quotient.adtsCmpA P ts = Inox.Quotient.adtsCmpA P' ts
  | [] => rfl
  | t :: ts => by simp only [Inox.Quotient.adtsCmpA, adtsCmpT_congr h t, adtsCmpA_congr h ts]
end

theorem adtsCmpT_interps : Inox.Quotient.adtsCmpT ({ R with interps := is } : InputRead).program =
    Inox.Quotient.adtsCmpT R.program :=
  funext (adtsCmpT_congr (by unfold Inox.Quotient.cmpSorts; rw [cmpDecls_interps]))

theorem resFnTy_interps : resFnTy { R with interps := is } = resFnTy R := by
  funext T
  unfold resFnTy
  rw [adtsCmpT_interps]
  rfl

theorem lcTyped_interps : L.lcTyped { R with interps := is } = L.lcTyped R := by
  funext g
  unfold Link.lcTyped
  rw [resFnTy_interps]
  rfl

theorem cmpVars_interps (E : Bool → Id → Bool) :
    InputRead.cmpVars E { R with interps := is } = InputRead.cmpVars E R := rfl

theorem lamsClosed_interps [ByResults] : lamsClosed { R with interps := is } r L = lamsClosed R r L := by
  have h1 : L.capsPlain { R with interps := is } r = L.capsPlain R r := by
    funext c
    have h : L.capG { R with interps := is } = L.capG R := rfl
    simp only [Link.capsPlain, capQ_interps, h, ctx_interps, sig_interps]
  have h2 : L.capsQ { R with interps := is } = L.capsQ R := by
    funext c
    simp only [Link.capsQ, capQ_interps]
  unfold lamsClosed
  simp only [lcCheck_interps, lfCheck_interps, lrCheck_interps, lcTyped_interps, h1, h2]
  rfl

theorem ownSort_interps (s : Id) :
    ownSort ({ R with interps := is } : InputRead).program s = ownSort R.program s := by
  have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
  have h2 : sort_equality ({ R with interps := is } : InputRead).program = sort_equality R.program := rfl
  have h3 : fieldTysB ({ R with interps := is } : InputRead).program = fieldTysB R.program := rfl
  have h4 : Inox.Quotient.sorts ({ R with interps := is } : InputRead).program = Inox.Quotient.sorts R.program := rfl
  have h5 : ownInst ({ R with interps := is } : InputRead).program = ownInst R.program := by
    funext W p
    simp only [ownInst, h1, h2, h3]
  simp only [ownSort, h4, h5, closeInsts_interps]

theorem ownInvFn_interps [ByResults] : ownInvFn { R with interps := is } r L = ownInvFn R r L := by
  funext s
  unfold ownInvFn
  rw [sig_interps, invLowFn_interps, ownSort_interps]

theorem symPart_interps : symPart { R with interps := is } L = symPart R L := by
  have h : ∀ (n : Nat) (e : Expr), sizeOf e < n → symPart { R with interps := is } L e = symPart R L e := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro e hs
      cases e with
      | Variable y => unfold symPart; simp only [ctx_interps]; rfl
      | TupleSelect a i =>
        simp only [Expr.TupleSelect.sizeOf_spec] at hs
        unfold symPart
        rw [ih a (by omega)]
      | _ => rfl
  exact funext fun e => h _ e (Nat.lt_succ_self _)

theorem trueSyms_interps : trueSyms { R with interps := is } L = trueSyms R L := by
  have h : heldSym { R with interps := is } L = heldSym R L := by
    funext e; unfold heldSym; simp only [symPart_interps]
  funext n
  induction n with
  | zero => rfl
  | succ n ih => funext e; simp only [trueSyms, h, ih]

theorem clsSortL_interps : L.clsSortL { R with interps := is } = L.clsSortL R := by
  have h1 : Inox.Quotient.cmpSorts ({ R with interps := is } : InputRead).program =
      Inox.Quotient.cmpSorts R.program := by unfold Inox.Quotient.cmpSorts; rw [cmpDecls_interps]
  have h3 : pSs ({ R with interps := is } : InputRead).program = pSs R.program := rfl
  unfold Link.clsSortL
  rw [h1, h3]
  rfl

theorem clsCodes_interps : L.clsCodes { R with interps := is } = L.clsCodes R := by
  unfold Link.clsCodes
  rw [clsSortL_interps]
  rfl

theorem heldVar_interps : L.heldVar { R with interps := is } = L.heldVar R := by
  funext T
  unfold Link.heldVar Link.clsSorts Link.heldMix
  simp only [clsSortL_interps, clsCodes_interps, lcTyped_interps]
  rfl

unseal Inox.Joined.Link.rtypSym in
theorem firstOrderCheck_interps [ByResults] (xq : Inox.Lowered.LK → Bool)
    (M : List (Id × List Ty × Id)) :
    firstOrderCheck { R with interps := is } r L xq M = firstOrderCheck R r L xq M := by
  unfold firstOrderCheck firstOrderArm quotPlow holdsQ setElTy coreSets dropTyp linkCheckOn matchedVar typedCheckW
  simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, linkProgram_interps, fb_interps,
    final_interps, refinements_interps, app_interps, instFields_interps, unints_interps, fieldKind_interps,
    rapp_interps, gt_interps, wa_interps, lamFree_interps, lamsClosed_interps, ownInvFn_interps, trueSyms_interps, heldVar_interps,
    resFnTy_interps]
  rfl

theorem negCheck_interps [ByResults] : negCheck { R with interps := is } = negCheck R := by
  unfold negCheck cmpSortsB
  simp only [negated_interps, funTysOk_interps, cmpDecls_interps, cmpVars_interps,
    Inox.Quotient.cmpSorts_congr (P := ({ R with interps := is } : InputRead).program) (P' := R.program) rfl rfl]
  rfl

theorem clsSorts_interps : L.clsSorts { R with interps := is } = L.clsSorts R := by
  unfold Link.clsSorts
  rw [clsSortL_interps]

theorem mixD_interps : L.mixD { R with interps := is } = L.mixD R := by
  have h1 : Inox.Quotient.cmpSorts ({ R with interps := is } : InputRead).program =
      Inox.Quotient.cmpSorts R.program := Inox.Quotient.cmpSorts_congr rfl rfl
  have h2 : L.mixS { R with interps := is } = L.mixS R := by
    funext s
    unfold Link.mixS
    rw [h1]
    rfl
  unfold Link.mixD
  rw [h2]

theorem codeRes_interps : L.codeRes { R with interps := is } = L.codeRes R := by
  funext k
  unfold Link.codeRes
  rw [clsSorts_interps, mixD_interps]

theorem mixRes_interps : L.mixRes { R with interps := is } = L.mixRes R := by
  funext k
  unfold Link.mixRes
  rw [clsSorts_interps, mixD_interps]

theorem clsDisp_interps : L.clsDisp { R with interps := is } = L.clsDisp R := by
  let _ : ByResults := ⟨false, [], []⟩
  funext g
  have h4 := clsSorts_interps (R := R) (is := is) (L := L)
  unfold Link.clsDisp
  rw [sig_interps, h4, codeRes_interps]

theorem holdSorts_interps : L.holdSortL { R with interps := is } = L.holdSortL R ∧
    L.holdSorts { R with interps := is } = L.holdSorts R := by
  let _ : ByResults := ⟨false, [], []⟩
  have hI : ∀ n Is, L.heldIds { R with interps := is } n Is = L.heldIds R n Is := by
    intro n
    induction n with
    | zero => intro Is; rfl
    | succ n ih => intro Is; simp only [Link.heldIds, ih]; rfl
  have h : L.holdSortL { R with interps := is } = L.holdSortL R := by
    unfold Link.holdSortL
    have h1 : Inox.Quotient.cmpSorts ({ R with interps := is } : InputRead).program =
        Inox.Quotient.cmpSorts R.program := Inox.Quotient.cmpSorts_congr rfl rfl
    have h2 : L.mixS { R with interps := is } = L.mixS R := by
      funext s
      unfold Link.mixS
      rw [h1]
      rfl
    rw [hI, clsDisp_interps, sig_interps, mixRes_interps, h2]
  exact ⟨h, by unfold Link.holdSorts; rw [h]⟩

theorem resCodes_interps : L.resCodes { R with interps := is } = L.resCodes R := by
  funext k
  unfold Link.resCodes Link.holdCodes
  rw [mixRes_interps, (holdSorts_interps R is L).1, clsCodes_interps]
  rfl

theorem holdLowB_interps : holdLowB { R with interps := is } r L = holdLowB R r L := by
  unfold holdLowB
  rw [(holdSorts_interps R is L).1]
  rfl

theorem holdAll_interps : L.holdAll { R with interps := is } = L.holdAll R := by
  let _ : ByResults := ⟨false, [], []⟩
  unfold Link.holdAll
  rw [(holdSorts_interps R is L).1, (holdSorts_interps R is L).2, sig_interps, clsDisp_interps]
  rfl

theorem holdTyped_interps : L.holdTyped { R with interps := is } = L.holdTyped R := by
  unfold Link.holdTyped
  rw [holdAll_interps]
  rfl

theorem foFnB_congr {P P' : Program} (h : Inox.Quotient.cmpSorts P = Inox.Quotient.cmpSorts P') : foFnB P = foFnB P' := by
  funext t
  cases t <;> simp only [foFnB, h]

mutual
theorem holdFieldB_congr {P P' : Program} {τc : Id → Ty} {Mc : Id → Bool} {B : Lowered.LK → Bool}
    (h : Inox.Quotient.cmpSorts P = Inox.Quotient.cmpSorts P') : ∀ k : Lowered.LK, holdFieldB P τc Mc B k = holdFieldB P' τc Mc B k
  | .code g => by simp only [holdFieldB, foFnB_congr h]
  | .tuple ks => by simp only [holdFieldB, holdFieldsB_congr h ks]
  | .data _ | .int | .bool | .prim | .any | .wrap _ | .mset _ _ | .mmap _ _ _ _ | .bv _ _ | .char | .real | .unit
  | .sbv _ | .fn _ _ | .fp _ _ | .rm | .str | .tupd _ _ | .truth => by simp only [holdFieldB]
theorem holdFieldsB_congr {P P' : Program} {τc : Id → Ty} {Mc : Id → Bool} {B : Lowered.LK → Bool}
    (h : Inox.Quotient.cmpSorts P = Inox.Quotient.cmpSorts P') : ∀ ks : List Lowered.LK,
      holdFieldsB P τc Mc B ks = holdFieldsB P' τc Mc B ks
  | [] => rfl
  | k :: ks => by simp only [holdFieldsB, holdFieldB_congr h k, holdFieldsB_congr h ks]
end

theorem holdBaseB_interps : holdBaseB { R with interps := is } L es = holdBaseB R L es := by
  let _ : ByResults := ⟨false, [], []⟩
  funext i
  unfold holdBaseB
  rw [typedInsts_interps, sig_interps]
  rfl

theorem holdKB_interps : holdKB { R with interps := is } L es = holdKB R L es := by
  funext k
  unfold holdKB
  rw [holdBaseB_interps, (holdSorts_interps R is L).2, holdFieldB_congr
    (P := ({ R with interps := is } : InputRead).program) (P' := R.program) (Inox.Quotient.cmpSorts_congr rfl rfl)]
  rfl

theorem dispArgOk_interps : dispArgOk { R with interps := is } L es = dispArgOk R L es := by
  let _ : ByResults := ⟨false, [], []⟩
  funext i
  unfold dispArgOk
  rw [holdBaseB_interps, holdKB_interps]
  rfl

theorem clsTyB_interps (g : Id) (ks : List Lowered.LK) (k : Lowered.LK) :
    clsTyB { R with interps := is } L g ks k = clsTyB R L g ks k := by
  rfl

theorem clsArgOk_interps : clsArgOk { R with interps := is } L = clsArgOk R L := rfl

theorem dispAt_interps (g : Id) (ks : List Lowered.LK) (k : Lowered.LK) :
    dispAt { R with interps := is } r L es g ks k = dispAt R r L es g ks k := by
  let _ : ByResults := ⟨false, [], []⟩
  have h2 : L.instTargs { R with interps := is } = L.instTargs R := rfl
  have h3 : L.deadDisp { R with interps := is } = L.deadDisp R := rfl
  have h4 := clsSorts_interps (R := R) (is := is) (L := L)
  have h5 : L.clTyped { R with interps := is } = L.clTyped R := rfl
  have h6 : L.typedArgs { R with interps := is } = L.typedArgs R := rfl
  simp only [dispAt, h4, clsDisp_interps, clsTyB_interps, clsArgOk_interps, dispArgOk_interps, dispTyB_interps,
    typedInsts_interps, sig_interps, codeRes_interps, mixRes_interps, holdLowB_interps, holdKB_interps, holdTyped_interps, h2, h3, h5, h6]

theorem clsFieldB_congr {P P' : Program} (h : Inox.Quotient.cmpSorts P = Inox.Quotient.cmpSorts P') :
    clsFieldB P = clsFieldB P' := by
  funext τc Dc k
  cases k <;> try rfl
  simp only [clsFieldB, foFnB]
  split <;> simp only [h]

theorem clsDataB_interps : clsDataB { R with interps := is } r L = clsDataB R r L := by
  have h1 : Inox.Quotient.cmpSorts ({ R with interps := is } : InputRead).program =
      Inox.Quotient.cmpSorts R.program := by unfold Inox.Quotient.cmpSorts; rw [cmpDecls_interps]
  have h2 : sort_equality ({ R with interps := is } : InputRead).program = sort_equality R.program := rfl
  have h3 : pSs ({ R with interps := is } : InputRead).program = pSs R.program := rfl
  have h4 : pCs ({ R with interps := is } : InputRead).program = pCs R.program := rfl
  have h5 : Inox.Quotient.fieldTys ({ R with interps := is } : InputRead).program = Inox.Quotient.fieldTys R.program := rfl
  have h6 := clsSortL_interps (R := R) (is := is) (L := L)
  have h7 := clsSorts_interps (R := R) (is := is) (L := L)
  have h8 := clsFieldB_congr h1
  unfold clsDataB
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  rfl

theorem holdDataB_interps : holdDataB { R with interps := is } r L es = holdDataB R r L es := by
  have h1 : Inox.Quotient.cmpSorts ({ R with interps := is } : InputRead).program =
      Inox.Quotient.cmpSorts R.program := by unfold Inox.Quotient.cmpSorts; rw [cmpDecls_interps]
  have h2 : sort_equality ({ R with interps := is } : InputRead).program = sort_equality R.program := rfl
  have h3 : pSs ({ R with interps := is } : InputRead).program = pSs R.program := rfl
  have h4 : pCs ({ R with interps := is } : InputRead).program = pCs R.program := rfl
  have h5 : Inox.Quotient.fieldTys ({ R with interps := is } : InputRead).program = Inox.Quotient.fieldTys R.program := rfl
  have h6 : holdFieldB ({ R with interps := is } : InputRead).program = holdFieldB R.program := by
    funext τc Mc B k
    exact holdFieldB_congr h1 k
  unfold holdDataB
  rw [h1, h2, h3, h4, h5, h6, (holdSorts_interps R is L).1, (holdSorts_interps R is L).2, holdBaseB_interps]
  rfl

theorem fieldsFlat_interps : Joined.fieldsFlat ({ R with interps := is } : InputRead).program =
    Joined.fieldsFlat R.program := by
  have h1 : Inox.Quotient.funs ({ R with interps := is } : InputRead).program = Inox.Quotient.funs R.program := rfl
  have h2 : sorts ({ R with interps := is } : InputRead).program = sorts R.program := rfl
  have h3 : ∀ p n S, keepFns ({ R with interps := is } : InputRead).program p n S = keepFns R.program p n S := by
    intro p n
    induction n with
    | zero => intro S; rfl
    | succ n ih => intro S; simp only [keepFns, h1, ih]
  have h4 : Inox.Quotient.sortB ({ R with interps := is } : InputRead).program = Inox.Quotient.sortB R.program := by
    funext dc I s
    cases s
    simp only [Inox.Quotient.sortB, Inox.Quotient.invOf, h2]
  have h5 : Inox.Quotient.invIn ({ R with interps := is } : InputRead).program =
      Inox.Quotient.invIn R.program := rfl
  funext ts
  simp only [Joined.fieldsFlat, Inox.Quotient.checkInvs, Inox.Quotient.bodiesB, Inox.Quotient.propsB,
    Inox.Quotient.levelsB, Inox.Quotient.invOf, autoInvs, invSorts, h1, h2, h3, h4, h5, List.all_nil]

theorem flatInst_interps : Joined.flatInst ({ R with interps := is } : InputRead).program =
    Joined.flatInst R.program := by
  have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
  have h2 : fieldTysB ({ R with interps := is } : InputRead).program = fieldTysB R.program := rfl
  have h3 : ctors ({ R with interps := is } : InputRead).program = ctors R.program := rfl
  have h6 : pSs ({ R with interps := is } : InputRead).program = pSs R.program := rfl
  funext W p
  simp only [Joined.flatInst, h1, h2, h3, h6, fieldsFlat_interps]

theorem invsFlat_interps : invsFlat ({ R with interps := is } : InputRead).program = invsFlat R.program := by
  have h1 : Inox.Quotient.funs ({ R with interps := is } : InputRead).program = Inox.Quotient.funs R.program := rfl
  have h2 : sorts ({ R with interps := is } : InputRead).program = sorts R.program := rfl
  have h3 : ∀ p n S, keepFns ({ R with interps := is } : InputRead).program p n S = keepFns R.program p n S := by
    intro p n
    induction n with
    | zero => intro S; rfl
    | succ n ih => intro S; simp only [keepFns, h1, ih]
  have h4 : Inox.Quotient.sortB ({ R with interps := is } : InputRead).program = Inox.Quotient.sortB R.program := by
    funext dc I s
    cases s
    simp only [Inox.Quotient.sortB, Inox.Quotient.invOf, h2]
  have h5 : Inox.Quotient.invIn ({ R with interps := is } : InputRead).program =
      Inox.Quotient.invIn R.program := rfl
  funext W
  simp only [invsFlat, noInvB, Inox.Quotient.checkInvs, Inox.Quotient.bodiesB, Inox.Quotient.propsB,
    Inox.Quotient.levelsB, Inox.Quotient.invOf, autoInvs, invSorts, h1, h2, h3, h4, h5, List.all_nil]

theorem stuckPartCheck_interps {cs : List Id} :
    stuckPartCheck { R with interps := is } L es cs = stuckPartCheck R L es cs := by
  have h1 : injInsts { R with interps := is } L = injInsts R L := rfl
  have h2 : injInstOk { R with interps := is } L = injInstOk R L := rfl
  have h3 : quotTab { R with interps := is } L = quotTab R L := rfl
  have h4 : ctorSort ({ R with interps := is } : InputRead).program = ctorSort R.program := rfl
  have h5 : sorts ({ R with interps := is } : InputRead).program = sorts R.program := rfl
  simp only [stuckPartCheck, flatAll, h1, h2, h3, h4, h5, flatInst_interps, invsFlat_interps, quotInsts_interps,
    typedInsts_interps]

theorem heldElsB_interps : heldElsB { R with interps := is } L es = heldElsB R L es := by
  let _ : ByResults := ⟨false, [], []⟩
  have h1 : L.heldMix { R with interps := is } = L.heldMix R := by
    funext s Us; unfold Link.heldMix; rw [lcTyped_interps]; rfl
  have h2 : setElOk { R with interps := is } L es = setElOk R L es := by
    funext T
    unfold setElOk
    rw [sig_interps]
    rfl
  unfold heldElsB
  rw [h1, h2]
  rfl

unseal Inox.Joined.Link.rtypSym in
theorem quotLinkCheck_interps :
    quotLinkCheck { R with interps := is } r L Q es = quotLinkCheck R r L Q es := by
  unfold quotLinkCheck ansOk ansEqOk oneVal dispatchOk constsApart mergesApart mergeFree failsCheck
  simp only [linkProgram_interps, sig_interps, typedInsts_interps, dispAt_interps, clsDataB_interps,
    stuckPartCheck_interps, holdDataB_interps, heldElsB_interps]
  rfl

theorem varInst_interps : Joined.varInst ({ R with interps := is } : InputRead).program =
    Joined.varInst R.program := by
  have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
  have h2 : fieldTysB ({ R with interps := is } : InputRead).program = fieldTysB R.program := rfl
  have h3 : sort_equality ({ R with interps := is } : InputRead).program = sort_equality R.program := rfl
  have h4 : pSs ({ R with interps := is } : InputRead).program = pSs R.program := rfl
  funext V W p
  simp only [Joined.varInst, h1, h2, h3, h4]

theorem plainInst_interps : Joined.plainInst ({ R with interps := is } : InputRead).program =
    Joined.plainInst R.program := by
  have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
  have h2 : fieldTysB ({ R with interps := is } : InputRead).program = fieldTysB R.program := rfl
  funext W p
  simp only [Joined.plainInst, h1, h2]

theorem plainInsts_interps : ∀ n W, plainInsts ({ R with interps := is } : InputRead).program n W =
    plainInsts R.program n W
  | 0, _ => rfl
  | n + 1, W => by simp only [plainInsts, plainInst_interps, plainInsts_interps n]

section
variable {fs fs' : List FunDef} {cs : List Constructor} {ss : List ADTSort} {i i' : List Interpretation}
  {b b' : FunctionEquality} {T T' : FunctionTypes}

mutual
theorem capInstsIn_congr : ∀ t : Ty, Inox.Quotient.capInstsIn (.Program fs cs ss i b T) t =
    Inox.Quotient.capInstsIn (.Program fs' cs ss i' b' T') t
  | .TupleType ts => by simp only [Inox.Quotient.capInstsIn]; exact capInstsAll_congr ts
  | .ADTType s θ => by simp only [Inox.Quotient.capInstsIn]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _
  | .RefinementType _ _ _ | .SigmaType _ _ | .FunctionType _ _ | .PiType _ _ | .PropType => by
    simp only [Inox.Quotient.capInstsIn]
theorem capInstsAll_congr : ∀ ts : List Ty, Inox.Quotient.capInstsAll (.Program fs cs ss i b T) ts =
    Inox.Quotient.capInstsAll (.Program fs' cs ss i' b' T') ts
  | [] => by simp only [Inox.Quotient.capInstsAll]
  | t :: ts => by simp only [Inox.Quotient.capInstsAll, capInstsIn_congr t, capInstsAll_congr ts]
end

mutual
theorem capTyB_congr (leaf : Ty → Bool) (W : List (Id × List Ty)) : ∀ t : Ty,
    Inox.Quotient.capTyB (.Program fs cs ss i b T) leaf W t = Inox.Quotient.capTyB (.Program fs' cs ss i' b' T') leaf W t
  | .TupleType ts => by
    simp only [Inox.Quotient.capTyB, capTysB_congr leaf W ts]
    rfl
  | .ADTType s θ => by simp only [Inox.Quotient.capTyB]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _
  | .RefinementType _ _ _ | .SigmaType _ _ | .FunctionType _ _ | .PiType _ _ | .PropType => by
    simp only [Inox.Quotient.capTyB]
theorem capTysB_congr (leaf : Ty → Bool) (W : List (Id × List Ty)) : ∀ ts : List Ty,
    Inox.Quotient.capTysB (.Program fs cs ss i b T) leaf W ts = Inox.Quotient.capTysB (.Program fs' cs ss i' b' T') leaf W ts
  | [] => by simp only [Inox.Quotient.capTysB]
  | t :: ts => by simp only [Inox.Quotient.capTysB, capTyB_congr leaf W t, capTysB_congr leaf W ts]
end

theorem capInsts_congr : ∀ (n : Nat) (W : List (Id × List Ty)), Inox.Quotient.capInsts (.Program fs cs ss i b T) n W =
    Inox.Quotient.capInsts (.Program fs' cs ss i' b' T') n W
  | 0, _ => rfl
  | n + 1, W => by
    have h : Inox.Quotient.capInstsAll (.Program fs cs ss i b T) = Inox.Quotient.capInstsAll (.Program fs' cs ss i' b' T') :=
      funext capInstsAll_congr
    simp only [Inox.Quotient.capInsts, h, capInsts_congr n]
    rfl

/-- Which types closures capture deeply only reads the constructors and the sorts of the program. -/
theorem capDeepTy_congr (leaf det : Ty → Bool) (t : Ty) :
    Inox.Quotient.capDeepTy (.Program fs cs ss i b T) leaf det t =
      Inox.Quotient.capDeepTy (.Program fs' cs ss i' b' T') leaf det t := by
  have h : ∀ W, Inox.Quotient.capTysB (.Program fs cs ss i b T) leaf W =
      Inox.Quotient.capTysB (.Program fs' cs ss i' b' T') leaf W := fun W => funext (capTysB_congr leaf W)
  have h' : ∀ W, Inox.Quotient.capInst (.Program fs cs ss i b T) leaf det W =
      Inox.Quotient.capInst (.Program fs' cs ss i' b' T') leaf det W := fun W => by
    funext p
    simp only [Inox.Quotient.capInst, h]
    rfl
  simp only [Inox.Quotient.capDeepTy, capInstsIn_congr (fs' := fs') (i' := i') (b' := b') (T' := T') t,
    capInsts_congr (fs' := fs') (i' := i') (b' := b') (T' := T'), h',
    capTyB_congr (fs' := fs') (i' := i') (b' := b') (T' := T') leaf]
  rfl
end

theorem capsClsB_interps : capsClsB { R with interps := is } L es = capsClsB R L es := by
  have h0 : capClsTy ({ R with interps := is } : InputRead).program = capClsTy R.program := capClsTy_congr rfl rfl
  have h1 : Inox.Quotient.cmpSorts ({ R with interps := is } : InputRead).program =
      Inox.Quotient.cmpSorts R.program := Inox.Quotient.cmpSorts_congr rfl rfl
  have h2 : ∀ leaf det t, Inox.Quotient.capDeepTy ({ R with interps := is } : InputRead).program leaf det t =
      Inox.Quotient.capDeepTy R.program leaf det t := fun leaf det t => capDeepTy_congr leaf det t
  have h3 : ∀ E det, Inox.Quotient.capLeafB ({ R with interps := is } : InputRead).program E det =
      Inox.Quotient.capLeafB R.program E det := fun _ _ => rfl
  have h4 : ∀ T, capClsOk { R with interps := is } L es T = capClsOk R L es T := fun T => by
    simp only [capClsOk, h0, h1, h2, h3, quotInsts_interps, typedInsts_interps]
    rfl
  simp only [capsClsB, h4, capCollQ_interps]
  rfl

theorem urefsQuotCheck_interps : urefsQuotCheck { R with interps := is } L = urefsQuotCheck R L := rfl

theorem urefsDispCheck_interps : urefsDispCheck { R with interps := is } L = urefsDispCheck R L := by
  unfold urefsDispCheck
  rw [clsDisp_interps]
  rfl

theorem fnResTyped_interps : fnResTyped { R with interps := is } L = fnResTyped R L := rfl

theorem resCodeOk_interps : resCodeOk { R with interps := is } L = resCodeOk R L := by
  let _ : ByResults := ⟨false, [], []⟩
  funext ty g
  unfold resCodeOk
  rw [lcTyped_interps, sig_interps]
  rfl

theorem quotTypesCheck_interps :
    quotTypesCheck { R with interps := is } L es = quotTypesCheck R L es := by
  unfold quotTypesCheck cmpSortsB cmpSorts dispatchTys flatAll Link.lcOnly
  simp only [flatInst_interps, invsFlat_interps, cmpDecls_interps, varInst_interps, plainInst_interps, plainInsts_interps,
    quotInsts_interps, typedInsts_interps, resCodes_interps, clsDisp_interps, holdAll_interps, adtsCmpT_interps, InputRead.uintSig_interps,
    lcTyped_interps, fnResTyped_interps, resCodeOk_interps,
    capsClsB_interps, urefsQuotCheck_interps, urefsDispCheck_interps]
  rfl

theorem invInstOk_interps : invInstOk { R with interps := is } r L es = invInstOk R r L es := by
  funext g d
  unfold invInstOk funTargs
  simp only [sig_interps, typedInsts_interps]
  rfl

theorem invPartsCheck_interps :
    invPartsCheck { R with interps := is } r L Q es = invPartsCheck R r L Q es := by
  unfold invPartsCheck
  simp only [ctx_interps, invInstOk_interps]
  rfl

theorem flatInsts_interps : ∀ n es, flatInsts { R with interps := is } r L n es = flatInsts R r L n es
  | 0, _ => rfl
  | n + 1, es => by
    have h : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
    simp only [flatInsts, h, flatInsts_interps n]

theorem quotPairs_interps : quotPairs { R with interps := is } r L es = quotPairs R r L es := by
  have h1 : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
  have h2 : L.instTargs { R with interps := is } = L.instTargs R := rfl
  have h3 : qdOf { R with interps := is } r L = qdOf R r L := by
    funext s; unfold qdOf; rw [refinements_interps]
  simp only [quotPairs, h1, h2, h3, typedInsts_interps, flatInsts_interps, sig_interps, quotInsts_interps]

theorem queryRulesCheck_interps [ByResults] (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm))
    (T : Inox.Rules.LamTab) (tot : Id → Bool) (fs : List Id) :
    queryRulesCheck { R with interps := is } r L X V T tot fs = queryRulesCheck R r L X V T tot fs := by
  have h : freeChecks { R with interps := is } r L = freeChecks R r L := by
    simp only [freeChecks, fb_interps]
  have hc : chosenOf { R with interps := is } r L = chosenOf R r L := by
    simp only [chosenOf, refinements_interps]
  unfold queryRulesCheck quantVals callVals closeVals queryStruct queryTe typCalls typCall
  rw [refinements_interps, h, hc]
  simp only [queryResp_interps]

theorem capSyn_interps : capSyn { R with interps := is } r L es = capSyn R r L es := by
  have h : fieldKind { R with interps := is } L = fieldKind R L := rfl
  funext u
  induction u using capSyn.induct R r L es <;> simp only [capSyn, ctx_interps, *]

theorem quotCapB_interps (Δ : List (SmtTerm × SmtTerm)) : ∀ (n : Nat) (k : Inox.Lowered.LK) (T : Ty) (u : SmtTerm),
    quotCapB { R with interps := is } r L es Δ n k T u = quotCapB R r L es Δ n k T u
  | 0, _, _, _ => rfl
  | n + 1, k, T, u => by
    have h : plainPairsB { R with interps := is } L es = plainPairsB R L es := by
      funext A; simp only [plainPairsB, typedInsts_interps]; rfl
    have h2 : ctorInsts { R with interps := is } L = ctorInsts R L := rfl
    have h3 : flatCapB { R with interps := is } r L es = flatCapB R r L es := by
      have h1 : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
      have h4 : L.instTargs { R with interps := is } = L.instTargs R := rfl
      funext k T
      simp only [flatCapB, h1, h4, typedInsts_interps, flatInsts_interps]
    simp only [quotCapB, quotCapCodeB, sig_interps, ctx_interps, quotCapB_interps Δ n, h, h2, h3, capSynB, capSyn_interps,
      funext fun k => funext fun T => funext fun u => quotCapB_interps Δ n k T u]

theorem quotBodyOk_interps :
    quotBodyOk { R with interps := is } r L es = quotBodyOk R r L es := by
  funext e h ps b Γ
  have hd : quotDivLams { R with interps := is } L = quotDivLams R L := by
    funext Γ xs
    simp only [quotDivLams, sig_interps]
    rfl
  have hdt : L.dTy { R with interps := is } = L.dTy R := rfl
  have hcs := clsSorts_interps (R := R) (is := is) (L := L)
  have hft : L.fnTys { R with interps := is } = L.fnTys R := rfl
  have hrf : resFnFree ({ R with interps := is } : InputRead).program = resFnFree R.program := by
    funext U
    unfold resFnFree
    rw [adtsCmpT_interps]
    rfl
  simp only [quotBodyOk, sig_interps, hd, clsDisp_interps, codeRes_interps, mixRes_interps, hdt, hcs, hft, hrf]

theorem quotLiftOk_interps :
    quotLiftOk { R with interps := is } r L es = quotLiftOk R r L es := by
  funext l
  simp only [quotLiftOk, quotBodyOk_interps, sig_interps, quotCapB_interps]

theorem quotLamEqX_interps [ByResults] :
    quotLamEqX { R with interps := is } r L es = quotLamEqX R r L es := by
  have h1 : quotCallRef { R with interps := is } r L es = quotCallRef R r L es := by
    funext l; simp only [quotCallRef, sig_interps, quotCapB_interps]
  have h2 : quotRefPairs { R with interps := is } L = quotRefPairs R L := by
    have hdt : L.dTy { R with interps := is } = L.dTy R := rfl
    have h : quotCapPair { R with interps := is } L = quotCapPair R L := by
      funext s1 s2 p; cases p; simp only [quotCapPair, sig_interps]; rfl
    funext s1 s2
    simp only [quotRefPairs, h, hdt]
  simp only [quotLamEqX, quotLamNames, h1, h2]

theorem quotLamTab_interps : quotLamTab { R with interps := is } r L es = quotLamTab R r L es := by
  have h2 : quotLamOk { R with interps := is } r L es = quotLamOk R r L es := by
    funext e
    simp only [quotLamOk, quotBodyOk_interps, ctx_interps]
  simp only [quotLamTab, quotLamCodes, quotLiftCodes, h2, quotLiftOk_interps]

theorem linkQuants_interps [ByResults] : linkQuants { R with interps := is } r L = linkQuants R r L := by
  unfold linkQuants; rw [refs_interps]

theorem noAnswerB_interps : noAnswerB { R with interps := is } L = noAnswerB R L := by
  funext g
  unfold noAnswerB
  simp only [sig_interps]

theorem predTot_interps (ans : List Id) : predTot { R with interps := is } r L ans = predTot R r L ans := by
  funext g
  unfold predTot totNames
  rw [refinements_interps]

unseal Inox.Joined.Link.rtypSym in
theorem varX_interps [ByResults] (xq : Lowered.LK → Bool) :
    varX { R with interps := is } r L xq = varX R r L xq := rfl

unseal Inox.Joined.Link.rtypSym in
theorem atomX_interps : atomX { R with interps := is } r L = atomX R r L := rfl

unseal Link.rtypSym in
theorem predOkB_interps : predOkB { R with interps := is } r Q L = predOkB R r Q L := by
  funext f o g ks
  have h : L.sig { R with interps := is } = L.sig R := rfl
  unfold predOkB bodyHeldB
  rw [h]
  rfl

theorem eqvAt_interps : eqvAt { R with interps := is } r L Q = eqvAt R r L Q := by
  funext f θ k
  unfold eqvAt funTargs
  simp only [sig_interps, predOkB_interps]
  rfl

theorem flatInstsI_interps (W : List Id) : ∀ n es,
    flatInstsI { R with interps := is } r L W n es = flatInstsI R r L W n es
  | 0, _ => rfl
  | n + 1, es => by
    have h : flatInstIB { R with interps := is } r L = flatInstIB R r L := rfl
    simp only [flatInstsI, h, flatInstsI_interps W n]

theorem classAt_interps (W : List Id) :
    classAt { R with interps := is } r L Q es W = classAt R r L Q es W := by
  have h1 : instsIOk { R with interps := is } r L = instsIOk R r L := by
    funext es W WI
    have h : flatInstIB { R with interps := is } r L = flatInstIB R r L := rfl
    simp only [instsIOk, h, typedInsts_interps]
  have h2 : invSigs { R with interps := is } L = invSigs R L := rfl
  funext e
  unfold classAt
  simp only [sig_interps, ctx_interps, eqvAt_interps, flatInstsI_interps, typedInsts_interps, h1, h2]
  rfl

theorem quotClasses_interps :
    quotClasses { R with interps := is } r L Q es = quotClasses R r L Q es := by
  have h1 : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
  simp only [quotClasses, h1, typedInsts_interps, classAt_interps, flatInsts_interps]

theorem dispOwnB_interps (qs : List ClassSig) :
    dispOwnB { R with interps := is } r L qs = dispOwnB R r L qs := by
  funext g
  have h : instsApart { R with interps := is } L = instsApart R L := rfl
  have h' : quotTab { R with interps := is } L = quotTab R L := rfl
  unfold dispOwnB
  simp only [sig_interps, h, h', clsDisp_interps]

theorem nestClasses_interps :
    nestClasses { R with interps := is } r L Q es = nestClasses R r L Q es := by
  have h1 : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
  have h2 : nestInstB { R with interps := is } r L = nestInstB R r L := rfl
  have h3 : ∀ W qs, nestOkB { R with interps := is } r L Q es W qs = nestOkB R r L Q es W qs := fun W qs => by
    funext U s
    simp only [nestOkB, classInst, typedInsts_interps, classAt_interps, h2]
    rfl
  have h4 : ∀ W qs n U, nestInsts { R with interps := is } r L Q es W qs n U = nestInsts R r L Q es W qs n U := by
    intro W qs n
    induction n with
    | zero => intro U; rfl
    | succ n ih => intro U; simp only [nestInsts, h3, ih]
  have h5 : instsApart { R with interps := is } L es = instsApart R L es := rfl
  simp only [nestClasses, h5, quotClasses_interps, typedInsts_interps, flatInsts_interps, classAt_interps, h3, h4]
  rfl

theorem isOwnFn_interps : isOwnFn { R with interps := is } r L Q es = isOwnFn R r L Q es := by
  have hb : badCtors { R with interps := is } L = badCtors R L := rfl
  funext t
  simp only [isOwnFn, quotClasses_interps, linkProgram_interps, hb]

theorem ownFns_interps : ownFns { R with interps := is } r L Q es = ownFns R r L Q es := by
  simp only [ownFns, isOwnFn_interps]

theorem plainFns_interps : plainFns { R with interps := is } r L Q es = plainFns R r L Q es := by
  simp only [plainFns, isOwnFn_interps]

theorem ownFnsCheck_interps : ownFnsCheck { R with interps := is } r L Q es = ownFnsCheck R r L Q es := by
  have h1 : ∀ W qs U, nestOkB { R with interps := is } r L Q es W qs U = nestOkB R r L Q es W qs U := by
    intro W qs U; funext s
    have h2 : nestInstB { R with interps := is } r L = nestInstB R r L := rfl
    simp only [nestOkB, classInst, typedInsts_interps, classAt_interps, h2]
    rfl
  have h2 : ∀ W qs n U, nestInsts { R with interps := is } r L Q es W qs n U = nestInsts R r L Q es W qs n U := by
    intro W qs n
    induction n with
    | zero => intro U; rfl
    | succ n ih => intro U; simp only [nestInsts, h1, ih]
  have h3 : ∀ W s, flatInstB { R with interps := is } r L W s = flatInstB R r L W s := fun _ _ => rfl
  have h4 : ownFnOk { R with interps := is } r L Q es = ownFnOk R r L Q es := by
    funext t
    unfold ownFnOk
    simp only [noAnswerB_interps, quotClasses_interps, typedInsts_interps, flatInsts_interps, quotInsts_interps,
      sig_interps, h1, h2, h3]
    rfl
  unfold ownFnsCheck
  have hb : badCtors { R with interps := is } L = badCtors R L := rfl
  simp only [ownFns_interps, plainFns_interps, hb, linkProgram_interps, quotClasses_interps, quotPairs_interps, h4]

theorem typFnsQuotCheck_interps [ByResults] :
    typFnsQuotCheck { R with interps := is } r L es = typFnsQuotCheck R r L es := by
  unfold typFnsQuotCheck typPairs
  simp only [linkProgram_interps, quotPairs_interps, noAnswerB_interps, plainFns_interps, ownFnsCheck_interps]
  rfl

theorem bagSigs_interps :
    bagSigs { R with interps := is } r L Q es = bagSigs R r L Q es := by
  have h5 : instsApart { R with interps := is } L es = instsApart R L es := rfl
  have h6 : ∀ syms, Inox.BagInput.linkOf syms { R with interps := is } = Inox.BagInput.linkOf syms R := fun _ => rfl
  have h7 : ∀ l, theoryB l ({ R with interps := is } : InputRead).program = theoryB l R.program := fun _ => rfl
  have h8 : ∀ l W, bagSig l { R with interps := is } r L Q es W = bagSig l R r L Q es W := fun l W => by
    funext e
    simp only [bagSig, classAt_interps, sig_interps, funTargs]
    rfl
  simp only [bagSigs, h5, h6, h7, h8, quotClasses_interps, typedInsts_interps, flatInsts_interps]

theorem constX_interps : constX { R with interps := is } r L = constX R r L := by
  have h : constAnswersB { R with interps := is } L = constAnswersB R L := by
    unfold constAnswersB; simp only [sig_interps]
  have h' : L.mapConsts { R with interps := is } = L.mapConsts R := rfl
  unfold constX
  simp only [h, h', constSelects_interps]

theorem baseFn_interps [ByResults] : baseFn { R with interps := is } r L = baseFn R r L := by
  funext z
  unfold baseFn
  rw [ctx_interps]
  rfl

theorem runsB_interps : L.runsB { R with interps := is } = L.runsB R := by
  have hft : L.fnTys { R with interps := is } = L.fnTys R := rfl
  funext g ks k
  unfold Link.runsB
  rw [clsDisp_interps, codeRes_interps, clsSorts_interps, hft]

theorem chainFn_interps [ByResults] (A : List AppTerm) :
    ∀ n, chainFn { R with interps := is } r L A n = chainFn R r L A n
  | 0 => by funext z; simp only [chainFn]
  | n + 1 => by
    funext z
    simp only [chainFn, baseFn_interps, sig_interps, runsB_interps, chainFn_interps A n]

theorem refAppClause_interps [ByResults] (A : List AppTerm) :
    refAppClause { R with interps := is } r L A = refAppClause R r L A := by
  funext a
  simp only [refAppClause, chainFn_interps, sig_interps, runsB_interps]

theorem refAppX_interps [ByResults] : refAppX { R with interps := is } r L = refAppX R r L := by
  funext J
  simp only [refAppX, refAppClause_interps]

theorem partInvs_interps : L.partInvs { R with interps := is } = L.partInvs R := by
  simp only [Link.partInvs, matchedVar, ctx_interps]

theorem linkX_interps [ByResults] (qs ns : List ClassSig) (Bs : List BuiltSig) (Rs : List RepFn) (xs : List ExtSig) (ps : List Id) :
    linkX { R with interps := is } r L qs ns Bs Rs xs ps = linkX R r L qs ns Bs Rs xs ps := by
  unfold linkX ownSetVars setElTy ownClasses looseFns ownAnswersB builderSigs queryStruct
  simp only [queryResp_interps, ctx_interps, refinements_interps, linkProgram_interps, noAnswerB_interps, dispOwnB_interps,
    constX_interps, refAppX_interps, partInvs_interps]

theorem undefdFns_interps :
    undefdFns { R with interps := is } r L = undefdFns R r L := by
  simp only [undefdFns, noAnswerB_interps]

theorem quotVs_interps (qs : List ClassSig) (Bs : List BuiltSig) :
    quotVs { R with interps := is } r L qs Bs = quotVs R r L qs Bs := by
  unfold quotVs
  simp only [linkProgram_interps, undefdFns_interps, queryResp_interps]

theorem linkVs_interps (qs ns : List ClassSig) (Bs : List BuiltSig) (Rs : List RepFn) :
    linkVs { R with interps := is } r L qs ns Bs Rs = linkVs R r L qs ns Bs Rs := by
  unfold linkVs
  rw [quotVs_interps]

theorem readClass_interps (W : List Id) :
    readClass { R with interps := is } r L Q es W = readClass R r L Q es W := by
  funext g sd
  unfold readClass
  simp only [classAt_interps]
  rfl

theorem quotLamReads_interps :
    quotLamReads { R with interps := is } r L Q es = quotLamReads R r L Q es := by
  have h1 : ∀ W, paramRead { R with interps := is } r L Q es W = paramRead R r L Q es W := fun W => by
    funext calls x k i
    simp only [paramRead, readClass_interps]
  have h2 : argKindOk { R with interps := is } L es = argKindOk R L es := by
    let _ : ByResults := ⟨false, [], []⟩
    funext t k
    have ha : L.dTy { R with interps := is } = L.dTy R := rfl
    have hb : L.instTargs { R with interps := is } = L.instTargs R := rfl
    unfold argKindOk
    rw [ha, hb, typedInsts_interps, sig_interps]
    unfold cmpSorts
    rw [cmpDecls_interps]
  have h6 : readNamed ({ R with interps := is } : InputRead).program = readNamed R.program :=
    readNamed_congr fun _ => rfl
  have h7 : ∀ T b, readTerm ({ R with interps := is } : InputRead).program T b = readTerm R.program T b := fun _ _ => rfl
  have h3 : lamReadsOf { R with interps := is } r L Q es = lamReadsOf R r L Q es := by
    funext q h ps b Γ X
    have ha : L.dTy { R with interps := is } = L.dTy R := rfl
    have h5 : ∀ W, capReads { R with interps := is } r L Q es W = capReads R r L Q es W := fun W => by
      funext calls Γ xs n
      simp only [capReads, h1]
    unfold lamReadsOf
    simp only [ha, h1, h5, h2, h6, h7, sig_interps, runsB_interps, typedInsts_interps, flatInsts_interps, adtsCmpT_interps]
  have h4 : quotLiftOk { R with interps := is } r L es = quotLiftOk R r L es := quotLiftOk_interps R is r L es
  have h8 : passedCaps { R with interps := is } L = passedCaps R L := by
    funext c
    simp only [passedCaps, ctx_interps, sig_interps]
    rfl
  unfold quotLamReads quotLamReadsL quotLamReadsF
  simp only [quotClasses_interps, h3, h4, h8, ctx_interps, sig_interps]

theorem quotBuilts_interps :
    quotBuilts { R with interps := is } r L Q es = quotBuilts R r L Q es := by
  have h1 : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
  have h2 : ∀ W, readClass { R with interps := is } r L Q es W = readClass R r L Q es W := 
    readClass_interps R is r L Q es
  have hl : lowPath { R with interps := is } L = lowPath R L := by
    funext i fs
    induction fs generalizing i with
    | nil => rfl
    | cons f fs ih => simp only [lowPath, ih]; rfl
  have h3 : ∀ W, builtReads { R with interps := is } r L Q es W = builtReads R r L Q es W := fun W => by
    funext S' Γ body xs ks calls
    simp only [builtReads, h2, hl]
  have h4 : ({ R with interps := is } : InputRead).reached = R.reached := by
    simp only [InputRead.reached, final_interps]
  have h6 : readNamed ({ R with interps := is } : InputRead).program = readNamed R.program :=
    readNamed_congr fun _ => rfl
  have h5 : ∀ W, builtAt { R with interps := is } r L Q es W = builtAt R r L Q es W := fun W => by
    funext g
    unfold builtAt cmpSorts
    simp only [sig_interps, h3, h4, h6, cmpDecls_interps, quotInsts_interps, typedInsts_interps]
    rfl
  simp only [quotBuilts, h1, h5, typedInsts_interps, classAt_interps, flatInsts_interps]

theorem repFns_interps (pc : Bool) : repFns { R with interps := is } r L Q es pc = repFns R r L Q es pc := by
  have h1 : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
  have h2 : ∀ W, readClass { R with interps := is } r L Q es W = readClass R r L Q es W :=
    readClass_interps R is r L Q es
  have h3 : ∀ W Rs, repReads { R with interps := is } r L Q es W Rs = repReads R r L Q es W Rs := fun W Rs => by
    funext S' Γ xs p
    unfold repReads
    simp only [h2]
  have h4 : ({ R with interps := is } : InputRead).reached = R.reached := by
    simp only [InputRead.reached, final_interps]
  have h5 : ({ R with interps := is } : InputRead).instsReached = R.instsReached := by
    simp only [InputRead.instsReached, final_interps]
    rfl
  have h6 : readNamed ({ R with interps := is } : InputRead).program = readNamed R.program :=
    readNamed_congr fun _ => rfl
  have h7 : ∀ W Rs, repPieceB { R with interps := is } r L Q es W Rs = repPieceB R r L Q es W Rs := fun W Rs => by
    funext S' xs ys ks p p' k
    unfold repPieceB
    simp only [h3, h6]
    rfl
  have h8 : ∀ W Rs, repFnB { R with interps := is } r L Q es W pc Rs = repFnB R r L Q es W pc Rs := fun W Rs => by
    funext e
    unfold repFnB cmpSorts
    simp only [sig_interps, h4, h5, h7, cmpDecls_interps, quotInsts_interps, typedInsts_interps, classAt_interps,
      linkProgram_interps, noAnswerB_interps]
    rfl
  have h9 : ∀ W, repFnCands { R with interps := is } r L Q es W = repFnCands R r L Q es W := fun W => by
    unfold repFnCands
    simp only [classAt_interps, noAnswerB_interps]
  unfold repFns
  simp only [h1, h8, h9, typedInsts_interps, flatInsts_interps]

theorem appPartsX_interps : appPartsX { R with interps := is } r L Q es = appPartsX R r L Q es := by
  have h1 : appDisps { R with interps := is } r L = appDisps R r L := by
    unfold appDisps
    simp only [sig_interps, clsDisp_interps]
  have h2 : instInvs { R with interps := is } r L es = instInvs R r L es := by
    unfold instInvs funTargs
    simp only [invInstOk_interps, sig_interps]
    rfl
  unfold appPartsX
  simp only [h1, h2, quotClasses_interps]
  rfl

theorem elemPartsX_interps : elemPartsX { R with interps := is } r L Q es = elemPartsX R r L Q es := by
  have h1 : appDisps { R with interps := is } r L = appDisps R r L := by
    unfold appDisps
    simp only [sig_interps, clsDisp_interps]
  have h2 : elemInvs { R with interps := is } r L es = elemInvs R r L es := by
    unfold elemInvs instInvs funTargs
    simp only [invInstOk_interps, sig_interps, ctx_interps]
    rfl
  unfold elemPartsX
  simp only [h1, h2, quotClasses_interps, partVars_interps]
  rfl

theorem symLows_interps : symLows { R with interps := is } r L Q es = symLows R r L Q es := by
  have h : symVars { R with interps := is } r L = symVars R r L := by
    unfold symVars
    simp only [ctx_interps]
    rfl
  have h' : eqLowK { R with interps := is } L es = eqLowK R L es := by funext k; simp only [eqLowK, sig_interps]
  have h1 : ∀ W qs U, nestOkB { R with interps := is } r L Q es W qs U = nestOkB R r L Q es W qs U := by
    intro W qs U; funext s
    have h2 : nestInstB { R with interps := is } r L = nestInstB R r L := rfl
    simp only [nestOkB, classInst, typedInsts_interps, classAt_interps, h2]
    rfl
  have h2 : ∀ W qs n U, nestInsts { R with interps := is } r L Q es W qs n U = nestInsts R r L Q es W qs n U := by
    intro W qs n
    induction n with
    | zero => intro U; rfl
    | succ n ih => intro U; simp only [nestInsts, h1, ih]
  have h3 : ∀ W s, flatInstB { R with interps := is } r L W s = flatInstB R r L W s := fun _ _ => rfl
  have h4 : L.instTargs { R with interps := is } = L.instTargs R := rfl
  have h5 : classTys { R with interps := is } r L Q es = classTys R r L Q es := by
    unfold classTys
    simp only [h1, h2, h3, h4, quotClasses_interps, typedInsts_interps, flatInsts_interps, quotInsts_interps]
  have h6 : ctorLows { R with interps := is } r L Q es = ctorLows R r L Q es := by
    unfold ctorLows
    simp only [h2, h4, quotClasses_interps, typedInsts_interps, flatInsts_interps, quotInsts_interps]
    rfl
  unfold symLows classCalls
  rw [h, h', h5, h6]

theorem symX_interps : symX { R with interps := is } r L Q es = symX R r L Q es := by
  unfold symX
  rw [symLows_interps]

theorem symElemsX_interps : symElemsX { R with interps := is } r L Q es = symElemsX R r L Q es := by
  have h : elemInvs { R with interps := is } r L es = elemInvs R r L es := by
    unfold elemInvs instInvs funTargs
    simp only [invInstOk_interps, sig_interps, ctx_interps]
    rfl
  unfold symElemsX
  simp only [h, quotClasses_interps, symLows_interps]
  rfl

theorem calledX_interps (L : Link) :
    calledX { R with interps := is } r L Q es = calledX R r L Q es := by
  unfold calledX
  rw [quotClasses_interps]

theorem calledV_interps (L : Link) :
    calledV { R with interps := is } r L Q es = calledV R r L Q es := by
  unfold calledV
  rw [quotClasses_interps]

theorem quotCheck_interps [ByResults] (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm)) {K : Option LamCheck}
    (hK : LamCheck.Interps K) :
    quotCheck { R with interps := is } r L Q es X V K = quotCheck R r L Q es X V K := by
  unfold quotCheck lamReadsX
  rw [appPartsX_interps, elemPartsX_interps, symX_interps, symElemsX_interps, calledX_interps, calledV_interps, quotClasses_interps]
  have hxq : (fun k => quotXq ({ R with interps := is } : InputRead).program es.contains L.srt k ||
      fnXq { R with interps := is } L k) = fun k => quotXq R.program es.contains L.srt k || fnXq R L k := rfl
  rw [hxq, linkQuants_interps, quotLinkCheck_interps, quotPairs_interps, firstOrderCheck_interps, invPartsCheck_interps, quotTypesCheck_interps, typFnsQuotCheck_interps,
    quotLamTab_interps, quotLamReads_interps, varX_interps, atomX_interps, quotLamEqX_interps, predTot_interps,
    queryRulesCheck_interps, funTysOk_interps,
    codedLamsB_interps hK]

end

end Inox.Certify
