/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Lambdas
public import Inox.Bridge.FailBody
public import Inox.Joined.AppResults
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
# The failures of the applications of codes

Where the query applies the codes of function values by a function `h`, the certificate has a
function `f` that says where these applications have no value, and the graph of the link answers it
so (`Link.nf`, `Inox.Joined.NoAnswer`): `f` is false exactly where the call of `h` has a value
(`failPair_eval`), for function values of any parameters and result. The clauses `codeFailClauses`
say it of the query:

- a call of `h` that has a value where a condition holds doesn't fail there (`calledClauses`);
- an application of the code of a lambda fails exactly where the body of the lambda does
  (`LamCode.FailsIn`), and has the value of the body where it doesn't fail (`lamClauses`);
- an application that doesn't fail has a value, which is one of the type of the result
  (`failTerms`, for `Inox.Joined.typedAppsX`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.TypedTerms Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-! ## The functions of the failures -/

/-- The call of the function `s` of the query at the terms `us`. -/
def callT (D : List Data) (s : Sig) (us : List SmtTerm) : SmtTerm :=
  spine (.UConst (nm s.name) (s.toDef D).ty) us

/-- The functions of the query that say where the applications of codes fail, each with the function
that applies these codes. -/
def failPairsOf (S : List Sig) (nf : List (Id × Id)) : List (Sig × Sig) :=
  nf.filterMap fun p =>
    match S.find? (·.name == p.1), S.find? (·.name == p.2) with
    | some sf, some sh =>
      if !sf.prop && !sh.prop && !sh.app && tyBeq sf.ret .BooleanType &&
          tysBeq (sf.params.map Prod.snd) (sh.params.map Prod.snd) then some (sf, sh) else none
    | _, _ => none

/-- What the graph gives of a pair of `failPairsOf`. -/
structure FailPair (G : Graph) (S : List Sig) (p : Sig × Sig) : Prop where
  memF : p.1 ∈ S
  memH : p.2 ∈ S
  propF : p.1.prop = false
  propH : p.2.prop = false
  appH : p.2.app = false
  ret : p.1.ret = .BooleanType
  tys : p.1.params.map Prod.snd = p.2.params.map Prod.snd
  fails : NoAnswer G p.1.name p.2.name

theorem failPairsOf_ok {G : Graph} {S : List Sig} {nf : List (Id × Id)}
    (h : ∀ p ∈ nf, NoAnswer G p.1 p.2) : ∀ p ∈ failPairsOf S nf, FailPair G S p := by
  intro p hp
  obtain ⟨⟨f, g⟩, hm, he⟩ := List.mem_filterMap.mp hp
  simp only at he
  split at he
  · next sf sh hf hg =>
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      have hnf := List.find?_some hf
      have hng := List.find?_some hg
      simp only [beq_iff_eq] at hnf hng
      refine ⟨List.mem_of_find?_eq_some hf, List.mem_of_find?_eq_some hg, h1, h2, h3,
        tyBeq_eq _ _ h4, tysBeq_eq _ _ h5, by rw [hnf, hng]; exact h _ hm⟩
    · cases he
  · cases he

section Pairs
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- **The function of the failures of the applications of codes is false exactly where the
application has a value**, at terms of any values of the types of the parameters. -/
theorem failPair_eval {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M) {p : Sig × Sig}
    (h : FailPair G S p) {us : List SmtTerm} {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs (p.2.params.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D)) :
    FalseIff M (callT D p.1 us) (∃ n v, SRes G O P n p.2 vs v) := by
  obtain ⟨gg, ff, hgg, hff, ha⟩ := h.fails
  obtain ⟨b, hb, hbi⟩ := ha vs
  refine ⟨b, ?_, ?_⟩
  · rw [callT, eval_spine _ _ _ rfl, hus]
    refine (hC 1).1 p.1 h.memF h.propF [] vs (.BoolV b) (by rw [h.tys]; exact hvs) ?_
    rw [Inox.Bridge.fcall_graph hff (by decide)]
    exact hb
  · have hb' : b = false ↔ ∃ a, gg vs = .Ok a := by
      cases b with
      | true => simpa using hbi
      | false => simpa using hbi
    refine hb'.trans ⟨fun ⟨a, ha⟩ => ⟨1, a, .inl ⟨h.propH, ?_⟩⟩, fun ⟨n, v, hr⟩ => ⟨v, ?_⟩⟩
    · rw [Inox.Bridge.fcall_graph hgg (by decide)]
      exact ha
    · rcases hr with ⟨-, hr⟩ | ⟨hA, -⟩
      · by_cases hn : n ≤ 0
        · rw [fcall_zero hn] at hr; cases hr
        · rwa [Inox.Bridge.fcall_graph hgg hn] at hr
      · rw [h.appH] at hA; cases hA

/-- A call that has a value doesn't fail. -/
theorem failPair_called (hS : SigOk D S) {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M)
    {p : Sig × Sig} (h : FailPair G S p) {us : List SmtTerm}
    (hc : Called G O P D S M (callT D p.2 us)) :
    __smtx_model_eval M (callT D p.1 us) = .Boolean false := by
  obtain ⟨s', hs', us', vs', hl, hus', hvs', n, a, hres⟩ := hc
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [callT, smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss : p.2 = s' := sig_eq_of_name hS.nodup h.memH hs' (nm_inj (uconst_inj hhead))
  subst hss hargs
  obtain ⟨b, hb, hbi⟩ := failPair_eval hC h hvs' hus'
  rw [hb, hbi.mpr ⟨n, a, hres⟩]

/-- A call that doesn't fail has a value. -/
theorem called_of_failPair {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M)
    {p : Sig × Sig} (h : FailPair G S p) {us : List SmtTerm} {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs (p.2.params.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D))
    (hf : __smtx_model_eval M (callT D p.1 us) ≠ .Boolean true) :
    Called G O P D S M (callT D p.2 us) := by
  obtain ⟨b, hb, hbi⟩ := failPair_eval hC h hvs hus
  obtain ⟨n, a, hr⟩ := hbi.mp (by cases b <;> simp_all)
  exact ⟨p.2, h.memH, us, vs, rfl, hus, hvs, n, a, hr⟩

end Pairs

/-! ## The conditions -/

section Args
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem not_true_of_bool (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {g : SmtTerm}
    (hb : __smtx_typeof g = .Bool) :
    __smtx_model_eval M (.not g) = .Boolean true ∨ __smtx_model_eval M g = .Boolean true := by
  obtain ⟨b, hb⟩ := Inox.Extend.eval_bool hty hw hb
  cases b with
  | true => exact .inr hb
  | false => exact .inl (by simp only [__smtx_model_eval, hb]; rfl)

end Args

/-! ## The clauses -/

/-- The clause `c` under the conditions `A`, where it is one. -/
def condClause (A : List SmtTerm) (c : SmtTerm) : List SmtTerm :=
  if __smtx_typeof (orAll A c) = .Bool then [orAll A c] else []

theorem condClause_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {A : List SmtTerm}
    {c : SmtTerm} (h : (∃ g ∈ A, __smtx_model_eval M g = .Boolean true) ∨
      __smtx_model_eval M c = .Boolean true) :
    ∀ d ∈ condClause A c, __smtx_model_eval M d = .Boolean true := by
  intro d hd
  unfold condClause at hd
  split at hd
  · next ht => rw [List.mem_singleton.mp hd]; exact orAll_true hty hw ht h
  · cases hd

/-- The calls of `J` that apply codes don't fail where their guards hold. -/
def calledClauses (D : List Data) (ps : List (Sig × Sig)) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  J.flatMap fun j => ps.flatMap fun p =>
    if j.2 = callT D p.2 (smtArgs j.2) ∧ __smtx_typeof j.1 = .Bool then
      condClause [.not j.1] (.not (callT D p.1 (smtArgs j.2))) else []

/-- The arguments that the terms `ts` have the function `sf` of. -/
def failArgsIn (D : List Data) (ts : List SmtTerm) (sf : Sig) : List (List SmtTerm) :=
  (ts.filterMap fun t => if t = callT D sf (smtArgs t) then some (smtArgs t) else none).eraseDups

/-- The arguments `as`, and each where one of the terms `zs` is the function value: a script may say
what the application of a lambda is only where another term is known to be the lambda. -/
def withCodes (zs : List SmtTerm) (as : List (List SmtTerm)) : List (List SmtTerm) :=
  (as ++ as.flatMap fun us => zs.map fun z => z :: us.tail).eraseDups

/-- The applications of codes that the terms `ts` say the failures of, and those of the codes `zs` to
the same arguments, which have values unless they fail. -/
def failTerms (D : List Data) (V : ValSig) (ps : List (Sig × Sig)) (zs ts : List SmtTerm) :
    List AppTerm :=
  ps.flatMap fun p => (withCodes zs (failArgsIn D ts p.1)).filterMap fun us =>
    match us, valArgs V.vals (p.2.params.map Prod.snd) us with
    | z :: us, some A => some ⟨callT D p.2 (z :: us), p.2, z, us, callT D p.1 (z :: us) :: A⟩
    | _, _ => none

/-- The term of whether the call of the function `g` at the terms `ts` has no value: that of the
functions `ps` for the applications of codes, and `call` for the others. -/
def codeCall (D : List Data) (ps : List (Sig × Sig)) (call : Id → List SmtTerm → Option SmtTerm)
    (g : Id) (ts : List SmtTerm) : Option SmtTerm :=
  match ps.find? (·.2.name == g) with
  | some p => some (callT D p.1 ts)
  | none => call g ts

/-- The functions of the query that have a value everywhere: those of the failures of the
applications of codes, the typing symbols, which take one argument, and the constants of the codes of
the uninterpreted functions of the input. -/
def totalFns (S : List Sig) (L : Link) : List Id :=
  (L.nf.map Prod.fst ++ (L.tys.map (·.1)).filter fun g =>
    S.all fun s => s.name != g || s.params.length == 1) ++
  ((L.υ.filter fun p => (L.ψ.lookup p.1).isSome).map Prod.snd).filter fun c =>
    S.all fun s => s.name != c || s.params.isEmpty

/-- The term of whether the call of the function `g` at the terms `ts` has no value: it always has one
for the functions `fs`, and `call` says it for the others. -/
def totalCall (fs : List Id) (call : Id → List SmtTerm → Option SmtTerm) (g : Id)
    (ts : List SmtTerm) : Option SmtTerm :=
  if g ∈ fs then some (.Boolean false) else call g ts

/-- The conditions under which the lambda of `q` isn't the one of the code `u`. -/
def notLam (q : LamCode) (u : SmtTerm) : List SmtTerm :=
  (if q.guard = .Boolean true then [] else [.not q.guard]) ++
    (if u = q.code then [] else [.not (.eq u q.code)])

/-- The lambda of `q` is one that the clauses of the applications by `s` are about, at the terms
`u :: us`. -/
def lamAtB (D : List Data) (S : List Sig) (s : Sig) (q : LamCode) (u : SmtTerm) (us : List SmtTerm) :
    Bool :=
  decide ((sigOf q.eq).name = s.name) && decide (u = q.code ∨ __smtx_typeof (.eq u q.code) = .Bool) &&
    lamCodeB D S q && valueSortB q.code &&
    decide (q.guard = .Boolean true ∨ __smtx_typeof q.guard = .Bool) &&
    paramsB q.eq.params (q.code :: us)

/-- What the applications of the codes of the lambdas `run` and `fail` are, at the arguments that the
terms `ts` have the functions `ps` of (`withCodes`): those of `run` have the value of the body unless they fail,
and those of `fail` fail exactly where the body does, unless one of the conditions holds that `args`
gives for the arguments of a function, of these types. -/
def lamClauses (D : List Data) (S : List Sig) (V : ValSig) (ps : List (Sig × Sig))
    (call : Id → List SmtTerm → Option SmtTerm)
    (args : Id → List Ty → List SmtTerm → List (List SmtTerm))
    (run fail : List LamCode) (ts : List SmtTerm) : List SmtTerm :=
  ps.flatMap fun p => (withCodes ((run ++ fail).map (·.code)) (failArgsIn D ts p.1)).flatMap fun us =>
    match us, valArgs V.vals (p.2.params.map Prod.snd) us with
    | u :: us, some A =>
      ((run.filter fun q => lamAtB D S p.2 q u us && noBinder (q.bodyT D S)).flatMap fun q =>
        condClause (callT D p.1 (u :: us) :: notLam q u ++ A)
          (.eq (callT D p.2 (u :: us)) (substSmt (q.subst D us) (q.bodyT D S)))) ++
      (fail.filter fun q => lamAtB D S p.2 q u us).flatMap fun q =>
        match failT D S call (failApp D S (q.lamPars ++ q.ctx))
            (q.lamPars ++ q.ctx) (bodyOf q.eq) with
        | some ft => if noBinder ft then
            (args p.2.name (q.lamPars.map Prod.snd) us).flatMap fun B =>
              condClause (notLam q u ++ (A ++ B))
                (.eq (callT D p.1 (u :: us)) (substSmt (q.subst D us) ft))
          else []
        | none => []
    | _, _ => []

/-! ## Their soundness -/

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem calledClauses_ok (hty : LogosTyping) (hS : SigOk D S) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, FailPair G S p)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    ∀ c ∈ calledClauses D ps J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next h =>
  refine condClause_ok hty hw ?_ c hc
  rcases not_true_of_bool hty hw h.2 with hg | hg
  · exact .inl ⟨_, List.mem_singleton_self _, hg⟩
  · have hcl := hJ j hj hg
    rw [h.1] at hcl
    refine .inr ?_
    simp only [__smtx_model_eval, failPair_called hS hC (hps p hp) hcl]
    rfl

theorem failTerms_ok {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M) {V : ValSig}
    (hvals : ValsOk D M V.vals) {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, FailPair G S p)
    {zs ts : List SmtTerm} :
    AppTermsOk G O P D S M (failTerms D V ps zs ts) := by
  intro a ha
  obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨us, -, ha⟩ := List.mem_filterMap.mp ha
  split at ha
  swap
  · cases ha
  next z us A hA =>
  cases ha
  refine ⟨(hps p hp).memH, rfl, ?_⟩
  by_cases hf : __smtx_model_eval M (callT D p.1 (z :: us)) = .Boolean true
  · exact .inl ⟨_, List.mem_cons_self, hf⟩
  rcases valArgs_ok hvals hA with ⟨g, hg, h⟩ | ⟨vs, hvs, hus⟩
  · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h⟩
  · exact .inr (called_of_failPair hC (hps p hp) hvs hus hf)

/-- `codeCall` gives the terms of the failures of the calls. -/
theorem codeCall_spec (hS : SigOk D S) {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, FailPair G S p)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) :
    CallSpec G O P D S (codeCall D ps call) := by
  intro s hs M hw hC vs ts hvs hts tenv t ht
  unfold codeCall at ht
  split at ht
  swap
  · exact hcall s hs hw hC vs ts hvs hts tenv ht
  next p hp =>
  cases ht
  have hpm := hps p (List.mem_of_find?_eq_some hp)
  have hn := List.find?_some hp
  simp only [beq_iff_eq] at hn
  cases sig_eq_of_name hS.nodup hs hpm.memH hn.symm
  refine falseIff_congr (failPair_eval hC hpm hvs hts) ?_
  obtain ⟨gg, -, hgg, -⟩ := hpm.fails
  have hfc : ∀ n v tenv, fcall G O P n p.2.name [] tenv vs = .Ok v ↔ ¬ n ≤ 0 ∧ gg vs = .Ok v := by
    intro n v tenv
    by_cases hn : n ≤ 0
    · rw [fcall_zero hn]; simp [hn]
    · rw [Inox.Bridge.fcall_graph hgg hn]; simp [hn]
  constructor
  · rintro ⟨n, v, ⟨-, h⟩ | ⟨hA, -⟩⟩
    · exact ⟨n, v, (hfc n v tenv).mpr ((hfc n v []).mp h)⟩
    · rw [hpm.appH] at hA; cases hA
  · rintro ⟨n, v, h⟩
    exact ⟨n, v, .inl ⟨hpm.propH, (hfc n v []).mpr ((hfc n v tenv).mp h)⟩⟩

/-- The graph gives a value to the calls of the function `g` of `S`. -/
def Answers (G : Graph) (S : List Sig) (g : Id) : Prop :=
  ∀ s ∈ S, s.name = g → ∃ gg, G g = some gg ∧
    ∀ vs : List Value, vs.length = s.params.length → ∃ v, gg vs = .Ok v

/-- `totalCall` gives the terms of the failures of the calls. -/
theorem totalCall_spec {fs : List Id} (hfs : ∀ g ∈ fs, Answers G S g)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) :
    CallSpec G O P D S (totalCall fs call) := by
  intro s hs M hw hC vs ts hvs hts tenv t ht
  unfold totalCall at ht
  split at ht
  swap
  · exact hcall s hs hw hC vs ts hvs hts tenv ht
  next hg =>
  cases ht
  obtain ⟨gg, hgg, hok⟩ := hfs _ hg s hs rfl
  obtain ⟨v, hv⟩ := hok vs (by simpa using hvs.length_eq)
  exact ⟨false, rfl, fun _ => ⟨1, v, by rw [Inox.Bridge.fcall_graph hgg (by decide)]; exact hv⟩,
    fun _ => rfl⟩

/-- The functions of `totalFns` have a value everywhere in the graph of the link. -/
theorem totalFns_answer {L : Link} (hnf : ∀ p ∈ L.nf, NoAnswer G p.1 p.2)
    (hυ : ∀ f c g, (f, c) ∈ L.υ → L.ψ.lookup f = some g → ∃ gc v, G c = some gc ∧ gc [] = .Ok v)
    {Ps : Program}
    {K : CMap} {C : Ty → Inox.Lowered.Codes} {opn : Id → Inox.Joined.Mng} (hG : Inox.Rules.TysGraph opn G D O Ps K C L.tys) :
    ∀ g ∈ totalFns S L, Answers G S g := by
  intro g hg s hs hsg
  rcases List.mem_append.mp hg with hg | hg
  swap
  · obtain ⟨hg, hl⟩ := List.mem_filter.mp hg
    obtain ⟨⟨f, c⟩, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hp, hf⟩ := List.mem_filter.mp hp
    obtain ⟨g, hf⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨gc, v, hgc, hv⟩ := hυ f c g hp hf
    have h0 : s.params = [] := by
      have := List.all_eq_true.mp hl s hs
      simpa [hsg] using this
    refine ⟨gc, hgc, fun vs hvs => ⟨v, ?_⟩⟩
    rw [h0] at hvs
    rw [List.length_eq_zero_iff.mp hvs]
    exact hv
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨gg, ff, -, hff, h⟩ := hnf p hp
    exact ⟨ff, hff, fun vs _ => let ⟨b, hb, _⟩ := h vs; ⟨_, hb⟩⟩
  · obtain ⟨hg, hl⟩ := List.mem_filter.mp hg
    have h1 : s.params.length = 1 := by
      have := List.all_eq_true.mp hl s hs
      simpa [hsg] using this
    obtain ⟨⟨g', k, T⟩, hf⟩ : ∃ e, L.tys.find? (·.1 == g) = some e := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨e, he, by simp⟩)
    refine ⟨_, hG g g' k T hf, fun vs hvs => ?_⟩
    rw [h1] at hvs
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hvs
    exact ⟨_, rfl⟩

end Sound

/-! ## The failures of the applications of the code of a lambda -/

/-- **The failures of the applications of the code of a lambda.** Under the guard of `q`, the
dispatcher of the lambda, a function that applies codes, has a value at the code of `q` and arguments
of the types of the parameters exactly where the body has one, in an environment of the lambda, for the
arguments of the dispatcher that `Q` accepts. -/
def _root_.Inox.Rules.LamCode.FailsIn [FunTyping] (Q : Id → List Value → Prop) (G : Graph) (O : Oracle)
    (P : Program) (D : List Data) (S : List Sig) (q : LamCode) (M : SmtModel) : Prop :=
  __smtx_model_eval M q.guard = SmtValue.Boolean true →
    ∃ tys vars, q.EnvOk D M tys vars ∧ ∀ c C xs s, LamHead D S q c C xs s → s.prop = false →
      ∀ f ws, HasV D f C → trV D f = __smtx_model_eval M q.code →
        List.Forall₂ (fun u p => HasV D u p.2) ws xs → Q s.name ws → ∃ ws' bs, ArgsAs D xs ws ws' bs ∧
        ((∃ n a, SRes G O P n s (f :: ws) a) ↔
          Val G O P (.Env tys (append_env bs vars)) (bodyOf q.eq))

section Lam
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The term of the failure of the body of the lambda of `q`, with the terms of its constants in
place, is false exactly where the application of the code has a value. -/
theorem lamCode_failsIn (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {q : LamCode} {c : Id} {C : Ty} {xs : List (Id × Ty)} {s : Sig}
    (hh : LamHead D S q c C xs s) (hp : s.prop = false) {Q : Id → List Value → Prop}
    (hq : q.FailsIn Q G O P D S M)
    (hg : __smtx_model_eval M q.guard = SmtValue.Boolean true) {us : List SmtTerm}
    (hpar : paramsB q.eq.params (q.code :: us) = true)
    {f : Value} (hf : HasV D f C) (hfc : trV D f = __smtx_model_eval M q.code)
    {ws : List Value} (hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs) (hQ : Q s.name ws)
    (hus : us.map (__smtx_model_eval M) = ws.map (trV D))
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) {ft : SmtTerm}
    (hft : failT D S call (failApp D S (xs ++ q.ctx)) (xs ++ q.ctx) (bodyOf q.eq) = some ft)
    (hnb : noBinder ft = true) :
    FalseIff M (substSmt (q.subst D us) ft) (∃ n a, SRes G O P n s (f :: ws) a) := by
  obtain ⟨tys, vars, hE, hf0⟩ := hq hg
  obtain ⟨ws', bs, hw', hiff⟩ := hf0 c C xs s hh hp f ws hf hfc hxs hQ
  obtain ⟨M', hwf', hC', hV', hsub⟩ :=
    lam_model (G := G) (O := O) (P := P) hty hS hh hw hE hf hfc hw'.ty (hus.trans hw'.same.symm) hpar
  have hEb := envTy_bounds hE.ty hw'.ty hw'.bind
  have htot : ∀ x T, (xs ++ q.ctx).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hw'.ty x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hw'.bind h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hw'.bind h2]
      obtain ⟨v, hv, -⟩ := hE.val x T hx
      exact ⟨v, hv⟩
  have hCM := fun m => hC' m (hC m)
  obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hh.body hEb htot hwf' hCM (hV' bs hw'.bind)
    (failApp_spec hCM hEb (hV' bs hw'.bind) htot) hft
  exact ⟨b', by rw [hsub _ hnb, hb'], hbf.trans hiff.symm⟩

/-- What the conditions of `notLam` leave: the lambda of `q` is the one of the code `u`. -/
theorem notLam_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {q : LamCode} {u : SmtTerm}
    (hgb : q.guard = .Boolean true ∨ __smtx_typeof q.guard = .Bool)
    (hv : valueSortB q.code = true) (hu : u = q.code ∨ __smtx_typeof (.eq u q.code) = .Bool) :
    (∃ g ∈ notLam q u, __smtx_model_eval M g = .Boolean true) ∨
      __smtx_model_eval M q.guard = .Boolean true ∧
        __smtx_model_eval M u = __smtx_model_eval M q.code := by
  have h1 : (∃ g ∈ notLam q u, __smtx_model_eval M g = .Boolean true) ∨
      __smtx_model_eval M q.guard = .Boolean true := by
    by_cases hg : q.guard = .Boolean true
    · exact .inr (by rw [hg]; simp [__smtx_model_eval])
    · exact (not_true_of_bool hty hw (hgb.resolve_left hg)).imp_left fun h =>
        ⟨_, List.mem_append_left _ (by rw [ite_eq_right hg]; exact List.mem_singleton_self _), h⟩
  rcases h1 with h1 | h1
  · exact .inl h1
  by_cases hc : u = q.code
  · exact .inr ⟨h1, by rw [hc]⟩
  rcases not_true_of_bool hty hw (hu.resolve_left hc) with h | h
  · exact .inl ⟨_, List.mem_append_right _ (by rw [ite_eq_right hc]; exact List.mem_singleton_self _), h⟩
  · exact .inr ⟨h1, eval_eq_true_eq h (ne_regLan_of_valueSortB hty hw hv)⟩

/-- What `lamAtB` and `notLam` say where their conditions don't hold: the lambda of `q` is the one of
the code `u`, which the function `s` applies. -/
theorem lamAt_spec (hty : LogosTyping) (hD : dataCheck D = true) (hS : SigOk D S) {M : SmtModel}
    (hw : model_wf M) {s : Sig} (hs : s ∈ S) {q : LamCode} {u : SmtTerm} {us : List SmtTerm}
    (h : lamAtB D S s q u us = true) :
    (∃ g ∈ notLam q u, __smtx_model_eval M g = .Boolean true) ∨
      paramsB q.eq.params (q.code :: us) = true ∧ __smtx_model_eval M q.guard = .Boolean true ∧
        __smtx_model_eval M u = __smtx_model_eval M q.code ∧
        ∃ c C, LamHead D S q c C q.lamPars s := by
  simp only [lamAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hu⟩, hc⟩, hv⟩, hg⟩, hpar⟩ := h
  obtain ⟨c, C, xs, s', hh⟩ := lamHead_of_lamCodeB (dataOk_of_check hD) (foData_of_check hD) hc
  cases sig_eq_of_name hS.nodup hh.mem hs (hh.name.trans hn)
  have hxs : xs = q.lamPars := by rw [LamCode.lamPars, hh.params]; rfl
  exact (notLam_ok hty hw hg hv hu).imp_right fun ⟨h1, h2⟩ => ⟨hpar, h1, h2, c, C, hxs ▸ hh⟩

theorem lamClauses_ok (hO : O.Sound) (hty : LogosTyping) (hD : dataCheck D = true)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {V : ValSig} (hvals : ValsOk D M V.vals)
    {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, FailPair G S p)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {run fail : List LamCode} (hrun : ∀ q ∈ run, q.Runs G O P D S M)
    {Q : Id → List Value → Prop} (hfail : ∀ q ∈ fail, q.FailsIn Q G O P D S M)
    {args : Id → List Ty → List SmtTerm → List (List SmtTerm)}
    (hQ : ∀ h As us ws B, B ∈ args h As us → List.Forall₂ (HasV D) ws As →
      us.map (__smtx_model_eval M) = ws.map (trV D) →
      (∃ g ∈ B, __smtx_model_eval M g = .Boolean true) ∨ ∃ ws', List.Forall₂ (HasV D) ws' As ∧
        us.map (__smtx_model_eval M) = ws'.map (trV D) ∧ Q h ws') {ts : List SmtTerm} :
    ∀ c ∈ lamClauses D S V ps call args run fail ts, __smtx_model_eval M c = .Boolean true := by
  intro d hd
  obtain ⟨p, hp, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨us, -, hd⟩ := List.mem_flatMap.mp hd
  have hpp := hps p hp
  split at hd
  swap
  · cases hd
  next u us A hA =>
  have hargs := valArgs_ok hvals hA
  have hfst : ∀ (q : LamCode) (us' : List SmtTerm), __smtx_model_eval M u = __smtx_model_eval M q.code →
      ∀ s : Sig, __smtx_model_eval M (callT D s (u :: us')) =
        __smtx_model_eval M (callT D s (q.code :: us')) := fun q us' he s => by
    rw [callT, callT, eval_spine _ _ _ rfl, eval_spine _ _ _ rfl]
    simp only [List.map_cons, he]
  rcases List.mem_append.mp hd with hd | hd
  · -- the value of an application that doesn't fail
    obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨hq, hat⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true] at hat
    refine condClause_ok hty hw ?_ d hd
    by_cases hf : __smtx_model_eval M (callT D p.1 (u :: us)) = .Boolean true
    · exact .inl ⟨_, List.mem_cons_self, hf⟩
    rcases lamAt_spec hty hD hS hw hpp.memH hat.1 with ⟨g, hg, h⟩ | ⟨hpar, hg, hu, c, C, hh⟩
    · exact .inl ⟨g, List.mem_cons_of_mem _ (List.mem_append_left _ hg), h⟩
    rcases hargs with ⟨g, hg, h⟩ | ⟨vs, hvs, hus⟩
    · exact .inl ⟨g, List.mem_cons_of_mem _ (List.mem_append_right _ hg), h⟩
    have hcl := called_of_failPair hC hpp hvs hus hf
    have hcl' : Called G O P D S M (q.call D (q.code :: us)) := by
      rw [LamCode.call, hh.ty_eq]
      exact Called.congr_head hcl hu
    obtain ⟨a, h1, h2⟩ := lamCode_unfold hO hty hS hP hw hC hh (hrun q hq) hg hpar hat.2 hcl'
    rw [LamCode.call, hh.ty_eq] at h1
    exact .inr (eval_eq_of_eq ((hfst q us hu p.2).trans (h1.trans h2.symm)))
  · -- where an application fails
    obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨hq, hat⟩ := List.mem_filter.mp hq
    split at hd
    swap
    · cases hd
    next ft hft =>
    split at hd
    swap
    · cases hd
    next hnb =>
    obtain ⟨B, hAB, hd⟩ := List.mem_flatMap.mp hd
    refine condClause_ok hty hw ?_ d hd
    rcases lamAt_spec hty hD hS hw hpp.memH hat with ⟨g, hg, h⟩ | ⟨hpar, hg, hu, c, C, hh⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
    rcases hargs with ⟨g, hg, h⟩ | ⟨vs, hvs, hus⟩
    · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_left _ hg), h⟩
    rw [hh.tys] at hvs
    obtain ⟨f, ws0, hf, hws0, rfl⟩ := List.forall₂_cons_right_iff.mp hvs
    simp only [List.map_cons, List.cons.injEq] at hus
    rcases hQ _ _ _ _ _ hAB hws0 hus.2 with ⟨g, hg, h⟩ | ⟨ws, hws, hus', hQw⟩
    · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_right _ hg), h⟩
    replace hus := And.intro hus.1 hus'
    have hvs : List.Forall₂ (HasV D) (f :: ws) (p.2.params.map Prod.snd) := by
      rw [hh.tys]; exact .cons hf hws
    obtain ⟨b, h1, h2⟩ := failPair_eval hC hpp hvs (us := u :: us)
      (by simp only [List.map_cons, hus.1, hus.2])
    obtain ⟨b', h3, h4⟩ := lamCode_failsIn hO hty hS hP hw hC hh hpp.propH (hfail q hq) hg hpar hf
      (hus.1.symm.trans hu) (List.forall₂_map_right_iff.mp hws) hQw hus.2 hcall
      hft hnb
    have hbb : b = b' := by
      have := h2.trans h4.symm
      cases b <;> cases b' <;> simp_all
    exact .inr (eval_eq_of_eq (by rw [h1, h3, hbb]))

end Lam

/-! ## The lambdas of the query -/

/-- The values `ws` are arguments of the function `h` of the link that applies codes: values of the input
of the kinds of its parameters are lowered to them, unless `all` says that this isn't needed. -/
def CodeArgs [Inox.Bridge.FunTyping] (O : Oracle) (R : InputRead) (L : Link) (all : Bool) (h : Id)
    (ws : List Value) : Prop :=
  all = true ∨ ∃ ks k vs, (L.sig R).apps h = some (ks, k) ∧
    Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) ∧
    VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)

/-- Whether the lowered body of the lambda of the equation `e`, whose applications `h` calls, has a value
only where the body `b` of the lambda of the input, of the parameters `ps`, has one: the lambda captures
the variables `as`, of the kinds `kd`, and has the parameters `xs` in the query. If `all` holds, this is at
all values of the types of the parameters, and otherwise at those of `CodeArgs`. The conditions `cnd` hold
in the closures of the lambda. -/
def bodyReflB (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (cnd : List Expr) (e : Equation) (kd : Id → LK) (h : Id)
    (ps : List Param) (b : Expr) (as : List (Id × Id)) (xs : List (Id × Ty)) : Bool :=
  match (L.sig R).apps h with
  | some (ks, _) =>
    (!all || lamArgsB (dataOf r) (L.sig R).ctors (L.sig R).kinds (ctorInsts R L) ks (xs.map Prod.snd)) &&
    decide (ps.length = xs.length) &&
    (opBodies L (Inox.Bridge.bodyOf e) (b :: simpBodies R (condStep cnd (lamBodyStepRev R
      (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks b))) [] ps b)).any fun b =>
      reflB R (L.sig R) (qryFun r) 1000
        (lamBodyCtx (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks) b (Inox.Bridge.bodyOf e)
  | none => false

/-- Whether the applications of the lambda of the equation `e`, whose code is an integer, fail exactly
where its body does: the body has a value only where that of the lambda of the input has one. If `all`
holds, they do at all values of the types of the parameters, and otherwise at those of `CodeArgs`. This is
where the condition `u` holds. -/
def lamCodeFailOkB (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (u : SmtTerm) (e : Equation) : Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  match (sigOf e).params with
  | (c, _) :: xs => match lamInfo L c with
    | some (false, ps, b, h) => bodyReflB all R r L (lamCond R L (dataOf r) (sigsR r) Γ
        ((L.sig R).lamKind c) (lamCaps L c) ps u) e ((L.sig R).lamKind c) h ps b (lamCaps L c) xs
    | _ => false
  | [] => false

/-- Whether the applications of the lambda `l` of the body of a function fail exactly where its body
does (`bodyReflB`). -/
def liftFailOkB (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (l : LiftLam) : Bool :=
  match (L.sig R).lams l.sig.name, (sigOf l.eq).params with
  | some (ps, b, .code h), _ :: xs => bodyReflB all R r L (liftCond R L (dataOf r) (sigsR r) l ps) l.eq ((L.sig R).lamKind l.sig.name) h ps
      (letsE ((L.sig R).lamDefs l.sig.name) b) l.vars xs
  | _, _ => false

/-- The lambdas of `lamCodesOf` whose codes are integers, and those of `liftCodesOf`, whose applications
fail exactly where their bodies do, at the arguments that `all` says (`lamCodeFailOkB`). -/
def lamCodeFailsOf (all : Bool) (R : InputRead) (r : TermSteps) (L0 : Link) : List LamCode :=
  let L1 := { L0 with ur := [] }
  let L2 := L0.withRefs R r
  ((lamCodesOf R r L0).filter fun q => lamCodeFailOkB all R r L1 q.guard q.eq &&
      lamCodeFailOkB all R r L2 q.guard q.eq) ++
    ((liftsOf R r L0).filter fun l =>
      liftFailOkB all R r L1 l && liftFailOkB all R r L2 l).map (·.code (dataOf r))

/-- The applications of the code `j` of the function value `w` of a lambda fail exactly where the
lowered body of the lambda does (`bodyReflB`). -/
theorem failsIn_of_code [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    {all : Bool} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs0 : List Value} (hD : Decides O R.program)
    (hL : LamsLinked O R r L0 L G vs0)
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L0) (dataOf r) (sigsR r) e)
    {M : SmtModel} {q : LamCode} {h c : Id} {ps : List Param} {b b' : Expr} {xs : List (Id × Ty)}
    {kd : Id → LK} {as : List (Id × Id)} {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK} {x : Bool}
    {cnd : List Expr} (hbb : RunTo O R.program (BodyH O R.program
      (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks b) cnd) x b b')
    (hl : LamLow R L (dataOf r) q h ps b' (lamCapCtx kd as) xs Ts U ks k)
    (hpar : (sigOf q.eq).params = (c, .IntegerType) :: xs) (hname : (sigOf q.eq).name = h)
    (hr : bodyReflB all R r L cnd q.eq kd h ps b as xs = true)
    {vs vars : List Binding}
    (hcnd : ∀ as bs, bind_all (param_ids ps) as = .Ok bs →
      CondsH O R.program cnd (.Env [] (append_env bs vs)))
    {w : Value} {j : Int} {B : Value → Prop}
    (hj : codesAt (linkCT O (linkCd O R.program) R L) h
      (codesT O R.program (linkCd O R.program)) j = some B)
    (hB : B w) (hcd : CodeTy O R L h w)
    (hap : ∀ {n as v}, fapply noGraph O R.program n w as = .Ok v →
      ∃ m, fapply noGraph O R.program m (.ClosureV ps b (.Env [] vs)) as = .Ok v)
    (hap' : ∀ {n as v}, fapply noGraph O R.program n (.ClosureV ps b (.Env [] vs)) as = .Ok v →
      ∃ m, fapply noGraph O R.program m w as = .Ok v)
    {tys : List TypeBinding} {B0 : Int}
    (hE : EnvOk G O (linkProgram R r L0) (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (L.sig R).kinds (CodeTy O R L) B0
      (lamCapCtx kd as) (.Env [] vs) (.Env tys vars) (linkCT O (linkCd O R.program) R L))
    (hcode : __smtx_model_eval M q.code = .Numeral j) :
    ∀ c C xs s, LamHead (dataOf r) (sigsR r) q c C xs s → s.prop = false →
      ∀ f ws, HasV (dataOf r) f C → trV (dataOf r) f = __smtx_model_eval M q.code →
        List.Forall₂ (fun u p => HasV (dataOf r) u p.2) ws xs → CodeArgs O R L all s.name ws → ∃ ws' bs, ArgsAs (dataOf r) xs ws ws' bs ∧
        ((∃ n a, SRes G O (linkProgram R r L0) n s (f :: ws) a) ↔
          Val G O (linkProgram R r L0) (.Env tys (append_env bs vars)) (bodyOf q.eq)) := by
  simp only [bodyReflB, hl.kinds, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨hargs, hlen⟩, hr⟩ := hr
  obtain ⟨b2, hb2, hr⟩ := List.any_eq_true.mp hr
  have hb2 : RunTo O R.program (BodyH O R.program
      (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks b) cnd) false b2 b := by
    obtain ⟨b1, hb1, -, h1⟩ := runTo_of_opBodies (P := R.program) hO hb2
    refine runTo_trans h1 ?_
    rcases List.mem_cons.mp hb1 with rfl | hb1
    · exact runTo_refl
    · exact runTo_of_simpBodiesRev hO hb1
  intro c0 C0 xs' s hh hsp f vs' hf hfc hvs hQ
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  obtain ⟨i, rfl⟩ := hasV_int hf
  obtain rfl : i = j := by
    have := hfc.trans hcode
    simpa only [trV, SmtValue.Numeral.injEq] using this
  obtain ⟨bs', hbs'⟩ := bind_all_ok' (ids := xs'.map Prod.fst) (vs := vs')
    (by simpa using hvs.length_eq.symm)
  refine ⟨vs', bs', ⟨hvs, rfl, hbs'⟩, ?_⟩
  have hsn : s.name = h := hh.name.trans hname
  obtain ⟨us, hH, hVk⟩ : ∃ us, Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV us) ∧
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks us vs'
        (linkCT O (linkCd O R.program) R L) := by
    rcases hQ with rfl | ⟨ks', k', us, hk', hH, hVk⟩
    · exact lamArgs_back (K := (L.sig R).cmap) (by simpa only [Bool.not_true, Bool.false_or] using hargs)
        (fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩) (List.forall₂_map_right_iff.mpr hvs)
    · rw [hsn, hl.kinds] at hk'
      cases hk'
      exact ⟨us, hH, hVk⟩
  have hback : AppsTo O R.program (ArgsIn (CtxH O R.program
      (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs'.map Prod.fst) ks b)) ps (.Env [] vs)) false
      (.ClosureV ps b2 (.Env [] vs)) w := fun hA ha => by
    obtain ⟨m, v, ha, he⟩ := appsTo_of_body hO hb2 (ps := ps) hcnd (fun h => ⟨_, h⟩) hA ha
    obtain ⟨m, ha⟩ := hap' ha
    exact ⟨m, v, ha, he⟩
  obtain ⟨gg, hgg, hiff⟩ := answer_iff hO hD hL.sim hL.apps
    (defines_qryFun hEB) hl hr hlen hj hB hcd rfl (appsTo_of_body hO hbb hcnd hap) hback hE hH hVk hbs'
  refine Iff.trans ⟨fun ⟨n, a, hres⟩ => ⟨a, ?_⟩, fun ⟨a, ha⟩ => ⟨1, a, .inl ⟨hsp, ?_⟩⟩⟩ hiff
  · rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hres; cases hres
      · rwa [Inox.Bridge.fcall_graph (hsn ▸ hgg) hn] at hres
    · cases he
      rw [fapplyA] at hres
      · cases hres
      · intros; simp_all
  · rw [Inox.Bridge.fcall_graph (hsn ▸ hgg) (by decide)]
    exact ha

/-- **The applications of the codes of the lambdas of the bodies of functions fail exactly where their
bodies do**, in the graph of the link, where `liftFailOkB` accepts them. -/
theorem liftLam_failsIn [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {all : Bool} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs0 : List Value} (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    (hL : LamsLinked O R r L0 L G vs0) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L0) (dataOf r) (sigsR r) e)
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {l : LiftLam}
    (h : liftOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) l = true)
    (hf : liftFailOkB all R r L l = true) :
    (l.code (dataOf r)).FailsIn (CodeArgs O R L all) G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  intro hg
  obtain ⟨ps, b, h, c, xs, Ts, U, ks, k, b', vsI, vars, w, j, B, hlk, hpar, hname, hbb, hcnd, hl, hj, hB, hcd,
    hap, hap', hE, hEv, hcode⟩ := liftLam_at hO hRsp hD hTW hL hty hS hP hbs hEnv hw hcalls hV h hg
  simp only [liftFailOkB, hlk, hpar] at hf
  exact ⟨[], vars, hE, failsIn_of_code hO hD hL hEB
    hbb hl hpar hname hf hcnd hj hB hcd hap
    (fun ha => ⟨_, hap' ha⟩) hEv hcode⟩

/-- **The applications of the codes of the lambdas of the query fail exactly where their bodies do**,
in the graph of the link, where `lamCodeFailOkB` accepts them, at the arguments of `CodeArgs`. -/
theorem lamCode_failsIn_link [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {all : Bool} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs : List Value} (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L0) (dataOf r) (sigsR r) e)
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {u : SmtTerm} {e : Equation}
    (he : lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = true)
    (hfe : lamCodeFailOkB all R r L u e = true) {q : LamCode}
    (hq : lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e =
      some q) :
    q.FailsIn (CodeArgs O R L all) G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  unfold lamOkB at he
  unfold lamCodeFailOkB at hfe
  unfold lamCode? at hq
  split at he
  swap
  · cases he
  next c C xs hpar =>
  rw [hpar] at hq
  simp only [hpar] at hfe
  cases hq
  split at he
  swap
  · cases he
  next clo ps b h hi =>
  simp only [hi] at hfe
  cases clo with
  | true => cases hfe
  | false =>
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨hc, hf⟩, hlow⟩, hC⟩ := he
  have hc : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C := by
    split at hc
    · next C' hC' => rw [hC', tyBeq_eq _ _ hc]
    · cases hc
  obtain ⟨Ts, U, ks, k, b', hbb, hl⟩ :=
    lamLow_of_B hO hRsp hTW (q := lamCodeOf (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e c C) hpar hlow
  obtain ⟨ws0, ws, B, hcv, hj, hB, hcd, hcap⟩ := lamVar_of_info hL hbs hi hf
  have hcode := hV c C hc _ hcv
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hC hcode
  obtain ⟨hCi, hname⟩ := hC
  obtain rfl : C = .IntegerType := by cases C <;> simp_all
  intro hg
  refine ⟨[], bs, ⟨hEnv, fun z T hz => ?_⟩, failsIn_of_code hO hD hL hEB hbb hl hpar hname hfe
    (lamCond_true hO hL hty hS hP hEnv hw hcalls hV (envOk_caps hcap) hg) hj hB hcd (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩) (envOk_caps hcap) hcode⟩
  obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
  exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩

theorem lamCodeFailOkB_inBs (all : Bool) (R : InputRead) (r : TermSteps) (L : Link)
    (bs : List Binding) : lamCodeFailOkB all R r (L.withInBs bs) = lamCodeFailOkB all R r L := by
  funext u e
  simp only [lamCodeFailOkB, bodyReflB, lamCond_inBs, sig_inBs]
  rfl

theorem liftFailOkB_inBs (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    liftFailOkB all R r (L.withInBs bs) = liftFailOkB all R r L := by
  funext l
  simp only [liftFailOkB, bodyReflB, liftCond, lamCond_inBs, sig_inBs]
  rfl

theorem lamCodeFailOkB_interps (all : Bool) (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : lamCodeFailOkB all { R with interps := is } r L = lamCodeFailOkB all R r L := by
  funext u e
  simp only [lamCodeFailOkB, bodyReflB, lamCond_interps, sig_interps, simpBodiesRev_interps, reflB_interps]
  rfl

theorem lamCodeFailsOf_interps (all : Bool) (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : lamCodeFailsOf all { R with interps := is } r L = lamCodeFailsOf all R r L := by
  have h3 : ∀ L', liftFailOkB all { R with interps := is } r L' = liftFailOkB all R r L' := fun L' => by
    funext l
    simp only [liftFailOkB, bodyReflB, liftCond, lamCond_interps, sig_interps, simpBodiesRev_interps, reflB_interps]
    rfl
  simp only [lamCodeFailsOf, lamCodesOf_interps, lamCodeFailOkB_interps, h3, liftsOf_interps, withRefs_interps]

/-- The applications of the codes of `lamCodeFailsOf` fail exactly where the bodies do. -/
theorem lamCodeFailsOf_ok [Inox.Bridge.FunTyping] (all : Bool) {O : Oracle} (hO : O.Sound) (hR : O.Respects)
    {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs : List Value}
    (hG : G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L0) (dataOf r) (sigsR r) e)
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) :
    ∀ q ∈ lamCodeFailsOf all R r L0,
      q.FailsIn (CodeArgs O R L0 all) G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  intro q hq
  have hD : Decides O R.program := decides hO hR hTW _
  have hQ : CodeArgs O R L0 all = CodeArgs O R L all := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> rfl
  rw [hQ]
  rcases List.mem_append.mp hq with hq | hq
  swap
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hl', hl⟩ := List.mem_filter.mp hl
    simp only [Bool.and_eq_true] at hl
    refine liftLam_failsIn hO hR hD hTW hL hty hS hP hEB hbs hEnv hw hcalls hV (liftsOf_ok hL hl') ?_
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact (congrFun (liftFailOkB_inBs all R r _ _) l).trans hl.1
    · exact (congrFun (liftFailOkB_inBs all R r _ _) l).trans hl.2
  obtain ⟨hq, hf⟩ := List.mem_filter.mp hq
  obtain ⟨u, e, he, hqe⟩ := lamCodesOf_ok hL hq
  obtain ⟨rfl, rfl⟩ := lamCode_eq hqe
  simp only [Bool.and_eq_true] at hf
  refine lamCode_failsIn_link hO hR hD hTW hL hty hS hP hEB hbs hEnv hw hcalls hV he ?_ hqe
  obtain ⟨_, rfl | rfl⟩ := hL.link
  · exact (congrFun (congrFun (lamCodeFailOkB_inBs all R r _ _) _) _).trans hf.1
  · exact (congrFun (congrFun (lamCodeFailOkB_inBs all R r _ _) _) _).trans hf.2

/-! ## The clauses of the query -/

/-- The terms of the script `r`: of its base clauses, of the definitions of its fresh symbols and of its
facts. -/
def scriptTerms (r : TermSteps) : List SmtTerm :=
  ((extend r.base r.fresh ++ r.facts).flatMap fun t => subterms (__eo_to_smt t)).eraseDups

/-- The functions of the query that no equation defines and that the link lowers from the input, with
their bodies, where the graph of the link model doesn't answer their calls (`Link.answers`) and the
bodies check no refinements of their results. -/
def freeFailBodies (R : InputRead) (r : TermSteps) (L : Link) : List (Sig × Expr) :=
  ((freeSigs r).zip (freeBodies R r L)).filter fun (s, b) =>
    !s.app && !s.fail && !L.answers s.name && (splitRefs b).1.isEmpty && (kind (dataOf r) s.ret).isSome &&
      infer (dataOf r) (sigsR r) s.params b == kind (dataOf r) s.ret

/-- The term of whether the call of a function of the query has no value: that of the functions of the
failures for the applications of codes (`failPairsOf`), none for the functions that always have one
(`totalFns`), and the failure of the body at the arguments for the functions that have a body, by an
equation of the query or by the link (`freeFailBodies`). -/
@[macro_inline] def codeFailCall (R : InputRead) (r : TermSteps) (L : Link) :
    Id → List SmtTerm → Option SmtTerm :=
  failKWP (dataOf r) (sigsR r) (codeCall (dataOf r) (failPairsOf (sigsR r) L.nf)
      (totalCall (totalFns (sigsR r) L) fun _ _ => none))
    (failBodies r ++ freeFailBodies R r L) ((failBodies r ++ freeFailBodies R r L).length + 1)

/-- The applications of codes that the script `r` says the failures of, and those of the codes `zs`
to the same arguments, given what `V` knows of the values of the terms (`failTerms`). -/
def codeFailTerms (r : TermSteps) (L : Link) (V : ValSig) (zs : List SmtTerm) : List AppTerm :=
  let ps := failPairsOf (sigsR r) L.nf
  if ps.isEmpty then [] else
    failTerms (dataOf r) V ps zs (scriptTerms r)

/-- The clauses of the failures of the applications of codes that the script `r` says, where `J` are
calls that have values where their guards hold, and the applications of the lambdas `run` run their
bodies: `calledClauses` and `lamClauses`. -/
def codeFailClauses (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (J : List (SmtTerm × SmtTerm)) (run : List LamCode) : List SmtTerm :=
  let ps := failPairsOf (sigsR r) L.nf
  if ps.isEmpty then [] else
    calledClauses (dataOf r) ps J ++
      lamClauses (dataOf r) (sigsR r) V ps
        (codeFailCall R r L) (fun _ _ _ => [[]]) run (lamCodeFailsOf true R r L) (scriptTerms r)

theorem codeFailCall_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    codeFailCall { R with interps := is } r L = codeFailCall R r L := rfl

theorem codeFailClauses_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : ValSig) (J : List (SmtTerm × SmtTerm)) (run : List LamCode) :
    codeFailClauses { R with interps := is } r L V J run = codeFailClauses R r L V J run := by
  simp only [codeFailClauses, lamCodeFailsOf_interps, codeFailCall_interps]

section
variable [FunTyping] {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

theorem codeFailTerms_ok (hL : LinkTruth O R r L G) {M : SmtModel}
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M) {V : ValSig}
    (hvals : ValsOk (dataOf r) M V.vals) {zs : List SmtTerm} :
    AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M (codeFailTerms r L V zs) := by
  unfold codeFailTerms
  simp only
  split
  · intro a ha; cases ha
  · exact failTerms_ok hC hvals (failPairsOf_ok fun p hp => (hL.fails p hp).2)

/-- A function of the query that no equation defines, whose calls the graph doesn't answer, has the body
that the link gives it. -/
theorem hasBody_free (hS : ((sigsR r).map Sig.name).Nodup) {s : Sig} {b : Expr}
    (hp : (s, b) ∈ (freeSigs r).zip (freeBodies R r L)) (hA : (s.app || s.fail) = false)
    (hG : G s.name = none) : HasBody G (linkProgram R r L) s b := by
  refine ⟨hG, ?_⟩
  unfold sigsR at hS
  rw [List.map_append] at hS
  obtain ⟨-, hnd2, hdis⟩ := List.nodup_append.mp hS
  show lookup_fun (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) s.name = _
  rw [lookup_fun_append_right _ (fun fd hfd heq => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfd
    exact hdis _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _
      (List.mem_map_of_mem (List.of_mem_zip hp).1) heq)]
  exact lookup_freeDefs hS.of_append_right (s, b) hp hA

theorem codeFailCall_spec (hO : O.Sound) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    (hTW : O.TypingWF (linkProgram R r L)) {Ps : Program} {K : CMap} {C : Ty → Inox.Lowered.Codes} {opn : Id → Inox.Joined.Mng}
    (hG : Inox.Rules.TysGraph opn G (dataOf r) O Ps K C L.tys)
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hAns : ∀ g, L.answers g = false → G g = none) :
    CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (codeFailCall R r L) :=
  failKWP_spec hO hty hTW hS (foData_of_source hsrc) hP
    (codeCall_spec hS (failPairsOf_ok fun p hp => (hL.fails p hp).2)
      (totalCall_spec (totalFns_answer (fun p hp => (hL.fails p hp).2)
        (fun f c g hf hg => by
          obtain ⟨⟨⟨f', tps, T⟩, hx⟩, h⟩ := hL.codes f c g hf hg
          obtain ⟨gc, j, hgc, hj, -⟩ := h f' tps T hx
          exact ⟨gc, _, hgc, hj⟩) hG)
        fun _ _ _ _ _ _ _ _ _ _ _ ht => by cases ht))
    (B := failBodies r ++ freeFailBodies R r L) (fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        obtain ⟨he, hr⟩ := List.mem_filter.mp he
        exact ⟨(hEB e he).1, hasBody_of_refs (hEB e he).2.1 (refsOf_eq_nil (by simpa using hr)),
          (hEB e he).2.2.1⟩
      · obtain ⟨hz, hc⟩ := List.mem_filter.mp hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨hA, hFl⟩, hans⟩, -⟩, hk⟩, hi⟩ := hc
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
        refine ⟨List.mem_append_right _ (List.of_mem_zip hz).1,
          hasBody_free hS.nodup hz (by simp [hA, hFl]) (hAns _ hans), ?_⟩
        rw [kind_spec hk]
        simp only [sourceCheck, Bool.and_eq_true] at hsrc
        exact infer_sound (dataOk_of_check hsrc.1.1.1.1) (foData_of_check hsrc.1.1.1.1) _ _ _ _
          (hi.trans hk))
    _

theorem codeFailClauses_ok (hO : O.Sound) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hL : LinkTruth O R r L G) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J)
    (hcall : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (codeFailCall R r L)) {run : List LamCode}
    (hrun : ∀ q ∈ run, q.Runs G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    (hfail : ∀ q ∈ lamCodeFailsOf true R r L,
      q.FailsIn (CodeArgs O R L true) G O (linkProgram R r L) (dataOf r) (sigsR r) M) :
    ∀ c ∈ codeFailClauses R r L V J run, __smtx_model_eval M c = .Boolean true := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hps := failPairsOf_ok (S := sigsR r) fun p hp => (hL.fails p hp).2
  intro c hc
  unfold codeFailClauses at hc
  simp only at hc
  split at hc
  · cases hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact calledClauses_ok hty hS hw hC hps hJ c hc
    · exact lamClauses_ok hO hty hsrc'.1.1.1.1 hS hP hw hC hvals hps hcall hrun hfail
        (fun _ _ _ ws _ _ hws hus => .inr ⟨ws, hws, hus, .inl rfl⟩) c hc

end

end Inox.Certify
