/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.OneObject
public import Inox.Uniq
public import Inox.Certify.Lambdas
public import Inox.Rules.FailOk
public import Inox.Rules.ReachTab
public import Inox.Bridge.FailBody
public import Inox.Joined.AppResults
public import Inox.Joined.TotalRules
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

/-- The clause of a witness of `witTsOf` that applies codes, where applications may fail: where the two
function values exist (`witGuard`) and differ, their applications at the arguments fail differently, by the function `F` of the
failures, or neither fails and their values differ. -/
def witClauseP (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (F : Sig) (w : WitT) : SmtTerm :=
  let args := w.ws.map (gconst D)
  let a := sideT D S Γ w.ty w.a
  let b := sideT D S Γ w.ty w.b
  underGuard (sideT D S Γ .BooleanType (witGuard D w)) <| .imp (.not (.eq a b))
    (.or (.not (.eq (callT D F (a :: args)) (callT D F (b :: args))))
      (.or (.and (.not (callT D F (a :: args))) (.and (.not (callT D F (b :: args)))
        (.and (.not (.eq (callT D w.app (a :: args)) (callT D w.app (b :: args)))) (.Boolean true))))
        (.Boolean false)))

/-- The clause of such a witness holds where its values are a witness. -/
theorem witClauseP_sound [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
    (hwf : model_wf M) (hA : Agrees G O P D S Γ env M) (hC : ∀ m, CallsOk G O P D S m M)
    {tot : Bool} {w : WitT} {F : Sig} (hfp : FailPair G S (F, w.app))
    (hs : WitTSpec D S Γ w) (h : WitVT G O P D env tot w) :
    __smtx_model_eval M (witClauseP D S Γ F w) = SmtValue.Boolean true := by
  obtain ⟨n0, bg, hbg, h⟩ := h
  refine underGuard_sound hty hwf (sideT_eval hO hty hS hF hP hE hwf hA hs.g hbg).1 fun hb => ?_
  obtain ⟨f, ca, cb, cs, hca, hcb, hcs, himp⟩ := h hb
  have hconst : ∀ q c, Γ.lookup q.1 = some q.2 → lookup_var (env_vars env) q.1 = .Ok c →
      __smtx_model_eval M (gconst D q) = trV D c ∧ HasV D c q.2 :=
    fun q c hq hc => ⟨hA.2.1 q.1 q.2 hq c hc, hE q.1 q.2 hq c hc⟩
  obtain ⟨hcs1, hcs2⟩ := gconsts_eval hconst hs.ws hcs
  obtain ⟨ha1, ha2⟩ := sideT_eval hO hty hS hF hP hE hwf hA hs.a hca
  obtain ⟨hb1, hb2⟩ := sideT_eval hO hty hS hF hP hE hwf hA hs.b hcb
  have hT : ∀ {c}, HasV D c w.ty → List.Forall₂ (HasV D) (c :: cs) (w.app.params.map Prod.snd) := by
    intro c hc; rw [hs.tys]; exact .cons hc hcs2
  have hfl : ∀ (t : SmtTerm) c, __smtx_model_eval M t = trV D c → HasV D c w.ty →
      FalseIff M (callT D F (t :: w.ws.map (gconst D))) (∃ n v, SRes G O P n w.app (c :: cs) v) :=
    fun t c ht hc => failPair_eval hC hfp (hT hc) (by rw [List.map_cons, List.map_cons, ht, hcs1])
  have hap : ∀ (t : SmtTerm) c n x, __smtx_model_eval M t = trV D c →
      HasV D c w.ty → SRes G O P n w.app (c :: cs) x →
      __smtx_model_eval M (callT D w.app (t :: w.ws.map (gconst D))) = trV D x := by
    intro q c n x hq hc hx
    rw [callT, eval_spine _ _ _ rfl, List.map_cons, hq, hcs1]
    rcases hx with ⟨hp, hx⟩ | ⟨happ, f, xs, he, hx⟩
    · exact (hC n).1 w.app hs.app hp [] _ x (hT hc) hx
    · cases he
      exact (hC n).2.1 w.app hs.app happ c cs x (hT hc) hx
  obtain ⟨ba, hFA, hba⟩ := hfl _ ca ha1 ha2
  obtain ⟨bb, hFB, hbb⟩ := hfl _ cb hb1 hb2
  obtain ⟨e, he⟩ : ∃ e, __smtx_model_eval_eq
      (__smtx_model_eval M (callT D w.app (sideT D S Γ w.ty w.a :: w.ws.map (gconst D))))
      (__smtx_model_eval M (callT D w.app (sideT D S Γ w.ty w.b :: w.ws.map (gconst D)))) =
        .Boolean e := by
    unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩
  have hbeq : ∀ x y : Bool, __smtx_model_eval_eq (.Boolean x) (.Boolean y) =
      .Boolean (decide (x = y)) := by
    intro x y; simp [__smtx_model_eval_eq, native_veq]
  simp only [__smtx_model_eval, hFA, hFB, he, ha1, hb1, hbeq, eval_eq_trV']
  by_cases heq : trV D ca = trV D cb
  · cases ba <;> cases bb <;> cases e <;>
      simp [heq, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
        __smtx_model_eval_and, native_not, native_or, native_and]
  have key : ba ≠ bb ∨ (ba = false ∧ bb = false ∧ e = false) := by
    rcases (himp heq).1 hfp.appH with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨n, x, m, y, hx, hy, hxy⟩
    · exact .inl fun h => h2 (hbb.mp (h ▸ hba.mpr h1))
    · exact .inl fun h => h1 (hba.mp (h ▸ hbb.mpr h2))
    · rw [hap _ ca n x ha1 ha2 hx, hap _ cb m y hb1 hb2 hy, eval_eq_trV' D x y] at he
      simp only [SmtValue.Boolean.injEq] at he
      exact .inr ⟨hba.mpr ⟨n, x, hx⟩, hbb.mpr ⟨m, y, hy⟩, by rw [← he]; simp [hxy]⟩
  cases ba <;> cases bb <;> cases e <;>
    simp_all [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
      __smtx_model_eval_and, native_not, native_or, native_and]

/-- The first function of `p` says where the calls of the second have no value: those of the functions that apply
codes (`FailPair`), and those of `CallFails`. -/
structure SaysFail (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (p : Sig × Sig) : Prop where
  memF : p.1 ∈ S
  memH : p.2 ∈ S
  propH : p.2.prop = false
  appH : p.2.app = false
  ret : p.1.ret = .BooleanType
  tys : p.1.params.map Prod.snd = p.2.params.map Prod.snd
  tenv : ∀ n tenv vs, fcall G O P n p.2.name [] tenv vs = fcall G O P n p.2.name [] [] vs
  spec : ∀ {M : SmtModel}, model_wf M → (∀ m, CallsOk G O P D S m M) → ∀ {us : List SmtTerm} {vs : List Value},
    List.Forall₂ (HasV D) vs (p.2.params.map Prod.snd) → us.map (__smtx_model_eval M) = vs.map (trV D) →
      FalseIff M (callT D p.1 us) (∃ n v, SRes G O P n p.2 vs v)

theorem FailPair.saysFail {p : Sig × Sig} (h : FailPair G S p) : SaysFail G O P D S p where
  memF := h.memF
  memH := h.memH
  propH := h.propH
  appH := h.appH
  ret := h.ret
  tys := h.tys
  tenv := fun n tenv vs => by
    obtain ⟨gg, -, hgg, -⟩ := h.fails
    by_cases hn : n ≤ 0
    · rw [fcall_zero hn, fcall_zero hn]
    · rw [Inox.Bridge.fcall_graph hgg hn, Inox.Bridge.fcall_graph hgg hn]
  spec := fun _ hC _ _ hvs hus => failPair_eval hC h hvs hus

theorem saysFail_of {ps : List (Sig × Sig)} (h : ∀ p ∈ ps, FailPair G S p) : ∀ p ∈ ps, SaysFail G O P D S p :=
  fun p hp => (h p hp).saysFail

/-- A call that has a value doesn't fail. -/
theorem failPair_called (hS : SigOk D S) {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {p : Sig × Sig} (h : SaysFail G O P D S p) {us : List SmtTerm}
    (hc : Called G O P D S M (callT D p.2 us)) :
    __smtx_model_eval M (callT D p.1 us) = .Boolean false := by
  obtain ⟨s', hs', us', vs', hl, hus', hvs', n, a, hres⟩ := hc
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [callT, smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss : p.2 = s' := sig_eq_of_name hS.nodup h.memH hs' (nm_inj (uconst_inj hhead))
  subst hss hargs
  obtain ⟨b, hb, hbi⟩ := h.spec hw hC hvs' hus'
  rw [hb, hbi.mpr ⟨n, a, hres⟩]

/-- A call that doesn't fail has a value. -/
theorem called_of_failPair {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {p : Sig × Sig} (h : SaysFail G O P D S p) {us : List SmtTerm} {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs (p.2.params.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D))
    (hf : __smtx_model_eval M (callT D p.1 us) ≠ .Boolean true) :
    Called G O P D S M (callT D p.2 us) := by
  obtain ⟨b, hb, hbi⟩ := h.spec hw hC hvs hus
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

/-- The clauses that `f` gives of the calls of `J`, under their guards, where these are Booleans. The clauses of a
call are made once for all its guards. -/
def underGuards (J : List (SmtTerm × SmtTerm)) (f : SmtTerm → List SmtTerm) : List SmtTerm :=
  let J := Inox.oneObject J
  let m := boolTab (J.map Prod.fst)
  let bs := memoOf f (J.map Prod.snd)
  J.flatMap fun j => match memoGet f bs j.2 with
    | [] => []
    | cs => if m.isBool j.1 then cs.map (.or (.not j.1)) else []

omit [ByResults] in
theorem underGuards_eq (J : List (SmtTerm × SmtTerm)) (f : SmtTerm → List SmtTerm) : underGuards J f =
    J.flatMap fun j => if __smtx_typeof j.1 = .Bool then (f j.2).map (.or (.not j.1)) else [] := by
  simp only [underGuards, oneObject_eq, memoGet_eq, boolTab_isBool, decide_eq_true_eq]
  refine congrArg (List.flatMap · J) (funext fun j => ?_)
  split
  · next h => simp [h]
  · rfl

omit [ByResults] in
theorem condClause_not {g : SmtTerm} (hg : __smtx_typeof g = .Bool) (A : List SmtTerm) (c : SmtTerm) :
    condClause (.not g :: A) c = (condClause A c).map (.or (.not g)) := by
  have h : __smtx_typeof (orAll (.not g :: A) c) = .Bool ↔ __smtx_typeof (orAll A c) = .Bool := by
    show __smtx_typeof (.or (.not g) (orAll A c)) = .Bool ↔ _
    simp only [__smtx_typeof, hg]
    by_cases hc : __smtx_typeof (orAll A c) = .Bool <;> simp [SmtEval.native_ite, native_Teq, hc]
  unfold condClause
  by_cases hc : __smtx_typeof (orAll A c) = .Bool
  · rw [ite_eq_left hc, ite_eq_left (h.mpr hc)]
    rfl
  · rw [ite_eq_right hc, ite_eq_right fun e => hc (h.mp e)]
    rfl

omit [ByResults] in
theorem eq_callT {D : List Data} {s : Sig} {t : SmtTerm} :
    t = callT D s (smtArgs t) ↔ smtHead t = .UConst (nm s.name) (s.toDef D).ty := by
  constructor
  · intro h
    rw [h, callT, Inox.Bridge.smtHead_spine]
    rfl
  · intro h
    rw [callT, ← h, Inox.Bridge.spine_head_args]

/-- `calledClauses`, which reads the functions of `ps` and the sorts of the guards once, and the arguments of each
call once for all its guards. -/
def calledClausesOnce (D : List Data) (ps : List (Sig × Sig)) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  if ps.isEmpty then [] else
  let head (s : Sig) : SmtTerm := .UConst (nm s.name) (s.toDef D).ty
  let hs := ps.map fun p => (head p.1, head p.2)
  underGuards J fun c =>
    let h := smtHead c
    hs.flatMap fun q => if h = q.2 then condClause [] (.not (spine q.1 (smtArgs c))) else []

omit [ByResults] in
@[csimp] theorem calledClauses_eq_once : @calledClauses = @calledClausesOnce := by
  funext D ps J
  unfold calledClausesOnce
  split
  · next h => simp [List.isEmpty_iff.mp h, calledClauses]
  · simp only [underGuards_eq, calledClauses]
    refine congrArg (List.flatMap · J) (funext fun j => ?_)
    by_cases hg : __smtx_typeof j.1 = .Bool
    · rw [ite_eq_left hg, List.map_flatMap, List.flatMap_map]
      refine congrArg (List.flatMap · ps) (funext fun p => ?_)
      simp only [eq_callT, hg, _root_.and_true]
      split
      · rw [condClause_not hg]; rfl
      · rfl
    · simp [hg]

/-- The arguments that the terms `ts` have the function `sf` of. -/
def failArgsIn (D : List Data) (ts : List SmtTerm) (sf : Sig) : List (List SmtTerm) :=
  (ts.filterMap fun t => if t = callT D sf (smtArgs t) then some (smtArgs t) else none).uniqTs

/-- `failArgsIn`, which reads the function once. -/
def failArgsInOnce (D : List Data) (ts : List SmtTerm) (sf : Sig) : List (List SmtTerm) :=
  let h : SmtTerm := .UConst (nm sf.name) (sf.toDef D).ty
  (ts.filterMap fun t => if smtHead t = h then some (smtArgs t) else none).uniqTs

omit [ByResults] in
@[csimp] theorem failArgsIn_eq_once : @failArgsIn = @failArgsInOnce := by
  funext D ts sf
  simp only [failArgsIn, failArgsInOnce, eq_callT]

/-- The arguments `as`, and each where one of the terms `zs` is the function value: a script may say
what the application of a lambda is only where another term is known to be the lambda. -/
def withCodes (zs : List SmtTerm) (as : List (List SmtTerm)) : List (List SmtTerm) :=
  (as ++ as.flatMap fun us => zs.map fun z => z :: us.tail).uniqTs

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

/-- The terms of the failures of the calls that apply codes of function values, by the functions `ps`, with
`false` for the other calls. -/
def appFail (D : List Data) (ps : List (Sig × Sig)) (f : Id) (us : List SmtTerm) : SmtTerm :=
  (codeCall D ps (fun _ _ => none) f us).getD (.Boolean false)

/-- The functions of the query that give the codes of the lambdas of the link `L`, whose graph is that of
these codes: no other part of the link gives them a meaning. -/
def _root_.Inox.Joined.Link.liftFns (L : Link) (R : InputRead) : List Id :=
  ((L.lm ++ (L.lc ++ L.lf)).map Prod.fst).filter fun g =>
    (L.appTy R g).isNone && L.υ.all (·.2 != g) && L.mg.all (fun m => m.h != g && m.c != g) &&
      L.cs.all (·.1 != g) && L.fps.all (·.1 != g)

theorem liftFns_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.liftFns { R with interps := is } = L.liftFns R := rfl

/-- The functions of the query that have a value everywhere: those of the failures of the
applications of codes, the typing symbols, which take one argument, the functions of the codes of
lambdas (`Link.liftFns`), the constants of the codes of the uninterpreted functions of the input, and
the functions of no parameters that lift lambdas. -/
def totalFns (S : List Sig) (R : InputRead) (L : Link) : List Id :=
  (L.nf.map Prod.fst ++ ((L.tys.map (·.1)).filter (fun g =>
    S.all fun s => s.name != g || s.params.length == 1) ++ L.liftFns R)) ++
  ((L.υ.filter fun p => (L.ψ.lookup p.1).isSome).map Prod.snd ++
    (L.lf.map Prod.fst).filter fun c => ((L.la.lookup c).getD []).isEmpty).filter fun c =>
    S.all fun s => s.name != c || s.params.isEmpty

/-- The term of whether the call of the function `g` at the terms `ts` has no value: it always has one
for the functions `fs`, and `call` says it for the others. -/
def totalCall (fs : List Id) (call : Id → List SmtTerm → Option SmtTerm) (g : Id)
    (ts : List SmtTerm) : Option SmtTerm :=
  if g ∈ fs then some (.Boolean false) else call g ts

/-- `callResp`, also where no function has a parameter whose type has different values of the same SMT value. -/
def recResp (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  let ds := callDefs r (freeFns R r L)
  let Rs := symNames (sigsR r) L ++ graphNames R r L
  respIter (dataOf r) (sigsR r) Rs ds (ds.length + 1) (Rs ++ ds.map (·.sig.name))

/-- The functions of the query that have a value at all arguments of their types since they recurse on parts of them
(`structFns`), at any values that are the same SMT values. -/
def recTotals (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  if L.nf.isEmpty then [] else
  let ds := callDefs r (freeFns R r L)
  let Rs := recResp R r L
  (structFns (dataOf r) (sigsR r) ds Rs (ds.length + 1) (symNames (sigsR r) L)).filter fun g =>
    Rs.contains g && (sigsR r).all fun s => s.name != g || !s.app

/-- The functions of `S` that say where the calls of others have no value (`CallFails`), each with the other. -/
def noValPairs (S : List Sig) : List (Sig × Sig) :=
  S.filterMap fun s => s.noVal.bind fun g => (S.find? (·.name == g)).bind fun s' =>
    if !s.app && !s.fail && !s.prop && !s'.app && !s'.prop && tyBeq s.ret .BooleanType &&
        tysBeq (s.params.map Prod.snd) (s'.params.map Prod.snd) then some (s, s') else none

/-- The functions of the query that say where the calls of others have no value (`noValPairs`), each with the other, for
those that have values at all values of the same SMT values where they have one at some, and that aren't shown to
always have one (`recTotals`). -/
def callPairs (R : InputRead) (r : TermSteps) (L : Link) : List (Sig × Sig) :=
  let ps := noValPairs (sigsR r)
  if ps.isEmpty then [] else
  let Rs := recResp R r L
  let T := recTotals R r L
  ps.filter fun p => !L.answers p.1.name && Rs.contains p.2.name && !T.contains p.2.name

/-- What the calls of the functions of `ps` that the equations `eqs` define are, at the arguments that the terms `ts` call
them at: where the first function of a pair says that the call of the second has no value, the body has none, whose
calls `call` says the failures of, and otherwise the call has the value of the body. These hold unless one of the conditions
holds that `V` gives for the arguments to be of the types of the parameters. -/
def callFailClauses (D : List Data) (S : List Sig) (V : ValSig) (ps : List (Sig × Sig))
    (call : Id → List SmtTerm → Option SmtTerm) (eqs : List Equation) (ts : List SmtTerm) : List SmtTerm :=
  ps.flatMap fun p => match eqs.find? fun e => (Inox.Bridge.sigOf e).name == p.2.name with
    | none => []
    | some e => (failArgsIn D ts p.2).flatMap fun us => match valArgs V.vals (p.2.params.map Prod.snd) us with
      | none => []
      | some A =>
        (match failKWP D S call [(Inox.Bridge.sigOf e, Inox.Bridge.bodyOf e)] 1 p.2.name us with
          | some t => condClause A (.eq (callT D p.1 us) t)
          | none => []) ++
        let b := tr D S (Inox.Bridge.sigOf e).params (Inox.Bridge.bodyOf e)
        if noBinder b && paramsB (ptys D (Inox.Bridge.sigOf e).params) us then
          condClause (callT D p.1 us :: A)
            (.eq (callT D p.2 us) (substSmt (bindParams (ptys D (Inox.Bridge.sigOf e).params) us) b))
        else []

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
where nothing in the body fails either, and those of `fail` fail exactly where the body does, unless one of the conditions holds that `args`
gives for the terms that a function is applied to: a code, and arguments of these types. -/
def lamClauses (D : List Data) (S : List Sig) (V : ValSig) (ps : List (Sig × Sig))
    (call : Id → List SmtTerm → Option SmtTerm)
    (args : Sig × Sig → List Ty → SmtTerm → List SmtTerm → List (List SmtTerm))
    (run fail : List LamCode) (ts : List SmtTerm) : List SmtTerm :=
  ps.flatMap fun p => (withCodes ((run ++ fail).map (·.code)) (failArgsIn D ts p.1)).flatMap fun us =>
    match us, valArgs V.vals (p.2.params.map Prod.snd) us with
    | u :: us, some A =>
      ((run.filter fun q => lamAtB D S p.2 q u us).flatMap fun q =>
        (if noBinder (q.bodyT D S) then
          condClause (callT D p.1 (u :: us) :: notLam q u ++ A)
            (.eq (callT D p.2 (u :: us)) (substSmt (q.subst D us) (q.bodyT D S)))
        else []) ++
        let φ := failO D S (appFail D ps) (q.lamPars ++ q.ctx) (bodyOf q.eq)
        if noBinder φ then
          condClause (callT D p.1 (u :: us) :: notLam q u ++ A) (.not (substSmt (q.subst D us) φ))
        else []) ++
      (fail.filter fun q => lamAtB D S p.2 q u us).flatMap fun q =>
        match failT D S call (failApp D S (q.lamPars ++ q.ctx))
            (q.lamPars ++ q.ctx) (bodyOf q.eq) with
        | some ft => if noBinder ft then
            (args p (q.lamPars.map Prod.snd) u us).flatMap fun B =>
              condClause (notLam q u ++ (A ++ B))
                (.eq (callT D p.1 (u :: us)) (substSmt (q.subst D us) ft))
          else []
        | none => []
    | _, _ => []

/-- Where the applications of the lambdas `fail` fail, whose codes are closures, at the arguments that the
terms `ts` have the functions of the failures of (`Sig.fail`): exactly where the bodies do, unless one of
the conditions holds that `args` gives for the arguments of the lambda, of these types. -/
def appFailClauses (D : List Data) (S : List Sig) (V : ValSig)
    (call : Id → List SmtTerm → Option SmtTerm)
    (args : LamCode → List Ty → List SmtTerm → List (List SmtTerm))
    (fail : List LamCode) (ts : List SmtTerm) : List SmtTerm :=
  if fail.isEmpty then [] else
  (S.filter (·.fail)).flatMap fun sF =>
    (withCodes (fail.map (·.code)) (failArgsIn D ts sF)).flatMap fun us =>
      match us, valArgs V.vals (sF.params.map Prod.snd) us with
      | u :: us, some A =>
        (fail.filter fun q => tysBeq (sF.params.map Prod.snd) ((sigOf q.eq).params.map Prod.snd) &&
          S.any fun s => lamAtB D S s q u us).flatMap fun q =>
          match failT D S call (failApp D S (q.lamPars ++ q.ctx)) (q.lamPars ++ q.ctx) (bodyOf q.eq) with
          | some ft => if noBinder ft then
              (args q (q.lamPars.map Prod.snd) us).flatMap fun B =>
                condClause (notLam q u ++ (A ++ B))
                  (.eq (callT D sF (u :: us)) (substSmt (q.subst D us) ft))
            else []
          | none => []
      | _, _ => []

/-- What the calls of `J` that apply the codes of the lambdas `run` by the functions `ss` are, where their guards
hold: such a call has a value, which is the one of the body. -/
def ranClauses (D : List Data) (S ss : List Sig) (run : List LamCode) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  J.flatMap fun j => match smtArgs j.2 with
    | u :: us => ss.flatMap fun s =>
      if j.2 = callT D s (u :: us) ∧ __smtx_typeof j.1 = .Bool then
        (run.filter fun q => lamAtB D S s q u us && noBinder (q.bodyT D S)).flatMap fun q =>
          condClause (.not j.1 :: notLam q u) (.eq j.2 (substSmt (q.subst D us) (q.bodyT D S)))
      else []
    | [] => []

/-- `ranClauses`, which reads the functions of `ss` and the sorts of the guards once, and the lambdas of a call once
for all its guards. -/
def ranClausesOnce (D : List Data) (S ss : List Sig) (run : List LamCode) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  if ss.isEmpty || run.isEmpty then [] else
  let hs := ss.map fun s => ((.UConst (nm s.name) (s.toDef D).ty : SmtTerm), s)
  underGuards J fun c => match smtArgs c with
    | u :: us =>
      let h := smtHead c
      hs.flatMap fun q => if h = q.1 then
        (run.filter fun l => lamAtB D S q.2 l u us && noBinder (l.bodyT D S)).flatMap fun l =>
          condClause (notLam l u) (.eq c (substSmt (l.subst D us) (l.bodyT D S))) else []
    | [] => []

omit [ByResults] in
@[csimp] theorem ranClauses_eq_once : @ranClauses = @ranClausesOnce := by
  funext D S ss run J
  unfold ranClausesOnce
  split
  · next h =>
    rcases Bool.or_eq_true _ _ ▸ h with h | h <;> rw [List.isEmpty_iff.mp h]
    · simp only [ranClauses, List.flatMap_nil]
      exact List.flatMap_eq_nil_iff.mpr fun j _ => by split <;> rfl
    · simp only [ranClauses, List.filter_nil, List.flatMap_nil, ite_self]
      exact List.flatMap_eq_nil_iff.mpr fun j _ => by
        split
        · exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
        · rfl
  · simp only [underGuards_eq, ranClauses]
    refine congrArg (List.flatMap · J) (funext fun j => ?_)
    by_cases hg : __smtx_typeof j.1 = .Bool
    · rw [ite_eq_left hg]
      split
      · next u us hu =>
        rw [List.map_flatMap, List.flatMap_map]
        refine congrArg (List.flatMap · ss) (funext fun s => ?_)
        rw [← hu]
        simp only [eq_callT, hg, _root_.and_true]
        split
        · rw [List.map_flatMap]
          exact congrArg (List.flatMap · _) (funext fun l => condClause_not hg _ _)
        · rfl
      · rfl
    · simp only [hg, _root_.and_false, ite_false]
      split
      · exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
      · rfl

/-! ## Their soundness -/

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem calledClauses_ok (hty : LogosTyping) (hS : SigOk D S) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, SaysFail G O P D S p)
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
    simp only [__smtx_model_eval, failPair_called hS hw hC (hps p hp) hcl]
    rfl

theorem failTerms_ok {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) {V : ValSig}
    (hvals : ValsOk D M V.vals) {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, SaysFail G O P D S p)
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
  · exact .inr (called_of_failPair hw hC (hps p hp) hvs hus hf)

/-- `codeCall` gives the terms of the failures of the calls. -/
theorem codeCall_spec (hS : SigOk D S) {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, SaysFail G O P D S p)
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
  refine falseIff_congr (hpm.spec hw hC hvs hts) ?_
  constructor
  · rintro ⟨n, v, ⟨-, h⟩ | ⟨hA, -⟩⟩
    · exact ⟨n, v, (hpm.tenv n tenv vs).trans h⟩
    · rw [hpm.appH] at hA; cases hA
  · rintro ⟨n, v, h⟩
    exact ⟨n, v, .inl ⟨hpm.propH, (hpm.tenv n tenv vs).symm.trans h⟩⟩

theorem appFail_ok (hS : SigOk D S) {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, SaysFail G O P D S p) :
    CallOk G O P D S (appFail D ps) := by
  intro s hs M hw hC ts vs tenv hvs hts hv
  unfold appFail
  rcases h : codeCall D ps (fun _ _ => none) s.name ts with _ | t
  · rfl
  obtain ⟨b, hb, hbi⟩ := codeCall_spec hS hps (call := fun _ _ => none)
    (fun _ _ _ _ _ _ _ _ _ _ _ ht => by cases ht) s hs hw hC vs ts hvs hts tenv h
  rw [Option.getD_some, hb, hbi.mpr hv]

/-- The graph gives a value to the calls of the function `g` of `S`. -/
def Answers (G : Graph) (S : List Sig) (g : Id) : Prop :=
  ∀ s ∈ S, s.name = g → ∃ gg, G g = some gg ∧
    ∀ vs : List Value, vs.length = s.params.length → ∃ v, gg vs = .Ok v

/-- The graph gives a value to the calls of the function `g`, whatever its arguments are. -/
def Valued (G : Graph) (g : Id) : Prop := ∃ gg, G g = some gg ∧ ∀ vs : List Value, ∃ v, gg vs = .Ok v

/-- The graph of the link gives a value to the calls of the functions of the codes of lambdas. -/
theorem liftFns_valued {cd : Ty → Value → Int} {R : InputRead} {L : Link} {C : Inox.Lowered.Codes}
    {D : List Data} : ∀ g ∈ L.liftFns R, Valued (appGraph cd O R L C D) g := by
  intro g hg
  simp only [Link.liftFns, List.mem_filter, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none] at hg
  obtain ⟨hm, ⟨⟨⟨hT, hυ⟩, hmg⟩, hcs⟩, hfp⟩ := hg
  have key : ∀ {α : Type} {l : List (Id × α)}, l.lookup g = none → g ∉ l.map Prod.fst :=
    fun h hg => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      have := List.lookup_eq_none_iff.mp h p hp
      simp at this
  cases hlm : L.lm.lookup g with
  | some q => obtain ⟨ps, b, h⟩ := q; exact ⟨_, lam_graph hlm hT hυ hmg hcs, fun _ => ⟨_, rfl⟩⟩
  | none =>
    cases hl : (L.lc.lookup g <|> L.lf.lookup g) with
    | some q =>
      obtain ⟨ps, b, h⟩ := q
      exact ⟨_, lf_graph hl hT hυ hmg hcs hlm hfp, fun _ => ⟨_, rfl⟩⟩
    | none =>
      have h1 : L.lc.lookup g = none ∧ L.lf.lookup g = none := by
        cases h : L.lc.lookup g with
        | some q => rw [h] at hl; cases hl
        | none => rw [h] at hl; exact ⟨rfl, hl⟩
      simp only [List.map_append, List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exact absurd hm (key hlm)
      · exact absurd hm (key h1.1)
      · exact absurd hm (key h1.2)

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

/-- The functions of `recResp` have values at all values of the same SMT values, where they have one at some. -/
theorem recResp_ok [G.Reads] {R : InputRead} {r : TermSteps} {L : Link} (hO : O.Sound) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) (hFr : FreeOk G P (freeFns R r L)) (hA : SymsAns G L)
    (hGs : ∀ g, L.graphed R g = true → ∃ f, G g = some f ∧ SameAt f)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M) :
    RespOk G O P (dataOf r) (sigsR r) (recResp R r L) := by
  have hF := foData_of_source hsrc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have h0 : RespOk G O P (dataOf r) (sigsR r) (symNames (sigsR r) L ++ graphNames R r L) :=
    fun s hs hn n vs vs' v hvs hvs' he hv => (List.mem_append.mp hn).elim
      (fun hn => ⟨1, symNames_ok hA hS hs hn hvs'⟩)
      fun hn => graphNames_ok (dataOk_of_check hsrc'.1.1.1.1) hS hGs s hs hn n vs vs' v hvs hvs' he hv
  suffices h : ∀ (n : Nat) (Rs : List Id), RespOk G O P (dataOf r) (sigsR r)
      (respIter (dataOf r) (sigsR r) (symNames (sigsR r) L ++ graphNames R r L) (callDefs r (freeFns R r L)) n Rs) from
    h _ _
  intro n
  induction n with
  | zero => exact fun _ => h0
  | succ n ih =>
    intro Rs
    rw [respIter]
    split
    · next h =>
      exact respOk_of_keep hO hty hF hS hP hw hC h0 (defOk_callDefs hF hS hE hFr) (List.all_eq_true.mp h)
    · exact ih _

/-- The calls of a function whose body calls it with its own parameters have no value. -/
theorem selfCall_noValue {P : Program} {s : Sig} (hb : HasBody G P s (selfCall s)) :
    ∀ (k : Nat) (n : Int) (tenv : List TypeBinding) (vs : List Value) (v : Value), n.toNat ≤ k →
      fcall G O P n s.name [] tenv vs ≠ .Ok v
  | 0, n, tenv, vs, v, hk, h => by
    rw [fcall_zero (by omega)] at h; cases h
  | k + 1, n, tenv, vs, v, hk, h => by
    by_cases hn : n ≤ 0
    · rw [fcall_zero hn] at h; cases h
    rw [fcall_body hb hn] at h
    split at h
    · simp only [selfCall, fevalA] at h
      split at h
      · exact selfCall_noValue hb k _ _ _ _ (by omega) h
      all_goals cases h
    all_goals cases h

theorem sigOf_noVal (e : Equation) : (Inox.Bridge.sigOf e).noVal = none := by
  unfold Inox.Bridge.sigOf
  split <;> rfl

/-- The functions of `noVal` that no equation defines have no value, if the graph doesn't answer them. -/
theorem noVal_noValue {R : InputRead} {r : TermSteps} {L : Link} (hS : SigOk (dataOf r) (sigsR r)) {s : Sig}
    (hs : s ∈ sigsR r) (hn : s.noVal.isSome = true) (ha : s.app = false) (hf : s.fail = false)
    (hG : G s.name = none) (n : Int) (tenv : List TypeBinding) (vs : List Value) (v : Value) :
    fcall G O (linkProgram R r L) n s.name [] tenv vs ≠ .Ok v := by
  have hs : s ∈ freeSigs r := by
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
      rw [sigOf_noVal] at hn; cases hn
    · exact hs
  have hz : (s, selfCall s) ∈ (freeSigs r).zip (freeBodies R r L) := by
    have h : ∀ (f : Sig → Expr) (l : List Sig), s ∈ l → (s, f s) ∈ l.zip (l.map f) := by
      intro f l
      induction l with
      | nil => intro h; cases h
      | cons a l ih =>
        intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
    have := h (fun s => if s.noVal.isSome then selfCall s else (freeBody R L s).getD
      (if mergeFails r L s then .BooleanLiteral false else dfltBody (dataLiterals (dataOf r)) s)) _ hs
    simp only [hn, ite_true] at this
    exact this
  exact selfCall_noValue (hasBody_free hS.nodup hz (by simp [ha, hf]) hG) _ n tenv vs v (Nat.le_refl _)

theorem noValPairs_spec {S : List Sig} {p : Sig × Sig} (h : p ∈ noValPairs S) :
    p.1 ∈ S ∧ p.2 ∈ S ∧ p.1.noVal = some p.2.name ∧ p.1.app = false ∧ p.1.fail = false ∧ p.1.prop = false ∧
      p.2.app = false ∧ p.2.prop = false ∧ p.1.ret = .BooleanType ∧
        p.1.params.map Prod.snd = p.2.params.map Prod.snd := by
  obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp h
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', hs', h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  have hn := List.find?_some hs'
  simp only [beq_iff_eq] at hn
  exact ⟨hs, List.mem_of_find?_eq_some hs', by rw [hg, hn], h1, h2, h3, h4, h5, tyBeq_eq _ _ h6,
    tysBeq_eq _ _ h7⟩

/-- The functions of `callPairs` say where the calls of the others have no value. -/
theorem callPairs_ok [G.Reads] {R : InputRead} {r : TermSteps} {L : Link} (hO : O.Sound) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hE : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hFr : FreeOk G (linkProgram R r L) (freeFns R r L)) (hA : SymsAns G L)
    (hGs : ∀ g, L.graphed R g = true → ∃ f, G g = some f ∧ SameAt f)
    (hAns : ∀ g, L.answers g = false → G g = none) :
    ∀ p ∈ callPairs R r L, SaysFail G O (linkProgram R r L) (dataOf r) (sigsR r) p := by
  intro p hp
  unfold callPairs at hp
  simp only at hp
  split at hp
  · cases hp
  obtain ⟨hp, hc⟩ := List.mem_filter.mp hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
  obtain ⟨⟨hans, hR⟩, -⟩ := hc
  obtain ⟨hf, hg, hnv, ha, hfl, hpf, hag, hpg, hret, htys⟩ := noValPairs_spec hp
  have hten := call_tenv hP hg
  refine ⟨hf, hg, hpg, hag, hret, htys, hten, fun {M} hw hC {us vs} hvs hus => ?_⟩
  have hCF : CallFails G O (linkProgram R r L) (dataOf r) p.1 p.2 :=
    ⟨hnv, hret, htys, ha, hfl, hpf, fun n tenv vs v _ =>
      noVal_noValue hS hf (by rw [hnv]; rfl) ha hfl (hAns _ hans) n tenv vs v⟩
  refine ⟨decide (NoCall G O (linkProgram R r L) (dataOf r) p.2 vs), by
    rw [callT, eval_spine _ _ _ rfl, hus]
    exact (hC 0).2.2.2 p.1 hf p.2 hg hCF vs (by rw [htys]; exact hvs), ?_⟩
  rw [decide_eq_false_iff_not, NoCall]
  simp only [not_forall, ne_eq, not_not]
  constructor
  · rintro ⟨ws, n, tenv, v, hws, he, hv⟩
    exact recResp_ok hO hty hsrc hS hP hE hFr hA hGs hw hC p.2 hg hR n ws vs v hws hvs he.symm
      (.inl ⟨hpg, (hten n tenv ws).symm.trans hv⟩)
  · rintro ⟨n, v, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact ⟨vs, n, [], v, hvs, rfl, h⟩
    · rw [hag] at h; cases h

/-- A call of a function of an equation that has a value has the value of the term of the body at its arguments. -/
theorem eval_call_body [G.Reads] {P : Program} (hO : O.Sound) (hty : LogosTyping) {D : List Data} {S : List Sig}
    (hS : SigOk D S) (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {e : Equation} (hE : EqBody G O P D S e) (hr : e.unfolds = true) {us : List SmtTerm}
    (hpar : paramsB (ptys D (Inox.Bridge.sigOf e).params) us = true)
    (hnb : noBinder (tr D S (Inox.Bridge.sigOf e).params (Inox.Bridge.bodyOf e)) = true) {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs ((Inox.Bridge.sigOf e).params.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D)) {n : Int} {v : Value}
    (hc : fcall G O P n (Inox.Bridge.sigOf e).name [] [] vs = .Ok v) :
    __smtx_model_eval M (callT D (Inox.Bridge.sigOf e) us) =
      __smtx_model_eval M (substSmt (bindParams (ptys D (Inox.Bridge.sigOf e).params) us)
        (tr D S (Inox.Bridge.sigOf e).params (Inox.Bridge.bodyOf e))) := by
  obtain ⟨hb, hlk⟩ := hasBody_of_unfolds hE.2.1 hr
  have h := (call_eval hO hty hS hP hE.1 (ws := []) ⟨hb, hlk⟩ hE.2.2.1 hw (hC (n - 1)) hvs hc).2
  rw [eval_subst (params_of_paramsB hty hw hpar).1 M _ hnb, bindingValues_bindParams, hus, h, callT,
    eval_spine _ _ _ rfl, hus]
  exact (hC n).1 _ hE.1 hE.prop [] vs v hvs hc

theorem callFailClauses_ok [G.Reads] {P : Program} (hO : O.Sound) (hty : LogosTyping) (hTW : O.TypingWF P)
    {D : List Data} {S : List Sig} (hS : SigOk D S) (hF : FoData D) (hP : ProgTy G O D S P) {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) {V : ValSig} (hvals : ValsOk D M V.vals)
    {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, SaysFail G O P D S p)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, EqBody G O P D S e ∧ e.unfolds = true) {ts : List SmtTerm} :
    ∀ c ∈ callFailClauses D S V ps call eqs ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
  have hsp := hps p hp
  split at hc
  · cases hc
  next e he =>
  obtain ⟨hEB, hr⟩ := hE e (List.mem_of_find?_eq_some he)
  have hn := List.find?_some he
  simp only [beq_iff_eq] at hn
  have hpe : Inox.Bridge.sigOf e = p.2 := sig_eq_of_name hS.nodup hEB.1 hsp.memH hn
  obtain ⟨us, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  next A hA =>
  have hargs := valArgs_ok hvals hA
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    swap
    · cases hc
    next t ht =>
    refine condClause_ok hty hw ?_ c hc
    refine hargs.imp id fun ⟨vs, hvs, hus⟩ => ?_
    obtain ⟨b, h1, h2⟩ := hsp.spec hw hC hvs hus
    obtain ⟨b', h3, h4⟩ := failKWP_spec hO hty hTW hS hF hP hcall
      (B := [(Inox.Bridge.sigOf e, Inox.Bridge.bodyOf e)]) (fun q hq => by
        cases List.mem_singleton.mp hq
        exact ⟨hEB.1, hasBody_of_unfolds hEB.2.1 hr, hEB.2.2.1⟩) 1 p.2 hsp.memH hw hC vs us hvs hus [] ht
    have hbb : b = b' := by
      have h5 : (∃ n v, SRes G O P n p.2 vs v) ↔ ∃ n v, fcall G O P n p.2.name [] [] vs = .Ok v :=
        ⟨fun ⟨n, v, h⟩ => ⟨n, v, h.elim And.right fun h => by rw [hsp.appH] at h; cases h.1⟩,
          fun ⟨n, v, h⟩ => ⟨n, v, .inl ⟨hsp.propH, h⟩⟩⟩
      have := h2.trans (h5.trans h4.symm)
      cases b <;> cases b' <;> simp_all
    exact eval_eq_of_eq (by rw [h1, h3, hbb])
  · simp only at hc
    split at hc
    swap
    · cases hc
    next hnb =>
    simp only [Bool.and_eq_true] at hnb
    refine condClause_ok hty hw ?_ c hc
    by_cases hf : __smtx_model_eval M (callT D p.1 us) = .Boolean true
    · exact .inl ⟨_, List.mem_cons_self, hf⟩
    rcases hargs with ⟨g, hg, h⟩ | ⟨vs, hvs, hus⟩
    · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h⟩
    obtain ⟨b, hb, hbi⟩ := hsp.spec hw hC hvs hus
    obtain ⟨n, v, hv⟩ := hbi.mp (by cases b <;> simp_all)
    rw [← hpe] at hvs hv ⊢
    rcases hv with ⟨-, hv⟩ | ⟨h, -⟩
    · exact .inr (eval_eq_of_eq (eval_call_body hO hty hS hP hw hC hEB hr hnb.2 hnb.1 hvs hus hv))
    · rw [hpe, hsp.appH] at h; cases h

/-- The functions of `recTotals` have a value where they are called. -/
theorem recTotals_spec [G.Reads] {R : InputRead} {r : TermSteps} {L : Link} (hO : O.Sound) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) (hFr : FreeOk G P (freeFns R r L)) (hA : SymsAns G L)
    (hGs : ∀ g, L.graphed R g = true → ∃ f, G g = some f ∧ SameAt f)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P (dataOf r) (sigsR r) call) :
    CallSpec G O P (dataOf r) (sigsR r) (totalCall (recTotals R r L) call) := by
  intro s hs M hw hC vs ts hvs hts tenv t ht
  unfold totalCall at ht
  split at ht
  swap
  · exact hcall s hs hw hC vs ts hvs hts tenv ht
  next hg =>
  cases ht
  unfold recTotals at hg
  split at hg
  · cases hg
  obtain ⟨hg, hR⟩ := List.mem_filter.mp hg
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    Bool.not_eq_true'] at hR
  have hF := foData_of_source hsrc
  have hRs := recResp_ok (R := R) (L := L) hO hty hsrc hS hP hE hFr hA hGs hw hC
  obtain ⟨vs', he, hvs', n, v, hv⟩ := structFns_ok hO hty hF hS hP hw hC (defOk_callDefs hF hS hE hFr) hRs _
    (fun s hs hn vs hvs => ⟨vs, rfl, hvs, 1, symNames_ok hA hS hs hn hvs⟩) s hs hg vs hvs
  obtain ⟨m, v', hv'⟩ := hRs s hs hR.1 n vs' vs v hvs' hvs he hv
  rcases hv' with ⟨-, hv'⟩ | ⟨ha, -⟩
  · refine ⟨false, rfl, fun _ => ⟨m, v', ?_⟩, fun _ => rfl⟩
    rw [← hv']
    unfold fcallA
    simp only [bind_types_nil]
  · rcases hR.2 s hs with h | h
    · exact absurd rfl h
    · rw [h] at ha; cases ha

/-- The functions of no parameters that lift lambdas have values in the graph. -/
def LiftsAnswer (G : Graph) (L : Link) : Prop :=
  ∀ c ∈ L.lf.map Prod.fst, (L.la.lookup c).getD [] = [] → ∃ gc v, G c = some gc ∧ gc [] = .Ok v

/-- The graph of the link model gives values to the functions of no parameters that lift lambdas. -/
theorem liftsAnswer_link {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {vs : List Value}
    (hL : LamsLinked O R r L0 L G vs) : LiftsAnswer G L0 := by
  intro c hc ha
  obtain ⟨q, hq⟩ : ∃ q, L0.lf.lookup c = some q := by
    obtain ⟨⟨c', q⟩, hm, rfl⟩ := List.mem_map.mp hc
    refine Option.isSome_iff_exists.mp ?_
    rw [List.lookup_eq_findSome?, List.findSome?_isSome_iff]
    exact ⟨_, hm, by simp⟩
  have hls := hL.lifts
  obtain ⟨⟨ps, b, k⟩, hlk⟩ : ∃ q, (L.sig R).lams c = some q := by
    obtain ⟨Bs, rfl | rfl⟩ := hL.link <;> simp only [Link.sig, Link.withInBs, Link.withRefs, hq] <;>
      cases L0.lm.lookup c <;> cases L0.lc.lookup c <;> simp
  obtain ⟨-, v, -, gc, hgc, hv⟩ := (hls c ps b k hlk).2 [] [] (by
    rw [show (L.sig R).lamArgs c = [] by obtain ⟨Bs, rfl | rfl⟩ := hL.link <;> exact ha]; exact .nil)
  exact ⟨gc, v, hgc, hv⟩

/-- The functions of `totalFns` have a value everywhere in the graph of the link. -/
theorem totalFns_answer {L : Link} (hnf : ∀ p ∈ L.nf, NoAnswer G p.1 p.2)
    (hυ : ∀ f c g, (f, c) ∈ L.υ → L.ψ.lookup f = some g → ∃ gc v, G c = some gc ∧ gc [] = .Ok v)
    (hlf : LiftsAnswer G L)
    {Ps : Program}
    {K : CMap} {C : Ty → Inox.Lowered.Codes} {opn : Id → Inox.Joined.Mng} (hG : Inox.Rules.TysGraph opn G D O Ps K C L.tys)
    {R : InputRead} (hV : ∀ g ∈ L.liftFns R, Valued G g) :
    ∀ g ∈ totalFns S R L, Answers G S g := by
  intro g hg s hs hsg
  rcases List.mem_append.mp hg with hg | hg
  swap
  · obtain ⟨hg, hl⟩ := List.mem_filter.mp hg
    obtain ⟨gc, v, hgc, hv⟩ : ∃ gc v, G g = some gc ∧ gc [] = .Ok v := by
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨⟨f, c⟩, hp, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hp, hf⟩ := List.mem_filter.mp hp
        obtain ⟨g, hf⟩ := Option.isSome_iff_exists.mp hf
        exact hυ f c g hp hf
      · obtain ⟨hc, ha⟩ := List.mem_filter.mp hg
        exact hlf g hc (List.isEmpty_iff.mp ha)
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
  rcases List.mem_append.mp hg with hg | hg
  swap
  · obtain ⟨gg, h1, h2⟩ := hV g hg
    exact ⟨gg, h1, fun vs _ => h2 vs⟩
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
    ∃ vars, q.EnvOk D M [] vars ∧ ∀ c C xs s, LamHead D S q c C xs s → s.prop = false →
      (∃ f, HasV D f C ∧ trV D f = __smtx_model_eval M q.code) ∧
      ∀ f ws, HasV D f C → trV D f = __smtx_model_eval M q.code →
        List.Forall₂ (fun u p => HasV D u p.2) ws xs → Q s.name ws → ∃ ws' bs, ArgsAs D xs ws ws' bs ∧
        ((∃ n a, SRes G O P n s (f :: ws) a) ↔
          Val G O P (.Env [] (append_env bs vars)) (bodyOf q.eq))

section Lam
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- Where the body of the lambda of `q` has a value, the application of its code does. -/
theorem valuesOn_of_failsIn {q : LamCode} {M : SmtModel} {Q : Id → List Value → Prop}
    (h : q.FailsIn Q G O P D S M) :
    q.ValuesOn (!·.prop) (Q (sigOf q.eq).name) G O P D S M := fun hg => by
  obtain ⟨vars, hE, h⟩ := h hg
  refine ⟨vars, hE, fun c C xs s hh hs => ?_⟩
  obtain ⟨⟨f, hf, hfc⟩, h⟩ := h c C xs s hh (by simpa using hs)
  refine ⟨f, hf, hfc, fun ws hws hQ => ?_⟩
  obtain ⟨ws', bs, hw', hiff⟩ := h f ws hf hfc hws (hh.name ▸ hQ)
  exact ⟨ws', bs, hw', fun n v hv => hiff.mpr ⟨n, v, hv⟩⟩

/-- The term of the failure of the body of the lambda of `q`, with the terms of its constants in
place, is false exactly where the application of the code has a value. -/
theorem lamCode_failsIn [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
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
  obtain ⟨vars, hE, hf0⟩ := hq hg
  obtain ⟨ws', bs, hw', hiff⟩ := (hf0 c C xs s hh hp).2 f ws hf hfc hxs hQ
  obtain ⟨M', hwf', hC', hV', hsub⟩ :=
    lam_model (G := G) (O := O) (P := P) hty hS hh hw hE hf hfc hw'.ty (hus.trans hw'.same.symm) hpar
  have hEb := envTy_bounds hE.ty hw'.ty hw'.bind
  have htot : ∀ x T, (xs ++ q.ctx).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env [] (append_env bs vars))) x = .Ok v := by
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

/-- Where the application of the code of the lambda of `q` gives a value, nothing in the body of the lambda
fails: its failure term (`failO`), with the terms of its constants in place, is false. -/
theorem lamCode_noFail [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {q : LamCode} {c : Id} {C : Ty} {xs : List (Id × Ty)} {s : Sig}
    (hh : LamHead D S q c C xs s) (hq : q.Runs G O P D S M)
    (hg : __smtx_model_eval M q.guard = SmtValue.Boolean true) {us : List SmtTerm}
    (hpar : paramsB q.eq.params (q.code :: us) = true)
    (hcalled : Called G O P D S M (q.call D (q.code :: us)))
    {call : Id → List SmtTerm → SmtTerm} (hcall : CallOk G O P D S call)
    (hnb : noBinder (failO D S call (xs ++ q.ctx) (bodyOf q.eq)) = true) :
    __smtx_model_eval M (substSmt (q.subst D us) (failO D S call (xs ++ q.ctx) (bodyOf q.eq))) =
      .Boolean false := by
  obtain ⟨tys, vars, hE, hrun⟩ := hq hg
  obtain ⟨f, ws, n, a, hf, hfc, hus, hxs, hres⟩ := called_lam hS hh hcalled
  obtain ⟨ws', bs, m, a', hw', ha', -⟩ := hrun c C xs s hh f ws n a hf hfc hxs hres
  obtain ⟨M', hwf', hC', hV', hsub⟩ :=
    lam_model (G := G) (O := O) (P := P) hty hS hh hw hE hf hfc hw'.ty (hus.trans hw'.same.symm) hpar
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
  rw [hsub _ hnb]
  exact failO_ok hO hty hS hP hcall hh.body (envTy_bounds hE.ty hw'.ty hw'.bind) htot hwf'
    (fun m => hC' m (hC m)) (hV' bs hw'.bind) ⟨_, _, ha'⟩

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

theorem ranClauses_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hD : dataCheck D = true)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {ss : List Sig} (hss : ∀ s ∈ ss, s ∈ S)
    {run : List LamCode} (hrun : ∀ q ∈ run, q.Runs G O P D S M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    ∀ c ∈ ranClauses D S ss run J, __smtx_model_eval M c = .Boolean true := by
  intro d hd
  obtain ⟨j, hj, hd⟩ := List.mem_flatMap.mp hd
  split at hd
  swap
  · cases hd
  next u us _ =>
  obtain ⟨s, hs, hd⟩ := List.mem_flatMap.mp hd
  split at hd
  swap
  · cases hd
  next h =>
  obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨hq, hat⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true] at hat
  refine condClause_ok hty hw ?_ d hd
  rcases not_true_of_bool hty hw h.2 with hg | hg
  · exact .inl ⟨_, List.mem_cons_self, hg⟩
  have hcl := hJ j hj hg
  rw [h.1] at hcl ⊢
  rcases lamAt_spec hty hD hS hw (hss s hs) hat.1 with ⟨g, hg, h⟩ | ⟨hpar, hg, hu, c, C, hh⟩
  · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h⟩
  have hcl' : Called G O P D S M (q.call D (q.code :: us)) := by
    rw [LamCode.call, hh.ty_eq]
    exact Called.congr_head hcl hu
  obtain ⟨a, h1, h2⟩ := lamCode_unfold hO hty hS hP hw hC hh (hrun q hq) hg hpar hat.2 hcl'
  rw [LamCode.call, hh.ty_eq] at h1
  have hfst : __smtx_model_eval M (callT D s (u :: us)) = __smtx_model_eval M (callT D s (q.code :: us)) := by
    rw [callT, callT, eval_spine _ _ _ rfl, eval_spine _ _ _ rfl]
    simp only [List.map_cons, hu]
  exact .inr (eval_eq_of_eq (hfst.trans (h1.trans h2.symm)))

theorem lamClauses_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hD : dataCheck D = true)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {V : ValSig} (hvals : ValsOk D M V.vals)
    {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, SaysFail G O P D S p)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {run fail : List LamCode} (hrun : ∀ q ∈ run, q.Runs G O P D S M)
    {Q : Id → List Value → Prop} (hfail : ∀ q ∈ fail, q.FailsIn Q G O P D S M)
    {args : Sig × Sig → List Ty → SmtTerm → List SmtTerm → List (List SmtTerm)}
    (hQ : ∀ p ∈ ps, ∀ As u us f ws B, B ∈ args p As u us →
      List.Forall₂ (HasV D) (f :: ws) (p.2.params.map Prod.snd) → List.Forall₂ (HasV D) ws As →
      (u :: us).map (__smtx_model_eval M) = (f :: ws).map (trV D) →
      (∃ g ∈ B, __smtx_model_eval M g = .Boolean true) ∨ ∃ ws', List.Forall₂ (HasV D) ws' As ∧
        us.map (__smtx_model_eval M) = ws'.map (trV D) ∧ Q p.2.name ws') {ts : List SmtTerm} :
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
    have key : (∃ g ∈ callT D p.1 (u :: us) :: notLam q u ++ A, __smtx_model_eval M g = .Boolean true) ∨
        paramsB q.eq.params (q.code :: us) = true ∧ __smtx_model_eval M q.guard = .Boolean true ∧
          __smtx_model_eval M u = __smtx_model_eval M q.code ∧ (∃ c C, LamHead D S q c C q.lamPars p.2) ∧
          Called G O P D S M (callT D p.2 (u :: us)) := by
      by_cases hf : __smtx_model_eval M (callT D p.1 (u :: us)) = .Boolean true
      · exact .inl ⟨_, List.mem_cons_self, hf⟩
      rcases lamAt_spec hty hD hS hw hpp.memH hat with ⟨g, hg, h⟩ | ⟨hpar, hg, hu, hh⟩
      · exact .inl ⟨g, List.mem_cons_of_mem _ (List.mem_append_left _ hg), h⟩
      rcases hargs with ⟨g, hg, h⟩ | ⟨vs, hvs, hus⟩
      · exact .inl ⟨g, List.mem_cons_of_mem _ (List.mem_append_right _ hg), h⟩
      exact .inr ⟨hpar, hg, hu, hh, called_of_failPair hw hC hpp hvs hus hf⟩
    rcases List.mem_append.mp hd with hd | hd
    swap
    · simp only at hd
      split at hd
      swap
      · cases hd
      next hnb =>
      refine condClause_ok hty hw ?_ d hd
      rcases key with h | ⟨hpar, hg, hu, ⟨c, C, hh⟩, hcl⟩
      · exact .inl h
      have hcl' : Called G O P D S M (q.call D (q.code :: us)) := by
        rw [LamCode.call, hh.ty_eq]
        exact Called.congr_head hcl hu
      have h := lamCode_noFail hO hty hS hP hw hC hh (hrun q hq) hg hpar hcl' (appFail_ok hS hps) hnb
      exact .inr (by simp only [__smtx_model_eval, h]; rfl)
    split at hd
    swap
    · cases hd
    next hnb =>
    refine condClause_ok hty hw ?_ d hd
    rcases key with h | ⟨hpar, hg, hu, ⟨c, C, hh⟩, hcl⟩
    · exact .inl h
    have hcl' : Called G O P D S M (q.call D (q.code :: us)) := by
      rw [LamCode.call, hh.ty_eq]
      exact Called.congr_head hcl hu
    obtain ⟨a, h1, h2⟩ := lamCode_unfold hO hty hS hP hw hC hh (hrun q hq) hg hpar hnb hcl'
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
    have hvs0 := hvs
    rw [hh.tys] at hvs
    obtain ⟨f, ws0, hf, hws0, rfl⟩ := List.forall₂_cons_right_iff.mp hvs
    have hus0 := hus
    simp only [List.map_cons, List.cons.injEq] at hus
    rcases hQ _ hp _ _ _ _ _ _ hAB hvs0 hws0 hus0 with ⟨g, hg, h⟩ | ⟨ws, hws, hus', hQw⟩
    · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_right _ hg), h⟩
    replace hus := And.intro hus.1 hus'
    have hvs : List.Forall₂ (HasV D) (f :: ws) (p.2.params.map Prod.snd) := by
      rw [hh.tys]; exact .cons hf hws
    obtain ⟨b, h1, h2⟩ := hpp.spec hw hC hvs (us := u :: us)
      (by simp only [List.map_cons, hus.1, hus.2])
    obtain ⟨b', h3, h4⟩ := lamCode_failsIn hO hty hS hP hw hC hh hpp.propH (hfail q hq) hg hpar hf
      (hus.1.symm.trans hu) (List.forall₂_map_right_iff.mp hws) hQw hus.2 hcall
      hft hnb
    have hbb : b = b' := by
      have := h2.trans h4.symm
      cases b <;> cases b' <;> simp_all
    exact .inr (eval_eq_of_eq (by rw [h1, h3, hbb]))

theorem appFailClauses_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hD : dataCheck D = true)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {V : ValSig} (hvals : ValsOk D M V.vals)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {fail : List LamCode} {Q : LamCode → List Value → Prop}
    (hfail : ∀ q ∈ fail, LamCode.FailsOn (Q q) G O P D S q M)
    {args : LamCode → List Ty → List SmtTerm → List (List SmtTerm)}
    (hQ : ∀ q As us ws B, B ∈ args q As us → List.Forall₂ (HasV D) ws As →
      us.map (__smtx_model_eval M) = ws.map (trV D) →
      (∃ g ∈ B, __smtx_model_eval M g = .Boolean true) ∨ ∃ ws', List.Forall₂ (HasV D) ws' As ∧
        us.map (__smtx_model_eval M) = ws'.map (trV D) ∧ Q q ws') {ts : List SmtTerm} :
    ∀ c ∈ appFailClauses D S V call args fail ts, __smtx_model_eval M c = .Boolean true := by
  intro d hd
  unfold appFailClauses at hd
  split at hd
  · cases hd
  obtain ⟨sF, hsF, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨hsF, hsFf⟩ := List.mem_filter.mp hsF
  obtain ⟨us, -, hd⟩ := List.mem_flatMap.mp hd
  split at hd
  swap
  · cases hd
  next u us A hA =>
  obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨hq, hat⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true, List.any_eq_true] at hat
  obtain ⟨htys, s, hs, hat⟩ := hat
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
  rcases lamAt_spec hty hD hS hw hs hat with ⟨g, hg, h⟩ | ⟨hpar, hg, hu, c, C, hh⟩
  · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  have htys : sF.params.map Prod.snd = C :: q.lamPars.map Prod.snd := by
    rw [tysBeq_eq _ _ htys, hh.params]; rfl
  rcases valArgs_ok hvals hA with ⟨g, hg, h⟩ | ⟨vs, hvs, hus⟩
  · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_left _ hg), h⟩
  rw [htys] at hvs
  obtain ⟨f, ws0, hf, hws0, rfl⟩ := List.forall₂_cons_right_iff.mp hvs
  simp only [List.map_cons, List.cons.injEq] at hus
  rcases hQ _ _ _ _ _ hAB hws0 hus.2 with ⟨g, hg, h⟩ | ⟨ws, hws, hus', hQw⟩
  · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_right _ hg), h⟩
  obtain ⟨b, h1, h2⟩ := lamCode_fails hO hty hS hP hw hC hh (hfail q hq) hg hpar hsF hsFf htys
    (List.forall₂_map_right_iff.mp hws) hQw hus' hcall hft hnb
  refine .inr (eval_eq_of_eq ?_)
  rw [h2, ← h1, callT, eval_spine _ _ _ rfl, eval_spine _ _ _ rfl]
  simp only [List.map_cons, hu]

end Lam

/-! ## The lambdas of the query -/

/-- Whether the lowered body of the lambda of the equation `e`, whose applications `h` calls, has a value
only where the body `b` of the lambda of the input, of the parameters `ps`, has one: the lambda captures
the variables `as`, of the kinds `kd`, and has the parameters `xs` in the query. If `all` holds, this is at
all values of the types of the parameters, and otherwise at those of `CodeArgs`. The conditions `cnd` hold
in the closures of the lambda, and the constants `cs` of the lowered body may be read as calls
(`lamBodies`). -/
def bodyReflB (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (cs : List (Id × List Id))
    (cnd : List Expr) (e : Equation) (kd : Id → LK) (h : Id)
    (ps : List Param) (b : Expr) (as : List (Id × Id)) (xs : List (Id × Ty)) : Bool :=
  match (L.sig R).apps h with
  | some (ks, _) =>
    (!all || lamArgsB (dataOf r) (L.sig R).ctors (L.sig R).kinds (ctorInsts R L) ks (xs.map Prod.snd)) &&
    decide (ps.length = xs.length) &&
    (lamBodies cs xs (Inox.Bridge.bodyOf e)).any fun e' =>
    (opBodies L e' (b :: simpBodies R (condStep cnd (lamBodyStepRev R
      (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks b))) [] ps b)).any fun b =>
      reflB R (L.sig R) (qryFun R r L) 1000
        (lamBodyCtx (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks) b e'
  | none => false

/-- Whether the applications of the lambda of the equation `e`, whose code is an integer, fail exactly
where its body does: the body has a value only where that of the lambda of the input has one. If `all`
holds, they do at all values of the types of the parameters, and otherwise at those of `CodeArgs`. This is
where the condition `u` holds. -/
def lamCodeFailOkB (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (u : SmtTerm) (e : Equation) : Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  match (sigOf e).params with
  | (c, _) :: xs => match lamInfo L c with
    | some (false, ps, b, h) => bodyReflB all R r L (L.lmArgsW false) (lamCond R L (dataOf r)
        (sigsR r) Γ
        ((L.sig R).lamKind c) (lamCaps L c) ps u) e ((L.sig R).lamKind c) h ps b (lamCaps L c) xs
    | _ => false
  | [] => false

/-- Whether the applications of the lambda `l` of the body of a function fail exactly where its body
does (`bodyReflB`). -/
def liftFailOkB (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (l : LiftLam) : Bool :=
  match (L.sig R).lams l.sig.name, (sigOf l.eq).params with
  | some (ps, b, .code h), _ :: xs => bodyReflB all R r L (L.lmArgsW false) (liftCond R L (dataOf r) (sigsR r) l
      ps) l.eq ((L.sig R).lamKind l.sig.name) h ps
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
      liftFailOkB all R r L1 l && liftFailOkB all R r L2 l).map (·.code (dataOf r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))

/-- The applications of the code `j` of the function value `w` of a lambda fail exactly where the
lowered body of the lambda does (`bodyReflB`). -/
theorem failsIn_of_code [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {all : Bool} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs0 : List Value} (hD : Decides O R.program)
    (hTW : O.TypingWF R.program)
    (hL : LamsLinked O R r L0 L G vs0)
    (hF : Defines G (linkProgram R r L0) (qryFun R r L))
    {M : SmtModel} {q : LamCode} {h c : Id} {ps : List Param} {b b' : Expr} {xs : List (Id × Ty)}
    {kd : Id → LK} {as : List (Id × Id)} {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK} {x : Bool}
    {cnd : List Expr} (hbb : RunTo O R.program (BodyH O R.program
      (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks b) cnd) x b b')
    {cs : List (Id × List Id)} (hl : LamLow R L cs (dataOf r) q h ps b' (lamCapCtx kd as) xs Ts U ks k)
    (hpar : (sigOf q.eq).params = (c, .IntegerType) :: xs) (hname : (sigOf q.eq).name = h)
    (hr : bodyReflB all R r L cs cnd q.eq kd h ps b as xs = true)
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
    (hcs : Inox.Subst.ConstsOk G cs vars)
    (hcode : __smtx_model_eval M q.code = .Numeral j) :
    ∀ c C xs s, LamHead (dataOf r) (sigsR r) q c C xs s → s.prop = false →
      (∃ f, HasV (dataOf r) f C ∧ trV (dataOf r) f = __smtx_model_eval M q.code) ∧
      ∀ f ws, HasV (dataOf r) f C → trV (dataOf r) f = __smtx_model_eval M q.code →
        List.Forall₂ (fun u p => HasV (dataOf r) u p.2) ws xs → CodeArgs O R L all s.name ws → ∃ ws' bs, ArgsAs (dataOf r) xs ws ws' bs ∧
        ((∃ n a, SRes G O (linkProgram R r L0) n s (f :: ws) a) ↔
          Val G O (linkProgram R r L0) (.Env tys (append_env bs vars)) (bodyOf q.eq)) := by
  simp only [bodyReflB, hl.kinds, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨hargs, hlen⟩, hr⟩ := hr
  obtain ⟨e', he', hr⟩ := List.any_eq_true.mp hr
  obtain ⟨b2, hb2, hr⟩ := List.any_eq_true.mp hr
  have hb2 : RunTo O R.program (BodyH O R.program
      (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks b) cnd) false b2 b := by
    obtain ⟨b1, hb1, -, h1⟩ := runTo_of_opBodies (P := R.program) hO hb2
    refine runTo_trans h1 ?_
    rcases List.mem_cons.mp hb1 with rfl | hb1
    · exact runTo_refl
    · exact runTo_of_simpBodiesRev hO hL.steps hb1
  intro c0 C0 xs' s hh hsp
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  refine ⟨⟨.IntV j, trivial, hcode.symm⟩, fun f vs' hf hfc hvs hQ => ?_⟩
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
  have hback : AppsTo O R.program (BodyArgs (CtxH O R.program
      (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs'.map Prod.fst) ks b)) ps (.Env [] vs)) false
      (.ClosureV ps b2 (.Env [] vs)) w := fun hA ha => by
    obtain ⟨m, v, ha, he⟩ := appsTo_of_body hO hb2 (ps := ps) hcnd (fun h => ⟨_, h⟩) hA ha
    obtain ⟨m, ha⟩ := hap' ha
    exact ⟨m, v, ha, he⟩
  obtain ⟨gg, hgg, hiff⟩ := answer_iff hO hRsp hTW.toAnswered hD hL.sim hL.apps
    hF hl he' hr hlen hj hB hcd rfl (appsTo_of_body hO hbb hcnd hap) hback hE hcs
        hH hVk hbs'
  refine Iff.trans ⟨fun ⟨n, a, hres⟩ => ⟨a, ?_⟩, fun ⟨a, ha⟩ => ⟨1, a, .inl ⟨hsp, ?_⟩⟩⟩ hiff
  · rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hres; cases hres
      · rwa [Inox.Bridge.fcall_graph (hsn ▸ hgg) hn] at hres
    · cases he
      simp [fapplyA, Graph.Unfolds.app] at hres
  · rw [Inox.Bridge.fcall_graph (hsn ▸ hgg) (by decide)]
    exact ha

/-- **The applications of the codes of the lambdas of the bodies of functions fail exactly where their
bodies do**, in the graph of the link, where `liftFailOkB` accepts them. -/
theorem liftLam_failsIn [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {all : Bool} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs0 : List Value} (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    (hL : LamsLinked O R r L0 L G vs0) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hF : Defines G (linkProgram R r L0) (qryFun R r L))
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] {l : LiftLam}
    (h : liftOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) l = true)
    (hf : liftFailOkB all R r L l = true) :
    (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).FailsIn (CodeArgs O R L all) G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  intro hg
  obtain ⟨ps, b, h, c, xs, Ts, U, ks, k, b', vsI, vars, w, j, B, hlk, hpar, hname, hbb, hcnd, hl, hj, hB, hcd,
    hap, hap', hE, hcs, hEv, hcode⟩ := liftLam_at hO hRsp hD hTW hL hty hS hP hbs hEnv hw hcalls hV h hg
  simp only [liftFailOkB, hlk, hpar] at hf
  exact ⟨vars, hE, failsIn_of_code hO hRsp hD hTW hL hF
    hbb hl hpar hname hf hcnd hj hB hcd hap
    (fun ha => ⟨_, hap' ha⟩) hEv hcs hcode⟩

/-- **The applications of the codes of the lambdas of the query fail exactly where their bodies do**,
in the graph of the link, where `lamCodeFailOkB` accepts them, at the arguments of `CodeArgs`. -/
theorem lamCode_failsIn_link [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {all : Bool} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hF : Defines G (linkProgram R r L0) (qryFun R r L))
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
    lamLow_of_B hO hRsp hTW hL.steps (q := lamCodeOf (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e c C) hpar hlow
  obtain ⟨ws0, ws, B, hcv, hj, hB, hcd, hcap⟩ := lamVar_of_info hL hbs hi hf
  have hcode := hV c C hc _ hcv
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hC hcode
  obtain ⟨hCi, hname⟩ := hC
  obtain rfl : C = .IntegerType := by cases C <;> simp_all
  intro hg
  refine ⟨bs, ⟨hEnv, fun z T hz => ?_⟩, failsIn_of_code hO hRsp hD hTW hL hF hbb hl hpar hname hfe
    (lamCond_true hO hL hty hS hP hEnv hw hcalls hV (envOk_caps hcap) hg) hj hB hcd (fun h => ⟨_,
        h⟩) (fun h => ⟨_, h⟩) (envOk_caps hcap) (hL.names bs hbs) hcode⟩
  obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
  exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩

unseal Inox.Joined.Link.rtypSym in
theorem lamCodeFailOkB_inBs (all : Bool) (R : InputRead) (r : TermSteps) (L : Link)
    (bs : List Binding) : lamCodeFailOkB all R r (L.withInBs bs) = lamCodeFailOkB all R r L := by
  funext u e
  simp only [lamCodeFailOkB, bodyReflB, lamCond_inBs, sig_inBs]
  rfl

unseal Inox.Joined.Link.rtypSym in
theorem liftFailOkB_inBs (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    liftFailOkB all R r (L.withInBs bs) = liftFailOkB all R r L := by
  funext l
  simp only [liftFailOkB, bodyReflB, liftCond, lamCond_inBs, sig_inBs]
  rfl

unseal Inox.Joined.Link.rtypSym in
theorem lamCodeFailOkB_interps (all : Bool) (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : lamCodeFailOkB all { R with interps := is } r L = lamCodeFailOkB all R r L := by
  funext u e
  simp only [lamCodeFailOkB, bodyReflB, lamCond_interps, sig_interps, simpBodiesRev_interps, reflB_interps]
  rfl

theorem ctorInsts_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    ctorInsts { R with interps := is } L = ctorInsts R L := rfl

theorem kindVTy_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    kindVTy { R with interps := is } L = kindVTy R L := rfl

theorem bodyTys_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    bodyTys { R with interps := is } L = bodyTys R L := by
  funext Γ ps ys ks e
  simp only [bodyTys, opCtx, kindVTy_interps]

unseal Inox.Joined.Link.rtypSym in
theorem qryFun_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    qryFun { R with interps := is } r L = qryFun R r L := rfl

theorem lamFailOkB_interps (all : Bool) (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : lamFailOkB all { R with interps := is } r L = lamFailOkB all R r L := by
  funext u e
  simp only [lamFailOkB, sig_interps, simpBodiesRev_interps, reflB_interps, lamCond_interps,
    ctorInsts_interps, bodyTys_interps, qryFun_interps]

theorem lamFailsOf_interps (all : Bool) (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : lamFailsOf all { R with interps := is } r L = lamFailsOf all R r L := by
  simp only [lamFailsOf, lamCodesOf_interps, lamFailOkB_interps, withRefs_interps]

unseal Inox.Joined.Link.rtypSym in
theorem lamCodeFailsOf_interps (all : Bool) (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : lamCodeFailsOf all { R with interps := is } r L = lamCodeFailsOf all R r L := by
  have h3 : ∀ L', liftFailOkB all { R with interps := is } r L' = liftFailOkB all R r L' := fun L' => by
    funext l
    simp only [liftFailOkB, bodyReflB, liftCond, lamCond_interps, sig_interps, simpBodiesRev_interps, reflB_interps]
    rfl
  simp only [lamCodeFailsOf, lamCodesOf_interps, lamCodeFailOkB_interps, h3, liftsOf_interps, withRefs_interps]

unseal Inox.Joined.Link.rtypSym in
theorem qryFun_inBs (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    qryFun R r (L.withInBs bs) = qryFun R r L := rfl

unseal Inox.Joined.Link.rtypSym in
theorem qryFun_ur (R : InputRead) (r : TermSteps) (L : Link) (ur : List (Id × List Id × Id × Expr)) :
    qryFun R r { L with ur := ur } = qryFun R r L := rfl

unseal Inox.Joined.Link.rtypSym in
theorem qryFun_withRefs (R : InputRead) (r : TermSteps) (L : Link) :
    qryFun R r (L.withRefs R r) = qryFun R r L := rfl

/-- The applications of the codes of `lamCodeFailsOf` fail exactly where the bodies do. -/
theorem lamCodeFailsOf_ok [Inox.Bridge.FunTyping] (all : Bool) {O : Oracle} (hO : O.Sound) (hR : O.Respects)
    {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value}
    (hG : G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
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
    ∀ q ∈ lamCodeFailsOf all R r L0,
      q.FailsIn (CodeArgs O R L0 all) G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  intro q hq
  have hD : Decides O R.program := decides hO hR hTW _
  have hQ : CodeArgs O R L0 all = CodeArgs O R L all := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> rfl
  rw [hQ]
  have hF0 : Defines G (linkProgram R r L0) (qryFun R r L) := by
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · rw [qryFun_inBs, qryFun_ur]; exact hF
    · rw [qryFun_inBs, qryFun_withRefs]; exact hF
  rcases List.mem_append.mp hq with hq | hq
  swap
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hl', hl⟩ := List.mem_filter.mp hl
    simp only [Bool.and_eq_true] at hl
    refine liftLam_failsIn hO hR hD hTW hL hty hS hP hF0 hbs hEnv hw hcalls hV (liftsOf_ok hL hl') ?_
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact (congrFun (liftFailOkB_inBs all R r _ _) l).trans hl.1
    · exact (congrFun (liftFailOkB_inBs all R r _ _) l).trans hl.2
  obtain ⟨hq, hf⟩ := List.mem_filter.mp hq
  obtain ⟨u, e, he, hqe⟩ := lamCodesOf_ok hL hq
  obtain ⟨rfl, rfl⟩ := lamCode_eq hqe
  simp only [Bool.and_eq_true] at hf
  refine lamCode_failsIn_link hO hR hD hTW hL hty hS hP hF0 hbs hEnv hw hcalls hV he ?_ hqe
  obtain ⟨_, rfl | rfl⟩ := hL.link
  · exact (congrFun (congrFun (lamCodeFailOkB_inBs all R r _ _) _) _).trans hf.1
  · exact (congrFun (congrFun (lamCodeFailOkB_inBs all R r _ _) _) _).trans hf.2

/-! ## The clauses of the query -/

/-- The terms of the script `r`: of its base clauses, of the definitions of its fresh symbols and of its
facts. -/
def scriptTerms (r : TermSteps) : List SmtTerm :=
  distinctSubterms ((extend r.base r.fresh ++ r.facts).map __eo_to_smt)

/-- The failures of the applications by `ps` in the script `r` to a constant that nothing defines, neither a
step nor the base clauses but one that says that it is itself, as for one that a step types: the model may choose it as an argument where the function value isn't of a type
(`Inox.Certify.witsOf`), so that the clauses say where the application fails also if the script doesn't, as
for functions that are total. -/
def choiceFails (r : TermSteps) (ps : List (Sig × Sig)) : List SmtTerm :=
  let steps := addClauseNames {} (r.fresh.map (·.const))
  let base := addClauseNames {} (r.base.filter fun t => match __eo_to_smt t with
    | .eq a b => !smtBEq.beq a b
    | _ => true)
  let free : SmtTerm → Bool
    | .UConst _ .Bool => false
    | .UConst n _ => !steps.contains n && !base.contains n
    | _ => false
  let D := dataOf r
  (scriptTerms r).flatMap fun t =>
    let us := smtArgs t
    if us.tail.any free then
      ps.filterMap fun p => if t = callT D p.2 us then some (callT D p.1 us) else none
    else []

/-- The functions of the query that no equation defines and that the link lowers from the input, with
their bodies, where the graph of the link model doesn't answer their calls (`Link.answers`) and the
bodies check no refinements of their results. -/
def freeFailBodies (R : InputRead) (r : TermSteps) (L : Link) : List (Sig × Expr) :=
  ((freeSigs r).zip (freeBodies R r L)).filter fun (s, b) =>
    !s.app && !s.fail && !L.answers s.name && (splitRefs b).1.isEmpty && (kind (dataOf r) s.ret).isSome &&
      infer (dataOf r) (sigsR r) s.params b == kind (dataOf r) s.ret

/-- What gives the terms of whether calls have no value (`FailCalls.call`): the declarations, the functions of the failures
for the applications of codes, the functions that always have a value, those that have one since they recurse on smaller
arguments, and those that say where the calls of others have no value, made when a call needs them, and the bodies. These are made once, and not for each call. -/
structure FailCalls where
  D : List Data
  S : List Sig
  codes : List (Sig × Sig)
  total : List Id
  desc : Thunk (List Id)
  calls : Thunk (List (Sig × Sig))
  bodies : List (Sig × Expr)

/-- The term of whether the call of a function has no value: that of the functions of the failures for the applications of
codes, none for the functions that always have one, among them those of `T`, and the failure of the body at the arguments
for the functions that have a body. -/
def FailCalls.callT (c : FailCalls) (T : List Id) : Id → List SmtTerm → Option SmtTerm :=
  let B := c.bodies.filter fun p => !T.contains p.1.name
  failKWP c.D c.S (codeCall c.D c.codes (totalCall c.total (totalCall T fun _ _ => none))) B (B.length + 1)

/-- `FailCalls.callT`, where the functions of `c.calls` say where the calls of the others have no value. -/
def FailCalls.callN (c : FailCalls) (T : List Id) : Id → List SmtTerm → Option SmtTerm :=
  let ps := c.calls.get
  let B := c.bodies.filter fun p => !(T.contains p.1.name || ps.any (·.2.name == p.1.name))
  failKWP c.D c.S (codeCall c.D c.codes (codeCall c.D ps (totalCall c.total (totalCall T fun _ _ => none)))) B (B.length + 1)

/-- The term of whether the call of the function `g` at the terms `ts` has no value: the failure of its body, which is what
the solver has, and where a body calls itself, that the functions of `desc` always have a value, or what the functions of
`calls` say. -/
def FailCalls.call (c : FailCalls) (g : Id) (ts : List SmtTerm) : Option SmtTerm :=
  match c.callT [] g ts with
  | some t => some t
  | none => match if c.desc.get.isEmpty then none else c.callT c.desc.get g ts with
    | some t => some t
    | none => if c.calls.get.isEmpty then none else c.callN c.desc.get g ts

/-- `FailCalls` for the functions of the query: the failures for the applications of codes (`failPairsOf`), the functions that
always have a value (`totalFns`, `recTotals`), those that say where calls have none (`callPairs`), and the bodies of an equation of the query or of the link
(`freeFailBodies`). -/
def codeFailTab (R : InputRead) (r : TermSteps) (L : Link) : FailCalls where
  D := dataOf r
  S := sigsR r
  codes := failPairsOf (sigsR r) L.nf
  total := totalFns (sigsR r) R L
  desc := Thunk.mk fun _ => recTotals R r L
  calls := Thunk.mk fun _ => callPairs R r L
  bodies := failBodies r ++ freeFailBodies R r L

/-- The applications of codes that the script `r` says the failures of, or that are of `choiceFails`, and those of the codes `zs`
to the same arguments, given what `V` knows of the values of the terms (`failTerms`). -/
def codeFailTerms (r : TermSteps) (L : Link) (V : ValSig) (zs : List SmtTerm) : List AppTerm :=
  let ps := failPairsOf (sigsR r) L.nf
  if ps.isEmpty then [] else
    failTerms (dataOf r) V ps zs (scriptTerms r ++ choiceFails r ps)

/-- The equalities of `ts` with a term of `zs` as a side, each as a clause that says that it implies the
equality with its sides the other way around: `lamClauses` has the code of the lambda on the right, and
the solver has the sides in the order in which it compares the two function values. -/
def flipClauses (zs ts : List SmtTerm) : List SmtTerm :=
  ts.filterMap fun
    | .eq a b =>
      if (zs.contains a ∨ zs.contains b) ∧ __smtx_typeof a ≠ .RegLan ∧ __smtx_typeof a ≠ .None then
        some (.imp (.eq a b) (.eq b a)) else none
    | _ => none

theorem flipClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {zs ts : List SmtTerm} :
    ∀ c ∈ flipClauses zs ts, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next a b =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
  obtain ⟨⟨-, ha⟩, rfl⟩ := hc
  rw [__smtx_model_eval, __smtx_model_eval, __smtx_model_eval]
  obtain ⟨e, he⟩ := eval_eq_bool' (__smtx_model_eval M a) (__smtx_model_eval M b)
  cases e with
  | false =>
    obtain ⟨e', he'⟩ := eval_eq_bool' (__smtx_model_eval M b) (__smtx_model_eval M a)
    rw [he, he']
    cases e' <;> rfl
  | true =>
    rw [he, Inox.TypedTerms.eval_eq_of_def hty hw ha.1 ha.2 he, Inox.Fresh.eval_eq_self]
    rfl

/-- The application `t` with `b` in the place of one of its arguments `a`, for each of these. -/
def argsAt (a b : SmtTerm) : SmtTerm → List SmtTerm
  | .Apply f x => if plainHead f then
      (if smtBEq.beq x a then [.Apply f b] else []) ++ (argsAt a b f).map (.Apply · x) else []
  | _ => []

theorem argsAt_plain {a b : SmtTerm} : ∀ {t u : SmtTerm}, u ∈ argsAt a b t → plainHead u = true := by
  intro t u hu
  cases t <;> try cases hu
  simp only [argsAt] at hu
  split at hu
  · rcases List.mem_append.mp hu with hu | hu
    · split at hu
      · rw [List.mem_singleton.mp hu]; rfl
      · cases hu
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hu; rfl
  · cases hu

theorem argsAt_eval {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M a = __smtx_model_eval M b) : ∀ {t u : SmtTerm}, u ∈ argsAt a b t →
      __smtx_model_eval M t = __smtx_model_eval M u
  | .Apply f x, u, hu => by
    simp only [argsAt] at hu
    split at hu
    · next hf =>
      rcases List.mem_append.mp hu with hu | hu
      · split at hu
        · next e =>
          rw [List.mem_singleton.mp hu, eval_apply_plain M hf, eval_apply_plain M hf,
            (smtBEq_iff _ _).mp e, h]
        · cases hu
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
        rw [eval_apply_plain M hf, eval_apply_plain M (argsAt_plain hg), argsAt_eval h hg]
    · cases hu

/-- The applications in `ts` to two of the codes `zs` that an equality of `ts` compares are equal
where it
holds: the function values of two lambdas are then the same, as an argument and as what is applied. -/
def argClauses (zs ts : List SmtTerm) : List SmtTerm :=
  let as := ts.filter fun t => (t matches .Apply _ _) && !(__smtx_typeof t matches .FunType _ _)
  ts.flatMap fun
    | .eq a b =>
      if zs.contains a ∧ zs.contains b ∧ __smtx_typeof a ≠ .RegLan ∧ __smtx_typeof a ≠ .None then
        as.flatMap fun t => ((argsAt a b t).filter (as.contains ·)).map fun u =>
          .imp (.eq a b) (.eq t u)
      else []
    | _ => []

theorem argClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {zs ts : List SmtTerm} :
    ∀ c ∈ argClauses zs ts, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next a b =>
  split at hc
  swap
  · cases hc
  next ha =>
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
  rw [__smtx_model_eval, __smtx_model_eval, __smtx_model_eval]
  obtain ⟨e, he⟩ := eval_eq_bool' (__smtx_model_eval M a) (__smtx_model_eval M b)
  cases e with
  | false =>
    obtain ⟨e', he'⟩ := eval_eq_bool' (__smtx_model_eval M t) (__smtx_model_eval M u)
    rw [he, he']
    cases e' <;> rfl
  | true =>
    rw [he, argsAt_eval (Inox.TypedTerms.eval_eq_of_def hty hw ha.2.2.1 ha.2.2.2 he)
      (List.mem_of_mem_filter hu), Inox.Fresh.eval_eq_self]
    rfl

/-- The clauses of the failures of the applications of codes that the script `r` says, where `J` are
calls that have values where their guards hold, and the applications of the lambdas `run` run their
bodies: `calledClauses` and `lamClauses`, with the equalities of the codes of `run` either way around
(`flipClauses`), and the applications to codes of `run` that are equal (`argClauses`), and, for the
applications whose failures it has no function for, `ranClauses`. Those of the calls that functions say to have no
value (`callPairs`) are `calledClauses` and `callFailClauses`. -/
def codeFailClauses (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (J : List (SmtTerm × SmtTerm)) (run : List LamCode) : List SmtTerm :=
  let ps := failPairsOf (sigsR r) L.nf
  ranClauses (dataOf r) (sigsR r) ((sigsR r).filter fun s => ps.all (·.2.name != s.name)) run J ++
  (let cs := callPairs R r L
  if cs.isEmpty then [] else
    calledClauses (dataOf r) cs J ++ callFailClauses (dataOf r) (sigsR r) V cs (codeFailTab R r L).call
      ((funEqs r).filter (·.unfolds)) (scriptTerms r)) ++
  if ps.isEmpty then [] else
    calledClauses (dataOf r) ps J ++
      lamClauses (dataOf r) (sigsR r) V ps
        (codeFailTab R r L).call (fun _ _ _ _ => [[]]) run (lamCodeFailsOf true R r L)
        (scriptTerms r ++ choiceFails r ps) ++
      (flipClauses (run.map (·.code)) (scriptTerms r) ++
        argClauses (run.map (·.code)) (scriptTerms r))

unseal Inox.Joined.Link.rtypSym in
theorem codeFailTab_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    (codeFailTab { R with interps := is } r L).call = (codeFailTab R r L).call := rfl

unseal Inox.Joined.Link.rtypSym in
theorem callPairs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    callPairs { R with interps := is } r L = callPairs R r L := by
  have h1 : recResp { R with interps := is } r L = recResp R r L := rfl
  have h2 : recTotals { R with interps := is } r L = recTotals R r L := rfl
  unfold callPairs
  rw [h1, h2]

theorem codeFailClauses_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : ValSig) (J : List (SmtTerm × SmtTerm)) (run : List LamCode) :
    codeFailClauses { R with interps := is } r L V J run = codeFailClauses R r L V J run := by
  simp only [codeFailClauses, lamCodeFailsOf_interps, codeFailTab_interps, callPairs_interps]

section
variable [FunTyping] {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

theorem codeFailTerms_ok [G.Reads] (hL : LinkTruth O R r L G) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M) {V : ValSig}
    (hvals : ValsOk (dataOf r) M V.vals) {zs : List SmtTerm} :
    AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M (codeFailTerms r L V zs) := by
  unfold codeFailTerms
  simp only
  split
  · intro a ha; cases ha
  · exact failTerms_ok hw hC hvals (saysFail_of (failPairsOf_ok fun p hp => (hL.fails p hp).2))

theorem callT_spec [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    (hTW : O.TypingWF (linkProgram R r L)) {Ps : Program} {K : CMap} {C : Ty → Inox.Lowered.Codes} {opn : Id → Inox.Joined.Mng}
    (hG : Inox.Rules.TysGraph opn G (dataOf r) O Ps K C L.tys)
    (hV : ∀ g ∈ L.liftFns R, Valued G g)
    (hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hAns : ∀ g, L.answers g = false → G g = none) (hlf : LiftsAnswer G L)
    {T : List Id} (hT : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (totalCall T fun _ _ => none)) :
    CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) ((codeFailTab R r L).callT T) :=
  failKWP_spec hO hty hTW hS (foData_of_source hsrc) hP
    (codeCall_spec hS (saysFail_of (failPairsOf_ok fun p hp => (hL.fails p hp).2))
      (totalCall_spec (totalFns_answer (fun p hp => (hL.fails p hp).2)
        (fun f c g hf hg => by
          obtain ⟨⟨⟨f', tps, T⟩, hx⟩, h⟩ := hL.codes f c g hf hg
          obtain ⟨gc, j, hgc, hj, -⟩ := h f' tps T hx
          exact ⟨gc, _, hgc, hj⟩)
        hlf hG hV)
        hT))
    (B := (failBodies r ++ freeFailBodies R r L).filter fun p => !T.contains p.1.name) (fun p hp => by
      rcases List.mem_append.mp (List.mem_of_mem_filter hp) with hp | hp
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        obtain ⟨he, hr⟩ := List.mem_filter.mp he
        exact ⟨(hEB e he).1, hasBody_of_unfolds (hEB e he).2.1 hr,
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

theorem callN_spec [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    (hTW : O.TypingWF (linkProgram R r L)) {Ps : Program} {K : CMap} {C : Ty → Inox.Lowered.Codes} {opn : Id → Inox.Joined.Mng}
    (hG : Inox.Rules.TysGraph opn G (dataOf r) O Ps K C L.tys)
    (hV : ∀ g ∈ L.liftFns R, Valued G g)
    (hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hAns : ∀ g, L.answers g = false → G g = none) (hlf : LiftsAnswer G L)
    (hFr : FreeOk G (linkProgram R r L) (freeFns R r L)) (hA : SymsAns G L)
    {T : List Id} (hT : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (totalCall T fun _ _ => none)) :
    CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) ((codeFailTab R r L).callN T) :=
  failKWP_spec hO hty hTW hS (foData_of_source hsrc) hP
    (codeCall_spec hS (saysFail_of (failPairsOf_ok fun p hp => (hL.fails p hp).2))
      (codeCall_spec hS (callPairs_ok hO hty hsrc hS hP hEB hFr hA hL.same hAns) (totalCall_spec (totalFns_answer (fun p hp => (hL.fails p hp).2)
        (fun f c g hf hg => by
          obtain ⟨⟨⟨f', tps, T⟩, hx⟩, h⟩ := hL.codes f c g hf hg
          obtain ⟨gc, j, hgc, hj, -⟩ := h f' tps T hx
          exact ⟨gc, _, hgc, hj⟩)
        hlf hG hV)
        hT)))
    (B := (failBodies r ++ freeFailBodies R r L).filter fun p =>
      !(T.contains p.1.name || (callPairs R r L).any (·.2.name == p.1.name))) (fun p hp => by
      rcases List.mem_append.mp (List.mem_of_mem_filter hp) with hp | hp
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        obtain ⟨he, hr⟩ := List.mem_filter.mp he
        exact ⟨(hEB e he).1, hasBody_of_unfolds (hEB e he).2.1 hr,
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

theorem codeFailTab_spec [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    (hTW : O.TypingWF (linkProgram R r L)) {Ps : Program} {K : CMap} {C : Ty → Inox.Lowered.Codes} {opn : Id → Inox.Joined.Mng}
    (hG : Inox.Rules.TysGraph opn G (dataOf r) O Ps K C L.tys)
    (hV : ∀ g ∈ L.liftFns R, Valued G g)
    (hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hAns : ∀ g, L.answers g = false → G g = none) (hlf : LiftsAnswer G L)
    (hFr : FreeOk G (linkProgram R r L) (freeFns R r L)) (hA : SymsAns G L) :
    CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (codeFailTab R r L).call := by
  have hn : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) fun _ _ => none :=
    fun _ _ _ _ _ _ _ _ _ _ _ ht => by cases ht
  intro s hs M hw hC vs ts hvs hts tenv t ht
  unfold FailCalls.call at ht
  split at ht
  · next h =>
    cases ht
    exact callT_spec hO hty hsrc hS hP hL hTW hG hV hEB hAns hlf (T := [])
      (fun s hs M hw hC vs ts hvs hts tenv t ht => by simp [totalCall] at ht) s hs hw hC vs ts hvs hts tenv h
  have hrec := recTotals_spec hO hty hsrc hS hP hEB hFr hA hL.same hn
  split at ht
  · next h =>
    cases ht
    split at h
    · cases h
    · exact callT_spec hO hty hsrc hS hP hL hTW hG hV hEB hAns hlf hrec s hs hw hC vs ts hvs hts tenv h
  split at ht
  · cases ht
  · exact callN_spec hO hty hsrc hS hP hL hTW hG hV hEB hAns hlf hFr hA hrec s hs hw hC vs ts hvs hts tenv ht

theorem codeFailClauses_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hTW : O.TypingWF (linkProgram R r L))
    (hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hAns : ∀ g, L.answers g = false → G g = none)
    (hFr : FreeOk G (linkProgram R r L) (freeFns R r L)) (hA : SymsAns G L)
    (hL : LinkTruth O R r L G) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J)
    (hcall : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (codeFailTab R r L).call) {run : List LamCode}
    (hrun : ∀ q ∈ run, q.Runs G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    (hfail : ∀ q ∈ lamCodeFailsOf true R r L,
      q.FailsIn (CodeArgs O R L true) G O (linkProgram R r L) (dataOf r) (sigsR r) M) :
    ∀ c ∈ codeFailClauses R r L V J run, __smtx_model_eval M c = .Boolean true := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hps := saysFail_of (O := O) (P := linkProgram R r L) (D := dataOf r)
    (failPairsOf_ok (S := sigsR r) fun p hp => (hL.fails p hp).2)
  intro c hc
  unfold codeFailClauses at hc
  simp only at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact ranClauses_ok hO hty hsrc'.1.1.1.1 hS hP hw hC (fun s hs => List.mem_of_mem_filter hs) hrun hJ c hc
    · split at hc
      · cases hc
      have hcs := callPairs_ok hO hty hsrc hS hP hEB hFr hA hL.same hAns
      rcases List.mem_append.mp hc with hc | hc
      · exact calledClauses_ok hty hS hw hC hcs hJ c hc
      · exact callFailClauses_ok hO hty hTW hS (foData_of_source hsrc) hP hw hC hvals hcs hcall
          (fun e he => ⟨hEB e (List.mem_of_mem_filter he), (List.mem_filter.mp he).2⟩) c hc
  split at hc
  · cases hc
  · rcases List.mem_append.mp hc with hc | hc
    swap
    · exact (List.mem_append.mp hc).elim (flipClauses_hold hty hw c) (argClauses_hold hty hw c)
    rcases List.mem_append.mp hc with hc | hc
    · exact calledClauses_ok hty hS hw hC hps hJ c hc
    · exact lamClauses_ok hO hty hsrc'.1.1.1.1 hS hP hw hC hvals hps hcall hrun hfail
        (fun _ _ _ _ _ _ ws _ _ _ hws hus => .inr ⟨ws, hws, (List.cons.inj hus).2, .inl rfl⟩) c hc

end

end Inox.Certify
