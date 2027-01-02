/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.NestClauses
public import Inox.Joined.QuotInvs
public import Inox.Certify.DefClauses
public import Inox.Certify.QuotientRules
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
# The results of the applications of function values

The graph of a query with quotients answers the dispatchers of function values with what the results of the
applications in the input are lowered to (`QuotBase.disp`). So the parts of these results of a quotient are their
own classes, and those of a sort with an invariant satisfy it, as the parts of the variables do (`GoodParts`).
`appClausesWith` states both of the applications that have values, for the terms of the steps that are such an
application, or a symbol that is defined as one, and for their fields (`rootTy`); `appPartsX` gives the clauses for the
link of an input, and `appPartsX_holds` proves them.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Joined (PartOf)

section Check
variable (D : List Data) (S : List Sig)

/-- The calls of `J` of the functions `gs`, with their guards and the types of their results. -/
def appRoots (gs : List Id) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm × Ty) :=
  let S := S.filter fun s => gs.contains s.name && !s.app && !s.prop
  if S.isEmpty then [] else J.filterMap fun (g, c) =>
    match S.find? fun s => decide (smtHead c = ClassShape.head D s) with
    | some s => if decide (__smtx_typeof g = .Bool) then some (g, c, s.ret) else none
    | none => none

/-- The terms of `ts` that are the call `c` by the normal forms `norm`, and the symbols that `defs` defines as one. -/
def rootSyms (norm : SmtTerm → SmtTerm) (ts : List SmtTerm) (defs : List (SmtTerm × SmtTerm)) (c : SmtTerm) :
    List SmtTerm :=
  let n := norm c
  let same := fun t => decide (smtHead t = smtHead c) && decide (norm t = n)
  ts.filter same ++ (defs.filter fun p => same p.2).map Prod.fst

/-- The type `T` for the terms `rs`. -/
def symTy (rs : List SmtTerm) (T : Ty) (t : SmtTerm) : Option Ty := if rs.any fun u => decide (u = t) then some T else none

/-- The items of the quotient `q` of the terms `rs` of the type `T` that have values where `g` holds: these terms
and their fields among the terms `ts`. -/
def appItems (q : ClassSig) (k : ClassShape) (ts rs : List SmtTerm) (g : SmtTerm) (T : Ty) :
    List (List SmtTerm × SmtTerm × SmtTerm) :=
  ((if tyBeq T (.ADTType q.d []) then rs.map fun t => ([], t, k.sel t) else []) ++
    fieldItems D q k (symTy rs T) ts).map fun (p : List SmtTerm × SmtTerm × SmtTerm) => (guardTests g ++ p.1, p.2)

/-- The calls among the terms `ts` of the invariants `is` on the terms `rs` of the type `T`, and on their fields,
under the guard `g`. -/
def appInvs (is : List (Id × Id)) (ts rs : List SmtTerm) (g : SmtTerm) (T : Ty) : List SmtTerm :=
  let is := is.filterMap fun (i, d) => (S.find? fun s => s.name == i && !s.prop &&
    tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [.ADTType d []])).map (·, d)
  ts.filterMap fun t => match t with
    | .Apply f a => match is.find? fun p => decide (f = ClassShape.head D p.1) with
      | some (_, d) => if decide (__smtx_typeof (.Apply f a) = .Bool) then match rootTy D (symTy rs T) a with
          | some (gs, T') => if tyBeq T' (.ADTType d []) then some (impsOf (guardTests g ++ gs) (.Apply f a)) else none
          | none => none
        else none
      | none => none
    | _ => none

/-- The clauses of the applications of the functions `gs` among the calls `J`: the classes of the quotients `qs`,
and the invariants `is`, of their results and of the fields of these among the terms `ts`. -/
def appClausesWith (Γ : List (Id × Ty)) (gs : List Id) (qs : List ClassSig) (is : List (Id × Id))
    (norm : SmtTerm → SmtTerm) (defs : List (SmtTerm × SmtTerm)) (ts : List SmtTerm) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  let Rs := (appRoots D S gs J).map fun (g, c, T) => (g, rootSyms norm ts defs c, T)
  (if dataCheck D then Rs.flatMap fun (g, rs, T) => appInvs D S is ts rs g T else []) ++
    qs.flatMap fun q => match classShape D S q with
      | none => []
      | some k =>
        let es := Rs.flatMap fun (g, rs, T) => appItems D q k ts rs g T
        if es.isEmpty then [] else itemClauses D k es (es ++ testedItems D q k Γ [] ts)

end Check

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (G O P D) in
/-- The parts of the value `v` of the type `T` of the quotients `qs` are their own classes, and those of the
datatypes of `is` satisfy the invariants of these. -/
def GoodParts (qs : List ClassSig) (is : List (Id × Id)) (v : Value) (T : Ty) : Prop :=
  (∀ q ∈ qs, ∀ w, HasV D w (.ADTType q.d []) → PartOf D v T w (.ADTType q.d []) → ClassOf G O P D q w w) ∧
    ∀ i ∈ is, ∀ w, HasV D w (.ADTType i.2 []) → PartOf D v T w (.ADTType i.2 []) →
      ∃ n, fcall G O P n i.1 [] [] [w] = .Ok (.BoolV true)

variable (G O P D) in
/-- The graph answers the functions `gs`, with values of good parts (`GoodParts`). -/
def AnswersGood (gs : List Id) (qs : List ClassSig) (is : List (Id × Id)) : Prop :=
  ∀ g ∈ gs, ∃ gg, G g = some gg ∧ ∀ vs v, gg vs = .Ok v → ∀ T, HasV D v T → GoodParts G O P D qs is v T

omit [FunCodes] in
/-- A part of a value of a type is of its type. -/
theorem hasV_partOf {v : Value} {T : Ty} (hT : HasV D v T) {w : Value} {U : Ty} (h : PartOf D v T w U) : HasV D w U := by
  induction h with
  | self => exact hT
  | field _ hc hw hf ih => exact Inox.Joined.hasV_field ih hc hw hf
  | comp _ hw hU ih => exact Inox.Joined.hasV_comp ih hw hU

omit [FunTyping] [FunCodes] in
/-- The tests of `rootTy` are Booleans in any model. -/
theorem rootTy_tests {B : SmtTerm → Option Ty} {M : SmtModel} : ∀ (t : SmtTerm) {gs : List SmtTerm} {T : Ty},
    rootTy D B t = some (gs, T) → ∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b := by
  intro t
  fun_induction rootTy D B t with
  | case1 s dd i j a gs0 n ha d hd c fs hi f hj he ih =>
    intro gs T h
    cases h
    split
    · exact ih ha
    · refine List.forall_mem_cons.mpr ⟨?_, ih ha⟩
      simp only [__smtx_model_eval, __smtx_model_eval_dt_tester]
      exact ⟨_, rfl⟩
  | case6 s dd i j a gs Ts ha d U hj hd he ih =>
    intro gs' T h
    cases h
    exact ih ha
  | case10 t =>
    intro gs T h
    obtain ⟨T', hT, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact fun _ h => by cases h
  | _ => intro gs T h; cases h

omit [FunTyping] [FunCodes] in
/-- The tests of `rootTyB` are Booleans in any model. -/
theorem rootTyB_tests {B : SmtTerm → Option Ty} {M : SmtModel} : ∀ (t : SmtTerm) {gs : List SmtTerm} {T : Ty},
    rootTyB D B t = some (gs, T) → ∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b := by
  intro t
  fun_induction rootTyB D B t with
  | case1 =>
    intro gs T h
    cases h
    exact fun _ h => by cases h
  | case2 s dd i j a hn gs0 n ha d hd c fs hi f hj he ih =>
    intro gs T h
    cases h
    split
    · exact ih ha
    · refine List.forall_mem_cons.mpr ⟨?_, ih ha⟩
      simp only [__smtx_model_eval, __smtx_model_eval_dt_tester]
      exact ⟨_, rfl⟩
  | case7 s dd i j a hn gs Ts ha d U hj hd he ih =>
    intro gs' T h
    cases h
    exact ih ha
  | case11 t =>
    intro gs T h
    obtain ⟨T', hT, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact fun _ h => by cases h
  | _ => intro gs T h; cases h

omit [FunTyping] [FunCodes] in
theorem guardTests_bool (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {g : SmtTerm}
    (hg : __smtx_typeof g = .Bool) : ∀ h ∈ guardTests g, ∃ b, __smtx_model_eval M h = .Boolean b := by
  intro h hh
  unfold guardTests at hh
  split at hh
  · cases hh
  · obtain rfl := List.mem_singleton.mp hh
    exact eval_bool hty hw hg

omit [FunTyping] [FunCodes] in
theorem guardTests_true {M : SmtModel} {g : SmtTerm} (h : ∀ t ∈ guardTests g, __smtx_model_eval M t = .Boolean true) :
    __smtx_model_eval M g = .Boolean true := by
  by_cases hg : g = .Boolean true
  · subst hg; simp only [__smtx_model_eval]
  · exact h g (by simp [guardTests, hg])

/-- The terms of the calls of `appRoots` have values that `Good` holds of, as of the answers of the graph, where their
guards hold. -/
theorem appRoots_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {M : SmtModel}
    (hC : ∀ m, CallsOk G O P D S m M) {gs : List Id} {Good : Value → Ty → Prop}
    (hA : ∀ g ∈ gs, ∃ gg, G g = some gg ∧ ∀ vs v, gg vs = .Ok v → ∀ T, HasV D v T → Good v T) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {norm : SmtTerm → SmtTerm} (hnorm : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {ts : List SmtTerm} {g c : SmtTerm} {T : Ty} (h : (g, c, T) ∈ appRoots D S gs J) :
    __smtx_typeof g = .Bool ∧ (__smtx_model_eval M g = .Boolean true →
      ∃ v, HasV D v T ∧ Good v T ∧ ∀ t ∈ rootSyms norm ts defs c, __smtx_model_eval M t = trV D v) := by
  unfold appRoots at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp h
  split at h
  swap
  · cases h
  next s hs =>
  split at h
  swap
  · cases h
  next hg =>
  cases h
  refine ⟨by simpa using hg, fun hgt => ?_⟩
  have hh := List.find?_some hs
  obtain ⟨hsm, hsc⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hs)
  have hh := of_decide_eq_true hh
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hsc
  obtain ⟨⟨hgs, happ⟩, hprop⟩ := hsc
  obtain ⟨s', hs', us, vs, he, hus, hvs, n, v, hres⟩ := hJ p hp hgt
  rw [he] at hh
  simp only [smtHead_spine, smtHead, ClassShape.head] at hh
  obtain rfl : s' = s := sig_eq_of_name hS.nodup hs' hsm (nm_inj (uconst_inj hh))
  rcases hres with ⟨-, hcall⟩ | ⟨ha, -⟩
  swap
  · rw [happ] at ha; cases ha
  have hvT : HasV D v s'.ret := (call_ty' hO hty hS hP n).1 s' hs' hprop [] vs v hvs hcall
  obtain ⟨gg, hgg, hgood⟩ := hA _ hgs
  have hn : ¬ n ≤ 0 := fun hn => by rw [fcall_zero hn] at hcall; cases hcall
  have hM : __smtx_model_eval M p.2 = trV D v := by
    rw [he, eval_spine M _ _ rfl, hus]
    exact (hC n).1 s' hs' hprop [] vs v hvs hcall
  refine ⟨v, hvT, hgood vs v (by rw [← fcall_graph hgg hn [] [] _]; exact hcall) _ hvT, fun t ht => ?_⟩
  have hsame : ∀ {t}, norm t = norm p.2 → __smtx_model_eval M t = trV D v := fun {t} h => by
    rw [← hnorm t, h, hnorm, hM]
  rcases List.mem_append.mp ht with ht | ht
  · have := (List.mem_filter.mp ht).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact hsame this.2
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hd, h⟩ := List.mem_filter.mp hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hv := hsame h.2
    exact (eval_eq_true_eq (hdefs d hd) fun r hr => trV_ne_regLanV D _ _ (hv.symm.trans hr)).trans hv

/-- **The clauses of the applications hold** in a model where the calls and the variables agree with a solution,
and the graph answers the functions with values of good parts. -/
theorem appClausesWith_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hPC : ∀ m, PCallsOk G O P D S m M)
    {Γ : List (Id × Ty)} {env : Env} (hV : VarsOk D Γ env M) {gs : List Id} {qs : List ClassSig} {is : List (Id × Id)}
    (hok : ∀ q ∈ qs, ClassOk G O P D q)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hown : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    (hA : AnswersGood G O P D gs qs is) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {norm : SmtTerm → SmtTerm} (hnorm : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {ts : List SmtTerm} : ∀ c ∈ appClausesWith D S Γ gs qs is norm defs ts J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  have hroot := fun {g c T} h => appRoots_ok (ts := ts) (Good := GoodParts G O P D qs is) hO hty hS hP hC hA hJ hnorm hdefs (g := g) (c := c) (T := T) h
  have hB : ∀ {rs : List SmtTerm} {T : Ty} {v : Value}, HasV D v T → GoodParts G O P D qs is v T →
      (∀ t ∈ rs, __smtx_model_eval M t = trV D v) → ∀ t T', symTy rs T t = some T' →
        ∃ v, HasV D v T' ∧ GoodParts G O P D qs is v T' ∧ __smtx_model_eval M t = trV D v := by
    intro rs T v h1 h2 h3 t T' h
    unfold symTy at h
    split at h
    · next hm =>
      cases h
      obtain ⟨u, hu, e⟩ := List.any_eq_true.mp hm
      exact ⟨v, h1, h2, h3 t (of_decide_eq_true e ▸ hu)⟩
    · cases h
  unfold appClausesWith at hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    swap
    · cases hc
    next hD =>
    have hD := dataOk_of_check hD
    obtain ⟨⟨g, rs, T⟩, hr, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨g0, c0, T0⟩, hr, e⟩ := List.mem_map.mp hr
    cases e
    obtain ⟨hgb, hgt⟩ := hroot hr
    obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    swap
    · cases hc
    next f a =>
    split at hc
    swap
    · cases hc
    next s d hs =>
    split at hc
    swap
    · cases hc
    next hb =>
    split at hc
    swap
    · cases hc
    next gs' T' hT =>
    split at hc
    swap
    · cases hc
    next he =>
    cases hc
    cases tyBeq_eq _ _ he
    have hf := List.find?_some hs
    simp only [decide_eq_true_eq] at hf hb
    subst hf
    obtain ⟨⟨i, d'⟩, him, hsi⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hs)
    obtain ⟨s', hs', e⟩ := Option.map_eq_some_iff.mp hsi
    cases e
    have hsm := List.mem_of_find?_eq_some hs'
    have hsc := List.find?_some hs'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    obtain ⟨⟨rfl, hsp⟩, hps⟩ := hsc
    refine (impsOf_holds (eval_bool hty hw hb) (fun h hh => (List.mem_append.mp hh).elim (guardTests_bool hty hw hgb h)
      (rootTy_tests a hT h))).2 fun h => ?_
    obtain ⟨v, h1, h2, h3⟩ := hgt (guardTests_true fun t ht => h t (List.mem_append_left _ ht))
    obtain ⟨T1, v1, w, a1, a3, a4, a5⟩ := (rootTy_sound hD (hB h1 h2 h3) a hT).2 fun t ht =>
      h t (List.mem_append_right _ ht)
    obtain ⟨n, hn⟩ := a1.2 _ him w a4 a3
    have h := (hC n).1 s hsm hsp [] [w] _ (by rw [Ty.TupleType.inj (tyBeq_eq _ _ hps)]; exact .cons a4 .nil) hn
    simp only [List.map_cons, List.map_nil, applyAll] at h
    rw [ClassShape.head, eval_apply_plain M rfl, a5, h]
    rfl
  · obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
    split at hc
    · cases hc
    next k hk =>
    dsimp only at hc
    split at hc
    · cases hc
    obtain ⟨fx, hct, -, -, -, -, -, -, -, -, hDc, -⟩ := classShape_spec hk
    have hD := dataOk_of_check hDc
    have hes : ∀ p ∈ (((appRoots D S gs J).map fun (g, c, T) => (g, rootSyms norm ts defs c, T)).flatMap
        fun (g, rs, T) => appItems D q k ts rs g T), TestedOk G O P D q M p := by
      intro p hp
      obtain ⟨⟨g, rs, T⟩, hr, hp0⟩ := List.mem_flatMap.mp hp
      obtain ⟨⟨g0, c0, T0⟩, hr, e⟩ := List.mem_map.mp hr
      cases e
      obtain ⟨hgb, hgt⟩ := hroot hr
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp0
      have hbs : ∀ t ∈ p'.1, ∃ b, __smtx_model_eval M t = .Boolean b := by
        rcases List.mem_append.mp hp' with hp | hp
        · split at hp
          · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
            exact fun _ h => by cases h
          · cases hp
        · obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hp
          split at ht
          swap
          · cases ht
          split at ht
          swap
          · cases ht
          next hT =>
          split at ht
          · cases ht
            exact rootTyB_tests _ hT
          · cases ht
      refine ⟨fun h hh => (List.mem_append.mp hh).elim (guardTests_bool hty hw hgb h) (hbs h), fun h => ?_⟩
      obtain ⟨v, h1, h2, h3⟩ := hgt (guardTests_true fun t ht => h t (List.mem_append_left _ ht))
      have h := fun t ht => h t (List.mem_append_right _ ht)
      rcases List.mem_append.mp hp' with hp | hp
      · split at hp
        swap
        · cases hp
        next hT =>
        cases tyBeq_eq _ _ hT
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        have hvv := h2.1 q hq v h1 .self
        obtain ⟨x, rfl⟩ := (hok q hq).shape v h1
        exact ⟨x, _, h1, hvv, h1, hvv, h3 t ht, eval_sel1 hD hct (h3 t ht)⟩
      · exact (fieldItems_ok hD hct (hok q hq) (Good := fun v T => HasV D v T ∧ GoodParts G O P D qs is v T)
          (fun t T' ht => by
            obtain ⟨v, a1, a2, a3⟩ := hB h1 h2 h3 t T' ht
            exact ⟨v, a1, ⟨a1, a2⟩, a3⟩)
          (fun v T' w hv hw => hv.2.1 q hq w (hasV_partOf hv.1 hw) hw) p' hp).2 h
    exact itemClauses_hold (hok q hq) hk hC hPC hes (fun p hp => (List.mem_append.mp hp).elim (hes p)
      (testedItems_ok hty (hok q hq) hvars (hown q hq) (fun y hy => by cases hy) hw hC hV hk p)) c hc

end Sound

/-! ## The clauses of the link -/

open Inox.Joined Inox.Lowered

/-- The dispatchers of function values of the link that aren't of classes, whose results are what values of kept
instances are lowered to (`QuotBase.disp`). -/
def appDisps (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  (sigsR r).filterMap fun s => if ((L.sig R).apps s.name).isSome && !L.clsDisp R s.name then some s.name else none

/-- The clauses of the applications of the function values of the link `L` among the calls that have values. -/
def appPartsX (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : OfCalls SmtTerm :=
  let gs := appDisps R r L
  if gs.isEmpty || !instsApart R L es then fun _ => [] else
  let qs := quotClasses R r L Q es
  let is := instInvs R r L es
  let ts := stepSubterms r
  let defs := stepDefs r
  let norm := (Inox.Rules.pathsI r).normSel
  fun J => appClausesWith (dataOf r) (sigsR r) (queryVars r) gs qs is norm defs ts (leastGuards J)

section Link
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- **The graph of the link answers the dispatchers with values of good parts.** -/
theorem answersGood_link (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (hh : heldOk R.funs R.ctors R.sorts = true) (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    (hap : instsApart R L es = true) :
    AnswersGood (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (appDisps R r L)
      (quotClasses R r L Q es) (instInvs R r L es) := by
  intro g hg
  obtain ⟨s, -, hg⟩ := List.mem_filterMap.mp hg
  split at hg
  swap
  · cases hg
  next hs =>
  cases hg
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨ks, k⟩, ha⟩ := Option.isSome_iff_exists.mp hs.1
  obtain ⟨gg, hgg⟩ := H.answers _ _ ha
  refine ⟨gg, hgg, fun vs v hv T hT => ?_⟩
  obtain ⟨k', u, hk, hu, hvk, hw⟩ := H.disp _ ks k ha hs.2 gg hgg vs v hv
  have hl : LowInst O R L es F v := ⟨k', u, hk, hu, hvk.vk, hw⟩
  refine ⟨fun q hq w hwT hp => lowInst_own H hq hap (lowOf_part H hl hT hp).1 hwT, fun i hi w hwT hp => ?_⟩
  obtain ⟨M, hM⟩ := inv_of_lowInst hO hTW hty hh H H.lowers H.source H.apps (List.mem_filter.mp hi).2
    (lowOf_part H hl hT hp).1 hwT
  exact ⟨M, hM M (Int.le_refl _)⟩

/-- The clauses `appPartsX` hold in the intended models of a solution of the query. -/
theorem appPartsX_holds (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hqt : quotTypesCheck R L es = true)
    (hh : heldOk R.funs R.ctors R.sorts = true) (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hsat : Satisfies M (extend r.base r.fresh))
    (hnorm : ∀ t, __smtx_model_eval M ((Inox.Rules.pathsI r).normSel t) = __smtx_model_eval M t)
    (hvars : ∀ x T, (queryVars r).lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hown : ∀ q ∈ quotClasses R r L Q es, ∀ x, (queryVars r).lookup x = some (.ADTType q.d []) →
      ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q v v)
    (hC : ∀ m, CallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hPC : ∀ m, PCallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) env M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    ∀ c ∈ appPartsX R r L Q es J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold appPartsX at hc
  dsimp only at hc
  split at hc
  · cases hc
  next hap =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hap
  exact appClausesWith_hold hO hty hS hP hsat.1 hC hPC hV
    (fun q hq => quotClasses_ok hO hTW hqt H hh hq) hvars hown (answersGood_link hO hTW hqt hh H hap.2)
    (fun p hp => hJ p (List.mem_of_mem_filter hp)) hnorm (stepDefs_hold hsat) c hc

end Link

end Inox.Certify
