/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CallClauses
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
# The classes of the representations that functions build

The query has functions that return the representation that the result of a function of the input is built from
(`Inox/QuotientRead.lean`), which no class function was applied to. Its class is that of the construction that the
body of the function gives: `bodyItems` unfolds the body of a call that has a value, and takes the items of the
terms in its branches (`leaves`), each under the conditions of its branch.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The terms in the branches of `t`, with the conditions of each and the values that these have there. -/
def leaves : SmtTerm → List (List (SmtTerm × Bool) × SmtTerm)
  | .ite c a b => (leaves a).map (fun l => ((c, true) :: l.1, l.2)) ++ (leaves b).map fun l => ((c, false) :: l.1, l.2)
  | t => [([], t)]

/-- `c` with the tests of constructions decided. -/
def decided : SmtTerm → SmtTerm
  | .Apply (.DtTester s d i) x => testerR s d i x
  | c => c

/-- The test that the condition `p.1` has the value `p.2`, unless it does. -/
def condTest (p : SmtTerm × Bool) : Option SmtTerm :=
  if decided p.1 = .Boolean p.2 then none else some (if p.2 then p.1 else .not p.1)

/-- The functions of the signatures `S` with their bodies, as functions that read no representations. -/
def plainBuilts (P : Program) (S : List Sig) : List BuiltSig :=
  S.filterMap fun s => match P with
    | .Program fs _ _ _ _ _ => match lookup_fun fs s.name with
      | .Ok (.FunDef _ _ _ _ _ body) => if s.prop then none else some ⟨s.name, [], [], body⟩
      | _ => none

section Check
variable (D : List Data) (S : List Sig) (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))

/-- The items for the terms `ts` that select the representation of a call of a function of `Us`: those that `I`
gives the terms in the branches of its body that aren't decided against, where a call of `J` with the same normal form has a value. -/
def bodyItems (Us : List BuiltSig) (k : ClassShape) (ts : List SmtTerm)
    (I : SmtTerm → List (List SmtTerm × SmtTerm × SmtTerm)) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.flatMap fun a => match appOf a with
    | none => []
    | some (_, c) => if decide (a = k.sel c) then
        Us.flatMap fun b => match S.find? (·.name == b.f) with
          | none => []
          | some s => if decide (smtHead c = ClassShape.head D s) && b.reads.isEmpty && builtShape D S b s then
              let n := norm c
              ((J.filter fun p => decide (smtHead p.2 = smtHead c) && decide (norm p.2 = n)).map Prod.fst).eraseDups.flatMap
                fun g => match builtClause D S b s g c [] with
                  | none => []
                  | some _ =>
                    ((leaves (substSmt (bindParams (ptys D (b.zs ++ s.params)) (smtArgs c))
                      (tr D S (b.zs ++ s.params) b.body))).filter fun l =>
                        l.1.all fun p => !decide (decided p.1 = .Boolean !p.2)).flatMap fun l =>
                      let tests := guardTests g ++ l.1.filterMap condTest
                      if tests.all fun t => decide (__smtx_typeof t = .Bool) then
                        ((I (k.sel l.2)).filter fun i => decide (i.2.2 = k.sel l.2)).map fun i => (tests ++ i.1, i.2.1, a)
                      else []
            else []
      else []

/-- The function `g` of the query gives the representation that the result of a call of the function `f`, of the quotient `q`,
is built from. -/
structure RepFn where
  f : Id
  g : Id
  q : ClassSig

/-- The items for the terms `ts` that select the representation of a call of a function `g` of `Rs`: the call of `f` is its
class, where one of `J` with arguments of the same normal form has a value. -/
def repFnItems (Rs : List RepFn) (q : ClassSig) (k : ClassShape) (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.flatMap fun a => match appOf a with
    | none => []
    | some (_, c) => if decide (a = k.sel c) then
        Rs.flatMap fun e => match S.find? (·.name == e.f), S.find? (·.name == e.g) with
          | some sf, some sg => if e.q.c == q.c && e.q.d == q.d && e.q.g == q.g && decide (smtHead c = ClassShape.head D sg) then
              let n := norm c
              (J.filter fun p => decide (__smtx_typeof p.1 = .Bool) && decide (smtHead p.2 = ClassShape.head D sf) &&
                decide (norm (spine (ClassShape.head D sg) (smtArgs p.2)) = n)).map fun p => (guardTests p.1, p.2, a)
            else []
          | _, _ => []
      else []

/-- The calls of the functions `g` of `Rs` at the arguments of the calls of `f` in `J`. -/
def repFnCalls (Rs : List RepFn) : List (SmtTerm × SmtTerm) :=
  Rs.flatMap fun e => match S.find? (·.name == e.f), S.find? (·.name == e.g) with
    | some sf, some sg => (J.filter fun p => decide (smtHead p.2 = ClassShape.head D sf)).map fun p =>
        (p.1, spine (ClassShape.head D sg) (smtArgs p.2))
    | _, _ => []

end Check

theorem eval_decided (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (c : SmtTerm) :
    __smtx_model_eval M (decided c) = __smtx_model_eval M c := by
  unfold decided
  split
  · exact eval_testerR hty hw _ _ _ _
  · rfl

/-- The condition of a test that holds has its value. -/
theorem condTest_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {p : SmtTerm × Bool}
    (h : ∀ t, condTest p = some t → __smtx_model_eval M t = .Boolean true) :
    __smtx_model_eval M p.1 = .Boolean p.2 := by
  obtain ⟨c, b⟩ := p
  unfold condTest at h
  split at h
  · next e => rw [← eval_decided hty hw, e]; simp only [__smtx_model_eval]
  · have h := h _ rfl
    cases b with
    | true => simpa using h
    | false =>
      simp only [Bool.false_eq_true, ite_false, __smtx_model_eval] at h
      generalize __smtx_model_eval M c = v at h ⊢
      cases v <;> simp_all [__smtx_model_eval_not, native_not]

/-- A term has the value of the term in a branch whose conditions hold. -/
theorem leaves_eval {M : SmtModel} : ∀ (t : SmtTerm), ∀ l ∈ leaves t,
    (∀ p ∈ l.1, __smtx_model_eval M p.1 = .Boolean p.2) → __smtx_model_eval M t = __smtx_model_eval M l.2 := by
  intro t
  fun_induction leaves t with
  | case1 c a b iha ihb =>
    intro l hl h
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      have hc := h (c, true) (.head _)
      rw [← iha l hl' fun p hp => h p (.tail _ hp)]
      simp only [__smtx_model_eval, hc, __smtx_model_eval_ite]
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      have hc := h (c, false) (.head _)
      rw [← ihb l hl' fun p hp => h p (.tail _ hp)]
      simp only [__smtx_model_eval, hc, __smtx_model_eval_ite]
  | case2 t _ =>
    intro l hl _
    obtain rfl := List.mem_singleton.mp hl
    rfl

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- **The functions that the graph doesn't answer have the values of their bodies.** -/
theorem plainBuilts_ok [G.Reads] (hP : ProgTy G O D S P) (hS : SigOk D S) {Us : List Sig} (hsub : ∀ s ∈ Us, s ∈ S)
    (hG : ∀ s ∈ Us, G s.name = none) : ∀ b ∈ plainBuilts P Us, BuiltOk G O P D S b := by
  intro b hb s hs hsn vs n v hvs hc
  obtain ⟨s', hs', hb⟩ := List.mem_filterMap.mp hb
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only at hb
  split at hb
  swap
  · cases hb
  next f0 tp xs ts r0 body hl =>
  split at hb
  · cases hb
  next hp =>
  cases hb
  obtain rfl : s = s' := sig_eq_of_name hS.nodup hs (hsub s' hs') hsn
  refine ⟨fun rd h => absurd h List.not_mem_nil, fun ms hms bs hbs => ?_⟩
  cases hms
  have hn : ¬ n ≤ 0 := fun h0 => by rw [fcall_zero h0] at hc; cases hc
  rcases hP.np hs (by simpa using hp) with ⟨-, ⟨ws, body', hbody, -⟩ | ⟨g, hg, -⟩ | hfl⟩ | ha
  · have hl' := hbody.2
    simp only [hl] at hl'
    cases hl'
    rw [fcall_bodyW hbody hn] at hc
    simp only [List.nil_append] at hbs
    rw [hbs] at hc
    exact ⟨_, v, hc, rfl⟩
  · rw [hG s hs'] at hg; cases hg
  · exact absurd hc (hfl.no_call _ _ _ _)
  · exact absurd hc (ha.no_call _ _ _ _)

/-- **The items `bodyItems` hold where their tests do.** -/
theorem bodyItems_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) {norm : SmtTerm → SmtTerm}
    (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {Us : List BuiltSig} (hU : ∀ b ∈ Us, BuiltOk G O P D S b) {q : ClassSig} {k : ClassShape}
    {ts : List SmtTerm} {I : SmtTerm → List (List SmtTerm × SmtTerm × SmtTerm)}
    (hI : ∀ t, ∀ i ∈ I t, TestedOk G O P D q M i) :
    ∀ i ∈ bodyItems D S norm J Us k ts I, TestedOk G O P D q M i := by
  intro it hit
  obtain ⟨a, -, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  · cases hit
  next _ c _ =>
  split at hit
  swap
  · cases hit
  next ha =>
  obtain rfl := of_decide_eq_true ha
  obtain ⟨b, hb, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  · cases hit
  next s hs =>
  split at hit
  swap
  · cases hit
  next hsh =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hsh
  obtain ⟨⟨hhd, hrd⟩, hsh⟩ := hsh
  dsimp only at hit
  obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hg)
  obtain ⟨hp, hpn⟩ := List.mem_filter.mp hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpn
  split at hit
  · cases hit
  next t0 ht0 =>
  obtain ⟨l, hl, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  swap
  · cases hit
  next htests =>
  simp only [List.all_eq_true, decide_eq_true_eq] at htests
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hit
  obtain ⟨hi, hie⟩ := List.mem_filter.mp hi
  have hie := of_decide_eq_true hie
  obtain ⟨h1, h2⟩ := hI _ i hi
  refine ⟨fun t ht => (List.mem_append.mp ht).elim (fun h => eval_bool hty hw (htests t h)) (h1 t), fun ht => ?_⟩
  obtain ⟨x, w, a1, a2, a3, a4, a5, a6⟩ := h2 fun t h => ht t (List.mem_append_right _ h)
  have hgt : __smtx_model_eval M p.1 = .Boolean true := by
    by_cases h1 : p.1 = .Boolean true
    · rw [h1]; simp only [__smtx_model_eval]
    · exact ht _ (List.mem_append_left _ (List.mem_append_left _ (by simp [guardTests, h1])))
  have hcalled : Called G O P D S M c := (hnorm _).mp (hpn.2 ▸ (hnorm _).mpr (hJ p hp hgt))
  have hpar : paramsB (ptys D (b.zs ++ s.params)) (([] : List (SmtTerm × SmtTerm)).map Prod.snd ++ smtArgs c) = true := by
    unfold builtClause at ht0
    dsimp only at ht0
    split at ht0
    · next h => exact (Bool.and_eq_true_iff.mp h).1
    · cases ht0
  obtain ⟨N, bs, m, w', T, hT, hwN, hcN, hvN, hE, hev, hk, hcw⟩ := built_run hO hP hS hs hsh (hU b hb) hty hw hC hhd
    hcalled (its := []) (by rw [hrd]; exact .nil) hpar (by simp [readHyps, hrd])
  have hbv := (ev hO hty hS hP.data (call_ty' hO hty hS hP m) hk _ w' hE hev).2 N hwN (hcN m) hvN
  have hbody := (hT _ _ hk).trans hbv
  have hleaf := leaves_eval _ l (List.mem_of_mem_filter hl) fun c hc => condTest_true hty hw fun t h =>
    ht t (List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨c, hc, h⟩)))
  refine ⟨x, w, a1, a2, a3, a4, a5, ?_⟩
  rw [hie] at a6
  rw [← a6]
  simp only [ClassShape.sel, __smtx_model_eval]
  rw [hcw, ← hbody, ← hleaf]
  rfl

/-- **The function `e.g` gives the representation that the results of `e.f` are built from**: where a call of `e.f` has a
value, that of `e.g` at the same arguments has a construction whose class is this value. -/
def RepFnOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : RepFn) : Prop :=
  ∀ sf ∈ S, sf.name = e.f → ∀ sg ∈ S, sg.name = e.g → sf.app = false ∧ sf.prop = false ∧ sg.prop = false ∧
    sg.params.map Prod.snd = sf.params.map Prod.snd ∧
    ∀ vs n v, List.Forall₂ (HasV D) vs (sf.params.map Prod.snd) → fcall G O P n sf.name [] [] vs = .Ok v →
      ∃ m x, fcall G O P m sg.name [] [] vs = .Ok (.ADTV e.q.c [] [x]) ∧
        HasV D (.ADTV e.q.c [] [x]) (.ADTType e.q.d []) ∧ ClassOf G O P D e.q (.ADTV e.q.c [] [x]) v ∧
        HasV D v (.ADTType e.q.d []) ∧ ClassOf G O P D e.q v v

/-- The arguments of a call with a value, of a function of `RepFnOk`, with the value of the call of the other one. -/
theorem repFn_run [G.Reads] (hS : SigOk D S) {M : SmtModel}
    (hC : ∀ m, CallsOk G O P D S m M) {e : RepFn} (he : RepFnOk G O P D S e) {sf sg : Sig}
    (hsf : S.find? (·.name == e.f) = some sf) (hsg : S.find? (·.name == e.g) = some sg) {c : SmtTerm}
    (hc : smtHead c = ClassShape.head D sf) (hJ : Called G O P D S M c) :
    ∃ v x, __smtx_model_eval M c = trV D v ∧
      __smtx_model_eval M (spine (ClassShape.head D sg) (smtArgs c)) = trV D (.ADTV e.q.c [] [x]) ∧
      HasV D (.ADTV e.q.c [] [x]) (.ADTType e.q.d []) ∧ ClassOf G O P D e.q (.ADTV e.q.c [] [x]) v ∧
      HasV D v (.ADTType e.q.d []) ∧ ClassOf G O P D e.q v v ∧
      Called G O P D S M (spine (ClassShape.head D sg) (smtArgs c)) := by
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hr⟩ := hJ
  have hfm := List.mem_of_find?_eq_some hsf
  have hgm := List.mem_of_find?_eq_some hsg
  have hfn : sf.name = e.f := by simpa using List.find?_some hsf
  have hgn : sg.name = e.g := by simpa using List.find?_some hsg
  simp only [smtHead_spine, smtHead, ClassShape.head] at hc
  obtain rfl : s' = sf := sig_eq_of_name hS.nodup hs' hfm (nm_inj (uconst_inj hc))
  obtain ⟨happ, hfp, hgp, hps, h⟩ := he s' hfm hfn sg hgm hgn
  have hcall : fcall G O P n s'.name [] [] vs = .Ok v := by
    rcases hr with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [happ] at h; cases h
  obtain ⟨m, x, h1, h2, h3, h4, h5⟩ := h vs n v hvs hcall
  have hvs' : List.Forall₂ (HasV D) vs (sg.params.map Prod.snd) := hps ▸ hvs
  simp only [smtArgs_spine, smtArgs, List.nil_append, ClassShape.head]
  refine ⟨v, x, ?_, ?_, h2, h3, h4, h5, sg, hgm, us, vs, rfl, hus, hvs', m, _, .inl ⟨hgp, h1⟩⟩
  · rw [eval_spine M _ _ rfl, hus]
    exact (hC n).1 s' hfm hfp [] vs v hvs hcall
  · rw [eval_spine M _ _ rfl, hus]
    exact (hC m).1 sg hgm hgp [] vs _ hvs' h1

/-- A call with arguments of the same values has the same value. -/
theorem called_map_eval {M : SmtModel} {f : SmtTerm → SmtTerm} (hf : ∀ t, __smtx_model_eval M (f t) = __smtx_model_eval M t)
    {c : SmtTerm} (h : Called G O P D S M c) :
    __smtx_model_eval M (spine (smtHead c) ((smtArgs c).map f)) = __smtx_model_eval M c := by
  obtain ⟨s, -, us, -, rfl, -⟩ := h
  rw [smtHead_spine, smtArgs_spine]
  simp only [smtHead, smtArgs, List.nil_append]
  rw [eval_spine M _ _ rfl, eval_spine M _ _ rfl, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => hf t

/-- **The items `repFnItems` hold where their tests do.** -/
theorem repFnItems_ok [G.Reads] (hty : LogosTyping) (hS : SigOk D S) {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) {norm : SmtTerm → SmtTerm}
    (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c)
    (hnormE : ∀ c, Called G O P D S M c → __smtx_model_eval M (norm c) = __smtx_model_eval M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {Rs : List RepFn} (hR : ∀ e ∈ Rs, RepFnOk G O P D S e) {q : ClassSig} {k : ClassShape}
    (hk : classShape D S q = some k) {ts : List SmtTerm} :
    ∀ i ∈ repFnItems D S norm J Rs q k ts, TestedOk G O P D q M i := by
  obtain ⟨fx, hct, -, -, -, -, -, -, -, -, hD, -, -⟩ := classShape_spec hk
  intro it hit
  obtain ⟨a, -, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  · cases hit
  next _ c _ =>
  split at hit
  swap
  · cases hit
  next ha =>
  obtain rfl := of_decide_eq_true ha
  obtain ⟨e, he, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  swap
  · cases hit
  next sf sg hsf hsg =>
  split at hit
  swap
  · cases hit
  next hq =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, -⟩ := hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
  obtain ⟨hp, hpc⟩ := List.mem_filter.mp hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
  obtain ⟨⟨hb, hh⟩, hn⟩ := hpc
  refine ⟨fun t ht => ?_, fun ht => ?_⟩
  · dsimp only [guardTests] at ht
    split at ht
    · cases ht
    · obtain rfl := List.mem_singleton.mp ht
      exact eval_bool hty hw hb
  have hgt : __smtx_model_eval M p.1 = .Boolean true := by
    by_cases h1 : p.1 = .Boolean true
    · rw [h1]; simp only [__smtx_model_eval]
    · exact ht _ (by simp [guardTests, h1])
  obtain ⟨v, x, h1, h2, h3, h4, h5, h6, h7⟩ := repFn_run hS hC (hR e he) hsf hsg hh (hJ p hp hgt)
  have hc := (hnorm c).mp (hn ▸ (hnorm _).mpr h7)
  have hce : __smtx_model_eval M c = trV D (.ADTV e.q.c [] [x]) := by
    rw [← hnormE c hc, ← hn, hnormE _ h7, h2]
  unfold ClassOf at h4 h6
  rw [q1] at h3 h4 hce
  rw [q2] at h3 h4 h5 h6
  rw [q3] at h4 h6
  exact ⟨x, v, h3, h4, h5, h6, h1, eval_sel1 (dataOk_of_check hD) hct hce⟩

/-- The calls `repFnCalls` have values where those of `J` do. -/
theorem inv_repFnCalls [G.Reads] (hS : SigOk D S) {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {Rs : List RepFn} (hR : ∀ e ∈ Rs, RepFnOk G O P D S e) :
    Inv G O P D S M (repFnCalls D S J Rs) := by
  intro p hp hg
  obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
  split at hp
  swap
  · cases hp
  next sf sg hsf hsg =>
  obtain ⟨p0, h0, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h0, h1⟩ := List.mem_filter.mp h0
  obtain ⟨_, _, -, -, -, -, -, -, h⟩ := repFn_run hS hC (hR e he) hsf hsg (of_decide_eq_true h1) (hJ p0 h0 hg)
  exact h

end Sound

end Inox.Certify
