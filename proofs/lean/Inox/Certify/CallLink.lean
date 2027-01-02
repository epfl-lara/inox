/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CallClauses
public import Inox.Joined.QuotClasses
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
# The graph of a link answers own values

`graphOwn_link`: the graph of the query of a link (`linkGraph`) gives own values (`GraphOwn`), where
`ownAnswersB` holds of the quotients `qs` of the query: each function of the query is a class function
of `qs`, or has results without quotient part, or is one that the graph doesn't answer. So the calls of
the functions of the query that return a value of a quotient have the clauses of `callX`.
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Joined

/-- The graph of the link doesn't answer the function `g` of the query (`linkGraph_none`). -/
def noAnswerB (R : InputRead) (L : Link) (g : Id) : Bool :=
  (match L.quots with
    | some Q => !Q.ans.contains g && !Q.abs.any (·.2.2 == g)
    | none => false) &&
  ((L.sig R).apps g).isNone && ((L.sig R).lams g).isNone && !L.cs.any (·.1 == g) &&
  !L.mg.any (fun m => m.h == g || m.c == g) && !L.υ.any (·.2 == g) && !L.nf.any (·.1 == g) && !L.typSyms.any (·.2.2.1 == g)

/-- The function `g` of the query is a dispatcher of function values, but not one of classes, whose results the graph of the link
answers with lowerings of values of the input (`QuotBase.disp`): their quotient parts are their own classes,
where the instances that are lowered to the same constructor are of the same quotient (`instsApart`, of
all the instances of the link), and the constructor of each quotient of `qs` is of its datatype. -/
def dispOwnB (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) (g : Id) : Bool :=
  ((L.sig R).apps g).isSome && !L.clsDisp R g && instsApart R L ((quotTab R L).map (·.2.2.1)) &&
    qs.all fun q => (findCtor (dataOf r) q.c).all (·.1.name == q.d)

/-- Each function of the query is a class function of the quotients `qs`, or has results without quotient
part, or is a dispatcher of function values (`dispOwnB`), or isn't answered by the graph of the link, or is of
`N`. The quotients are of different constructors. -/
def ownAnswersB (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) (N : List Id) : Bool :=
  decide (qs.map (·.c)).Nodup &&
  (sigsR r).all fun s => s.prop || (if qs.any (·.g == s.name) then
      qs.all fun q => q.g != s.name || tyBeq s.ret (.ADTType q.d []) &&
        tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [.ADTType q.d []])
    else qFree (dataOf r) qs s.ret || noAnswerB R L s.name || dispOwnB R r L qs s.name || N.contains s.name)

/-- The graph of the link answers the functions that constant maps are lowered to with these
(`linkGraph_const`): no other of its tables answers them. -/
def constAnswersB (R : InputRead) (L : Link) : Bool :=
  L.cs.all fun c => (match L.quots with
    | some Q => !Q.ans.contains c.1 && !Q.abs.any (·.2.2 == c.1)
    | none => false) && ((L.sig R).apps c.1).isNone && ((L.sig R).lams c.1).isNone

variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

omit [FunTyping] [ByResults] in
theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f b = f a → b = a
  | [], _, _, h, _, _, _ => by cases h
  | x :: l, hn, a, ha, b, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp ha with h | h <;> rcases List.mem_cons.mp hb with h' | h'
    · rw [h, h']
    · exact absurd (h ▸ e) (hn.1 b h')
    · exact absurd (h' ▸ e.symm) (hn.1 a h)
    · exact eq_of_nodup_map hn.2 a h b h' e

omit [FunTyping] [ByResults] in
/-- The quotients that `ownAnswersB` accepts are of different constructors. -/
theorem ownAnswersB_coh {qs : List ClassSig} {N : List Id} (h : ownAnswersB R r L qs N = true) :
    ∀ q ∈ qs, ∀ q' ∈ qs, q'.c = q.c → q' = q := by
  simp only [ownAnswersB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact eq_of_nodup_map h.1

/-- Where `noAnswerB` holds, the graph of the link doesn't answer the function. -/
theorem linkGraph_none (hQ : L.quots = some Q) {g : Id} (h : noAnswerB R L g = true) :
    linkGraph (cmpSorts R.program) O R r L Q es F g = none := by
  unfold noAnswerB at h
  rw [hQ] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h9⟩, h8⟩ := h
  refine (ansGraph_none h2.1).trans ((quotGraph_none fun e he h => ?_).trans
    ((appsBy_none h3).trans ((lamsBy_none h4).trans ((Inox.Lowered.constsBy_none fun c hc h => ?_).trans
      ((mergesBy_none fun m hm => ?_).trans ((unintsBy_none fun p hp h => ?_).trans
        ((failsBy_none fun p hp h => ?_).trans (typSymsBy_none fun e he h => ?_))))))))
  · exact absurd (List.any_eq_false.mp h2.2 e he) (by simp [h])
  · exact absurd (List.any_eq_false.mp h5 c hc) (by simp [h])
  · have := List.any_eq_false.mp h6 m hm
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at this
    exact this
  · exact absurd (List.any_eq_false.mp h7 p hp) (by simp [h])
  · exact absurd (List.any_eq_false.mp h9 p hp) (by simp [h])
  · exact absurd (List.any_eq_false.mp h8 e he) (by simp [h])

/-- Where `constAnswersB` holds, the graph of the link answers a function of `Link.mapConsts` with
constant maps. -/
theorem linkGraph_const (hQ : L.quots = some Q) (h : constAnswersB R L = true) {g : Id} {K V : Ty}
    (hc : L.mapConsts R g = some (K, V)) :
    linkGraph (cmpSorts R.program) O R r L Q es F g = some (constG K V) := by
  unfold Link.mapConsts at hc
  split at hc
  swap
  · cases hc
  obtain ⟨c, hf, he⟩ := Option.map_eq_some_iff.mp hc
  have hg : c.1 = g := by simpa using List.find?_some hf
  have h := List.all_eq_true.mp h c (List.mem_of_find?_eq_some hf)
  rw [hQ, hg] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  refine (ansGraph_none h2.1).trans ((quotGraph_none fun e he h => ?_).trans
    ((appsBy_none h3).trans ((lamsBy_none h4).trans ((constsBy_find hf).trans ?_))))
  · exact absurd (List.any_eq_false.mp h2.2 e he) (by simp [h])
  · rw [he]

omit [FunTyping] [ByResults] in
/-- The instances of `es` that are lowered to the same constructor are of the same quotient, where all
those of the link are. -/
theorem instsApart_of_all (h : instsApart R L ((quotTab R L).map (·.2.2.1)) = true) :
    instsApart R L es = true := by
  unfold instsApart at h ⊢
  simp only [List.all_eq_true] at h ⊢
  have hm : ∀ e ∈ (quotTab R L).filter (fun e => es.contains e.2.2.1),
      e ∈ (quotTab R L).filter (fun e => ((quotTab R L).map (·.2.2.1)).contains e.2.2.1) := by
    intro e he
    have he := (List.mem_filter.mp he).1
    exact List.mem_filter.mpr ⟨he, List.contains_iff_mem.mpr (List.mem_map_of_mem he)⟩
  exact fun e he e' he' => h e (hm e he) e' (hm e' he')

omit [FunTyping] in
/-- A value of the input of a kind of `es` isn't lowered to a bag. -/
theorem lowInst_bag {B : Ty} {xs : List BagEntry} (h : LowInst O R L es F (.BagV B xs)) : False := by
  obtain ⟨k, u, hk, -, hv, -⟩ := h
  cases k with
  | data s =>
    obtain ⟨c1, tps, vs, c', tps', tps0, ks, vs', e, e', -⟩ := vk_data_inv hv
    cases e'
  | int | bool | real | str | bv =>
    unfold VK at hv
    obtain ⟨h1, rfl⟩ := hv
    simp at h1
  | char | sbv | wrap => simp [VK] at hv
  | tuple => cases u <;> simp [VK] at hv
  | mset => cases u <;> simp [VK] at hv
  | mmap => cases u <;> simp [VK] at hv
  | _ => simp [repKind] at hk

set_option linter.unusedTactic false in
/-- **What a value of the input of a kind of `es` is lowered to is own**: its constructions of quotients of
`qs` are their own classes (`lowInst_own`), and its other parts are own. -/
theorem own_of_lowInst (H : QuotBase (cmpSorts R.program) O R r L Q es F) (hap : instsApart R L es = true)
    {qs : List ClassSig} (hqs : ∀ q ∈ qs, q ∈ quotClasses R r L Q es)
    (hqd : ∀ q ∈ qs, (findCtor (dataOf r) q.c).all (·.1.name == q.d) = true) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n → LowTight O R L es F v → HasV (dataOf r) v T →
      Own (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) qs v
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hn, hl, hv => by
    have ih := own_of_lowInst H hap hqs hqd n
    cases v with
    | IntV => exact .int
    | BoolV => exact .bool
    | UnitV => exact .unit
    | CharV => exact .char
    | RealV => exact .real
    | StringV => exact .string
    | BVV => exact .bv
    | FPV => exact .fp
    | RoundingModeV => exact .rm
    | GenericV => exact .generic
    | ClosureV => exact .closure
    | PropV => exact .prop
    | BagV => exact (lowInst_bag hl.low).elim
    | MapV A' B' xs d =>
      cases T <;> try (simp [HasV] at hv; done)
      simp only [HasV, hasEs_iff] at hv
      obtain ⟨hle, hld⟩ := lowT_map hl
      refine .map (fun a b m => ?_) (fun a b m => ?_) ?_
      · have := List.sizeOf_lt_of_mem m
        exact ih a _ (by simp at hn this; omega) (hle a b m).1 (hv.2.2.2.2.2.2 _ m).1
      · have := List.sizeOf_lt_of_mem m
        exact ih b _ (by simp at hn this; omega) (hle a b m).2 (hv.2.2.2.2.2.2 _ m).2
      · exact ih d _ (by simp at hn; omega) hld hv.2.2.2.2.2.1
    | TupleV vs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i Ts
      obtain ⟨vs0, e, hvs⟩ := hasV_tuple hv
      cases e
      refine .tuple fun w hw => ?_
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
      have hjl : j < Ts.length := hvs.length_eq ▸ (List.getElem?_eq_some_iff.mp hj).1
      have := List.sizeOf_lt_of_mem hw
      exact ih w Ts[j] (by simp at hn; omega) (lowT_comp hl w hw)
        (Inox.Joined.hasV_comp hv hj (List.getElem?_eq_getElem hjl))
    | SetV B xs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i A
      simp only [HasV, hasVall_iff] at hv
      refine .set fun w hw => ?_
      have := List.sizeOf_lt_of_mem hw
      exact ih w A (by simp at hn; omega) (lowT_elem hl w hw) (hv.2.2 w hw)
    | ADTV c tps vs =>
      cases T <;> try (simp [HasV] at hv; done)
      rename_i s targs
      cases targs with
      | cons => simp [HasV] at hv
      | nil =>
      obtain ⟨c', us, d, i, fs, e, hc, hd, hus⟩ := hasV_data hv
      cases e
      refine .adt (fun q hq hqc => ?_) fun _ w hw => ?_
      · subst hqc
        have hn := hqd q hq
        rw [hc] at hn
        simp only [Option.all_some, beq_iff_eq] at hn
        rw [← hd, hn] at hv
        exact lowInst_own H (hqs q hq) hap hl.low hv
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
        have hjl : j < fs.length := by
          have := hus.length_eq
          simp only [List.length_map] at this
          exact this ▸ (List.getElem?_eq_some_iff.mp hj).1
        have := List.sizeOf_lt_of_mem hw
        exact ih w fs[j].2 (by simp at hn; omega) (lowT_field H hl w hw)
          (Inox.Joined.hasV_field hv hc hj (List.getElem?_eq_getElem hjl))

/-- **The graph of the query answers own values**, where each of the quotients gives a class to all its
constructions, or has classes that are their own (`PartsOwn`). -/
theorem graphOwn_link (hO : O.Sound) (hty : Inox.Extend.LogosTyping)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) (hQ : L.quots = some Q)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {qs : List ClassSig} {N : List Id} (hqs : ∀ q ∈ qs, q ∈ quotClasses R r L Q es)
    (hok : ∀ q ∈ qs, ClassOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q)
    (hcl : ∀ q ∈ qs, q.full = true ∨ ∃ qs', PartsOwn (linkGraph (cmpSorts R.program) O R r L Q es F) O
      (linkProgram R r L) (dataOf r) qs' q)
    (h : ownAnswersB R r L qs N = true) :
    GraphOwn (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) qs N := by
  simp only [ownAnswersB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnd, hsig⟩ := h
  have hcoh := eq_of_nodup_map hnd
  constructor
  · intro s hs hp g hg vs v hvs hown hv
    have hc := (hsig s hs)
    simp only [hp, Bool.false_eq_true, false_or, Bool.or_eq_true] at hc
    have h1 : ¬(1 : Int) ≤ 0 := by decide
    have hcall : ∀ tenv, fcall (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) 1 s.name []
        tenv vs = .Ok v := fun tenv => by rw [fcall_graph hg h1]; exact hv
    split at hc
    · next hcls =>
      obtain ⟨q, hq, hqg⟩ := List.any_eq_true.mp hcls
      have hqg : q.g = s.name := by simpa using hqg
      have hc := List.all_eq_true.mp hc q hq
      simp only [hqg, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hc
      have hret := tyBeq_eq _ _ hc.1
      have hps := tyBeq_eq _ _ hc.2
      simp only [Ty.TupleType.injEq] at hps
      have hgT : GraphTy (linkGraph (cmpSorts R.program) O R r L Q es F) (dataOf r) s := by
        rcases hP.np hs hp with ⟨-, ⟨ws, body, hbody, -⟩ | h | hfl⟩ | ha
        · exact absurd (hg.symm.trans hbody.1) (by simp)
        · exact h
        · exact absurd (hcall []) (hfl.no_call _ _ _ _)
        · exact absurd (hcall []) (ha.no_call _ _ _ _)
      rw [hps] at hvs
      obtain ⟨u, rfl, hu⟩ : ∃ u, vs = [u] ∧ HasV (dataOf r) u (.ADTType q.d []) := by
        cases hvs with
        | cons hu h => cases h; exact ⟨_, rfl, hu⟩
      rcases hcl q hq with hfull | ⟨_, hpo⟩
      · obtain ⟨h2, h3⟩ := classOf_answer (hok q hq) hfull hqg.symm hg hgT hps hret hu hv
        exact own_of_classOf hq (hcoh q hq) (hok q hq) h3 h2
      · have hvT : HasV (dataOf r) v (.ADTType q.d []) :=
          hret ▸ (call_ty' hO hty hS hP 1).1 s hs hp [] _ v (by rw [hps]; exact .cons hu .nil) (hcall _)
        exact own_of_classOf hq (hcoh q hq) (hok q hq) hvT (hpo 1 u v (by rw [hqg]; exact hcall _) hvT).1
    · next hncls =>
      have hc := (Bool.or_eq_true_iff.mp hc).resolve_right fun h => by
        rcases hown with h' | ⟨h', -⟩
        · exact hncls h'
        · rw [h'] at h; cases h
      rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · exact own_of_qFree hc ((call_ty' hO hty hS hP 1).1 s hs hp [] vs v hvs (hcall _))
        · rw [linkGraph_none hQ hc] at hg
          cases hg
      · simp only [dispOwnB, Bool.and_eq_true, List.all_eq_true] at hc
        obtain ⟨⟨⟨hd, hcd⟩, hap⟩, hqd⟩ := hc
        obtain ⟨⟨ks, k⟩, hks⟩ := Option.isSome_iff_exists.mp hd
        exact own_of_lowInst H (instsApart_of_all hap) hqs hqd _ v s.ret (Nat.lt_succ_self _)
          (H.disp s.name ks k hks (by simpa using hcd) g hg vs v hv) ((call_ty' hO hty hS hP 1).1 s hs hp [] vs v hvs (hcall _))
  · intro s hs hcls
    obtain ⟨q, hq, hqg⟩ := List.any_eq_true.mp hcls
    have hqg : q.g = s.name := by simpa using hqg
    obtain ⟨W, -, e, he⟩ := quotClasses_mem (hqs q hq)
    obtain ⟨c, θ, s', k, f, kr, -, h1, -, -, -, -, -, h6, -⟩ := classAt_spec he
    rw [← hqg, linkGraph_abs H.base h6 h1]
    simp

/-- The functions of the query whose results aren't known to be own: those that the graph answers with other values, as
the representations of constructions, and those whose bodies use these other than in the arguments of class functions. -/
def looseFns (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) : List Id :=
  let D := dataOf r
  let S := sigsR r
  let P := linkProgram R r L
  let fns := S.filter fun s => !s.prop && !qs.any (·.g == s.name)
  let rec go : Nat → List Id → List Id
    | 0, N => N
    | n + 1, N =>
      let N' := (fns.filter fun s => !N.contains s.name && !ownFnB D S qs N 10000 P s).map (·.name)
      if N'.isEmpty then N else go n (N' ++ N)
  go (S.length + 1) ((fns.filter fun s => !(qFree D qs s.ret || noAnswerB R L s.name || dispOwnB R r L qs s.name)).map (·.name))

/-- The quotients `qs` and the functions `looseFns`, where the graph of the link and the bodies of the other functions
of the query give own values. -/
def ownClasses (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) : List ClassSig × List Id :=
  if qs.isEmpty then ([], []) else
  let N := looseFns R r L qs
  if ownAnswersB R r L qs N && ownProgB (dataOf r) (sigsR r) qs N 10000 (linkProgram R r L) then (qs, N) else ([], [])

omit [FunTyping] [ByResults] in
/-- What `ownClasses` checks. -/
theorem ownClasses_spec {R : InputRead} {r : TermSteps} {L : Link} {qs : List ClassSig} (h : (ownClasses R r L qs).1 ≠ []) :
    (ownClasses R r L qs).1 = qs ∧ ownAnswersB R r L qs (ownClasses R r L qs).2 = true ∧
      ownProgB (dataOf r) (sigsR r) qs (ownClasses R r L qs).2 10000 (linkProgram R r L) = true := by
  unfold ownClasses at h ⊢
  dsimp only at h ⊢
  split at h
  · exact absurd rfl h
  next h1 =>
  split at h
  swap
  · exact absurd rfl h
  next h2 =>
  rw [ite_eq_right h1, ite_eq_left h2]
  exact ⟨rfl, Bool.and_eq_true_iff.mp h2⟩

end Inox.Certify
